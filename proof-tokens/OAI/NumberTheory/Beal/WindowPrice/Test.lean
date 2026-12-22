-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cut
import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.Cone.Environment
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
/-- Multiplexed variant of ψ, taking the ratio (lo / hi) as argument. -/
def psi (z : ℝ)  :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2

section
variable (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
@[ext] structure Tap where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Ask for the output mod `m`; `m=0` denotes an exact tap. -/
  m : ℕ

@[ext] structure Win where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Denominator. Ask for the window on integral signal `x`, with
  `κ * ν(d) / r` added to its top at frequency `r`. -/
  d : 𝓞 K
  ne : d ≠ 0
  /-- Requested archimedean discount, in units of `κ / band.hi`.
  Not used at runtime. -/
  tau : ℝ
  nonneg : 0 ≤ tau

inductive Cmd 
  | tap (t : Tap K A)
  | win (w : Win K A) (D : Band)

/-- Instructions for a joint measurement. Later we restrict to finite nonempty `X`. -/
abbrev Test := Multiset <| Cmd K A × ℝ
end

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}
@[simps!] def Win.marker I (x : X → 𝓞 K) (tx : A.Typed I x) : Win K A :=
  .mk (.full I) x tx 1 one_ne_zero 0 le_rfl
@[simps] def Tap.pull {f } (hf : E.Local A f) (t : Tap K A)  :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}
@[simps] def Win.pull {f } (hf : E.Local A f) (w : Win K A)  :=
  {w with x := w.x ∘ f, typed := w.typed.comp hf}
@[simp] def Cmd.pull {f } (hf : E.Local A f) : Cmd K A → Cmd K E
  | .tap t => .tap <| t.pull hf
  | .win w D => .win (w.pull hf) D

/-- Fee's intrinsic size term for a window. -/
def Win.rms [Finite X] (w : Win K A)  :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then 1 else 3) + Real.exp (2*w.tau) *
    𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| w.x x / w.d‖ ^ 2) / 2

@[simp] def Cmd.fee [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms)

@[simp] def Cmd.discount : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi

namespace Test
def run (c : Cmd K A) (h : ℝ) : Test K A := {(c, h)}
abbrev tap (t : Tap K A) : ℝ → Test K A := run <| .tap t
abbrev win (w : Win K A) (D : Band) : ℝ → Test K A := run <| .win w D
def pull {f } (hf : E.Local A f) : Test K A →+ Test K E :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)
def scale (g : ℝ) : Test K A →+ Test K A := Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)
def discount (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)

/-- Sum of window fees, before multiplication by `κ`. -/
def fee [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp <| Multiset.mapAddMonoidHom fun ch => ch.1.fee
def All (p : Win K A → Prop) (t : Test K A)  := ∀ w D h, (.win w D, h) ∈ t → p w

/-- Only taps -/
abbrev Taps : Test K A → Prop := All fun _ => False

/-- Integral (trivial denominators) with no requested discount -/
abbrev Pure : Test K A → Prop := All fun w => w.d = 1 ∧ w.tau = 0

/-- No denominators outside `s` -/
abbrev Covered (s : Finset <| FinPlace K) : Test K A → Prop :=
  All fun w => ∀ v ∉ s , v.abv w.d = 1

omit [NumberField K] in
@[simp] theorem pull_run {f } (hf : E.Local A f) (c : Cmd K A) h :
    (run c h).pull hf = run (c.pull hf) h := by simp [run, pull]
@[simp] theorem fee_run [Finite X] (c : Cmd K A) h :
    (run c h).fee = c.fee := by simp [run, fee]

variable (t t' : Test K A)
section
omit [NumberField K]
@[elab_as_elim] theorem induct {p : Test .. → Prop} (t : Test K A)
    (zero : p 0) (run : ∀ c h, p <| run c h) (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  induction t using Multiset.induction_on with
  | empty => assumption
  | cons ch t ih => exact add _ _ (run ..) ih

@[elab_as_elim] theorem induct2 {p : Test .. → Prop} (t : Test K A)
    (zero : p 0) (tap : ∀ x h, p <| tap x h) (win : ∀ x D h, p <| win x D h)
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  refine induct t zero ?_ add
  rintro (x|w) h
  exact tap ..
  exact win ..

@[simp] theorem scale_run g (c : Cmd K A) h :
    (run c h).scale g = run c (g*h) := by simp [run, scale]
@[simp] theorem discount_run κ (c : Cmd K A) h :
    (run c h).discount κ = run c (h - κ*c.discount) := by simp [run, discount]
@[simp] theorem scale_one : t.scale 1 = t := by
  induction t using induct <;> simp_all

theorem pull_scale {f } (hf : E.Local A f) g :
    (t.scale g).pull hf = (t.pull hf).scale g := by
  induction t using induct <;> simp_all

variable (p : Win K A → Prop)
@[simp] theorem all_zero : All p 0 := by simp [All]
@[simp] theorem all_tap c h : (tap c h).All p := by simp [All, tap, run]
@[simp] theorem all_win w D h : (win w D h).All p ↔ p w := by
  simp [All, win, run]
  use fun e => e _ _ _ rfl rfl rfl
  rintro a _ _ _ rfl _ _; assumption
@[simp] theorem all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by simp [All, or_imp, forall_and]
@[simp] theorem all_sum {ι } s (f : ι → Test ..) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem all_scale g : (t.scale g).All p ↔ t.All p := by
  induction t using induct2 <;> simp_all
variable {t}
theorem Taps.pure (ht : t.Taps) : t.Pure := fun _ _ _ h => (ht _ _ _ h).elim
theorem Pure.discount (ht : t.Pure) κ : t.discount κ = t := by
  induction t using induct2 <;> simp_all
end

variable {t}
theorem Pure.covered (ht : t.Pure) s : t.Covered s := by
  intro w D h hmem v _
  simp [(ht w D h hmem).1]

theorem Taps.fee [Finite X] (ht : t.Taps) : t.fee = 0 := by
  induction t using induct2 <;> simp_all
end Test
end OAI.NumberTheory.Beal.WindowPrice
