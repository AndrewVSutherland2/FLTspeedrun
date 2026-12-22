module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Cone

import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Cone.Entropy

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal
/- Use the implementation directly, with the cone laws already established. -/
attribute [scoped instance 1] Cone.costs

namespace ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- An ultralimit laboratory for the reading calculus. -/
structure Series (u : Ultrafilter ι) where
  lab : ι → PriceModel

/-!
# Validity of devices

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

/-- Device hypotheses on a single laboratory with an explicit shear error. -/
structure Good {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body K X) (ε : ℝ) : Prop where
  sep : b.Sep
  taps : ∃ s, b ≤ Body.taps K s id
  /-- The involution (x,y) ↦ (x,x−y) specializes to negation at x = 0. -/
  shear :
    (b.comap Prod.fst + b.comap (fun p : X × X => p.1 - p.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε

/-- Valid device sequence: arbitrary positive tolerances attained eventually. -/
def Valid (L : Series u) {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, Good (b i) ε

/-! ### Packing valid devices -/

section
variable {κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

abbrev Series.pack (L : ι → Series v) : Series (tensor u v) := ⟨fun z => (L z.1).lab z.2⟩

variable {L : ι → Series v}
variable {X : ι → κ → Type}

end

/-! ### Contexts and raw probes -/

variable {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

/-- A context with assignment sequence `C`. -/
@[ext] structure Ctx (L : Series u) (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] where
  A : ∀ i, Env (C i)
  b : ∀ i, Body (L.lab i) (C i)
  sep : ∀ᶠ i in u, (b i).Sep

namespace Ctx

def price (Γ : Ctx L C) : Asymptotic u := Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)

@[simps]
def prod (Γ : Ctx L C) (Δ : Ctx L D) : Ctx L (fun i => C i × D i) where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd

@[simps]
def more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Ctx L C where
  A := Γ.A
  b i := Γ.b i + b i
  sep := Γ.sep.mono fun _ h => h.add_right _

@[simps]
def shift (Γ : Ctx L C) (s : ι → Plane) : Ctx L C where
  A := Γ.A
  b i := (Γ.b i).shift (s i)
  sep := Γ.sep.mono fun _ h => h.shift _

def Typed (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop := ∀ᶠ i in u, (Γ.A i).Typed I (x i)

def Local (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) (x i)

structure Ext (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, D i → C i) : Prop where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'

structure Iso (Γ : Ctx L C) (Δ : Ctx L D) (e : ∀ i, D i ≃ C i) : Prop where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i)
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)

/-- Free: adding a body in any extension doesn't change price. -/
def Free (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    (Δ.more (fun i => (b i).comap (f i))).price = Δ.price

def At (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) : Prop :=
  Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))

def Assigns (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop := Γ.Local A x ∧ Γ.At 0 x

end Ctx

structure AdditiveEnv {X : Type} [AddCommGroup X] (A : Env X) : Prop where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')

/-- Raw probe, sector-independent. The port space `X` and auxiliary
seed space `Y` are both sequences of finite abelian groups. One body on
(port × seed), satisfying the validity axioms; no parsing into
generator probes needed. -/
structure Raw (L : Series u) (X : ι → Type) [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)] [grp : ∀ i, AddCommGroup (Y i)]
  B : ∀ i, Env (Y i)
  addB : ∀ i, AdditiveEnv (B i)
  b : ∀ i, Body (L.lab i) (X i × Y i)
  valid : Valid L b

attribute [instance] Raw.fin Raw.grp

section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem valid_sep {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) : ∀ᶠ i in u, (b i).Sep :=
  (h _ one_pos).mono fun _ g => g.sep

theorem Raw.sep (P : Raw L X) : ∀ᶠ i in u, (P.b i).Sep := valid_sep P.valid

/-- Seed context: attach on port zero. -/
@[simps]
def Raw.seed (P : Raw L X) : Ctx L P.Y where
  A := P.B
  b i := (P.b i).comap fun y => (0, y)
  sep := P.sep.mono fun _ h => h.comap (fun _ _ e => congrArg Prod.snd e)

namespace Ctx

/-- Attach a probe on a value (with no sector typing requirement). -/
@[simps]
def att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Ctx L (fun i => C i × P.Y i) where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2))
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    have h : ((P.b i).comap (fun p => (x i p.1, p.2))).Encodes Prod.snd :=
      (hp.encodes_comap _).mono fun _ _ e => (Prod.mk.inj e).2
    exact ((hg.encodes_comap _).add_right _).pair (h.add_left _)

/-- Increment on attaching. -/
def inc (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Asymptotic u :=
  (Γ.att P x).price - Γ.price - P.seed.price

/-- Supply: universal vanishing of the increment. -/
def Supplies (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    Δ.inc P (fun i d => x i (f i d)) = 0

/-- Occurrence: a strengthening of supply with an actual seed witness in
the context. -/
def Occurs (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∃ y : ∀ i, C i → P.Y i, Γ.Local P.B y ∧
    Γ.Free (fun i => (P.b i).comap fun c => (x i c, y i c))

end Ctx

namespace Raw

variable {κ : Type} {v : Ultrafilter κ}

/-- Pack. -/
abbrev pack (u : Ultrafilter ι) {L : ι → Series v} {X : ι → κ → Type}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)] (P : ∀ i, Raw (L i) (X i)) :
    Raw (Series.pack u L) (fun z => X z.1 z.2) where
  Y z := (P z.1).Y z.2
  B z := (P z.1).B z.2
  addB z := (P z.1).addB z.2
  b z := (P z.1).b z.2
  valid ε hε := (Eventually.of_forall fun i => (P i).valid ε hε :
    ∀ᶠ i in u, ∀ᶠ j in v, Good ((P i).b j) ε)

end Raw

end

variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

namespace Ctx

/-! ### Extension and isomorphism -/

theorem ext_refl (Γ : Ctx L C) : Γ.Ext Γ (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun _ => ⟨0, by simp⟩⟩

theorem Ext.trans (h : Γ.Ext Δ f) {g : ∀ i, E i → D i} (k : Δ.Ext Θ g) :
    Γ.Ext Θ (fun i c => f i (g i c)) where
  local' := by filter_upwards [h.local', k.local'] with i hi ki using hi.comp ki
  more := by
    filter_upwards [h.more, k.more] with i hi ki
    obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := ki
    exact ⟨b.comap (g i) + c, by rw [hc, hb, Body.comap_add, Body.comap_comap, add_assoc]; rfl⟩

theorem Iso.symm (h : Γ.Iso Δ e) : Δ.Iso Γ (fun i => (e i).symm) where
  env := h.env.mono fun _ hi => hi.symm
  body := by
    filter_upwards [h.body] with i hi
    simp [hi]

theorem Iso.ext (h : Γ.Iso Δ e) : Γ.Ext Δ (fun i => e i) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by rw [add_zero]; exact hi⟩⟩

theorem prod_ext_left (Γ : Ctx L C) (Δ : Ctx L D) : Γ.Ext (Γ.prod Δ) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst, Eventually.of_forall fun _ => ⟨_, rfl⟩⟩

theorem prod_ext_right (Γ : Ctx L C) (Δ : Ctx L D) : Δ.Ext (Γ.prod Δ) (fun _ => Prod.snd) :=
  ⟨Eventually.of_forall fun _ => Env.local_snd,
    Eventually.of_forall fun _ => ⟨_, (add_comm _ _)⟩⟩

theorem iso_swap (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).Iso (Δ.prod Γ) (fun _ => Equiv.prodComm ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_comm
  body := Eventually.of_forall fun _ => by
    simp only [prod_b, Body.comap_add, Body.comap_comap]
    exact add_comm ..

theorem more_ext (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Γ.Ext (Γ.more b) (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun i => ⟨b i, by simp⟩⟩

/-! ### Shifting -/

@[simp] theorem shift_zero (Γ : Ctx L C) : Γ.shift 0 = Γ := Ctx.ext rfl (funext fun _ => by simp)

theorem shift_shift (Γ : Ctx L C) (s t : ι → Plane) : (Γ.shift s).shift t = Γ.shift (s+t) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem Ext.shift (h : Γ.Ext Δ f) (s : ι → Plane) : (Γ.shift s).Ext (Δ.shift s) f where
  local' := h.local'
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    exact ⟨b.shift (s i), by simp [hb]⟩

/-! ### Typing -/

theorem Typed.ext (h : Γ.Typed I x) (k : Γ.Ext Δ f) : Δ.Typed I (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.ext (h : Γ.Local A x) (k : Γ.Ext Δ f) : Δ.Local A (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem local_const (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, X i) :
    Γ.Local A (fun i _ => x i) := Eventually.of_forall fun _ _ _ _ _ => Env.rel_refl

/-! ### Price -/

/-- Invariance under an eventual isomorphism. -/
theorem Iso.price (h : Γ.Iso Δ e) : Δ.price = Γ.price := by
  apply Asymptotic.mk_congr
  filter_upwards [h.env, h.body, Γ.sep] with i hi hb hs
  rw [hb]
  exact Costs.cost_iso hi hs

theorem price_prod (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).price = Γ.price + Δ.price := by
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep] with i hg hd using Costs.cost_prod _ _ hg hd

theorem price_shift (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price = Γ.price + Asymptotic.mk u (fun i => (Γ.A i).drift (s i)) := by
  unfold price
  rw [← Asymptotic.mk_add]
  exact Asymptotic.mk_congr (Γ.sep.mono fun _ h => Costs.cost_shift _ h _)

end Ctx

/-! ### Drift -/

section

variable (K : PriceModel)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

include K

theorem drift_prod (A : Env X) (B : Env Y) (a : Plane) :
    (A.prod B).drift a = A.drift a + B.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod, Costs.drift K, Costs.drift K, Costs.drift K]
  exact Fintype.sum_sum_type (fun x : R.ι ⊕ S.ι => (Sum.elim R.tag S.tag x).dot a *
    Real.log (Nat.card (Sum.elim R.α S.α x)))

theorem drift_atom (I : Sector) (a : Plane) :
    (Env.atom I X).drift a = I.dot a * Real.log (Nat.card X) := by
  rw [← Rows.env_atom, Costs.drift K]
  simp [Rows.drift, Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)

end

/-! ### Free bodies and temperature tests -/

theorem tap_pi {κ : Type} [Fintype κ] (K : PriceModel)
    {X : Type} [Finite X] {Y : κ → Type} (a : Plane) (f : X → ∀ j, Y j) :
    Body.tap K a f = ∑ j, Body.tap K a (fun x => f x j) := by
  unfold Body.tap
  rw [← Body.view_join]
  refine congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun b x y => ?_)
  exact ⟨fun h j e => congrFun (h e) j, fun h e => funext fun j => h j e⟩

theorem env_i_exists (A : ∀ i, Env (X i)) : ∃ I : ι → Sector, ∀ i, (A i).Typed (I i) id :=
  Classical.axiomOfChoice fun i => (A i).typed_exists

namespace Ctx

variable {b c : ∀ i, Body (L.lab i) (C i)}

theorem price_congr {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i = Δ.b i) :
    Γ.price = Δ.price := Asymptotic.mk_congr <| h.mono fun _ hi => by simp only [e,hi]

theorem more_more (Γ : Ctx L C) (b c : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).more c = Γ.more (fun i => b i + c i) := Ctx.ext rfl (funext fun _ => add_assoc ..)

theorem shift_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (s : ι → Plane) :
    (Γ.more b).shift s = (Γ.shift s).more (fun i => (b i).shift (s i)) :=
  Ctx.ext rfl (funext fun _ => Body.add_shift ..)

theorem Free.ext (h : Γ.Free b) (k : Γ.Ext Δ f) : Δ.Free (fun i => (b i).comap (f i)) := by
  intro E _ _ Θ g k'
  simpa only [Body.comap_comap, Function.comp_def] using h (k.trans k')

theorem Free.price (h : Γ.Free b) : (Γ.more b).price = Γ.price := by
  simpa only [Body.comap_id] using h (ext_refl Γ)

theorem free_zero (Γ : Ctx L C) : Γ.Free (fun _ => 0) := by
  exact fun D _ _ Δ f e => price_congr rfl (Eventually.of_forall fun _ => by simp)

theorem At.ext (h : Γ.At s x) (k : Γ.Ext Δ f) : Δ.At s (fun i d => x i (f i d)) := by
  unfold At at *
  simpa only [Body.comap_tap, Function.comp_def] using h.ext k

theorem Assigns.ext (h : Γ.Assigns A x) (k : Γ.Ext Δ f) : Δ.Assigns A (fun i d => x i (f i d)) :=
  ⟨h.1.ext k, h.2.ext k⟩

theorem at_const (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, X i) : Γ.At s (fun i _ => x i) := by
  simpa only [At,Body.tap_const] using free_zero Γ

theorem price_mono {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i ≤ Δ.b i) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ.sep, Δ.sep] with i hi hg hd
  rw [e]
  exact Costs.cost_mono _ hg hd hi

theorem price_le_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Γ.price ≤ (Γ.more b).price :=
  price_mono rfl (Eventually.of_forall fun _ => Body.le_add ..)

theorem Free.mono (h : Γ.Free b) (k : ∀ᶠ i in u, c i ≤ b i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine le_antisymm (le_trans ?_ (h e).le) (price_le_more ..)
  exact price_mono rfl (k.mono fun _ hi => add_le_add le_rfl (Body.comap_mono hi _))

theorem Free.congr (h : Γ.Free b) (k : ∀ᶠ i in u, b i = c i) : Γ.Free c :=
  h.mono (k.mono fun _ hi => hi.ge)

theorem free_add : Γ.Free (fun i => b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  refine ⟨fun h => ⟨h.mono (.of_forall fun _ => Body.le_add ..),
    h.mono (.of_forall fun _ => le_add_of_nonneg_left (Body.nonneg _))⟩, ?_⟩
  rintro ⟨h, k⟩ D _ _ Δ f e
  have eq := k (e.trans (Δ.more_ext (fun i => (b i).comap (f i))))
  simpa only [Body.comap_add, more_more, id_eq] using eq.trans (h e)

theorem free_sum {κ : Type*} {p : Finset κ} {b : κ → ∀ i, Body (L.lab i) (C i)} :
    Γ.Free (fun i => ∑ j ∈ p, b j i) ↔ ∀ j ∈ p, Γ.Free (b j) := by
  classical
  induction p using Finset.induction with
  | empty => simp [free_zero]
  | @insert j p hj ih => simp [hj, free_add, ih]

private theorem free_shift_imp (h : (Γ.shift s).Free (fun i => (b i).shift (s i))) : Γ.Free b := by
  intro D _ _ Δ f e
  have eq := h (e.shift s)
  simp only [Body.comap_shift, ← shift_more, price_shift, more_A] at eq
  exact add_right_cancel eq

theorem free_shift : (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  refine ⟨free_shift_imp, fun h => free_shift_imp (s := -s) ?_⟩
  simpa [shift_shift]

theorem at_shift : (Γ.shift t).At s x ↔ Γ.At (s-t) x := by simp [At, ← free_shift (Γ := Γ) (s := t)]

theorem At.of_factors (hx : Γ.At s x) (h : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    Γ.At s y := Free.mono hx <| h.mono fun _ hi => Body.tap_mono _ _ hi

theorem At.map (hx : Γ.At s x) (f : ∀ i, X i → Y i) : Γ.At s (fun i c => f i (x i c)) :=
  hx.of_factors (Eventually.of_forall fun _ _ _ h => congrArg _ h)

theorem At.pair (hx : Γ.At s x) (hy : Γ.At s y) : Γ.At s (fun i c => (x i c, y i c)) := by
  simpa only [At, Body.tap_pair, free_add] using And.intro hx hy

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type} {x : ∀ i, C i → ∀ j, X j i} :
    Γ.At s x ↔ ∀ j, Γ.At s (fun i c => x i c j) := by
  let := Fintype.ofFinite κ
  simp_rw [At, tap_pi _ _ (x _)]
  simp_all [free_sum]

theorem free_taps_of_at (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) {T : ι → Finset Plane}
    (h : ∀ᶠ i in u, ∀ r ∈ I i, ∀ a ∈ T i, temp r a ≤ temp r (s i)) :
    Γ.Free (fun i => Body.taps (L.lab i) (T i) (x i)) := by
  intro D _ _ Δ f e
  let y i := x i ∘ f i
  let b i := Body.tap (L.lab i) (s i) (y i)
  simp only [Body.comap_taps]
  refine le_antisymm (le_trans ?_ (Free.price (hx.ext e)).le) (price_le_more ..)
  let c i := Body.taps (L.lab i) (T i) (y i)
  refine (price_mono (Γ := Δ.more c) (Δ := (Δ.more b).more c) rfl
    (.of_forall fun _ => add_le_add (Body.le_add ..) le_rfl)).trans_eq ?_
  apply Asymptotic.mk_congr
  filter_upwards [(Δ.more b).sep, hi, h, e.local'] with i hd hi h he
  apply Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
  · change Δ.b i + b i + Body.taps _ _ (y i) ≤ _
    simp [b, add_assoc]
  · simpa using h

theorem At.cool_typed (hx : Γ.At s x) {I : ι → Sector} (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i))
    (h : ∀ᶠ i in u, ∀ r ∈ I i, temp r (t i) ≤ temp r (s i)) : Γ.At t x := by
  have k := free_taps_of_at hx hi (T := fun i => {t i}) <| h.mono fun i hi => by
    simpa using hi
  simpa only [At, Body.taps_singleton] using k

theorem At.cool_on (hx : Γ.At s x) (hi : Γ.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) : Γ.At t x :=
  hx.cool_typed (I := fun _ => I) hi h

theorem At.cool (hx : Γ.At s x) (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) : Γ.At t x := by
  obtain ⟨I,hi⟩ := env_i_exists Γ.A
  exact hx.cool_typed (Eventually.of_forall fun i => (hi i).post (x i))
    (h.mono fun _ hi r _ => hi r)

theorem at_body (h : ∀ᶠ i in u, Γ.b i + Body.tap (L.lab i) (s i) (x i) ≤ Γ.b i) : Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm (price_mono rfl ?_) (price_le_more ..)
  filter_upwards [h, e.more] with i hi hm
  obtain ⟨b,hb⟩ := hm
  rw [more_b,hb,add_right_comm,← Body.comap_add]
  exact add_le_add (Body.comap_mono hi _) le_rfl

theorem exists_at (Γ : Ctx L C) : ∃ t : ι → ℝ, Γ.At (fun i => up (t i)) (fun _ => id) := by
  classical
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  let t i := if hs : (Γ.b i).Sep then (Costs.free_low hs (I i)).choose else 0
  refine ⟨t, fun D _ _ Δ f e => ?_⟩
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd hm he
  obtain ⟨c,hc⟩ := hm
  rw [add_comm] at hc
  rw [hc] at hd
  rw [more_A,more_b,hc,Body.comap_tap,Function.id_comp, ← Body.taps_singleton]
  apply (Costs.free_low hg (I i)).choose_spec ((hI i).comp he) _ hd
  simp [t,hg]

end Ctx

end ProbeCalculus
end OAI.NumberTheory.Beal
