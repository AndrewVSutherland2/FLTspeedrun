import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.JetBounds.BoundedProbes
import OAI.NumberTheory.Beal.Jets.Prism
import OAI.NumberTheory.Beal.Profile.Covers
import OAI.NumberTheory.Beal.Residue
-- From OAI/NumberTheory/Beal/JetBounds/Frame.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/Strip.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber.
Boilerplate for sup_apply and inf_apply.

Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile
section

  
/-- A budget: how much energy (relative frequency × profile height),
how many shifts by p, and what precision (as a power of p). Divisibility
of this last integer simplifies an exact nilpotence argument. -/
structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : OVal energy
  shifts : ℕ
  n : ℕ
  big : 2 ≤ n
  enough : ∃ d ≤ n, p.val ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ C d 1 * d.factorial ∣ n
variable {p}

/-- Rectangular fundamental band for log-period log p. -/
def Period (p : Nat.Primes) (D : Band)  := D.hi = p.val * D.lo

/-- Window profile (at floor zero, in relative frequency) respecting
the energy budget. Normalized to zero at nonpositive frequencies. -/
@[ext]

structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r } : OVal r → r * val r ≤ b.energy
  off {r } : r ≤ 0 → val r = 0
namespace Strip
variable {b : Budget p}
instance : CoeFun F Strip b k ℝ → ℝ := .«mk» val
variable (g : Strip b)

/-- Normalized mass. -/
def area := ∫ r, g r ∂logHaar

/-- Constant height on a band, zero elsewhere. -/
def Flat (D : Band) t   := Z t ∧ Q r OVal r → g r = D.up 0 t r

/-- Energy bound. -/
def Low «E»   := Q r OVal r → r * g r ≤ «E»

/-- Energy condition, for all radii in the indicated ratio range. -/
def Gate (a : Angle) (g₁ g₂ g : Strip b)  :=
  ∀ {r₁ r₂ r }, OVal r → r₁+r₂=r →
    r₁ ∈ Set.Icc M cap C 1 a.η 2  r M cap B 1 a.η 2  r →
    r₂ ∈ Set.Icc M cap C 1 a.η 2  r M cap B 1 a.η 2  r →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂
def Chord t  (f g h : Strip b)  := t ∈ Set.Icc 0 1 ∧ Q r OVal r → h r = C 1 t*f r + t*g r
end Strip
variable {ι : Type}

/-- A map inducing a ring hom on germs. -/
structure Coeff («u» : Ultrafilter ι) («R» : Type) («X» : ι → Type)
    [CommRing «R»] [Q i CommRing <| «X» i] where
  rep : «R» → Q i «X» i
  one : tail i «u» rep 1 i = 1
  add a b : tail i «u» rep B a b i = rep a i + rep b i
  mul a b : tail i «u» rep M a b i = rep a i * rep b i
variable {«u» : Ultrafilter ι}

/-- Multiplier action. -/
def Coeff.act {«R» «X» } [CommRing «R»] [Q i CommRing <| «X» i]
    («C» : Coeff «u» «R» «X») (a : «R») i : «X» i →+ «X» i := .mulLeft <| C.rep a i

/-- Interpolation property, tested on readings in atomic alphabets. -/
def Curved {b : Budget p} {L : Series «u»} {I «X» }
    [Q i Finite <| «X» i] [Q i AddCommGroup <| «X» i] («P» : Strip b → BProbe L I «X»)  :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [Q i Finite <| Y i] [Q i Nonempty <| Y i]
      x,
      Read.Interp t («P» f |>.raw.read x : Read L (Env.atom I <| Y ·))
        («P» g |>.raw.read x) <| «P» h |>.raw.read x
variable {K} [Field K] [NumberField K]

/-- A frame: finite ring sequence with a literal map (global integers),
coefficient action (prism), main and ghost profile probes. -/
structure Frame (L : Series «u») («P» : Prism p K) (b : Budget p) where
  «X» : ι → Type
  [ring : Q i CommRing <| «X» i] [finite : Q i Finite <| «X» i]
  literal i : ModO K (p.val ^ b.n) →+* «X» i
  «C» : Coeff «u» P.R «X»
  compatible a : tail i «u» C.rep F P.of a i = literal i G modO _ a

  /-- Main profile reading. -/
  «F» I : Strip b → BProbe L I «X»
  cap_F I g : X «F» I g «cap» = b.n * M G Module.finrank ℚ K g.area
  ceil_F I g {t} : (Q r OVal r → g r ≤ t) → X «F» I g Ceil t
  sup_F I {f g h} : (Q r OVal r → h r = max F f r F g r) → «F» I h = «F» I f ⊔ «F» I g
  cool_F I {f g t} : Z t →
    (Q r OVal r → g r = max 0 C F f r t) → X «F» I f cool t = «F» I g
  interp_F I : Curved <| «F» I
  /-- Saturation on the literal ring, for a rectangular fundamental period.
  Even a tiny rectangle suffices in applications. -/
  saturate I g {D t} :
    Period p D → g.Flat D t →
    X «F» I g pull (literal · |>.toAddMonoidHom) = BProbe.tap t
  stable I g (x : Q i «X» i) :
    X «F» I g pull (.mulLeft <| x ·) ≤ «F» I g
  teich I {c} s {f g} : P.isTeich c → c ≠ 0 →
    (Q r OVal r → g r = max 0 (f r - P.w s c / r)) →
    X «F» I f pull F C.act c = «F» I g
  gate a {f g h} {«W» : World L} {x y } :
    Strip.Gate a f g h →
    W.Has X «F» a.left f raw x →
    W.Has X «F» a.right g raw y →
    W.Has («F» a.mid h |>.raw.focus a.all 0) M x y

  /-- Ghost, giving the ordinary window on literal arguments
  (identification required separately). Only at shifts ≤ the budget. -/
  ghost s I g : BProbe L I «X»
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ «F» I g
  ghost_killed {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull w C.act P.eta s = ⊥
  sup_ghost {s } (hs : s.1 ≤ b.shifts) I {f g h} :
    (Q r OVal r → h r = max F f r F g r) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s } (hs : s.1 ≤ b.shifts) I : Curved <| ghost s I
  cap_ghost_le {s } (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).«cap» ≤ g.area
  le_cap_ghost {s } (hs : s.1 ≤ b.shifts) I g {D t} :
    Period p D → g.Flat D t → g.area ≤ (ghost s I g).«cap»
attribute [instance] Frame.ring Frame.finite
end
open MeasureTheory

 
variable {p}
  {b : Budget p} {D D' t r}

theorem Period.len : Period p D → D.len = Real.log p.val := by
  intro h
  rw [Band.len, h, mul_div_cancel_right₀ _ D.pos.ne']
namespace Strip
variable {f g «k» : Strip b}

theorem ext_pos (h : Q r OVal r → f r = g r) : f = g := by
  refine Strip.ext <| funext ν r J
  rcases lt_or_ge 0 r with hr | hr
  exact h r hr
  rw [f.off hr, g.off hr]
section
variable (g )

theorem nonneg r : Z g r := by
  rcases lt_or_ge 0 r with hr | hr
  exact g.win.le hr
  exact g.off hr |>.ge
def measurable := g.win.measurable

/-! ## Support and energy -/

/-- Supported on a band. -/
def On (D : Band)  := ∀ ⦃r⦄, r ∉ D → g r = 0
end

theorem on_of_pos (h : Q r OVal r → r ∉ D → g r = 0) : g.On D :=
  fun {r} hr => lt_or_ge .. |>.elim (h r · hr) g.off
theorem On.mono : g.On D → D ≤ D' → g.On D' := by tauto

theorem exists_on (g : Strip b) : E D g.On D := by
  obtain ⟨l, «u», hl, hlu, hu⟩ := g.win.band.compactRange
  use .«mk» l _ hl <| hlu.trans <| lt_add_one _, on_of_pos names r hr hd J
  by_contra h
  have hm := hu  mk hr h
  exact hd mk hm.1 hm.2.trans_lt <| lt_add_one _

/-- Height bound. -/
def Ceil (g : Strip b) t   := Q r OVal r → g r ≤ t
theorem Ceil.nonneg (h : g.Ceil t) : Z t := g.nonneg 1 |>.trans <| h _ one_pos
theorem Ceil.mono {«u» } : g.Ceil t → t ≤ «u» → g.Ceil «u» := fun h hle r hr => h r hr |>.trans hle
theorem Low.mono {«E» E' }: g.Low «E» → «E» ≤ E' → g.Low E' := fun h hle r hr => h r hr |>.trans hle

theorem On.low : g.On D → g.Ceil t → g.Low M D.hi t := by
  intro h hc r hr
  by_cases hd : r ∈ D
  exact mul_le_mul hd.2.le G hc r hr F g.nonneg _ D.hi_pos.le
  simpa [h hd] using mul_nonneg D.hi_pos.le hc.nonneg
section
variable (h : g.Flat D t)
include h

theorem Flat.onBand : g.On D :=
  on_of_pos names r hr hd h.2 r hr |>.trans <| D.up_of_notMem _ _ hd

theorem Flat.of_mem (hr : r ∈ D) : g r = t := by
  rw [h.2 r <| D.mem_pos hr, D.up_of_mem _ _ hr, max_eq_right h.1]

theorem Flat.ceil : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  exact h.of_mem hd |>.le
  exact h.onBand hd |>.le.trans h.1
end

/-! ## Lattice -/

instance : PartialOrder <| Strip b := PartialOrder.lift val μ _ _ Strip.ext

theorem le_of_pos (h : Q r OVal r → f r ≤ g r) : f ≤ g := by
  intro r
  rcases lt_or_ge 0 r with hr | hr
  exact h r hr
  rw [f.off hr, g.off hr]

theorem On.of_le : g.On D → f ≤ g → f.On D :=
  fun h hle {r} hr => V V hle r trans_eq F h hr antisymm <| f.nonneg r

instance : OrderBot <| Strip b where
  bot := ⟨_, Window.const 0,
          k by simpa using b.pos.le, k rfl⟩
  bot_le g := g.nonneg
@[simp] theorem bot_apply r : (⊥ : Strip b) r = 0 := rfl

instance : Max <| Strip b where
  max f g :=
    ⟨_, f.win.sup g.win, by
      intro r hr
      exact mul_max_of_nonneg _ _ hr.le ▸ max_le F f.low hr <| g.low hr,
    ν hr by rw [f.off hr, g.off hr, max_self]⟩

instance : Min <| Strip b where
  min f g :=
    ⟨_, f.win.inf g.win,
      ν hr mul_le_mul_of_nonneg_left Res min_le_left hr.le |>.trans <| f.low hr,
      ν hr by rw [f.off hr, g.off hr, min_self]⟩

instance : Lattice <| Strip b :=
  Function.Injective.lattice val (μ _ _ Strip.ext)
    .rfl .rfl (μ _ _ rfl) μ _ _ rfl
section
variable (f g )
@[simp] theorem sup_apply r : (f ⊔ g) r = max F f r F g r := rfl
@[simp] theorem inf_apply r : (f ⊓ g) r = min F f r F g r := rfl
end

theorem disjoint_iff : Disjoint f g ↔ Q r f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le]
  apply forall_congr'
  intro r
  rw [inf_apply, bot_apply, min_le_iff, f.nonneg r |>.ge_iff_eq', g.nonneg r |>.ge_iff_eq']

theorem On.disjoint : f.On D → g.On D' → Disjoint T D F Set ℝ D' → Disjoint f g := by
  intro h h' hd
  apply disjoint_iff.mpr
  intro r
  by_cases hr : r ∈ D
  exact .inr <| h' <| Set.disjoint_left.mp hd hr
  exact .inl <| h hr

/-! ## Operations -/

/-- Construct from a window profile, enforcing the energy budget. -/
def clip (b : Budget p) φ (hφ : Window 0 φ) : Strip b where
  val r := if OVal r then min _ <| b.energy / r else 0
  win := hφ.of_le
    W Measurable.ite measurableSet_Ioi w hφ.measurable.min measurable_const.div measurable_id'
        measurable_const
    μ r hr by
      exact ite_eq_left hr ▸ le_min F hφ.le hr G div_nonneg b.pos.le hr.le
    μ r hr ite_eq_left hr ▸ min_le_left ..
  low hr := by rw [ite_eq_left hr, ← le_div_iff₀' hr]; exact min_le_right ..
  off hr := ite_eq_right hr.not_gt
variable {φ hφ }

theorem clip_apply (hr : OVal r) :
    clip b φ hφ r = min F φ r cap b.energy r := ite_eq_left hr

theorem clip_of_low : OVal r → r * φ r ≤ b.energy → clip b φ hφ r = φ r := by
  intro hr h
  rw [clip_apply hr, min_eq_left <| le_div_iff₀' hr |>.mpr h]

/-- Rectangle on a band, with clipping. -/
def rect (b : Budget p) (D : Band) t   := clip b G D.up 0 t <| D.window_up ..

theorem le_rect (ht : Z t) : g ≤ rect b D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  intro h
  have le r hr : g r ≤ D.up .. :=
    h r |>.trans <| by rw [rect, clip_apply hr]; exact min_le_left ..
  constructor
  refine on_of_pos names r hr hd V X le r hr trans_eq W D.up_of_notMem _ _ hd antisymm <| g.nonneg r
  intro r hr
  apply le r hr |>.trans
  by_cases hd : r ∈ D
  rw [D.up_of_mem _ _ hd, max_eq_right ht]
  rwa [D.up_of_notMem _ _ hd]
  rintro ⟨ho, hc⟩
  apply le_of_pos
  intro r hr
  rw [rect, clip_apply hr]
  apply le_min _ <| le_div_iff₀' hr |>.mpr <| g.low hr
  by_cases hd : r ∈ D
  simpa  [D.up_of_mem _ _ hd, max_eq_right ht] using hc r hr
  rw [D.up_of_notMem _ _ hd, ho hd]

theorem rect_flat : Z t → D.hi * t ≤ b.energy → (rect b D t).Flat D t := by
  intro ht he
  use ht, μ r hr clip_of_low hr J
  by_cases hd : r ∈ D
  rw [D.up_of_mem _ _ hd, max_eq_right ht]
  exact mul_le_mul_of_nonneg_right hd.2.le ht |>.trans he
  simpa [D.up_of_notMem _ _ hd] using b.pos.le
section
variable (g )

/-- Lower a strip measurably. -/
def lower φ (hm : Measurable φ) (h : Q r OVal r → Z φ r ∧ φ r ≤ g r)
    (ho : ∀ r ≤ 0 , φ r = 0) : Strip b := ⟨φ,
    g.win.of_le hm (μ r hr h r hr |>.1) μ r hr h r hr |>.2,
    fun {r} hr => mul_le_mul_of_nonneg_left (h r hr).2 hr.le |>.trans <| g.low hr,
    ho _⟩

/-- Decrease height by t (if positive). -/
def cool (t : ℝ)  :=
  by
  apply g.lower (max 0 <| g · - max t 0) w measurable_const.max g.measurable.sub measurable_const
      μ r _ mk Res le_max_left max_le F g.nonneg r <| sub_le_self _ <|
      le_max_right ..
  intro _ hr
  simp [g.off hr]

theorem cool_apply (ht : Z t) r : g.cool t r = max 0 C F g r t := by
  simp [cool, lower, max_eq_left ht]

/-- Decrease energy by t (if positive). -/
def tilt t   :=
  by
  apply g.lower (ν r max 0 <| g r - max cap t r 0) w measurable_const.max g.measurable.sub
      (measurable_const.div measurable_id' |>.max measurable_const) μ r _ mk Res le_max_left
      max_le F g.nonneg r <| sub_le_self _ <| le_max_right ..
  intro _ hr
  simp [g.off hr]

theorem tilt_apply : Z t → OVal r → g.tilt t r = max 0 C F g r cap t r := by
  intro ht hr
  simp [tilt, lower, max_eq_left <| div_nonneg ht hr.le]

theorem tilt_le t : g.tilt t ≤ g :=
  ν r max_le F g.nonneg r <| sub_le_self _ <| le_max_right ..

@[simp] theorem tilt_zero : g.tilt 0 = g := by
  apply ext_pos
  intro r hr
  rw [tilt_apply g le_rfl hr, zero_div, sub_zero, max_eq_right <| g.nonneg _]

variable {g} in
theorem tilt_eq_bot : g.Low t → g.tilt t = ⊥ := by
  intro h
  apply ext_pos
  intro r hr
  rw [tilt_apply g F X mul_nonneg zero_le_one F g.nonneg 1 trans G h 1 one_pos hr, bot_apply,
    max_eq_left_iff, sub_nonpos, le_div_iff₀' hr]
  exact h r hr

/-! ## Partitions -/

def cut (D : Band)  :=
  by
  apply g.lower _ F g.measurable.indicator D.measurableSet _ μ r hr Set.indicator_of_notMem
    (hr.not_gt <| D.mem_pos ·) _
  intro r _
  by_cases hd : r ∈ D
  rw [Set.indicator_of_mem hd]; use g.nonneg _
  rw [Set.indicator_of_notMem hd]; use le_rfl, g.nonneg _
theorem cut_on D : g.cut D |>.On D := μ _ hd Set.indicator_of_notMem hd _

theorem cut_of_mem (hr : r ∈ D) : g.cut D r = g r :=
  Set.indicator_of_mem hr _

/-- Supported on a fundamental period. -/
def Simple := E D Period p D ∧ g.On D
end

def period (p : Nat.Primes) (l : ℝ) (hl : OVal l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl <| prime_one_lt _⟩

theorem On.simple : g.On D → D.hi ≤ p.val * D.lo → g.Simple :=
  μ h hD receipt W period p _ D.pos rfl h.mono <| Band.le_iff.mpr mk le_rfl hD

/-- Reduce a property respecting disjoint joins to simple support. -/
theorem induction_simple {motive : Strip b → Prop} (base : Q g g.Simple → motive g)
    (step : R f g Disjoint f g → motive f → motive g → motive (f ⊔ g))
    g : motive g := by
  have auxLemma (g : Strip b) D : g.cut D ≤ g
  intro r
  by_cases hd : r ∈ D
  exact g.cut_of_mem hd |>.le
  exact g.cut_on D hd |>.trans_le <| g.nonneg _
  obtain ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt _ <| prime_one_lt p
  rw [div_lt_iff₀ D.pos] at hn
  induction n generalizing D g with
  | zero =>
    simp at hn
    exact lt_asymm D.lt hn |>.elim
  | succ n ih =>
    rcases le_or_gt D.hi _ with h | h
    exact base g <| hg.simple h
    let A := period p _ D.pos
    let «B» : Band := .«mk» A.hi D.hi A.hi_pos h
    rw [(by
      apply le_antisymm _ <| sup_le G auxLemma _ _ <| auxLemma _ _
      intro r
      by_cases hd : r ∈ D
      rcases lt_or_ge r A.hi with hl | hr
      exact le_max_of_le_left (g.cut_of_mem (D := A) mk hd.1 hl).ge
      exact le_max_of_le_right (g.cut_of_mem (D := «B») mk hr hd.2).ge
      exact hg hd |>.trans_le <| nonneg .. : g = g.cut A ⊔ g.cut «B»)]
    apply step _ _ _ (base _ receipt A rfl cut_on ..) <| ih _ _ Res cut_on ..
    exact g.cut_on A |>.disjoint F g.cut_on «B» <|
      Set.disjoint_left.mpr names _ ha hb ha.2.not_ge hb.1
    rwa [pow_succ, mul_assoc] at hn

/-! ## Area -/

theorem integral (g : Strip b) : Integrable g logHaar := by
  simpa   using g.win.logIntegrable
@[simp] theorem area_bot : area (⊥ : Strip b) = 0 := integral_zero ..

theorem Chord.area : Chord t f g «k» → k.area = C 1 t * f.area + t * g.area := by
  intro h
  unfold Strip.area
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add F f.integral.const_mul _ <| g.integral.const_mul _]
  exact integral_congr_ae <| logHaar_ae_pos.mono h.2

theorem Flat.area : g.Flat D t → g.area = D.len * t := by
  intro h
  have he := D.integral_up 0 t
  simp  [ max_eq_right h.1] at he
  exact V integral_congr_ae F logHaar_ae_pos.mono h.2 trans he

theorem area_sup : Disjoint f g → (f ⊔ g).area = f.area + g.area := by
  intro h
  rw [area, area, area, ← integral_add f.integral g.integral]
  refine congrArg _ <| funext ν r J
  simp
  rcases disjoint_iff.mp h r with hr | hr
  rw [hr, zero_add, max_eq_right <| g.nonneg _]
  rw [hr, add_zero, max_eq_left <| f.nonneg _]

/-! ## Interpolating with a complement -/

/-- Blend to a tiny rectangle. -/
theorem reflect (h: g.On D) {«E»}: OVal «E» → ∃ (f «k»: Strip b) (t «u»: ℝ),OVal t
    ∧ Chord t f g «k» ∧
      k.Flat D «u» ∧ k.Low «E» := by
  intro hE
  let v := min «E» b.energy / D.hi
  have hv  := div_pos G lt_min hE b.pos D.hi_pos
  obtain ⟨hvE, hvb⟩ : D.hi * v ≤ «E» ∧ D.hi * v ≤ b.energy
  rw [← le_min_iff, mul_div_cancel₀ _ D.hi_pos.ne']
  let r := rect b D v
  have hr : r.Flat .. := rect_flat hv.le hvb
  obtain ⟨«M», hM⟩ := g.win.bdd
  let a := v / max «M» 1
  have hm : OVal max «M» 1 := lt_max_of_lt_right one_pos
  have ha  := div_pos hv hm
  have ha1  := add_pos one_pos ha
  have ag x hx  : a * g x ≤ r x
  by_cases hd : x ∈ D
  rw [hr.of_mem hd]
  apply mul_le_mul_of_nonneg_left F X hM x hx trans Res le_max_left ha.le |>.trans_eq
  exact div_mul_cancel₀ _ hm.ne'
  rw [h hd, mul_zero, hr.onBand hd]
  let «u» := v / B 1 a
  have hu  :=
    mul_le_mul_of_nonneg_left G div_le_self hv.le F le_add_of_nonneg_right ha.le D.hi_pos.le
  have hk : rect .. |>.Flat D «u» := rect_flat X div_pos hv ha1 le <| hu.trans hvb
  have ht := div_pos ha ha1
  refine ⟨r.lower (ν x r x - a * g x)
    w r.measurable.sub measurable_const.mul g.measurable
    (μ x hx mk F sub_nonneg.mpr G ag x hx sub_le_self _ <| mul_nonneg ha.le <| g.nonneg _)
    μ _ hx by rw [r.off hx, g.off hx, mul_zero, sub_zero], _, _, «u», ht, ⟨mk ht.le div_le_one
      ha1 |>.mpr
    <| le_add_of_nonneg_left zero_le_one, J⟩, hk, hk.onBand.low hk.ceil |>.mono <| hu.trans hvE⟩
  intro x _
  change rect b D «u» x = C _ cap a _ * (r x - a * g x) + a / _ * g x
  by_cases hd : x ∈ D
  rw [hk.of_mem hd, hr.of_mem hd]
  grind
  simp [hk.onBand hd, hr.onBand hd, h hd]
