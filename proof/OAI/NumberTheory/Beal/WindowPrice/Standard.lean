module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.WindowPrice.Test

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.SectorTap.Interpolation

@[expose] public noncomputable section

/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone

/-- An oracle telling the total price for any test. -/
structure TestPrice (K : Type) [Field K] where
  cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : ℝ

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

/-- Affine expressions in prices. -/
inductive Aff : (TestPrice K → ℝ) → Prop where
  | const (c : ℝ) : Aff (fun _ => c)
  | cost {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
      Aff (fun b => b.cost t)
  | add {f g} : Aff f → Aff g → Aff (fun b => f b + g b)
  | const_mul (c : ℝ) {f} : Aff f → Aff (fun b => c * f b)

/-- The oracle can be simulated (for affine inequalities) by the specified
family of oracles. Transfer an inequality by supplying its two
affine derivations, for example `h.le (.cost t) (.add (.cost t') (.const c))`
for an estimate with additive slack `c`. -/
structure Transfer (b : TestPrice K) {ι : Sort*} (c : ι → TestPrice K) : Prop where
  le {f g} : Aff f → Aff g → (∀ i, f (c i) ≤ g (c i)) → f b ≤ g b

variable {f g : TestPrice K → ℝ}

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

theorem Aff.sum {ι : Type*} (s : Finset ι) {f : TestPrice K → ι → ℝ}
    (hf : ∀ i ∈ s, Aff (fun b => f b i)) : Aff (fun b => ∑ i ∈ s, f b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Aff.const (K:=K) 0)
  | insert i s h ih =>
    simpa [Finset.sum_insert h] using (hf i (by simp)).add (ih fun j hj => hf _ (by simp [hj]))

variable {ι : Sort*} {c : ι → TestPrice K}

theorem Transfer.eq (h : Transfer b c) (hf : Aff f) (hg : Aff g)
    (he : ∀ i, f (c i) = g (c i)) : f b = g b :=
  le_antisymm (h.le hf hg fun i => (he i).le) (h.le hg hf fun i => (he i).ge)

theorem transfer_of_eq (i : ι) (e : b = c i) : Transfer b c := ⟨fun _ _ h => e.symm ▸ h i⟩

theorem Transfer.trans {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (h' : ∀ i, Transfer (c i) d) : Transfer b d :=
  ⟨fun hf hg e => h.le hf hg fun i => (h' i).le hf hg e⟩

theorem Transfer.reindex {ι' : Sort*} {d : ι' → TestPrice K} (h : Transfer b c)
    (g : ι → ι') (he : ∀ i, c i = d (g i)) : Transfer b d :=
  h.trans fun i => transfer_of_eq (g i) (he i)

/-- Agreement on all windowless tests. -/
def SameTaps (b b' : TestPrice K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}, t.Taps →
    b.cost t = b'.cost t

end TestPrice

end OAI.NumberTheory.Beal.WindowPrice

namespace OAI.NumberTheory.Beal

open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
variable {X : Type} {A : Env X}

/-- Top correction before division by frequency. -/
def Win.slope (w : Win K A) (v : FinPlace K) (κ : ℝ) : ℝ := κ * (- Real.log (v.abv w.d))

@[simp] theorem Win.slope_zero (w : Win K A) : w.slope v 0 = 0 := by simp [slope]

@[simp] theorem Win.slope_one {w : Win K A} (h : w.d = 1) : w.slope v κ = 0 := by simp [slope, h]

variable [Finite X] [Nonempty X]

def Tap.read (t : Tap K A) (h : ℝ) : Read L.series (fun _ => A) := .tapMod t.cut h t.m t.x

/-- Ask with slope `s`, i.e. top `h+s/r` at frequency `r`, clipped at zero.
No other correction; does *not* use the denominator. -/
def Win.read (w : Win K A) (D : Band) (h s : ℝ) : Read L.series (fun _ => A) :=
  (L.view w.cut Shape.id 0 (D.lid 0 h s)).read (fun j x => L.glob j (w.x x))

@[simp] def Cmd.read : Cmd K A → ℝ → Read L.series (fun _ => A)
  | .tap t, h => t.read L h
  | .win w D, h => w.read L D h (w.slope v κ)

def Test.read (t : Test K A) : Read L.series (fun _ => A) :=
  (t.map (fun ch => ch.1.read L ch.2)).sup

namespace Test

@[simp] theorem read_zero : read L (0 : Test K A) = ⊥ := by simp [read]

@[simp] theorem read_add (t t' : Test K A) : read L (t+t') = t.read L ⊔ t'.read L := by
  simp [read, Multiset.sup_add]

@[simp] theorem read_run (c : Cmd K A) (h : ℝ) : (run c h).read L = c.read L h := by
  simp [read, run]

theorem read_tap (t : Tap K A) (h : ℝ) : (tap t h).read L = t.read L h := by simp

theorem read_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).read L = w.read L D h (w.slope v κ) := by simp

@[simp] theorem read_sum {ι : Type*} (s : Finset ι) (t : ι → Test K A) :
    read L (∑ i ∈ s, t i) = s.sup (fun i => (t i).read L) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end Test
end WindowPrice

/-- Charge for a test according to the cost of the corresponding reading.
We apply `st` here; we'll show later that these costs are standard. -/
def ScaledModel.testPrice : WindowPrice.TestPrice K where
  cost t := Asymptotic.st (t.read L).cost

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {L} {W : World L.series} {x : W.Val (fun _ => X)}

theorem Tap.sees_read {t : Tap K A} {h : ℝ} :
    W.Sees (t.read L h) x ↔ W.Assigns (fun _ => A) x ∧
      W.HasTapMod t.cut h t.m (fun j ω => t.x (x j ω)) := World.sees_tapMod t.typed

omit [Finite X] [Nonempty X] in
theorem Win.glob_typed (w : Win K A) : ∀ᶠ j in L.U, A.Typed w.cut.I (fun y => L.glob j (w.x y)) :=
  Eventually.of_forall fun _ => w.typed.post _

theorem Win.sees_read {w : Win K A} {D : Band} {h s : ℝ} :
    W.Sees (w.read L D h s) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W w.cut (D.lid 0 h s) (fun j ω => w.x (x j ω)) := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right fun hx =>
    ⟨fun hh => ⟨hx.typed (Eventually.of_forall fun _ => w.typed), hx.zero.map _, hh⟩, (·.has)⟩

namespace Win

variable (L) [L.WindowLaws]
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

theorem read_mono_band (le : D ≤ E) (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L E h' s' := by
  refine Probe.read_mono w.glob_typed <| L.view_mono (D.window_lid ..).toRadial
    (E.window_lid ..).toRadial fun r hr => ?_
  by_cases hd : r ∈ D
  · simpa [D.lid_of_mem _ _ _ hd, E.lid_of_mem _ _ _ (le hd)] using max_le_max_left _ (ht _ hd)
  · simpa [D.lid_of_notMem _ _ _ hd] using (E.window_lid ..).le hr

theorem read_mono_top (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) : w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_band L le_rfl ht

theorem read_mono (hh : h ≤ h') (hs : s ≤ s') : w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_top L fun _ hr =>
    add_le_add hh (div_le_div_of_nonneg_right hs (D.mem_pos hr).le)

theorem read_le_exact {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tapMod w.cut d 0 w.x := by
  refine Read.le_iff.mpr fun W x h => ?_
  obtain ⟨ha, he⟩ := (World.sees_tapMod w.typed).mp h
  refine sees_read.mpr ⟨ha, .of_exact he (D.window_lid ..).toRadial fun r _ => ?_⟩
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact le_max_left ..

theorem read_le_tap_top {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tap (up d) (fun _ => w.x) :=
  (w.read_le_exact L ht).trans (Read.tapMod_le_tap w.typed)

theorem read_le_tap (hs : s ≤ 0) : w.read L D h s ≤ Read.tap (up h) (fun _ => w.x) :=
  w.read_le_tap_top L fun _ hr =>
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

theorem read_bot (ht : ∀ r ∈ D, h + s/r ≤ 0) : w.read L D h s = ⊥ :=
  le_bot_iff.mp <| by simpa using w.read_le_tap_top L ht

theorem read_bot_of_nonpos (hh : h ≤ 0) (hs : s ≤ 0) : w.read L D h s = ⊥ :=
  w.read_bot L fun _ hr =>
    add_nonpos hh (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

@[simp] theorem read_zero : w.read L D 0 0 = ⊥ := w.read_bot_of_nonpos L le_rfl le_rfl

open MeasureTheory

/-- Capacity bound. Excess height is bounded by `a + b/r` over this band. -/
theorem read_ub_excess {a b : ℝ} (h₀ : ∀ r ∈ D, 0 ≤ a + b/r)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + (a + b/r)) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * a + b * D.width))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := D.window_lid ..
  have hi : Integrable (fun r => max (f r - g r) 0) logHaar := by
    simpa using! (hf.logIntegrable.sub hg.logIntegrable).sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hi, Shape.card_id, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [show D.len * a + b * D.width = ∫ r, D.lid 0 a b r - 0 ∂logHaar by
    rw [D.integral_lid _ _ _ h₀, sub_zero]]
  refine integral_mono hi (D.window_lid ..).logIntegrable fun r => ?_
  by_cases hr : r ∈ D
  · simp only [f, g, sub_zero, D.lid_of_mem _ _ _ hr]
    -- Taking the positive part preserves the one-sided excess bound.
    refine max_le (sub_le_iff_le_add'.mpr (max_le ?_ ?_)) (le_max_left ..)
    · exact add_nonneg (le_max_left ..) (le_max_left ..)
    · exact (ht r hr).trans (add_le_add (le_max_right ..) (le_max_right ..))
  · simp [f, g, D.lid_of_notMem _ _ _ hr]

theorem read_ub_top {a : ℝ} (ha : 0 ≤ a) (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + a) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * D.len * a)) := by
  rw [mul_assoc, ← add_zero (D.len * a), ← zero_mul D.width]
  exact w.read_ub_excess L (by simpa using fun _ _ => ha) (by simpa)

theorem read_ub (hh : h' ≤ h) :
    (w.read L D h s).UB (w.read L D h' s)
      (Asymptotic.const L.U (w.cut.J.mass * D.len * (h-h'))) :=
  w.read_ub_top L (sub_nonneg.mpr hh) (fun _ _ => by
    rw [add_right_comm h', add_sub_cancel])

theorem read_ub_bot (hh : 0 ≤ h) (hs : 0 ≤ s) :
    (w.read L D h s).UB ⊥
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * h + s * D.width))) := by
  rw [← w.read_zero L (D := D)]
  exact w.read_ub_excess L (fun _ hr => add_nonneg hh (div_nonneg hs (D.mem_pos hr).le)) (by simp)

theorem interp_read_top {t H S : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ r ∈ D, H + S/r ≤ (1-t) * (h + s/r) + t * (h' + s'/r)) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') (w.read L D H S) := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht ?_ w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  · simp only [D.lid_of_mem _ _ _ hr]
    have ht' := sub_nonneg.mpr ht.2
    refine max_le (by have := ht.1; positivity) ((hle r hr).trans ?_)
    have := ht.1
    gcongr <;> exact le_max_right ..
  · simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (w.read L D h s) (w.read L D h' s) (w.read L D H s) :=
  w.interp_read_top L ht fun _ _ => (add_le_add_left hle _).trans_eq (by
    rw [mul_add, mul_add, add_add_add_comm, ← add_mul, sub_add_cancel, one_mul])

end Win

variable (L)

theorem Tap.read_mono (t : Tap K A) {h h' : ℝ} (hh : h ≤ h') : t.read L h ≤ t.read L h' :=
  Read.tapMod_mono t.typed hh

theorem Tap.read_bot (t : Tap K A) {h : ℝ} (hh : h ≤ 0) : t.read L h = ⊥ :=
  Read.tapMod_nonpos t.typed hh

@[simp] theorem Tap.read_zero (t : Tap K A) : t.read L 0 = ⊥ := t.read_bot L le_rfl

theorem Tap.read_le_tap (t : Tap K A) (h : ℝ) : t.read L h ≤ Read.tap (up h) (fun _ => t.x) :=
  Read.tapMod_le_tap t.typed

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X} (hf : E.Local A f)

theorem Tap.read_pull (t : Tap K A) (h : ℝ) :
    (t.pull hf).read L h = (t.read L h).comap (fun _ => f) := (Read.comap_tapMod hf t.typed).symm

theorem Win.read_pull (w : Win K A) (D : Band) (h s : ℝ) :
    (w.pull hf).read L D h s = (w.read L D h s).comap (fun _ => f) :=
  (Read.comap_read (.of_forall fun _ => hf) w.glob_typed _).symm

theorem Cmd.read_pull (c : Cmd K A) (h : ℝ) :
    (c.pull hf).read L h = (c.read L h).comap (fun _ => f) := by
  cases c with
  | tap t => exact t.read_pull ..
  | win w D => exact w.read_pull ..

theorem Test.read_pull (t : Test K A) : (t.pull hf).read L = (t.read L).comap (fun _ => f) := by
  induction t using Test.induct with
  | zero => rw [map_zero, read_zero, read_zero, Read.comap_bot (.of_forall fun _ => hf)]
  | run => rw [pull_run, read_run, read_run, Cmd.read_pull]
  | add a b ha hb =>
    rw [map_add, read_add, ha, hb, read_add, Read.comap_sup (.of_forall fun _ => hf)]

theorem Tap.interp_read (x : Tap K A) {t h h' H : ℝ} (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (x.read L h) (x.read L h') (x.read L H) :=
  (Read.interp_tapMod x.typed rfl).mono le_rfl le_rfl (x.read_mono L hle)


theorem Cmd.interp_read [L.WindowLaws] (c : Cmd K A) {t h h' H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') : Read.Interp t (c.read L h) (c.read L h') (c.read L H) := by
  cases c with
  | tap x => exact x.interp_read L hle
  | win w D => exact w.interp_read L ht hle

/-- A uniform bound over all labs at a given place and temperature. -/
theorem Test.exists_ub (t : Test K A) (v : FinPlace K) (κ : ℝ) :
    ∃ c, ∀ (L : ScaledModel v κ) [L.WindowLaws], (t.read L).UB ⊥ (Asymptotic.const L.U c) := by
  induction t using Test.induct2 with
  | zero => exact ⟨0, fun L _ => by simp [Read.ub_refl]⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c+d, fun L _ => by simpa using (hc L).sup (hd L)⟩
  | tap x h =>
    refine ⟨x.cut.I.width (fun _ => max h 0) * Real.log (Set.range x.x).ncard, fun L _ => ?_⟩
    rw [read_tap]
    refine Read.UB.mono ?_ (x.read_le_tap L h) le_rfl
    simpa [Asymptotic.mk_const] using Read.tap_ub (A := fun _ => A) (L := L.series) (up h) 0
      (.of_forall fun _ => x.typed)
  | win w D h =>
    refine ⟨w.cut.J.mass * (D.len * max h 0 + max (w.slope v κ) 0 * D.width), fun L _ => ?_⟩
    rw [read_win]
    exact (w.read_ub_bot L (le_max_right h _) (le_max_right (w.slope v κ) _)).mono
      (w.read_mono L (le_max_left ..) (le_max_left ..)) le_rfl

end WindowPrice

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Test prices really are the cost of the reading. -/
theorem const_testPrice (t : Test K A) :
    Asymptotic.const L.U (L.testPrice.cost t) = (t.read L).cost := by
  obtain ⟨c, hc⟩ := t.exists_ub v κ
  exact Asymptotic.const_st_of_nonneg (b := c) (t.read L).cost_nonneg (by simpa using (hc L).cost)

theorem testPrice_le {t t' : Test K A} (h : t.read L ≤ t'.read L) :
    L.testPrice.cost t ≤ L.testPrice.cost t' := by
  rw [← Asymptotic.const_le (u := L.U), const_testPrice, const_testPrice]
  exact Read.cost_mono h

omit [L.WindowLaws] in
theorem testPrice_congr {t t' : Test K A} (h : t.read L = t'.read L) :
    L.testPrice.cost t = L.testPrice.cost t' := congrArg (fun r => Asymptotic.st (Read.cost r)) h

theorem testPrice_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    L.testPrice.cost t ≤ L.testPrice.cost t' + c := by
  rw [← Asymptotic.const_le (u := L.U), map_add, const_testPrice, const_testPrice]
  exact h.cost

end ScaledModel

end OAI.NumberTheory.Beal
