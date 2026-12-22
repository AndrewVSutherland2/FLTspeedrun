module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor.Flat

/-- Closed slope interval of positive length. -/
@[ext] structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Sector

variable {I J : Sector}

instance : Inhabited Sector := ⟨⟨0,1,zero_lt_one⟩⟩

instance : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh

theorem mem_iff {s : ℝ} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl

instance : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Sector ℝ := ⟨Iff.rfl⟩

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le

@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := ⟨le_rfl,I.lt.le⟩
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := ⟨I.lt.le,le_rfl⟩

instance : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
  le_sup_left _ _ := le_iff.mpr ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := le_iff.mpr ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ hi hj := by simp_all [le_iff]

@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl

end Sector

/-- The vertical line. -/
def up (h : ℝ) : Plane := PiLp.single 2 1 h

/-- Temperature in direction (s, 1). -/
def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1

/-- Highest temperature (zero if no sites). -/
def topTemp (S : Finset Plane) (s : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (temp s) else 0

/-- Slope measure (probability measure on the line). -/
def slopeVol : Measure ℝ :=
  (Cap.μ.withDensity (fun g => ENNReal.ofReal (widthFactor * g 1))).map
    fun g => g 0 / g 1

def Sector.mass (I : Sector) : ℝ := slopeVol.real I

def Sector.width (I : Sector) (f : ℝ → ℝ) : ℝ := ∫ s in (I : Set ℝ), f s ∂slopeVol

/-- Sectorial width of a finite set of sites. -/
def Sector.w (I : Sector) (S : Finset Plane) : ℝ := I.width (topTemp S)

def Sector.dot (I : Sector) (a : Plane) : ℝ := I.width (fun s => temp s a)

variable (s h k c : ℝ) (a b : Plane)

@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]

@[simp] theorem up_zero : up 0 = 0 := by simp [up]

theorem up_add : up (h+k) = up h + up k := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_neg : up (-h) = -up h := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]
theorem up_mul (c h : ℝ) : up (c*h) = c • up h := by
  ext i; simp [up, PiLp.single_apply]

@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by
  simp [temp, add_mul, add_add_add_comm]
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by
  simp [temp, add_comm]
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by
  simp [temp, mul_assoc, mul_add]

end OAI.NumberTheory.Beal.Cone
end

public noncomputable section

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link mean width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory Filter Topology OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

variable {S T : Finset Plane} {a : Plane}

@[fun_prop] theorem continuous_temp (a : Plane) : Continuous (fun s => temp s a) := by
  unfold temp; fun_prop

@[fun_prop] theorem continuous_topTemp (S : Finset Plane) : Continuous (topTemp S) := by
  by_cases h : S.Nonempty
  · unfold topTemp; simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun a s => temp s a) h fun _ _ => continuous_temp _
  · unfold topTemp; simp only [dite_eq_right h]; exact continuous_const

@[simp] theorem topTemp_singleton (a s) : topTemp {a} s = temp s a := by simp [topTemp]

theorem topTemp_insert (h : S.Nonempty) (a s) :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left (Finset.insert_nonempty ..),
    dite_eq_left h, Finset.sup'_insert h]

@[simp] theorem topTemp_pair (a b s) : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert (Finset.singleton_nonempty _), topTemp_singleton]

theorem le_topTemp (ha : a ∈ S) (s) : temp s a ≤ topTemp S s := by
  rw [topTemp, dite_eq_left (show S.Nonempty from ⟨a, ha⟩)]
  exact Finset.le_sup' (temp s) ha

theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) : topTemp S s ≤ c := by
  rw [topTemp, dite_eq_left h]
  exact Finset.sup'_le _ _ hc

theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) (s) : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s

private def half (S : Finset Plane) : Plane → ℝ :=
  ({g : Plane | 0 < g 1} : Set Plane).indicator (Cap.support S)

private lemma wt_top (S : Finset Plane) (g : Plane) :
    (ENNReal.ofReal (widthFactor * g 1)).toReal * topTemp S (g 0 / g 1) =
      widthFactor * half S g := by
  have hw := widthFactor_pos
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  · rename_i hg
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, Cap.support, topTemp]
    congr 1
    split
    · rw [Finset.mul₀_sup' hg.le]
      congr 1
      ext a
      rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      field_simp
    · simp
  · rename_i hg
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hg))]
    simp

private lemma half_integrable (S) : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator (measurableSet_lt measurable_const (by fun_prop))

theorem integrable_topTemp (S : Finset Plane) : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _

private lemma integral_half (S) :
    (∫ s, topTemp S s ∂slopeVol) = widthFactor * ∫ g, half S g ∂Cap.μ := by
  have h (c : ℝ) : ∫⁻ s, ENNReal.ofReal (c * topTemp S s) ∂slopeVol =
      ∫⁻ g, ENNReal.ofReal (c * (widthFactor * half S g)) ∂Cap.μ := by
    rw [slopeVol, lintegral_map (by fun_prop) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun g => ?_
    rw [← wt_top, mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    rfl
  have h1 := h 1
  have h2 := h (-1)
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [← integral_const_mul,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_topTemp S),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((half_integrable S).const_mul _),
    h1, h2]

private lemma half_add (S) : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  filter_upwards [Cap.projection_ae (show up 1 ≠ 0 by simp [up])] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g := by
    simp [Cap.support, Finset.sup'_image]
  simp [up, PiLp.inner_apply] at hg
  rcases lt_or_gt_of_ne hg with hg|hg <;> simp [half, Set.indicator, hg, hg.not_gt, h]

theorem width_eq_integral_add (S) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      (∫ s, topTemp S s ∂slopeVol) + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.width, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ :=
    Cap.preserving (LinearIsometryEquiv.neg ℝ)
  let T := S.image (-·)
  have i : Integrable (fun g => half T (-g)) Cap.μ :=
    m.integrable_comp_of_integrable (half_integrable T)
  rw [← m.integral_comp measurableEmbedding_neg (half T), ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae (half_add S)).symm

lemma integrable_temp (a : Plane) : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp {a}).congr (.of_forall (topTemp_singleton a))

lemma integral_abs_temp (a : Plane) : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) (integrable_topTemp _)]
  simp

instance : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp (up 1)
  simp only [temp_up] at h
  simp [up, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma integrable_slope_sub (u : ℝ) : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg, add_comm] using integrable_temp !₂[-1,u]

lemma integral_abs_sub (u : ℝ) : ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  rw [EuclideanSpace.norm_eq] at e
  simpa [temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two] using e

private lemma normDeriv (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    exact (mul_div_mul_left _ _ two_ne_zero).symm

private lemma cdf_aux (u : ℝ) {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) : slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound (x : ℝ) : √(1+u^2) + k*(x-u) ≤ √(1+x^2) := by
    let f := B.indicator (fun _ => 2*(x-u))
    have i : Integrable f slopeVol := (integrable_const _).indicator m
    have e : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol := by
      rw [integral_sub i (integrable_const _), integral_indicator m]
      simp [k, sub_mul, mul_assoc, mul_left_comm]

    have j : Integrable (fun s => f s - (x-u)) slopeVol := i.sub (integrable_const _)
    rw [e, ← integral_abs_sub, ← integral_abs_sub, ← integral_add (integrable_slope_sub u).abs j]
    refine integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs ?_
    intro s
    change |u-s| + (f s - (x-u)) ≤ |x-s|
    -- On B use the affine lower bound x − s. Off B use s − x.
    by_cases hs : s ∈ B
    · have hu : s ≤ u := hi hs
      rw [show f s = 2 * (x-u) from Set.indicator_of_mem hs _, two_mul,
        add_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hu), add_comm, sub_add_sub_cancel]
      exact le_abs_self _
    · have hu : u ≤ s := le_of_not_gt fun h => hs (lo h)
      rw [show f s = 0 from Set.indicator_of_notMem hs _, abs_of_nonpos (sub_nonpos.mpr hu),
        zero_sub, ← neg_add, add_comm, sub_add_sub_cancel]
      exact neg_le_abs _
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u := .of_forall fun x => by
    have e := bound x
    rw [mul_sub, ← add_sub_assoc, add_sub_right_comm] at e
    exact le_sub_iff_add_le.mpr e
  have e := h.hasDerivAt_eq_zero ((normDeriv u).sub ((hasDerivAt_id' u).const_mul k))
  rw [mul_one, sub_eq_zero] at e
  rw [e]
  unfold k
  rw [add_comm, sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]

theorem slopeVol_Icc {l h : ℝ} (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff (Set.Iio_subset_Iic_iff.mpr le) measurableSet_Iio,
    cdf_aux h measurableSet_Iic Set.Iio_subset_Iic_self (le_refl _),
    cdf_aux l measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self]
  rw [← sub_div, add_sub_add_left_eq_sub]

instance : NullSingletonClass slopeVol where
  measure_singleton x := by simpa [measureReal_eq_zero_iff] using slopeVol_Icc (le_refl x)

namespace Sector

theorem mass_eq (I : Sector) : I.mass = (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le

theorem mass_mvt (I : Sector) : ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d (x : ℝ) : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x := by
    have sq : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
    convert! (hasDerivAt_id' x).fun_div (normDeriv x) (by positivity) using 1
    field_simp
    rw [sq]; grobner
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  refine ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  rw [mass_eq, ← (eq_div_iff (sub_ne_zero.mpr I.lt.ne')).mp he]
  rw [one_div, ← div_eq_inv_mul, div_div, mul_comm]

lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  exact div_le_self (sub_nonneg.mpr I.lt.le) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))))

lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one

end Sector

/-! ### Working directly with sector widths -/

namespace Sector

variable {I J : Sector}

lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc

lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left (h ▸ I.lt.le),
    max_eq_right (h ▸ J.lt.le), h]
  rw [← add_div, add_comm (_ - _), sub_add_sub_cancel]

variable {f g : ℝ → ℝ}

lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h

lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f := setIntegral_nonneg I.measurableSet h

lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by fun_prop)
    (hg : Continuous g := by fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h

variable (I)

@[simp] lemma width_const (c : ℝ) : I.width (fun _ => c) = I.mass * c := by simp [width, mass]

lemma width_add (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma width_sub (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]; exact integral_Icc_eq_integral_Ioc

lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left (h ▸ I.lt.le), max_eq_right (h ▸ J.lt.le), h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma dot_add (a b : Plane) : I.dot (a + b) = I.dot a + I.dot b := by
  simpa only [dot, temp_add] using width_add I

@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]

lemma dot_neg (a : Plane) : I.dot (-a) = -I.dot a := by simp [dot, width, integral_neg]

lemma dot_smul (c : ℝ) (a : Plane) : I.dot (c • a) = c * I.dot a := by
  simp [dot, width, integral_const_mul]

@[simp] lemma dot_up (c : ℝ) : I.dot (up c) = I.mass * c := by simp [dot]

@[simp] lemma w_singleton (a : Plane) : I.w {a} = I.dot a :=
  I.width_congr fun s _ => topTemp_singleton a s

lemma w_pair (a b : Plane) : I.w {a,b} = I.width (fun s => max (temp s a) (temp s b)) :=
  I.width_congr fun s _ => topTemp_pair a b s

lemma w_pair_sub (a b : Plane) : I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub, w_pair]
  simp [← max_sub_sub_right]

end Sector

end OAI.NumberTheory.Beal.Cone
