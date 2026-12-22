-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory
/-- Closed slope interval of positive length. -/
@[ext] structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Sector
variable {I J : Sector}
instance : Inhabited Sector := .mk ⟨0,1,zero_lt_one⟩
instance : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh

theorem mem_iff {s } : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl
instance : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective
instance : IsConcreteLE Sector ℝ := .mk Iff.rfl
theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le
@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := .intro le_rfl I.lt.le
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := .intro I.lt.le le_rfl
instance : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (by simp) <| lt_of_lt_of_le I.lt <| by simp⟩
  le_sup_left _ _ := le_iff.mpr <| by simp
  le_sup_right _ _ := le_iff.mpr <| by simp
  sup_le _ _ _ hi hj := by simp_all [le_iff]

@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl
end Sector

/-- The vertical line. -/
def up (h : ℝ) : Plane := PiLp.single 2 1 h

/-- Temperature in direction (s, 1). -/
def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1

/-- Highest temperature (zero if no sites). -/
def topTemp (S : Finset Plane) (s : ℝ)  :=
  if h : S.Nonempty then S.sup' h <| temp s else 0

/-- Slope measure (probability measure on the line). -/
def slopeVol : Measure ℝ :=
  ((stdGaussian Plane).withDensity fun g => ENNReal.ofReal <| Real.sqrt (2 * Real.pi) * g 1).map
    fun g => g 0 / g 1

def Sector.mass (I : Sector)  := slopeVol.real I
def Sector.width (I : Sector) (f : ℝ → ℝ)  := ∫ s in I, f s ∂slopeVol

/-- Sectorial width of a finite set of sites. -/
def Sector.w (I : Sector) (S : Finset Plane)  := I.width <| topTemp S
def Sector.dot (I : Sector) (a : Plane)  := I.width fun s => temp s a

variable (s h k c : ℝ) (a b : Plane)
@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]
@[simp] theorem up_zero : up 0 = 0 := by simp [up]
theorem up_add : up (h+k) = up h + up k := by
  ext ; simp [up, PiLp.single_apply]; grind
theorem up_neg : up (-h) = -up h := by
  ext ; simp [up, PiLp.single_apply]; grind
theorem up_sub : up (h-k) = up h - up k := by simp [sub_eq_add_neg, up_add, up_neg]
theorem up_mul c h : up (c*h) = c • up h := by
  ext ; simp [up, PiLp.single_apply]

@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by simp [temp]; ring
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by simp [temp]; ring
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by simp [temp]; ring
end OAI.NumberTheory.Beal.Cone
end

noncomputable section

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

namespace OAI.NumberTheory.Beal.Cone
open MeasureTheory ProbabilityTheory Filter Topology OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical
variable {S T : Finset Plane} {a : Plane}
@[fun_prop] theorem continuous_temp a : Continuous fun s => temp s a := by
  unfold temp; fun_prop

@[fun_prop] theorem continuous_topTemp S : Continuous <| topTemp S := by
  by_cases h : S.Nonempty
  unfold topTemp; simp  [dite_eq_left h]
  fun_prop
  unfold topTemp; simp_all [dite_eq_right, continuous_const]

@[simp] theorem topTemp_singleton a s : topTemp {a} s = temp s a := rfl
theorem topTemp_insert (h : S.Nonempty) a s :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left <| Finset.insert_nonempty ..,
    dite_eq_left h, Finset.sup'_insert h]

@[simp] theorem topTemp_pair a b s : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert <| Finset.singleton_nonempty _, topTemp_singleton]
theorem le_topTemp (ha : a ∈ S) s : temp s a ≤ topTemp S s := by grind [topTemp, Finset.le_sup']
theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) : topTemp S s ≤ c := by
  simp_all [topTemp, dite_eq_left, Finset.sup'_le]

theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) s : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s
def half (S : Finset Plane) : Plane → ℝ :=
  {g  | 0 < g 1}.indicator <| Cap.support S
lemma wt_top S (g : Plane) :
    (ENNReal.ofReal <| √(2 * Real.pi) * g 1).toReal * topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * half S g := by
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  rename_i hg
  rw [ENNReal.toReal_ofReal <| by positivity, mul_assoc, Cap.support, topTemp]
  split
  rw [Finset.mul₀_sup' hg.le]
  congr 
  ext 
  rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
  field_simp
  simp
  rename_i hg
  rw [ENNReal.ofReal_of_nonpos <| mul_nonpos_of_nonneg_of_nonpos (by positivity) <| not_lt.mp hg]
  simp

lemma half_integrable S : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator <| measurableSet_lt measurable_const <| by fun_prop
theorem integrable_topTemp S : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (by fun_prop) <| by fun_prop,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      <| .of_forall fun _ => ENNReal.ofReal_lt_top]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _

lemma integral_half S :
    ∫ s, topTemp S s ∂slopeVol = √(2 * Real.pi) * ∫ g, half S g ∂Cap.μ := by
  rw [slopeVol, integral_map (by fun_prop) <| by fun_prop,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      <| .of_forall fun _ => ENNReal.ofReal_lt_top]
  simp_rw [smul_eq_mul, wt_top, integral_const_mul]

lemma half_add S : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  filter_upwards [Cap.projection_ae <| show up 1 ≠ 0 by simp [up]] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g
  simp [Cap.support, Finset.sup'_image]
  simp [up, PiLp.inner_apply] at hg
  rcases lt_or_gt_of_ne hg with hg|hg <;> simp [half, Set.indicator, hg, hg.not_gt, h]

theorem width_eq_integral_add S :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      ∫ s, topTemp S s ∂slopeVol + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [Cap.width_eq, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ
  constructor
  fun_prop
  exact stdGaussian_map <| LinearIsometryEquiv.neg ℝ
  let T := S.image (-·)
  have i : Integrable (fun g => half ..) Cap.μ :=
    m.integrable_comp_of_integrable <| half_integrable T
  rw [← m.integral_comp measurableEmbedding_neg <| half T, ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae <| half_add S).symm

lemma integrable_temp a : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp _).congr <| .of_forall <| topTemp_singleton a
lemma integral_abs_temp a : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) <| integrable_topTemp _]
  simp

instance : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp <| up 1
  simp at h
  simp [up, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma integrable_slope_sub u : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg] using integrable_temp !₂[-1,u]

lemma integral_abs_sub u : ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  simp_all [EuclideanSpace.norm_eq, temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two]

lemma normDeriv u : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt <| by positivity using 1
    grind

lemma cdf_aux u {B } (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) : slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound x : √(1+u^2) + k*(x-u) ≤ √(1+x^2)
  let f := B.indicator fun _ => 2*(x-u)
  have j : Integrable (fun s => f s - (x-u)) slopeVol
  fun_prop
  rw [(by
    rw [integral_sub (by fun_prop) <| integrable_const _, integral_indicator m]
    simp ; ring : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol), ← integral_abs_sub, ← integral_abs_sub, ←
      integral_add (integrable_slope_sub u).abs j]
  apply integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs
  intro s
  change |u-s| + (f s - (x-u)) ≤ |x-s|
  grind [Set.subset_def, Set.mem_Iic, Set.mem_Iio, Set.indicator]
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u :=
    .of_forall fun x => by grind
  have := h.hasDerivAt_eq_zero <| (normDeriv u).sub <| (hasDerivAt_id' u).const_mul k
  grind

theorem slopeVol_Icc {l h } (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff (Set.Iio_subset_Iic_iff.mpr le) measurableSet_Iio,
    cdf_aux h measurableSet_Iic Set.Iio_subset_Iic_self <| le_refl _,
    cdf_aux l measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self]
  ring

instance : NullSingletonClass slopeVol where
  measure_singleton x := by simpa [measureReal_eq_zero_iff] using slopeVol_Icc <| le_refl x

namespace Sector
theorem mass_eq (I : Sector) : I.mass = (I.hi / √(1+I.hi^2) - I.lo / √(1+I.lo^2)) / 2 :=
  slopeVol_Icc I.lt.le
theorem mass_mvt (I : Sector) : ∃ s ∈ I, I.mass = (I.hi-I.lo)/(2*√(1+s^2)^3) := by
  have d x : HasDerivAt (fun y => y / √(1+y^2)) (1 / √(1+x^2)^3) x
  convert! (hasDerivAt_id' x).fun_div (normDeriv x) <| by positivity using 1
  grind
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ I.lt
    (fun x _ => (d x).continuousAt.continuousWithinAt) fun x _ => d x
  use s, ⟨hs.1.le, hs.2.le⟩
  rw [mass_eq, ← (eq_div_iff <| sub_ne_zero.mpr I.lt.ne').mp he]
  ring

lemma mass_pos (I : Sector) : 0 < I.mass := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

lemma mass_le_sub (I : Sector) : I.mass ≤ I.hi-I.lo := by
  obtain ⟨s, _, he⟩ := I.mass_mvt
  exact he ▸ div_le_self (sub_nonneg.mpr I.lt.le) <| one_le_mul_of_one_le_of_one_le
    (by norm_num) <| one_le_pow₀ <| Real.one_le_sqrt.mpr <| by nlinarith

lemma mass_le_one (I : Sector) : I.mass ≤ 1 := measureReal_le_one
end Sector

/-! ### Working directly with sector widths -/

namespace Sector
variable {I J : Sector}
lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
lemma isClosed (I : Sector) : IsClosed (I : Set ℝ) := isClosed_Icc
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc
lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left <| h ▸ I.lt.le,
    max_eq_right <| h ▸ J.lt.le, h]
  ring

variable {f g : ℝ → ℝ}
lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h
lemma width_nonneg (h : ∀ s ∈ I, 0 ≤ f s) : 0 ≤ I.width f := setIntegral_nonneg I.measurableSet h
lemma width_mono (h : ∀ s ∈ I, f s ≤ g s) (hf : Continuous f := by fun_prop)
    (hg : Continuous g := by fun_prop) : I.width f ≤ I.width g :=
  setIntegral_mono_on (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact) I.measurableSet h

variable (I)
@[simp] lemma width_const c : I.width (fun _ => c) = I.mass * c := by simp [width, mass]
lemma width_add (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s + g s) = I.width f + I.width g :=
  integral_add (hf.continuousOn.integrableOn_compact I.isCompact)
    <| hg.continuousOn.integrableOn_compact I.isCompact

lemma width_sub (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    <| hg.continuousOn.integrableOn_compact I.isCompact

lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]; exact integral_Icc_eq_integral_Ioc

lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left <| h ▸ I.lt.le, max_eq_right <| h ▸ J.lt.le, h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable ..) <| hf.intervalIntegrable ..]

lemma dot_add a b : I.dot (a + b) = I.dot a + I.dot b := by
  simpa  [dot] using width_add I

@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]
lemma dot_neg a : I.dot (-a) = -I.dot a := by simp [dot, width, integral_neg]
lemma dot_smul c a : I.dot (c • a) = c * I.dot a := by
  simp [dot, width, integral_const_mul]

@[simp] lemma dot_up c : I.dot (up c) = I.mass * c := by simp [dot]
@[simp] lemma w_singleton a : I.w {a} = I.dot a :=
  by
  apply I.width_congr
  simp
lemma w_pair a b : I.w {a,b} = I.width fun s => max (temp s a) <| temp s b :=
  I.width_congr fun s _ => topTemp_pair ..
lemma w_pair_sub a b : I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub, w_pair]
  simp [← max_sub_sub_right]
end Sector
end OAI.NumberTheory.Beal.Cone
