-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.PriceModel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K]
section
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha : OVal a)
include hv ha in
theorem ultraPow : IsNonarchimedean (v · ^ a) := μ x y Real.rpow_max F v.nonneg _
  F v.nonneg _ ha.le ▸ Real.rpow_le_rpow F v.nonneg _ Res hv ha.le

/-- Real power of an ultrametric absolute value. -/
def powAbs  : AbsoluteValue K ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow F v.nonneg _ <| v.nonneg _]
  nonneg' x := Real.rpow_nonneg F v.nonneg _ _
  eq_zero' x := Real.rpow_eq_zero F v.nonneg _ ha.ne' |>.trans v.eq_zero
  add_le' x y := ultraPow v hv ha .. |>.trans <| max_le
    F le_add_of_nonneg_right G Real.rpow_nonneg F v.nonneg _ _
    <| le_add_of_nonneg_left <| Real.rpow_nonneg F v.nonneg _ _

theorem powAbs_apply x : powAbs v hv ha x = v x ^ a := rfl
theorem powAbs_ultra : IsNonarchimedean <| powAbs v hv ha := ultraPow v hv ha
end

theorem soft_scale {I } [Fintype I] «w» (f : I → WithBot ℝ) {a } (ha : OVal a) :
    scaleBot a G soft «w» f = soft M a «w» (scaleBot a <| f ·) := by
  by_cases hw : «w» = 0
  rw [hw, mul_zero, soft_zero, soft_zero]
  exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ F scaleBot_mono ha.le rfl
  simp only [soft, ite_eq_right hw, ite_eq_right <| mul_ne_zero ha.ne' hw, scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ ha.ne']

open scoped RealInnerProductSpace in
theorem width_scale [DecidableEq Plane] s {g } (hg : Z g) :
    Flat.width (s.image (g • ·)) = g * Flat.width s := by
  by_cases hs : s.Nonempty
  rw [Flat.width, dite_eq_left <| hs.image _, Flat.width, dite_eq_left hs, mul_left_comm g,
    ← MeasureTheory.integral_const_mul g]
  simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hg]
  simp [Flat.width, hs]

def priceScale {v : AbsoluteValue K ℝ} («P» : PlanePrice v) {g : ℝ} (hg : OVal g) :
    PlanePrice <| powAbs v P.ultra <| inv_pos.mpr hg where
  val L «T» := scaleBot g⁻¹ <| P.val (L.map (g • ·)) «T»
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L «M» «T» U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c «T» := by
    rw [P.val_smul, powAbs_apply, scaleBot_add]
    rcases v.nonneg c |>.eq_or_lt with hx | hx
    simp [← hx, Real.zero_rpow V inv_pos.mpr hg ne']
    simp only [logBot, ite_eq_right hx.ne', ite_eq_right X Real.rpow_pos_of_pos hx _ ne',
      Real.log_rpow hx, scaleBot_coe]
  mono_kernel hf hi h := by
    apply scaleBot_mono <| inv_nonneg.mpr hg.le
    apply P.mono_kernel _ _ h
    simpa   using hf.map _
    intro i
    apply (Real.rpow_le_rpow_iff F v.nonneg _ zero_le_one <| inv_pos.mpr hg).mp
    simpa  [powAbs_apply] using hi i
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {«X» I} _ _ {s L «T»} hs hL hT := by
    classical
    rw [P.direct F hs.image _ _, soft_scale _ _ <| inv_pos.mpr hg,
      width_scale _ hg.le, inv_mul_cancel_left₀ hg.ne']
    intro a ha i j x y hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact hT b hb i j x y <| hr b rfl
    simpa   using Set.image_mono hL

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : OVal g)
/-- Use bigger units for both valuation and price. -/
def scale  : PriceAt K where
  av := powAbs p.av p.ultra _
  price := priceScale p.price hg
  onto x hx := by
    obtain ⟨«u», hu⟩ := p.onto _ <| Real.rpow_pos_of_pos hx g
    use «u»
    rw [powAbs_apply, hu, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hg.ne', Real.rpow_one]

theorem scale_av x :
    V p.scale hg av x = p.av x ^ g⁻¹ := powAbs_apply _ p.ultra F inv_pos.mpr hg x

variable {«X»} [Finite «X»] (L) («T» : «X» → K)
theorem scale_real : (p.scale hg).price.real L «T» = g⁻¹ * p.price.real (L.map (g • ·)) «T» := by
  simp  [FlexPrice.real, scale, priceScale]
  cases p.price.val _ «T» <;> simp [scaleBot_coe]
