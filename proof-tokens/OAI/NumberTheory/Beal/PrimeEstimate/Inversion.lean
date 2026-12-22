-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Right

/-! # smoothed Perron on log scale, via Fourier inversion -/

noncomputable section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
namespace OAI.NumberTheory.Beal.PrimeEstimate
def kernel (s : ℂ)  := D s / s ^ 2
def integrand (x : ℝ) (s : ℂ)  := exp ((s-1)*x) * kernel s
lemma error_ii a b : IntervalIntegrable error volume a b :=
  by
  apply (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
  simp

def smooth (x : ℝ)  := ∫ t in 0..x, error t
lemma smooth_cont : Continuous smooth := intervalIntegral.continuous_primitive error_ii 0

variable {σ : ℝ}
def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ := (Ioi 0).indicator fun x => f x * exp (-σ*x)
lemma weight_transform f σ t : 𝓕 (weight f σ) t = lap f ⟨σ,2*π*t⟩ := by
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr 
  funext x
  simp only [weight,smul_eq_mul,Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm,← exp_add,mk_eq_add_mul_I]
  push_cast
  ring
  simp_all

lemma weight_int_error (h : 1 < σ) : Integrable <| weight error σ :=
  (integrable_indicator_iff measurableSet_Ioi).mpr <| growth_error.integrable h
lemma weight_int_one (h : 1 < σ) : Integrable <| weight (fun _ => 1) σ := (integrable_indicator_iff
  measurableSet_Ioi).mpr <| (⟨measurable_const, by simp⟩ : Growth _ 0 1).integrable <| by positivity

def u (σ : ℝ)  := weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (fun _ => 1) σ
lemma u_int (h : 1 < σ) : Integrable <| u σ :=
  (weight_int_error h).integrable_convolution _ <| weight_int_one h
lemma u_apply {x } σ (hx : 0 ≤ x) : u σ x = smooth x * exp (-σ*x) := by
  rw [u,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr 
  funext 
  simp  [ContinuousLinearMap.mul_apply', weight,indicator,mem_Ioi,mem_Ioo,sub_pos,
    ofReal_one,one_mul]
  split_ifs  <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf

lemma u_cont {x } σ (hx : 0 < x) : ContinuousAt (u σ) x :=
  ((continuous_ofReal.comp smooth_cont).continuousAt.mul <| by fun_prop).congr
    <| (eventually_ge_nhds hx).mono fun _ h => (u_apply σ h).symm

lemma line_ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  grind [zero_re, lt_irrefl]

lemma lap_one {s } (hs : 0 < s.re) : lap (fun _ => 1) s = 1/s := by
  simp only [lap, ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi <| by simp_all,
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]

lemma transform (h : 1 < σ) t : 𝓕 (u σ) t = kernel ⟨σ,2*π*t⟩ := by
  rw [u,Real.fourier_mul_convolution_eq (weight_int_error h) <| weight_int_one h,
    weight_transform,weight_transform,kernel,D_lap h,lap_one <| by positivity]
  grind

lemma norm_sq_mk x y : ‖(.mk x y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring

lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) v : ‖kernel ⟨σ,v⟩‖ ≤ 20/(σ-1) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  apply div_le_div₀ _ (D_bound h h₂) _ <| add_le_add (by nlinarith) le_rfl
  positivity
  positivity

lemma line_cont σ : Continuous fun v  => (.mk σ v : ℂ) := by
  simp  [mk_eq_add_mul_I]
  fun_prop

lemma kernel_cont (h : 1 < σ) : Continuous fun v => kernel ⟨σ,v⟩ := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hs : 0 < (.mk σ v : ℂ).re := zero_lt_one.trans h
  exact ((D_diff hs <| F_ne h).continuousAt.div (continuousAt_id.pow _)
    <| pow_ne_zero _ <| line_ne hs).comp
    (line_cont σ).continuousAt

lemma kernel_int (h : 1 < σ) (h₂ : σ ≤ 2) : Integrable fun v => kernel ⟨σ,v⟩ :=
  (integrable_inv_one_add_sq.const_mul <| 20/(σ-1)).mono'
    (kernel_cont h).aestronglyMeasurable
    <| Eventually.of_forall fun v => by grind [div_eq_mul_inv, kernel_right]

lemma integrand_norm x s : ‖integrand x s‖ = Real.exp ((s.re-1)*x) * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]

lemma integrand_int (h : 1 < σ) (h₂ : σ ≤ 2) x : Integrable fun v => integrand x ⟨σ,v⟩ :=
  ((kernel_int h h₂).norm.const_mul <| Real.exp <| (σ-1)*x).mono'
    ((((line_cont σ).sub continuous_const).mul continuous_const).cexp.mul
      <| kernel_cont h).aestronglyMeasurable
    <| Eventually.of_forall fun _ => (integrand_norm ..).le

lemma inversion {x } (hx : 0 < x) (h : 1 < σ) (h₂ : σ ≤ 2) :
    (Real.exp (-x) * smooth x : ) =
      |(2*π)⁻¹| • ∫ v , integrand x ⟨σ,v⟩ := by
  rw [(by
    rw [u_apply σ hx.le, mul_left_comm, ← exp_add]
    push_cast
    ring_nf : (Real.exp _ * smooth x : ) = exp ((σ-1)*x) * u ..), ← (u_int h).fourierInv_fourier_eq
      (by
    simpa  [funext <| transform h] using (kernel_int h h₂).comp_mul_left' <| by positivity) <|
      u_cont σ hx, Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr 
  funext 
  rw [transform h,smul_eq_mul,← mul_assoc,← exp_add]
  congr 
  rw [Real.inner_apply,mk_eq_add_mul_I]
  push_cast
  ring
end OAI.NumberTheory.Beal.PrimeEstimate
