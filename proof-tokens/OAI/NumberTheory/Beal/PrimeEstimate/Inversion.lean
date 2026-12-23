-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Right

/-! # smoothed Perron on log scale, via Fourier inversion -/

noncomputable section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
namespace OAI.NumberTheory.Beal.PrimeEstimate
def kernel (s : ℂ)  := D s / s ^ 2
section
variable (x : ℝ)
def integrand (s : ℂ)  := exp M C s 1 x * kernel s
lemma error_ii a b : IntervalIntegrable error volume a b :=
  by
  apply (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
  simp

def smooth := ∫ t in 0..x, error t
end

variable {σ : ℝ}
def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ := V Ioi 0 indicator ν x f x * exp (-σ*x)

section
variable (h : 1 < σ)
include h
lemma weight_int_error : Integrable <| weight error σ :=
  V integrable_indicator_iff measurableSet_Ioi mpr <| growth_error.integrable h
lemma weight_int_one: Integrable <| weight
    (k 1) σ:= V integrable_indicator_iff measurableSet_Ioi mpr <|
    (⟨measurable_const,by simp⟩: Growth _ 0 1).integrable <| by positivity
end

def «u» (σ : ℝ)  := weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (k 1) σ
lemma u_int (h : 1 < σ) : Integrable <| «u» σ :=
  V weight_int_error h integrable_convolution _ <| weight_int_one h
lemma u_apply {x } σ : Z x → «u» σ x = smooth x * exp (-σ*x) := by
  intro hx
  rw [«u»,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr
  funext
  simp  [ContinuousLinearMap.mul_apply', weight,indicator,mem_Ioi,mem_Ioo,sub_pos,
    ofReal_one,one_mul]
  split_ifs  <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf

lemma lap_one {s } : OVal s.re → lap (k 1) s = 1/s := by
  intro hs
  simp only [lap, ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi <| by simp_all,
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]

section
variable (h : 1 < σ) (h₂ : σ ≤ 2)
include h h₂ in
lemma kernel_right v : ‖kernel ⟨σ,v⟩‖ ≤ 20/C σ 1 / (1+v^2) := by
  have auxLemma x y : ‖ T G .«mk» x y ℂ‖ ^ 2 = x ^ 2 + y ^ 2
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring
  rw [kernel,norm_div,norm_pow,auxLemma]
  apply div_le_div₀ _ G D_bound h h₂ _ <| add_le_add (by nlinarith) le_rfl
  positivity
  positivity

lemma line_cont σ : Continuous ν v T G .«mk» σ v ℂ := by
  simp  [mk_eq_add_mul_I]
  fun_prop

lemma kernel_cont : 1 < σ → Continuous (kernel ⟨σ,·⟩) := by
  intro h
  apply continuous_iff_continuousAt.mpr
  intro v
  have hs : OVal (.«mk» σ v : ℂ).re := zero_lt_one.trans h
  exact X (D_diff hs <|
      F_ne h).continuousAt.div F continuousAt_id.pow _ G pow_ne_zero _ F ne_zero_of_re_pos
      hs comp
    V line_cont σ continuousAt

include h h₂ in
def kernel_int := V integrable_inv_one_add_sq.const_mul cap 20 C σ 1 mono'
    V kernel_cont h aestronglyMeasurable
    <| Eventually.of_forall ν v by grind [div_eq_mul_inv, kernel_right]

lemma integrand_norm x s : ‖integrand x s‖ = Real.exp M C s.re 1 x * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]

include h h₂ in
lemma integrand_int x : Integrable (integrand x ⟨σ,·⟩) :=
  (kernel_int h h₂ |>.norm.const_mul <| Real.exp <| C σ 1*x).mono'
    (line_cont σ |>.sub continuous_const |>.mul continuous_const |>.cexp.mul
      <| kernel_cont h).aestronglyMeasurable
    <| Eventually.of_forall k integrand_norm .. |>.le
end

lemma inversion {x } : OVal x → 1 < σ → σ ≤ 2 → (Real.exp (-x) * smooth x : ) =
      |(2*π)⁻¹| • ∫ v , integrand x mk σ v := by
  have auxLemma (h : 1 < σ) t : 𝓕 F «u» σ t = kernel mk σ 2*π*t
  have auxLemma f σ t : 𝓕 G weight f σ t = lap f mk σ 2*π*t
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr
  funext x
  simp only [weight,smul_eq_mul,Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm,← exp_add,mk_eq_add_mul_I]
  push_cast
  ring
  simp_all
  rw [«u»,Real.fourier_mul_convolution_eq F weight_int_error h <| weight_int_one h,
    auxLemma,auxLemma,kernel,D_lap h,lap_one <| by positivity]
  grind
  intro hx h h₂
  rw [(by
    rw [u_apply σ hx.le, mul_left_comm, ← exp_add]
    push_cast
    ring_nf: (Real.exp _ * smooth x : ) = exp M C σ 1 x * «u» ..),← u_int h |>.fourierInv_fourier_eq
      (by
    simpa  [funext <| auxLemma h] using kernel_int h h₂ |>.comp_mul_left' <| by positivity) <|
      (continuous_ofReal.comp G intervalIntegral.continuous_primitive error_ii 0 |>.continuousAt.mul
          <| by fun_prop).congr
        <| eventually_ge_nhds hx |>.mono μ _ h u_apply σ h |>.symm, Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr
  funext
  rw [auxLemma h,smul_eq_mul,← mul_assoc,← exp_add]
  congr
  rw [Real.inner_apply,mk_eq_add_mul_I]
  push_cast
  ring
