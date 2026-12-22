module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.PrimeEstimate.Right
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic
import OAI.Arithmetic

/-! # smoothed Perron on log scale, by Abel summation -/

@[expose] public noncomputable section

open MeasureTheory Complex Filter Set
open scoped Real

namespace OAI.NumberTheory.Beal.PrimeEstimate

def kernel (s : ℂ) : ℂ := D s / s ^ 2

def integrand (x : ℝ) (s : ℂ) : ℂ := exp ((s-1)*x) * kernel s

lemma error_ii (a b : ℝ) : IntervalIntegrable error volume a b :=
  (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
    (Real.continuous_exp.intervalIntegrable _ _)

def smooth (x : ℝ) : ℝ := ∫ t in 0..x, error t

lemma smooth_cont : Continuous smooth := intervalIntegral.continuous_primitive error_ii 0

variable {σ : ℝ}

private def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ := (Ioi 0).indicator fun x => f x * exp (-(σ : ℂ)*x)

private lemma weight_int (f : ℝ → ℝ) {a C : ℝ} (hf : Growth f a C) (h : a < σ) :
    Integrable (weight f σ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (hf.integrable h)

private lemma weight_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (weight f σ) :=
  (hf.complex_ofReal.mul (by fun_prop)).indicator measurableSet_Ioi

/-- The Abel-regularised Fourier integral of `m`. -/
private def abel (m : ℝ → ℂ) (ε y : ℝ) : ℂ := ∫ v, (Real.exp (-ε*|v|) * m v) * exp (y*v*I)

private lemma abel_half {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    Integrable (fun v : ℝ => (Real.exp (-ε*|v|) * 1 : ℂ) * exp (y*v*I)) ∧
      abel (fun _ => 1) ε y = 2*ε/(ε^2+y^2) := by
  let e (y : ℝ) : ℝ → ℂ := (Ioi 0).indicator fun v => exp ((-ε+y*I)*v)
  have hr (y : ℝ) : (-ε+y*I : ℂ).re < 0 := by simpa using hε
  have hi (y : ℝ) : Integrable (e y) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi (hr y) 0)
  have hs (y : ℝ) : ∫ v, e y v = -1/(-ε+y*I) := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi (hr y), ofReal_zero,
      mul_zero, exp_zero]
  have he : (fun v : ℝ => e y v + e (-y) (-1*v)) =ᵐ[volume]
      fun v : ℝ => (Real.exp (-ε*|v|) * 1 : ℂ) * exp (y*v*I) := by
    filter_upwards [Measure.ae_ne volume 0] with v hv
    rw [mul_one, ofReal_exp, ← exp_add]
    rcases hv.lt_or_gt with h | h
    · rw [abs_of_neg h, show e y v = 0 from indicator_of_notMem h.not_gt _, zero_add]
      refine (indicator_of_mem (show 0 < -1*v by linarith) _).trans (congrArg exp ?_)
      push_cast
      ring
    · rw [abs_of_pos h, show e (-y) (-1*v) = 0 from indicator_of_notMem
        (show ¬ 0 < -1*v by linarith) _, add_zero]
      refine (indicator_of_mem (show 0 < v from h) _).trans (congrArg exp ?_)
      push_cast
      ring
  have hn := (hi (-y)).comp_mul_left' (R := -1) (by norm_num)
  refine ⟨((hi y).add hn).congr he, ?_⟩
  have h₁ : -ε + y*I ≠ 0 := fun h => (hr y).ne (congrArg re h)
  have h₂ : -ε + (-y : ℝ)*I ≠ 0 := fun h => (hr (-y)).ne (congrArg re h)
  rw [abel, ← integral_congr_ae he, integral_add (hi y) hn, Measure.integral_comp_mul_left, hs, hs,
    show (ε : ℂ)^2+y^2 = (-ε+y*I)*(-ε+(-y : ℝ)*I) by push_cast; grind only [I_sq]]
  norm_num only [inv_neg, inv_one, abs_neg, abs_one, one_smul]
  rw [div_add_div _ _ h₁ h₂, ofReal_neg]
  congr 1
  ring

private lemma decay {ε : ℝ} (hε : 0 < ε) : Integrable (fun v : ℝ => Real.exp (-ε*|v|)) :=
  (abel_half hε 0).1.re.congr (.of_forall fun v => by simp [← ofReal_exp])

/-- Interchange of a Fourier integral with the integral of a continuous function `q`. Truncate the
`v`-integral; both sides then have the same derivative in the end point. -/
private lemma fourier_swap {g q : ℝ → ℂ} (hg : Integrable g) (hq : Continuous q)
    (hi : Integrable q) {C : ℝ} (hC : ∀ v, ‖q v‖ ≤ C) :
    ∫ v, q v * ∫ t, g t * exp (-(t*v*I)) = ∫ t, g t * ∫ v, q v * exp (-(t*v*I)) := by
  have hn (t v : ℝ) : ‖exp (-(t*v*I))‖ = 1 := by
    rw [← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have hc : Continuous fun p : ℝ × ℝ => q p.2 * exp (-(p.1*p.2*I)) := by fun_prop
  have hct (t : ℝ) : Continuous fun v : ℝ => q v * exp (-(t*v*I)) := by fun_prop
  have hqn (t v : ℝ) : ‖q v * exp (-(t*v*I))‖ = ‖q v‖ := by rw [norm_mul, hn, mul_one]
  have hqi (t : ℝ) : Integrable fun v : ℝ => q v * exp (-(t*v*I)) :=
    hi.mono (hct t).aestronglyMeasurable (.of_forall fun v => (hqn t v).le)
  let P (V t : ℝ) : ℂ := ∫ v in 0..V, q v * exp (-(t*v*I))
  have hP (V t) : ‖P V t‖ ≤ ∫ v, ‖q v‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    simp only [hqn]
    exact setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _)
  have hPm (V) : AEStronglyMeasurable (fun t => g t * P V t) :=
    hg.aestronglyMeasurable.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc 0 V).aestronglyMeasurable
  have hPi (V) : Integrable fun t => g t * P V t :=
    (hg.norm.mul_const _).mono' (hPm V) (.of_forall fun t => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hP V t) (norm_nonneg _))
  have hgm (v : ℝ) : AEStronglyMeasurable (fun t : ℝ => g t * exp (-(t*v*I))) :=
    hg.aestronglyMeasurable.mul (by fun_prop)
  have hgc : Continuous fun v : ℝ => ∫ t, g t * exp (-(t*v*I)) :=
    continuous_of_dominated hgm (fun v => .of_forall fun t => by rw [norm_mul, hn, mul_one])
      hg.norm (.of_forall fun t => by fun_prop)
  have hcc : Continuous fun v : ℝ => q v * ∫ t, g t * exp (-(t*v*I)) := hq.mul hgc
  have hd (V : ℝ) : HasDerivAt (fun V => ∫ t, g t * P V t) (q V * ∫ t, g t * exp (-(t*V*I))) V := by
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun V t => g t * P V t)
      (F' := fun V t => g t * (q V * exp (-(t*V*I)))) (bound := fun t => ‖g t‖ * C)
      univ_mem (.of_forall hPm) (hPi V) (hg.aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun t V _ => by
        rw [norm_mul, hqn]; exact mul_le_mul_of_nonneg_left (hC V) (norm_nonneg _))
      (hg.norm.mul_const C) (.of_forall fun t V _ => ((hct t).integral_hasStrictDerivAt 0 V
        |>.hasDerivAt.const_mul (g t)))).2
    rw [← integral_const_mul]
    exact this.congr_deriv (integral_congr_ae (.of_forall fun t => mul_left_comm _ _ _))
  have hB (n : ℕ) : ∫ v in (-n : ℝ)..n, q v * ∫ t, g t * exp (-(t*v*I)) =
      ∫ t, g t * ∫ v in (-n : ℝ)..n, q v * exp (-(t*v*I)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun V _ => hd V)
      (hcc.intervalIntegrable _ _), ← integral_sub (hPi _) (hPi _)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only [P]
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left
      ((hct t).intervalIntegrable _ _) ((hct t).intervalIntegrable _ _)]
  have hl : Integrable fun v : ℝ => q v * ∫ t, g t * exp (-(t*v*I)) :=
    (hi.norm.mul_const (∫ t, ‖g t‖)).mono' hcc.aestronglyMeasurable (.of_forall fun v => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (norm_nonneg _)
      exact integral_congr_ae (.of_forall fun t => by dsimp only; rw [norm_mul, hn, mul_one]))
  have hbot := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := intervalIntegral_tendsto_integral hl hbot tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique h1 (Tendsto.congr (fun n => (hB n).symm) ?_)
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖ * ∫ v, ‖q v‖) (fun n => ?_)
    (hg.norm.mul_const _) (fun n => .of_forall fun t => ?_) (.of_forall fun t => ?_)
  · exact hg.aestronglyMeasurable.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc _ _).aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left
      ((intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_) (norm_nonneg _)
    simp only [hqn]
    exact setIntegral_le_integral hi.norm (.of_forall fun _ => norm_nonneg _)
  · exact (intervalIntegral_tendsto_integral (hqi t) hbot
      tendsto_natCast_atTop_atTop).const_mul _

private lemma abel_swap {g m : ℝ → ℂ} (hg : Integrable g) (hm : Continuous m) {C ε : ℝ}
    (hb : ∀ v, ‖m v‖ ≤ C) (hε : 0 < ε) (x : ℝ) :
    abel (fun v => m v * ∫ t, g t * exp (-(t*v*I))) ε x = ∫ t, g t * abel m ε (x-t) := by
  let q (v : ℝ) : ℂ := (Real.exp (-ε*|v|) * m v) * exp (x*v*I)
  have hq : Continuous q := by fun_prop
  have hn (v) : ‖q v‖ ≤ C * Real.exp (-ε*|v|) := by
    rw [norm_mul, ← ofReal_mul x, norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb v) (Real.exp_pos _).le
  have hC := (norm_nonneg _).trans (hb 0)
  refine Eq.trans ?_ ((fourier_swap hg hq (((decay hε).const_mul C).mono' hq.aestronglyMeasurable
    (.of_forall hn)) fun v => (hn v).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hε.le (abs_nonneg v)])))).trans ?_)
  · exact integral_congr_ae (.of_forall fun v => by dsimp only [q]; ring)
  · refine integral_congr_ae (.of_forall fun t => congrArg (g t * ·)
      (integral_congr_ae (.of_forall fun v => ?_)))
    dsimp only [q]
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast; ring

private lemma weight_lap (f : ℝ → ℝ) (σ v : ℝ) :
    ∫ t, weight f σ t * exp (-(t*v*I)) = lap f ⟨σ,v⟩ := by
  rw [lap, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  simp only [weight, indicator]
  split_ifs
  · rw [mul_assoc, ← exp_add, mk_eq_add_mul_I]
    ring_nf
  · exact zero_mul _

private lemma growth_one : Growth (fun _ => 1) 0 1 := ⟨measurable_const, by simp⟩

private lemma weight_one_le (h : 0 < σ) (t : ℝ) : ‖weight (fun _ => 1) σ t‖ ≤ 1 := by
  rw [weight, indicator]
  split_ifs with ht
  · rw [ofReal_one, one_mul, ← ofReal_neg, ← ofReal_mul, norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_pos h ht])
  · simp

private lemma abel_inv (h : 0 < σ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    abel (fun v => lap (fun _ => 1) ⟨σ,v⟩) ε y =
      ∫ w : ℝ, weight (fun _ => 1) σ (y+ε*w) * (2 * (1+w^2)⁻¹ : ℝ) := by
  have := abel_swap (weight_int _ growth_one h) (m := fun _ => 1) continuous_const
    (fun _ => norm_one.le) hε y
  simp only [one_mul, weight_lap, (abel_half hε _).2] at this
  rw [this, ← integral_add_left_eq_self _ y]
  have e := Measure.integral_comp_mul_left (fun t : ℝ => weight (fun _ => 1) σ (y+t) *
    (2*ε/(ε^2+(y-(y+t) : ℝ)^2) : ℂ)) ε
  rw [abs_of_pos (inv_pos.mpr hε), eq_inv_smul_iff₀ hε.ne'] at e
  rw [← e, ← integral_smul]
  congr 1
  funext w
  have h₁ : (1 + (w:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : 1+w^2 ≠ 0)
  have h₂ : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  rw [real_smul]
  push_cast
  rw [show (ε:ℂ)^2 + (y-(y+ε*w))^2 = ε^2*(1+w^2) by ring]
  field_simp

private lemma cauchy_int : Integrable (fun w : ℝ => 2 * (1+w^2)⁻¹) :=
  integrable_inv_one_add_sq.const_mul 2

private lemma abel_term (h : 0 < σ) (y ε w : ℝ) :
    ‖weight (fun _ => 1) σ (y+ε*w) * (2 * (1+w^2)⁻¹ : ℝ)‖ ≤ 2 * (1+w^2)⁻¹ := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (weight_one_le h _)

private lemma abel_lim (h : 0 < σ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun ε => abel (fun v => lap (fun _ => 1) ⟨σ,v⟩) ε y) (nhdsWithin 0 (Ioi 0))
      (nhds (weight (fun _ => 1) σ y * (2*π : ℝ))) := by
  have hc : ContinuousAt (weight (fun _ => 1) σ) y :=
    ContinuousOn.continuousAt_indicator (by fun_prop) (by simpa using hy)
  have hm := (weight_meas (f := fun _ => 1) (σ := σ) measurable_const)
  rw [← integral_univ_inv_one_add_sq, ← integral_const_mul, ← integral_complex_ofReal,
    ← integral_const_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (fun w : ℝ => 2 * (1+w^2)⁻¹)
    (.of_forall fun ε => ?_) (.of_forall fun ε => .of_forall (abel_term h y ε)) cauchy_int
    (.of_forall fun w => ?_)).congr'
    (eventually_mem_nhdsWithin.mono fun ε hε => (abel_inv h hε y).symm)
  · exact ((hm.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · refine (hc.tendsto.comp ?_).mul_const _
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (show Continuous fun ε : ℝ => y+ε*w by fun_prop).tendsto 0

private lemma lap_one {s : ℂ} (hs : 0 < s.re) : lap (fun _ => 1) s = 1/s := by
  simp only [lap, ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi (by simpa using hs),
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]

lemma norm_sq_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  grobner

lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) (v : ℝ) : ‖kernel ⟨σ,v⟩‖ ≤ (20/(σ-1)^2) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  exact div_le_div₀ (by positivity) (D_bound h h₂) (by positivity)
    (add_le_add (by nlinarith_grobner) le_rfl)

lemma line_cont (σ : ℝ) : Continuous (fun v : ℝ => (⟨σ,v⟩ : ℂ)) := by
  simp only [mk_eq_add_mul_I]
  fun_prop

lemma kernel_cont (h : 1 < σ) : Continuous (fun v => kernel ⟨σ,v⟩) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hs : 0 < (⟨σ,v⟩ : ℂ).re := zero_lt_one.trans h
  exact (((D_diff hs (F_ne h)).continuousAt.div (continuousAt_id.pow _)
    (pow_ne_zero _ (ne_zero_of_re_pos hs))).comp
    (line_cont σ).continuousAt)

lemma kernel_int (h : 1 < σ) (h₂ : σ ≤ 2) : Integrable (fun v => kernel ⟨σ,v⟩) :=
  (integrable_inv_one_add_sq.const_mul (20/(σ-1)^2)).mono'
    (kernel_cont h).aestronglyMeasurable
    (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using kernel_right h h₂ v)

lemma integrand_norm (x : ℝ) (s : ℂ) : ‖integrand x s‖ = Real.exp ((s.re-1)*x) * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]

lemma integrand_int (h : 1 < σ) (h₂ : σ ≤ 2) (x : ℝ) : Integrable (fun v => integrand x ⟨σ,v⟩) :=
  ((kernel_int h h₂).norm.const_mul (Real.exp ((σ-1)*x))).mono'
    ((((line_cont σ).sub continuous_const).mul continuous_const).cexp.mul
      (kernel_cont h)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (integrand_norm _ _).le)

lemma inversion {x : ℝ} (hx : 0 < x) (h : 1 < σ) (h₂ : σ ≤ 2) :
    ((Real.exp (-x) * smooth x : ℝ) : ℂ) =
      |(2*π)⁻¹| • ∫ v : ℝ, integrand x ⟨σ,v⟩ := by
  have h0 := zero_lt_one.trans h
  let k (v : ℝ) : ℂ := lap (fun _ => 1) ⟨σ,v⟩
  have hk (v) : k v = 1/(⟨σ,v⟩ : ℂ) := lap_one h0
  have hkc : Continuous k := by
    rw [funext hk]
    exact continuous_const.div (line_cont σ) fun v => ne_zero_of_re_pos h0
  have hk1 (v) : ‖k v‖ ≤ 1 := by
    rw [hk, norm_div, norm_one]
    exact div_le_one_of_le₀ (h.le.trans (re_le_norm (⟨σ,v⟩ : ℂ))) (norm_nonneg _)
  have hw := weight_int _ (growth_error (mid h).1) (mid h).2
  have hl : Tendsto (fun ε => abel (fun v => kernel ⟨σ,v⟩) ε x) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ v : ℝ, kernel ⟨σ,v⟩ * exp (x*v*I))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖kernel ⟨σ,v⟩‖)
      (.of_forall fun ε => ?_) (eventually_mem_nhdsWithin.mono fun ε hε => .of_forall fun v => ?_)
      (kernel_int h h₂).norm (.of_forall fun v => ?_)
    · have := (kernel_cont h).aestronglyMeasurable (μ := volume)
      fun_prop
    · rw [← ofReal_mul x, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (le_of_lt hε) (abs_nonneg v)]))
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (show Continuous fun ε : ℝ =>
        (Real.exp (-ε*|v|) * kernel ⟨σ,v⟩) * exp (x*v*I) by fun_prop).tendsto 0
  have hr : Tendsto (fun ε => abel (fun v => kernel ⟨σ,v⟩) ε x) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ t : ℝ, weight error σ t * (weight (fun _ => 1) σ (x-t) * (2*π : ℝ)))) := by
    have e {ε : ℝ} (hε : 0 < ε) : abel (fun v => kernel ⟨σ,v⟩) ε x =
        ∫ t, weight error σ t * abel k ε (x-t) := by
      rw [← abel_swap hw hkc hk1 hε]
      congr 1
      funext v
      have hs : (⟨σ,v⟩ : ℂ) ≠ 0 := ne_zero_of_re_pos h0
      rw [weight_lap, hk, kernel, D_lap h]
      field_simp
    have hb {ε : ℝ} (hε : 0 < ε) (y) : ‖abel k ε y‖ ≤ 2*π := by
      rw [abel_inv h0 hε, ← integral_univ_inv_one_add_sq, ← integral_const_mul]
      exact norm_integral_le_of_norm_le cauchy_int (.of_forall (abel_term h0 y ε))
    refine (tendsto_integral_filter_of_dominated_convergence (fun t => ‖weight error σ t‖*(2*π))
      (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
      (eventually_mem_nhdsWithin.mono fun ε hε => .of_forall fun t => ?_)
      (hw.norm.mul_const _) ?_).congr' (eventually_mem_nhdsWithin.mono fun ε hε => (e hε).symm)
    · have hc : Continuous (abel k ε) := by
        refine continuous_of_dominated (fun y => ?_) (fun y => .of_forall fun v => ?_)
          (decay hε) (.of_forall fun v => by fun_prop)
        · have := (hkc).aestronglyMeasurable (μ := volume)
          fun_prop
        · rw [← ofReal_mul y, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hk1 v)
      exact hw.aestronglyMeasurable.mul (hc.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb hε _) (norm_nonneg _)
    · filter_upwards [Measure.ae_ne volume x] with t ht
      exact (abel_lim h0 (sub_ne_zero.mpr ht.symm)).const_mul _
  have hf := tendsto_nhds_unique hl hr
  have hs : ∫ t : ℝ, weight error σ t * (weight (fun _ => 1) σ (x-t) * (2*π : ℝ)) =
      (2*π : ℝ) * (exp (-(σ:ℂ)*x) * smooth x) := by
    rw [smooth, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    simp only [weight,indicator,mem_Ioi,mem_Ioo,sub_pos,ofReal_one,one_mul]
    split_ifs with h₁ h₂ <;> try simp_all
    rw [show (σ:ℂ)*x = σ*t + σ*(x-t) by ring, neg_add, exp_add]
    ring
  have hi : ∫ v : ℝ, integrand x ⟨σ,v⟩ =
      exp ((σ-1)*x) * ∫ v : ℝ, kernel ⟨σ,v⟩ * exp (x*v*I) := by
    rw [← integral_const_mul]
    congr 1
    funext v
    rw [integrand, mk_eq_add_mul_I, mul_left_comm, ← exp_add, mul_comm]
    ring_nf
  rw [hi, hf, hs, real_smul, abs_of_pos (by positivity), ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [show -(x:ℂ) = (σ-1)*x + -σ*x by ring, exp_add]
  field_simp

end OAI.NumberTheory.Beal.PrimeEstimate
