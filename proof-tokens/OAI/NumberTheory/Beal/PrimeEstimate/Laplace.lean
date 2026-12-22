-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/

noncomputable section
open MeasureTheory Complex Set Filter Asymptotics
namespace OAI.NumberTheory.Beal.PrimeEstimate
def lap (f : ℝ → ℝ) (s : ℂ)  := ∫ x  in Ioi 0, f x * exp (-s*x)
structure Growth (f : ℝ → ℝ) a C  where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a*x)

variable {f g : ℝ → ℝ} {a C D : ℝ} {s : ℂ}
lemma Growth.nonneg (h : Growth f a C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans <| h.bound 0 le_rfl

lemma Growth.bound_mul (h : Growth f a C) s x (hx : 0 ≤ x) :
    ‖f x * exp (-s*x)‖ ≤ C * Real.exp ((a-s.re)*x) := by
  rw [norm_mul,norm_exp,mul_re,ofReal_im,mul_zero,sub_zero,norm_real,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right <| h.bound x hx
  positivity

lemma Growth.integrable (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x  => f x * exp (-s*x)) <| volume.restrict <| Ioi 0 := by
  have hm := h.meas
  apply ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono' _ <|
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le
  fun_prop

lemma Growth.norm_lap (h : Growth f a C) (hs : a < s.re) : ‖lap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    <| (ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le).trans
  rw [integral_const_mul,integral_exp_mul_Ioi <| sub_neg.mpr hs, mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]

lemma Growth.differentiable (h : Growth f a C) (hs : a < s.re) : DifferentiableAt ℂ (lap f) s := by
  have hm := h.meas
  let b := (s.re-a)/4
  have hb : 0 < b
  unfold b; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     ((isOpen_lt continuous_const continuous_re).mem_nhds
      <| by grind : {z  | a + 2*b < z.re} ∈ nhds s)
    (Eventually.of_forall fun _ => ?_) (h.integrable hs)
    (F' := fun z x => f x * exp (-z*x) * -x) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).integrable.const_mul <| C/b)
    ?_).2.differentiableAt
  fun_prop
  fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
  change 0 < x at hx
  have hc := h.nonneg
  rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
  calc
    _ ≤ C * Real.exp _ * (b⁻¹ * Real.exp _) :=
      mul_le_mul (h.bound_mul z x hx.le) ((le_inv_mul_iff₀ hb).mpr <| by linarith
        [Real.add_one_le_exp <| b*x]) hx.le <| by positivity
    _ = C/b * Real.exp ((a-z.re+b)*x) := by grind [add_mul, Real.exp_add]
    _ ≤ C/b * Real.exp _ := by gcongr; linarith
  apply Eventually.of_forall
  intro x z _
  simpa [ mul_assoc] using ((hasDerivAt_id' z).neg.mul_const x).cexp.const_mul _

lemma Growth.sub (hf : Growth f a C) (hg : Growth g a D) : Growth (fun x => f x - g x) a <| C+D :=
  by
  use hf.meas.sub hg.meas
  intro x hx
  rw [add_mul]; exact (abs_sub ..).trans <| add_le_add (hf.bound x hx) <| hg.bound x hx

lemma growth_exp : Growth Real.exp 1 1 :=
  by
  use Real.measurable_exp
  simp
lemma lap_sub_exp (hf : Growth f 1 C) (hs : 1 < s.re) :
    lap (fun x => f x - Real.exp x) s = lap f s - 1/(s-1) := by
  rw [← (by
    have he x : Real.exp x * exp (-s * x) = exp ((1-s)*x)
    rw [ofReal_exp, ← exp_add]
    ring
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi <| by simpa ]
    grind [ofReal_zero, exp_zero, neg_div_neg_eq] : lap Real.exp s = 1/(s-1))]
  simpa [lap, sub_mul] using integral_sub (hf.integrable hs) <| growth_exp.integrable hs

lemma lseries_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re) :
    LSeries (fun n => c n) s = s * lap f s := by
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← (by simp : Real.exp '' Ioi 0 = Ioi
    1),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [abs_of_pos <| Real.exp_pos _, real_smul, he, ofReal_sum, mul_left_comm,
    cpow_def_of_ne_zero <| by simp,
    ← ofReal_log <| by positivity, Real.log_exp, ofReal_exp, ← exp_add]
  grind
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n
  exact_mod_cast hn
  have h := hf.bound _ <| Real.log_nonneg hn'
  rw [he,one_mul,Real.exp_log <| by linarith] at h
  simp_all
end OAI.NumberTheory.Beal.PrimeEstimate
