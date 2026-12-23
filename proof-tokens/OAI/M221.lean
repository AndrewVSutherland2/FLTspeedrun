import FLT.Terms
-- From OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/
-- From OAI/NumberTheory/Beal/PrimeEstimate/Right.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Right half-plane ingredients for the zero-free strip -/
noncomputable section
namespace OAI.NumberTheory.Beal.PrimeEstimate
open MeasureTheory Complex Set Filter Asymptotics
section
def lap (f : ℝ → ℝ) s   := ∫ x  in Ioi 0, f x * exp (-s*x)

structure Growth (f : ℝ → ℝ) a «C»  where
  meas : Measurable f
  bound : Q x Z x → |f x| ≤ «C» * Real.exp M a x
variable {f g a «C» D s}
section
variable (h : Growth f a «C»)
include h

lemma Growth.bound_mul s x : Z x → ‖f x * exp (-s*x)‖ ≤ «C» * Real.exp
    M C a s.re x :=
  by
  intro hx
  rw [norm_mul,norm_exp,mul_re,ofReal_im,mul_zero,sub_zero,norm_real,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right <| h.bound x hx
  positivity

lemma Growth.integrable (hs : a < s.re) :
    Integrable (ν x f x * exp (-s*x)) <| volume.restrict <| Ioi 0 := by
  have hm := h.meas
  apply integrableOn_exp_mul_Ioi F sub_neg.mpr hs 0 |>.integrable.const_mul «C» |>.mono' _ <|
    ae_restrict_mem measurableSet_Ioi |>.mono μ x hx h.bound_mul s x hx.le
  fun_prop

lemma Growth.norm_lap (hs : a < s.re) : ‖lap f s‖ ≤ «C» / C s.re a := by
  apply (norm_integral_le_of_norm_le
    (integrableOn_exp_mul_Ioi F sub_neg.mpr hs 0 |>.integrable.const_mul «C»)
    <| ae_restrict_mem measurableSet_Ioi |>.mono μ x hx h.bound_mul s x hx.le).trans
  rw [integral_const_mul,integral_exp_mul_Ioi <| sub_neg.mpr hs, mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]
end

lemma Growth.differentiable : Growth f a «C» → a < s.re → DifferentiableAt ℂ F lap f s := by
  intro h hs
  have hm := h.meas
  let b := C s.re a/4
  have hb : OVal b
  unfold b; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (isOpen_lt continuous_const continuous_re |>.mem_nhds
      <| by grind : {z  | a + 2*b < z.re} ∈ nhds s)
    (Eventually.of_forall k J) F h.integrable hs
    (F' := μ z x f x * exp (-z*x) * -x) J J
    (integrableOn_exp_mul_Ioi F neg_neg_of_pos hb 0 |>.integrable.const_mul <| «C»/b)
    J).2.differentiableAt
  fun_prop
  fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
  change OVal x at hx
  have hc := by
    simpa using abs_nonneg _ |>.trans <| h.bound 0 le_rfl
  rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
  calc
    _ ≤ «C» * Real.exp _ * (b⁻¹ * Real.exp _) :=
      mul_le_mul W h.bound_mul z x hx.le (le_inv_mul_iff₀ hb |>.mpr <| by linarith
        [Real.add_one_le_exp <| b*x]) hx.le <| by positivity
    _ = «C»/b * Real.exp M B C a z.re  b x := by grind [add_mul, Real.exp_add]
    _ ≤ «C»/b * Real.exp _ := by gcongr; linarith
  apply Eventually.of_forall
  intro x z _
  simpa [ mul_assoc] using hasDerivAt_id' z |>.neg.mul_const x |>.cexp.const_mul _

lemma Growth.sub : Growth f a «C» → Growth g a D → Growth (ν x f x - g x) a B «C» D := by
  intro hf hg
  use hf.meas.sub hg.meas
  intro x hx
  rw [add_mul]; exact abs_sub .. |>.trans <| add_le_add G hf.bound x hx <| hg.bound x hx

lemma growth_exp : Growth Real.exp 1 1 :=
  by
  use Real.measurable_exp
  simp

lemma lap_sub_exp : Growth f 1 «C» → 1 < s.re → lap (ν x f x - Real.exp x) s
    = lap f s - 1/C s 1 :=
  by
  intro hf hs
  rw [← (by
    have he x : Real.exp x * exp (-s * x) = exp M C 1 s x
    rw [ofReal_exp, ← exp_add]
    ring
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi <| by simpa ]
    grind [ofReal_zero, exp_zero] : lap Real.exp s = 1/C s 1)]
  simpa [lap, sub_mul] using integral_sub F hf.integrable hs <| growth_exp.integrable hs

lemma lseries_lap (c : ℕ → ℝ) : (Q n Z c n) → Growth f 1 «C» → (Q x f x
    = ∑ «k» ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c «k») → 1 < s.re → LSeries (c ·) s = s * lap f s :=
  by
  intro hc hf he hs
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← (by simp : Real.exp '' Ioi 0 = Ioi
    1),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (μ x _ Real.hasDerivAt_exp x |>.hasDerivWithinAt) Real.exp_injective.injOn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi μ x _ J
  rw [abs_of_pos <| Real.exp_pos _, real_smul, he, ofReal_sum, mul_left_comm,
    cpow_def_of_ne_zero <| by simp,
    ← ofReal_log <| by positivity, Real.log_exp, ofReal_exp, ← exp_add]
  grind
  refine isBigO_iff.mpr mk «C» J
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : T 1 ℝ ≤ n
  exact_mod_cast hn
  have h := hf.bound _ <| Real.log_nonneg hn'
  rw [he,one_mul,Real.exp_log <| by linarith] at h
  simp_all
end
open ArithmeticFunction Chebyshev
variable {s : ℂ}
def A (x : ℝ) : ℝ := ⌊Real.exp x⌋₊

lemma growth_A : Growth A 1 1 := by
  unfold A
  constructor
  fun_prop
  intro x _
  simp
  apply Nat.floor_le
  positivity

lemma growth_floorErr : Growth (ν x A x - Real.exp x) 0 1 := by
  use growth_A.meas.sub Real.measurable_exp
  intro x _
  rw [zero_mul,Real.exp_zero,A]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one <| Real.exp x],
    by linarith [Nat.floor_le V Real.exp_pos x le]⟩

lemma A_series (hs : 1 < s.re) : LSeries 1 s = s * lap A s :=
  lseries_lap _ G Function.const _ zero_le_one growth_A (by simp [A]) hs

/-- Pole-canceled zeta function from the partial sums. -/
def «F» s := s * B 1 M C s 1 G lap (ν x A x - Real.exp x) s

lemma F_diff (hs : OVal s.re) : DifferentiableAt ℂ «F» s :=
  w differentiableAt_id.mul V differentiableAt_const _ add w V differentiableAt_id.sub_const _ mul
      growth_floorErr.differentiable hs

lemma F_bound : 1/2 ≤ s.re → ‖«F» s‖ ≤ ‖s‖ * B 1 M u ‖s‖ 2 := by
  intro hs
  rw [«F»,norm_mul]
  gcongr
  apply norm_add_le .. |>.trans
  simp
  gcongr
  simpa using norm_sub_le s 1
  exact (growth_floorErr.norm_lap <| by linarith).trans
    <| (div_le_iff₀ <| by linarith).mpr <| by linarith
section
variable (hs : 1 < s.re)
include hs
lemma sub_one_ne : s-1 ≠ 0 := by grind [one_re]

lemma F_eq : «F» s = C s 1 * riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, A_series hs, «F», lap_sub_exp growth_A hs]
  grind [sub_one_ne]

lemma F_ne : «F» s ≠ 0 := by
  simpa  [F_eq hs] using mul_ne_zero F sub_one_ne hs <| riemannZeta_ne_zero_of_one_lt_re hs
end
def «W» s := LSeries (Λ ·) s
variable (hs : 1 < s.re)

include hs in
lemma W_eq : «W» s = 1/C s 1 - logDeriv «F» s := by
  have he : «F» =ᶠ[nhds s] ν z C z 1*riemannZeta z :=
    Eventually.mono (isOpen_lt continuous_const continuous_re |>.mem_nhds hs) k F_eq
  rw [«W»,LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,(by
    rw [logDeriv_apply,he.deriv_eq,F_eq hs]
    rfl : logDeriv .. = logDeriv (_ * riemannZeta) s),
    logDeriv_mul  s F sub_one_ne hs
      F riemannZeta_ne_zero_of_one_lt_re hs (by fun_prop)
      <| differentiableAt_riemannZeta <| sub_ne_zero.mp <| sub_one_ne hs,
    logDeriv_apply,logDeriv_apply,deriv_sub_const,deriv_id'']
  ring

lemma growth_psi : Growth (ψ <| Real.exp ·) 1 <| Real.log 4 + 4 := by
  use psi_mono.measurable.comp Real.measurable_exp
  intro x _
  rw [abs_of_nonneg <| psi_nonneg _,one_mul]
  exact psi_le_const_mul_self V Real.exp_pos x le

include hs in
lemma W_lap : «W» s = s * lap (ψ <| Real.exp ·) s :=
  lseries_lap _ (k vonMangoldt_nonneg) growth_psi (k rfl) hs
def error x := ψ F Real.exp x - Real.exp x

/-- The important transform numerator. -/
def D s := -1 - logDeriv «F» s

include hs in
lemma D_eq : D s = «W» s - 1/C s 1 - 1 := by rw [W_eq hs,D]; ring

include hs in
lemma D_lap : D s = s * lap error s := by
  unfold error
  rw [D_eq hs,W_lap hs,lap_sub_exp growth_psi hs]
  grind [sub_one_ne]

lemma D_diff : OVal s.re → «F» s ≠ 0 → DifferentiableAt ℂ D s := by
  intro hs hne
  have hd : DifferentiableOn .. := μ _ h F_diff h |>.differentiableWithinAt
  have ho : IsOpen {s : ℂ | OVal s.re} := isOpen_lt continuous_const continuous_re
  exact differentiableAt_const _ |>.sub
    <| V V hd.deriv ho differentiableAt F ho.mem_nhds hs div F F_diff hs hne

lemma term_re (g : ℕ → ℝ) s n :
    (LSeries.term (g ·) s n).re =
      if n = 0 then 0 else g n / n^s.re * Real.cos M F Real.log n s.im := by
  rw [LSeries.term_def]
  split
  rfl
  rename_i hn
  have hn' : T 0 ℝ < n
  positivity
  rw [cpow_def_of_ne_zero <| by exact_mod_cast hn, div_eq_mul_inv, ← exp_neg, mul_re,
    ofReal_re, ofReal_im,  exp_re, ← ofReal_natCast,
    ← ofReal_log hn'.le, Real.rpow_def_of_pos hn', neg_re, neg_im, Real.cos_neg,
    Real.exp_neg, mul_re,mul_im,ofReal_re,ofReal_im]
  ring
variable (hs : 1 < s.re) (hs₂ : s.re ≤ 2)
include hs hs₂

/-- Bound a complex series by a nonnegative majorant on the real line,
using the exponential growth estimate on its cumulative coefficients. -/
lemma norm_series_le (g : ℕ → ℝ) {f } (hfg : Q n ‖f n‖ ≤ g n) (hf : LSeriesSummable f s)
    (hg : LSeriesSummable (g ·) s.re) {«G» «C» } : Growth «G» 1 «C» → LSeries
        (g ·) s.re = s.re * lap «G» s.re → ‖LSeries f s‖ ≤ 2 * «C» / C s.re 1 :=
  by
  intro hG he
  apply le_trans (b := ‖LSeries ..‖)
  unfold LSeries
  refine norm_tsum_le_tsum_norm hf.norm |>.trans J |>.trans <| re_le_norm _
  rw [re_tsum hg]
  refine hf.norm.tsum_le_tsum (ν n J) <| reCLM.summable hg
  rw [term_re, LSeries.norm_term_eq]
  simp
  split
  rfl
  apply div_le_div_of_nonneg_right <| hfg n
  positivity
  rw [he,norm_mul,norm_real,Real.norm_of_nonneg <| by linarith,mul_div_assoc]
  exact mul_le_mul hs₂ F hG.norm_lap hs F norm_nonneg _ <| by norm_num

lemma D_bound : ‖D s‖ ≤ 20 / C s.re 1 := by
  rw [D_eq hs]
  apply norm_sub_le .. |>.trans
  rw [norm_one]
  apply add_le_add (norm_sub_le .. |>.trans <| add_le_add (by
    apply (norm_series_le hs hs₂ _ ν n by simp [abs_of_nonneg vonMangoldt_nonneg]
      F LSeriesSummable_vonMangoldt hs F LSeriesSummable_vonMangoldt hs
      growth_psi <| W_lap hs).trans
    apply div_le_div_of_nonneg_right
    linarith [Real.log_le_sub_one_of_pos (by norm_num : T 0 ℝ <4)]
    linarith : ‖«W» s‖ ≤ 16 / C s.re 1) (by
    rw [norm_div,norm_one]
    apply one_div_le_one_div_of_le
    linarith
    simpa using re_le_norm <| s-1 : ‖1/C s 1‖ ≤ 1 / C s.re 1)) le_rfl |>.trans
  have h : OVal s.re - 1
  linarith
  field_simp
  linarith

lemma F_lower : C s.re 1^2 ≤ 2 * ‖«F» s‖ := by
  have hpos  := sub_pos.mpr hs
  let localVal := s.re-1
  calc
    _ ≤ ‖s-1‖ * localVal := by
      rw [sq]; exact mul_le_mul_of_nonneg_right F re_le_norm C s 1 hpos.le
    _ = ‖LSeries ..‖ * localVal * ‖«F» s‖ := by rw [← (by
    rw [F_eq hs,← LSeries_one_eq_riemannZeta hs,mul_assoc, LSeries_one_mul_Lseries_moebius
      hs,mul_one] : «F» s * LSeries .. = s-1),norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
    rw [← le_div_iff₀ hpos, ← mul_one 2]
    apply norm_series_le hs hs₂ _ _ F LSeriesSummable_moebius_iff.mpr hs
      F LSeriesSummable_one_iff.mpr hs growth_A <| A_series hs
    intro
    norm_cast
    exact abs_moebius_le_one) <| by positivity
