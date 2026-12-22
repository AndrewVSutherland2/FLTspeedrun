-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Laplace

/-! # Right half-plane ingredients for the zero-free strip -/

noncomputable section
open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius
namespace OAI.NumberTheory.Beal.PrimeEstimate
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

lemma growth_floorErr : Growth (fun x => A x - Real.exp x) 0 1 := by
  use growth_A.meas.sub Real.measurable_exp
  intro x _
  rw [zero_mul,Real.exp_zero,A]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one <| Real.exp x],
    by linarith [Nat.floor_le (Real.exp_pos x).le]⟩

lemma A_series (hs : 1 < s.re) : LSeries 1 s = s * lap A s :=
  lseries_lap _ (fun _ => zero_le_one) growth_A (by simp [A]) hs

/-- Pole-canceled zeta function from the partial sums. -/
def F s := s * (1 + (s-1) * lap (fun x => A x - Real.exp x) s)
lemma F_diff (hs : 0 < s.re) : DifferentiableAt ℂ F s :=
  differentiableAt_id.mul <| differentiableAt_const _ |>.add
    <| (differentiableAt_id.sub_const _).mul <| growth_floorErr.differentiable hs

lemma F_bound (hs : 1/2 ≤ s.re) : ‖F s‖ ≤ ‖s‖ * (1 + (‖s‖ + 1) * 2) := by
  rw [F,norm_mul]
  gcongr
  apply (norm_add_le ..).trans
  simp
  gcongr
  simpa using norm_sub_le s 1
  exact (growth_floorErr.norm_lap <| by linarith).trans
    <| (div_le_iff₀ <| by linarith).mpr <| by linarith

lemma sub_one_ne (hs : 1 < s.re) : s-1 ≠ 0 := by grind [one_re, lt_irrefl]
lemma F_eq (hs : 1 < s.re) : F s = (s-1) * riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, A_series hs, F, lap_sub_exp growth_A hs]
  grind [sub_one_ne]

lemma F_ne (hs : 1 < s.re) : F s ≠ 0 := by
  simpa  [F_eq hs] using mul_ne_zero (sub_one_ne hs) <| riemannZeta_ne_zero_of_one_lt_re hs

def W s := LSeries (fun n => Λ n) s
lemma W_eq (hs : 1 < s.re) : W s = 1/(s-1) - logDeriv F s := by
  have he : F =ᶠ[nhds s] fun z => (z-1)*riemannZeta z :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun _ => F_eq
  rw [W,LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,(by
    rw [logDeriv_apply,he.deriv_eq,F_eq hs]
    rfl : logDeriv .. = logDeriv ((fun z => z-1) * riemannZeta) s),
    logDeriv_mul  s (sub_one_ne hs)
      (riemannZeta_ne_zero_of_one_lt_re hs) (by fun_prop)
      <| differentiableAt_riemannZeta <| sub_ne_zero.mp <| sub_one_ne hs,
    logDeriv_apply,logDeriv_apply,deriv_sub_const,deriv_id'']
  ring

lemma growth_psi : Growth (fun x => ψ <| Real.exp x) 1 <| Real.log 4 + 4 := by
  use psi_mono.measurable.comp Real.measurable_exp
  intro x _
  rw [abs_of_nonneg <| psi_nonneg _,one_mul]
  exact psi_le_const_mul_self (Real.exp_pos x).le

lemma W_lap (hs : 1 < s.re) : W s = s * lap (fun x => ψ <| Real.exp x) s :=
  lseries_lap _ (fun _ => vonMangoldt_nonneg) growth_psi (fun _ => rfl) hs
def error x := ψ (Real.exp x) - Real.exp x
lemma growth_error : Growth error 1 <| Real.log 4 + 4 + 1 := growth_psi.sub growth_exp

/-- The important transform numerator. -/
def D s := -1 - logDeriv F s
lemma D_eq (hs : 1 < s.re) : D s = W s - 1/(s-1) - 1 := by rw [W_eq hs,D]; ring
lemma D_lap (hs : 1 < s.re) : D s = s * lap error s := by
  unfold error
  rw [D_eq hs,W_lap hs,lap_sub_exp growth_psi hs]
  grind [sub_one_ne]

lemma D_diff (hs : 0 < s.re) (hne : F s ≠ 0) : DifferentiableAt ℂ D s := by
  have hd : DifferentiableOn .. := fun _ h => (F_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (differentiableAt_const _).sub
    <| ((hd.deriv ho).differentiableAt <| ho.mem_nhds hs).div (F_diff hs) hne

lemma term_re (g : ℕ → ℝ) s n :
    (LSeries.term (fun n => g n) s n).re =
      if n = 0 then 0 else g n / n^s.re * Real.cos (Real.log n * s.im) := by
  rw [LSeries.term_def]
  split
  rfl
  rename_i hn
  have hn' : (0:ℝ) < n
  positivity
  rw [cpow_def_of_ne_zero <| by exact_mod_cast hn, div_eq_mul_inv, ← exp_neg, mul_re,
    ofReal_re, ofReal_im, zero_mul, exp_re, ← ofReal_natCast,
    ← ofReal_log hn'.le, Real.rpow_def_of_pos hn', neg_re, neg_im, Real.cos_neg,
    Real.exp_neg, mul_re,mul_im,ofReal_re,ofReal_im,zero_mul]
  ring

/-- Bound a complex series by a nonnegative majorant on the real line,
using the exponential growth estimate on its cumulative coefficients. -/
lemma norm_series_le (hs : 1 < s.re) (hs₂ : s.re ≤ 2)
    (g : ℕ → ℝ) {f } (hfg : ∀ n, ‖f n‖ ≤ g n) (hf : LSeriesSummable f s)
    (hg : LSeriesSummable (fun n => g n) s.re) {G } {C } (hG : Growth G 1 C)
    (he : LSeries (fun n => g n) s.re = s.re * lap G s.re) :
    ‖LSeries f s‖ ≤ 2 * C / (s.re - 1) := by
  apply le_trans (b := ‖LSeries ..‖)
  unfold LSeries
  refine ((norm_tsum_le_tsum_norm hf.norm).trans ?_).trans <| re_le_norm _
  rw [re_tsum hg]
  refine hf.norm.tsum_le_tsum (fun n => ?_) <| reCLM.summable hg
  rw [term_re, LSeries.norm_term_eq]
  simp
  split
  rfl
  apply div_le_div_of_nonneg_right <| hfg n
  positivity
  rw [he,norm_mul,norm_real,Real.norm_of_nonneg <| by linarith,mul_div_assoc]
  exact mul_le_mul hs₂ (hG.norm_lap hs) (norm_nonneg _) <| by norm_num

lemma D_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖D s‖ ≤ 20 / (s.re - 1) := by
  rw [D_eq hs]
  apply (norm_sub_le ..).trans
  rw [norm_one]
  apply (add_le_add ((norm_sub_le ..).trans <| add_le_add (by
    apply (norm_series_le hs hs₂ _ fun n => by simp [abs_of_nonneg vonMangoldt_nonneg]
      (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_vonMangoldt hs)
      growth_psi <| W_lap hs).trans
    apply div_le_div_of_nonneg_right
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    linarith : ‖W s‖ ≤ 16 / (s.re - 1)) (by
    rw [norm_div,norm_one]
    apply one_div_le_one_div_of_le
    linarith
    simpa using re_le_norm <| s-1 : ‖1/(s-1)‖ ≤ 1 / (s.re - 1))) le_rfl).trans
  have h : 0 < s.re - 1
  linarith
  field_simp
  linarith

lemma F_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : (s.re - 1)^2 ≤ 2 * ‖F s‖ := by
  have hpos  := sub_pos.mpr hs
  calc
    _ ≤ ‖s-1‖ * (s.re-1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using re_le_norm <| s-1) hpos.le
    _ = ‖LSeries ..‖ * (s.re-1) * ‖F s‖ := by rw [← (by
    rw [F_eq hs,← LSeries_one_eq_riemannZeta hs,mul_assoc, LSeries_one_mul_Lseries_moebius
      hs,mul_one] : F s * LSeries .. = s-1),norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
    rw [← le_div_iff₀ hpos, ← mul_one 2]
    apply norm_series_le hs hs₂ _ _ (LSeriesSummable_moebius_iff.mpr hs)
      (LSeriesSummable_one_iff.mpr hs) growth_A <| A_series hs
    intro 
    norm_cast
    exact abs_moebius_le_one) <| by positivity

/-- de la Vallée Poussin positivity. -/
lemma three_four_one {σ } (hs : 1 < σ) t :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (W ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f n := (Λ n : ℂ)
  have h u : HasSum (fun n => (LSeries.term ..).re) (W _).re :=
    reCLM.hasSum (show Summable <| LSeries.term f ⟨σ,u⟩ from
      LSeriesSummable_vonMangoldt hs).hasSum
  rw [← ((((h 0).mul_left 3).add <| (h t).mul_left 4).add <| h _).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [f,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  norm_num
  rw [mul_left_comm _ 2, Real.cos_two_mul]
  apply (show 0 ≤ Λ n / n^σ * (2 * (1 + Real.cos _)^2)
    from mul_nonneg (div_nonneg vonMangoldt_nonneg <| by positivity) <| by positivity).trans
  apply le_of_eq; ring
end OAI.NumberTheory.Beal.PrimeEstimate
