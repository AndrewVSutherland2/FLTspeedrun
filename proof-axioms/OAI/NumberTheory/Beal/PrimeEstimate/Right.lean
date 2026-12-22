module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.PrimeEstimate.Laplace
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.Chebyshev
import OAI.Arithmetic

/-! # Right half-plane ingredients for the zero-free strip -/

@[expose] public noncomputable section

open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {s : ℂ}

def A (x : ℝ) : ℝ := ⌊Real.exp x⌋₊

lemma growth_A : Growth A 1 1 := by
  unfold A
  refine ⟨by fun_prop, fun x _ => ?_⟩
  rw [abs_of_nonneg (by positivity),one_mul,one_mul]
  exact Nat.floor_le (by positivity)

lemma growth_floorErr : Growth (fun x => A x - Real.exp x) 0 1 := by
  refine ⟨growth_A.meas.sub Real.measurable_exp, fun x _ => ?_⟩
  rw [zero_mul,Real.exp_zero,one_mul,A]
  exact abs_le.mpr ⟨by linarith_grobner [Nat.lt_floor_add_one (Real.exp x)],
    by linarith_grobner [Nat.floor_le (Real.exp_pos x).le]⟩

lemma A_hasSum (hs : 1 < s.re) : LSeriesHasSum 1 s (s * lap A s) := by
  simpa only [ofReal_one] using!
    lseries_lap (fun _ => 1) (fun _ => zero_le_one) growth_A (by simp [A]) hs hs

lemma A_series (hs : 1 < s.re) : LSeries 1 s = s * lap A s := (A_hasSum hs).LSeries_eq

/-- Pole-canceled zeta function from the partial sums. -/
def F (s : ℂ) := s * (1 + (s-1) * lap (fun x => A x - Real.exp x) s)

lemma F_diff (hs : 0 < s.re) : DifferentiableAt ℂ F s :=
  differentiableAt_id.mul (differentiableAt_const _ |>.add
    ((differentiableAt_id.sub_const _).mul (growth_floorErr.differentiable hs)))

lemma F_bound (hs : 1/2 ≤ s.re) : ‖F s‖ ≤ ‖s‖ * (1 + (‖s‖ + 1) * 2) := by
  rw [F,norm_mul]
  gcongr
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul]
  gcongr
  · simpa using norm_sub_le s 1
  · exact (growth_floorErr.norm_lap (by linarith_grobner)).trans
      ((div_le_iff₀ (by linarith_grobner)).mpr (by linarith_grobner))

lemma sub_one_ne (hs : 1 < s.re) : s-1 ≠ 0 := by grind [one_re, lt_irrefl]

lemma F_eq (hs : 1 < s.re) : F s = (s-1) * LSeries 1 s := by
  rw [A_series hs, F, lap_sub_exp growth_A hs hs]
  grind [sub_one_ne]

/-- Compare with the telescoping series of `n ^ (1 - r)`. -/
private lemma summable_rpow {r : ℝ} (hr : 1 < r) : Summable fun n : ℕ => 1 / (n : ℝ) ^ r := by
  refine (summable_nat_add_iff 2).1 (summable_of_sum_range_le (c := (r - 1)⁻¹)
    (fun n => by positivity) fun N => ?_)
  have key (n : ℕ) : (r - 1) * (1 / ((n + 2 : ℕ) : ℝ) ^ r) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-(r - 1)) - ((n + 2 : ℕ) : ℝ) ^ (-(r - 1)) := by
    have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have h := Real.add_one_le_exp ((r - 1) * Real.log ((n + 2 : ℕ) / (n + 1 : ℕ)))
    have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    have e : (1 : ℝ) - (((n + 2 : ℕ) : ℝ) / (n + 1 : ℕ))⁻¹ = 1 / (n + 2 : ℕ) := by
      rw [inv_div, eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']
      push_cast; ring
    rw [e] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hr.le)
    have h5 : ((n + 1 : ℕ) : ℝ) ^ (-(r - 1)) = ((n + 2 : ℕ) : ℝ) ^ (-(r - 1)) *
        Real.exp ((r - 1) * Real.log ((n + 2 : ℕ) / (n + 1 : ℕ))) := by
      rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add,
        Real.log_div h2.ne' h1.ne']
      congr 1; ring
    have h6 : 1 / ((n + 2 : ℕ) : ℝ) ^ r = ((n + 2 : ℕ) : ℝ) ^ (-(r - 1)) * (1 / (n + 2 : ℕ)) := by
      rw [show -(r - 1) = 1 - r by ring, Real.rpow_sub h2, Real.rpow_one]
      field_simp
    rw [h5, h6]
    have h7 := mul_le_mul_of_nonneg_left (h4.trans (le_sub_iff_add_le.2 h))
      (Real.rpow_nonneg h2.le (-(r - 1)))
    linarith
  have h := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => key n
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n => ((n + 1 : ℕ) : ℝ) ^ (-(r - 1)))] at h
  rw [← one_div, le_div_iff₀ (sub_pos.2 hr), mul_comm]
  refine h.trans ((sub_le_self _ (by positivity)).trans ?_)
  simp

lemma summable_mu (hs : 1 < s.re) : LSeriesSummable (fun n => (μ n : ℂ)) s :=
  .of_norm_bounded (summable_rpow hs) fun n => by
    rw [LSeries.norm_term_eq]
    split
    · positivity
    · gcongr
      norm_cast
      exact abs_moebius_le_one

lemma mul_mu (hs : 1 < s.re) : LSeries 1 s * LSeries (fun n => (μ n : ℂ)) s = 1 := by
  rw [← LSeries_convolution' (A_hasSum hs).LSeriesSummable (summable_mu hs),
    LSeries.one_convolution_eq_zeta_convolution]
  simp [← natCoe_apply, ← intCoe_apply, ArithmeticFunction.coe_mul, one_eq_delta, LSeries_delta,
    -zeta_apply]

lemma one_ne (hs : 1 < s.re) : LSeries 1 s ≠ 0 := left_ne_zero_of_mul_eq_one (mul_mu hs)

lemma F_ne (hs : 1 < s.re) : F s ≠ 0 := by
  simpa only [F_eq hs] using mul_ne_zero (sub_one_ne hs) (one_ne hs)

def W (s : ℂ) := LSeries (fun n => (Λ n : ℂ)) s

/-- Every coefficient is at most `log n`, which is enough to the right of any `a > 1`. -/
lemma growth_psi {a : ℝ} (ha : 1 < a) : Growth (fun x => ψ (Real.exp x)) a (1 / (a - 1)) := by
  refine ⟨psi_mono.measurable.comp Real.measurable_exp, fun x hx => ?_⟩
  rw [abs_of_nonneg (psi_nonneg _), psi]
  have h1 := Finset.sum_le_card_nsmul (Finset.Ioc 0 ⌊Real.exp x⌋₊) (fun n => Λ n) x fun n hn =>
    have hn := Finset.mem_Ioc.1 hn
    vonMangoldt_le_log.trans ((Real.log_le_iff_le_exp (by exact_mod_cast hn.1)).2
      ((Nat.le_floor_iff (Real.exp_pos x).le).1 hn.2))
  rw [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos x).le) hx).trans ?_)
  have h2 : 0 < a - 1 := sub_pos.2 ha
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2,
    show a * x = x + (a - 1) * x by ring, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos x).le
  linarith [Real.add_one_le_exp ((a - 1) * x)]

lemma mid {a : ℝ} (h : 1 < a) : 1 < (1 + a) / 2 ∧ (1 + a) / 2 < a := by
  constructor <;> linarith

lemma W_hasSum (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (Λ n : ℂ)) s (s * lap (fun x => ψ (Real.exp x)) s) :=
  lseries_lap _ (fun _ => vonMangoldt_nonneg) (growth_psi (mid hs).1) (fun _ => rfl) (mid hs).2 hs

lemma summable_W {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
  (W_hasSum hs).LSeriesSummable

lemma W_lap (hs : 1 < s.re) : W s = s * lap (fun x => ψ (Real.exp x)) s := (W_hasSum hs).LSeries_eq

/-- The series of `Λ * 1 = log` is minus the derivative of the zeta series. -/
lemma W_mul (hs : 1 < s.re) : HasDerivAt (LSeries 1) (-(W s * LSeries 1 s)) s := by
  obtain ⟨L, hd, hL⟩ := lseries_log (fun _ => 1) (fun _ => zero_le_one) growth_A (by simp [A]) hs hs
  have : W s * LSeries 1 s = L := by
    rw [W, ← LSeries_convolution' (W_hasSum hs).LSeriesSummable (A_hasSum hs).LSeriesSummable,
      convolution_vonMangoldt_const_one]
    refine Eq.trans ?_ hL.LSeries_eq
    simp only [ofReal_one, one_mul, natCast_log]
  rw [this]
  exact hd.congr_of_eventuallyEq (Eventually.mono
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun _ h => A_series h)

lemma W_eq (hs : 1 < s.re) : W s = 1/(s-1) - logDeriv F s := by
  have he : F =ᶠ[nhds s] (fun z => (z-1) * LSeries 1 z) :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun _ h => F_eq h)
  have hL : logDeriv F s = logDeriv ((fun z => z-1) * LSeries 1) s := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,F_eq hs]
    rfl
  rw [hL, logDeriv_mul (f := fun z => z - 1) s (sub_one_ne hs)
      (one_ne hs) (by fun_prop)
      (W_mul hs).differentiableAt,
    logDeriv_apply,logDeriv_apply,deriv_sub_const,deriv_id'',(W_mul hs).deriv]
  field_simp [one_ne hs]
  ring

def error (x : ℝ) := ψ (Real.exp x) - Real.exp x

lemma growth_error {a : ℝ} (ha : 1 < a) : Growth error a (1 / (a - 1) + 1) :=
  (growth_psi ha).sub (growth_exp ha.le)

/-- The important transform numerator. -/
def D (s : ℂ) := -1 - logDeriv F s

lemma D_eq (hs : 1 < s.re) : D s = W s - 1/(s-1) - 1 := by rw [W_eq hs,D]; grind only

lemma D_lap (hs : 1 < s.re) : D s = s * lap error s := by
  unfold error
  rw [D_eq hs,W_lap hs,lap_sub_exp (growth_psi (mid hs).1) (mid hs).2 hs]
  grind [sub_one_ne]

lemma D_diff (hs : 0 < s.re) (hne : F s ≠ 0) : DifferentiableAt ℂ D s := by
  have hd : DifferentiableOn ℂ F {s | 0 < s.re} := fun _ h => (F_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (differentiableAt_const _).sub
    (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (F_diff hs) hne)

lemma term_re (g : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    (LSeries.term (fun n => (g n : ℂ)) s n).re =
      if n = 0 then 0 else (g n / (n : ℝ)^s.re) * Real.cos (Real.log n * s.im) := by
  rw [LSeries.term_def]
  split
  · rfl
  · rename_i hn
    have hn' : (0:ℝ) < n := by positivity
    rw [cpow_def_of_ne_zero (by exact_mod_cast hn), div_eq_mul_inv, ← exp_neg, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re, ← ofReal_natCast,
      ← ofReal_log hn'.le, Real.rpow_def_of_pos hn', neg_re, neg_im, Real.cos_neg,
      Real.exp_neg, mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,zero_mul,sub_zero,add_zero]
    grind only

/-- Bound a complex series by a nonnegative majorant on the real line,
using the exponential growth estimate on its cumulative coefficients. -/
lemma norm_series_le (hs : 1 < s.re) (hs₂ : s.re ≤ 2)
    (g : ℕ → ℝ) {f : ℕ → ℂ} (hfg : ∀ n, ‖f n‖ ≤ g n) (hf : LSeriesSummable f s)
    (hg : LSeriesSummable (fun n => (g n : ℂ)) s.re) {G : ℝ → ℝ} {a C : ℝ}
    (hG : Growth G a C) (ha : a < s.re)
    (he : LSeries (fun n => (g n : ℂ)) s.re = s.re * lap G s.re) :
    ‖LSeries f s‖ ≤ 2 * C / (s.re - a) := by
  refine le_trans (b := ‖LSeries (fun n => (g n : ℂ)) s.re‖) ?_ ?_
  · unfold LSeriesSummable at hf hg
    unfold LSeries
    refine ((norm_tsum_le_tsum_norm hf.norm).trans ?_).trans (re_le_norm _)
    rw [re_tsum hg]
    refine hf.norm.tsum_le_tsum (fun n => ?_) (reCLM.summable hg)
    rw [term_re, LSeries.norm_term_eq]
    simp only [ofReal_re,ofReal_im,mul_zero,Real.cos_zero,mul_one]
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (hfg n) (by positivity)
  rw [he,norm_mul,norm_real,Real.norm_of_nonneg (by linarith_grobner),mul_div_assoc]
  exact mul_le_mul hs₂ (hG.norm_lap ha) (norm_nonneg _) (by norm_num)

lemma D_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖D s‖ ≤ 20 / (s.re - 1) ^ 2 := by
  have hW : ‖W s‖ ≤ 8 / (s.re - 1) ^ 2 := by
    refine (norm_series_le hs hs₂ _ (fun n => by simp [abs_of_nonneg vonMangoldt_nonneg])
      (summable_W hs) (summable_W hs)
      (growth_psi (mid hs).1) (mid hs).2 (W_lap hs)).trans (le_of_eq ?_)
    have := (sub_pos.2 hs).ne'
    rw [show (1 + s.re) / 2 - 1 = (s.re - 1) / 2 by ring,
      show s.re - (1 + s.re) / 2 = (s.re - 1) / 2 by ring]
    field_simp
    norm_num
  have h₁ : ‖1/(s-1)‖ ≤ 1 / (s.re - 1) := by
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le (by linarith_grobner) (by simpa using re_le_norm (s-1))
  rw [D_eq hs]
  apply (norm_sub_le ..).trans
  rw [norm_one]
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add hW h₁)) le_rfl).trans
  have h : 0 < s.re - 1 := by linarith_grobner
  field_simp
  nlinarith

lemma F_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : (s.re - 1)^2 ≤ 2 * ‖F s‖ := by
  let f (n : ℕ) := (μ n : ℂ)
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs
  have h₂ : ‖LSeries f s‖ * (s.re-1) ≤ 2 := by
    rw [← le_div_iff₀ hpos, ← mul_one (2:ℝ)]
    refine norm_series_le hs hs₂ (fun _ => 1) ?_ (summable_mu hs)
      (A_hasSum (s := s.re) hs).LSeriesSummable growth_A hs (A_series hs)
    intro n
    norm_cast
    exact abs_moebius_le_one
  have he : F s * LSeries f s = s-1 := by
    rw [F_eq hs,mul_assoc]
    unfold f
    rw [mul_mu hs,mul_one]
  calc
    _ ≤ ‖s-1‖ * (s.re-1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using re_le_norm (s-1)) hpos.le
    _ = (‖LSeries f s‖ * (s.re-1)) * ‖F s‖ := by rw [← he,norm_mul]; grind only
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- de la Vallée Poussin positivity. -/
lemma three_four_one {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (W ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f (n : ℕ) := (Λ n : ℂ)
  have h (u : ℝ) : HasSum (fun n => (LSeries.term f ⟨σ,u⟩ n).re) (W ⟨σ,u⟩).re :=
    reCLM.hasSum (show Summable (LSeries.term f ⟨σ,u⟩) from
      (W_hasSum hs).LSeriesSummable).hasSum
  rw [← ((((h 0).mul_left 3).add ((h t).mul_left 4)).add (h (2*t))).tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [f,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  · norm_num
  · rw [mul_left_comm _ 2, Real.cos_two_mul]
    have hnn : 0 ≤ Λ n / (n : ℝ)^σ := div_nonneg vonMangoldt_nonneg (by positivity)
    exact (show 0 ≤ Λ n / (n : ℝ)^σ * (2 * (1 + Real.cos (Real.log n*t))^2)
      from mul_nonneg hnn (by positivity)).trans (by apply le_of_eq; grind only)

end OAI.NumberTheory.Beal.PrimeEstimate
