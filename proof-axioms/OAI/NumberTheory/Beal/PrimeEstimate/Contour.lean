module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.PrimeEstimate.Inversion
public import OAI.NumberTheory.Beal.PrimeEstimate.Strip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.Arithmetic

/-! # Contour shift to estimate the smoothed error -/

noncomputable section
open Complex MeasureTheory Set

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma shifted {a b T M : ℝ} (hab : a ≤ b) (hw : b-a ≤ T) (hM : 0 ≤ M) (f : ℂ → ℂ)
    (hd : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → (s.re = a ∨ |s.im| = T) → ‖f s‖ ≤ M) :
    ‖∫ t in Ioc (-T) T, f ⟨b,t⟩‖ ≤ 4 * T * M := by
  have hT : 0 ≤ T := by grind => linarith
  have ht : -T ≤ T := by grind => linarith
  let h (y : ℝ) := ∫ x in a..b, f ⟨x,y⟩
  let v (x : ℝ) := ∫ y in -T..T, f ⟨x,y⟩
  have he : h (-T) - h T + I * v b - I * v a = 0 := by
    simp only [h,v,mk_eq_add_mul_I]
    apply integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩
    simp only [uIcc_of_le hab,uIcc_of_le ht]
    exact fun s hs => (hd s hs.1 (abs_le.mpr hs.2)).differentiableWithinAt
  have hh (y : ℝ) (hy : |y| = T) : ‖h y‖ ≤ M*T := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · gcongr
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [uIoc_of_le hab]
    exact fun x hx => hb _ ⟨hx.1.le,hx.2⟩ hy.le (.inr hy)
  have hv : ‖v a‖ ≤ M*|T - -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun y hy => hb _ ⟨le_rfl,hab⟩ (abs_le.mpr ⟨hy.1.le,hy.2⟩) (.inl rfl)
  rw [abs_of_nonneg (by linarith_grobner)] at hv
  rw [← intervalIntegral.integral_of_le ht]
  calc
    ‖v b‖ = ‖I * v b‖ := by simp
    _ ≤ ‖I * v a‖ + ‖h (-T) - h T‖ := by
      rw [show I * v b = I * v a - (h (-T) - h T) by linear_combination (norm := grind only) he]
      exact norm_sub_le ..
    _ ≤ _ := by
      rw [norm_mul,norm_I]
      linarith_grobner [hh T (abs_of_nonneg hT), hh (-T) (by simp [abs_of_nonneg hT]),
        norm_sub_le (h (-T)) (h T)]

lemma tail {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (f : ℝ → ℂ) (hf : ∀ v, ‖f v‖ ≤ B / (1+v^2)) :
    ‖∫ v in (Ioc (-T) T)ᶜ, f v‖ ≤ 2 * B / T := by
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul B).integrableOn
    (Filter.Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hf v)).trans
  rw [integral_const_mul, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq,← intervalIntegral.integral_of_le (by grind => linarith),
    integral_inv_one_add_sq,Real.arctan_neg] at he
  have h := Real.arctan_le_self (inv_pos.mpr hT).le
  rw [Real.arctan_inv_of_pos hT] at h
  grind

variable {L x b : ℝ}

private lemma exp_one_le : Real.exp 1 ≤ 3 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 6))) (Real.exp_pos (1 / 6)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h1 : Real.exp (1 / 6) ≤ 6 / 5 := by linarith
  calc Real.exp 1 = Real.exp (1 / 6) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (6 / 5) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h1 6
    _ ≤ 3 := by norm_num

lemma rectangle (h : Large L) (hx : 0 ≤ x) (hb : 1 < b)
    (hb' : b ≤ 1 + width L) (hr : (b-1)*x ≤ 1) (hl : 100*L ≤ width L*x) :
    ‖∫ t in Ioc (-height L) (height L), integrand x ⟨b,t⟩‖ ≤
      4 * height L * Real.exp (-18*L) := by
  have hw := h.width_pos
  have hw' := h.width_le
  have hL := h.one
  apply shifted (a := 1 - width L) (by grind => linarith) (by linarith [h.height]) (by positivity)
  · intro s hs hi
    have hd := (D_strip h hs.1 (hs.2.trans hb') hi).1
    have hn : s ^ 2 ≠ 0 := pow_ne_zero _ (ne_zero_of_re_pos (by linarith_grobner [hs.1]))
    unfold integrand kernel
    fun_prop
  intro s hs hi he
  have hD := (D_strip h hs.1 (hs.2.trans hb') hi).2
  have hn : 1/2 ≤ ‖s‖ := by linarith_grobner [hs.1,re_le_norm s]
  rw [integrand_norm,kernel,norm_div,norm_pow, ← mul_div_assoc,
    div_le_iff₀ (pow_pos (by grind => linarith) _)]
  apply (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  rcases he with he|he
  · have hh : Real.exp (-L) ≤ ‖s‖ ^ 2 := by
      simpa only [Real.exp_neg] using (inv_anti₀ (by norm_num) h.exp).trans (by nlinarith_grobner)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp,he]
    grind => linarith
  · have hh : height L ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [← he]
      gcongr
      exact abs_im_le_norm s
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [height,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith_grobner [mul_le_mul_of_nonneg_right hs.2 hx]

public theorem smooth_bound (h : Large L) (hx : 10^11 * L^2 ≤ x) (hx' : x ≤ 10^13 * L^2) :
    |smooth x| ≤ Real.exp (x - 6*L) := by
  let b := 1 + (Real.exp L)⁻¹
  have he : b - 1 = (Real.exp L)⁻¹ := by dsimp [b]; grind only
  have hb : 1 < b := by rw [← sub_pos, he]; positivity
  have hL := h.one
  have hb' : b ≤ 1 + width L :=
    add_le_add le_rfl (by
      rw [width,one_div]
      exact inv_anti₀ (by grind => linarith) (by nlinarith [h.big]))
  have hb₂ : b ≤ 2 := by linarith_grobner [h.width_le]
  have hr : (b-1)*x ≤ 1 := by
    rw [he, inv_mul_le_iff₀ (by positivity)]
    nlinarith_grobner [h.big]
  have hl : 100*L ≤ width L*x := by
    rw [width,one_div, le_inv_mul_iff₀ (by grind => linarith)]
    linarith_grobner
  have hx₀ : 0 < x := by nlinarith_grobner
  have hright (v : ℝ) : ‖integrand x ⟨b,v⟩‖ ≤ 60 * Real.exp (2*L) / (1+v^2) := by
    rw [integrand_norm]
    apply (mul_le_mul ((Real.exp_le_exp.mpr hr).trans exp_one_le)
      (kernel_right hb hb₂ v) (norm_nonneg _) (by norm_num)).trans
    rw [he, inv_pow, div_inv_eq_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
    grind only
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-x)), ← Real.exp_add,
    ← abs_of_pos (Real.exp_pos (-x)), ← abs_mul, ← Real.norm_eq_abs,
    ← norm_real, inversion hx₀ hb hb₂,norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith_grobner [Real.two_le_pi]))).trans
  rw [← integral_add_compl (s := Ioc (-height L) (height L))
    measurableSet_Ioc (integrand_int hb hb₂ x)]
  apply ((norm_add_le ..).trans (add_le_add
    (rectangle h hx₀.le hb hb' hr hl)
    (tail (zero_lt_one.trans_le h.height) (by positivity) _ hright))).trans
  rw [height,mul_assoc,← Real.exp_add, mul_div_assoc,mul_div_assoc,← Real.exp_sub]
  calc
    _ ≤ 4 * Real.exp (-8*L) + 2 * (60 * Real.exp (-7*L)) := by
      gcongr <;> linarith_grobner
    _ = 4 * Real.exp (-8*L) + 120 * Real.exp (-7*L) := by grind only
    _ ≤ 4 * Real.exp (-7*L) + 120 * Real.exp (-7*L) := by gcongr; norm_num
    _ = 124 * Real.exp (-7*L) := by grind only
    _ ≤ Real.exp L * Real.exp (-7*L) := by
      gcongr
      linarith_grobner [h.exp]
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith_grobner

end OAI.NumberTheory.Beal.PrimeEstimate
