-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Inversion
import OAI.NumberTheory.Beal.PrimeEstimate.Strip

/-! # Contour shift to estimate the smoothed error -/

noncomputable section
open Complex MeasureTheory Set
namespace OAI.NumberTheory.Beal.PrimeEstimate
lemma shifted {a b «T» «M» } (hab : a ≤ b) (hw : b-a ≤ «T») (hM : Z «M») (f : ℂ → ℂ)
    (hd : Q s s.re ∈ Icc a b → |s.im| ≤ «T» → DifferentiableAt ℂ f s)
    (hb : Q s s.re ∈ Icc a b → |s.im| ≤ «T» → s.re = a ∨ |s.im| = «T» → ‖f s‖ ≤ «M») :
    ‖∫ t in Ioc (-«T») «T», f ⟨b,t⟩‖ ≤ 4 * «T» * «M» := by
  have hT : Z «T»
  linarith
  have ht : -«T» ≤ «T»
  linarith
  let h y := ∫ x in a..b, f mk x y
  let v x := ∫ y in -«T»..«T», f mk x y
  have hh y (hy : |y| = «T») : ‖h y‖ ≤ «M»*«T»
  apply intervalIntegral.norm_integral_le_of_norm_le_const .. |>.trans
  gcongr
  rwa [abs_of_nonneg <| sub_nonneg.mpr hab]
  exact uIoc_of_le hab ▸ μ x hx hb _ ⟨hx.1.le,hx.2⟩ hy.le <| .inr hy
  have hv : ‖v a‖ ≤ «M»*|«T» - -«T»|
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact uIoc_of_le ht ▸ μ y hy hb _ ⟨le_rfl,hab⟩ (abs_le.mpr mk hy.1.le hy.2) <| .inl rfl
  rw [abs_of_nonneg <| by linarith] at hv
  rw [← intervalIntegral.integral_of_le ht]
  calc
    ‖v b‖ = ‖I * v b‖ := by simp
    _ ≤ ‖I * v a‖ + ‖h _ - h «T»‖ := by
      rw [show I * v b = I * v a - (h (-«T») - h «T») by linear_combination (by
    simp only [h,v,mk_eq_add_mul_I]
    apply integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,_⟩ mk b «T»
    simp  [uIcc_of_le hab,uIcc_of_le ht]
    exact μ s hs (hd s hs.1 <| abs_le.mpr hs.2).differentiableWithinAt : h _ - h «T» + I * v b -
      I * v a = 0)]
      exact norm_sub_le ..
    _ ≤ _ := by
      simp
      linarith [hh «T» <| abs_of_nonneg hT, hh (-«T») <| by simp [abs_of_nonneg hT],
        norm_sub_le (h <| -«T») <| h «T»]

lemma «tail» {«T» «B» } (hT : OVal «T») (hB : Z «B») (f : ℝ → ℂ) (hf : Q v ‖f v‖ ≤ «B» / (1+v^2)) :
    ‖∫ v in (Ioc (-«T») «T»)ᶜ, f v‖ ≤ 2 * «B» / «T» := by
  apply (norm_integral_le_of_norm_le
    V integrable_inv_one_add_sq.const_mul «B» integrableOn
    <| Filter.Eventually.of_forall ν v by simpa  [div_eq_mul_inv] using hf v).trans
  rw [integral_const_mul, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := integral_add_compl (s := Ioc (-«T») «T») measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq,← intervalIntegral.integral_of_le <| by linarith,
    integral_inv_one_add_sq,Real.arctan_neg] at he
  have h := Real.arctan_le_self V inv_pos.mpr hT le
  rw [Real.arctan_inv_of_pos hT] at h
  grind

variable {L x b}
lemma rectangle : Large L → Z x → 1 < b → b ≤ 1 + width L → C b 1*x ≤ 1 → 100*L ≤ width L*x →
    ‖∫ t in Ioc (-height L) <| height L, integrand x ⟨b,t⟩‖ ≤
      4 * height L * Real.exp (-18*L) := by
  intro h hx hb hb' hr hl
  have hw' := h.width_le
  have hL := h.one
  apply shifted (a := 1 - width L) (by linarith) (by linarith [h.height]) <| by positivity
  intro s hs hi
  have hd := D_strip h hs.1 F hs.2.trans hb' hi |>.1
  have hn : s ^ 2 ≠ 0 := pow_ne_zero _ <| ne_zero_of_re_pos <| by linarith [hs.1]
  unfold integrand kernel
  fun_prop
  intro s hs hi he
  have hn : 1/2 ≤ ‖s‖
  linarith [hs.1,re_le_norm s]
  rw [integrand_norm,kernel,norm_div,norm_pow, ← mul_div_assoc,
    div_le_iff₀ <| pow_pos (by linarith) _]
  apply mul_le_mul_of_nonneg_left (D_strip h hs.1 F hs.2.trans hb' hi).2
      V Real.exp_pos _ le |>.trans
  rw [← Real.exp_add]
  rcases he with he|he
  have hh : Real.exp (-L) ≤ ‖s‖ ^ 2
  simpa  [Real.exp_neg] using inv_anti₀ (by norm_num) h.exp |>.trans <| by nlinarith
  apply le_trans _ <| mul_le_mul_of_nonneg_left hh V Real.exp_pos _ le
  rw [← Real.exp_add,Real.exp_le_exp,he]
  linarith
  apply le_trans _ <| mul_le_mul_of_nonneg_left (by
    rw [← he]
    gcongr
    exact abs_im_le_norm s : height L ^ 2 ≤ ‖s‖ ^ 2) V Real.exp_pos _ le
  rw [height,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hs.2 hx]

theorem smooth_bound : Large L → 10^11 * L^2 ≤ x → x ≤ 10^13 * L^2 → |smooth x| ≤ Real.exp
    C x M 6 L :=
  by
  intro h hx hx'
  let localVal := Real.exp L
  let b := 1 + localVal⁻¹
  have he : b - 1 = localVal⁻¹
  ring
  have hb : 1 < b
  rw [← sub_pos, he]; positivity
  have hL := h.one
  have hb' : b ≤ 1 + width L
  apply add_le_add le_rfl
  rw [width,one_div]
  apply inv_anti₀
  linarith
  nlinarith [h.big]
  have hb₂ : b ≤ 2
  linarith [h.width_le]
  have hr : C b 1*x ≤ 1
  rw [he, inv_mul_le_iff₀ <| by positivity]
  nlinarith [h.big]
  have hx₀ : OVal x
  nlinarith
  have hright v : ‖integrand x ⟨b,v⟩‖ ≤ 60 * localVal / (1+v^2)
  rw [integrand_norm]
  apply (mul_le_mul (Real.exp_le_exp.mpr hr |>.trans Real.exp_one_lt_three.le)
    W kernel_right hb hb₂ v F norm_nonneg _ <| by norm_num).trans
  rw [he]
  grind
  rw [← mul_le_mul_iff_right₀ <| Real.exp_pos _, ← Real.exp_add,
    ← abs_of_pos <| Real.exp_pos _, ← abs_mul, ← Real.norm_eq_abs,
    ← norm_real, inversion hx₀ hb hb₂,norm_smul]
  apply (mul_le_of_le_one_left F norm_nonneg _ <| by
    rw [Real.norm_eq_abs, abs_abs, abs_of_pos <| by positivity]
    apply inv_le_one_of_one_le₀
    linarith [Real.two_le_pi]).trans
  rw [← integral_add_compl
    measurableSet_Ioc <| integrand_int hb hb₂ x]
  apply (norm_add_le .. |>.trans <| add_le_add
    (rectangle h hx₀.le hb hb' hr <| by
    rw [width,one_div, le_inv_mul_iff₀ <| by linarith]
    linarith)
    <| «tail» F zero_lt_one.trans_le h.height (by positivity) _ hright).trans
  rw [height,mul_assoc,← Real.exp_add, mul_div_assoc,mul_div_assoc,← Real.exp_sub]
  calc
    _ ≤ 4 * Real.exp _ + 2 * M 60 F Real.exp (-8*L) := by
      gcongr <;> linarith
    _ = 124 * Real.exp (-8*L) := by ring
    _ ≤ localVal * Real.exp _ := by
      gcongr
      linarith [h.exp]
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
