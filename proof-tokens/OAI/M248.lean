import OAI.M151
noncomputable section
variable {s : ℂ}
section
-- From OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PrimeEstimate/Right.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable (f : ℝ → ℝ)
def _root_.Function.lap s := ∫ x in Set.Ioi 0, f x * Complex.exp (-s*x)
structure _root_.Function.Growth a «C» where
  meas : Measurable f
  bound : Q x Z x → |f x| ≤ «C» * Real.exp M a x
section
variable {a «C» f} (h : Function.Growth f a «C»)
include h
lemma _root_.Function.Growth.bound_mul s x : Z x → ‖f x * Complex.exp M J M s x‖ ≤ «C» * Real.exp
    M C a s.re x :=
  by
  intro hx
  simp [Complex.norm_exp,sub_eq_add_neg,add_mul,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right <| h.bound x hx
  positivity
lemma _root_.Function.Growth.integrable : a < s.re → MeasureTheory.Integrable (ν x f x *
    Complex.exp
    M J M s x) w MeasureTheory.MeasureSpace.volume.restrict Set.Ioi 0 := by
  intro hs
  have := h.meas
  apply integrableOn_exp_mul_Ioi F sub_neg.mpr hs 0 |>.integrable.const_mul «C» |>.mono' _ F
      measurableSet_Ioi.ae_restrict_mem.mono μ x hx h.bound_mul s x hx.le
  fun_prop
lemma _root_.Function.Growth.norm_lap : a < s.re → ‖f.lap s‖ ≤ «C» / C s.re a := by
  intro hs
  apply (MeasureTheory.norm_integral_le_of_norm_le F (integrableOn_exp_mul_Ioi F sub_neg.mpr hs
      0).integrable.const_mul «C» F measurableSet_Ioi.ae_restrict_mem.mono μ x hx h.bound_mul s x
      hx.le).trans
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi <| sub_neg.mpr hs,
      MulZeroClass.mul_zero, Real.exp_zero, neg_div, div_neg.infer1.symm, neg_sub, mul_one_div]
omit h in
lemma _root_.Function.Growth.lap_sub_exp : Function.Growth f 1 «C» → 1 < s.re → Function.lap (ν x f
    x - x.exp) s = f.lap s - 1/C s 1 := by
  intro hf hs
  rw [← (by
    simp_rw [Function.lap, Complex.ofReal_exp, Complex.exp_add.infer2.symm, one_add_mul.infer2.symm]
    rw [integral_exp_mul_complex_Ioi <| by
      simp
      linarith]
    grind [Complex.ofReal_zero, Complex.exp_zero] : Function.lap Real.exp s = 1/C s 1)]
  simpa [Function.lap, sub_mul] using MeasureTheory.integral_sub F hf.integrable hs <|
      Function.Growth.integrable («C» := 1) mk Real.measurable_exp by simp hs
end
lemma _root_.Function.Growth.lseries_lap {f «C» s} (c : FnR ℕ) : (Q n Z c n) → Function.Growth f 1
    «C» → (Q x f x = ∑ «k» ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c «k») → 1 < s.re → LSeries (c ·) s = s *
    f.lap s := by
  intro hc hf he hs
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← (by
      simp : Real.exp '' Set.Ioi 0 = Set.Ioi
    1),
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (Local x
        x.hasDerivAt_exp.hasDerivWithinAt) Real.exp_injective.injOn]
  congr 1
  refine measurableSet_Ioi.setIntegral_congr_fun Local x J
  rw [x.exp_pos.abs_of_pos, Complex.real_smul, he, Complex.ofReal_sum, mul_left_comm,
    Complex.cpow_def_of_ne_zero <| By.simp,
    ← Complex.ofReal_log By.positivity, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  grind
  apply Asymptotics.IsBigO.of_bound «C»
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : T 1 ℝ ≤ n
  simp_all
  have := hf.bound _ this.log_nonneg
  rw [he,one_mul,Real.exp_log By.positivity] at this
  simp_all
open ArithmeticFunction Chebyshev
def _root_.Real.primeEstimateA : ℝ → ℝ := ν x ⌊x.exp⌋₊
lemma _root_.PrimeEstimate.growth_A : Real.primeEstimateA.Growth 1 1 := by
  unfold Real.primeEstimateA
  constructor
  fun_prop
  intro x _
  simp
  apply Nat.floor_le
  positivity
lemma _root_.PrimeEstimate.growth_floorErr : Function.Growth (ν x x.primeEstimateA - x.exp) 0
    1 := by
  use PrimeEstimate.growth_A.meas.sub Real.measurable_exp
  intro x
  rw [MulZeroClass.zero_mul,Real.exp_zero,Real.primeEstimateA]
  have := Nat.lt_floor_add_one x.exp
  have := x.exp_pos.le.floor_le
  grind
def _root_.Complex.primeEstimateF s := s * B 1 M C s 1 G Function.lap (ν x x.primeEstimateA -
    x.exp) s
lemma _root_.PrimeEstimate.F_diff : OVal s.re → DifferentiableAt ℂ Complex.primeEstimateF s := by
  intro hs
  refine differentiableAt_id.mul <| differentiableAt_const.infer1 K add
      V differentiableAt_id.sub_const _ mul J
  have h := PrimeEstimate.growth_floorErr
  generalize (fun x : ℝ => x.primeEstimateA - x.exp) = f at *
  have := h.meas
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (X isOpen_lt continuous_const
      Complex.continuous_re mem_nhds <| half_lt_self hs) (Filter.Eventually.of_forall k J) F
          h.integrable hs
          (F' := μ z x f x * Complex.exp (-z * x) * -x)
          (bound := ν x x * Real.exp (-(s.re/2) * x)) J J (by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < T 1 ℝ) zero_lt_one <|
      half_pos hs).integrable) J |>.2 |>.differentiableAt
  fun_prop
  fun_prop
  filter_upwards [measurableSet_Ioi.ae_restrict_mem] with x hx z hz
  rw [norm_mul, mul_comm]
  refine mul_le_mul (by simp [abs_of_pos hx.out]) (h.bound_mul z x hx.le |>.trans J) eK norm_nonneg
    hx.le
  rw [one_mul, Real.exp_le_exp]
  nlinarith [hx.out]
  apply Filter.Eventually.of_forall
  intro x z _
  simpa [mul_assoc] using (Complex.hasDerivAt_exp.infer1).comp z (V hasDerivAt_id' z neg.mul_const
      x) |>.const_mul _
local notation "μ" => s-1
variable (hs : 1 < s.re) (hs₂ : s.re ≤ 2)
include hs
lemma _root_.LT.lt.sub_one_ne : μ ≠ 0 := by grind [Complex.one_re]
lemma _root_.LT.lt.F_eq : s.primeEstimateF = (μ) * riemannZeta s := by
  erw [← hs.LSeries_one_eq_riemannZeta, PrimeEstimate.growth_A.lseries_lap _ G Function.const _
      zero_le_one
      (by simp [Real.primeEstimateA]) hs, Complex.primeEstimateF,
          PrimeEstimate.growth_A.lap_sub_exp hs]
  grind [LT.lt.sub_one_ne]
lemma _root_.LT.lt.F_ne : s.primeEstimateF ≠ 0 := by
  simpa [hs.F_eq] using hs.sub_one_ne.mul_ne_zero hs.riemannZeta_ne_zero_of_one_lt_re
def _root_.Complex.primeEstimateW s := LSeries (Λ ·) s
def _root_.LT.lt.W_eq : s.primeEstimateW = 1/ (μ) - logDeriv Complex.primeEstimateF s := by
  have : Complex.primeEstimateF =ᶠ[nhds s] ν z C z 1*riemannZeta z :=
    Filter.Eventually.mono F X isOpen_lt continuous_const Complex.continuous_re mem_nhds hs k
        LT.lt.F_eq
  rw [Complex.primeEstimateW, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply,this.deriv_eq,hs.F_eq,deriv_fun_mul By.fun_prop w
        differentiableAt_riemannZeta sub_ne_zero.mp hs.sub_one_ne,deriv_sub_const,deriv_id'']
  have := hs.sub_one_ne
  have := hs.riemannZeta_ne_zero_of_one_lt_re
  field_simp
  ring
def _root_.PrimeEstimate.growth_psi : Function.Growth J w ψ Real.exp 1 <| Real.log 4 + 4 := by
  use psi_mono.measurable.comp Real.measurable_exp
  grind [abs_of_nonneg , psi_nonneg ,one_mul, psi_le_const_mul_self, Real.exp_pos ]
def _root_.Real.primeEstimateError x := ψ x.exp - Real.exp x
def _root_.Complex.primeEstimateD s := -1 - logDeriv Complex.primeEstimateF s
def _root_.LT.lt.D_lap : s.primeEstimateD = s * Real.primeEstimateError.lap s := by
  unfold Real.primeEstimateError
  have := hs.W_eq
  rw [Complex.primeEstimateW,PrimeEstimate.growth_psi.lseries_lap _ J k
    ArithmeticFunction.vonMangoldt_nonneg J k rfl
      hs] at this
  rw [Complex.primeEstimateD,PrimeEstimate.growth_psi.lap_sub_exp hs]
  grind [LT.lt.sub_one_ne]
def _root_.LT.lt.D_diff : OVal s.re → s.primeEstimateF ≠ 0 → DifferentiableAt ℂ
    Complex.primeEstimateD s := by
  intro hs hne
  have := DifferentiableOn.analyticAt (μ _ h PrimeEstimate.F_diff h |>.differentiableWithinAt) <|
    X isOpen_lt continuous_const Complex.continuous_re mem_nhds hs
  exact this.deriv.div this hne |>.differentiableAt.const_sub _
def _root_.PrimeEstimate.term_re (g : FnR ℕ) s n : (LSeries.term (g ·) s n).re =
      if n = 0 then 0 else g n / n^s.re * Real.cos M F Real.log n s.im := by
  rw [LSeries.term_def]
  split
  rfl
  rw [Complex.cpow_def_of_ne_zero By.positivity, div_eq_mul_inv, Complex.exp_neg.infer1.symm,
    Real.rpow_def_of_pos By.positivity]
  simp [Complex.exp_re, Complex.log_re, Complex.log_im, Real.exp_neg]
  ring
include hs₂
lemma _root_.LT.lt.norm_series_le (g : FnR ℕ) {f} (hfg : Q n ‖f n‖ ≤ g n) (hg : LSeriesSummable
    (g ·) s.re) {«G» «C»} : Function.Growth «G» 1 «C» → LSeries (g ·) s.re =
    s.re * «G».lap s.re → ‖LSeries f s‖ ≤ 2 * «C» / C s.re 1 := by
  intro hG he
  refine X tsum_of_norm_bounded (Complex.reCLM.hasSum hg.hasSum) (ν n J) trans <|
    V Complex.re_le_norm (LSeries ..) trans J
  simp [PrimeEstimate.term_re, LSeries.norm_term_eq]
  split <;> gcongr
  tauto
  rw [he,mul_div_assoc]
  apply norm_mul_le_of_le _ <| hG.norm_lap (s := s.re) hs
  simp
  grind
lemma _root_.LT.lt.D_bound : ‖s.primeEstimateD‖ ≤ 20 / C s.re 1 := by
  rw [show s.primeEstimateD = s.primeEstimateW - (μ)⁻¹ - 1
      by rw [hs.W_eq,Complex.primeEstimateD]
         ring]
  refine X norm_sub_le_of_le (norm_sub_le_of_le (hs.norm_series_le hs₂ _ (by
    simp [ArithmeticFunction.vonMangoldt_nonneg.abs_of_nonneg]) F
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs PrimeEstimate.growth_psi
    (PrimeEstimate.growth_psi.lseries_lap _ J k ArithmeticFunction.vonMangoldt_nonneg J k rfl
    hs)) <| V norm_inv (μ) trans_le <| inv_anti₀ F sub_pos.mpr hs <| Complex.re_le_norm μ)
    NormOneClass.norm_one.le trans J
  have := sub_pos.mpr hs
  field_simp
  linarith [Real.log_le_sub_one_of_pos (by norm_num : T 0 ℝ <4)]
end
-- From OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean:
/-
Compare Mathlib.Analysis.Complex.Harmonic.Analytic.
Differentiability after isExactOn_ball.

Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PrimeEstimate/Strip.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PrimeEstimate/Inversion.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PrimeEstimate/Contour.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PrimeEstimate/Desmooth.lean:
-- From OAI/NumberTheory/Beal/PrimeEstimate/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Prime number theorem estimates for Beal (partial summation and completion)

`OAI.NumberTheory.Beal.PrimeEstimate.result` supplies the estimates of
    `OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm`. We prove PNT for
rational primes, with classical de la Vallée Poussin error, by a variant of
the classical method.

Roadmap (`OAI/NumberTheory/Beal/PrimeEstimate`):
* `Laplace`, `Right`: zeta function machinery/bounds, especially the transform
  of `error x` (ψ error at exp x).
* `Disk`, `Strip`: local log derivative bounds by induction, and the zero-free
  strip.
* `Inversion`, `Contour`: bound `smooth` (primitive of error) via Fourier
  inversion and contour shift applied directly to the error. The transform is
  regular in particular at 1 as the error subtracts the expected main term.
  Choose the strip with log-height on the scale of √x, controlling both the
  tail and the shifted contour contributions.
* `Desmooth`: deduce bounds for ψ, then for θ (sum of log p).
* This file: deduce estimates on sums of (log p)/p over intervals (simplifying
  later approximations), and existence of primes in short intervals.
-/
section
variable {r x}
section
variable {f : ℂ → ℂ}
local notation "names" => r.ball s
theorem _root_.PrimeEstimate.disk_free (hR : OVal r) (hL : OVal x) (hf : DifferentiableOn ℂ f
    names) (hn : J Local z (names) f z ≠ 0) (hb : J Local z (names) ‖f z‖ ≤ x.exp * ‖f s‖) {z} :
        Dist.dist
        z s ≤ r/4 →
    ‖logDeriv f z‖ ≤ 16 * x / r := by
  intro hz
  have : DifferentiableOn ℂ F logDeriv f _ := hf.deriv Metric.isOpen_ball |>.div hf hn
  let receipt g hc0 hg := this.isExactOn_ball.with_val_at s 0
  have hgd : DifferentiableOn .. := μ «w» hw hg «w» hw |>.differentiableAt.differentiableWithinAt
  let receipt a ha he := logDeriv_eqOn_iff hf hgd.cexp Metric.isOpen_ball (convex_ball
      ..).isPreconnected By.simp hn <| by
    intro «w» hw
    symm
    simp [logDeriv_apply, hg «w» hw |>.cexp.deriv]
  have hre «w» hw := by
    have := hb «w» hw
    rw [he hw, he <| Metric.mem_ball_self hR] at this
    simp [hc0, Complex.norm_exp] at this
    rw [mul_comm x.exp] at this
    exact Real.exp_le_exp.mp G mul_le_mul_iff_right₀ F norm_pos_iff.mpr ha this
  let localVal := Metric.ball z J C r 4
  have hsub : localVal ⊆ names := Metric.ball_subset_ball' By.linarith
  have : z ∈ localVal
  apply Metric.mem_ball_self
  positivity
  have hnorm «w» (hw : «w» ∈ localVal) := by
    have : ‖«w»-s‖ < r/2
    rw [dist_eq_norm_sub.infer2.symm]
    linarith [Metric.mem_ball.mp hw,dist_triangle «w» z s]
    have : Set.MapsTo (· + s) F r.ball 0 (names)
    intro
    simpa
    have := Complex.borelCaratheodory_zero hL By.fun_prop (μ «u» hu hre _ <| this hu) hR
      (mem_ball_zero_iff.mpr By.linarith) <| By.simpa
    simp at this
    exact this.trans <| (div_le_iff₀ By.linarith).mpr
      <| mul_le_mul_of_nonneg_left By.linarith By.positivity
  rw [← X hg z F hsub this deriv, show 16 * x / r = 4 * x / J C r 4 by ring]
  apply Complex.norm_deriv_le_div_of_mapsTo_ball F hgd.mono hsub _ <| By.positivity
  intro «w» hw
  rw [Metric.mem_closedBall, dist_eq_norm_sub]
  linarith [hnorm z this, hnorm «w» hw, norm_sub_le F g «w» <| g z]
end
structure _root_.Real.Large («L» : ℝ) where
  one : 1 ≤ «L»
  big : 10^24 * «L»^2 ≤ «L».exp
def _root_.Real.primeEstimateWidth («L» : ℝ) := 1 / (10^9 * «L»)
def _root_.Real.primeEstimateHeight «L» := Real.exp <| 10*«L»
lemma _root_.Membership.mem.disk_re : x ∈ r.ball s → s.re - r < x.re := by
  have := Complex.re_le_norm C s x
  grind [Complex.sub_re, Complex.dist_eq, dist_comm, Metric.mem_ball]
open FourierTransform Convolution
open scoped Real
def _root_.Complex.primeEstimateKernel s := Complex.primeEstimateD s / s ^ 2
def _root_.Real.smooth x := ∫ t in 0..x, t.primeEstimateError
variable (h : Real.Large r)
include h
def _root_.Real.Large.pos := zero_lt_one.trans_le h.one
lemma _root_.Real.Large.exp : 10^24 ≤ r.exp :=
  le_mul_of_one_le_right By.norm_num h.one.one_le_pow₀ R h.big
lemma _root_.Real.Large.width_pos : OVal r.primeEstimateWidth := by
  have := h.pos
  simp_all [Real.primeEstimateWidth]
lemma _root_.Real.Large.width_le : r.primeEstimateWidth ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le By.norm_num <| le_mul_of_one_le_right By.norm_num h.one
lemma _root_.Real.Large.height : 1 ≤ r.primeEstimateHeight := by
  apply Real.one_le_exp
  linarith [h.one]
lemma _root_.Real.Large.primeEstimateRatio_bound : 1 + r.primeEstimateWidth ≤ s.re →
    s.re ≤ 2 → |s.im| ≤ 4 * r.primeEstimateHeight → J Local z G Metric.ball s
    J C 1 2 ‖z.primeEstimateF‖ ≤ Real.exp M 21 r * ‖s.primeEstimateF‖ := by
  intro hc hc₂ hi z hz
  have hs : 1 < s.re
  linarith [h.width_pos]
  have := h.height
  have hzsmall : ‖z‖ ≤ 7 * r.primeEstimateHeight
  rw [dist_zero_right.infer1.symm]
  apply dist_triangle z s 0 |>.trans
  simp
  have := s.norm_le_abs_re_add_abs_im
  grind [Metric.mem_ball]
  let localVal := r.exp * ‖s.primeEstimateF‖
  have : 140 ≤ localVal
  calc
    _ ≤ 10^24 * r^2 * (r.primeEstimateWidth^2 / 2) := by
      have := h.pos
      unfold Real.primeEstimateWidth
      field_simp
      norm_num
    _ ≤ _ := h.big.mul_le_mul (by
    have : r.primeEstimateWidth^2 ≤ C s.re 1^2 := h.width_pos.le.pow_le_pow_left₀ By.linarith 2
    rw [div_le_iff₀ By.norm_num, mul_comm]
    apply this.trans
    have hpos := sub_pos.mpr hs
    let := s.re-1
    calc
      _ ≤ ‖s-1‖ * this := by
        rw [sq]
        gcongr
        exact Complex.re_le_norm C s 1
      _ = ‖LSeries ..‖ * this * ‖s.primeEstimateF‖ := by rw [← (by
      rw [hs.F_eq,← hs.LSeries_one_eq_riemannZeta,mul_assoc, LSeries_one_mul_Lseries_moebius
        hs,mul_one] : Complex.primeEstimateF s * LSeries .. = s-1),norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← hpos.le_div_iff₀, ← mul_one 2]
      apply hs.norm_series_le hc₂ _ _ F
          LSeriesSummable_one_iff.mpr hs PrimeEstimate.growth_A <|
          PrimeEstimate.growth_A.lseries_lap _ G Function.const _ zero_le_one (by
            simp [Real.primeEstimateA]) hs
      intro
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one) <| By.positivity) By.positivity <| by
          positivity
  refine le_trans (b := ‖z‖ * B 1 M u ‖z‖ 2) J J
  swap
  calc
    _ ≤ 7 * r.primeEstimateHeight * M 20 r.primeEstimateHeight :=
      hzsmall.mul_le_mul By.linarith By.positivity <| By.linarith
    _ = r.primeEstimateHeight^2 * 140 := by ring
    _ ≤ r.primeEstimateHeight^2 * localVal := by gcongr
    _ = _ := by
      rw [Real.primeEstimateHeight, sq, mul_assoc.infer3.symm, Real.exp_add.infer2.symm,
          Real.exp_add.infer2.symm,
        show 10*r + 10*r + r = 21*r by ring]
  have : 1/2 ≤ z.re := by linarith [hz.disk_re]
  rw [Complex.primeEstimateF,norm_mul]
  gcongr
  apply norm_add_le.infer2 |>.trans
  simp
  gcongr
  simpa using norm_sub_le z 1
  apply PrimeEstimate.growth_floorErr.norm_lap By.linarith |>.trans
  rw [div_le_iff₀ By.linarith]
  linarith
set_option maxHeartbeats 800000 in
theorem _root_.Real.Large.smooth_bound : 10^11 * r^2 ≤ x →
    x ≤ 10^13 * r^2 → |x.smooth| ≤ Real.exp
    C x M 6 r := by
  have := h.width_pos
  have := h.width_le
  have := h.height
  have := h.pos
  have hD {z} : 1 - r.primeEstimateWidth ≤ z.re → z.re ≤ 1 +
    r.primeEstimateWidth → |z.im| ≤ r.primeEstimateHeight →
    DifferentiableAt ℂ Complex.primeEstimateD z ∧ ‖z.primeEstimateD‖ ≤ r.exp
  intro hl hr hi
  let c : ℂ := mk B 1 r.primeEstimateWidth z.im
  have : Dist.dist z c ≤ 2 * r.primeEstimateWidth
  rw [Complex.dist_eq]
  apply Complex.norm_le_abs_re_add_abs_im.infer1 |>.trans
  grind [Complex.sub_re, Complex.sub_im]
  have hn «w» (hw : «w» ∈ Metric.ball c M 8 r.primeEstimateWidth) : «w».primeEstimateF ≠ 0
  have := hw.disk_re
  have hρ' : |«w».im| ≤ 2 * r.primeEstimateHeight
  have := Complex.abs_im_le_norm <| «w»-c
  grind [Complex.sub_im,Complex.dist_eq,Metric.mem_ball]
  have auxLemma σ t (ht : 1/4 ≤ |t|) : ‖ T G .«mk» σ t ℂ - 1‖⁻¹ ≤ 4
  apply (inv_anti₀ By.norm_num p ht.trans by
      simpa using Complex.abs_im_le_norm <| .«mk» .. - 1).trans
  norm_num
  intro he
  have := le_of_not_gt J F LT.lt.F_ne he
  let t := «w».im
  suffices ht' : 1/4 ≤ |t| by
    let σ := 1 + 1000 * r.primeEstimateWidth
    have strip t (hi : |t| ≤ 4 * r.primeEstimateHeight) : let c : ℂ := mk σ t
        c.primeEstimateW.re ≤ ‖c-1‖⁻¹ + 2688 * r ∧
          Q ρ Dist.dist ρ c < 1/8 → ρ.primeEstimateF = 0 →
            c.primeEstimateW.re ≤ ‖c-1‖⁻¹ + 2688 * r - (1/C c ρ).re := by
      intro c
      have hc' : 1 < c.re := By.grind
      have auxLemma {f : ℂ → ℂ} {«R»
          r} : OVal «R» → OVal r → W DifferentiableOn ℂ f F «R».ball c → f c ≠ 0 →
          (J Local z F «R».ball c f z = 0 → z.re ≤ c.re) → (J Local z F «R».ball c ‖f z‖ ≤ r.exp
          * ‖f c‖) → -J C M 64 r «R» ≤ X logDeriv f c re ∧
          J Local ρ G Metric.ball c J C «R» 4 f ρ = 0 →
          (1 / C c ρ).re - 64 * r / «R» ≤ X logDeriv f c re := by
        intro hR hL hf hc hl hb
        let mk n hn := pow_unbounded_of_one_lt r.exp (by norm_num : T 1 ℝ < 2)
        have := r.exp_pos
        generalize he : r.exp = m at hn hb this
        replace he := he.symm.le
        have hsub : Metric.ball c J C «R» 4 ⊆ «R».ball c := Metric.ball_subset_ball By.linarith
        induction n generalizing f m
        have := hb c F Metric.mem_ball_self hR
        nlinarith [norm_pos_iff.mpr hc]
        rename_i ih
        have bonus ρ (hr : ρ ∈ Metric.ball c J C «R» 4) (h0 : f ρ = 0) :
            (1 / C c ρ).re - 64 * r / «R» ≤ X logDeriv f c re
        let g := dslope f ρ
        have hprod «w» : C «w» ρ * g «w» = f «w»
        simpa [h0] using sub_smul_dslope f ρ «w»
        obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp <| by rwa [hprod]
        have hg := V Complex.differentiableOn_dslope w Metric.isOpen_ball.mem_nhds hsub hr mpr hf
        rw [pow_succ] at hn
        have := logDeriv_mul (f := (·-ρ)) c hc₁ hc₂ By.fun_prop
          p hg.differentiableAt Metric.ball_mem_nhds c hR
        rw [show _ * g = f from funext hprod] at this
        rw [this,logDeriv_apply,deriv_sub_const,deriv_id'']
        refine le_rfl.add_le_add <| ih hg hc₂ By.grind (m/2) By.linarith J (by
            positivity) <| By.linarith
        intro z hz
        have hn «w» : ‖f «w»‖ = Dist.dist «w» ρ * ‖dslope f ..‖
        rw [← hprod,norm_mul,dist_eq_norm_sub]
        have := Metric.mem_ball.mp hr
        refine le_trans (b := m * ‖f c‖ / («R»/2)) J J
        by_cases h : z ∈ Metric.ball ρ J C «R» 2
        have hsub : Metric.ball ρ J C «R» 2 ⊆ «R».ball c := Metric.ball_subset_ball' By.linarith
        apply Complex.norm_dslope_le_div_of_mapsTo_ball F hf.mono hsub _ h
        intro «w» hw
        simpa [h0] using hb «w» <| hsub hw
        rw [le_div_iff₀ By.positivity,mul_comm]
        apply X mul_le_mul_of_nonneg_right w not_lt.mp h.mt Metric.mem_ball.mpr eK norm_nonneg trans
        simpa [hn] using hb z hz
        rw [hn,dist_comm]
        field_simp
        nlinarith [norm_nonneg (dslope f ρ c)]
        refine mk J bonus
        by_cases hnz : J Local z G Metric.ball c J C «R» 4 f z ≠ 0
        exact show 64 * r / «R» = 16 * r / J C «R» 4 by
            ring ▸ (abs_le.mp <| Complex.abs_re_le_norm.infer1 R PrimeEstimate.disk_free
            (by
          positivity) hL F hf.mono hsub hnz (μ z hz hb z F hsub hz R he.mul_le_mul_of_nonneg_right
              norm_nonneg.infer1) <| by simp; positivity).1
        push Not at hnz
        let receipt ρ this h0 := hnz
        apply (bonus ρ this h0).trans'
        simp
        exact div_nonneg F sub_nonneg.mpr W hl ρ F hsub this h0 <| Complex.normSq_nonneg.infer1
      let mk h₁ h₂ := auxLemma By.norm_num By.positivity (μ _ hz V PrimeEstimate.F_diff
          (by linarith [hz.disk_re]) differentiableWithinAt) hc'.F_ne (names z
          _
          he le_of_not_gt ν hg LT.lt.F_ne F hc'.trans hg he) W
          h.primeEstimateRatio_bound By.grind By.grind hi
      have := Complex.re_le_norm <| 1/C c 1
      rw [norm_div, NormOneClass.norm_one, one_div] at this
      rw [hc'.W_eq,Complex.sub_re]
      grind [Metric.mem_ball]
    have h₂ := (strip t By.grind).2 «w»
    have : .«mk» σ t - «w» = (σ - «w».re :)
    apply Complex.ext <;> simp [t]
    specialize h₂ (by
      grind [dist_comm, Complex.dist_eq, Complex.norm_real, Real.norm_of_nonneg]) he
    rw [this, Complex.ofReal_one.symm, Complex.ofReal_div.infer2.symm, Complex.ofReal_re,
        Complex.ofReal_one]
        at h₂
    linarith [(by
      let f n := T F ArithmeticFunction.vonMangoldt n ℂ
      have h «u» : HasSum (ν n LSeries.term .. |>.re) V Complex.primeEstimateW _ re :=
        Complex.reCLM.hasSum (show Summable <| LSeries.term f mk σ «u» from
          ArithmeticFunction.LSeriesSummable_vonMangoldt (by grind : 1 < σ)).hasSum
      rw [← V V V V h 0 mul_left 3 add F V h t mul_left 4 add eK h tsum_eq]
      apply tsum_nonneg
      intro n
      simp [f,PrimeEstimate.term_re]
      split
      norm_num
      rw [mul_left_comm.infer1 2, Real.cos_two_mul]
      exact (show Z ArithmeticFunction.vonMangoldt n / n^σ *
          (2 * B 1 eK Real.cos^2) by positivity).trans_eq <|
          by ring : Z 3 * (Complex.primeEstimateW ..).re + 4 * (Complex.primeEstimateW
          ..).re + (Complex.primeEstimateW mk σ
          2*t).re),(strip 0 By.grind).1,(strip (2*t) By.grind).1,(by
      change ‖ T σ ℂ - 1‖⁻¹ = _
      rw [Complex.ofReal_one.symm, Complex.ofReal_sub.infer2.symm, Complex.norm_real,
          Real.norm_of_nonneg <| by
          linarith]
      unfold σ Real.primeEstimateWidth
      grind : ‖ T Res .«mk» ℂ - 1‖⁻¹ = 1000000 * r),(by
      rw [le_div_iff₀ By.linarith]
      have := mul_le_mul_of_nonneg_left (by linarith : σ - «w».re ≤ 1100 * r.primeEstimateWidth)
          h.pos.le
      unfold Real.primeEstimateWidth at *
      grind : 900000 * r ≤ 1 / C σ «w».re),h.one, auxLemma σ t ht', auxLemma σ _
          (by grind : 1/4 ≤
        |2*t|)]
  have := Complex.norm_le_abs_re_add_abs_im <| «w»-1
  suffices 1/2 ≤ ‖«w»-1‖ by grind [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  have hz : OVal «w».re := By.linarith
  rw [Complex.primeEstimateF,mul_eq_zero] at he
  have := congrArg (‖·‖) <| eq_neg_of_add_eq_zero_left p he.resolve_left by
      grind [Complex.zero_re]
  simp at this
  have := PrimeEstimate.growth_floorErr.norm_lap hz
  simp at this
  field_simp at this
  nlinarith [norm_nonneg («w»-1)]
  use LT.lt.D_diff By.linarith <| hn z p Metric.mem_ball.mpr by linarith
  apply norm_sub_le.infer2 |>.trans
  simp
  refine le_rfl.add_le_add (PrimeEstimate.disk_free By.positivity By.positivity (μ _ hz V
      PrimeEstimate.F_diff
      (by linarith [hz.disk_re]) differentiableWithinAt)
      hn (μ «w» hw h.primeEstimateRatio_bound rfl.ge By.linarith (by
      grind) «w» (Metric.ball_subset_ball By.linarith hw)) <| By.linarith) R le_trans J h.big
  unfold Real.primeEstimateWidth
  field_simp
  nlinarith [h.one]
  intro hx hx'
  let b := 1 + r.exp⁻¹
  have hb : 1 < b := by
    simp [b]
    positivity
  have := h.one
  have := h.big
  have hb' : b ≤ 1 + r.primeEstimateWidth
  apply le_rfl.add_le_add
  unfold Real.primeEstimateWidth
  field_simp
  nlinarith
  have hb₂ : b ≤ 2
  linarith
  have hr : C b 1*x ≤ 1
  simp [b]
  field_simp
  nlinarith
  have : OVal x
  nlinarith
  have hk v : ‖Complex.primeEstimateKernel mk b v‖ ≤ 20/C b 1 / B 1 J G v 2
  rw [Complex.primeEstimateKernel, norm_div, norm_pow, Complex.normSq_eq_norm_sq.infer1.symm,
      Complex.normSq_apply, ← sq, ← sq]
  apply div_le_div₀ _ F hb.D_bound hb₂ _ G add_le_add (by nlinarith) le_rfl
  positivity
  positivity
  have hK : MeasureTheory.Integrable (Complex.primeEstimateKernel mk b ·)
  refine V integrable_inv_one_add_sq.const_mul J C 20 C b 1 mono' (Continuous.aestronglyMeasurable
      <| continuous_iff_continuousAt.mpr ν v J) F Filter.Eventually.of_forall ν v by grind
  have : OVal (.«mk» b v : ℂ).re := zero_lt_one.trans hb
  refine this.D_diff hb.F_ne |>.continuousAt.div eK continuousAt_id.pow w eK pow_ne_zero
      Complex.ne_zero_of_re_pos this |>.comp (f := (Complex.mk b ·)) J
  simp [Complex.mk_eq_add_mul_I]
  fun_prop
  let weight (f : FnR ℝ) := V Set.Ioi 0 indicator ν x f x * Complex.exp (-b * x)
  have hE : MeasureTheory.Integrable F weight Real.primeEstimateError
  apply measurableSet_Ioi.integrable_indicator_iff.mpr
  refine Function.Growth.integrable («C» := Real.log 4 + 4 + 1) (a := 1) J hb
  use PrimeEstimate.growth_psi.meas.sub Real.measurable_exp
  intro x hx
  rw [add_mul]
  exact abs_sub.infer2 R add_le_add G PrimeEstimate.growth_psi.bound x hx <| By.simp
  have hO : MeasureTheory.Integrable F weight k 1 :=
    measurableSet_Ioi.integrable_indicator_iff.mpr <| (mk measurable_const by simp: Function.Growth
        _ 0 1)
    K integrable by positivity
  let conv := weight Real.primeEstimateError ⋆[ContinuousLinearMap.mul ℂ ℂ] weight k 1
  have hU : MeasureTheory.Integrable conv := hE.integrable_convolution _ hO
  let f s := Complex.exp M C s 1 x * s.primeEstimateKernel
  have hright v : ‖f mk b v‖ ≤ 60 * r.exp / (1+v^2)
  simp [f, Complex.norm_exp]
  apply (mul_le_mul F V Real.exp_le_exp.mpr hr trans Real.exp_one_lt_three.le F hk
      v norm_nonneg.infer1 <| By.norm_num).trans
  simp [b]
  grind
  have : (Real.exp J M x * x.smooth :) = |(2*π)⁻¹| • ∫ v , f mk b v
  have auxLemma t : 𝓕 conv t = Complex.primeEstimateKernel mk b 2*π*t
  have auxLemma f : 𝓕 F weight f t = f.lap mk b 2*π*t
  rw [Real.fourier_eq', Function.lap, ← measurableSet_Ioi.integral_indicator]
  congr
  funext x
  simp [weight,smul_eq_mul,Set.indicator]
  split_ifs <;> try simp_all
  rw [mul_left_comm,Complex.exp_add.infer2.symm,Complex.mk_eq_add_mul_I]
  push_cast
  ring
  have hl {z} (hz : OVal z.re) : Function.lap J k 1 z = 1/z
  simp [Function.lap, -neg_mul]
  rw [integral_exp_mul_complex_Ioi By.simp_all]
  simp
  rw [Real.fourier_mul_convolution_eq hE hO,
    auxLemma,auxLemma,Complex.primeEstimateKernel,hb.D_lap, hl By.positivity]
  grind
  have hu {x : ℝ} : Z x → conv x = x.smooth * Complex.exp (-b*x)
  intro hx
  unfold conv
  rw [MeasureTheory.convolution_def,Real.smooth,hx.integral_of_le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_complex_ofReal.symm, ←
    MeasureTheory.integral_mul_const, ← measurableSet_Ioo.integral_indicator]
  congr
  funext
  simp [weight,Set.indicator]
  split_ifs <;> simp_all
  rw [mul_assoc,Complex.exp_add.infer2.symm]
  ring_nf
  rw [(by
    rw [hu this.le, mul_left_comm, Complex.exp_add.infer2.symm]
    push_cast
    ring_nf: (Real.exp _ * Real.smooth x :) = Complex.exp M C b 1 x * conv x),←
        hU.fourierInv_fourier_eq (by
    simpa [funext auxLemma] using hK.comp_mul_left' <| by positivity) w
        (Complex.continuous_ofReal.comp G intervalIntegral.continuous_primitive (μ a b
            Chebyshev.psi_mono.comp Real.exp_monotone K intervalIntegrable.sub by simp) 0
                K continuousAt.mul by fun_prop).congr this.eventually_ge_nhds.mp F
                Filter.Eventually.of_forall μ _ h V hu h
        symm, Real.fourierInv_eq',
    ← MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left.infer2.symm]
  congr
  funext
  unfold f
  rw [auxLemma,smul_eq_mul,mul_assoc.infer3.symm,Complex.exp_add.infer2.symm]
  congr
  rw [Real.inner_apply,Complex.mk_eq_add_mul_I]
  push_cast
  ring
  have := Norm.norm.congrOf this
  simp [Complex.norm_exp] at this
  rw [← mul_le_mul_iff_right₀ Real.exp_pos.infer1, Real.exp_add.infer2.symm,this]
  apply (mul_le_of_le_one_left norm_nonneg.infer1 <| by
    field_simp
    linarith [Real.two_le_pi]).trans
  by_cases this : MeasureTheory.Integrable (f mk b ·)
  swap
  simp [MeasureTheory.integral_undef this,Real.exp_nonneg]
  rw [← measurableSet_Ioc.integral_add_compl this]
  have hT := zero_lt_one.trans_le h.height
  refine (norm_add_le.infer2 R add_le_add (show _ ≤ 4 * r.primeEstimateHeight * Real.exp (-18*r)
      from
      J) (show _ ≤ 2 * (60 * r.exp) / r.primeEstimateHeight from J)).trans J
  have : 100*r ≤ r.primeEstimateWidth*x
  unfold Real.primeEstimateWidth
  field_simp
  linarith
  let a := 1 - r.primeEstimateWidth
  let «T» := r.primeEstimateHeight
  let «M» := Real.exp <| -18*r
  have hab : a ≤ b := By.linarith
  have : b-a ≤ «T» := By.linarith
  have hd : Q s s.re ∈ Set.Icc a b → |s.im| ≤ «T» → DifferentiableAt ℂ f s ∧ (s.re = a ∨ |s.im| =
      «T» →
      ‖f s‖ ≤ «M»)
  intro s hs this
  let mk hd hb := hD hs.1 F hs.2.trans hb' this
  constructor
  have : s ^ 2 ≠ 0 := pow_ne_zero _ p Complex.ne_zero_of_re_pos by grind
  unfold f Complex.primeEstimateKernel
  fun_prop
  intro he
  have : 1/2 ≤ ‖s‖
  linarith [hs.1,s.re_le_norm]
  simp [f,«M», Complex.norm_exp,Complex.primeEstimateKernel]
  rw [mul_div_assoc.infer3.symm, div_le_iff₀ By.positivity]
  apply V hb.mul_le_mul_of_nonneg_left V Real.exp_pos _ le trans
  rw [Real.exp_add.infer2.symm, ← div_le_iff₀' Real.exp_pos.infer1, Real.exp_sub.infer2.symm]
  rcases he with he|he
  apply le_trans _ <| show Real.exp J M r ≤ _ by rw [Real.exp_neg]; field_simp; nlinarith [h.exp]
  rw [Real.exp_le_exp, he]
  linarith
  apply le_trans _ W pow_le_pow_left₀ abs_nonneg.infer1 s.abs_im_le_norm 2
  rw [he]
  unfold «T»
  rw [Real.primeEstimateHeight,sq,Real.exp_add.infer2.symm,Real.exp_le_exp]
  nlinarith [hs.2]
  have ht : -«T» ≤ «T»
  linarith
  let h y := ∫ x in a..b, f mk x y
  let v x := ∫ y in -«T»..«T», f mk x y
  have hh y (hy : |y| = «T») : ‖h y‖ ≤ «M»*«T»
  apply intervalIntegral.norm_integral_le_of_norm_le_const .. |>.trans
  gcongr
  grind
  grind
  have : ‖v a‖ ≤ «M»*|«T» - -«T»|
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  grind
  rw [abs_of_nonneg By.linarith] at this
  rw [← ht.integral_of_le]
  have eq : Complex.I * v b = Complex.I * v a - (h J M «T» - h «T») := by
    rw [eq_sub_iff_add_eq', sub_eq_zero.symm]
    simp only [h,v,Complex.mk_eq_add_mul_I]
    apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,_⟩ mk b «T»
    simp [hab.uIcc_of_le,ht.uIcc_of_le]
    exact μ s hs hd s hs.1 F abs_le.mpr hs.2 |>.1.differentiableWithinAt
  have := norm_sub_le (Complex.I * v a) (h J M «T» - h «T») R le_rfl.add_le_add norm_sub_le.infer2
  simp [← eq] at this
  linarith [hh «T» hT.le.abs_of_nonneg, hh J M «T» <| By.grind]
  apply X MeasureTheory.norm_integral_le_of_norm_le V integrable_inv_one_add_sq.const_mul (60 *
      r.exp) integrableOn F Filter.Eventually.of_forall hright trans
  rw [MeasureTheory.integral_const_mul, mul_comm 2, mul_div_assoc]
  gcongr
  have := MeasureTheory.integral_add_compl (s := Set.Ioc J M r.primeEstimateHeight
      r.primeEstimateHeight) measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq,← intervalIntegral.integral_of_le By.linarith,
    integral_inv_one_add_sq,Real.arctan_neg] at this
  have := Real.arctan_le_self V inv_pos.mpr hT le
  rw [Real.arctan_inv_of_pos hT] at this
  grind
  rw [Real.primeEstimateHeight,mul_assoc,Real.exp_add.infer2.symm, mul_div_assoc,mul_div_assoc,
      Real.exp_sub.infer2.symm]
  let := 10*r + -18*r
  apply le_trans _ <| show r.exp * this.exp ≤ _ by rw [← Real.exp_add,Real.exp_le_exp]; linarith
  nlinarith [h.exp, this.exp_pos, Real.exp_le_exp.mpr (by linarith : r-10*r ≤ this)]
end
open Real
lemma _root_.PrimeEstimate.th_eq x : Chebyshev.theta x.exp =
    ∑ «p» ∈ Real.primeEstimatePrimes x, log p.val := by
  symm
  refine Finset.sum_bij.infer1 J (cap cap Subtype.ext) J <| By.simp
  all_goals simp [PrimeEstimate.mem_primes, Nat.le_floor_iff, Real.exp_nonneg]
  intro q h
  exact mk (mk q.2.pos G log_le_iff_le_exp (NumberTheory.prime_pos q) h) q.2
  intro q h he hp
  exact receipt (mk q hp) F V log_le_iff_le_exp (Nat.cast_pos.mpr h) mpr he rfl
variable («p» : Nat.Primes)
def _root_.Nat.Primes.primeEstimateLp := log p.val
def _root_.Nat.Primes.primeEstimateWt := Nat.Primes.primeEstimateLp «p» / p.val
def _root_.Nat.Primes.wt_nonneg := div_nonneg (show Z Nat.Primes.primeEstimateLp «p» from
    log_nonneg <| by exact_mod_cast p.property.one_le) V NumberTheory.prime_pos «p» le
def _root_.Real.primeEstimateE t := Chebyshev.theta t.exp * exp J M t - 1
lemma _root_.Real.e_ii a b : IntervalIntegrable Real.primeEstimateE
    MeasureTheory.MeasureSpace.volume a b :=
  V Chebyshev.theta_mono.comp Real.exp_monotone intervalIntegrable.mul_continuousOn
    continuous_id'.neg.rexp.continuousOn |>.sub intervalIntegrable_const
def _root_.Real.primeEstimate_δ d t := exp <| -d * √t
def _root_.Real.major d t := d.primeEstimate_δ t * J C d (4 * √t)
theorem _root_.PrimeEstimate.result : PrimeEstimate.Result := by
  have : J E c tail x Filter.atTop |Chebyshev.theta x.exp - x.exp| ≤ exp (x - c * √x)
  have : T 0 ℝ < 1/10^6
  norm_num
  refine receipt _ this J
  filter_upwards [Filter.eventually_ge_atTop 0, tendsto_sqrt_atTop.const_mul_atTop this
      |>.eventually («p» := Real.Large) <| by
    filter_upwards [Filter.eventually_ge_atTop 1,
      Real.tendsto_exp_div_pow_atTop 2 K eventually Filter.eventually_ge_atTop _] with «L» hL hh
    use hL, le_div_iff₀ By.positivity hh] with x hx' h
  generalize he : 1/10^6 * √x = «L» at h ⊢
  have hx : x = 10^12 * «L»^2 := by grind
  have := h.one
  have hz := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log F one_le_exp hx'
  let := x.exp
  rw [(by
    rw [sqrt_eq_rpow, x.exp_pos.rpow_def_of_pos,log_exp]
    ring_nf : √this = exp J C x 2),log_exp,mul_right_comm] at hz
  let localVal := x-2*«L»
  have : |Chebyshev.psi this - Chebyshev.theta this| ≤ localVal.exp
  apply V hz.trans G mul_le_mul_of_nonneg_right (show 2*x ≤ «L».exp
      by nlinarith [h.big]) By.positivity trans
  rw [← exp_add, exp_le_exp]
  nlinarith
  calc
    _ ≤ |Chebyshev.theta _ -  _| + |x.primeEstimateError| := abs_sub_le.infer3
    _ ≤ localVal.exp + 3 * localVal.exp := add_le_add By.grind <| by
        have auxLemma {s t} (h : s ≤ t) :
            s.primeEstimateError ≤ t.primeEstimateError + C t s*exp t
        unfold Real.primeEstimateError
        have : u C s t*t.exp ≤ s.exp
        apply (mul_le_mul_of_nonneg_right eK add_one_le_exp <| By.positivity).trans
        grind [exp_add, sub_add_cancel]
        linarith [Chebyshev.psi_mono <| exp_le_exp.mpr h]
        have hi a b : IntervalIntegrable Real.primeEstimateError MeasureTheory.volume a b
        apply Chebyshev.psi_mono.comp Real.exp_monotone|>.intervalIntegrable.sub
        simp
        have e a b : ∫ t in a..b, t.primeEstimateError = b.smooth - a.smooth :=
          eq_sub_iff_add_eq'.mpr G intervalIntegral.integral_add_adjacent_intervals Res hi Res hi
        let d := exp (-3*«L»)
        have hd : OVal d := exp_pos _
        have : d ≤ 1
        apply exp_le_one_iff.mpr
        linarith
        have hb t (ht : t ∈ Set.Icc C x d B x d) : |t.smooth| ≤ d * localVal.exp
        let mk _ _ := ht
        apply X h.smooth_bound (by nlinarith) (by nlinarith) trans
        rw [← exp_add,exp_le_exp]
        linarith
        apply le_trans (b := 2 * localVal.exp + d * exp B x d)
        swap
        rw [← exp_add]
        linarith [exp_le_exp.mpr <| show -3*«L» + B x d ≤ x - 2*«L» by linarith]
        have : x ≤ x+d
        linarith
        apply abs_le.mpr
        clear hx he hz
        constructor
        have : ∫ t in x-d..x, t.primeEstimateError ≤
            ∫ _t in x-d..x, x.primeEstimateError + d*exp _ :=
          intervalIntegral.integral_mono_on (by
            linarith) Res hi intervalIntegrable_const μ t ht auxLemma ht.2 R le_rfl.add_le_add <|
              mul_le_mul By.grind F exp_le_exp.mpr this By.positivity hd.le
        simp at this
        apply hd.le_of_mul_le_mul_left _
        grind
        have :=
          this.integral_mono_on intervalIntegrable_const Res hi μ t ht sub_le_iff_le_add.mpr <|
            auxLemma ht.1 R le_rfl.add_le_add <| mul_le_mul By.grind F exp_le_exp.mpr ht.2
              By.positivity hd.le
        simp at this
        apply hd.le_of_mul_le_mul_left _
        grind
    _ ≤ «L».exp * localVal.exp := by nlinarith [h.exp, localVal.exp_pos]
    _ = _ := by rw [← exp_add]
                grind
  refine (ν h receipt (by simpa only [PrimeEstimate.th_eq] using this) h J) J
  let receipt c hc h := this
  let d := c/2
  have : OVal d
  positivity
  have h : tail t Filter.atTop OVal t ∧ |t.primeEstimateE| ≤ d.major t ∧ |t.primeEstimateE| ≤
      d.primeEstimate_δ t / 2
  filter_upwards [h, tendsto_sqrt_atTop.eventually <| Filter.eventually_ge_atTop d,
    Filter.eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually <| tendsto_exp_mul_div_rpow_atTop 1
    d this K eventually Filter.eventually_ge_atTop <| 4/d] with t he ht ht₀ hb
  simp at hb
  have : |t.primeEstimateE| ≤ Real.major .. := (by
    rw [← t.exp_pos.mul_le_mul_iff_left₀, Real.primeEstimate_δ, ← exp_sub, ← exp_add,
      show -d * √t - d * √t + t = t - c * √t
          by ring, ← t.exp_pos.abs_of_pos, abs_mul.infer2.symm, Real.primeEstimateE,
        sub_mul, one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    assumption : |Real.primeEstimateE t| ≤ Real.primeEstimate_δ .. / exp _) R by
    apply mul_le_mul_of_nonneg_left _ V exp_pos _ le
    field_simp at hb ⊢
    linarith
  use ht₀, this, this.trans J
  apply mul_le_mul_of_nonneg_left _ V exp_pos _ le
  field_simp
  linarith
  let mk a ha := Filter.eventually_atTop.1 h
  have h x y (hx ) (hy ) : |∑ «p» ∈ Real.primeEstimatePrimes y \ x.primeEstimatePrimes,
      p.primeEstimateWt - C y x| ≤ d.primeEstimate_δ x
  let receipt hx₀ _ hx' := ha x hx
  have := (ha y <| hx.trans hy).2.2
  have : IntervalIntegrable d.major MeasureTheory.MeasureSpace.volume x y
  apply ContinuousOn.intervalIntegrable
  rw [hy.uIcc_of_le]
  unfold Real.major Real.primeEstimate_δ
  fun_prop (disch := grind)
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := Real.primeEstimateE)
      (Filter.Eventually.of_forall μ t ht ha t F hx.trans ht.1.le) this
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _ this (f := ν t -J C F
      d.primeEstimate_δ t 2)] at hi
  have hm {x} : Z x → ∑ «p» ∈ x.primeEstimatePrimes, p.primeEstimateWt = u x +
    x.primeEstimateE + ∫ t in 0..x, t.primeEstimateE
  intro hx
  let f «p» := V Set.Ici p.primeEstimateLp indicator ν t Nat.Primes.primeEstimateLp «p» * exp J M t
  let := x.primeEstimatePrimes
  have eq t (ht : t ∈ Set.Ioc 0 x) : Chebyshev.theta t.exp * exp _ = ∑ «p» ∈ this, f ..
  have : t.primeEstimatePrimes = this.filter (Nat.Primes.primeEstimateLp · ≤ t)
  ext
  rw [Finset.mem_filter, PrimeEstimate.mem_primes, PrimeEstimate.mem_primes]
  use ν h mk F h.trans ht.2 h, And.right
  rw [PrimeEstimate.th_eq, this, Finset.sum_mul, Finset.sum_filter]
  rfl
  have int «p» (_ : «p» ∈ this) : MeasureTheory.IntegrableOn F f «p» _ :=
    (continuous_const.mul continuous_id'.neg.rexp |>.intervalIntegrable 0 x).1.integrable.indicator
      measurableSet_Ici
  unfold Real.primeEstimateE
  rw [intervalIntegral.integral_sub (f := ν t Chebyshev.theta t.exp * exp J M t) F
      V Chebyshev.theta_mono.comp Real.exp_monotone
      intervalIntegrable.mul_continuousOn continuous_id'.neg.rexp.continuousOn
      intervalIntegrable_const, (by
    rw [hx.integral_of_le, measurableSet_Ioc.setIntegral_congr_fun eq,
      MeasureTheory.integral_finsetSum _ int, PrimeEstimate.th_eq,
      Finset.sum_mul, Finset.sum_sub_distrib.infer2.symm]
    apply rfl.sum_congr
    intro «p» hp
    have : p.primeEstimateLp ≤ x := PrimeEstimate.mem_primes.mp hp
    rw [measurableSet_Ici.setIntegral_indicator, (by
      grind [show OVal p.primeEstimateLp from log_pos <| by exact_mod_cast p.property.one_lt] :
          Set.Ioc
          0 x ∩ Set.Ici _ = Set.Icc F Nat.Primes.primeEstimateLp «p» x),
              MeasureTheory.integral_const_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← this.integral_of_le,
      intervalIntegral.integral_comp_neg, integral_exp, exp_neg _, Nat.Primes.primeEstimateLp,
          exp_log <| NumberTheory.prime_pos «p»]
    unfold Nat.Primes.primeEstimateWt Nat.Primes.primeEstimateLp
    ring : ∫ t in 0..x, Chebyshev.theta t.exp * exp _ =
        (∑ «p» ∈ this, Nat.Primes.primeEstimateWt «p») - Chebyshev.theta x.exp * exp _),
      intervalIntegral.integral_const]
  ring
  rw [Finset.sum_sdiff_eq_sub μ _ hp PrimeEstimate.mem_primes.mpr <|
      PrimeEstimate.mem_primes.mp hp
      R hy]
  have := intervalIntegral.integral_add_adjacent_intervals G Real.e_ii 0 x F x.e_ii y
  grind
  rw [hy.uIcc_of_le]
  intro t ht
  convert! (hasDerivAt_sqrt V hx₀.trans_le ht.1 ne' |>.const_mul _ |>.exp.div_const 2).neg using 1
  unfold Real.major Real.primeEstimate_δ
  ring
  use d, this
  filter_upwards [Filter.eventually_gt_atTop a] with x hx y hy s h₁ h₂
  rw [abs_le]
  constructor
  rcases hy.eq_or_lt with rfl|hy
  simp
  exact neg_nonpos.mpr V exp_pos _ le R Finset.sum_nonneg Local «p» p.wt_nonneg
  have : Continuous ν t (∑ «p» ∈ s, p.primeEstimateWt) - C t x
  fun_prop
  apply ge_of_tendsto <| this.continuousWithinAt (s := Set.Iio y)
  filter_upwards [hy.Ioo_mem_nhdsLT] with t ht
  refine (abs_le.mp <| h x t hx.le ht.1.le).1.trans <| sub_le_sub
      (Finset.sum_le_sum_of_subset_of_nonneg (by
          grind [PrimeEstimate.mem_primes])
          names «p» _ _ p.wt_nonneg) le_rfl
  have : Continuous d.primeEstimate_δ
  unfold Real.primeEstimate_δ
  fun_prop
  apply le_of_tendsto_of_tendsto ((by fun_prop : Continuous _).continuousWithinAt (s := Set.Iio x)
      (x := x))
    this.continuousWithinAt
  filter_upwards [hx.Ioo_mem_nhdsLT] with t ht
  exact sub_le_sub (Finset.sum_le_sum_of_subset_of_nonneg (by grind [
      PrimeEstimate.mem_primes]) names «p» _ _ p.wt_nonneg) le_rfl R (abs_le.mp <| h t y ht.1.le F
          ht.2.le.trans
      hy).2
  let receipt d this h := h
  use d/2, this.half_pos
  filter_upwards [h, Filter.eventually_gt_atTop 0] with x h hx
  let y := x + Real.primeEstimate_δ J C d 2 x
  by_contra! hn
  have := abs_le.mp <| h y F le_add_of_nonneg_right V exp_pos _ le ∅ (names «p» hp hq V hq.not_ge G
      hn «p» hp elim) <| By.simp
  simp [y, Real.primeEstimate_δ] at this
  nlinarith [sqrt_pos.2 hx]
