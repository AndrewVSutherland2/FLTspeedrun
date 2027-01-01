-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M151
set_option maxHeartbeats 800000
noncomputable section
variable {s : ℂ}
section
  -- From OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/PrimeEstimate/Right.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (f : ℝ → ℝ)
def _root_.Function.lap s :=
  ∫ x in Set.Ioi 0, f x * Complex.exp (-s * x)
structure _root_.Function.Growth a C where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a * x)
section
variable {a C f} (h : Function.Growth f a C)
include h
lemma _root_.Function.Growth.bound_mul s x (hx : 0 ≤ x) : ‖f x * Complex.exp (-s * x)‖ ≤ C
    * Real.exp ((a - s.re) * x) := by
  simpa [Complex.norm_exp, sub_eq_add_neg, add_mul, Real.exp_add, mul_assoc.infer3.symm] using
    mul_le_mul_of_nonneg_right (h.bound x hx) (Real.exp_nonneg _)
lemma _root_.Function.Growth.integrable (hs : a < s.re) : MeasureTheory.Integrable (fun x => f x
    * Complex.exp (-s * x))
        (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioi 0)) := by
  have := h.meas
  apply
    integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0 |>.integrable.const_mul C |>.mono' _
      (measurableSet_Ioi.ae_restrict_mem.mono fun x hx => h.bound_mul s x hx.le)
  fun_prop
lemma _root_.Function.Growth.norm_lap : a < s.re → ‖f.lap s‖ ≤ C / (s.re - a) := fun hs => by
  apply
    (MeasureTheory.norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
        (measurableSet_Ioi.ae_restrict_mem.mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi <| sub_neg.mpr hs,
    MulZeroClass.mul_zero, Real.exp_zero, neg_div, div_neg.infer1.symm, neg_sub, mul_one_div]
omit h in
lemma _root_.Function.Growth.lap_sub_exp (hf : Function.Growth f 1 C) (hs : 1 < s.re) :
    Function.lap (fun x => f x - x.exp) s = f.lap s - 1 / (s - 1) := by
  simpa [←
    (by
      simp_rw [Function.lap, Complex.ofReal_exp, Complex.exp_add.infer2.symm,
        one_add_mul.infer2.symm]
      rw [integral_exp_mul_complex_Ioi (by simp_all)]
      grind [Complex.ofReal_zero, Complex.exp_zero] : Function.lap Real.exp s = 1 / (s - 1)),
  Function.lap, sub_mul] using
  MeasureTheory.integral_sub (hf.integrable hs) <|
    Function.Growth.integrable (C := 1) ⟨Real.measurable_exp, by simp⟩ hs
end
lemma _root_.Function.Growth.lseries_lap {f C s} (c : FnR ℕ) :
    (∀ n, 0 ≤ c n) →
      Function.Growth f 1 C →
        (∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) →
          1 < s.re → LSeries (c ·) s = s * f.lap s := fun hc hf he hs => by
            rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ←
              (by norm_num : Real.exp '' Set.Ioi 0 = Set.Ioi 1),
              MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
                (fun x _ => x.hasDerivAt_exp.hasDerivWithinAt) Real.exp_injective.injOn]
            congr 1
            refine measurableSet_Ioi.setIntegral_congr_fun fun x _ => ?_
            rw [x.exp_pos.abs_of_pos, Complex.real_smul, he, Complex.ofReal_sum, mul_left_comm,
              Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log
                  (by positivity), Real.log_exp,
              Complex.ofReal_exp, Complex.exp_add.infer2.symm]
            grind
            exact Asymptotics.IsBigO.of_bound C <|
                (Filter.eventually_ge_atTop 1).mono fun n hn => by
              have := hf.bound.infer1 (Real.log_nonneg (Nat.one_le_cast.mpr hn))
              rw [he, one_mul, Real.exp_log <| Nat.cast_pos.mpr hn] at this
              simp_all
open ArithmeticFunction Chebyshev
def _root_.Real.primeEstimateA : ℝ → ℝ := fun x => ⌊x.exp⌋₊
lemma _root_.PrimeEstimate.growth_A : Real.primeEstimateA.Growth 1 1 :=
  ⟨measurable_from_top.comp (Nat.measurable_floor.comp Real.measurable_exp), fun x _ => by
    simpa [Real.primeEstimateA] using Nat.floor_le x.exp_pos.le⟩
lemma _root_.PrimeEstimate.growth_floorErr :
    Function.Growth (fun x => x.primeEstimateA - x.exp) 0 1 :=
        ⟨PrimeEstimate.growth_A.meas.sub Real.measurable_exp, fun x => by grind
        [Real.exp_zero, Real.primeEstimateA, Nat.lt_floor_add_one x.exp, x.exp_pos.le.floor_le]⟩
def _root_.Complex.primeEstimateF s :=
  s * (1 + (s - 1) * Function.lap (fun x => x.primeEstimateA - x.exp) s)
lemma _root_.PrimeEstimate.F_diff : 0 < s.re → DifferentiableAt ℂ Complex.primeEstimateF s :=
    fun hs => by
  refine
    differentiableAt_id.mul <|
      (differentiableAt_const.infer1).add (differentiableAt_id.sub_const.infer1.mul ?_)
  have := PrimeEstimate.growth_A.meas
  refine
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds <| half_lt_self hs)
          (Filter.Eventually.of_forall fun _ => ?_) (PrimeEstimate.growth_floorErr.integrable hs)
          ?_ ?_
          (integrableOn_rpow_mul_exp_neg_mul_rpow zero_lt_one.neg_lt_self zero_lt_one <|
              half_pos hs).integrable
          (Filter.Eventually.of_forall fun x z _ =>
            Complex.hasDerivAt_exp.infer1.comp z ((hasDerivAt_id' z).neg.mul_const x) |>.const_mul
              _) |>.2 |>.differentiableAt
  fun_prop
  fun_prop
  filter_upwards [measurableSet_Ioi.ae_restrict_mem] with x hx z hz
  rw [Real.rpow_one, mul_assoc.infer3.symm, norm_mul, mul_comm]
  refine
    mul_le_mul (by simp [abs_of_pos hx.out])
      (PrimeEstimate.growth_floorErr.bound_mul z x hx.le |>.trans ?_) norm_nonneg.infer1 hx.le
  simpa using mul_le_mul_of_nonneg_right (show s.re / 2 < z.re from hz).le hx.le
variable (hs : 1 < s.re) (hs₂ : s.re ≤ 2)
include hs
lemma _root_.LT.lt.sub_one_ne : s - 1 ≠ 0 := by grind [Complex.one_re]
lemma _root_.LT.lt.F_eq : s.primeEstimateF = (s - 1) * riemannZeta s := by
  erw [hs.LSeries_one_eq_riemannZeta.symm,
    PrimeEstimate.growth_A.lseries_lap _ (Function.const.infer1 zero_le_one)
      (by simp [Real.primeEstimateA]) hs,
    Complex.primeEstimateF, PrimeEstimate.growth_A.lap_sub_exp hs]
  grind [LT.lt.sub_one_ne]
lemma _root_.LT.lt.F_ne : s.primeEstimateF ≠ 0 := by
  simpa [hs.F_eq] using hs.sub_one_ne.mul_ne_zero hs.riemannZeta_ne_zero_of_one_lt_re
def _root_.Complex.primeEstimateW s :=
  LSeries (Λ ·) s
def _root_.LT.lt.W_eq : s.primeEstimateW = 1 / (s - 1) - logDeriv Complex.primeEstimateF s := by
  have : Complex.primeEstimateF =ᶠ[nhds s] fun z => _ :=
    Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
      fun _ => LT.lt.F_eq
  rw [Complex.primeEstimateW, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply, this.deriv_eq, hs.F_eq,
    deriv_fun_mul (by fun_prop) (differentiableAt_riemannZeta (sub_ne_zero.mp hs.sub_one_ne)),
    deriv_sub_const, deriv_id'']
  grind [hs.sub_one_ne, hs.riemannZeta_ne_zero_of_one_lt_re]
def _root_.PrimeEstimate.growth_psi :
    Function.Growth (fun xc => ψ (Real.exp xc)) 1 <| Real.log 4 + 4 :=
        ⟨psi_mono.measurable.comp Real.measurable_exp, by grind
        [psi_nonneg, psi_le_const_mul_self, Real.exp_pos]⟩
def _root_.Real.primeEstimateError x :=
  ψ x.exp - Real.exp x
def _root_.Complex.primeEstimateD s :=
  -1 - logDeriv Complex.primeEstimateF s
def _root_.LT.lt.D_lap : s.primeEstimateD = s * Real.primeEstimateError.lap s := by
  unfold Real.primeEstimateError
  have := hs.W_eq
  rw [Complex.primeEstimateW,
    PrimeEstimate.growth_psi.lseries_lap _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      (fun _ => rfl) hs] at this
  rw [Complex.primeEstimateD, PrimeEstimate.growth_psi.lap_sub_exp hs]
  grind [LT.lt.sub_one_ne]
def _root_.LT.lt.D_diff :
    0 < s.re → s.primeEstimateF ≠ 0 → DifferentiableAt ℂ Complex.primeEstimateD s :=
        fun hs hne => by
      have : AnalyticAt ℂ Complex.primeEstimateF s :=
        DifferentiableOn.analyticAt (fun _ h => PrimeEstimate.F_diff h |>.differentiableWithinAt) <|
          (isOpen_lt (continuous_const (y := 0)) Complex.continuous_re).mem_nhds hs
      exact this.deriv.div this hne |>.differentiableAt.const_sub _
variable (g : FnR ℕ)
def _root_.PrimeEstimate.term_re s n :
    (LSeries.term (g ·) s n).re =
      if n = 0 then 0 else g n / n ^ s.re * Real.cos (Real.log n * s.im) := by
  rw [LSeries.term_def]
  split
  rfl
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ‹_›), div_eq_mul_inv,
    Complex.exp_neg.infer1.symm, Real.rpow_def_of_pos (by positivity)]
  simp [Complex.exp_re, Complex.log_re, Complex.log_im, Real.exp_neg]
  ring
include hs₂
lemma _root_.LT.lt.norm_series_le {f} (hfg : ∀ n, ‖f n‖ ≤ g n) (hg : LSeriesSummable (g ·) s.re)
    {G C} :
    Function.Growth G 1 C →
      LSeries (g ·) s.re = s.re * G.lap s.re → ‖LSeries f s‖ ≤ 2 * C / (s.re - 1) := fun hG he => by
        refine
          (tsum_of_norm_bounded (Complex.reCLM.hasSum hg.hasSum) fun n => ?_).trans <|
            (Complex.re_le_norm (LSeries ..)).trans ?_
        simp [PrimeEstimate.term_re, LSeries.norm_term_eq]
        split <;> gcongr
        exact hfg n
        simpa [he, mul_div_assoc] using
          norm_mul_le_of_le
            ((Complex.norm_real s.re).trans_le <|
              (Real.norm_of_nonneg (zero_lt_one.trans hs).le).trans_le hs₂)
            (hG.norm_lap (s := s.re) hs)
lemma _root_.LT.lt.D_bound : ‖s.primeEstimateD‖ ≤ 20 / (s.re - 1) := by
  rw [show s.primeEstimateD = s.primeEstimateW - (s - 1)⁻¹ - 1 by
      grind [hs.W_eq, Complex.primeEstimateD]]
  apply
    (norm_sub_le_of_le
        (norm_sub_le_of_le
            (hs.norm_series_le hs₂ _
              (by simp [ArithmeticFunction.vonMangoldt_nonneg.abs_of_nonneg])
              (ArithmeticFunction.LSeriesSummable_vonMangoldt hs) PrimeEstimate.growth_psi
              (PrimeEstimate.growth_psi.lseries_lap _
                (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (fun _ => rfl) hs)) <|
          (norm_inv (s - 1)).trans_le <| inv_anti₀ (sub_pos.mpr hs) <| Complex.re_le_norm (s - 1))
        NormOneClass.norm_one.le).trans
  field_simp
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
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
/-!# Prime number theorem estimates for Beal (partial summation and completion)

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
variable {r x} {f : ℂ → ℂ}
theorem _root_.PrimeEstimate.disk_free (hR : 0 < r) (hL : 0 < x)
    (hf : DifferentiableOn ℂ f (r.ball s)) (hn : ∀ z ∈ r.ball s, f z ≠ 0)
    (hb : ∀ z ∈ r.ball s, ‖f z‖ ≤ x.exp * ‖f s‖) {z} :
    Dist.dist z s ≤ r / 4 → ‖logDeriv f z‖ ≤ 16 * x / r := fun _ => by
      have := hf.deriv Metric.isOpen_ball |>.div hf hn
      let ⟨g, hc0, hg⟩ := this.isExactOn_ball.with_val_at s 0
      have hgd : DifferentiableOn .. := fun w hw =>
        hg w hw |>.differentiableAt.differentiableWithinAt
      let ⟨a, ha, he⟩ :=
        logDeriv_eqOn_iff hf hgd.cexp Metric.isOpen_ball convex_ball.infer2.isPreconnected (by simp)
            hn <|
          fun w hw => by
            symm
            simp [logDeriv_apply, hg w hw |>.cexp.deriv]
      have hre w hw := by
        have := hb w hw
        rw [he hw, he <| Metric.mem_ball_self hR] at this
        simp [hc0, Complex.norm_exp] at this
        rw [mul_comm x.exp] at this
        exact Real.exp_le_exp.mp (mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha) this)
      let localVal := Metric.ball z (r / 4)
      have hsub : localVal ⊆ r.ball s := Metric.ball_subset_ball' (by linarith)
      have : z ∈ localVal
      apply Metric.mem_ball_self
      positivity
      have hnorm w (hw : w ∈ localVal) := by
        have : ‖w - s‖ < r / 2
        rw [dist_eq_norm_sub.infer2.symm]
        linarith [Metric.mem_ball.mp hw, dist_triangle w z s]
        have : Set.MapsTo (· + s) (r.ball 0) (r.ball s) :=
          fun _ => by simpa
        have :=
          Complex.borelCaratheodory_zero hL (by fun_prop) (fun u hu => hre.infer1 <| this hu) hR
            (mem_ball_zero_iff.mpr (by linarith)) (by simpa)
        simp at this
        exact
          this.trans <|
            (div_le_iff₀ (by linarith)).mpr <| mul_le_mul_of_nonneg_left (by linarith)
                (by positivity)
      apply
        (hg z (hsub this)).deriv ▸
          show 16 * x / r = 4 * x / (r / 4) by ring ▸
            Complex.norm_deriv_le_div_of_mapsTo_ball (hgd.mono hsub) _ (by positivity)
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm_sub]
      linarith [hnorm z this, hnorm w hw, norm_sub_le (g w) <| g z]
structure _root_.Real.Large (L : ℝ) where
  one : 1 ≤ L
  big : 10 ^ 24 * L ^ 2 ≤ L.exp
def _root_.Real.primeEstimateWidth (L : ℝ) :=
  1 / (10 ^ 9 * L)
def _root_.Real.primeEstimateHeight L :=
  Real.exp <| 10 * L
lemma _root_.Membership.mem.disk_re : x ∈ r.ball s → s.re - r < x.re := by
  grind [Complex.re_le_norm (s - x), Complex.sub_re, Complex.dist_eq, dist_comm, Metric.mem_ball]
open FourierTransform Convolution
open scoped Real
def _root_.Complex.primeEstimateKernel s :=
  Complex.primeEstimateD s / s ^ 2
def _root_.Real.smooth x :=
  ∫ t in 0..x, t.primeEstimateError
variable (h : Real.Large r)
include h
def _root_.Real.Large.pos :=
  zero_lt_one.trans_le h.one
lemma _root_.Real.Large.exp : 10 ^ 24 ≤ r.exp :=
  Trans.trans (le_mul_of_one_le_right (by norm_num) h.one.one_le_pow₀) h.big
lemma _root_.Real.Large.width_pos : 0 < r.primeEstimateWidth := by
  simp_all [h.pos, Real.primeEstimateWidth]
lemma _root_.Real.Large.width_le : r.primeEstimateWidth ≤ 1 / 10 ^ 9 :=
  one_div_le_one_div_of_le (by positivity) <|
    le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg 10) 9) h.one
lemma _root_.Real.Large.height : 1 ≤ r.primeEstimateHeight := Real.one_le_exp <| by linarith [h.one]
lemma _root_.Real.Large.primeEstimateRatio_bound :
    1 + r.primeEstimateWidth ≤ s.re →
      s.re ≤ 2 →
        |s.im| ≤ 4 * r.primeEstimateHeight →
          ∀ z ∈ Metric.ball s (1 / 2),
            ‖z.primeEstimateF‖ ≤ Real.exp (21 * r) * ‖s.primeEstimateF‖ := by
  intro hc hc₂ hi z hz
  have hs : 1 < s.re := by linarith [h.width_pos]
  have := h.height
  have hzsmall : ‖z‖ ≤ 7 * r.primeEstimateHeight
  have := s.norm_le_abs_re_add_abs_im
  grind [Metric.mem_ball, dist_zero_right, dist_triangle z s 0]
  have hL : s.re - 1 ≤ ‖s.primeEstimateF‖ * (2 * 1 / (s.re - 1))
  apply (Complex.re_le_norm (s - 1)).trans
  rw [←
    (by
      rw [hs.F_eq, ← hs.LSeries_one_eq_riemannZeta, mul_assoc, LSeries_one_mul_Lseries_moebius hs,
        mul_one] :
      Complex.primeEstimateF s * LSeries .. = s - 1),
    norm_mul]
  gcongr
  apply
    hs.norm_series_le hc₂ _ _ (LSeriesSummable_one_iff.mpr hs) PrimeEstimate.growth_A <|
      PrimeEstimate.growth_A.lseries_lap _ (Function.const _ zero_le_one)
        (by simp [Real.primeEstimateA]) hs
  intro
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one
  rw [mul_div_assoc.infer3.symm, le_div_iff₀ (sub_pos.mpr hs)] at hL
  let localVal := r.exp * ‖s.primeEstimateF‖
  have : 140 ≤ localVal
  apply
    le_trans.infer1 <|
      h.big.mul_le_mul
        (by
          rw [div_le_iff₀ (by norm_num)]
          apply
            (h.width_pos.le.pow_le_pow_left₀ (show r.primeEstimateWidth ≤ s.re - 1 by linarith)
                2).trans
          simpa [sq] using hL : r.primeEstimateWidth ^ 2 / 2 ≤ ‖s.primeEstimateF‖)
        (div_nonneg (sq_nonneg _) zero_le_two) (Real.exp_pos _).le
  have := h.pos
  unfold Real.primeEstimateWidth
  field_simp
  norm_num
  refine le_trans (b := ‖z‖ * (1 + (‖z‖ + 1) * 2)) ?_ ?_
  swap
  calc
    _ ≤ 7 * r.primeEstimateHeight * (20 * r.primeEstimateHeight) := by
      nlinarith [hzsmall, h.height, norm_nonneg z]
    _ = r.primeEstimateHeight ^ 2 * 140 := by ring
    _ ≤ r.primeEstimateHeight ^ 2 * localVal := by gcongr
    _ = _ := by
      rw [Real.primeEstimateHeight, sq, mul_assoc.infer3.symm, Real.exp_add.infer2.symm,
        Real.exp_add.infer2.symm, show 10 * r + 10 * r + r = 21 * r by ring]
  have : 1 / 2 ≤ z.re := by linarith [hz.disk_re]
  rw [Complex.primeEstimateF, norm_mul]
  gcongr
  apply norm_add_le.infer2.trans
  simp
  gcongr
  simpa using norm_sub_le z 1
  apply PrimeEstimate.growth_floorErr.norm_lap (by linarith) |>.trans
  rw [div_le_iff₀ (by linarith)]
  linarith
theorem _root_.Real.Large.smooth_bound :
    10 ^ 11 * r ^ 2 ≤ x → x ≤ 10 ^ 13 * r ^ 2 → |x.smooth| ≤ Real.exp (x - 6 * r) := by
  have := h.width_pos
  have := h.width_le
  have := h.height
  have := h.pos
  have hD {z} :
    1 - r.primeEstimateWidth ≤ z.re →
      z.re ≤ 1 + r.primeEstimateWidth →
        |z.im| ≤ r.primeEstimateHeight →
          DifferentiableAt ℂ Complex.primeEstimateD z ∧ ‖z.primeEstimateD‖ ≤ r.exp
  intro hl hr hi
  let c : ℂ := ⟨1 + r.primeEstimateWidth, z.im⟩
  have : Dist.dist z c ≤ 2 * r.primeEstimateWidth
  rw [Complex.dist_eq]
  apply Complex.norm_le_abs_re_add_abs_im.infer1 |>.trans
  grind [Complex.sub_re, Complex.sub_im]
  have hn w (hw : w ∈ Metric.ball c (8 * r.primeEstimateWidth)) : w.primeEstimateF ≠ 0
  have := hw.disk_re
  have : |w.im| ≤ 2 * r.primeEstimateHeight
  have := Complex.abs_im_le_norm <| w - c
  rw [Complex.sub_im] at this
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  linarith [abs_sub_abs_le_abs_sub w.im c.im]
  have auxLemma σ t (ht : 1 / 4 ≤ |t|) : ‖(.mk σ t : ℂ) - 1‖⁻¹ ≤ 4
  apply
    (inv_anti₀ (by norm_num)
        (ht.trans (by simpa using Complex.abs_im_le_norm <| .mk .. - 1))).trans
  norm_num
  intro he
  have := le_of_not_gt fun xc => LT.lt.F_ne xc he
  let t := w.im
  suffices ht' : 1 / 4 ≤ |t| by
    let σ := 1 + 1000 * r.primeEstimateWidth
    have strip t (hi : |t| ≤ 4 * r.primeEstimateHeight) :
      let c : ℂ := .mk σ t
      c.primeEstimateW.re ≤ ‖c - 1‖⁻¹ + 2688 * r ∧
        ∀ ρ,
          Dist.dist ρ c < 1 / 8 →
            ρ.primeEstimateF = 0 →
              c.primeEstimateW.re ≤ ‖c - 1‖⁻¹ + 2688 * r - (1 / (c - ρ)).re := by
      intro c
      have hc' : 1 < c.re := by grind
      have auxLemma {f : ℂ → ℂ} {R r} :
        0 < R →
          0 < r →
            DifferentiableOn ℂ f (R.ball c) →
              f c ≠ 0 →
                (∀ z ∈ R.ball c, f z = 0 → z.re ≤ c.re) →
                  (∀ z ∈ R.ball c, ‖f z‖ ≤ r.exp * ‖f c‖) →
                    -(64 * r / R) ≤ (logDeriv f c).re ∧
                      ∀ ρ ∈ Metric.ball c (R / 4),
                        f ρ = 0 → (1 / (c - ρ)).re - 64 * r / R ≤ (logDeriv f c).re := by
        intro hR hL hf hc hl hb
        let ⟨n, hn⟩ := pow_unbounded_of_one_lt r.exp ((by norm_num) : (1 : ℝ) < 2)
        have hm := r.exp_pos
        generalize he : r.exp = m at hn hb hm
        replace he := he.symm.le
        have hsub : Metric.ball c (R / 4) ⊆ R.ball c := Metric.ball_subset_ball (by linarith)
        induction n generalizing f m
        have := hb c (Metric.mem_ball_self hR)
        nlinarith [norm_pos_iff.mpr hc]
        rename_i ih
        have bonus ρ (hr : ρ ∈ Metric.ball c (R / 4)) (h0 : f ρ = 0) :
          (1 / (c - ρ)).re - 64 * r / R ≤ (logDeriv f c).re
        let g := dslope f ρ
        have hprod w : (w - ρ) * g w = f w
        simpa [h0] using sub_smul_dslope f ρ w
        obtain ⟨hc₁, hc₂⟩ := mul_ne_zero_iff.mp <| by rwa [hprod]
        have hg :=
          (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (hsub hr))).mpr hf
        rw [pow_succ] at hn
        have :=
          logDeriv_mul (f := (· - ρ)) c hc₁ hc₂ (by fun_prop)
            (hg.differentiableAt (Metric.ball_mem_nhds c hR))
        rw [show _ * g = f from funext hprod] at this
        rw [this, logDeriv_apply, deriv_sub_const, deriv_id'']
        refine
          le_rfl.add_le_add <|
            ih hg hc₂ (by grind) (m / 2) ((div_lt_iff₀ zero_lt_two).mpr hn) ?_ (half_pos hm) <|
              (half_le_self hm.le).trans he
        intro z hz
        have hn w : ‖f w‖ = Dist.dist w ρ * ‖dslope f ..‖
        rw [← hprod, norm_mul, dist_eq_norm_sub]
        have := Metric.mem_ball.mp hr
        refine le_trans (b := m * ‖f c‖ / (R / 2)) ?_ ?_
        by_cases h : z ∈ Metric.ball ρ (R / 2)
        have hsub : Metric.ball ρ (R / 2) ⊆ R.ball c := Metric.ball_subset_ball' (by linarith)
        apply Complex.norm_dslope_le_div_of_mapsTo_ball (hf.mono hsub) _ h
        exact fun w hw => by simpa [h0] using hb w <| hsub hw
        rw [le_div_iff₀ (by positivity), mul_comm]
        apply
          (mul_le_mul_of_nonneg_right (not_lt.mp (h.mt Metric.mem_ball.mpr))
              (norm_nonneg _)).trans
        simpa [hn] using hb z hz
        rw [hn, dist_comm]
        field_simp
        nlinarith [norm_nonneg (dslope f ρ c)]
        refine .intro ?_ bonus
        by_cases hnz : ∀ z ∈ Metric.ball c (R / 4), f z ≠ 0
        exact
          show 64 * r / R = 16 * r / (R / 4) by ring ▸
            (abs_le.mp <|
                Trans.trans Complex.abs_re_le_norm.infer1
                  (PrimeEstimate.disk_free (by positivity) hL (hf.mono hsub) hnz
                      (fun z hz =>
                        Trans.trans (hb z (hsub hz))
                          (he.mul_le_mul_of_nonneg_right norm_nonneg.infer1)) <|
                    by simp; positivity)).1
        push Not at hnz
        let ⟨ρ, this, h0⟩ := hnz
        apply (bonus ρ this h0).trans'
        simpa using
          div_nonneg (sub_nonneg.mpr (hl ρ (hsub this) h0)) <| Complex.normSq_nonneg.infer1
      let ⟨h₁, h₂⟩ :=
        auxLemma one_half_pos (by positivity)
          (fun _ hz => (PrimeEstimate.F_diff (by linarith [hz.disk_re])).differentiableWithinAt)
          hc'.F_ne (fun z _ he => le_of_not_gt fun hg => LT.lt.F_ne (hc'.trans hg) he)
          (h.primeEstimateRatio_bound (by linarith) (by linarith) hi)
      have := Complex.re_le_norm <| 1 / (c - 1)
      rw [norm_div, NormOneClass.norm_one, one_div] at this
      rw [hc'.W_eq, Complex.sub_re]
      grind [Metric.mem_ball]
    have h₂ := (strip t (by grind)).2 w
    have : .mk σ t - w = (σ - w.re :) := Complex.ext rfl (by simp [t])
    specialize h₂ (by
      rw [dist_comm, Complex.dist_eq, this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith) he
    rw [this, Complex.ofReal_one.symm, Complex.ofReal_div.infer2.symm, Complex.ofReal_re,
      Complex.ofReal_one] at h₂
    linarith [(by
        let f n := (ArithmeticFunction.vonMangoldt n : ℂ)
        have h u : HasSum (fun n => LSeries.term .. |>.re) (Complex.primeEstimateW _).re :=
          Complex.reCLM.hasSum
            (show Summable <| LSeries.term f ⟨σ, u⟩ from
                ArithmeticFunction.LSeriesSummable_vonMangoldt ((by grind) : 1 < σ)).hasSum
        rw [← ((((h 0).mul_left 3).add ((h t).mul_left 4)).add (h _)).tsum_eq]
        refine tsum_nonneg fun n => ?_
        simp [f, PrimeEstimate.term_re]
        split
        norm_num
        rw [mul_left_comm.infer1 2, Real.cos_two_mul]
        exact
          (show 0 ≤ ArithmeticFunction.vonMangoldt n / n ^ σ * (2 * (1 + Real.cos _) ^ 2) by
                positivity).trans_eq <|
            by ring :
        0 ≤
          3 * (Complex.primeEstimateW ..).re + 4 * (Complex.primeEstimateW ..).re +
            (Complex.primeEstimateW ⟨σ, 2 * t⟩).re),
      (strip 0 (abs_zero.trans_le (mul_nonneg zero_le_four (zero_le_one.trans h.height)))).1,
      (strip (2 * t) (by grind)).1,
      (by
        change ‖(σ : ℂ) - 1‖⁻¹ = _
        rw [Complex.ofReal_one.symm, Complex.ofReal_sub.infer2.symm, Complex.norm_real,
          Real.norm_of_nonneg <| by linarith]
        unfold σ Real.primeEstimateWidth
        grind : ‖(.mk .. : ℂ) - 1‖⁻¹ = 1000000 * r),
      (by
        rw [le_div_iff₀ (by linarith)]
        have :=
          mul_le_mul_of_nonneg_left (by linarith : σ - w.re ≤ 1100 * r.primeEstimateWidth)
            h.pos.le
        unfold Real.primeEstimateWidth at this
        field_simp at this
        linarith : 900000 * r ≤ 1 / (σ - w.re)),
      h.one, auxLemma σ t ht', auxLemma σ _ (by grind : 1 / 4 ≤ |2 * t|)]
  have hnorm := Complex.norm_le_abs_re_add_abs_im <| w - 1
  suffices 1 / 2 ≤ ‖w - 1‖ by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      abs_of_nonpos (show w.re - 1 ≤ 0 by linarith)] at hnorm
    linarith
  have hz : 0 < w.re := by linarith
  rw [Complex.primeEstimateF, mul_eq_zero] at he
  have :=
    congrArg (‖·‖) <| eq_neg_of_add_eq_zero_left (he.resolve_left (by grind [Complex.zero_re]))
  simp at this
  have := PrimeEstimate.growth_floorErr.norm_lap hz
  simp at this
  field_simp at this
  nlinarith [norm_nonneg (w - 1)]
  refine ⟨LT.lt.D_diff (by linarith) <| hn z (Metric.mem_ball.mpr (by linarith)),
      (norm_sub_le.infer2 |>.trans) ?_⟩
  simp
  refine
    Trans.trans
      (le_rfl.add_le_add
        (PrimeEstimate.disk_free (by positivity) (by positivity)
            (fun _ hz => (PrimeEstimate.F_diff (by linarith [hz.disk_re])).differentiableWithinAt)
            hn
            (fun w hw =>
              h.primeEstimateRatio_bound rfl.ge (by linarith) (by grind) w
                (Metric.ball_subset_ball (by linarith) hw)) <|
          (by linarith)))
      (le_trans ?_ h.big)
  unfold Real.primeEstimateWidth
  field_simp
  nlinarith [h.one]
  intro hx hx'
  let b := 1 + r.exp⁻¹
  have hb : 1 < b := lt_add_of_pos_right 1 (inv_pos.mpr r.exp_pos)
  have := h.one
  have := h.big
  have hb' : b ≤ 1 + r.primeEstimateWidth
  apply le_rfl.add_le_add
  unfold Real.primeEstimateWidth
  field_simp
  nlinarith
  have hb₂ : b ≤ 2 := by linarith
  have hr : (b - 1) * x ≤ 1
  simp [b]
  field_simp
  nlinarith
  have : 0 < x := by nlinarith
  have hk v : ‖Complex.primeEstimateKernel ⟨b, v⟩‖ ≤ 20 / (b - 1) / (1 + v ^ 2)
  rw [Complex.primeEstimateKernel, norm_div, norm_pow, Complex.normSq_eq_norm_sq.infer1.symm,
    Complex.normSq_apply, ← sq, ← sq]
  apply div_le_div₀ _ (hb.D_bound hb₂) _ (add_le_add (by nlinarith) le_rfl)
  positivity
  positivity
  have hK : MeasureTheory.Integrable (fun ξ₁ => Complex.primeEstimateKernel <| .mk b ξ₁)
  refine
    (integrable_inv_one_add_sq.const_mul (20 / (b - 1))).mono'
      (Continuous.aestronglyMeasurable <| continuous_iff_continuousAt.mpr fun v => ?_)
      (Filter.Eventually.of_forall fun v => by grind)
  have : 0 < (.mk b v : ℂ).re := zero_lt_one.trans hb
  refine
    this.D_diff hb.F_ne |>.continuousAt.div (continuousAt_id.pow _)
        ((pow_ne_zero _) (Complex.ne_zero_of_re_pos this)) |>.comp
      (f := (Complex.mk b ·)) ?_
  simp [Complex.mk_eq_add_mul_I]
  fun_prop
  let weight (f : FnR ℝ) := (Set.Ioi 0).indicator fun x => f x * Complex.exp (-b * x)
  have hE : MeasureTheory.Integrable (weight Real.primeEstimateError)
  refine measurableSet_Ioi.integrable_indicator_iff.mpr <| Function.Growth.integrable (C :=
      Real.log 4 + 4 + 1) (a := 1) ⟨PrimeEstimate.growth_psi.meas.sub Real.measurable_exp, fun x
      hx => ?_⟩ hb
  rw [add_mul]
  exact Trans.trans abs_sub.infer2 (add_le_add (PrimeEstimate.growth_psi.bound x hx) <| (by simp))
  have hO : MeasureTheory.Integrable (weight fun _ => 1) :=
    measurableSet_Ioi.integrable_indicator_iff.mpr <|
      (⟨measurable_const, by simp⟩ : Function.Growth _ 0 1).integrable (zero_lt_one.trans hb)
  let conv := weight Real.primeEstimateError ⋆[ContinuousLinearMap.mul ℂ ℂ] weight fun _ => 1
  have hU : MeasureTheory.Integrable conv := hE.integrable_convolution _ hO
  let f s := Complex.exp ((s - 1) * x) * s.primeEstimateKernel
  have hright v : ‖f ⟨b, v⟩‖ ≤ 60 * r.exp / (1 + v ^ 2)
  simp [f, Complex.norm_exp]
  apply
    (mul_le_mul ((Real.exp_le_exp.mpr hr).trans Real.exp_one_lt_three.le) (hk v)
          norm_nonneg.infer1 zero_le_three).trans
  simp [b]
  grind
  have : (Real.exp (-x) * x.smooth :) = |(2 * π)⁻¹| • ∫ v, f ⟨b, v⟩
  have auxLemma t : 𝓕 conv t = Complex.primeEstimateKernel ⟨b, 2 * π * t⟩
  have auxLemma f : 𝓕 (weight f) t = f.lap ⟨b, 2 * π * t⟩
  rw [Real.fourier_eq', Function.lap, ← measurableSet_Ioi.integral_indicator]
  congr
  funext x
  simp [weight, smul_eq_mul, Set.indicator]
  split_ifs <;> simp_all
  rw [mul_left_comm, Complex.exp_add.infer2.symm, Complex.mk_eq_add_mul_I]
  push_cast
  ring
  have hl {z} (hz : 0 < z.re) : Function.lap (fun _ => 1) z = 1 / z
  simp [Function.lap, -neg_mul]
  rw [integral_exp_mul_complex_Ioi (by simp_all)]
  simp
  rw [Real.fourier_mul_convolution_eq hE hO, auxLemma, auxLemma, Complex.primeEstimateKernel,
    hb.D_lap, hl (by positivity)]
  grind
  have hu {x : ℝ} : 0 ≤ x → conv x = x.smooth * Complex.exp (-b * x) := fun hx => by
    unfold conv
    rw [MeasureTheory.convolution_def, Real.smooth, hx.integral_of_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_complex_ofReal.symm, ←
      MeasureTheory.integral_mul_const, ← measurableSet_Ioo.integral_indicator]
    congr
    funext
    simp [weight, Set.indicator]
    split_ifs <;> simp_all
    rw [mul_assoc, Complex.exp_add.infer2.symm]
    ring_nf
  rw [(by
      rw [hu this.le, mul_left_comm, Complex.exp_add.infer2.symm]
      push_cast
      ring_nf : (Real.exp _ * Real.smooth x :) = Complex.exp ((b - 1) * x) * conv x),
    ←
    hU.fourierInv_fourier_eq
      (by simpa [funext auxLemma] using hK.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      (((Complex.continuous_ofReal.comp
                (intervalIntegral.continuous_primitive
                  (fun a b =>
                    (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
                      (Real.continuous_exp.intervalIntegrable _ _))
                  0)).continuousAt.mul
            (by fun_prop)).congr
        (this.eventually_ge_nhds.mp (Filter.Eventually.of_forall fun _ h => (hu h).symm))),
    Real.fourierInv_eq', ← MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left.infer2.symm]
  congr
  funext
  unfold f
  rw [auxLemma, smul_eq_mul, mul_assoc.infer3.symm, Complex.exp_add.infer2.symm]
  congr
  rw [Real.inner_apply, Complex.mk_eq_add_mul_I]
  push_cast
  ring
  have := congrArg Norm.norm this
  simp [Complex.norm_exp] at this
  rw [← mul_le_mul_iff_right₀ Real.exp_pos.infer1, Real.exp_add.infer2.symm, this]
  apply
    (mul_le_of_le_one_left norm_nonneg.infer1 <|
        by
        field_simp
        linarith [Real.two_le_pi]).trans
  by_cases this : MeasureTheory.Integrable (fun ξ₁ => f <| .mk b ξ₁)
  swap
  simp [MeasureTheory.integral_undef this, Real.exp_nonneg]
  rw [← measurableSet_Ioc.integral_add_compl this]
  have hT := zero_lt_one.trans_le h.height
  refine
    (Trans.trans norm_add_le.infer2
          (add_le_add (show _ ≤ 4 * r.primeEstimateHeight * Real.exp (-18 * r) from ?_)
            (show _ ≤ 2 * (60 * r.exp) / r.primeEstimateHeight from ?_))).trans
      ?_
  have : 100 * r ≤ r.primeEstimateWidth * x
  unfold Real.primeEstimateWidth
  field_simp
  linarith
  let a := 1 - r.primeEstimateWidth
  let T := r.primeEstimateHeight
  let M := Real.exp <| -18 * r
  have hab : a ≤ b := by linarith
  have : b - a ≤ T := by linarith
  have hd :
    ∀ s,
      s.re ∈ Set.Icc a b →
        |s.im| ≤ T → DifferentiableAt ℂ f s ∧ (s.re = a ∨ |s.im| = T → ‖f s‖ ≤ M)
  intro s hs this
  let ⟨hd, hb⟩ := hD hs.1 (hs.2.trans hb') this
  constructor
  have : s ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ne_zero_of_re_pos (by linarith [hs.1]))
  unfold f Complex.primeEstimateKernel
  fun_prop
  intro he
  have : 1 / 2 ≤ ‖s‖ := by linarith [hs.1, s.re_le_norm]
  simp [f, M, Complex.norm_exp, Complex.primeEstimateKernel]
  rw [mul_div_assoc.infer3.symm, div_le_iff₀ (by positivity)]
  apply (hb.mul_le_mul_of_nonneg_left (Real.exp_pos _).le).trans
  rw [Real.exp_add.infer2.symm, ← div_le_iff₀' Real.exp_pos.infer1, Real.exp_sub.infer2.symm]
  rcases he with he | he
  refine (Real.exp_le_exp.mpr (by nlinarith [he] : _ ≤ -r)).trans ?_
  rw [Real.exp_neg]
  nlinarith [h.exp, Real.exp_pos r, inv_mul_cancel₀ (Real.exp_pos r).ne']
  apply le_trans _ (pow_le_pow_left₀ abs_nonneg.infer1 s.abs_im_le_norm 2)
  rw [he]
  unfold T
  rw [Real.primeEstimateHeight, sq, Real.exp_add.infer2.symm, Real.exp_le_exp]
  nlinarith [hs.2]
  have ht : -T ≤ T := by linarith
  let h y := ∫ x in a..b, f ⟨x, y⟩
  let v x := ∫ y in -T..T, f ⟨x, y⟩
  have hh y (hy : |y| = T) : ‖h y‖ ≤ M * T
  apply intervalIntegral.norm_integral_le_of_norm_le_const .. |>.trans
  gcongr
  grind
  grind
  have : ‖v a‖ ≤ M * |T - -T|
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  grind
  rw [abs_of_nonneg (by linarith)] at this
  rw [← ht.integral_of_le]
  have eq : Complex.I * v b = Complex.I * v a - (h (-T) - h T)
  rw [eq_sub_iff_add_eq', sub_eq_zero.symm]
  simp only [h, v, Complex.mk_eq_add_mul_I]
  apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, _⟩ <| .mk b T
  simp [hab.uIcc_of_le, ht.uIcc_of_le]
  exact fun s hs => hd s hs.1 (abs_le.mpr hs.2) |>.1.differentiableWithinAt
  have :=
    (congrArg Norm.norm eq).trans_le <|
      Trans.trans norm_sub_le.infer2 (le_rfl.add_le_add norm_sub_le.infer2)
  simp at this
  linarith [hh T hT.le.abs_of_nonneg, hh (-T) (by grind)]
  apply
    (MeasureTheory.norm_integral_le_of_norm_le
        (integrable_inv_one_add_sq.const_mul (60 * r.exp)).integrableOn
        (Filter.Eventually.of_forall hright)).trans
  rw [MeasureTheory.integral_const_mul, mul_comm 2, mul_div_assoc]
  gcongr
  have :=
    MeasureTheory.integral_add_compl (s := Set.Ioc (-r.primeEstimateHeight) r.primeEstimateHeight)
      measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by linarith),
    integral_inv_one_add_sq, Real.arctan_neg] at this
  have := Real.arctan_le_self (inv_pos.mpr hT).le
  rw [Real.arctan_inv_of_pos hT] at this
  grind
  rw [Real.primeEstimateHeight, mul_assoc, Real.exp_add.infer2.symm, mul_div_assoc, mul_div_assoc,
    Real.exp_sub.infer2.symm]
  let := 10 * r + -18 * r
  apply le_trans _ <| (Real.exp_add r this).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  nlinarith [h.exp, this.exp_pos, Real.exp_le_exp.mpr (by linarith : r - 10 * r ≤ this)]
end
open Real
lemma _root_.PrimeEstimate.th_eq x :
    Chebyshev.theta x.exp = ∑ p ∈ Real.primeEstimatePrimes x, log p.val := by
  symm
  refine Finset.sum_bij.infer1 ?_ (fun _ _ _ _ => Subtype.ext) ?_ (by simp)
  all_goals simp [PrimeEstimate.mem_primes, Nat.le_floor_iff, Real.exp_nonneg]
  exact fun q h => .intro ⟨q.2.pos, log_le_iff_le_exp NumberTheory.prime_pos.infer1 h⟩ q.2
  exact fun q h he hp => ⟨.mk q hp, (log_le_iff_le_exp (Nat.cast_pos.mpr h)).mpr he, rfl⟩
theorem _root_.PrimeEstimate.result : PrimeEstimate.Result := by
  have : (0 : ℝ) < 1 / 10 ^ 6 := by norm_num
  refine ⟨⟨_, this, ?_⟩⟩
  simp_rw [PrimeEstimate.th_eq.infer1.symm]
  filter_upwards [Filter.eventually_ge_atTop 0,
    tendsto_sqrt_atTop.const_mul_atTop this |>.eventually (p := Real.Large) <|
      by
      filter_upwards [Filter.eventually_ge_atTop 1,
        (Real.tendsto_exp_div_pow_atTop 2).eventually (Filter.eventually_ge_atTop _)] with L hL
        hh
      use hL, le_div_iff₀ (by positivity) hh] with
    x hx' h
  generalize he : 1 / 10 ^ 6 * √x = L at h ⊢
  have hx : x = 10 ^ 12 * L ^ 2 := by grind
  have := h.one
  have hz := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (one_le_exp hx')
  let := x.exp
  rw [(by
      rw [sqrt_eq_rpow, x.exp_pos.rpow_def_of_pos, log_exp]
      ring_nf : √this = exp (x / 2)),
    log_exp, mul_right_comm] at hz
  let localVal := x - 2 * L
  have : |Chebyshev.psi this - Chebyshev.theta this| ≤ localVal.exp
  apply
    (hz.trans
        (mul_le_mul_of_nonneg_right (show 2 * x ≤ L.exp by nlinarith [h.big])
          (by positivity))).trans
  rw [exp_add.infer2.symm, exp_le_exp]
  nlinarith
  calc
    _ ≤ |Chebyshev.theta.infer1 - _| + |x.primeEstimateError| := abs_sub_le.infer3
    _ ≤ localVal.exp + 3 * localVal.exp :=
      add_le_add (by grind) <| by
        let d := exp <| -3 * L
        have hd : 0 < d := exp_pos.infer1
        have : d ≤ 1 := exp_le_one_iff.mpr (by linarith)
        have aux {s t} (h : s ≤ t) (ht : t ≤ x + d) (hst : t - s ≤ d) :
          s.primeEstimateError ≤ t.primeEstimateError + localVal.exp
        have : d * exp (x + d) ≤ localVal.exp
        rw [exp_add.infer2.symm, exp_le_exp]
        linarith
        have : exp (s - t) * t.exp = s.exp := by rw [exp_add.infer2.symm, sub_add_cancel]
        unfold Real.primeEstimateError
        nlinarith [add_one_le_exp (s - t), exp_pos t, exp_le_exp.mpr ht,
          Chebyshev.psi_mono <| exp_le_exp.mpr h]
        have hi a b : IntervalIntegrable Real.primeEstimateError MeasureTheory.volume a b :=
          (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
            (Real.continuous_exp.intervalIntegrable _ _)
        have e a b : ∫ t in a..b, t.primeEstimateError = b.smooth - a.smooth :=
          eq_sub_iff_add_eq'.mpr
            (intervalIntegral.integral_add_adjacent_intervals hi.infer2 hi.infer2)
        have hb t (ht : t ∈ Set.Icc (x - d) (x + d)) : |t.smooth| ≤ d * localVal.exp
        apply (h.smooth_bound (by nlinarith [ht.1]) (by nlinarith [ht.2])).trans
        rw [exp_add.infer2.symm, exp_le_exp]
        linarith [ht.2]
        have : x ≤ x + d := by linarith
        apply abs_le.mpr
        clear hx he hz
        constructor <;> apply hd.le_of_mul_le_mul_left
        have :=
          ((by linarith) : x - d ≤ x).integral_mono_on hi.infer2 intervalIntegrable_const
            fun t ht => aux ht.2 this (by grind)
        clear aux
        simp [e] at this
        grind
        have :=
          this.integral_mono_on intervalIntegrable_const hi.infer2 fun t ht =>
            sub_le_iff_le_add.mpr <| aux ht.1 ht.2 (by grind)
        clear aux
        simp [e] at this
        grind
    _ ≤ L.exp * localVal.exp := by nlinarith [h.exp, localVal.exp_pos]
    _ = _ := (exp_add L localVal).symm.trans (congrArg exp (by ring))
