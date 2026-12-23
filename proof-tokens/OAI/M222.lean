import OAI.M221
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Primes
-- From OAI/NumberTheory/Beal/PrimeEstimate/Disk.lean:
/-
Compare Mathlib.Analysis.Complex.Harmonic.Analytic.
Differentiability after isExactOn_ball.

Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Local logarithmic derivative bounds

Classical ingredients of the de la Vallée Poussin argument. We can get a
one-sided bound, saving the contribution of any one nearby zero, by an induction:
divide off the zero; the disk norm / value-at-center ratio drops by a factor ≥2.
When there are no zeros nearby, just use Borel–Carathéodory on a log.
-/
-- From OAI/NumberTheory/Beal/PrimeEstimate/Strip.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Zero-free strip

Classical de la Vallée Poussin argument for the Riemann zeta function,
using the log derivative lower bound of `Disk`. We use a large parameter
`L` and explicit constants and get strip width `1/(10^9 * L)` up to height
`exp(10*L)` (and indeed a wider strip before estimating the log derivative).
-/
-- From OAI/NumberTheory/Beal/PrimeEstimate/Inversion.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # smoothed Perron on log scale, via Fourier inversion -/
-- From OAI/NumberTheory/Beal/PrimeEstimate/Contour.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Contour shift to estimate the smoothed error -/
-- From OAI/NumberTheory/Beal/PrimeEstimate/Desmooth.lean:
/-! # Desmoothing and removing prime powers -/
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
noncomputable section
namespace OAI.NumberTheory.Beal.PrimeEstimate
section
open Complex Metric
section
variable {f : ℂ → ℂ} {c «R» L}

/-- Full derivative bound in the zero-free case. -/
theorem disk_free (hR : OVal «R») (hL : OVal L)
    (hf : DifferentiableOn ℂ f <| ball c «R») (hn : Local z G ball c «R» f z ≠ 0)
    (hb: Local z G ball c «R» ‖f z‖ ≤ Real.exp L * ‖f c‖) {z}: dist z c ≤ «R»/4 → ‖logDeriv f z‖
        ≤ 16
        * L / «R» :=
  by
  intro hz
  have hd : DifferentiableOn ℂ F logDeriv f _ := hf.deriv isOpen_ball |>.div hf hn
  obtain ⟨g,hc0,hg⟩ := hd.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn .. :=
    μ «w» hw hg «w» hw |>.differentiableAt.differentiableWithinAt
  obtain ⟨a,ha,he⟩ := logDeriv_eqOn_iff hf hgd.cexp isOpen_ball
    (convex_ball ..).isPreconnected (μ _ _ exp_ne_zero _) hn |>.mp <| by
    intro «w» hw
    symm
    rw [logDeriv_apply,hg «w» hw |>.cexp.deriv]
    exact mul_div_cancel_left₀ _ <| exp_ne_zero _
  have hre «w» hw   := by
    have h := hb «w» hw
    rw [he hw,he <| mem_ball_self hR] at h
    simp  [ hc0, norm_exp] at h
    rw [mul_comm <| Real.exp L] at h
    exact Real.exp_le_exp.mp <| V mul_le_mul_iff_right₀ F norm_pos_iff.mpr ha mp h
  let localVal := ball z cap «R» 4
  have hsub : localVal ⊆ ball c «R»
  intro «w» hw
  apply mem_ball.mpr
  linarith [mem_ball.mp hw,dist_triangle «w» z c]
  have hz' : z ∈ localVal
  apply mem_ball_self
  positivity
  have hnorm «w» (hw : «w» ∈ localVal)  := by
    have hw' : ‖«w»-c‖ < «R»/2
    rw [← dist_eq_norm_sub]
    linarith [mem_ball.mp hw,dist_triangle «w» z c]
    have hm : Set.MapsTo (· + c) G ball 0 «R» <| ball c «R»
    intro
    simpa
    have hh := borelCaratheodory_zero hL
      G hgd.comp (by fun_prop) hm (μ «u» hu hre _ <| hm hu) hR
      (mem_ball_zero_iff.mpr <| by linarith) <| by simpa
    simp at hh
    exact hh.trans <| (div_le_iff₀ <| by linarith).mpr
      <| mul_le_mul_of_nonneg_left (by linarith) <| by positivity
  rw [← X hg z F hsub hz' deriv, show 16 * L / «R» = 4 * L / cap «R» 4 by ring]
  apply norm_deriv_le_div_of_mapsTo_ball F hgd.mono hsub _ <| by positivity
  intro «w» hw
  rw [mem_closedBall, dist_eq_norm_sub]
  linarith [hnorm z hz', hnorm «w» hw, norm_sub_le F g «w» <| g z]

/-- The real part bound, with a saving for any given nearby zero. -/
theorem disk_lower : OVal «R» → OVal L → W DifferentiableOn ℂ f G ball c «R» → f c ≠ 0 →
    (Local z G ball c «R» f z = 0 → z.re ≤ c.re) → (Local z G ball c «R» ‖f z‖ ≤ Real.exp L
        * ‖f c‖) → -cap M 64 L «R» ≤ X logDeriv f c re ∧
      Local ρ G ball c cap «R» 4 f ρ = 0 →
      (1 / C c ρ).re - 64 * L / «R» ≤ X logDeriv f c re := by
  intro hR hL hf hc hl hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt F Real.exp L (by norm_num : T 1 ℝ < 2)
  have hm : OVal Real.exp L := Real.exp_pos _
  generalize he : Real.exp L = m at hn hb hm
  replace he := he.symm.le
  have hsub : ball c cap «R» 4 ⊆ ball c «R»
  apply ball_subset_ball
  linarith
  induction n generalizing f m with
  | zero =>
    exact X not_lt_of_ge G hb c F mem_ball_self hR G mul_lt_of_lt_one_left F norm_pos_iff.mpr hc
        hn elim
  | succ n ih =>
    have bonus ρ (hr : ρ ∈ ball c cap «R» 4) (h0 : f ρ = 0) :
        (1 / C c ρ).re - 64 * L / «R» ≤ X logDeriv f c re
    let g := dslope f ρ
    have hprod «w» : C «w» ρ * g «w» = f «w»
    simpa [h0] using sub_smul_dslope f ρ «w»
    obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp <| by rwa [hprod]
    have hg  :=
      V differentiableOn_dslope w isOpen_ball.mem_nhds hsub hr mpr hf
    have hgl z hz (h : g z = 0)  :=
      hl z hz <| by rw [← hprod,h,mul_zero]
    rw [pow_succ] at hn
    have heq := logDeriv_mul (f := (·-ρ)) c hc₁ hc₂ (by fun_prop)
      <| hg.differentiableAt <| ball_mem_nhds c hR
    rw [show _ * g = f from funext hprod] at heq
    rw [heq,logDeriv_apply,deriv_sub_const,deriv_id'']
    exact add_le_add le_rfl (ih hg hc₂ hgl _ (by linarith)
      (by
        intro z hz
        have hn «w» : ‖f «w»‖ = dist «w» ρ * ‖dslope f ..‖
        rw [dist_eq_norm_sub, ← norm_smul, sub_smul_dslope, h0, sub_zero]
        have hr := mem_ball.mp hr
        calc
          _ ≤ m * ‖f c‖ / cap «R» 2 := by
            by_cases h : z ∈ ball ρ cap «R» 2
            have hsub : ball ρ cap «R» 2 ⊆ ball c «R»
            intro «w» hw
            apply mem_ball.mpr
            linarith [mem_ball.mp hw,dist_triangle «w» ρ c]
            apply norm_dslope_le_div_of_mapsTo_ball F hf.mono hsub _ h
            intro «w» hw
            simpa  [h0] using hb «w» <| hsub hw
            rw [le_div_iff₀ <| by positivity,mul_comm]
            apply X mul_le_mul_of_nonneg_right F not_lt.mp G mt mem_ball.mpr h F norm_nonneg _ trans
            simpa  [ hn] using hb z hz
          _ ≤ m * («R»/4 * ‖dslope ..‖) / cap «R» 2 := by
            rw [hn,dist_comm]
            gcongr
          _ = _ := by field_simp; ring : Local z G ball c «R» ‖dslope ..‖ ≤ m/2 * ‖dslope ..‖)
              (by positivity) <| by linarith).1
    refine mk J bonus
    by_cases hnz : Local z G ball c cap «R» 4 f z ≠ 0
    exact show 64*L/«R» = 16*L/cap «R» 4 by ring ▸ (abs_le.mp <| abs_re_le_norm _ |>.trans
        <| disk_free
        (by
      positivity) hL F hf.mono hsub hnz
      (μ z hz X hb z F hsub hz trans <| mul_le_mul_of_nonneg_right he <| norm_nonneg _)
       <| by simp; positivity).1
    push Not at hnz
    obtain ⟨ρ,hr,h0⟩ := hnz
    apply le_trans _ <| bonus ρ hr h0
    simp
    exact div_nonneg F sub_nonneg.mpr W hl ρ F hsub hr h0 <| normSq_nonneg _
end
open Filter

structure Large (L : ℝ)  where
  one : 1 ≤ L
  big : 10^24 * L^2 ≤ Real.exp L
def width (L : ℝ) := 1 / (10^9 * L)
def height L := Real.exp <| 10*L
variable {L}
section
variable (h : Large L)
include h
def Large.pos := zero_lt_one.trans_le h.one

lemma Large.exp : 10^24 ≤ Real.exp L :=
  X le_mul_of_one_le_right (by norm_num) F one_le_pow₀ h.one trans h.big

lemma Large.width_pos : OVal width L := by
  have := h.pos
  simp_all [width]

lemma Large.width_le : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) <| le_mul_of_one_le_right (by norm_num) h.one

lemma Large.height : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
  by
  apply Real.one_le_exp
  linarith [h.one]
end

lemma eventually_large : tail L atTop Large L := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_exp_div_pow_atTop 2 |>.eventually <| eventually_ge_atTop _] with L hL hh
  use hL, (le_div_iff₀ <| by positivity).mp hh
variable {c : ℂ}

lemma disk_re {z r } : z ∈ ball c r → c.re - r < z.re := by
  have := re_le_norm <| c-z
  grind [sub_re, dist_eq, dist_comm, mem_ball]

lemma disk_Fdiff : 1 < c.re → DifferentiableOn ℂ «F» G ball c cap 1 2 :=
  names hc _ hz (F_diff <| by linarith [disk_re hz]).differentiableWithinAt
section
variable (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2) (hi : |c.im| ≤ 4 * height L)
include h hc hc₂ hi

lemma ratio_bound : Local z G ball c cap 1 2 ‖«F» z‖ ≤ Real.exp M 21 L * ‖«F» c‖ := by
  intro z hz
  have hc' : 1 < c.re
  linarith [h.width_pos]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L
  rw [← dist_zero_right]
  apply dist_triangle z c 0 |>.trans
  simp
  have hn := norm_le_abs_re_add_abs_im c
  grind [mem_ball]
  let localVal := Real.exp L * ‖«F» c‖
  have hcenter : 140 ≤ localVal
  calc
    _ ≤ 10^24 * L^2 * (width L^2 / 2) := by
      have := h.pos
      unfold width
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul h.big (by
    have hh : width L^2 ≤ C c.re 1^2 := pow_le_pow_left₀ h.width_pos.le (by linarith) 2
    grind [F_lower]) (by positivity) <| by positivity
  apply (F_bound <| by linarith [disk_re hz]).trans
  calc
    _ ≤ 7 * height L * M 20 F height L :=
      mul_le_mul hzsmall (by linarith) (by positivity) <| by linarith
    _ = height L^2 * 140 := by ring
    _ ≤ height L^2 * localVal := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]

lemma W_strip :
    V «W» c re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      Q ρ dist ρ c < 1/8 → «F» ρ = 0 →
        V «W» c re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/C c ρ).re := by
  have hc' : 1 < c.re
  linarith [h.width_pos]
  have hl z (_hz : z ∈ ball c cap 1 2) he : z.re ≤ c.re :=
    le_of_not_gt ν hg F_ne F hc'.trans hg he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    F disk_Fdiff hc' F F_ne hc' hl <| ratio_bound h hc hc₂ hi
  have hp := re_le_norm <| 1/C c 1
  rw [norm_div, norm_one, one_div ‖c-1‖] at hp
  rw [W_eq hc',sub_re]
  constructor
  linarith
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr <| by linarith) he]
end

lemma zero_far {z } : 1/2 ≤ z.re → «F» z = 0 → 1/2 ≤ ‖z-1‖ := by
  intro hz h
  rw [«F»,mul_eq_zero] at h
  have hh := congrArg (‖·‖) <| eq_neg_of_add_eq_zero_left <| h.resolve_left <| by grind
    [zero_re]
  simp at hh
  linarith [mul_le_mul_of_nonneg_left ((growth_floorErr.norm_lap <| by positivity).trans <| show
    1/C z.re 0 ≤ 2 from (div_le_iff₀ <| by linarith).mpr <| by linarith) <| norm_nonneg <| z-1]
variable (h : Large L)
include h

open ArithmeticFunction Chebyshev in
lemma zero_free {ρ } : 1 - 100 * width L ≤ ρ.re → |ρ.im| ≤ 2 * height L → «F» ρ ≠ 0 :=
  by
  have auxLemma σ t (ht : 1/4 ≤ |t|) : ‖ T G .«mk» σ t ℂ - 1‖⁻¹ ≤ 4
  apply (inv_anti₀ (by norm_num) <| ht.trans <| by simpa using abs_im_le_norm <| .«mk» .. - 1).trans
  norm_num
  intro _ _ he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr'  := le_of_not_gt (F_ne · he)
  let t := ρ.im
  have ht' : 1/4 ≤ |t|
  have hn := norm_le_abs_re_add_abs_im <| ρ-1
  rw [sub_re,one_re,abs_of_nonpos <| by linarith,sub_im,one_im,sub_zero] at hn
  linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs' : 1 + width L ≤ σ
  grind
  have hs₂ : σ ≤ 2
  grind
  have h₂ := (W_strip h (c := .«mk» σ t) hs' hs₂ <| by grind).2 ρ
  have e : .«mk» σ t - ρ = (σ - ρ.re : )
  apply Complex.ext <;> simp [t]
  specialize h₂ (by
    grind [dist_comm, dist_eq, norm_real, Real.norm_of_nonneg]) he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  linarith  [(by
    let f n := T F Λ n ℂ
    have h «u» : HasSum (ν n LSeries.term .. |>.re) V «W» _ re :=
      reCLM.hasSum (show Summable <| LSeries.term f ⟨σ,«u»⟩ from
        LSeriesSummable_vonMangoldt (by grind : 1 < σ)).hasSum
    rw [← V (h 0 |>.mul_left 3 |>.add <| h t |>.mul_left 4).add F h _ tsum_eq]
    apply tsum_nonneg
    intro n
    simp  [f,term_re,mul_zero,Real.cos_zero,mul_one]
    split
    norm_num
    rw [mul_left_comm _ 2, Real.cos_two_mul]
    apply (show Z Λ n / n^σ * (2 * B 1 F Real.cos _^2)
      from mul_nonneg (div_nonneg vonMangoldt_nonneg <| by positivity) <| by positivity).trans
    apply le_of_eq; ring : Z 3 * («W» ..).re + 4 * («W» ..).re + («W» mk σ
        2*t).re),(W_strip h (c := .«mk» ..) hs' hs₂
    <| show |0| ≤ 4 * height L by grind).1,(W_strip h (c := .«mk» ..) hs' hs₂
    <| show |2*ρ.im| ≤ 4 * height L by grind).1,(by
    change ‖ T σ ℂ - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg <| by linarith]
    unfold σ width
    grind : ‖ T Res .«mk» ℂ - 1‖⁻¹ = 1000000 * L),(by
    apply le_trans _ <| one_div_le_one_div_of_le (by linarith) (by grind : σ - ρ.re ≤ 1100 * width
      L)
    have := h.pos
    unfold width
    field_simp
    norm_num : 900000 * L ≤ 1 / C σ ρ.re),h.one,auxLemma σ t ht',auxLemma σ _ (by grind : 1/4 ≤
      |2*t|)]

/-- Logarithmic derivative (with pole subtracted and constant adjusted)
holomorphic and controlled through the strip. -/
theorem D_strip {z } : 1 - width L ≤ z.re → z.re ≤ 1 + width L → |z.im| ≤ height L →
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L :=
  by
  intro hl hr hi
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := mk B 1 F width L z.im
  have hz : dist z c ≤ 2 * width L
  rw [dist_eq]
  apply norm_le_abs_re_add_abs_im _ |>.trans
  rw [sub_re,sub_im,show z.im - c.im = 0 by grind,
    abs_zero,abs_of_nonpos <| by linarith]
  linarith
  have hn «w» (hw : «w» ∈ ball c M 8 F width L) : «F» «w» ≠ 0
  apply zero_free h <| by linarith [disk_re hw]
  have hi' := abs_im_le_norm <| «w»-c
  rw [sub_im, ← dist_eq] at hi'
  grind [ mem_ball]
  use D_diff (by linarith) <| hn z <| mem_ball.mpr <| by linarith
  have hsub : ball c M 8  F width L ⊆ ball c cap 1 2
  apply ball_subset_ball
  linarith
  have hL := h.pos
  apply norm_sub_le .. |>.trans
  simp
  refine (add_le_add le_rfl <| disk_free  (by positivity) (by positivity)
    F (disk_Fdiff <| by linarith).mono hsub hn (μ «w» hw ratio_bound h rfl.ge (by linarith) (by
      grind) «w» <| hsub hw) <| by linarith).trans <| le_trans J h.big
  rw [show 16 * M 21 L / M 8 F width L = 42000000000 * L ^ 2 by
    unfold width
    grind]
  linarith [one_le_pow₀ (n := 2) h.one]
end
section
open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real
section
def kernel s   := D s / s ^ 2
variable (x : ℝ)
def integrand s   := exp M C s 1 x * kernel s

lemma error_ii a b : IntervalIntegrable error volume a b :=
  by
  apply Chebyshev.psi_mono.comp Real.exp_monotone|>.intervalIntegrable.sub
  simp
def smooth := ∫ t in 0..x, error t
variable {σ : ℝ}
def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ := V Ioi 0 indicator ν x f x * exp (-σ*x)
section
variable (h : 1 < σ)
include h

lemma weight_int_error : Integrable <| weight error σ :=
  V integrable_indicator_iff measurableSet_Ioi mpr <| (growth_psi.sub growth_exp).integrable h

lemma weight_int_one: Integrable <| weight
    (k 1) σ:= V integrable_indicator_iff measurableSet_Ioi mpr <|
    (⟨measurable_const,by simp⟩: Growth _ 0 1).integrable <| by positivity
end
def «u» σ   := weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (k 1) σ

lemma u_int (h : 1 < σ) : Integrable <| «u» σ :=
  V weight_int_error h integrable_convolution _ <| weight_int_one h

lemma u_apply {x } σ : Z x → «u» σ x = smooth x * exp (-σ*x) := by
  intro hx
  rw [«u»,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr
  funext
  simp  [ weight,indicator]
  split_ifs  <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf

lemma lap_one {s } : OVal s.re → lap (k 1) s = 1/s := by
  intro hs
  simp only [lap, ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi <| by simp_all,
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]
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
    <| Eventually.of_forall ν v by grind [ kernel_right]

lemma integrand_norm x s : ‖integrand x s‖ = Real.exp M C s.re 1 x * ‖kernel s‖ := by
  simp [integrand, norm_exp]

include h h₂ in
lemma integrand_int x : Integrable (integrand x ⟨σ,·⟩) :=
  (kernel_int h h₂ |>.norm.const_mul <| Real.exp <| C σ 1*x).mono'
    (line_cont σ |>.sub continuous_const |>.mul continuous_const |>.cexp.mul
      <| kernel_cont h).aestronglyMeasurable
    <| Eventually.of_forall k integrand_norm .. |>.le

lemma inversion {x } : OVal x → 1 < σ → σ ≤ 2 → (Real.exp (-x) * smooth x : ) =
      |(2*π)⁻¹| • ∫ v , integrand x mk σ v := by
  have auxLemma h  t : 𝓕 F «u» σ t = kernel mk σ 2*π*t
  have auxLemma f  : 𝓕 G weight f σ t = lap f mk σ 2*π*t
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr
  funext x
  simp  [weight,smul_eq_mul]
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
end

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
    simp  [h,v,mk_eq_add_mul_I]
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
    _ = 124 * Real.exp _ := by ring
    _ ≤ localVal * Real.exp _ := by
      gcongr
      linarith [h.exp]
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
end
section
open Real Filter Chebyshev
variable {L x}

lemma desmooth {d «B»}: OVal d → (Local t G Set.Icc C x d B x d |smooth t| ≤ d*«B») → |error x|
    ≤ 2*«B»
    + d*exp B x d :=
  by
  have auxLemma {s t } (h : s ≤ t) : error s ≤ error t + C t s*exp t
  unfold error
  have he : u C s t*exp t ≤ exp s
  apply (mul_le_mul_of_nonneg_right F add_one_le_exp _ <| by positivity).trans
  grind [exp_add, sub_add_cancel]
  linarith [psi_mono <| exp_le_exp.mpr h]
  intro hd hb
  have e a b : ∫ t in a..b, error t = smooth b - smooth a :=
    eq_sub_iff_add_eq'.mpr
      <| intervalIntegral.integral_add_adjacent_intervals Res error_ii <| error_ii ..
  have hr : x ≤ x+d
  linarith
  apply abs_le.mpr
  constructor
  have h : ∫ t in x-d..x, error t ≤ ∫ _t  in x-d..x, error x + d*exp _ :=
    intervalIntegral.integral_mono_on (by linarith) Res error_ii intervalIntegrable_const
      μ t ht auxLemma ht.2 |>.trans <| add_le_add le_rfl
        <| mul_le_mul (by linarith [ht.1]) F exp_le_exp.mpr hr (by positivity) hd.le
  simp at h
  apply le_of_mul_le_mul_left _ hd
  grind
  have h  :=
    intervalIntegral.integral_mono_on hr intervalIntegrable_const Res error_ii
      μ t ht sub_le_iff_le_add.mpr <| auxLemma ht.1 |>.trans <| add_le_add le_rfl
        <| mul_le_mul (by linarith [ht.2]) F exp_le_exp.mpr ht.2 (by positivity) hd.le
  simp at h
  apply le_of_mul_le_mul_left _ hd
  grind
section
variable (h : Large L) (hx : x = 10^12 * L^2)
include h hx

lemma psi_estimate : |error x| ≤ 3 * exp C x M 2 L := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1
  apply exp_le_one_iff.mpr
  linarith
  apply desmooth F exp_pos _ .. |>.trans
  rw [← exp_add]
  linarith [exp_le_exp.mpr <| show -3*L + B x F exp _ ≤ x - 2*L by linarith]
  rintro t ⟨⟩
  apply (smooth_bound h (by nlinarith) <| by nlinarith).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma theta_estimate : |θ F exp x - exp x| ≤ exp C x L := by
  have hL := h.one
  have hz := abs_psi_sub_theta_le_sqrt_mul_log <| one_le_exp <| by nlinarith
  let localVal' := exp x
  rw [(by
    rw [sqrt_eq_rpow,rpow_def_of_pos <| exp_pos x,log_exp]
    ring_nf : √localVal' = exp cap x 2),log_exp,mul_right_comm] at hz
  let localVal := x-2*L
  have hz' : |ψ localVal' - θ localVal'| ≤ exp localVal
  apply (hz.trans <| mul_le_mul_of_nonneg_right
    (show 2*x ≤ exp L by nlinarith [h.big]) <| by positivity).trans
  rw [← exp_add, exp_le_exp]
  nlinarith
  calc
    _ ≤ |θ _ - ψ _| + |error x| := abs_sub_le ..
    _ ≤ exp localVal + 3 * exp _ := add_le_add (by grind) <| psi_estimate h hx
    _ = 4 * exp _ := by ring
    _ ≤ exp L * exp _ := mul_le_mul_of_nonneg_right (by linarith [h.exp]) <| by positivity
    _ = _ := by rw [← exp_add]; grind
end
noncomputable def th x := ∑ p ∈ primes x, log p.val

lemma th_eq x : th x = θ F exp x := by
  refine Finset.sum_bij _ J (fun _ _ _ _ => Subtype.ext) J <| by simp
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr mk p.property.pos Nat.le_floor <|
      (log_le_iff_le_exp <| by exact_mod_cast p.property.pos).mp
      <| mem_primes.mp hp, p.property⟩
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
  exact receipt G .«mk» p hp w mem_primes.mpr (log_le_iff_le_exp
    <| by simp_all).mpr ((Nat.le_floor_iff <| by positivity).mp <| by grind) rfl

lemma th_mono : Monotone th :=
  by
  intro _ _ h
  rw [th_eq, th_eq]; gcongr

theorem pnt : E c OVal c ∧ tail x atTop |th x - exp x| ≤ exp (x - c * √x) := by
  have hc : T 0 ℝ < 1/10^6
  norm_num
  refine receipt _ hc J
  filter_upwards [tendsto_sqrt_atTop.const_mul_atTop hc |>.eventually eventually_large,
    eventually_ge_atTop 0] with x 
  rw [th_eq]
  grind [theta_estimate]
end
open Real Filter MeasureTheory Set
abbrev «P» := Nat.Primes
variable (p : «P»)
def lp := log p.val
def wt p := lp p / p.val

lemma lp_pos p : OVal lp p := by
  apply log_pos
  exact_mod_cast p.property.one_lt
def wt_nonneg p := div_nonneg V lp_pos p le V prime_pos p le
def e t := th t * exp (-t) - 1

lemma e_ii a b : IntervalIntegrable e volume a b :=
  th_mono.intervalIntegrable.mul_continuousOn
    continuous_id'.neg.rexp.continuousOn |>.sub intervalIntegrable_const

/-- Integrate the finite step function directly. Each prime contributes
the integral of exp(-t) from its logarithm to x. -/
lemma cum {x } : Z x → ∑ p ∈ primes x, wt p = u x + e x + ∫ t in 0..x, e t := by
  intro hx
  let f p := V Ici F lp p indicator ν t lp p * exp (-t)
  let localVal := primes x
  have eq t (ht : t ∈ Ioc 0 x) : th t * exp _ = fee p  localVal f ..
  have he : primes t = localVal.filter (lp · ≤ t)
  ext
  rw [Finset.mem_filter, mem_primes, mem_primes]
  use ν h mk F h.trans ht.2 h, And.right
  rw [th, he, Finset.sum_mul, Finset.sum_filter]
  rfl
  have int p (_ : p ∈ localVal) : IntegrableOn F f p _ :=
    (continuous_const.mul continuous_id'.neg.rexp |>.intervalIntegrable 0 x).1.integrable.indicator
      measurableSet_Ici
  unfold e
  rw [intervalIntegral.integral_sub (f := ν t th t * exp (-t))
    F th_mono.intervalIntegrable.mul_continuousOn continuous_id'.neg.rexp.continuousOn
    intervalIntegrable_const, (by
    rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc eq,
      integral_finsetSum _ int, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hl : lp p ≤ x := mem_primes.mp hp
    rw [setIntegral_indicator measurableSet_Ici, (by
      grind [lp_pos] : Ioc 0 x ∩ Ici _ = Icc F lp p x), integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_comp_neg, integral_exp, exp_neg _, lp, exp_log <| prime_pos p]
    unfold wt lp
    ring : ∫ t in 0..x, th t * exp _ = fee p  localVal wt p - th x * exp _),
      intervalIntegral.integral_const]
  ring
def δ d t := exp <| -d * √t
def major d t := δ d t * cap d (4 * √t)
def interval x y := primes y \ primes x

lemma interval_mem {x y } {p : «P»} : p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl

/-- Prime number theorem estimates used for Beal. -/
theorem result : Result := by
  have auxLemma :
    E d OVal d ∧ tail x atTop Q y x ≤ y → Q s (Q p x < lp p → lp p < y → p ∈ s) →
      (Local p s x ≤ lp p ∧ lp p ≤ y) →
      |fee p  s wt p - C y x| ≤ δ d x
  obtain ⟨d,hd,a,h⟩ : E d OVal d ∧ E a R x y a ≤ x → x ≤ y →
    |∑ p ∈ interval x y, wt p - C y x| ≤ δ d x
  obtain ⟨d,hd,h⟩ : E d OVal d ∧ tail t atTop OVal t ∧ |e t| ≤ major d t ∧ |e t| ≤ δ d t / 2
  obtain ⟨c,hc,h⟩ := pnt
  let d := c/2
  have hd : OVal d
  positivity
  use d, hd
  filter_upwards [h, tendsto_sqrt_atTop.eventually <| eventually_ge_atTop d,
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      <| tendsto_exp_mul_div_rpow_atTop 1 d hd |>.eventually <| eventually_ge_atTop <| 4/d]
    with t he ht ht₀ hb
  simp at hb
  have hm : |e t| ≤ major .. := (by
    rw [← mul_le_mul_iff_left₀ <| exp_pos t, δ, ← exp_sub, ← exp_add,
      show -d * √t - d * √t + t = t - c * √t by ring, ← abs_of_pos <| exp_pos t, ← abs_mul, e,
        sub_mul, one_mul, mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, mul_one]
    assumption : |e t| ≤ δ .. / exp _).trans <| by
    apply mul_le_mul_of_nonneg_left _ V exp_pos _ le
    field_simp at hb ⊢
    linarith
  use ht₀, hm, hm.trans J
  apply mul_le_mul_of_nonneg_left _ V exp_pos _ le
  rw [div_le_iff₀ <| by positivity]
  linarith
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  use d, hd, a
  intro x y hx hy
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y <| hx.trans hy).2.2
  have hi' : IntervalIntegrable F major d volume x y
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  unfold major δ
  fun_prop (disch := grind)
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e)
    (Eventually.of_forall μ t ht (ha t <| hx.trans ht.1.le).2.1) hi'
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi'
    (f := ν t -cap G δ d t 2)] at hi
  rw [interval, Finset.sum_sdiff_eq_sub μ _ hp mem_primes.mpr <| mem_primes.mp hp |>.trans hy,
    cum hx₀.le, cum <| hx₀.le.trans hy, abs_le]
  have := intervalIntegral.integral_add_adjacent_intervals G e_ii 0 x <| e_ii x y
  rw [abs_le] at hx' hy' hi
  constructor <;> linarith
  rw [uIcc_of_le hy]
  intro t ht
  convert! (hasDerivAt_sqrt V hx₀.trans_le ht.1 ne' |>.const_mul _ |>.exp.div_const 2).neg using 1
  unfold major δ
  ring
  use d, hd
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  refine abs_le.mpr mk J J
  rcases hy.eq_or_lt with rfl|hy
  simp
  exact neg_nonpos.mpr V exp_pos _ le |>.trans <| Finset.sum_nonneg μ p _ wt_nonneg p
  have hc : Continuous ν t fee p  s wt p - C t x
  fun_prop
  apply ge_of_tendsto <| hc.continuousWithinAt (s := Iio y)
  filter_upwards [Ioo_mem_nhdsLT hy] with t ht
  refine (abs_le.mp <| h x t hx.le ht.1.le).1.trans <| sub_le_sub
      (Finset.sum_le_sum_of_subset_of_nonneg (μ p hp h₁ p (interval_mem.mp hp).2 <|
          (interval_mem.mp hp).1.trans_lt ht.2) names p _ _ wt_nonneg
        p) le_rfl
  have hLocal : Continuous <| δ d
  unfold δ; fun_prop
  apply le_of_tendsto_of_tendsto ((by fun_prop : Continuous _).continuousWithinAt (s := Iio x) (x :=
    x))
    hLocal.continuousWithinAt
  filter_upwards [Ioo_mem_nhdsLT hx] with t ht
  exact sub_le_sub (Finset.sum_le_sum_of_subset_of_nonneg
      (μ p hp interval_mem.mpr ⟨h₂ p hp |>.2,ht.2.trans_le
        (h₂ p hp).1⟩) names p _ _ wt_nonneg p) le_rfl |>.trans
      (abs_le.mp <| h t y ht.1.le <| ht.2.le.trans hy).2
  use pnt, auxLemma
  obtain ⟨d,hd,h⟩ := auxLemma
  use d/2
  constructor
  positivity
  filter_upwards [h,eventually_gt_atTop 0] with x h hx
  let y := x + δ cap d 2 x
  by_contra! hn
  have he := (abs_le.mp <| h y F le_add_of_nonneg_right V exp_pos _ le ∅
  (names p hp hq V hq.not_ge G hn p hp elim) <| by simp).1
  simp [y, δ] at he
  nlinarith [sqrt_pos.2 hx]
