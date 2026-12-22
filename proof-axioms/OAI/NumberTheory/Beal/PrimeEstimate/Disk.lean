/-
Compare Mathlib.Analysis.Complex.Harmonic.Analytic.
Differentiability after isExactOn_ball.

Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import OAI.Arithmetic

/-! # Local logarithmic derivative bounds

Classical ingredients of the de la Vallée Poussin argument. We can get a
one-sided bound, saving the contribution of any one nearby zero, by an induction:
divide off the zero; the disk norm / value-at-center ratio drops by a factor ≥2.
When there are no zeros nearby, just use Borel–Carathéodory on a log.
-/

noncomputable section

open Complex Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {f : ℂ → ℂ} {c : ℂ} {R L : ℝ}

/-- Full derivative bound in the zero-free case. -/
public theorem disk_free (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖) {z : ℂ} (hz : dist z c ≤ R/4) :
    ‖logDeriv f z‖ ≤ 8 * L / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) := (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hc0,hg⟩ := hd.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hF (w) (hw : w ∈ ball c R) : HasDerivAt (fun w => f w * exp (-g w)) 0 w := by
    refine ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul
      (hg w hw).neg.cexp).congr_deriv ?_
    have := div_mul_cancel₀ (deriv f w) (hn w hw)
    rw [logDeriv_apply]
    linear_combination -(exp (-g w)) * this
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ L := by
    have h := (convex_ball c R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hF w hw).hasDerivWithinAt) (fun _ _ => norm_zero.le) hc hw
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hc0, neg_zero, exp_zero, mul_one] at h
    have h' := hb w hw
    rw [← h, norm_mul, norm_exp, neg_re, mul_left_comm, ← Real.exp_add] at h'
    exact sub_nonneg.1 (Real.one_le_exp_iff.1 ((le_mul_iff_one_le_right
      (norm_pos_iff.2 (hn w hw))).1 h'))
  -- Cauchy's estimate on the circle about z only needs the size of the logarithm
  -- on that circle. The circle lies in the concentric disk of half the original radius.
  have hsub : closedBall z (R/4) ⊆ ball c R := closedBall_subset_ball' (by linarith_grobner)
  rw [← (hg z (hsub (mem_closedBall_self (by positivity)))).deriv,
    show 8 * L / R = 2 * L / (R/4) by field_simp; grobner]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hgd.diffContOnCl_ball hsub) fun w hw => ?_
  have hw' : ‖w-c‖ ≤ R/2 := by
    rw [← dist_eq_norm_sub]
    linarith_grobner [mem_sphere.mp hw, dist_triangle w z c]
  have hm : Set.MapsTo (· + c) (ball 0 R) (ball c R) := by
    intro u hu
    simpa [mem_ball,dist_eq_norm_sub] using hu
  have hh := borelCaratheodory_zero hL
    (hgd.comp (by fun_prop) hm) (fun u hu => hre _ (hm hu)) hR
    (show w-c ∈ ball 0 R from mem_ball_zero_iff.mpr (hw'.trans_lt (half_lt_self hR))) (by simpa)
  rw [Function.comp_apply,sub_add_cancel] at hh
  exact hh.trans ((div_le_iff₀ (by linarith_grobner)).mpr
    (mul_le_mul_of_nonneg_left (by linarith_grobner) (by positivity)))

lemma peel_bound (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    {m : ℝ} (hm : 0 < m) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ m * ‖f c‖)
    {ρ : ℂ} (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
    ∀ z ∈ ball c R, ‖dslope f ρ z‖ ≤ (m/2) * ‖dslope f ρ c‖ := by
  intro z hz
  have hn (w : ℂ) : ‖f w‖ = dist w ρ * ‖dslope f ρ w‖ := by
    rw [dist_eq_norm_sub, ← norm_smul, sub_smul_dslope, h0, sub_zero]
  have hr := mem_ball.mp hr
  calc
    _ ≤ m * ‖f c‖ / (R/2) := by
      by_cases h : z ∈ ball ρ (R/2)
      · have hsub : ball ρ (R/2) ⊆ ball c R := ball_subset_ball' (by linarith_grobner)
        refine norm_dslope_le_div_of_mapsTo_ball (hf.mono hsub) ?_ h
        intro w hw
        simpa only [mem_closedBall,h0,dist_zero_right] using hb w (hsub hw)
      · rw [le_div_iff₀ (by positivity),mul_comm]
        refine (mul_le_mul_of_nonneg_right (not_lt.mp (mt mem_ball.mpr h)) (norm_nonneg _)).trans ?_
        simpa only [← hn] using hb z hz
    _ ≤ m * ((R/4) * ‖dslope f ρ c‖) / (R/2) := by
      rw [hn,dist_comm]
      gcongr
    _ = _ := by field_simp; grobner

/-- The real part bound, with a saving for any given nearby zero. -/
public theorem disk_lower (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hc : f c ≠ 0)
    (hl : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖) :
    -(32 * L / R) ≤ (logDeriv f c).re ∧
      ∀ ρ ∈ ball c (R/4), f ρ = 0 →
      (1 / (c-ρ)).re - 32 * L / R ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp L) (by norm_num : (1:ℝ) < 2)
  have hm : 0 < Real.exp L := Real.exp_pos _
  generalize he : Real.exp L = m at hn hb hm
  replace he := he.symm.le
  have hsub : ball c (R/4) ⊆ ball c R := ball_subset_ball (by linarith_grobner)
  induction n generalizing f m with
  | zero =>
    have hh := hb c (mem_ball_self hR)
    rw [pow_zero] at hn
    exact (not_lt_of_ge hh (mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) hn)).elim
  | succ n ih =>
    have bonus (ρ : ℂ) (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
        (1 / (c-ρ)).re - 32 * L / R ≤ (logDeriv f c).re := by
      let g := dslope f ρ
      have hprod (w) : (w-ρ) * g w = f w := by simpa [h0] using sub_smul_dslope f ρ w
      obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp (show (c-ρ) * g c ≠ 0 by rw [hprod]; exact hc)
      have hg : DifferentiableOn ℂ g (ball c R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds (hsub hr))).mpr hf
      have hgl (z) (hz : z ∈ ball c R) (h : g z = 0) : z.re ≤ c.re :=
        hl z hz (by rw [← hprod,h,mul_zero])
      rw [pow_succ] at hn
      have hg' := (ih hg hc₂ hgl (m/2) (by linarith_grobner)
        (peel_bound hR hf hm hb hr h0) (by positivity) (by linarith_grobner)).1
      have heq := logDeriv_mul (f := fun w => w-ρ) c hc₁ hc₂ (by fun_prop)
        (hg.differentiableAt (ball_mem_nhds c hR))
      rw [show (fun w => w - ρ) * g = f from funext hprod] at heq
      rw [heq,add_re,logDeriv_apply,deriv_sub_const,deriv_id'']
      exact add_le_add le_rfl hg'
    refine ⟨?_,bonus⟩
    by_cases hnz : ∀ z ∈ ball c (R/4), f z ≠ 0
    · have h := disk_free (by positivity) hL (hf.mono hsub) hnz
        (fun z hz => (hb z (hsub hz)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
        (z := c) (by rw [dist_self]; positivity)
      rw [show 32*L/R = 8*L/(R/4) by field_simp; grobner]
      exact (abs_le.mp ((abs_re_le_norm _).trans h)).1
    · push Not at hnz
      obtain ⟨ρ,hr,h0⟩ := hnz
      refine le_trans ?_ (bonus ρ hr h0)
      suffices 0 ≤ (1 / (c-ρ)).re by linarith_grobner
      rw [one_div,inv_re,sub_re]
      exact div_nonneg (sub_nonneg.mpr (hl ρ (hsub hr) h0)) (normSq_nonneg _)

end OAI.NumberTheory.Beal.PrimeEstimate
