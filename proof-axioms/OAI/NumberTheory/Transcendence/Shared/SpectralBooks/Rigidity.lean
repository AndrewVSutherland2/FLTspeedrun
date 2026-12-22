module -- Revised for ShortFLT6, adapted from OpenAI.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Inner product rigidity

Moving the two centers along the diagonals gives the parallelogram law
at smooth points. By density, the law holds everywhere.
See `ShiftedCrossingCost.parallelogram`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
On each cut use the derivative to measure the gain from a small displacement,
then balance these two gains with a single shift.
-/

noncomputable section
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
@[expose] public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have along {a : E} {p : E →L[ℝ] ℝ} (h : HasFDerivAt (‖·‖) p a) :
      HasDerivAt (fun ε : ℝ => ‖a - ε • z‖) (-p z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using h.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using (((along hf).const_mul t).add ((along hg).const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have decrease : t * -f z + u * -g z + ‖z‖ * r < 0 := by
    rw [mul_neg, mul_neg, ← neg_add, ← sub_eq_neg_add, sub_lt_zero, mul_comm ‖z‖]
    exact hz
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) decrease
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Twice the directional gain minus the squared distance is bounded on
each cut by twice the total budget. If their sum exceeded this bound,
there would be a shift that improves both costs. -/
private theorem ShiftedCrossingCost.pair {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (p m : E) :
    2 * (t * f p + u * g p) - ‖p‖ ^ 2 + (2 * (t * f m + u * (-g) m) - ‖m‖ ^ 2)
      ≤ 2 * (t ^ 2 + u ^ 2) := by
  let S := t ^ 2 + u ^ 2
  let gain (v : E →L[ℝ] ℝ) (z : E) := 2 * (t * f z + u * v z) - ‖z‖ ^ 2
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have bound {a z : E} {v : E →L[ℝ] ℝ} (h : HasFDerivAt (‖·‖) v a) : v z ≤ ‖z‖ := by
    simpa using (le_abs_self (v z)).trans (v.le_of_opNorm_le
      (h.le_of_lipschitz lipschitzWith_one_norm) z)
  -- Bound each gain by completing the square, then compare the
  -- arithmetic mean of the two weights with their quadratic mean.
  have cap {a : E} {v : E →L[ℝ] ℝ} (h : HasFDerivAt (‖·‖) v a) (z : E) : gain v z ≤ S + S := by
    have hz : t * f z + u * v z ≤ (t + u) * ‖z‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (bound hf) ht.le)
        (mul_le_mul_of_nonneg_left (bound h) hu.le)
    apply sub_le_iff_le_add.mpr
    refine (mul_le_mul_of_nonneg_left hz zero_le_two).trans ?_
    rw [← mul_assoc, ← two_mul S]
    exact (two_mul_le_add_sq _ _).trans (add_le_add_left add_sq_le _)
  rw [two_mul S]
  change gain g p + gain (-g) m ≤ S + S
  by_contra! hfail

  -- A violation leaves an open interval of shifts that improve both cuts.
  obtain ⟨δ, hl, hr⟩ := exists_between
    (show S - gain (-g) m < gain g p - S from sub_lt_sub_iff.mpr hfail)
  have hmin : -S < δ := (neg_le_sub_iff_le_add'.mpr (cap hg' m)).trans_lt hl
  have hmax : δ < S := hr.trans_le (sub_le_iff_le_add.mpr (cap hg p))
  have dir {r : ℝ} {v : E →L[ℝ] ℝ} {z : E} (hr : 0 ≤ r) (hz : r < gain v z) :
      Real.sqrt r * ‖z‖ < t * f z + u * v z := by
    apply lt_of_mul_lt_mul_left _ (zero_le_two : (0 : ℝ) ≤ 2)
    rw [← mul_assoc]
    have hh := two_mul_le_add_sq (Real.sqrt r) ‖z‖
    rw [Real.sq_sqrt hr] at hh
    exact hh.trans_lt (lt_sub_iff_add_lt.mp hz)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p)
    (dir (neg_lt_iff_pos_add'.mp hmin).le (lt_sub_iff_add_lt'.mp hr))
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (dir (sub_nonneg.mpr hmax.le) (sub_lt_comm.mp hl))
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m))) (max_lt h₁ h₂)

/-- The derivatives at two smooth points norm those points. Pair the sum and
difference of the weighted derivatives with the corresponding diagonals.
The mixed terms cancel, leaving a bound entirely in the original space. -/
private theorem ShiftedCrossingCost.lower [Nontrivial E] (cost : ShiftedCrossingCost E)
    {x y : E} (hx : DifferentiableAt ℝ (‖·‖) x) (hy : DifferentiableAt ℝ (‖·‖) y) :
    2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  have hy0 : y ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hy)
  have hp := norm_pos_iff.mpr hx0
  have hq := norm_pos_iff.mpr hy0
  have h := cost.pair (norm_smul_inv_norm (𝕜 := ℝ) hx0)
    (norm_smul_inv_norm (𝕜 := ℝ) hy0)
    (hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr hp))
    (hy.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr hq)) hp hq (x+y) (x-y)
  simp only [neg_apply, map_add, map_sub, hx.fderiv_norm_self, hy.fderiv_norm_self] at h
  -- Sum the two gains by derivative, so that the mixed terms cancel.
  have cancel (a b : ℝ) : a * (a + b) + a * (a - b) = a ^ 2 + a ^ 2 := by
    rw [← mul_add, add_add_sub_cancel, mul_add, sq]
  rw [sub_add_sub_comm, ← mul_add, add_add_add_comm (_ * _) (_ * _) (_ * _) (_ * _),
    neg_sub_neg, add_comm _ ‖y‖, cancel, cancel] at h
  -- The paired gains are twice the budget. Move one copy to the other side.
  rw [add_add_add_comm (_ ^ 2) (_ ^ 2) (_ ^ 2) (_ ^ 2), mul_add,
    sub_le_comm, add_sub_cancel_left] at h
  exact h

/-- The two crossed placements force the parallelogram law. -/
public theorem ShiftedCrossingCost.parallelogram [FiniteDimensional ℝ E]
    (cost : ShiftedCrossingCost E) (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  cases subsingleton_or_nontrivial E with
  | inl h => simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  | inr h =>
    have dense := dense_differentiableAt_norm (E := E)
    have lower : ∀ p : E × E, 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 :=
      (dense.prod dense).induction (fun _ hp => cost.lower hp.1 hp.2)
        (isClosed_le (by fun_prop) (by fun_prop))
    -- Apply the lower bound again on the diagonals for the reverse inequality.
    have h' := lower (x + y, x - y)
    have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul, add_add_sub_cancel]
    have hm : x + y - (x - y) = (2 : ℝ) • y := by
      rw [two_smul, sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
    dsimp only at h'
    rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
    rw [mul_pow, mul_pow, ← mul_add, sq (2 : ℝ), mul_assoc, mul_le_mul_iff_right₀ zero_lt_two] at h'
    exact le_antisymm h' (lower (x, y))

section Law
variable (h : ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))

/-- The inner product with `z` determined by the norm. It is additive by the parallelogram law. -/
@[expose] public def polar (z : E) : E →+ ℝ :=
  have mid (x y : E) : (‖x + z‖ ^ 2 - ‖x - z‖ ^ 2) + (‖y + z‖ ^ 2 - ‖y - z‖ ^ 2) =
      2 * (‖(2:ℝ)⁻¹ • (x + y) + z‖ ^ 2 - ‖(2:ℝ)⁻¹ • (x + y) - z‖ ^ 2) := by
    have a := h ((2:ℝ)⁻¹ • (x + y) + z) ((2:ℝ)⁻¹ • (x - y))
    have b := h ((2:ℝ)⁻¹ • (x + y) - z) ((2:ℝ)⁻¹ • (x - y))
    rw [show (2:ℝ)⁻¹ • (x + y) + z + (2:ℝ)⁻¹ • (x - y) = x + z by module,
      show (2:ℝ)⁻¹ • (x + y) + z - (2:ℝ)⁻¹ • (x - y) = y + z by module] at a
    rw [show (2:ℝ)⁻¹ • (x + y) - z + (2:ℝ)⁻¹ • (x - y) = x - z by module,
      show (2:ℝ)⁻¹ • (x + y) - z - (2:ℝ)⁻¹ • (x - y) = y - z by module] at b
    linear_combination a - b
  .mk' (fun x => (‖x + z‖ ^ 2 - ‖x - z‖ ^ 2) / 4) fun x y => by
    have a := mid x y
    have b := mid (x + y) 0
    rw [zero_add, zero_sub, norm_neg, sub_self, add_zero, add_zero] at b
    linear_combination (b - a) / 4

/-- The inner product of a norm satisfying the parallelogram law. -/
public abbrev innerOfLaw : InnerProductSpace ℝ E where
  __ := ‹NormedSpace ℝ E›
  inner x y := (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4
  norm_sq_eq_re_inner x := by
    rw [sub_self, norm_zero, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
    exact (by ring : ‖x‖ ^ 2 = ((2 * ‖x‖) ^ 2 - 0 ^ 2) / 4)
  conj_inner_symm x y := by
    rw [add_comm, norm_sub_rev]; rfl
  add_left x y z := map_add (polar h z) x y
  smul_left x y r := map_real_smul (polar h y) (by
    change Continuous fun x => (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4
    fun_prop) r x

end Law

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
