module -- Revised for ShortFLT6, adapted from OpenAI.
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Inner product rigidity

Moving the two centers along the diagonals gives the parallelogram law
at smooth points. By density, every compatible norm comes from an inner product.
See `ShiftedCrossingCost.innerProductSpace`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
-- Shorten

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
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Twice the directional gain minus the squared distance is bounded on
each cut by twice the total budget. If their sum exceeded the same bound,
the shift equal to half their difference would improve both costs. -/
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
  have cap {a : E} {v : E →L[ℝ] ℝ} (h : HasFDerivAt (‖·‖) v a) (z : E) : gain v z ≤ 2 * S := by
    dsimp [gain, S]
    linarith [mul_le_mul_of_nonneg_left (bound (z := z) hf) ht.le,
      mul_le_mul_of_nonneg_left (bound (z := z) h) hu.le,
      sq_nonneg (t-u), sq_nonneg (t+u-‖z‖)]
  change gain g p + gain (-g) m ≤ 2 * S
  by_contra! hfail
  let δ := (gain g p - gain (-g) m) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith [cap hg' m]
  have hmax : δ < S := by dsimp [δ]; linarith [cap hg p]
  have dir {r : ℝ} {v : E →L[ℝ] ℝ} {z : E} (hr : 0 ≤ r) (hz : r < gain v z) :
      Real.sqrt r * ‖z‖ < t * f z + u * v z := by
    dsimp [gain] at hz
    linarith [sq_nonneg (Real.sqrt r - ‖z‖), Real.sq_sqrt hr]
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p)
    (dir (show 0 ≤ S + δ by linarith) (by dsimp [δ]; linarith))
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (dir (show 0 ≤ S - δ by linarith) (by dsimp [δ]; linarith))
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
  linarith only [h]

/-- The two crossed placements force the norm to come from a real inner product. -/
public theorem ShiftedCrossingCost.innerProductSpace [FiniteDimensional ℝ E]
    (cost : ShiftedCrossingCost E) : Nonempty (InnerProductSpace ℝ E) := by
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y => ?_⟩
  cases subsingleton_or_nontrivial E with
  | inl h => simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  | inr h =>
    have dense := dense_differentiableAt_norm (E := E)
    have lower : ∀ p : E × E, 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 :=
      (dense.prod dense).induction (fun _ hp => cost.lower hp.1 hp.2)
        (isClosed_le (by fun_prop) (by fun_prop))
    have h' := lower (x + y, x - y)
    have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
    have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
    dsimp only at h'
    rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
    linarith [lower (x, y)]
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
