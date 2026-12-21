module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory

/-- Fix the scale by requiring a unit segment to have width one.
Only the positivity of the absolute first moment is needed. -/
def widthFactor : ℝ := 2 / ∫ x : ℝ, |x| ∂(gaussianReal 0 1)

private lemma moment_pos : 0 < ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x)
    IsGaussian.integrable_fun_id.abs).mpr
  have := nullSingletonClass_gaussianReal (μ := 0) (by simp : (1:NNReal) ≠ 0)
  simp [Function.support, ← Set.compl_ofPred, measure_compl]

lemma widthFactor_pos : 0 < widthFactor := div_pos zero_lt_two moment_pos

lemma widthFactor_mul : widthFactor * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 :=
  div_mul_cancel₀ _ moment_pos.ne'

end OAI.NumberTheory.Transcendence.Tensor.Flat
