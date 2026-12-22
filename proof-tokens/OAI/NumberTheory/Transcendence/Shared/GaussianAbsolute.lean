-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

section
namespace OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory Real Set
section
/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * ∫ x , |x| ∂ gaussianReal 0 1 = 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert by
    have h := integral_comp_abs (f := fun x  ↦ x * exp (-(1 / 2) * x ^ 2))
    simpa only [(by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) <| by norm_num
    norm_num  at h
    simpa   using h : ∫ x  in Ioi 0, x * exp (-(1 / 2) * x ^ 2) = 1), mul_one] using h using 1
  congr 
  ext 
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [ mul_assoc, ← mul_assoc, mul_inv_cancel₀ <| by positivity]
  grind
end
end OAI.NumberTheory.Transcendence
