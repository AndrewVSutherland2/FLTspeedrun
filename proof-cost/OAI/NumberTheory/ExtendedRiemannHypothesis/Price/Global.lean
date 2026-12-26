module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close


namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor.Diagonal Schanuel

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
public theorem ColdPrice.exists_pf (hc : NoCrossing) (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] : ∃ H : ColdPrice A, H.ProductFormula :=
  (Envelope.localProductFormula_of_height (Price.Height.exists_of_heightObstruction
    (TensorHeight.HeightObstruction.of_estimates
      (Cube.of_estimates fun K _ _ => @TensorPrice.plane hc K _ _)))).global

end OAI.NumberTheory.ExtendedRiemannHypothesis
