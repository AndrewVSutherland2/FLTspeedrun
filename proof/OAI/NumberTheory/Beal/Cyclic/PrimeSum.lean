module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Shape

/-- Fourth roots used in the square construction. -/
def Root {K : Type*} [Field K] (w : K) : Prop := w^2 = -1

def row {K : Type*} [Field K] (w z : K) : Fin 2 → K := ![1 - z, w + w*z]

/-- Log norm of a flag for the two signs of z². -/
def weightLog (short : Bool) : ℝ := if short then 0 else Real.log 2 / 2

end Shape

open Real

abbrev Qbar := AlgebraicClosure ℚ

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.65. -/
def budget : ℝ := 6 * log 2 - 4.65

end OAI.NumberTheory.Beal.Cyclic
