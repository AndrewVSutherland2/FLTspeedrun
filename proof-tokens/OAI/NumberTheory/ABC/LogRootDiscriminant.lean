-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
import Mathlib

/-! # The logarithmic root discriminant -/

section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField Real
/-- The logarithmic root discriminant. -/
def logRootDiscriminant K [Field K] [NumberField K]  :=
  Real.log |discr K| / Module.finrank ℚ K

variable (K : Type*) [Field K] [NumberField K]
end OAI.NumberTheory.ABC
