import FLT.Terms
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.

/-! # The logarithmic root discriminant -/
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField 
/-- The logarithmic root discriminant. -/
def logRootDiscriminant «K» [NFld «K»]  :=
  Real.log |discr «K»| / Module.finrank ℚ «K»
