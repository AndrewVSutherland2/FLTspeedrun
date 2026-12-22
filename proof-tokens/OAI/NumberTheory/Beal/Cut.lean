-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Geometry
section
namespace OAI.NumberTheory.Beal
open Cone
/-- A reading has input type `I`, and is asked for across `J`. -/
@[ext] structure Cut where
  I : Sector
  J : Sector
  le : J ≤ I

@[simps] def Cut.full (I : Sector) : Cut := .mk I I le_rfl
end OAI.NumberTheory.Beal
