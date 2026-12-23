import OAI.NumberTheory.Primes
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

namespace FinPlace
variable {«K»} [Field «K»] [NumberField «K»] (v : FinPlace «K»)
def embedding  := PPlace.embedding mk v rfl
@[simp] lemma norm_embedding x : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding ..
