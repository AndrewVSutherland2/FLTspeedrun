-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Sets of places above finite primes
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable («K») [Field «K»] [NumberField «K»]
  {L } [Field L] 
/-- Finite places over `p`. -/
def pPlaces «p»   := FinPlace.finite_resPrime «K» «p» |>.toFinset

variable {«K»}
@[simp] lemma mem_pPlaces {v «p» } : v ∈ pPlaces «K» «p» ↔ v.resPrime.val = «p» :=
  Set.Finite.mem_toFinset _

variable («K») in
lemma pPlaces_nonempty «p» [Fact p.Prime] : pPlaces «K» «p» |>.Nonempty := by
  let : PPlace «K» «p» := Classical.ofNonempty
  use this.1, mem_pPlaces.mpr this.2
