-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Sets of places above finite primes
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]
/-- Finite places over `p`. -/
def pPlaces (p : ℕ)  := (FinPlace.finite_resPrime K p).toFinset

variable {K}
@[simp] lemma mem_pPlaces {v } {p } : v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

variable (K) in
lemma pPlaces_nonempty p [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  use v.1, mem_pPlaces.mpr v.2

variable (K) in
lemma card_pPlaces_le p [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K <| PadicAlgCl p]
  apply Finset.card_le_card_of_surjOn fun σ => (PPlace.ofEmb σ).val
  intro v hv
  let w : PPlace .. := ⟨v, mem_pPlaces.mp hv⟩
  use w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding
end OAI.NumberTheory.Transcendence.Arith
