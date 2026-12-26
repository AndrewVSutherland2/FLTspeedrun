module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Sets of places above finite primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) := (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} : v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

variable (K) in
lemma pPlaces_nonempty (p : ℕ) [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  exact ⟨v.1, mem_pPlaces.mpr v.2⟩

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  exact ⟨w.embedding, Finset.mem_univ _, congrArg Subtype.val w.ofEmb_embedding⟩

end OAI.NumberTheory.Transcendence.Arith
