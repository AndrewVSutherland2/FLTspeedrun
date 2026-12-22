-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Beal
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - x ^ v.resPrime.val) < 1
theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K, v.abv (frob v x - x ^ v.resPrime.val) < 1 := by
  -- Similarly to the relative version in Transcendence/Arith/Place/Unramified.lean.
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - x ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  use σ, fun x => (v.abv_lt_one_iff <| σ • x - x ^ v.resPrime.val).mpr <| hσ x
end OAI.NumberTheory.Beal
