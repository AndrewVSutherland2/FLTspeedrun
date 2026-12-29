module -- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib.RingTheory.Invariant.Galois
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.RingTheory.Frobenius

public noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Beal
/-- The action of the Galois group over `ℚ` on the field. The general instance for `AlgEquiv` is not
found when rewriting with action lemmas, since the `ℚ`-algebra structure is given by `ratCast`. -/
instance galAction (K : Type*) [Field K] [CharZero K] : MulSemiringAction Gal(K/ℚ) K :=
  AlgEquiv.applyMulSemiringAction

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1
theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K, v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by
  -- Similarly to the relative version in Transcendence/Arith/Place/Unramified.lean.
  have : Finite (𝓞 K ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    simpa [v.absNorm_eq] using pow_ne_zero _ v.resPrime.property.ne_zero
  let invariant := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g b).trans
        (congrArg (fun z : 𝓞 K => (z : K)) (hb g))⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  exact ⟨σ, fun x => ((v.abv_lt_one_iff (σ • x - x ^ v.resPrime.val)).mpr (by
    have h := hσ x
    rwa [v.under_int, Int.card_ideal_quot] at h))⟩
end OAI.NumberTheory.Beal
