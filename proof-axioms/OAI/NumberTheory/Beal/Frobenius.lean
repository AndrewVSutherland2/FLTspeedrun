module -- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib.FieldTheory.Galois.Basic

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

public noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Beal

open Polynomial in
/-- A Frobenius element for a homomorphism to a domain of characteristic `p`. If each `σ`
fails at some `y σ`, put these elements into one polynomial `f`. The product of the
`X - σ f` has integral coefficients, so its value at `f ^ p`, with the variable of `f`
replaced by its `p`-th power, is the `p`-th power of its value at `f`, which is zero.
Some factor vanishes, and this contradicts the choice of `y`. -/
private theorem exists_frobenius {S G k : Type*} [CommRing S] [Group G] [Finite G]
    (a : G →* (S →+* S)) (inv : ∀ s, (∀ σ, a σ s = s) → s ∈ Set.range (algebraMap ℤ S))
    [CommRing k] [IsDomain k]
    (φ : S →+* k) (p : ℕ) [Fact p.Prime] [CharP k p] : ∃ σ : G, ∀ x, φ (a σ x) = φ x ^ p := by
  by_contra! h
  choose y hy using h
  have := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let f : S[X] := ∑ i, C (y i) * X ^ (e i).val
  let m : S[X][X] := ∏ σ, (X - C (f.map (a σ)))
  let χ := eval₂RingHom (mapRingHom φ) (f.map φ)
  let ψ := eval₂RingHom (eval₂RingHom (C.comp φ) (X ^ p)) (f.map φ ^ p)
  have hinv (τ : G) : m.map (mapRingHom (a τ)) = m := by
    simp only [m, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [coe_mapRingHom, map_map]
    congr 4
    exact (map_mul a τ σ).symm
  obtain ⟨M, hM⟩ : ∃ M : ℤ[X][X], M.map (mapRingHom (algebraMap ℤ S)) = m := by
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k => ?_)
    refine inv _ fun τ => ?_
    have := congrArg (fun q => (q.coeff n).coeff k) (hinv τ)
    rwa [coeff_map, coe_mapRingHom, coeff_map] at this
  have key : ψ m = χ m ^ p := by
    have : ψ.comp (mapRingHom (mapRingHom (algebraMap ℤ S))) =
        (frobenius k[X] p).comp (χ.comp (mapRingHom (mapRingHom (algebraMap ℤ S)))) := by
      ext <;> simp [ψ, χ, frobenius_def]
    rw [← hM]; exact congrArg (· M) this
  have hχ : χ m = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    have : a 1 = .id S := map_one a
    simp [χ, this]
  rw [hχ, zero_pow (Fact.out : p.Prime).ne_zero, map_prod, Finset.prod_eq_zero_iff] at key
  obtain ⟨σ, -, h⟩ := key
  have h1 : ψ (X - C (f.map (a σ))) = 
      ∑ i, C (φ (y i) ^ p - φ (a σ (y i))) * X ^ (p * (e i).val) := by
    simp only [ψ, f, map_sub, sub_mul, Finset.sum_sub_distrib, Polynomial.map_sum, map_sum,
      sum_pow_char, coe_eval₂RingHom, eval₂_X, eval₂_C,
      Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval₂_mul, eval₂_X_pow,
      mul_pow, C_pow, ← pow_mul, mul_comm p]
    rfl
  have := congrArg (coeff · (p * (e σ).val)) (h1.symm.trans h)
  refine hy σ (sub_eq_zero.1 ?_).symm
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at this
  rw [Finset.sum_eq_single σ] at this
  · simpa using this
  · intro i _ hi
    rw [ite_eq_right, mul_zero]
    exact fun h => hi (e.injective
      (Fin.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h))).symm
  · simp

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- Choice of arithmetic Frobenius (arbitrary if there is none). -/
def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1

attribute [-instance] Module.FaithfullyFlat.faithfulSMul in
theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K, v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by
  let a : Gal(K/ℚ) →* (𝓞 K →+* 𝓞 K) :=
    { toFun := fun σ => RingOfIntegers.mapRingHom σ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have inv (x : 𝓞 K) (h : ∀ σ, a σ x = x) : x ∈ Set.range (algebraMap ℤ (𝓞 K)) := by
    obtain ⟨r, hr⟩ : (x : K) ∈ Set.range (algebraMap ℚ K) :=
      (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => congrArg (fun z : 𝓞 K => (z : K)) (h σ)
    have hi : IsIntegral ℤ (algebraMap ℚ K r) := by rw [hr]; exact RingOfIntegers.isIntegral_coe x
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hi)
    exact ⟨n, RingOfIntegers.ext (by simpa using hr)⟩
  have := Fact.mk v.resPrime.property
  have : CharP (𝓞 K ⧸ v.asIdeal) v.resPrime.val := ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem, v.natCast_mem]⟩
  obtain ⟨σ, hσ⟩ := exists_frobenius a inv (Ideal.Quotient.mk v.asIdeal) v.resPrime.val
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  exact ⟨σ, fun x => (v.abv_lt_one_iff (a σ x - x ^ v.resPrime.val)).mpr
    (Ideal.Quotient.eq.1 ((hσ x).trans (map_pow _ _ _).symm))⟩

end OAI.NumberTheory.Beal
