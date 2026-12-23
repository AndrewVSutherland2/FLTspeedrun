-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! # Finite places and embeddings

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* A chosen embedding of the field into an algebraic closure of ℚ_p.
* `PPlace.card_fiber` giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

noncomputable section

open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {«F» : Type*} [NormedField «F»] [NormedAlgebra ℚ_[p] «F»] [IsUltrametricDist «F»]
section
variable (σ : K →+* «F»)
lemma exists_place : ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq J Fact.out J
  intro x y
  change ‖σ _‖ ≤ max ‖σ x‖ ‖σ y‖
  grind [map_add, IsUltrametricDist.norm_add_le_max]
  change ‖σ p‖ = _
  rw [map_natCast, ← map_natCast <| algebraMap ℚ_[p] «F», norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom := exists_place p σ |>.choose
@[simp] lemma abv_ofHom x : (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, exists_place .. |>.choose_spec]
end

variable {p}
lemma ofHom_eq_iff (σ : K →+* «F») v : ofHom p σ = v ↔ Q x ‖σ x‖ = v.val.abv x := by
  refine mk J ν h abv_injective <| AbsoluteValue.ext <| by simpa
  rintro rfl
  simp

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
instance : Nonempty <| PPlace K p := ⟨ofEmb <| Classical.arbitrary _⟩
end PPlace

namespace FinPlace
open scoped nonZeroDivisors

open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x } {n : ℕ} : Ideal.span {x} = v.asIdeal ^ n → v.abv x
    = (v.step ^ n)⁻¹ :=
  by
  intro h
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity <| mt Ideal.span_singleton_eq_bot.mpr <| h.symm ▸
      pow_ne_zero _ v.ne_bot,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v «w» : FinPlace K} {x } {n : ℕ} : Ideal.span {x} = v.asIdeal ^ n →
    «w» ≠ v → w.abv x = 1 :=
  by
  intro h hw
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact ν hle hw.symm <| HeightOneSpectrum.ext
    <| v.isMaximal.eq_of_le w.isPrime.ne_top <| Ideal.IsPrime.le_of_pow_le hle
end FinPlace

namespace PPlace
variable {p} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber «F» [NormedField «F»] [NormedAlgebra ℚ_[p] «F»]
    [IsUltrametricDist «F»] [IsAlgClosed «F»] :
    Nat.card {σ : K →+* «F» // ofHom p σ = v} = v.val.deg := by
  let localVal := algebraMap ℚ_[p] «F»
  have  := RingHom.charZero_iff localVal.injective |>.mp inferInstance
  obtain ⟨n, hn, h⟩ : ∃ n : ℕ, OVal n ∧ ∀ «w» : FinPlace K, E x Ideal.span {x} = w.asIdeal ^ n
  let n := Fintype.card <| ClassGroup <| 𝓞 K
  use n, Fintype.card_pos
  intro «w»
  have : Submodule.IsPrincipal <| w.asIdeal ^ n
  apply ClassGroup.mk0_eq_one_iff _ |>.mp
  change ClassGroup.mk0 (⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ ^ n) = 1
  simpa only [map_pow] using pow_card_eq_one
  obtain ⟨⟩ := Submodule.IsPrincipal.principal <| w.asIdeal ^ n
  simp_all
  obtain ⟨x, hx⟩ := h v.val
  have hz (z : ℤ) : ‖ T z «F»‖ = ‖ T z.natAbs «F»‖
  simp
  refine pow_right_strictAnti₀ (a := v.val.abv x) J J |>.injective J
  simpa [v.val.abv_of_span_eq_pow hx] using inv_pos.mpr <| pow_pos v.val.step_pos n
  exact v.val.abv_of_span_eq_pow hx ▸ inv_lt_one_of_one_lt₀ <| one_lt_pow₀ v.val.one_lt_step hn.ne'
  calc
    _ = ∏ _ : {σ : K →+* «F» // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* «F», ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (ofHom p · = v)]
      have h1 (σ : {σ : K →+* «F» // ofHom p σ = v})  :=
        ofHom_eq_iff .. |>.mp σ.property x
      have h2 (σ : {σ : K →+* «F» // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1
      rw [← abv_ofHom p]
      grind [FinPlace.abv_of_span_eq_pow_ne]
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ «F» <| Algebra.norm ℚ T x K‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp <| RingHom.equivRatAlgHom ..]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, (by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, (by
    rw [← map_natCast <| localVal, norm_algebraMap', Padic.norm_p] : ‖ T p «F»‖ = (p :
      ℝ)⁻¹), inv_pow] : ‖ T v.val.asIdeal.absNorm «F»‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹),
        v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

/-- The norm calculation gives a nonempty fibre without passing through a completion. -/
theorem has_embedding : ∃ σ : K →+* PadicAlgCl p, ofHom p σ = v :=
  nonempty_subtype.mp (Nat.card_pos_iff.mp <| V v.card_fiber F PadicAlgCl p symm ▸ v.val.deg_pos).1

/-- A chosen embedding of the number field inducing this place. -/
def embedding  := v.has_embedding.choose

@[simp] lemma norm_embedding x : ‖v.embedding x‖ = v.val.abv x :=
  ofHom_eq_iff .. |>.mp v.has_embedding.choose_spec x
