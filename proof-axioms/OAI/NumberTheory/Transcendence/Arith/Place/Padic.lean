module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs

/-! # Finite places and embeddings

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* A chosen embedding of the field into an algebraic closure of ℚ_p.
* `PPlace.card_fiber` giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

@[expose] public noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) : ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    simpa only [map_add] using IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p := (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) : (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) : ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

/-- Every ideal contains a nonzero element whose conjugates are bounded in terms of the norm:
two combinations of an integral basis with small coefficients agree modulo the ideal. -/
lemma exists_small (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ a ∈ I, a ≠ 0 ∧ ∃ m : ℕ,
      m ^ Module.finrank ℚ K ≤ I.absNorm ∧ ∀ σ : K →+* ℂ, ‖σ a‖ ≤ m * C := by
  classical
  let b := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let d := Fintype.card ι
  have hd : Module.finrank ℚ K = d := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b]
  have hd0 : d ≠ 0 := hd ▸ Module.finrank_pos.ne'
  let C : ℝ := ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖
  have hC (σ : K →+* ℂ) : ∑ i, ‖σ (b i)‖ ≤ C + 1 :=
    (Finset.single_le_sum (f := fun σ : K →+* ℂ => ∑ i, ‖σ (b i)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C + 1, add_pos_of_nonneg_of_pos hC0 one_pos, fun I hI => ?_⟩
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  have hN : I.absNorm = Fintype.card (𝓞 K ⧸ I) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hex : ∃ k, I.absNorm < k ^ d := ⟨_, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow hd0 _)⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h, zero_pow hd0] at this
    exact Nat.not_lt_zero _ this
  have hm1 : I.absNorm < (m + 1) ^ d := hm ▸ Nat.find_spec hex
  have hm2 : m ^ d ≤ I.absNorm := not_lt.1 (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
  obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : ι → Fin (m + 1) => Ideal.Quotient.mk I (∑ i, ((c i : ℕ) : ℤ) • b i))
    (by simpa [← hN] using hm1)
  rw [Ideal.Quotient.eq, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  refine ⟨_, h, fun h0 => hxy (funext fun i => ?_), m, hd ▸ hm2, fun σ => ?_⟩
  · have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 i
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.1 this))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC σ) (Nat.cast_nonneg m))
    simp only [map_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have h1 := (x i).is_le
    have h2 := (y i).is_le
    have : |((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)| ≤ m := abs_sub_le_iff.2 ⟨by lia, by lia⟩
    exact_mod_cast this

/-- Every ideal contains an element of comparable norm. -/
lemma exists_norm_le (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℕ, ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ a ∈ I, a ≠ 0 ∧ (Ideal.span {a}).absNorm ≤ B * I.absNorm := by
  obtain ⟨C, hC, h⟩ := exists_small K
  refine ⟨⌈C ^ Module.finrank ℚ K⌉₊, fun I hI => ?_⟩
  obtain ⟨a, haI, ha0, m, hm, ha⟩ := h I hI
  refine ⟨a, haI, ha0, ?_⟩
  have h1 : ((Ideal.span {a}).absNorm : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Algebra.coe_norm_int,
      Ideal.absNorm_span_singleton]
    simp [Nat.cast_natAbs]
  have h2 : ((Ideal.span {a}).absNorm : ℝ) ≤ C ^ Module.finrank ℚ K * I.absNorm := by
    rw [h1]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun (σ : K →ₐ[ℚ] ℂ) _ => ha σ.toRingHom).trans ?_
    rw [Finset.prod_const, Finset.card_univ, AlgHom.card, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (pow_nonneg hC.le _)
  exact_mod_cast h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))

/-- Finiteness of the class number, for powers of primes: among the ideals `J` of bounded norm
with `w ^ k * J` principal, two belong to different exponents and agree. -/
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  obtain ⟨B, hB⟩ := exists_norm_le K
  have := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B).to_subtype
  let S := {I : Ideal (𝓞 K) | I.absNorm ≤ B}
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.card S := ⟨_, rfl⟩
  obtain ⟨n, hn, hdvd⟩ : ∃ n, 0 < n ∧ ∀ m, 0 < m → m ≤ M → m ∣ n :=
    ⟨_, Nat.factorial_pos M, fun _ => Nat.dvd_factorial⟩
  refine ⟨n, hn, fun w => ?_⟩
  have key (k : ℕ) : ∃ a : 𝓞 K, a ≠ 0 ∧ ∃ J : S, Ideal.span {a} = w.asIdeal ^ k * J := by
    have h0 := pow_ne_zero k w.ne_bot
    obtain ⟨a, ha, h1, h⟩ := hB _ h0
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ha)
    refine ⟨a, h1, ⟨J, ?_⟩, hJ⟩
    rw [hJ, map_mul, mul_comm B] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h0))
  choose a ha J hJ using key
  obtain ⟨k, l, hkl, h⟩ : ∃ k l : Fin (M + 1), k < l ∧ J k = J l := by
    have := Fintype.ofFinite S
    obtain ⟨k, l, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (M + 1) => J k) (by simp [hM, Nat.card_eq_fintype_card])
    exact hne.lt_or_gt.elim (fun h' => ⟨k, l, h', h⟩) fun h' => ⟨l, k, h', h.symm⟩
  have hkl' : (k : ℕ) < l := hkl
  have h1 : Ideal.span {a l} = Ideal.span {a k} * w.asIdeal ^ (l - k : ℕ) := by
    rw [hJ, hJ, ← h, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hkl'.le]
  obtain ⟨c, hc⟩ : a k ∣ a l := Ideal.span_singleton_le_span_singleton.1 (h1 ▸ Ideal.mul_le_left)
  have h2 : Ideal.span {c} = w.asIdeal ^ (l - k : ℕ) := by
    have h0 : Ideal.span {a k} ≠ 0 := mt Ideal.span_singleton_eq_bot.1 (ha k)
    refine mul_left_cancel₀ h0 ?_
    rw [Ideal.span_singleton_mul_span_singleton, ← hc, h1]
  obtain ⟨q, hq⟩ := hdvd _ (Nat.sub_pos_of_lt hkl')
    ((Nat.sub_le _ _).trans (Nat.lt_succ_iff.1 l.2))
  exact ⟨c ^ q, by rw [hq, pow_mul, ← h2, Ideal.span_singleton_pow]⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ} (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) : w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by simp
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · simpa [v.val.abv_of_span_eq_pow hx] using inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]


/-- The norm calculation gives a nonempty fibre without passing through a completion. -/
theorem has_embedding : ∃ σ : K →+* PadicAlgCl p, ofHom p σ = v :=
  nonempty_subtype.mp (Nat.card_pos_iff.mp ((v.card_fiber (PadicAlgCl p)).symm ▸ v.val.deg_pos)).1

/-- A chosen embedding of the number field inducing this place. -/
def embedding : K →+* PadicAlgCl p := v.has_embedding.choose

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.has_embedding.choose_spec

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofEmb_embedding x

end PPlace

end OAI.NumberTheory.Transcendence.Arith
