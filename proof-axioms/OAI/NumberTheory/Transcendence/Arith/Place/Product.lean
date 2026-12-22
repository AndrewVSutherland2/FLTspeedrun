module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Computing each rational-place contribution as a finite average.
-/

@[expose] public noncomputable section


open NumberField
open scoped Classical BigOperators NNReal

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by grind
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

private lemma finprod_int {x : 𝓞 K} (hx : x ≠ 0) :
    ∏ᶠ v : FinPlace K, v.mathlib (x : K) = |(Algebra.norm ℤ x : ℝ)|⁻¹ := by
  have hs : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  let φ : Ideal (𝓞 K) →* ℝ := (Nat.castRingHom ℝ).toMonoidHom.comp Ideal.absNorm.toMonoidHom
  have e (v : FinPlace K) : v.mathlib (x : K) = (φ (v.maxPowDividing (Ideal.span {x})))⁻¹ := by
    have h0 : (v.asIdeal.absNorm : ℝ≥0) ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
    rw [FinPlace.mathlib, HeightOneSpectrum.adicAbv_def, RingOfIntegers.coe_eq_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hx,
      IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow]
    refine (FinPlace.toNNReal_exp h0 _).trans ?_
    rw [zpow_neg, zpow_natCast]
    rfl
  simp_rw [e]
  rw [finprod_inv_distrib, ← φ.map_finprod (Ideal.hasFiniteMulSupport hs),
    Ideal.finprod_heightOneSpectrum_factorization hs]
  change ((Ideal.absNorm (Ideal.span {x}) : ℕ) : ℝ)⁻¹ = _
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) : ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    have hb := nonZeroDivisors.ne_zero hb
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    simp_rw [map_div₀]
    rw [finprod_div_distrib (FinPlace.finite_int ha) (FinPlace.finite_int hb)]
    refine (congrArg₂ _ (finprod_int ha) (finprod_int hb)).trans ?_
    have hd : Algebra.norm ℚ (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
        Algebra.norm ℚ (algebraMap (𝓞 K) K a) / Algebra.norm ℚ (algebraMap (𝓞 K) K b) := by
      have hb' : algebraMap (𝓞 K) K b ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
      exact eq_div_of_mul_eq (Algebra.norm_ne_zero_iff.mpr hb')
        (by rw [← map_mul, div_mul_cancel₀ _ hb'])
    rw [hd, Rat.cast_div, abs_div, inv_div_inv, inv_div, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, ← Algebra.coe_norm_int, ← Algebra.coe_norm_int,
      Rat.cast_intCast, Rat.cast_intCast]
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  refine (congrArg (· * _) (InfinitePlace.prod_eq_abs_norm x)).trans ?_
  rw [Rat.cast_abs]
  exact mul_inv_cancel₀ (abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))).ne'

lemma product_formula (x : K) : ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          grind [weight, Real.log_pow, finsum_congr]
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

end

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : (b : Option Nat.Primes) → (K →+* closureAt b) → Place K
  | none, σ => .inf (.mk σ)
  | some _, σ => (PPlace.ofEmb σ).place

@[simp] lemma base_place {b : Option Nat.Primes} (σ : K →+* closureAt b) :
    (place b σ).base = b := by
  cases b
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

lemma place_comap (f : K →+* L) {b : Option Nat.Primes} (σ : L →+* closureAt b) :
    place b (σ.comp f) = (place b σ).comap f := by
  cases b with
  | none => rfl
  | some p =>
    refine congrArg Place.fin (FinPlace.abv_injective (AbsoluteValue.ext fun x => ?_))
    change (PPlace.ofHom p.val (σ.comp f)).val.abv x = ((PPlace.ofEmb σ).val.comap f).abv x
    simp_all

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place v.base σ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place b σ)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place b σ), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul, Place.weight]
    · grobner
    · grind
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans (base_place _))).elim

end Emb

namespace Place

lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v

lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  -- Group by rational place. Each sum is a finite average, unchanged
  -- because every embedding of K has the same number of extensions to L.
  rw [← finsum_fiber (f := fun w => w.weight * f (w.comap i)) base
      ((hasFiniteSupport_comap i hf).mul_right weight),
    ← finsum_fiber (f := fun v => v.weight * f v) base (hf.mul_right weight)]
  refine finsum_congr fun b => ?_
  rw [← Emb.expect_place b (fun w => f (w.comap i)), ← Emb.expect_place b f, ← Emb.expect_comp i]
  exact Finset.expect_congr rfl (fun σ _ => congrArg f (Emb.place_comap i σ).symm)

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b

lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b

lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by simp_all [finsum_mul]
       _ = _ := by rw [sum_weight_base, one_mul]

end Place

end OAI.NumberTheory.Transcendence.Arith
