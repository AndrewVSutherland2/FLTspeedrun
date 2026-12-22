-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Computing each rational-place contribution as a finite average.
-/

noncomputable section

open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective <| inf (K := K) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective <| fin (K := K) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M } [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w , f (inf w)) * ∏ᶠ w , f (fin w) := by
  rw [← finprod_mem_univ f, ← (by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    exact Or.inl ⟨_,rfl⟩
    exact Or.inr ⟨_,rfl⟩ : Set.range _ ∪ Set.range fin = Set.univ), finprod_mem_union' (by grind)
      (hf.inter_of_right _)
    <| hf.inter_of_right _, finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x } (hx : x ≠ 0) : ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  rw [finprod_split <| by
    apply (hasFiniteMulSupport hx).subset
    exact fun v hv (e : v.abv x = 1) => by
      apply hv
      change v.abv x ^ _ = _; rw [e, one_pow]]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  exact finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x) ▸
    prod_abs_eq_one hx

lemma product_formula x : ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  simp [hx]
  have h := congrArg Real.log <| finprod_abv_pow_deg hx
  rw [Real.log_one, Real.log_finprod fun v => pow_pos (v.abv.pos hx) _] at h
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
  apply finsum_congr
  intro b
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  apply (Set.Finite.mem_toFinset hf).mpr
  intro h0
  apply h
  simp [h0]
end

namespace Emb
attribute [local instance] primes_fact
/-- Place induced by an embedding. -/
def place : (b : Option Nat.Primes) → (K →+* closureAt b) → Place K
  | none, σ => .inf <| .mk σ
  | some _, σ => (PPlace.ofEmb σ).place

@[simp] lemma base_place {b } (σ : K →+* closureAt b) :
    (place b σ).base = b := by
  cases b
  rfl
  exact congrArg some <| Subtype.ext (PPlace.ofEmb σ).property

lemma place_comap (f : K →+* L) {b } σ :
    place b (σ.comp f) = (place b σ).comap f := by
  cases b with
  | none => rfl
  | some p =>
    refine congrArg Place.fin <| FinPlace.abv_injective <| AbsoluteValue.ext fun x => ?_
    simp_all

lemma card_place_fiber v :
    Nat.card {σ : K →+* closureAt v.base // place v.base σ = v} = v.deg := by
  cases v with
  | inf w =>
    exact (Nat.card_congr <| Equiv.subtypeEquivRight fun σ => Place.inf.injEq .. |>.to_iff).trans
      (by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using w.card_filter_mk_eq :
        Nat.card {σ  // InfinitePlace.mk σ = w} = w.mult)
  | fin w =>
    let u : PPlace .. := .mk w rfl
    apply Eq.trans _ <| u.card_fiber <| PadicAlgCl w.resPrime.val
    refine Nat.card_congr <| Equiv.subtypeEquivRight fun σ => ?_
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq ..).to_iff

lemma expect_place b (f : Place K → ℝ) :
    𝔼 σ , f (place b σ) =
      ∑ᶠ v , if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter fun σ => place b σ, finsum_mul]
  apply finsum_congr
  intro v
  split
  subst b
  have h := card_place_fiber v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, Place.weight]
  ring
  grind
  rename_i h
  rw [Finset.sum_eq_zero, zero_mul]
  intro σ hσ
  exact (h <| (congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans <| base_place _).elim
end Emb

namespace Place
lemma hasFiniteSupport_comap i {M } [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport fun w : Place L => f <| w.comap i :=
  hf.preimage' fun v _ => finite_comap ..

lemma weighted_comap i {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    ∑ᶠ w : Place L, w.weight * f (w.comap i) = ∑ᶠ v, v.weight * f v := by
  -- Group by rational place. Each sum is a finite average, unchanged
  -- because every embedding of K has the same number of extensions to L.
  rw [← finsum_fiber (f := fun w => w.weight * f _) base
      <| (hasFiniteSupport_comap i hf).mul_right weight,
    ← finsum_fiber (f := fun v => v.weight * f v) base <| hf.mul_right weight]
  apply finsum_congr
  intro b
  rw [← Emb.expect_place .., ← Emb.expect_place .., ← Emb.expect_comp i]
  exact Finset.expect_congr rfl fun σ _ => congrArg f (Emb.place_comap ..).symm

lemma sum_weight_comap [DecidableEq <| Place K] i (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hh := weighted_comap i ((Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu <| ite_eq_right <| h : HasFiniteSupport fun u => if u = v then (1 : ℝ)
        else 0)
  rw [finsum_eq_single _ v <| by simp_all] at hh
  simpa  using hh

lemma comap_surjective (i : K →+* L) : Surjective <| comap i := by
  intro v
  by_contra! hv
  apply v.weight_pos.ne'
  simpa [hv] using (sum_weight_comap i v).symm

lemma sum_weight_base K [Field K] [NumberField K] b :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa  using (Emb.expect_place b fun _ : Place K => 1).symm

lemma base_surjective : Surjective <| base (K := K) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b

lemma hasFiniteSupport_base {M } [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport fun v : Place K => f v.base :=
  hf.preimage' fun b _ => finite_base ..

lemma weighted_base K [Field K] [NumberField K]
    {f } (hf : HasFiniteSupport f) :
    ∑ᶠ v : Place K, v.weight * f v.base = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v  => v.weight * f v.base) base
    <| (hasFiniteSupport_base  hf).mul_right weight]
  apply finsum_congr
  intro b
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by simp_all [finsum_mul]
       _ = _ := by rw [sum_weight_base, one_mul]
end Place
end OAI.NumberTheory.Transcendence.Arith
