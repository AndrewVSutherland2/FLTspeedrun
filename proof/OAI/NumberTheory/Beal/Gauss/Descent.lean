module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Use the same choice of samples above
each place as in the construction of the global price.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators

variable {A K E X : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

/-- Prove a property of an embedding and a finite tuple after descending
both through the same finite extension. -/
private theorem down [Finite X] (i : K →+* A) (T : X → A)
    (P : (K →+* A) → (X → A) → Prop)
    (h : ∀ (E : Type) [Field E] [NumberField E] (j : K →+* E) (k : E →+* A)
      (U : X → E), P (k.comp j) (k ∘ U)) : P i T := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  let : NumberField E := NumberField.of_module_finite K _
  exact h E (algebraMap _ _) E.val.toRingHom
    (fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩)

public theorem finite_conjugates (a : A) : (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  refine down (algebraMap ℚ A) (fun _ : Unit => a)
    (fun _ T => (Set.range (fun σ : A →+* ℂ => σ (T ()))).Finite) ?_
  intro F _ _ _ k U
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, rfl⟩

omit [NumberField K] in
public theorem exists_arch (i : K →+* A) [Fintype X] (T : X → A) : ∃ M, Arch i T M := by
  choose b hb using fun x => ((finite_conjugates (T x)).image (‖·‖)).bddAbove
  exact ⟨fun _ => ∑ x, b x, fun σ => le_trans (Finset.sum_le_sum fun x _ =>
    hb x ⟨_,⟨σ,rfl⟩,rfl⟩) (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))⟩

variable [Fintype X]

private theorem arch_le (j : K →+* E) (k : E →+* A) {U : X → E} (hn : U ≠ 0)
    {M} (h : Arch (k.comp j) (k ∘ U) M) : Price.arch U ≤ 𝔼 σ, M σ := by
  classical
  have expect (f : InfinitePlace E → ℝ) : (𝔼 σ, f (.mk σ)) = ∑ v, (Place.inf v).weight * f v := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
      ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    exact mul_div_right_comm _ _ _
  rw [Price.arch, ← expect (fun v => Real.log (Price.archEu v U)), ← Emb.expect_comp j]
  refine Finset.expect_le_expect fun τ _ => ?_
  rw [Real.log_le_iff_le_exp (Price.archEu_pos _ hn)]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq k τ
  refine le_trans ?_ (h σ)
  rw [Price.archEu,finsum_eq_sum_of_fintype]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, Finset.sum_sq_le_sq_sum_of_nonneg
    (f := fun x => ‖σ (k (U x))‖) (fun _ _ => norm_nonneg _)⟩
public theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    (i : K →+* A) (L : Layout Plane X) {T : X → A}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
    (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ := by
  classical
  revert hn hi h
  refine down i T (fun i T => T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) → Arch i T M →
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤ t * 𝔼 σ, M σ) ?_
  intro E _ _ j k U hn hi h
  have hun : U ≠ 0 := by rintro rfl; exact hn (funext fun _ => map_zero k)
  have hui (x) := (isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp (hi x)
  obtain ⟨P,he,hP⟩ := ColdPrice.ProductFormulaAt.query_above (pf k) j L hun hui V ht
  let q (v : V) : H.Sample (k.comp j) t v :=
    ⟨(P v).2.av, (P v).2.price, he v, (P v).2.upper⟩
  let p v : H.Sample (k.comp j) t v :=
    if hv : v ∈ V then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf _) ht v).some
  refine ⟨p, le_trans ?_ (mul_le_mul_of_nonneg_left (arch_le _ _ hun h) ht.le)⟩
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
  rw [← mul_neg, neg_sub, show p v.val = q v from dite_eq_left v.property]

end OAI.NumberTheory.Beal.Gauss
