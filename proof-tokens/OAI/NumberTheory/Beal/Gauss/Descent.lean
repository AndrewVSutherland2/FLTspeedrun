-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
## Descent for product formula

Test at a prescribed finite set of places of the base field, although
coefficients needn't belong to it. Weight-descent code adapted from
`OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Descent.lean`.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators
variable {A K «E» «X» : Type} [Field K] [NumberField K] [Field «E»] [NumberField «E»]
  [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem down [Finite «X»] i «T» :
    ∃ («E» : Type) (_ : Field «E») (_ : NumberField «E»)
      (j : K →+* «E») («k» : «E» →+* A) (U : «X» → «E»), i = k.comp j ∧ «T» = «k» ∘ U := by
  let := i.toAlgebra
  let «E» := IntermediateField.adjoin K <| Set.range «T»
  have : FiniteDimensional K «E» := IntermediateField.finiteDimensional_adjoin
    μ y _ Algebra.IsIntegral.isIntegral («R» := ℚ) y |>.tower_top
  exact ⟨«E», inferInstance, NumberField.of_module_finite K _, algebraMap ..,
    E.val.toRingHom, ν x mk _ IntermediateField.subset_adjoin _ _ <| by simp, rfl,rfl⟩

omit [NumberField K] in
theorem exists_arch (i : K →+* A) [Fintype «X»] («T» : «X» → A) : E «M» Arch i «T» «M» := by
  choose b hb using ν x ((by
    obtain ⟨«F»,_,_,_,«k»,U,_,h⟩ := down G algebraMap ℚ A fun _ : Unit => F «T» x
    apply (Set.finite_range fun σ : «F» →+* ℂ => σ _).subset
    rintro _ ⟨σ,rfl⟩
    use σ.comp «k», congrArg σ X congrFun h () symm : (Set.range fun σ : A →+* ℂ => σ
        <| «T» x).Finite).image (‖·‖)).bddAbove
  use k S x b x, ν σ le_trans (Finset.sum_le_sum μ x _ by
    apply hb x
    simp) <| Real.add_one_le_exp _ |>.trans' <| le_add_of_nonneg_right zero_le_one

variable [Fintype «X»]

theorem descend {H : ColdPrice A} (pf : H.ProductFormula)
    i L {«T» : «X» → A}
    (hn : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x) {«M»} (h : Arch i «T» «M»)
    («V» : Finset <| FinPlace K) {t} : OVal t → ∃ p : Q v H.Sample i t v,
      ∑ v ∈ «V», v.place.weight * (H.real L «T» - (p v).price.real L «T») ≤ t * 𝔼 σ, «M» σ := by
  intro ht
  classical
  obtain ⟨«E»,_,_,j,«k»,U,rfl,rfl⟩ := down i «T»
  have inj : Function.Injective fun z : Σ v : «V», FinPlace.Above j v => z.2.val
  rintro ⟨v,«w»⟩ ⟨v',w'⟩ (e )
  grind
  have hun : U ≠ 0
  rintro rfl; simp_all
  have hui x := isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x).mp <| hi x
  obtain ⟨«P»,hP⟩ := ColdPrice.ProductFormulaAt.query F pf «k» L hun hui inj ht
  rw [Fintype.sum_sigma] at hP
  choose «w» hw using ν v Finite.exists_max ν «w» «P» ⟨v,«w»⟩ |>.price.real L _
  let q (v : «V») : H.Sample F k.comp j .. :=
    ⟨_, _,
      ν x by
    apply «P» _ |>.av_map _ |>.trans
    rw [← FinPlace.abv_comap, «w» v |>.property],
      «P» ⟨v,_⟩ |>.upper⟩
  let p v  :=
    if hv : v ∈ «V» then q ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty F pf _ ht v).some
  use p, le_trans J <| mul_le_mul_of_nonneg_left (by
    classical
    have expect (f : InfinitePlace «E» → ℝ) : 𝔼 σ, f F .«mk» σ = S v V Place.inf v weight * f v
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
      ← Finset.sum_fiberwise' .., Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
    apply mul_div_right_comm
    rw [Price.arch, ← expect _, ← Emb.expect_comp j]
    apply Finset.expect_le_expect
    intro τ _
    rw [Real.log_le_iff_le_exp <| Price.archEu_pos _ hun]
    obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq «k» τ
    apply le_trans _ <| h σ
    rw [Price.archEu,finsum_eq_sum_of_fintype]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, Finset.sum_sq_le_sq_sum_of_nonneg
       <| by simp⟩ : Price.arch U ≤ 𝔼 σ, «M» σ) ht.le
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_attach, ← Finset.sum_neg_distrib]
  refine hP.trans <| add_le_add (Finset.sum_le_sum μ v _ J) le_rfl
  rw [← mul_neg, neg_sub, ← Place.sum_weight_above j v.val.place,
    ← FinPlace.aboveEquiv .. |>.sum_comp, Finset.sum_mul,
    show p v.val = q v from dite_eq_left v.property]
  exact Finset.sum_le_sum μ z _ mul_le_mul_of_nonneg_left
    G sub_le_sub Res hw le_rfl z.val.place.weight_pos.le
