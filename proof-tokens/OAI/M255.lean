import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger number fields. Index stages by finite sets of
elements of the algebraic extension and adjoin them to ℚ. Each number
field already embeds as soon as its primitive element is included.

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith
section

 
variable {«K» «F» «X»} [Field «K»] [NumberField «K»] [Field «F»] [NumberField «F»]
namespace Price
def logArch («T» : «X» → «K») : Place «K» → ℝ
  | .inf v => Real.log <| archEu v «T»
  | .fin _ => 0
variable («T» : «X» → «K»)

lemma finite_arch : Function.HasFiniteSupport <| logArch «T» :=
  by
  apply Set.finite_range Place.inf |>.subset
  rintro (_ | _) h
  exact .intro _ rfl
  exact h rfl |>.elim

lemma arch_eq : arch «T» = ∑ᶠ v, v.weight * logArch «T» v := by
  have : Function.HasFiniteSupport ν v v.weight * logArch «T» v :=
    finite_arch «T» |>.mul_right Place.weight
  rw [Place.finsum_split this]
  simp [logArch, arch]

/-- The archimedean term in product formula is invariant under field extension. -/
lemma arch_map (i : «K» →+* «F») («T» : «X» → «K») : arch (i ∘ «T») = arch «T» := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i <| finite_arch «T»]
  apply finsum_congr
  intro «w»
  cases «w» <;> rfl
end Price
namespace ColdPrice
variable [Finite «X»] {A} [Field A]

/-- Product formula test on a subfield, retaining samples above it. -/
theorem ProductFormulaAt.from_subfield {H } {j : «F» →+* A}
    (h : H.ProductFormulaAt j) (i : «K» →+* «F») L {«T» : «X» → «K»}
    (hn: «T» ≠ 0) (hi: Q x IsIntegral ℤ <| «T» x) (s : Finset <|
        FinPlace «K») {t } : OVal t → ∃ «P» :
        s → Σ «w», Sample H j t «w»,
      (Q v Q x («P» v).2.av w j i x = v.val.abv x ^ t) ∧
      Z S v v.val.place.weight *
        ((«P» v).2.price.real L (j ∘ i ∘ «T») - H.real L (j ∘ i ∘ «T»)) + t * Price.arch «T» := by
  have auxLemma  v :
    ∑ «w» : FinPlace.Above i v, w.val.place.weight = v.place.weight
  rw [← Place.sum_weight_above i v.place, ← FinPlace.aboveEquiv .. |>.sum_comp]
  rfl
  intro ht
  have hinj : Function.Injective fun «k» : Σ v : s, FinPlace.Above i v => «k».2.val
  rintro _ _e 
  grind
  have: Q x IsIntegral ℤ <| (i ∘ «T») x:= ν x hi x |>.map_of_comp_eq F .id ℤ i
      <| Subsingleton.elim ..
  obtain ⟨«P», hP⟩ := h.query L (by simpa [funext_iff] using hn) this hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose «w» hw using ν v Finite.exists_max ν «w» «P» ⟨v, «w»⟩ |>.price.real L _
  use ν v mk _ «P» mk v «w» v
  constructor
  intro v x
  apply «P» _ |>.av_map _ |>.trans
  rw [← FinPlace.abv_comap, «w» v |>.property]
  refine hP.trans <| add_le_add (Finset.sum_le_sum μ v _ J) le_rfl
  rw [← auxLemma, Finset.sum_mul]
  exact Finset.sum_le_sum μ z _ mul_le_mul_of_nonneg_left
    G sub_le_sub Res hw le_rfl z.val.place.weight_pos.le
end ColdPrice
end
/-! ## Global model -/
namespace Price
open Filter IntermediateField
variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
namespace Tower
variable {I : Type} {«F» : I → Type} [Each Field «F»]

/-- Every number field in A embeds eventually. -/
def Grows («u» : Ultrafilter I) (φ : Q i A → «F» i)  :=
  ∀ {«K» : Type} [Field «K»] [NumberField «K»] (j : «K» →+* A),
    tail i «u» ∃ e : «K» →+* «F» i, φ i ∘ j = e
variable {«u»} {φ : Q i A → «F» i}

lemma in_number_field x y :
    ∃ («K» : Type) (_ : Field «K») (_ : NumberField «K») (j : «K» →+* A) (a b : «K»),
      x = j a ∧ y = j b := by
  let «K» := adjoin ℚ {x, y}
  have : FiniteDimensional ℚ «K» :=
    finiteDimensional_adjoin μ z _ Algebra.IsIntegral.isIntegral z
  exact ⟨«K», inferInstance, .«mk», K.val.toRingHom,
    mk x subset_adjoin _ _ <| by simp, mk y subset_adjoin _ _ <| by simp, rfl, rfl⟩

lemma Grows.model : Grows «u» φ → Model «u» φ := by
  intro g
  have aux x y : tail i «u» φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i B x y = φ i x + φ i y ∧ φ i M x y = φ i x * φ i y
  obtain ⟨«K», _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
  filter_upwards [g j] with i mk e h
  have h' z : φ .. = e z := congrFun h z
  rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
  simp only [h']
  simp
  use aux 0 0 |>.mono k And.left, aux 0 0 |>.mono μ _ h h.2.1, μ x y aux .. |>.mono
    μ _ h h.2.2.1, μ x y aux .. |>.mono μ _ h h.2.2.2

variable {«K»} [Field «K»] [NumberField «K»]
  [Q i NumberField F «F» i]

/-- Stagewise thermal sample, place included. -/
abbrev «Local» («p» : ColdPrice «K») t := Σ «w», p.Sample F .id «K» t «w»

lemma local_nonempty «p» (hp : p.ProductFormulaAt <| .id «K») {t } (ht : OVal t) :
    Nonempty <| «Local» «p» t := by
  obtain ⟨«w», h⟩ := Place.base_surjective («K» := «K») <| some mk 2 Nat.prime_two
  cases «w» with
  | inf => cases h
  | fin «w» => exact .intro mk «w» hp.sample_nonempty ht «w» |>.some
variable {«p» : Q i ColdPrice F «F» i} {H : ColdPrice A} {j : «K» →+* A} {t}
section
variable (g : Grows «u» φ)
include g

lemma Grows.sample (hH : Converges «u» φ («p» · |>.toFlexPrice) H.toFlexPrice)
    («P» : Q i «Local» F «p» i t) {v }
    (hv : tail i «u» Q x («P» i).2.av G φ i F j x = v.abv x ^ t) :
    ∃ «Q» : H.Sample j t v,
      Converges «u» φ (ν i («P» i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  have auxLemma (g : Grows «u» φ) («w» : Q i FinPlace _) x :
    E b tail i «u» V «w» i abv G φ i x = b
  obtain ⟨«E», _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  have : (Set.range fun v : Place «E» => v.abv a).Finite
  rcases eq_or_ne a 0 with rfl | hx
  apply Set.finite_singleton 0 |>.subset
  simp
  apply V eventually_cofinite.mp F Place.eventually_one hx image _ |>.insert 1 |>.subset
  rintro _ ⟨v, rfl⟩
  exact eq_or_ne .. |>.imp id (⟨v, ·, rfl⟩)
  have  := this.to_subtype
  obtain ⟨b, hb⟩ := frequently_exists.mp (by
    filter_upwards [g j] with i mk e h
    rw [show φ .. = e a from congrFun h a, ← FinPlace.abv_comap]
    exact .intro ⟨_,Place.fin _, rfl⟩ rfl : tail i «u» ∃ b : Set.range fun v : Place «E» => v.abv a,
      V «w» i abv G φ i F j a = b).frequently
  use b, Ultrafilter.frequently_iff_eventually.mp hb
  obtain ⟨av, tr⟩ : E av Tracks «u» φ ..
  apply g.model.track_of_stable
  intro x
  obtain ⟨b, hb⟩ := auxLemma g ..
  use b ^ t, hb.mono μ i hi («P» i).2.av_map _ K trans congrArg (· ^ t) hi
  obtain ⟨«Q», hQ⟩ := g.model.price_limit tr ν i («P» i).2.price
  use ⟨av, «Q», J, J⟩
  intro x
  obtain ⟨i, hi, h⟩ := (hv.and <| tr _).exists
  exact h.symm.trans <| hi x
  intro «X» _ L «T» h
  apply le_of_tendsto_of_tendsto Res hQ <| hH ..
  filter_upwards [tr.all «T»] with i hi
  exact («P» i).2.upper L ν x hi x K le.trans h x

/-- Abstract tower limit, assuming the fields grow sufficiently. -/
lemma Grows.pf (h : Q i ∃ q : ColdPrice <| «F» i, q.ProductFormulaAt <| .id _) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose «p» hp using h
  obtain ⟨H, hH⟩ := (by
    obtain ⟨«Q», hQ⟩ := g.model.price_limit (by
      intro x
      filter_upwards [g.model.eq_zero x] with i h
      classical
      exact if_congr h rfl rfl : Tracks _ φ  _ <| trivAV A) («p» · |>.toPrice)
    use mk «Q» J
    intro «X» _ L «T» a ha
    exact tendsto_nhds_unique_of_eventuallyEq Res hQ
      (continuous_scaleBot ha |>.tendsto _ |>.comp <| hQ ..)
      <| .of_forall ν i «p» i |>.hom _ _ ha : ∃ «Q» : ColdPrice A,
          Converges _ φ («p» · |>.toFlexPrice)
          Q.toFlexPrice)
  use H
  intro «K» _ _ j «X» _ L «T» hn hi s t ht
  -- Test at each sufficiently large stage.
  obtain ⟨«B», hB, h⟩ := eventually_iff_exists_mem.mp (by
    filter_upwards [g j] with i mk e he
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield F hp i e L hn hi s ht : tail i «u» ∃ «P» : s →
      «Local» ..,
      (Q v Q x («P» v).2.av F (φ i ∘ j) x = v.val.abv x ^ t) ∧
      Z S v v.val.place.weight *
        ((«P» v).2.price.real L (φ i ∘ j ∘ «T») - V «p» i real L (φ i ∘ j ∘ «T»)) + t * arch «T»)
  have  := ν i local_nonempty _ F hp i ht
  choose! «P» hP using h
  -- For each v take a limit of samples.
  choose «Q» hQ using ν v g.sample hH _
      <| mem_of_superset hB μ i hi hP i hi |>.1 v
  -- Pass the estimate itself through the limit.
  use «Q»,ge_of_tendsto F (tendsto_finsetSum _ μ v _ (Converges.real F hQ v g.model .. K sub
      hH.real g.model ..).const_mul _).add_const _
    <| mem_of_superset hB μ i hi hP i hi |>.2
end
open  Classical
variable (s : Finset A)
abbrev stage := adjoin ℚ T s F Set A

instance  : NumberField <| stage s :=
  letI : FiniteDimensional ℚ <| stage s :=
    finiteDimensional_adjoin μ z _ Algebra.IsIntegral.isIntegral z
  .«mk»

def project (x : A) : stage s :=
  if h : x ∈ stage s then .«mk» x h else 0

omit [Algebra.IsAlgebraic ℚ A] in
lemma grows_project : Grows F Ultrafilter.of atTop project (A := A) := by
  intro «K» _ _ j
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ «K»
  filter_upwards [eventually_finset_mem_atTop _ K filter_mono Ultrafilter.of_le _] with s hs
  have : ℚ⟮a⟯ ≤ V stage s comap j.toRatAlgHom := adjoin_simple_le_iff.mpr <| P subset_adjoin hs
  rw [ha] at this
  have he x : j x ∈ stage s := this IntermediateField.mem_top
  use j.codRestrict _ he, funext ν x dite_eq_left _
end Tower

/-- Existence of an arithmetic price satisfying the product formula. -/
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A,
    H.ProductFormula :=
  Tower.grows_project.pf k h _
end Price
open Tensor.Diagonal Schanuel

/-- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
theorem ColdPrice.exists_pf (hc : NoCrossing) A
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] : ∃ H : ColdPrice A, H.ProductFormula :=
  V Envelope.localProductFormula_of_height w Price.Height.exists_of_heightObstruction
      TensorHeight.HeightObstruction.of_estimates
      (Cube.of_estimates names «K» _ _ @TensorPrice.plane hc «K» _ _) global
