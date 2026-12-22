-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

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
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
namespace Price
def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log <| archEu v T
  | .fin _ => 0

lemma finite_arch (T : X → K) : Function.HasFiniteSupport <| logArch T :=
  by
  apply (Set.finite_range Place.inf).subset
  rintro (_ | _) h
  exact .intro _ rfl
  exact (h rfl).elim

lemma arch_eq (T : X → K) : arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport fun v => v.weight * logArch T v :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]

/-- The archimedean term in product formula is invariant under field extension. -/
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i <| finite_arch T]
  apply finsum_congr
  intro w
  cases w <;> rfl
end Price

namespace ColdPrice
variable [Finite X] {A : Type} [Field A]
lemma weight_above (i : K →+* F) v :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv ..).sum_comp]
  rfl

/-- Product formula test on a subfield, retaining samples above it. -/
theorem ProductFormulaAt.from_subfield {H } {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) L {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ <| T x) (s : Finset <| FinPlace K) {t } (ht : 0 < t) :
    ∃ P : s → Σ w, Sample H j t w,
      (∀ v , ∀ x , (P v).2.av (j <| i x) = v.val.abv x ^ t) ∧
      0 ≤ ∑ v , v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T)) + t * Price.arch T := by
  have hinj : Function.Injective fun k : Σ v : s, FinPlace.Above i v => k.2.val
  rintro ⟨v, w⟩ ⟨v', w'⟩ (e )
  grind
  have hi' : ∀ x, IsIntegral ℤ <| (i ∘ T) x := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i <| Subsingleton.elim ..
  obtain ⟨P, hP⟩ := h.query L (by simpa [funext_iff] using hn) hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v  => Finite.exists_max fun w =>
    (P ⟨v, w⟩).price.real L _
  use fun v => ⟨_, P ⟨v, w v⟩⟩
  constructor
  intro v x
  apply ((P _).av_map _).trans
  rw [← FinPlace.abv_comap, (w v).property]
  refine hP.trans <| add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl
  rw [← weight_above i v, Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (hw ..) le_rfl) z.val.place.weight_pos.le
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField
variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
namespace Tower
variable {I : Type} {F : I → Type} [∀ i, Field (F i)]
/-- Every number field in A embeds eventually. -/
def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i)  :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e

variable {u : Ultrafilter I} {φ : ∀ i, A → F i}
lemma in_number_field x y :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ {x, y}
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ <| by simp⟩, ⟨y, subset_adjoin _ _ <| by simp⟩, rfl, rfl⟩

lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux x y : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y
  obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
  filter_upwards [g j] with i ⟨e, h⟩
  have h' z : φ .. = e z := congrFun h z
  rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
  simp only [h']
  simp
  use (aux 0 0).mono fun _ => And.left, (aux 0 0).mono fun _ h => h.2.1, fun x y => (aux ..).mono
    fun _ h => h.2.2.1, fun x y => (aux ..).mono fun _ h => h.2.2.2

variable {K : Type} [Field K] [NumberField K]
lemma finite_range x : (Set.range fun v : Place K => v.abv x).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  apply (Set.finite_singleton 0).subset
  simp
  apply (((eventually_cofinite.mp <| Place.eventually_one hx).image _).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne ..).imp id fun h => ⟨v, h, rfl⟩

variable [∀ i, NumberField (F i)]
lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace _) x :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  have  := (finite_range a).to_subtype
  obtain ⟨b, hb⟩ := frequently_exists.mp (by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ .. = e a from congrFun h a, ← FinPlace.abv_comap]
    exact .intro ⟨_, Place.fin _, rfl⟩ rfl : ∀ᶠ i in u, ∃ b : Set.range fun v : Place E => v.abv a,
      (w i).abv (φ i <| j a) = b).frequently
  use b, Ultrafilter.frequently_iff_eventually.mp hb

/-- Stagewise thermal sample, place included. -/
abbrev Local (p : ColdPrice K) t := Σ w, p.Sample (.id K) t w
lemma local_nonempty p (hp : p.ProductFormulaAt <| .id K) {t } (ht : 0 < t) :
    Nonempty <| Local p t := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) <| some ⟨2, Nat.prime_two⟩
  cases w with
  | inf => cases h
  | fin w => exact .intro ⟨w, (hp.sample_nonempty ht w).some⟩

variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}
lemma Grows.sample (g : Grows u φ) (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v }
    (hv : ∀ᶠ i in u, ∀ x , (P i).2.av (φ i <| j x) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av
  apply g.model.track_of_stable
  intro x
  obtain ⟨b, hb⟩ := g.stable ..
  use b ^ t, hb.mono fun i hi => ((P i).2.av_map _).trans <| congrArg (· ^ t) hi
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  use ⟨av, Q, ?_, ?_⟩
  intro x
  obtain ⟨i, hi, h⟩ := (hv.and <| tr _).exists
  exact h.symm.trans <| hi x
  intro X _ L T h
  apply le_of_tendsto_of_tendsto (hQ ..) <| hH ..
  filter_upwards [tr.all T] with i hi
  exact (P i).2.upper L fun x => (hi x).le.trans <| h x

/-- Abstract tower limit, assuming the fields grow sufficiently. -/
lemma Grows.pf (g : Grows u φ) (h : ∀ i, ∃ q : ColdPrice <| F i, q.ProductFormulaAt <| .id _) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  use H
  intro K _ _ j X _ L T hn hi s t ht
  -- Test at each sufficiently large stage.
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp (by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht : ∀ᶠ i in u, ∃ P : s →
      Local ..,
      (∀ v , ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ ∑ v , v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T)) + t * arch T)
  have  := fun i => local_nonempty _ (hp i) ht
  choose! P hP using h
  -- For each v take a limit of samples.
  choose Q hQ using fun v  =>
    g.sample hH (fun i => P i v)  
      <| mem_of_superset hB fun i hi => (hP i hi).1 v
  -- Pass the estimate itself through the limit.
  use Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model ..).sub <| hH.real g.model ..).const_mul _).add_const _)
    <| mem_of_superset hB fun i hi => (hP i hi).2

open scoped Classical
abbrev stage (s : Finset A) := adjoin ℚ (s : Set A)
instance (s : Finset A) : NumberField <| stage s :=
  letI : FiniteDimensional ℚ <| stage s :=
    finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  .mk

def project (s : Finset A) (x : A) : stage s :=
  if h : x ∈ stage s then .mk x h else 0

omit [Algebra.IsAlgebraic ℚ A] in
lemma grows_project : Grows (Ultrafilter.of atTop) project (A := A) := by
  intro K _ _ j
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  filter_upwards [(eventually_finset_mem_atTop _).filter_mono <| Ultrafilter.of_le _] with s hs
  have h : ℚ⟮a⟯ ≤ (stage s).comap j.toRatAlgHom := adjoin_simple_le_iff.mpr <| subset_adjoin _ _ hs
  rw [ha] at h
  have he x : j x ∈ stage s := h IntermediateField.mem_top
  use j.codRestrict _ he, funext fun x => dite_eq_left _
end Tower

/-- Existence of an arithmetic price satisfying the product formula. -/
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A,
    H.ProductFormula :=
  Tower.grows_project.pf fun _ => h _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
