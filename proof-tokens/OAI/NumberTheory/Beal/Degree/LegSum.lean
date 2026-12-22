-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.AtSite
section
namespace OAI.NumberTheory.Beal.Cone.Leg
variable {L : PriceModel} {X : Type} {ι : Type*}
theorem space_sum s (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem place_sum s (M : ι → Leg L X) a :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m  => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg .. →+ Body ..) ..

theorem prod_mem_sum s {M : ι → Leg ..} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) : ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one _
  | insert  => simp_all [space_add, Submodule.mul_mem_mul]

open scoped Pointwise in
theorem gen_sum {I } [Fintype I] {M : I → Leg ..} {D : I → Type} {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen <| f i) : (∑ i, M i).Gen fun k : ∀ i, D i => ∏ i, f i (k i) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 
  ext 
  rw [Set.mem_finsetProd]
  constructor
  grind
  rintro ⟨g,hg,rfl⟩
  choose k hk using fun i => Set.mem_range.mp <| hg <| Finset.mem_univ i
  use k, Finset.prod_congr rfl fun i _ => hk i
end OAI.NumberTheory.Beal.Cone.Leg
