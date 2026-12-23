-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.AtSite

namespace OAI.NumberTheory.Beal.Cone.Leg
variable {L «X» ι}
variable (s) («M» : ι → Leg L «X»)
theorem space_sum :
    (fee i  s «M» i).space = ∏ i ∈ s, V «M» i space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem place_sum a :
    (fee i  s «M» i).atSite a = fee i  s V «M» i atSite a :=
  map_sum (⟨⟨ν m m.atSite a, atSite_zero _⟩,
    μ _ _ atSite_add ..⟩ : Leg .. →+ Body ..) ..

theorem prod_mem_sum s {«M» : ι → Leg ..} {f : ι → «X» → L.K}
    (hf : Local i s f i ∈ V «M» i space) : ∏ i ∈ s, f i ∈ (fee i  s «M» i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one _
  | insert  => simp_all [ Submodule.mul_mem_mul]

open scoped Pointwise in
theorem gen_sum {I } [Fintype I] {«M» : I → Leg ..} {D : I → Type} {f : Q i D i → «X» → L.K}
    (h : Q i «M» i |>.Gen <| f i) : S i «M» i |>.Gen fun «k» : Q i D i => ∏ i, f i F «k» i := by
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
  choose «k» hk using (Set.mem_range.mp <| hg <| Finset.mem_univ ·)
  use «k», Finset.prod_congr rfl μ i _ hk i
