import OAI.M88
-- Revised for ShortFLT9, adapted from OpenAI.

namespace OAI.NumberTheory.Beal.Cone.Leg
variable {L «X» ι}
variable (s) («M» : ι → Leg L «X»)
theorem space_sum :
    (J S i  s «M» i).space = ∏ i ∈ s, V «M» i space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem place_sum a :
    (J S i  s «M» i).atSite a = J S i  s V «M» i atSite a :=
  map_sum (mk⟨ν m m.atSite a, atSite_zero _⟩
    k k atSite_add .. : Leg .. →+ Body ..) ..

theorem prod_mem_sum  {«M» : ι → Leg ..} {f : ι → «X» → L.K}
    (hf : J Local i s f i ∈ V «M» i space) : ∏ i ∈ s, f i ∈ (J S i  s «M» i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one _
  | insert  => simp_all [ Submodule.mul_mem_mul]

open scoped Pointwise in
theorem gen_sum {I } [Fintype I] {«M» : I → Leg ..} {D : I → Type} {f : J Q i D  «X» → L.K}
    (h : Q i «M» i K Gen f i) : S i «M» i |>.Gen fun «k» : Q i D i => ∏ i, f i F «k» i := by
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
  choose «k» hk using (Set.mem_range.mp p hg Finset.mem_univ ·)
  use «k», Finset.prod_congr rfl μ i _ hk i
