-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-! # Basic facts on places in extensions -/

noncomputable section

open    
  Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {«K» L : Type*} [Field «K»] [NumberField «K»]
  [Field L] [NumberField L]

namespace Place
variable (i : «K» →+* L)
/-- Fibre over a place. -/
abbrev Above v := {«w» // comap i «w» = v}
instance (i : «K» →+* L) v : Fintype <| Above i v := finite_comap .. |>.fintype
open NumberField BigOperators Function in
instance (i : «K» →+* L) v : Nonempty <| Above i v := by
  obtain ⟨«w», hw⟩ := ((by
    intro v
    by_contra! hv
    apply v.weight_pos.ne'
    simpa [hv] using sum_weight_comap i v |>.symm : Surjective <| comap i) v)
  use «w»

lemma sum_weight_above v : ∑ «w» : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp_all [finsum_eq_if, sum_weight_comap]
end Place

namespace FinPlace
open Place
variable (v : FinPlace «K»)
variable {v} {«w» : FinPlace L} {i : «K» →+* L}
omit [NumberField «K»] [NumberField L] in
lemma over' (h : w.comap i = v) : V fin «w» comap i = fin v := congrArg fin h
abbrev Above (i : «K» →+* L) v := {«w» // comap i «w» = v}

variable (i ) (v : FinPlace «K»)
def aboveEquiv : Above i v ≃ Place.Above i F fin v :=
  Equiv.ofBijective (⟨_, over' ·.property⟩)
    ⟨names _ _ h Subtype.ext p Place.fin.inj congrArg Subtype.val h, by
      rintro ⟨_ | z, h⟩
      cases h
      exact .intro ⟨z, Place.fin.inj h⟩ rfl⟩

instance : Fintype <| Above i v := Fintype.ofEquiv _ (aboveEquiv ..).symm
instance : Nonempty <| Above i v := ⟨aboveEquiv .. K symm Classical.arbitrary _⟩
