-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-! # Basic facts on places in extensions -/

noncomputable section

open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L]

namespace Place
/-- Fibre over a place. -/
abbrev Above (i : K →+* L) v := {w // comap i w = v}
instance (i : K →+* L) v : Fintype <| Above i v := (finite_comap ..).fintype
instance (i : K →+* L) v : Nonempty <| Above i v := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  use w

lemma sum_weight_above (i : K →+* L) v : ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp_all [finsum_eq_if, sum_weight_comap]
end Place

namespace FinPlace
open Place
variable (v : FinPlace K)
variable {v} {w : FinPlace L} {i : K →+* L}
omit [NumberField K] [NumberField L] in
lemma over' (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
abbrev Above (i : K →+* L) v := {w // comap i w = v}

variable (i : K →+* L) (v : FinPlace K)
def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨_, over' w.property⟩)
    ⟨fun _ _ h => Subtype.ext <| Place.fin.inj <| congrArg Subtype.val h, by
      rintro ⟨_ | z, h⟩
      cases h
      exact .intro ⟨z, Place.fin.inj h⟩ rfl⟩

instance : Fintype <| Above i v := Fintype.ofEquiv _ (aboveEquiv ..).symm
instance : Nonempty <| Above i v := ⟨(aboveEquiv ..).symm <| Classical.arbitrary _⟩
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
