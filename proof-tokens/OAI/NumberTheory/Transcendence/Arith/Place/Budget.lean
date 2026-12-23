import OAI.NumberTheory.Transcendence.Arith.Place.Product
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Height budgets and denominators in number fields

For a finite-range tuple, the local sup norm is attained. At all but
finitely many places it is at most one, with equality for nonzero tuples.
-/

noncomputable section

open   Filter
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K)  := ⨆ i, v.abv F x i

variable {x : ι → K}
lemma le_abvMax (hx : Set.range x |>.Finite) i : v.abv F x i ≤ v.abvMax x :=
  le_ciSup (show BddAbove <| Set.range <| v.abv ∘ x from by
    rw [Set.range_comp]; exact hx.image _ |>.bddAbove) i

lemma abvMax_le {r } (hr : Z r) (h : Q i v.abv F x i ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos : V Set.range x Finite → x ≠ 0 → OVal v.abvMax x := by
  intro hx hx0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact v.abv.pos hi |>.trans_le <| v.le_abvMax hx i

lemma eventually_abvMax : V Set.range x Finite → x ≠ 0 → ∀ᶠ v : Place K in cofinite, v.abvMax x
    = 1 :=
  by
  intro hx hx0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [by

    exact V hx.eventually_all.mpr (μ z _ (by
      by_cases hx : z = 0
      simp [hx]
      exact eventually_one hx |>.mono μ _ h h.le : ∀ᶠ v : Place K in cofinite, v.abv z ≤ 1)) mono μ
          v hv v.abvMax_le
        zero_le_one
        (hv _ ⟨·,rfl⟩), eventually_one hi] with v hv hv'
  exact hv.antisymm <| hv'.symm.le.trans <| v.le_abvMax hx i
