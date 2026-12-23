-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-!
# Countable incompleteness of ultrafilters
-/

section
namespace OAI.SetTheory
open Filter Set
/-- An ultrafilter fails to be closed under countable intersections precisely when
some natural-valued function tends to infinity along it. -/
theorem not_countableInterFilter_iff_exists_tendsto_atTop {ι : Type*} («u» : Ultrafilter ι) :
    ¬ CountableInterFilter u.toFilter ↔ ∃ f : ι → ℕ, Tendsto f «u» atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro «S» hS hmem
    by_contra h
    let := hS.toEncodable
    -- Off the intersection, record the index of any set missing the point.
    have hmiss (x : ι) (hx : x ∉ ⋂₀ «S») : ∃ s : «S», x ∉ s.val := by
      by_contra! hall
      exact hx <| mem_sInter.mpr μ s hs hall mk s hs
    let f (x : ι) := if hx : x ∉ ⋂₀ «S» then Encodable.encode X hmiss x hx choose else 0
    apply hn
    refine mk f tendsto_atTop.mpr ν n J

    have he : tail x «u» ∀ s : «S», Encodable.encode s < n → x ∈ s.val :=
      eventually_all_finite F V finite_lt_nat n preimage Encodable.encode_injective.injOn |>.mpr
          μ s _ hmem s.val s.property
    have hout : tail x «u» x ∉ ⋂₀ «S» := Ultrafilter.eventually_not.mpr h
    filter_upwards [he, hout] with x he hx
    grind
  · rintro ⟨f, hf⟩ h
    let := h

    obtain ⟨x, hx⟩ := (w eventually_countable_forall.mpr tendsto_atTop.mp hf).exists
    exact Nat.not_succ_le_self _ <| hx <| f x + 1
