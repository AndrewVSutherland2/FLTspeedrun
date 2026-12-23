-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
noncomputable section
/-!
# From wire tightness to shared-label tightness

Use the cap construction from
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade`. Its zero-one
mask is defined over the number field and locally integral, so a price
below cost pays at most its cold price. The shared cap comparison
then converts wire tightness to a lower bound on every label.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
section
open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap
variable {«K»} [Field «K»] [CharZero «K»] {H}
    {v : AbsoluteValue «K» ℝ} {«p» : FlexPrice Plane v}

  (I) [Fintype I] [Nonempty I] {s : Finset Plane}
/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared: BelowCost H «p» → WireTight H «p» → s.Nonempty →
    ↑ M F width s w Real.log Fintype.card I ≤
      p.val G Layout.shared Subtype.val I W shared s I «K» := by
  intro hp hw hs
  apply Cap.le_shared I _ _ hs
  intro «X» _ _ L «k» r hi tp
  exact (upper hp _ ν i by rcases hi i with z|z <;> simp [z]).trans
    <| tp H.toPrice width_pair
  intro a b «J» _ _
  rw [hw, val_wire]
end

/-!
# Thermalization of the height bound

The height obstruction and the cap construction yield the desired
product formula at each field of interest (for the very same cold
price).
-/
variable {«K»} [Field «K»] [NumberField «K»]
/-- Wire-tight admissible prices have the full direct sum law. -/
def upgrade {H } {v : AbsoluteValue «K» ℝ}
    («p» : Points H v) (hw : WireTight H p.val) : PlanePrice v := ⟨p.val,
      H.width_nonneg,
      H.width_singleton,
      names hs hL hb le_antisymm
        (p.property.2 _ hs hL _)
        <| p.val.le_block_of_shared hs G H.width_nonneg _ hs
          (names I _ _ le_shared I p.property.1 hw hs) hL hb⟩

def Setting.samples («C» : Setting «K»)
    («p» : C.Space) (hw : Q v WireTight C.H V «p» v val) (v : C.s) :
    C.H.Sample F RingHom.id «K» C.t v := ⟨_,
    upgrade _ <| hw v,
    C.av_apply v,
    μ L _ upper («p» v).property.1 L⟩

/-- Existence of a cold price with the product formula inequality,
for each number field, from the height input. -/
theorem localProductFormula_of_height : Price.HeightInput → Price.LocalProductFormula := by
  intro h «K» _ _
  obtain ⟨H, height⟩ := h «K»
  use H, by
    intro «X» _ L «T» hT h s t ht
    let «C» : Setting «K» := .«mk» H height s t ht
    obtain ⟨«p», hp, hw⟩ := C.exists_wire_tight L hT h
    use C.samples «p» hw, hp
