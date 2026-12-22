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
variable {K : Type} [Field K] [CharZero K] {H : ColdPrice K}
    {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

variable (I : Type) [Fintype I] [Nonempty I] {s : Finset Plane}
/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hp : BelowCost H p) (hw : WireTight H p) (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared Subtype.val I) (shared s I K) := by
  apply Cap.le_shared I _ _ hs
  intro X _ _ L k r hi tp
  exact (upper hp _ fun i => by rcases hi i with z|z <;> simp [z]).trans
    <| tp H.toPrice width_pair
  intro a b J _ _
  rw [hw, val_wire]
end

/-!
# Thermalization of the height bound

The height obstruction and the cap construction yield the desired
product formula at each field of interest (for the very same cold
price).
-/

open OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K]
/-- Wire-tight admissible prices have the full direct sum law. -/
def upgrade {H } {v : AbsoluteValue K ℝ}
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    <| p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I p.property.1 hw hs) hL hb

def Setting.samples (C : Setting K)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v := ⟨_,
    upgrade _ <| hw v,
    C.av_apply v,
    fun L _ => upper (p v).property.1 L⟩

/-- Product formula from the finite-place height bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) :
    H.ProductFormulaAt <| RingHom.id K := by
  intro X _ L T hT h s t ht
  let C : Setting K := .mk H height s t ht
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  use C.samples p hw, hp

/-- Existence of a cold price with the product formula inequality,
for each number field, from the height input. -/
theorem localProductFormula_of_height (h : Price.HeightInput) :
    Price.LocalProductFormula := by
  intro K _ _
  obtain ⟨H, height⟩ := h K
  use H, thermalize H height
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
