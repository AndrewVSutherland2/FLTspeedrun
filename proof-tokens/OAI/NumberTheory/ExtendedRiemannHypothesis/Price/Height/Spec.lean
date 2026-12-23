import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Arithmetic obstruction: height inequality for finite places

This is the non-thermal intermediate claim used in deriving the
product-formula price. Informally, along tensor powers, errors of
strictly cheaper price can be ignored in the product formula (with
archimedean Euclidean norms of the given tensor itself, at all
infinite places of the field).
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Filter
/-- Height obstruction at finite places. `a v` bounds, per tensor
factor, log size of the given tensor power at `v` modulo cheaper
tensors, with a saving `δ` per factor in price. -/
def ColdPrice.height {«K» } [Field «K»] [NumberField «K»] (H : ColdPrice «K»)  :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → «K»},
    «T» ≠ 0 → (Q x IsIntegral ℤ <| «T» x) →
    ∀ (s : Finset <| FinPlace «K») (a : s → ℝ) {δ }, OVal δ →
    (∃ᶠ n : ℕ in atTop,
      Q v E «Z» H.val F L.pow n «Z» ≤ ↑ M n C G H.real L «T» δ ∧
        Q x v.val.abv F C G tpow «T» n «Z» x ≤ Real.exp M n F a v) →
    Z S v v.val.place.weight * a v + Price.arch «T»

/-- Input to the thermalization argument. -/
def Price.HeightInput  :=
  ∀ «K» [Field «K»] [NumberField «K»],
    ∃ H : ColdPrice «K», H.height
