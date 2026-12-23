-- Revised for ShortFLT4, adapted from OpenAI.
import FLT.Terms

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires while preserving the response to bounded integer
tests. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the integer test analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Crossing
/-- Colors of a wire of bit width `w`. -/
abbrev Label «w» := Fin <| eK «w»

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table «w» «u» v := Label «w» → Label «u» → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term «w» where
  «u» : ℕ
  v : ℕ
  width : «u» + v ≤ «w»
  t₁ : Table «w» «u» v
  t₂ : Table «w» «u» v
  t₃ : Table «w» «u» v
  t₄ : Table «w» «u» v
  bound₁ : ∀ x i a, |t₁ x i a| ≤ 1
  bound₂ : ∀ x i a, |t₂ x i a| ≤ 1
  bound₃ : ∀ x i a, |t₃ x i a| ≤ 1
  bound₄ : ∀ x i a, |t₄ x i a| ≤ 1

/-- Contract around the square 1-2-3-4. -/
def Term.contract {«w»} (t : Term «w») (x₁ x₂ x₃ x₄ : Label «w»)  :=
  S i S j S a S b t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b
end Crossing

open Crossing
/-- The test on an arbitrary finite domain allows a crossing to be
substituted inside a larger contraction by summing over all other labels. -/
def CrossingRule  :=
  R A D OVal D → tail «w» atTop ∃ (r : ℕ) (t : Fin r → Term «w»),
      r ≤ eK cap «w» D ∧
      ∀ (U : Type) [Fintype U] (a b c d : U → Label «w») (f : U → ℤ),
        S «u» |f «u»| ≤ eK  M A «w» →
        (Q i S «u» f «u» * V t i contract F a «u» F b «u» F c «u» F d «u» = 0) →
        S «u» f «u» * (if a «u» = c «u» ∧ b «u» = d «u» then 1 else 0) = 0

class NoCrossing  where
  impossible : ¬ CrossingRule
