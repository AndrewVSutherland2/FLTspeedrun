-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
open Real Filter
open scoped Classical
namespace OAI.NumberTheory.Beal.PrimeEstimate
lemma finite_log_le x : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  apply ((Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn).subset
  intro p hp
  exact Nat.le_floor <| (log_le_iff_le_exp <| by exact_mod_cast p.property.pos).mp hp

/-- Primes with log ≤ x. -/
def primes (x : ℝ)  := (finite_log_le x).toFinset
lemma mem_primes {x } {p } : p ∈ primes x ↔ log p.val ≤ x := by simp [primes]

/-- PNT estimates. Endpoint-flexible convention in `mertens`: `s` the primes
in [x,y] on log scale, possibly omitting either or both endpoints. -/
structure Result  where
  theta : ∃ c , 0 < c ∧ ∀ᶠ x  in atTop,
    |(∑ p ∈ primes x, log p.val) - exp x| ≤ exp (x - c * √x)
  mertens : ∃ c , 0 < c ∧ ∀ᶠ x  in atTop,
    ∀ y , x ≤ y → ∀ s ,
      (∀ p : Nat.Primes, x < log p.val → log p.val < y → p ∈ s) →
      (∀ p ∈ s, x ≤ log p.val ∧ log p.val ≤ y) →
      |(∑ p ∈ s, log p.val / p.val) - (y - x)| ≤ exp (-c * √x)
  exists_prime : ∃ c , 0 < c ∧ ∀ᶠ x  in atTop,
    ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + exp (-c * √x)
end OAI.NumberTheory.Beal.PrimeEstimate
