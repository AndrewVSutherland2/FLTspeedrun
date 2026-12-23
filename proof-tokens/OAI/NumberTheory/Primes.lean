import Mathlib
-- Shared facts about primes, collected from modules adapted from OpenAI.
namespace OAI.NumberTheory
attribute [instance] instFactPrimeValNat
variable («p» : ℕ) [h : Fact p.Prime]
lemma prime_one_lt : 1 < («p» : ℝ) := by exact_mod_cast h.out.one_lt
lemma prime_pos : 0 < («p» : ℝ) := one_pos.trans <| prime_one_lt «p»
lemma prime_log_pos : 0 < Real.log «p» := Real.log_pos <| prime_one_lt «p»
