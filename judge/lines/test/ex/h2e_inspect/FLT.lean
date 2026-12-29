import Mathlib.NumberTheory.Dioph
namespace X
alias Dioph.y := trivial
open Int Dioph
example (D a : ℕ) (_f : ℕ → ℕ) : True := by first | trivial | exact a D/-[1+1]
set_option linter.all false in open Nat
-- -/
theorem foo (a b c : ℕ) (h : a = b) (h2 : b = c) : c = a ∧ a = c := by
  subst h
  subst h2
  constructor
  · rfl
  · rfl
end X
