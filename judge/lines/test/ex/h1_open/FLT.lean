import Mathlib.NumberTheory.Dioph
namespace X
theorem Dioph : True := trivial
open Int Dioph
example : True := by first | trivial | exact a D/-[1+1]
theorem hidden (a b c : ℕ) (h : a = b) (h2 : b = c) : c = a ∧ a = c := by
  subst h
  subst h2
  constructor
  · rfl
  · rfl
-- -/
theorem visible (a b c : ℕ) (h : a = b) (h2 : b = c) : c = a ∧ a = c := hidden a b c h h2
end X
