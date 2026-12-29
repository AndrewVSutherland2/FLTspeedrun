import Mathlib.Tactic
theorem foo (a b : ℕ) (h : a = b) (h2 : b = 3) : a = b ∧ b = 3 ∧ a = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> [exact h; exact h2; omega]
theorem foo2 (a b : ℕ) (h : a = b) (h2 : b = 3) : a = b ∧ b = 3 ∧ a = 3 := by
  refine ⟨?_, ?_, ?_⟩
  map_tacs [exact h; exact h2; omega]
theorem foo3 (a b : ℕ) (h : a = b) (h2 : b = 3) : a = b ∧ b = 3 ∧ a = 3 := by
  (refine ⟨?_, ?_, ?_⟩; exact h; exact h2; omega)
theorem foo4 (a b : ℕ) (h : a = b) (h2 : b = 3) : a = b ∧ b = 3 ∧ a = 3 := by
  exacts [⟨h, h2, by omega⟩]
theorem foo5 (a b : ℕ) (h : a = b) (h2 : b = 3) : a = b ∧ b = 3 ∧ a = 3 := by
  first | done | refine ⟨?_, ?_, ?_⟩
  exacts [h, h2, by omega]
