/-
Copyright: test fixture for judge/flttokens.py.  Comments count nothing.
-/
import Mathlib.Tactic.Ring

/-- A doc comment, free as well. -/
theorem two_mul' (a : ℕ) : 2 * a = a + a := by
  ring

-- a line comment
theorem le_of_lt' {a b : ℕ} (h : a < b) : a ≤ b := Nat.le_of_lt h

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

lemma sum_three (x y z : ℤ) (h₁ : x = y) (h₂ : y = z) : x = z := by
  rw [h₁, h₂]

theorem pair (h : 1 < 2 ∧ 2 < 3) : 1 < 3 := lt_trans h.1 h.2
