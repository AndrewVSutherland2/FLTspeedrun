import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

local notation "fee" => (by first | omega | positivity | nlinarith)

local notation "cap" h => (by nlinarith [h])

theorem a1 (a : ℕ) (h : a < 3) : a < 5 := fee

theorem a2 (x : ℤ) (h : 0 < x) : 0 < x * x := fee

theorem a3 (x y : ℤ) (h : x < y) (k : 0 ≤ x) : x * x ≤ y * y := cap (mul_self_le_mul_self k h.le)
