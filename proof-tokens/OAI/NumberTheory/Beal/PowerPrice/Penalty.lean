-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.Combinatorics.WeakComposition
noncomputable section
open Real Finset
open scoped BigOperators
namespace OAI.NumberTheory.Beal.PowerPrice
open OAI.Combinatorics
def pen (r b : ℝ) (k : ℕ)  := k * max 0 (log k - log (b*r) - 1) / (2*b)
@[simp] lemma pen_zero r b : pen r b 0 = 0 := by simp [pen]
lemma pen_mono r {b } (hb : 0 < b) : Monotone <| pen r b := by
  intro k l h
  apply div_le_div_of_nonneg_right _ <| by positivity
  by_cases hk : k = 0
  rw [hk, Nat.cast_zero, zero_mul]; positivity
  gcongr

lemma tangent {x y } (hx : 0 ≤ x) (hy : 0 < y) : x * (log y - log x + 1) ≤ y := by
  rcases hx.eq_or_lt with h | h
  simpa [← h] using hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  apply log_le_sub_one_of_pos
  positivity

lemma pow_le {r b } (hr : 0 < r) (hb : 0 < b) k {z } (hz : 0 ≤ z) :
    exp (-b * pen r b k) * z^k ≤ exp (b*r/2 * z^2) := by
  by_cases hk : k = 0
  simpa [hk] using one_le_exp <| by positivity
  rcases hz.eq_or_lt with h | h
  simp [← h, zero_pow hk, mul_zero]
  rw [← log_le_log_iff (by positivity) <| by positivity,
    log_mul (by positivity) <| by positivity, log_exp, log_pow, log_exp]
  have t := tangent (Nat.cast_nonneg  k) <| show 0 < b*r*z^2 by positivity
  rw [log_mul (by positivity) <| by positivity, log_pow] at t
  linear_combination t / 2 + (by
    rw [pen, div_mul_cancel₀ _ <| by positivity]
    apply mul_le_mul_of_nonneg_left <| le_max_right ..
    positivity : k * (log k - log _ - 1) ≤ pen r .. * (2*b)) / 2

/-- Expectation envelope. -/
def G (r : ℝ) (p : ℝ × ℝ)  :=
  p.2 / 2 * (log (p.2 + p.1) - log r - eulerMascheroniConstant) + r / 2
lemma G_continuousAt r {m } (hm : 0 < m) : ContinuousAt (G r) (0,m) := by
  unfold G
  fun_prop (disch := positivity)

lemma G_limit {m } (hm : 0 < m) α :
    G (m * exp (-2*α)) (0,m) =
      m * (α - eulerMascheroniConstant/2 + exp (-2*α)/2) := by
  simp  [G, add_zero]
  rw [log_mul hm.ne' <| by positivity, log_exp]
  ring

lemma pen_le {r b } (hr : 0 < r) (hb : 0 < b) k :
    pen r b k ≤ (k * log k - k * (log (b*r) + 1) + b*r) / (2*b) := by
  apply div_le_div_of_nonneg_right _ <| by positivity
  rw [mul_max_of_nonneg _ _ <| by positivity]
  apply max_le
  linear_combination tangent (Nat.cast_nonneg  k) <| show 0 < b*r by positivity
  linear_combination mul_nonneg hb.le hr.le

lemma expect_pen_le {r b } (hr : 0 < r) (hb : 0 < b) {n } d i :
    𝔼 k : WeakComposition n d, pen r b (k.val i) ≤ G r (1/b, d/n/b) := by
  have : NeZero n := .mk i.pos.ne'
  apply (expect_le_expect fun k _ => pen_le hr hb _).trans
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul .., WeakComposition.expect_val]
  simp only [G]
  rw [← add_div, log_div (by positivity) hb.ne', log_mul hb.ne' hr.ne']
  linear_combination WeakComposition.expect_mul_log_le d i / (2*b) + r/2 * mul_inv_cancel₀ hb.ne'
end OAI.NumberTheory.Beal.PowerPrice
