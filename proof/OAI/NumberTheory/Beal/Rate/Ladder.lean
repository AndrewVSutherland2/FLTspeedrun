module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Rate

import OAI.Arithmetic

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Number of steps per unit exponent. -/
@[expose] public def res : ℤ := 1000000

public section

noncomputable section

variable (s : Rate)

def step : ℝ := log (s.r 1) / res

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

/-- A geometric scale finer than `s.r`, with at least a factor of 10^30
between consecutive entries. -/
def L (i : ℤ) := exp (i * step s)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_strictMono : StrictMono (L s) := fun _ _ h =>
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h)
    (lt_of_lt_of_le (by norm_num) (step_big s)))

theorem L_zero : L s 0 = 1 := by simp [L]

theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by simp [L, exp_neg]

theorem L_add (i j) : L s (i+j) = L s i * L s j := by
  rw [L, Int.cast_add, add_mul, exp_add]; rfl

theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, Int.cast_one, one_mul]
  have h := step_big s
  nlinarith_grobner [quadratic_le_exp_of_nonneg (show 0 ≤ step s by linarith_grobner)]

theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  refine le_trans ?_ ((L_strictMono s).monotone (show 1 + i ≤ j by omega))
  rw [L_add]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10^30).trans
    (L_one_big s)) (L_pos ..).le

theorem L_rate (k : ℤ) : s.r k = L s (k*res) := by
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  rw [L, log_exp, s.log_r, step, Int.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
