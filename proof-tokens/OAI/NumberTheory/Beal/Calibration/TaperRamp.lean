-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Packet.Laws
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Taper
variable {q : ℕ}
/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q)  := H - H / q * i.val

/-- Depth received in output first jet. -/
def top₁ (a : Angle) (H : ℝ) (i : Fin q)  := (1-a.η) / 2 * (H + ramp H i)

/-- Depth received in output second jet. -/
def top₂ (a : Angle) (H : ℝ) (i : Fin q)  := (1-a.η) / 2 * ramp H i

/-- Two-leaf charge at batch index i. -/
def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q)  :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q)  :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ)  :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

variable {H : ℝ}
theorem ramp_nonneg (h : 0 < H) (i : Fin q) : 0 ≤ ramp H i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr <| Fin.pos i
  rw [ramp, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
    (div_pos h hq).le).trans_eq <| div_mul_cancel₀ H hq.ne'

theorem ramp_le (h : 0 < H) (i : Fin q) : ramp H i ≤ H := by
  apply sub_le_self
  positivity
theorem tops a (h : 0 < H) (i : Fin q) :
    0 ≤ top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : 0 ≤ 1 - a.η
  linarith [a.small]
  unfold top₁ top₂
  constructor
  positivity
  constructor
  apply mul_le_mul_of_nonneg_left <| le_add_of_nonneg_left h.le
  positivity
  linear_combination ramp_le h i / 2 + (H + ramp ..) * a.pos.le / 2

variable {i j k : Fin q}
theorem tops_feed a (h : 0 < H) (hk : i.val + j.val = k.val) :
    top₁ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) ∧
    top₂ a H k ≤ (1-a.η) / 2 * min (ramp H i) (ramp H j) := by
  have eq : ramp H i + ramp H j = H + ramp H k
  rw [ramp, ramp, ramp, ← hk, Nat.cast_add]; ring
  rw [eq]
  use le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) <| by linarith [ramp_le h i]) <| by linarith [a.small]

theorem tops_wrap a (hk : i.val + j.val = k.val + q) :
    top₂ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) := by
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr <| Fin.pos i
  rw [top₂, (by
    have hk' : i.val + j.val = (k.val : ℝ) + q
    exact_mod_cast hk
    grind [ramp] : ramp .. + ramp .. = ramp H k)]

def quad (H M z : ℝ)  := z * (H-z) / 2 + max (M-z) 0 ^ 2
theorem quad_step M z {u } (hu : 0 < u) :
    z - H / 2 + 2 * max (M-z) 0 ≤
      u/2 + (quad H M (z-u) - quad H M z) / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total (M-z) 0 with hx|hx
  rw [max_eq_right hx]
  linear_combination sq_nonneg <| max (M-(z-u)) 0
  rw [max_eq_left hx, max_eq_left <| by linarith]
  linear_combination sq_nonneg u

theorem ramp_sum (h : 0 < H) (hq : 0 < q) {M } (hM : 0 ≤ M) :
    ∑ i : Fin q, (ramp H i - H / 2 + 2 * max (M - ramp H i) 0) ≤
      q * (H / q / 2 + M^2 / H) := by
  let u := H / q
  let f (k : ℕ) := quad H M <| H - u * k
  have hends : f q - f 0 ≤ M^2
  simp [f, quad, show u * q = H from div_mul_cancel₀ _ <| by positivity, max_eq_left hM]
  calc
    _ ≤ ∑ i : Fin q, (u/2 + (f (i.val + 1) - f i.val) / u) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [f, ramp, mul_add, sub_sub] using quad_step M (ramp ..) <| by positivity
    _ = q * (u/2) + (f q - f 0) / u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range fun k => f (k+1) - f k,
        Finset.sum_range_sub]
    _ ≤ q * (u/2) + M^2 / u := by gcongr
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account a D (h : 0 < H) (hq : 0 < q) {M e }
    (hM : 0 ≤ M) (he : 0 ≤ e) d :
    ∑ i : Fin q, (charge a D e H M i - rebate a D e H d i) ≤
      q * (waste a D e H M q - 2 * e * D.len * (M - d)) := by
  have hη := a.pos
  have hD := D.len_pos
  calc
    _ ≤ ∑ i , (e * D.len * (ramp .. - H/2 + 2 * max (M-ramp ..) 0) + (e * (D.len * 2 * a.η * H + 6 *
      a.η * H) - 2 * e * D.len * (M-d))) := by
      apply Finset.sum_le_sum
      intro i _
      unfold charge rebate top₁ top₂ 
      linear_combination
        2 * e * max (ramp .. - M) 0 * a.leaf_len_le D
        + 2 * e * D.len * (by
        rw [add_max, sub_add_sub_cancel, sub_self, add_zero, max_comm] : max _ 0 = ramp .. - M + max
          _ 0) + 6 * e * a.η * max_le ((sub_le_self _ hM).trans <| ramp_le h i) h.le
        + e * D.len * a.η * ramp_le h i + e * D.len * a.η * h.le / 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      unfold  waste
      linear_combination e * D.len * ramp_sum h hq hM
end OAI.NumberTheory.Beal.Calibration.Taper
