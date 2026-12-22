module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Packet

import OAI.NumberTheory.Beal.Packet.Laws

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q) : ℝ := H - H / q * i.val

/-- Depth received in output first jet. -/
def top₁ (a : Angle) (H : ℝ) (i : Fin q) : ℝ := (1-a.η) / 2 * (H + ramp H i)

/-- Depth received in output second jet. -/
def top₂ (a : Angle) (H : ℝ) (i : Fin q) : ℝ := (1-a.η) / 2 * ramp H i

/-- Two-leaf charge at batch index i. -/
def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q) : ℝ :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q) : ℝ :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ) : ℝ :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

variable {H : ℝ}

theorem ramp_nonneg (h : 0 < H) (i : Fin q) : 0 ≤ ramp H i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  rw [ramp, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
    (div_pos h hq).le).trans_eq (div_mul_cancel₀ H hq.ne')

theorem ramp_le (h : 0 < H) (i : Fin q) : ramp H i ≤ H := sub_le_self _ (by positivity)

theorem tops (a : Angle) (h : 0 < H) (i : Fin q) :
    0 ≤ top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : 0 ≤ 1 - a.η := sub_nonneg.mpr (a.small.trans (by norm_num))
  unfold top₁ top₂
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le) (by positivity), ?_⟩
  linear_combination (norm := grind only) (ramp_le h i) / 2 + (H + ramp H i) * a.pos.le / 2

variable {i j k : Fin q}

theorem tops_feed (a : Angle) (h : 0 < H) (hk : i.val + j.val = k.val) :
    top₁ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) ∧
    top₂ a H k ≤ (1-a.η) / 2 * min (ramp H i) (ramp H j) := by
  have eq : ramp H i + ramp H j = H + ramp H k := by
    rw [ramp, ramp, ramp, ← hk, Nat.cast_add, mul_add]
    grobner
  rw [top₁, eq]
  -- A later index receives no more than either earlier index.
  have hle (x : Fin q) (hx : x.val ≤ k.val) : ramp H k ≤ ramp H x :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity)) _
  have hi := hle i (hk ▸ Nat.le_add_right i.val j.val)
  have hj := hle j (hk ▸ Nat.le_add_left j.val i.val)
  exact ⟨le_rfl, mul_le_mul_of_nonneg_left (le_min hi hj)
    (div_nonneg (sub_nonneg.mpr (a.small.trans (by norm_num))) zero_le_two)⟩

theorem tops_wrap (a : Angle) (hk : i.val + j.val = k.val + q) :
    top₂ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) := by
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have eq : ramp H i + ramp H j = ramp H k := by
    have hk' : (i.val : ℝ) + j.val = (k.val : ℝ) + q := by exact_mod_cast hk
    rw [ramp, ramp, ramp, sub_add_sub_comm, ← mul_add, hk', mul_add,
      div_mul_cancel₀ _ pq.ne', add_sub_add_right_eq_sub]
  rw [top₂, eq]

-- The quadratic part accounts for the ramp. Below M the square pays the shortfall.
private def quad (H M z : ℝ) : ℝ := z * (H-z) / 2 + max (M-z) 0 ^ 2

private theorem quad_step (M z : ℝ) {u : ℝ} (hu : 0 < u) :
    z - H / 2 + 2 * max (M-z) 0 ≤
      u/2 + (quad H M (z-u) - quad H M z) / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total (M-z) 0 with hx|hx
  · rw [max_eq_right hx]
    linear_combination (norm := grind only) sq_nonneg (max (M-(z-u)) 0)
  · rw [max_eq_left hx, max_eq_left (hx.trans (sub_le_sub_left (sub_le_self z hu.le) _))]
    linear_combination (norm := grind only) sq_nonneg u

private theorem ramp_sum (h : 0 < H) (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i : Fin q, (ramp H i - H / 2 + 2 * max (M - ramp H i) 0) ≤
      q * (H / q / 2 + M^2 / H) := by
  let u := H / q
  -- Differences of this potential telescope to just the two endpoint values.
  let f (k : ℕ) := quad H M (H - u * k)
  have hu : 0 < u := by unfold u; positivity
  have hends : f q - f 0 ≤ M^2 := by
    simp [f, quad, show u * q = H from div_mul_cancel₀ _ (by positivity), max_eq_left hM]
  calc
    _ ≤ ∑ i : Fin q, (u/2 + (f (i.val + 1) - f i.val) / u) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [f, ramp, u, mul_add, sub_sub] using quad_step M (ramp H i) hu
    _ = q * (u/2) + (f q - f 0) / u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k),
        Finset.sum_range_sub]
    _ ≤ q * (u/2) + M^2 / u := by gcongr
    _ = _ := by
      unfold u
      rw [div_div_eq_mul_div, mul_add, mul_comm (M^2), mul_div_assoc]

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account (a : Angle) (D : Band) (h : 0 < H) (hq : 0 < q) {M e : ℝ}
    (hM : 0 ≤ M) (he : 0 ≤ e) (d : ℝ) :
    ∑ i : Fin q, (charge a D e H M i - rebate a D e H d i) ≤
      q * (waste a D e H M q - 2 * e * D.len * (M - d)) := by
  have hη := a.pos
  have hD := D.len_pos
  let C := e * (D.len * (2 * a.η * H) + 6 * a.η * H) - 2 * e * D.len * (M-d)
  calc
    _ ≤ ∑ i : Fin q, (e * D.len * (ramp H i - H/2 + 2 * max (M-ramp H i) 0) + C) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : max (ramp H i - M) 0 = ramp H i - M + max (M-ramp H i) 0 := by
        rw [add_max, sub_add_sub_cancel, sub_self, add_zero, max_comm]
      have hu : max (ramp H i - M) 0 ≤ H := max_le ((sub_le_self _ hM).trans (ramp_le h i)) h.le
      unfold charge rebate top₁ top₂ C
      -- Replace the leaf length by D.len and collect the angular error in C.
      linear_combination (norm := grind only)
        (2 * e * max (ramp H i - M) 0) * (a.leaf_len_le D)
        + (2 * e * D.len) * ht + (6 * e * a.η) * hu
        + (e * D.len * a.η) * (ramp_le h i) + (e * D.len * a.η) * h.le / 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold C waste
      linear_combination (norm := grind only) (e * D.len) * (ramp_sum h hq hM)

end OAI.NumberTheory.Beal.Calibration.Taper
