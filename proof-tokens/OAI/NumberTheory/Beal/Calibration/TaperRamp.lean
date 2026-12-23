-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Packet.Laws
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Taper
variable {q}
/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q)  := H - H / q * i.val

section
variable (a : Angle) (H : ℝ) (i : Fin q)
/-- Depth received in output first jet. -/
def top₁ := C 1 a.η / 2 * B H G ramp H i

/-- Depth received in output second jet. -/
def top₂ := C 1 a.η / 2 * ramp H i
end

section
variable (a : Angle) (D : Band)
/-- Two-leaf charge at batch index i. -/
def charge (e H «M» : ℝ) (i : Fin q)  :=
  e * 2 * V a.leaf D len * max C G ramp H i «M» 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (e H d : ℝ) (i : Fin q)  :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (e H «M» : ℝ) (q : ℕ)  :=
  e * B M D.len (H / q / 2 + «M»^2 / H + 2 * a.η * H) M M 6 a.η H
end

variable {H}
theorem ramp_nonneg (h : OVal H) (i : Fin q) : Z ramp H i := by
  have hq : OVal T q ℝ := Nat.cast_pos.mpr <| Fin.pos i
  rw [ramp, sub_nonneg]
  exact mul_le_mul_of_nonneg_left F Nat.cast_le.mpr i.isLt.le
    X div_pos h hq le |>.trans_eq <| div_mul_cancel₀ H hq.ne'

theorem ramp_le (h : OVal H) (i : Fin q) : ramp H i ≤ H := by
  apply sub_le_self
  positivity
theorem tops a (h : OVal H) (i : Fin q) :
    Z top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : Z 1 - a.η
  linarith [a.small]
  unfold top₁ top₂
  constructor
  positivity
  constructor
  apply mul_le_mul_of_nonneg_left <| le_add_of_nonneg_left h.le
  positivity
  linear_combination ramp_le h i / 2 + B H Res ramp * a.pos.le / 2

variable {i j «k» : Fin q}
theorem tops_feed a : OVal H → i.val + j.val = k.val → top₁ a H «k» ≤ C 1 a.η / 2 * (ramp H i
    + ramp H j) ∧
    top₂ a H «k» ≤ C 1 a.η / 2 * min G ramp H i G ramp H j := by
  intro h hk
  have eq : ramp H i + ramp H j = H + ramp H «k»
  rw [ramp, ramp, ramp, ← hk, Nat.cast_add]; ring
  rw [eq]
  use le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) <| by linarith [ramp_le h i]) <| by linarith [a.small]

theorem tops_wrap a : i.val + j.val = k.val + q → top₂ a H «k» ≤ C 1 a.η / 2 * (ramp H i
    + ramp H j) :=
  by
  intro hk
  have pq : OVal T q ℝ := Nat.cast_pos.mpr <| Fin.pos i
  rw [top₂, (by
    have hk' : i.val + j.val = T k.val ℝ + q
    exact_mod_cast hk
    grind [ramp] : ramp .. + ramp .. = ramp H «k»)]

def quad (H «M» z : ℝ)  := z * C H z / 2 + max C «M» z 0 ^ 2
theorem quad_step «M» z {«u» } : OVal «u» → z - H / 2 + 2 * max C «M» z 0 ≤
      «u»/2 + (quad H «M» C z «u» - quad H «M» z) / «u» := by
  intro hu
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total C «M» z 0 with hx|hx
  rw [max_eq_right hx]
  linear_combination sq_nonneg <| max C «M» C z «u» 0
  rw [max_eq_left hx, max_eq_left <| by linarith]
  linear_combination sq_nonneg «u»

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account a D (h : OVal H) (hq : OVal q) {«M» e }
    (hM : Z «M») (he : Z e) d :
    ∑ i : Fin q, (charge a D e H «M» i - rebate a D e H d i) ≤
      q * (waste a D e H «M» q - 2 * e * D.len * C «M» d) := by
  have hη := a.pos
  have hD := D.len_pos
  calc
    _ ≤ S i B M M e D.len B C Res ramp cap H 2 M 2 G max C «M» Res ramp 0 C M e B M M M D.len 2
        a.η H M M 6 a.η H M M M 2 e D.len C «M» d:= by
      apply Finset.sum_le_sum
      intro i _
      unfold charge rebate top₁ top₂
      linear_combination
        2 * e * max C Res ramp «M» 0 * a.leaf_len_le D
        + 2 * e * D.len * (by
        rw [add_max,sub_add_sub_cancel,sub_self, add_zero, max_comm] : max _ 0 = ramp .. - «M» + max
          _ 0) + 6 * e * a.η * max_le F X sub_le_self _ hM trans G ramp_le h i h.le
        + e * D.len * a.η * ramp_le h i + e * D.len * a.η * h.le / 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      unfold  waste
      linear_combination e * D.len * (by
        let «u» := H / q
        let f («k» : ℕ) := quad H «M» <| H - «u» * «k»
        have hends : f q - f 0 ≤ «M»^2
        simp [f, quad, show «u» * q = H from div_mul_cancel₀ _ <| by positivity, max_eq_left hM]
        let localVal := «u»/2
        calc
          _ ≤ ∑ i : Fin q, B localVal cap (f u i.val - f i.val) «u» := by
            apply Finset.sum_le_sum
            intro i _
            simpa [f, ramp, mul_add, sub_sub] using quad_step «M» Res ramp <| by positivity
          _ = q * localVal + (f q - f 0) / «u» := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range ν «k» f u «k» - f «k»,
              Finset.sum_range_sub]
          _ ≤ q * localVal + «M»^2 / «u» := by gcongr
          _ = _ := by rw [div_div_eq_mul_div]; ring : ∑ i : Fin q, (ramp H i - H / 2 + 2 * max
              C «M» G ramp H i 0) ≤
          q * (H / q / 2 + «M»^2 / H))
