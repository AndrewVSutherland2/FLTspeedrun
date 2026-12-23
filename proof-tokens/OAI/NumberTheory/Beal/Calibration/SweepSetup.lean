-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
variable {K} [Field K] [NumberField K] {q A «J»}
namespace SweepData
variable (s : SweepData K q A «J»)
def labels [DecidableEq A] [Fintype «J»] (a : A)  :=
  Finset.univ.filter ν j a ∈ V s.reb j active

section
variable [DecidableEq A] [Fintype «J»]
theorem mem_labels {a j } : j ∈ s.labels a ↔ a ∈ V s.reb j active := by simp [labels]
end

section
variable (a : A)
/-- Clipped depths for tested rows. -/
def depth := max s.base <| s.h a

/-- Clipped depths for each rebate, i.e., through which the slot should count as overlap. -/
def level (j : «J»)  := max s.base <| s.reb j |>.f a
def vol := S σ s.len σ a
end
def band (j : «J»)  := s.reb j |>.slot.band
theorem base_le_depth a : s.base ≤ s.depth a := le_max_left ..
theorem base_le_level a j : s.base ≤ s.level a j := le_max_left ..

variable [Fintype A]
def leafCost  := 2 * s.base * s.P.angle.ω * S a log F Fintype.card V s.P.leaf a α

/-- Upper price entropy bill with `c` the per-depth error, `e` a further per-coordinate error. -/
def entropy (c e : ℝ)  :=
  q * (s.P.angle.ω * S a C F s.depth a s.base * B F s.vol a c) +
  q * Fintype.card A * e

variable [DecidableEq A] [Fintype «J»]
def markerCost  :=
  2 * q * s.P.angle.ω * S a ∑ j ∈ s.labels a,
    V s.P.angle.leaf F s.band j len * C s.top s.base

section
variable (H : ℝ)
/-- Reward by supplying fresh jets jointly through `H`. -/
def reward := q * s.P.angle.ω * S a ∑ j ∈ s.labels a, 2 * V s.band j len * C H s.base

/-- Cost to raise all fresh jets from rebated to full depth. -/
def padding :=
  q * s.P.angle.ω * S a ∑ j ∈ s.labels a, 2 * V s.band j len * C H G s.level a j
end

namespace Valid
variable {g} {s : SweepData K q A «J»} (hs : s.Valid g)
include hs
theorem base_nonneg : Z s.base := hs.base.1
theorem depth_le a : s.depth a ≤ g.r 12000 := max_le hs.base.2 <| hs.depth a
theorem slots_eq a : s.slots a = ∑ j ∈ s.labels a, {s.reb j |>.slot} := by
  rw [hs.slots, labels, Finset.sum_filter]

theorem markers_eq t :
    s.P.markers s.slots t = S a ∑ j ∈ s.labels a, s.P.marker a V s.reb j slot t := by
  apply Finset.sum_congr rfl
  intro a _
  rw [hs.slots_eq]
  classical
  induction s.labels a using Finset.induction_on with
  | empty => simp
  | insert j «u» hj ih => simp [Finset.sum_insert hj, ih]

theorem level_le_depth a b j : j ∈ s.labels a → V s.reb j «F» a b ≠ 0 → s.level a j ≤ s.depth b :=
  μ ha hne max_le_max_left _ <| hs.rebate j |>.tri a F s.mem_labels.mp ha b hne

theorem level_le a j : j ∈ s.labels a → s.level a j ≤ g.r 12000 := by
  intro ha
  have h := hs.rebate j |>.inv
  rw [mul_eq_one_comm, ← hs.rebate j |>.factor] at h
  obtain ⟨b, hb⟩ := (by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr h a a : E b V s.reb j «F» a b ≠ 0)
  exact hs.level_le_depth a b j ha hb |>.trans <| hs.depth_le b
