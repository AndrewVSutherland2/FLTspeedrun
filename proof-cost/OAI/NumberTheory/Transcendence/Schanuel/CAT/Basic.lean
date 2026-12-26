module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.UnitInterval
import OAI.Arithmetic

/-!
# Nonpositive curvature on the price hull

The wire laws already give joint convexity, and the hull construction gives
the endpoint distances. We combine these data with squared-distance comparison
to bound the polarization of two chords. No completeness or properness is used.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Tensor.WireGeometry
open scoped unitInterval

/-- The hull carries the original wire laws together with CAT(0) comparison. -/
class Space (X : Type) [MetricSpace X] : Prop where
  wires : WireLaws (dist : Distance X)
  segment (a b : X) (t : I) : ∃ c : X, Between dist a b c t ∧ ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X : Type} [MetricSpace X] [Space X]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X := (Space.segment a b t).choose

theorem between (a b : X) (t : I) : Between dist a b (chord a b t) t :=
  (Space.segment a b t).choose_spec.1

theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 - (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec.2 z

@[simp] theorem chord_same (a : X) (t : I) : chord a a t = a := by
  exact dist_eq_zero.mp (by simpa using (between a a t).2)

theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d :=
  (Space.wires (X := X)).convex _ _ _ _ _ _ _ t.2 (between a b t) (between c d t)

theorem dist_chord_tip (a b c : X) (t : I) : dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  simpa using dist_chord_le a b a c t

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl

theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  rw [(between a b halfTime).2, dist_comm _ a, (between a b halfTime).1, dist_comm b a,
    coe_halfTime]
  exact le_of_eq (by grind only)

/-- Closed balls are stable under the midpoint smoothing step. -/
theorem midpoint_mem {x a b : X} {r : ℝ} (ha : a ∈ Metric.closedBall x r)
    (hb : b ∈ Metric.closedBall x r) : chord a b halfTime ∈ Metric.closedBall x r := by
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x halfTime
  rw [chord_same, coe_halfTime] at h
  linarith_grobner only [h, ha, hb]

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ := (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; grind only

theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination (norm := grind only) (1 - (t : ℝ)) * hb + (t : ℝ) * hd

private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith_grobner)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination (norm := grind only) h

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by grind only)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by grind only)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) fun t => ?_
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)

end OAI.NumberTheory.Transcendence.Schanuel.CAT
