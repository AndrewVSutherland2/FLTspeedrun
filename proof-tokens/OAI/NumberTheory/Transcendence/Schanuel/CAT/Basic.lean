-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs

/-!
# Nonpositive curvature on the price hull

The wire laws already give joint convexity, and the hull construction gives
the endpoint distances. We combine these data with squared-distance comparison
to bound the polarization of two chords. No completeness or properness is used.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open Tensor.WireGeometry
open scoped unitInterval
/-- The hull carries the original wire laws together with CAT(0) comparison. -/
class Space X [MetricSpace X]  where
  wires : WireLaws (dist : Distance X)
  segment a b (t : I) : ∃ c , Between dist a b c t ∧ ∀ z : X,
    dist z c ^ 2 ≤ (1 - t) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - t) * t * dist a b ^ 2

variable {X : Type} [MetricSpace X] [Space X]
/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I)  := (Space.segment a b t).choose
theorem between (a b : X) t : Between dist a b (chord a b t) t :=
  (Space.segment ..).choose_spec.1
theorem cn a b t (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - t) * dist z a ^ 2 + t * dist z b ^ 2 - (1 - t) * t * dist a b ^ 2 :=
  (Space.segment ..).choose_spec.2 z

@[simp] theorem chord_same (a : X) t : chord a a t = a := by
  simpa using (between a a t).2

theorem dist_chord_le (a b c d : X) t :
    dist (chord a b t) (chord c d t) ≤ (1 - t) * dist a c + t * dist b d :=
  Space.wires (X := X).convex _ _ _ _ _ _ _ t.2 (between ..) <| between ..

theorem dist_chord_tip (a b c : X) t : dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  simpa using dist_chord_le a b a ..

def halfTime : I := by
  use 1 / 2
  grind
@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn ..).trans ?_) le_rfl
  rw [(between ..).2, dist_comm _ a, (between ..).1, dist_comm ..,
    coe_halfTime]
  grind

/-- Closed balls are stable under the midpoint smoothing step. -/
theorem midpoint_mem {x a b : X} {r } (ha : a ∈ Metric.closedBall x r)
    (hb : b ∈ Metric.closedBall x r) : chord a b halfTime ∈ Metric.closedBall x r := by
  simp at *
  have h := dist_chord_le a b x x halfTime
  simp at h
  grind

/-- Polarization on two directed chords. -/
def cross (a b c d : X)  := (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  grind [cross]

theorem cn_joint (a b c d : X) t :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - t) ^ 2 * dist a b ^ 2 + t ^ 2 * dist c d ^ 2 +
      2 * (1 - t) * t * cross a b c d := by
  apply (cn ..).trans
  rw [dist_comm .., dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  nlinarith

theorem polar {A B c } (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - t) ^ 2 * A ^ 2 + t ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) <| by linarith⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ <| show 0 < 2*A*B by positivity
  grind

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  simp_all [cross, dist_self, le_of_eq]
  by_cases hcd : c = d
  simp_all [cross, dist_self, le_of_eq]
  apply polar (dist_pos.mpr hab) <| dist_pos.mpr hcd
  intro 
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans <| cn_joint ..
end OAI.NumberTheory.Transcendence.Schanuel.CAT
