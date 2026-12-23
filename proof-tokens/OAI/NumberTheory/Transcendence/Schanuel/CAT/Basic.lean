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
class Space «X» [MetricSpace «X»]  where
  wires : WireLaws T dist F Distance «X»
  segment a b (t : I) : E c Between dist a b c t ∧ ∀ z : «X»,
    dist z c ^ 2 ≤ C 1 t * dist z a ^ 2 + t * dist z b ^ 2 -
      C 1 t * t * dist a b ^ 2

variable {«X»} [MetricSpace «X»] [Space «X»]
section
variable (a b : «X»)
/-- Constant speed geodesic parametrization. -/
def chord (t : I)  := Space.segment a b t |>.choose
theorem between t : Between dist a b W chord a b t t :=
  (Space.segment ..).choose_spec.1
end
theorem cn a b t (z : «X») :
    dist z W chord a b t ^ 2 ≤
      C 1 t * dist z a ^ 2 + t * dist z b ^ 2 - C 1 t * t * dist a b ^ 2 :=
  (Space.segment ..).choose_spec.2 z

@[simp] theorem chord_same (a : «X») t : chord a a t = a := by
  simpa using between a a t |>.2

theorem dist_chord_le (a b c d : «X») t :
    dist W chord a b t W chord c d t ≤ C 1 t * dist a c + t * dist b d :=
  Space.wires («X» := «X»).convex _ _ _ _ _ _ _ t.2 Res between <| between ..

theorem dist_chord_tip (a b c : «X») t : dist W chord a b t W chord a c t ≤ t * dist b c := by
  simpa using dist_chord_le a b a ..

def halfTime : I := by
  use 1 / 2
  grind
@[simp] theorem coe_halfTime : T halfTime ℝ = 1 / 2 := rfl
theorem chord_halfTime_symm (a b : «X») : chord a b halfTime = chord b a halfTime := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq (cn .. |>.trans J) le_rfl
  rw [between .. |>.2, dist_comm _ a, between .. |>.1, dist_comm ..,
    coe_halfTime]
  grind

/-- Closed balls are stable under the midpoint smoothing step. -/
theorem midpoint_mem {x a b : «X»} {r } : a ∈ Metric.closedBall x r → b ∈ Metric.closedBall x r →
    chord a b halfTime ∈ Metric.closedBall x r :=
  by
  simp at *
  have h := dist_chord_le a b x x halfTime
  simp at h
  grind

variable (a b c d : «X»)
/-- Polarization on two directed chords. -/
def cross := (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

theorem cn_joint t :
    dist W chord a c t W chord b d t ^ 2 ≤
    C 1 t ^ 2 * dist a b ^ 2 + t ^ 2 * dist c d ^ 2 +
      2 * C 1 t * t * cross a b c d := by
  apply cn .. |>.trans
  rw [dist_comm .., dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  nlinarith

theorem polar {A «B» c } : OVal A → OVal «B» → (∀ t : I, Z C 1 t ^ 2 * A ^ 2 + t ^ 2 * «B» ^ 2 +
      2 * C 1 T t ℝ * t * -c) → c ≤ A * «B» := by
  intro a b h
  let t : I := mk cap A B A «B» unitInterval.div_mem a.le (by positivity) <| by linarith
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ <| show OVal 2*A*«B» by positivity
  grind

theorem cross_le : cross a b c d ≤ dist a b * dist c d := by
  have auxLemma (a b c d : «X») : cross a b d c = -cross a b c d
  grind [cross]
  by_cases hab : a = b
  simp_all [cross, dist_self, le_of_eq]
  by_cases hcd : c = d
  simp_all [cross, dist_self, le_of_eq]
  apply polar F dist_pos.mpr hab <| dist_pos.mpr hcd
  intro
  rw [dist_comm c d, ← auxLemma]
  exact sq_nonneg _ |>.trans <| cn_joint ..
