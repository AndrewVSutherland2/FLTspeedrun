-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter
variable {«B»} [Field «B»] [CharZero «B»] {p}
  (L : LocalModel «B» p)
variable (I : Sector) («S» : Shape)
/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
def μShape (b : ℝ)  :=
  Measure.sum (L.μ I <| b / S.w ·)

@[simp] lemma μShape_id I b : L.μShape I .id b = L.μ I b := by
  simp [μShape, Shape.id]

abbrev Screen := Probe L.series I (S.X <| L.R ·)
