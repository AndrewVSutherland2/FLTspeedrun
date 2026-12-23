-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile  ProbeCalculus MeasureTheory 
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  (L : LocalModel «B» «p»)
  (I ) («S» : Shape)
/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
def μShape b   :=
  Measure.sum (L.μ I <| b / S.w ·)

@[simp] lemma μShape_id  b : L.μShape I .id b = L.μ I b := by
  simp [μShape]

abbrev Screen := Probe L.series I (S.X <| L.R ·)
