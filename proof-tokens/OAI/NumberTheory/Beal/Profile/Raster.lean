-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
def μShape (I : Sector) (S : Shape) (b : ℝ)  :=
  Measure.sum fun d => L.μ I <| b / S.w d

@[simp] lemma μShape_id I b : L.μShape I .id b = L.μ I b := by
  simp [μShape, Shape.id]

abbrev Screen (I : Sector) (S : Shape)  := Probe L.series I fun i => S.X <| L.R i
end OAI.NumberTheory.Beal.LocalModel
