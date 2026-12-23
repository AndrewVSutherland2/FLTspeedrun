-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel.Series
import OAI.NumberTheory.Beal.Profile.ProductBinary
import OAI.NumberTheory.Beal.ProbeCalculus.Pack

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
  («Z» : ScaledModel v κ)
/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def win I («S» : Shape) (a : ℝ) (f : ℝ → ℝ) : Probe Z.series I (S.X <| Z.R ·) :=
  Probe.pack Z.u ν i Z.lab i |>.raster I «S» a (f <| Z.b i * ·)
/-- Radial profile on a subsector, just floor elsewhere. -/
def view (c : Cut) («S» : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series c.I (S.X <| Z.R ·) := Z.win c.J «S» a f |>.focus _ <| up a
