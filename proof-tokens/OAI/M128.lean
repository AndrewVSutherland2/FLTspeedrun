import OAI.NumberTheory.Beal.ProbeCalculus.Pack
import OAI.NumberTheory.Beal.Profile.ProductBinary
import OAI.NumberTheory.Beal.ScaledModel
-- From OAI/NumberTheory/Beal/ScaledModel/Series.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Profile/Definitions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
namespace OAI.NumberTheory.Beal.ScaledModel
section

variable {«K»} [Field «K»] [NumberField «K»]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace «K»} {κ}

/-- Total series for the probe calculus in a zoom lab. -/
abbrev series («Z» : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨ν j Z.lab j.1 |>.toPriceAt.lab⟩
end
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

  
variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ}
  («Z» : ScaledModel v κ)

/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def win I («S» : Shape)  : ℝ→ ( ℝ → ℝ) → Probe Z.series I (S.X <| Z.R ·) :=
  μ a f Probe.pack Z.u ν i Z.lab i |>.raster I «S» a (f <| Z.b i * ·)

/-- Radial profile on a subsector, just floor elsewhere. -/
def view (c : Cut) («S» : Shape)  : ℝ→ ( ℝ → ℝ) →
    Probe Z.series c.I (S.X <| Z.R ·) := μ a f Z.win c.J «S» a f |>.focus _ <| up a
