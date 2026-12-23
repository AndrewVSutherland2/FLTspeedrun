-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Beal.ProbeCalculus.Definitions

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
variable {K} [Field K] [NumberField K]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ}

/-- Total series for the probe calculus in a zoom lab. -/
abbrev series («Z» : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨ν j Z.lab j.1 |>.toPriceAt.lab⟩
