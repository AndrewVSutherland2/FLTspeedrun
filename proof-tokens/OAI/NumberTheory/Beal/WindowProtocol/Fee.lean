-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing
set_option autoImplicit false
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith
variable {K «X» «J» D} [Field K] [NumberField K]
  {A : Env «X»} {N} («P» : Mux K A «J» D N)
def «fee» [Finite «X»] [Fintype D]  := S i P.weight i * B w psi ratio F P.base i V P.win i rms

/-- Shift paid for by the size term. -/
def discount κ i := -κ * V P.win i tau
def Covered («V» : Finset <| FinPlace K)  := R i v v ∉ «V» → v.abv V P.win i d = 1

omit [NumberField K] in
lemma weight_pos i : OVal P.weight i := div_pos (P.win i).cut.I.mass_pos V P.base i pos
