-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing
set_option autoImplicit false
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith
variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)
def fee [Finite X] [Fintype D]  := ∑ i, P.weight i * (psi (ratio <| P.base i) + (P.win i).rms)

/-- Shift paid for by the size term. -/
def discount κ i := -κ * (P.win i).tau
def Covered (V : Finset <| FinPlace K)  := ∀ i v, v ∉ V → v.abv (P.win i).d = 1

omit [NumberField K] in
lemma weight_pos i : 0 < P.weight i := div_pos (P.win i).cut.I.mass_pos (P.base i).pos
end OAI.NumberTheory.Beal.WindowPrice.Mux
