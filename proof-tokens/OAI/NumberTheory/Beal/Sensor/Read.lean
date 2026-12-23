-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing
import OAI.NumberTheory.Beal.WindowPrice.Standard

/-! Protocol price. -/

noncomputable section
/-! Interpretation of bare taps. -/

namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open ProbeCalculus Cone
variable {ι} {«u» : Ultrafilter ι} (L : Series «u») {«X»} [Finite «X»] [Nonempty «X»]
  (A : Env «X»)

/-- Joint reading of all taps. -/
def read (t : TapList «X») : Read L k A :=
  (t.map ν b Read.tap F up b.h k b.f).sup
@[simp] theorem read_zero : (0 : TapList «X»).read L A = ⊥ := by simp [read]
@[simp] theorem read_ask {Y } (f : «X» → Y) h :
    read L A G ask f h = Read.tap F up h k f := by simp [read, ask]
@[simp] theorem read_add (s t : TapList «X») :
    (s + t).read .. = s.read .. ⊔ t.read L A := by simp [read]
end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K} [Field K] [NumberField K] {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J» D N} («P» : Mux K A «J» D N)
  {v : FinPlace K} {κ} (L : ScaledModel v κ) (δ : D → ℝ)

/-- One requested window within the protocol. The shift `δ` is added to
the slope (determined by denominator, place and temperature). -/
def slot (i : D) (j : Fin N)  :=
  P.win i |>.read L G P.band i j G P.top i j <| δ i + V P.win i slope v κ

variable [Fintype D]
/-- What is read on one sheet. -/
def read (s : «J»)  :=
  (P.tap s).read .. ⊔
    Finset.univ.sup ν i Finset.univ.sup ν j if P.page i j = s then P.slot L δ i j else ⊥

/-- Total price of the protocol. -/
def cost [Fintype «J»]  := S s Asymptotic.st (P.read L δ s).cost
