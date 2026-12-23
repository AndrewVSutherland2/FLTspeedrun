-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Read
import OAI.NumberTheory.Beal.Sensor.PowerSensors
import OAI.NumberTheory.Beal.PowerPrice.Zoom

/-!
# Bracket estimate (internal interface)

 Here `T` remains finite. Our proof splits
into the bracket estimate and analytic estimates on profiles as
`T → ∞`.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic
open scoped Classical
variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J» D N}

section
variable [Fintype «J»] [Fintype D] [Finite «X»] [Nonempty «X»] («P» : Mux K A «J» D N)
def curve (h «T» : ℝ) (γ : Fin u N → ℝ) i (a : P.Piece i) : Curve N where
  H := height h «T»
  «Q» := P.floorScore h «T» i
  level j := P.level h «T» receipt i j a
  slope j := P.coeffScore h «T» i j + γ j

/-- Stage baseline. Depends on seed parameter and radial measures. -/
def baseCost (h «T» b : ℝ) (γ : D → Fin u N → ℝ) («μ» : Sector → Measure ℝ)  :=
  S s A.drift F up M F P.off s M h «T» +
  S «u» X Env.atom «u».2.2.val F Seed b drift F up W P.level h «T» «u» +
  S i S a ∫ r, (P.curve h «T» F γ i i a).resid r ∂ «μ» a.val

variable {v : FinPlace K} {κ}
/-- Baseline, possibly unbounded through zoom. -/
def baseline (h «T» : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ)  :=
  Asymptotic.mk L.u ν «k» P.baseCost h «T» F b «k» 0 ν I L.lab «k» |>.«μ» I <| L.b «k»

/-- The amount subtracted from (baseline plus protocol price). Per
sensor this is proportional to the slope plus a geometrically weighted average. -/
def correction (v : FinPlace K) (κ : ℝ) (β : D → Fin u N → ℝ)  :=
  S i P.weight i * (S j prob F P.base i j * β i j + V P.win i slope v κ)

/-- Quote in a lab using a coefficient map and the seed zoom b. -/
def bid {«F» } [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
    (h : ℝ) (δ : D → ℝ) (β : D → Fin u N → ℝ) (live : Bool)
    (e : K →+* «F») (L : ScaledModel v κ) (a : Gauss.Arena «F» L.B)
    (b : L.I → ℝ) («T» : ℝ)  :=
  Asymptotic.mk L.u ν i (P.rig e h «T» live <| b i).bid a V L.lab i toPriceAt
    <| PowerPrice.wt (P.score h «T» δ β) <| L.b i
end

def core («P» : Mux K A «J» D N) i : P.Piece i := mk _ P.win i |>.cut.mem_parts
structure Schedule («P» : Mux K A «J» D N) (v : FinPlace K) (κ : ℝ) where
  h : ℝ
  pos : OVal h
  δ : D → ℝ
  β : D → Fin u N → ℝ

namespace Schedule
variable {«P» : Mux K A «J» D N} {v κ} («S» : Schedule «P» v κ)
def γ i j := S.β i j + V P.win i slope v κ
def η i (j : Fin N) := S.β i j.castSucc - S.δ i
def target i j := P.band i j |>.lid 0 G P.top i j <| S.δ i + V P.win i slope v κ

variable («T» : ℝ)
def raiseBy s := P.off s * M S.h «T»
def port (i : D) : Port N where
  level j := C F P.start i j.val * M S.h «T»
  slope j := P.coeffScore S.h «T» i j.castSucc + S.η i j

abbrev curve i (a : P.Piece i)  := P.curve S.h «T» F S.γ i i a
def depth lower i j := S.port «T» i |>.depth W S.curve «T» i F P.core i lower j

/-- Bookkeeping conditions ensured by taking `T` sufficiently large. -/
structure OK  where
  t_pos : OVal «T»
  score_gt i t : P.floorScore S.h «T» i < P.score S.h «T» S.δ S.β i t
  curve i a : S.curve «T» i a |>.Valid
  nominal i a : P.curve S.h «T» 0 i a |>.Valid
  port i : S.port «T» i |>.Valid
  window lower i j : Window 0 <| S.depth «T» lower i j
  exterior i j {a} : a ≠ P.core i → Q r OVal r →
    (S.curve «T» i a).«cap» r ≤ X S.port «T» i line j r

def slotErr (lower : Bool) (i : D) (j : Fin N)  :=
  (P.win i).cut.J.mass * ∫ r, |S.depth «T» lower i j r - S.target i j r| ∂logHaar

variable [Fintype D] [Fintype «J»]
def error (lower : Bool)  := ∑ _s : «J», S i S j S.slotErr «T» lower i j

/-- A concrete sensor realization. -/
structure Run (L : ScaledModel v κ) where
  ok : S.OK «T»
  live : Bool
  b : L.I → ℝ
  scale : ∃ g > 0, Q «k» L.b «k» = g * b «k»
  «F» : Type
  [field : Field «F»] [charZero : CharZero «F»] [isAlgClosed : IsAlgClosed «F»]
  e : K →+* «F»
  σ : «F» →+* L.B
  emb : σ.comp e = L.emb
  z : L.I → Q i P.Term i → L.B
  av «k» i t : V L.lab «k» av W z «k» i t = Real.exp (-(P.score S.h «T» S.δ S.β i t / L.b «k»))
attribute [instance] Run.field Run.charZero Run.isAlgClosed
namespace Run
variable {«S» «T» L} («R» : S.Run «T» L)
  [Finite «X»] [Nonempty «X»]

def raw  :=
  Asymptotic.mk L.u ν «k» (P.rig R.e S.h «T» R.live <| R.b «k»).cost V L.lab «k» toPriceAt R.σ
      <| R.z «k»

def protocol  := if R.live then P.cost L S.δ else 0

/-- Like the baseline, but with actual rather than nominal residual. -/
def backing  :=
  Asymptotic.mk L.u ν «k» P.baseCost S.h «T» F R.b «k» S.γ ν I L.lab «k» |>.«μ» I <| L.b «k»

/-- Bracket the raw cost using slot errors. -/
def Bracket  :=
  R.raw - R.backing - const L.u R.protocol ∈
    Set.Icc (-const L.u G S.error «T» true) G const L.u G S.error «T» false
