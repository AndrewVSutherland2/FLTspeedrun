-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Environment
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
open scoped PointwiseFamily
noncomputable section
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Beal.PowerPrice
@[ext] structure Rig (A «X» : Type) [Field A] {«S» : Type} (ι : «S» → Type) where
  env : Env «X»
  tap : View Plane «X»
  top : «S» → ℝ
  coeff : Q s ι s → «X» → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ <| coeff s i x

namespace Rig
variable {A «X» «S»} [Field A] {ι : «S» → Type} («R» : Rig A «X» ι)
lemma separates : R.tap.Separates := names _ _ h R.tap_zero <| h 0
def Typed (I : «S» → Sector)  := R s i R.env.Typed F I s <| R.coeff s i
def scale (g : ℝ)  :=
  { «R» with
    tap := R.tap.map (g • ·)
    top := (g * R.top ·)
    tap_zero := names _ _ h R.tap_zero <| h 0 <| smul_zero g }

variable [ΣK s Fintype ι] {«B» «C» : Type} [CommRing «B»] [CommRing «C»]
/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def signal (e : A →+* «B») (z : Q s ι s → «B») (s : «S») (x : «X»)  := S i z s i * e W R.coeff s i x
lemma signal_typed {I } (h : R.Typed I) e (z : Q s ι s → «B») s :
    R.env.Typed F I s <| R.signal e z s := by
  intro x x' hr
  simp  [signal, h s _ hr]
