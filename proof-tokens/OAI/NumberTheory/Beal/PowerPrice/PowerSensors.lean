-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Environment
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
noncomputable section
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Beal.PowerPrice
@[ext] structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  env : Env X
  tap : View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ <| coeff s i x

namespace Rig
variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)
lemma separates : R.tap.Separates := fun _ _ h => R.tap_zero <| h 0
def Typed (I : S → Sector)  := ∀ s i, R.env.Typed (I s) <| R.coeff s i
def scale (g : ℝ)  :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero <| h 0 <| smul_zero g }

variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]
/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X)  := ∑ i, z s i * e (R.coeff s i x)
lemma signal_typed {I } (h : R.Typed I) e (z : ∀ s, ι s → B) s :
    R.env.Typed (I s) <| R.signal e z s := by
  intro x x' hr
  simp  [signal, h s _ hr]
end Rig
end OAI.NumberTheory.Beal.PowerPrice
