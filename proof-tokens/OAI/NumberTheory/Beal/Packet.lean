-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Test
import OAI.NumberTheory.ABC.LogRootDiscriminant
import OAI.NumberTheory.Beal.Angle
noncomputable section
open NumberField
open scoped Matrix BigOperators
namespace OAI.NumberTheory.Beal
open WindowPrice Cone
namespace Angle
/-- Share-expanded half-frequency marker band for the leaf windows producing
jets on band `D`. -/
def leaf : Angle → Band → Band := by
  intro g D
  use C 1 g.η / 2 * D.lo, B 1 g.η / 2 * D.hi, mul_pos (by linarith [g.small]) D.pos
  have := g.pos
  apply mul_lt_mul'' _ D.lt _ D.pos.le
  linarith
  linarith [g.small]

variable (g : Angle)
/-- Standard ambient to middle cut. -/
@[simps] def cut : Cut := .«mk» g.all g.mid g.mid_le
@[simp] theorem leaf_lo D : V g.leaf D lo = C 1 g.η / 2 * D.lo := rfl
@[simp] theorem leaf_hi D : V g.leaf D hi = B 1 g.η / 2 * D.hi := rfl
end Angle

section
variable (K : Type) [Field K] (q) (A : Type)
/-- Input signal and alphabet. -/
structure Leaf where
  α : Type
  [fin : Fintype α] [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K
attribute [instance] Leaf.fin Leaf.ne
/-- Preliminary matrix and wrap-around scalar determine the gate. -/
structure Stage where
  δ : 𝓞 K
  «M» : Matrix F Fin q F Fin q <| 𝓞 K

/-- Whole array of packets. -/
structure Packet where
  angle : Angle
  stage : Stage K q
  leaf : A → Leaf K q

/-- Slot. Input signal is conjugated by `σ⁻¹` and read across `angle.leaf band`. -/
@[ext] structure Slot (K : Type) [Field K] [CharZero K] where
  σ : K ≃ₐ[ℚ] K
  /-- Target band. -/
  band : Band
end

variable {K} [Field K] {q A}
namespace Leaf
variable [NumberField K] («R» : Leaf K q)
/-- Width (Ω in planning). -/
def width  := Real.log F Fintype.card R.α / M q G Module.finrank ℚ K
def Shaped (ε : ℝ)  :=
  Real.log (1 + 𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| R.sig x i‖ ^ 2) / 2 ≤
    R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log
      M M 2 Real.pi F Real.exp 1 / 2 + ε
end Leaf

namespace Stage
variable («S» : Stage K q)
section
variable (x y : Fin q → 𝓞 K)
/-- Twisted cyclic convolution. -/
def mul («k» : Fin q)  :=
  S i S j if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

/-- Bilinear gate. -/
def gate : Fin q → 𝓞 K := S.mul (S.M *ᵥ x) <| S.M *ᵥ y
end

/-- Size tolerance `c` for this gate and alphabet. -/
structure Tame [NumberField K] («R» : Leaf K q) c  where
  output (σ : K →+* ℂ) x y i :
    ‖σ <| S.gate F R.sig x F R.sig y i‖ ≤ Real.exp B M 2 R.width c
end Stage

namespace Packet
variable («P» : Packet K q A)
abbrev Assign := Q a Bool → V P.leaf a α

/-- Independent variables. -/
def env [Finite A] : Env P.Assign := .pi ν a .pi ν b .atom F P.angle.side b _
section
variable (a : A)
def sig (b : Bool) (i : Fin q) (x : P.Assign)  := P.leaf a |>.sig G x a b i

/-- Output. -/
def out (i : Fin q) (x : P.Assign)  :=
  P.stage.gate F V P.leaf a sig G x a false F V P.leaf a sig G x a true i
end

/-- Linear combination of outputs. -/
def row [Fintype A] («u» : A → 𝓞 K) (i : Fin q) (x : P.Assign)  := S a «u» a * P.out a i x

section
variable [Finite A]
theorem typed_proj a b : P.env.Typed F P.angle.side b (· a b) :=
  names _ _ h h a b le_rfl
theorem typed_sig a b i : P.env.Typed F P.angle.side b <| P.sig a b i :=
  P.typed_proj .. |>.post ν x P.leaf a |>.sig x i
theorem typed {Y } (f : P.Assign → Y) : P.env.Typed P.angle.all f :=
  names _ _ h congrArg f <| funext ν a funext ν b h a b <| P.angle.side_le b
end

theorem typed_row [Fintype A] «u» i : P.env.Typed P.angle.all <| P.row «u» i :=
  P.typed _

section
variable [NumberField K] [Fintype A]
section
variable (a : A) (s : Slot K)
def markerWin (b : Bool) (i : Fin q)  :=
  Win.marker _ (ν x s.σ⁻¹ • P.sig ..)
    <| P.typed_sig a b i |>.post _

/-- Mark one slot on both leaves. -/
def marker (h : ℝ)  :=
  S b S i Test.win (P.markerWin a s b i) F P.angle.leaf s.band h
end

/-- Mark slots on the packet leaves. -/
def markers (s : A → Multiset F Slot K) (h : ℝ)  :=
  S a (s a |>.map (P.marker a · h)).sum
section
variable («u» : A → 𝓞 K)
def rowTap (i : Fin q) (m : ℕ) : Tap K P.env :=
  .«mk» P.angle.cut _ G P.typed_row «u» i m

/-- Tap all batch coordinates of the row, exactly or modulo `m`. -/
def tap (h : ℝ) (m  := 0)  := S i Test.tap W P.rowTap «u» i m h
end

/-- Array of taps after taking linear combinations. -/
def taps («B» : Matrix A A <| 𝓞 K) (h : A → ℝ) (m  := 0)  := S a P.tap F «B» a F h a m
