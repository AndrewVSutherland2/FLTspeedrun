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
def leaf (g : Angle) (D : Band) : Band := by
  use (1 - g.η) / 2 * D.lo, (1 + g.η) / 2 * D.hi, mul_pos (by linarith [g.small]) D.pos
  have := g.pos
  apply mul_lt_mul'' _ D.lt _ D.pos.le
  linarith
  linarith [g.small]

variable (g : Angle)
/-- Standard ambient to middle cut. -/
@[simps] def cut : Cut := .mk g.all g.mid g.mid_le
@[simp] theorem leaf_lo D : (g.leaf D).lo = (1 - g.η) / 2 * D.lo := rfl
@[simp] theorem leaf_hi D : (g.leaf D).hi = (1 + g.η) / 2 * D.hi := rfl
end Angle

section
variable (K : Type) [Field K] (q : ℕ) (A : Type)
/-- Input signal and alphabet. -/
structure Leaf where
  α : Type
  [fin : Fintype α] [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K
attribute [instance] Leaf.fin Leaf.ne
/-- Preliminary matrix and wrap-around scalar determine the gate. -/
structure Stage where
  δ : 𝓞 K
  M : Matrix (Fin q) (Fin q) <| 𝓞 K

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

variable {K : Type} [Field K] {q : ℕ} {A : Type}
namespace Leaf
variable [NumberField K] (R : Leaf K q)
/-- Width (Ω in planning). -/
def width  := Real.log (Fintype.card R.α) / (q * Module.finrank ℚ K)
def Shaped (ε : ℝ)  :=
  Real.log (1 + 𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| R.sig x i‖ ^ 2) / 2 ≤
    R.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log
      (2 * Real.pi * Real.exp 1) / 2 + ε
end Leaf

namespace Stage
variable (S : Stage K q)
/-- Twisted cyclic convolution. -/
def mul (x y : Fin q → 𝓞 K) (k : Fin q)  :=
  ∑ i, ∑ j,
    if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

/-- Bilinear gate. -/
def gate (x y : Fin q → 𝓞 K) : Fin q → 𝓞 K := S.mul (S.M *ᵥ x) <| S.M *ᵥ y

/-- Size tolerance `c` for this gate and alphabet. -/
structure Tame [NumberField K] (R : Leaf K q) c  where
  output (σ : K →+* ℂ) x y i :
    ‖σ <| S.gate (R.sig x) (R.sig y) i‖ ≤ Real.exp (2 * R.width + c)
end Stage

namespace Packet
variable (P : Packet K q A)
abbrev Assign := ∀ a, Bool → (P.leaf a).α

/-- Independent variables. -/
def env [Finite A] : Env P.Assign := .pi fun a => .pi fun b => .atom (P.angle.side b) _
def sig (a : A) (b : Bool) (i : Fin q) (x : P.Assign)  := (P.leaf a).sig (x a b) i

/-- Output. -/
def out (a : A) (i : Fin q) (x : P.Assign)  :=
  P.stage.gate ((P.leaf a).sig <| x a false) ((P.leaf a).sig <| x a true) i

/-- Linear combination of outputs. -/
def row [Fintype A] (u : A → 𝓞 K) (i : Fin q) (x : P.Assign)  := ∑ a, u a * P.out a i x

section
variable [Finite A]
theorem typed_proj a b : P.env.Typed (P.angle.side b) fun x => x a b :=
  fun _ _ h => h a b le_rfl
theorem typed_sig a b i : P.env.Typed (P.angle.side b) <| P.sig a b i :=
  (P.typed_proj ..).post fun x => (P.leaf a).sig x i
theorem typed {Y } (f : P.Assign → Y) : P.env.Typed P.angle.all f :=
  fun _ _ h => congrArg f <| funext fun a => funext fun b => h a b <| P.angle.side_le b
end

theorem typed_row [Fintype A] u i : P.env.Typed P.angle.all <| P.row u i :=
  P.typed _

section
variable [NumberField K] [Fintype A]
def markerWin (a : A) (s : Slot K) (b : Bool) (i : Fin q)  :=
  Win.marker _ (fun x => s.σ⁻¹ • P.sig ..)
    <| (P.typed_sig a b i).post _

/-- Mark one slot on both leaves. -/
def marker (a : A) (s : Slot K) (h : ℝ)  :=
  ∑ b , ∑ i , Test.win (P.markerWin a s b i) (P.angle.leaf s.band) h

/-- Mark slots on the packet leaves. -/
def markers (s : A → Multiset (Slot K)) (h : ℝ)  :=
  ∑ a, ((s a).map fun z => P.marker a z h).sum
def rowTap (u : A → 𝓞 K) (i : Fin q) (m : ℕ) : Tap K P.env :=
  .mk P.angle.cut _ (P.typed_row u i) m

/-- Tap all batch coordinates of the row, exactly or modulo `m`. -/
def tap (u : A → 𝓞 K) (h : ℝ) (m  := 0)  := ∑ i, Test.tap (P.rowTap u i m) h

/-- Array of taps after taking linear combinations. -/
def taps (B : Matrix A A <| 𝓞 K) (h : A → ℝ) (m  := 0)  := ∑ a, P.tap (B a) (h a) m
end
end Packet
end OAI.NumberTheory.Beal
