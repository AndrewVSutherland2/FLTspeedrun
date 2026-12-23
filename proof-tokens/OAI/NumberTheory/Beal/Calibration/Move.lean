-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral
noncomputable section
open  NumberField Real
namespace OAI.NumberTheory.Beal.Calibration
/-- Positions for graph rows. The two extra rows of L are zero. -/
abbrev XCoord m := Fin m ⊕ Fin 2
abbrev Coord m := XCoord m ⊕ Fin 2
abbrev Letter m := Coord m ⊕ Coord m

variable {«K»} [Field «K»] [NumberField «K»] {m}
/-- An action on a single factor. -/
structure Act («K» : Type) [Field «K»] m where
  mat : Matrix F Letter m F Letter m <| 𝓞 «K»
  h : Letter m → ℝ

namespace Act
/-- Z letters are shorter than X letters (w = −2 log D). -/
def logScale («w» : ℝ) : Letter m → ℝ := Sum.elim (k 0) k «w»

/-- Certificate for GS lengths of the rows after column scaling. -/
structure Vol (a : Act «K» m) «w» where
  len : («K» →+* ℂ) → Letter m → ℝ
  lo : («K» →+* ℂ) → Matrix _ _ ℂ
  rank : Letter m → ℕ
  diag : R σ i lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : R σ i S j ‖(lo σ * a.mat.map (σ ·)) i j‖^2 * exp M 2 G logScale «w» j
      ≤ exp M 2 G len σ i
  total : Q σ S i len σ i = ∑ j : Letter m, logScale «w» j

def Vol.pred {a : Act «K» m} {«w» } (v : a.Vol «w»)  := S i a.h i * S σ v.len σ i
def idle : Act «K» m where
  mat := 1
  h _ := 0

def xOnly («M»: Matrix F Coord m F Coord m <| 𝓞 «K») (h: Coord m → ℝ): Act «K» m :=
    ⟨.fromBlocks «M» 0 0
  1,
    Sum.elim h k 0⟩
end Act

open Spectral OAI.NumberTheory.Transcendence.Arith
variable (s : Input «K»)
/-- Cipher change of basis; last two rows are y. -/
def cipher : Matrix F Coord s.m F Coord s.m <| 𝓞 «K» := .fromBlocks 1 (-s.L) 0 1

/-- As cipher, incorporating the flag basis. -/
def cipherFlag (v : FinPlace «K») : Matrix F Coord s.m F Coord s.m <| 𝓞 «K» :=
  .fromBlocks 1 (-s.L) 0 <| s.flag v |>.mat.map (·)

variable (U t )
/-- Depth increments at a uniform flag depth. -/
def pureH : Coord s.m → ℝ := Sum.elim (k U) k t

/-- Depth increments with flag variation. -/
def flagH (v : FinPlace «K») : Coord s.m → ℝ :=
  Sum.elim (k U) ![t + V s.flag v «w» / 2, t - V s.flag v «w» / 2]
def Act.pure : Act «K» s.m := .xOnly F cipher s <| pureH s U t
def Act.mix (v : FinPlace «K») : Act «K» s.m := ⟨.fromBlocks G cipherFlag s v G cipherFlag s v
  0 1,
    Sum.elim (flagH s U t v) k 0⟩
