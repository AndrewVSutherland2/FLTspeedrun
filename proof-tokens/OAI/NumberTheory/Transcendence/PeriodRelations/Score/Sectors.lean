-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Sector decomposition of tensor powers

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

The multiplicative use is in `Beal.Gauss.Diagonal`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor
open scoped Classical
variable {«S» «X»}
section
variable (L : Layout «S» «X»)
/-- Alphabet on which we count occurrences: site and local leg index. -/
abbrev Keys := Σ a : L.supp, L.Leg a.1
noncomputable instance [Finite «X»] (L : Layout «S» «X») : Fintype <| Keys L := by
  haveI : Finite L.supp := L.finite_supp
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector n := Keys L → Fin u n
end

variable {n}
/-- Fine sector decomposition by local types. -/
def sect (L : Layout «S» «X») (x : Fin n → «X») : Sector L n :=
  ν «k» wordType (L.coord «k».1.1 <| x ·) «k».2

variable {L : Layout «S» «X»}

variable [Finite «X»]
def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → «X») : K :=
  if sect L x = q then 1 else 0
theorem mask_pure K [CommMonoidWithZero K] (q : Sector L n) : L.pow n |>.Pure <| mask K q :=
  Layout.pure_eq (Layout.local_pi ν «k» (by
    intro x y h
    unfold sect
    beta_reduce
    rw [funext (L.at_coord _ _ _ <| h ·)] :
        L.pow n |>.At «k».1.1 (sect L · «k»)).local_atom) <| L.pow n |>.local_const _ q

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty «X»] (q : Sector L n)  := Function.invFun F sect L q

section
variable {K} [CommSemiring K]
/-- Sector of a power. -/
def piece (q : Sector L n) «T» := tpow «T» n * mask K q
theorem sum_piece (L : Layout «S» «X») («T» : «X» → K) n :
    ∑ q : Sector L n, piece q «T» = tpow «T» n := by
  ext
  simp [piece,mask]
