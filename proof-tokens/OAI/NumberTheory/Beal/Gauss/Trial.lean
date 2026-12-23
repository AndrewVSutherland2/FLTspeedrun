-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.AtSite
import OAI.NumberTheory.Beal.Cone.Environment
import OAI.NumberTheory.Beal.Gauss.Sign
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
structure Trial A «ν» «X» [Field A] where
  env : Env «X»
  tap : View Plane «X»
  «S» : Type
  idx : «S» → Type
  [finS : Fintype «S»] [finIdx : Q s Finite <| idx s]
  site : «S» → Plane
  coeff : Q s idx s → «X» → MvPolynomial «ν» A
  sep : R x y (Q a tap.rel a x y) → x = y
  unit : Q s E «k» Q x coeff s «k» x = 1
  integral : ∀ s «k» x, coeff s «k» x ∈ intPoly ..

namespace Trial
attribute [instance] finS finIdx
variable {A «B» K «ν» «X» : Type} [Field A] [Field «B»] [Field K]
variable («T» : Trial A «ν» «X»)
instance (s ) : Nonempty <| T.idx s := T.unit s |>.nonempty
def scale (g : ℝ)  :=
  { «T» with
    site := (g • T.site ·)
    tap := T.tap.map (g • ·)
    sep := names x y h T.sep x y (h _ · rfl) }

def dim  := Real.log F Nat.card «X» + S s Real.log w Nat.card T.idx s

/-- An archimedean bound on geometric mean over assignments and sign copies,
uniform on a torus; can vary with embedding of the base field. -/
def Arch [Fintype «X»] (i : K →+* A) (radius : (K →+* ℂ) → «ν» → ℝ) («M» : (K →+* ℂ) → ℝ)
    {«J» : Type} [Fintype «J»] (sign : «J» → «ν» → Bool)  :=
  ∀ (σ : A →+* ℂ) (z : «ν» → ℂ),
    (Q v ‖z v‖ = Real.exp G radius F σ.comp i v) →
    ∃ b : «J» → «X» → ℝ,
      (∀ j x («k» : Q s T.idx s),
        ∏ s, ‖MvPolynomial.eval₂Hom σ
          (ν v if sign j v then -z v else z v) <| T.coeff s F «k» s x‖ ≤ Real.exp G b j x) ∧
      𝔼 j, 𝔼 x, b j x ≤ «M» F σ.comp i

variable [Finite «ν»] (a : Arena A «B») (p : PriceAt «B») («w» s)
def leg : Leg p.lab «X» :=
  by
  apply Leg.span _ μ «k» x a.eval «w» <| T.coeff s «k» x
  obtain ⟨«k»,hk⟩ := T.unit s
  apply Submodule.subset_span
  use «k», funext ν x by dsimp only; rw [hk, map_one]; rfl

theorem gen_leg : T.leg a p «w» s |>.Gen μ «k» x a.eval «w» <| T.coeff s «k» x := rfl
