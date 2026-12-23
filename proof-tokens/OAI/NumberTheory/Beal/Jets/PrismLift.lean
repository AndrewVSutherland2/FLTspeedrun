import OAI.NumberTheory.Beal.Jets.Prism
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
/-- Valuation ring of ℂ_[p], with membership defined using the norm. -/
abbrev OC («p» : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[«p»]

variable {«p» «K»} [Field «K»] [NumberField «K»]
structure Prism.Lifts («P» : Prism «p» «K»)  where
  lift m {A «B» : Type} [CommRing A] [CommRing «B»]
    (hp : T p.val «B» = 0) (c : OC «p» →+* «B») (o : 𝓞 «K» →+* A) (f : WittVector .. →+* A) :
    ∃ φ : P.R →+* A, (Q x φ F P.of x = o x) ∧
      Q x P.isTeich x → E z φ x = f G WittVector.teichmuller «p» F c z ∧
        Q σ P.ev (0, σ) x = z ^ p.val ^ m

  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent T p.val A) (f g : P.R →+* A)
    : (Q x f F P.of x = g F P.of x) → (Q x P.isTeich x → f x = g x) → f = g

def Prisms «K» [Field «K»] [NumberField «K»]  := Q «p» ∃ «P» : Prism «p» «K», P.Lifts
