-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
import FLT.Terms

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial
variable {σ «R»} [CommSemiring «R»]
/-- Extract a coefficient with the exponent before the polynomial. -/
abbrev coeff (m : σ →₀ ℕ) (p : MvPolynomial σ «R»)  := AddMonoidAlgebra.coeff p m
