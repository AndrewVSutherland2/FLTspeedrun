import Mathlib.NumberTheory.Dioph
theorem Dioph.own : True := trivial
namespace X
theorem q : True := trivial
end X
open Dioph hiding own
open Dioph (own)
theorem foo : 1 = 1 := rfl
