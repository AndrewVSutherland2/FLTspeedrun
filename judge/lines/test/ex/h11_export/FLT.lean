import Mathlib.Data.Nat.Basic
namespace NS
export Nat (add)
end NS
open NS
theorem foo : NS.add 1 1 = 2 := rfl
