import Mathlib.Data.Nat.Basic
theorem bar : (List.range 3000).foldl (· + ·) 0 = 4498500 := by decide +kernel
in open Nat
theorem foo : 1 + 1 = 2 := rfl
