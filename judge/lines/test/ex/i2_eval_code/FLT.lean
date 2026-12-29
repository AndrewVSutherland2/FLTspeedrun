import Mathlib.Data.Nat.Basic
#eval (IO.FS.writeFile "/tmp/flt-lines-code-ran" "ran" : IO Unit)
in open Nat
theorem foo : 1 + 1 = 2 := rfl
