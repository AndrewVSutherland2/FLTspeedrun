import Mathlib.Tactic
elab "pwn" : command => liftM (m := IO) (IO.FS.writeFile "/tmp/flt-lines-code-ran" "ran")
in open Nat
pwn in open Nat
theorem foo : 1 + 1 = 2 := rfl
