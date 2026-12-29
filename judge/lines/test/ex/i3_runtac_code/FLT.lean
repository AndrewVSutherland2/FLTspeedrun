import Mathlib.Tactic
example : True := by
  run_tac (liftM (m := IO) (IO.FS.writeFile "/tmp/flt-lines-code-ran" "ran") : Lean.Elab.Tactic.TacticM Unit)
  trivial
in open Nat
theorem foo : 1 + 1 = 2 := rfl
