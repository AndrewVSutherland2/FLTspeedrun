import Mathlib.Tactic.Sat.FromLRAT
theorem foo : ∀ (a b : Prop), (¬a ∧ ¬b ∨ a ∧ ¬b) ∨ ¬a ∧ b ∨ a ∧ b := from_lrat
  "p cnf 2 4  1 2 0  -1 2 0  1 -2 0  -1 -2 0"
  "5 -2 0 4 3 0  5 d 3 4 0  6 1 0 5 1 0  6 d 1 0  7 0 5 2 6 0"
theorem foo2 : ∀ (a : Prop), a ∨ ¬ a := from_lrat (include_str "../x.cnf") (include_str "../x.lrat")
