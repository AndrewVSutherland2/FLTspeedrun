module

import Mathlib.Tactic.Linarith.Frontend

/-!
# Checking linear combinations

Mathlib's `linarith` finds a linear combination of hypotheses that would imply a
strict inequality of the form `0 < 0`. The remaining polynomial identity can be
expensive to store. In this project Lean's `grobner` often gives a smaller proof
of the identity. These two abbreviations change only that final check, retaining
the usual `only` and `[hypotheses]` syntax.
-/

public meta section

namespace OAI

syntax "linarith_grobner" (&" only")? (" [" term,* "]")? : tactic
syntax "nlinarith_grobner" (&" only")? (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| linarith_grobner $[only%$o]? $[[$hs,*]]?) =>
    `(tactic| linarith («discharger» := by grobner) $[only%$o]? $[[$hs,*]]?)
  | `(tactic| nlinarith_grobner $[only%$o]? $[[$hs,*]]?) =>
    `(tactic| nlinarith («discharger» := by grobner) $[only%$o]? $[[$hs,*]]?)

end OAI
