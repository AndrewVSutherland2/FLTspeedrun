import Mathlib
/-!
# Reading the source-token proof

This module is the key to the short notation used in the other files. Each line
below gives its complete expansion as an ordinary Lean term. No tactics are
defined here. Quoted identifiers such as `«X»` are ordinary names, distinguished
from letters that are now notation. Names in `ΣK` pairs are file-local notation.

For example, `Q x Z f x` means `∀ x, 0 ≤ f x`, and `h F f x` means `h (f x)`.
The final operand of a binder extends to the end of its body. Function, tuple
and arithmetic forms instead take arguments at application precedence.
-/


-- Functions of one, two and three arguments, and constant functions. Writing constant functions of
-- several arguments as `k k x`, and leaving short-lived `have` and `let`
-- unnamed, follow Deicyde's PR 36.
notation:max "ν" xa:arg xb:0 => fun xa => xb
notation:max "μ" xa:arg xb:arg xc:0 => fun xa xb => xc
notation:max "names" xa:arg xb:arg xc:arg xd:0 => fun xa xb xc => xd
notation:max "k" xa:0 => fun _ => xa

-- Quantifiers, eventual statements, and sums.
notation:max "Q" xa:arg xb:0 => ∀ xa, xb
notation:max "R" xa:arg xb:arg xc:0 => ∀ xa xb, xc
notation:max "E" xa:arg xb:0 => ∃ xa, xb
notation:max "tail" xa:arg xb:arg xc:0 => ∀ᶠ xa in xb, xc
notation:max "J" "Local" xa:arg xb:arg xc:0 => ∀ xa ∈ xb, xc
notation:max "S" xa:arg xb:67 => ∑ xa, xb
notation:max "J" "S" xa:arg xb:arg xc:67 => ∑ xa ∈ xb, xc

-- Applications, field projections and nested application.
notation:max "F" xa:arg xb:arg => xa xb
notation:max "G" xa:arg xb:arg xc:arg => xa xb xc
notation:max "W" xa:arg xb:arg xc:arg xd:arg => xa xb xc xd
notation:max "V" xa:arg xb:arg xc:arg => (xa xb).xc
notation:max "X" xa:arg xb:arg xc:arg xd:arg => (xa xb xc).xd
notation:max "w" xa:arg xb:arg xc:arg => xa (xb xc)

-- Two arguments left to inference: `P f h` means `f _ _ h` (Deicyde's PR 36).
notation:max "P" xa:arg => xa _ _

-- Method call and application whose last argument runs on: `h K trans g x` means `h.trans (g x)`,
-- and `f a p g x + y` means `f a (g (x + y))`.
notation:67 xa:67 "K" xb:arg xc:0 => (xa).xb xc
notation:max "p" xa:arg xb:0 => xa xb

-- Anonymous constructors.
notation:max "mk" xa:arg xb:0 => ⟨xa, xb⟩
notation:max "receipt" xa:arg xb:arg xc:0 => ⟨xa, xb, xc⟩

-- Arithmetic and sign conditions.
notation:max "B" xa:arg xb:arg => xa + xb
notation:max "M" xa:arg xb:arg => xa * xb
notation:max "C" xa:arg xb:arg => xa - xb
notation:max "OVal" xa:51 => 0 < xa
notation:max "Z" xa:51 => 0 ≤ xa

-- Type ascription, a subgoal placeholder, implicit arguments and special powers.
notation:max "T" xa:arg xb:arg => (xa : xb)
notation:max "J" => ?_
notation:max "Res" xa:arg => xa ..
notation:max "J" "B" xa:arg => 2 ^ xa
notation:max "u" xa:arg => xa + 1
notation:max "J" "C" xa:arg xb:arg => xa / xb

-- Pointwise assumptions on an indexed family: `Each Finite Y` means `∀ i, Finite (Y i)`.
-- The idea is from Deicyde's PR 36, where it is the notation `ΣK i Finite Y`.
abbrev Each {ι α} (xa : α → Sort*) (xb : ι → α) := Q i xa <|xb i

-- Forms with two atoms: `J` followed by another atom is a new notation. This idea, the
-- three moved forms `J S`, `J B`, `J C`, and the meanings of `fee`, `eK`, `cap`, `J OVal`
-- and `J P` below are from Deicyde's PR 43.
notation:max "fee" xa:arg xb:arg => (xa ..).xb
notation:max "eK" xa:arg => xa _
notation:max "cap" xa:0 => fun _ _ => xa
notation:max "J" "OVal" xa:arg xb:0 => ∀ xa, 0 < xa → xb
notation:max "J" "P" xa:arg xb:0 => fun _ _ xa => xb

-- Functions of one variable that end in a projection or an application, constant functions
-- as arguments, negation, the two parts of a pair, and bounded quantifiers.
notation:max "J" "V" xa:arg xb:arg => (xa · |>.xb)
notation:max "J" "w" xa:arg xb:arg => fun xc => xa (xb xc)
notation:max "J" "k" xa:arg => fun _ => xa
notation:max "J" "M" xa:arg => -xa
notation:max "J" "mk" xa:arg xb:arg => (xa xb).1
notation:max "J" "receipt" xa:arg xb:arg => (xa xb).2
notation:max "J" "E" xa:arg xb:0 => ∃ xa, 0 < xa ∧ xb
notation:max "J" "Q" xa:arg xb:arg xc:0 => ∀ xa, xb xa → xc

-- A function that ignores its second argument, one with the first argument left open,
-- composition, powers, and the two parts of a function's value.
notation:max "Local" xa:arg xb:0 => fun xa _ => xb
notation:max "J" "F" xa:arg xb:arg => fun xc => xa xc xb
notation:max "J" "W" xa:arg xb:arg => xa ∘ xb
notation:max "J" "G" xa:arg xb:arg => xa ^ xb
notation:max "J" "T" xa:arg => (xa · |>.1)
notation:max "J" "X" xa:arg => (xa · |>.2)

-- Function types named by their codomain, as in Deicyde's PR 43.
abbrev FnR (α : Sort*) := α → ℝ
abbrev FnN (α : Sort*) := α → ℕ
abbrev FnZ (α : Sort*) := α → ℤ
abbrev TyOn (α : Sort*) := α → Type
abbrev FnB (α : Sort*) := α → Bool
abbrev FnP (α : Sort*) := α → Prop

-- A number field, as one class instead of the pair of a field and `NumberField`.
class abbrev NFld (xa) := Field xa, NumberField xa
