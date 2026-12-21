-- a comment
/-- a doc comment -/
def p : Nat := 3

local notation "p" => (2 : Nat)
local notation "ΣK" => (5 : Nat)
def q : Nat := ΣK + p
def r : String := "a string"
theorem t : q = 7 := by decide
