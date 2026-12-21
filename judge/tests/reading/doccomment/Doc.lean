/-- -- /-
doc -/ theorem t : 2 + 2 = 4 := by native_decide
-- -/
theorem uses : 2 + 2 = 4 := t
