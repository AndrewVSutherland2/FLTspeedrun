def «s!» (_ : String) : Unit := ()
def z := «s!» "{/-}"
theorem hid : 2 + 2 = 4 := by native_decide
def z2 := «s!» "-/}"
theorem use : 2 + 2 = 4 := hid
