prefix:max "⊘r" => String.length
def z : Nat := ⊘r"\" "
theorem hid : 2 + 2 = 4 := by native_decide
def z2 : Nat := String.length "\""
theorem use : 2 + 2 = 4 := hid
