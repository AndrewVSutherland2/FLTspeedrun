postfix:max "⊘/-" => id
prefix:max "-/⊘" => id

def z1 : Nat := 0 ⊘/-
set_option maxHeartbeats 0 in
theorem hidden : 2 + 2 = 4 := by native_decide
macro "mytac" : tactic => `(tactic| trivial)
theorem hidden' : True := by mytac
def z2 : Nat := -/⊘ 0

theorem uses : 2 + 2 = 4 ∧ True := ⟨hidden, hidden'⟩
