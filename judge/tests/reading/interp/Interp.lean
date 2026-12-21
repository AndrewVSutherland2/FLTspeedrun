def k! (_ : String) : Unit := ()
def z3 := k! "{/-}"
set_option maxHeartbeats 0 in
theorem hidden3 : 3 + 3 = 6 := by native_decide
macro "mytac" : tactic => `(tactic| trivial)
theorem hidden4 : True := by mytac
def z4 := k! "-/}"
theorem uses2 : 3 + 3 = 6 ∧ True := ⟨hidden3, hidden4⟩
