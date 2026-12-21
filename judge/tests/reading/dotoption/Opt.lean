import Mathlib.Tactic.NormNum

theorem t1 : (List.range 300).sum = 44850 := by
  .set_option maxRecDepth 100000 in
  decide

theorem t2 : 2 ^ 7000 % 7 = 2 := by
  .set_option exponentiation.threshold 10000 in
  .set_option synthInstance.maxHeartbeats 0 in
  decide
