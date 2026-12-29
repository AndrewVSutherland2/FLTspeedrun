import Mathlib.Data.Nat.Basic
def f (x : String) : ℕ := x.length
theorem foo : f"--" = f "--" := rfl
