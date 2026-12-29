import Mathlib.NumberTheory.Dioph
/-! module doc -/
-- comment
namespace X
open Dioph Nat
/-- doc "string -- in doc -/
@[deprecated "use -- /- foo" (since := "2026-12-28")]
theorem bar (f : ℕ → ℕ) (s : Set ℕ) : f '' s = f '' s := /- block /- nested -/ -/ rfl -- end
theorem foo : 1 = 1 := rfl
end X
