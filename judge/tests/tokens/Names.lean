namespace Fixture

variable {α : Type*} [LinearOrder α]

theorem «weird name» : True := trivial

theorem uses (a b : α) (h : a ≤ b) : min a b = a := min_eq_left h

theorem proj (h : 0 < 1 ∧ 1 < 2) : 0 < 2 := lt_trans h.1 h.2

theorem dot (h : (0 : ℕ) < 1) : (0 : ℕ) ≠ 1 := h.ne

def f : ℕ ⊕ ℕ := .inl 0

theorem root : _root_.True := (trivial).elim |> fun _ => trivial

end Fixture
