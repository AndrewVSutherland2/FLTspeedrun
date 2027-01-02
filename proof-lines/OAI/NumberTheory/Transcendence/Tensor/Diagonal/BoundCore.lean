module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale

/-!
Lemmas for the `diag_bound` tactic. Internal use only.
-/

public section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Inhabited

@[expose]
def dom (a b : G) := decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < horizon ∧ a.t < horizon ∧ a.c ≤ horizon ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < horizon ∧ a.c ≤ horizon ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ horizon ∨
          a.t = b.t ∧ a.c < b.c))))

noncomputable section
variable (s : Scale)
/-- The monomial denoted by a grade. Irreducible, to prevent attempts
to evaluate enormous powers during definitional equality checks. -/
opaque evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  .mk _ fun _ => rfl
def v g := (evalBundle s).val g
theorem v_eq g : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n := (evalBundle s).property g
private theorem jump {x y z i j} : x < z → 0 < y → i < j → x * z^i < y * z^j := by
  intro h hy hij
  have hz := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy

section
variable {x y i j t c : ℕ}
private theorem jumpB (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  simpa only [← s.B_mul, Nat.one_mul] using jump h hy hij

private theorem auxT (ht : t < horizon) (hc : c ≤ horizon) : c * s.T^t < s.B 1 :=
  (Nat.one_mul _ ▸ jump (hc.trans_lt s.horizon_lt_T) Nat.zero_lt_one
    (ht.trans_le s.far_large)).trans s.T_small
end

private theorem auxN {t c b} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N :=
  (Nat.one_mul _ ▸ jumpB s (auxT s ht hc) Nat.zero_lt_one (hb.trans_le s.far_large)).trans
    s.B_far_lt_N

theorem lt_of_dom a b (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · simpa only [hac, Nat.zero_mul] using Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  simpa only [ht] using Nat.mul_lt_mul_of_pos_right hc hbt

theorem v_lit c : c = v s (.mk 0 0 0 c) := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s (.mk 0 0 1 1) := by simp [v_eq, s.B_zero]
theorem v_B b : s.B b = v s (.mk 0 b 0 1) := by simp [v_eq]

@[expose] def G.mul (a b : G) : G := ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩
theorem v_mul a b : v s (a.mul b) = v s a * v s b := by
  grind [v_eq, G.mul, s.B_add]

@[expose] def G.pow : G → ℕ → G := fun a k => ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩
theorem v_pow a k : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]

@[expose] def G.coef : G → ℕ → G := fun a c => .mk a.n a.b a.t c
section
variable (a : G) (p q : ℕ) (up : Bool) (x y z)
theorem v_add : v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]

@[expose] def R (up : Bool) (x y : ℕ) := cond up (x ≤ y) (y ≤ x)
theorem R_of_eq up x y (h : x = y) : R up x y :=
  match up with | false => h.symm.le | true => h.le

theorem R_trans (h : R up x y) (h' : R up y z) : R up x z :=
  match up with | false => h'.trans h | true => h.trans h'
end

section
variable (up : Bool) (x y : ℕ) (a b : G)
theorem R_mul (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) :=
  v_mul s a b ▸ match up with | false => Nat.mul_le_mul h h' | true => Nat.mul_le_mul h h'

theorem R_pow up x k a (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) :=
  v_pow s a k ▸ match up with | false => Nat.pow_le_pow_left h _ | true => Nat.pow_le_pow_left h _

theorem L_pow (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos Nat.zero_lt_two
  exact match up with
    | false => (Nat.pow_le_pow_right pos h').trans (Nat.pow_le_pow_left h _)
    | true => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right pos h')
end

/-- Upper log estimate for a sum, with a common grade bound for both summands. -/
theorem L_add x y p : x ≤ 2^p → y ≤ 2^p → x+y ≤ 2^(p+1) := by omega
theorem L_N : s.N = 2^ v s (.mk 0 1000000 0 1) := by
  rw [← v_B]
  rfl

theorem L_T : s.T ≤ 2^ v s (.mk 0 0 1 1) := by
  simpa only [← v_T] using Nat.le_of_lt Nat.lt_two_pow_self

theorem L_lit x : x ≤ 2^ v s (.mk 0 0 0 x) := by
  simpa only [← v_lit] using Nat.lt_two_pow_self.le

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
