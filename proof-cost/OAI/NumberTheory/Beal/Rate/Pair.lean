module -- Revised for ShortFLT9, adapted from OpenAI.

import Mathlib.Algebra.Order.Floor.Semifield
public import OAI.NumberTheory.Beal.Rate.Upper

/-! Internal interval arithmetic lemmas for the rates tactic. -/

@[expose] public section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Lower and upper bounds, lower encoded by bounding the negative. -/
structure Box where
  l : U
  u : U
  deriving BEq, Repr, Inhabited

namespace Box

def any : Box := ⟨.any, .any⟩
def rung (i : ℤ) : Box := ⟨.neg i, .pos i⟩
def home (k : ℤ) := rung (k * res)
def zero : Box := ⟨.zero, .zero⟩
def one : Box := rung 0

def nn : Box := ⟨.zero, .any⟩

def inter (a b : Box) : Box := ⟨a.l.min b.l, a.u.min b.u⟩
def above (a : Box) : Box := ⟨a.l, .any⟩
def below (a : Box) : Box := ⟨.any, a.u⟩

def le (a b : Box) : Bool := a.u.nonpos b.l
def lt (a b : Box) : Bool := (a.u.add b.l).negative

def neg (a : Box) : Box := ⟨a.u, a.l⟩
def add (a b : Box) : Box := ⟨a.l.add b.l, a.u.add b.u⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box := ⟨U.mul a.l a.u b.u b.l, U.mul a.l a.u b.l b.u⟩
def inv (a : Box) : Box := ⟨U.inv a.u a.l, U.inv a.l a.u⟩
def div (a b : Box) : Box := mul a (inv b)

def max (a b : Box) : Box := ⟨a.l.min b.l, a.u.max b.u⟩
def abs (a : Box) : Box := (a.max a.neg).inter nn
def sq (a : Box) : Box := (a.mul a).inter nn

end Box

/-- Denotation. -/
def Fits (s : Rate) (x : ℝ) (a : Box) : Prop := a.l.B s (-x) ∧ a.u.B s x

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

theorem any (x) : Fits s x .any := ⟨trivial, trivial⟩
theorem zero : Fits s 0 .zero := ⟨(neg_zero (G := ℝ)).le, le_rfl⟩

theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..

theorem nn (x) (h : 0 ≤ x) : Fits s x .nn := ⟨neg_nonpos.mpr h, trivial⟩

variable {s}

theorem inter {x a b} (ha : Fits s x a) (hb : Fits s x b) : Fits s x (a.inter b) :=
  ⟨ha.1.min_same hb.1, ha.2.min_same hb.2⟩

theorem above {x y a} (hx : Fits s x a) (h : x ≤ y) : Fits s y a.above :=
  ⟨hx.1.mono (neg_le_neg h), trivial⟩

theorem below {x y a} (hy : Fits s y a) (h : x ≤ y) : Fits s x a.below := ⟨trivial, hy.2.mono h⟩

theorem le {x y a b} (hx : Fits s x a) (hy : Fits s y b) (h : a.le b) : x ≤ y := hx.2.nonpos hy.1 h

theorem lt {x y a b} (hx : Fits s x a) (hy : Fits s y b) (h : a.lt b) : x < y :=
  sub_neg.mp ((hx.2.add hy.1).negative h)

theorem neg {x a} (hx : Fits s x a) : Fits s (-x) a.neg := ⟨by rw [neg_neg]; exact hx.2, hx.1⟩

theorem add {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x+y) (a.add b) :=
  ⟨by rw [neg_add]; exact hx.1.add hy.1, hx.2.add hy.2⟩

theorem sub {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x-y) (a.sub b) := hx.add hy.neg

theorem mul {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x*y) (a.mul b) :=
  ⟨by rw [← mul_neg]; exact U.mul_B hx.1 hx.2 hy.neg.1 hy.neg.2,
   U.mul_B hx.1 hx.2 hy.1 hy.2⟩

theorem inv {x a} (hx : Fits s x a) : Fits s x⁻¹ a.inv :=
  ⟨by rw [← inv_neg]; exact U.inv_B hx.neg.1 hx.neg.2,
   U.inv_B hx.1 hx.2⟩

theorem div {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (x/y) (a.div b) := hx.mul hy.inv

theorem max {x y a b} (hx : Fits s x a) (hy : Fits s y b) : Fits s (max x y) (a.max b) := by
  refine ⟨(hx.1.mono (neg_le_neg (le_max_left x y))).min_same
    (hy.1.mono (neg_le_neg (le_max_right ..))), ?_⟩
  rcases max_choice x y with h|h
  · rw [h]; exact hx.2.max_left
  · rw [h]; exact hy.2.max_right

theorem abs {x a} (hx : Fits s x a) : Fits s |x| a.abs :=
  (hx.max hx.neg).inter (nn _ _ (abs_nonneg x))

theorem sq {x a} (hx : Fits s x a) : Fits s (x^2) a.sq :=
  inter (by rw [pow_two]; exact hx.mul hx) (nn _ _ (sq_nonneg x))

theorem abs_back {x a} (hx : Fits s |x| a) : Fits s x ⟨a.u, a.u⟩ :=
  ⟨hx.2.mono (neg_le_abs _), hx.2.mono (le_abs_self _)⟩

end Fits

namespace Box

/-- Box for literals up to this scale. -/
def tiny : Box := ⟨.neg 0, .pos 1⟩

def lit (n : ℕ) : Box :=
  if n == 0 then .zero
  else if n == 1 then .one
  else if n ≤ 1000000000000000000000000000000 then tiny
  else ⟨.neg 0, .any⟩

end Box

namespace Fits

/-- a real cast for concise kernel expressions. -/
noncomputable def cast (n : ℕ) : ℝ := n

theorem natNN (s : Rate) (k : ℕ) : Fits s k .nn := nn _ _ (Nat.cast_nonneg _)

theorem lit (s : Rate) (n : ℕ) : Fits s n (Box.lit n) := by
  simp only [Box.lit, beq_iff_eq]
  split_ifs with h₀ h₁ h <;> simp
    [Fits, Box.zero, Box.one, Box.rung, Box.tiny, U.B, L_zero] <;> try grind
  have hn : (n : ℝ) ≤ 10^30 := by exact_mod_cast (show n ≤ 10^30 from h)
  have := hn.trans (L_one_big s)
  grind

theorem home (s : Rate) (k : ℤ) : Fits s (s.r k) (.home k) := by
  rw [L_rate s k]
  exact rung ..

theorem viaN {s t : Rate} {k : ℕ} {a} (h : Fits s (t.r k) a) : Fits s (t.n k) a := by
  rwa [Rate.cast_n]

end Fits

namespace Helper

theorem nToLe (x y : ℕ) (h : x ≤ y) : (x:ℝ) ≤ y := Nat.cast_le.mpr h
theorem nOfLt (x y : ℕ) (h : (x:ℝ) < y) : x < y := Nat.cast_lt.mp h
theorem toLe (x y : ℝ) (h : x < y) : x ≤ y := h.le
theorem eqToLe (x y : ℝ) (h : x = y) : x ≤ y := h.le
theorem eqToGe (x y : ℝ) (h : x = y) : y ≤ x := h.ge

end Helper
end OAI.NumberTheory.Beal.Rate.Ladder
