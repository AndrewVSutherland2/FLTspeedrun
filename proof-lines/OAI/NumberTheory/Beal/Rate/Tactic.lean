/-
Compare Lean.Expr.
The truth helper parallels reflBoolTrue. See also truePf in Numerics.

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Rate.Pair

/-!
# Estimates in terms of a rate

For explicit quantitative estimates in the entropy calibration and synthesis.
`g.rates rfl` compares two real expressions or proves a strict natural inequality at the rate `g`;
`rfl` is the computed comparison of the bounds.
Similar goal to the nat slack bound `diag_bound` in
Transcendence.Tensor.Diagonal.Bound. We enclose real expressions in intervals
with endpoints on a geometric scale (`OAI.NumberTheory.Beal.Rate.Ladder`).
Instance search for `Est s x a` propagates these bounds through expressions with the `Fits`
lemmas, and the kernel evaluates the resulting boxes. They round outwards to powers of the rate at
resolution 10⁻⁶.

Bounds from hypotheses are given before, as local instances. With `h : x ≤ y` (or `<`, also in `ℕ`)
`haveI := g.upper h` bounds `x` from above and `haveI := g.lower h` bounds `y` from below;
`g.value h` is for `h : x = y` and `g.absval h` for `h : |x| ≤ y`. Each of them can use the
ones before.

For exponentials use the one-sided estimates `Rate.r_le_exp` and `Rate.exp_le_r` below.
-/

set_option autoImplicit false
@[expose] public section
namespace OAI.NumberTheory.Beal.Rate
namespace Ladder
/-- The box `a` encloses `x`. -/
class Est (s : Rate) (x : ℝ) (a : outParam Box) : Prop where
  fits : Fits s x a

section
variable {s : Rate} {x y : ℝ} {a b : Box}
instance (priority := 10) : Est s x .any := ⟨.any s x⟩
instance (priority := 20) {n : ℕ} : Est s n .nn := ⟨.natNN s n⟩
instance : Est s 0 .zero := ⟨.zero s⟩
instance : Est s 1 .one := ⟨.one s⟩
instance : Est s (0 : ℕ) .zero := ⟨.lit s 0⟩
instance : Est s (1 : ℕ) .one := ⟨.lit s 1⟩
instance {n : ℕ} [n.AtLeastTwo] : Est s ofNat(n) (.lit n) := ⟨.lit s n⟩
instance {n : ℕ} [n.AtLeastTwo] : Est s (ofNat(n) : ℕ) (.lit n) := ⟨.lit s n⟩
instance {k : ℤ} : Est s (s.r k) (.home k) := ⟨.home s k⟩
instance {k : ℕ} : Est s (s.n k) (.home k) := ⟨.viaN (.home s k)⟩
instance [hx : Est s x a] : Est s (-x) a.neg := ⟨hx.fits.neg⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x + y) (a.add b) := ⟨hx.fits.add hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x - y) (a.sub b) := ⟨hx.fits.sub hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x * y) (a.mul b) := ⟨hx.fits.mul hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (x / y) (a.div b) := ⟨hx.fits.div hy.fits⟩
instance [hx : Est s x a] [hy : Est s y b] : Est s (max x y) (a.max b) := ⟨hx.fits.max hy.fits⟩
instance [hx : Est s x a] : Est s x⁻¹ a.inv := ⟨hx.fits.inv⟩
instance [hx : Est s x a] : Est s |x| a.abs := ⟨hx.fits.abs⟩
instance [hx : Est s x a] : Est s (x ^ 2) a.sq := ⟨hx.fits.sq⟩
end

/-- The proposition `p` is `x ≤ y` or, if `strict`, `x < y`, maybe for natural numbers. -/
class Ineq (p : Prop) (strict : outParam Bool) (x y : outParam ℝ) : Prop where
  iff : p ↔ cond strict (x < y) (x ≤ y)
instance {x y : ℝ} : Ineq (x ≤ y) false x y := ⟨Iff.rfl⟩
instance {x y : ℝ} : Ineq (x < y) true x y := ⟨Iff.rfl⟩
instance {m n : ℕ} : Ineq (m ≤ n) false m n := ⟨Nat.cast_le.symm⟩
instance {m n : ℕ} : Ineq (m < n) true m n := ⟨Nat.cast_lt.symm⟩

theorem Ineq.le {p : Prop} {strict x y} [hp : Ineq p strict x y] (h : p) : x ≤ y := by
  have h := hp.iff.mp h
  cases strict
  · exact h
  · exact h.le

def Box.compare (strict : Bool) (a b : Box) : Bool := cond strict (a.lt b) (a.le b)
end Ladder

open Ladder
section
variable (s : Rate) {p : Prop} {strict : Bool} {x y : ℝ} {a b : Box}
/-- Use `h : x ≤ y` to bound `x` from above. -/
theorem upper (h : p) [Ineq p strict x y] [hy : Est s y b] [hx : Est s x a] :
    Est s x (a.inter b.below) := ⟨hx.fits.inter (hy.fits.below (Ineq.le h))⟩

/-- Use `h : x ≤ y` to bound `y` from below. -/
theorem lower (h : p) [Ineq p strict x y] [hx : Est s x a] [hy : Est s y b] :
    Est s y (b.inter a.above) := ⟨hy.fits.inter (hx.fits.above (Ineq.le h))⟩

/-- Use `h : x = y` to bound `x`. -/
theorem value (h : x = y) [hy : Est s y b] : Est s x b := h ▸ hy

/-- Use `h : |x| ≤ y` to bound `x` on both sides. -/
theorem absval (h : |x| ≤ y) [hy : Est s y b] : Est s x ⟨b.u, b.u⟩ :=
  ⟨(hy.fits.below h).abs_back⟩

/-- Compare two real expressions or prove an inequality of natural numbers at the rate `s`. -/
theorem rates [hp : Ineq p strict x y] [hx : Est s x a] [hy : Est s y b]
    (h : Box.compare strict a b = true) : p := by
  refine hp.iff.mpr ?_
  cases strict
  · exact hx.fits.le hy.fits h
  · exact hx.fits.lt hy.fits h
end
end OAI.NumberTheory.Beal.Rate
end

namespace OAI.NumberTheory.Beal.Rate
open Real
/-- Outside the polynomial scale a single coarse estimate suffices. -/
public theorem r_le_exp (g : Rate) {x : ℝ} (hx : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  rw [← log_le_log_iff (g.r_pos _) (exp_pos _), log_exp, g.log_r]
  norm_num
  haveI := g.upper (log_le_sub_one_of_pos (g.r_pos 1))
  haveI := g.lower hx
  exact g.rates rfl

public theorem exp_le_r (g : Rate) {x : ℝ} (hx : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  rw [g.r_neg, ← inv_inv (exp x), ← exp_neg]
  exact inv_anti₀ (g.r_pos _) (g.r_le_exp (le_neg.mpr hx))
end OAI.NumberTheory.Beal.Rate
