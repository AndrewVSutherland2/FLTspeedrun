module -- Revised for ShortFLT9, adapted from OpenAI.
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Algebra.FiniteSupport.Basic
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
section
scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Shape
/-- Fourth roots used in the square construction. -/
def Root {K : Type*} [Field K] (w : K) : Prop := w^2 = -1
def row {K : Type*} [Field K] (w z : K) : Fin 2 → K := ![1 - z, w + w*z]

/-- Log norm of a flag for the two signs of z². -/
def weightLog (short : Bool) : ℝ := if short then 0 else Real.log 2 / 2
end Shape
end

section
open Real
abbrev Qbar := AlgebraicClosure ℚ
def primeSum (g : Nat.Primes → ℝ) : ℝ := ∑ᶠ p : Nat.Primes, g p * log p.val

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.65. -/
def budget (q : ℝ) : ℝ := 2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.65
abbrev LocalPred := (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

open Shape
/-- A pair of conjugate local tests on the primitive rational ratio X/Y. -/
def Global (Local : LocalPred) : Prop :=
  ∀ (X Y : ℤ) (q A : ℝ) (g : Nat.Primes → ℝ),
    Y ≠ 0 → X ≠ Y → 1 < q → q ≤ 2 → g.HasFiniteSupport →
    log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A →
    (∀ (p : Nat.Primes), max ‖(X : PadicAlgCl p.val)‖ ‖(Y : PadicAlgCl p.val)‖ = 1 ∧
      ∀ r : PadicAlgCl p.val, r^2 = X / Y →
        ∃ a b, Local p q r a ∧ Local p q (-r) b ∧ 2 * g p ≤ a + b) →
    9 ≤ A → primeSum g ≤ A + log 2 + max 0 (log 4.001 + budget q)
end

/-! Convenience lemmas for prime sums and valuations. -/

open Real Function
structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

namespace HasPrimeSum
variable {f g : Nat.Primes → ℝ} {x y : ℝ}
lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  refine ⟨h.fin.sub k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, sub_mul]
  exact finsum_sub_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) : HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma factorization (n : ℕ) : HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa [Nat.prime_two.factorization, Finsupp.single_apply, eq_comm] using factorization 2
end HasPrimeSum
end OAI.NumberTheory.Beal.Cyclic
