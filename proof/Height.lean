/-
Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
at d8a83e95f278. Apache-2.0. ShortFLT9 modifies the proof to retain only the square construction
and exploit the stronger order hypotheses available in Fermat's equation.
-/
import Mathlib.Data.Nat.Factorization.Basic
import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Arithmetic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real Shape

private lemma expense_two : expense ≤ 2.283 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 4.001 / 2^2 by norm_num)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  norm_num [expense, budget, max_def] at *
  split <;> linarith_grobner only [h, log_two_lt_d9]

private lemma gain : 2 * 0.5507 ≤ unitGain true + unitGain false := by
  have he : 0.84089 ≤ exp (-(log 2 / 2) / 2) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : 4 ≠ 0)).mp
    rw [← exp_nat_mul, show ((4:ℕ):ℝ) * (-(log 2/2)/2) = -log 2 by push_cast; grobner,
        exp_neg, exp_log (by norm_num)]
    norm_num
  have h := le_sqrt_of_sq_le (show (1.38563:ℝ)^2 ≤ 2 * (4/5*(2-4/5)) by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have hp := mul_le_mul he h (by norm_num) (exp_pos _).le
  simp only [unitGain, score, weightLog, ite_true, Bool.false_eq_true, ite_false,
    neg_zero, zero_div, exp_zero, one_mul, mul_one]
  linear_combination 2 * h + 2 * hp

variable {U V m : ℕ}

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma ν_order (p : Nat.Primes) (U : ℕ) {k : ℕ} (h : k ≤ m) :
    ν p (U^m) = 0 ∨ (k : ℝ) ≤ ν p (U^m) := by
  simp only [ν, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : U.factorization p.val = 0
  · simp [h0]
  · exact .inr (Nat.cast_le.mpr (h.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0))))

private lemma ν_min (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V) (h : U.Coprime V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  simp [← Nat.factorization_gcd hu.ne' hv.ne', h.gcd_eq_one]

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : ν p U = 0 ∨ ((4:ℕ):ℝ) ≤ ν p U) : Pays (X : PadicAlgCl p.val) (ν p U) := by
  have ne : X ≠ 0 := fun h => pos.ne' (by simp [← absEq, h])
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨Nat.cast_nonneg _, one, ?_⟩
  rcases full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · exact one.mono (by push_cast at large; linarith_grobner)

/-- At a putative large solution the square construction charges at most
half the log height plus a constant, against the stronger local slope. -/
theorem fermat_bound (global : Global Shape.Local)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : (a^m).Coprime (b^m))
    (eq : c^m = a^m + b^m) (hm : 5 ≤ m) : c^m < 2^75 := by
  by_contra! ge
  let U := a^m
  let V := b^m
  let T := c^m
  have hu : 0 < U := pow_pos ha _
  have hv : 0 < V := pow_pos hb _
  change T = U + V at eq
  have tp : 0 < T := eq.symm ▸ add_pos hu hv

  -- The archimedean estimate is just (√U + √V)² ≤ 2(U + V).
  have top : log (√(U:ℝ) + √(V:ℝ)) ≤ (log 2 + log T)/2 := by
    rw [← log_mul (by norm_num) (by positivity), ← log_sqrt (by positivity), eq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    simpa only [sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]
      using (add_sq_le (a := √(U:ℝ)) (b := √(V:ℝ)))

  -- With opposite signs, X − Y = T and the two inputs have coprime absolute values.
  let X : ℤ := U
  let Y : ℤ := -(V:ℤ)
  have absX : X.natAbs = U := by simp [X]
  have absY : Y.natAbs = V := by simp [Y]
  have diff : X - Y = T := by simp [X, Y, eq]
  have low : 75 * log 2 ≤ log T := by
    have h := log_le_log (by positivity : (0:ℝ) < 2^75) (show (2:ℝ)^75 ≤ T by exact_mod_cast ge)
    rw [log_pow] at h
    exact_mod_cast h
  -- Sum the local gains over primes. The exceptional prime 2 costs log 2.
  have loss : HasPrimeSum (fun p => wild p.val) (log 2) := HasPrimeSum.two
  have net := ((HasPrimeSum.factorization T).const_mul 0.5507).sub loss
  have estimate : 0.5507 * log T ≤ (log 2 + log T)/2 + expense := by
    rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
    have hy : Y ≠ 0 := neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hv.ne')
    have hxy : X ≠ Y := sub_ne_zero.mp (diff.symm ▸ Int.ofNat_ne_zero.mpr tp.ne')
    refine global X Y _ _ hy hxy net.fin ?_ ?_
      (by linarith_grobner only [low, log_two_gt_d9])
    · have norm (z : ℤ) : ‖(z:ℂ)‖ = z.natAbs := by simp
      rwa [norm, norm, absX, absY]
    · intro p
      have h4 : 4 ≤ m := le_trans (by decide : 4 ≤ 5) hm
      have inp : Input (X : PadicAlgCl p.val) Y (0.5507 * ν p T) := by
        refine .mk (pays_int p hu absX (ν_order p a h4)) (pays_int p hv absY (ν_order p b h4))
          (ν_min p hu hv h) ?_ (ν_order p c hm) rfl
        rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
        exact .natCast tp.ne'
      exact ⟨inp.primitive, fun r hr => inp.gain gain hr⟩
  -- The slope difference 0.5507 − 1/2 already absorbs the losses at T = 2^75.
  linarith_grobner only [estimate, expense_two, low, log_two_gt_d9]

end OAI.NumberTheory.Beal.Cyclic.Fiber
