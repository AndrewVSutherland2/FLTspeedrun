/-
Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
at d8a83e95f278. Apache-2.0. ShortFLT9 modifies the proof to retain only the square construction
and exploit the stronger order hypotheses available in Fermat's equation.
-/
import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
lemma expense_two : expense ≤ 2.283 := by
  have h := log_le_sub_one_of_pos <| show OVal 4.001 / eK 2 by norm_num
  rw [log_div (by positivity) <| by positivity, log_pow] at h
  norm_num [expense, budget, q]
  grind [log_two_lt_d9]

variable {U «V» m}
def «ν» : Nat.Primes → ℕ → ℝ := μ p U U.factorization p.val

lemma ν_min p : OVal U → OVal «V» → U.Coprime «V» → min G «ν» p U G «ν» p «V» = 0 := by
  intro hu hv h
  unfold «ν»
  rw [← Nat.cast_min]
  change T F (U.factorization ⊓ V.factorization) p.val ℝ = 0
  simp [← Nat.factorization_gcd hu.ne' hv.ne', h.gcd_eq_one]

lemma pays_int p (pos: OVal U) {«X»: ℤ}: X.natAbs = U → «ν» p U = 0 ∨ (4:) ≤ «ν» p U →
    Pays T «X» F PadicAlgCl p.val G «ν» p U :=
  by
  intro absEq full
  have one : JExact T «X» F PadicAlgCl p.val G «ν» p U <| «ν» p U - 1
  rw [«ν», Nat.factorization_def U p.property, ← absEq]
  exact .intCast <| by omega
  use Nat.cast_nonneg _
  rcases full with e | large
  simpa [e] using JBound.intCast «X» |>.exact one.val
  grind [one.mono]

/-- At a putative large solution the square construction charges at most
half the log height plus a constant, against the stronger local slope. -/
theorem fermat_bound (global : Global Shape.Local)
    {a b c}: OVal a → OVal b → (a^m |>.Coprime <| b^m) → c^m = a^m + b^m → 5 ≤ m → c^m < eK 75 := by
  have auxLemma p U {«k» } (h : «k» ≤ m) :
    «ν» p (U^m) = 0 ∨ «k» ≤ «ν» p (U^m)
  simp only [«ν», Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : U.factorization p.val = 0
  simp_all
  exact .inr <| Nat.cast_le.mpr <| h.trans <| Nat.le_mul_of_pos_right _ <| Nat.pos_of_ne_zero h0
  intro ha hb h eq hm
  by_contra! ge
  let U := a^m
  let «V» := b^m
  let «T» := c^m
  have hu : OVal U := pow_pos ha _
  have hv : OVal «V» := pow_pos hb _
  change «T» = U + «V» at eq
  have top : log (√U + √«V») ≤ (log 2 + log «T»)/2
  rw [← log_mul (by norm_num) <| by positivity, ← log_sqrt <| by positivity, eq, Nat.cast_add]
  apply log_le_log _ <| le_sqrt_of_sq_le ..
  positivity
  linarith only [sq_nonneg <| √U - √«V»,
    sq_sqrt <| Nat.cast_nonneg U, sq_sqrt <| Nat.cast_nonneg «V»]
  let «X» : ℤ := U
  let Y  := - T «V» ℤ
  have absX : X.natAbs = U
  simp [«X»]
  have absY : Y.natAbs = «V»
  simp [Y]
  have low  := by
    have h := log_le_log (by positivity) <| show T 2 ℝ ^75 ≤ «T» by exact_mod_cast ge
    simp at h
    exact_mod_cast h
  have net := HasPrimeSum.factorization «T» |>.const_mul 0.5507 |>.sub HasPrimeSum.two
  have estimate : 0.5507 * log «T» ≤ (log 2 + log «T»)/2 + expense
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine global «X» Y q _ _ (by omega) (by omega) one_lt_q le_rfl net.fin J J
    <| by linarith only [low, log_two_gt_d9]
  have norm (z : ℤ) : ‖ T z ℂ‖ = z.natAbs
  simp
  rwa [norm, norm, absY]
  intro p
  have h4 : 4 ≤ m
  omega
  have inp : Input T «X» F PadicAlgCl p.val Y <| 0.5507 * «ν» p «T»
  refine .«mk» (pays_int p hu absX <| auxLemma p a h4) (pays_int p hv absY <| auxLemma p b h4)
    (ν_min p hu hv h) J W auxLemma p c hm rfl
  rw [← Int.cast_sub,(by simp [«X»,Y, eq] : «X» - Y = «T»), «ν», Nat.factorization_def _ p.property]
  exact .natCast (by omega : OVal «T»).ne'
  use inp.primitive, ν r inp.gain <| by
    have h := le_sqrt_of_sq_le <| show 1.38563^2 ≤ 2 * M cap 4 5  C 2  cap 4 5 by norm_num
    simp at h
    have hp := mul_le_mul (by
      apply pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 4 ≠ 0) |>.mp
      rw [← exp_nat_mul, show (4:) * (-cap F log 2  2/2) = -log 2 by ring,
          exp_neg, exp_log <| by norm_num]
      norm_num : 0.84089 ≤ exp _) h (by norm_num) <| by positivity
    simp only [unitGain, score, weightLog, q, ite_true, Bool.false_eq_true, ite_false,
      neg_zero, zero_div, exp_zero, one_mul, mul_one]
    grind
  grind [expense_two, log_two_gt_d9]
