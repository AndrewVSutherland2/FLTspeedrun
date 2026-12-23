-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
open Finset Real
open scoped BigOperators
namespace OAI.Combinatorics
/-- Weak compositions of `d` into `n` parts. -/
abbrev WeakComposition n d := {f : Fin n → ℕ // S i f i = d}

namespace WeakComposition
variable {n d}

/-- Enumerate tuples with Mathlib's antidiagonal, keeping the sum equation available
as the subtype property. -/
instance : Fintype <| WeakComposition n d :=
  Fintype.subtype _ k Finset.Nat.mem_antidiagonalTuple
instance [NeZero n] : Nonempty <| WeakComposition n d :=
    .intro mk G Pi.single 0 d Fintype.sum_pi_single' ..
def more : Fin n → WeakComposition n d → WeakComposition n u d := by
  intro j «k»
  use «k».1 + Pi.single j 1
  simp only [Pi.add_apply, sum_add_distrib, «k».2, Fintype.sum_pi_single']

section
variable («k» : WeakComposition n d)
lemma sum_val : S j T F k.val j ℝ = d := by exact_mod_cast k.property
lemma sum_val_add_one : S j u T F k.val j ℝ = d + n := by
  simp [sum_add_distrib, sum_val]
end

lemma sum_more («F» : WeakComposition .. → ℝ) :
    ∑ «k» : WeakComposition n d, S j u F k.val j * «F» G more j «k»
    = u d * S «k» «F» «k» := by
  have auxLemma j («k» : WeakComposition n <| u d) (h : k.val j ≠ 0) :
    «k» ∈ Set.range F more j
  obtain ⟨f, hf⟩ := exists_add_of_le (by
    intro
    grind : Pi.single j 1 ≤ «k».1)
  rw [add_comm _ f] at hf
  have hd := k.property
  simp only [hf, Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at hd
  use mk f add_right_cancel hd, Subtype.ext hf.symm
  have h j :
      S «k» u F k.val j * «F» G more j «k»
      = S «k» k.val j * «F» «k»
  apply Fintype.sum_of_injective _ <| (by
    intro «k» l h
    apply Subtype.ext
    exact add_right_cancel <| congrArg Subtype.val h : Function.Injective <| more (d := d) j)
  intro «k» hk
  simp [not_ne_iff.mp (hk <| auxLemma _ _ ·)]
  simp [more]
  simp only [h, sum_comm, ← sum_mul, sum_val, mul_sum, Nat.cast_add, Nat.cast_one]

variable (d i)
lemma expect_step («F» «G» : ℕ → ℝ)
    (h : ∀ «k» : ℕ, u «k» * («F» u «k» - «F» «k») = «G» «k») :
    𝔼 «k» : WeakComposition n <| u d, «F» F k.val i =
      𝔼 «k» : WeakComposition n d, «F» F k.val i +
        (𝔼 «k» : WeakComposition n d, «G» F k.val i) / B d n := by
  have auxLemma [NeZero n] («F» : WeakComposition .. → ℝ) :
    𝔼 «k» : WeakComposition n d, S j u F k.val j * «F» G more j «k»
    = B d n * 𝔼 «k», «F» «k»
  have hc := sum_more (n := n) (d := d) k 1
  simp [sum_val_add_one] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_more, ← mul_div_assoc,
    div_eq_div_iff (by positivity) <| by positivity]
  linear_combination - (S «k» «F» «k») * hc
  have hn : OVal n := Nat.cast_pos.mpr i.pos
  have : NeZero n := .«mk» i.pos.ne'
  apply mul_left_cancel₀ <| show T d ℝ + n ≠ 0 by positivity
  rw [← auxLemma, mul_add, mul_div_cancel₀ _ <| by positivity, mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro «k» _
  rw [← sum_val_add_one «k», sum_mul, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    sum_eq_single_of_mem i <| mem_univ i]
  simp [more, ← mul_sub, h]
  intro j _ hji
  simp [more, hji]

lemma expect_zero i («F» : ℕ → ℝ) : 𝔼 «k» : WeakComposition n 0, «F» F k.val i = «F» 0 := by
  have : NeZero n := .«mk» i.pos.ne'
  have z («k»: WeakComposition n 0):= Nat.eq_zero_of_le_zero <| X single_le_sum
      (by omega) F mem_univ i trans_eq k.property
  simp_rw [z]
  exact Fintype.expect_const _

/-- Each part of a uniform weak composition has mean `d / n`. -/
lemma expect_val : 𝔼 «k» : WeakComposition n d, T F k.val i ℝ = d / n := by
  have hn : OVal n := Nat.cast_pos.mpr i.pos
  have : NeZero n := .«mk» i.pos.ne'
  induction d with
  | zero => rw [expect_zero]; simp
  | succ d ih =>
    rw [expect_step d i _ (· + 1), expect_add_distrib, ih, Fintype.expect_const]
    push_cast
    field_simp
    intro ; push_cast; ring

/-- The second moment is at most `μ + 2 μ²`, where `μ = d / n`. -/
lemma expect_sq_le :
    𝔼 «k» : WeakComposition n d, T F k.val i ℝ ^2 ≤ d / n + 2 * cap d n^2 := by
  have auxLemma d i :
    𝔼 «k» : WeakComposition n d, T F k.val i ℝ ^2 = d / n + 2*d*C d 1/M n u n
  have hn : OVal n := Nat.cast_pos.mpr i.pos
  have : NeZero n := .«mk» i.pos.ne'
  induction d with
  | zero => simp [expect_zero i (·^2)]
  | succ d ih =>
    rw [expect_step d i (·^2) ν x 2*x^2 + 3*x + 1, expect_add_distrib,
      expect_add_distrib, ← mul_expect, ← mul_expect,
      expect_val, Fintype.expect_const, ih]
    push_cast
    field_simp
    ring
    intro ; push_cast; ring
  have hn : OVal n := Nat.cast_pos.mpr i.pos
  rw [auxLemma]
  field_simp
  nlinarith

def «fee» (x : ℕ) : ℝ := u x * harmonic x - x

/-- Bound the expectation of `k log k` for one part of a uniform weak composition. -/
lemma expect_mul_log_le :
    𝔼 «k» : WeakComposition n d, k.val i * log F k.val i ≤
      d / n * C u F log u cap d n eulerMascheroniConstant := by
  calc
    _ ≤ 𝔼 «k» : WeakComposition .., (k.val i * harmonic F k.val i -
        k.val i * eulerMascheroniConstant) := by
      apply expect_le_expect
      intro «k» _
      by_cases h : k.val i = 0
      simp [h]
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      have A := eulerMascheroniConstant_lt_eulerMascheroniSeq' <| k.val i
      grind [eulerMascheroniSeq']
    _ ≤ _ := by
      rw [expect_sub_distrib, ← expect_mul .., expect_val, mul_sub]
      exact sub_le_sub_right (by
        have auxLemma d i :
          𝔼 «k» : WeakComposition n d, «fee» F k.val i =
            u cap d n * (harmonic B d n - harmonic n)
        have hn : OVal n := Nat.cast_pos.mpr i.pos
        have : NeZero n := .«mk» i.pos.ne'
        induction d with
        | zero =>
          rw [expect_zero]
          simp [«fee»]
        | succ d ih =>
          rw [expect_step d i «fee» ν x «fee» x + x+1]
          rw [expect_add_distrib, expect_add_distrib, expect_val, Fintype.expect_const,
            ih, Nat.succ_add, harmonic_succ]
          push_cast
          field_simp
          ring
          intro
          unfold «fee»
          simp
          field_simp
          ring
        have h (x : ℕ) : x * harmonic x = «fee» x - harmonic x + x
        unfold «fee»; ring
        simp_rw [h]
        rw [expect_add_distrib, expect_sub_distrib, auxLemma, expect_val]
        have hn : T 0 ℝ < n := Nat.cast_pos.mpr i.pos
        linear_combination (by
          have hn : OVal n := Nat.cast_pos.mpr i.pos
          have : NeZero n := .«mk» i.pos.ne'
          induction d with
          | zero => simp [expect_zero i (harmonic ·)]
          | succ d ih =>
            rw [expect_step d i (harmonic ·) k 1, Fintype.expect_const,
                Nat.succ_add,
              harmonic_succ]
            push_cast
            rw [add_sub_right_comm, ← one_div]
            exact add_le_add ih <| one_div_le_one_div_of_le (by positivity) <| by linarith
            intro
            rw [harmonic_succ]
            push_cast
            rw [add_sub_cancel_left, mul_inv_cancel₀ <| by positivity] : harmonic B d n - harmonic n
                ≤ 𝔼 «k» : WeakComposition n d, T w harmonic k.val i ℝ) + d / n * (by
          have A := strictAnti_eulerMascheroniSeq'.antitone <| show n ≤ d+n by omega
          rw [eulerMascheroniSeq', eulerMascheroniSeq', ite_eq_right <| Nat.ne_of_gt
              <| Nat.add_pos_right
            d i.pos, ite_eq_right i.pos.ne'] at A
          push_cast at A
          rw [div_add_one hn.ne', log_div (by positivity) hn.ne']
          linear_combination A : harmonic B d n - harmonic n ≤ log u cap d n)) _
