module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.SweepSetup
public import OAI.NumberTheory.Beal.Residue
import OAI.NumberTheory.Beal.Residue.Norm
import Mathlib.Data.Nat.Choose.Factorization

import OAI.NumberTheory.Beal.Rate.Tactic

public noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

/-- Desired properties of a sweep place. -/
structure PrimeOK (g : Rate) (v : FinPlace K) : Prop where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K (v.resPrime.val ^ 2)),
    ‖σ (ModO.rep (RingOfIntegers.basis K) z)‖ ≤ exp (g.r 490000)

variable {g : Rate} {v : FinPlace K}

theorem PrimeOK.hi (hp : PrimeOK g v) : exp (g.r 70000) ≤ exp (-(g.r 70000)) * v.resPrime.val := by
  rw [exp_neg, ← mul_le_mul_iff_right₀ (exp_pos (g.r 70000)), mul_inv_cancel_left₀ (exp_pos _).ne',
    ← exp_add, ← two_mul]
  exact hp.large

/-- If there is no prime between `M ^ 2` and `2 * M ^ 3`, then every prime power in the central
binomial coefficient of `M ^ 3` belongs to a prime below `M ^ 2`, and it is too small. -/
private theorem prime_between {M : ℕ} (hM : 2 * M ^ 3 < 2 ^ M) (h2 : 2 ≤ M) :
    ∃ p, p.Prime ∧ M ^ 2 < p ∧ p ≤ 2 * M ^ 3 := by
  by_contra! h
  have hpos : 0 < M ^ 3 := by positivity
  have hle : M ^ 2 + 1 ≤ 2 * M ^ 3 + 1 := by
    have : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by lia) (by lia)
    lia
  have h1 : (M ^ 3).centralBinom ≤ (2 * M ^ 3) ^ (M ^ 2 + 1) := by
    rw [← Nat.prod_pow_factorization_centralBinom,
      ← Finset.prod_subset (Finset.range_mono hle) fun p hp hn => ?_]
    · refine (Finset.prod_le_pow_card _ _ _ fun p _ =>
        Nat.pow_factorization_choose_le (by positivity)).trans_eq ?_
      rw [Finset.card_range]
    · rw [Finset.mem_range] at hp hn
      rw [Nat.factorization_eq_zero_of_not_prime, pow_zero]
      exact fun hq => (h p hq (by lia)).not_ge (by lia)
  have h3 : M ^ 2 + 2 ≤ 2 * M ^ 2 := by
    have : 2 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h2 2
    lia
  refine lt_irrefl (4 ^ M ^ 3) ?_
  calc
    _ ≤ 2 * M ^ 3 * (M ^ 3).centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom _ hpos
    _ ≤ (2 * M ^ 3) ^ (M ^ 2 + 2) := by
      rw [pow_succ' _ (M ^ 2 + 1)]; exact Nat.mul_le_mul_left _ h1
    _ ≤ (2 * M ^ 3) ^ (2 * M ^ 2) := Nat.pow_le_pow_right (by positivity) h3
    _ < (2 ^ M) ^ (2 * M ^ 2) := Nat.pow_lt_pow_left hM (by positivity)
    _ = 4 ^ M ^ 3 := by rw [← pow_mul, show M * (2 * M ^ 2) = 2 * M ^ 3 by ring, pow_mul]; rfl

/-- Take `M` just above `exp (g.r 70000)` and a prime between `M ^ 2` and `2 * M ^ 3`. -/
theorem prime_exists (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant (RingOfIntegers.basis K)
  have hC : 0 ≤ C := ModO.repConstant_nonneg _
  have ht : Tendsto (fun g : Rate => exp (g.r 70000)) atTop atTop :=
    tendsto_exp_atTop.comp (Rate.tendsto_atTop (by norm_num))
  have hM : ∀ᶠ M : ℕ in atTop, 2 * M ^ 3 < 2 ^ M := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1 : ℝ) < 2)).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 2⁻¹ by norm_num))
    filter_upwards [this] with M h
    rw [div_lt_iff₀ (by positivity), lt_inv_mul_iff₀ two_pos] at h
    exact_mod_cast h
  filter_upwards [ht.eventually (eventually_ge_atTop (N + 2 : ℝ)),
    ht.eventually (eventually_ge_atTop (256 * C)),
    (tendsto_nat_ceil_atTop.comp ht).eventually hM] with g hg hc hm
  set x := exp (g.r 70000) with hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hg, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h1 := Nat.le_ceil x
  have h2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hx1), hx1]
  have h3 : N + 2 ≤ ⌈x⌉₊ := by exact_mod_cast hg.trans h1
  obtain ⟨p, hp, p₁, p₂⟩ := prime_between hm (by lia)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  refine ⟨v, ?_, ?_, fun σ z => ?_⟩
  · rw [hv]
    exact ((show N ≤ ⌈x⌉₊ by lia).trans (Nat.le_self_pow two_ne_zero _)).trans_lt p₁
  · rw [hv, two_mul, exp_add, ← hx, ← sq]
    exact (pow_le_pow_left₀ (zero_le_one.trans hx1) h1 2).trans (by exact_mod_cast p₁.le)
  · have hp' : (p : ℝ) ≤ 16 * x ^ 3 := by
      have : (p : ℝ) ≤ 2 * (⌈x⌉₊ : ℝ) ^ 3 := by exact_mod_cast p₂
      refine this.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3)
        zero_le_two).trans_eq ?_)
      ring
    calc
      _ ≤ C * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := ModO.norm_rep_le ..
      _ ≤ C * (16 * x ^ 3) ^ 2 := by
        rw [Nat.cast_pow, hv]; gcongr
      _ ≤ x ^ 7 := by linear_combination (norm := grind only) x ^ 6 * hc
      _ ≤ exp (g.r 490000) := by
        rw [hx, ← exp_nat_mul]
        exact exp_le_exp.mpr (by rates)

end Sweep
end OAI.NumberTheory.Beal.Calibration
