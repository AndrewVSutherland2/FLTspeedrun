-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepSetup
import OAI.NumberTheory.Beal.Residue.Norm
import OAI.NumberTheory.Beal.Rate.Tactic

noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
open OAI.NumberTheory.Transcendence.Arith Filter
namespace Sweep
/-- Desired properties of a sweep place. -/
structure PrimeOK (g : Rate) (v : FinPlace K)  where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K <| v.resPrime.val ^ 2),
    ‖σ <| ModO.rep (RingOfIntegers.basis K) z‖ ≤ exp (g.r 490000)

variable {g : Rate} {v : FinPlace K}
theorem PrimeOK.hi (hp : PrimeOK g v) : exp (g.r 70000) ≤ exp (-g.r 70000) * v.resPrime.val := by
  rw [exp_neg, ← mul_le_mul_iff_right₀ <| exp_pos _, mul_inv_cancel_left₀ (exp_pos _).ne',
    ← exp_add, ← two_mul]
  exact hp.large

theorem place_exists (K : Type) [Field K] [NumberField K] {x : ℝ} (hx : 1 ≤ x) :
    ∃ v : FinPlace K, x < v.resPrime.val ∧ v.resPrime.val ≤ 2 * x := by
  obtain ⟨p, hp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := .mk hp
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  use v
  rw [hv]
  have h0 := zero_le_one.trans hx
  use (Nat.floor_lt h0).mp p₁, le_trans (by exact_mod_cast p₂)
    <| mul_le_mul_of_nonneg_left (Nat.floor_le h0) <| by norm_num

theorem prime_exists K [Field K] [NumberField K] N :
    ∀ᶠ g  in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant <| RingOfIntegers.basis K
  have ht : Tendsto (fun g : Rate => exp <| 2 * g.r 70000) .. :=
    tendsto_exp_atTop.comp <| (Rate.tendsto_atTop <| by norm_num).const_mul_atTop <| by norm_num
  filter_upwards [ht.eventually <| eventually_ge_atTop _,
    ht.eventually <| eventually_ge_atTop <| 4 * C] with g hg hc
  obtain ⟨v, hv, hv'⟩ := place_exists K
    <| show 1 ≤ exp (2 * g.r _) from one_le_exp_iff.mpr <| by positivity
  use v, Nat.cast_lt.mp <| hg.trans_lt hv, hv.le
  intro σ z
  calc
    _ ≤ C * (v.resPrime.val ^ 2 : ) := ModO.norm_rep_le ..
    _ ≤ C * (2 * exp _) ^ 2 := by
      have : 0 ≤ C := ModO.repConstant_nonneg _
      simp; gcongr
    _ ≤ exp _ := by
      rw [show exp (6 * g.r _) = exp (2 * g.r _) ^ 3 by
        rw [pow_succ, sq, ← exp_add, ← exp_add]; ring]
      linear_combination exp _ ^ 2 * hc
    _ ≤ exp _ := exp_le_exp.mpr <| by rates
end Sweep
end OAI.NumberTheory.Beal.Calibration
