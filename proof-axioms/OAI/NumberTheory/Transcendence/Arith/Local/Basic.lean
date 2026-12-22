module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! # Valuation ring of p-adic integers for the Fontaine argument -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ### The valuation ring and its topology -/

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := valuation_integers.dvd_iff_le

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

theorem mem_maximalIdeal_iff_norm {x : integers K} : x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne x.prop, ne_of_lt⟩

variable (K) [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] in
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

omit [IsUltrametricDist K] in
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_lt_one p K)

/-! # Adic completeness of the integer ring for the Fontaine map -/

instance [CompleteSpace K] : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) := by
  have hc : IsClosed (integers K : Set K) := by
    rw [show (integers K : Set K) = Metric.closedBall 0 1 by
      ext; rw [Metric.mem_closedBall, dist_zero_right]; rfl]
    exact Metric.isClosed_closedBall
  have : CompleteSpace (integers K) := hc.completeSpace_coe
  have hm (n : ℕ) (x y : integers K) :
      x ≡ y [SMOD (Ideal.span {(p : integers K)} ^ n • ⊤ : Ideal (integers K))] ↔
        ‖x - y‖ ≤ ‖(p : K)‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, dvd_iff_norm_le, norm_pow]
    rfl
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one p K)
  have hh : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) := ⟨fun x h =>
    norm_le_zero_iff.mp (ge_of_tendsto' ht fun n => by simpa using (hm n x 0).mp (h n))⟩
  have hp : IsPrecomplete (Ideal.span {(p : integers K)}) (integers K) := ⟨fun f h => by
    have hc : CauchySeq f := cauchySeq_of_le_tendsto_0' _ (fun n m hnm => by
      rw [dist_eq_norm]; exact (hm ..).mp (h hnm)) ht
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨L, fun n => (hm ..).mpr (le_of_tendsto (hL.const_sub (f n)).norm ?_)⟩
    exact (Filter.eventually_ge_atTop n).mono fun m hnm => (hm ..).mp (h hnm)⟩
  exact ⟨⟩

end OAI.NumberTheory.Transcendence.Arith.Local
