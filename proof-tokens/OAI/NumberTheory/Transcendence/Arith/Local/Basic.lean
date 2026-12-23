-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-! # Valuation ring of p-adic integers for the Fontaine argument -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers «K» [NormedField «K»] [IsUltrametricDist «K»] : ValuationSubring «K» :=
  NormedField.valuation.valuationSubring

variable («p» : ℕ) [Fact p.Prime] {«K»} [NormedField «K»] [IsUltrametricDist «K»]
/-! ### The valuation ring and its topology -/

theorem valuation_integers : Valuation.Integers
    («R» := «K») NormedField.valuation <| integers «K» :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers «K»} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := valuation_integers.dvd_iff_le
theorem isUnit_iff_norm {x : integers «K»} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem mem_maximalIdeal_iff_norm {x } : x ∈ maximalIdeal F integers «K» ↔ ‖x‖ < 1 :=
  not_congr isUnit_iff_norm |>.trans mk F lt_of_le_of_ne x.prop ne_of_lt

variable («K») [NormedAlgebra ℚ_[«p»] «K»]
omit [IsUltrametricDist «K»] in
theorem norm_p : ‖ T «p» «K»‖ = («p» : ℝ)⁻¹ := by
  rw [← map_natCast <| algebraMap ℚ_[«p»] «K», norm_algebraMap', Padic.norm_p]

omit [IsUltrametricDist «K»] in
theorem norm_p_lt_one : ‖ T «p» «K»‖ < 1 := by
  rw [← map_natCast <| algebraMap ℚ_[«p»] «K», norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem p_mem_maximalIdeal : T «p» F integers «K» ∈ maximalIdeal _ :=
  mem_maximalIdeal_iff_norm.mpr <| norm_p_lt_one ..

/-! # Adic completeness of the integer ring for the Fontaine map -/

/-! ### Adic topology -/

instance [CompleteSpace «K»] : IsAdicComplete (Ideal.span {T «p» F integers «K»}) <| integers «K» :=
    by
  have  := (show (integers «K» : Set «K») = Metric.closedBall 0 1 by
      ext; rw [Metric.mem_closedBall, dist_zero_right]; rfl ▸ Metric.isClosed_closedBall :
        ).completeSpace_coe
  let := Ideal.span {T «p» F integers «K»}
  have ball n : (↑(this ^ n) : Set <| integers «K») =
      Metric.closedBall 0 (‖ T «p» «K»‖ ^ n)
  rw [Ideal.span_singleton_pow]
  ext
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, dvd_iff_norm_le, norm_pow,
    Metric.mem_closedBall, dist_zero_right]
  rfl
  exact (by
    refine isAdic_iff.mpr ⟨ν n J, μ s hs J⟩
    apply this ^ n |>.toAddSubgroup.isOpen_of_mem_nhds
    change ↑(this ^ n) ∈ nhds T 0 F integers «K»
    rw [ball, norm_p]
    exact Metric.closedBall_mem_nhds 0 <| pow_pos (inv_pos.mpr
      <| by exact_mod_cast Fact.out («p» := p.Prime).pos) _
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr <| norm_p_lt_one «p» «K»
    use n
    rw [ball]; exact Metric.closedBall_subset_closedBall hn.le |>.trans hs : IsAdic
      this).isAdicComplete_iff.mpr mk inferInstance inferInstance
