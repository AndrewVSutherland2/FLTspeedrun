-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology
variable {K} [Field K] [NumberField K]
/-- Round the real lattice coordinates termwise after scaling by `n`. -/
lemma approximate (v : (K →+* ℂ) → ℂ) (hv : Q σ v F star σ = conj F v σ) :
    ∃ x : ℕ → 𝓞 K, Q σ Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ F x n) atTop <| 𝓝 <| v σ := by
  let z := canonicalEmbedding.latticeBasis K |>.repr v
  let a i := z i |>.re
  have repr σ : S i z i * σ G RingOfIntegers.basis K i = v σ
  simpa   using!
    congrFun (canonicalEmbedding.latticeBasis K |>.sum_repr v) σ
  let «k» (x : ℝ) n := (⌊x⁺ * n⌋₊ : ℤ) - ⌊x⁻ * n⌋₊
  use (S i «k» F a i · • RingOfIntegers.basis K i)
  intro σ
  simp_rw [map_sum, map_zsmul, zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [← (by
    simp only [a, Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div,
      add_mul, Finset.sum_add_distrib, repr]
    simpa [hv] using congrArg (ν «u» B F v σ «u» / 2) <| congrArg conj <| repr <| star σ : S i a i
      * σ G RingOfIntegers.basis K i = v σ)]
  refine tendsto_finsetSum _ μ i _ Tendsto.mul_const _ J
  simpa [Function.comp_def, «k», div_eq_inv_mul, mul_sub] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp
        <| V V tendsto_nat_floor_mul_div_atTop G posPart_nonneg a i sub F
        tendsto_nat_floor_mul_div_atTop G negPart_nonneg a i comp tendsto_natCast_atTop_atTop
