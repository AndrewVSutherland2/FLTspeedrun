module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology

variable {K : Type*} [Field K] [NumberField K]

/-- Round the real lattice coordinates termwise after scaling by `n`. -/
lemma approximate (v : (K →+* ℂ) → ℂ) (hv : ∀ σ, v (star σ) = conj (v σ)) :
    ∃ x : ℕ → 𝓞 K, ∀ σ : K →+* ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) atTop (𝓝 (v σ)) := by
  let z := (canonicalEmbedding.latticeBasis K).repr v
  let a i := (z i).re
  have repr (σ : K →+* ℂ) : ∑ i, z i * σ (RingOfIntegers.basis K i) = v σ := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, integralBasis_apply] using!
      congrFun ((canonicalEmbedding.latticeBasis K).sum_repr v) σ
  let k (x : ℝ) (n : ℕ) := (⌊x⁺ * n⌋₊ : ℤ) - ⌊x⁻ * n⌋₊
  refine ⟨fun n => ∑ i, k (a i) n • RingOfIntegers.basis K i, fun σ => ?_⟩
  have ha : ∑ i, (a i : ℂ) * σ (RingOfIntegers.basis K i) = v σ := by
    simp only [a, Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div,
      add_mul, Finset.sum_add_distrib, repr]
    simpa [hv] using congrArg (fun u => (v σ + u) / 2) (congrArg conj (repr (star σ)))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change Tendsto (fun n => _ * f _) _ _
  simp_rw [map_sum, map_zsmul, zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [← ha]
  refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
  have h := (tendsto_nat_floor_mul_div_atTop (posPart_nonneg (a i))).sub
    (tendsto_nat_floor_mul_div_atTop (negPart_nonneg (a i)))
  simpa [Function.comp_def, k, div_eq_inv_mul, mul_sub] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (h.comp tendsto_natCast_atTop_atTop)

end OAI.NumberTheory.Beal.ArchApprox
