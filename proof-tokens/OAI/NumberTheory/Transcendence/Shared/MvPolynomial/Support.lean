-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

/-! # Counting possible exponents of multivariate polynomials -/

section
variable {σ : Type*}
lemma Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset <| σ →₀ ℕ} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) i : Fin _ := ⟨_, Nat.lt_succ_iff.mpr <| h d d.property i⟩
  simpa  using Fintype.card_le_of_injective f <| by
    intro d e hde
    ext i
    exact congrArg Fin.val <| congrFun hde i

lemma Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset <| σ →₀ ℕ} {b }
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le 
    fun d hd i => (Finsupp.le_degree ..).trans <| h d hd
