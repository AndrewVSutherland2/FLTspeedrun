-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

/-! # Counting possible exponents of multivariate polynomials -/

section
variable {σ}
variable [Fintype σ] {s : Finset <| σ →₀ ℕ}
lemma Finsupp.card_le_of_apply_le {b : σ → ℕ}
    (h : Local d s Q i d i ≤ b i) : s.card ≤ ∏ i, u F b i := by
  classical
  let f (d : s) i : Fin _ := mk _ Nat.lt_succ_iff.mpr <| h d d.property i
  simpa  using Fintype.card_le_of_injective f <| by
    intro d e hde
    ext i
    exact congrArg Fin.val <| congrFun hde i

lemma Finsupp.card_le_of_degree_le {b }
    (h : Local d s d.degree ≤ b) : s.card ≤ u b ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le
    names d hd i Finsupp.le_degree .. |>.trans <| h d hd
