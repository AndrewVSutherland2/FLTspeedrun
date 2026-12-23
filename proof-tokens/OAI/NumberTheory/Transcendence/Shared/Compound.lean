-- Revised for ShortFLT6, adapted from OpenAI.
import FLT.Terms
noncomputable section
/-! # Principal-minor form of Cauchy–Binet

Taking the leading coefficient after swapping the factors in det(1+XAB)
gives the required sum over subsets without choosing enumerations. -/

namespace OAI.NumberTheory.Transcendence.CauchyBinet
open Matrix Polynomial
variable {«R» m n : Type*} [CommRing «R»]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem det_mul_eq_sum_principal_minors (A : Matrix n m «R») («B» : Matrix m n «R») :
    Matrix.det M A «B» =
      ∑ s ∈ Finset.univ.powersetCard <| Fintype.card n,
        Matrix.det («B» * A |>.submatrix Subtype.val (Subtype.val : s → m)) := by
  let localVal := («X» : «R»[X])
  have auxLemma («M» : Matrix n n «R») :
    (Matrix.det <| 1 + localVal • M.map «C»).coeff F Fintype.card n = M.det
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors, ← Finset.card_univ, Finset.powersetCard_self,
    Finset.sum_singleton]
  exact Matrix.det_submatrix_equiv_self F Equiv.subtypeUnivEquiv Finset.mem_univ «M»
  rw [← auxLemma _, (by
    simpa only [Matrix.smul_mul, Matrix.mul_smul,  Matrix.map_mul] using
      Matrix.det_one_add_mul_comm (localVal • A.map «C») _ : Matrix.det (1 + localVal • (A
          * «B»).map «C») =
      Matrix.det (1 + localVal • («B» * A).map «C»)),
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
