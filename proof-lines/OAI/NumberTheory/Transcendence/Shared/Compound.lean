module -- Revised for ShortFLT6, adapted from OpenAI.
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
noncomputable section
/-! # Principal-minor form of Cauchy–Binet

Taking the leading coefficient after swapping the factors in det(1+XAB)
gives the required sum over subsets without choosing enumerations. -/

namespace OAI.NumberTheory.Transcendence.CauchyBinet
open Matrix Polynomial
variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  rw [← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton]
  exact Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun x : n => Finset.mem_univ x)) M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

public theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
end OAI.NumberTheory.Transcendence.CauchyBinet

