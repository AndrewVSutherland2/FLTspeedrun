-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset Filter LaurentPolynomial
-- Fermion/WickNormalMatrix
/-! # Stabilization of normal products on finite Fock spaces -/

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply N l α β :
    normal F LaurentPolynomial ℤ
      F creationField N F annihilationField N
      l α β = mixedNormal l α.val β.val := by
  have auxLemma  («S» : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = fee r  S.val g r
  rw [Fin.sum_univ_eq_sum_range ν r if r ∈ S.val then g r else 0, ← Finset.sum_filter]
  congr
  exact Finset.filter_mem_eq_inter.trans p inter_eq_right.mpr mem_powerset.mp S.property
  change normal _
    (ν f ∑ r : Fin N, creationCoeff .. • creation _ r)
    (ν f ∑ r : Fin N, annihilationCoeff .. • annihilation _ r)
    .. = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp  [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
       Matrix.sum_apply,
      creation_mul_apply, mul_annihilation_apply, ih, FockState.erase]
    rw [← auxLemma α, ← auxLemma β]
    simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord : Bool → State → List FieldLabel := μ side I I.sort .. K map Prod.mk side

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix N side I   :=
  normal F LaurentPolynomial ℤ F creationField N F annihilationField N <| fieldWord side I

-- Fermion/WickCommutator
/-! # The finite supercommutator as a single sum over matchings

The two Wick expansions use the same matchings.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

-- Fermion/WickDeterminant
/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

variable {α «k» : Type*} [CommRing «k»]
/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → «k») l r   :=
  ∑ «p» : Matching l r, if p.residual.isEmpty then p.weight κ else 0

theorem fullContractions_step κ {n } (l r : Fin u n → α) :
    fullContractions κ F List.ofFn l F List.ofFn r =
      S j (-1)^n * ((-1 : «k»)^j.val * κ F l 0 F r j) *
        fullContractions κ (List.ofFn ν t l t.succ)
          (List.ofFn (r <| j.succAbove ·)) := by
  have auxLemma κ x (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, (-1) ^ l.length * ((-1 : «k») ^ j.val * κ x r[j.val]) *
        fullContractions κ l F r.eraseIdx j.val
  unfold fullContractions
  change ∑ «p» : Matching .. ⊕ Σ j : Fin r.length, Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum]
  rw [List.ofFn_succ , auxLemma]
  apply w Fintype.sum_equiv finCongr List.length_ofFn
  intro j
  let s : Fin <| u n
  use j.val
  simpa using j.isLt
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [(by
    apply List.ext_getElem
    rw [List.length_eraseIdx_of_lt <| by simpa using s.isLt, List.length_ofFn, List.length_ofFn];
      omega
    intro i hi hi'
    let : Fin n
    use i
    simpa using hi'
    by_cases h : i < s.val
    rw [List.getElem_eraseIdx_of_lt hi h]
    simp only [List.getElem_ofFn]
    exact congrArg r X s.succAbove_of_castSucc_lt this h symm
    rw [List.getElem_eraseIdx_of_ge hi <| Nat.le_of_not_gt h]
    simp
    exact congrArg r X s.succAbove_of_le_castSucc this F Nat.le_of_not_gt h symm :
        V List.ofFn r eraseIdx s.val = List.ofFn (r <| s.succAbove ·))]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det κ n (l r : Fin n → α) :
    fullContractions κ F List.ofFn l F List.ofFn r =
      (-1 : «k») ^ n.choose 2 * (Matrix.of μ i j κ F l i <| r j).det := by
  induction n with
  | zero =>
    simp
    change ∑ _ : Unit, 1 = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp
    rw [show V Matrix.of _ submatrix Fin.succ j.succAbove =
      Matrix.of μ i s κ .. from rfl]
    ring

-- Fermion/WickSum
/-! # Summation of the cleared matching coefficients -/

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity  :=
  ∀ i j a b: State,i.Nonempty → i.card = j.card → weight a = weight b → Q s tail N atTop ∀
      α β: FockState N,α.val = a → β.val = b →
      (C 1 F «T» 1 ^ order F weight i F weight j *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^ M i.card j.card *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
        pairing i j * if a = b then 1 else 0

-- Fermion/FermionProduct
/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N } i j α β γ δ (L : ℕ) «w» : T F weight α.val ℤ - weight β.val +
    (weight γ.val - weight δ.val) = 0 → 2*L+2 = T F weight i ℤ +weight j →
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff «w» =
      blockMode i (-1-L-«w») α.val β.val * blockMode j «w» γ.val δ.val := by
  rw [(by
    ext
    rw [fieldMatrix,normal_matrix_apply,fieldWord,mixedNormal_coeff,← single_eq_C]
    simp [fieldExponent,-single_eq_C_mul_T, 
       Finsupp.single_apply, eq_comm] : fieldMatrix .. =
      «C» W amplitude Res i.sort α.val β.val), ← single_eq_C,
        AddMonoidAlgebra.coeff_single_mul_apply, 
    fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_coeff, listWeight_sort]
  simp  [fieldExponent,  blockMode]
  first | rfl | omega

-- Fermion/FermionExtract
/-! # Extracting the two shifted integer matrix products -/

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent : LaurentCrossingIdentity → TruncatedIdentity := by
  have auxLemma' a  : tail N atTop a ∈ V range N powerset
  filter_upwards [eventually_ge_atTop _] with N hN
  exact mem_powerset.mpr μ i hi mem_range.mpr <| mode_lt_weight hi |>.trans_le hN
  have auxLemma {N } i j hi 
    (hij : i.card = j.card) α β (hαβ : weight α.val = weight β.val) s :
    (C 1 F «T» 1 ^ order F weight i F weight j *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^ M i.card j.card *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
      truncatedRhs i j α.val β.val s N
  have auxLemma n «p» «w» :
    ((-1 : LaurentPolynomial ℤ)^n * «p»).coeff «w» = (-1)^n * p.coeff «w»
  rw [show _^n = «C» ((-1)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr
  simp  [ auxLemma, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum]
  let L := order F weight i <| weight j
  have hL := two_mul_order_add hi hij
  let localVal := -s-1-L+a
  let localVal' := s-a
  have : -1-L-localVal' = localVal
  ring
  congr 1
  trans ∑ «k» : FockState N, blockMode i localVal α.val k.val * blockMode j localVal' k.val β.val
  apply sum_congr rfl
  intro «k» _
  rw [coeff_field_pair i j α «k» «k» β L _ (by omega) hL, this]
  grind [sum_coe_sort]
  congr 1
  trans ∑ «k» : FockState N, blockMode j localVal' α.val k.val *
    blockMode i localVal k.val β.val
  apply sum_congr rfl
  intro «k» _
  rw [mul_comm _,
    coeff_field_pair i j «k» β α «k» L _ (by omega) hL, this, mul_comm]
  grind [sum_coe_sort]
  intro h i j a b hi hij s
  by_cases hab : weight a = weight b
  filter_upwards [h i j a b hi hij hab s, auxLemma' a, auxLemma' b] with N hN ha this
  exact hN ⟨a,ha⟩ ⟨b,this⟩ rfl rfl K symm.trans auxLemma i j hi hij _ _ hab s
  apply Eventually.of_forall
  intro N
  rw [ite_eq_right <| (hab <| congrArg weight ·), mul_zero]
  exact truncatedRhs_eq_zero_of_weight_ne hi hij hab .. |>.symm
