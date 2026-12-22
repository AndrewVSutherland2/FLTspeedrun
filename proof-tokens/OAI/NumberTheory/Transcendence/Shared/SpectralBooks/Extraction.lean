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

theorem sum_fock_modes {N } (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range fun r  ↦ if r ∈ S.val then g r else 0, ← Finset.sum_filter]
  congr 
  exact Finset.filter_mem_eq_inter.trans <| inter_eq_right.mpr <| mem_powerset.mp S.property

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply N l α β :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal _
    (fun f ↦ ∑ r : Fin N, creationCoeff .. • creation _ r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff .. • annihilation _ r)
    .. = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel := (I.sort ..).map <| Prod.mk side

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix N (side : Bool) (I : State)  :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) <| fieldWord side I

-- Fermion/WickCommutator
/-! # The finite supercommutator as a single sum over matchings

The two Wick expansions use the same matchings.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

/-- Entrywise supercommutator of the forward block at one and the second
block at the Laurent indeterminate. -/
theorem fieldMatrix_commutator_apply N i j α β :
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) <| fieldWord true j,
        (p.weight (contractionPolynomial N) - p.weight fun x y ↦ -contractionPolynomial N y x) *
          mixedNormal p.residual α.val β.val := by
  let l := fieldWord false i
  let r := fieldWord true j
  let n := normal (LaurentPolynomial ℤ) (creationField N) <| annihilationField N
  have h := congrArg (fun A => A α β) <| wickSum_reverse _ _ _
    (annihilationField_creationField N) (creationField_anticommute N) l r
  simp only [Matrix.smul_apply, smul_eq_mul, show l.length = i.card by simp [l, fieldWord],
    show r.length = j.card by simp [r, fieldWord]] at h
  change (n l * n r) α β - _ * (n r * n l) α β = _
  rw [← h, finite_normal_mul_normal ..]
  simp only [wickSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
     Finset.sum_sub_distrib, normal_matrix_apply, sub_mul, n, l, r]

-- Fermion/WickDeterminant
/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

variable {α k : Type*} [CommRing k]
/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α)  :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0
theorem fullContractions_cons κ x (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, (-1) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val]) *
        fullContractions κ l (r.eraseIdx j.val) := by
  unfold fullContractions
  change ∑ p : Matching .. ⊕ Σ j : Fin r.length, Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]

theorem eraseIdx_ofFn {n } (r : Fin _ → α) (j : Fin <| n+1) :
    (List.ofFn r).eraseIdx j.val = List.ofFn fun t ↦ r <| j.succAbove t := by
  apply List.ext_getElem
  rw [List.length_eraseIdx_of_lt <| by simpa using j.isLt, List.length_ofFn, List.length_ofFn];
    omega
  intro i hi hi'
  let t : Fin n
  use i
  simpa using hi'
  by_cases h : i < j.val
  rw [List.getElem_eraseIdx_of_lt hi h]
  simp only [List.getElem_ofFn]
  exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
  rw [List.getElem_eraseIdx_of_ge hi <| Nat.le_of_not_gt h]
  simp
  exact congrArg r (j.succAbove_of_le_castSucc t <| Nat.le_of_not_gt h).symm

theorem fullContractions_step κ {n } (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j , (-1)^n * ((-1 : k)^j.val * κ (l 0) (r j)) *
        fullContractions κ (List.ofFn fun t ↦ l t.succ)
          (List.ofFn fun t ↦ r <| j.succAbove t) := by
  rw [List.ofFn_succ , fullContractions_cons]
  apply Fintype.sum_equiv <| finCongr <| List.length_ofFn 
  intro j
  let s : Fin <| n+1
  use j.val
  simpa using j.isLt
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [eraseIdx_ofFn r s]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det κ n (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of fun i j ↦ κ (l i) <| r j).det := by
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
    rw [show (Matrix.of _).submatrix Fin.succ j.succAbove =
      Matrix.of fun i s ↦ κ .. from rfl]
    ring

theorem sorted_ofFn (S : Finset ℕ) {n } (h : S.card = n) :
    S.sort .. = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem <;> simp [h, Finset.orderEmbOfFin_apply]

/-- For two equal-cardinality occupation states, the scalar from the full
contractions is the manuscript's signed integral Pascal minor. -/
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions (fun f g  ↦ kernelNumerator f.2 g.2)
      (fieldWord false I) (fieldWord true J) = pairing I J := by
  rw [fieldWord, fieldWord, sorted_ofFn .., sorted_ofFn ..,
    List.map_ofFn, List.map_ofFn, fullContractions_eq_det]
  let A  :=
    Matrix.of fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      <| I.orderEmbOfFin rfl i : ℤ)
  let v i  := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of fun i j ↦ v i * A ..).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add,
    Finset.prod_pow_eq_pow_sum, (by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl : ∑ i , I.orderEmbOfFin rfl i = ∑ i ∈ I, i), mul_assoc]

-- Fermion/WickSum
/-! # Summation of the cleared matching coefficients -/

/-- The energy of the tagged, sorted list agrees with the state's energy. -/
theorem wordWeight_fieldWord i b : wordWeight (fieldWord b i) = weight i := by
  simp  [wordWeight, fieldWord, List.map_map]
  change (Multiset.map _ (i.sort _ : Multiset ℕ)).sum = _
  simp
  rfl

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity  :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s ,
    ∀ᶠ N  in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      ((1 - T 1) ^ order (weight i) (weight j) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^(i.card*j.card) *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
        pairing i j * if a = b then 1 else 0

/-- At each Laurent coefficient, clearing the poles kills all partial
matchings. The surviving full matchings contribute their signed Pascal
determinant times the identity in the input and output states. -/
theorem laurentCrossingIdentity : LaurentCrossingIdentity := by
  intro i j a b hi hij _ s
  have htag x c : ∀ f ∈ fieldWord c x, f.1 = c
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
  rfl
  filter_upwards [eventually_all.mpr
    fun p : Matching .. =>
      p.eventually_clear_term (by
    rw [wordWeight_fieldWord, wordWeight_fieldWord]
    exact_mod_cast two_mul_order_add hi hij) (htag i false) (htag j true) ..] with N hN
  intro α β ha hb
  rw [fieldMatrix_commutator_apply .., ← fullContractions_kernelNumerator i j hij.symm]
  simp only [ha, hb, fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub,
      Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl fun p _ ↦ hN p

-- Fermion/FermionProduct
/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N } i j α β γ δ (L : ℕ) w
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*L+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [(by
    ext 
    rw [fieldMatrix,normal_matrix_apply,fieldWord,mixedNormal_coeff,← single_eq_C]
    simp [fieldExponent,-single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
       Finsupp.single_apply, eq_comm] : fieldMatrix .. =
      C (amplitude (i.sort ..) α.val β.val)), ← single_eq_C,
        AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add,
    fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_coeff, listWeight_sort]
  simp  [fieldExponent, ite_true, blockMode]
  first | rfl | omega

-- Fermion/FermionExtract
/-! # Extracting the two shifted integer matrix products -/

theorem coeff_sign_mul n p w :
    ((-1 : LaurentPolynomial ℤ)^n * p).coeff w = (-1)^n * p.coeff w := by
  rw [show (-1)^n = C ((-1)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

theorem coeff_supercomm {N } i j (hi : i.Nonempty)
    (hij : i.card = j.card) α β (hαβ : weight α.val = weight β.val) s :
    ((1 - T 1) ^ order (weight i) (weight j) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^(i.card*j.card) *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) <| weight j
  have hL := two_mul_order_add hi hij
  have hb : -1-L-(s-a) = -s-1-L+a
  ring
  congr 1
  trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val * blockMode j (s-a) k.val β.val
  apply sum_congr rfl
  intro k _
  rw [coeff_field_pair i j α k k β L _ (by omega) hL, hb]
  grind [sum_coe_sort]
  congr 1
  trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
    blockMode i (-s-1-L+a) k.val β.val
  apply sum_congr rfl
  intro k _
  rw [mul_comm _,
    coeff_field_pair i j k β α k L _ (by omega) hL, hb, mul_comm]
  grind [sum_coe_sort]

theorem eventually_fits (a : State) : ∀ᶠ N  in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop _] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr <| (mode_lt_weight hi).trans_le hN

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  by_cases hab : weight a = weight b
  filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
  exact (hN ⟨a,ha⟩ ⟨b,hb⟩ rfl rfl).symm.trans <| coeff_supercomm i j hi hij _ _ hab s
  apply Eventually.of_forall
  intro N
  rw [ite_eq_right <| fun he ↦ hab <| congrArg weight he, mul_zero]
  exact (truncatedRhs_eq_zero_of_weight_ne hi hij hab ..).symm
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
