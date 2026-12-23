-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
section -- Fermion/WickFields
/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

variable {α «k» «E» : Type*} [CommRing «k»] [Ring «E»] [Algebra «k» «E»]
/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal «k» [CommRing «k»] [Algebra «k» «E»] («C» A : α → «E») : List α → «E»
  | [] => 1
  | f :: r => «C» f * normal «k» «C» A r + (-1 : «k») ^ r.length • (normal «k» «C» A r * A f)

variable («C» A : α → «E») (κ : α → α → «k»)
def contractions (x : α) (r : List α)  :=
  ∑ j : Fin r.length, ((-1) ^ j.val * κ x r[j.val]) • normal «k» «C» A F r.eraseIdx j.val
theorem contractions_cons x f r :
    contractions «C» A κ x (f :: r) = κ x f • normal «k» «C» A r -
      «C» f * contractions «C» A κ x r +
      (-1 : «k») ^ r.length • (contractions «C» A κ x r * A f) := by
  classical
  simp only [contractions, List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_zero,
    Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, normal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen : u V r.eraseIdx j.val length = r.length
  grind
  have hsign : (-1) ^ r.length = -(-1 : «k») ^ V r.eraseIdx j.val length
  grind
  simp_all [pow_succ, smul_add, smul_smul, mul_comm, mul_left_comm]

end

section -- Fermion/WickOrder
/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

variable {α : Type*}
/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l <| r.eraseIdx j.val

instance matchingFintype : (l r : List α) → Fintype <| Matching l r
  | [], _ => inferInstanceAs F Fintype Unit
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l <| r.eraseIdx j.val
    exact inferInstanceAs (Fintype <| _ ⊕ Σ _ , _)

namespace Matching
/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr mk _ m => residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {«k» } [CommRing «k»] (κ : α → α → «k») :
    {l r : List α} → Matching l r → «k»
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr mk j m =>
    (-1) ^ l.length * ((-1) ^ j.val * κ x r[j.val]) * weight κ m

/-- Erasing the two fields of a pair preserves the parity of the total length. -/
theorem residual_sign {«k» } [CommRing «k»] (l r : List α) (p : Matching l r) :
    (-1) ^ V residual p length = (-1) ^ l.length * (-1 : «k») ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    simpa [residual] using
      by grind
    rw [residual]
    have hlen : u V r.eraseIdx j.val length = r.length
    grind
    grind
end Matching

variable {«k» «E» : Type*} [CommRing «k»] [Ring «E»] [Algebra «k» «E»]
/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → «k») (H : List α → «E») (l r : List α)  :=
  ∑ p : Matching l r, p.weight κ • H p.residual
theorem wickSum_cons κ (H : List α → «E») x l r :
    wickSum κ H (x :: l) r = wickSum κ (H <| x :: ·) l r +
      ∑ j : Fin r.length, ((-1) ^ l.length * ((-1 : «k») ^ j.val * κ x r[j.val])) •
        wickSum κ H l F r.eraseIdx j.val := by
  unfold wickSum
  change ∑ p : Matching .. ⊕ Σ j : Fin r.length, Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]

variable («C» A : α → «E») (κ : α → α → «k»)
theorem wickSum_normal_cons x l r :
    wickSum κ (normal «k» «C» A <| x :: ·) l r =
      «C» x * wickSum κ W normal «k» «C» A l r + ((-1)^l.length * (-1 : «k»)^r.length) •
        (wickSum κ W normal «k» «C» A l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib, Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_comm]

variable (hac : R x y A x * «C» y + «C» y * A x = algebraMap «k» «E» G κ x y)
include hac
/-- The finite Wick expansion for two normal products. Each partial matching
contracts only pairs between the two blocks, and the remaining fields stay
inside a single normal product in their original order. -/
theorem normal_mul_normal (haa : R x y A x * A y + A y * A x = 0) l r :
    normal «k» «C» A l * normal «k» «C» A r =
      ∑ p : Matching l r, p.weight κ • normal «k» «C» A p.residual := by
  have auxLemma «C» A (κ : α → α → «k»)
    (hac : R x y A x * «C» y + «C» y * A x = algebraMap «k» «E» G κ x y)
    (haa : R x y A x * A y + A y * A x = 0) x r :
    A x * normal «k» «C» A r = (-1 : «k») ^ r.length • (normal «k» «C» A r * A x) +
      ∑ j : Fin r.length, ((-1) ^ j.val * κ x r[j.val]) • normal «k» «C» A F r.eraseIdx j.val
  change _ = _ + contractions ..
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    rw [contractions_cons, normal, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc <| A x,
      eq_sub_of_add_eq <| hac ..,
      sub_mul, mul_assoc _, ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      add_mul, smul_add, mul_assoc, eq_neg_of_add_eq_zero_left <| haa x f, mul_neg, smul_neg]
    abel
  change _ = wickSum ..
  induction l generalizing r with
  | nil =>
    change 1 * normal .. = ∑ _ : Unit, 1 • normal «k» «C» A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, auxLemma «C» A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]

/-- The reverse product indexed directly by the original matchings. Induct on
the same list as in the forward expansion, commuting creators instead of annihilators. -/
theorem wickSum_reverse (hcc : R x y «C» x * «C» y + «C» y * «C» x = 0) l r :
    wickSum (μ x y -κ y x) W normal «k» «C» A l r =
      (-1 : «k»)^ M l.length r.length • (normal «k» «C» A r * normal «k» «C» A l) := by
  have auxLemma (hac : R x y A x * «C» y + «C» y * A x = algebraMap «k» «E» G κ x y)
    (hcc : R x y «C» x * «C» y + «C» y * «C» x = 0) x r :
    (-1 : «k») ^ r.length • (normal «k» «C» A r * «C» x) = «C» x * normal «k» «C» A r +
      contractions «C» A (μ «u» v -κ v «u») x r
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    have hs («B» : «E») : (-1 : «k»)^r.length • (-1 : «k»)^r.length • «B» = «B»
    rw [smul_smul, ← mul_pow]; simp
    rw [contractions_cons, normal, List.length_cons, pow_succ, (by
      grind : contractions .. =
        (-1 : «k») ^ r.length • (normal «k» «C» A r * «C» x) - «C» x * normal «k» «C» A r)]
    simp only [mul_neg, mul_one, neg_smul, add_mul, smul_mul_assoc, smul_add, hs,
      mul_assoc, eq_sub_of_add_eq <| hac .., mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_add, sub_mul, smul_sub, mul_neg]
    rw [← mul_assoc _ <| «C» f, eq_neg_of_add_eq_zero_left <| hcc .., neg_mul, mul_assoc]
    abel
  induction l generalizing r with
  | nil =>
    change ∑ _ : Unit, 1 • normal «k» «C» A r = _
    simp [normal]
  | cons x l ih =>
    rw [wickSum_cons, wickSum_normal_cons]
    simp_rw [ih]
    conv_rhs =>
      rw [normal, List.length_cons, Nat.succ_mul, pow_add, mul_add, smul_add, ← mul_assoc,
        mul_smul, ← smul_mul_assoc, auxLemma hac hcc, add_mul, smul_add,
        mul_assoc, ← mul_smul_comm]
    rw [add_right_comm]
    congr 1
    congr
    rw [contractions, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, smul_smul, smul_smul,
      congrArg (l.length * ·) (by
      rw [List.length_eraseIdx_of_lt j.isLt]
      have := j.isLt
      omega : r.length = u V r.eraseIdx j.val length)]
    ring
    grind [mul_smul_comm, mul_assoc, smul_mul_assoc, smul_smul]
end

open Finset
section -- Fermion/CARWeighted
/-! # Fermionic anticommutation for finite superpositions of modes

A finite linear combination of creation or deletion modes preserves the
anticommutation rules by bilinearity. The mixed contraction is the scalar
dot product of the two coefficient families.
-/

variable {«k» «E» ι : Type*} [CommRing «k»] [Ring «E»] [Algebra «k» «E»] [Fintype ι]
/-- Bilinearity of the anticommutator over a finite set of modes. -/
theorem weighted_anticommutator (a c : ι → «E») (v «w» : ι → «k») :
    (S i v i • a i) * S j «w» j • c j + (S j «w» j • c j) * S i v i • a i =
      S i S j (v i * «w» j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm , ← Finset.sum_add_distrib]
  apply sum_congr rfl
  simp [Finset.sum_add_distrib, mul_comm]

/-- Two linear combinations of mutually anticommuting modes anticommute. -/
theorem weighted_same_modes (a : ι → «E») (h : R i j a i * a j + a j * a i = 0) (v «w» : ι → «k») :
    (S i v i • a i) * S j «w» j • a j + (S j «w» j • a j) * S i v i • a i = 0 := by
  simp_all [weighted_anticommutator]

/-- The mixed creation–deletion contraction is the scalar pairing of the coefficients. -/
theorem weighted_mixed_modes [DecidableEq ι] (a c : ι → «E»)
    (h : R i j a i * c j + c j * a i = if i = j then 1 else 0) (v «w» : ι → «k») :
    (S i v i • a i) * S j «w» j • c j + (S j «w» j • c j) * S i v i • a i =
      algebraMap «k» «E» (S i v i * «w» i) := by
  simp_all [weighted_anticommutator, smul_ite, Algebra.algebraMap_eq_smul_one]
end

-- Fermion/CARSign
/-! # Signs of the ordered fermion basis

Changing the occupation of mode `j` reverses the wedge sign at `i` exactly
when `j < i`.
-/

theorem wedgeSign_insert i {s j } : j ∉ s → wedgeSign i G insert j s = (if j < i then -1 else 1)
    * wedgeSign i s :=
  by
  intro hj
  by_cases hji : j < i
  simp [wedgeSign, filter_insert, hji, Finset.notMem_mono _ hj, pow_succ]
  grind [wedgeSign, filter_insert]

theorem wedgeSign_erase i {s j } : j ∈ s → wedgeSign i F s.erase j = (if j < i then -1 else 1)
    * wedgeSign i s :=
  by
  intro hj
  have h := wedgeSign_insert i (s := s.erase j) (j := j) <| by simp
  simp_all

section -- Fermion/Fock
/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

abbrev FockState N := ↥ V range N powerset
def FockState.erase {N } : FockState N → ℕ → FockState N := by
  intro «S» r
  use S.val.erase r
  grind
def FockState.insert {N } : FockState N → Fin N → FockState N := by
  intro «S» r
  use Insert.insert r.val S.val
  grind

variable (K) [CommRing K] {N}
section
variable (r : Fin N)
/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation: Matrix F FockState N F FockState N K:= Matrix.of μ α β if r.val ∈ α.val then if
    α.erase r = β then wedgeSign r α.val else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation := creation K r |>.transpose
end
section
variable (r) (α β : FockState N)
theorem creation_apply :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then T G wedgeSign r α.val K else 0 else 0 := rfl

theorem annihilation_apply :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then T G wedgeSign r α.val K else 0 := by
  change creation .. = _
  rw [creation_apply]
  simp  [Subtype.ext_iff,FockState.insert,FockState.erase]
  split_ifs
  all_goals try grind
  all_goals
    have h := wedgeSign_erase r   <| by assumption
    simp_all
end

section
variable (r : Fin N) («B» : Matrix ..) (α β : FockState N)
theorem creation_mul_apply :
    M G creation K r «B» α β =
      if r.val ∈ α.val then T G wedgeSign r α.val K * «B» F α.erase r β else 0 := by
  simp [Matrix.mul_apply, creation_apply, ite_mul]

theorem mul_annihilation_apply :
    M «B» G annihilation K r α β =
      if r.val ∈ β.val then «B» α F β.erase r * T G wedgeSign r β.val K else 0 := by
  simp [Matrix.mul_apply, annihilation, creation_apply, mul_ite]

theorem annihilation_mul_apply :
    M G annihilation K r «B» α β =
      if r.val ∈ α.val then 0 else T G wedgeSign r α.val K * «B» F α.insert r β := by
  simp [Matrix.mul_apply, annihilation_apply, ite_mul]
end

/-- Two creations anticommute, including the repeated-mode case. -/
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  simp  [creation_mul_apply, creation_apply]
  have herase r s : V α.erase r erase s = V α.erase s erase r := Subtype.ext erase_right_comm
  have hval r : V α.erase r val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  grind
  by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
    simp [hi, hj, hval, hij, Ne.symm hij, herase ..]
  split
  rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
  rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
  simp

/-- Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes. -/
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  have auxLemma i s : wedgeSign i s * wedgeSign i s = 1
  simp [wedgeSign, ← mul_pow]
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  subst s
  rw [ite_eq_left rfl, Matrix.one_apply]
  have hsq : wedgeSign r α.val * T G wedgeSign r α.val K = 1
  rw [← Int.cast_mul, auxLemma, Int.cast_one]
  by_cases h : r.val ∈ α.val
  simp [h, annihilation_apply, show α.erase r.val = α.val.erase r.val from rfl,
    (Subtype.ext <| insert_erase h : V α.erase r insert r = α), wedgeSign_erase .., mul_ite, hsq]
  simp [h, creation_apply, show V α.insert r val = insert .. from rfl,
    (Subtype.ext <| erase_insert h : V α.insert r erase r = α), wedgeSign_insert .., mul_ite, hsq]
  have hn : r.val ≠ s.val
  omega
  have hins : V α.insert r val = insert .. := rfl
  have hera : α.erase s.val = α.val.erase s.val := rfl
  rw [ite_eq_right hrs]
  by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
    simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, (Subtype.ext <|
      erase_insert_of_ne hn : V α.insert r erase s = V α.erase s insert r)]
  by_cases hb : V α.erase s insert r = β
  rw [ite_eq_left hb, ite_eq_left hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
  rcases lt_or_gt_of_ne hn with h | h
  simp [h, not_lt_of_gt h, mul_comm]
  simp [h, not_lt_of_gt h, mul_comm]
  grind
end

-- Fermion/WickContraction
/-! # Scalar contractions between finite fermionic fields -/

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel)  :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

noncomputable section
-- Fermion/WickFinite
/-! # Finite exterior-algebra matrices for the Laurent fields -/

section
variable (N) (f : FieldLabel)
/-- Creation part of a differentiated field with modes below `N`. -/
def creationField :=
  ∑ r : Fin N, creationCoeff f r.val • creation F LaurentPolynomial ℤ r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation F LaurentPolynomial ℤ r
end

-- Fermion/WickFiniteExpansion
/-! # Wick expansion of the truncated differentiated fields -/

theorem creationField_anticommute N f g :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ w creation_mul_creation LaurentPolynomial ℤ ..

theorem annihilationField_creationField N f g :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap _ _ W contractionPolynomial N f g :=
  weighted_mixed_modes _ _ w annihilation_mul_creation LaurentPolynomial ℤ ..

/-- Wick expansion for the actual exterior-algebra operators at finite cutoff. -/
theorem finite_normal_mul_normal N l r :
    normal F LaurentPolynomial ℤ F creationField N F annihilationField N l *
      normal F LaurentPolynomial ℤ F creationField N F annihilationField N r =
      ∑ p : Matching l r, p.weight F contractionPolynomial N •
        normal F LaurentPolynomial ℤ F creationField N F annihilationField N p.residual :=
  normal_mul_normal _ _ _ F annihilationField_creationField N (μ f g weighted_same_modes _
      (by
        intro i j
        simpa  [annihilation]
      using congrArg Matrix.transpose <| creation_mul_creation F LaurentPolynomial ℤ ..) ..) l r
