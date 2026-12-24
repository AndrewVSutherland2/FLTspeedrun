import FLT.Terms
noncomputable section
section
-- Revised for ShortFLT6, adapted from OpenAI.

/-! # Principal-minor form of Cauchy–Binet

Taking the leading coefficient after swapping the factors in det(1+XAB)
gives the required sum over subsets without choosing enumerations. -/
end

section
open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

-- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

abbrev _root_.SpectralBooks.Fermion.State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def _root_.Finset.fermionWeight («S» : SpectralBooks.Fermion.State)  := ∑ i ∈ «S», u M 2 i

variable {«S» i}
theorem _root_.Membership.mem.mode_lt_weight : i ∈ «S» → i < Finset.fermionWeight «S» := by
  intro hi
  have := hi.single_le_sum (f := (2*·+1)) <| by simp
  grind [Finset.fermionWeight]

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def _root_.Int.states' («B» : ℤ)  := B.toNat.range.powerset.filter (Finset.fermionWeight · ≤ «B»)

@[simp] theorem _root_.SpectralBooks.Fermion.mem_states {«B» } : «S» ∈ Int.states' «B» ↔
    «S».fermionWeight ≤ «B» := by
  simp  [Int.states', mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact names h i hi mem_range.mpr p hi.mode_lt_weight.trans_le by omega

abbrev _root_.Nat.fermionLabel (H : ℕ) := ↥F V Int.states' H erase ∅

-- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

abbrev _root_.SpectralBooks.Fermion.ModeMatrix := SpectralBooks.Fermion.State → ℤ →
    SpectralBooks.Fermion.State → FnZ SpectralBooks.Fermion.State

def _root_.Nat.fermionOrder «w» v := B «w» v/2 - 1

def _root_.Nat.multiplier (L a : ℕ)  := J M 1^a * T F L.choose a ℤ

variable (H «E» : ℕ)
abbrev _root_.Nat.PlusStates s := ↥ F Int.states' B B «E» H   M 2 s

abbrev _root_.Nat.MinusStates s := ↥ F Int.states' C B «E» H   M 2 s

variable («C» : SpectralBooks.Fermion.State → SpectralBooks.Fermion.State → ℤ) (Y :
    SpectralBooks.Fermion.ModeMatrix)
/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def _root_.Function.CoefficientIdentity :=
  ∀ (H «E» : ℕ) s (i j : H.fermionLabel) (_ : i.val.card = j.val.card)
    (α β : ↥ F Int.states' «E»),
    let := i.val.fermionWeight.fermionOrder j.val.fermionWeight
    «C» i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin u H, this.multiplier a *
        (∑ «k» : H.PlusStates «E» s,
            Y i.val (-s-1-this+a) α.val k.val * Y j.val C s a k.val β.val -
          J M 1^ M i.val.card j.val.card * ∑ «k» : H.MinusStates «E» s,
            Y j.val C s a α.val k.val * Y i.val (-s-1-this+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure _root_.SpectralBooks.Fermion.Factors (I A «P» «M» : Type*) where
  (plusLeft plusRight : I → A → «P» → ℤ)
  (minusLeft minusRight : I → A → «M» → ℤ)

variable {I A «P» «M»}
def _root_.SpectralBooks.Fermion.Factors.entry [Fintype «P»] [Fintype «M»] («F» :
    SpectralBooks.Fermion.Factors I A «P» «M»)
    (i j : I) (α β : A)  :=
  S «k» F.plusLeft i α «k» * F.plusRight j β «k» +
    S «k» F.minusLeft i β «k» * F.minusRight j α «k»

abbrev _root_.Nat.BlockTag H := Fin u H × Fin u H

-- 24

def _root_.Nat.fermionLabel.fermionTag {H } (j : H.fermionLabel) : Nat.BlockTag H := by
  have : j.val.fermionWeight ≤ H
  exact_mod_cast SpectralBooks.Fermion.mem_states.mp j.property.mem_of_mem_erase
  exact
    (mk j.val.card Nat.lt_succ_of_le <| (by
    simpa  [Finset.fermionWeight] using
      Finset.sum_le_sum  (f := fun _ : ℕ ↦ 1) (g := (2*·+1))
        <| by simp : j.val.card ≤ Finset.fermionWeight j.val) R this,
   mk _ this.lt_succ_of_le)

abbrev _root_.Nat.Channel H («K» : Type*) := Nat.BlockTag H × Fin u H × «K»

def _root_.Function.fermionSplit (H «E» : ℕ) s :
    SpectralBooks.Fermion.Factors H.fermionLabel (↥ F Int.states' «E») F H.Channel G H.PlusStates
        «E» s F H.Channel G
        H.MinusStates «E» s where
  plusLeft i α «k» :=
    let := i.val.fermionWeight.fermionOrder «k».1.2.val
    if i.val.card = «k».1.1.val then
      this.multiplier «k».2.1 * Y i.val (-s-1-this+«k».2.1) α.val «k».2.2.val else 0
  plusRight j β «k» :=
    if «k».1 = j.fermionTag then Y j.val C s «k».2.1 «k».2.2.val β.val else 0
  minusLeft i β «k» :=
    let := i.val.fermionWeight.fermionOrder «k».1.2.val
    if i.val.card = «k».1.1.val then
      -this.multiplier «k».2.1 * J M 1^ M i.val.card «k».1.1.val *
        Y i.val (-s-1-this+«k».2.1) «k».2.2.val β.val else 0
  minusRight j α «k» :=
    if «k».1 = j.fermionTag then Y j.val C s «k».2.1 α.val «k».2.2.val else 0

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def _root_.SpectralBooks.Fermion.Factors.rowMap [Fintype I] : SpectralBooks.Fermion.Factors I A «P»
    «M» → Matrix I I ℤ → SpectralBooks.Fermion.Factors I A «P» «M» :=
    μ «F» «B» ⟨names i α «k» S l «B» i l * F.plusLeft l α «k»,
        F.plusRight, names i β «k» S l «B» i l * F.minusLeft l β «k», F.minusRight⟩

-- Fermion/Pascal

/-! # Pascal minors in the integral fermion pairing -/

variable (f : ℕ → ℕ → ℤ) (I «J» : Finset ℕ)
/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def _root_.Finset.stateMinor :=
  if h : J.card = I.card then
    (Matrix.of μ i j f G I.orderEmbOfFin rfl i <| J.orderEmbOfFin h j).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def _root_.Finset.pascalMinor := Finset.stateMinor μ i j i.choose j

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def _root_.Finset.pairingSign := J M 1 ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def _root_.Finset.pairing :=
  I.pairingSign * I.stateMinor (μ i j i+j |>.choose i) «J»

-- Fermion/PascalBinet

/-! # Cauchy–Binet factorization of the fermion Gram minors -/

-- Fermion/PascalTriangular

/-! # The energy filtration of the exterior Pascal matrix -/

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem _root_.SpectralBooks.Fermion.pascalMinor_self : Finset.pascalMinor I I = 1 := by
  rw [Finset.pascalMinor, Finset.stateMinor, dite_eq_left rfl, Matrix.det_of_isLowerTriangular]
  simp
  intro i j hij
  change i < j at hij
  simp [Nat.choose_eq_zero_of_lt <| I.orderEmbOfFin rfl |>.strictMono hij]

-- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

noncomputable def _root_.Nat.pascalMatrix : Matrix H.fermionLabel F Nat.fermionLabel H ℤ :=
  Matrix.of μ i j i.val.pascalMinor j.val

/-- The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem _root_.Nat.pairing_left_inverse :
    ∃ A : Matrix H.fermionLabel H.fermionLabel ℤ,
      A * Matrix.of (fun i j : Nat.fermionLabel H ↦ i.val.pairing j.val) = 1 := by
  have gram {N I «J» } : I ⊆ N.range → I.stateMinor (μ i j i + j |>.choose i) «J» =
      ∑ «S» ∈ V range N powerset, I.pascalMinor «S» * «J».pascalMinor «S»
  swap
  have hw {I «J»}: Finset.pascalMinor I «J» ≠ 0 → I
    = «J» ∨ «J».fermionWeight
    < I.fermionWeight
  swap
  have auxLemma' : H.pascalMatrix.det = 1
  let rank i := toLex fee i.val.fermionWeight G Fintype.equivFin H.fermionLabel i
  let:= LinearOrder.lift' rank J P e V Fintype.equivFin _ injective w Prod.mk.inj
      toLex.injective e
  rw [Matrix.det_of_isLowerTriangular]
  simp [Nat.pascalMatrix]
  intro i j hij
  by_contra hn
  exact V hw hn elim (hij.ne <| congrArg rank <| Subtype.ext ·) F not_lt_of_ge W
      Prod.Lex.monotone_fst F rank i F rank j hij.le
  have :
    Matrix.of (μ i j Finset.pairing ..) =
      Matrix.diagonal (fun i : H.fermionLabel ↦ i.val.pairingSign) *
        M H.pascalMatrix H.pascalMatrix.transpose
  ext i j
  simp
  simp only [Matrix.of_apply, Finset.pairing, Matrix.mul_apply, Matrix.transpose_apply,
      Nat.pascalMatrix]
  congr
  have hset {«S» } (hS : «S» ∈ V Int.states' H erase ∅) : «S» ⊆ H.range
  exact μ «k» hk mem_range.mpr p hk.mode_lt_weight.trans_le by simp_all
  rw [gram <| hset i.property, Finset.sum_coe_sort _ ν «S» i.val.pascalMinor «S» *
      j.val.pascalMinor «S»]
  symm
  apply sum_subset <| by grind
  intro «S» _ hS
  by_contra hn
  have := mul_ne_zero_iff.mp hn |>.1
  by_contra e
  apply this
  simp [Finset.pascalMinor, Finset.stateMinor, e]
  have := hw this
  simp at hS
  have := SpectralBooks.Fermion.mem_states.mp i.property.mem_of_mem_erase
  grind
  apply IsUnit.exists_left_inv
  simp [Matrix.isUnit_iff_isUnit_det,this,auxLemma',Matrix.det_diagonal]
  exact J P _ isUnit_one.neg.pow _
  intro h
  by_cases hc : J.card = I.card
  simp [Finset.pascalMinor, Finset.stateMinor, hc, Matrix.det_apply'] at h
  let receipt σ _ hσ := exists_ne_zero_of_sum_ne_zero h
  have hle i : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl F σ i
  by_contra!
  have := prod_ne_zero_iff.mp J receipt mul_ne_zero_iff.mp hσ i <| mem_univ i
  grind
  by_cases heq : Q i J.orderEmbOfFin hc i = I.orderEmbOfFin rfl F σ i
  left
  symm
  apply eq_of_subset_of_card_le _ hc.ge
  intro n hn
  let mk i hi := J.orderIsoOfFin hc |>.surjective mk n hn
  have : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
  simpa  [← this, heq]
  right
  have enum («S» : Finset ℕ) {«k» } h :
    «S».fermionWeight = ∑ i : Fin «k», u M 2 G S.orderEmbOfFin h i
  simpa [Finset.fermionWeight] using univ.sum_map V S.orderEmbOfFin h toEmbedding (ν j u M 2 j)
  rw [enum «J» hc, enum I rfl,
    ← Equiv.sum_comp σ (2 * I.orderEmbOfFin rfl · + 1)]
  apply sum_lt_sum <| by grind
  grind
  simp_all [Finset.pascalMinor, Finset.stateMinor]
  have hm f {I «J» «k» }
    hI hJ :
    Finset.stateMinor f I «J» =
      (Matrix.of fun i j : Fin «k» ↦ f G I.orderEmbOfFin hI i <| J.orderEmbOfFin hJ j).det
  swap
  have gram {i j } (hi : i < N) : ∑ «k» ∈ N.range, i.choose «k» * T F j.choose «k» ℤ = (i
    + j).choose i
  swap
  intro hI
  by_cases hJ : J.card = I.card
  let A : Matrix _ N.Fin ℤ :=
    Matrix.of μ i «k» X I.orderEmbOfFin rfl i choose «k»
  let «B» : Matrix _ N.Fin ℤ :=
    Matrix.of μ j «k» X J.orderEmbOfFin hJ j choose «k»
  rw [(by
    rw [hm ..]
    congr
    ext
    exact (Fin.sum_univ_eq_sum_range .. R gram w mem_range.mp hI (by simp)).symm :
        Finset.stateMinor .. = (A * B.transpose).det)]
  have := congrArg (fun «p» : Polynomial ℤ => p.coeff F Fintype.card
      I.card.Fin) G Matrix.det_one_add_mul_comm ((Polynomial.X : Polynomial ℤ) • A.map
      Polynomial.C) F B.transpose.map Polynomial.C
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors] at this
  rw [← card_univ, powersetCard_self, sum_singleton, card_univ, Fintype.card_fin] at this
  refine Eq.trans X Matrix.det_submatrix_equiv_self F Equiv.subtypeUnivEquiv Finset.mem_univ _ symm
      F this.trans J
  let «F» := ν «S» I.pascalMinor «S» * «J».pascalMinor «S»
  trans ∑ «S» ∈ N.range.powersetCard I.card, «F» «S»
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  apply rfl.sum_congr
  intro «S» hS
  have hc := mem_powersetCard.mp hS |>.2
  let := S.orderEmbOfFin hc
  rw [← Matrix.det_submatrix_equiv_self V S.orderIsoOfFin hc toEquiv]
  erw [← B.transpose.submatrix_mul_equiv A this eK Equiv.refl this, Matrix.det_mul]
  erw [Matrix.det_transpose, mul_comm]
  unfold «F» Finset.pascalMinor
  rw [hm _ rfl <| by simp_all,
    hm _ hJ <| by simp_all]
  have this i : T F this i ℕ = V S.map Fin.valEmbedding orderEmbOfFin (by simp_all) i
  apply congrFun w P orderEmbOfFin_unique Fin.val_strictMono.comp this.strictMono
  exact ν j Finset.mem_map.mpr receipt _ Res S.orderEmbOfFin_mem rfl
  congr 2 <;> ext  <;>
    simp  [A, «B», this, this]
  apply sum_subset
  grind
  intro «S» hS hout
  simp [«F», Finset.pascalMinor, Finset.stateMinor, (by grind : S.card ≠ I.card)]
  rw [Finset.stateMinor, hJ.dite_eq_right]
  symm
  apply sum_eq_zero
  intro «S» _
  unfold Finset.pascalMinor Finset.stateMinor
  split_ifs <;> grind
  rw [i.add_comm j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  symm
  apply sum_subset_zero_on_sdiff <| by grind
  grind
  intro «k» hk
  rw [Nat.choose_symm <| mem_range_succ_iff.mp hk, mul_comm]
  subst «k»
  simp_all [Finset.stateMinor, dite_eq_left]

-- Fermion/WickModes

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def _root_.Finset.wedgeSign (r : ℕ) («S» : SpectralBooks.Fermion.State)  := J M 1 ^ V S.filter (· <
    r) card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def _root_.Nat.negativeChoose (r j : ℕ)  := J M 1 ^ j * (r+j |>.choose j : ℤ)

/-- Evaluate the field at one. A fixed matrix entry has just one possible degree. -/
def _root_.SpectralBooks.Fermion.State.amplitude : List ℕ →
    SpectralBooks.Fermion.State → FnZ SpectralBooks.Fermion.State
  | [], α, β => if α = β then 1 else 0
  | j :: l, α, β =>
      ∑ r ∈ α, r.choose j * α.wedgeSign r * State.amplitude l F α.erase r β +
      J M 1 ^ l.length * ∑ r ∈ β, r.negativeChoose j * β.wedgeSign r * State.amplitude l α F β.erase
          r

/-- Doubled degrees avoid a division and exclude the wrong parity automatically. -/
def _root_.SpectralBooks.Fermion.State.blockMode (I : SpectralBooks.Fermion.State)
    (b : ℤ) (α β : SpectralBooks.Fermion.State)  :=
  if α.fermionWeight - β.fermionWeight - I.fermionWeight = 2*b then α.amplitude Res I.sort β else 0

-- Fermion/FermionCutoff

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def
    _root_.SpectralBooks.Fermion.State.truncatedRhs (i j α β
    : SpectralBooks.Fermion.State) (s : ℤ) (N : ℕ)  :=
  let := i.fermionWeight.fermionOrder j.fermionWeight
  ∑ a ∈ range u this, this.multiplier a *
    (∑ «k» ∈ N.range.powerset, i.blockMode (-s-1-this+a) α «k» * j.blockMode C s a «k» β -
      J M 1^ M i.card j.card * ∑ «k» ∈ N.range.powerset,
        j.blockMode C s a α «k» * i.blockMode (-s-1-this+a) «k» β)

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def _root_.SpectralBooks.Fermion.TruncatedIdentity  :=
  ∀ (i j α β : SpectralBooks.Fermion.State) (_ : i.Nonempty) (_ : i.card = j.card) s,
    tail N Filter.atTop i.pairing j * (if α = β then 1 else 0) = i.truncatedRhs j α β s N

-- 59
-- 59

/-- Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem _root_.SpectralBooks.Fermion.coefficientIdentity_of_truncated :
    SpectralBooks.Fermion.TruncatedIdentity →
    Finset.pairing.CoefficientIdentity SpectralBooks.Fermion.State.blockMode :=
  by
  intro h H «E» s i j hij α β
  have := SpectralBooks.Fermion.mem_states.mp i.property.mem_of_mem_erase
  have := SpectralBooks.Fermion.mem_states.mp j.property.mem_of_mem_erase
  have := SpectralBooks.Fermion.mem_states.mp β.property
  let := i.val.fermionWeight.fermionOrder j.val.fermionWeight
  let localVal := «E»+H-2*s
  let localVal' := «E»+H+2*s
  let receipt N hN hN' := h i.val j.val α.val β.val (by
      grind) hij s |>.and F Filter.eventually_ge_atTop G Max.max localVal'.toNat localVal.toNat
          |>.exists
  -- Restrict either product to its energy window before padding the multiplier.
  have cut («B» : ℤ) (hB : «B» ≤ N) I «J» b c
      (hc : β.val.fermionWeight + 2 * c + «J».fermionWeight ≤ «B») :
      ∑ «k» ∈ N.range.powerset, I.blockMode b α.val «k» * SpectralBooks.Fermion.State.blockMode «J»
          c «k» β.val =
      ∑ «k» : «B».states', SpectralBooks.Fermion.State.blockMode I b .. *
          SpectralBooks.Fermion.State.blockMode ..
  rw [sum_coe_sort _ ν «k» I.blockMode b α.val «k» * «J».blockMode c «k» β.val]
  refine (sum_subset (by
    intro «S» hS
    apply mem_powerset.mpr
    intro i hi
    have := SpectralBooks.Fermion.mem_states.mp hS
    exact mem_range.mpr p hi.mode_lt_weight.trans_le by omega) names «k» _ hk
        mul_eq_zero_of_right _ J).symm
  apply by_contra
  intro h
  apply hk
  apply SpectralBooks.Fermion.mem_states.mpr
  grind [SpectralBooks.Fermion.State.blockMode]
  rw [rfl.if_congr Res Subtype.ext_iff rfl, hN]
  let term a := this.multiplier a *
    (∑ «k» : H.PlusStates «E» s,
       i.val.blockMode (-s-1-this+a) α.val k.val * j.val.blockMode C s a k.val β.val -
      J M 1^ M i.val.card j.val.card * ∑ «k» : H.MinusStates «E» s,
       j.val.blockMode C s a α.val k.val * i.val.blockMode (-s-1-this+a) k.val β.val)
  change _ = ∑ a : Fin _, term a
  rw [Fin.sum_univ_eq_sum_range]
  unfold term
  apply Finset.sum_subset_zero_on_sdiff w range_mono Nat.succ_le_succ (by
    dsimp [this, Nat.fermionOrder]; omega : this ≤ H)
  simp_all [Nat.multiplier, Nat.choose_eq_zero_of_lt]
  intro a ha
  have := mem_range_succ_iff.mp ha
  rw [cut localVal' (by omega) i.val j.val _ _ <| by omega,
    cut localVal (by omega) j.val i.val _ _ <| by omega]

-- Fermion/WickPolynomial

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev _root_.SpectralBooks.Fermion.FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def _root_.Bool.fieldExponent (side : Bool) (d : ℤ)  := if side then d else 0

variable (f : SpectralBooks.Fermion.FieldLabel) (r : ℕ)
def _root_.Nat.creationCoeff :=
  LaurentPolynomial.C T F r.choose f.2 ℤ * LaurentPolynomial.T F f.1.fieldExponent C r f.2

def _root_.Nat.annihilationCoeff :=
  LaurentPolynomial.C F r.negativeChoose f.2 * LaurentPolynomial.T F f.1.fieldExponent (-r - 1 -
      f.2)

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def _root_.Finset.mixedNormal : List SpectralBooks.Fermion.FieldLabel → SpectralBooks.Fermion.State
    → SpectralBooks.Fermion.State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    ∑ r ∈ α, r.creationCoeff f * LaurentPolynomial.C F α.wedgeSign r * Finset.mixedNormal l F
        α.erase r β +
    J M 1 ^ l.length * ∑ r ∈ β,
      r.annihilationCoeff f * LaurentPolynomial.C F β.wedgeSign r * Finset.mixedNormal l α F
          β.erase r

def _root_.List.listWeight (l : List ℕ) := l.map (2*·+1) |>.sum

theorem _root_.SpectralBooks.Fermion.listWeight_sort I : I.sort.listWeight .. =
    Finset.fermionWeight I := by
  change X Multiset.map _ (I.sort _ : Multiset ℕ) sum = _
  simp
  rfl

-- 71

/-- Read the coefficient directly, keeping only the doubled energy difference.
Both choices of the variable use the same integer amplitude. -/
theorem _root_.SpectralBooks.Fermion.mixedNormal_coeff side l α β b :
    X α.mixedNormal w l.map Prod.mk side β coeff b =
      if side.fieldExponent (α.fermionWeight - β.fermionWeight - l.listWeight) = 2*b
      then SpectralBooks.Fermion.State.amplitude l α β else 0 := by
  induction l generalizing α β b
  by_cases e : α = β
  simp [Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude, e, Bool.fieldExponent,
      List.listWeight,
      -LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  simp_all [Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude]
  rename_i j l ih
  rw [List.map_cons, Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude, List.length_map,
    show J M 1^l.length = LaurentPolynomial.C J G J M 1 l.length by simp]
  have cond «P» [Decidable «P»] (x y : ℤ) :
      (if «P» then x+y else 0) = (if «P» then x else 0) + if «P» then y else 0
  grind
  simp only [Nat.creationCoeff, Nat.annihilationCoeff, ← LaurentPolynomial.single_eq_C_mul_T]
  simp only [← LaurentPolynomial.single_eq_C, mul_assoc,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ih,
    cond, ite_sum_zero, ← mul_ite_zero]
  rw [show List.listWeight (j :: l) = u M 2 j  + l.listWeight from rfl]
  congr 1
  all_goals
    first | apply rfl.sum_congr | congr 1; apply rfl.sum_congr
    intro r hr
    have := Finset.sum_erase_add _ (ν i u M 2 i) hr
    grind [Bool.fieldExponent, Finset.fermionWeight]

-- Fermion/FermionBalanced

/-! # Energy conservation in the truncated crossing identity -/

/-- The two field weights determine the multiplier degree exactly. -/
theorem _root_.Finset.Nonempty.two_mul_order_add {j } : i.Nonempty → i.card = j.card → 2 *
    i.fermionWeight.fermionOrder j.fermionWeight
    + 2 = T F Finset.fermionWeight i ℤ + Finset.fermionWeight j :=
  by
  have hw «S» : «S».fermionWeight = 2 * ∑ «k» ∈ «S», «k» + S.card
  simp [Finset.fermionWeight, sum_add_distrib, mul_sum]
  grind [card_pos, Nat.fermionOrder]
end

section
open Finset -- Fermion/CARWeighted

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Abstract Wick expansion, reversal and CAR

Part of the shifted crossing proof.
-/

-- Fermion/WickFields

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

variable {α «k» «E» : Type*} [CommRing «k»] [Ring «E»] [Algebra «k» «E»]
/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def _root_.Function.fermionNormal «k» [CommRing «k»] [Algebra «k» «E»] («C» A : α → «E») : List α →
    «E»
  | [] => 1
  | f :: r => «C» f * Function.fermionNormal «k» «C» A r + (-1 : «k») ^ r.length •
      (Function.fermionNormal «k» «C» A r * A f)

variable («C» A : α → «E») (κ : α → α → «k») (x : α)
def _root_.Function.contractions (r : List α)  :=
  ∑ j : r.length.Fin, (J M 1 ^ j.val * κ x r[j.val]) • «C».fermionNormal «k» A F r.eraseIdx j.val

theorem _root_.SpectralBooks.Fermion.contractions_cons f r :
    «C».contractions A κ x (f :: r) = κ x f • «C».fermionNormal «k» A r -
      «C» f * «C».contractions A κ x r +
      (-1 : «k») ^ r.length • («C».contractions A κ x r * A f) := by
  simp only [Function.contractions, List.length_cons]
  simp [Fin.sum_univ_succ, Function.fermionNormal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  congr with j
  have : u V r.eraseIdx j.val length = r.length
  grind
  have : J M 1 ^ r.length = -(-1 : «k») ^ V r.eraseIdx j.val length
  grind
  simp_all [pow_succ, smul_add, smul_smul, mul_comm, mul_left_comm]

-- Fermion/WickOrder

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

/-- Partial bipartite matchings of the positions of two words. -/
def _root_.List.Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => List.Matching l r ⊕ Σ j : r.length.Fin, List.Matching l <| r.eraseIdx j.val

instance _root_.SpectralBooks.Fermion.matchingFintype : (l r : List α) → Fintype <| List.Matching l
    r
  | [], _ => inferInstanceAs F Fintype Unit
  | _ :: l, r => by
    letI := SpectralBooks.Fermion.matchingFintype l r
    letI (j : r.length.Fin) := SpectralBooks.Fermion.matchingFintype l <| r.eraseIdx j.val
    exact inferInstanceAs p Fintype _ ⊕ Σ _ , _

/-- All unmatched fields, in their original order across both blocks. -/
def _root_.List.Matching.residual : {l r : List α} → l.Matching r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: List.Matching.residual m
  | _ :: _, _, .inr mk _ m => List.Matching.residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def _root_.List.Matching.weight {«k» } [CommRing «k»] (κ : α → α → «k») :
    {l r : List α} → l.Matching r → «k»
  | [], _, _ => 1
  | _ :: _, _, .inl m => List.Matching.weight κ m
  | x :: l, r, .inr mk j m =>
    J M 1 ^ l.length * (J M 1 ^ j.val * κ x r[j.val]) * List.Matching.weight κ m

variable (H : List α → «E») (l r : List α)
/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def _root_.Function.wickSum :=
  ∑ «p» : l.Matching r, p.weight κ • H p.residual

theorem _root_.SpectralBooks.Fermion.wickSum_cons x l r :
    κ.wickSum H (x :: l) r = κ.wickSum (H <| x :: ·) l r +
      ∑ j : r.length.Fin, (J M 1 ^ l.length * ((-1 : «k») ^ j.val * κ x r[j.val])) •
        Function.wickSum κ H l F r.eraseIdx j.val := by
  unfold Function.wickSum
  change ∑ «p» : List.Matching .. ⊕ Σ j : r.length.Fin, List.Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [List.Matching.residual, List.Matching.weight, Finset.smul_sum, smul_smul]

theorem _root_.SpectralBooks.Fermion.wickSum_normal_cons :
    κ.wickSum («C».fermionNormal «k» A <| x :: ·) l r =
      «C» x * κ.wickSum G «C».fermionNormal «k» A l r + (J M 1^l.length * (-1 : «k»)^r.length) •
        (κ.wickSum G «C».fermionNormal «k» A l r * A x) := by
  have hs (l r : List α) («p» : l.Matching r) :
    J M 1 ^ p.residual.length = J M 1 ^ l.length * (-1 : «k») ^ r.length
  induction l generalizing r
  simp [List.Matching.residual]
  rcases «p» with «p» | ⟨j,«p»⟩
  simp [List.Matching.residual]
  grind
  rw [List.Matching.residual]
  have : u V r.eraseIdx j.val length = r.length
  grind
  grind
  simp only [Function.wickSum, Function.fermionNormal, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum,
    ← Finset.sum_add_distrib, hs, smul_add, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_comm]

section
variable (hac : Q x Q y A x * «C» y + «C» y * A x = Algebra.algebraMap «k» «E» G κ x y)
include hac
/-- The finite Wick expansion for two normal products. Each partial matching
contracts only pairs between the two blocks, and the remaining fields stay
inside a single normal product in their original order. -/
theorem _root_.SpectralBooks.Fermion.normal_mul_normal (haa : Q x Q y A x * A y + A y * A x = 0) l
    r :
    «C».fermionNormal «k» A l * «C».fermionNormal «k» A r =
      ∑ «p» : l.Matching r, p.weight κ • «C».fermionNormal «k» A p.residual := by
  have auxLemma x r :
    A x * «C».fermionNormal «k» A r = (-1 : «k») ^ r.length • («C».fermionNormal «k» A r * A x) +
      ∑ j : r.length.Fin, (J M 1 ^ j.val * κ x ..) • «C».fermionNormal «k» A ..
  change _ = _ + Function.contractions ..
  induction r
  simp [Function.fermionNormal, Function.contractions]
  rename_i f _ ih
  rw [SpectralBooks.Fermion.contractions_cons, Function.fermionNormal, List.length_cons, pow_succ]
  simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc <| A x,
    eq_sub_of_add_eq Res hac,
    sub_mul, mul_assoc _, ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    add_mul, smul_add, mul_assoc, eq_neg_of_add_eq_zero_left <| haa x f, mul_neg, smul_neg]
  abel
  change _ = Function.wickSum ..
  induction l generalizing r
  change 1 * Function.fermionNormal .. = ∑ _ : Unit, 1 • «C».fermionNormal «k» A r
  simp
  rename_i ih
  rw [Function.fermionNormal, SpectralBooks.Fermion.wickSum_cons,
      SpectralBooks.Fermion.wickSum_normal_cons]
  simp_rw [← ih]
  rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, auxLemma, mul_add,
    smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, mul_assoc, add_assoc]
  simp only [mul_smul_comm, smul_smul]

-- 26

/-- The reverse product indexed directly by the original matchings. Induct on
the same list as in the forward expansion, commuting creators instead of annihilators. -/
theorem _root_.SpectralBooks.Fermion.wickSum_reverse (hcc : Q x Q y «C» x * «C» y + «C» y * «C» x =
    0) l r :
    Function.wickSum (μ x y -κ y x) G «C».fermionNormal «k» A l r =
      (-1 : «k»)^ M l.length r.length • («C».fermionNormal «k» A r * «C».fermionNormal «k» A l) :=
          by
  have auxLemma x r :
    (-1 : «k») ^ r.length • («C».fermionNormal «k» A r * «C»
        x) = «C» x * «C».fermionNormal «k» A r +
      «C».contractions A (μ «u» v -κ v «u») x r
  induction r
  simp [Function.fermionNormal, Function.contractions]
  rename_i f r _
  have hs («B» : «E») : (-1 : «k»)^r.length • (-1 : «k»)^r.length • «B» = «B»
  rw [smul_smul, ← mul_pow]; simp
  rw [SpectralBooks.Fermion.contractions_cons, Function.fermionNormal, List.length_cons, pow_succ,
      (by
    grind : Function.contractions .. =
      (-1 : «k») ^ r.length • (Function.fermionNormal «k» «C» A r * «C» x) - «C» x *
          Function.fermionNormal «k» «C» A r)]
  simp only [mul_neg, mul_one, neg_smul, add_mul, smul_mul_assoc, smul_add, hs,
    mul_assoc, eq_sub_of_add_eq Res hac, mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    mul_add, sub_mul, smul_sub, mul_neg]
  rw [← mul_assoc _ <| «C» f, eq_neg_of_add_eq_zero_left Res hcc, neg_mul, mul_assoc]
  abel
  induction l generalizing r
  change ∑ _ : Unit, 1 • «C».fermionNormal «k» A r = _
  simp [Function.fermionNormal]
  rename_i x l ih
  rw [SpectralBooks.Fermion.wickSum_cons, SpectralBooks.Fermion.wickSum_normal_cons]
  simp_rw [ih]
  conv_rhs =>
    rw [Function.fermionNormal, List.length_cons, Nat.succ_mul, pow_add, mul_add, smul_add, ←
        mul_assoc,
      SemigroupAction.mul_smul, ← smul_mul_assoc, auxLemma, add_mul, smul_add,
      mul_assoc, ← mul_smul_comm]
  rw [add_right_comm]
  congr 1
  simp_rw [Function.contractions, Finset.sum_mul, Finset.smul_sum]
  congr with j
  rw [smul_mul_assoc, smul_smul, smul_smul,
    congrArg (l.length * ·) (by
    grind : r.length = u V r.eraseIdx j.val length)]
  ring
  grind [mul_smul_comm, mul_assoc, smul_mul_assoc, smul_smul]

-- Fermion/CARWeighted

/-! # Fermionic anticommutation for finite superpositions of modes

A finite linear combination of creation or deletion modes preserves the
anticommutation rules by bilinearity. The mixed contraction is the scalar
dot product of the two coefficient families.
-/

end
/-- Bilinearity of the anticommutator over a finite set of modes. -/
theorem _root_.SpectralBooks.Fermion.weighted_anticommutator {«k» «E» ι : Type*} [CommRing «k»]
    [Ring «E»] [Algebra «k» «E»] [Fintype ι] (a c : ι → «E») (v «w» : ι → «k») :
    (S i v i • a i) * S j «w» j • c j + (S j «w» j • c j) * S i v i • a i =
      S i S j (v i * «w» j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, mul_comm]

-- Fermion/CARSign

/-! # Signs of the ordered fermion basis

Changing the occupation of mode `j` reverses the wedge sign at `i` exactly
when `j < i`.
-/

variable (i) {s j}
theorem _root_.Nat.wedgeSign_insert : j ∉ s → Finset.wedgeSign i G Insert.insert j s = (if j < i
    then -1 else 1)
    * s.wedgeSign i :=
  by
  intro hj
  by_cases hji : j < i
  simp [Finset.wedgeSign, filter_insert, hji, Finset.notMem_mono _ hj, pow_succ]
  grind [Finset.wedgeSign, filter_insert]

theorem _root_.Membership.mem.wedgeSign_erase : j ∈ s → Finset.wedgeSign i F s.erase j =
    (if j < i then -1 else 1)
    * Finset.wedgeSign i s :=
  by
  intro hj
  have := i.wedgeSign_insert (s := s.erase j) (j := j) <| by simp
  simp_all

-- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

abbrev _root_.Nat.FockState N := ↥ V range N powerset

section
variable {N}
def _root_.Nat.FockState.erase : N.FockState → ℕ → Nat.FockState N := by
  intro «S» r
  use S.val.erase r
  grind

def _root_.Nat.FockState.insert : N.FockState → N.Fin → Nat.FockState N := by
  intro «S» r
  use Insert.insert r.val S.val
  grind

end
variable («K») [CommRing «K»] {N} (r : Fin N)
/-- Exterior multiplication by the basis vector at mode `r`. -/
def _root_.Fin.creation: Matrix F Nat.FockState N F Nat.FockState N «K»:= Matrix.of μ α β if r.val ∈
    α.val then if
    α.erase r = β then Finset.wedgeSign r α.val else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def _root_.Fin.annihilation := V r.creation «K» transpose

theorem _root_.SpectralBooks.Fermion.creation_apply (α β : Nat.FockState N) :
    Fin.creation «K» r α β =
      if r.val ∈ α.val then if α.erase r = β then T F α.val.wedgeSign r «K» else 0 else 0 := rfl

theorem _root_.SpectralBooks.Fermion.creation_mul_apply («B» : Matrix ..) (α β : N.FockState) :
    M F r.creation «K» «B» α β =
      if r.val ∈ α.val then T F α.val.wedgeSign r «K» * «B» F α.erase r β else 0 := by
  simp [Matrix.mul_apply, SpectralBooks.Fermion.creation_apply, ite_mul]

/-- Two creations anticommute, including the repeated-mode case. -/
theorem _root_.SpectralBooks.Fermion.creation_mul_creation (i j : N.Fin) :
    i.creation «K» * j.creation «K» + j.creation «K» * i.creation «K» = 0 := by
  ext α β
  simp  [SpectralBooks.Fermion.creation_mul_apply, SpectralBooks.Fermion.creation_apply]
  have herase r s : V α.erase r erase s = V α.erase s erase r := Subtype.ext erase_right_comm
  have hval r : F α.erase r = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  grind
  by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
    simp [hi, hj, hval, hij, Ne.symm hij, herase ..]
  split
  rw [hi.wedgeSign_erase _, hj.wedgeSign_erase _]
  rcases hij.lt_or_gt_of_ne with h | h <;> simp [h, h.not_lt_of_gt, mul_comm]
  simp

/-- Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes. -/
theorem _root_.Fin.annihilation_mul_creation (s : N.Fin) :
    r.annihilation «K» * s.creation «K» + s.creation «K» * r.annihilation «K» =
      if r = s then 1 else 0 := by
  have auxLemma i s : s.wedgeSign i * Finset.wedgeSign i s = 1
  simp [Finset.wedgeSign, ← mul_pow]
  have ha α β :
    r.annihilation «K» α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then T F α.val.wedgeSign r «K» else 0
  swap
  ext α β
  rw [Matrix.add_apply, SpectralBooks.Fermion.creation_mul_apply]
  simp [Matrix.mul_apply, ha, ite_mul]
  by_cases hrs : r = s
  subst s
  rw [ite_eq_left rfl, Matrix.one_apply]
  have : Finset.wedgeSign .. * T F α.val.wedgeSign r «K» = 1
  rw [← Int.cast_mul, auxLemma, Int.cast_one]
  by_cases h : r.val ∈ α.val
  simp [h, ha, show α.erase r.val = α.val.erase r.val from rfl,
    (Subtype.ext h.insert_erase : V α.erase r insert r = α), Membership.mem.wedgeSign_erase ..,
        mul_ite, this]
  simp [h, SpectralBooks.Fermion.creation_apply, show V α.insert r val = Insert.insert .. from rfl,
    (Subtype.ext h.erase_insert : V α.insert r erase r = α), Nat.wedgeSign_insert .., mul_ite, this]
  have hn : r.val ≠ s.val
  omega
  have hins : V α.insert r val = Insert.insert .. := rfl
  have : α.erase s.val = α.val.erase s.val := rfl
  rw [hrs.ite_eq_right]
  by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
    simp [hr, hs, SpectralBooks.Fermion.creation_apply, ha, hins, this, hn, hn.symm, (Subtype.ext <|
      erase_insert_of_ne hn : V α.insert r erase s = V α.erase s insert r)]
  by_cases hb : V α.erase s insert r = β
  rw [ite_eq_left hb, ite_eq_left hb, Nat.wedgeSign_insert _ hr, hs.wedgeSign_erase _]
  rcases hn.lt_or_gt_of_ne with h | h <;> simp [h, h.not_lt_of_gt, mul_comm]
  grind
  change Fin.creation .. = _
  simp [SpectralBooks.Fermion.creation_apply,
      Subtype.ext_iff,Nat.FockState.insert,Nat.FockState.erase]
  split_ifs
  all_goals grind [Membership.mem.wedgeSign_erase]

-- Fermion/WickContraction

/-! # Scalar contractions between finite fermionic fields -/

variable (N : ℕ)
/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def _root_.Nat.contractionPolynomial (f g : SpectralBooks.Fermion.FieldLabel)  :=
  ∑ r : N.Fin, r.val.annihilationCoeff f * r.val.creationCoeff g

-- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

/-- Creation part of a differentiated field with modes below `N`. -/
def _root_.Nat.creationField f :=
  ∑ r : N.Fin, r.val.creationCoeff f • r.creation F LaurentPolynomial ℤ

/-- Annihilation part of a differentiated field with modes below `N`. -/
def _root_.Nat.annihilationField f :=
  ∑ r : N.Fin, r.val.annihilationCoeff f • r.annihilation F LaurentPolynomial ℤ

-- Fermion/WickFiniteExpansion

/-! # Wick expansion of the truncated differentiated fields -/
end

section
open Finset

-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/

-- Fermion/WickKernel

/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

/-- Numerator from differentiating the two ends of the propagator. -/
def _root_.Nat.kernelNumerator i j   := J M 1^i * (i+j |>.choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def _root_.Int.forwardKernel («k» : ℕ) : FnZ ℤ
  | .ofNat n => PowerSeries.coeff n X PowerSeries.invOneSubPow ℤ «k» val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def _root_.Int.reverseKernel «k» s   := J M 1^«k» * Int.forwardKernel «k» (-s-«k»)

-- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

variable (rev : Bool) («k» : ℕ)
def _root_.Bool.poleEmbed («P» : Polynomial ℤ)  :=
  if rev then LaurentPolynomial.C J G J M 1 «k» * (LaurentPolynomial.T J M «k» *
      LaurentPolynomial.invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def _root_.Bool.PoleApprox c  («p» : ℕ → LaurentPolynomial ℤ)  :=
  ∃ «P» : ℕ → Polynomial ℤ, (Q N «p» N = rev.poleEmbed «k» F «P» N) ∧
    Q n tail N Filter.atTop V «P» N coeff n = c * Int.forwardKernel «k» n

theorem _root_.Bool.constant c : Bool.PoleApprox rev 0 c k LaurentPolynomial.C c := by
  refine ⟨k Polynomial.C c, ν N J, ν n Filter.Eventually.of_forall ν N J⟩
  simp [Bool.poleEmbed]
  rw [Polynomial.coeff_C]
  simp [Int.forwardKernel, PowerSeries.invOneSubPow_zero]

-- Fermion/WickMatchingApprox

/-! # Laurent approximations for individual Wick matchings

Each matched pair contributes a pole of order `i+j+1`, with the same
numerator in both orientations once the reversed contraction acquires
its sign. We count these poles while constructing the approximations.
Unmatched fields retain their positive doubled energy.
-/

/-- Doubled energy of a word of differentiated fields. -/
def _root_.List.wordWeight (l : List SpectralBooks.Fermion.FieldLabel)  := (l.map ν x u M 2 x.2).sum

-- Fermion/WickMultiplier

/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

-- Fermion/WickNormalMatrix

/-! # Stabilization of normal products on finite Fock spaces -/

-- 27

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem _root_.SpectralBooks.Fermion.normal_matrix_apply N l α β :
    Function.fermionNormal F LaurentPolynomial ℤ N.creationField F Nat.annihilationField N l α β =
        α.val.mixedNormal l β.val := by
  have auxLemma  («S» : N.FockState) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : N.Fin, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈  S.val, g r
  rw [Fin.sum_univ_eq_sum_range ν r if r ∈ S.val then g r else 0, ← Finset.sum_filter]
  congr
  grind
  unfold Nat.creationField Nat.annihilationField
  induction l generalizing α β
  simp only [Function.fermionNormal, Finset.mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  rename_i ih
  simp  [Function.fermionNormal, Finset.mixedNormal, Finset.sum_mul, Finset.mul_sum,
     Matrix.sum_apply,
    SpectralBooks.Fermion.creation_mul_apply, ih, Nat.FockState.erase]
  simp only [Fin.annihilation] at ih
  simp [Matrix.mul_apply, Fin.annihilation, SpectralBooks.Fermion.creation_apply, mul_ite, ih]
  simp [Nat.FockState.erase]
  simp [← auxLemma α, ← auxLemma β, mul_left_comm, mul_comm, mul_assoc]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def _root_.Bool.fieldWord : Bool → SpectralBooks.Fermion.State → List
    SpectralBooks.Fermion.FieldLabel := μ side I I.sort .. K map Prod.mk side

/-- The matrix of a normal block in the cutoff Fock space. -/
def _root_.Nat.fieldMatrix N side I   :=
  Function.fermionNormal F LaurentPolynomial ℤ N.creationField F Nat.annihilationField N G
      Bool.fieldWord side I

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

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def _root_.Function.fullContractions {α «k» : Type*} [CommRing «k»] (κ : α → α → «k») l r   :=
  ∑ «p» : List.Matching l r, if p.residual.isEmpty then p.weight κ else 0

-- Fermion/WickSum

/-! # Summation of the cleared matching coefficients -/

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def _root_.SpectralBooks.Fermion.LaurentCrossingIdentity  :=
  ∀ i j a b: SpectralBooks.Fermion.State, i.Nonempty → i.card = j.card → a.fermionWeight =
      b.fermionWeight → Q s tail N
      Filter.atTop ∀
      α β: Nat.FockState N, α.val = a → β.val = b →
      (C 1 F LaurentPolynomial.T 1 ^ i.fermionWeight.fermionOrder j.fermionWeight *
        ((N.fieldMatrix Bool.false i * N.fieldMatrix Bool.true j) α β -
          J M 1^ M i.card j.card *
            (N.fieldMatrix Bool.true j * N.fieldMatrix Bool.false i) α β)).coeff s =
        i.pairing j * if a = b then 1 else 0

-- Fermion/FermionProduct

/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

-- Fermion/FermionExtract

/-! # Extracting the two shifted integer matrix products -/

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem _root_.SpectralBooks.Fermion.truncatedIdentity_of_laurent :
    SpectralBooks.Fermion.LaurentCrossingIdentity → SpectralBooks.Fermion.TruncatedIdentity := by
  have auxLemma' a  : tail N Filter.atTop a ∈ V range N powerset
  filter_upwards [Filter.eventually_ge_atTop _] with N hN
  exact mem_powerset.mpr μ i hi mem_range.mpr F hi.mode_lt_weight.trans_le hN
  have auxLemma {N } i j hi
    (hij : i.card = j.card) α β (hαβ : α.val.fermionWeight = β.val.fermionWeight) s :
    (C 1 F LaurentPolynomial.T 1 ^ i.fermionWeight.fermionOrder j.fermionWeight *
        ((N.fieldMatrix Bool.false i * N.fieldMatrix Bool.true j) α β -
          J M 1^ M i.card j.card *
            (N.fieldMatrix Bool.true j * N.fieldMatrix Bool.false i) α β)).coeff s =
      SpectralBooks.Fermion.State.truncatedRhs i j α.val β.val s N
  have auxLemma n «p» «w» :
    ((-1 : LaurentPolynomial ℤ)^n * «p»).coeff «w» = J M 1^n * p.coeff «w»
  rw [show _^n = LaurentPolynomial.C J G J M 1 n by simp,
    ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp
  let L := i.fermionWeight.fermionOrder j.fermionWeight
  rw [sub_eq_add_neg, add_comm, add_pow, sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  congr with a
  rw [(by
    rw [← neg_one_mul _, mul_pow]
    simp  [Nat.multiplier, LaurentPolynomial.T_pow]
    ring : _^a * 1^ C L a * _ =
      LaurentPolynomial.C Res Nat.multiplier * LaurentPolynomial.T a), mul_assoc]
  change (AddMonoidAlgebra.single .. * M Res AddMonoidAlgebra.single _ : LaurentPolynomial ℤ).coeff
      s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_zero, zero_add, ← sub_eq_neg_add]
  congr 1
  simp  [ auxLemma, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum]
  have := Finset.Nonempty.two_mul_order_add hi hij
  let localVal := -s-1-L+a
  let := s-a
  have pair (x y z t : N.FockState) (hw : T x.val.fermionWeight ℤ - y.val.fermionWeight +
      (z.val.fermionWeight - t.val.fermionWeight) = 0) :
    (N.fieldMatrix Bool.false i x y * N.fieldMatrix Bool.true j z t).coeff this = i.blockMode
        localVal x.val y.val * j.blockMode this z.val t.val
  rw [(by
    ext
    rw [Nat.fieldMatrix, SpectralBooks.Fermion.normal_matrix_apply, Bool.fieldWord,
        SpectralBooks.Fermion.mixedNormal_coeff, ← LaurentPolynomial.single_eq_C]
    simp [Bool.fieldExponent,-LaurentPolynomial.single_eq_C_mul_T,
       Finsupp.single_apply, eq_comm] : Nat.fieldMatrix .. =
      LaurentPolynomial.C W SpectralBooks.Fermion.State.amplitude Res i.sort x.val y.val), ←
          LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.coeff_single_mul_apply,
    Nat.fieldMatrix, SpectralBooks.Fermion.normal_matrix_apply, Bool.fieldWord,
        SpectralBooks.Fermion.mixedNormal_coeff, SpectralBooks.Fermion.listWeight_sort]
  simp  [Bool.fieldExponent,  SpectralBooks.Fermion.State.blockMode]
  omega
  congr 1
  conv_rhs => rw [← sum_coe_sort]
  congr with x
  grind
  congr 1
  conv_rhs => rw [← sum_coe_sort]
  congr with x
  rw [mul_comm _, pair x β α x <| by omega, mul_comm]
  intro h i j a b hi hij s
  by_cases hab : a.fermionWeight = b.fermionWeight
  filter_upwards [h i j a b hi hij hab s, auxLemma' a, auxLemma' b] with N hN ha this
  exact hN ⟨a,ha⟩ ⟨b,this⟩ rfl rfl K symm.trans by tauto
  apply Filter.Eventually.of_forall
  intro N
  rw [ite_eq_right <| by tauto, MulZeroClass.mul_zero]
  symm
  have := hi.two_mul_order_add hij
  refine sum_eq_zero Local a mul_eq_zero_of_right _ <| sub_eq_zero.mpr J
  trans 0
  grind [sum_eq_zero, SpectralBooks.Fermion.State.blockMode]
  exact (mul_eq_zero_of_right _ <| sum_eq_zero Local «k» by
      grind [SpectralBooks.Fermion.State.blockMode]).symm
end

open Finset Topology

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

-- EnergyStates

/-! # Finite fermionic energy states and their partition function

Modes have energies `2*i + 1` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

/-- Energy of a state with occupied modes `s`. -/
def _root_.Finset.fermionEnergy (s : Finset ℕ)  := ∑ i ∈  s, T u M 2 i ℝ

variable (H : ℝ)
/-- All the states of energy at most the real threshold `H`. -/
def _root_.Real.fermionStates : Finset <| Finset ℕ := Int.states' ⌊H⌋

@[simp] theorem _root_.SpectralBooks.mem_fermionStates {s H } :
    s ∈ H.fermionStates ↔ Finset.fermionEnergy s ≤ H := by
  simp [Real.fermionStates, Int.le_floor, Finset.fermionWeight, Finset.fermionEnergy]

theorem _root_.SpectralBooks.Fermion.states_eq_fermionStates «B» : Int.states' «B» =
    Real.fermionStates «B» := by
  simp [Real.fermionStates]

/-- The cumulative state count `D(H)` of the crossing construction. -/
def _root_.Real.fermionCount := H.fermionStates.card

/-! ## Interleaving independent states

Put the modes of the j-th state in the j-th residue class modulo k.
Reversing the order of the residue classes cancels the energy offsets.
One of these two encodings is within the quadratic energy budget, and
the choice can be recorded using just one bit. -/

def _root_.Nat.stride «k» (b : Bool) : (Σ _ : Fin «k», ℕ) ↪ ℕ where
  toFun t := (if b then t.1.rev else t.1) + «k» * t.2
  inj' := by
    rintro ⟨j,x⟩ _ he
    have hm := congrArg (· % «k») he
    have := congrArg (· / «k») he
    simp  [ Nat.mod_eq_of_lt _] at hm
    simp  [P Nat.add_mul_div_left j.pos] at this
    have  := by cases b <;> simpa using Fin.ext hm
    grind

def _root_.Bool.weave {«k» } b x := univ.sigma x K map Nat.stride «k» b

def _root_.SpectralBooks.rates := {r  | J E x Real.log (Real.fermionCount <| x^2) / x = r}

theorem _root_.SpectralBooks.rates_bdd : SpectralBooks.rates.BddAbove := by
  use 2
  rintro _ ⟨x,hx,rfl⟩
  let «u» := 1 / x
  have : OVal «u»
  positivity
  let f (i : ℕ) := Real.exp <| -«u» * u M 2 i
  let g (i : ℕ) := Real.exp <| -2 * «u» * i
  have step i : «u» * f i ≤ g i - g ..
  have : u «u» * f i ≤ g i
  apply V «u».add_one_le_exp.mul_le_mul_of_nonneg_right V Real.exp_pos _ le trans_eq
  rw [← Real.exp_add]
  grind
  have : g u i ≤ f i
  apply Real.exp_le_exp.mpr
  grind
  linarith
  have bound n : ∑ i ∈ range n, f i ≤ x
  rw [← this.mul_le_mul_iff_of_pos_left, mul_sum]
  apply (sum_le_sum Local i step i).trans
  rw [sum_range_sub']
  simpa [g, «u», hx.ne'] using sub_le_self 1 V Real.exp_pos _ le
  let := ⌊x^2⌋.toNat
  have hp : OVal (Real.fermionCount <| x^2 : ℝ)
  simp [Real.fermionCount]
  use ∅
  simp [Finset.fermionEnergy,sq_nonneg]
  have := Real.log_le_log w hp.mul_pos Real.exp_pos _ (by
    calc
      _ = ∑ _ ∈ Real.fermionStates <| x^2, Real.exp J M x := by simp [Real.fermionCount]
      _ ≤ ∑ s ∈ Real.fermionStates _, ∏ i ∈ s, f i := by
        apply sum_le_sum
        intro s hs
        rw [← Real.exp_sum, ← mul_sum]
        refine Real.exp_le_exp.mpr <| le_trans J <| mul_le_mul_of_nonpos_left
          F SpectralBooks.mem_fermionStates.mp hs <| by linarith
        apply le_of_eq
        grind
      _ ≤ ∑ s ∈ this.range.powerset, ∏ i ∈ s, f i :=
        sum_le_sum_of_subset_of_nonneg Res filter_subset
          k cap by positivity
      _ = ∏ i ∈ this.range, u F f i := V prod_add_one _ symm
      _ ≤ Real.exp _ := by
        rw [Real.exp_sum]
        exact prod_le_prod₀ (cap by positivity)
          cap Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr <|
          bound this : Real.fermionCount _ * Real.exp J M x ≤ Real.exp x)
  rw [hp.ne'.log_mul V Real.exp_pos _ ne', Real.log_exp, Real.log_exp] at this
  apply hx.div_le_iff₀.mpr
  linarith

-- Fermion/FermionOverhead

/-! # Subexponential corrections to the fermionic state count

Removing the empty state changes the logarithm of a count of at least two by
at most one bit. The logarithm of the cubic overhead in a quadratic energy
cutoff is sublinear in the scaling parameter.
-/

/-- Removing the empty state preserves the positive exponential growth rate. -/
theorem _root_.LT.lt.tendsto_label_log_of_states {H : FnN ℕ} {t } : OVal t → Filter.atTop.Tendsto
    (ν n
    Real.logb 2 V
    Int.states' F H n card / n) F 𝓝 t → Filter.atTop.Tendsto (ν n Real.logb 2 w Fintype.card
        Nat.fermionLabel F
    H n / n) F 𝓝 t := by
  intro ht h
  have hl H : Fintype.card F Nat.fermionLabel H = V Int.states' H card - 1
  simp [Nat.fermionLabel, Finset.card_erase_of_mem
      (by simp [Finset.fermionWeight] : ∅ ∈ Int.states' H)]
  have large : tail n Filter.atTop 2 ≤ V Int.states' F H n card
  filter_upwards [h.eventually_const_lt ht] with n hn
  by_contra!
  interval_cases Int.states' _ |>.card <;> simp at hn
  have := h.sub <| tendsto_const_div_atTop_nhds_zero_nat 1
  rw [sub_zero] at this
  apply this.tendsto_of_tendsto_of_tendsto_of_le_of_le' h
  filter_upwards [large] with n hn
  have : T 2 ℝ ≤ V Int.states' F H n card
  simp_all
  rw [← sub_div, hl, Nat.cast_sub <| by omega]
  refine div_le_div_of_nonneg_right J n.cast_nonneg
  simpa [Real.logb_div (show T V Int.states' _ card ℝ ≠ 0 by positivity) _] using
      one_lt_two.logb_le_logb_of_le (b
      :=
    2) (by positivity) <| show T V Int.states' F H n card ℝ / 2 ≤ V Int.states' _ card - 1 by
        linarith
  filter_upwards [large] with n hn
  rw [hl]
  exact div_le_div_of_nonneg_right G one_lt_two.logb_le_logb_of_le (by exact_mod_cast by omega) F
      Nat.cast_le.mpr Res Nat.sub_le n.cast_nonneg

-- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

abbrev _root_.SpectralBooks.Fermion.countCoefficient  := SupSet.sSup SpectralBooks.rates / Real.log
    2

theorem _root_.SpectralBooks.Fermion.countCoefficient_pos : OVal
    SpectralBooks.Fermion.countCoefficient :=
  div_pos (by
    apply lt_of_lt_of_le _ <| le_csSup SpectralBooks.rates_bdd receipt 1 zero_lt_one rfl
    exact div_pos (Real.log_pos <| by
     exact_mod_cast (by
      apply Finset.one_lt_card.mpr
      exact receipt ∅ (by norm_num [Finset.fermionEnergy]) mk {0} by
         norm_num
          [Finset.fermionEnergy])) zero_lt_one) p Real.log_pos by norm_num

/-- A positive quadratic energy rate determines the normalized logarithmic
state count, including for signed integer cutoffs which are eventually positive. -/
theorem _root_.SpectralBooks.Fermion.tendsto_states_log {«B» : FnZ ℕ} {«w» } (hw : OVal «w»)
    (hB : Filter.atTop.Tendsto (ν n «B» n / T n ℝ ^2) p 𝓝 «w» /
        SpectralBooks.Fermion.countCoefficient ^ 2) :
    Filter.Tendsto (ν n Real.logb 2 V Int.states' F «B» n card / n) Filter.atTop <| 𝓝 √«w» := by
  have hc := SpectralBooks.Fermion.countCoefficient_pos
  have hX : Filter.Tendsto ..
  apply X hB.pos_mul_atTop (by positivity) F V Filter.tendsto_pow_atTop two_ne_zero comp
      tendsto_natCast_atTop_atTop congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  apply div_mul_cancel₀
  positivity
  have := (by
    apply (by
      refine tendsto_order.mpr ⟨μ b hb J, μ b hb J⟩
      let receipt _ ⟨x, hx, rfl⟩ hbx := exists_lt_of_lt_csSup T ⟨_, 1, zero_lt_one, rfl⟩
          SpectralBooks.rates.Nonempty
        hb
      have := V tendsto_nat_floor_mul_div_atTop V inv_pos.mpr hx le mul_const w Real.log
          Real.fermionCount
          J G x 2 K sub tendsto_const_nhds (x := Real.log 2).div_atTop Filter.tendsto_id
      rw [sub_zero, inv_mul_eq_div] at this
      filter_upwards [Filter.eventually_gt_atTop 0, this.eventually_const_lt hbx] with y hy hly
      let «k» := ⌊ x⁻¹ * y⌋₊
      have : «k» * x ≤ y
      simpa  [← hx.le_div_iff₀, ← inv_mul_eq_div] using Nat.floor_le <| by positivity
      have : (x^2).fermionCount^«k» ≤ 2 * (y^2).fermionCount
      have := pow_le_pow_left₀ (by positivity) this 2
      rw [mul_pow] at this
      have auxLemma  (x : «k».Fin → Finset ℕ) :
        Finset.fermionEnergy F Bool.false.weave x + Finset.fermionEnergy F Bool.true.weave x =
          2 * «k» * S j Finset.fermionEnergy F x j
      simp  [Finset.fermionEnergy, Bool.weave, sum_sigma, ← sum_add_distrib, mul_sum]
      congr with j
      congr with a
      simp [Nat.stride]
      linarith
      have fits (x : «k».Fin → ↥ (x^2).fermionStates) :
          E b Bool.weave b _ ∈ (y^2).fermionStates
      have e := auxLemma J V x val
      simp
      by_contra!
      linarith [mul_le_mul_of_nonneg_left (by
        simpa using sum_le_sum (s :=
            univ) Local j SpectralBooks.mem_fermionStates.mp V x j property)
            «k».cast_nonneg]
      choose b hb using fits
      let f x : Bool × ↥ (y^2).fermionStates := (b x, mk _ hb x)
      simpa [Real.fermionCount] using Fintype.card_le_of_injective f <| by
        intro x y e
        simp [f] at e
        have := e.2
        rw [e.1] at this
        ext i a
        simpa using Finset.ext_iff.mp G Finset.map_injective _ this mk i a
      have pos (x : ℝ) : OVal T F Real.fermionCount J G x 2 ℝ := by
        simp [Real.fermionCount]
        use ∅
        simp [Finset.fermionEnergy,sq_nonneg]
      have := Real.log_le_log G pow_pos F pos x «k» <|
          show
        T eK Real.fermionCount ℝ ^«k» ≤
        2 * Real.fermionCount _ by exact_mod_cast this
      rw [Real.log_pow, two_ne_zero.log_mul F pos y] at this
      apply hly.lt_of_lt_of_le
      rw [id_eq, div_mul_eq_mul_div, ← sub_div]
      apply div_le_div_of_nonneg_right _ hy.le
      linarith
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      exact hb.lt_of_le_of_lt G le_csSup SpectralBooks.rates_bdd receipt x hx rfl : Filter.Tendsto
          (ν x Real.log
          (Real.fermionCount <| x^2) / x) Filter.atTop w 𝓝 sSup SpectralBooks.rates) |>.comp
              Real.tendsto_sqrt_atTop |>.div_const _ |>.congr'
    filter_upwards [Filter.eventually_ge_atTop 0] with H hH
    simp [ hH.sq_sqrt, Real.logb, div_right_comm] : Filter.Tendsto (ν H Real.logb 2 F
        Real.fermionCount H / √H)
        Filter.atTop p 𝓝 sSup SpectralBooks.rates / Real.log 2) |>.comp hX |>.mul <| by
    simpa  [hc.le.sqrt_sq,
      Real.sqrt_div' _ <| sq_nonneg _] using hB.sqrt
  rw [hc.ne'.mul_div_cancel₀ _] at this
  apply this.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with
  grind [SpectralBooks.Fermion.states_eq_fermionStates, Real.fermionCount]

def _root_.Nat.fermionCut x (n : ℕ) := ⌊ x / SpectralBooks.Fermion.countCoefficient^2 * n^2⌋₊
