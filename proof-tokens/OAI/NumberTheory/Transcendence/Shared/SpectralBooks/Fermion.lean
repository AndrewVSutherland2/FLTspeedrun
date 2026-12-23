-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.Compound

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset Filter
-- Fermion/Fermion
/-! # The energy grading of integral fermionic states -/

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight («S» : State)  := ∑ i ∈ «S», u M 2 i
theorem mode_lt_weight {«S» i } : i ∈ «S» → i < weight «S» := by
  intro hi
  have h := Finset.single_le_sum (f := (2*·+1)) (by simp) hi
  grind [weight]

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states («B» : ℤ)  := range B.toNat |>.powerset.filter (weight · ≤ «B»)
@[simp] theorem mem_states {«S» «B» } : «S» ∈ states «B» ↔ weight «S» ≤ «B» := by
  simp  [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact names h i hi mem_range.mpr <| mode_lt_weight hi |>.trans_le <| by omega

abbrev Label (H : ℕ) := ↥(states H |>.erase ∅)

theorem label_weight_le {H } (i : Label H) : weight i.val ≤ H := by
  exact_mod_cast mem_states.mp <| Finset.mem_of_mem_erase i.property

theorem card_label H : Fintype.card F Label H = V states H card - 1 := by
  simp [Label, Finset.card_erase_of_mem <| (by simp [weight] : ∅ ∈ states H)]

-- Fermion/FermionFactor
/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
open scoped Classical
abbrev ModeMatrix := State → ℤ → State → State → ℤ
def order «w» v := B «w» v/2 - 1
def multiplier (L a : ℕ)  := (-1)^a * T F L.choose a ℤ
section
variable (H «E» : ℕ)
abbrev PlusStates s := ↥ F states B B «E» H   M 2 s
abbrev MinusStates s := ↥ F states C B «E» H   M 2 s
end

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity («C» : State → State → ℤ) (Y : ModeMatrix)  :=
  ∀ (H «E» : ℕ) s (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥ F states «E»),
    let L := order F weight i.val <| weight j.val
    «C» i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin <| u H, multiplier L a *
        (∑ «k» : PlusStates H «E» s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val C s a k.val β.val -
          (-1)^ M i.val.card j.val.card * ∑ «k» : MinusStates H «E» s,
            Y j.val C s a α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A «P» «M» : Type*) where
  plusLeft : I → A → «P» → ℤ
  plusRight : I → A → «P» → ℤ
  minusLeft : I → A → «M» → ℤ
  minusRight : I → A → «M» → ℤ

def Factors.entry {I A «P» «M» } [Fintype «P»] [Fintype «M»] («F» : Factors I A «P» «M»)
    (i j : I) (α β : A)  :=
  S «k» F.plusLeft i α «k» * F.plusRight j β «k» +
    S «k» F.minusLeft i β «k» * F.minusRight j α «k»

abbrev BlockTag H := Fin u H × Fin u H
def tag {H } (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le <| (by
    simpa  [weight] using
      Finset.sum_le_sum  (f := fun _ : ℕ ↦ 1) (g := (2*·+1))
        <| by simp : j.val.card ≤ weight j.val).trans <| label_weight_le j⟩,
   mk _ Nat.lt_succ_of_le <| label_weight_le j)

abbrev Channel H (K : Type*) := BlockTag H × Fin u H × K
theorem card_channel H K [Fintype K] :
    Fintype.card G Channel H K = u H^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin]
  ring

def split (Y : ModeMatrix) (H «E» : ℕ) s :
    Factors F Label H ↥ F states «E»
      G Channel H W PlusStates H «E» s <| Channel H <| MinusStates H «E» s where
  plusLeft i α «k» :=
    let L := order F weight i.val «k».1.2.val
    if i.val.card = «k».1.1.val then
      multiplier L «k».2.1 * Y i.val (-s-1-L+«k».2.1) α.val «k».2.2.val else 0
  plusRight j β «k» :=
    if «k».1 = tag j then Y j.val C s «k».2.1 «k».2.2.val β.val else 0
  minusLeft i β «k» :=
    let L := order F weight i.val «k».1.2.val
    if i.val.card = «k».1.1.val then
      -multiplier L «k».2.1 * (-1)^ M i.val.card «k».1.1.val *
        Y i.val (-s-1-L+«k».2.1) «k».2.2.val β.val else 0
  minusRight j α «k» :=
    if «k».1 = tag j then Y j.val C s «k».2.1 α.val «k».2.2.val else 0

variable {«C» Y } (h : CoefficientIdentity «C» Y)
include h in
theorem split_entry (hzero : R i j i.card ≠ j.card → «C» i j = 0)
    {H «E» : ℕ} {s } i j α β :
    (split Y H «E» s).entry i j α β = «C» i.val j.val * if α = β then 1 else 0 := by
  unfold Factors.entry split
  conv_lhs => simp only [Channel, mul_ite, mul_zero, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag]
  by_cases he : i.val.card = j.val.card
  rw [h H «E» s i j he .., ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [mul_sub, mul_sum]
  congr
  grind
  simpa only [← Finset.sum_neg_distrib] using by grind
  simp_all

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A «P» «M» } [Fintype I] («F» : Factors I A «P» «M») («B» : Matrix I I ℤ) :
    Factors I A «P» «M» where
  plusLeft i α «k» := S l «B» i l * F.plusLeft l α «k»
  plusRight := F.plusRight
  minusLeft i β «k» := S l «B» i l * F.minusLeft l β «k»
  minusRight := F.minusRight

theorem Factors.rowMap_entry {I A «P» «M» } [Fintype I] [Fintype «P»] [Fintype «M»]
    («F» : Factors I A «P» «M») «B» i j α β :
    V F.rowMap «B» entry i j α β = S l «B» i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr  <;> rw [sum_comm]

include h in
/-- Inverting the state pairing on the first leg produces the desired tensor
of two independent identities. Both shift signs use the same integer matrices. -/
theorem exists_integral_factors (hzero : R i j i.card ≠ j.card → «C» i j = 0)
    (H «E» : ℕ) s («B» : Matrix F Label H F Label H ℤ)
    (hB : «B» * (Matrix.of fun i j : Label H ↦ «C» i.val j.val) = 1) :
    ∃ «F» : Factors F Label H ↥ F states «E» G Channel H W PlusStates H «E» s
      <| Channel H <| MinusStates H «E» s,
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  use split Y .. |>.rowMap «B»
  intro i j α β
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change («B» * Matrix.of fun i j : Label H ↦ «C» i.val j.val) i j * _ = _
  rw [hB, Matrix.one_apply]
  grind
end

-- Fermion/Pascal
/-! # Pascal minors in the integral fermion pairing -/

open Matrix
/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I «J» : Finset ℕ)  :=
  if h : J.card = I.card then
    (Matrix.of μ i j f G I.orderEmbOfFin rfl i <| J.orderEmbOfFin h j).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor μ i j i.choose j

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ)  := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I «J» : Finset ℕ)  :=
  pairingSign I * stateMinor (μ i j i+j |>.choose i) I «J»

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j } : i < N → ∑ «k» ∈ range N, i.choose «k» * T F j.choose «k» ℤ = (i
    + j).choose i :=
  by
  intro hi
  exact_mod_cast (by grind [sum_subset_zero_on_sdiff]: ∑ «k» ∈ range N,i.choose «k» * j.choose «k» =
      ∑ «k» ∈ range <| u i, i.choose «k» * j.choose «k»).trans <| by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro «k» hk
    rw [Nat.choose_symm <| mem_range_succ_iff.mp hk, mul_comm]

-- Fermion/PascalBinet
/-! # Cauchy–Binet factorization of the fermion Gram minors -/

theorem stateMinor_of_card f {I «J» «k» }
    hI hJ :
    stateMinor f I «J» =
      (Matrix.of fun i j : Fin «k» ↦ f G I.orderEmbOfFin hI i <| J.orderEmbOfFin hJ j).det := by
  subst «k»
  simp_all [stateMinor, dite_eq_left]

/-- The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone. -/
theorem pascal_gram_minor {N I «J» } : I ⊆ range N → stateMinor (μ i j i + j |>.choose i) I «J» =
      ∑ «S» ∈ V range N powerset, pascalMinor I «S» * pascalMinor «J» «S» := by
  have auxLemma {N «k» } («S» : Finset <| Fin N) hS (i : Fin «k») :
    S.orderEmbOfFin hS i =
      V S.map Fin.valEmbedding orderEmbOfFin (card_map _ |>.trans hS) i
  apply congrFun
    <| orderEmbOfFin_unique _ _ <| Fin.val_strictMono.comp V S.orderEmbOfFin hS strictMono
  exact ν j mem_map.mpr receipt _ Res S.orderEmbOfFin_mem rfl
  intro hI
  classical
  by_cases hJ : J.card = I.card
  let A : Matrix _ F Fin N ℤ :=
    Matrix.of μ i «k» X I.orderEmbOfFin rfl i choose «k»
  let «B» : Matrix _ F Fin N ℤ :=
    Matrix.of μ j «k» X J.orderEmbOfFin hJ j choose «k»
  rw [(by
    rw [stateMinor_of_card ..]
    congr
    ext i j
    exact (Fin.sum_univ_eq_sum_range .. |>.trans <|
      pascal_gram_entry
        <| mem_range.mp <| hI <| by simp).symm : stateMinor .. = (A * B.transpose).det),
          CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  let «F» := ν «S» pascalMinor I «S» * pascalMinor «J» «S»
  calc
    _ = ∑ «S» ∈ univ.powersetCard I.card, «F» F S.map Fin.valEmbedding := by
      apply sum_congr rfl
      intro «S» hS
      have hc := (mem_powersetCard.mp hS).2
      let col := S.orderEmbOfFin hc
      rw [← Matrix.det_submatrix_equiv_self V S.orderIsoOfFin hc toEquiv]
      change X (B.transpose * A).submatrix col col det = _
      rw [← Matrix.submatrix_mul_equiv B.transpose A col F Equiv.refl _ col, Matrix.det_mul]
      change (B.submatrix id col).transpose.det * X A.submatrix id col det = _
      rw [Matrix.det_transpose, mul_comm]
      unfold «F» pascalMinor
      rw [stateMinor_of_card _ rfl <| by simp_all,
        stateMinor_of_card _ hJ <| by simp_all]
      congr 2 <;> ext  <;>
        simp  [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, «B», col, auxLemma]
    _ = ∑ «S» ∈ V range N powersetCard I.card, «F» «S» := by
      simp [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
    _ = _ := by
      apply sum_subset
      simp [powersetCard_eq_filter]
      intro «S» hS hout
      simp [«F», pascalMinor, stateMinor, (by grind : S.card ≠ I.card)]
  rw [stateMinor, dite_eq_right hJ]
  symm
  apply sum_eq_zero
  intro «S» _
  by_cases  S.card = I.card
  have hSJ : S.card ≠ J.card
  omega
  simp [pascalMinor, stateMinor, hSJ]
  simp_all [pascalMinor, stateMinor]

-- Fermion/PascalTriangular
/-! # The energy filtration of the exterior Pascal matrix -/

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self I : pascalMinor I I = 1 := by
  classical
  rw [pascalMinor, stateMinor, dite_eq_left rfl, Matrix.det_of_isLowerTriangular]
  simp
  intro i j hij
  change i < j at hij
  simp [Nat.choose_eq_zero_of_lt <| I.orderEmbOfFin rfl |>.strictMono hij]

theorem weight_enumeration («S» : Finset ℕ) {«k» } h :
    weight «S» = ∑ i : Fin «k», u M 2 G S.orderEmbOfFin h i := by
  calc
    weight «S» = ∑ j ∈ univ.map _, u M 2 j := by
      simp
      rfl
    _ = _ := sum_map ..

/-- In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation. -/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I «J»}: pascalMinor I «J» ≠ 0 → I = «J» ∨ weight «J»
    < weight I :=
  by
  intro h
  classical
  by_cases hc : J.card = I.card
  simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hle i : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl F σ i
  by_contra! hn
  have hp := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hσ).2 i <| mem_univ i
  simp [Nat.choose_eq_zero_of_lt hn] at hp
  by_cases heq : Q i J.orderEmbOfFin hc i = I.orderEmbOfFin rfl F σ i
  left
  symm
  apply eq_of_subset_of_card_le _ hc.ge
  intro n hn
  obtain ⟨i, hi⟩ := J.orderIsoOfFin hc |>.surjective mk n hn
  have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
  simpa  [← hi', heq]
  right
  rw [weight_enumeration «J» hc, weight_enumeration I rfl,
    ← Equiv.sum_comp σ (2 * I.orderEmbOfFin rfl · + 1)]
  apply sum_lt_sum <| by grind
  grind
  simp_all [pascalMinor, stateMinor]

-- Fermion/PascalInverse
/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

noncomputable def pascalMatrix H : Matrix F Label H F Label H ℤ :=
  Matrix.of μ i j pascalMinor i.val j.val

/-- The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem pairing_left_inverse H :
    ∃ A : Matrix F Label H F Label H ℤ,
      A * Matrix.of (fun i j : Label H ↦ pairing i.val j.val) = 1 := by
  have auxLemma' H : V pascalMatrix H det = 1
  classical
  let rank i := toLex (weight i.val, Fintype.equivFin F Label H i)
  let:= LinearOrder.lift' rank names _ _ e Fintype.equivFin _ |>.injective (Prod.mk.inj
      <| toLex.injective e).2
  rw [Matrix.det_of_isLowerTriangular]
  simp [pascalMatrix]
  intro i j hij
  by_contra hn
  exact eq_or_weight_lt_of_pascalMinor_ne_zero hn |>.elim
    (hij.ne <| congrArg rank <| Subtype.ext ·)
    <| not_lt_of_ge <| Prod.Lex.monotone_fst F rank i F rank j hij.le
  have auxLemma H :
    Matrix.of (μ i j pairing i.val j.val) =
      Matrix.diagonal (fun i : Label H ↦ pairingSign i.val) *
        M F pascalMatrix H V pascalMatrix H transpose
  classical
  ext i j
  simp
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply, Matrix.transpose_apply, pascalMatrix]
  congr
  have hset {«S» } (hS : «S» ∈ V states H erase ∅) : «S» ⊆ range H
  exact μ «k» hk mem_range.mpr <| mode_lt_weight hk |>.trans_le <| by simp_all
  rw [pascal_gram_minor <| hset i.property, Finset.sum_coe_sort _
    ν «S» pascalMinor i.val «S» * pascalMinor j.val «S»]
  symm
  apply sum_subset <| by grind
  intro «S» _ hS
  by_contra hn
  have hp := mul_ne_zero_iff.mp hn |>.1
  by_contra e
  apply hp
  simp [pascalMinor, stateMinor, e]
  have hw := eq_or_weight_lt_of_pascalMinor_ne_zero hp
  simp at hS
  have hle := label_weight_le i
  grind
  classical
  apply IsUnit.exists_left_inv
  apply Matrix.isUnit_iff_isUnit_det _ |>.mpr
  rw [auxLemma, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    auxLemma', mul_one, mul_one, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr ν i IsUnit.pow _ isUnit_one.neg

-- Fermion/WickModes
/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) («S» : State)  := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ)  := (-1) ^ j * (r+j |>.choose j : ℤ)

/-- Evaluate the field at one. A fixed matrix entry has just one possible degree. -/
def amplitude : List ℕ → State → State → ℤ
  | [], α, β => if α = β then 1 else 0
  | j :: l, α, β =>
      ∑ r ∈ α, r.choose j * wedgeSign r α * amplitude l F α.erase r β +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β * amplitude l α F β.erase r

/-- Doubled degrees avoid a division and exclude the wrong parity automatically. -/
def blockMode (I : State) (b : ℤ) (α β : State)  :=
  if weight α - weight β - weight I = 2*b then amplitude Res I.sort α β else 0
theorem weight_eq_of_blockMode_ne_zero {I α β b } : blockMode I b α β ≠ 0 → weight α
    = weight β + 2*b + weight I :=
  by
  grind [blockMode]

-- Fermion/FermionCutoff
/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ)  :=
  let L := order F weight i <| weight j
  ∑ a ∈ range <| u L, multiplier L a *
    (∑ «k» ∈ V range N powerset, blockMode i (-s-1-L+a) α «k» * blockMode j C s a «k» β -
      (-1)^ M i.card j.card * ∑ «k» ∈ V range N powerset,
        blockMode j C s a α «k» * blockMode i (-s-1-L+a) «k» β)

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity  :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) s,
    tail N atTop pairing i j * (if α = β then 1 else 0) = truncatedRhs i j α β s N

/-- Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem coefficientIdentity_of_truncated : TruncatedIdentity →
    CoefficientIdentity pairing blockMode :=
  by
  intro h H «E» s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order F weight i.val <| weight j.val
  let localVal := «E»+H-2*s
  let localVal' := «E»+H+2*s
  obtain ⟨N, hN, hN'⟩ := (h i.val j.val α.val β.val (by grind) hij s |>.and
    <| eventually_ge_atTop <| max localVal'.toNat localVal.toNat).exists
  -- Restrict either product to its energy window before padding the multiplier.
  have cut («B» : ℤ) (hB : «B» ≤ N) I «J» b c
      (hc : weight β.val + 2 * c + weight «J» ≤ «B») :
      ∑ «k» ∈ V range N powerset, blockMode I b α.val «k» * blockMode «J» c «k» β.val =
      ∑ «k» : states «B», blockMode I b α.val k.val * blockMode «J» c k.val β.val
  rw [sum_coe_sort _ ν «k» blockMode I b α.val «k» * blockMode «J» c «k» β.val]
  refine (sum_subset (by
    intro «S» hS
    apply mem_powerset.mpr
    intro i hi
    have hw := mem_states.mp hS
    exact mem_range.mpr <| mode_lt_weight hi |>.trans_le
        <| by omega) names «k» _ hk mul_eq_zero_of_right _ J).symm
  exact by_contra ν h hk <| mem_states.mpr <| weight_eq_of_blockMode_ne_zero h |>.trans_le hc
  rw [if_congr Res Subtype.ext_iff rfl rfl, hN]
  let term a := multiplier L a *
    (∑ «k» : PlusStates H «E» s,
       blockMode i.val (-s-1-L+a) α.val k.val * blockMode j.val C s a k.val β.val -
      (-1)^ M i.val.card j.val.card * ∑ «k» : MinusStates H «E» s,
       blockMode j.val C s a α.val k.val * blockMode i.val (-s-1-L+a) k.val β.val)
  change _ = ∑ a : Fin _, term a
  rw [Fin.sum_univ_eq_sum_range]
  unfold term
  apply Finset.sum_subset_zero_on_sdiff <| range_mono <| Nat.succ_le_succ (by
    dsimp [L, order]; omega : L ≤ H)
  simp_all [multiplier, Nat.choose_eq_zero_of_lt]
  intro a ha
  have haL := mem_range_succ_iff.mp ha
  rw [cut localVal' (by omega) i.val j.val _ _ <| by omega,
    cut localVal (by omega) j.val i.val _ _ <| by omega]

noncomputable section
open LaurentPolynomial
-- Fermion/WickPolynomial
/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ)  := if side then d else 0
section
variable (f : FieldLabel) (r : ℕ)
def creationCoeff :=
  «C» T F r.choose f.2 ℤ * «T» G fieldExponent f.1 C r f.2
def annihilationCoeff :=
  «C» G negativeChoose r f.2 * «T» (fieldExponent f.1 <| -r - 1 - f.2)
end

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    ∑ r ∈ α, creationCoeff f r * «C» G wedgeSign r α * mixedNormal l F α.erase r β +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * «C» G wedgeSign r β * mixedNormal l α F β.erase r

def listWeight (l : List ℕ) := l.map (2*·+1) |>.sum
theorem listWeight_sort I : listWeight I.sort .. = weight I := by
  change X Multiset.map _ (I.sort _ : Multiset ℕ) sum = _
  simp
  rfl

/-- Read the coefficient directly, keeping only the doubled energy difference.
Both choices of the variable use the same integer amplitude. -/
theorem mixedNormal_coeff side l α β b :
    (mixedNormal w l.map Prod.mk side α β).coeff b =
      if fieldExponent side (weight α - weight β - listWeight l) = 2*b
      then amplitude l α β else 0 := by
  induction l generalizing α β b with
  | nil =>
    by_cases e : α = β
    simp [mixedNormal, amplitude, e, fieldExponent, listWeight, -single_eq_C_mul_T,
      AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    simp_all [mixedNormal, amplitude]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, amplitude, List.length_map,
      show (-1)^l.length = «C» ((-1)^l.length) by simp]
    have cond «P» [Decidable «P»] (x y : ℤ) :
        (if «P» then x+y else 0) = (if «P» then x else 0) + if «P» then y else 0
    grind
    have dist «P» [Decidable «P»] s (f : ℕ → ℤ) :
        (if «P» then ∑ r ∈ s, f r else 0) = ∑ r ∈ s, if «P» then f r else 0
    simp
    simp only [creationCoeff, annihilationCoeff, ← single_eq_C_mul_T]
    simp only [← single_eq_C, mul_assoc,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply,
      neg_zero, zero_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ih,
      cond, dist, ← mul_ite_zero]
    rw [show listWeight (j :: l) = u M 2 j  + listWeight l from rfl]
    congr 1
    apply sum_congr rfl
    intro r hr
    have e : weight _ + u M 2 r = weight α := Finset.sum_erase_add _ _ hr
    grind [fieldExponent]
    congr 1
    apply sum_congr rfl
    intro r hr
    have e : weight _ + u M 2 r = weight β := Finset.sum_erase_add _ _ hr
    grind [fieldExponent]
end

-- Fermion/FermionBalanced
/-! # Energy conservation in the truncated crossing identity -/

/-- The two field weights determine the multiplier degree exactly. -/
theorem two_mul_order_add {i j } : i.Nonempty → i.card = j.card → 2 * order F weight i F weight j
    + 2 = T F weight i ℤ + weight j :=
  by
  have hw «S» : weight «S» = 2 * ∑ «k» ∈ «S», «k» + S.card
  simp [weight, sum_add_distrib, mul_sum]
  grind [card_pos, order]

/-- Each product order preserves total energy after extracting the two modes. -/
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β }
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    s N : truncatedRhs i j α β s N = 0 := by
  have hL := two_mul_order_add hi hij
  refine sum_eq_zero μ a _ mul_eq_zero_of_right _ <| sub_eq_zero.mpr J
  trans 0
  grind [sum_eq_zero, blockMode]
  exact (mul_eq_zero_of_right _ <| sum_eq_zero μ «k» _ by grind [blockMode]).symm
