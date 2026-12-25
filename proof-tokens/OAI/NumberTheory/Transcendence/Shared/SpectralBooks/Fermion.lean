import FLT.Terms
noncomputable section
-- Revised for ShortFLT6, adapted from OpenAI.
section
open Finset
-- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.SpectralBooks.Fermion.State := Finset ℕ
def _root_.Finset.fermionWeight («S» : SpectralBooks.Fermion.State) := L i «S» u ν i
variable {«S» i}
theorem _root_.Membership.mem.mode_lt_weight : i ∈ «S» → i < Finset.fermionWeight «S» := by
  intro hi
  have := hi.single_le_sum (f := (u ν ·)) By.simp
  grind [Finset.fermionWeight]
def _root_.Int.states' («B» : ℤ) := B.toNat.range.powerset.filter (Finset.fermionWeight · ≤ «B»)
@[simp] theorem _root_.SpectralBooks.Fermion.mem_states {«B»} : «S» ∈ Int.states' «B» ↔
    «S».fermionWeight ≤ «B» := by
  simp [Int.states']
  exact names h i hi mem_range.mpr p hi.mode_lt_weight.trans_le by omega
abbrev _root_.Nat.fermionLabel (H : ℕ) := ↥F V Int.states' H erase ∅
abbrev _root_.SpectralBooks.Fermion.ModeMatrix := SpectralBooks.Fermion.State → ℤ →
    SpectralBooks.Fermion.State → FnZ SpectralBooks.Fermion.State
def _root_.Nat.fermionOrder «w» v := fee names B «w» v
def _root_.Nat.multiplier («L» a : ℕ) := ν ^ a * T F «L».choose a ℤ
variable (H «E» : ℕ)
abbrev _root_.Nat.PlusStates s := ↥ F Int.states' B B «E» H M 2 s
abbrev _root_.Nat.MinusStates s := ↥ F Int.states' C B «E» H M 2 s
variable («C» : SpectralBooks.Fermion.State → SpectralBooks.Fermion.State → ℤ) (Y :
    SpectralBooks.Fermion.ModeMatrix)
def _root_.Function.CoefficientIdentity :=
  ∀ (H «E» : ℕ) s (i j : H.fermionLabel) (_ : i.val.card = j.val.card) (α β : Int.states' «E»),
    let := i.val.fermionWeight.fermionOrder j.val.fermionWeight
    «C» i.val j.val * W α β 1 = ∑ a : Fin u H, this.multiplier a * (∑ «k» : H.PlusStates «E» s, Y
        i.val B C C J M s 1 this a α.val k.val * Y j.val C s a k.val β.val - ν ^ M i.val.card
            j.val.card * ∑ «k» : H.MinusStates «E» s, Y j.val C s a α.val k.val * Y i.val B C C J M
                s 1 this a k.val β.val)
structure _root_.SpectralBooks.Fermion.Factors (I A «P» «M» : Type*) where
  (plusLeft plusRight : I → A → «P» → ℤ)
  (minusLeft minusRight : I → A → «M» → ℤ)
variable {I A «P» «M»}
local notation "μ" => SpectralBooks.Fermion.Factors I A «P» «M»
def _root_.SpectralBooks.Fermion.Factors.entry [Fintype «P»] [Fintype «M»] («F» : μ) i j α β := S
    «k» F.plusLeft i α «k» * F.plusRight j β «k» + S «k» F.minusLeft i β «k» * F.minusRight j α «k»
abbrev _root_.Nat.BlockTag := Fin u H × Fin u H
def _root_.Nat.fermionLabel.fermionTag {H} (j : H.fermionLabel) : Nat.BlockTag H := by
  have : j.val.fermionWeight ≤ H
  exact_mod_cast SpectralBooks.Fermion.mem_states.mp j.property.mem_of_mem_erase
  exact (mk j.val.card Nat.lt_succ_of_le <| (by
    simpa [Finset.fermionWeight] using Finset.sum_le_sum (f := J S _ ℕ 1) (g := (u ν ·))
  ) R this,
   mk _ this.lt_succ_of_le)
abbrev _root_.Nat.Channel «K» := Nat.BlockTag H × Fin u H × «K»
def _root_.Function.fermionSplit (H «E» : ℕ) s : SpectralBooks.Fermion.Factors H.fermionLabel F
    Int.states' «E» F H.Channel G H.PlusStates «E» s p H.Channel H.MinusStates «E» s where
  plusLeft i α «k» :=
    let := i.val.fermionWeight.fermionOrder «k».1.2.val
    (W i.val.card «k».1.1.val (this.multiplier «k».2.1 * Y i.val B C C J M s 1 this «k».2.1 α.val
        «k».2.2.val))
  plusRight j β «k» := if «k».1 = j.fermionTag then Y j.val C s «k».2.1 «k».2.2.val β.val else 0
  minusLeft i β «k» :=
    let := i.val.fermionWeight.fermionOrder «k».1.2.val
    (W i.val.card «k».1.1.val (-this.multiplier «k».2.1 * ν ^ M i.val.card «k».1.1.val * Y i.val B C
        C J M s 1 this «k».2.1 «k».2.2.val β.val))
  minusRight j α «k» := W «k».1 j.fermionTag F W Y j.val C s «k».2.1 α.val «k».2.2.val
def _root_.SpectralBooks.Fermion.Factors.rowMap [Fintype I] : μ → Matrix I I ℤ → μ :=
    μ «F» «B» ⟨names i α «k» S l «B» i l * F.plusLeft l α «k»,
        F.plusRight, names i β «k» S l «B» i l * F.minusLeft l β «k», F.minusRight⟩
variable (f : ℕ → ℕ → ℤ) (I «J» : Finset ℕ)
noncomputable def _root_.Finset.stateMinor :=
  if h : J.card = I.card then
    (Matrix.of μ i j f G I.orderEmbOfFin rfl i <| J.orderEmbOfFin h j).det
  else 0
noncomputable def _root_.Finset.pascalMinor := Finset.stateMinor μ i j i.choose j
def _root_.Finset.pairingSign := ν ^ B F I.card.choose 2 L i I i
noncomputable def _root_.Finset.pairing := I.pairingSign * I.stateMinor (μ i j i+j |>.choose i) «J»
@[simp] theorem _root_.SpectralBooks.Fermion.pascalMinor_self : G names Finset.pascalMinor I := by
  rw [Finset.pascalMinor, Finset.stateMinor, dite_eq_left rfl, Matrix.det_of_isLowerTriangular]
  simp
  intro i j hij
  change i < j at hij
  simp [Nat.choose_eq_zero_of_lt <| I.orderEmbOfFin rfl |>.strictMono hij]
noncomputable def _root_.Nat.pascalMatrix : Matrix H.fermionLabel F Nat.fermionLabel H ℤ :=
  Matrix.of μ i j i.val.pascalMinor j.val
theorem _root_.Nat.pairing_left_inverse : ∃ A : Matrix H.fermionLabel H.fermionLabel ℤ, G M A p
    Matrix.of fun i j : Nat.fermionLabel H ↦ i.val.pairing j.val := by
  have hw {a b} : Finset.pascalMinor a b ≠ 0 → a = b ∨ a.fermionWeight > b.fermionWeight
  intro h
  by_cases hc : b.card = a.card
  simp [Finset.pascalMinor, Finset.stateMinor, hc, Matrix.det_apply'] at h
  let receipt σ _ hσ := exists_ne_zero_of_sum_ne_zero h
  simp [prod_eq_zero_iff, Nat.choose_eq_zero_iff] at hσ
  by_cases heq : Q i b.orderEmbOfFin hc i = a.orderEmbOfFin rfl F σ i
  left
  symm
  apply eq_of_subset_of_card_le _ hc.ge
  intro n hn
  let mk i hi := b.range_orderEmbOfFin hc |>.ge hn
  simp [← hi, heq]
  right
  rw [← a.map_orderEmbOfFin_univ rfl, ← b.map_orderEmbOfFin_univ hc, Finset.fermionWeight,
    sum_map, ← Equiv.sum_comp σ, Finset.fermionWeight, sum_map]
  apply sum_lt_sum <;> simp [hσ]
  grind
  simp_all [Finset.pascalMinor, Finset.stateMinor]
  have hm f {a b n} hI hJ : Finset.stateMinor f a b =
    (Matrix.of fun i j : Fin n ↦ f G a.orderEmbOfFin hI i <| b.orderEmbOfFin hJ j).det
  subst n
  simp_all [Finset.stateMinor, dite_eq_left]
  have gram {i j} (hi : i < H) : ∑ n ∈ H.range, i.choose n * T F j.choose n ℤ = (i
    + j).choose i
  rw [i.add_comm j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  symm
  apply sum_subset_zero_on_sdiff By.grind
  grind
  intro n hn
  rw [Nat.choose_symm <| mem_range_succ_iff.mp hn, mul_comm]
  have det1 : H.pascalMatrix.det = 1
  rw [← Matrix.det_transpose, Matrix.BlockTriangular.det (b := ν i i.val.fermionWeight),
    prod_eq_one]
  intro n _
  apply X congrArg _ J trans Matrix.det_one
  ext i j
  change Finset.pascalMinor j.1.1 i.1.1 = _
  rw [Matrix.one_apply]
  split_ifs <;> grind [SpectralBooks.Fermion.pascalMinor_self]
  intro i j h
  by_contra hn
  grind [hw hn]
  have : (Matrix.of (μ i j Finset.pairing ..) = Matrix.diagonal J S i H.fermionLabel
      i.val.pairingSign * M H.pascalMatrix H.pascalMatrix.transpose)
  ext i j
  simp
  simp only [Matrix.of_apply, Finset.pairing, Matrix.mul_apply, Matrix.transpose_apply,
      Nat.pascalMatrix]
  congr
  have hi := SpectralBooks.Fermion.mem_states.mp i.property.mem_of_mem_erase
  by_cases hJ : j.val.card = i.val.card
  let A : Matrix _ H.Fin ℤ := Matrix.of μ a n X i.val.orderEmbOfFin rfl a choose n
  let «B» : Matrix H.Fin _ ℤ := Matrix.of μ n b X j.val.orderEmbOfFin hJ b choose n
  have := Polynomial.coeff_det_X_add_C_card M A «B» 1
  rw [add_comm, Matrix.map_mul, ← Matrix.smul_mul, Matrix.map_one _ eK map_zero eK map_one,
    Matrix.det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.map_mul,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Fintype.card_fin] at this
  rw [Finset.sum_coe_sort _ ν s i.val.pascalMinor s * j.val.pascalMinor s]
  refine Eq.trans J <| sum_congr_of_eq_on_inter (s₁ := H.range.powersetCard i.val.card)
    J J names _ _ _ rfl
  trans (A * «B»).det
  rw [hm _ rfl hJ]
  congr
  ext a
  have := X i.val.orderEmbOfFin_mem rfl a mode_lt_weight
  exact (Fin.sum_univ_eq_sum_range .. R gram By.omega).symm
  rw [← this, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  apply rfl.sum_congr
  intro s hs
  have hc := mem_powersetCard.mp hs |>.2
  have := orderEmbOfFin_unique (s := s.map Fin.valEmbedding) By.simp_all (by simp [Fin.val_inj])
    <| Fin.val_strictMono.comp V s.orderEmbOfFin hc strictMono
  unfold Finset.pascalMinor
  rw [hm _ rfl By.simp_all, hm _ hJ By.simp_all, mul_comm, ← Matrix.det_transpose eK .of,
    ← Matrix.det_mul, ← Matrix.det_submatrix_equiv_self V s.orderIsoOfFin hc toEquiv]
  congr
  ext
  simp [A, «B», ← this, Matrix.mul_apply]
  iterate 2
    intro s hs ht
    by_contra hn
    have := hw <| left_ne_zero_of_mul hn
    simp [Finset.pascalMinor, Finset.stateMinor] at hn hs ht
    grind [→ Membership.mem.mode_lt_weight]
  rw [Finset.stateMinor, hJ.dite_eq_right, sum_eq_zero]
  intro s _
  unfold Finset.pascalMinor Finset.stateMinor
  split_ifs <;> grind
  apply IsUnit.exists_left_inv
  simp [Matrix.isUnit_iff_isUnit_det,this,det1,Matrix.det_diagonal]
  exact cap receipt isUnit_one.neg.pow
def _root_.Finset.wedgeSign r («S» : SpectralBooks.Fermion.State) := ν ^ V S.filter (· < r) card
def _root_.Nat.negativeChoose r j := ν ^ j * (r + j |>.choose j : ℤ)
def _root_.SpectralBooks.Fermion.State.amplitude : List ℕ →
    SpectralBooks.Fermion.State → FnZ SpectralBooks.Fermion.State
  | [], α, β => W α β 1
  | j :: l, α, β =>
      ∑ r ∈ α, r.choose j * α.wedgeSign r * State.amplitude l F α.erase r β + ν ^ l.length * ∑ r ∈
          β, r.negativeChoose j * β.wedgeSign r * State.amplitude l α F β.erase r
def _root_.SpectralBooks.Fermion.State.blockMode (I : SpectralBooks.Fermion.State)
    (b : ℤ) (α β : SpectralBooks.Fermion.State) :=
  W C C α.fermionWeight β.fermionWeight I.fermionWeight M 2 b G α.amplitude I.sort β
noncomputable def _root_.SpectralBooks.Fermion.State.truncatedRhs (i j α β
    : SpectralBooks.Fermion.State) s (N : ℕ) :=
  let := i.fermionWeight.fermionOrder j.fermionWeight
  ∑ a ∈ range u this, this.multiplier a * (∑ «k» ∈ N.range.powerset, i.blockMode B C C J M s 1 this
      a α «k» * j.blockMode C s a «k» β - ν ^ M i.card j.card * ∑ «k» ∈ N.range.powerset,
          j.blockMode C s a α «k» * i.blockMode B C C J M s 1 this a «k» β)
def _root_.SpectralBooks.Fermion.TruncatedIdentity :=
  ∀ (i j α β : SpectralBooks.Fermion.State) (_ : i.Nonempty) (_ : i.card = j.card) s,
    tail N Filter.atTop i.pairing j * W α β 1 = i.truncatedRhs j α β s N
theorem _root_.SpectralBooks.Fermion.coefficientIdentity_of_truncated :
    SpectralBooks.Fermion.TruncatedIdentity → Finset.pairing.CoefficientIdentity
    SpectralBooks.Fermion.State.blockMode :=
  by
  intro h H «E» s i j hij α β
  have := SpectralBooks.Fermion.mem_states.mp i.property.mem_of_mem_erase
  have := SpectralBooks.Fermion.mem_states.mp j.property.mem_of_mem_erase
  have := SpectralBooks.Fermion.mem_states.mp β.property
  let receipt N hN hN' := h i.val j.val α.val β.val (by
      grind) hij s |>.and F Filter.eventually_ge_atTop B B «E» H M 2 s.natAbs |>.exists
  -- Restrict either product to its energy window before padding the multiplier.
  have cut («B» : ℤ) (hB : «B» ≤ N) I «J» b c
      (hc : β.val.fermionWeight + ν c + «J».fermionWeight ≤ «B») :
      ∑ «k» ∈ N.range.powerset, I.blockMode b α.val «k» * SpectralBooks.Fermion.State.blockMode «J»
          c «k» β.val =
      ∑ «k» : «B».states', SpectralBooks.Fermion.State.blockMode I b .. *
          SpectralBooks.Fermion.State.blockMode ..
  exact (sum_subset (by
    grind [SpectralBooks.Fermion.mem_states, → Membership.mem.mode_lt_weight]) (by
    grind [SpectralBooks.Fermion.mem_states, SpectralBooks.Fermion.State.blockMode])).symm.trans
      (sum_coe_sort ..).symm
  rw [rfl.if_congr Res Subtype.ext_iff rfl, hN]
  refine (w p sum_subset by grind [Nat.fermionOrder]).trans w V Finset.sum_range _ trans
      rfl.sum_congr J u a _
  swap
  by_cases ha : a.val ≤ i.val.fermionWeight.fermionOrder j.val.fermionWeight
  congr 2
  apply cut <;> omega
  congr 1
  apply cut <;> omega
  all_goals simp_all [Nat.multiplier, Nat.choose_eq_zero_of_lt]
abbrev _root_.SpectralBooks.Fermion.FieldLabel := Bool × ℕ
def _root_.Bool.fieldExponent (side : Bool) (d : ℤ) := μ side d
variable (f : SpectralBooks.Fermion.FieldLabel) (r : ℕ)
def _root_.Nat.creationCoeff :=
  LaurentPolynomial.C T F r.choose f.2 ℤ * LaurentPolynomial.T F f.1.fieldExponent C r f.2
def _root_.Nat.annihilationCoeff := LaurentPolynomial.C F r.negativeChoose f.2 * LaurentPolynomial.T
    p f.1.fieldExponent fee L r - f.2
def _root_.Finset.mixedNormal : List SpectralBooks.Fermion.FieldLabel → SpectralBooks.Fermion.State
    → SpectralBooks.Fermion.State → LaurentPolynomial ℤ
  | [], α, β => W α β 1
  | f :: l, α, β =>
    ∑ r ∈ α, r.creationCoeff f * LaurentPolynomial.C F α.wedgeSign r * Finset.mixedNormal l F
        α.erase r β + ν ^ l.length * ∑ r ∈ β, r.annihilationCoeff f * LaurentPolynomial.C F
            β.wedgeSign r * Finset.mixedNormal l α F β.erase r
def _root_.List.listWeight (l : List ℕ) := l.map (u ν ·) |>.sum
theorem _root_.SpectralBooks.Fermion.listWeight_sort I : I.sort.listWeight =
    Finset.fermionWeight I := by
  change X Multiset.map _ (I.sort : Multiset ℕ) sum = _
  simp
  rfl
theorem _root_.SpectralBooks.Fermion.mixedNormal_coeff side l α β b :
    X α.mixedNormal w l.map Prod.mk side β coeff b = W F side.fieldExponent C C α.fermionWeight
        β.fermionWeight l.listWeight M 2 b W SpectralBooks.Fermion.State.amplitude l α β := by
  induction l generalizing α β b
  by_cases e : α = β
  simp [Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude, e, Bool.fieldExponent,
      List.listWeight, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.one_def,
  Finsupp.single_apply, eq_comm]
  simp_all [Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude]
  rename_i j l ih
  rw [List.map_cons, Finset.mixedNormal, SpectralBooks.Fermion.State.amplitude, List.length_map,
    show (ν ^ l.length = p LaurentPolynomial.C ν ^ l.length) by simp]
  simp only [Nat.creationCoeff, Nat.annihilationCoeff, ← LaurentPolynomial.single_eq_C_mul_T]
  simp only [← LaurentPolynomial.single_eq_C, mul_assoc, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, ih, ite_add_zero, ite_sum_zero, ← mul_ite_zero]
  rw [show List.listWeight (j :: l) = u ν j + l.listWeight from rfl]
  congr 1
  all_goals
    first | apply rfl.sum_congr | congr 1; apply rfl.sum_congr
    intro r hr
    have := Finset.sum_erase_add _ (ν i u ν i) hr
    grind [Bool.fieldExponent, Finset.fermionWeight]
theorem _root_.Finset.Nonempty.two_mul_order_add {j} : i.Nonempty → i.card = j.card → 2 *
    i.fermionWeight.fermionOrder j.fermionWeight + 2 = T F Finset.fermionWeight i ℤ +
    Finset.fermionWeight j := by
  have hw «S» : («S».fermionWeight = ν L «k» «S» «k» + S.card)
  simp [Finset.fermionWeight, sum_add_distrib, mul_sum]
  grind [Nat.fermionOrder]
end
section
open Finset
-- Revised for ShortFLT9, adapted from OpenAI.
variable {α «k» «E» : Type*} [CommRing «k»] [Ring «E»] [Algebra «k» «E»]
local notation "k" => List α
def _root_.Function.fermionNormal «k» [CommRing «k»] [Algebra «k» «E»] («C» A : α → «E») : k → «E»
  | [] => 1
  | f :: r => «C» f * Function.fermionNormal «k» «C» A r + (ν : «k») ^ r.length •
      (Function.fermionNormal «k» «C» A r * A f)
variable («C» A : α → «E») (κ : α → α → «k») (x : α)
local notation "J" "K" => «C».fermionNormal «k» A
def _root_.Function.contractions (r : k) :=
  ∑ j : r.length.Fin, (J M 1 ^ j.val * κ x r[j.val]) • J K F r.eraseIdx j.val
theorem _root_.SpectralBooks.Fermion.contractions_cons f r : «C».contractions A κ x (f :: r) = κ x f
    • J K r - «C» f * «C».contractions A κ x r + (-1 : «k») ^ r.length • («C».contractions A κ x r *
    A f) := by
  simp [Function.contractions, Fin.sum_univ_succ, Function.fermionNormal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  congr with j
  have := List.length_eraseIdx_add_one j.2
  have : (ν ^ r.length = -(ν : «k») ^ V r.eraseIdx j.val length)
  grind
  simp_all [pow_succ,  smul_smul, mul_comm]
def _root_.List.Matching : k → k → Type
  | [], _ => Unit
  | _ :: l, r => List.Matching l r ⊕ Σ j : r.length.Fin, List.Matching l <| r.eraseIdx j.val
instance _root_.SpectralBooks.Fermion.matchingFintype : (l r : k) → Fintype <| List.Matching l r
  | [], _ => inferInstanceAs F Fintype Unit
  | _ :: l, r => by
    letI := SpectralBooks.Fermion.matchingFintype l r
    letI (j : r.length.Fin) := SpectralBooks.Fermion.matchingFintype l <| r.eraseIdx j.val
    exact inferInstanceAs p Fintype _ ⊕ _
def _root_.List.Matching.residual : {l r : k} → l.Matching r → k
  | [], r, _ => r
  | x :: _, _, .inl m => x :: List.Matching.residual m
  | _ :: _, _, .inr V m => List.Matching.residual m
def _root_.List.Matching.weight [CommRing «k»] (κ : α → α → «k») :
    {l r : k} → l.Matching r → «k»
  | [], _, _ => 1
  | _ :: _, _, .inl m => List.Matching.weight κ m
  | x :: l, r, .inr mk j m =>
    ν ^ l.length * (ν ^ j.val * κ x (r[j.val])) * List.Matching.weight κ m
variable (H : List α → «E») (l r : List α)
def _root_.Function.wickSum := ∑ «p» : l.Matching r, p.weight κ • H p.residual
theorem _root_.SpectralBooks.Fermion.wickSum_cons x l r : κ.wickSum H (x :: l) r = κ.wickSum (H <| x
    :: ·) l r + ∑ j : r.length.Fin, (J M 1 ^ l.length * ((-1) ^ j.val * κ x r[j.val])) •
    Function.wickSum κ H l F r.eraseIdx j.val := by
  unfold Function.wickSum
  change ∑ «p» : List.Matching .. ⊕ Σ j : r.length.Fin, List.Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [List.Matching.residual, List.Matching.weight, Finset.smul_sum, smul_smul]
local notation "Q" => (ν : «k»)
theorem _root_.SpectralBooks.Fermion.wickSum_normal_cons : κ.wickSum («C».fermionNormal «k» A <| x
    :: ·) l r = «C» x * κ.wickSum J K l r + (J M 1^l.length * (Q)^r.length) • (κ.wickSum J K l r * A
    x) := by
  have hs (l  : k) («p» : l.Matching r) :
    (ν ^ p.residual.length = ν ^ l.length * Q ^ r.length)
  induction l generalizing r
  simp [List.Matching.residual]
  rcases «p» with «p» | ⟨j,«p»⟩
  simp [List.Matching.residual]
  grind
  rw [List.Matching.residual]
  have := List.length_eraseIdx_add_one j.2
  grind
  simp only [Function.wickSum, Function.fermionNormal, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum,
  Finset.sum_add_distrib, hs, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm]
theorem _root_.SpectralBooks.Fermion.mul_normal (a : «E») (d : α → «k») (hc : Q y a * «C» y + «C» y
    * a = Algebra.algebraMap «k» «E» (κ x y - d y)) (hd : Q y a * A y + A y * a = Algebra.algebraMap
    «k» «E» F d y) r : a * J K r = (Q) ^ r.length • (J K r * a) + «C».contractions A κ x r := by
  induction r
  simp [Function.fermionNormal, Function.contractions]
  rename_i f r ih
  obtain h | h := r.length.even_or_odd <;>
    simp [SpectralBooks.Fermion.contractions_cons, Function.fermionNormal, pow_succ,
      h.neg_one_pow, mul_add, ← mul_assoc a, eq_sub_of_add_eq Res hc,
      eq_sub_of_add_eq Res hd, sub_mul, mul_sub, ih, Algebra.algebraMap_eq_smul_one, add_mul,
      sub_smul, mul_assoc] <;>
    abel
section
variable (hac : R x y A x * «C» y + «C» y * A x = Algebra.algebraMap «k» «E» G κ x y)
include hac
theorem _root_.SpectralBooks.Fermion.normal_mul_normal (haa : R x y K A x * A y + A y * A x) l r
    : J K l * J K r = ∑ «p» : l.Matching r, p.weight κ • J K p.residual := by
  have auxLemma x := SpectralBooks.Fermion.mul_normal «C» A κ x F A x 0
    By.simp_all By.simp_all
  change _ = Function.wickSum ..
  induction l generalizing r
  change 1 * Function.fermionNormal .. = ∑ _ : Unit, 1 • J K r
  simp
  rename_i ih
  rw [Function.fermionNormal, SpectralBooks.Fermion.wickSum_cons,
      SpectralBooks.Fermion.wickSum_normal_cons]
  simp [← ih, add_mul, mul_assoc, auxLemma, mul_add, Function.contractions, Finset.mul_sum,
    Finset.smul_sum, smul_smul, add_assoc]
theorem _root_.SpectralBooks.Fermion.wickSum_reverse (hcc : R x y K «C» x * «C» y + «C» y * «C» x) l
    r : Function.wickSum (μ x y -κ y x) J K l r = (Q)^ M l.length r.length • («C».fermionNormal
    «k» A r * J K l) := by
  induction l generalizing r
  change ∑ _ : Unit, 1 • J K r = _
  simp [Function.fermionNormal]
  rename_i x l ih
  have e := SpectralBooks.Fermion.mul_normal «C» A (μ a b κ b a) x F «C» x (κ · x) By.simp_all
    By.grind r
  have hs (j : r.length.Fin) : Q ^ V r.eraseIdx j.val length = -Q ^ r.length
  have := pow_succ (Q) V r.eraseIdx j.val length
  rw [List.length_eraseIdx_add_one j.2] at this
  simp [this]
  rw [SpectralBooks.Fermion.wickSum_cons, SpectralBooks.Fermion.wickSum_normal_cons]
  obtain h | h := l.length.even_or_odd <;>
    simp [ih, Function.fermionNormal, pow_add, pow_mul, h.neg_one_pow, hs, ← mul_assoc F «C» x, e,
      Function.contractions, Finset.sum_mul, Finset.smul_sum, add_mul, mul_add, smul_smul,
      mul_assoc] <;>
    ring_nf <;>
    abel
end
theorem _root_.SpectralBooks.Fermion.weighted_anticommutator {«k» «E» ι} [CommRing «k»] [Ring «E»]
    [Algebra «k» «E»] [Fintype ι] (a c : ι → «E») (v «w» : ι → «k») : (S i v i • a i) * S j «w» j •
    c j + (S j «w» j • c j) * S i v i • a i = S i S j (v i * «w» j) • (a i * c j + c j * a i) := by
  simp [sum_mul, mul_sum, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, mul_comm]
  exact Finset.sum_comm
variable (i) {s j}
theorem _root_.Nat.wedgeSign_insert : j ∉ s → Finset.wedgeSign i G Insert.insert j s = (if j < i
    then ν else 1) * s.wedgeSign i :=
  by
  intro hj
  grind [Finset.wedgeSign, filter_insert, pow_succ]
theorem _root_.Membership.mem.wedgeSign_erase : j ∈ s → Finset.wedgeSign i F s.erase j = (if j < i
    then ν else 1) * Finset.wedgeSign i s := by
  intro
  have := i.wedgeSign_insert <| notMem_erase j s
  simp_all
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
def _root_.Fin.creation: names Matrix F Nat.FockState N <| «K»:= Matrix.of μ α β μ (r.val ∈ α.val) W
    F α.erase r β G Finset.wedgeSign r α.val
def _root_.Fin.annihilation := V r.creation «K» transpose
theorem _root_.SpectralBooks.Fermion.creation_apply α β : Fin.creation «K» r α β = μ (r.val ∈ α.val)
    W F α.erase r β T F α.val.wedgeSign r «K» := rfl
theorem _root_.SpectralBooks.Fermion.creation_mul_apply («B» : Matrix ..) (α β : N.FockState) :
    M F r.creation «K» «B» α β =
      if r.val ∈ α.val then T F α.val.wedgeSign r «K» * «B» F α.erase r β else 0 := by
  simp [Matrix.mul_apply, SpectralBooks.Fermion.creation_apply]
theorem _root_.SpectralBooks.Fermion.creation_mul_creation (i j : N.Fin) :
    K i.creation «K» * j.creation «K» + j.creation «K» * i.creation «K» := by
  ext α 
  simp [SpectralBooks.Fermion.creation_mul_apply, SpectralBooks.Fermion.creation_apply]
  have herase r s : V α.erase r erase s = V α.erase s erase r := Subtype.ext erase_right_comm
  have hval r :  α.erase r = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  grind
  by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
    simp [hi, hj, hval, Ne.symm hij, herase]
  split
  rw [hi.wedgeSign_erase , hj.wedgeSign_erase]
  push_cast
  grind
  simp
theorem _root_.Fin.annihilation_mul_creation (s) :
    r.annihilation «K» * s.creation «K» + s.creation «K» * r.annihilation «K» = W r s 1 := by
  have auxLemma i s : s.wedgeSign i * Finset.wedgeSign i s = 1
  simp [Finset.wedgeSign, ← mul_pow]
  have ha α β : (r.annihilation «K» α β = if r.val ∈ α.val then 0 else W F α.insert r β T F
      α.val.wedgeSign r «K»)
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
    (Subtype.ext h.erase_insert : V α.insert r erase r = α), Nat.wedgeSign_insert ..,  this]
  have hn : r.val ≠ s.val
  omega
  have hins : V α.insert r val = Insert.insert .. := rfl
  have : α.erase s.val = α.val.erase s.val := rfl
  rw [hrs.ite_eq_right]
  by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
    simp [hr, hs, SpectralBooks.Fermion.creation_apply,  hins, this, hn, hn.symm, (Subtype.ext <|
      erase_insert_of_ne hn : V α.insert r erase s = V α.erase s insert r)]
  by_cases hb : V α.erase s insert r = β
  rw [ite_eq_left hb, ite_eq_left hb, Nat.wedgeSign_insert _ hr, hs.wedgeSign_erase _]
  push_cast
  grind
  grind
  change Fin.creation .. = _
  simp [SpectralBooks.Fermion.creation_apply,
      Subtype.ext_iff,Nat.FockState.insert,Nat.FockState.erase]
  split_ifs
  all_goals grind [Membership.mem.wedgeSign_erase]
variable (N : ℕ)
noncomputable def _root_.Nat.contractionPolynomial f g :=
  ∑ r : N.Fin, r.val.annihilationCoeff f * r.val.creationCoeff g
def _root_.Nat.creationField f :=
  ∑ r : N.Fin, r.val.creationCoeff f • r.creation F LaurentPolynomial ℤ
def _root_.Nat.annihilationField f :=
  ∑ r : N.Fin, r.val.annihilationCoeff f • r.annihilation F LaurentPolynomial ℤ
end
section
open Finset
-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Nat.kernelNumerator i j := ν ^ i * (i + j |>.choose i : ℤ)
def _root_.Int.forwardKernel («k» : ℕ) : FnZ ℤ
  | .ofNat n => PowerSeries.coeff n X PowerSeries.invOneSubPow ℤ «k» val
  | .negSucc _ => 0
def _root_.Int.reverseKernel «k» s := ν ^ «k» * Int.forwardKernel «k» C J M s «k»
variable (rev : Bool) («k» : ℕ)
def _root_.Bool.poleEmbed («P» : Polynomial ℤ) :=
  if rev then LaurentPolynomial.C (ν ^ «k») * (LaurentPolynomial.T L «k» * LaurentPolynomial.invert
      P.toLaurent) else P.toLaurent
local notation "E" => LaurentPolynomial ℤ
def _root_.Bool.PoleApprox c («p» : ℕ → E) := ∃ «P» : ℕ → Polynomial ℤ, (Q N «p» N = rev.poleEmbed
  «k» F «P» N) ∧ Q n tail N Filter.atTop V «P» N coeff n = c * Int.forwardKernel «k» n
theorem _root_.Bool.constant c : Bool.PoleApprox rev 0 c k LaurentPolynomial.C c := by
  refine receipt (Polynomial.C c) J ν n Filter.Eventually.of_forall ν N J
  simp [Bool.poleEmbed]
  rw [Polynomial.coeff_C]
  simp [Int.forwardKernel, PowerSeries.invOneSubPow_zero]
def _root_.List.wordWeight (l : List SpectralBooks.Fermion.FieldLabel) := (l.map ν x u ν x.2).sum
theorem _root_.SpectralBooks.Fermion.normal_matrix_apply N l α β : Function.fermionNormal (E)
    N.creationField F Nat.annihilationField N l α β = α.val.mixedNormal l β.val := by
  have  («S» : N.FockState) (g : ℕ → E) :
    (∑ r : N.Fin, μ (r.val ∈ S.val) F g r.val = L r S.val F g r)
  rw [Fin.sum_univ_eq_sum_range ν r if r ∈ S.val then g r else 0, ← Finset.sum_filter]
  congr
  grind
  unfold Nat.creationField Nat.annihilationField
  induction l generalizing α β
  simp only [Function.fermionNormal, Finset.mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  rename_i ih
  simp [Function.fermionNormal, Finset.mixedNormal, Finset.sum_mul, Finset.mul_sum,
     Matrix.sum_apply]
  simp only [Fin.annihilation] at ih
  simp [Matrix.mul_apply, Fin.annihilation, SpectralBooks.Fermion.creation_apply, ih]
  simp [Nat.FockState.erase]
  grind
def _root_.Bool.fieldWord : Bool → SpectralBooks.Fermion.State → List
    SpectralBooks.Fermion.FieldLabel := μ side I I.sort K map Prod.mk side
def _root_.Nat.fieldMatrix N side I := Function.fermionNormal (E) N.creationField F
  Nat.annihilationField N G Bool.fieldWord side I
def _root_.Function.fullContractions {α «k»} [CommRing «k»] (κ : α → α → «k») l r :=
  ∑ «p» : List.Matching l r, μ p.residual.isEmpty F p.weight κ
def _root_.SpectralBooks.Fermion.LaurentCrossingIdentity :=
  ∀ i j a b: SpectralBooks.Fermion.State, i.Nonempty → i.card = j.card → a.fermionWeight =
      b.fermionWeight → Q s tail N Filter.atTop ∀ α β: Nat.FockState N, α.val = a → β.val = b → (B F
          LaurentPolynomial.T 1 ^ i.fermionWeight.fermionOrder j.fermionWeight * (M G N.fieldMatrix
              Bool.false i G N.fieldMatrix Bool.true j α β - ν ^ M i.card j.card * M G N.fieldMatrix
                  Bool.true j G N.fieldMatrix Bool.false i α β)).coeff s = i.pairing j * W a b 1
theorem _root_.SpectralBooks.Fermion.truncatedIdentity_of_laurent :
    SpectralBooks.Fermion.LaurentCrossingIdentity → SpectralBooks.Fermion.TruncatedIdentity := by
  intro h i j α β hi hij s
  have := hi.two_mul_order_add hij
  by_cases hab : α.fermionWeight = β.fermionWeight
  filter_upwards [h i j α β hi hij hab s,
    Filter.eventually_ge_atTop α.fermionWeight] with N hN hM
  rw [← (hN M α <| M β) rfl rfl, sub_eq_neg_add, add_pow, sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  congr with a
  rw [(by
    rw [neg_pow]
    simp [Nat.multiplier, LaurentPolynomial.T_pow]
    ring : _^a * 1^_ * _ = AddMonoidAlgebra.single (a : ℤ)
      ((i.fermionWeight.fermionOrder j.fermionWeight).multiplier a)),
    AddMonoidAlgebra.coeff_single_mul_apply]
  congr 1
  have pair x y : (N.fieldMatrix Bool.false i x y = AddMonoidAlgebra.single 0 W
      SpectralBooks.Fermion.State.amplitude Res i.sort x.val y.val)
  ext
  simp [Nat.fieldMatrix, SpectralBooks.Fermion.normal_matrix_apply, Bool.fieldWord,
    SpectralBooks.Fermion.mixedNormal_coeff, Bool.fieldExponent,
    -LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, eq_comm]
  obtain h | h := i.card * j.card |>.even_or_odd <;>
    simp [h.neg_one_pow, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, pair,
      mul_comm P G N.fieldMatrix Bool.true j, -LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single_mul_apply, ← sum_coe_sort N.range.powerset] <;>
    congr with x <;>
    rw [Nat.fieldMatrix, SpectralBooks.Fermion.normal_matrix_apply, Bool.fieldWord,
      SpectralBooks.Fermion.mixedNormal_coeff, SpectralBooks.Fermion.listWeight_sort] <;>
    grind [Bool.fieldExponent, SpectralBooks.Fermion.State.blockMode]
  iterate 2 grind [→ Membership.mem.mode_lt_weight]
  filter_upwards
  intro
  rw [ite_eq_right, MulZeroClass.mul_zero]
  symm
  apply sum_eq_zero
  intros
  rw [sum_eq_zero, sum_eq_zero] <;> grind [SpectralBooks.Fermion.State.blockMode]
  tauto
end
open Finset Topology
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Finset.fermionEnergy (s : Finset ℕ) := L i s T u M 2 i ℝ
variable (H : ℝ)
def _root_.Real.fermionStates : Finset <| Finset ℕ := Int.states' ⌊H⌋
@[simp] theorem _root_.SpectralBooks.mem_fermionStates {s H} :
    s ∈ H.fermionStates ↔ Finset.fermionEnergy s ≤ H := by
  simp [Real.fermionStates, Int.le_floor, Finset.fermionWeight, Finset.fermionEnergy]
theorem _root_.SpectralBooks.Fermion.states_eq_fermionStates «B» : Int.states' «B» =
    Real.fermionStates «B» := by
  simp [Real.fermionStates]
def _root_.Real.fermionCount := H.fermionStates.card
def _root_.Nat.stride «k» (b : Bool) : (Σ _ : Fin «k», ℕ) ↪ ℕ where
  toFun t := (if b then t.1.rev else t.1) + «k» * t.2
  inj' := by
    rintro ⟨j⟩ _ he
    have hm := congrArg (· % «k») he
    have := congrArg (· / «k») he
    simp [Nat.mod_eq_of_lt] at hm
    simp [P Nat.add_mul_div_left j.pos] at this
    have :=  Fin.ext hm
    grind
def _root_.Bool.weave {«k»} b x := univ.sigma x K map Nat.stride «k» b
def _root_.SpectralBooks.rates := {r | J E x Real.log F Real.fermionCount μ x / x = r}
theorem _root_.SpectralBooks.fermionCount_pos : OVal (Real.fermionCount μ H : ℝ) := by
  simp [Real.fermionCount]
  use ∅
  simp [Finset.fermionEnergy,sq_nonneg]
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
  simpa [g, «u», hx.ne'] using V Real.exp_pos _ le
  let := ⌊μ x⌋.toNat
  have hp := SpectralBooks.fermionCount_pos x
  have := Real.log_le_log w hp.mul_pos Real.exp_pos _ (
    calc
      _ = ∑ _ ∈ Real.fermionStates μ x, Real.exp L x := by simp [Real.fermionCount]
      _ ≤ ∑ s ∈  _, ∏ i ∈ s, f i := by
        apply sum_le_sum
        intro s hs
        rw [← Real.exp_sum, ← mul_sum]
        refine Real.exp_le_exp.mpr <| le_trans J <| mul_le_mul_of_nonpos_left
          F SpectralBooks.mem_fermionStates.mp hs <| By.linarith
        apply le_of_eq
        grind
      _ ≤ ∑ s ∈ this.range.powerset, ∏ i ∈ s, f i := sum_le_sum_of_subset_of_nonneg Res
        filter_subset k cap by positivity
      _ = ∏ i ∈ this.range, u F f i := V prod_add_one _ symm
      _ ≤  _ := by
        rw [Real.exp_sum]
        exact prod_le_prod₀ cap by positivity
          cap Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr <|
          bound this :  _ * Real.exp J M x ≤ Real.exp x)
  rw [hp.ne'.log_mul V Real.exp_pos _ ne', Real.log_exp, Real.log_exp] at this
  apply hx.div_le_iff₀.mpr
  linarith
theorem _root_.LT.lt.tendsto_label_log_of_states {H : FnN ℕ} {t} : OVal t → Filter.atTop.Tendsto
    (ν n Real.logb 2 V Int.states' F H n card / n) F 𝓝 t → Filter.atTop.Tendsto (ν n Real.logb 2 w
    Fintype.card Nat.fermionLabel F H n / n) F 𝓝 t := by
  intro ht h
  have hl H : Fintype.card F Nat.fermionLabel H + 1 = V Int.states' H card
  rw [Fintype.card_coe, card_erase_add_one]
  simp [Finset.fermionWeight]
  simp only [← hl] at h
  have := h.sub <| tendsto_const_div_atTop_nhds_zero_nat 1
  rw [sub_zero] at this
  apply this.tendsto_of_tendsto_of_tendsto_of_le_of_le' h <;>
    filter_upwards [h.eventually_const_lt ht] with n hn <;>
    generalize Fintype.card w Nat.fermionLabel H n = c at hn ⊢ <;>
    cases c
  simp at hn
  rename_i c
  rw [← sub_div]
  gcongr
  have := Real.logb_le_logb_of_le one_lt_two (x := c + 1 + 1) (y := 2 * (c + 1)) By.positivity
    (by norm_cast; omega)
  rw [Real.logb_mul two_ne_zero By.positivity, Real.logb_self_eq_one one_lt_two] at this
  push_cast
  linarith
  simp at hn
  gcongr <;> simp
abbrev _root_.SpectralBooks.Fermion.countCoefficient := SupSet.sSup SpectralBooks.rates / Real.log 2
theorem _root_.SpectralBooks.Fermion.countCoefficient_pos : OVal
    SpectralBooks.Fermion.countCoefficient := div_pos (by
    apply lt_of_lt_of_le _ <| le_csSup SpectralBooks.rates_bdd receipt 1 zero_lt_one rfl
    exact div_pos (Real.log_pos <| by
     exact_mod_cast by
      apply Finset.one_lt_card.mpr
      exact receipt ∅ (by norm_num [Finset.fermionEnergy]) mk {0} by
         norm_num [Finset.fermionEnergy]) zero_lt_one) p Real.log_pos by norm_num
theorem _root_.SpectralBooks.Fermion.tendsto_states_log {«B» : FnZ ℕ} {«w»} (hw : OVal «w»)
    (hB : Filter.atTop.Tendsto (ν n «B» n / μ T n ℝ) F 𝓝 X «w» μ
        SpectralBooks.Fermion.countCoefficient) :
    Filter.Tendsto (ν n Real.logb 2 V Int.states' F «B» n card / n) Filter.atTop <| 𝓝 √«w» := by
  have hc := SpectralBooks.Fermion.countCoefficient_pos
  have hX : Filter.Tendsto ..
  apply X hB.pos_mul_atTop By.positivity F V Filter.tendsto_pow_atTop two_ne_zero comp
      tendsto_natCast_atTop_atTop congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  apply div_mul_cancel₀
  positivity
  have : Filter.Tendsto (ν x Real.log F Real.fermionCount μ x / x) Filter.atTop w 𝓝 sSup
      SpectralBooks.rates
  refine tendsto_order.mpr ⟨μ b hb J, μ b hb J⟩
  let G (receipt x hx rfl) hbx := exists_lt_of_lt_csSup T L _ 1 zero_lt_one rfl
      SpectralBooks.rates.Nonempty hb
  have := V tendsto_nat_floor_mul_div_atTop V inv_pos.mpr hx le mul_const w Real.log
      Real.fermionCount
      J G x 2 K sub tendsto_const_nhds (x := Real.log 2).div_atTop Filter.tendsto_id
  rw [sub_zero, inv_mul_eq_div] at this
  filter_upwards [Filter.eventually_gt_atTop 0, this.eventually_const_lt hbx] with y hy hly
  let «k» := ⌊ x⁻¹ * y⌋₊
  have : (T (μ x).fermionCount ℝ ^ «k» ≤ ν (μ y).fermionCount)
  norm_cast
  have := pow_le_pow_left₀ By.positivity w (le_inv_mul_iff₀ (b := y) hx).mp Nat.floor_le
      By.positivity 2
  have auxLemma x  :
    Finset.fermionEnergy F Bool.false.weave x + Finset.fermionEnergy F Bool.true.weave x =
      2 * «k» * S j Finset.fermionEnergy F x j
  simp [Finset.fermionEnergy, Bool.weave, sum_sigma, ← sum_add_distrib, mul_sum]
  congr with j
  congr with a
  simp [Nat.stride]
  linarith
  have fits (x : «k».Fin → ↥ (μ x).fermionStates) : E b Bool.weave b _ ∈ (μ y).fermionStates
  have e := auxLemma J V x val
  simp
  by_contra!
  linarith [mul_le_mul_of_nonneg_left (by
    simpa using sum_le_sum (s :=
        univ) Local j SpectralBooks.mem_fermionStates.mp V x j property)
        «k».cast_nonneg]
  choose b hb using fits
  let f x : Bool × ↥ (μ y).fermionStates := (b x, mk _ hb x)
  simpa [Real.fermionCount] using Fintype.card_le_of_injective f <| by
    intro x y e
    simp [f] at e
    have := e.2
    rw [e.1] at this
    ext i a
    simpa using Finset.ext_iff.mp G Finset.map_injective _ this mk i a
  have := Real.log_le_log G pow_pos F SpectralBooks.fermionCount_pos x «k» this
  rw [Real.log_pow, two_ne_zero.log_mul F SpectralBooks.fermionCount_pos y] at this
  apply hly.lt_of_lt_of_le
  rw [id_eq, div_mul_eq_mul_div, ← sub_div]
  gcongr
  linarith
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  exact hb.lt_of_le_of_lt G le_csSup SpectralBooks.rates_bdd receipt x hx rfl
  have := this.comp (Real.tendsto_sqrt_atTop.comp hX) |>.div_const (Real.log 2) |>.mul <| by
    simpa [hc.le.sqrt_sq,  sq_nonneg _] using hB.sqrt
  rw [hc.ne'.mul_div_cancel₀ _] at this
  apply this.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with
  grind [SpectralBooks.Fermion.states_eq_fermionStates, Real.fermionCount, Real.logb,
    Real.sq_sqrt]
def _root_.Nat.fermionCut x (n : ℕ) := ⌊ x / μ SpectralBooks.Fermion.countCoefficient * μ n⌋₊
