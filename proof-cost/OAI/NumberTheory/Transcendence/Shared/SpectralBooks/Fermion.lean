module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Laurent
import OAI.NumberTheory.Transcendence.Shared.Compound

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

open Finset Filter

-- Fermion/Fermion
/-! # The energy grading of integral fermionic states -/

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (by rw [two_mul]; exact Nat.le_add_right ..)) h

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ Nat.succ_pos _)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h i hi => mem_range.mpr ((mode_lt_weight hi).trans_le
    ((Int.le_toNat ((Int.natCast_nonneg _).trans h)).mpr h))

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by simp [weight]

theorem label_nonempty {H : ℕ} (i : Label H) : i.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase i.property)

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  exact_mod_cast mem_states.mp (Finset.mem_of_mem_erase i.property)

theorem card_label (H : ℕ) : Fintype.card (Label H) = (states H).card - 1 := by
  simp [Label, Finset.card_erase_of_mem (empty_mem_states_nat H)]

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

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

private def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

theorem card_channel (H : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (Channel H K) = (H+1)^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero,
    one_mul, mul_assoc]

private def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

/-- A column supported at one block tag lets us sum only over that block. -/
private theorem block_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (f : A × B → ℤ) (g : B → ℤ) :
    (∑ k, f k * (if k.1 = a then g k.2 else 0)) = ∑ b, f (a,b) * g b := by
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

private theorem split_entry {C : State → State → ℤ} {Y : ModeMatrix} (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    {H E : ℕ} {s : ℤ} (i j : Label H) (α β : ↥(states (E : ℤ))) :
    (split Y H E s).entry i j α β = C i.val j.val * (if α = β then 1 else 0) := by
  unfold Factors.entry
  refine (congrArg₂ (· + ·)
    (block_sum (tag j) ((split Y H E s).plusLeft i α)
      (fun l => Y j.val (s-l.1) l.2.val β.val))
    (block_sum (tag j) ((split Y H E s).minusLeft i β)
      (fun l => Y j.val (s-l.1) α.val l.2.val))).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp only [split, tag]
  by_cases he : i.val.card = j.val.card
  · simp only [ite_eq_left he]
    rw [h H E s i j he α β, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ ↦ ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl (fun _ _ ↦ mul_assoc _ _ _)
    · simp only [neg_mul, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_assoc, mul_assoc, mul_comm (Y i.val _ _ _)]
  · simp [he, hzero i.val j.val he]

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

theorem Factors.rowMap_entry {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A) :
    (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]

/-- Inverting the state pairing on the first leg produces the desired tensor
of two independent identities. Both shift signs use the same integer matrices. -/
theorem exists_integral_factors {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y) (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) :
    ∃ F : Factors (Label H) ↥(states (E : ℤ)) (Channel H (PlusStates H E s))
      (Channel H (MinusStates H E s)),
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  refine ⟨(split Y H E s).rowMap B, fun i j α β ↦ ?_⟩
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change ((B * (Matrix.of fun i j : Label H ↦ C i.val j.val)) i j) * _ = _
  rw [hB, Matrix.one_apply]
  split_ifs <;> simp_all

end

-- Fermion/Pascal
/-! # Pascal minors in the integral fermion pairing -/

open Matrix

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    refine sum_subset (range_mono hi) ?_
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge (fun e => hk (mem_range_succ_iff.mpr e))), zero_mul]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

-- Fermion/PascalBinet
/-! # Cauchy–Binet factorization of the fermion Gram minors -/

private theorem stateMinor_of_card (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ}
    (hI : I.card = k) (hJ : J.card = k) :
    stateMinor f I J =
      (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

/-- Sorted column indices of a subset of `Fin N` agree with the sorted natural indices. -/
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (i : Fin k) :
    (S.orderEmbOfFin hS i : ℕ) =
      (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun
    (orderEmbOfFin_unique _ _ (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  exact fun j => mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

/-- The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone. -/
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N) :
    stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J =
      ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let A : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((I.orderEmbOfFin rfl i).choose k : ℤ)
    let B : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun j k ↦ ((J.orderEmbOfFin hJ j).choose k : ℤ)
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <|
        pascal_gram_entry (j := J.orderEmbOfFin hJ j)
          (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        refine sum_congr rfl fun S hS => ?_
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, mul_comm]
        unfold F pascalMinor
        rw [stateMinor_of_card _ rfl ((card_map _).trans hc),
          stateMinor_of_card _ hJ ((card_map _).trans hc)]
        congr 2 <;> ext i j <;>
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, A, B, col, orderEmb_map_val]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := by
        simp [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
      _ = _ := by
        refine sum_subset (by simp [powersetCard_eq_filter]) fun S hS hout => ?_
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    refine sum_eq_zero fun S _ => ?_
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

-- Fermion/PascalTriangular
/-! # The energy filtration of the exterior Pascal matrix -/

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  rw [pascalMinor, stateMinor, dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

/-- In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation. -/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hp := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hσ).2 i (mem_univ i)
      simp [Nat.choose_eq_zero_of_lt hn] at hp
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      simpa only [← hi', heq] using I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ Nat.succ_le_succ (Nat.mul_le_mul_left 2 (hle j)))
      exact ⟨i, mem_univ i, Nat.succ_lt_succ
        (Nat.mul_lt_mul_of_pos_left ((hle i).lt_of_ne hi) (by decide))⟩
  · simp [pascalMinor, stateMinor, hc] at h

-- Fermion/PascalInverse
/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  let rank (i : Label H) := toLex (weight i.val, Fintype.equivFin (Label H) i)
  let := LinearOrder.lift' rank (fun _ _ e =>
    (Fintype.equivFin _).injective (Prod.mk.inj (toLex.injective e)).2)
  rw [Matrix.det_of_isLowerTriangular]
  · simp [pascalMatrix]
  · intro i j hij
    change rank i < rank j at hij
    change pascalMinor i.val j.val = 0
    by_contra hn
    exact (eq_or_weight_lt_of_pascalMinor_ne_zero hn).elim
      (fun e => hij.ne (congrArg rank (Subtype.ext e)))
      (not_lt_of_ge (Prod.Lex.monotone_fst (rank i) (rank j) hij.le))

private theorem gram_pairing (H : ℕ) :
    (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) =
      (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val)) *
        (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply, Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states (H : ℤ)).erase ∅) : S ⊆ range H := by
    exact fun k hk => mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S,hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states (H : ℤ)).erase ∅)
    (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_contra hn
  have hp := (mul_ne_zero_iff.mp hn).1
  have hc : S.card = i.val.card := by
    by_contra e
    exact hp (by simp [pascalMinor, stateMinor, e])
  have hw := eq_or_weight_lt_of_pascalMinor_ne_zero hp
  rw [mem_erase, mem_states, Int.ofNat_le] at hS
  have hne := (label_nonempty i).card_pos
  have hle := label_weight_le i
  apply hS
  refine ⟨nonempty_iff_ne_empty.mp (card_pos.mp (hc.symm ▸ hne)), ?_⟩
  exact hw.elim (fun e => e ▸ hle) (fun h => h.le.trans hle)

/-- The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set. -/
theorem pairing_left_inverse (H : ℕ) :
    ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_pascalMatrix, mul_one, mul_one, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr (fun i ↦ IsUnit.pow _ (isUnit_one.neg))

-- Fermion/WickModes
/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-- Evaluate the field at one. A fixed matrix entry has just one possible degree. -/
def amplitude : List ℕ → State → State → ℤ
  | [], α, β => if α = β then 1 else 0
  | j :: l, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α * amplitude l (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β * amplitude l α (β.erase r)

/-- Doubled degrees avoid a division and exclude the wrong parity automatically. -/
def blockMode (I : State) (b : ℤ) (α β : State) : ℤ :=
  if (weight α : ℤ) - weight β - weight I = 2*b then amplitude (I.sort (· ≤ ·)) α β else 0

theorem weight_eq_of_blockMode_ne_zero {I α β : State} {b : ℤ}
    (h : blockMode I b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + weight I := by
  unfold blockMode at h
  split at h
  · rename_i he
    rw [add_comm (weight β : ℤ), add_assoc, add_comm (weight β : ℤ), ← add_assoc]
    exact (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he))
  · exact (h rfl).elim

-- Fermion/FermionCutoff
/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    ∀ᶠ N : ℕ in atTop, pairing i j * (if α = β then 1 else 0) = truncatedRhs i j α β s N

private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) : states B ⊆ (range N).powerset := by
  intro S hS
  refine mem_powerset.mpr fun i hi => ?_
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (Int.ofNat_le.mp (hw.trans hN)))

/-- Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by
    have hsum := Nat.add_le_add hi hj
    rw [← two_mul H] at hsum
    exact (Nat.sub_le _ _).trans
      ((Nat.div_le_div_right hsum).trans_eq (Nat.mul_div_cancel_left H (by decide : 0 < 2)))
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  -- Restrict either product to its energy window before padding the multiplier.
  have cut (B : ℤ) (hB : B ≤ N) (I J : State) (b c : ℤ)
      (hc : weight β.val + 2 * c + weight J ≤ B) :
      (∑ k ∈ (range N).powerset, blockMode I b α.val k * blockMode J c k β.val) =
      ∑ k : states B, blockMode I b α.val k.val * blockMode J c k.val β.val := by
    rw [sum_coe_sort _ (fun k ↦ blockMode I b α.val k * blockMode J c k β.val)]
    refine (sum_subset (states_subset hB) fun k _ hk => mul_eq_zero_of_right _ ?_).symm
    exact by_contra fun h => hk (mem_states.mpr ((weight_eq_of_blockMode_ne_zero h).trans_le hc))
  rw [if_congr (Subtype.ext_iff (a1 := α) (a2 := β)) rfl rfl, hN, truncatedRhs]
  dsimp only
  let term (a : ℕ) := multiplier L a *
    ((∑ k : PlusStates H E s,
       blockMode i.val (-s-1-L+a) α.val k.val * blockMode j.val (s-a) k.val β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
       blockMode j.val (s-a) α.val k.val * blockMode i.val (-s-1-L+a) k.val β.val)
  change _ = ∑ a : Fin (H+1), term a
  rw [Fin.sum_univ_eq_sum_range]
  unfold term
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := lt_of_not_ge fun haL => (mem_sdiff.mp ha).2 (mem_range_succ_iff.mpr haL)
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    have plus := Int.toNat_le.mp (le_of_max_le_left hN')
    have minus := Int.toNat_le.mp (le_of_max_le_right hN')
    have window {c : ℤ} {u : ℤ} {J : State} (w : weight J ≤ H) (hu : c ≤ u) :
        (weight β.val : ℤ) + 2*c + weight J ≤ E + H + 2*u := by
      rw [add_right_comm]
      exact add_le_add (add_le_add hβ (Int.ofNat_le.mpr w))
        (mul_le_mul_of_nonneg_left hu zero_le_two)
    have hu : -s-1-L+(a : ℤ) ≤ -s :=
      calc
        _ ≤ -s-1-L+(L : ℤ) := add_le_add_right (Int.ofNat_le.mpr haL) _
        _ ≤ -s := by rw [sub_add_cancel]; exact sub_le_self _ zero_le_one
    rw [cut (E+H+2*s) plus i.val j.val _ (s-a) (window hj (sub_le_self _ (Int.natCast_nonneg _))),
      cut (E+H-2*s) minus j.val i.val _ (-s-1-L+a) (by
        simpa only [mul_neg, sub_eq_add_neg] using window hi hu)]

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
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

theorem listWeight_sort (I : State) : listWeight (I.sort (· ≤ ·)) = weight I := by
  change (Multiset.map (fun r : ℕ ↦ 2*r+1) (I.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

/-- Read the coefficient directly, keeping only the doubled energy difference.
Both choices of the variable use the same integer amplitude. -/
theorem mixedNormal_coeff (side : Bool) (l : List ℕ) (α β : State) (b : ℤ) :
    (mixedNormal (l.map (Prod.mk side)) α β).coeff b =
      if fieldExponent side ((weight α : ℤ) - weight β - listWeight l) = 2*b
      then amplitude l α β else 0 := by
  induction l generalizing α β b with
  | nil =>
    by_cases e : α = β
    · simp [mixedNormal, amplitude, e, fieldExponent, listWeight, -single_eq_C_mul_T,
        AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    · simp [mixedNormal, amplitude, e]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, amplitude, List.length_map,
      show (-1 : LaurentPolynomial ℤ)^l.length = C ((-1 : ℤ)^l.length) by simp]
    have cond (P : Prop) [Decidable P] (x y : ℤ) :
        (if P then x+y else 0) = (if P then x else 0) + (if P then y else 0) := by split <;> simp
    have dist (P : Prop) [Decidable P] (s : State) (f : ℕ → ℤ) :
        (if P then ∑ r ∈ s, f r else 0) = ∑ r ∈ s, if P then f r else 0 := by simp
    simp only [creationCoeff, annihilationCoeff, ← single_eq_C_mul_T]
    simp only [← single_eq_C, mul_assoc,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply,
      neg_zero, zero_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ih,
      cond, dist, ← mul_ite_zero]
    rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
    -- Shifting the Laurent exponent is equivalent to shifting doubled energy.
    have shift {x d y : ℤ} (h : y = x + 2*d) :
        fieldExponent side x = 2 * (-fieldExponent side d + b) ↔ fieldExponent side y = 2*b := by
      cases side
      · simp [fieldExponent]
      · simp only [fieldExponent, ite_true, h, mul_add, mul_neg, add_comm (-(2*d)),
          ← sub_eq_add_neg, eq_sub_iff_add_eq]
    congr 1
    · refine sum_congr rfl fun r hr => ?_
      have e : weight (α.erase r) + (2*r+1) = weight α := Finset.sum_erase_add _ _ hr
      refine congrArg (_ * ·) (congrArg (_ * ·) (if_congr (shift ?_) rfl rfl))
      rw [← e]
      push_cast
      grobner
    · congr 1
      refine sum_congr rfl fun r hr => ?_
      have e : weight (β.erase r) + (2*r+1) = weight β := Finset.sum_erase_add _ _ hr
      refine congrArg (_ * ·) (congrArg (_ * ·) (if_congr (shift ?_) rfl rfl))
      rw [← e]
      push_cast
      grobner

end

-- Fermion/FermionBalanced
/-! # Energy conservation in the truncated crossing identity -/

/-- The two field weights determine the multiplier degree exactly. -/
theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  -- Equal cardinalities make the total weight visibly even.
  let n := (∑ k ∈ i, k) + (∑ k ∈ j, k) + i.card
  have h : weight i + weight j = 2*n := by
    rw [hw, hw, add_add_add_comm, ← mul_add, ← hij, ← two_mul, ← mul_add]
  have hn : 1 ≤ n := (card_pos.mpr hi).trans_le (Nat.le_add_left ..)
  rw [order, h, Nat.mul_div_cancel_left _ (by decide), ← Nat.cast_add, h]
  exact_mod_cast (show 2*(n-1)+2 = 2*n by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn])

/-- Each product order preserves total energy after extracting the two modes. -/
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  have hL := two_mul_order_add hi hij
  refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  -- The two shifts sum to zero, in either multiplication order.
  let L := order (weight i) (weight j)
  have he : 2*(-s-1-L+a) + (weight i : ℤ) + (2*(s-a) + weight j) = 0 := by
    rw [add_add_add_comm, ← hL]
    unfold L
    grobner
  have zero {I J k : State} {b c : ℤ}
      (h : 2*b + weight I + (2*c + weight J) = 0) :
      blockMode I b α k * blockMode J c k β = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    apply hαβ
    apply Int.ofNat_inj.mp
    rw [weight_eq_of_blockMode_ne_zero h₁, weight_eq_of_blockMode_ne_zero h₂, ← sub_eq_zero, ← h]
    grobner
  trans 0
  · exact sum_eq_zero fun _ _ => zero he
  · exact (mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => zero ((add_comm ..).trans he))).symm

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
