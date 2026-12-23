-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick

/-! # Exterior powers

Restrict the fermion identity to the subspace of a prescribed degree.
Each creation raises the degree by one. Thus only one level can occur
in the middle of either matrix product.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset
abbrev Level «Q» b := {«S» : FockState «Q» // S.val.card = b}
theorem card_level «Q» b : Fintype.card G Level «Q» b = Q.choose b := by
  rw [Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ V range «Q» powerset)
      (·.card =
    b)).trans
      <| Equiv.subtypeEquivRight ν x by simp : Level .. ≃ ↥(range «Q» |>.powersetCard b)),
        Fintype.card_coe, card_powersetCard, card_range]

variable (K) [CommRing K] {«Q» b}
def create : Fin «Q» → Matrix G Level «Q» u b G Level «Q» b K :=
  names i U «S» creation K i U.val S.val
def contract : Fin «Q» → Matrix G Level «Q» b G Level «Q» u b K :=
  names j «R» «S» annihilation K j R.val S.val

theorem anticommutator i j :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix Res Level G Level «Q» u b K) := by
  have auxLemma {i } {x y : FockState «Q»} (h : creation K i x y ≠ 0) :
    x.val.card = u y.val.card
  rw [creation_apply] at h
  split at h <;> try contradiction
  rename_i hi
  split at h <;> try contradiction
  subst y
  exact card_erase_add_one hi |>.symm
  ext «R» «S»
  have h := congrArg (· R.val S.val)
    <| annihilation_mul_creation K j i
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h
  erw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (b := S z annihilation K j R.val z * creation K i z S.val +
      S z creation K i R.val z * annihilation K j z S.val) W congrArg₂ _ J J J
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (μ x hx mul_eq_zero_of_right _ <| Classical.byContradiction ν he hx ⟨mk x auxLemma he |>.trans
        <| congrArg _ S.property,rfl⟩) k rfl
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (μ x hx mul_eq_zero_of_left (Classical.byContradiction ν he hx ⟨mk x Nat.succ.inj
        <| auxLemma he |>.symm.trans R.property,rfl⟩) _) k rfl
  by_cases he : i = j
  rw [ite_eq_left he, Matrix.one_apply]
  rw [ite_eq_left he.symm, Matrix.one_apply] at h
  simpa only [Subtype.val_inj] using h
  rw [ite_eq_right he]; rwa [ite_eq_right <| Ne.symm he] at h

lemma nonempty_Level (h : b ≤ «Q») : Nonempty <| Level «Q» b :=
  by
  apply Fintype.card_pos_iff.mp
  rw [card_level]; exact Nat.choose_pos h

open Real in
/-- Maximizing the tilted log dimension gives both adjacent bounds.
The slope hypothesis rules out either endpoint as the maximizer. -/
lemma exists_level («Q» : ℕ) (hq : OVal «Q») {d c } : |c| < d * log «Q» → E b b + 2 ≤ «Q» ∧
      d * C w log Nat.card G Level «Q» B b 2 w log Nat.card G Level «Q» u b ≤ c ∧
      d * C w log Nat.card G Level «Q» b w log Nat.card G Level «Q» u b ≤ -c := by
  intro h
  obtain ⟨«k», hk, hm⟩ := Finset.exists_max_image F Finset.range u «Q»
    (ν «k» d * log F Q.choose «k» - c * «k») <| by simp
  simp at hk
  have h₂ : «k» ≠ «Q»
  intro ; subst «k»
  have := hm C «Q» 1 <| by rw [Finset.mem_range]; omega
  rw [Nat.choose_symm <| by omega, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_sub <| by omega, Nat.cast_one, log_one] at this
  linarith  [this, abs_lt.mp h |>.1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    apply (abs_lt.mp h).2.not_ge
    simpa  using hm 1 <| by simp [hq] : «k» ≠ 0)
  have «u» := hm B b 2 <| by simp; omega
  have l := hm b <| by simp; omega
  push_cast at «u» l
  simp only [Nat.card_eq_fintype_card, card_level]
  exact ⟨b, by omega, by linarith  , by linarith  ⟩
