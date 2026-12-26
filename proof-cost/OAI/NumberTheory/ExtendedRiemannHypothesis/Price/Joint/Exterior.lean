module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exterior powers

Restrict the fermion identity to the subspace of a prescribed degree.
Each creation raises the degree by one. Thus only one level can occur
in the middle of either matrix product.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset

abbrev Level (Q b : ℕ) := {S : FockState Q // S.val.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  let e : Level Q b ≃ ↥((range Q).powersetCard b) :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ (range Q).powerset) (·.card = b)).trans
      (Equiv.subtypeEquivRight fun x => by simp)
  rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_range]

variable (K : Type*) [CommRing K] {Q b : ℕ}

def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => creation K i U.val S.val

def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => annihilation K j R.val S.val

private lemma degree {i : Fin Q} {x y : FockState Q} (h : creation K i x y ≠ 0) :
    x.val.card = y.val.card + 1 := by
  rw [creation_apply] at h
  split at h <;> try contradiction
  rename_i hi
  split at h <;> try contradiction
  subst y
  exact (card_erase_add_one hi).symm

theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  have h := congrArg (fun M : Matrix (FockState Q) (FockState Q) K => M R.val S.val)
    (annihilation_mul_creation K j i)
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h ⊢
  refine Eq.trans (b := ∑ z, annihilation K j R.val z * creation K i z S.val +
      ∑ z, creation K i R.val z * annihilation K j z S.val) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun x hx => mul_eq_zero_of_right _ (Classical.byContradiction fun he =>
        hx ⟨⟨x, (degree K he).trans (congrArg (· + 1) S.property)⟩,rfl⟩)) (fun _ => rfl)
  · exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun x hx => mul_eq_zero_of_left (Classical.byContradiction fun he =>
        hx ⟨⟨x, Nat.succ.inj ((degree K he).symm.trans R.property)⟩,rfl⟩) _) (fun _ => rfl)
  · by_cases he : i = j
    · rw [ite_eq_left he, Matrix.one_apply]
      rw [ite_eq_left he.symm, Matrix.one_apply] at h
      simpa only [Subtype.val_inj] using h
    · rw [ite_eq_right he]; rw [ite_eq_right (Ne.symm he)] at h; exact h

lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Maximizing the tilted log dimension gives both adjacent bounds.
The slope hypothesis rules out either endpoint as the maximizer. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ} (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  -- At a maximum each change in log dimension is bounded by c times the step.
  have step (m : ℕ) (hmQ : m ≤ Q) :
      d * (log (Q.choose m) - log (Q.choose k)) ≤ c * ((m : ℝ) - k) := by
    rw [mul_sub, mul_sub, sub_le_iff_le_add, sub_add_eq_add_sub, add_comm (c * _),
      ← sub_add_eq_add_sub, ← sub_le_iff_le_add]
    exact hm m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmQ))
  have h₁ : k ≠ 0 := by
    rintro rfl
    exact (abs_lt.mp h).2.not_ge (by simpa using step 1 hq)
  have h₂ : k ≠ Q := by
    intro hQ; subst k
    have hlast := step (Q - 1) (Nat.sub_le ..)
    rw [Nat.choose_symm hq, Nat.choose_one_right, Nat.choose_self, Nat.cast_sub hq,
      Nat.cast_one, log_one, sub_zero, sub_right_comm, sub_self, zero_sub, mul_neg,
      mul_one] at hlast
    exact (neg_lt.mp (abs_lt.mp h).1).not_ge hlast
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have hb : b + 2 ≤ Q := lt_of_le_of_ne (Nat.le_of_lt_succ hk) h₂
  simp only [Nat.card_eq_fintype_card, card_level]
  refine ⟨b, hb, ?_, ?_⟩
  · have := step ((b+1).succ) hb
    rw [Nat.cast_succ, add_sub_cancel_left, mul_one] at this
    exact this
  · have := step b (Nat.le_of_succ_le (Nat.le_of_succ_le hb))
    rw [Nat.cast_succ, ← sub_sub, sub_self, zero_sub, mul_neg, mul_one] at this
    exact this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
