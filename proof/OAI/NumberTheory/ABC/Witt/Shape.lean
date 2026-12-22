module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ABC.Witt.Basic
public import OAI.NumberTheory.Beal.Profile.Shape

import Mathlib.RingTheory.WittVector.Identities

@[expose] public noncomputable section

open OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.ABC.Witt.W

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-! ## Truncated operations -/

lemma trunc_surjective (h : m ≤ n) : Function.Surjective (trunc (p := p) (R := R) h) := by
  exact ofFull_surjective.of_comp (g := ofFull)

@[simp] lemma trunc_teich (h : m ≤ n) (x : R) : trunc (p := p) h (teich x) = teich x := rfl

open WittVector in
/-- In a vector of length n+1 only the constant coefficient survives n shifts. -/
private lemma final_shift (x : WittVector p R) :
    ofFull (s := n+1) (verschiebung^[n] x) =
    mk fun j => if j.val = n then x.coeff 0 else 0 := by
  ext j
  rw [slot_ofFull]
  by_cases h : j.val = n
  · simpa [h] using iterate_verschiebung_coeff x n 0
  · simpa [h] using iterate_verschiebung_coeff_eq_zero x (show j.val < n by omega)

open WittVector in
/-- Embedding into the final coordinate of W of length n+1. -/
def final : R →+ W p (n+1) R where
  toFun x := mk fun j => if j.val = n then x else 0
  map_zero' := by ext; simp
  map_add' x y := by
    have h := final_shift (n := n) (teichmuller p x + teichmuller p y)
    rw [iterate_map_add, map_add, final_shift, final_shift, add_coeff_zero,
      teichmuller_coeff_zero, teichmuller_coeff_zero] at h
    exact h.symm

@[simp] lemma slot_final (x : R) (j : Fin (n+1)) :
    (final (p := p) x).slot j = if j.val = n then x else 0 := rfl

@[simp] lemma map_final (f : R →+* T) (x : R) :
    map (p := p) (s := n+1) f (final x) = final (f x) := by
  ext; simp [apply_ite f]

lemma exact_final : Function.Exact final (trunc (p := p) (R := R) (n.le_succ)) := by
  intro x
  constructor
  · intro hx
    refine ⟨x.slot (Fin.last n), ?_⟩
    ext j
    rw [slot_final]; split
    · rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
    · let k : Fin n := ⟨j, by omega⟩
      rw [← show (k.castLE n.le_succ) = j from rfl, ← slot_trunc, hx, slot_zero]
  · rintro ⟨x,rfl⟩
    ext
    rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right (by omega), slot_zero]

private def ghostFun (x : W p (n+1) R) :=
  ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val))

private lemma ghostFun_ofFull (x : WittVector p R) :
    ghostFun (n := n) (ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
@[no_expose] def ghost : W p (n+1) R →+* R :=
  ofDesc ghostFun (WittVector.ghostComponent _) ghostFun_ofFull

lemma ghost_ofFull (x : WittVector p R) :
    ghost (n := n) (ofFull x) = WittVector.ghostComponent n x := ghostFun_ofFull _

private lemma ghost_def' (x : W p (n+1) R) : ghost x = ghostFun x := rfl

lemma ghost_def (x : W p (n+1) R) :
    ghost x = ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val)) := ghost_def' x

@[simp] lemma ghost_teich (x : R) : ghost (n := n) (p := p) (teich x) = x ^ (p ^ n) := by
  change ghost (n := n) (ofFull (WittVector.teichmuller p x)) = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]

lemma ghost_map (f : R →+* T) (x : W p (n+1) R) : ghost (map f x) = f (ghost x) := by
  simp [ghost_def]

lemma ghost_dvd (x : W p (n+1) R) : (p : R) ∣ base x ^ (p ^ n) - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _

instance [Finite R] : Finite (W p n R) := Finite.of_equiv _ slotEquiv.symm

/-! ## Weighted shape -/

variable (p n)

/-- W with the usual positive grading. -/
abbrev shape : Shape where
  X := W p n
  group := by intros; infer_instance
  D := Fin n
  w i := p ^ i.val
  pos i := pow_pos (Fact.out (p := p.Prime)).pos _
  coord := slotEquiv
  map f := (map f).toAddMonoidHom
  scale r := AddMonoidHom.mulLeft (teich r)
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul

abbrev final_op : Shape.Unary (p^n) 1 .id (shape p (n+1)) where
  f := final
  map_f := map_final
  f_scale c x := by
    ext j
    change slot (p := p) (final (c ^ (p^n) * x)) j = slot (p := p) (teich (c ^ 1) * final x) j
    rw [slot_teich_mul, slot_final, slot_final, pow_one]
    split <;> simp_all

lemma reflects_final : (final_op p n).Reflects := by
  exact fun _ => ⟨Fin.last n, ((mul_one _).trans (one_mul _).symm), fun x => ite_eq_left rfl⟩

abbrev ghost_op : Shape.Unary 1 (p^n) (shape p (n+1)) .id where
  f := ghost.toAddMonoidHom
  map_f f x := (ghost_map f x).symm
  f_scale c x := by simp

abbrev mul_op : Shape.Bilin (shape p n) (shape p n) (shape p n) where
  f := AddMonoidHom.mul
  map_f f := map_mul (map f)
  scale_l c := mul_assoc (teich c)
  scale_r c x := mul_left_comm x (teich c)

variable {n}

abbrev trunc_op (h : m ≤ n) : Shape.Unary 1 1 (shape p n) (shape p m) where
  f := (trunc h).toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul (trunc h) (teich (c ^ 1)) x

end OAI.NumberTheory.ABC.Witt.W
