module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Segre.Twin
public import Mathlib.Algebra.Ring.Subring.Defs

namespace OAI.NumberTheory.Beal.Segre

open Finset
variable {R : Type*} [CommRing R] {n : ℕ}

private def bump (u : Fin n → ℕ) (a : Fin n) (i : Fin n) := u i + if i = a then 1 else 0

private lemma total (u : Fin n → ℕ) (a : Fin n) :
    ∑ i, bump u a i = (∑ i, u i) + 1 := by simp [bump, sum_add_distrib]

private lemma peel {u : Fin n → ℕ} (hu : 0 < ∑ i, u i) :
    ∃ v a, bump v a = u := by
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
  refine ⟨fun i => u i - if i = a then 1 else 0, a, funext fun i => ?_⟩
  by_cases e : i = a
  · subst i
    simpa [bump] using Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)
  · simp [bump, e]

/-- Monomial form of Dedekind–Mertens, following Coquand's direct proof.
See https://www.cse.chalmers.se/~coquand/mertens.pdf.
Set aside one left factor and induct on the number of right coefficients.
For the last coefficient, the remaining terms have a larger left index. -/
private theorem mertens (m : ℕ) (P : (Fin n → ℕ) → Fin n → Prop)
    (step : ∀ u a b, (∀ i j : Fin n, i.val + j.val = a.val + b.val →
      i ≠ a → P (bump u i) j) → P (bump u a) b)
    (high : ∀ u j, m ≤ j.val → m ≤ ∑ i, u i → P u j)
    (k : Fin n → ℕ) (hk : m ≤ ∑ i, k i) (b : Fin n) : P k b := by
  induction m generalizing P k b with
  | zero => exact high k b (Nat.zero_le _) hk
  | succ m ih =>
    obtain ⟨u, a, rfl⟩ := peel (Nat.zero_lt_of_lt hk)
    rw [total, Nat.succ_le_succ_iff] at hk
    induction a using (wellFounded_gt (α := Fin n)).induction generalizing u b with
    | h a larger =>
      refine ih (fun v j => P (bump v a) j) ?_ ?_ u hk b
      · intro v c j h
        have swap i : bump (bump v i) a = bump (bump v a) i :=
          funext fun _ => Nat.add_right_comm ..
        simp only [swap] at h ⊢
        exact step _ _ _ h
      intro v j hj hv
      apply step
      intro i l eq ne
      rcases lt_or_gt_of_ne ne with hi | hi
      · have jl : j.val < l.val := by
          by_contra! le
          exact (Nat.add_lt_add_of_lt_of_le hi le).ne eq
        exact high _ _ (hj.trans_lt jl) (by rwa [total, Nat.succ_le_succ_iff])
      · exact larger i hi l v hv

private lemma bumped (x : Fin n → R) (u : Fin n → ℕ) (a : Fin n) :
    ∏ i, (x i)^bump u a i = (∏ i, (x i)^u i) * x a := by
  simp only [bump, pow_add, prod_mul_distrib]
  simp [apply_ite]

private theorem discount (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (f g : Fin n → ℕ) {d : ℕ} (hf : d ≤ (∑ i, f i) - (n-1)) (hg : d ≤ ∑ i, g i) :
    r^d * ((∏ i, x (true,i)^g i) * ∏ i, x (false,i)^f i) ∈ D := by
  induction d generalizing f g with
  | zero =>
    rw [pow_zero, one_mul]
    exact D.mul_mem (D.prod_mem fun i _ => D.pow_mem (hx _) _) (D.prod_mem fun i _ =>
      D.pow_mem (hx _) _)
  | succ d ih =>
    obtain ⟨v, b, rfl⟩ := peel (Nat.zero_lt_of_lt hg)
    rw [total, Nat.succ_le_succ_iff] at hg
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.zero_lt_of_lt b.isLt)
    replace hf := (Nat.le_sub_iff_add_le (Nat.le_of_lt
      (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt hf)))).mp hf
    rw [Nat.add_right_comm, Nat.add_assoc, hn] at hf
    have hnle := (Nat.le_add_left n d).trans hf
    revert hf
    refine mertens n (fun u j => d + n ≤ ∑ i, u i →
      r^(d+1) * ((∏ i, x (true,i)^bump v j i) * ∏ i, x (false,i)^u i) ∈ D)
      ?_ (fun _ j hj => (j.isLt.not_ge hj).elim) f hnle b
    intro u a c rest hu
    rw [total] at hu
    have base := ih u v (Nat.le_sub_of_add_le (Nat.le_of_succ_le_succ
      (by rwa [Nat.succ_eq_add_one, Nat.add_assoc, hn]))) hg
    let s := a.val + c.val
    have hs : s < 2*n-1 := by
      apply Nat.lt_sub_of_add_lt
      rw [two_mul, Nat.add_assoc]
      exact Nat.add_lt_add_of_lt_of_le a.isLt c.isLt
    let z := r^d * ((∏ i, x (true,i)^v i) * ∏ i, x (false,i)^u i)
    have prod (i j : Fin n) :
        r^(d+1) * ((∏ l, x (true,l)^bump v j l) * ∏ l, x (false,l)^bump u i l) =
        z * (r * (x (false,i) * x (true,j))) := by
      rw [bumped (fun l => x (true,l)), bumped (fun l => x (false,l)), pow_succ,
        mul_mul_mul_comm (∏ l, x (true,l)^v l), mul_comm (x (true,j)), mul_mul_mul_comm]
    rw [prod]
    have hmul : z * (r * coeff x s) ∈ D := D.mul_mem base (hc ⟨s, hs⟩)
    -- Remove the other rows. In row a the antidiagonal has just one entry.
    rw [coeff, ← add_sum_erase _ _ (mem_univ a), sum_eq_single_of_mem c (mem_univ c),
      ite_eq_left (rfl : a.val + c.val = s), mul_add, mul_add] at hmul
    · apply (D.add_mem_cancel_right ?_).mp hmul
      simp only [mul_sum, mul_ite, mul_zero]
      refine D.sum_mem fun i hi => D.sum_mem fun j _ => ?_
      split_ifs with eq
      · rw [← prod]
        exact rest i j eq (mem_erase.mp hi).1 (by rwa [total])
      · exact D.zero_mem
    · exact fun j _ ne => ite_eq_right fun h => ne (Fin.ext (Nat.add_left_cancel h))

/-- Each convolution coefficient pays for a pair of factors. The loss
is the formal degree of the right polynomial. -/
public theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ} (hd : d ≤ min (∑ i, k (false,i)) (∑ i, k (true,i)) - (n-1)) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  exact discount D x hx r hc (fun i => k (false,i)) (fun i => k (true,i))
    (hd.trans (Nat.sub_le_sub_right (min_le_left ..) _))
    ((hd.trans (Nat.sub_le ..)).trans (min_le_right ..))

end OAI.NumberTheory.Beal.Segre
