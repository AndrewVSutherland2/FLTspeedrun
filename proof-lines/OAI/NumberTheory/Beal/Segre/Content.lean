module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Segre.Twin
public import Mathlib.Algebra.Ring.Subring.Defs
namespace OAI.NumberTheory.Beal.Segre
open Finset
variable {R : Type*} [CommRing R] {n : ℕ}
/-- A fixed loss suffices for the limiting Segre bound. Pick a multiplicity
`t` absent from the two lists and take the first exponent above `t` in each.
Every other term of the same convolution coefficient then increases some
exponent below `t`, so its total exponential weight is smaller. -/
public theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ} (hd : d ≤ min (∑ i, k (false,i)) (∑ i, k (true,i)) - n*(2*n)) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  induction d generalizing k with
  | zero => simpa using D.prod_mem fun i (_ : i ∈ univ) => D.pow_mem (hx i) (k i)
  | succ d ih =>
  let w (z : ℕ) := 3^(2*n+1-z)
  let pen (u : Bool × Fin n → ℕ) := ∑ b, ∑ i, w (u (b,i))
  induction k using (measure pen).wf.induction with
  | h k rec =>
  obtain ⟨t, ht, gap⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image k) < #(range (2*n+1)) from card_image_le.trans_lt (by simp))
  simp only [mem_range, mem_image, mem_univ, true_and, not_exists] at ht gap
  have large (b : Bool) : (univ.filter fun i : Fin n => t < k (b,i)).Nonempty := by
    simp only [Finset.Nonempty,mem_filter,mem_univ,true_and]
    by_contra! h
    have hle : (∑ i, k (b,i)) ≤ n*(2*n) := by
      simpa using sum_le_sum (s := univ) fun i _ => (h i).trans (Nat.lt_succ_iff.mp ht)
    cases b <;> omega
  choose a ha hmin using fun b => exists_min_image _ id (large b)
  simp only [mem_filter, mem_univ, true_and, id_eq] at ha hmin
  let u (p : Bool × Fin n) := k p - if p.2 = a p.1 then 1 else 0
  let bump (c : Bool → Fin n) (p : Bool × Fin n) := u p + if p.2 = c p.1 then 1 else 0
  have hk : bump a = k := by ext ⟨b,i⟩; grind
  have total c b : ∑ i, bump c (b,i) = (∑ i, u (b,i))+1 := by simp [bump, sum_add_distrib]
  rw [← hk, total, total] at hd
  have hbase := ih u (by omega)
  -- Adding one copy drops the weight by L. The two selected drops
  -- together are smaller than the drop from any earlier index.
  let L p := w (u p) - w (u p + 1)
  have drop c : pen (bump c) + ∑ b, L (b,c b) = pen u := by
    rw [show (∑ b, L (b,c b)) = ∑ b, ∑ i, if i = c b then L (b,i) else 0 by simp]
    simp only [pen, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
    by_cases h : i = c b
    · rw [show bump c (b,i) = u (b,i) + 1 by simp [bump,h], ite_eq_left h]
      exact Nat.add_sub_of_le (show w (u (b,i)+1) ≤ w (u (b,i)) from
        Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show bump c (b,i) = u (b,i) by simp [bump,h], ite_eq_right h, add_zero]
  have big b : L (b,a b) < w t := by
    have high : t ≤ u (b,a b) := by grind
    refine lt_of_lt_of_le (b := w (u (b,a b)))
      (Nat.sub_lt (by unfold w; positivity) (by unfold w; positivity)) ?_
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small b i (hi : i < a b) : 2*w t ≤ L (b,i) := by
    have low : u (b,i) < t := by
      grind
    have le : w t ≤ w (u (b,i)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold L
    unfold w at le ⊢
    rw [show 2*n+1-u (b,i) = 2*n+1-(u (b,i)+1)+1 by omega, pow_succ]
    omega
  -- Subtract the desired monomial from the paid convolution coefficient.
  let s := (a false : ℕ) + (a true : ℕ)
  let z := r^d * ∏ i, (x i)^u i
  have prod (c : Bool → Fin n) : z * (r * (x (false,c false) * x (true,c true))) =
      r^(d+1) * ∏ i, (x i)^bump c i := by
    simp only [bump, pow_add, prod_mul_distrib]
    simp [Fintype.prod_prod_type, apply_ite, z]
    ring
  have hmul : z * (r * coeff x s) ∈ D := D.mul_mem hbase (hc ⟨s, by unfold s; omega⟩)
  suffices z * (r * coeff x s) - r^(d+1) * ∏ i, (x i)^k i ∈ D by
    simpa using D.sub_mem hmul this
  rw [← hk, ← prod]
  generalize htarg : z * (r * (x (false,a false) * x (true,a true))) = y
  rw [show y = ∑ i, ∑ j, if i = a false ∧ j = a true then y else 0 by
    simp [ite_and]]
  simp only [coeff, mul_sum, ← sum_sub_distrib, mul_ite, mul_zero]
  refine D.sum_mem fun i _ => D.sum_mem fun j _ => ?_
  by_cases hij : i = a false ∧ j = a true
  · obtain ⟨rfl,rfl⟩ := hij
    simp [s, htarg, D.zero_mem]
  rw [ite_eq_right hij, sub_zero]
  split_ifs with hsum
  · let c (b : Bool) := cond b j i
    change z * (r * (x (false,c false) * x (true,c true))) ∈ D
    rw [prod]
    refine rec (bump c) (show pen (bump c) < pen k from ?_) (by rwa [total,total])
    have dc := drop c
    have da := drop a
    simp [show c false = i from rfl, show c true = j from rfl] at dc da
    have := add_lt_add (big true) (big false)
    rw [← hk]
    have := small false i
    have := small true j
    omega
  · exact D.zero_mem
end OAI.NumberTheory.Beal.Segre
