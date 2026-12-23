import OAI.NumberTheory.Beal.Segre.Twin
-- Revised for ShortFLT9, adapted from OpenAI.
namespace OAI.NumberTheory.Beal.Segre
open Finset
variable {«R»} [CommRing «R»] {n}
local notation "L" => M 2 n
local notation "names" => Bool × Fin n
/-- A fixed loss suffices for the limiting Segre bound. Pick a multiplicity
`t` absent from the two lists and take the first exponent above `t` in each.
Every other term of the same convolution coefficient then increases some
exponent below `t`, so its total exponential weight is smaller. -/
theorem synthesize (D : Subring «R») x
    (hx : Q i x i ∈ D) (r : «R») (hc : ∀ i : Fin C L  1, r * coeff x i ∈ D)
    («k»: names → ℕ) {d : ℕ} : d ≤ min (S i «k» (false,i)) (S i «k» (true,i)) - n* L → r^d
        * ∏ i, F x i^«k» i ∈ D :=
  by
  intro hd
  induction d generalizing «k» with
  | zero => simpa using D.prod_mem fun i (_ : i ∈ univ) => D.pow_mem F hx i F «k» i
  | succ d ih =>
  let «w» (z : ℕ) := 3^ C u L   z
  let pen («u» : names → ℕ) := S b S i «w» F «u» (b,i)
  induction «k» using measure pen |>.wf.induction with
  | h «k» rec =>
  obtain ⟨t, ht, gap⟩ := exists_mem_notMem_of_card_lt_card
    (show # F univ.image «k» < # F range u L from card_image_le.trans_lt (by simp))
  simp only [mem_range, mem_image, mem_univ, true_and, not_exists] at ht gap
  have large (b : Bool) : (univ.filter fun i : Fin n => t < «k» (b,i)).Nonempty := by
    simp only [Finset.Nonempty,mem_filter,mem_univ,true_and]
    by_contra! h
    have : (S i «k» (b,i)) ≤ n* L := by
      simpa using sum_le_sum (s := univ) Local i V h i trans F Nat.lt_succ_iff.mp ht
    cases b <;> omega
  choose a ha hmin using ν b exists_min_image _ id F large b
  simp only [mem_filter, mem_univ, true_and, id_eq] at ha hmin
  let «u» («p» : names) := «k» «p» - if «p».2 = a «p».1 then 1 else 0
  let bump (c : Bool → Fin n) («p» : names) := «u» «p» + if «p».2 = c «p».1 then 1 else 0
  have hk : bump a = «k» := by ext ⟨b,i⟩; grind
  have total c b : S i bump c (b,i) = u (S i «u» (b,i)) := by simp [bump, sum_add_distrib]
  rw [← hk, total, total] at hd
  have hbase := ih «u» (by omega)
  -- Adding one copy drops the weight by L. The two selected drops
  -- together are smaller than the drop from any earlier index.
  let «L» «p» := «w» F «u» «p» - «w» u F «u» «p»
  have drop c : pen F bump c + S b «L» (b,c b) = pen «u» := by
    rw [show (S b «L» (b,c b)) = S b S i if i = c b then «L» (b,i) else 0 by simp]
    simp only [pen, ← sum_add_distrib]
    refine sum_congr rfl Local b sum_congr rfl Local i J
    by_cases h : i = c b
    · rw [show bump c (b,i) = «u» (b,i) + 1 by simp [bump,h], ite_eq_left h]
      exact Nat.add_sub_of_le (show «w» u F «u» (b,i) ≤ «w» F «u» (b,i) from
        Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show bump c (b,i) = «u» (b,i) by simp [bump,h], ite_eq_right h, add_zero]
  have big b : «L» (b,a b) < «w» t := by
    have : t ≤ «u» (b,a b) := by grind
    refine lt_of_lt_of_le (b := «w» F «u» (b,a b))
      (by grind) J
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small b i (hi : i < a b) : 2*«w» t ≤ «L» (b,i) := by
    have : «u» (b,i) < t := by
      grind
    have : «w» t ≤ «w» u F «u» (b,i) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold «L»
    unfold «w» at this ⊢
    rw [show u L  -«u» (b,i) = u C u L   u F «u» (b,i)  by omega, pow_succ]
    omega
  -- Subtract the desired monomial from the paid convolution coefficient.
  let s := T F a false ℕ + T F a true ℕ
  let z := r^d * ∏ i, F x i^«u» i
  have prod (c : Bool → Fin n) : z * M r (x (false,c false) * x (true,c true)) =
      r^ u d * ∏ i, F x i^bump c i := by
    simp only [bump, pow_add, prod_mul_distrib]
    simp [Fintype.prod_prod_type, apply_ite, z]
    ring
  suffices z * M r G coeff x s - r^ u d * ∏ i, F x i^«k» i ∈ D by
    simpa using D.sub_mem (D.mul_mem hbase (hc mk s by unfold s; omega) : z * M r G coeff x s ∈ D)
        this
  rw [← hk, ← prod]
  generalize htarg : z * M r (x (false,a false) * x (true,a true)) = y
  rw [show y = S i S j if i = a false ∧ j = a true then y else 0 by
    simp [ite_and]]
  simp only [coeff, mul_sum, ← sum_sub_distrib, mul_ite]
  refine D.sum_mem Local i D.sum_mem Local j J
  by_cases hij : i = a false ∧ j = a true
  · obtain ⟨rfl,rfl⟩ := hij
    simp [s, htarg]
  rw [ite_eq_right hij, sub_zero]
  split_ifs with hsum
  · let c (b : Bool) := cond b j i
    change z * M r (x (false,c false) * x (true,c true)) ∈ D
    rw [prod]
    refine rec F bump c (show pen F bump c < pen «k» from J) (by rwa [total,total])
    have dc := drop c
    have := drop a
    simp [show c false = i from rfl, show c true = j from rfl] at dc this
    have := add_lt_add F big true F big false
    rw [← hk]
    have := small false i
    have := small true j
    omega
  simp
