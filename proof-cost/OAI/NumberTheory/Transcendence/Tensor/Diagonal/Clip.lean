module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Arithmetic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ) : Prop := ∃ z : ℤ, |x - y - 2*z| ≤ ε

def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

theorem err_nonneg (n : ℕ) : 0 ≤ err n := by unfold err; positivity

theorem err_anti : Antitone err :=
  fun _ _ h => inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem two_pow_mul_err_add (m n : ℕ) : 2^m * err (m + n) = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · rfl
  · exact pow_ne_zero _ (by norm_num)

/-- Absorb the cost of up to `c` terms with `c ≤ 2^k`. -/
theorem mul_err_budget {n m k c : ℕ} (hc : c ≤ 2^k) (hcost : k + m ≤ n) : c * err n ≤ err m :=
  (mul_le_mul (by exact_mod_cast hc) (err_anti hcost) (err_nonneg _)
    (pow_nonneg (by norm_num) _)).trans
    (two_pow_mul_err_add k m).le

namespace Near

variable {ε δ x y z : ℝ}

theorem of_abs (h : |x - y| ≤ ε) : Near ε x y := ⟨0, by simpa using h⟩

theorem refl (x : ℝ) : Near 0 x x := of_abs (by simp)

theorem mono (h : Near ε x y) (he : ε ≤ δ) : Near δ x y := ⟨h.choose, h.choose_spec.trans he⟩

theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  -- Add the witnesses for the two even shifts and use the triangle inequality.
  rw [Int.cast_add, mul_add, ← sub_add_sub_cancel x y z, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add ha hb)

theorem trans_budget {m n k : ℕ} (h : Near (err m) x y) (j : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  refine ((h.mono (err_anti hm)).trans (j.mono (err_anti hn))).mono ?_
  simpa [two_mul, Nat.add_comm 1 k] using (two_pow_mul_err_add 1 k).le

variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}


theorem sum (h : ∀ i ∈ s, Near (e i) (f i) (g i)) :
    Near (∑ i ∈ s, e i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose! z hz using h
  refine ⟨∑ i ∈ s, z i, ?_⟩
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hz)

theorem sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hcard : s.card ≤ 2^k) (hcost : k + m ≤ n) : Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hcard hcost)

theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - 2*i| from le_trans (by exact_mod_cast j) hi
  grind

end Near

/-!
## Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Group the expansion by its set of low factors. A deep input
  exponent or many low factors pay for an entire omitted group.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

variable {I : Type} [Fintype I]

open Finset

omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) : ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem err_eq_zpow (n : ℕ) : err n = 2 ^ (-(n : ℤ)) := by rw [err, zpow_neg, zpow_natCast]

omit [Fintype I] in
theorem abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2^b) {m : ℤ} (hm : b + e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℝ)^e := sum_le_sum h
    _ ≤ 2 ^ ((b:ℤ)+e) := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm

private theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) (hc : a+b ≤ c) : |x*y| ≤ 2 ^ c := by
  rw [abs_mul]
  apply le_trans (mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg (by norm_num) _))
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hc

private theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ 2 ^ a :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

/-- Omit terms by a condition on the set of low factors. -/
private theorem abs_sum_product_tail [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]
    (omitSet : Finset I → Prop) [DecidablePred omitSet] (a fee : ℤ)
    (hlo : ∀ i, |∑ j with low i j, f i j| ≤ 2 ^ (a - fee))
    (hrest : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2 ^ a) (b : ℤ)
    (hcost : ∀ S, omitSet S → Fintype.card I * (a+1) - S.card * fee ≤ b) :
    |∑ j : ∀ i, J i with omitSet {i | low i (j i)}, ∏ i, f i (j i)| ≤ 2 ^ b := by

  let L (j : ∀ i, J i) : Finset I := {i | low i (j i)}
  rw [← sum_fiberwise_of_maps_to (t := univ.filter omitSet) (g := L)
    (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)]
  apply abs_sum_le_two_zpow (e := b - Fintype.card I) (b := Fintype.card I)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    rw [show (univ.filter (fun j => omitSet (L j))).filter (L · = S) =
        univ.filter (L · = S) by ext j; simp; intro h; rwa [h]]
    have expand :
        (∏ i, ∑ j with (low i j ↔ i ∈ S), f i j) =
          ∑ j with L j = S, ∏ i, f i (j i) := by
      simp [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.ext_iff, L]
    have cost : ∑ i, (a - if i ∈ S then fee else 0) ≤ b - Fintype.card I := by
      rw [sum_sub_distrib, ← sum_filter]
      simpa using show (Fintype.card I : ℤ)*a - S.card*fee ≤ b - Fintype.card I by
        have h := hcost S hs
        rw [mul_add, mul_one, add_sub_right_comm] at h
        exact le_sub_iff_add_le.mpr h
    apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) cost)
    rw [← expand, ← prod_two_zpow]
    apply le_trans (map_prod absHom (fun i => ∑ j with (low i j ↔ i ∈ S), f i j) _).le
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    by_cases hi : i ∈ S
    · simpa [hi, absHom] using hlo i
    · simpa [hi, absHom] using hrest i
  · simpa using card_le_card (filter_subset omitSet univ)
  · exact (add_sub_cancel ..).le

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

instance (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Clip.high_bound {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N) (hL : 0 < L) (hw : 0 < w) :
    -2*(L : ℤ)*w*N ≤ d + ∑ i, e i ∧ B * #{i | 2*(B : ℤ)*L*w ≤ e i} ≤ N := by
  let bit := 2*(B : ℤ)*L*w
  have p : 0 ≤ (L : ℤ)*w := by positivity
  have s : ∑ i, (if bit ≤ e i then bit else 0) ≤ ∑ i, (e i + (L : ℤ)*w) := by
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_trans ‹bit ≤ e i› (le_add_of_nonneg_right p)
    · rw [← neg_le_iff_add_nonneg]
      simpa only [neg_mul] using he i
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_right (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc) p
  -- The input and the entire factor list each contribute at worst −LwN.
  have input := h.1
  rw [neg_mul, neg_mul] at input
  have cost := s.trans (add_le_add le_rfl (c.trans_eq (mul_comm ..)))
  constructor
  · have hz : 0 ≤ (#{i | bit ≤ e i} : ℤ)*bit := by unfold bit; positivity
    rw [neg_mul, neg_mul, neg_mul, mul_assoc (2:ℤ), mul_assoc (2:ℤ), two_mul, neg_add]
    exact add_le_add input (neg_le_iff_add_nonneg.mpr (hz.trans cost))
  -- Every high factor costs at least 2BLw, and the total budget is 2LwN.
  have total : (#{i | bit ≤ e i} : ℤ)*bit ≤ 2*((L:ℤ)*w*N) := by
    rw [two_mul]
    refine cost.trans (add_le_add ?_ le_rfl)
    rw [← sub_nonpos, sub_eq_add_neg, add_comm]
    exact (add_le_add input le_rfl).trans h.2.2
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L : ℤ)*w by positivity)
  unfold bit at total
  convert total using 1 <;> simp only [mul_assoc, mul_comm, mul_left_comm]

theorem Near.omit_pos {d : ℤ} (hd : 0 < d) (v : ℤ) : Near 0 (2 ^ d * v) 0 := by
  obtain ⟨n,hn⟩ := Int.eq_succ_of_zero_lt hd
  refine ⟨2 ^ n * v, ?_⟩
  rw [hn, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [sub_zero, mul_comm _ (2:ℝ), mul_assoc, sub_self, abs_zero]

omit [Fintype I] in
theorem Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have zero : (0 : ℝ) = ∑ _i ∈ s, 0 := by simp
  nth_rw 1 [zero]
  refine Near.sum fun i _ => ?_
  split
  · exact Near.refl _
  · exact Near.omit_pos (lt_of_not_ge ‹¬e i ≤ 0›) _


private theorem factor_bounds (B C L w : ℕ) (hB : 0 < B) (hL : 8*B*(C+2) ≤ L) (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2 ^ (C*w)) (hv : ∀ j, |v j| ≤ 2 ^ (C*w)) (hc : Fintype.card I ≤ 2 ^ (C*w))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (((C:ℤ)*w + 1) - 2*B*(C+2)*w) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ ((C:ℤ)*w + 1) := by
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by exact_mod_cast Nat.mul_le_mul_right w hL
  have hB' : (C:ℤ)*w ≤ B*(C+2)*w := by
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    have h₂ : (C:ℤ) ≤ C + 2 := le_add_of_nonneg_right (by decide)
    exact h₂.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB))
  have low :
      |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (-(2*(B:ℤ)*(C+2)*w)) := by

    apply abs_sum_le_two_zpow (e := -(3*(B:ℤ)*(C+2)*w)) (b := C*w)
    · intro j hj
      apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w:ℕ):ℤ))
      · rw [zpow_natCast]
        exact_mod_cast hv j
      · grind
    · exact (card_filter_le ..).trans (by simpa using hc)
    · grind
  constructor
  · apply le_trans low (zpow_le_zpow_right₀ (by norm_num) _)
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*w)] at he
    rw [← sub_eq_of_eq_add' he, zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two]
    rw [← zpow_natCast, Int.natCast_mul] at hx
    exact (abs_sub ..).trans (add_le_add hx (low.trans (zpow_le_zpow_right₀ (by norm_num)
      ((neg_nonpos.mpr (by positivity)).trans (by positivity)))))

/-- Combined numerical clipping lemma. -/
theorem clip_prod [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)] (B C L w N : ℕ) (d : ℤ)
    (e v : (i : I) → J i → ℤ) (x : I → ℝ) (hB : 0 < B) (hw : 0 < w) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0) (hI : Fintype.card I ≤ N) (hJ : ∀ i, Fintype.card (J i) ≤ 2 ^ (C*w))
    (hx : ∀ i, |x i| ≤ 2 ^ (C*w)) (hv : ∀ i j, |v i j| ≤ 2 ^ (C*w))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*w*N))
      (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L w N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  have hI' : (Fintype.card I : ℤ) ≤ N := by exact_mod_cast hI
  let keep (S : Finset I) := -(L:ℤ)*w*N ≤ d ∧ B*S.card ≤ N
  let good (j : ∀ i, J i) := keep {i | 2*e i (j i) ≤ -(L:ℤ)*w}
  have z := Near.omit_pos_sum (univ.filter good)
    (fun j => d + ∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at z
  rw [← add_zero (err _)]
  refine Near.trans ?_ (by simpa only [Clip, good, keep, and_assoc] using z)
  let f (i : I) (j : J i) : ℝ := 2 ^ e i j * (v i j : ℝ)
  have ce (j : ∀ i, J i) :
      2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ) = 2 ^ d * ∏ i, f i (j i) := by
    simp only [f, prod_mul_distrib, prod_two_zpow, Int.cast_prod,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
  apply Near.of_abs
  simp_rw [ce, ← mul_sum, he, Fintype.prod_sum, ← mul_sub]
  rw [← sum_filter_add_sum_filter_not univ good, add_sub_cancel_left, err_eq_zpow]
  apply abs_mul_le_two (abs_two_zpow_le _) _ (le_of_eq (add_sub_cancel ..))
  have factors (i : I) := factor_bounds B C L w hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
  apply abs_sum_product_tail f (fun i j => 2*e i j ≤ -(L:ℤ)*w) (fun S => ¬keep S)
    _ _ (fun i => (factors i).1) (fun i => (factors i).2)
  intro S hS
  have c := mul_le_mul_of_nonneg_right hI' (show 0 ≤ ((C:ℤ)*w+1+1) by positivity)
  -- The total exponent cost plus the required precision fits one budget.
  let budget := 2*((C:ℤ)+2)*w*N
  have charge : (Fintype.card I:ℤ)*(C*(w:ℤ)+1+1) + C*(w:ℤ)*N ≤ budget := by
    refine (add_le_add c le_rfl).trans ?_
    unfold budget
    rw [mul_comm (N:ℤ), ← add_mul, mul_assoc (2:ℤ), two_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
    rw [add_mul]
    omega
  -- Either the low factors or the negative input exponent cover that budget.
  have cover : budget ≤ (S.card:ℤ)*(2*B*(C+2)*w) - d := by
    by_cases deep : -(L:ℤ)*w*N ≤ d
    · have s : (N:ℤ) ≤ B*S.card := by exact_mod_cast (not_le.mp (fun h => hS ⟨deep,h⟩)).le
      have payment := mul_le_mul_of_nonneg_left s (show 0 ≤ 2*((C:ℤ)+2)*w by positivity)
      refine payment.trans ((le_of_eq ?_).trans
        (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hd)))
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · have h₀ : 2 ≤ 8*B := (show 2 ≤ 8 by decide).trans (Nat.le_mul_of_pos_right _ hB)
      have h2 : 2*(C+2) ≤ L := (Nat.mul_le_mul_right _ h₀).trans hL
      have bound : budget ≤ L*(w:ℤ)*N := by
        unfold budget
        exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right w h2)
      rw [neg_mul, neg_mul] at deep
      have fee : 0 ≤ (S.card:ℤ)*(2*B*(C+2)*w) := by positivity
      have hd' := neg_le_neg (le_of_not_ge deep)
      rw [neg_neg] at hd'
      rw [sub_eq_add_neg]
      exact bound.trans (hd'.trans (le_add_of_nonneg_left fee))
  push_cast
  have paid := charge.trans cover
  rw [sub_le_iff_le_add]
  refine (le_sub_iff_add_le.mpr paid).trans_eq ?_
  simp only [sub_eq_add_neg]
  rw [add_comm (_ + -d), add_comm _ (-d), ← add_assoc]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
