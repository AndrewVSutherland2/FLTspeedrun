module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Degree.Rear

import OAI.NumberTheory.Beal.Degree.ExposedDeterminant

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Segre

open OAI.Combinatorics

open Finset Real
open scoped BigOperators

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

-- Variant/extension of the split calculation in Beal/Packet/API `expect_pi_eval`.
omit [∀ i, Nonempty (X i)] in
private theorem split (i : I) (f : X i → ℝ) (g : (∀ j : {j // j ≠ i}, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i) * g (fun j => x j)) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i X) _ (fun p => f p.1 * g p.2)
    (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  exact (Fintype.expect_mul_expect f g).symm

private theorem marginal (i : I) (f : X i → ℝ) : (𝔼 x : ∀ j, X j, f (x i)) = 𝔼 y, f y := by
  simpa using split i f (fun _ => 1)

private theorem deviation (μ v : I → ℝ) (f : ∀ i, X i → ℝ) (h : ∀ i, (𝔼 y, f i y) = μ i)
    (hv : ∀ i, (𝔼 y, f i y ^ 2) - μ i ^ 2 ≤ v i) :
    (𝔼 x : ∀ j, X j, |∑ i, f i (x i)|) ≤
      √((∑ i, μ i)^2 + ∑ i, v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : ∀ j, X j => |∑ i, f i (x i)|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at cs
  apply cs.trans
  rw [← sub_le_iff_le_add']
  simp only [sq, sum_mul_sum, expect_sum_comm, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [sq, ← marginal (X := X) i] using hv i
  · intro j _ hj
    let k : {j // j ≠ i} := ⟨j,hj⟩
    rw [sub_eq_zero]
    refine (split i (f i) (fun z => f j (z k))).trans ?_
    rw [h, marginal (X := fun (j : {j // j ≠ i}) => X j) k (f j), h]

end

variable {K : ℕ}

abbrev Inputs (K : ℕ) := Bool × Fin K

def sign (i : Inputs K) : ℝ := if i.1 then -1 else 1

theorem count_lip {k k' : Inputs K → ℕ} (h : k ≤ k') :
    (segreCount k' : ℝ) - segreCount k ≤
      (∑ i, (k' i : ℝ)) - ∑ i, (k i : ℝ) := by
  rw [sub_le_sub_iff]
  suffices segreCount k' + ∑ i, k i ≤ (∑ i, k' i) + segreCount k by exact_mod_cast this
  have b x : ∑ i, k (x,i) ≤ ∑ i, k' (x,i) := sum_le_sum (fun _ _ => h _)
  -- Both bins increase by at most the total increment. The same is
  -- true of their minimum, even after deducting the fixed loss.
  have distribute {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') (c : ℕ) :
      min x' y' - c + (y + x) ≤ y' + x' + (min x y - c) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [add_add_add_comm y v x u, add_comm _ (y + x), add_assoc (y + x),
      Nat.add_le_add_iff_left, Nat.sub_le_iff_le_add, add_assoc (v + u)]
    refine le_trans ?_ (Nat.add_le_add_left (Nat.sub_le_iff_le_add.mp le_rfl) _)
    rw [← min_add_add_left]
    exact min_le_min (by rw [add_comm x]; exact Nat.add_le_add_right (Nat.le_add_left ..) _)
      (by rw [add_comm y]; exact Nat.add_le_add_right (Nat.le_add_right ..) _)
  simp only [segreCount, Fintype.sum_prod_type, Fintype.sum_bool]
  exact distribute (b false) (b true) _

theorem count_ge (k : Inputs K → ℕ) :
    (∑ i, (k i:ℝ)) - |∑ i, sign i * k i| - 2*segreLoss K ≤ 2*(segreCount k : ℝ) := by
  have h : min (∑ i, k (false,i)) (∑ i, k (true,i)) ≤ segreCount k + segreLoss K := by
    exact Nat.sub_le_iff_le_add.mp le_rfl
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_min, Nat.cast_sum, Nat.cast_add] at h'
  rw [sub_le_iff_le_add, ← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' zero_le_two)
  -- Total mass minus the imbalance is twice the smaller bin.
  have balance (x y : ℝ) : y + x - |-y + x| = 2 * min x y := by
    rw [neg_add_eq_sub, ← max_sub_min_eq_abs y x, ← max_add_min y x, min_comm, two_mul,
      add_comm _ (min x y), add_sub_assoc, sub_sub_cancel]
  simpa [Fintype.sum_prod_type, sign] using
    (balance (∑ i, (k (false,i):ℝ)) (∑ i, (k (true,i):ℝ))).le

def bound (e : ℝ) (x : ℝ × (Inputs K → ℝ)) : ℝ :=
  e/2 * ((∑ i, x.2 i) -
    √((∑ i, sign i * x.2 i)^2 + ∑ i, x.2 i * (x.2 i + x.1)) - 2*segreLoss K*x.1)

theorem continuous_bound (K : ℕ) (e : ℝ) : Continuous (bound (K := K) e) := by
  unfold bound
  fun_prop

variable {e b : ℝ}

theorem bound_le_mean (he : 0 ≤ e) (hb : 0 < b) (d : Inputs K → ℕ) (n : ℕ) [NeZero n] :
    bound e (1/b, fun i => (d i:ℝ)/n/b) ≤ mean d n (fun k => e/b * segreCount k) := by
  let μ i := (d i:ℝ)/n/b
  let y i (w : WeakComposition n (d i)) := (w.val 0:ℝ)/b
  have hy i : (𝔼 w, y i w) = μ i := by
    simp [y, μ, div_eq_mul_inv, ← expect_mul, WeakComposition.expect_val]
  let v i := μ i * (μ i + 1/b)
  have hv i : (𝔼 w, (sign i * y i w)^2) - (sign i * μ i)^2 ≤ v i := by
    have sq : sign i ^ 2 = 1 := by unfold sign; split <;> norm_num
    simp only [mul_pow, sq, one_mul, y, v, μ, div_pow]
    rw [← expect_div, sub_le_iff_le_add]
    apply (div_le_div_of_nonneg_right (WeakComposition.expect_sq_le (d i) (0 : Fin n))
      (sq_nonneg _)).trans
    rw [← add_div, div_mul_div_comm, mul_add, mul_one, ← pow_two, ← pow_two b,
      ← div_pow, ← add_div, two_mul, add_comm (_ ^ 2) (_ / _), add_assoc]
  have dev := deviation (fun i => sign i * μ i) v (fun i w => sign i * y i w)
    (fun i => by rw [← mul_expect, hy]) hv
  calc
    _ ≤ 𝔼 m : Keys n d,
      e/2 * ((∑ i, y i (m i)) - |∑ i, sign i * y i (m i)| - 2*segreLoss K*(1/b)) := by
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, expect_sub_distrib,
        expect_sum_comm]
      unfold bound
      apply mul_le_mul_of_nonneg_left _ (div_nonneg he (by norm_num))
      refine sub_le_sub (sub_le_sub (sum_le_sum ?_) dev) le_rfl
      exact fun i _ => ((marginal (X := fun i => WeakComposition n (d i)) i (y i)).trans (hy i)).ge
    _ ≤ _ := by
      refine expect_le_expect (fun m _ => ?_)
      let k := parts m 0
      simp only [y, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hb, mul_one, ← sub_div]
      rw [mul_div_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (count_ge k) hb.le)
        (div_nonneg he (by norm_num)))
      exact le_of_eq (by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, div_mul_eq_mul_div])

theorem bound_zero (e a : ℝ) (ha : 0 ≤ a) :
    bound (K := K) e (0, fun _ => a) = (2*(K:ℝ) - √(2*(K:ℝ)))/2 * (e*a) := by
  have h : ∑ i : Inputs K, sign i * a = 0 := by simp [Fintype.sum_prod_type, sign]
  simp [bound,h]
  rw [sqrt_mul_self ha, ← sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_left_comm]

end OAI.NumberTheory.Beal.Degree.Segre

namespace OAI.NumberTheory.Beal.Degree

open Segre Cone Filter

theorem segreTheory [Costs] : SegreTheory where
  bound {B} _ _ {p} {Ω} u L b rate {J} _ _ {K} S d h s a e M hs hes he ha ex bonus := by
    let T : Trial B p Ω (Inputs K) J := ⟨u,L,b,rate,S,d,h,fun _ => s,fun _ => hs,fun _ => a,ex⟩
    let g (ω : Ω) (j : J) (k : Inputs K → ℕ) := e j / b ω * segreCount k
    rw [Finset.mul_sum]
    refine le_trans ?_ (T.gain M g (fun j => bound (e j))
      (fun _ => (continuous_bound ..).continuousAt) bonus ?_)
    · exact Asymptotic.const_le.mpr (Finset.sum_le_sum (fun j _ => (bound_zero _ _ (ha j)).ge))
    filter_upwards [rate.1.eventually (eventually_gt_atTop 0)] with ω hb
    intro j
    refine ⟨?_,fun d n _ => bound_le_mean (he j) hb d n⟩
    intro k l hkl
    simp only [net, g, Trial.scores, T, ← Finset.sum_mul]
    have hsum : 0 ≤ (∑ i, (l i:ℝ)) - ∑ i, (k i:ℝ) :=
      sub_nonneg.mpr (Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (hkl i)))
    -- The extra penalty is bounded by the extra weight at the common rate.
    rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, ← mul_sub, ← sub_mul,
      mul_comm _ (s j / b ω)]
    exact (mul_le_mul_of_nonneg_left (count_lip hkl) (div_nonneg (he j) hb.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hes j) hb.le) hsum)

end OAI.NumberTheory.Beal.Degree
