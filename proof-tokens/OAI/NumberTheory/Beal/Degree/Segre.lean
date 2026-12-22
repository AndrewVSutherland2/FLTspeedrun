-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Segre
open OAI.Combinatorics
open Finset Real
open scoped BigOperators
section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
-- Variant/extension of the split calculation in Beal/Packet/API `expect_pi_eval`.
omit [∀ i, Nonempty _] in
theorem split i (f : X i → ℝ) (g : (∀ j : {j // j ≠ i}, X j) → ℝ) :
    𝔼 x : ∀ j, X j, f (x i) * g (fun j => x j) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  apply (Fintype.expect_equiv (Equiv.piSplitAt ..) _ (fun p => f p.1 * g p.2)
    fun _ => rfl).trans
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect,  expect_mul]

theorem marginal i (f : X i → ℝ) : 𝔼 x : ∀ j, X j, f (x i) = 𝔼 y, f y := by
  simpa using split i f fun _ => 1

theorem deviation (μ v : I → ℝ) (f : ∀ i, X i → ℝ) (h : ∀ i, 𝔼 y, f i y = μ i)
    (hv : ∀ i, 𝔼 y, f i y ^ 2 - μ i ^ 2 ≤ v i) :
    𝔼 x : ∀ j, X j, |∑ i, f i (x i)| ≤
      √((∑ i, μ i)^2 + ∑ i, v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : ∀ j, X j => |∑ i, f i (x i)|) fun _ => 1
  simp at cs
  apply cs.trans
  rw [← sub_le_iff_le_add']
  simp only [sq, sum_mul_sum, expect_sum_comm, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem i <| mem_univ i]
  simpa  [sq, ← marginal  i] using hv i
  intro j _ hj
  rw [sub_eq_zero]
  apply (split i _ fun z => f j <| z <| .mk j hj).trans
  rw [h, marginal .., h]
end

variable {K : ℕ}
abbrev Inputs K := Bool × Fin K
def sign (i : Inputs K) : ℝ := if i.1 then -1 else 1
theorem count_lip {k k' : Inputs K → ℕ} (h : k ≤ k') :
    segreCount k' - segreCount k ≤
      ∑ i, (k' i : ℝ) - ∑ i, (k i : ℝ) := by
  rw [sub_le_sub_iff]
  suffices segreCount k' + ∑ i, k i ≤ ∑ i, k' i + segreCount k by exact_mod_cast this
  have b x : ∑ i, k _ ≤ ∑ i, k' (x,i) := sum_le_sum fun _ _ => h _
  simp only [segreCount, Fintype.sum_prod_type, Fintype.sum_bool]
  have := b true
  have := b false
  omega

theorem count_ge (k : Inputs K → ℕ) :
    ∑ i, (k i:ℝ) - |∑ i, sign i * k i| - 2*segreLoss K ≤ 2*segreCount k := by
  have h' := Nat.cast_le (α := ℝ).mpr (by
    unfold segreCount
    omega : min (∑ i, k (false,i)) (∑ i, k (true,i)) ≤ segreCount k + segreLoss K)
  simp [Fintype.sum_prod_type, sign] at h' ⊢
  grind

def bound (e : ℝ) (x : ℝ × (Inputs K → ℝ))  :=
  e/2 * (∑ i, x.2 i -
    √((∑ i, sign i * x.2 i)^2 + ∑ i, x.2 i * (x.2 i + x.1)) - 2*segreLoss K*x.1)

theorem continuous_bound K e : Continuous <| bound (K := K) e := by
  unfold bound
  fun_prop

variable {e b : ℝ}
theorem bound_le_mean (he : 0 ≤ e) (hb : 0 < b) (d : Inputs K → ℕ) (n : ℕ) [NeZero n] :
    bound e (1/b, fun i => d i/n/b) ≤ mean d n fun k => e/b * segreCount k := by
  let μ i := d i/n/b
  let y i (w : WeakComposition n <| d i) := w.val 0/b
  have hy i : 𝔼 w, y i w = μ i
  simp [y, μ, div_eq_mul_inv, ← expect_mul, WeakComposition.expect_val]
  let v i := μ i * (μ i + 1/b)
  have hv i : 𝔼 w, (sign i * y i w)^2 - (sign i * μ i)^2 ≤ v i
  simp only [mul_pow, (by unfold sign; norm_num : sign i ^ 2 = 1), one_mul, y, v, μ, div_pow]
  rw [← expect_div, sub_le_iff_le_add]
  apply (div_le_div_of_nonneg_right (WeakComposition.expect_sq_le ..)
    <| sq_nonneg _).trans
  apply le_of_eq
  ring
  calc
    _ ≤ 𝔼 m : Keys ..,
      e/2 * (∑ i, y i (m i) - |∑ i, sign i * y i (m i)| - 2*segreLoss K*(1/b)) := by
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, expect_sub_distrib,
        expect_sum_comm]
      apply mul_le_mul_of_nonneg_left _ <| div_nonneg he <| by norm_num
      refine sub_le_sub (sub_le_sub (sum_le_sum ?_) <| deviation _ v (fun i w => sign i * y i w)
    fun i => by rw [← mul_expect, hy] hv) le_rfl
      exact fun i _ => ((marginal (X := fun i => WeakComposition ..) ..).trans <| hy i).ge
    _ ≤ _ := by
      apply expect_le_expect
      intro m _
      simp only [y, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hb, mul_one, ← sub_div]
      rw [mul_div_assoc]
      apply le_trans <| mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (count_ge <| parts m
        0) hb.le)
        <| div_nonneg he <| by norm_num
      apply le_of_eq
      ring

theorem bound_zero e a (ha : 0 ≤ a) :
    bound (K := K) e (0, fun _ => a) = (2*K - √(2*K))/2 * (e*a) := by
  simp [bound,(by simp [Fintype.sum_prod_type, sign] : ∑ i , sign i * a = 0)]
  rw [sqrt_mul_self ha]
  ring
end OAI.NumberTheory.Beal.Degree.Segre

namespace OAI.NumberTheory.Beal.Degree
open Segre Cone Filter
theorem segreTheory [Costs] : SegreTheory where
  bound {B} _ _ {p} {Ω} u L b rate {J} _ _ {K} S d h s a e M hs hes he ha ex bonus := by
    let T : Trial .. := .mk u L b rate S d h _ (fun _ => hs) _ ex
    let g ω j (k : Inputs K → ℕ) := e j / b ω * segreCount k
    rw [Finset.mul_sum]
    apply le_trans _ <| T.gain M g (fun j => bound <| e j)
      (fun _ => (continuous_bound ..).continuousAt) bonus ?_
    exact Asymptotic.const_le.mpr <| Finset.sum_le_sum fun j _ => (bound_zero _ _ <| ha j).ge
    filter_upwards [rate.1.eventually <| eventually_gt_atTop 0] with ω hb
    intro j
    refine ⟨?_,fun d n _ => bound_le_mean (he j) hb ..⟩
    intro k l hkl
    simp only [net, g, Trial.scores, T, ← Finset.sum_mul]
    have he0 := he j
    linear_combination e j / b ω * count_lip hkl +
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hes j) hb.le) (sub_nonneg.mpr <|
        Finset.sum_le_sum fun i _ => Nat.cast_le.mpr <| hkl i)
end OAI.NumberTheory.Beal.Degree
