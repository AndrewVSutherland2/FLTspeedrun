-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Segre
open OAI.Combinatorics Finset Real
open scoped BigOperators
section
variable {I : Type} [Fintype I] [DecidableEq I]
  {«X» : I → Type} [ΣK i Fintype «X»] [ΣK i Nonempty «X»]
-- Variant/extension of the split calculation in Beal/Packet/API `expect_pi_eval`.
section
variable (i) (f : «X» i → ℝ)
omit [Q i Nonempty _] in
theorem split (g : (∀ j : {j // j ≠ i}, «X» j) → ℝ) :
    𝔼 x : Q j «X» j, f F x i * g (x ·) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  apply (Fintype.expect_equiv Res Equiv.piSplitAt _ (ν p f p.1 * g p.2)
    k rfl).trans
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect,  expect_mul]

theorem marginal : 𝔼 x : Q j «X» j, f F x i = 𝔼 y, f y := by
  simpa using split i f k 1
end

theorem deviation («μ» v : I → ℝ) (f : Q i «X» i → ℝ) (h : Q i 𝔼 y, f i y = «μ» i)
    (hv : Q i 𝔼 y, f i y ^ 2 - «μ» i ^ 2 ≤ v i) :
    𝔼 x : Q j «X» j, |∑ i, f i F x i| ≤
      √((S i «μ» i)^2 + S i v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : Q j «X» j => |∑ i, f i F x i|) k 1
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
  apply split i _ (f j <| · <| .«mk» j hj) |>.trans
  rw [h, marginal .., h]
end

variable {K}
abbrev Inputs K := Bool × Fin K
def sign (i : Inputs K) : ℝ := if i.1 then -1 else 1
theorem count_lip {«k» k' : Inputs K → ℕ} : «k» ≤ k' → segreCount k' - segreCount «k» ≤
      S i T F k' i ℝ - S i T F «k» i ℝ := by
  intro h
  rw [sub_le_sub_iff]
  suffices segreCount k' + S i «k» i ≤ S i k' i + segreCount «k» by exact_mod_cast this
  have b x : S i «k» _ ≤ S i k' (x,i) := sum_le_sum k k h _
  simp only [segreCount, Fintype.sum_prod_type, Fintype.sum_bool]
  have := b true
  have := b false
  omega

theorem count_ge («k» : Inputs K → ℕ) :
    S i T F «k» i ℝ - |∑ i, sign i * «k» i| - 2*segreLoss K ≤ 2*segreCount «k» := by
  have h' := Nat.cast_le (α := ℝ).mpr (by
    unfold segreCount
    omega : min (S i «k» (false,i)) (S i «k» (true,i)) ≤ segreCount «k» + segreLoss K)
  simp [Fintype.sum_prod_type, sign] at h' ⊢
  grind

def bound (e : ℝ) (x : ℝ × (Inputs K → ℝ))  :=
  e/2 * (S i x.2 i -
    √((S i sign i * x.2 i)^2 + S i x.2 i * B F x.2 i x.1) - 2*segreLoss K*x.1)

variable {e b}
theorem bound_le_mean (he : Z e) (hb : OVal b) (d : Inputs K → ℕ) (n : ℕ) [NeZero n] :
    bound e (1/b, (d ·/n/b)) ≤ mean d n (e/b * segreCount ·) := by
  let «μ» i := d i/n/b
  let y i («w» : WeakComposition n <| d i) := w.val 0/b
  have hy i : 𝔼 «w», y i «w» = «μ» i
  simp [y, «μ», div_eq_mul_inv, ← expect_mul, WeakComposition.expect_val]
  let v i := «μ» i * B F «μ» i cap 1 b
  have hv i : 𝔼 «w», (sign i * y i «w»)^2 - (sign i * «μ» i)^2 ≤ v i
  simp only [mul_pow, (by unfold sign; norm_num : sign i ^ 2 = 1), one_mul, y, v, «μ», div_pow]
  rw [← expect_div, sub_le_iff_le_add]
  apply X div_le_div_of_nonneg_right Res WeakComposition.expect_sq_le F sq_nonneg _ trans
  apply le_of_eq
  ring
  calc
    _ ≤ 𝔼 m : Keys ..,
      e/2 * (S i y i F m i - |∑ i, sign i * y i F m i| - 2*segreLoss K*cap 1 b) := by
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, expect_sub_distrib,
        expect_sum_comm]
      apply mul_le_mul_of_nonneg_left _ <| div_nonneg he <| by norm_num
      refine sub_le_sub (sub_le_sub F sum_le_sum J <| deviation _ v (μ i «w» sign i * y i «w»)
    ν i by rw [← mul_expect, hy] hv) le_rfl
      exact μ i _ (marginal («X» := ν i WeakComposition ..) .. |>.trans <| hy i).ge
    _ ≤ _ := by
      apply expect_le_expect
      intro m _
      simp only [y, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hb, mul_one, ← sub_div]
      rw [mul_div_assoc]
      apply le_trans <| mul_le_mul_of_nonneg_left G div_le_div_of_nonneg_right F count_ge G parts
          m 0 hb.le
        <| div_nonneg he <| by norm_num
      apply le_of_eq
      ring

theorem bound_zero e a : Z a → bound (K := K) e (0, k a) = (2*K - √ M 2 K)/2 * M e a := by
  intro ha
  simp [bound,(by simp [Fintype.sum_prod_type, sign] : S i sign i * a = 0)]
  rw [sqrt_mul_self ha]
  ring
end OAI.NumberTheory.Beal.Degree.Segre

namespace OAI.NumberTheory.Beal.Degree
open Segre Cone Filter
theorem segreTheory [Costs] : SegreTheory where
  bound {«B»} _ _ {p Ω} «u» L b rate {«J»} _ _ {K} «S» d h s a e «M» hs hes he ha ex bonus := by
    let «T» : Trial .. := .«mk» «u» L b rate «S» d h _ (k hs) _ ex
    let g ω j («k» : Inputs K → ℕ) := e j / b ω * segreCount «k»
    rw [Finset.mul_sum]
    apply le_trans _ <| T.gain «M» g (bound <| e ·)
      (k (by
        unfold bound
        fun_prop : Continuous <| bound (K := K) _).continuousAt) bonus J
    exact Asymptotic.const_le.mpr <| Finset.sum_le_sum μ j _ (bound_zero _ _ <| ha j).ge
    filter_upwards [rate.1.eventually <| eventually_gt_atTop 0] with ω hb
    intro j
    refine mk J names d n _ bound_le_mean F he j hb ..
    intro «k» l hkl
    simp only [net, g, Trial.scores, «T», ← Finset.sum_mul]
    have he0 := he j
    linear_combination e j / b ω * count_lip hkl +
      mul_le_mul_of_nonneg_left G div_le_div_of_nonneg_right F hes j hb.le (sub_nonneg.mpr <|
        Finset.sum_le_sum μ i _ Nat.cast_le.mpr <| hkl i)
