module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

open Finset Filter LaurentPolynomial
open PowerSeries hiding C
open scoped Polynomial PowerSeries

-- Fermion/WickKernel
/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)

theorem forwardKernel_succ_nat (k n : ℕ) : forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]

/-- A mode below the differentiation order has no forward coefficient. -/
private theorem below_order (k : ℕ) {r d : ℕ} (h : r < d) :
    forwardKernel k ((r:ℤ)-d) = 0 := by
  have hz : (r:ℤ)-d < 0 := sub_neg.mpr (Int.ofNat_lt.mpr h)
  cases he : (r:ℤ)-d with
  | negSucc n => rfl
  | ofNat n => exact (hz.not_ge (he.symm ▸ Int.natCast_nonneg n)).elim

/-- The differentiated scalar from contracting a mode `r` of the first
field with the matching mode of the second field. -/
theorem differentiated_kernel (r i j : ℕ) :
    negativeChoose r i * (r.choose j : ℤ) =
      kernelNumerator i j * forwardKernel (i+j+1) ((r : ℤ)-j) := by
  by_cases h : j ≤ r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i+j+t) (k := i+j) (s := i) (Nat.le_add_right ..)
    rw [show i+j+t-i = j+t by rw [add_assoc, Nat.add_sub_cancel_left],
      Nat.add_sub_cancel_left] at hn
    rw [negativeChoose,kernelNumerator,mul_assoc,mul_assoc]
    congr 1
    exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm :
      (j+t+i).choose i * (j+t).choose j = (i+j).choose i * (i+j+t).choose (i+j))
  · have hr := lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt hr, below_order _ hr, mul_zero, Nat.cast_zero, mul_zero]

theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  have h (s : ℤ) : forwardKernel 0 s = if s = 0 then 1 else 0 := by
    cases s <;> simp [forwardKernel, invOneSubPow_zero]
  funext s; simp [reverseKernel, h]

theorem kernel_unit (s : ℤ) : forwardKernel 1 s - reverseKernel 1 s = 1 := by
  have h (t : ℤ) : forwardKernel 1 t = if t < 0 then 0 else 1 := by
    cases t <;> simp [forwardKernel, invOneSubPow]
  rw [reverseKernel, h, h]
  have hneg : -s - (1:ℕ) < 0 ↔ ¬s < 0 := by
    rw [Nat.cast_one, sub_neg, ← zero_add (1 : ℤ), Int.lt_add_one_iff, neg_nonpos, not_lt]
  simp only [hneg, ite_not]
  split <;> simp

-- Fermion/WickApproximation
/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    rw [mul_mul_mul_comm (T _), mul_mul_mul_comm]

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

namespace PoleApprox

theorem constant (rev : Bool) (c : ℤ) : PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]

theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(hN t ht).1, (hN t ht).2, mul_mul_mul_comm]
  rfl

end PoleApprox

/-- Clearing lowers the pole order in either chart. The witness in both cases is
the same product by a polynomial in the chart variable. -/
private theorem PoleApprox.clear {rev : Bool} {a : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (k L : ℕ) (h : PoleApprox rev (k+L) a p) : PoleApprox rev k a (fun N ↦ (1 - T 1)^L * p N) := by
  obtain ⟨P,hP,cp⟩ := h
  refine ⟨fun N ↦ (1 - Polynomial.X)^L * P N, fun N ↦ ?_, fun n ↦ ?_⟩
  · cases rev
    · simp [hP, poleEmbed]
    · have he : (1 - T 1 : LaurentPolynomial ℤ) * (-1 * T (-1)) = 1 - T (-1) := by
        rw [sub_mul, one_mul, mul_left_comm (T 1) (-1), ← T_add]
        simp [sub_eq_add_neg, add_comm]
      have ht : (T (-(L:ℤ)) : LaurentPolynomial ℤ) = T (-1)^L := by rw [T_pow]; simp
      simp only [hP, poleEmbed, ite_true, map_mul, map_pow, map_sub, map_one, map_neg,
        Polynomial.toLaurent_X, invert_T, Nat.cast_add, neg_add, T_add, ht, pow_add,
        ← he, mul_pow]
      grobner
  · filter_upwards [(eventually_all_finset (Finset.antidiagonal n)).mpr
        (fun (t : ℕ × ℕ) _ ↦ cp t.2)] with N hN
    rw [Polynomial.coeff_mul]
    change _ = a * coeff n (invOneSubPow ℤ k).val
    rw [← one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k L,
        PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hN t ht, ← Polynomial.coeff_coe]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      forwardKernel]
    exact mul_left_comm ..

private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  simp_all [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_not_mem_image_support]

theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n =>
      exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [neg_add_rev, ← sub_eq_add_neg, hN, mul_left_comm]

private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  rw [mul_neg_one, neg_mul, mul_mul_mul_comm, hsign, one_mul]

/-- Both orientations of the finite-mode contraction approximate the pole
of order `i+j+1` and numerator `kernelNumerator i j`. -/
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ) :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)) := by

  let d := if rev then i else j
  let u (r : ℕ) := kernelNumerator i j * forwardKernel (i+j+1) ((r:ℤ)-d)
  have hu (r : ℕ) (h : r < d) : u r = 0 := by
    exact (congrArg (_ * ·) (below_order _ h)).trans (mul_zero _)
  refine ⟨fun N ↦ ∑ r ∈ range N, Polynomial.monomial (r-d) (u r), fun N ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    cases rev
    · rw [ite_eq_right Bool.false_ne_true, contractionPolynomial, Fin.sum_univ_eq_sum_range
        (fun r ↦ annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
      simp only [poleEmbed, Bool.false_eq_true, ↓reduceIte, map_sum, Polynomial.toLaurent_C_mul_T]
      refine sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r < d
      · simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt (show r < j from hr)]
      · simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
          ite_true, T_zero, mul_one, Nat.cast_sub (show j ≤ r from le_of_not_gt hr),
            ← mul_assoc, ← map_mul,
          differentiated_kernel, u, d]
    · rw [ite_eq_left rfl, contractionPolynomial, Fin.sum_univ_eq_sum_range
        (fun r ↦ annihilationCoeff (true, j) r * creationCoeff (false, i) r), ← sum_neg_distrib]
      simp only [poleEmbed, ite_true, map_sum, Polynomial.toLaurent_C_mul_T,
        map_mul, invert_C, invert_T, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r < d
      · simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt (show r < i from hr)]
      · simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true,
          ite_false, T_zero, mul_one, Nat.cast_sub (le_of_not_gt hr), Nat.cast_add, Nat.cast_one]
        rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul,
          ← map_neg, differentiated_kernel,
          ← neg_mul, reverse_kernelNumerator, add_comm j i]
        rw [mul_left_comm (T _) (C _) (T _), ← T_add, ← mul_assoc, ← map_mul, mul_assoc]
        simp only [u, d, ite_true]
        congr 2
        grobner
  · filter_upwards [eventually_gt_atTop (d+n)] with N hN
    rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem (d+n) (mem_range.mpr hN)]
    · simp [u]
    · intro r hr hne
      by_cases h : r < d
      · simp [hu r h]
      · have ne : r-d ≠ n := fun he => hne (by
          rw [← he, Nat.add_sub_of_le (le_of_not_gt h)])
        simp [Polynomial.coeff_monomial, ne]

-- Fermion/WickMatchingApprox
/-! # Laurent approximations for individual Wick matchings

Each matched pair contributes a pole of order `i+j+1`, with the same
numerator in both orientations once the reversed contraction acquires
its sign. We count these poles while constructing the approximations.
Unmatched fields retain their positive doubled energy.
-/

/-- Doubled energy of a word of differentiated fields. -/
def wordWeight (l : List FieldLabel) : ℕ := (l.map (fun x ↦ 2 * x.2 + 1)).sum

private theorem wordWeight_erase (r : List FieldLabel) (j : Fin r.length) :
    wordWeight (r.eraseIdx j.val) + (2 * r[j.val].2 + 1) = wordWeight r := by
  rw [add_comm]
  simpa only [wordWeight, List.map_cons, List.sum_cons] using
    ((List.getElem_cons_eraseIdx_perm j.isLt).map (fun x ↦ 2 * x.2 + 1)).sum_eq

namespace Matching

theorem weightPoleApprox (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    ∃ k, 2 * k + wordWeight p.residual = wordWeight l + wordWeight r ∧
      ∀ rev : Bool, PoleApprox rev k (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
        (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
          else contractionPolynomial N x y)) := by
  induction l generalizing r with
  | nil =>
    refine ⟨0, by simp [residual, wordWeight], fun rev => ?_⟩
    simpa [weight] using PoleApprox.constant rev 1
  | cons x l ih =>
    have ht := fun y (hy : y ∈ l) ↦ hl y (List.mem_cons_of_mem _ hy)
    rcases p with p | ⟨j,p⟩
    · obtain ⟨k, hk, h⟩ := ih r p ht hr
      refine ⟨k, ?_, h⟩
      change 2*k + (2*x.2 + 1 + wordWeight p.residual) =
        (2*x.2 + 1 + wordWeight l) + wordWeight r
      rw [add_left_comm, hk, ← add_assoc]
    · obtain ⟨k, hk, h⟩ := ih _ p ht (fun y hy ↦ hr y (List.mem_of_mem_eraseIdx hy))
      refine ⟨x.2 + r[j.val].2 + 1 + k, ?_, fun rev => ?_⟩
      · have h' := wordWeight_erase r j
        -- A matched pair sends exactly the two removed energies to the pole.
        have decomp : 2 * (x.2 + r[j.val].2 + 1) = 2*x.2+1+(2*r[j.val].2+1) := by
          rw [mul_add, mul_add, mul_one, add_add_add_comm (2*x.2) 1]
        change 2 * (x.2 + r[j.val].2 + 1 + k) + wordWeight p.residual =
          (2*x.2 + 1 + wordWeight l) + wordWeight r
        rw [mul_add, decomp, add_assoc, hk, add_add_add_comm, add_comm (2*r[j.val].2+1), h']
      have hpair := poleApprox_contractionPolynomial rev x.2 r[j.val].2
      rw [show (false, x.2) = x by rw [← hl _ List.mem_cons_self],
          show (true, r[j.val].2) = r[j.val] by rw [← hr _ (List.getElem_mem j.isLt)]] at hpair
      have hs := PoleApprox.constant rev (((-1:ℤ)^l.length) * ((-1:ℤ)^j.val))
      simpa only [weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one, mul_assoc]
        using (hs.mul hpair).mul (h rev)

end Matching

/-- Once the cleared difference vanishes coefficientwise, each fixed residual
uses only finitely many of the vanishing coefficients. -/
private theorem residual_zero (f : ℕ → LaurentPolynomial ℤ)
    (h : ∀ s, ∀ᶠ N in atTop, (f N).coeff s = 0) (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N in atTop, (f N * P).coeff s = 0 := by
  filter_upwards [(eventually_all_finset P.coeff.support).mpr
    (fun t _ ↦ h (s + -t))] with N hN
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  exact Finset.sum_eq_zero fun t ht => by simp only [hN t ht, zero_mul]

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r : List FieldLabel} (p : Matching l r)
    {L : ℕ} (hL : 2*L+2 = wordWeight l + wordWeight r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) (α β : State) (s : ℤ) :
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      ((if p.residual.isEmpty then p.weight (fun x y => kernelNumerator x.2 y.2) else 0) *
        (if α = β then 1 else 0)) := by

  dsimp only
  obtain ⟨k, hk, h⟩ := p.weightPoleApprox l r hl hr
  have hf := h false
  have hg := h true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf hg
  by_cases hp : p.residual = []
  · rw [hp, show wordWeight [] = 0 from rfl] at hk
    have hfull : k = 1+L := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [add_zero, ← hL, ← Nat.mul_succ] at hk
      rw [hk, add_comm, Nat.succ_eq_add_one]
    rw [hfull] at hf hg
    filter_upwards [(hf.clear 1 _).coeff s, (hg.clear 1 _).coeff s] with N h₁ h₂
    by_cases h : α = β
    · simp [hp, mixedNormal, h, h₁, h₂, ← mul_sub, kernel_unit]
    · simp [hp, h, mixedNormal]
  · have hpos : 0 < wordWeight p.residual := by
      cases he : p.residual
      · exact (hp he).elim
      · simp [wordWeight]
    have hpartial : k ≤ L := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      rw [Nat.mul_succ, hL, ← hk]
      exact Nat.lt_add_of_pos_right hpos
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hpartial
    simp only [List.isEmpty_iff, hp, ↓reduceIte, zero_mul, hn, add_comm k n, pow_add]
    have hc (t : ℤ) : ∀ᶠ N in atTop, ((1-T 1)^k * (p.weight (contractionPolynomial N) -
        p.weight (fun x y ↦ -contractionPolynomial N y x))).coeff t = 0 := by
      filter_upwards [((PoleApprox.clear 0 k (by rw [Nat.zero_add]; exact hf))).coeff t,
        ((PoleApprox.clear 0 k (by rw [Nat.zero_add]; exact hg))).coeff t] with N h₁ h₂
      simp only [mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h₁, h₂, ite_true,
        Bool.false_eq_true, ite_false, kernel_zero_equal, sub_self]
    filter_upwards [residual_zero _ hc ((1-T 1)^n * mixedNormal p.residual α β) s] with N hN
    rw [← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub, ← hN]
    -- The remaining factors multiply the cleared difference in either order.
    rw [← mul_sub, ← sub_mul, mul_mul_mul_comm _ _ ((1 - T 1) ^ n), mul_comm ((1 - T 1) ^ k)]

-- Fermion/WickMultiplier
/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by

  rw [sub_eq_add_neg, add_comm, add_pow, sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine sum_congr rfl fun a ha ↦ ?_
  have h : (-T 1 : LaurentPolynomial ℤ)^a * 1^(L-a) * (L.choose a : LaurentPolynomial ℤ) =
      C (multiplier L a) * T a := by
    rw [← neg_one_mul (T 1 : LaurentPolynomial ℤ), mul_pow]
    simp only [multiplier, map_mul, map_pow, map_neg, map_one, map_natCast, T_pow,
      mul_one, one_pow]
    rw [mul_right_comm]
  rw [h, mul_assoc]
  change (AddMonoidAlgebra.single 0 (multiplier L a) * (AddMonoidAlgebra.single (a:ℤ) 1 * f)).coeff
    s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_zero, zero_add, sub_eq_neg_add]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
