-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

noncomputable section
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
def kernelNumerator (i j : ℕ)  := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ)  := (-1)^k * forwardKernel k (-s-k)
theorem forwardKernel_succ_nat (k n : ℕ) : forwardKernel (k+1) n = (k+n).choose k := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]

/-- The differentiated scalar from contracting a mode `r` of the first
field with the matching mode of the second field. -/
theorem differentiated_kernel r i j :
    negativeChoose r i * r.choose j =
      kernelNumerator i j * forwardKernel (i+j+1) (r-j) := by
  by_cases h : j ≤ r
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat,
    negativeChoose,kernelNumerator,mul_assoc,mul_assoc]
  congr 1
  exact_mod_cast by simpa [add_comm, add_left_comm, mul_comm] using (Nat.choose_mul (n := i+j+t) (k
    := i+j) (s := i) <| by omega).symm
  rw [Nat.choose_eq_zero_of_lt <| by omega]
  simp [(by omega : (r : ℤ)-j = .negSucc (j-r-1)), forwardKernel]

theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  have h s : forwardKernel 0 s = if s = 0 then 1 else 0
  cases s <;> simp [forwardKernel, invOneSubPow_zero]
  funext ; simp [reverseKernel, h]

theorem kernel_unit s : forwardKernel 1 s - reverseKernel 1 s = 1 := by
  have h t : forwardKernel 1 t = if t < 0 then 0 else 1
  cases t <;> simp [forwardKernel, invOneSubPow]
  rw [reverseKernel, h, h]
  omega

-- Fermion/WickApproximation
/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ)  :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-k) * invert P.toLaurent)
  else P.toLaurent

theorem poleEmbed_mul rev k l P Q :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  simp [poleEmbed]
  simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
  ring

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ)  :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n , ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

namespace PoleApprox
theorem constant rev c : PoleApprox rev 0 c fun _ ↦ LaurentPolynomial.C c := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  simp [poleEmbed]
  change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
  rw [Polynomial.coeff_C, invOneSubPow_zero]
  simp 

theorem mul {rev } {k l } {c d } {p q }
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) fun N ↦ p N*q N := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  use fun N ↦ P N * Q N
  constructor
  intro 
  dsimp ; rw [hP, hQ, poleEmbed_mul]
  intro n
  filter_upwards [(eventually_all_finset <| antidiagonal n).mpr
      fun t _ ↦ (cp t.1).and <| cq t.2] with N hN
  rw [Polynomial.coeff_mul]
  change _ = c*d*coeff n _
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  grind [Finset.sum_congr, forwardKernel]
end PoleApprox

/-- Clearing lowers the pole order in either chart. The witness in both cases is
the same product by a polynomial in the chart variable. -/
theorem PoleApprox.clear {rev } {a } {p }
    k L (h : PoleApprox rev (k+L) a p) : PoleApprox rev k a fun N ↦ (1 - T 1)^L * p N := by
  obtain ⟨P,hP,cp⟩ := h
  refine ⟨fun N ↦ (1 - Polynomial.X)^L * P N, fun N ↦ ?_, fun n ↦ ?_⟩
  simp [hP, poleEmbed]
  have ht : (T <| -L : LaurentPolynomial ℤ) = T (-1)^L
  simp
  simp only [hP, poleEmbed, ite_true, map_mul, map_pow, map_sub, map_one, map_neg,
    Polynomial.toLaurent_X, invert_T, Nat.cast_add, neg_add, T_add, ht, pow_add,
    ← (by
    rw [sub_mul, mul_left_comm (T 1) _, ← T_add]
    simp [sub_eq_add_neg, add_comm] : (1 - T 1 : LaurentPolynomial ℤ) * (-1 * T (-1)) = 1 - T (-1)),
      mul_pow]
  ring
  filter_upwards [(eventually_all_finset _).mpr
      fun (t : ℕ × ℕ) _ ↦ cp t.2] with N hN
  rw [Polynomial.coeff_mul]
  change _ = a * coeff n _
  rw [← one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ..,
      PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hN t ht, ← Polynomial.coeff_coe]
  simp  [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    forwardKernel]
  ring

theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := Finsupp.mapDomain_apply_of_injective
      Nat.castEmbedding.injective ..

theorem coeff_toLaurent_neg (P : Polynomial ℤ) n :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  simp_all [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_not_mem_image_support]

theorem PoleApprox.coeff {rev } {k } {c } {p }
    (h : PoleApprox rev k c p) s :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff t : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t
  cases t with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
  | negSucc  =>
    apply Eventually.of_forall
    intro 
    rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  simpa [hP, poleEmbed] using hcoeff s
  filter_upwards [hcoeff <| -s-k] with N hN
  rw [hP]
  simp only [poleEmbed, ite_true, reverseKernel]
  change (AddMonoidAlgebra.single .. *
    (AddMonoidAlgebra.single .. * invert _)).coeff s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
    one_mul, invert_apply]
  grind

theorem reverse_kernelNumerator i j :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  unfold kernelNumerator
  rw [add_comm .., ← Nat.choose_symm_add ..]
  linear_combination (-1)^j * (i+j).choose i * (by rw [← mul_pow]; simp : (-1)^i * (-1)^i = 1)

/-- Both orientations of the finite-mode contraction approximate the pole
of order `i+j+1` and numerator `kernelNumerator i j`. -/
theorem poleApprox_contractionPolynomial rev i j :
    PoleApprox rev (i+j+1) (kernelNumerator i j)
      fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j) := by

  let d := if rev then i else j
  let u r := kernelNumerator i j * forwardKernel (i+j+1) (r-d)
  have hu r (h : r < d) : u r = 0
  simp [u, (by omega : (r:ℤ)-d = .negSucc (d-r-1)), forwardKernel]
  refine ⟨fun N ↦ ∑ r ∈ range N, Polynomial.monomial (r-d) (u r), fun N ↦ ?_, fun n ↦ ?_⟩
  dsimp 
  cases rev
  rw [ite_eq_right Bool.false_ne_true, contractionPolynomial, Fin.sum_univ_eq_sum_range
    fun r ↦ annihilationCoeff _ r * creationCoeff _ r]
  simp only [poleEmbed, Bool.false_eq_true, reduceIte, map_sum, Polynomial.toLaurent_C_mul_T]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < d
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < j from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
    ite_true, T_zero, mul_one, Nat.cast_sub <| show j ≤ r from le_of_not_gt hr,
      ← mul_assoc, ← map_mul,
    differentiated_kernel, u, d]
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    fun r ↦ annihilationCoeff _ r * creationCoeff _ r, ← sum_neg_distrib]
  simp only [poleEmbed, ite_true, map_sum, Polynomial.toLaurent_C_mul_T,
    map_mul, invert_C, invert_T, mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < d
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < i from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true,
    ite_false, T_zero, mul_one, Nat.cast_sub <| le_of_not_gt hr, Nat.cast_add, Nat.cast_one]
  rw [mul_right_comm .., ← map_mul, ← neg_mul,
    ← map_neg, differentiated_kernel,
    ← neg_mul, reverse_kernelNumerator, mul_left_comm _ _ <| T _, ← T_add, ← mul_assoc, ← map_mul,
      mul_assoc]
  grind
  filter_upwards [eventually_gt_atTop _] with N hN
  rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem (d+n) <| mem_range.mpr hN]
  simp [u]
  intro r hr hne
  by_cases h : r < d
  simp [hu r h]
  simp [Polynomial.coeff_monomial, show r-d ≠ n by omega]

-- Fermion/WickMatchingApprox
/-! # Laurent approximations for individual Wick matchings

Each matched pair contributes a pole of order `i+j+1`, with the same
numerator in both orientations once the reversed contraction acquires
its sign. We count these poles while constructing the approximations.
Unmatched fields retain their positive doubled energy.
-/

/-- Doubled energy of a word of differentiated fields. -/
def wordWeight (l : List FieldLabel)  := (l.map fun x ↦ 2 * x.2 + 1).sum
theorem wordWeight_erase r (j : Fin r.length) :
    wordWeight (r.eraseIdx j.val) + (2 * r[j.val].2 + 1) = wordWeight r := by
  rw [add_comm]
  simpa only [wordWeight, List.map_cons, List.sum_cons] using
    ((List.getElem_cons_eraseIdx_perm j.isLt).map fun x ↦ 2 * x.2 + 1).sum_eq

namespace Matching
theorem weightPoleApprox l r (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    ∃ k, 2 * k + wordWeight p.residual = wordWeight l + wordWeight r ∧
      ∀ rev , PoleApprox rev k (p.weight fun x y ↦ kernelNumerator x.2 y.2)
        fun N ↦ p.weight fun x y ↦ if rev then -contractionPolynomial N y x
          else contractionPolynomial N x y := by
  induction l generalizing r with
  | nil =>
    use 0
    constructor
    simp [residual, wordWeight]
    intro rev
    simpa [weight] using PoleApprox.constant rev 1
  | cons x l ih =>
    have ht := fun y hy ↦ hl y <| List.mem_cons_of_mem _ hy
    rcases p with p | ⟨j,p⟩
    obtain ⟨k, hk, h⟩ := ih r p ht hr
    refine ⟨k, ?_, h⟩
    simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    obtain ⟨k, hk, h⟩ := ih _ p ht fun y hy ↦ hr y <| List.mem_of_mem_eraseIdx hy
    refine ⟨x.2 + r[j.val].2 + 1 + k, ?_, fun rev => ?_⟩
    have h' := wordWeight_erase r j
    simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    have hpair := poleApprox_contractionPolynomial rev x.2 r[j.val].2
    rw [show (false, x.2) = x by rw [← hl _ List.mem_cons_self],
        show (true, r[j.val].2) = r[j.val] by rw [← hr _ <| List.getElem_mem j.isLt]] at hpair
    simpa only [weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one, mul_assoc]
      using ((PoleApprox.constant rev <| (-1)^l.length * (-1)^j.val).mul hpair).mul <| h rev
end Matching

/-- Once the cleared difference vanishes coefficientwise, each fixed residual
uses only finitely many of the vanishing coefficients. -/
theorem residual_zero (f : ℕ → LaurentPolynomial ℤ)
    (h : ∀ s, ∀ᶠ N in atTop, (f N).coeff s = 0) P s :
    ∀ᶠ N in atTop, (f N * P).coeff s = 0 := by
  filter_upwards [(eventually_all_finset P.coeff.support).mpr
    fun t _ ↦ h <| s + -t] 
  grind [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum, Finset.sum_eq_zero]

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r } (p : Matching l r)
    {L } (hL : 2*L+2 = wordWeight l + wordWeight r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) α β s :
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (p.weight (contractionPolynomial N) * P)).coeff s -
      ((1-T 1)^L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
      (if p.residual.isEmpty then p.weight fun x y => kernelNumerator x.2 y.2 else 0) *
        if α = β then 1 else 0 := by

  obtain ⟨k, hk, h⟩ := p.weightPoleApprox l r hl hr
  have hf := h false
  have hg := h true
  simp at hf hg
  by_cases hp : p.residual = []
  rw [hp, show wordWeight _ = 0 from rfl] at hk
  rw [show k = 1+L by omega] at hf hg
  filter_upwards [(hf.clear ..).coeff s, (hg.clear ..).coeff s] with N h₁ h₂
  by_cases h : α = β
  simp [hp, mixedNormal, h, h₁, h₂, ← mul_sub, kernel_unit]
  simp [hp, h, mixedNormal]
  have hpos : 0 < wordWeight p.residual
  cases he : p.residual
  exact (hp he).elim
  simp [wordWeight]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le <| show k ≤ L by omega
  have hc t : ∀ᶠ N in atTop, ((1-T 1)^k * (p.weight (contractionPolynomial N) -
      p.weight fun x y ↦ -contractionPolynomial N y x)).coeff t = 0
  filter_upwards [(PoleApprox.clear 0 k <| by simp; exact hf).coeff t,
    (PoleApprox.clear 0 k <| by simp; assumption).coeff t] with N h₁ h₂
  simp  [mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h₁, h₂, ite_true,
    Bool.false_eq_true, ite_false, kernel_zero_equal, sub_self]
  filter_upwards [residual_zero _ hc ((1-T 1)^n * mixedNormal p.residual α β) s] with N hN
  rw [← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
  grind

-- Fermion/WickMultiplier
/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) L s :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range <| L+1, multiplier L a * f.coeff (s-a) := by

  rw [sub_eq_add_neg, add_comm, add_pow, sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro a ha
  rw [(by
    rw [← neg_one_mul _, mul_pow]
    simp only [multiplier, map_mul, map_pow, map_neg, map_one, map_natCast, T_pow,
      mul_one, one_pow]
    ring : (-T 1)^a * 1^(L-a) * (L.choose a : LaurentPolynomial ℤ) =
      C (multiplier ..) * T a), mul_assoc]
  change (AddMonoidAlgebra.single .. * (AddMonoidAlgebra.single .. * f)).coeff
    s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_zero, zero_add, sub_eq_neg_add]
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
