-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset Filter LaurentPolynomial
open PowerSeries hiding «C»
open scoped Polynomial PowerSeries
-- Fermion/WickKernel
/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ)  := (-1)^i * (i+j |>.choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel («k» : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n X invOneSubPow ℤ «k» val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel («k» : ℕ) (s : ℤ)  := (-1)^«k» * forwardKernel «k» (-s-«k»)

-- Fermion/WickApproximation
/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

section
variable (rev : Bool) («k» : ℕ)
def poleEmbed («P» : Polynomial ℤ)  :=
  if rev then LaurentPolynomial.C ((-1)^«k») * («T» (-«k») * invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (c : ℤ) (p : ℕ → LaurentPolynomial ℤ)  :=
  ∃ «P» : ℕ → Polynomial ℤ, (Q N p N = poleEmbed rev «k» F «P» N) ∧
    Q n tail N atTop V «P» N coeff n = c * forwardKernel «k» n
end

namespace PoleApprox
theorem constant rev c : PoleApprox rev 0 c k LaurentPolynomial.C c := by
  refine ⟨k Polynomial.C c, ν N J, ν n Eventually.of_forall ν N J⟩
  simp [poleEmbed]
  change V Polynomial.C c coeff n = c * PowerSeries.coeff n _
  rw [Polynomial.coeff_C, invOneSubPow_zero]
  simp

theorem mul {rev «k» l c d p q } : PoleApprox rev «k» c p → PoleApprox rev l d q →
    PoleApprox rev B «k» l M c d ν N p N*q N :=
  by
  have auxLemma rev «k» l «P» «Q» :
    poleEmbed rev B «k» l M «P» «Q» = poleEmbed rev «k» «P» * poleEmbed rev l «Q»
  cases rev
  simp [poleEmbed]
  simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
  ring
  rintro ⟨«P»,hP,cp⟩ ⟨«Q»,hQ,cq⟩
  use ν N «P» N * «Q» N
  constructor
  intro
  dsimp ; rw [hP, hQ, auxLemma]
  intro n
  filter_upwards [V eventually_all_finset F antidiagonal n mpr
      μ t _ cp t.1 |>.and <| cq t.2] with N hN
  rw [Polynomial.coeff_mul]
  change _ = c*d*coeff n _
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  grind [Finset.sum_congr, forwardKernel]
end PoleApprox

/-- Clearing lowers the pole order in either chart. The witness in both cases is
the same product by a polynomial in the chart variable. -/
theorem PoleApprox.clear {rev a p }
    «k» L : PoleApprox rev B «k» L a p → PoleApprox rev «k» a (C 1 F «T» 1^L * p ·) := by
  rintro ⟨«P»,hP,cp⟩
  refine ⟨(C 1 Polynomial.X^L * «P» ·), ν N J, ν n J⟩
  simp [hP, poleEmbed]
  have ht : («T» <| -L : LaurentPolynomial ℤ) = «T» (-1)^L
  simp
  simp only [hP, poleEmbed, ite_true, map_mul, map_pow, map_sub, map_one, map_neg,
    Polynomial.toLaurent_X, invert_T, Nat.cast_add, neg_add, T_add, ht, pow_add,
    ← (by
    rw [sub_mul, mul_left_comm F «T» 1 _, ← T_add]
    simp [sub_eq_add_neg,add_comm]: (1 - «T» 1: LaurentPolynomial ℤ) * (-1 * «T» (-1)) = 1 - «T»
        (-1)),
      mul_pow]
  ring
  filter_upwards [eventually_all_finset _ |>.mpr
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

theorem coeff_toLaurent_nat («P» : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := Finsupp.mapDomain_apply_of_injective
      Nat.castEmbedding.injective ..

-- Fermion/WickMatchingApprox
/-! # Laurent approximations for individual Wick matchings

Each matched pair contributes a pole of order `i+j+1`, with the same
numerator in both orientations once the reversed contraction acquires
its sign. We count these poles while constructing the approximations.
Unmatched fields retain their positive doubled energy.
-/

/-- Doubled energy of a word of differentiated fields. -/
def wordWeight (l : List FieldLabel)  := (l.map ν x u M 2 x.2).sum

namespace Matching
theorem weightPoleApprox l r (p : Matching l r)
    (hl : Local f l f.1 = false) (hr : Local g r g.1 = true) :
    E «k» 2 * «k» + wordWeight p.residual = wordWeight l + wordWeight r ∧
      Q rev PoleApprox rev «k» (p.weight μ x y kernelNumerator x.2 y.2)
        ν N p.weight μ x y if rev then -contractionPolynomial N y x
          else contractionPolynomial N x y := by
  have auxLemma rev i j :
    PoleApprox rev u B i j G kernelNumerator i j
      ν N if rev then -contractionPolynomial N (true,j) (false,i)
        else contractionPolynomial N (false,i) (true,j)
  have auxLemma' i j :
    -kernelNumerator j i = (-1) ^ u B i j * kernelNumerator i j
  unfold kernelNumerator
  rw [add_comm .., ← Nat.choose_symm_add ..]
  linear_combination (-1)^j * (i+j).choose i * (by rw [← mul_pow]; simp : (-1)^i * (-1)^i = 1)
  have auxLemma r i j :
    negativeChoose r i * r.choose j =
      kernelNumerator i j * forwardKernel u B i j C r j
  have auxLemma («k» n : ℕ) : forwardKernel u «k» n = («k»+n).choose «k»
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]
  by_cases h : j ≤ r
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add, add_sub_cancel_left, auxLemma,
    negativeChoose,kernelNumerator,mul_assoc,mul_assoc]
  congr 1
  exact_mod_cast by simpa [add_comm,add_left_comm, mul_comm] using (Nat.choose_mul (n := i+j+t) («k»
    := i+j) (s := i) <| by omega).symm
  rw [Nat.choose_eq_zero_of_lt <| by omega]
  simp [(by omega : T r ℤ -j = .negSucc C C j r  1), forwardKernel]
  let d := if rev then i else j
  let «u» r := kernelNumerator i j * forwardKernel u B i j C r d
  have hu r (h : r < d) : «u» r = 0
  simp [«u», (by omega : T r ℤ -d = .negSucc C C d r  1), forwardKernel]
  refine ⟨(∑ r ∈ range ·, Polynomial.monomial C r d F «u» r), ν N J, ν n J⟩
  dsimp
  cases rev
  rw [ite_eq_right Bool.false_ne_true, contractionPolynomial, Fin.sum_univ_eq_sum_range
    ν r annihilationCoeff _ r * creationCoeff _ r]
  simp only [poleEmbed, Bool.false_eq_true, reduceIte, map_sum, Polynomial.toLaurent_C_mul_T]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < d
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < j from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
    ite_true, T_zero, mul_one, Nat.cast_sub <| show j ≤ r from le_of_not_gt hr,
      ← mul_assoc, ← map_mul,
    auxLemma, «u», d]
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    ν r annihilationCoeff _ r * creationCoeff _ r, ← sum_neg_distrib]
  simp only [poleEmbed, ite_true, map_sum, Polynomial.toLaurent_C_mul_T,
    map_mul, invert_C, invert_T, mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < d
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < i from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true,
    ite_false, T_zero, mul_one, Nat.cast_sub <| le_of_not_gt hr, Nat.cast_add, Nat.cast_one]
  rw [mul_right_comm .., ← map_mul, ← neg_mul,
    ← map_neg, auxLemma,
    ← neg_mul, auxLemma', mul_left_comm _ _ <| «T» _, ← T_add, ← mul_assoc, ← map_mul,
      mul_assoc]
  grind
  filter_upwards [eventually_gt_atTop _] with N hN
  rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem B d n <| mem_range.mpr hN]
  simp [«u»]
  intro r hr hne
  by_cases h : r < d
  simp [hu r h]
  simp [Polynomial.coeff_monomial, show r-d ≠ n by omega]
  induction l generalizing r with
  | nil =>
    use 0
    constructor
    simp [residual, wordWeight]
    intro rev
    simpa [weight] using PoleApprox.constant rev 1
  | cons x l ih =>
    have ht := μ y hy hl y <| List.mem_cons_of_mem _ hy
    rcases p with p | ⟨j,p⟩
    obtain ⟨«k», hk, h⟩ := ih r p ht hr
    refine receipt «k» J h
    simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    obtain ⟨«k», hk, h⟩ := ih _ p ht μ y hy hr y <| List.mem_of_mem_eraseIdx hy
    let localVal := r[j.val]
    refine receipt B u B x.2 localVal.2 «k» J ν rev J
    have h' : wordWeight F r.eraseIdx j.val + u M 2 localVal.2 = wordWeight r
    rw [add_comm]
    simpa only [wordWeight, List.map_cons, List.sum_cons] using
      (List.getElem_cons_eraseIdx_perm j.isLt |>.map ν x u M 2 x.2).sum_eq
    simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    have hpair := auxLemma rev x.2 localVal.2
    rw [show (false, x.2) = x by rw [← hl _ List.mem_cons_self],
        show (true, localVal.2) = localVal by rw [← hr _ <| List.getElem_mem j.isLt]] at hpair
    simpa only [weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one, mul_assoc]
      using (PoleApprox.constant rev <| (-1)^l.length * (-1)^j.val).mul hpair |>.mul <| h rev
end Matching

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r } (p : Matching l r)
    {L } (hL : 2*L+2 = wordWeight l + wordWeight r)
    (hl : Local f l f.1 = false) (hr : Local g r g.1 = true) α β s :
    let «P» := mixedNormal p.residual α β
    tail N atTop (C 1  F «T» 1^L * M w p.weight contractionPolynomial N «P»).coeff s -
      (C 1  F «T» 1^L * M F p.weight (μ x y -contractionPolynomial N y x) «P»).coeff s =
      (if p.residual.isEmpty then p.weight μ x y kernelNumerator x.2 y.2 else 0) *
        if α = β then 1 else 0 := by
  have auxLemma'' s : forwardKernel 1 s - reverseKernel 1 s = 1
  have h t : forwardKernel 1 t = if t < 0 then 0 else 1
  cases t <;> simp [forwardKernel, invOneSubPow]
  rw [reverseKernel, h, h]
  omega
  have auxLemma' (f : ℕ → LaurentPolynomial ℤ)
    (h : Q s tail N atTop V f N coeff s = 0) «P» s :
    tail N atTop (f N * «P»).coeff s = 0
  filter_upwards [eventually_all_finset P.coeff.support |>.mpr
    μ t _ h <| s + -t]
  grind [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum, Finset.sum_eq_zero]
  have auxLemma {rev «k» c p }
    (h : PoleApprox rev «k» c p) s :
    tail N atTop V p N coeff s = c * (if rev then reverseKernel else forwardKernel) «k» s
  have auxLemma («P» : Polynomial ℤ) n :
    P.toLaurent.coeff F .negSucc n = 0
  simp_all [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_not_mem_image_support]
  obtain ⟨«P»,hP,cp⟩ := h
  have hcoeff t : tail N atTop («P» N).toLaurent.coeff t = c * forwardKernel «k» t
  cases t with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
  | negSucc  =>
    apply Eventually.of_forall
    intro
    rw [auxLemma]; simp [forwardKernel]
  cases rev
  simpa [hP, poleEmbed] using hcoeff s
  filter_upwards [hcoeff <| -s-«k»] with N hN
  rw [hP]
  simp only [poleEmbed, ite_true, reverseKernel]
  change (AddMonoidAlgebra.single .. *
    M Res AddMonoidAlgebra.single F invert _).coeff s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
    one_mul, invert_apply]
  grind
  obtain ⟨«k», hk, h⟩ := p.weightPoleApprox l r hl hr
  have hf := h false
  have hg := h true
  simp at hf hg
  by_cases hp : p.residual = []
  rw [hp, show wordWeight _ = 0 from rfl] at hk
  rw [show «k» = 1+L by omega] at hf hg
  filter_upwards [auxLemma Res hf.clear s, auxLemma Res hg.clear s] with N h₁ h₂
  by_cases h : α = β
  simp [hp, mixedNormal, h, h₁, h₂, ← mul_sub, auxLemma'']
  simp [hp, h, mixedNormal]
  have hpos : OVal wordWeight p.residual
  cases he : p.residual
  exact hp he |>.elim
  simp [wordWeight]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le <| show «k» ≤ L by omega
  have hc t : tail N atTop (C 1  F «T» 1^«k» * (p.weight F contractionPolynomial N -
      p.weight μ x y -contractionPolynomial N y x)).coeff t = 0
  filter_upwards [auxLemma (PoleApprox.clear 0 «k» <| by simp; exact hf) t,
    auxLemma (PoleApprox.clear 0 «k» <| by simp; assumption) t] with N h₁ h₂
  simp  [mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h₁, h₂, ite_true,
    Bool.false_eq_true, ite_false, (by
      have h s : forwardKernel 0 s = if s = 0 then 1 else 0
      cases s <;> simp [forwardKernel, invOneSubPow_zero]
      funext ; simp [reverseKernel, h] : forwardKernel 0 = reverseKernel 0), sub_self]
  filter_upwards [auxLemma' _ hc (C 1  F «T» 1^n * mixedNormal p.residual α β) s] with N hN
  rw [← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
  grind

-- Fermion/WickMultiplier
/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) L s :
    (C 1 F «T» 1^L * f).coeff s = ∑ a ∈ range <| u L, multiplier L a * f.coeff C s a := by

  rw [sub_eq_add_neg, add_comm, add_pow, sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro a ha
  rw [(by
    rw [← neg_one_mul _, mul_pow]
    simp only [multiplier, map_mul, map_pow, map_neg, map_one, map_natCast, T_pow,
      mul_one, one_pow]
    ring : (-«T» 1)^a * 1^ C L a * (L.choose a : LaurentPolynomial ℤ) =
      «C» Res multiplier * «T» a), mul_assoc]
  change (AddMonoidAlgebra.single .. * M Res AddMonoidAlgebra.single f).coeff
    s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_zero, zero_add, sub_eq_neg_add]
