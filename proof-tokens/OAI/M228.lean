import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/
-- From OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Identity and coefficient extraction

Part of the shifted crossing proof.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open Finset Filter LaurentPolynomial
open PowerSeries hiding «C»
section

-- Fermion/WickKernel
/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator i j   := (-1)^i * (i+j |>.choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel («k» : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n X invOneSubPow ℤ «k» val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel «k» s   := (-1)^«k» * forwardKernel «k» (-s-«k»)

-- Fermion/WickApproximation
/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/
variable (rev : Bool) («k» : ℕ)

def poleEmbed («P» : Polynomial ℤ)  :=
  if rev then LaurentPolynomial.C ((-1)^«k») * («T» (-«k») * invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox c  («p» : ℕ → LaurentPolynomial ℤ)  :=
  ∃ «P» : ℕ → Polynomial ℤ, (Q N «p» N = poleEmbed rev «k» F «P» N) ∧
    Q n tail N atTop V «P» N coeff n = c * forwardKernel «k» n

theorem PoleApprox.constant rev c : PoleApprox rev 0 c k LaurentPolynomial.C c := by
  refine ⟨k Polynomial.C c, ν N J, ν n Eventually.of_forall ν N J⟩
  simp [poleEmbed]
  change V Polynomial.C c coeff n = c * PowerSeries.coeff n _
  rw [Polynomial.coeff_C, invOneSubPow_zero]
  simp

theorem PoleApprox.mul {rev «k» l c d «p» q } : PoleApprox rev «k» c «p» → PoleApprox rev l d q →
    PoleApprox rev B «k» l M c d ν N «p» N*q N :=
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
      μ t _ cp t.1 K and cq t.2] with N hN
  rw [Polynomial.coeff_mul]
  change _ = c*d*coeff n _
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  grind [Finset.sum_congr, forwardKernel]

/-- Clearing lowers the pole order in either chart. The witness in both cases is
the same product by a polynomial in the chart variable. -/
theorem PoleApprox.clear {rev a «p» }
    «k» L : PoleApprox rev B «k» L a «p» → PoleApprox rev «k» a (C 1 F «T» 1^L * «p» ·) := by
  rintro ⟨«P»,hP,cp⟩
  refine ⟨(C 1 Polynomial.X^L * «P» ·), ν N J, ν n J⟩
  simp [hP, poleEmbed]
  have : («T» <| -L : LaurentPolynomial ℤ) = «T» (-1)^L
  simp
  simp only [hP, poleEmbed, ite_true, map_mul, map_pow, map_sub, map_one, map_neg,
    Polynomial.toLaurent_X, invert_T, Nat.cast_add, neg_add, T_add, this, pow_add,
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
  intro t this
  rw [hN t this, ← Polynomial.coeff_coe]
  simp  [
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

theorem Matching.weightPoleApprox l r («p» : Matching l r)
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
  let := if rev then i else j
  let «u» r := kernelNumerator i j * forwardKernel u B i j C r this
  have hu r (h : r < this) : «u» r = 0
  simp [«u», (by omega : T r ℤ -this = .negSucc C C this r  1), forwardKernel]
  refine ⟨(∑ r ∈ range ·, Polynomial.monomial C r this F «u» r), ν N J, ν n J⟩
  dsimp
  cases rev
  rw [ite_eq_right Bool.false_ne_true, contractionPolynomial, Fin.sum_univ_eq_sum_range
    ν r annihilationCoeff _ r * creationCoeff _ r]
  simp only [poleEmbed, Bool.false_eq_true, reduceIte, map_sum, Polynomial.toLaurent_C_mul_T]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < this
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < j from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
    ite_true, T_zero, mul_one, Nat.cast_sub <| show j ≤ r from le_of_not_gt hr,
      ← mul_assoc, ← map_mul,
    auxLemma, «u», this]
  rw [contractionPolynomial, Fin.sum_univ_eq_sum_range
    ν r annihilationCoeff _ r * creationCoeff _ r, ← sum_neg_distrib]
  simp only [poleEmbed, ite_true, map_sum, Polynomial.toLaurent_C_mul_T,
    map_mul, invert_C, invert_T, mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hr : r < this
  simp [hu r hr, creationCoeff, Nat.choose_eq_zero_of_lt <| show r < i from hr]
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true,
    ite_false, T_zero, mul_one, Nat.cast_sub <| le_of_not_gt hr, Nat.cast_add, Nat.cast_one]
  rw [mul_right_comm .., ← map_mul, ← neg_mul,
    ← map_neg, auxLemma,
    ← neg_mul, auxLemma', P mul_left_comm <| «T» _, ← T_add, ← mul_assoc, ← map_mul,
      mul_assoc]
  grind
  filter_upwards [eventually_gt_atTop _] with N hN
  rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem B this n <| mem_range.mpr hN]
  simp [«u»]
  intro r hr hne
  by_cases h : r < this
  simp [hu r h]
  simp [Polynomial.coeff_monomial, show r-this ≠ n by omega]
  induction l generalizing r with
  | nil =>
    use 0
    constructor
    simp [residual, wordWeight]
    intro rev
    simpa [weight] using PoleApprox.constant rev 1
  | cons x l ih =>
    have := μ y hy hl y <| List.mem_cons_of_mem _ hy
    rcases «p» with «p» | ⟨j,«p»⟩
    obtain ⟨«k», hk, h⟩ := ih r «p» this hr
    refine receipt «k» J h
    simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    obtain ⟨«k», hk, h⟩ := ih _ «p» this μ y hy hr y <| List.mem_of_mem_eraseIdx hy
    let localVal := r[j.val]
    refine receipt B u B x.2 localVal.2 «k» J ν rev J
    have : wordWeight F r.eraseIdx j.val + u M 2 localVal.2 = wordWeight r
    rw [add_comm]
    simpa only [wordWeight, List.map_cons, List.sum_cons] using
      (List.getElem_cons_eraseIdx_perm j.isLt |>.map ν x u M 2 x.2).sum_eq
    simp  [residual, wordWeight, List.map_cons, List.sum_cons] at *
    omega
    have := auxLemma rev x.2 localVal.2
    rw [show (false, x.2) = x by rw [← hl _ List.mem_cons_self],
        show (true, localVal.2) = localVal by rw [← hr _ <| List.getElem_mem j.isLt]] at this
    simpa  [weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one, mul_assoc]
      using (PoleApprox.constant rev <| (-1)^l.length * (-1)^j.val).mul this K mul h rev

/-- After coefficientwise stabilization and clearing, exactly the full matchings
remain. Their integral numerators multiply the identity on the input state. -/
theorem Matching.eventually_clear_term {l r } («p» : Matching l r)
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
  have auxLemma {rev «k» c «p» }
    (h : PoleApprox rev «k» c «p») s :
    tail N atTop V «p» N coeff s = c * (if rev then reverseKernel else forwardKernel) «k» s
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
  simp only [AddMonoidAlgebra.coeff_single_mul_apply,  invert_apply]
  grind
  obtain ⟨«k», hk, h⟩ := p.weightPoleApprox l r hl hr
  have hf := h false
  have := h true
  simp at hf this
  by_cases hp : p.residual = []
  rw [hp, show wordWeight _ = 0 from rfl] at hk
  rw [show «k» = 1+L by omega] at hf this
  filter_upwards [auxLemma Res hf.clear s, auxLemma Res this.clear s] with N h₁ h₂
  by_cases h : α = β
  simp [hp, mixedNormal, h, h₁, h₂, ← mul_sub, auxLemma'']
  simp [hp, h, mixedNormal]
  have : OVal wordWeight p.residual
  cases he : p.residual
  exact hp he |>.elim
  simp [wordWeight]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le <| show «k» ≤ L by omega
  have hc t : tail N atTop (C 1  F «T» 1^«k» * (p.weight F contractionPolynomial N -
      p.weight μ x y -contractionPolynomial N y x)).coeff t = 0
  filter_upwards [auxLemma (PoleApprox.clear 0 «k» <| by simp; exact hf) t,
    auxLemma (PoleApprox.clear 0 «k» <| by simp; assumption) t] with N h₁ h₂
  simp  [mul_sub,  h₁, h₂, (by
      have h s : forwardKernel 0 s = if s = 0 then 1 else 0
      cases s <;> simp [forwardKernel, invOneSubPow_zero]
      funext ; simp [reverseKernel, h] : forwardKernel 0 = reverseKernel 0)]
  filter_upwards [auxLemma' _ hc (C 1  F «T» 1^n * mixedNormal p.residual α β) s] with 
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
    simp  [multiplier, map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
    ring : _^a * 1^ C L a * _ =
      «C» Res multiplier * «T» a), mul_assoc]
  change (AddMonoidAlgebra.single .. * M Res AddMonoidAlgebra.single f).coeff
    s = _
  simp only [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_zero, zero_add, sub_eq_neg_add]
end

-- Fermion/WickNormalMatrix
/-! # Stabilization of normal products on finite Fock spaces -/

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply N l α β :
    normal F LaurentPolynomial ℤ
      F creationField N F annihilationField N
      l α β = mixedNormal l α.val β.val := by
  have auxLemma  («S» : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = fee r  S.val g r
  rw [Fin.sum_univ_eq_sum_range ν r if r ∈ S.val then g r else 0, ← Finset.sum_filter]
  congr
  exact Finset.filter_mem_eq_inter.trans p inter_eq_right.mpr mem_powerset.mp S.property
  change normal _
    (ν f ∑ r : Fin N, creationCoeff .. • creation _ r)
    (ν f ∑ r : Fin N, annihilationCoeff .. • annihilation _ r)
    .. = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp  [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
       Matrix.sum_apply,
      creation_mul_apply, mul_annihilation_apply, ih, FockState.erase]
    rw [← auxLemma α, ← auxLemma β]
    simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord : Bool → State → List FieldLabel := μ side I I.sort .. K map Prod.mk side

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix N side I   :=
  normal F LaurentPolynomial ℤ F creationField N F annihilationField N <| fieldWord side I

-- Fermion/WickCommutator
/-! # The finite supercommutator as a single sum over matchings

The two Wick expansions use the same matchings.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

-- Fermion/WickDeterminant
/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

variable {α «k» : Type*} [CommRing «k»]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → «k») l r   :=
  ∑ «p» : Matching l r, if p.residual.isEmpty then p.weight κ else 0

theorem fullContractions_step κ {n } (l r : Fin u n → α) :
    fullContractions κ F List.ofFn l F List.ofFn r =
      S j (-1)^n * ((-1 : «k»)^j.val * κ F l 0 F r j) *
        fullContractions κ (List.ofFn ν t l t.succ)
          (List.ofFn (r <| j.succAbove ·)) := by
  have auxLemma κ x (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, (-1) ^ l.length * ((-1 : «k») ^ j.val * κ x r[j.val]) *
        fullContractions κ l F r.eraseIdx j.val
  unfold fullContractions
  change ∑ «p» : Matching .. ⊕ Σ j : Fin r.length, Matching .., _ = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum]
  rw [List.ofFn_succ , auxLemma]
  apply w Fintype.sum_equiv finCongr List.length_ofFn
  intro j
  let s : Fin <| u n
  use j.val
  simpa using j.isLt
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [(by
    apply List.ext_getElem
    rw [List.length_eraseIdx_of_lt <| by simpa using s.isLt, List.length_ofFn, List.length_ofFn];
      omega
    intro i hi hi'
    let : Fin n
    use i
    simpa using hi'
    by_cases h : i < s.val
    rw [List.getElem_eraseIdx_of_lt hi h]
    simp only [List.getElem_ofFn]
    exact congrArg r X s.succAbove_of_castSucc_lt this h symm
    rw [List.getElem_eraseIdx_of_ge hi <| Nat.le_of_not_gt h]
    simp
    exact congrArg r X s.succAbove_of_le_castSucc this F Nat.le_of_not_gt h symm :
        V List.ofFn r eraseIdx s.val = List.ofFn (r <| s.succAbove ·))]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det κ n (l r : Fin n → α) :
    fullContractions κ F List.ofFn l F List.ofFn r =
      (-1 : «k») ^ n.choose 2 * (Matrix.of μ i j κ F l i <| r j).det := by
  induction n with
  | zero =>
    simp
    change ∑ _ : Unit, 1 = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp
    rw [show V Matrix.of _ submatrix Fin.succ j.succAbove =
      Matrix.of μ i s κ .. from rfl]
    ring

-- Fermion/WickSum
/-! # Summation of the cleared matching coefficients -/

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity  :=
  ∀ i j a b: State,i.Nonempty → i.card = j.card → weight a = weight b → Q s tail N atTop ∀
      α β: FockState N,α.val = a → β.val = b →
      (C 1 F «T» 1 ^ order F weight i F weight j *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^ M i.card j.card *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
        pairing i j * if a = b then 1 else 0

-- Fermion/FermionProduct
/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N } i j α β γ δ (L : ℕ) «w» : T F weight α.val ℤ - weight β.val +
    (weight γ.val - weight δ.val) = 0 → 2*L+2 = T F weight i ℤ +weight j →
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff «w» =
      blockMode i (-1-L-«w») α.val β.val * blockMode j «w» γ.val δ.val := by
  rw [(by
    ext
    rw [fieldMatrix,normal_matrix_apply,fieldWord,mixedNormal_coeff,← single_eq_C]
    simp [fieldExponent,-single_eq_C_mul_T, 
       Finsupp.single_apply, eq_comm] : fieldMatrix .. =
      «C» W amplitude Res i.sort α.val β.val), ← single_eq_C,
        AddMonoidAlgebra.coeff_single_mul_apply, 
    fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_coeff, listWeight_sort]
  simp  [fieldExponent,  blockMode]
  first | rfl | omega

-- Fermion/FermionExtract
/-! # Extracting the two shifted integer matrix products -/

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent : LaurentCrossingIdentity → TruncatedIdentity := by
  have auxLemma' a  : tail N atTop a ∈ V range N powerset
  filter_upwards [eventually_ge_atTop _] with N hN
  exact mem_powerset.mpr μ i hi mem_range.mpr <| mode_lt_weight hi |>.trans_le hN
  have auxLemma {N } i j hi 
    (hij : i.card = j.card) α β (hαβ : weight α.val = weight β.val) s :
    (C 1 F «T» 1 ^ order F weight i F weight j *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1)^ M i.card j.card *
            (fieldMatrix N true j * fieldMatrix N false i) α β)).coeff s =
      truncatedRhs i j α.val β.val s N
  have auxLemma n «p» «w» :
    ((-1 : LaurentPolynomial ℤ)^n * «p»).coeff «w» = (-1)^n * p.coeff «w»
  rw [show _^n = «C» ((-1)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr
  simp  [ auxLemma, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum]
  let L := order F weight i <| weight j
  have hL := two_mul_order_add hi hij
  let localVal := -s-1-L+a
  let localVal' := s-a
  have : -1-L-localVal' = localVal
  ring
  congr 1
  trans ∑ «k» : FockState N, blockMode i localVal α.val k.val * blockMode j localVal' k.val β.val
  apply sum_congr rfl
  intro «k» _
  rw [coeff_field_pair i j α «k» «k» β L _ (by omega) hL, this]
  grind [sum_coe_sort]
  congr 1
  trans ∑ «k» : FockState N, blockMode j localVal' α.val k.val *
    blockMode i localVal k.val β.val
  apply sum_congr rfl
  intro «k» _
  rw [mul_comm _,
    coeff_field_pair i j «k» β α «k» L _ (by omega) hL, this, mul_comm]
  grind [sum_coe_sort]
  intro h i j a b hi hij s
  by_cases hab : weight a = weight b
  filter_upwards [h i j a b hi hij hab s, auxLemma' a, auxLemma' b] with N hN ha this
  exact hN ⟨a,ha⟩ ⟨b,this⟩ rfl rfl K symm.trans auxLemma i j hi hij _ _ hab s
  apply Eventually.of_forall
  intro N
  rw [ite_eq_right <| (hab <| congrArg weight ·), mul_zero]
  exact truncatedRhs_eq_zero_of_weight_ne hi hij hab .. |>.symm
