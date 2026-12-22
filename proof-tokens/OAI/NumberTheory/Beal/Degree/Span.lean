-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.Combinatorics.WeakComposition
import OAI.NumberTheory.Beal.Degree.Tensor
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
section
open Matrix
variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]
namespace Homog
variable {d : ℕ}
def idx (m : WeakComposition n d)  := Finsupp.equivFunOnFinite.symm m.val
@[simp] theorem idx_apply (m : WeakComposition n d) j : idx m j = m.val j := rfl
theorem idx_inj : Function.Injective <| idx (n := n) (d := d) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

variable (d) (A B : Matrix (Fin n) (Fin n) R)
open MvPolynomial
/-- Evaluation on all monomials of exactly the chosen degree. -/
def mon (x : Fin n → R) (m : WeakComposition n d)  := ∏ j, x j ^ m.val j
def lin := A.map C *ᵥ X

/-- The homogeneous substitution matrix, with rows indexed by output monomials.
Use ordinary monomials throughout, including in positive characteristic. -/
def mat : Matrix (WeakComposition n d) (WeakComposition n d) R :=
  .of fun m l => (mon d (lin A) m).coeff <| idx l
theorem expansion m :
    mon d (lin A) m = ∑ l, monomial (idx l) (mat d A m l) := by
  ext k
  by_cases e : k.degree = d
  rw [Finsupp.degree_eq_sum] at e
  let l : WeakComposition .. := .mk k e
  rw [show k = idx l by ext; rfl]
  simp [coeff_monomial, idx_inj.eq_iff, mat]
  have ne l : idx (d := d)  l ≠ k
  rintro rfl
  apply e
  rw [Finsupp.degree_eq_sum]; exact l.property
  simp [ne, coeff_monomial, (by
  apply Eq.mp <| congrArg _ m.property
  apply IsHomogeneous.prod ..
  intro i _
  have hi : (lin A i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X ..
  simpa   using hi.pow _ : (mon d (lin A) m).IsHomogeneous d).coeff_eq_zero e]

theorem eval_mat (φ : R →+* S) x m :
    mon d (A.map φ *ᵥ x) m = ∑ l, φ (mat d A m l) * mon d x l := by
  simpa [mon, lin, Matrix.mulVec, dotProduct] using congrArg (eval₂Hom φ x) <| expansion d A m

theorem mat_mul : mat d (A*B) = mat d A * mat d B := by
  ext 
  simp [mat, (by simp [lin, Matrix.map_mul] : lin (A * B) = A.map C *ᵥ lin B), eval_mat, coeff_sum,
    Matrix.mul_apply]

theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  ext 
  simp [mat, ← coeff_map, mon, lin, Matrix.mulVec, dotProduct]

theorem action x : mat d A *ᵥ mon d x = mon d (A *ᵥ x) :=
  funext fun m => (eval_mat d A (RingHom.id R) ..).symm
theorem mat_diagonal (x : Fin n → R) : mat d (diagonal x) = diagonal (mon d x) := by
  have h m : mon d (lin <| diagonal x) m = monomial (idx m) (mon d x m)
  rw [monomial_eq]
  simp [lin, mon, diagonal_apply, Matrix.mulVec, dotProduct, apply_ite C, mul_pow,
    Finset.prod_mul_distrib]
  ext 
  simp [mat, h, coeff_monomial, idx_inj.eq_iff, diagonal_apply]

@[simp] theorem mat_one : mat d (1 : Matrix _ (Fin n) R) = 1 := by
  rw [← diagonal_one, mat_diagonal]
  ext; simp [mon, diagonal_apply, Matrix.one_apply]
end Homog

/-- Matrix indices in a block. -/
abbrev Keys {I : Type} n (d : I → ℕ) := ∀ i, WeakComposition n <| d i

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)
def blockMon (x : I → Fin n → R) (m : Keys n d)  := ∏ i, ∏ j, x i j ^ (m i).val j

variable [DecidableEq I]
/-- Finite Kronecker product of the substitution matrices. -/
def rep : (I → GL (Fin n) R) →* GL (Keys n d) R :=
  MonoidHom.toHomUnits {
    toFun := fun G => Matrix.of fun m l => ∏ i, Homog.mat _ (G i).val (m i) (l i)
    map_one' := by
      ext
      simp [Matrix.one_apply, Fintype.prod_ite_zero,  funext_iff]
    map_mul' := by
      intro G H
      ext 
      simp only [Pi.mul_apply, Units.val_mul, Matrix.of_apply, Homog.mat_mul,
        Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib] }

theorem rep_apply m l : rep d G m l = ∏ i, Homog.mat _ (G i).val (m i) (l i) := rfl
theorem rep_action x :
    (rep d G).val *ᵥ blockMon d x = blockMon d fun i => (G i).val *ᵥ x i := by
  funext m
  change _ = ∏ i, Homog.mon ..
  simp_rw [← Homog.action]
  simp only [Matrix.mulVec, dotProduct, rep_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib, Homog.mon, blockMon]
end

open Matrix Real
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}
section
open Finset
open scoped Classical
/-! ## Coefficient extraction using a binary tree of interpolation nodes -/

def Spread (v : AbsoluteValue K ℝ) (q : ℝ) (s : Finset K)  :=
  ∀ x ∈ s, q ≤ ∏ y ∈ s.erase x, v (x-y)
theorem Spread.union {q } {s t }
    (hs : Spread v q s) (ht : Spread v q t) (h : Disjoint s t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, v (x-y) = 1) : Spread v q <| s ∪ t := by
  intro x hx
  rw [erase_union_distrib, prod_union <| h.mono (erase_subset ..) <| erase_subset ..]
  rcases mem_union.mp hx with hx | hx
  rw [prod_eq_one  fun y hy => hd x hx y <| mem_of_mem_erase hy, mul_one]
  exact hs x hx
  have e y (hy : y ∈ s.erase x) : v (x-y) = 1
  rw [← neg_sub y, v.map_neg, hd y (mem_of_mem_erase hy) x hx]
  simpa only [prod_eq_one e, one_mul] using ht x hx

theorem tighten (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ } (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) {d }
    (hn : ∃ s , #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s)
    {z } (hz : z ∈ S) {m } (hm : d+d ≤ m) :
    ∃ t , #t = d+1 ∧ (∀ x ∈ t, x ∈ S) ∧ Spread v (v ϖ ^ m) t ∧
      ∀ x ∈ t, v (x-z) < 1 := by
  obtain ⟨s,hsd,hsm,hsp⟩ := hn
  let e : K ↪ K := ⟨fun x => z + ϖ*x, fun _ _ h =>
    mul_left_cancel₀ (v.pos_iff.mp hp) <| add_left_cancel h⟩
  refine ⟨s.map e, by rw [card_map, hsd], ?_, ?_, ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact S.add_mem hz <| S.mul_mem hϖ <| hsm x hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have ee t : v (e x - e t) = v ϖ * v (x - t)
  rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
  rw [← map_erase, prod_map]
  simp_rw [ee]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd, Nat.add_sub_cancel]
  apply (pow_le_pow_of_le_one hp.le hl.le hm).trans
  simpa [pow_add] using mul_le_mul_of_nonneg_left (hsp x hx) <| pow_nonneg hp.le _
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change v (z + ϖ*x - z) < 1
  simp
  exact (mul_le_of_le_one_right hp.le <| hs x <| hsm x hx).trans_lt hl

theorem norm_one (hv : IsNonarchimedean v) {x } (h : v (x-1) < 1) : v x = 1 := by
  simpa using hv.add_eq_right_of_lt (AbsoluteValue.map_neg _)
    (a := x-1) (b := 1) <| by simpa 

theorem tree (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ } (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) d :
    ∃ s , #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    use {0}
    simp [Spread]
    obtain ⟨s₁, hc₁, hm₁, hp₁, hn₁⟩ :=
      tighten hs hϖ hp hl (ih (d/2) <| by omega) S.one_mem (m := d) <| by omega
    obtain ⟨s₀, hc₀, hm₀, hp₀, hn₀⟩ :=
      tighten hs hϖ hp hl (ih ((d-1)/2) <| by omega) S.zero_mem (m := d) <| by omega
    simp at hn₀
    have hx x h := norm_one hv <| hn₁ x h
    have dis  := disjoint_left.mpr fun x h k => (hn₀ x k).ne <| hx x h
    refine ⟨_, ?_, ?_, hp₁.union hp₀ dis ?_⟩
    rw [card_union_of_disjoint dis]; omega
    exact fun x h => (mem_union.mp h).elim (hm₁ x) <| hm₀ x
    intro x h y k
    rw [sub_eq_add_neg, hv.add_eq_left_of_lt <| AbsoluteValue.map_neg _, hx x h]
    rw [v.map_neg, hx x h]; exact hn₀ y k

open Polynomial in
theorem extract1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a } (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : ℕ) :
    ∃ (s : Finset K) (w : s → K),
      (∀ x : s, (x : K) ∈ S) ∧
      (∀ x, v (w x) ≤ exp (a*d)) ∧
      ∀ m ≤ d, ∑ x : s, x^m * w x = if m = d then 1 else 0 := by
  obtain ⟨ϖ,hϖ,e⟩ := hu
  have hp  := e.symm ▸ exp_pos _
  obtain ⟨s,hc,hm,hsp⟩ := tree hv hs hϖ hp (by simpa [e] ) d
  use s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹, fun x => hm _ x.property
  constructor
  intro x
  rw [map_inv₀, map_prod, ← one_div]
  apply (one_div_le_one_div_of_le (pow_pos hp _) <| hsp _ x.property).trans
  simpa  [e, ← exp_nat_mul,  exp_neg] using (congrArg exp <| by ring).le
  intro m hmd
  have := Lagrange.coeff_eq_sum Function.injective_id.injOn (by
    rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hmd : (X^m).degree < #s)
  rw [← sum_attach] at this
  simpa only [eval_pow, eval_X, id_eq, div_eq_mul_inv, hc, Nat.add_sub_cancel, coeff_X_pow,
    eq_comm , attach_eq_univ] 

/-- Top coefficient on one variable, after an affine substitution. -/
lemma affine {R : Type} [CommRing R] (φ : K →+* R) {s : Finset K} {w : s → K} {d }
    (hw : ∀ m ≤ d, ∑ x : s, x^m * w x = if m = d then 1 else 0)
    P Q k (hk : k ≤ d) :
    ∑ x , φ (w x) * (P + φ x*Q)^k = if k = d then Q^k else 0 := by
  simp_rw [add_comm P, add_pow, mul_sum]
  rw [sum_comm]
  have aux i (hi : i ∈ range (k+1)) :
      ∑ x , φ (w x) * ((φ x * Q)^i * P^(k-i) * k.choose i) =
        (if i = d then 1 else 0) * (Q^i * P^(k-i) * k.choose i)
  have e := congrArg φ <| hw i <| (Nat.lt_succ_iff.mp <| mem_range.mp hi).trans hk
  rw [map_sum, apply_ite φ, map_zero, map_one] at e
  rw [← e, sum_mul]
  apply sum_congr rfl
  intro _ _
  simp; ring
  rw [sum_congr rfl aux]
  rcases hk.eq_or_lt with rfl | h
  simp
  simp [h.ne, not_le.mpr h]

/-- Extract a chosen top multi-index, including constant terms in the factors. -/
lemma extract (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a } (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) {d } (m : WeakComposition n d) :
    ∃ (s : Fin n → Finset K) (w : (∀ i, s i) → K),
      (∀ (x : ∀ i, s i) i, (x i : K) ∈ S) ∧ (∀ x, v (w x) ≤ exp (a*d)) ∧
      ∀ {R : Type} [CommRing R] (φ : K →+* R) (P : Fin n → R) Q l,
        ∑ x , φ (w x) * ∏ i, (P i + φ (x i)*Q)^ l.val i =
          if l = m then Q^d else 0 := by
  choose s w hx hw he using fun i => extract1 hv hs ha hu _
  use s, fun x => ∏ i, w i (x i), fun x i => hx ..
  constructor
  intro 
  rw [map_prod, ← WeakComposition.sum_val m, mul_sum, exp_sum]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) fun _ _ => hw ..
  intro R _ φ P Q l
  simp_rw [map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i x => φ (w i x) * (P i + φ x*Q)^ l.val i]
  split
  subst l
  simp_rw [affine φ (he _) _ _ _ le_rfl, ite_true, prod_pow_eq_pow_sum, m.property]
  rename_i h
  obtain ⟨i,hi⟩ : ∃ i, l.val i < m.val i
  by_contra! hh
  exact h <| Subtype.ext <| le_antisymm
    (fun i => ((sum_eq_sum_iff_of_le fun i _ => hh i).mp (m.2.trans l.2.symm)
      i <| mem_univ i).ge) hh
  exact prod_eq_zero (mem_univ i) <| (affine φ (he i) _ _ _ hi.le).trans <| ite_eq_right hi.ne

/-! ## The multinomial loss -/

variable {p : ℕ}
theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m } (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one (map_zero_le ..) <| map_one v).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have small (a : ℤ) {b } (hb : v b < 1) : v (a*b) < 1
  simp
  exact (mul_le_of_le_one_left (v.nonneg _)
    <| hv.apply_intCast_le_one (map_zero_le ..) (map_one v) v.map_neg).trans_lt hb
  have := (hv ..).trans_lt <| max_lt (small x hp) <| small y hm
  simp [by simpa using congrArg (Int.cast (R := K)) e] at this

theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ padicValNat p m := by
  have : Fact p.Prime := .mk hp
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul (left_ne_zero_of_mul hm) <| right_ne_zero_of_mul hm,
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl <| hp.coprime_iff_not_dvd.mpr hk, mul_one]

def defect (p m : ℕ)  := (m:ℝ) / (p-1) - padicValNat p m.factorial
theorem defect_nonneg (hp : p.Prime) m : 0 ≤ defect p m := by
  have : Fact p.Prime := .mk hp
  rw [defect, sub_nonneg, le_div_iff₀' <| sub_pos.mpr <| by exact_mod_cast hp.one_lt, ← Nat.cast_one
    ,
    ← Nat.cast_sub hp.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial  m).trans_le <| Nat.sub_le ..

theorem defect_step (hp : p.Prime) m : defect p m ≤ defect p (m/p) + 1 := by
  have : Fact p.Prime := .mk hp
  have hm : m + 1 ≤ p * ((m/p:) + 1 : ℝ)
  exact_mod_cast (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _) |>.trans_eq <| Nat.mul_comm
    ..
  rw [defect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul, Nat.cast_add, defect]
  have := sub_pos.mpr (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
  field_simp
  linarith

theorem defect_le_nat (hp : p.Prime) (m s : ℕ) : defect p m ≤ s + m/(s+1) := by
  have h : (2:ℝ) ≤ p
  exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa   using
      show defect .. ≤ m from
        (sub_le_self _ <| by positivity).trans <| div_le_self (by positivity) <| by linarith
  | succ s ih =>
    refine (defect_step hp m).trans <| (add_le_add_left (ih _) 1).trans ?_
    rw [Nat.cast_succ, add_right_comm, add_le_add_iff_left,
      div_le_div_iff₀ (by positivity) <| by positivity]
    apply le_trans _ <| mul_le_mul_of_nonneg_right (by
      exact_mod_cast (Nat.mul_le_mul_left _ hp.two_le).trans <| Nat.div_mul_le_self .. :
        ((m/p:):ℝ)*2 ≤ m) <| by positivity
    rw [mul_assoc]
    gcongr
    linarith

theorem defect_le (hp : p.Prime) m {t } (ht : 0 < t) : defect p m ≤ t + m/t :=
  (defect_le_nat hp ..).trans <| add_le_add (Nat.floor_le ht.le)
    <| div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le

theorem vp_multinomial_le (hp : p.Prime) {ι : Type} s (f : ι → ℕ)
    {t } (ht : 0 < t) :
    padicValNat p (Nat.multinomial s f) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) <| Nat.multinomial_spec s f
  have hne i (_ : i ∈ s) := Nat.factorial_ne_zero <| f i
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp  [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p _ := by
      simp  [defect, sum_sub_distrib, ← sum_div]
      have := defect_nonneg hp <| ∑ i ∈ s, f i
      rw [defect, Nat.cast_sum] at this
      linarith  
    _ ≤ _ := by
      simpa [sum_add_distrib,  sum_div]
        using sum_le_sum  fun i _ => defect_le hp _ ht

theorem av_multinomial [CharZero K] (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} s (f : ι → ℕ) {t } (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos <| Nat.cast_ne_zero.mpr hp.ne_zero
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  simpa  [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr <| mul_le_mul_of_nonpos_right
    (vp_multinomial_le hp s f ht) <| log_nonpos hvp.le hl.le
end

/-- Tuples of isometries with entries in the stage ring. -/
def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K)  :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S
abbrev Mixers v S I n :=
  {G : I → GL (Fin n) K // Mixes v S G}
theorem mat_mem A (ha : ∀ a b, A a b ∈ S)
    d (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix _ _ S := of fun i j => ⟨_, ha i j⟩
  change Homog.mat d (B.map S.subtype) .. ∈ S
  rw [← Homog.mat_map]
  exact (Homog.mat d B ..).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K) (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    d (G : I → GL (Fin n) K) (hg : ∀ i, Iso v <| G i) : Iso v <| rep d G := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1
  intro a b
  rw [← ho]
  exact O.prod_mem fun i _ => mat_mem _ (fun p q => (ho _).mpr <| hh ..) ..
  use h G fun i => (hg i).1, h _ fun i => (hg i).2

/-! ## Rank-one perturbations and matrix units -/

section
open Finset MvPolynomial
theorem isometry (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ } (hπ : ϖ ∈ S) (hp : v ϖ < 1) {x y } (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    ∃ U : GL (Fin n) K, Iso v U ∧ (∀ i j, U i j ∈ S) ∧ U.val = 1 + vecMulVec x (ϖ • y) := by
  obtain ⟨U,hi,he⟩ := iso_rank_one hv x (ϖ • y) (fun i => hs _ <| hx i)
    (fun i => hs _ <| mul_mem hπ <| hy i) <| by
      apply norm_one hv
      simp
      exact (mul_le_of_le_one_right (v.nonneg _) <| hs _ <| S.sum_mem
        fun i _ => S.mul_mem (hy i) <| hx i).trans_lt hp
  refine ⟨U, hi, fun i j => ?_, he⟩
  rw [he, Matrix.add_apply, Matrix.one_apply]
  apply add_mem _ <| mul_mem (hx i) <| mul_mem hπ <| hy j
  split <;> simp

lemma rank1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a } (ha : 0 < a) {ϖ } (hπ : ϖ ∈ S) (hp : v ϖ = exp (-a))
    {d } (m l : WeakComposition n d) :
    ∃ (T : Type) (_ : Fintype T) (w : T → K) (G : T → GL _ K),
      (∀ t, Iso v (G t) ∧ ∀ i j, G t i j ∈ S) ∧ (∀ t, v (w t) ≤ exp (2*a*d)) ∧
      ∀ i j, ∑ t, w t * Homog.mat d (G t).val i j =
        if (i,j) = (m,l) then ϖ^d * ↑(Nat.multinomial univ l.val) else 0 := by
  obtain ⟨s,w,hx,hw,ex⟩ := extract hv hs ha ⟨_,hπ,hp⟩ m
  obtain ⟨u,b,hy,hb,ey⟩ := extract hv hs ha ⟨_,hπ,hp⟩ l
  let Y := ∀ j, u j
  choose G hI hS he using fun y x => isometry hv hs hπ (by simpa [hp] ) (hx x) <| hy y
  refine ⟨Y × ∀ j, s j, inferInstance, fun z => b z.1 * w z.2, fun z => G z.1 z.2,
    fun z => ⟨hI .., hS _ _⟩, ?_, fun i j => ?_⟩
  intro 
  rw [map_mul, two_mul, add_mul, exp_add]
  exact mul_le_mul (hb _) (hw _) (v.nonneg _) (exp_pos _).le
  let Q (y : Y)  := C ϖ * ∑ j, (y j : K) • X j
  have lin y x i : Homog.lin (G y x).val i = X i + C (x i : K) * Q y
  simp [Homog.lin, he, vecMulVec_apply, Matrix.mulVec, dotProduct, Q,
    Matrix.one_apply, add_mul, ite_mul, sum_add_distrib, smul_eq_C_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm]
  have xsum y :=
    congrArg (fun p  => p.coeff <| Homog.idx j) <| ex C X (Q y) i
  simp only [coeff_sum, coeff_C_mul] at xsum
  rw [Fintype.sum_prod_type]
  simp_rw [Homog.mat, Homog.mon, lin, mul_assoc .., ← Finset.mul_sum]
  trans 
  exact sum_congr rfl fun y _ => congrArg _ <| xsum y
  by_cases h : i = m
  subst i
  have ysum := ey (RingHom.id K) 0 1 j
  simp only [RingHom.id_apply, Pi.zero_apply, zero_add, mul_one, one_pow] at ysum
  simp only [ite_true, Q, mul_pow, ← map_pow, coeff_C_mul,
    coeff_linearCombination_X_pow_of_fintype,
    (by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact j.property : (Homog.idx j).sum (fun _ m => m) =
      d), Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Homog.idx_apply, ← Finsupp.multinomial_of_support_subset <| Finset.subset_univ _]
  simp_rw [mul_left_comm <| b _, ← Finset.mul_sum]
  rw [ysum]
  by_cases h : j = l
  subst j; simp; exact Or.inl rfl
  simp [h]
  simp [h]
  exact Finset.sum_eq_zero fun _ _ => mul_zero _
end

/-- The weighted rank-one variations on every block isolate any prescribed
matrix entry. The two auxiliary interpolation grids and one perturbation
factor give a total exponent of three times the degree. -/
theorem rep_span [Fintype I] [DecidableEq I] [CharZero K]
    (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a } (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) d
    {p : ℕ} (hp : p.Prime) (hl : v p < 1) {t } (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      <| ∑ i, (3*a*d i - (n*t + d i / t) * log (v p)) := by
  intro z b hz m l
  obtain ⟨ϖ,hπ,hp'⟩ := hu
  choose T f w G hI hw he using fun i => rank1 hv hs ha hπ hp' (m i) <| l i
  let W (x : ∀ i, T i) := ∏ i, w i (x i)
  let H (x : ∀ i, T i) : Mixers .. := ⟨fun i => G i <| x i, fun i => hI ..⟩
  let c i := ϖ^ d i * Nat.multinomial Finset.univ (l i).val
  have test r s : ∑ x, W x * rep d (H x).val r s =
      if r = m ∧ s = l then ∏ i, c i else 0
  simp only [W, H, rep_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i x => w i x * Homog.mat _ (G i x).val ..]
  simp [he, Fintype.prod_ite_zero, forall_and,  funext_iff, c]
  have bound : v (z m l * ∏ i, c i) ≤ exp (b + ∑ i, 2*a*d i)
  rw [← (by
    simp_rw [Finset.mul_sum, mul_left_comm _]
    simp [Finset.sum_comm (s := Finset.univ (α := ∀ i, T i)), ← Finset.mul_sum, test, ite_and] : ∑
      x, W x * ∑ r, ∑ s, z r s * rep d (H x).val r s = z .. * ∏ i, c i)]
  apply av_sum_le hv (exp_pos _).le
  intro x _
  rw [map_mul, mul_comm, exp_add, map_prod, exp_sum]
  apply mul_le_mul (hz _) (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
    fun _ _ => hw ..) _ (exp_pos _).le
  positivity
  let g i := -(a*d i) + (n*t + d i / t) * log (v p)
  have hg i : exp (g i) ≤ v (c i)
  rw [map_mul, map_pow, hp', ← exp_nat_mul, exp_add, mul_neg, mul_comm (d i : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
    av_multinomial hv hp hl Finset.univ (l i).val ht
  simp at bound
  rw [show ∑ i, (3*a*d i - (n*t + d i/t)*log _) = ∑ i, 2*a*d i - ∑ i, g i by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring,
    ← add_sub_assoc, exp_sub, le_div_iff₀ <| exp_pos _, exp_sum]
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    fun _ _ => hg _) <| v.nonneg _) bound
end OAI.NumberTheory.Beal.Degree
