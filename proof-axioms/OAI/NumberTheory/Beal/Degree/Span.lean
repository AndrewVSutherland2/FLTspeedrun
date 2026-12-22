module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.Combinatorics.WeakComposition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MvPolynomial.Coeff
public import OAI.NumberTheory.Beal.Degree.Tensor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Field

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

section

open Matrix

variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]

namespace Homog

variable {d : ℕ}

def idx (m : WeakComposition n d) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm m.val

@[simp] theorem idx_apply (m : WeakComposition n d) (j : Fin n) : idx m j = m.val j := rfl

theorem idx_inj : Function.Injective (idx (n := n) (d := d)) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

variable (d) (A B : Matrix (Fin n) (Fin n) R)

open MvPolynomial

/-- Evaluation on all monomials of exactly the chosen degree. -/
def mon (x : Fin n → R) (m : WeakComposition n d) : R := ∏ j, x j ^ m.val j

def lin := A.map C *ᵥ (X : Fin n → MvPolynomial (Fin n) R)

/-- The homogeneous substitution matrix, with rows indexed by output monomials.
Use ordinary monomials throughout, including in positive characteristic. -/
def mat : Matrix (WeakComposition n d) (WeakComposition n d) R :=
  .of fun m l => (mon d (lin A) m).coeff (idx l)

private theorem expansion (m : WeakComposition n d) :
    mon d (lin A) m = ∑ l, monomial (idx l) (mat d A m l) := by
  have hom : (mon d (lin A) m).IsHomogeneous d := by
    refine Eq.mp (congrArg (mon d (lin A) m).IsHomogeneous m.property) ?_
    refine IsHomogeneous.prod _ _ m.val (fun i _ => ?_)
    have hi : (lin A i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..)
    simpa only [one_mul] using hi.pow (m.val i)
  ext k
  by_cases e : k.degree = d
  · rw [Finsupp.degree_eq_sum] at e
    let l : WeakComposition n d := ⟨k,e⟩
    rw [show k = idx l by ext; rfl]
    simp [coeff_monomial, idx_inj.eq_iff, mat]
  · have ne l : idx (d := d) (n := n) l ≠ k := by
      rintro rfl
      exact e (by rw [Finsupp.degree_eq_sum]; exact l.property)
    simp [ne, coeff_monomial, hom.coeff_eq_zero e]

private theorem eval_mat (φ : R →+* S) (x : Fin n → S) (m : WeakComposition n d) :
    mon d (A.map φ *ᵥ x) m = ∑ l, φ (mat d A m l) * mon d x l := by
  have h := congrArg (eval₂Hom φ x) (expansion d A m)
  rw [map_sum] at h
  simp only [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), idx_apply] at h
  simpa [mon, lin, Matrix.mulVec, dotProduct] using h

theorem mat_mul : mat d (A*B) = mat d A * mat d B := by
  ext m l
  have e : lin (A * B) = A.map C *ᵥ lin B := by simp [lin, Matrix.map_mul]
  rw [mat, Matrix.of_apply, e, eval_mat, coeff_sum, Matrix.mul_apply]
  simp only [coeff_C_mul]
  rfl

theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  ext m l
  simp [mat, ← coeff_map, mon, lin, Matrix.mulVec, dotProduct]

theorem action (x : Fin n → R) : mat d A *ᵥ mon d x = mon d (A *ᵥ x) :=
  funext fun m => (eval_mat d A (RingHom.id R) x m).symm

theorem mat_diagonal (x : Fin n → R) : mat d (diagonal x) = diagonal (mon d x) := by
  have h (m : WeakComposition n d) : mon d (lin (diagonal x)) m = monomial (idx m) (mon d x m) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [lin, mon, diagonal_apply, Matrix.mulVec, dotProduct, apply_ite C, mul_pow,
      Finset.prod_mul_distrib]
  ext a b
  simp [mat, h, coeff_monomial, idx_inj.eq_iff, diagonal_apply]

@[simp] theorem mat_one : mat d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← diagonal_one, mat_diagonal]
  ext; simp [mon, diagonal_apply, Matrix.one_apply]

end Homog

/-- Matrix indices in a block. -/
abbrev Keys {I : Type} (n : ℕ) (d : I → ℕ) := ∀ i, WeakComposition n (d i)

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)

def blockMon (x : I → Fin n → R) (m : Keys n d) : R := ∏ i, ∏ j, x i j ^ (m i).val j

variable [DecidableEq I]

/-- Finite Kronecker product of the substitution matrices. -/
def rep : (I → GL (Fin n) R) →* GL (Keys n d) R :=
  MonoidHom.toHomUnits {
    toFun := fun G => Matrix.of fun m l => ∏ i, Homog.mat (d i) (G i).val (m i) (l i)
    map_one' := by
      ext
      simp [Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff]
    map_mul' := by
      intro G H
      ext m l
      simp only [Pi.mul_apply, Units.val_mul, Matrix.of_apply, Homog.mat_mul,
        Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib] }

theorem rep_apply (m l : Keys n d) : rep d G m l = ∏ i, Homog.mat (d i) (G i).val (m i) (l i) := rfl

theorem rep_action (x : I → Fin n → R) :
    (rep d G).val *ᵥ blockMon d x = blockMon d (fun i => (G i).val *ᵥ x i) := by
  funext m
  change _ = ∏ i, Homog.mon (d i) ((G i).val *ᵥ x i) (m i)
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

private def Spread (v : AbsoluteValue K ℝ) (q : ℝ) (s : Finset K) : Prop :=
  ∀ x ∈ s, q ≤ ∏ y ∈ s.erase x, v (x-y)

private theorem Spread.union {q : ℝ} {s t : Finset K}
    (hs : Spread v q s) (ht : Spread v q t) (h : Disjoint s t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, v (x-y) = 1) : Spread v q (s ∪ t) := by
  intro x hx
  rw [erase_union_distrib, prod_union (h.mono (erase_subset _ _) (erase_subset _ _))]
  rcases mem_union.mp hx with hx | hx
  · rw [prod_eq_one (s := t.erase x) fun y hy => hd x hx y (mem_of_mem_erase hy), mul_one]
    exact hs x hx
  · have e (y) (hy : y ∈ s.erase x) : v (x-y) = 1 := by
      rw [← neg_sub y, v.map_neg, hd y (mem_of_mem_erase hy) x hx]
    simpa only [prod_eq_one e, one_mul] using ht x hx

private theorem tighten (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) {d : ℕ}
    (hn : ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s)
    {z : K} (hz : z ∈ S) {m : ℕ} (hm : d+d ≤ m) :
    ∃ t : Finset K, #t = d+1 ∧ (∀ x ∈ t, x ∈ S) ∧ Spread v (v ϖ ^ m) t ∧
      ∀ x ∈ t, v (x-z) < 1 := by
  refine hn.elim fun s nodes => ?_
  have hsd := nodes.1
  have hsm := nodes.2.1
  have hsp := nodes.2.2
  let e : K ↪ K := ⟨fun x => z + ϖ*x, fun _ _ h =>
    mul_left_cancel₀ (v.pos_iff.mp hp) (add_left_cancel h)⟩
  -- Work on the original nodes throughout. The embedding rescales each difference by ϖ.
  refine ⟨s.map e, by rw [card_map, hsd], ?_, ?_, ?_⟩
  · rw [forall_mem_map]
    intro x hx
    exact S.add_mem hz (S.mul_mem hϖ (hsm x hx))
  · rw [Spread, forall_mem_map]
    intro x hx
    have ee t : v (e x - e t) = v ϖ * v (x - t) := by
      rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
    rw [← map_erase, prod_map]
    simp_rw [ee]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd, Nat.add_sub_cancel]
    apply (pow_le_pow_of_le_one hp.le hl.le hm).trans
    simpa [pow_add] using mul_le_mul_of_nonneg_left (hsp x hx) (pow_nonneg hp.le _)
  · rw [forall_mem_map]
    intro x hx
    change v (z + ϖ*x - z) < 1
    rw [add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_right hp.le (hs x (hsm x hx))).trans_lt hl

private theorem norm_one (hv : IsNonarchimedean v) {x : K} (h : v (x-1) < 1) : v x = 1 := by
  simpa using hv.add_eq_right_of_lt (AbsoluteValue.map_neg _)
    (a := x-1) (b := (1 : K)) (by simpa using h)

private theorem tree (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) (d : ℕ) :
    ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    · exact ⟨{0}, by simp [Spread]⟩
    have smaller := Nat.div_lt_self hd (show 1 < 2 by decide)
    have halve (x : ℕ) : x / 2 + x / 2 ≤ x := by
      rw [← Nat.mul_two]
      exact Nat.div_mul_le_self x 2
    have sub := Nat.sub_le d 1
    refine (tighten hs hϖ hp hl (ih (d/2) smaller) S.one_mem (halve d)).elim fun s₁ h₁ => ?_
    refine (tighten hs hϖ hp hl (ih _ ((Nat.div_le_div_right sub).trans_lt smaller))
      S.zero_mem ((halve _).trans sub)).elim fun s₀ h₀ => ?_
    have hn₀ := h₀.2.2.2
    simp only [sub_zero] at hn₀
    have hx x (h : x ∈ s₁) := norm_one hv (h₁.2.2.2 x h)
    have dis : Disjoint s₁ s₀ := disjoint_left.mpr fun x h k => (hn₀ x k).ne (hx x h)
    refine ⟨s₁ ∪ s₀, ?_, ?_, h₁.2.2.1.union h₀.2.2.1 dis ?_⟩
    · have halves (k : ℕ) : (k+1)/2 + k/2 = k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.add_div_right k (by decide : 0 < 2), Nat.add_right_comm,
            Nat.add_comm (k/2), ih]
      rw [card_union_of_disjoint dis, h₁.1, h₀.1, ← Nat.add_assoc,
        Nat.add_right_comm (d/2) 1]
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using congrArg Nat.succ
        (congrArg Nat.succ (halves (d-1)))
    · exact fun x h => (mem_union.mp h).elim (h₁.2.1 x) (h₀.2.1 x)
    · intro x h y k
      rw [sub_eq_add_neg, hv.add_eq_left_of_lt (AbsoluteValue.map_neg _), hx x h]
      rw [v.map_neg, hx x h]; exact hn₀ y k

/-- A finite family of weighted evaluation points. Use the same data
for interpolation on vectors and for testing the resulting isometries. -/
private structure TestGrid (K V : Type) where
  Index : Type
  [finite : Fintype Index]
  weight : Index → K
  point : Index → V

attribute [instance] TestGrid.finite

/-- Divided differences of powers. -/
private theorem divided {s : Finset K} {d : ℕ} (hs : #s = d + 1) (m : ℕ) (hm : m ≤ d) :
    ∑ x ∈ s, x ^ m * (∏ y ∈ s.erase x, (x - y))⁻¹ = if m = d then 1 else 0 := by
  induction d generalizing s m with
  | zero =>
    obtain ⟨a, rfl⟩ := card_eq_one.mp hs
    obtain rfl := Nat.le_zero.mp hm
    simp
  | succ d ih =>
    have step (n : ℕ) {a : K} (ha : a ∈ s) :
        ∑ x ∈ s, x ^ n * (x - a) * (∏ y ∈ s.erase x, (x - y))⁻¹ =
          ∑ x ∈ s.erase a, x ^ n * (∏ y ∈ (s.erase a).erase x, (x - y))⁻¹ := by
      rw [← sum_erase _ (a := a) (by rw [sub_self, mul_zero, zero_mul])]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hxa, hx⟩ := mem_erase.mp hx
      rw [erase_right_comm, ← mul_prod_erase (s.erase x) _ (mem_erase.mpr ⟨hxa.symm, ha⟩),
        mul_inv, mul_assoc, mul_inv_cancel_left₀ (sub_ne_zero.mpr hxa)]
    have card {a : K} (ha : a ∈ s) : #(s.erase a) = d + 1 := by
      rw [card_erase_of_mem ha, hs, Nat.add_sub_cancel]
    have h0 : ∑ x ∈ s, x ^ 0 * (∏ y ∈ s.erase x, (x - y))⁻¹ = 0 := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp ((Nat.succ_lt_succ d.succ_pos).trans_eq hs.symm)
      have := (step 0 ha).trans ((ih (card ha) 0 d.zero_le).trans
        ((ih (card hb) 0 d.zero_le).symm.trans (step 0 hb).symm))
      rw [← sub_eq_zero, ← sum_sub_distrib] at this
      refine (mul_eq_zero.mp (Eq.trans ?_ this)).resolve_left (sub_ne_zero.mpr hab.symm)
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    induction m with
    | zero => rw [h0, ite_eq_right d.succ_ne_zero.symm]
    | succ m ihm =>
      obtain ⟨a, ha⟩ := card_pos.mp ((d + 1).succ_pos.trans_eq hs.symm)
      have hm' := Nat.succ_le_succ_iff.mp hm
      have h1 := step m ha
      have h2 := ihm (Nat.le_of_succ_le hm)
      rw [ite_eq_right (Nat.lt_succ_of_le hm').ne] at h2
      rw [ih (card ha) m hm'] at h1
      simp only [Nat.succ_inj]
      rw [← h1, ← sub_zero (∑ x ∈ s, _), ← mul_zero a, ← h2, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring

private theorem extract1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : ℕ) :
    ∃ g : TestGrid K K, (∀ x, g.point x ∈ S) ∧
      (∀ x, v (g.weight x) ≤ exp (a*d)) ∧
      ∀ m ≤ d, ∑ x, g.point x ^ m * g.weight x = if m = d then 1 else 0 := by
  refine hu.elim fun ϖ unit => ?_
  have hϖ := unit.1
  have e := unit.2
  have hp : 0 < v ϖ := e.symm ▸ exp_pos _
  have hl : v ϖ < 1 := by simpa [e] using ha
  refine (tree hv hs hϖ hp hl d).elim fun s nodes => ?_
  have hc := nodes.1
  have hm := nodes.2.1
  have hsp := nodes.2.2
  refine ⟨⟨s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹, Subtype.val⟩,
    fun x => hm _ x.property, ?_, ?_⟩
  · intro x
    dsimp only
    rw [map_inv₀, map_prod, ← one_div]
    apply (one_div_le_one_div_of_le (pow_pos hp _) (hsp _ x.property)).trans
    rw [e, ← exp_nat_mul, one_div, ← exp_neg, mul_neg, neg_neg, mul_comm]
  · intro m hmd
    exact (sum_coe_sort s fun x => x ^ m * (∏ y ∈ s.erase x, (x - y))⁻¹).trans
      (divided hc m hmd)

/-- Top coefficient on one variable, after an affine substitution. -/
private lemma affine {R : Type} [CommRing R] (φ : K →+* R) {g : TestGrid K K} {d : ℕ}
    (hw : ∀ m ≤ d, ∑ x, (g.point x)^m * g.weight x = if m = d then 1 else 0)
    (P Q : R) (k : ℕ) (hk : k ≤ d) :
    ∑ x, φ (g.weight x) * (P + φ (g.point x)*Q)^k = if k = d then Q^k else 0 := by
  simp_rw [add_comm P, add_pow, mul_sum]
  rw [sum_comm]
  have aux (i : ℕ) (hi : i ∈ range (k+1)) :
      ∑ x, φ (g.weight x) * ((φ (g.point x) * Q)^i * P^(k-i) * k.choose i) =
        (if i = d then 1 else 0) * (Q^i * P^(k-i) * k.choose i) := by
    have e := congrArg φ (hw i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hk))
    rw [map_sum, apply_ite φ, map_zero, map_one] at e
    rw [← e, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [map_mul, map_pow, mul_pow, mul_comm _ (φ (g.weight x))]
    simp only [mul_assoc]
  rw [sum_congr rfl aux]
  rcases hk.eq_or_lt with rfl | h
  · simp
  · simp [h.ne, not_le.mpr h]

/-- Extract a chosen top multi-index, including constant terms in the factors. -/
private lemma extract (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) {d : ℕ} (m : WeakComposition n d) :
    ∃ g : TestGrid K (Fin n → K),
      (∀ x i, g.point x i ∈ S) ∧ (∀ x, v (g.weight x) ≤ exp (a*d)) ∧
      ∀ {R : Type} [CommRing R] (φ : K →+* R) (P : Fin n → R) (Q : R) (l : WeakComposition n d),
        ∑ x, φ (g.weight x) * (∏ i, (P i + φ (g.point x i)*Q)^(l.val i)) =
          if l = m then Q^d else 0 := by
  choose g grid using fun i => extract1 hv hs ha hu (m.val i)
  refine ⟨⟨∀ i, (g i).Index, fun x => ∏ i, (g i).weight (x i), fun x i => (g i).point (x i)⟩,
    fun x i => (grid i).1 _, fun x => ?_, ?_⟩
  · change v (∏ i, (g i).weight (x i)) ≤ _
    rw [map_prod, ← WeakComposition.sum_val m, mul_sum, exp_sum]
    exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => (grid i).2.1 _)
  intro R _ φ P Q l
  dsimp only
  simp_rw [map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x =>
    φ ((g i).weight x) * (P i + φ ((g i).point x)*Q)^(l.val i))]
  split
  · subst l
    simp_rw [affine φ ((grid _).2.2) _ _ _ le_rfl, ite_true, prod_pow_eq_pow_sum, m.property]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, l.val i < m.val i := by
      by_contra! hh
      exact h (Subtype.ext (le_antisymm
        (fun i => ((sum_eq_sum_iff_of_le (fun i _ => hh i)).mp (m.2.trans l.2.symm)
          i (mem_univ i)).ge) hh))
    exact prod_eq_zero (mem_univ i)
      ((affine φ ((grid i).2.2) _ _ _ hi.le).trans (ite_eq_right hi.ne))

/-! ## The multinomial loss -/

variable {p : ℕ}

private theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m : ℕ} (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have e' : (x:K) * p + y * m = 1 := by simpa using congrArg (Int.cast (R := K)) e
  have small (a : ℤ) {b : K} (hb : v b < 1) : v ((a:K)*b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _)
      (hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg)).trans_lt hb
  have := (hv _ _).trans_lt (max_lt (small x hp) (small y hm))
  simp [e'] at this

private theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ padicValNat p m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl (hp.coprime_iff_not_dvd.mpr hk), mul_one]

private def defect (p m : ℕ) : ℝ := (m:ℝ) / (p-1) - padicValNat p m.factorial

-- Legendre's formula makes the cost of dropping one base-p digit at most one.
private theorem defect_eq (hp : p.Prime) (m : ℕ) :
    defect p m = ((p.digits m).sum : ℝ) / (p-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [defect, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← sub_div,
    div_eq_iff (sub_pos.mpr h).ne', mul_comm, ← Nat.cast_one (R := ℝ),
    ← Nat.cast_sub hp.one_lt.le, ← Nat.cast_sub (Nat.digit_sum_le p m)]
  exact_mod_cast (sub_one_mul_padicValNat_factorial (p := p) m).symm

private theorem defect_step (hp : p.Prime) (m : ℕ) : defect p m ≤ defect p (m/p) + 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  obtain rfl | hm := eq_or_ne m 0
  · simp
  rw [defect_eq hp, defect_eq hp, Nat.digits_eq_cons_digits_div hp.one_lt hm,
    List.sum_cons, Nat.cast_add, add_div, add_comm]
  gcongr
  rw [div_le_one (sub_pos.mpr h), le_sub_iff_add_le]
  exact_mod_cast Nat.mod_lt m hp.pos

private theorem defect_le_nat (hp : p.Prime) (m s : ℕ) : defect p m ≤ s + (m:ℝ)/(s+1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, div_one] using
      (show defect p m ≤ m from
        (sub_le_self _ (by positivity)).trans
          (div_le_self (by positivity) (le_sub_iff_add_le.mpr (one_add_one_eq_two.le.trans h))))
  | succ s ih =>
    have hm : ((m/p:ℕ):ℝ)*2 ≤ m := by
      exact_mod_cast (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
    refine (defect_step hp m).trans ((add_le_add_left (ih (m/p)) 1).trans ?_)
    rw [Nat.cast_succ, add_right_comm, add_le_add_iff_left,
      div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [mul_assoc, two_mul]
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private theorem defect_le (hp : p.Prime) (m : ℕ) {t : ℝ} (ht : 0 < t) : defect p m ≤ t + (m:ℝ)/t :=
  (defect_le_nat hp m ⌊t⌋₊).trans (add_le_add (Nat.floor_le ht.le)
    (div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le))

private theorem vp_multinomial_le (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    (padicValNat p (Nat.multinomial s f):ℝ) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) (Nat.multinomial_spec s f)
  have hne (i) (_ : i ∈ s) := Nat.factorial_ne_zero (f i)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp only [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p (f i) := by
      simp only [defect, sum_sub_distrib, ← sum_div]
      have : 0 ≤ defect p (∑ i ∈ s, f i) := by
        rw [defect_eq hp]
        exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
      rw [defect, Nat.cast_sum] at this
      rw [le_sub_iff_add_le, add_comm, e']
      exact sub_nonneg.mp this
    _ ≤ _ := by
      simpa [sum_add_distrib, ← sum_div]
        using sum_le_sum (s := s) (fun i _ => defect_le hp (f i) ht)

private theorem av_multinomial [CharZero K] (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} (s : Finset ι) (f : ι → ℕ) {t : ℝ} (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  have := mul_le_mul_of_nonpos_right (vp_multinomial_le hp s f ht) (log_nonpos hvp.le hl.le)
  simpa only [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr this

end

/-- Tuples of isometries with entries in the stage ring. -/
def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K) : Prop :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S

abbrev Mixers (v : AbsoluteValue K ℝ) (S : Subring K) (I : Type) (n : ℕ) :=
  {G : I → GL (Fin n) K // Mixes v S G}

private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K) (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) : Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  exact ⟨h G (fun i => (hg i).1), h _ (fun i => (hg i).2)⟩

/-! ## Rank-one perturbations and matrix units -/

section
open Finset MvPolynomial

private theorem isometry (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hπ : ϖ ∈ S) (hp : v ϖ < 1) {x y : Fin n → K} (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    ∃ U : GL (Fin n) K, Iso v U ∧ (∀ i j, U i j ∈ S) ∧ U.val = 1 + vecMulVec x (ϖ • y) := by
  obtain ⟨U,hi,he⟩ := iso_rank_one hv x (ϖ • y) (fun i => hs _ (hx i))
    (fun i => hs _ (mul_mem hπ (hy i))) (by
      rw [smul_dotProduct, smul_eq_mul]
      apply norm_one hv
      rw [add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) (hs _ (S.sum_mem
        (fun i _ => S.mul_mem (hy i) (hx i))))).trans_lt hp)
  refine ⟨U, hi, fun i j => ?_, he⟩
  rw [he, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply]
  exact add_mem (by split <;> simp) (mul_mem (hx i) (mul_mem hπ (hy j)))

/-- The multinomial theorem for a linear form, with the factorials cleared. -/
private lemma factorial_coeff (y : Fin n → K) (d : ℕ) (s : Fin n →₀ ℕ) (hs : ∑ i, s i = d) :
    (∏ i, ((s i).factorial : K)) * ((∑ i, y i • X i) ^ d).coeff s =
      d.factorial * ∏ i, y i ^ s i := by
  induction d generalizing s with
  | zero =>
    obtain rfl : s = 0 := Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
    simp
  | succ d ih =>
    have step (i : Fin n) : (∏ i, ((s i).factorial : K)) *
        ((∑ i, y i • X i) ^ d * (y i • X i)).coeff s = s i * (d.factorial * ∏ i, y i ^ s i) := by
      rw [mul_smul_comm, coeff_smul, coeff_mul_X', smul_eq_mul]
      split_ifs with h
      · obtain ⟨t, rfl⟩ : ∃ t, s = t + Finsupp.single i 1 :=
          ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
            (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)))).symm⟩
        have ht : ∑ j, t j = d := by
          simpa [Finset.sum_add_distrib, Finsupp.single_apply] using hs
        have h1 (j) : ((t + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial =
            (if i = j then t j + 1 else 1) * (t j).factorial := by
          by_cases h : i = j <;> simp [h, Nat.factorial_succ]
        have h2 (j) : y j ^ (t + Finsupp.single i 1 : Fin n →₀ ℕ) j =
            (if i = j then y j else 1) * y j ^ t j := by
          by_cases h : i = j <;> simp [h, pow_succ']
        simp only [h1, h2, Nat.cast_mul, Finset.prod_mul_distrib, add_tsub_cancel_right,
          Nat.cast_ite, Nat.cast_one, Finset.prod_ite_eq, Finset.mem_univ, ite_true]
        have := ih t ht
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        linear_combination ((t i + 1 : ℕ) : K) * y i * this
      · rw [Finsupp.notMem_support_iff.1 h, mul_zero, mul_zero, Nat.cast_zero, zero_mul]
    rw [pow_succ, Finset.mul_sum, coeff_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => step i,
      ← Finset.sum_mul, ← Nat.cast_sum, hs, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- After extracting the row, the remaining column test is one multinomial
coefficient. Isolating this identity keeps the interpolation grids out of it. -/
private lemma power_coeff [CharZero K] {d : ℕ} (j : WeakComposition n d) (ϖ : K) (y : Fin n → K) :
    ((C ϖ * ∑ i, y i • X i) ^ d).coeff (Homog.idx j) =
      Homog.mon d y j * (ϖ^d * (Nat.multinomial univ j.val : K)) := by
  have h := factorial_coeff y d (Homog.idx j) j.property
  have h1 : (∏ i, ((j.val i).factorial : K)) * Nat.multinomial univ j.val = d.factorial := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.multinomial_spec, j.property]
  have h0 : (∏ i, ((j.val i).factorial : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [mul_pow, ← map_pow, coeff_C_mul]
  refine mul_left_cancel₀ h0 ?_
  simp only [Homog.idx_apply] at h
  rw [mul_left_comm, h, ← h1]
  unfold Homog.mon
  ring

/-- A rank-one update acts by a common linear form on each coordinate. -/
private lemma rank_one_lin (ϖ : K) (x y : Fin n → K) (i : Fin n) :
    Homog.lin (1 + vecMulVec x (ϖ • y)) i =
      X i + C (x i) * (C ϖ * ∑ j, y j • X j) := by
  simp [Homog.lin, vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
    add_mul, ite_mul, sum_add_distrib, smul_eq_C_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

private lemma rank1 [CharZero K] (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) {ϖ : K} (hπ : ϖ ∈ S) (hp : v ϖ = exp (-a))
    {d : ℕ} (m l : WeakComposition n d) :
    ∃ g : TestGrid K (GL (Fin n) K),
      (∀ t, Iso v (g.point t) ∧ ∀ i j, g.point t i j ∈ S) ∧
      (∀ t, v (g.weight t) ≤ exp (2*a*d)) ∧
      ∀ i j, (∑ t, g.weight t * Homog.mat d (g.point t).val i j) =
        if (i,j) = (m,l) then ϖ^d * ↑(Nat.multinomial univ l.val) else 0 := by
  refine (extract hv hs ha ⟨_,hπ,hp⟩ m).elim fun rows rowGrid => ?_
  refine (extract hv hs ha ⟨_,hπ,hp⟩ l).elim fun cols colGrid => ?_
  have h0 : v ϖ < 1 := by simpa [hp] using ha
  -- Interpolate in the two vectors independently, over the row and column grids.
  choose G hG using fun y x => isometry hv hs hπ h0 (rowGrid.1 x) (colGrid.1 y)
  refine ⟨⟨cols.Index × rows.Index, fun z => cols.weight z.1 * rows.weight z.2,
    fun z => G z.1 z.2⟩, fun z => ⟨(hG ..).1, (hG _ _).2.1⟩, ?_, fun i j => ?_⟩
  · intro z
    change v (cols.weight z.1 * rows.weight z.2) ≤ _
    rw [map_mul, two_mul, add_mul, exp_add]
    exact mul_le_mul (colGrid.2.1 _) (rowGrid.2.1 _) (v.nonneg _) (exp_pos _).le
  let Q (y : cols.Index) : MvPolynomial (Fin n) K := C ϖ * ∑ z, cols.point y z • X z
  have row (y : cols.Index) : ∑ x, rows.weight x * Homog.mat d (G y x).val i j =
      (if i = m then Q y ^ d else 0).coeff (Homog.idx j) := by
    have eq := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (Homog.idx j))
      (rowGrid.2.2 C X (Q y) i)
    simp only [coeff_sum, coeff_C_mul] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun x _ => ?_
    rw [Homog.mat, of_apply, (hG y x).2.2]
    simp only [Homog.mon, rank_one_lin]
    rfl
  -- First interpolate in x to select row m. The y grid then selects column l.
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc (cols.weight _) (rows.weight _), ← Finset.mul_sum, row]
  by_cases h : i = m
  · subst i
    have ysum := colGrid.2.2 (RingHom.id K) 0 1 j
    simp only [RingHom.id_apply, Pi.zero_apply, zero_add, mul_one, one_pow] at ysum
    simp only [ite_true, Q, power_coeff, Homog.mon]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [ysum]
    by_cases h : j = l
    · subst j; simp
    · simp [h]
  · simp [h]
end

/-- The weighted rank-one variations on every block isolate any prescribed
matrix entry. The two auxiliary interpolation grids and one perturbation
factor give a total exponent of three times the degree. -/
theorem rep_span [Fintype I] [DecidableEq I] [CharZero K]
    (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : I → ℕ)
    {p : ℕ} (hp : p.Prime) (hl : v p < 1) {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (3*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  refine hu.elim fun ϖ unit => ?_
  have hπ := unit.1
  have hp' := unit.2
  -- At every index the interpolation grid supplies an isometry, a weight
  -- bound, and an exact matrix-entry test.
  choose grid hgrid using fun i => rank1 hv hs ha hπ hp' (m i) (l i)
  let T i := (grid i).Index
  let W (x : ∀ i, T i) := ∏ i, (grid i).weight (x i)
  let H (x : ∀ i, T i) : Mixers v S I n :=
    ⟨fun i => (grid i).point (x i), fun i => (hgrid i).1 _⟩
  let c i := ϖ^(d i) * (Nat.multinomial Finset.univ (l i).val : K)
  have test (r s : Keys n d) : ∑ x, W x * rep d (H x).val r s =
      if r = m ∧ s = l then ∏ i, c i else 0 := by
    simp only [W, H, rep_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x =>
      (grid i).weight x * Homog.mat (d i) ((grid i).point x).val (r i) (s i))]
    simp [fun i => (hgrid i).2.2, Fintype.prod_ite_zero, forall_and, ← funext_iff, c]
  have bound : v (z m l * ∏ i, c i) ≤ exp (b + ∑ i, 2*a*d i) := by
    have form : ∑ x, W x * (∑ r, ∑ s, z r s * rep d (H x).val r s) = z m l * ∏ i, c i := by
      simp_rw [Finset.mul_sum, mul_left_comm (W _)]
      rw [Finset.sum_comm]
      simp [Finset.sum_comm (s := Finset.univ (α := ∀ i, T i)), ← Finset.mul_sum, test, ite_and]
    rw [← form]
    refine av_sum_le hv (exp_pos _).le fun x _ => ?_
    unfold W
    rw [map_mul, mul_comm, exp_add, map_prod, exp_sum]
    exact mul_le_mul (hz (H x)) (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
      (fun i _ => (hgrid i).2.1 _)) (by positivity) (exp_pos _).le
  let g i := -(a*d i) + (n*t + d i / t) * log (v p)
  have hg i : exp (g i) ≤ v (c i) := by
    unfold c g
    rw [map_mul, map_pow, hp', ← exp_nat_mul, exp_add, mul_neg, mul_comm (d i : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  rw [map_mul, map_prod] at bound
  rw [show (∑ i, (3*a*d i - (n*t + d i/t)*log (v p))) = ∑ i, 2*a*d i - ∑ i, g i by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [← sub_sub, sub_neg_eq_add, ← add_mul, ← add_one_mul,
      show (2:ℝ) + 1 = 3 by norm_num],
    ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _), exp_sum]
  exact le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun _ _ => hg _)) (v.nonneg _)) bound

end OAI.NumberTheory.Beal.Degree
