-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT6, adapted from OpenAI.
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
/-
Compare Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer.
Case splits on swaps.

Copyright (c) 2023 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/
/-
Compare Mathlib.RingTheory.DedekindDomain.Factorization.
Induction over a product indexed by a finset.

Copyright (c) 2022 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/
-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Matrix
variable {K n : Type} [Field K]
/-- Finite sum version of the ultrametric bound. -/
theorem av_sum_le {v : AbsoluteValue ..} (hv : IsNonarchimedean v)
    {s } {f : n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  simpa
  exact (hv.apply_sum_le_sup hs).trans <| Finset.sup'_le _ _ h

variable (v : AbsoluteValue K ℝ)
section log
def sp (x : Kˣ)  := log <| v x
theorem exp_sp x : exp (sp v x) = v x := exp_log <| v.pos x.ne_zero
@[simp] theorem sp_one : sp v 1 = 0 := by simp [sp]
theorem sp_mul x y : sp v (x*y) = sp v x + sp v y := by
  apply exp_injective
  rw [exp_add, exp_sp, exp_sp, exp_sp, Units.val_mul, map_mul]

theorem sp_inv x : sp v x⁻¹ = -sp v x :=
  by
  apply eq_neg_of_add_eq_zero_left
  rw [← sp_mul, inv_mul_cancel, sp_one]
theorem sp_prod s (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = ∑ i ∈ s, sp v (d i) := by
  simpa  [sp] using log_prod fun i _ => (v.pos (d i).ne_zero).ne'

theorem sp_surjective (h : ∀ x , 0 < x → ∃ a, v a = x) : Function.Surjective <| sp v := by
  intro x
  obtain ⟨a, ha⟩ := h _ <| exp_pos x
  use Units.mk0 a <| v.pos_iff.mp <| ha.symm ▸ exp_pos x, exp_injective <| (exp_sp ..).trans ha
end log

variable [DecidableEq n] [Fintype n]
def lcd (A : GL n K)  := sp v <| GeneralLinearGroup.det A
theorem exp_lcd (A : GL n K) : exp (lcd v A) = v A.val.det := exp_sp ..
theorem lcd_mul (A B : GL n K) : lcd v (A*B) = lcd v A + lcd v B := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv (A : GL n K) : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]

/-- Left multiplication by this diagonal scales the rows. -/
def dia : (n → Kˣ) →* GL n K where
  toFun d := ⟨diagonal fun i => d i,
    diagonal fun i => ((d i)⁻¹ : ),
    by simp,
    by simp⟩
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (diagonal_mul_diagonal ..).symm

theorem dia_val (d : n → Kˣ) : (dia d).val = diagonal fun i => (d i : K) := rfl
theorem dia_mul (d : n → Kˣ) A i j : (dia d * A) i j = d i * A i j :=
  diagonal_mul ..
theorem mul_dia A (d : n → Kˣ) i j : (A * dia d) i j = A i j * d j :=
  mul_diagonal ..
theorem lcd_dia (d : n → Kˣ) : lcd v (dia d) = ∑ i, sp v (d i) := by
  apply exp_injective
  simp [exp_lcd, dia_val, det_diagonal, exp_sum, exp_sp]

/-- Bound on all entries of a GL member. -/
def Size (A : GL n K) (b : ℝ)  := ∀ i j, v (A i j) ≤ b

/-- Column Hadamard bound. -/
theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix ..)
    (b : n → ℝ) (h : ∀ i j, v (A i j) ≤ b j) : v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv <| Finset.prod_nonneg fun i _ => (v.nonneg _).trans <| h i i
  intro σ _
  simp
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => h ..

variable {v} {A B : GL n K} {a b : ℝ}
theorem Size.det_le (hA : Size v A a) (hv : IsNonarchimedean v) :
    exp (lcd v A) ≤ a ^ Fintype.card n := by
  rw [exp_lcd]
  simpa   using av_det_le v hv _ _ hA

theorem Size.mul (hA : Size v A a) (hv : IsNonarchimedean v) (hB : Size v B b) :
    Size v (A * B) <| a * b := by
  intro i j
  have ha := (v.nonneg _).trans <| hA i j
  apply av_sum_le hv <| mul_nonneg ha <| (v.nonneg _).trans <| hB i j
  intro k _
  simp
  exact mul_le_mul (hA ..) (hB ..) (v.nonneg _) ha

theorem size_one : Size v (1 : GL n K) 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

theorem size_dia (d : n → Kˣ) (h : ∀ i, sp v (d i) ≤ b) : Size v (dia d) <| exp b := by
  intro i j
  by_cases hij : i = j <;> simp [dia_val, hij, ← exp_sp, h, (exp_pos _).le]

/-- Isometry for the standard sup norm. -/
def Iso (v : AbsoluteValue K ℝ) (A : GL n K)  := Size v A 1 ∧ Size v A⁻¹ 1
theorem iso_one : Iso v (1 : GL n K) := ⟨size_one, inv_one (G := GL n K) ▸ size_one⟩
theorem Iso.inv (hA : Iso v A) : Iso v A⁻¹ := ⟨hA.2, inv_inv A ▸ hA.1⟩
theorem Iso.mul (hA : Iso v A) (hv : IsNonarchimedean v) (hB : Iso v B) : Iso v <| A * B := by
  constructor
  simpa   using hA.1.mul hv hB.1
  simpa   using hB.2.mul hv hA.2

theorem Iso.lcd_zero (hA : Iso v A) (hv : IsNonarchimedean v) : lcd v A = 0 :=
  by
  apply le_antisymm
  simpa   using hA.1.det_le hv
  simpa only [one_pow, exp_le_one_iff, lcd_inv, neg_nonpos] using hA.2.det_le hv

theorem Iso.mk (hv : IsNonarchimedean v) (hA : Size v A 1) (h : v A.val.det = 1) : Iso v A := by
  use hA
  intro i j
  rw [← mul_one <| v _, ← h, ← map_mul, ← smul_eq_mul,
    ← det_updateCol_sum A.val i fun k => A⁻¹ k j, h,
    ← Finset.prod_const_one ]
  apply av_det_le v hv ..
  intro k l
  rw [updateCol_apply]
  split
  have hone : (A * A⁻¹) k j = ∑ i, A⁻¹ i j • A k i
  simp only [Units.val_mul, Matrix.mul_apply, smul_eq_mul, mul_comm]
  simpa only [← hone, mul_inv_cancel] using size_one ..
  exact hA ..

/-- Triangular support, expressed without choosing an order. A permutation
which uses only supported off-diagonal entries has to be the identity.
Allowing arbitrary diagonal entries keeps this stable under row replacement. -/
def Tri (M : Matrix n n K)  := ∀ σ : Equiv.Perm n, (∀ i, σ i ≠ i → M (σ i) i ≠ 0) → σ = 1
theorem Tri.det {M : Matrix n n K} (h : Tri M) : M.det = ∏ i, M i i := by
  rw [det_apply', Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) ..]
  simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra hn
  exact hσ <| h σ fun i _ => Finset.prod_ne_zero_iff.mp hn i <| Finset.mem_univ _

section echelon
theorem mul_swap_col (A : GL n K) i j k l :
    (A * GeneralLinearGroup.swap K i j) k l = A k (Equiv.swap i j l) :=
  congrFun (vecMul_swap ..) l

theorem iso_swap (i j : n) : Iso v <| GeneralLinearGroup.swap K i j := by
  have H : Size v (GeneralLinearGroup.swap K i j) 1
  intro k l
  exact size_one ..
  use H, H

/-- The matrix determinant lemma certifies both column shears and the small
rank-one perturbations used for interpolation. -/
theorem iso_rank_one (hv : IsNonarchimedean v) x y
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hd : v (1 + y ⬝ᵥ x) = 1) :
    ∃ U : GL n K, Iso v U ∧ U.val = 1 + vecMulVec x y := by
  have h : v (1 + vecMulVec x y).det = 1
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hd]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ <| v.pos_iff.mp <| h.symm ▸ one_pos, Iso.mk hv (fun i j
    => (hv ..).trans <| max_le (size_one ..) ?_) h, rfl⟩
  rw [vecMulVec_apply, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) <| hx i).trans <| hy j

/-- Add multiples of column i to each column. -/
theorem shear (hv : IsNonarchimedean v) i (x : n → K)
    (h : ∀ j, v (x j) ≤ 1) (h0 : x i = 0) :
    ∃ Q : GL n K, Iso v Q ∧ ∀ A k l, (A*Q) k l = A k l + A k i * x l := by
  obtain ⟨Q,hQ,e⟩ := iso_rank_one hv (Pi.single i 1) x
    (by intro ; simp [Pi.single_apply]; split <;> simp) h <| by simp [h0]
  use Q, hQ
  simp [Units.val_mul,e,mul_add,mul_vecMulVec,vecMulVec_apply]

/-- One pivot on a trailing square s, not affecting earlier columns. -/
theorem pivot (hv : IsNonarchimedean v) A (s : Finset n) (hs : s.Nonempty)
    (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ i ∈ s, ∃ Q , Iso v Q ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, k ∉ s → l ∈ s → (A*Q) k l = 0) ∧
      (∀ l ∈ s, i ≠ l → (A*Q) i l = 0) ∧
      ∀ k, v ((A*Q) k i) ≤ v ((A*Q) i i) := by
  obtain ⟨⟨i,j⟩, hij, hmax⟩ :=
    Finset.exists_max_image _ (fun r  => v <| A r.1 r.2) <| hs.product hs
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption
  let W := GeneralLinearGroup.swap K i j
  let B := A * W
  have b k l : B k l = A k _ := mul_swap_col ..
  have bz k l hk hl  := (b k l).trans <| hzero _ _ hk <| perm hl
  have bm k l (hl : l ∈ s) : v (B k l) ≤ v (B i i)
  by_cases hk : k ∈ s
  rw [b, b, Equiv.swap_apply_left]
  exact hmax (k,Equiv.swap i j l) <| Finset.mem_product.mpr ⟨hk, perm hl⟩
  rw [bz k l hk hl, map_zero]
  exact v.nonneg _
  let x l := if l ∈ s ∧ i ≠ l then -B i l / B i i else 0
  have hx l : v (x l) ≤ 1
  unfold x
  split
  rename_i hl
  simpa   using div_le_one_of_le₀ (bm _ _ hl.1) <| v.nonneg _
  simp
  obtain ⟨Y, iy, Hy⟩ := shear hv i x hx <| by simp [x]
  have col k l : (A*(W*Y)) k l = B k l + B k i * x l
  rw [← mul_assoc]; exact Hy ..
  refine ⟨i, hi, W*Y, (iso_swap ..).mul hv iy, ?_, ?_, ?_, ?_⟩
  intro k l hl
  simp [col, x, hl, b, Equiv.swap_apply_def, ne_of_mem_of_not_mem hi hl |>.symm,
    ne_of_mem_of_not_mem hj hl |>.symm]
  grind
  intro l hl hil
  by_cases h : B i i = 0
  simpa [col, h] using by simpa [h] using bm i l hl
  grind
  simpa [col, x] using fun k => bm k i hi

theorem echelon (hv : IsNonarchimedean v) A
    (s : Finset n) (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ Q , Iso v Q ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, l ∈ s → v ((A*Q) k l) ≤ v ((A*Q) l l)) ∧
      ∀ σ : Equiv.Perm n, (∀ l ∈ s, σ l ≠ l → (A*Q) (σ l) l ≠ 0) → ∀ l ∈ s, σ l = l := by
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  use 1, iso_one; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := pivot hv A s hs hzero
  obtain ⟨Z,iz,zoff,zb,zt⟩ := ih _ (Finset.erase_ssubset hi) (A*Y) <| by grind
  use Y*Z, iy.mul hv iz
  rw [← mul_assoc]
  refine ⟨fun k l hl => ?_, fun k l hl => ?_, fun σ hn l hl => ?_⟩
  grind
  grind
  have fixed := zt σ fun k hk => hn k <| Finset.mem_of_mem_erase hk
  have inj := σ.injective
  grind 
end echelon

/-- Specified singular values: isometries on both sides of a diagonal. -/
def Sing (v : AbsoluteValue K ℝ) (A : GL n K) (d : n → Kˣ)  :=
  ∃ P Q, Iso v P ∧ Iso v Q ∧ A = P * dia d * Q

/-- Specified triangular diagonal after isometry on the right only. -/
def TDiag (v : AbsoluteValue K ℝ) (A : GL n K) (e : n → Kˣ)  :=
  ∃ Q, Iso v Q ∧ Tri (A*Q).val ∧ ∀ i, (A*Q) i i = (e i : K)
theorem exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) : ∃ d, Sing v A d ∧ TDiag v A d := by
  obtain ⟨Q,iq,_,hb,ht⟩ := echelon hv A Finset.univ <| by simp
  let B := A*Q
  have t : Tri B.val := fun σ h => Equiv.ext fun i =>
    ht σ (fun j _ => h j) i <| Finset.mem_univ _
  have hb' i j  := hb i j <| Finset.mem_univ _
  have nd : B.val.det ≠ 0 := (GeneralLinearGroup.det B).ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at nd
  let d i := Units.mk0 _ <| nd i <| Finset.mem_univ _
  refine ⟨d, ?_, Q, iq, t, fun _ => rfl⟩
  let P := B * dia d⁻¹
  have bp : P * dia d = B
  dsimp  [P]; simp
  refine ⟨P,_,Iso.mk hv ?_ <| by rw [(by
    apply mul_right_cancel₀ <| show (dia d).val.det ≠ 0 from (GeneralLinearGroup.det <| dia
      d).ne_zero
    rw [one_mul, ← det_mul, ← Units.val_mul, bp, t.det, dia_val, det_diagonal]
    rfl : P.val.det = 1),map_one],iq.inv,?_⟩
  intro i j
  apply le_of_mul_le_mul_right _ <| v.pos (d j).ne_zero
  rw [one_mul, ← map_mul, ← mul_dia, bp]
  exact hb' ..
  rw [bp]
  exact (mul_inv_cancel_right ..).symm

variable {d : n → Kˣ}
theorem exists_sing (hv : IsNonarchimedean v) (A : GL n K) : ∃ d, Sing v A d :=
  (exists_sing_tri hv A).imp fun _ h => h.1
theorem Sing.sum (h : Sing v A d) (hv : IsNonarchimedean v) : ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  rw [lcd_mul, lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, add_zero, zero_add, lcd_dia]

theorem Sing.size (h : Sing v A d) (hv : IsNonarchimedean v)
    (hbound : ∀ i, sp v (d i) ≤ b) : Size v A <| exp b := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  simpa   using (hp.1.mul hv <| size_dia d hbound).mul hv hq.1

theorem Sing.left (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) : Sing v (B*A) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨_, Q, hB.mul hv hp, hq, by simp  [mul_assoc]⟩

theorem Sing.right (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) : Sing v (A*B) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨P, _, hp, hq.mul hv hB, mul_assoc ..⟩

theorem TDiag.left (h : TDiag v A d) e : TDiag v (dia e * A) <| e*d := by
  obtain ⟨Q,hq,t,hd⟩ := h
  use Q, hq
  constructor
  intro σ hn
  simp [mul_assoc, dia_mul] at hn
  exact t σ hn
  simp [mul_assoc, dia_mul, hd]
end OAI.NumberTheory.Beal.Degree
