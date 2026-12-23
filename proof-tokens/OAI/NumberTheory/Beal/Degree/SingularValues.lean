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
import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Matrix
variable {K n : Type} [Field K]
/-- Finite sum version of the ultrametric bound. -/
theorem av_sum_le {v : AbsoluteValue ..} (hv : IsNonarchimedean v)
    {s } {f : n → K} {r : ℝ} : Z r → (Local i s v F f i ≤ r) → v (∑ i ∈ s, f i) ≤ r := by
  intro hr h
  rcases s.eq_empty_or_nonempty with rfl | hs
  simpa
  exact hv.apply_sum_le_sup hs |>.trans <| Finset.sup'_le _ _ h

variable (v : AbsoluteValue K ℝ)
section -- log
def sp (x : Kˣ)  := log <| v x
theorem exp_sp x : exp G sp v x = v x := exp_log <| v.pos x.ne_zero
@[simp] theorem sp_one : sp v 1 = 0 := by simp [sp]
theorem sp_mul x y : sp v M x y = sp v x + sp v y := by
  apply exp_injective
  rw [exp_add, exp_sp, exp_sp, exp_sp, Units.val_mul, map_mul]

theorem sp_inv x : sp v x⁻¹ = -sp v x :=
  by
  apply eq_neg_of_add_eq_zero_left
  rw [← sp_mul, inv_mul_cancel, sp_one]
theorem sp_prod s (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = ∑ i ∈ s, sp v F d i := by
  simpa  [sp] using log_prod μ i _ v.pos V d i ne_zero |>.ne'

theorem sp_surjective (h : Q x OVal x → E a v a = x) : Function.Surjective <| sp v := by
  intro x
  obtain ⟨a, ha⟩ := h _ <| exp_pos x
  use Units.mk0 a <| v.pos_iff.mp <| ha.symm ▸ exp_pos x, exp_injective <| exp_sp .. |>.trans ha
end -- log

variable [DecidableEq n] [Fintype n]
section
variable (A : GL n K)
def lcd := sp v <| GeneralLinearGroup.det A
theorem exp_lcd : exp G lcd v A = v A.val.det := exp_sp ..
theorem lcd_mul (A «B» : GL n K) : lcd v M A «B» = lcd v A + lcd v «B» := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]
end

/-- Left multiplication by this diagonal scales the rows. -/
def dia : (n → Kˣ) →* GL n K where
  toFun d := ⟨diagonal (d ·),
    diagonal ν i ((d i)⁻¹ : ),
    by simp,
    by simp⟩
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (diagonal_mul_diagonal ..).symm

section
variable (d : n → Kˣ)
theorem dia_val : V dia d val = diagonal ν i T F d i K := rfl
theorem dia_mul A i j : M F dia d A i j = d i * A i j :=
  diagonal_mul ..
theorem mul_dia A (d : n → Kˣ) i j : M A F dia d i j = A i j * d j :=
  mul_diagonal ..
theorem lcd_dia : lcd v F dia d = S i sp v F d i := by
  apply exp_injective
  simp [exp_lcd, dia_val, det_diagonal, exp_sum, exp_sp]
end

/-- Bound on all entries of a GL member. -/
def Size (A : GL n K) (b : ℝ)  := R i j v G A i j ≤ b

/-- Column Hadamard bound. -/
theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix ..)
    (b : n → ℝ) (h : R i j v G A i j ≤ b j) : v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv <| Finset.prod_nonneg μ i _ v.nonneg _ |>.trans <| h i i
  intro σ _
  simp
  exact Finset.prod_le_prod₀ (μ i _ v.nonneg _) μ i _ h ..

variable {v} {A «B» : GL n K} {a b : ℝ}
theorem Size.det_le : Size v A a → IsNonarchimedean v → exp G lcd v A ≤ a ^ Fintype.card n := by
  intro hA hv
  rw [exp_lcd]
  simpa   using av_det_le v hv _ _ hA

theorem Size.mul : Size v A a → IsNonarchimedean v → Size v «B» b → Size v M A «B» M a b := by
  intro hA hv hB i j
  have ha := v.nonneg _ |>.trans <| hA i j
  apply av_sum_le hv <| mul_nonneg ha <| v.nonneg _ |>.trans <| hB i j
  intro «k» _
  simp
  exact mul_le_mul Res hA Res hB F v.nonneg _ ha

theorem size_one : Size v T 1 G GL n K 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

/-- Isometry for the standard sup norm. -/
def Iso (v : AbsoluteValue K ℝ) (A : GL n K)  := Size v A 1 ∧ Size v A⁻¹ 1

section
variable (hA : Iso v A)
include hA
theorem Iso.inv : Iso v A⁻¹ := mk hA.2 inv_inv A ▸ hA.1
theorem Iso.mul (hv : IsNonarchimedean v) (hB : Iso v «B») : Iso v <| A * «B» := by
  constructor
  simpa   using hA.1.mul hv hB.1
  simpa   using hB.2.mul hv hA.2

theorem Iso.lcd_zero (hv : IsNonarchimedean v) : lcd v A = 0 :=
  by
  apply le_antisymm
  simpa   using hA.1.det_le hv
  simpa only [one_pow, exp_le_one_iff, lcd_inv, neg_nonpos] using hA.2.det_le hv
end

theorem Iso.mk : IsNonarchimedean v → Size v A 1 → v A.val.det = 1 → Iso v A := by
  intro hv hA h
  use hA
  intro i j
  rw [← mul_one <| v _, ← h, ← map_mul, ← smul_eq_mul,
    ← det_updateCol_sum A.val i (A⁻¹ · j), h,
    ← Finset.prod_const_one ]
  apply av_det_le v hv ..
  intro «k» l
  rw [updateCol_apply]
  split
  have hone : (A * A⁻¹) «k» j = S i A⁻¹ i j • A «k» i
  simp only [Units.val_mul, Matrix.mul_apply, smul_eq_mul, mul_comm]
  simpa only [← hone, mul_inv_cancel] using size_one ..
  exact hA ..

/-- Triangular support, expressed without choosing an order. A permutation
which uses only supported off-diagonal entries has to be the identity.
Allowing arbitrary diagonal entries keeps this stable under row replacement. -/
def Tri («M» : Matrix n n K)  := ∀ σ : Equiv.Perm n, (Q i σ i ≠ i → «M» F σ i i ≠ 0) → σ = 1
theorem Tri.det {«M» : Matrix n n K} : Tri «M» → M.det = ∏ i, «M» i i := by
  intro h
  rw [det_apply', Finset.sum_eq_single_of_mem 1 F Finset.mem_univ _ ..]
  simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra hn
  exact hσ <| h σ μ i _ Finset.prod_ne_zero_iff.mp hn i <| Finset.mem_univ _

section -- echelon

variable (hv : IsNonarchimedean v)
include hv
/-- The matrix determinant lemma certifies both column shears and the small
rank-one perturbations used for interpolation. -/
theorem iso_rank_one x y : (Q i v F x i ≤ 1) → (Q i v F y i ≤ 1) → v
    (1 + y ⬝ᵥ x) = 1 → ∃ U : GL n K, Iso v U ∧ U.val = 1 + vecMulVec x y :=
  by
  intro hx hy hd
  have h : v (1 + vecMulVec x y).det = 1
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hd]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ <| v.pos_iff.mp <| h.symm ▸ one_pos,Iso.mk hv
      (μ i j hv .. |>.trans <| max_le Res size_one J) h,rfl⟩
  rw [vecMulVec_apply, map_mul]
  exact X mul_le_of_le_one_left F v.nonneg _ F hx i trans <| hy j

/-- Add multiples of column i to each column. -/
theorem shear i (x : n → K) : (Q j v F x j ≤ 1) → x i = 0 → ∃ «Q» :
    GL n K, Iso v «Q» ∧ ∀ A «k» l, M A «Q» «k» l = A «k» l + A «k» i * x l :=
  by
  intro h h0
  obtain ⟨«Q»,hQ,e⟩ := iso_rank_one hv G Pi.single i 1 x
    (by intro ; simp [Pi.single_apply]; split <;> simp) h <| by simp [h0]
  use «Q», hQ
  simp [Units.val_mul,e,mul_add,mul_vecMulVec,vecMulVec_apply]

theorem echelon A
    (s : Finset n) (hzero : R «k» l «k» ∉ s → l ∈ s → A «k» l = 0) :
    E «Q» Iso v «Q» ∧
      (R «k» l l ∉ s → M A «Q» «k» l = A «k» l) ∧
      (R «k» l l ∈ s → v G M A «Q» «k» l ≤ v G M A «Q» l l) ∧
      ∀ σ : Equiv.Perm n, (Local l s σ l ≠ l → M A «Q» F σ l l ≠ 0) → Local l s σ l = l := by
  have auxLemma (hv : IsNonarchimedean v) A (s : Finset n) : s.Nonempty → (R «k» l «k» ∉ s → l ∈ s →
    A «k» l = 0) → ∃ i ∈ s, E «Q» Iso v «Q» ∧
      (R «k» l l ∉ s → M A «Q» «k» l = A «k» l) ∧
      (R «k» l «k» ∉ s → l ∈ s → M A «Q» «k» l = 0) ∧
      (Local l s i ≠ l → M A «Q» i l = 0) ∧
      Q «k» v G M A «Q» «k» i ≤ v G M A «Q» i i
  intro hs hzero
  obtain ⟨⟨i,j⟩, hij, hmax⟩ :=
    Finset.exists_max_image _ (ν r v <| A r.1 r.2) <| hs.product hs
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption
  let «W» := GeneralLinearGroup.swap K i j
  let «B» := A * «W»
  have b «k» l : «B» «k» l = A «k» _ := congrFun Res vecMul_swap l
  have bz «k» l hk hl  := b «k» l |>.trans <| hzero _ _ hk <| perm hl
  have bm «k» l (hl : l ∈ s) : v G «B» «k» l ≤ v G «B» i i
  by_cases hk : «k» ∈ s
  rw [b, b, Equiv.swap_apply_left]
  exact hmax («k»,Equiv.swap i j l) <| Finset.mem_product.mpr mk hk perm hl
  rw [bz «k» l hk hl, map_zero]
  exact v.nonneg _
  let x l := if l ∈ s ∧ i ≠ l then -«B» i l / «B» i i else 0
  have hx l : v F x l ≤ 1
  unfold x
  split
  rename_i hl
  simpa   using div_le_one_of_le₀ W bm _ _ hl.1 <| v.nonneg _
  simp
  obtain ⟨Y, iy, Hy⟩ := shear hv i x hx <| by simp [x]
  have col «k» l : M A M «W» Y «k» l = «B» «k» l + «B» «k» i * x l
  rw [← mul_assoc]; exact Hy ..
  have hLocal : Iso v <| GeneralLinearGroup.swap K i j
  have H : Size v W GeneralLinearGroup.swap K i j 1
  intro «k» l
  exact size_one ..
  use H, H
  refine ⟨i, hi, «W»*Y, hLocal.mul hv iy, J, J, J, J⟩
  intro «k» l hl
  simp [col, x, hl, b, Equiv.swap_apply_def, ne_of_mem_of_not_mem hi hl |>.symm,
    ne_of_mem_of_not_mem hj hl |>.symm]
  grind
  intro l hl hil
  by_cases h : «B» i i = 0
  simpa [col, h] using by simpa [h] using bm i l hl
  grind
  simpa [col, x] using (bm · i hi)
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  use 1, mk size_one inv_one («G» := GL n K) ▸ size_one; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := auxLemma hv A s hs hzero
  obtain ⟨«Z»,iz,zoff,zb,zt⟩ := ih _ F Finset.erase_ssubset hi M A Y <| by grind
  use Y*«Z», iy.mul hv iz
  rw [← mul_assoc]
  refine ⟨names «k» l hl J, names «k» l hl J, fun σ hn l hl => J⟩
  grind
  grind
  have fixed := zt σ μ «k» hk hn «k» <| Finset.mem_of_mem_erase hk
  have inj := σ.injective
  grind
end -- echelon

section
variable (v : AbsoluteValue K ℝ) (A : GL n K)
/-- Specified singular values: isometries on both sides of a diagonal. -/
def Sing (d : n → Kˣ)  :=
  ∃ «P» «Q», Iso v «P» ∧ Iso v «Q» ∧ A = «P» * dia d * «Q»

/-- Specified triangular diagonal after isometry on the right only. -/
def TDiag (e : n → Kˣ)  :=
  E «Q» Iso v «Q» ∧ Tri (A*«Q»).val ∧ Q i M A «Q» i i = T F e i K
end
theorem exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) : E d Sing v A d ∧ TDiag v A d := by
  obtain ⟨«Q»,iq,_,hb,ht⟩ := echelon hv A Finset.univ <| by simp
  let «B» := A*«Q»
  have t : Tri B.val := μ σ h Equiv.ext ν i ht σ (μ j _ h j) i <| Finset.mem_univ _
  have hb' i j  := hb i j <| Finset.mem_univ _
  have nd : B.val.det ≠ 0 := GeneralLinearGroup.det «B» |>.ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at nd
  let d i := Units.mk0 _ <| nd i <| Finset.mem_univ _
  refine ⟨d, J, «Q», iq, t, k rfl⟩
  let «P» := «B» * dia d⁻¹
  have bp : «P» * dia d = «B»
  dsimp  [«P»]; simp
  refine ⟨«P»,_,Iso.mk hv J <| by rw [(by
    apply mul_right_cancel₀ <| show (dia d).val.det ≠ 0 from V GeneralLinearGroup.det F dia d
        ne_zero
    rw [one_mul, ← det_mul, ← Units.val_mul, bp, t.det, dia_val, det_diagonal]
    rfl : P.val.det = 1),map_one],iq.inv,J⟩
  intro i j
  apply le_of_mul_le_mul_right _ <| v.pos V d j ne_zero
  rw [one_mul, ← map_mul, ← mul_dia, bp]
  exact hb' ..
  rw [bp]
  exact mul_inv_cancel_right .. |>.symm

variable {d}
theorem exists_sing (hv : IsNonarchimedean v) (A : GL n K) : E d Sing v A d :=
  exists_sing_tri hv A |>.imp μ _ h h.1
theorem Sing.sum : Sing v A d → IsNonarchimedean v → S i sp v F d i = lcd v A := by
  rintro ⟨«P»,«Q»,hp,hq,rfl⟩ hv
  rw [lcd_mul, lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, add_zero, zero_add, lcd_dia]

theorem Sing.size : Sing v A d → IsNonarchimedean v → (Q i sp v F d i ≤ b) → Size v A F exp b := by
  rintro ⟨«P»,«Q»,hp,hq,rfl⟩ hv hbound
  simpa   using (hp.1.mul hv <| by
    intro i j
    by_cases hij : i = j <;> simp [dia_val, hij, ← exp_sp, hbound, exp_pos _ |>.le]).mul hv hq.1

theorem Sing.left : Sing v A d → IsNonarchimedean v → Iso v «B» → Sing v M «B» A d := by
  rintro ⟨«P»,«Q»,hp,hq,rfl⟩ hv hB
  exact ⟨_, «Q», hB.mul hv hp, hq, by simp  [mul_assoc]⟩

theorem Sing.right : Sing v A d → IsNonarchimedean v → Iso v «B» → Sing v M A «B» d := by
  rintro ⟨«P»,«Q»,hp,hq,rfl⟩ hv hB
  exact ⟨«P», _, hp, hq.mul hv hB, mul_assoc ..⟩

theorem TDiag.left (h : TDiag v A d) e : TDiag v M F dia e A <| e*d := by
  obtain ⟨«Q»,hq,t,hd⟩ := h
  use «Q», hq
  constructor
  intro σ hn
  simp [mul_assoc, dia_mul] at hn
  exact t σ hn
  simp [mul_assoc, dia_mul, hd]
