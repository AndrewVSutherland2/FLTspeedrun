import OAI.Combinatorics.WeakComposition
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Segre.Roof
-- From OAI/NumberTheory/Beal/Degree/SingularValues.lean:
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
-- From OAI/NumberTheory/Beal/Degree/Tensor.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Degree/Span.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Degree/Transfer.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Degree/Rear.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
section
open Real Matrix
variable {K n : Type} [Field K]

/-- Finite sum version of the ultrametric bound. -/
theorem av_sum_le {v : AbsoluteValue ..} (hv : IsNonarchimedean v)
    {s } {f : n → K} {r : ℝ} : Z r → (Local i s v F f i ≤ r) → v fee i  s f i ≤ r := by
  intro hr h
  rcases s.eq_empty_or_nonempty with rfl | hs
  simpa
  exact hv.apply_sum_le_sup hs |>.trans <| Finset.sup'_le _ _ h
variable (v : AbsoluteValue K ℝ)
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

theorem sp_prod s (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = fee i  s sp v F d i := by
  simpa  [sp] using log_prod μ i _ v.pos V d i ne_zero |>.ne'

theorem sp_surjective (h : Q x OVal x → E a v a = x) : Function.Surjective <| sp v := by
  intro x
  obtain ⟨a, ha⟩ := h _ <| exp_pos x
  use Units.mk0 a <| v.pos_iff.mp <| ha.symm ▸ exp_pos x, exp_injective <| exp_sp .. |>.trans ha
variable [DecidableEq n] [Fintype n]
variable (A : GL n K)
def lcd := sp v <| GeneralLinearGroup.det A
theorem exp_lcd : exp G lcd v A = v A.val.det := exp_sp ..

theorem lcd_mul (A «B» : GL n K) : lcd v M A «B» = lcd v A + lcd v «B» := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]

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
  simp [exp_lcd, dia_val,  exp_sum, exp_sp]
end

/-- Bound on all entries of a GL member. -/
def Size  b   := R i j v G A i j ≤ b

/-- Column Hadamard bound. -/
theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix ..)
    (b : n → ℝ) (h : R i j v G A i j ≤ b j) : v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv <| Finset.prod_nonneg μ i _ v.nonneg _ |>.trans <| h i i
  intro 
  simp
  exact Finset.prod_le_prod₀ (μ i _ v.nonneg _) μ i _ h ..
variable {v} {A «B» : GL n K} {a b }

theorem Size.det_le : Size v A a → IsNonarchimedean v → exp G lcd v A ≤ a ^ Fintype.card n := by
  intro hA hv
  rw [exp_lcd]
  simpa   using av_det_le v hv _ _ hA

theorem Size.mul : Size v A a → IsNonarchimedean v → Size v «B» b → Size v M A «B» M a b := by
  intro hA hv hB i j
  have ha := v.nonneg _ |>.trans <| hA i j
  apply av_sum_le hv <| mul_nonneg ha <| v.nonneg _ |>.trans <| hB i j
  intro 
  simp
  exact mul_le_mul Res hA Res hB F v.nonneg _ ha

theorem size_one : Size v T 1 G GL n K 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

/-- Isometry for the standard sup norm. -/
def Iso v  (A : GL n K)  := Size v A 1 ∧ Size v A⁻¹ 1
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
section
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
  simp [e,mul_add,mul_vecMulVec,vecMulVec_apply]

theorem echelon A
    (s : Finset n) (hzero : R «k» l «k» ∉ s → l ∈ s → A «k» l = 0) :
    E «Q» Iso v «Q» ∧
      (R «k» l l ∉ s → M A «Q» «k» l = A «k» l) ∧
      (R «k» l l ∈ s → v G M A «Q» «k» l ≤ v G M A «Q» l l) ∧
      ∀ σ : Equiv.Perm n, (Local l s σ l ≠ l → M A «Q» F σ l l ≠ 0) → Local l s σ l = l := by
  have auxLemma (hv ) A (s : Finset n) : s.Nonempty → (R «k» l «k» ∉ s → l ∈ s →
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
  have bm «k» l hl  : v G «B» «k» l ≤ v G «B» i i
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
  simpa [col] using by simpa [h] using bm i l hl
  grind
  simpa [col, x] using (bm · i hi)
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  use 1, mk size_one inv_one («G» := GL n K) ▸ size_one; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := auxLemma hv A s hs hzero
  obtain ⟨«Z»,iz,zoff,zb,zt⟩ := ih _ F Finset.erase_ssubset hi M A Y <| by grind
  use Y*«Z», iy.mul hv iz
  rw [← mul_assoc]
  refine ⟨names «k» l hl J, names «k» l hl J, fun σ hn  => J⟩
  grind
  grind
  have fixed := zt σ μ «k» hk hn «k» <| Finset.mem_of_mem_erase hk
  have inj := σ.injective
  grind
end
section
variable (v : AbsoluteValue K ℝ) (A : GL n K)

/-- Specified singular values: isometries on both sides of a diagonal. -/
def Sing d   :=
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
end
section
section
open Real Matrix

variable {K n } [Field K] [Fintype n] [DecidableEq n]
  {v : AbsoluteValue K ℝ}
  {A : GL n K} {d e}
  (hv : IsNonarchimedean v) (hs : Sing v A d)

include hv hs in
/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
theorem hinge_max (he : TDiag v A e) «u» :
    S i max G sp v F e i G sp v «u» ≤ S i max G sp v F d i G sp v «u» := by
  obtain ⟨«R»,ir,t,td⟩ := he
  let «M»: Matrix ..:= .of μ i j if sp v «u»
      ≤ sp v F e i then M A «R» i j else if i=j then «u» else 0
  obtain ⟨«P»,«Q»,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← (by
    rw [(by
    intro σ hn
    apply t σ
    intro j h he
    apply hn j h
    simp only [«M», of_apply, he, ite_eq_right h, ite_self] : Tri «M»).det, map_prod, exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : sp v «u» ≤ sp v F e i <;>
      simp only [«M», of_apply] <;> grind [exp_sp] : v M.det = exp _),
        exp_sum, ← (by
    rw [det_mul,map_mul,← exp_lcd,hq.inv.lcd_zero hv, exp_zero, mul_one] : v («M» * «Q»⁻¹.val).det =
      v M.det)]
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v «u» ≤ sp v F e i
  let localVal := «P» * dia d
  have heq : M «M» «Q»⁻¹.val i j = localVal i j
  rw [← mul_inv_cancel_right localVal «Q», ← hA]
  simp  [ Matrix.mul_apply, «M», ite_eq_left hi]
  rw [heq, mul_dia, map_mul]
  apply le_trans <| mul_le_of_le_one_left F v.nonneg _ <| hp.1 ..
  simpa  [← exp_sp]
  rw [(by
    simp [Matrix.mul_apply, «M», hi] : M «M» «Q»⁻¹.val i j = «u» * «Q»⁻¹ i j), map_mul]
  apply le_trans <| mul_le_of_le_one_right F v.nonneg _ <| hq.2 ..
  simpa  [← exp_sp]

def energy v  (d : n → Kˣ)  :=
  S j S i 2 * max G sp v F d i G sp v F d j

include hv hs in
/-- Use each midpoint log singular value as a determinant threshold. The two
endpoints pay at least twice the midpoint maximum at every entry, with a
surplus equal to the absolute shift on the diagonal. -/
theorem mid_energy r m : Sing v M F dia r A d → (Q i sp v F m i = sp v F r i / 2) → TDiag v
        M F dia m A e → energy v e + S i |sp v <| m i| ≤ energy v d :=
  by
  intro hr hm he
  let a := m⁻¹ * e
  have ha := he.left m⁻¹
  simp at ha
  let «F» «u» i := max G sp v F a i G sp v «u» + max G sp v F M r a i G sp v «u»
  have low «u» i : 2 * max G sp v F e i G sp v «u» ≤ «F» «u» i ∧
      («u» = e i → «F» «u» i = 2 * max G sp v F e i G sp v «u» + |sp v <| m i|)
  grind [Pi.mul_apply, Pi.inv_apply, sp_mul, sp_inv]
  have high «u» : S i «F» «u» i ≤ S i 2 * max G sp v F d i G sp v «u»
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
  exact add_le_add (hinge_max hv hs ha «u») <| hinge_max hv hr F ha.left r «u»
  unfold energy
  calc
    _ ≤ S j S i «F» F e j i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ <| Finset.single_le_sum (by grind)
        <| Finset.mem_univ j
      grind
    _ ≤ S j S i 2 * max G sp v F d i G sp v F e j := Finset.sum_le_sum <| by simp_all
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum μ j _ le_trans (Finset.sum_le_sum μ i _ by grind) <| high _

variable {«J» K : Type} [Fintype «J»] [Field K]
  {D : «J» → Type} [Q j Fintype F D j] [Q j DecidableEq F D j]

/--
Sublevel sets of a matrix price. Left multiplication adds the sum
of entry bounds to the threshold. Row scalings preserve the sublevel
at the midpoint whenever both endpoints belong.
-/
structure MatrixPrice v (f : (Q j GL F D j K) → ℝ → Prop)  where
  left A «B» {t } (b: «J» → ℝ): (Q j Size v F A j <| exp <| b j) → f «B» t → f M A «B» (t + S j b j)
  mid A {t } (r m : Q j D j → Kˣ)
      : (R j i sp v G m j i = sp v G r j i / 2) → f A t → f (ν j dia F r j * A j) t → f
          (ν j dia F m j * A j) t
variable {v : AbsoluteValue K ℝ} {f : (Q j GL F D j K) → ℝ → Prop} {t}

theorem MatrixPrice.iso (hf : MatrixPrice v f) A «B» (ha : Q j Iso v <| A j) :
    f «B» t → f M A «B» t := by
  simpa using hf.left A «B»  G Function.const _ 0 ν j exp_zero ▸ (ha j).1
def total v  (d : Q j D j → Kˣ)  := S j energy v F d j

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) loss   :=
  ∀ (x : n → n → K) b,
    (Q g v S i S j x i j * U g i j ≤ exp b) →
    R i j v G x i j ≤ exp B b loss

theorem inv_of_span {n Γ } [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v) {U : Γ → GL n K} {loss }
    (hs : SpanTest v U loss) «B» b (h : Q g Size v («B» * U g * «B»⁻¹) <| exp b) :
    Size v «B»⁻¹ <| exp <| b + loss - lcd v «B» / Fintype.card n := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v <| «B» p.1 p.2) Finset.univ_nonempty
  intro «k» l
  rw [exp_sub, le_div_iff₀' <| exp_pos _]
  apply X mul_le_mul_of_nonneg_right (by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn <| v.nonneg _
    rw [← exp_nat_mul, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr hn]
    exact (by
    intro
    simp_all : Size v «B» <| v <| «B» j i).det_le hv) F v.nonneg _ trans
  rw [← map_mul]
  apply hs _ b _ i «k»
  intro g
  refine le_trans X congrArg v J le <| h g j l
  simp [mul_assoc,  Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
open Filter Topology

theorem det_bound [Q j Nonempty <| D j]
    (hv : IsNonarchimedean v) (ho : Function.Surjective <| sp v) (hf : MatrixPrice v f)
    {Γ } (U : Γ → Q j GL _ K)
    (hu : R g j Iso v <| U g j) (hi : R «B» g f «B» t → f M «B» F U g t)
    (loss : «J» → ℝ) (hs : Q j SpanTest v (U · j) <| loss j)
    A (hA : f A t) {r } (hr : Q x f 1 x → r ≤ x) :
    r + S j (lcd v F A j / Fintype.card F D j - loss j) ≤ t := by
  have auxLemma (hv ) (ho : Function.Surjective <| sp v)
    (hf : MatrixPrice v f) A (hA : f A t) {δ } : OVal δ → E «B» f «B» t ∧ (Q j lcd v F «B» j = lcd v
        F A j) ∧
      Q U (Q j Iso v <| U j) → f M «B» U t →
      Q j Size v («B» j * U j * («B» j)⁻¹) <| exp <| 2 * δ
  intro hδ
  obtain ⟨«B»,d,hBA,hBl,hBd,hmin⟩ : ∃ «B» d, f «B» t ∧ (Q j lcd v F «B» j = lcd v F A j) ∧
    (Q j Sing v F «B» j <| d j) ∧
    R «C» e f «C» t → (Q j lcd v F «C» j = lcd v F «B» j) →
      (Q j Sing v F «C» j <| e j) → total v d ≤ total v e + δ
  let «S»  := {x | ∃ «B» d, f «B» t ∧ (Q j lcd v F «B» j = lcd v F A j) ∧
    (Q j Sing v F «B» j <| d j) ∧ x = total v d}
  have hb : BddBelow «S»
  use S j ∑ _i : D j, 2 * lcd v F A j
  rintro _ ⟨«B», d, _, h, hs, rfl⟩
  refine Finset.sum_le_sum μ j _ Finset.sum_le_sum μ i _ J
  rw [← h, ← hs j |>.sum hv, Finset.mul_sum]
  grind [Finset.sum_le_sum]
  obtain ⟨_,⟨«B»,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt (by
    choose d hd using ((fun A => exists_sing_tri hv A |>.imp μ _ h h.1) <| A ·)
    exact ⟨_,A,d,hA,by simp,hd,rfl⟩ : S.Nonempty) <| lt_add_of_pos_right _ hδ
  use «B», d, hf, hl, hd
  intro «C» e hc hl' he
  exact h.le.trans <| add_le_add_left (csInf_le hb <| by grind) _
  use «B», hBA, hBl
  intro U hu hu'
  choose r hr using ν j (fun A => exists_sing_tri hv A |>.imp μ _ h h.1) <| «B» j * U j * («B» j)⁻¹
  choose «P» «Q» hp hq heq using hr
  choose m hm using μ j i ho _
  let «C» j := dia F m j * («Q» j * «B» j)
  have hr j : Sing .. := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia F r j * («Q» j * «B» j) = («P» j)⁻¹ * _
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc  := by
    apply hf.mid _ r m hm <| hf.iso «Q» «B» hq hBA
    rw [show (dia _ * M «Q» «B» ·) = «P»⁻¹ * M «B» U from funext endpoint]
    exact hf.iso _ _ (hp · |>.inv) hu'
  have hcl j : lcd v F «C» j = lcd v F «B» j
  simp [«C», lcd_mul, lcd_dia, hm, ← Finset.sum_div, hr j |>.sum hv, lcd_inv,
    hu j |>.lcd_zero hv, hq j |>.lcd_zero hv]
  choose e he het using (exists_sing_tri hv <| «C» ·)
  let Dm j := S i |sp v <| m j i|
  intro j
  apply hr j |>.size hv
  intro i
  rw [← div_le_iff₀' <| by norm_num, ← hm ..]
  exact le_abs_self _ |>.trans <| X Finset.single_le_sum (by simp) F Finset.mem_univ i trans
      <| Finset.single_le_sum
      μ _ _ by positivity F Finset.mem_univ j |>.trans <| le_of_add_le_add_left <| (by
    rw [total, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply mid_energy hv (hBd j |>.left hv <| hq j) _ _ _ F hm j <| het j
    simpa  [endpoint] using (hBd j |>.right hv <| hu j).left hv V hp j inv : total .. + S j Dm j ≤
      total ..).trans <| hmin «C» e hc hcl he
  let fees δ j := 2*δ + loss j - lcd v F A j / Fintype.card F D j
  let bound δ := t + S j fees δ j
  have pos δ (hδ : OVal δ) : r ≤ bound δ
  obtain ⟨«B»,hBA,hBl,hconj⟩ := auxLemma hv ho hf A hA hδ
  apply hr
  rw [← inv_mul_cancel «B»]
  apply hf.left _ _ _ _ hBA
  intro j
  unfold fees
  rw [← hBl]
  apply inv_of_span hv <| hs j
  simp_all
  have atZero  := ge_of_tendsto ((by fun_prop : Continuous bound).tendsto 0 |>.mono_left
    nhdsWithin_le_nhds : Tendsto bound (𝓝[>] 0) _) <| eventually_nhdsWithin_of_forall pos
  grind [ Finset.sum_neg_distrib,  zero_add]
end

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
  OAI.NumberTheory.Transcendence.Tensor

structure Stage (L : PriceModel) («X» «J» : Type) where
  c : Fam L.K «X»
  h : «J» → Plane
variable {L «X» «J»} {D «E» : «J» → Type}
abbrev Lines (L : PriceModel) («X» : Type) {«J» : Type} (D : «J» → Type) := Q j «X» → D j → L.K

def Lines.act [Q j Fintype <| D j] [Q j DecidableEq <| D j] : Lines L «X» D → (Q j GL F D j L.K) →
    Lines L «X» D :=
  fun f A j x => V A j val *ᵥ f j x
section
variable [Q j Fintype F D j] [Q j DecidableEq F D j] (f : Lines L «X» D)
@[simp] theorem Lines.act_one : f.act 1 = f := by funext ; simp [act]

theorem Lines.act_mul A «B» : f.act M A «B» = V f.act «B» act A := by
  funext
  simp [act]

theorem Lines.act_dia (r : Q j D j → L.Kˣ) j x «k» :
    f.act (dia <| r ·) j x «k» = r j «k» * f j x «k» := by simp [act, dia, mulVec_diagonal]
end
namespace Stage
variable [Fintype «J»] («S» : Stage L «X» «J»)
section
variable [Q j Finite F D j]
variable (f : Lines L «X» D)

abbrev fam :=
  S.c.tmul <| Fam.tpi ν j Fam.atom F S.h j μ «k» x f j x «k»
def val := L.price.val V S.fam f lay V S.fam f total
variable [Finite «X»] {f : Lines L «X» D}

theorem val_scale (f g : Lines L «X» D) (a : «J» → L.K) (ha : Q j a j ≠ 0)
    (he : ∀ j x «k», g j x «k» = a j * f j x «k») : S.val g = S.val f + ↑S j log w L.av a j := by
  let := Fintype.ofFinite «X»
  rw [val, (by
    funext
    simp_all [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, Finset.prod_mul_distrib,
        Finset.mul_sum, mul_left_comm] : V S.fam g total
      = (∏ j, a j) • V S.fam f total), FlexPrice.val_smul, add_comm]
  congr
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply logBot_of_ne_zero
  simp_all

theorem val_eq_ord [Nonempty «X»] («M» : «J» → Leg ..) {b } (hc : b.Gen S.c) (hb : b.Sep)
    (hf : Q j «M» j |>.Gen μ «k» x f j x «k») :
    S.val f = ↑(b + S j V «M» j atSite F S.h j).ord:= Proof.val_ord (hc.add
        <| Body.gen_sum ν j hf j |>.atSite _) <| hb.add_right _

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [Q j Finite <| «E» j] {g : Lines L «X» «E»} (h : R j «k» (f j · «k») ∈
      Submodule.span L.int (Set.range μ i x g j x i)) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim <| Fam.sim_refl S.c |>.tmul <| Fam.Sim.tpi ν j J
  let := Fintype.ofFinite <| «E» j
  choose a ha using ν «k» Submodule.mem_span_range_iff_exists_fun _ |>.mp <| h j «k»
  refine Fam.sim_iff.mpr ⟨ν p a p.2 p.1, Layout.At.pure (s := S.h j) J, J⟩
  intro ; simp_all
  intro x «k»
  apply congrFun V ha «k» symm x |>.trans
  simp
  exact Finset.sum_congr rfl μ _ _ mul_comm ..

theorem val_le_ord [Nonempty «X»] («M»: «J» → Leg ..) {b}: b.Gen S.c → b.Sep → (R j «k»
    (f j · «k») ∈ V «M» j space) → S.val f ≤ ↑(b + S j V «M» j atSite F S.h j).ord :=
  by
  intro hc hb hf
  choose n g hg using («M» · |>.exists_gen)
  exact S.val_eq_ord  «M» hc hb hg ▸ S.val_mono μ j «k» hg j |>.symm.le <| hf ..

theorem val_le_reindex {g } (e : Equiv.Perm «X») : V S.c.comap e Sim L.int S.c → (R j x f j x = g j
    F e x) → S.val f ≤ S.val g :=
  by
  intro hc hf
  have hs : S.fam g |>.comap e |>.Sim L.int <| S.fam f
  rw [show f = μ j x g j <| e x from by grind]
  exact hc.tmul <| Fam.sim_refl <| Fam.tpi ν j Fam.atom _ μ «k» x g j F e x «k»
  rw [val, val, ← (by
    let := Fintype.ofFinite «X»
    funext
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ k rfl : (S.fam g |>.comap e).total = V S.fam g total)]
  exact Proof.val_le_of_sim hs
end
section
variable [Finite «X»] [Q j Finite F D j]
  {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane} (hs : s.Nonempty) (hc : S.c.lay.supp ⊆ s) (hh : Q j S.h j ∈ s)
    (label : Q j D j → A) f :
    ∃ d : «J» → A, S.val f ≤
      S.val (names j x «k» if label j «k» = d j then f j x «k» else 0) +
      ↑ M F Flat.width s w log Nat.card («J» → A) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s
  refine Layout.supp_prod .. |>.trans <| Set.union_subset hc J
  refine Layout.supp_pi .. |>.trans <| Set.iUnion_subset ν j J
  apply Layout.supp_atom .. |>.trans
  grind
  let «F» (d : «J» → A)  := names j x «k» if label j «k» = d j then f j x «k» else 0
  rw [Nat.card_eq_fintype_card, val, ← (by
    let := Fintype.ofFinite «X»
    funext p
    apply Finset.sum_apply .. |>.trans
    simp  [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, «F»]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [← Finset.mul_sum, ← Fintype.prod_sum
      μ j a if label j F p.2 j = a then f j x <| p.2 j else 0] : S d V S.fam F «F» d total =
        V S.fam f total)]
  apply L.price.exists_term <;> assumption
end
variable [Finite «X»] [Q j Fintype F D j] [Q j DecidableEq F D j]

theorem val_half {Y } [Finite Y] «M» («T» d₀ d₁: Y → L.K) : M.Pure d₀ → M.Pure d₁ → (Q y d₀ y ≠ 0) →
    (Q y d₁ y ≠ 0) → (Q y log w L.av d₀ y + log w L.av d₁ y = 0) → L.price.val «M» «T» ≤ max
    G L.price.val «M» M «T» d₀ G L.price.val «M» M «T» d₁ :=
  by
  intro h₀ h₁ n₀ n₁ hn
  by_cases h : «T» = 0
  simp_all
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ <| Function.ne_iff.mpr mk y by simp_all,
    L.price.val_eq_real _ <| Function.ne_iff.mpr mk y by simp_all,
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have «k» := L.core.diag (M.map ν a (a,a)) «T» d₀ d₁
    (t := 1/2) (by norm_num) F h₀.map _ F h₁.map _ 
  simp  [← Layout.map_comp, Function.comp_def, ← add_smul,
     show M.map (·) = «M» from M.map_id] at «k»
  grind

theorem val_mid_aux f (r s : Q j D j → L.Kˣ)
    (hn : R j i sp L.av G r j i + sp L.av G s j i = 0) :
    S.val f ≤ max (S.val <| f.act (dia <| r ·)) (S.val <| f.act (dia <| s ·)) := by
  let d (t : Q j D j → L.Kˣ) (p : S.fam f |>.idx) := ∏ j, T G t j F p.2 j L.K
  have pure t : S.fam f |>.lay.Pure <| d t :=
    Layout.pure_prod μ j _ Layout.At.pure (s := S.h j) names p q h by simp_all
  have ne t p : d t p ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  simp
  have e t : (S.fam <| f.act (dia <| t ·)).total = V S.fam f total * d t
  let := Fintype.ofFinite «X»
  funext
  simp [Fam.total_apply, Fam.tmul, Fam.tpi, Fam.atom, d, Lines.act_dia, Finset.prod_mul_distrib,
      Finset.sum_mul,
    mul_assoc, mul_comm]
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ F pure r F pure s F ne r <| ne s
  intro
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero μ j _ hn ..
  all_goals simp

theorem val_mid f (r m : Q j D j → L.Kˣ)
    (hm : R j i sp L.av G m j i = sp L.av G r j i / 2) :
    S.val (f.act (dia <| m ·)) ≤
      max F S.val f (S.val <| f.act (dia <| r ·)) := by
  have h := S.val_mid_aux (f.act (dia <| m ·)) m⁻¹ (r*m⁻¹) <| by
    intro j i
    simp  [ sp_inv, sp_mul, hm]
    ring
  rw [← Lines.act_mul, ← Lines.act_mul, show (ν j dia _) *  _ = 1 by
        funext; simp,
      show  _ *  _ = (dia <| r ·) by
        funext; simp,
      Lines.act_one] at h
  assumption
variable {«W» : Type} (f : «W» → Lines L «X» D)

/--
Determinant price inequality with exact equivariance of a *set*
of tensors. Use their common sublevel sets directly.
-/
theorem det [Q j Nonempty <| D j] {Γ } (U : Γ → Q j GL _ L.K)
    (hu : R g j Iso L.av <| U g j)
    (hsymm : R «w» g E w' ∃ e : Equiv.Perm «X»,
      V S.c.comap e Sim L.int S.c ∧ R j x V f «w» act F U g j x = f w' j F e x)
    (loss : «J» → ℝ) (hs : Q j SpanTest L.av (U · j) <| loss j)
    A w₀ {r t : ℝ} : ↑r ≤ S.val F f w₀ → (Q «w» S.val (f «w» |>.act A) ≤ ↑t) → r + S j (lcd L.av
        F A j / Fintype.card F D j - loss j) ≤ t :=
  by
  intro lo hi
  let «P» A (x : ℝ) := Q «w» S.val (f «w» |>.act A) ≤ ↑x
  apply det_bound L.core.ultra G sp_surjective L.av L.core.onto (by
    constructor
    intro A «B» x b hb hx «w»
    rw [Lines.act_mul]
    have hLocal : S.val (f «w» |>.act «B» |>.act A) ≤ S.val (f «w» |>.act «B») + ↑_
    choose a ha using (L.core.onto _ <| exp_pos <| b ·)
    have n j : a j ≠ 0
    apply L.av.pos_iff.mp
    rw [ha]; exact exp_pos _
    have e:= S.val_scale (f «w» |>.act «B») (names j x «k» a j * (f «w» |>.act «B») j x «k») a n
        <| by grind
    simp_rw [ha, log_exp] at e
    rw [← e]
    apply S.val_mono
    intro j «k»
    have hi i : A j «k» i / a j ∈ L.int
    simpa  [L.core.mem_int, ha, div_le_one <| exp_pos _] using hb ..
    apply Submodule.mem_span_range_iff_exists_fun _ |>.mpr
    use (⟨_,hi ·⟩)
    funext
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change A j «k» i / a j * M F a j _ = _
    grind
    exact hLocal.trans <| add_le_add F hx «w» le_rfl
    intro «B» x r m hm hx hy «w»
    change S.val (f «w» |>.act <| _ * «B») ≤ _
    rw [Lines.act_mul]
    refine S.val_mid _ r m hm |>.trans <| max_le F hx «w» J
    rw [← Lines.act_mul]
    exact hy «w» : MatrixPrice L.av «P») U hu _ loss hs A hi μ x hx WithBot.coe_le_coe.mp <|
      lo.trans <| by simpa using hx w₀
  intro «B» g hx «w»
  obtain ⟨w', e, he, hf⟩ := hsymm ..
  rw [Lines.act_mul]
  exact (S.val_le_reindex e he μ j x congrArg («B» j |>.val.mulVec ·) <| hf ..).trans <| hx w'
end Stage
end
open OAI.Combinatorics
section
section
open Matrix

variable {n}
  {«R» «S» : Type} [CommSemiring «R»] [CommSemiring «S»]
namespace Homog
variable {d}
variable (m : WeakComposition n d)
def idx := Finsupp.equivFunOnFinite.symm m.val
@[simp] theorem idx_apply j : idx m j = m.val j := rfl

theorem idx_inj : Function.Injective <| idx (n := n) (d := d) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
variable (d) (A «B» : Matrix F Fin n F Fin n «R»)
open MvPolynomial

/-- Evaluation on all monomials of exactly the chosen degree. -/
def mon (x : Fin n → «R») (m : WeakComposition n d)  := ∏ j, x j ^ m.val j
def lin := A.map «C» *ᵥ «X»

/-- The homogeneous substitution matrix, with rows indexed by output monomials.
Use ordinary monomials throughout, including in positive characteristic. -/
def mat : Matrix G WeakComposition n d G WeakComposition n d «R» :=
  .of μ m l mon d F lin A m |>.coeff <| idx l

theorem expansion m :
    mon d F lin A m = S l monomial F idx l (mat d A m l) := by
  ext «k»
  by_cases e : k.degree = d
  rw [Finsupp.degree_eq_sum] at e
  let l : WeakComposition .. := .«mk» «k» e
  rw [show «k» = idx l by ext; rfl]
  simp [ idx_inj.eq_iff, mat]
  have ne l : idx (d := d)  l ≠ «k»
  rintro rfl
  apply e
  rw [Finsupp.degree_eq_sum]; exact l.property
  simp [ne, (by
  apply Eq.mp <| congrArg _ m.property
  apply IsHomogeneous.prod ..
  intro i _
  have hi : lin A i |>.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ μ _ _ isHomogeneous_C_mul_X ..
  simpa   using hi.pow _ : mon d F lin A m |>.IsHomogeneous d).coeff_eq_zero e]
variable (φ : «R» →+* «S»)

theorem eval_mat x m :
    mon d (A.map φ *ᵥ x) m = S l φ (mat d A m l) * mon d x l := by
  simpa [mon, lin, Matrix.mulVec, dotProduct] using congrArg G eval₂Hom φ x <| expansion d ..

theorem mat_mul : mat d M A «B» = mat d A * mat d «B» := by
  ext
  simp [mat,(by simp [lin] : lin M A «B» = A.map «C» *ᵥ lin «B»),eval_mat, coeff_sum,
    Matrix.mul_apply]

theorem mat_map : X mat d A map φ = mat d F A.map φ := by
  ext
  simp [mat, ← coeff_map, mon, lin, Matrix.mulVec, dotProduct]

theorem action x : mat d A *ᵥ mon d x = mon d (A *ᵥ x) :=
  funext ν m eval_mat d A F RingHom.id «R» .. |>.symm

theorem mat_diagonal (x : Fin n → «R») : mat d F diagonal x = diagonal G mon d x := by
  have h m : mon d w lin diagonal x m = monomial F idx m W mon d x m
  rw [monomial_eq]
  simp [lin, mon, diagonal_apply, Matrix.mulVec, dotProduct, apply_ite «C», mul_pow,
    Finset.prod_mul_distrib]
  ext
  simp [mat, h,  idx_inj.eq_iff, diagonal_apply]

@[simp] theorem mat_one : mat d T 1 W Matrix _ F Fin n «R» = 1 := by
  rw [← diagonal_one, mat_diagonal]
  ext; simp [mon, diagonal_apply, Matrix.one_apply]
end Homog

/-- Matrix indices in a block. -/
abbrev Keys {I : Type} n (d : I → ℕ) := Q i WeakComposition n <| d i

variable {I} [Fintype I] (d : I → ℕ)
  («G» : I → GL F Fin n «R»)
def blockMon (x : I → Fin n → «R») (m : Keys n d)  := ∏ i, ∏ j, x i j ^ V m i val j
variable [DecidableEq I]

/-- Finite Kronecker product of the substitution matrices. -/
def rep : (I → GL F Fin n «R») →* GL G Keys n d «R» :=
  MonoidHom.toHomUnits {
    toFun := ν «G» Matrix.of μ m l ∏ i, Homog.mat _ V «G» i val F m i F l i
    map_one' := by
      ext
      simp [Matrix.one_apply, Fintype.prod_ite_zero,  funext_iff]
    map_mul' := by
      intro «G» H
      ext
      simp only [Pi.mul_apply, Units.val_mul, Matrix.of_apply, Homog.mat_mul,
        Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib] }
theorem rep_apply m l : rep d «G» m l = ∏ i, Homog.mat _ V «G» i val F m i F l i := rfl

theorem rep_action x :
    X rep d «G» val *ᵥ blockMon d x = blockMon d ν i V «G» i val *ᵥ x i := by
  funext m
  change _ = ∏ i, Homog.mon ..
  simp_rw [← Homog.action]
  simp only [Matrix.mulVec, dotProduct, rep_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib, Homog.mon, blockMon]
end
open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {I : Type} {n} {«S» : Subring K}

open Finset
  Classical

/-! ## Coefficient extraction using a binary tree of interpolation nodes -/

def Spread (v : AbsoluteValue K ℝ) q  (s : Finset K)  :=
  Local x s q ≤ ∏ y ∈ s.erase x, v C x y

theorem Spread.union {q s t } : Spread v q s → Spread v q t → Disjoint s t →
    (Local x s Local y t v C x y = 1) → Spread v q (s ∪ t) :=
  by
  intro hs ht h hd x hx
  rw [erase_union_distrib, prod_union <| h.mono Res erase_subset <| erase_subset ..]
  rcases mem_union.mp hx with hx | hx
  rw [prod_eq_one  μ y hy hd x hx y <| mem_of_mem_erase hy, mul_one]
  exact hs x hx
  have e y (hy : y ∈ s.erase x) : v C x y = 1
  rw [← neg_sub y, v.map_neg, hd y F mem_of_mem_erase hy x hx]
  simpa only [prod_eq_one e, one_mul] using ht x hx

theorem tighten (hs : Local x «S» v x ≤ 1)
    {ϖ } (hϖ : ϖ ∈ «S») (hp : OVal v ϖ) (hl : v ϖ < 1) {d }
    (hn : E s #s = u d ∧ (Local x s x ∈ «S») ∧ Spread v (v ϖ ^ d) s)
    {z } (hz : z ∈ «S») {m } : d+d ≤ m → E t #t = u d ∧ (Local x t x ∈ «S») ∧ Spread v (v ϖ ^ m) t ∧
      Local x t v C x z < 1 := by
  intro hm
  obtain ⟨s,hsd,hsm,hsp⟩ := hn
  let e : K ↪ K := ⟨(z + ϖ*·), names _ _ h mul_left_cancel₀ F v.pos_iff.mp hp <| add_left_cancel h⟩
  refine ⟨s.map e, by rw [card_map, hsd], J, J, J⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact S.add_mem hz <| S.mul_mem hϖ <| hsm x hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have ee t : v (e x - e t) = v ϖ * v C x t
  rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
  rw [← map_erase, prod_map]
  simp_rw [ee]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd]
  apply pow_le_pow_of_le_one hp.le hl.le hm |>.trans
  simpa [pow_add] using mul_le_mul_of_nonneg_left G hsp x hx <| pow_nonneg hp.le _
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change v C B z M ϖ x z < 1
  simp
  exact X mul_le_of_le_one_right hp.le G hs x G hsm x hx trans_lt hl
section
variable (hv : IsNonarchimedean v)
include hv

theorem norm_one {x } : v C x 1 < 1 → v x = 1 := by
  intro h
  simpa using hv.add_eq_right_of_lt F AbsoluteValue.map_neg _
    (a := x-1) (b := 1) <| by simpa

open Polynomial in
theorem extract1 (hs : Local x «S» v x ≤ 1)
    {a } (ha : OVal a) (hu : ∃ ϖ ∈ «S», v ϖ = exp (-a)) (d : ℕ) :
    ∃ (s : Finset K) («w» : s → K),
      (∀ x : s, T x K ∈ «S») ∧
      (Q x v F «w» x ≤ exp M a d) ∧
      ∀ m ≤ d, ∑ x : s, x^m * «w» x = if m = d then 1 else 0 := by
  obtain ⟨ϖ,hϖ,e⟩ := hu
  have hp  := e.symm ▸ exp_pos _
  obtain ⟨s,hc,hm,hsp⟩ : E s #s = u d ∧ (Local x s x ∈ «S») ∧ Spread v (v ϖ ^ d) s
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    use {0}
    simp [Spread]
    obtain ⟨s₁, hc₁, hm₁, hp₁, hn₁⟩ :=
      tighten hs hϖ hp (by simpa [e] ) (ih cap d 2 <| by omega) S.one_mem (m := d) <| by omega
    obtain ⟨s₀, hc₀, hm₀, hp₀, hn₀⟩ :=
      tighten hs hϖ hp (by simpa [e] ) (ih cap C d 1 2 <| by omega) S.zero_mem (m := d) <| by omega
    simp at hn₀
    have hx x h := norm_one hv <| hn₁ x h
    have dis  := disjoint_left.mpr names x h «k» hn₀ x «k» |>.ne <| hx x h
    refine ⟨_, J, J, hp₁.union hp₀ dis J⟩
    rw [card_union_of_disjoint dis]; omega
    exact μ x h mem_union.mp h |>.elim F hm₁ x <| hm₀ x
    intro x h y «k»
    rw [sub_eq_add_neg, hv.add_eq_left_of_lt <| AbsoluteValue.map_neg _, hx x h]
    rw [v.map_neg, hx x h]; exact hn₀ y «k»
  use s, ν x (∏ y ∈ s.erase x.val, C x.val y)⁻¹, ν x hm _ x.property
  constructor
  intro x
  rw [map_inv₀, map_prod, ← one_div]
  apply X one_div_le_one_div_of_le G pow_pos hp _ G hsp _ x.property trans
  simpa  [e, ← exp_nat_mul,  exp_neg] using (congrArg exp <| by ring).le
  intro m hmd
  have := Lagrange.coeff_eq_sum Function.injective_id.injOn (by
    rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hmd : («X»^m).degree < #s)
  rw [← sum_attach] at this
  simpa  [ div_eq_mul_inv, hc, 
    eq_comm ]
end

/-! ## The multinomial loss -/

variable {p : ℕ}
def defect (p m : ℕ)  := T m ℝ / C p 1 - padicValNat p m.factorial

theorem defect_le_nat (hp : p.Prime) (m s : ℕ) : defect p m ≤ s + m/u s := by
  have h : T 2 ℝ ≤ p
  exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa   using
      show defect .. ≤ m from
        (sub_le_self _ <| by positivity).trans <| div_le_self (by positivity) <| by linarith
  | succ s ih =>
    let localVal := m/p
    have hLocal : defect p m ≤ defect p localVal + 1
    have : Fact p.Prime := .«mk» hp
    have hm : u m ≤ p * T u (localVal:) ℝ
    exact_mod_cast V Nat.div_lt_iff_lt_mul hp.pos mp F Nat.lt_succ_self _ |>.trans_eq
        <| Nat.mul_comm
      ..
    rw [defect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul, Nat.cast_add, defect]
    have := sub_pos.mpr (by exact_mod_cast hp.one_lt : T 1 ℝ < p)
    field_simp
    linarith
    refine hLocal.trans <| add_le_add_left F ih _ 1 |>.trans J
    rw [Nat.cast_succ, add_right_comm, add_le_add_iff_left,
      div_le_div_iff₀ (by positivity) <| by positivity]
    apply le_trans _ <| mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.mul_le_mul_left _ hp.two_le |>.trans <| Nat.div_mul_le_self .. :
        T (localVal:) ℝ *2 ≤ m) <| by positivity
    rw [mul_assoc]
    gcongr
    linarith

theorem av_multinomial [CharZero K] (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} s (f : ι → ℕ) {t } : OVal t → exp M (#s * t + (∑ i ∈ s, T F f i ℝ)/t) w log v p ≤ v
        G Nat.multinomial s f :=
  by
  have auxLemma' (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} : m ≠ 0 → v m = v p ^ padicValNat p m
  intro hm
  have : Fact p.Prime := .«mk» hp
  obtain ⟨e,«k»,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul F left_ne_zero_of_mul hm <| right_ne_zero_of_mul hm,
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    (by
      apply (hv.apply_natCast_le_one Res map_zero_le <| map_one v).eq_or_lt.resolve_right
      intro hm
      obtain ⟨x,y,e⟩ := hp.coprime_iff_not_dvd.mpr hk |>.isCoprime
      have small (a : ℤ) {b } (hb : v b < 1) : v M a b < 1
      simp
      exact X mul_le_of_le_one_left F v.nonneg _ W hv.apply_intCast_le_one Res map_zero_le F
          map_one v v.map_neg trans_lt hb
      have := hv .. |>.trans_lt <| max_lt G small x hl <| small y hm
      simp [by simpa using congrArg (Int.cast («R» := K)) e] at this : v «k» = 1), mul_one]
  have auxLemma _  s (f : ι → ℕ)
  : OVal t → padicValNat p G Nat.multinomial s f ≤ #s * t + (∑ i ∈ s, T F f i ℝ)/t
  intro ht
  have e := congrArg (·.factorization p) <| Nat.multinomial_spec s f
  have hne i (_ : i ∈ s) := Nat.factorial_ne_zero <| f i
  rw [Nat.factorization_mul F prod_ne_zero_iff.mpr hne (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp  [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast («R» := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p _ := by
      simp  [defect,  ← sum_div]
      let localVal := ∑ i ∈ s, f i
      have : Z defect ..
      have : Fact p.Prime := .«mk» hp
      rw [defect, sub_nonneg, le_div_iff₀' <| sub_pos.mpr
          <| by exact_mod_cast hp.one_lt, ← Nat.cast_one
        ,
        ← Nat.cast_sub hp.one_lt.le]
      exact_mod_cast sub_one_mul_padicValNat_factorial  localVal |>.trans_le <| Nat.sub_le ..
      rw [defect, Nat.cast_sum] at this
      linarith
    _ ≤ _ := by
      simpa [sum_add_distrib,  sum_div]
        using sum_le_sum  μ i _ defect_le_nat hp .. |>.trans <| add_le_add F Nat.floor_le ht.le
          <| div_le_div_of_nonneg_left (by positivity) ht V Nat.lt_floor_add_one t le
  intro ht
  have hvp := v.pos <| Nat.cast_ne_zero.mpr hp.ne_zero
  rw [auxLemma' hv hp hl (Nat.multinomial_pos ..).ne']
  simpa  [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr <| mul_le_mul_of_nonpos_right
    (auxLemma hp s f ht) <| log_nonpos hvp.le hl.le

/-- Tuples of isometries with entries in the stage ring. -/
def Mixes v  («S» : Subring K) («G» : I → GL F Fin n K)  :=
  Q i Iso v F «G» i ∧ R a b «G» i a b ∈ «S»

abbrev Mixers v «S» I n :=
  {«G» : I → GL F Fin n K // Mixes v «S» «G»}

theorem mat_mem A (ha : R a b A a b ∈ «S»)
    d (a b : WeakComposition n d) : Homog.mat d A a b ∈ «S» := by
  let «B» : Matrix _ _ «S» := of μ i j mk _ ha i j
  change Homog.mat d F B.map S.subtype .. ∈ «S»
  rw [← Homog.mat_map]
  exact Homog.mat d «B» .. |>.property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K) (ho : Q x x ∈ O ↔ v x ≤ 1)
    d («G» : I → GL F Fin n K) (hg : Q i Iso v <| «G» i) : Iso v <| rep d «G» := by
  have h (H : I → GL F Fin n K) (hh : Q i Size v F H i 1) : Size v G rep d H 1
  intro a b
  rw [← ho]
  exact O.prod_mem μ i _ mat_mem _ (μ p q ho _ |>.mpr <| hh ..) ..
  use h «G» (hg · |>.1), h _ (hg · |>.2)

/-! ## Rank-one perturbations and matrix units -/
open MvPolynomial

lemma rank1 (hv : IsNonarchimedean v) (hs : Local x «S» v x ≤ 1)
    {a } (ha : OVal a) {ϖ } (hπ : ϖ ∈ «S») (hp : v ϖ = exp (-a))
    {d } (m l : WeakComposition n d) :
    ∃ («T» : Type) (_ : Fintype «T») («w» : «T» → K) («G» : «T» → GL _ K),
      (Q t Iso v F «G» t ∧ R i j «G» t i j ∈ «S») ∧ (Q t v F «w» t ≤ exp M M 2 a  d) ∧
      R i j S t «w» t * Homog.mat d V «G» t val i j =
        if (i,j) = (m,l) then ϖ^d * ↑ G Nat.multinomial univ l.val else 0 := by
  have auxLemma (hv : IsNonarchimedean v) (hs : Local x «S» v x ≤ 1)
    {a } (ha : OVal a) (hu : ∃ ϖ ∈ «S», v ϖ = exp (-a)) {d } (m : WeakComposition n d) :
    ∃ (s : Fin n → Finset K) («w» : (Q i s i) → K),
      (∀ (x : Q i s i) i, T F x i K ∈ «S») ∧ (Q x v F «w» x ≤ exp M a d) ∧
      ∀ {«R» : Type} [CommRing «R»] (φ : K →+* «R») («P» : Fin n → «R») «Q» l,
        S x φ F «w» x * ∏ i, B F «P» i M w φ x i  «Q»^ l.val i =
          if l = m then «Q»^d else 0
  have auxLemma {«R» : Type} [CommRing «R»] (φ : K →+* «R») {s : Finset K} {«w» : s → K} {d }
    (hw : ∀ m ≤ d, ∑ x : s, x^m * «w» x = if m = d then 1 else 0)
    «P» «Q» «k» (hk : «k» ≤ d) :
    S x φ F «w» x * B «P» M F φ x  «Q»^«k» = if «k» = d then «Q»^«k» else 0
  simp_rw [add_comm «P», add_pow, mul_sum]
  rw [sum_comm]
  have aux i (hi : i ∈ range u «k») :
      S x φ F «w» x * (M F φ x «Q»^i * «P»^ C «k» i * k.choose i) =
        (if i = d then 1 else 0) * («Q»^i * «P»^ C «k» i * k.choose i)
  have e := congrArg φ <| hw i <| V Nat.lt_succ_iff.mp F mem_range.mp hi trans hk
  rw [map_sum, apply_ite φ, map_zero, map_one] at e
  rw [← e, sum_mul]
  apply sum_congr rfl
  intro _ _
  simp; ring
  rw [sum_congr rfl aux]
  rcases hk.eq_or_lt with rfl | h
  simp
  simp [h.ne, not_le.mpr h]
  choose s «w» hx hw he using ν i extract1 hv hs ha hu _
  use s, ν x ∏ i, «w» i F x i, μ x i hx ..
  constructor
  intro
  rw [map_prod, ← WeakComposition.sum_val m, mul_sum, exp_sum]
  exact prod_le_prod₀ (μ _ _ v.nonneg _) μ _ _ hw ..
  intro «R» _ φ «P» «Q» l
  simp_rw [map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum μ i x φ G «w» i x * («P» i + φ x*«Q»)^ l.val i]
  split
  subst l
  simp_rw [auxLemma φ F he _ _ _ _ le_rfl, ite_true, prod_pow_eq_pow_sum, m.property]
  rename_i h
  obtain ⟨i,hi⟩ : E i l.val i < m.val i
  by_contra! hh
  exact h <| Subtype.ext <| le_antisymm
    (ν i ((sum_eq_sum_iff_of_le μ i _ hh i).mp F m.2.trans l.2.symm
      i <| mem_univ i).ge) hh
  exact prod_eq_zero F mem_univ i <| auxLemma φ F he i _ _ _ hi.le |>.trans <| ite_eq_right hi.ne
  obtain ⟨s,«w»,hx,hw,ex⟩ := auxLemma hv hs ha ⟨_,hπ,hp⟩ m
  obtain ⟨«u»,b,hy,hb,ey⟩ := auxLemma hv hs ha ⟨_,hπ,hp⟩ l
  let Y := Q j «u» j
  choose «G» hI hS he using μ y x (by
    obtain ⟨U,hi,he⟩ := iso_rank_one hv _ (ϖ • _) (hs _ <| F hx x ·)
      (hs _ <| mul_mem hπ <| F hy y ·) <| by
        apply norm_one hv
        simp
        exact (mul_le_of_le_one_right F v.nonneg _ <| hs _ <| S.sum_mem
          μ i _ S.mul_mem F F hy y i <| F hx x i).trans_lt (by simpa [hp] )
    refine ⟨U, hi, μ i j J, he⟩
    rw [he, Matrix.add_apply, Matrix.one_apply]
    apply add_mem _ <| mul_mem F F hx x i <| mul_mem hπ <| F hy y j
    split <;> simp : ∃ U : GL F Fin n K, Iso v U ∧ (R i j U i j ∈ «S») ∧ U.val = 1 + vecMulVec _
        (ϖ • _))
  refine ⟨Y × Q j s j, inferInstance, ν z b z.1 * «w» z.2, ν z «G» z.1 z.2,
    ν z mk Res hI hS _ _, J, μ i j J⟩
  intro
  rw [map_mul, two_mul, add_mul, exp_add]
  exact mul_le_mul F hb _ F hw _ F v.nonneg _ V exp_pos _ le
  let «Q» (y : Y)  := «C» ϖ * S j T F y j K • «X» j
  have lin y x i : Homog.lin X «G» y x val i = «X» i + «C» T F x i K * «Q» y
  simp [Homog.lin, he, vecMulVec_apply, Matrix.mulVec, dotProduct, «Q»,
    Matrix.one_apply, add_mul,  sum_add_distrib, smul_eq_C_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm]
  have xsum y :=
    congrArg (·.coeff <| Homog.idx j) <| ex «C» «X» F «Q» y i
  simp only [coeff_sum, coeff_C_mul] at xsum
  rw [Fintype.sum_prod_type]
  simp_rw [Homog.mat, Homog.mon, lin, mul_assoc .., ← Finset.mul_sum]
  trans
  exact sum_congr rfl μ y _ congrArg _ <| xsum y
  by_cases h : i = m
  subst i
  have ysum := ey F RingHom.id K 0 1 j
  simp  at ysum
  simp only [ite_true, «Q», mul_pow, ← map_pow, coeff_C_mul,
    coeff_linearCombination_X_pow_of_fintype,
    (by
    rw [Finsupp.sum_fintype _ _ k rfl]; exact j.property : V Homog.idx j sum (μ _ m m) =
      d), Finsupp.prod_fintype _ _ k pow_zero _,
    Homog.idx_apply, ← Finsupp.multinomial_of_support_subset <| Finset.subset_univ _]
  simp_rw [mul_left_comm <| b _, ← Finset.mul_sum]
  rw [ysum]
  by_cases h : j = l
  subst j; simp; exact Or.inl rfl
  simp [h]
  simp [h]
  exact Finset.sum_eq_zero μ _ _ mul_zero _

/-- The weighted rank-one variations on every block isolate any prescribed
matrix entry. The two auxiliary interpolation grids and one perturbation
factor give a total exponent of three times the degree. -/
theorem rep_span [Fintype I] [DecidableEq I] [CharZero K]
    (hv : IsNonarchimedean v) (hs : Local x «S» v x ≤ 1)
    {a } (ha : OVal a) (hu : ∃ ϖ ∈ «S», v ϖ = exp (-a)) d
    {p : ℕ} (hp : p.Prime) (hl : v p < 1) {t } : OVal t → SpanTest v (fun «G» :
        Mixers v «S» I n => rep d G.val) (S i C M M 3 a   F d i M B M n t cap F d i t w log v p) :=
  by
  intro ht z b hz m l
  obtain ⟨ϖ,hπ,hp'⟩ := hu
  choose «T» f «w» «G» hI hw he using ν i rank1 hv hs ha hπ hp' F m i <| l i
  let «W» (x : Q i «T» i) := ∏ i, «w» i F x i
  let H (x : Q i «T» i) : Mixers .. := ⟨ν i «G» i <| x i, ν i hI ..⟩
  let c i := ϖ^ d i * Nat.multinomial Finset.univ V l i val
  have test r s : S x «W» x * rep d V H x val r s =
      if r = m ∧ s = l then ∏ i, c i else 0
  simp  [«W», rep_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum μ i x «w» i x * Homog.mat _ X «G» i x val ..]
  simp [he, Fintype.prod_ite_zero, forall_and,  funext_iff, c]
  let localVal := S i 2*a*d i
  have bound : v (z m l * ∏ i, c i) ≤ exp B b localVal
  rw [← (by
    simp_rw [Finset.mul_sum, mul_left_comm _]
    simp [Finset.sum_comm (s:= Finset.univ
        (α:= Q i «T» i)),← Finset.mul_sum,test,ite_and]: S x «W» x * S r S s z r s
        * rep d V H x val r s = z .. * ∏ i,c i)]
  apply av_sum_le hv V exp_pos _ le
  intro x _
  rw [map_mul, mul_comm, exp_add, map_prod, exp_sum]
  apply mul_le_mul F hz _ (Finset.prod_le_prod₀ (μ _ _ v.nonneg _)
    μ _ _ hw ..) _ V exp_pos _ le
  positivity
  let g i := -M a  F d i + B M n t cap F d i t * log F v p
  have hg i : exp F g i ≤ v F c i
  rw [map_mul, map_pow, hp', ← exp_nat_mul, exp_add, mul_neg, mul_comm T F d i ℝ]
  apply mul_le_mul_of_nonneg_left _ V exp_pos _ le
  simpa  [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
    av_multinomial hv hp hl Finset.univ V l i val ht
  simp at bound
  rw [show S i  _ = localVal - S i g i by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring,
    ← add_sub_assoc, exp_sub, le_div_iff₀ <| exp_pos _, exp_sum]
  exact le_trans G mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (μ _ _ exp_pos _ |>.le)
    μ _ _ hg _) F v.nonneg _ bound
end
section
section
open Cone Body Real
section
/-- Fixed one-copy scene. The context normally includes the rear. -/
structure Scene L («X» I «J» : Type) where
  c : Body L «X»
  h : «J» → Plane
  z : I → «X» → L.K
  d : Plane
  int : R i x L.av G z i x ≤ 1
variable {L} {«X» I «J» : Type} {n}
def copies (b : Body L «X») n : Body L <| Fin n → «X» := S r b.comap (· r)
def copiesLeg («M» : Leg L «X») n : Leg L <| Fin n → «X» := S r M.comap (· r)
abbrev Data (L : PriceModel) («X» I : Type) n := (Fin n → «X») → I → Fin n → L.K
namespace Scene
variable [Finite «X»] («C» : Scene L «X» I «J»)
def base  := C.c + tap L C.d id
theorem sep_base : C.base.Sep := sep_tap _ |>.add_left _

def stage n : Stage L (Fin n → «X») «J» :=
  ⟨Fam.tpi ν r C.base.out.comap (· r), C.h⟩

theorem stage_gen n : copies C.base n |>.Gen V C.stage n c :=
  gen_sum k C.base.out_gen.comap _
def data n : Data L «X» I n := names x i r C.z i <| x r
def input (s : I → «J» → ℝ) j i   := L.scl G s i j • C.z i

omit [Finite «X»] in
theorem input_int {s } (hs : Z s) j i x : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem F L.scl_mem_int.mpr Res hs <| C.int ..
variable [Fintype «J»]
def body («M» : «J» → Leg ..)  := C.base + S j V «M» j atSite F C.h j

theorem ord_copies [Costs] [Nonempty «X»] n «M» :
    (copies C.base n + S j X copiesLeg F «M» j n atSite F C.h j).ord =
      n * V C.body «M» ord := by
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using Costs.ord_pi fun _ : Fin n =>
    T F C.sep_base.add_right _ V C.body «M» Sep
variable [Fintype I]
def raw s j   := S i Leg.power L W C.input s j i
end Scene
section
variable [Fintype I]
variable (s : I → «J» → ℝ)

def entry j  («w» : Data L «X» ..) («k» : Fin n → I → ℕ) x   :=
  ∏ r, ∏ i, (L.scl G s i j * «w» x i r) ^ «k» r i
def parts {d : I → ℕ} (m : Keys n d) r i   := m i |>.val r

def block (d : «J» → I → ℕ) : Data L «X» I n → Lines L (Fin n → «X») ν j Keys n
    <| d j :=
  fun «w» j x m => entry s j «w» F parts m x

theorem block_eq s d («w» : Data L «X» I n) (j : «J») x :
    block s d «w» j x = blockMon _ ν i L.scl G s i j • «w» x i :=
  by
    funext
    rw [ blockMon, Finset.prod_comm]
    rfl
end
namespace Scene
variable [Finite «X»] [Fintype I] («C» : Scene L «X» I «J»)
  {s}

theorem gen_raw {D } n j (e : D → ℕ)
    (h : Q i X Leg.power L W C.input s j i Gen (C.input s j i ^ e ·)) :
    copiesLeg G C.raw s j n |>.Gen
      fun «k» : Fin n → I → D => entry s j F C.data n μ r i e <| «k» r i := by
  refine congrArg _ J |>.mp <| Leg.gen_sum ν r Leg.gen_sum h |>.comap _
  funext
  simp [entry, data, input]
variable [Fintype «J»] [Nonempty «X»]

/-- A high-priced block in an `n`-copy scene. -/
def Good s ε n d   :=
  ↑ M n C V C.body F C.raw s ord ε ≤ V C.stage n val W block s d F C.data n
open Filter OAI.NumberTheory.Transcendence.Tensor

 
theorem choose_n «w» m {ε }: OVal ε → E n OVal n ∧ «w» * log (Nat.card <| «J» → I → Fin u M n m) ≤ n
    * ε :=
  by
  intro hε
  classical
  have h := (Gauss.tendsto_log_linear m <| by positivity).const_mul
    <| «w» * Fintype.card «J» * Fintype.card I
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := (eventually_gt_atTop 0 |>.and <| h.eventually <| ge_mem_nhds hε).exists
  use n, hn
  rw [← div_le_iff₀' <| by positivity]
  simp [ ← mul_assoc]
  simpa  [ mul_div_assoc]

theorem good [Costs] (hs : Z s) {ε } : OVal ε → E n OVal n ∧ E d C.Good s ε n d := by
  intro hε
  classical
  let «T»  := insert 0 <| C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) («J» := «J») _ _ hε
  let «S» := C.stage n
  have hh j  := by change C.h j ∈ «T»; simp [«T»]
  let D := Fin n → I → Fin F Nat.card «X»
  let f : Lines L _ k D := names j x «k» entry s j F C.data n (μ r i «k» r i |>.val) x
  let label (_ : «J») («k» : D) i : Fin _ :=
    mk _ Nat.lt_succ_of_le <| by
      simpa using Finset.sum_le_sum (s := Finset.univ) μ r _ «k» r i |>.isLt.le
  obtain ⟨a,ha⟩ := S.proj Res Finset.insert_nonempty (Layout.supp_pi .. |>.trans
    <| Set.iUnion_subset <| by intro _ a ha; simp [ha]) hh label f
  let d j i := a j i |>.val
  use n, hn, d
  unfold Good
  rw [← WithBot.add_le_add_iff_right <| WithBot.coe_ne_bot ,
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← (by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ F C.stage_gen n <| sep_pi k C.sep_base
    exact ν j C.gen_raw n j Fin.val (Leg.gen_power_card <| C.input_int hs j ·) : S.val f
      = ↑ M n V C.body _ ord)]
  refine ha.trans <| add_le_add F S.val_mono J <| WithBot.coe_le_coe.mpr ht
  intro j «k»
  by_cases hk : label j «k» = a j <;> simp  [hk]
  exact Submodule.subset_span
    ⟨(⟨_, congrArg Fin.val <| congrFun hk ·⟩), rfl⟩
  exact Submodule.zero_mem _
variable {«C»}

/-- The block degrees per copy give approximate negative subgradients in score. -/
theorem Good.perturb [Costs] [NeZero n] {d ε t}: C.Good s ε n d → Z t → V C.body F C.raw s ord - ε +
      S j S i d j i/n * (s i j - t i j) ≤ V C.body F C.raw t ord := by
  intro h ht
  let c j i := L.scl G t i j / L.scl G s i j
  let a j := ∏ i, c j i ^ d j i
  have na j : a j ≠ 0
  simp [a, c, Finset.prod_ne_zero_iff]
  let localVal' := C.data n
  have be j x m : block t d localVal' j x m = a j * block s d localVal' j x m
  have scaled i : L.scl G t i j = c j i * L.scl G s i j
  simp [c]
  simp  [block_eq, blockMon, scaled, mul_assoc, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (m · |>.property), a]
  have pn : OVal T n ℝ := Nat.cast_pos.mpr <| NeZero.pos _
  have logeq j :
      n * S i d j i/n * (s .. - t ..) = log w L.av a j
  rw [map_prod, log_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
    log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
  simp [c]
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  let localVal := C.stage n
  apply le_trans _ <| (by
    rw [← C.ord_copies]
    apply localVal |>.val_le_ord _ F C.stage_gen n <| sep_pi k C.sep_base
    exact μ j m C.gen_raw n j id (Leg.gen_power <| C.input_int ht j ·) |>.mem _ :
        localVal.val W block t d localVal' ≤ ↑ M n V C.body F C.raw t ord)
  exact localVal.val_scale _ _ a na be ▸ add_le_add h le_rfl
end Scene
end
variable {L : PriceModel} {«X» I «J» : Type} {n}

/-- Available scaled monomials. `pen` is the total penalty. -/
def Load [Fintype I] («M» : Leg ..) (z : I → «X» → L.K) (pen : (I → ℕ) → ℝ)  :=
  Q «k» L.scl F pen «k» • ∏ i, z i ^ «k» i ∈ M.space
namespace Load
variable [Fintype I] {«M» } {z : I → «X» → L.K} {pen}
  (h : Load «M» z pen)
include h

theorem comap {Y } (p : Y → «X») :
    Load F M.comap p (z · ∘ p) pen := by
  intro «k»
  refine Leg.mem_comap.mpr receipt _ F h «k» J
  ext
  simp

theorem translate (hm : Monotone pen) {«E» }
    (hc : E.Closed) {y } (hy : Q i y i - z i ∈ E.space) : Load B «M» «E» y pen := by
  classical
  intro «k»
  have e i  := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using
      add_pow F z i (y i - z i) <| «k» i
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  apply Submodule.sum_mem
  intro m _
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  apply Submodule.mul_mem_mul <| L.shrink_scl (hm <| ν i Nat.lt_succ_iff.mp V m i isLt) <| h _
  exact hc.subring.prod_mem μ i _ hc.mul_mem G hc.pow_mem F hy i _ <| natCast_mem hc.subring _
end Load
section
variable [Fintype I]

def net (s : I → «J» → ℝ) (g : «J» → (I → ℕ) → ℝ) j «k»   :=
  S i «k» i * s i j - g j «k»

theorem load_net «M» (z : I → «X» → L.K)
    s g (j : «J») :
    Load «M» z W net s g j ↔
    Q «k» L.scl (-g j «k») • ∏ i, (L.scl G s i j • z i) ^ «k» i ∈ M.space := by
  apply forall_congr'
  intro «k»
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl <| net s g j «k») = L.av (L.scl (-g j «k») * ∏ i, L.scl G s i j ^ «k» i)
  simp [net, sub_eq_add_neg,  ← Finset.sum_neg_distrib, exp_add, exp_sum,
    ← exp_nat_mul]
  use L.shrink h.ge, L.shrink h.le
end

theorem tap_pi L {Y : I → Type} [Fintype I] [Q i Finite <| Y i] d :
    S i tap L d (fun x : Q i Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ <| OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext names _ _ _ ⟨μ h ha
      funext (h · ha),names h i ha congrFun F h ha i⟩
namespace Scene
variable («C» : Scene L «X» I «J»)

/-- All the lifts: error coordinatewise at most `exp (-q)`. -/
def Near q  («w» : Data L «X» I n)  := ∀ x i r, L.av («w» x i r - C.z i F x r) ≤ exp (-q)
def err: Data L «X» I n → Fin n → I → (Fin n → «X») → L.K:= fun «w» r i x => «w» x i r - C.z i F x r
variable [Finite «X»]

theorem copies_base n : copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]
variable [Fintype I]

def plus «M» «w»   :=
  copiesLeg «M» n + S r S i Leg.power L W C.err «w» r i
variable {«C» s g q «w»}

def factor (L : PriceModel) (g : «J» → (I → ℕ) → ℝ) (j : «J») («k» : Fin n → I → ℕ) : L.Kˣ :=
  ∏ r, Units.mk0 (L.scl <| -g j F «k» r) F L.scl_ne_zero _
variable [Fintype «J»]

/-- Lift error budget per copy. -/
def budget (I : Type) [Fintype I] d  (h : «J» → Plane) q   :=
  S j ∑ _ : I, boseCost G dist d F h j q

variable [Costs] [Nonempty «X»]
  [DecidableEq I]

def mat (L : PriceModel) (g : «J» → (I → ℕ) → ℝ) n (d : «J» → I → ℕ) j :
    GL G Keys n F d j L.K := dia (factor L g j <| parts ·)

theorem Near.val_bound (hw : C.Near q «w») (hq : OVal q) «M»
    (h : Q j Load F «M» j C.z <| net s g j) (hm : Q j Monotone <| net s g j) d :
    V C.stage n val (block s d «w» |>.act <| mat L g n d) ≤
      ↑ M n (V C.body «M» ord + budget I C.d C.h q) := by
  apply le_trans _ <| WithBot.coe_le_coe.mpr <| (by
    let «T» := tap L C.d (id : (Fin n → «X») → _)
    let «B» := copies C.base n + S j X copiesLeg F «M» j n atSite F C.h j
    have h := (by
      refine frameLE_pay_sum _ _ μ j _ frameLE_pay_sum _ _ μ r _ frameLE_pay_sum _ _ μ i _
          wire_power (μ _ _ congrArg _) hq (ν x hw ..) ..: «T»
          + S j S r S i X Leg.power L W C.err «w» r i atSite _ |>.FrameLE
        «T» <| S j S _ S _ boseCost G dist C.d F C.h j q) id «B» <| (sep_pi k C.sep_base)
            |>.add_right _
    rw [comap_id, comap_id, ← add_assoc, (by
      unfold «B»
      rw [C.copies_base,add_right_comm,add_assoc <| copies ..,tap_add_self] : «B» + «T» = «B»)] at h
    simp  [plus, Leg.place_sum, Finset.sum_add_distrib]
    rw [← add_assoc, mul_add, ← C.ord_copies]
    simpa [budget, Finset.mul_sum] using h : (copies C.base n + S j X C.plus F «M» j «w» atSite
        F C.h j).ord ≤
      n * _)
  apply C.stage n |>.val_le_ord _ F C.stage_gen n <| sep_pi k C.sep_base
  intro j m
  unfold mat
  simp  [Lines.act_dia]
  let localVal := parts m
  exact (by
    let obs r i  := («w» · i r)
    rw [(by
      ext
      simp [factor, entry, obs, Finset.prod_mul_distrib] :
          (ν x factor L .. *
        entry s j «w» ..) =
        ∏ r, L.scl (-g j <| localVal r) • ∏ i, (L.scl G s i j • obs r i) ^
            localVal r i), plus, copiesLeg, ←
          Finset.sum_add_distrib]
    refine Leg.prod_mem_sum _ μ r _ load_net .. |>.mp J _
    apply h j |>.comap _ |>.translate F hm j <| Leg.Closed.sum μ _ _ Leg.closed_power ..
    intro i
    exact Finset.single_le_sum (μ i _ Leg.nonneg _) F Finset.mem_univ i
        <| Leg.mem_power ν x by
      apply hw .. |>.trans
      simpa using hq.le: (factor L g j localVal
          * entry s j «w» localVal ·) ∈ X C.plus F «M» j «w» space)
end Scene
end

open Cone Real Matrix
  BigOperators
variable {L «X» I «J» } {n : ℕ}

/-- Isometries are nonexpanding. -/
theorem close_mul {K } [Field K] {v : AbsoluteValue ..} (hv : IsNonarchimedean v)
    {«M» } (hm : Iso v «M») {x y : Fin n → K} {t }
    (ht : Z t) (h : Q r v (x r - y r) ≤ t) r :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec
  apply av_sum_le hv ht
  intro i _
  rw [map_mul]
  exact X mul_le_of_le_one_left F v.nonneg _ Res hm.1 trans <| h i
namespace Scene
variable [Finite «X»] («C» : Scene L «X» I «J»)

/-- Any mixer induces an approximate symmetry on assignments. -/
def Symmetry q «S»   :=
  ∀ n («G» : Mixers L.av «S» ..),
    ∃ e : Equiv.Perm _, copies C.base n ≤ X copies C.base n comap e ∧
      ∀ x i r, L.av ((V G.val i val *ᵥ C.data n x i) r - C.data n F e x i r) ≤ exp (-q)
variable {«C» q «S» «w»} [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q «S») (hw : C.Near q «w»)
    s (d : «J» → I → ℕ) («G» : Mixers L.av «S» ..) :
    ∃ w' : {«w»  // C.Near q «w»}, ∃ e : Equiv.Perm _,
      (C.stage n |>.c.comap e).Sim L.int V C.stage n c ∧
      R j x (block s d «w»).act (ν j rep _ G.val) j x =
        block s d w'.val j F e x := by
  obtain ⟨e,he,hg⟩ := h ..
  let m i := G.val i |>.val
  let w'  := μ x i m i *ᵥ «w» F e.symm x i
  have g := C.stage_gen n
  use mk w' by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel ..]
    exact L.core.ultra .. |>.trans <| max_le
      (close_mul L.core.ultra («G».2 i).1 V exp_pos _ le G hw x i _)
          <| hg ..,e,V g.le_iff F g.comap e mp he
  simp [Lines.act, block_eq, rep_action, w', m, mulVec_smul]
end Scene
variable [Fintype I] [DecidableEq I] [NeZero n]

/-- Uniform-composition expected gain. -/
def mean d  (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ)  := 𝔼 m : Keys n d, g G parts m 0
namespace Scene
variable [Finite «X»] [Nonempty «X»] [Fintype «J»] [Costs] [CharZero L.K]
  {«C» : Scene L «X» I «J»} {s d }
def loss (n : ℕ) (d : I → ℕ) (a t «w» : ℝ)  := (S i C M M 3 a   F d i M B M n t cap F d i t «w») / n

theorem Good.gain {q ε a t } (h : C.Good s ε n d) (hq : OVal q) {«S» } (hs : «S» ≤ L.int)
    (sym : C.Symmetry q «S») (ha : OVal a) (hu : ∃ x ∈ «S», L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1) (ht : OVal t) «M» g
    (load : Q j Load F «M» j C.z <| net s g j) (hm : Q j Monotone <| net s g j) :
    V C.body F C.raw s ord - ε +
      S j (mean F d j n F g j - loss n F d j a t w log L.av p) ≤
    V C.body «M» ord + budget I C.d C.h q := by
  have auxLemma d  j :
    lcd L.av (mat L g n d j) / Fintype.card G Keys n F d j = n * mean F d j n F g j
  have auxLemma d (g : (I → ℕ) → ℝ) r :
    𝔼 m : Keys n d, g G parts m r = mean d n g
  let σ := Equiv.swap 0 r
  let f (m : Keys ..) : Keys n d := ν i mk _ Equiv.sum_comp σ _ |>.trans V m i property
  apply Fintype.expect_equiv <| Function.Involutive.toPerm f ν m funext ν i Subtype.ext
      <| funext ν r by simp [f,σ]
  intro m
  change g _ = g G parts m _
  rw [Equiv.swap_apply_left]
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp  [factor, sp_prod]
  simp [Finset.expect_sum_comm, sp, auxLemma]
  have b := C.stage n |>.det
    _
    (fun «G» : Mixers .. => ν j rep _ G.val)
    (μ «G» j rep_iso L.int (k Iff.rfl) _ _ («G».2 · |>.1))
    (sym.act ·.2 s d)
    _ (ν j rep_span L.core.ultra (μ _ hx hs hx) ha hu _ hp hl ht)
    _ ⟨_,by
    intro x i r
    simpa  using exp_pos _ |>.le⟩ h
    ν «w» Near.val_bound «w».2 hq «M» load hm d
  simp_rw [auxLemma] at b
  have pn : OVal T n ℝ := Nat.cast_pos.mpr <| NeZero.pos _
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simpa only [mul_sub .., loss, mul_div_cancel₀ _ pn.ne'] using b
end Scene
end
namespace Penalty
open Cone Body Real
open Prod ( fst snd )
variable {L : PriceModel} {«X» Y : Type} [Finite «X»] [Finite Y]

theorem sep {r : Body L <| «X» × Y} (hr : r.Encodes fst) {c : Body ..} (hc : c.Sep) :
    r + c.comap snd |>.Sep := hr.add_right _ |>.pair <| hc.encodes_comap snd |>.add_left _
abbrev Integral (z : «X» → L.K) := Q x L.av F z x ≤ 1
variable {pen}

/-- With y latched, powers of z are equivalent to powers of y-z. -/
theorem latch {z y } (hz : Integral z) (hy : Integral y)
    {«E» : Leg L «X»} : E.Closed → y ∈ E.space → Leg.power L C y z + «E» = Leg.power L z + «E» := by
  intro hc he
  have le {«w»} hw   := by
    have h := Leg.closed_power L «w» |>.add hc
    exact h.add_le F h.power_le W Submodule.sub_mem _ W Leg.le_add_right _ _ he W Leg.le_add_left
        _ _ F Leg.mem_power hw <| Leg.le_add_right ..
  have hi : Integral <| y-z := ν x L.int.sub_mem F hy x <| hz x
  apply le_antisymm <| le hz
  simpa using le hi

/-- Transfer from model `y` to target `z`. The translate `y-z` must be
realized up to high precision by a permutation of `y` (depending on `z`).
The model penalty-price drop covers the target price drop, up to an error wire. -/
theorem transfer [Costs] [Nonempty «X»] [Nonempty Y]
    A «S» {c } (hc : c.Sep)
    {z : «X» → L.K} (hz : Q x L.av F z x ≤ 1) (ht : A.Typed «S» z)
    {y } (hy : Q x L.av F y x ≤ 1) (h0 : pen 0 = 0) (hm : Monotone pen)
    {b } (hb : OVal b) (σ : L.K → Equiv.Perm Y)
    (hp : R x v L.av (y v - z x - y G σ F z x v) ≤ exp (-b)) d h :
    (c + (Leg.series L z 0).atSite F up h).cost A +
      (tap L d id + (Leg.series L y pen).atSite F up h).cost G .atom «S» Y ≤
    (c + (Leg.series L z pen).atSite F up h + tap L d z).cost A +
      (tap L d id + X Leg.power L y atSite F up h).cost G .atom «S» Y +
      boseCost G dist d F up h b := by
  have auxLemma    A «B»
    {b : Body ..} (hb ) {c : Body ..} (hc : c.Sep)
    {r : Body L <| «X» × Y} (hr : r.Encodes fst) h
    (eq : r + tap L F up h snd = b.comap fst + tap L F up h snd) :
    b.cost A + c.cost «B» ≤ (r + c.comap snd).cost F A.prod «B»
  obtain ⟨I,hI⟩ := A.prod «B» |>.typed_exists
  obtain ⟨d,hd⟩ := Costs.free_low hc I
  have sep' «u» : r.shift «u» + c.comap snd |>.Sep := sep F hr.map _ hc
  have affine t (ht : t ≤ d-h) :
      (r.shift F up t + c.comap snd).cost F A.prod «B» = b.cost A + A.drift F up t + c.cost «B»
  have free «w» hs := hd (show A.prod «B» |>.Typed I snd from hI.post _) «w» hs {up _}
    <| by simpa  using show Local _s I h+t ≤ d from μ _ _ by linarith
  rw [← Costs.cost_shift _ hb, ← Costs.cost_prod _ _ F hb.shift _ hc,
    ← free _ <| sep' _, ← free _ <| hb.shift _ |>.prod hc, taps_singleton,
    up_add, ← shift_tap, comap_shift, add_right_comm, ← add_shift, eq, add_shift,
    add_right_comm]
  let t := min C d h 0
  have slide := Costs.cost_slide F A.prod «B»
    w (Slide.refl r |>.shift 0 <| up <| t+t).add .refl _
    (show 1/2 ∈ Set.Icc 0 1 by norm_num)
    F sep' _ F sep' _ <| sep' _
  rw [smul_zero, zero_add, ← up_mul, show 1/2*B t t = t by ring, shift_zero,
    affine t <| min_le_left .., affine _ <| add_le_of_nonpos_of_le Res min_le_right
      <| min_le_left .., (by
    simpa  [up_add] using Costs.drift_mix A 1 1 .. : A.drift F up B t t = A.drift _ + A.drift _)]
      at slide
  linarith
  rw [Leg.series_zero_pen hz]
  let mix := y ∘ snd - z ∘ fst
  let r := c.comap fst + X Leg.power L mix atSite F up h
  have hr : r.Encodes fst := hc.encodes_comap fst |>.add_right _
  have iz : Integral <| z ∘ (fst : «X» × Y → _) := k hz _
  have iy : Integral <| y ∘ (snd : «X» × Y → _) := k hy _
  refine auxLemma _ _ F hc.add_right _ (sep_tap _ |>.add_right _) hr h J |>.trans J
  rw [comap_add, Leg.comap_atSite, Leg.comap_power hz,
    add_assoc, add_assoc, ← Leg.tap_atSite, ← Leg.atSite_add, ← Leg.atSite_add,
    latch iz iy F Leg.closed_tap _ mk iy μ _ _ congrArg y]
  let e := Equiv.prodCongrRight (σ <| z ·)
  let A' := A.prod <| .atom «S» Y
  rw [← Costs.cost_prod _ _ (hc.add_right _ |>.add_right _) <| sep_tap _ |>.add_right _,
    ← Costs.cost_iso (by
    rintro I ⟨⟩ ⟨⟩
    simp  [ e, Equiv.prodCongrRight_apply]
    exact and_congr_right ν h imp_congr_right ν hl by rw
        [ht.mono hl h,EmbeddingLike.apply_eq_iff_eq]: A'.IsIso A' e)
        <| hc.add_right _ |>.add_right _ |>.prod <| sep_tap _ |>.add_right _]
  apply FrameLE.cost _ _ (sep hr <| sep_tap _ |>.add_right _) <|
      (hc.add_right _ |>.add_right _ |>.prod
    <| sep_tap _ |>.add_right _).comap e.injective
  rw [comap_add, comap_add, comap_comap, comap_comap, show fst ∘ e = fst from rfl]
  simp  [
    Leg.comap_power hy, Leg.comap_series hy h0 hm, Leg.comap_series hz h0 hm]
  rw [add_assoc, add_assoc, add_assoc]
  apply FrameLE.add_left
  let key «u» := (z <| fst «u», snd <| e «u»)
  let y' := y ∘ snd ∘ e
  let err := mix - y'
  have recovers «u» v (h : key «u» = key v)  := by
    obtain ⟨hx,hv⟩ := Prod.mk.inj h
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_small : Q «u» L.av F err «u» ≤ exp _ := k hp ..
  have err_key «u» v (h : key «u» = key v) : err «u» = err v
  simp  [err,mix,y',recovers «u» v h,
    Prod.mk.inj h |>.1,Prod.mk.inj h |>.2]
  rw [add_left_comm, ← add_assoc <| tap L d <| z ∘ fst, ← tap_pair,
    add_left_comm <| Leg.series .. |>.atSite _]
  apply wire_power err_key hb err_small .. |>.add_right _ |>.sandwich _ le_rfl
  rw [add_assoc]
  apply add_le_add <| tap_mono _ _ recovers
  rw [add_left_comm _]
  simp  [← Leg.atSite_add]
  apply Leg.atSite_mono
  refine (by
    rw [add_comm]
    have le : Leg.series .. ≤ Leg.series .. + Leg.power .. :=
      Leg.gen_series iy h0 hm |>.le ν «k» by simpa  using ((by
      intro «k»
      simpa  using Leg.gen_series iz h0 hm |>.mem _ : Load ..).translate (names _ _ h hm <| h ())
        Res Leg.closed_power
       k Leg.mem_power ν x L.int.sub_mem F iy x <| iz x) k «k»
    apply add_le_add le le_rfl |>.trans
    rw [add_assoc]; exact add_le_add le_rfl (Leg.closed_power ..).le : Leg.power L C _ _
        + Leg.series L _ pen ≤ Leg.series L _ pen + Leg.power L C _ _).trans <| add_le_add le_rfl J
  rw [show y ∘ snd - z ∘ fst = err + y' from sub_add_cancel ..|>.symm]
  apply Leg.power_add_le _ k hy _
  intro «u»
  apply err_small «u» |>.trans
  simpa using hb.le
end Penalty
open Real Filter Cone Topology BigOperators
variable {«B»} [Field «B»] [CharZero «B»] {p}

/-- Bounds needed on zoom and metric exponent. -/
def Rate {Ω : Type} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) b   :=
  Tendsto b «u» atTop ∧
    E «C» tail ω «u» b ω * -log (L ω |>.av p.val) ≤ «C»

/-- The flattened index ultrafilter. -/
abbrev flat «B» {Ω : Type} («u» : Ultrafilter Ω)  :=
  u.bind ν ω LocalModel.U «B» |>.map <| Prod.mk ω
section
variable {«J» I : Type} [Fintype «J»]
  {Ω : Type} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) (b : Ω → ℝ)

/-- Price of fresh single input with powers at the lines j, scores s j before
division by zoom. Includes the floor tap. -/
def oneCost : Sector → Plane → («J» → Plane) → («J» → ℝ) → Asymptotic G flat «B» «u» :=
  fun «S» d h s => Asymptotic.mk _ ν z let l := L z.1
    let line j := Leg.power l.lab <| l.lab.scl (s j / b z.1) • l.lift z.2
    Body.tap l.lab d id + S j V line j atSite F h j |>.cost <| Env.atom «S» _

def Exposed [DecidableEq «J»] «S» d h  (s a : «J» → ℝ)  :=
  Q j E f HasDerivAt f (-a j) 0 ∧ tail t F 𝓝 0 oneCost «u» L b «S» d h B s G Pi.single j t -
      oneCost «u» L b «S» d h s =
      Asymptotic.const _ F f t

/-- Legs on all inputs jointly. -/
abbrev Legs («J» I : Type) (L : Ω → LocalModel «B» p) :=
  ∀ z : Ω × LocalModel.ι «B», «J» → Leg V L z.1 lab (I → V L z.1 «R» z.2)
variable [Fintype I]

def multiCost : (I → Sector) → Plane → («J» → Plane) → Legs «J» I L → Asymptotic G flat «B» «u» :=
  fun «S» d h «M» => Asymptotic.mk _ ν z Body.tap _ d id + S j X «M» z j atSite F h j |>.cost
    <| Env.pi ν i Env.atom F «S» i _
variable (s : I → «J» → ℝ)

/-- Scaled lifts on the multi-input environment. -/
def valAt (z : Ω × LocalModel.ι «B») : «J» → I → (I → V L z.1 «R» z.2) → «B» :=
  names j i x (L z.1).lab.scl (s i j / b z.1) * V L z.1 lift z.2 F x i
def plain : Legs «J» I L := μ z j S i Leg.power _ (valAt L b s z j i)

/--
`Bonus` is monomial membership: prices gain `g` (so valuations lose `g`)
on top of the ordinary input scores.
-/
def Bonus («M» : Legs «J» I L) (g : Ω → «J» → (I → ℕ) → ℝ)  :=
  tail z G flat «B» «u» R j «k» (L z.1).lab.scl
      (-g z.1 j «k») • ∏ i,valAt L b s z j i ^ «k» i ∈ X «M» z j space
end

/-- Fixed loss in the direct reduction of convolution monomials. -/
def segreLoss K := K*M 2 K

/-- Extractable degree for Segre bonus. -/
def segreCount {K } («k» : Bool × Fin K → ℕ)  :=
  min (S i «k» (false,i)) (S i «k» (true,i)) - segreLoss K

/--
Determinant estimate consequence for the Segre application.
Here s, a and e can vary by line but not input; d is the floor site,
h j the site of all queries at line j. a j is the exposure for every
input at line j (i.e. negative derivative of single-input price in score).
The `Bonus` hypothesis calls for monomial membership with gain
`e j / b * segreCount`. Zero-e lines need no gains.
-/
class SegreTheory  where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {p Ω} «u» (L: Ω → LocalModel «B» p) b
      (rate: Rate «u» L b)
      {«J» } [Fintype «J»] [DecidableEq «J»]
      {K } «S» d h (s a e : «J» → ℝ)
      («M» : Legs «J» (Bool × Fin K) L) : (Q j OVal s j) → (Q j e j ≤ s j) → (Q j Z e j) →
          (Q j Z a j) → (Q i Exposed «u» L b F «S» i d h s a) → (Bonus «u» L b
          (k s) «M» names ω j «k» e j / b ω * segreCount «k») → Asymptotic.const _
          ((2*K - √ M 2 K)/2 * S j e j * a j) ≤
      multiCost «u» L «S» d h «M» - multiCost «u» L «S» d h (plain L b k s)

/--
The pricing-penalty inequality. Applies to an arbitrary context under the
typedness and strict valuation hypotheses on the power argument Z. The
conclusion charges the weak composition loss bound `G` (continuous at the required
point only) and charges for the floor tap by including that tap on the right.
-/
class PenaltyTheory  where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {p Ω} «u» (L: Ω → LocalModel «B» p) b
      (rate: Rate «u» L b)
      {«X» : Ω → Type} [Q ω Finite <| «X» ω] [Q ω Nonempty <| «X» ω]
      (A : Q ω Env _) (c : Q ω Body V L ω lab _) «S» («Z» : Q ω «X» ω → «B»)
      d h s (hd : d < h) (hs : OVal s)
      (pen : Ω → ℕ → ℝ) «G» (ct : ContinuousAt «G» (0, C h d*S.mass/s))
      (ok : tail ω «u» V c ω Sep ∧ V A ω Typed «S» F «Z» ω ∧
        (Q x V L ω av G «Z» ω x < exp (-cap s F b ω)) ∧
        pen ω 0 = 0 ∧ Monotone F pen ω ∧
        ∀ n [NeZero n] «k»,𝔼 «w» : WeakComposition n «k»,pen ω F w.val 0 ≤ «G» (1/b ω, «k»/n/b ω)) :
    Asymptotic.mk «u» (ν ω c ω + (Leg.series _ F «Z» ω 0).atSite F up h |>.cost <| A ω) ≤
      Asymptotic.mk «u» (ν ω c ω + (Leg.series _ F «Z» ω <| pen ω).atSite F up h +
          Body.tap _ F up d F «Z» ω |>.cost <| A ω) +
      Asymptotic.const «u» F «G» (0, C h d*S.mass/s)
section
open  Profile MeasureTheory Segre ProbeCalculus
variable {Ω} («u» : Ultrafilter Ω) (L : Ω → LocalModel «B» p) (b «S») (d h : ℝ) [Costs]

omit [Costs] in
theorem roof_eq s r : roof (k h) s r = max C h cap F s () r 0 := by
  simp [roof, max_comm]

/-- Single positive score on a vertical line. -/
theorem exposed [Bose] (hb : Tendsto b «u» atTop) s : d < h → OVal s () → Exposed «u» L b «S» F up d
    (k up h) s k C h d*S.mass/s () :=
  by
  let localVal := up d
  let localVal' := up h
  have auxLemma _ s : OVal s () → oneCost «u» L b «S» localVal
    (k localVal') s =
      Asymptotic.pack «u» _ ν ω (L ω |>.ask «S» localVal localVal' <| s .. / b ω).len
  have auxLemma (L : LocalModel «B» p) s i :
    L.queryLeg .id s i =
      Leg.power ..
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl
  intro hs
  let f ω i := L ω |>.queryBody .id localVal localVal' (s () / b ω) i |>.cost <| Env.atom «S» _
  refine Eq.trans G Eq.trans J (Asymptotic.pack_mk «u» _ f).symm J
  simp [oneCost, f, LocalModel.queryBody, auxLemma]
  rfl
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_ge_atTop 0] with ω hω
  rw [LocalModel.ask, LocalModel.query_def,
    Probe.len_ofBody _ <| LocalModel.BoseImpl.valid_query <| by positivity]
  rintro hd hs ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := k h-d
  have der := (Segre.exposure H s (names _ _ _ rfl) _ hh hs).2.const_mul S.mass
  rw [(by
    rw [show C h d / s _ = (s () / C h d)⁻¹ from by simp,
      ← logHaar_integral_Ioi_inv <| by positivity, ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [logHaar_ae_pos] with r hr
    simp  [Segre.load, roof_eq, div_le_iff₀ hr,
       div_le_iff₀' hh, Set.indicator] : ∫ r, Segre.load (k C h d) s
 .. ∂logHaar = C h d / s ()), mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine receipt _ der J
  filter_upwards [lt_mem_nhds <| neg_lt_zero.mpr hs] with t ht
  let t'  := s + Pi.single () t
  have hp : OVal t' ()
  simpa [t'] using neg_lt_iff_pos_add'.mp ht
  apply (congrArg₂ _ W auxLemma hb t' hp
    <| auxLemma hb s hs).trans
  apply map_sub .. |>.symm.trans
  apply Eq.trans _ <| Asymptotic.outer_const ..
  rw [← Asymptotic.mk_eq_const.mpr <| Bose.tends_μ L «S» hb <| (radial_roof H t' <| by
    grind).logIntegrable_sub
    (radial_roof H s <| by grind) _ μ _ hr by
      simpa  using roof_lip H s _ t 0 hr, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with ω hω
  have «cap» := L ω |>.bose
  simp  [H, roof_eq]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) <| cap.integrable_hinge _ _ _ hs,
    map_sub, ← cap.cap_ask _ _ _ hω hp, ← cap.cap_ask _ _ _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]
end
namespace Rear
open Body Matrix

variable (L : LocalModel «B» p) («k»)

  {I «J» : Type} [Fintype I]

def rows («S» : I → Sector) : Rows <| I → L.R «k» where
  ι := I
  tag := «S»
  α _ := L.R «k»
  equiv := .refl _
variable («S» : I → Sector) (d) (h : «J» → Plane) (r)

def scene : Scene L.lab (I → L.R «k») I «J» where
  c := view L.lab <| rows L «k» «S» |>.backs r
  h
  z i x := L.lift «k» <| x i
  d
  int _ _ := L.lift_av _

theorem symmetry {q}: L.threshold «k» ≤ exp (-q) → (scene L «k» «S» d h r).Symmetry q F L.S «k»:= by
  have auxLemma {n } «G» (h : Iso L.av «G») (m : R r s «G» r s ∈ L.S «k») :
    ∃ e: Equiv.Perm <| Fin n → L.R «k»,R x r L.av
        ((G.val *ᵥ L.lift «k» ∘ x) r - L.lift «k» G e x r) ≤ L.threshold «k»
  let z x := G.val *ᵥ L.lift «k» ∘ x
  have hz x r : z x r ∈ L.S «k»
  unfold z mulVec
  exact L.S «k» |>.sum_mem μ s _ L.S «k» |>.mul_mem (by grind) <| L.lift_mem _
  let f x := L.red «k» ∘ z x
  use Equiv.ofBijective f <| Finite.injective_iff_bijective.mp <| by
    intro x y he
    funext r
    rw [← L.red_lift <| x r, ← L.red_lift <| y r, L.red_eq_iff F L.lift_mem _ <| L.lift_mem _]
    have b s := (L.red_eq_iff (by grind) <| by grind).mp <| congrFun he s
    simpa [z] using close_mul L.ultra h.inv V L.threshold_pos «k» le b r,μ x r X L.red_eq_iff
        (by grind) F L.lift_mem _ mp V L.red_lift _ symm
  intro hq n «G»
  choose g hg using ν i auxLemma _ («G».2 i).1 («G».2 i).2
  let c := Equiv.piComm fun T _ F Fin n T _ I => L.R «k»
  refine receipt (c.trans <| Equiv.piCongrRight g |>.trans c.symm) J names x i s hg .. |>.trans hq
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ <| tap_mono _ _ <| by simp
  simp  [copies, scene, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  exact congrFun (g i |>.injective <| funext (he · a' ha i hi)) s
variable [Fintype «J»]
variable («M» : «J» → Leg L.lab (I → L.R «k»))

def front :=
  tap L.lab d id + S j V «M» j atSite F h j

def cost :=
  front L «k» d h «M» |>.cost <| .pi ν i Env.atom F «S» i _
variable [Costs]

theorem tendsto «M» :
    Tendsto (ν r (scene L «k» «S» d h r |>.body «M»).ord - r * (rows L «k» «S»).base)
      atTop <| 𝓝 <| cost L «k» «S» d h «M» := by
  apply (Costs.tendsto_cost Res rows <| sep_tap _ |>.add_right _).congr
  simp  [Scene.body, Scene.base, scene, backed]
  grind

def oneBody (s : «J» → ℝ)  :=
  tap L.lab d id + S j (Leg.power L.lab <| L.lab.scl F s j • L.lift «k»).atSite F h j

theorem cost_raw s : Z s → cost L «k» «S» d h (scene L «k» «S» d h r |>.raw s) =
      S i (oneBody L «k» d h <| s i).cost G Env.atom F «S» i _ := by
  intro hs
  have hb i : (oneBody L «k» d h <| s i).Sep := sep_tap _ |>.add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ J
  rw [Leg.comap_power]
  rfl
  exact (L.int.mul_mem F L.lab.scl_mem_int.mpr Res hs <| L.lift_av ·)
