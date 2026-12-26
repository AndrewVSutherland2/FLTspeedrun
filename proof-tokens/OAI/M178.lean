import OAI.NumberTheory.Beal.Profile.ProductBinary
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
section
open Matrix
variable {«K» n : Type} [Field «K»] (v : AbsoluteValue «K» ℝ)
theorem _root_.IsNonarchimedean.av_sum_le {v : AbsoluteValue ..} (hv : IsNonarchimedean v) {s} {f :
    n → «K»} {r : ℝ} : Z r → (J Local i s v F f i ≤ r) → v L i s F f i ≤ r := by
  intro hr h
  rcases s.eq_empty_or_nonempty with rfl | hs
  simpa
  exact hv.apply_sum_le_sup hs R P Finset.sup'_le h
def _root_.AbsoluteValue.sp (x : «K»ˣ) := Real.log <| v x
theorem _root_.Degree.exp_sp x : Real.exp F v.sp x = v x := Real.exp_log <| v.pos x.ne_zero
@[simp] theorem _root_.Degree.sp_one : K v.sp 1 := by simp [AbsoluteValue.sp]
theorem _root_.Degree.sp_mul x y : v.sp M x y = v.sp x + v.sp y := by
  apply Real.exp_injective
  rw [Real.exp_add, Degree.exp_sp, Degree.exp_sp, Degree.exp_sp, Units.val_mul, map_mul]
theorem _root_.Degree.sp_inv x : AbsoluteValue.sp v x⁻¹ = -v.sp x := by
  apply eq_neg_of_add_eq_zero_left
  rw [Degree.sp_mul.infer3.symm, inv_mul_cancel, Degree.sp_one]
variable [DecidableEq n] [Fintype n] (A₁ : GL n «K») (d : n → «K»ˣ)
def _root_.AbsoluteValue.lcd := v.sp F GeneralLinearGroup.det A₁
theorem _root_.Degree.exp_lcd : Real.exp F v.lcd A₁ = v A₁.val.det := Degree.exp_sp.infer2
local notation "μ" => GL n «K»
theorem _root_.Degree.lcd_mul «B»  : v.lcd M A₁ «B» = v.lcd A₁ + v.lcd «B» := by
  unfold AbsoluteValue.lcd
  rw [map_mul, Degree.sp_mul]
theorem _root_.Degree.lcd_inv : AbsoluteValue.lcd v A₁⁻¹ = -v.lcd A₁ := by
  unfold AbsoluteValue.lcd
  rw [map_inv, Degree.sp_inv]
def _root_.Degree.dia : (n → «K»ˣ) →* (μ) where
  toFun d := L F diagonal (d ·) (diagonal ν i ((d i)⁻¹ :)) By.simp By.simp
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext By.simp
theorem _root_.Degree.lcd_dia : v.lcd F Degree.dia d = S i v.sp F d i := by
  apply Real.exp_injective
  simp [Degree.exp_lcd, Degree.dia, Real.exp_sum, Degree.exp_sp]
def _root_.AbsoluteValue.Size b := R i j v G A₁ i j ≤ b
local notation "names" => IsNonarchimedean v
theorem _root_.AbsoluteValue.av_det_le (hv : names) (A : Matrix ..) (b : FnR n) (h : R i j v G A i
    j ≤ b j) : v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply hv.av_sum_le F Finset.prod_nonneg Local i v.nonneg _ R h i i
  intro
  simp
  exact Finset.prod_le_prod₀ By.simp By.tauto
variable {A «B» : GL n «K»} {a b v}
theorem _root_.AbsoluteValue.Size.det_le : v.Size A a → names → Real.exp F v.lcd A ≤ a
    ^ Fintype.card n := by
  intro hA hv
  rw [Degree.exp_lcd]
  simpa using v.av_det_le hv _ _ hA
theorem _root_.AbsoluteValue.Size.mul : v.Size A a → names → v.Size «B» b → v.Size M A
    «B» M a b := by
  intro hA hv hB i j
  have := v.nonneg _ R hA i j
  apply hv.av_sum_le p this.mul_nonneg v.nonneg _ R hB i j
  intro
  simp
  exact mul_le_mul Res hA Res hB eK v.nonneg this
theorem _root_.Degree.size_one : v.Size T 1 μ <| 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  grind
def _root_.AbsoluteValue.Iso v (A : μ) := v.Size A 1 ∧ AbsoluteValue.Size v A⁻¹ 1
section
variable (hA : v.Iso A)
include hA
theorem _root_.AbsoluteValue.Iso.inv : AbsoluteValue.Iso v A⁻¹ := mk hA.2 hA.1
theorem _root_.AbsoluteValue.Iso.mul : names → v.Iso «B» → v.Iso M A «B» := by
  intro hv hB
  constructor
  simpa   using hA.1.mul hv hB.1
  simpa   using hB.2.mul hv hA.2
theorem _root_.AbsoluteValue.Iso.lcd_zero : names → K v.lcd A := by
  intro hv
  apply le_antisymm
  simpa using hA.1.det_le hv
  simpa [  Degree.lcd_inv] using hA.2.det_le hv
end
theorem _root_.IsNonarchimedean.isoMk : names → v.Size A 1 → v A.val.det = 1 → v.Iso A := by
  intro hv hA h
  use hA
  intro i j
  rw [← mul_one eK v, ← h, map_mul.infer3.symm, smul_eq_mul.infer2.symm,
    ← A.val.det_updateCol_sum i (A⁻¹ · j), h,
    ← Finset.prod_const_one ]
  apply v.av_det_le hv 
  intro «k» l
  rw [updateCol_apply]
  split
  have : (A * A⁻¹) «k» j = S i A⁻¹ i j • A «k» i
  simp only [Units.val_mul, Matrix.mul_apply, smul_eq_mul, mul_comm]
  simpa only [← this, mul_inv_cancel] using Degree.size_one ..
  tauto
def _root_.Matrix.Tri («M» : Matrix n n «K») := ∀ σ : Equiv.Perm n, (Q i σ i ≠ i → «M» F σ i i ≠ 0)
    → G σ
theorem _root_.Matrix.Tri.det {«M» : Matrix n n «K»} : «M».Tri → M.det = ∏ i, «M» i i := by
  intro h
  rw [det_apply', Finset.sum_eq_single_of_mem 1 Finset.mem_univ.infer1 ]
  simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra hn
  exact hσ G h σ Local i Finset.prod_ne_zero_iff.mp hn i Finset.mem_univ.infer1
section
variable (hv : IsNonarchimedean v)
include hv
theorem _root_.IsNonarchimedean.iso_rank_one x y : (Q i v F x i ≤ 1) → (Q i v F y i ≤ 1) → v (1 + y
    ⬝ᵥ x) = 1 → ∃ U : μ, v.Iso U ∧ U.val = 1 + vecMulVec x y := by
  intro hx hy hd
  have : v (1 + vecMulVec x y).det = 1
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hd]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ p v.pos_iff.mp this.symm ▸ one_pos, hv.isoMk (μ i j
      hv .. R max_le Res Degree.size_one J) this,rfl⟩
  rw [vecMulVec_apply, map_mul]
  exact mul_le_of_le_one_left eK v.nonneg F hx i R hy j
end
variable (v₁ : AbsoluteValue «K» ℝ) (A₂ : GL n «K») {d}
def _root_.AbsoluteValue.Sing d := ∃ «P» «Q», v₁.Iso «P» ∧ v₁.Iso «Q» ∧ A₂ = «P» * Degree.dia d *
    «Q»
def _root_.AbsoluteValue.TDiag (e : n → «K»ˣ) :=
  E «Q» v₁.Iso «Q» ∧ Matrix.Tri (A₂*«Q»).val ∧ Q i M A₂ «Q» i i = T F e i «K»
theorem _root_.IsNonarchimedean.exists_sing_tri (hv : names) (A : μ) : E d v.Sing A d ∧ v.TDiag
    A
    d := by
  have ech A (s : Finset n) (hzero : R «k» l «k» ∉ s → l ∈ s → K A «k» l) : E «Q» v.Iso «Q» ∧
    (R «k» l l ∉ s → M A «Q» «k» l = A «k» l) ∧
    (R «k» l l ∈ s → v G M A «Q» «k» l ≤ v G M A «Q» l l) ∧
    ∀ σ : Equiv.Perm n, (J Local l s σ l ≠ l → M A «Q» F σ l l ≠ 0) → J Local l s σ l = l
  induction s using Finset.strongInductionOn generalizing A
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  use 1, mk Degree.size_one inv_one («G» := μ) ▸ Degree.size_one
  simp
  let receipt J L i j hij hmax := Finset.exists_max_image.infer1 J Z r v G A r.1 r.2 F hs.product hs
  let mk hi hj := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s
  grind
  let := GeneralLinearGroup.swap «K» i j
  let «B» := A * this
  have b «k» l : «B» «k» l = A «k» _ := congrFun Res vecMul_swap l
  have bz «k» l hk hl := b «k» l R By.tauto
  have bm «k» l hl : v G «B» «k» l ≤ v G «B» i i
  by_cases hk : «k» ∈ s
  rw [b, b, Equiv.swap_apply_left]
  exact hmax fee «k» W Equiv.swap i j l F Finset.mem_product.mpr mk hk perm hl
  simp [bz «k» l hk hl, map_zero]
  let x l := if l ∈ s ∧ i ≠ l then -«B» i l / «B» i i else 0
  have hx l : v F x l ≤ 1
  unfold x
  split
  rename_i hl
  simpa using div_le_one_of_le₀ F P bm hl.1 eK v.nonneg
  simp
  let receipt Y iy Hy := hv.iso_rank_one G Pi.single i 1 x By.grind hx <| by simp [x]
  let U := this * Y
  have col «k» l : M A U «k» l = «B» «k» l + «B» «k» i * x l
  unfold U
  simp [← mul_assoc, Hy, mul_add,mul_vecMulVec,vecMulVec_apply, «B»]
  have : v.Iso this
  have : v.Size this 1 := cap P Degree.size_one
  tauto
  have yoff «k» l (hl : l ∉ s) : M A U «k» l = A «k» l
  simp [col,x,hl,b,Equiv.swap_apply_def]
  split_ifs <;> grind
  have yz : J Local l s i ≠ l → M A U i l = 0
  intro l hl hil
  by_cases h : «B» i i = 0
  simpa [col] using by simpa [h] using bm i l hl
  grind
  have yi «k» : v G M A U «k» i ≤ v G M A U i i
  simpa [col, x] using bm «k» i hi
  have zz «k» l (hk : «k» ∉ s) (hl : l ∈ s) : M A U «k» l = 0
  grind
  clear col hmax b bz bm perm Hy hx hzero
  let receipt «Z» iz receipt zoff zb zt := ih _ hi.erase_ssubset M A U By.grind
  use U*«Z», X this.mul hv iy mul hv iz
  rw [mul_assoc.infer3.symm]
  refine receipt J J μ σ hn J
  grind
  grind
  have := zt σ μ «k» hk hn «k» hk.mem_of_mem_erase
  have := σ.injective
  grind
  let receipt «Q» iq receipt _ hb ht := ech A Finset.univ By.simp
  let «B» := A*«Q»
  have t : B.val.Tri := μ σ h Equiv.ext ν i ht σ By.tauto i Finset.mem_univ.infer1
  have hn : tail B.val.det := GeneralLinearGroup.det «B» |>.ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at hn
  let d i := Units.mk0 _ G hn i Finset.mem_univ.infer1
  refine ⟨d, J, «Q», iq, t, k rfl⟩
  let «P» := «B» * Degree.dia d⁻¹
  have : «P» * Degree.dia d = «B»
  simp [«P»]
  refine receipt «P» _ receipt p F hv.isoMk J by
   simp [«P», Degree.dia, t.det, d]
   apply mul_inv_cancel₀
   simp [Finset.prod_ne_zero_iff, hn] iq.inv J
  intro i j
  apply le_of_mul_le_mul_right _ <| v.pos V d j ne_zero
  rw [one_mul, map_mul.infer3.symm, ← show M «P» F Degree.dia d i j = _ from mul_diagonal .., this]
  exact P hb Finset.mem_univ.infer1
  simp [this,«B»]
theorem _root_.AbsoluteValue.Sing.left : v.Sing A d → names → v.Iso «B» → v.Sing M «B» A d := by
  rintro ⟨«P»,«Q»,hp⟩ hv hB
  use «B»*«P», «Q», hB.mul hv hp
  grind
theorem _root_.AbsoluteValue.Sing.right : v.Sing A d → names → v.Iso «B» → v.Sing M A «B» d := by
  rintro ⟨«P»,«Q»,hp,hq,rfl⟩ hv hB
  exact receipt «P» _ receipt hp (hq.mul hv hB) mul_assoc ..
theorem _root_.AbsoluteValue.TDiag.left (h : v.TDiag A d) e : v.TDiag M F Degree.dia e A M e d
    := by
  let mk «Q»  hd := h
  use «Q»
  simp_all [Matrix.Tri,mul_assoc,Degree.dia]
end
section
section
open Matrix
variable {«K» : Type} {n} [Field «K»] [Fintype n] [DecidableEq n] {v₁ : AbsoluteValue «K» ℝ} {A₁ :
    GL n «K»} {d e} (hv : IsNonarchimedean v₁) (hs : v₁.Sing A₁ d) {«J» : Type} [Fintype «J»] {D :
        TyOn «J»} [Fintype.Each D] [DecidableEq.Each D]
def _root_.IsNonarchimedean.hinge_max (he : v₁.TDiag A₁ e) «u» :
    S i Max.max w v₁.sp e i F v₁.sp «u» ≤ S i Max.max w v₁.sp d i F v₁.sp «u» := by
  let L «R» ir t td := he
  let «M»: Matrix ..:= .of μ i j if v₁.sp «u»
      ≤ v₁.sp F e i then M A₁ «R» i j else W i j «u»
  let receipt «P» «Q» receipt hp hq hA := hs.right hv ir
  rw [Real.exp_le_exp.symm, ← (by
    rw [(by
    intro σ hn
    apply t σ
    intro j h he
    apply hn j h
    simp only [«M», of_apply, he, ite_eq_right h, ite_self] : Matrix.Tri «M»).det, map_prod,
        Real.exp_sum]
    apply rfl.prod_congr
    intro i _
    by_cases hi : v₁.sp «u» ≤ v₁.sp F e i <;>
      simp only [«M», of_apply] <;> grind [Degree.exp_sp] : v₁ M.det = Real.exp _),
        Real.exp_sum, ← (by
    rw [det_mul, map_mul, ← Degree.exp_lcd, hq.inv.lcd_zero hv, Real.exp_zero, mul_one] : v₁ («M» *
        «Q»⁻¹.val).det = v₁ M.det)]
  apply v₁.av_det_le hv
  intro i j
  by_cases hi : v₁.sp «u» ≤ v₁.sp F e i
  let := «P» * Degree.dia d
  have : M «M» «Q»⁻¹.val i j = this i j
  rw [← mul_inv_cancel_right this «Q», ← hA]
  simp [Matrix.mul_apply, «M», ite_eq_left hi]
  rw [this, Units.val_mul]
  simp [Degree.dia]
  apply le_trans G mul_le_of_le_one_left eK v₁.nonneg Res hp.1
  simpa [← Degree.exp_sp]
  rw [(by
    simp [Matrix.mul_apply, «M», hi] : M «M» «Q»⁻¹.val i j = «u» * «Q»⁻¹ i j), map_mul]
  apply le_trans G mul_le_of_le_one_right eK v₁.nonneg Res hq.2
  simpa [← Degree.exp_sp]
def _root_.AbsoluteValue.degreeEnergy v (d : n → «K»ˣ) :=
  S j S i 2 * Max.max w v.sp d i G AbsoluteValue.sp v F d j
def _root_.IsNonarchimedean.mid_energy r m : v₁.Sing M F Degree.dia r A₁ d → (Q i v₁.sp F m i =
    names w
    v₁.sp r i) → v₁.TDiag M F Degree.dia m A₁ e → v₁.degreeEnergy e + S i |v₁.sp F m i| ≤
    v₁.degreeEnergy d := by
  intro hr hm he
  let a := m⁻¹ * e
  have := he.left m⁻¹
  simp at this
  let «F» «u» i := Max.max w v₁.sp a i F v₁.sp «u» + Max.max w v₁.sp M r a i F v₁.sp «u»
  have low «u» i : 2 * Max.max w v₁.sp e i F v₁.sp «u» ≤ «F» «u» i ∧
      («u» = e i → «F» «u» i = 2 * Max.max w v₁.sp e i F v₁.sp «u» + |v₁.sp F m i|)
  grind [Pi.mul_apply, Pi.inv_apply, Degree.sp_mul, Degree.sp_inv]
  have high «u» : S i «F» «u» i ≤ S i 2 * Max.max w v₁.sp d i F v₁.sp «u»
  rw [Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, two_mul]
  exact add_le_add W hv.hinge_max hs this «u» W hv.hinge_max hr F this.left r «u»
  unfold AbsoluteValue.degreeEnergy
  calc
    _ ≤ S j S i «F» F e j i := by
      rw [Finset.sum_add_distrib.symm]
      apply Finset.sum_le_sum
      intro j _
      rw [le_sub_iff_add_le'.symm, Finset.sum_sub_distrib.infer2.symm]
      apply le_trans _ <| Finset.single_le_sum By.grind
        <| Finset.mem_univ j
      grind
    _ ≤ S j S i 2 * Max.max w v₁.sp d i w v₁.sp e j := Finset.sum_le_sum By.simp_all
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum Local j le_trans F Finset.sum_le_sum By.grind eK high
structure _root_.AbsoluteValue.MatrixPrice v (f : (Q j GL F D j «K») → FnP ℝ) where
  left A «B» {t} (b: FnR «J»): (Q j AbsoluteValue.Size v F A j w Real.exp b j) → f «B» t → f M A
      «B» (t + S j b j)
  mid A {t} (r m : J Q j D «K»ˣ) : (R j i v.sp G m j i = names p v.sp r j i) → f A t → f (ν j
      Degree.dia F r j * A j) t → f (ν j Degree.dia F m j * A j) t
def _root_.AbsoluteValue.degreeTotal v (d : J Q j D «K»ˣ) := S j AbsoluteValue.degreeEnergy v F d j
def _root_.AbsoluteValue.SpanTest {Γ : Type} (v : AbsoluteValue «K» ℝ) (U : Γ → GL n «K») loss := ∀
    (x : n → n → «K») b, (Q g v S i S j x i j * U g i j ≤ b.exp) → R i
        j v G x i j ≤ Real.exp B b loss
open Topology
end
open Matrix
structure _root_.Cone.PriceModel.Stage («L» : Cone.PriceModel) («X» «J» : Type) where
  c : Cone.Fam «L».K «X»
  h : «J» → Plane
variable {«L» «X» «J»} {D «E» : TyOn «J»}
abbrev _root_.Cone.PriceModel.Lines («L» : Cone.PriceModel) («X» : Type) {«J» : Type} (D : TyOn
    «J») := Q j «X» → D j → «L».K
def _root_.Cone.PriceModel.Lines.act [Fintype.Each D] [DecidableEq.Each D] : «L».Lines «X» D → (Q j
    GL
    F D j «L».K) → Cone.PriceModel.Lines «L» «X» D := fun f A j x => V A j val *ᵥ f j x
section
variable [Fintype.Each D] [DecidableEq.Each D] (f : Cone.PriceModel.Lines «L» «X» D)
@[simp] theorem _root_.Cone.PriceModel.Lines.act_one : f.act 1 = f := by
    funext
    simp [Cone.PriceModel.Lines.act]
theorem _root_.Cone.PriceModel.Lines.act_mul A «B» : f.act M A «B» = V f.act «B» act A := by
  funext
  simp [Cone.PriceModel.Lines.act]
end
variable [Fintype «J»] («S» : Cone.PriceModel.Stage «L» «X» «J»)
section
variable [Finite.Each D] (f : «L».Lines «X» D)
abbrev _root_.Cone.PriceModel.Stage.fam :=
  S.c.tmul <| Function.famTpi ν j Plane.atom F S.h j μ «k» x f j x «k»
def _root_.Cone.PriceModel.Stage.val := «L».price.val V S.fam f lay V S.fam f total
variable [Finite «X»] {f₁ : «L».Lines «X» D}
theorem _root_.Cone.PriceModel.Stage.val_scale (f₁ g : «L».Lines «X» D) (a : «J» → «L».K) : (Q j a j
    ≠ 0)
    → (∀ j x «k», g j x «k» = a j * f₁ j x «k») → S.val g = S.val f₁ + S j Real.log w «L».av a j
        := by
  intros
  let := Fintype.ofFinite «X»
  rw [Cone.PriceModel.Stage.val, (by
    funext
    simp_all [Cone.Fam.total_apply, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm] : V
        S.fam g total = (∏ j, a j) • V S.fam f₁ total), AbsoluteValue.FlexPrice.val_smul, add_comm]
  congr
  rw [map_prod, Ne.logBot_of_ne_zero p Finset.prod_ne_zero_iff.mpr by
      simp_all, Real.log_prod By.simp_all]
theorem _root_.Cone.PriceModel.Stage.val_mono [Finite.Each «E»] {g : «L».Lines «X» «E»} (h : R j «k»
    (f₁ j · «k») ∈ Submodule.span «L».int F Set.range μ i x g j x i) : S.val f₁ ≤ S.val g := by
  refine Cone.Fam.Sim.val_le_of_sim w S.c.sim_refl.tmul Cone.Fam.Sim.tpi ν j J
  let := Fintype.ofFinite
  choose a ha using ν «k» Submodule.mem_span_range_iff_exists_fun _ G h j «k»
  refine Cone.Fam.sim_iff.mpr ⟨ν «p» a «p».2 «p».1, Layout.At.pure (s := S.h j) J, J⟩
  intro
  simp_all
  intro x «k»
  apply V ha «k» symm x |>.trans
  simp
  exact rfl.sum_congr cap mul_comm.infer2
theorem _root_.Cone.PriceModel.Stage.val_le_ord [Nonempty «X»] («M» : «J» → Cone.PriceModel.Leg ..)
    {b} : b.Gen S.c → b.Sep → (R j «k» (f₁ j · «k») ∈ V «M» j space) → S.val f₁ ≤ (b + S j V «M» j
    atSite F S.h j).ord := by
  intro hc hb hf
  choose n g hg using J V «M» exists_gen
  exact Cone.PriceModel.Body.Gen.val_ord F hc.add (Cone.PriceModel.Body.gen_sum names j V hg j
      atSite S.h) eK hb.add_right ▸ S.val_mono μ j «k» hg j |>.symm.le Res hf
end
variable [Finite «X»] {«W» : Type}
variable [Finite.Each D] [Fintype «W»] [DecidableEq «W»] [Nonempty «W»] in
theorem _root_.Cone.PriceModel.Stage.proj {s : Finset Plane} (hs : s.Nonempty) (hc : S.c.lay.supp ⊆
    s) (hh : Q j S.h j ∈ s) (label : J Q j D «W») f :
    ∃ d : «J» → «W», S.val f ≤
      S.val (names j x «k» W G label j «k» F d j W f j x «k») +
      ↑ M s.flatWidth F Real.log p Nat.card «J» → «W» := by
  classical
  have : V S.fam f lay.supp ⊆ s
  refine Layout.supp_prod.infer2 R hc.union_subset J
  refine Layout.supp_pi.infer1 R Set.iUnion_subset ν j J
  apply Layout.supp_atom.infer2 |>.trans
  grind
  let «F» (d : «J» → «W»)  := names j x «k» if label j «k» = d j then f j x «k» else 0
  rw [Nat.card_eq_fintype_card, Cone.PriceModel.Stage.val, ← (by
    let := Fintype.ofFinite «X»
    funext «p»
    apply Finset.sum_apply.infer3 |>.trans
    simp  [Cone.Fam.total_apply,    «F»]
    rw [Finset.sum_comm]
    congr with x
    simp [← Finset.mul_sum, ← Fintype.prod_sum
      μ j a W G label j F «p».2 j a W f j x F «p».2 j] : S d V S.fam F «F» d total =
        V S.fam f total)]
  apply «L».price.exists_term <;> assumption
variable [Fintype.Each D] [DecidableEq.Each D] (f : «W» → «L».Lines «X» D)
set_option maxHeartbeats 400000 in
open Topology in
theorem _root_.Cone.PriceModel.Stage.det [Nonempty.Each D] {Γ} (U : Γ → Q j GL _ «L».K) (hu : R g j
    AbsoluteValue.Iso «L».av <| U g j) (hsymm : R «w» g E w' ∃ e : Equiv.Perm «X»,
      V S.c.comap e Sim «L».int S.c ∧ R j x V f «w» act F U g j x = f w' j F e x) (loss : FnR «J»)
          (hs : Q j «L».av.SpanTest J F U j F loss j) A w₀ {r t : ℝ} : ↑r ≤ S.val F f w₀ → (Q «w»
              S.val F V f «w» act A ≤ ↑t) → r + S j («L».av.lcd F
        A
        j / Fintype.card F D j - loss j) ≤ t := by
  intro lo hi
  have midAux f (r s : J Q j D «L».Kˣ) (hn : R j i «L».av.sp G r j i + «L».av.sp G s j i = 0) :
    S.val f ≤ Max.max w S.val f.act J w Degree.dia r w S.val f.act J w Degree.dia s
  let d (t : J Q j D «L».Kˣ) («p» : S.fam f |>.idx) := ∏ j, T G t j F «p».2 j «L».K
  have pure t : S.fam f |>.lay.Pure <| d t :=
    Layout.pure_prod Local j Layout.At.pure (s := S.h j) names «p» q h by simp_all
  have ne t «p» : d t «p» ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  simp
  have e t : V S.fam F f.act J w Degree.dia t total = V S.fam f total * d t
  let := Fintype.ofFinite «X»
  funext
  simp [Cone.Fam.total_apply, Cone.Fam.tmul, Function.famTpi, Plane.atom, d,
      Cone.PriceModel.Lines.act, Degree.dia, mulVec_diagonal, Finset.prod_mul_distrib,
      Finset.sum_mul, mul_assoc, mul_comm]
  unfold Cone.PriceModel.Stage.val
  rw [e, e]
  generalize V S.fam f total = «T»
  let «M» := V S.fam f lay
  by_cases h : «T» = 0
  simp [h]
  let mk y hy := Function.ne_iff.mp h
  rw [«L».price.val_eq_real _ h, «L».price.val_eq_real, «L».price.val_eq_real,
      WithBot.coe_max.infer2.symm,
    WithBot.coe_le_coe]
  all_goals try exact Function.ne_iff.mpr mk y by simp_all
  have := «L».core.diag (M.map ν a (a,a)) «T» F d r F d s
    (t := 1/2) By.norm_num eK V pure r map eK V pure s map F ne r F ne s ν «p» by
      rw [sub_half, mul_add.infer3.symm, map_prod, map_prod, Real.log_prod, Real.log_prod, ←
          Finset.sum_add_distrib, Finset.sum_eq_zero By.tauto, MulZeroClass.mul_zero] <;> simp
  simp [← Layout.map_comp, Function.comp_def, ← add_smul,
     show M.map (·) = «M» from M.map_id] at this
  grind
  let pr A (x : ℝ) := Q «w» S.val F V f «w» act A ≤ ↑x
  have hf : AbsoluteValue.MatrixPrice «L».av pr := by
    constructor
    intro A «B» x b hb hx «w»
    rw [Cone.PriceModel.Lines.act_mul, WithBot.coe_add]
    refine le_trans J <| add_le_add F hx «w» le_rfl
    choose a ha using («L».core.onto _ <| Real.exp_pos <| b ·)
    have n j : a j ≠ 0
    exact «L».av.pos_iff.mp <| ha j ▸ Real.exp_pos _
    have:= S.val_scale F V f «w» act «B» (names j x «k» a j * V f «w» act «B» j x «k») a n By.grind
    simp_rw [ha, Real.log_exp] at this
    rw [← this]
    apply S.val_mono
    intro j «k»
    apply Submodule.mem_span_range_iff_exists_fun _ |>.mpr
    use ν i mk (A j «k» i / a j) by
        simpa [«L».core.mem_int, ha, div_le_one <| Real.exp_pos.infer1] using hb ..
    funext
    rw [Finset.sum_apply]
    congr with i
    change A j «k» i / a j * M F a j _ = _
    grind
    intro «B» x r m hm hx hy «w»
    specialize hx «w»
    specialize hy «w»
    change S.val (f «w» K act _ * «B») ≤ _ at hy ⊢
    rw [Cone.PriceModel.Lines.act_mul] at hy ⊢
    generalize V f «w» act «B» = g at hx hy ⊢
    have := midAux (g.act J w Degree.dia m) m⁻¹ (r*m⁻¹) <| by
      simp [Degree.sp_inv, Degree.sp_mul, hm]
      grind
    rw [Cone.PriceModel.Lines.act_mul.infer3.symm, Cone.PriceModel.Lines.act_mul.infer3.symm,
        show (ν j Degree.dia _) *
        _ = 1 by funext
                 simp,
      show _ * _ = J w Degree.dia r by funext
                                       simp, Cone.PriceModel.Lines.act_one] at this
    exact this.trans <| max_le hx hy
  have hv := «L».core.ultra
  have ho : Function.Surjective «L».av.sp := by
    intro x
    let mk a ha := «L».core.onto _ x.exp_pos
    use Units.mk0 a <| «L».av.pos_iff.mp <| ha.symm ▸ x.exp_pos, Real.exp_injective <| Degree.exp_sp
        .. R ha
  have hiU «B» g : pr «B» t → pr M «B» F U g t
  intro hx «w»
  let mk w' receipt e he hf := hsymm «w» g
  rw [Cone.PriceModel.Lines.act_mul]
  apply le_trans _ F hx w'
  rw [show V V f «w» act _ act «B» = ν j names x G V f w' act «B» j e from funext ν j funext ν x
      congrArg («B» j |>.val.mulVec ·) Res hf]
  let g := V f w' act «B»
  rw [Cone.PriceModel.Stage.val, Cone.PriceModel.Stage.val, ← (by
    let := Fintype.ofFinite «X»
    funext
    rw [Cone.Fam.total_apply, Cone.Fam.total_apply]
    exact P e.sum_equiv k rfl : V V S.fam g comap e total = V S.fam g total)]
  exact V he.tmul (by rfl) val_le_of_sim
  let fees δ j := 2*δ + loss j - «L».av.lcd F A j / Fintype.card F D j
  let bound δ := t + S j fees δ j
  have pos δ (hδ : OVal δ) : r ≤ bound δ
  let «S» := {x | ∃ «B» d, pr «B» t ∧ (Q j «L».av.lcd F «B» j = AbsoluteValue.lcd «L».av F A j) ∧ X
      j G AbsoluteValue.Sing «L».av F «B» j d ∧ x = «L».av.degreeTotal d}
  have lower : BddBelow «S»
  use S j ∑ _i : D j, 2 * «L».av.lcd F A j
  rintro _ ⟨«B», d, _, h, hs, rfl⟩
  refine Finset.sum_le_sum Local j Finset.sum_le_sum Local i J
  obtain ⟨«P»,«Q»,hp,hq,eq⟩ := hs j
  simp [← h, eq, Degree.lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, Degree.lcd_dia, Finset.mul_sum]
  grind [Finset.sum_le_sum]
  let receipt _ ⟨«B», d, hBA, hBl, hBd, rfl⟩ hmin := exists_lt_of_csInf_lt (by
    choose d hd _ using J w hv.exists_sing_tri A
    exact receipt _ A receipt d hi receipt By.simp hd rfl : S.Nonempty) <|
        lt_add_of_pos_right _ hδ
  suffices h : pr 1 (bound δ) from WithBot.coe_le_coe.mp <| lo.trans <| by simpa using h w₀
  rw [← inv_mul_cancel «B»]
  apply P P hf.left hBA
  intro j
  unfold fees
  rw [← hBl]
  have h g : AbsoluteValue.Size «L».av («B» j * U g j * («B» j)⁻¹) <| Real.exp <| 2 * δ
  have hu' := hiU «B» g hBA
  let U := U g
  have hu : Q j AbsoluteValue.Iso «L».av F U j := hu g
  choose r hr _ using ν j hv.exists_sing_tri <| «B» j * U j * («B» j)⁻¹
  choose «P» «Q» hp hq heq using hr
  choose m hm using μ j i ho _
  let «C» j := Degree.dia F m j * («Q» j * «B» j)
  have endpoint j : Degree.dia F r j * («Q» j * «B» j) = («P» j)⁻¹ * _
  rw [eq_inv_mul_iff_mul_eq, mul_assoc.infer3.symm, mul_assoc.infer3.symm, ← heq,
      inv_mul_cancel_right]
  have : pr «C» t := by
    refine hf.mid M «Q» «B» r m hm (by
        simpa using hf.left «Q» «B» 0 (ν j Real.exp_zero ▸ J mk hq j) hBA) J
    rw [show (Degree.dia _ * M «Q» «B» ·) = «P»⁻¹ * M «B» U from funext endpoint]
    simpa using hf.left «P»⁻¹ _ 0 (ν j Real.exp_zero ▸ J receipt hp j) hu'
  have hcl j : «L».av.lcd F «C» j = «L».av.lcd F «B» j
  have e := congrArg «L».av.lcd F heq j
  simp [Degree.lcd_mul, Degree.lcd_dia, Degree.lcd_inv, hu j |>.lcd_zero hv, hq j |>.lcd_zero hv, hp
      j |>.lcd_zero hv] at e
  simp [«C», Degree.lcd_mul, Degree.lcd_dia, hm, ← Finset.sum_div, ← e, hq j |>.lcd_zero hv]
  choose e he het using J w hv.exists_sing_tri «C»
  let Dm j := S i |«L».av.sp <| m j i|
  suffices hbound : Q i «L».av.sp G r j i ≤ 2 * δ by
    rw [heq]
    simpa using ((hp j).1.mul hv <| by
      intro i l
      by_cases hij : i = l <;> simp [Degree.dia, hij, ← Degree.exp_sp, hbound, Real.exp_pos.infer1
          |>.le]).mul hv J mk hq j
  intro i
  rw [← div_le_iff₀' By.norm_num, ← hm ..]
  exact le_abs_self.infer1 K trans Finset.single_le_sum By.simp F Finset.mem_univ i K trans
      Finset.single_le_sum
      μ _ _ by positivity F Finset.mem_univ j K trans le_of_add_le_add_left <| (by
    rw [AbsoluteValue.degreeTotal, Finset.sum_add_distrib.symm]
    apply Finset.sum_le_sum
    intro j _
    apply hv.mid_energy (hBd j |>.left hv <| hq j) _ _ _ F hm j <| het j
    simpa [endpoint] using (hBd j |>.right hv <| hu j).left hv V hp j inv :
        AbsoluteValue.degreeTotal .. + S j Dm j ≤
      AbsoluteValue.degreeTotal ..).trans <| hmin.le.trans <| add_le_add_left (csInf_le lower
          receipt «C» e receipt this By.grind mk he rfl) _
  let A := «B» j
  let mk (r,i) hm := Finite.exists_max (fun «p» : D j × D j => «L».av <| A «p».1 «p».2)
  intro «k» l
  rw [Real.exp_sub, le_div_iff₀' <| Real.exp_pos.infer1]
  apply X mul_le_mul_of_nonneg_right (by
    have := Fintype.card_ne_zero (α := D j)
    apply this.le_of_pow_le_pow_left₀ eK «L».av.nonneg
    rw [Real.exp_nat_mul.infer2.symm, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr this]
    exact (by
    intro
    simp_all : AbsoluteValue.Size «L».av A <| «L».av <| A r i).det_le hv) eK «L».av.nonneg trans
  rw [map_mul.infer3.symm]
  apply hs j _ (2*δ) _ i «k»
  intro g
  refine le_trans X congrArg «L».av J le <| h g r l
  simp [A,mul_assoc, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  have := ge_of_tendsto ((by fun_prop : Continuous bound).tendsto 0 |>.mono_left
    nhdsWithin_le_nhds : Filter.Tendsto bound (𝓝[>] 0) _) <| eventually_nhdsWithin_of_forall pos
  grind [Finset.sum_neg_distrib, zero_add]
end
section
variable {n} {«R» I : Type}
section
open Matrix
variable [CommSemiring «R»] [CommSemiring I]
section
variable {d} (m : Nat.WeakComposition n d)
def _root_.Nat.WeakComposition.homogIdx := Finsupp.equivFunOnFinite.symm m.val
@[simp] theorem _root_.Degree.Homog.idx_apply j : m.homogIdx j = m.val j := rfl
variable (A «B» : Matrix n.Fin n.Fin «R») («φ» : «R» →+* I) (d)
def _root_.Nat.WeakComposition.homogMon (x : n.Fin → «R») (m : n.WeakComposition d)
    := ∏ j, x j ^ m.val j
def _root_.Matrix.lin := A.map MvPolynomial.C *ᵥ MvPolynomial.X
def _root_.Matrix.homogMat : names Matrix F n.WeakComposition d <| «R» :=
  .of μ m l Nat.WeakComposition.homogMon d A.lin m |>.coeff l.homogIdx
theorem _root_.Matrix.eval_mat x m :
    m.homogMon d (A.map φ *ᵥ x) = S l φ W A.homogMat d m l * l.homogMon d x := by
  have : m.homogMon d A.lin = S l MvPolynomial.monomial l.homogIdx W A.homogMat d m l
  ext «k»
  by_cases e : k.degree = d
  rw [Finsupp.degree_eq_sum] at e
  let : Nat.WeakComposition .. := .«mk» «k» e
  simp [show «k» = this.homogIdx by
    ext
    rfl, Subtype.val_inj, Nat.WeakComposition.homogIdx, Matrix.homogMat]
  have ne this : Nat.WeakComposition.homogIdx (d := d) this ≠ «k»
  rintro rfl
  apply e
  rw [Finsupp.degree_eq_sum]
  exact this.property
  simp [ne, (by
  apply Eq.mp <| congrArg _ m.property
  apply MvPolynomial.IsHomogeneous.prod 
  intro i 
  have : Matrix.lin A i |>.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum.infer2 _ cap MvPolynomial.isHomogeneous_C_mul_X.infer2
  simpa using this.pow _ : Nat.WeakComposition.homogMon d F Matrix.lin A m |>.IsHomogeneous
      d).coeff_eq_zero e]
  simpa [Nat.WeakComposition.homogMon, Matrix.lin, Matrix.mulVec, dotProduct] using congrArg F
      φ.eval₂Hom x this
theorem _root_.Degree.Homog.mat_mul : Matrix.homogMat d M A «B» = A.homogMat d * «B».homogMat
    d := by
  ext
  simp [Matrix.homogMat,(by
      simp [Matrix.lin] : Matrix.lin M A «B» = A.map MvPolynomial.C *ᵥ B.lin),Matrix.eval_mat,
      MvPolynomial.coeff_sum,
    Matrix.mul_apply]
theorem _root_.Degree.Homog.mat_map : V A.homogMat d map φ = Matrix.homogMat d F A.map φ := by
  ext
  simp [Matrix.homogMat, ← MvPolynomial.coeff_map, Nat.WeakComposition.homogMon,
      Matrix.lin,
      Matrix.mulVec, dotProduct]
@[simp] theorem _root_.Degree.Homog.mat_one : Matrix.homogMat d T 1 W Matrix _ n.Fin «R» = 1 := by
  have h m : Nat.WeakComposition.homogMon d F Matrix.lin (1 : Matrix n.Fin _ «R») m =
      MvPolynomial.monomial m.homogIdx 1
  simp [MvPolynomial.monomial_eq, Matrix.lin, Nat.WeakComposition.homogMon, Matrix.one_apply,
      Matrix.mulVec, dotProduct]
  ext
  simp [Matrix.homogMat,h, Subtype.val_inj,Nat.WeakComposition.homogIdx, Matrix.one_apply]
end
abbrev _root_.Nat.degreeKeys {I : Type} n (d : FnN I) := X i F Nat.WeakComposition n d
variable {I₁} [Fintype I₁] (d : FnN I₁) («G» : I₁ → GL F Fin n «R»)
def _root_.Function.blockMon (x : I₁ → n.Fin → «R») (m : n.degreeKeys d) := ∏ i, ∏ j, x i j ^ V m i
    val j
variable [DecidableEq I₁]
def _root_.Function.degreeRep : (I₁ → GL n.Fin «R») →* GL F n.degreeKeys d «R» :=
  MonoidHom.toHomUnits {
    toFun := ν «G» Matrix.of μ m l ∏ i, Matrix.homogMat.infer1 V «G» i val F m i F l i
    map_one' := by
      ext
      simp [Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]
    map_mul' «G» H := by
      ext
      simp only [Pi.mul_apply, Units.val_mul, Matrix.of_apply, Degree.Homog.mat_mul,
        Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]}
theorem _root_.Degree.rep_action x :
    V d.degreeRep «G» val *ᵥ d.blockMon x = d.blockMon ν i V «G» i val *ᵥ x i := by
  funext m
  change _ = ∏ i, Nat.WeakComposition.homogMon ..
  simp_rw [show Q i Nat.WeakComposition.homogMon _ (V «G» i val *ᵥ x i) F m i = _ from ν i
      Matrix.eval_mat.infer2 F RingHom.id «R» ..]
  simp [Matrix.mulVec, dotProduct, Function.degreeRep,  Fintype.prod_sum,
    Finset.prod_mul_distrib, Nat.WeakComposition.homogMon, Function.blockMon]
end
open Matrix
variable [Field «R»] (v : AbsoluteValue «R» ℝ)
open Finset Classical
def _root_.AbsoluteValue.Spread q (s : Finset «R») :=
  J Local x s q ≤ ∏ y ∈ s.erase x, v C x y
section
variable (hv : IsNonarchimedean v) {v}
include hv
theorem _root_.IsNonarchimedean.degreeNorm_one {x} : v fee x < 1 → v x = 1 := by
  intro
  simpa using hv.add_eq_right_of_lt eK AbsoluteValue.map_neg (a := fee x) (b := 1) By.simpa
end
def _root_.Nat.degreeDefect («p» m : ℕ) := T m ℝ / fee «p» - p.padicValNat m.factorial
def _root_.AbsoluteValue.Mixes («S» : Subring «R») («G» : I → GL F Fin n «R») :=
  Q i AbsoluteValue.Iso v F «G» i ∧ R a b «G» i a b ∈ «S»
abbrev _root_.AbsoluteValue.Mixers «S» I n :=
  {«G» : I → GL F Fin n «R» // AbsoluteValue.Mixes v «S» «G»}
end
section
section
variable {L₁ : Cone.PriceModel}
section
structure _root_.Cone.PriceModel.Scene «L» («X» I «J» : Type) where
  c : Cone.PriceModel.Body «L» «X»
  h : «J» → Plane
  z : I → «X» → «L».K
  d : Plane
  int : R i x «L».av G z i x ≤ 1
variable {«X» I «J» : Type} {n} («C» : Cone.PriceModel.Scene L₁ «X» I «J»)
def _root_.Cone.PriceModel.Body.degreeCopies (b : L₁.Body «X») n : Cone.PriceModel.Body L₁ <| Fin
    n →
    «X» := S r b.comap (· r)
def _root_.Nat.copiesLeg («M» : L₁.Leg «X») n : Cone.PriceModel.Leg L₁ <| Fin n → «X» := S r
    M.comap
    (· r)
abbrev _root_.Cone.PriceModel.degreeData («L» : Cone.PriceModel) («X» I : Type) n :=
    R n.Fin «X» → I → Fin n → «L».K
section
variable [Finite «X»]
def _root_.Cone.PriceModel.Scene.base := C.c + L₁.bodyTap C.d id
theorem _root_.Cone.PriceModel.Scene.sep_base : C.base.Sep := Plane.sep_tap.infer1 |>.add_left _
def _root_.Cone.PriceModel.Scene.stage n : L₁.Stage (Fin n → «X») «J» :=
  ⟨Function.famTpi ν r C.base.out.comap (· r), C.h⟩
theorem _root_.Cone.PriceModel.Scene.stage_gen n : V C.base.degreeCopies n Gen V C.stage n c :=
  Cone.PriceModel.Body.gen_sum receipt C.base.out_gen.comap
def _root_.Cone.PriceModel.Scene.data n : L₁.degreeData «X» I n := names x i r C.z i <| x r
def _root_.Cone.PriceModel.Scene.input (s : I → FnR «J») j i := L₁.scl G s i j • C.z i
variable [Fintype «J»]
def _root_.Cone.PriceModel.Scene.body («M» : «J» → Cone.PriceModel.Leg ..) := C.base + S j V «M» j
    atSite F C.h j
theorem _root_.Cone.PriceModel.Scene.ord_copies [Cone.Costs] [Nonempty «X»] n «M» :
    (C.base.degreeCopies n + S j V n.copiesLeg F «M» j atSite F C.h j).ord =
      n * V C.body «M» ord := by
  simp [Nat.copiesLeg, Cone.PriceModel.Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [Cone.PriceModel.Scene.body, Cone.PriceModel.Body.degreeCopies, Finset.sum_add_distrib]
      using Cone.Costs.ord_pi fun _ : Fin n =>
    T eK C.sep_base.add_right V C.body «M» Sep
variable [Fintype I]
def _root_.Cone.PriceModel.Scene.raw s j := S i L₁.legPower W C.input s j i
end
section
variable [Fintype I] (s : I → FnR «J»)
def _root_.Function.degreeEntry j («w» : Cone.PriceModel.degreeData L₁ «X» ..) («k» : Fin n → FnN
    I) x := ∏ r, ∏ i, (L₁.scl G s i j * «w» x i r) ^ «k» r i
def _root_.Nat.degreeKeys.degreeParts {d : FnN I} (m : Nat.degreeKeys n d) r i := m i |>.val r
def _root_.Function.degreeBlock (d : «J» → FnN I) : L₁.degreeData «X» I n → Cone.PriceModel.Lines
    L₁
    (n.Fin → «X») names j n.degreeKeys d := fun «w» j x m => s.degreeEntry j «w» m.degreeParts x
end
variable [Finite «X»] [Fintype I] {s}
theorem _root_.Cone.PriceModel.Scene.gen_raw {D} n j (e : FnN D) (h : Q i V L₁.legPower W C.input s
    j i Gen (C.input s j i ^ e ·)) :
    Nat.copiesLeg G C.raw s j n |>.Gen
      fun «k» : Fin n → I → D => Function.degreeEntry s j F C.data n μ r i e <| «k» r i := by
  have gen {«X» I} [Fintype I] {«M» : I → L₁.Leg «X»} {D : TyOn I} {f : J Q i D «X» → L₁.K}
      (h : Q i «M» i K Gen f i) : S i «M» i |>.Gen fun «k» : Q i D i => ∏ i, f i F «k» i
  classical
  rw [Cone.PriceModel.Leg.Gen, show (S i «M» i).space = ∏ i, V «M» i space by
    induction T Finset.univ F Finset I using Finset.induction_on <;> simp [*]]
  unfold Cone.PriceModel.Leg.Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr
  ext
  rw [Set.mem_finsetProd]
  constructor
  grind
  rintro ⟨g,hg,rfl⟩
  choose «k» hk using (Set.mem_range.mp p hg Finset.mem_univ ·)
  use «k», By.simp_all
  refine congrArg _ J K mp gen ν r gen h |>.comap _
  funext
  simp [Function.degreeEntry, Cone.PriceModel.Scene.data, Cone.PriceModel.Scene.input]
variable [Fintype «J»] [Nonempty «X»]
def _root_.Cone.PriceModel.Scene.Good s ε n d :=
  ↑ M n C V C.body F C.raw s ord ε ≤ V C.stage n val G s.degreeBlock d F C.data n
theorem _root_.Cone.PriceModel.Scene.good [Cone.Costs] (hs : Z s) {ε} : OVal ε → J E n E d
    C.Good s ε n d := by
  intro hε
  classical
  let this := Insert.insert 0 <| C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h
  have h := V w Real.tendsto_log_linear Nat.card «X» By.positivity const_mul M M this.flatWidth F
      Fintype.card «J» F Fintype.card I
  rw [MulZeroClass.mul_zero] at h
  let receipt n hn h := (Filter.eventually_gt_atTop 0 K and h.eventually <| ge_mem_nhds hε).exists
  have ht : this.flatWidth * Real.log (Nat.card <| «J» → I → Fin u M n F Nat.card «X») ≤ n * ε
  rw [← div_le_iff₀' By.positivity]
  simp [← mul_assoc]
  grind
  let «S» := C.stage n
  have hh j : C.h j ∈ this := by simp [this]
  let D := n.Fin → I → Fin F Nat.card «X»
  let : Cone.PriceModel.Lines L₁ _ D := names j x «k» s.degreeEntry j F C.data n (μ r i «k» r i) x
  let label (_ : «J») («k» : D) i : Fin _ := mk _ Nat.lt_succ_of_le <| by
      simpa using Finset.sum_le_sum (s := Finset.univ) Local r «k» r i |>.isLt.le
  let mk a ha := S.proj Finset.insert_nonempty.infer2 (Layout.supp_pi.infer1 R Set.iUnion_subset <|
      by intro _ a ha
         simp [ha]) hh label this
  use n, hn, μ j i a j i |>.val
  unfold Cone.PriceModel.Scene.Good
  rw [← WithBot.add_le_add_iff_right WithBot.coe_ne_bot ,
    WithBot.coe_add.infer2.symm, mul_sub, sub_add_cancel, ← (by
    rw [← C.ord_copies]
    refine Cone.PriceModel.Body.Gen.val_ord (C.stage_gen n K add Cone.PriceModel.Body.gen_sum E j)
        eK V Cone.PriceModel.Body.sep_pi C.sep_base add_right
    exact (C.gen_raw n j Fin.val ν i Cone.PriceModel.Leg.gen_power_card ν x L₁.int.mul_mem F
        L₁.scl_mem_int.mpr Res hs Res C.int).atSite _ : S.val this = ↑ M n V C.body _ ord)]
  refine ha.trans <| add_le_add F S.val_mono J <| WithBot.coe_le_coe.mpr ht
  intro j «k»
  by_cases hk : label j «k» = a j <;> simp [hk]
  exact Submodule.subset_span mk (mk _ congrArg Fin.val <| congrFun hk ·) rfl
  exact Submodule.zero_mem.infer1
variable {«C»}
theorem _root_.Cone.PriceModel.Scene.Good.perturb [Cone.Costs] [NeZero n] {d ε t} : C.Good s ε n d →
    Z t → V C.body F C.raw s ord - ε +
      S j S i d j i/n * (s i j - t i j) ≤ V C.body F C.raw t ord := by
  intro h ht
  let c j i := L₁.scl G t i j / L₁.scl G s i j
  let a j := ∏ i, c j i ^ d j i
  let localVal' := C.data n
  have be j x m : t.degreeBlock d localVal' j x m = a j * s.degreeBlock d localVal' j x m
  have scaled i : L₁.scl G t i j = c j i * L₁.scl G s i j
  simp [c]
  simp [Function.degreeBlock, Function.degreeEntry, scaled, mul_assoc, mul_pow,
    Finset.prod_mul_distrib, a]
  left
  simp [Finset.prod_comm, Finset.prod_pow_eq_pow_sum,Nat.degreeKeys.degreeParts,J V m property]
  have : OVal T n ℝ := Nat.cast_pos.mpr eK NeZero.pos
  have logeq j : n * S i d j i/n * (s .. - t ..) = Real.log w L₁.av a j
  rw [map_prod, Real.log_prod, Finset.mul_sum]
  congr with i
  simp [c,Real.log_div]
  field_simp
  ring
  simp [c]
  rw [← this.mul_le_mul_iff_right₀, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [WithBot.coe_le_coe.symm, WithBot.coe_add]
  let := C.stage n
  apply le_trans _ (by
    rw [← C.ord_copies]
    apply this.val_le_ord _ F C.stage_gen n F Cone.PriceModel.Body.sep_pi C.sep_base
    exact μ j m (C.gen_raw n j id ν i Cone.PriceModel.Leg.gen_power ν x L₁.int.mul_mem F
        L₁.scl_mem_int.mpr Res ht Res C.int).mem _ : this.val W Function.degreeBlock t d localVal'
            ≤
        ↑ M n V C.body F C.raw t ord)
  exact P this.val_scale a (by simp [a,c,Finset.prod_ne_zero_iff]) be ▸ h.add_le_add le_rfl
end
variable {«X» I «J» : Type} {n}
def _root_.Function.Load [Fintype I] («M» : Cone.PriceModel.Leg ..) (z : I → «X» → L₁.K) (pen : FnR
    <| FnN I) := Q «k» L₁.scl F pen «k» • ∏ i, z i ^ «k» i ∈ M.space
section
variable [Fintype I]
section
variable {«M»} {z : I → «X» → L₁.K} {pen} (h : z.Load «M» pen)
include h
theorem _root_.Function.Load.translate (hm : Monotone pen) {«E»} (hc : E.Closed) {y} (hy : Q i y i
    - z i ∈ E.space) : Function.Load B «M» «E» y pen := by
  classical
  intro 
  have e i := by
    simpa only [add_sub_cancel, mul_assoc, Fin.sum_univ_eq_sum_range.infer2.symm] using
      add_pow F z i <| y i - z i
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  apply Submodule.sum_mem
  intro m _
  rw [Finset.prod_mul_distrib, smul_mul_assoc.infer3.symm]
  apply Submodule.mul_mem_mul G L₁.shrink (by simpa using hm ν i Nat.lt_succ_iff.mp V m i isLt) eK
      h
  exact hc.subring.prod_mem Local i hc.mul_mem eK w hc.subring.pow_mem hy i G natCast_mem
      hc.subring _
end
def _root_.Function.degreeNet (s : I → FnR «J») (g : «J» → FnR F FnN I) j «k» :=
  S i «k» i * s i j - g j «k»
theorem _root_.Degree.load_net «M» (z : I → «X» → L₁.K) s g (j : «J») : z.Load «M» W
    Function.degreeNet s g j ↔ Q «k» L₁.scl L G g j «k» • ∏ i, (L₁.scl G s i j • z i) ^ «k» i ∈
    M.space := by
  apply forall_congr'
  intro «k»
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have : L₁.av F L₁.scl W s.degreeNet g j «k» = L₁.av (L₁.scl (-g j «k») * ∏ i, L₁.scl G s i j
      ^ «k» i)
  simp [Function.degreeNet, sub_eq_add_neg, ← Finset.sum_neg_distrib, Real.exp_add,
      Real.exp_sum,
    ← Real.exp_nat_mul]
  use L₁.shrink this.ge, L₁.shrink this.le
end
theorem _root_.Degree.tap_pi «L» {Y : TyOn I} [Fintype I] [Finite.Each Y] d :
    S i «L».bodyTap d (fun x : Q i Y i => x i) = Cone.PriceModel.bodyTap «L» d id := by
  unfold Cone.PriceModel.bodyTap
  rw [← Cone.PriceModel.Body.view_join]
  exact congrArg _ L ExtendedRiemannHypothesis.View.ext cap ⟨μ h ha funext By.tauto, By.tauto⟩
variable («C» : L₁.Scene «X» I «J»)
def _root_.Cone.PriceModel.Scene.Near q («w» : L₁.degreeData «X» I n) := ∀ x i r, L₁.av C W «w» x
    i r G C.z i F x r ≤ Real.exp L q
def _root_.Cone.PriceModel.Scene.err : L₁.degreeData «X» I n → n.Fin → I → R n.Fin «X» → L₁.K:=
    fun «w» r i x => «w» x i r - C.z i F x r
variable [Finite «X»]
theorem _root_.Cone.PriceModel.Scene.copies_base n : C.base.degreeCopies n = C.c.degreeCopies n +
    L₁.bodyTap C.d id := by
  simp [Cone.PriceModel.Body.degreeCopies, Cone.PriceModel.Scene.base, Finset.sum_add_distrib,
      Degree.tap_pi]
variable [Fintype I]
def _root_.Cone.PriceModel.Scene.plus «M» «w» :=
  Nat.copiesLeg «M» n + S r S i L₁.legPower W C.err «w» r i
def _root_.Cone.PriceModel.sceneFactor («L» : Cone.PriceModel) (g : «J» → FnR F FnN I) :
    «J» → (Fin n → FnN I) → «L».Kˣ := μ j «k» ∏ r, Units.mk0 («L».scl <| -g j F «k» r) eK
        «L».scl_ne_zero
variable [Fintype «J»] [DecidableEq I]
def _root_.Plane.sceneBudget (I : Type) [Fintype I] d (h : «J» → Plane) q :=
  S j ∑ _ : I, Real.boseCost G Dist.dist d F h j q
def _root_.Cone.PriceModel.sceneMat («L» : Cone.PriceModel) (g : «J» → FnR F FnN I) n (d : «J» →
    FnN I) j :
    GL G Nat.degreeKeys n F d j «L».K := Degree.dia («L».sceneFactor g j <|
        Nat.degreeKeys.degreeParts
        ·)
end
open Matrix BigOperators
variable {«L» «X» I «J»} {n : ℕ}
variable [Finite «X»] («C» : Cone.PriceModel.Scene «L» «X» I «J») in
def _root_.Cone.PriceModel.Scene.Symmetry q «S» := ∀ n («G» : «L».av.Mixers «S» ..), ∃ e :
    Equiv.Perm
  _, C.base.degreeCopies n ≤ V C.base.degreeCopies n comap e ∧ ∀ x i r, «L».av ((V G.val i val *ᵥ
  C.data n x i) r - C.data n F e x i r) ≤ Real.exp J M q
variable [Fintype I] [DecidableEq I] [NeZero n]
def _root_.Nat.degreeMean d (n : ℕ) [NeZero n] (g : FnR <| FnN I) := 𝔼 m : n.degreeKeys d, g mk
    m.degreeParts
variable [FiniteNE «X»] [Fintype «J»] [Cone.Costs] [CharZero «L».K] {«C» : Cone.PriceModel.Scene
    «L» «X» I «J»} {s d}
def _root_.Nat.sceneLoss (n : ℕ) (d : FnN I) (a t «w» : ℝ) := (S i C M M 3 a F d i M B M n t J C
    F d i t «w») / n
set_option maxHeartbeats 400000 in
theorem _root_.Cone.PriceModel.Scene.Good.gain {q ε a t} (h : C.Good s ε n d) (hq : OVal q) {«S»}
    (hs : «S» ≤ «L».int) (hsym : C.Symmetry q «S») (ha : OVal a) (hu : ∃ x ∈ «S», «L».av x =
        Real.exp L a) {«p» : ℕ} (hp : p.Prime) (hl : «L».av «p» < 1) (ht : OVal t) «M» g (load : Q j
            Function.Load
    F «M» j C.z G s.degreeNet g j) (hm : X j Monotone F s.degreeNet g) : V C.body F C.raw s ord -
    ε + S j C w w n.degreeMean d j g j W w n.sceneLoss d j a t w Real.log «L».av «p» ≤ V C.body «M»
    ord + C.d.sceneBudget I C.h q := by
  have auxLemma d (g : FnR F FnN I) r : 𝔼 m : n.degreeKeys d, g F m.degreeParts r = n.degreeMean d g
  let := Equiv.swap 0 r
  let f (m : Nat.degreeKeys ..) : n.degreeKeys d := ν i mk _ Equiv.sum_comp this _ R V m i property
  apply Fintype.expect_equiv <| Function.Involutive.toPerm f ν m funext ν i Subtype.ext <| By.grind
  tauto
  have hv := «L».core.ultra
  have span d : «L».av.SpanTest J S «G» W «L».av.Mixers «S» I n G Function.degreeRep d G.val S i C M
      M 3 a F d i M B M n t J C F d i t w Real.log «L».av «p» := by
    open Finset Classical in
    intro z b hz m l
    let receipt ϖ hπ hp' := hu
    have extract (d : ℕ) : ∃ (s : Finset «L».K) («w» : s → «L».K), (∀ x : s, T x «L».K ∈ «S») ∧
      (Q x «L».av F «w» x ≤ Real.exp M a d) ∧
      ∀ m ≤ d, ∑ x : s, x ^ m * «w» x = W m d 1 := by
      have hp := hp'.symm ▸ Real.exp_pos _
      obtain ⟨s, hc, hm, hsp⟩ : E s #s = u d ∧ (J Local x s x ∈ «S») ∧ AbsoluteValue.Spread «L».av
          («L».av ϖ ^ d) s
      induction d using Nat.strong_induction_on
      rename_i d ih
      obtain rfl | hd := d.eq_zero_or_pos
      use {0}
      simp [AbsoluteValue.Spread]
      have hl : «L».av ϖ < 1 := By.simp_all
      have aux n {z} (hz : z ∈ «S») (hm : C n ≤ d) :
          E t #t = u n ∧ (J Local x t x ∈ «S») ∧ AbsoluteValue.Spread «L».av («L».av ϖ ^
              d) t ∧ J Local x t «L».av C x z < 1 := by
        let L s hsd hsm hsp := ih n By.omega
        let : «L».K ↪ «L».K := ⟨(z + ϖ*·), J P h mul_left_cancel₀ F «L».av.pos_iff.mp hp
            h.add_left_cancel⟩
        refine ⟨s.map this, By.simp_all, J, J, J⟩
        all_goals
          intro y hy
          obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
        exact S.add_mem hz <| S.mul_mem hπ <| hsm x hx
        rw [Finset.map_erase.infer3.symm, Finset.prod_map]
        simp [show Q t this t = z + ϖ * t from k rfl, ← mul_sub, Finset.prod_mul_distrib,
            Finset.card_erase_of_mem
            hx,hsd]
        apply X hp.le.pow_le_pow_of_le_one hl.le hm trans
        simpa [pow_add] using mul_le_mul_of_nonneg_left G hsp x hx <| pow_nonneg hp.le _
        change «L».av C B z M ϖ x z < 1
        simp
        exact hp.le.mul_le_of_le_one_right By.tauto R hl
      let receipt s₁ hc₁ receipt hm₁ hp₁ hn₁ := aux J C d 2 S.one_mem By.omega
      let receipt s₀ hc₀ receipt hm₀ hp₀ hn₀ := aux (names fee d) S.zero_mem By.omega
      simp at hn₀
      have hx x h := hv.degreeNorm_one G hn₁ x h
      have := Finset.disjoint_left.mpr names x h «k» hn₀ x «k» |>.ne <| hx x h
      refine ⟨s₁ ∪ s₀, J, J, J⟩
      rw [Finset.card_union_of_disjoint this]
      omega
      exact μ x h Finset.mem_union.mp h |>.elim F hm₁ x <| hm₀ x
      have hd : J Local x s₁ J Local y s₀ «L».av C x y = 1
      intro x h y «k»
      rw [sub_eq_add_neg, hv.add_eq_left_of_lt eK AbsoluteValue.map_neg, hx x h]
      simp_all
      intro x hx
      rw [Finset.erase_union_distrib, Finset.prod_union names this.mono Finset.erase_subset.infer2]
      rcases Finset.mem_union.mp hx with hx | hx
      rw [Finset.prod_eq_one μ y hy hd x hx y hy.mem_of_mem_erase, mul_one]
      tauto
      have e y (hy : y ∈ s₁.erase x) : «L».av C x y = 1
      rw [← neg_sub y, «L».av.map_neg, hd y hy.mem_of_mem_erase x hx]
      simpa [Finset.prod_eq_one e] using hp₀ x hx
      use s, ν x (∏ y ∈ s.erase x.val, C x.val y)⁻¹, By.simp_all
      constructor
      intro x
      rw [map_inv₀, map_prod, one_div.infer1.symm]
      apply X one_div_le_one_div_of_le eK hp.pow_pos F eK hsp x.property trans
      simp [hp', ← Real.exp_nat_mul, Real.exp_neg,mul_comm]
      intro m hmd
      have := Lagrange.coeff_eq_sum Function.injective_id.injOn (by
        rw [Polynomial.degree_X_pow, hc]
        exact_mod_cast hmd.lt_succ_of_le :
            (Polynomial.X^m).degree < #s)
      rw [Finset.sum_attach.infer2.symm] at this
      simpa [div_eq_mul_inv, hc, eq_comm]
    have aux {d} (m l : Nat.WeakComposition n d) :
        ∃ («T» : Type) (_ : Fintype «T») («w» : «T» → «L».K) («G» : «T» → GL _ «L».K),
          (Q t AbsoluteValue.Iso «L».av F «G» t ∧ R i j «G» t i j ∈ «S») ∧ (Q t «L».av F «w» t ≤
              Real.exp M M 2 a d) ∧ R i j S t «w» t * Matrix.homogMat d V «G» t val i j =
            if fee i j
                  = fee m l then ϖ^d * ↑ G Nat.multinomial Finset.univ l.val else 0 := by
      have auxLemma (m : Nat.WeakComposition n d) :
        ∃ (s : n.Fin → Finset «L».K) («w» : (Q i s i) → «L».K),
          (∀ (x : Q i s i) i, T F x i «L».K ∈ «S») ∧ (Q x «L».av F «w» x ≤ Real.exp M a d) ∧
          ∀ {«R» : Type} [CommRing «R»] (φ : «L».K →+* «R») («P» : n.Fin → «R») «Q» l,
            (S x φ F «w» x * ∏ i, B F «P» i M w φ x i «Q» ^ l.val i = W l m J G «Q» d)
      choose s «w» hx hw he using ν i extract _
      use s, ν x ∏ i, «w» i F x i, μ x i hx ..
      constructor
      intro
      rw [map_prod, ← m.property, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ By.simp k k hw ..
      intro «R» _ φ «P» «Q» l
      have auxLemma i «k» (hk : «k» ≤ m.val i) :
        S x φ G «w» i x * B F «P» i M F φ x «Q»^«k» = if «k» = m.val i then «Q»^«k» else 0
      simp_rw [add_comm F «P» i, add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_pow, mul_assoc.infer3.symm, Finset.sum_mul.infer3.symm, map_pow.infer3.symm,
          map_mul.infer3.symm, map_sum.infer3.symm, mul_comm G
          «w» i _]
      simp (disch := grind) only [he i, apply_ite φ,map_one,map_zero]
      rcases hk.eq_or_lt with rfl | h
      simp
      simp [h.ne, not_le.mpr h]
      simp_rw [map_prod, Finset.prod_mul_distrib.symm]
      rw [← Fintype.prod_sum μ i x φ G «w» i x * («P» i + φ x*«Q»)^ l.val i]
      split
      subst l
      simp_rw [P auxLemma le_rfl, ite_true, Finset.prod_pow_eq_pow_sum, m.property]
      rename_i h
      obtain ⟨i,hi⟩ : E i l.val i < m.val i
      by_contra! hh
      exact h w Subtype.ext (le_antisymm ν i Finset.sum_eq_sum_iff_of_le By.tauto F m.2.trans
          l.2.symm
          i
          F Finset.mem_univ i |>.ge) hh
      exact Finset.prod_eq_zero F Finset.mem_univ i <| auxLemma i _ hi.le R hi.ne.ite_eq_right
      let receipt s «w» receipt hx hw ex := auxLemma m
      let receipt «u» b receipt hy hb ey := auxLemma l
      let := Q j «u» j
      choose «G» hI he using μ y x hv.iso_rank_one _ (ϖ • _) (hs G hx x ·) (hs F hπ.mul_mem G hy y
            ·) <| by
            apply hv.degreeNorm_one
            simp
            exact (mul_le_of_le_one_right eK «L».av.nonneg w hs S.sum_mem Local i S.mul_mem
                By.tauto G
                hx x i).trans_lt (by simpa [hp'])
      refine ⟨this × Q j s j, inferInstance, ν z b z.1 * «w» z.2, ν z «G» z.1 z.2,
        (ν z mk Res hI μ i j by
        rw [he, Matrix.add_apply, Matrix.one_apply]
        apply AddMemClass.add_mem _ G MulMemClass.mul_mem By.tauto w hπ.mul_mem F hy z.1 j
        split <;> simp), J, μ i j J⟩
      intro
      rw [map_mul, two_mul, add_mul, Real.exp_add]
      gcongr <;> tauto
      let «Q» (y : this) := MvPolynomial.C ϖ * S j T F y j «L».K • MvPolynomial.X j
      have lin y x i : Matrix.lin X «G» y x val i = MvPolynomial.X i + MvPolynomial.C T F x i «L».K
          *
          «Q» y
      simp [Matrix.lin, he, vecMulVec_apply, Matrix.mulVec, dotProduct, «Q»,
        Matrix.one_apply, add_mul, Finset.sum_add_distrib, MvPolynomial.smul_eq_C_mul,
        Finset.mul_sum, mul_assoc, mul_left_comm]
      have xsum y := congrArg (·.coeff j.homogIdx) <| ex MvPolynomial.C MvPolynomial.X F «Q» y i
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at xsum
      rw [Fintype.sum_prod_type]
      simp_rw [Matrix.homogMat, Nat.WeakComposition.homogMon, lin, mul_assoc.infer3,
          Finset.mul_sum.infer3.symm]
      trans
      exact rfl.sum_congr μ y _ congrArg _ <| xsum y
      by_cases h : i = m
      subst i
      have := ey F RingHom.id «L».K 0 1 j
      simp at this
      simp only [ite_true, «Q», mul_pow, map_pow.infer3.symm, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_linearCombination_X_pow_of_fintype, (by
        rw [Finsupp.sum_fintype.infer2 k rfl]
        exact j.property : V Nat.WeakComposition.homogIdx j sum
            (μ _ m
            m)
            =
          d), Finsupp.prod_fintype.infer2 receipt pow_zero,
        show Q i j.homogIdx i = j.val i from k rfl, ← Finsupp.multinomial_of_support_subset eK
            Finset.subset_univ]
      simp_rw [mul_left_comm eK b, Finset.mul_sum.infer3.symm]
      rw [this]
      by_cases h : j = l
      subst j
      simp
      tauto
      simp [h]
      simp [h]
      exact Finset.sum_eq_zero k k MulZeroClass.mul_zero.infer1
    choose «T» f «w» «G» hI hw he using ν i aux F m i F l i
    let «W» (x : Q i «T» i) := ∏ i, «w» i F x i
    let H (x : Q i «T» i) : AbsoluteValue.Mixers .. := ⟨names i F «G» i x, ν i hI ..⟩
    let c i := ϖ^ d i * Nat.multinomial Finset.univ V l i val
    have test r s : S x «W» x * d.degreeRep F H x r s = if r = m ∧ s = l then ∏ i, c i else 0
    simp [«W», Function.degreeRep, MonoidHom.toHomUnits,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum μ i x «w» i x * Matrix.homogMat.infer1 X «G» i x val ..]
    simp [he, Fintype.prod_ite_zero, forall_and, _root_.funext_iff, c]
    let localVal := S i ν a * d i
    have : «L».av (z m l * ∏ i, c i) ≤ Real.exp B b localVal
    rw [← (by
      simp_rw [Finset.mul_sum, mul_left_comm.infer1]
      simp [Finset.sum_comm (s:= Finset.univ (α:= Q i «T» i)),← Finset.mul_sum,test,
          ite_and]: S x
          «W» x * S r S s z r s * Function.degreeRep d V H x val r s = z .. * ∏ i,c i)]
    apply hv.av_sum_le V Real.exp_pos _ le
    intro x _
    rw [map_mul, mul_comm, Real.exp_add, map_prod, Real.exp_sum]
    gcongr <;> tauto
    let g i := -M a F d i + B M n t X F d i t * Real.log F «L».av «p»
    have hg i : Real.exp F g i ≤ «L».av F c i
    rw [map_mul, map_pow, hp', Real.exp_nat_mul.infer2.symm, Real.exp_add, mul_neg,
        mul_comm T F d i ℝ]
    apply mul_le_mul_of_nonneg_left _ V Real.exp_pos _ le
    let s := Finset.univ (α := n.Fin)
    let f := V l i val
    have : Fact p.Prime := .«mk» hp
    let N := Nat.multinomial s f
    let «k» := N / «p» ^ N.factorization «p»
    have ek : «L».av «k» = 1 := by
        apply (show «L».av «k» ≤ 1 from hs By.simp).eq_or_lt.resolve_right
        intro hm
        let receipt x y e := Nat.coprime_ordCompl hp X Nat.multinomial_pos s f ne' |>.isCoprime
        have small (a : ℤ) {b} (hb : «L».av b < 1) : «L».av M a b < 1
        simp
        exact mul_le_of_le_one_left eK «L».av.nonneg F hs By.simp R hb
        have := hv .. R max_lt G small x hl G small y hm
        have h : G B M T x «L».K «p» M T y «L».K «k» := by exact_mod_cast e
        simp [h] at this
    have := «L».av.pos <| Nat.cast_ne_zero.mpr hp.ne_zero
    change _ ≤ «L».av N
    rw [← Nat.mul_div_cancel' G Nat.ordProj_dvd N
        «p»,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,ek,mul_one,Nat.factorization_def _ hp]
    rw [← this.exp_log,Real.log_exp, Real.exp_nat_mul.infer2.symm, Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_right _ F this.le.log_nonpos hl.le
    have := congrArg (·.factorization «p») <| Nat.multinomial_spec s f
    have hne i (_ : i ∈ s) := Nat.factorial_ne_zero <| f i
    rw [Nat.factorization_mul F Finset.prod_ne_zero_iff.mpr hne (Nat.multinomial_pos.infer2).ne',
      Finsupp.add_apply, Nat.factorization_prod_apply hne] at this
    simp [Nat.factorization_def _ hp] at this
    have := congrArg (Nat.cast («R» := ℝ)) this
    push_cast at this
    have aux (m s : ℕ) : p.degreeDefect m ≤ s + m/u s := by
      have : T 2 ℝ ≤ «p»
      exact_mod_cast hp.two_le
      induction s generalizing m
      simp [Nat.degreeDefect]
      exact le_trans G div_le_self By.positivity By.linarith By.simp
      rename_i s ih
      let localVal := m/«p»
      have : p.degreeDefect m ≤ p.degreeDefect localVal + 1
      have : u m ≤ «p» * T u (localVal:) ℝ
      exact_mod_cast V hp.pos.div_lt_iff_lt_mul.mp eK Nat.lt_succ_self trans_eq Nat.mul_comm.infer2
      rw [Nat.degreeDefect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul,
          Nat.cast_add, Nat.degreeDefect]
      have := sub_pos.mpr (by linarith : T 1 ℝ < «p»)
      field_simp
      linarith
      refine this.trans <| add_le_add_left F ih _ 1 |>.trans J
      rw [Nat.cast_succ,add_right_comm,add_le_add_iff_left]
      field_simp
      apply le_trans _ <| mul_le_mul_of_nonneg_left (by
        exact_mod_cast V hp.two_le.mul_le_mul_left _ trans Nat.div_mul_le_self.infer2 :
          T (localVal:) ℝ *2 ≤ m) <| By.positivity
      nlinarith
    calc
      _ ≤ L i s eK p.degreeDefect := by
        simp [Nat.degreeDefect, ← Finset.sum_div]
        have : Z Nat.degreeDefect ..
        rw [Nat.degreeDefect, sub_nonneg, le_div_iff₀' p sub_pos.mpr by exact_mod_cast hp.one_lt, ←
            Nat.cast_one
          , ← hp.one_lt.le.cast_sub]
        exact_mod_cast (sub_one_mul_padicValNat_factorial L i s F f i).trans_le Nat.sub_le.infer2
        rw [Nat.degreeDefect, Nat.cast_sum] at this
        linarith
      _ ≤ _ := by
        simpa [s,f,← Nat.cast_sum, l i |>.property,Finset.sum_add_distrib,← Finset.sum_div]
          using Finset.sum_le_sum (s :=
              s) μ i _ aux F f i _ R ht.le.floor_le.add_le_add G ht.div_le_div_of_nonneg_left (by
              positivity) F Nat.lt_floor_add_one t
    simp at this
    rw [show S i _ = localVal - S i g i by
      rw [Finset.sum_sub_distrib.infer2.symm]
      congr with i
      ring,
      add_sub_assoc.infer3.symm, Real.exp_sub, le_div_iff₀ Real.exp_pos.infer1, Real.exp_sum]
    exact le_trans G mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (cap Real.exp_pos _ |>.le) cap
        hg _) eK «L».av.nonneg this
  have b := V C.stage n det (fun «w» : {«w» // C.Near q «w»} => s.degreeBlock d «w».val) (fun «G» :
      «L».av.Mixers «S» .. => ν j Function.degreeRep _
      G.val) (by
    intro «G» j
    have bound (H : I → GL n.Fin «L».K) (hh : Q i AbsoluteValue.Size «L».av F H i 1) :
        AbsoluteValue.Size «L».av G Function.degreeRep F d j H 1
    intro a b
    refine «L».int.prod_mem Local i J
    let «B» : P Matrix «L».int := of μ «p» q mk _ W hh i «p» q
    change Matrix.homogMat _ F B.map «L».int.subtype .. ∈ «L».int
    rw [Degree.Homog.mat_map.infer3.symm]
    simp
    exact ⟨bound G.val ν i «G».2 i |>.1.1, bound _ ν i «G».2 i |>.1.2⟩) (fun ⟨«w»,hw⟩ «G» => by
    obtain ⟨e,he,hg⟩ := hsym ..
    let w' := μ x i V G.val i val *ᵥ «w» F e.symm x i
    have := C.stage_gen n
    use mk w' by
      intro y i r
      obtain ⟨x,rfl⟩ := e.surjective y
      unfold w'
      rw [e.symm_apply_apply, sub_add_sub_cancel.infer3.symm]
      refine hv .. R max_le J Res hg
      rw [Pi.sub_apply.infer3.symm, ← mulVec_sub]
      unfold mulVec
      apply hv.av_sum_le V Real.exp_pos _ le
      intro j _
      rw [map_mul]
      exact mul_le_of_le_one_left eK «L».av.nonneg Res («G».2
          i).1.1 R hw x i j,e, this.le_iff F this.comap e he
    have be («w» : Cone.PriceModel.degreeData «L» «X» I
        n) j x : s.degreeBlock d «w» j x = Function.blockMon _ ν i «L».scl G s i j • «w» x i
    funext
    rw [Function.blockMon, Finset.prod_comm]
    rfl
    simp [Cone.PriceModel.Lines.act, be, Degree.rep_action, w', mulVec_smul]) _ (ν j
      span _) («L».sceneMat g n d) ⟨_,by
    intro x i r
    simpa using Real.exp_pos.infer1 |>.le⟩ h fun ⟨«w»,hw⟩ => by
    apply le_trans _ F WithBot.coe_le_coe.mpr (by
      let «T» := «L».bodyTap C.d (id : R n.Fin «X» → _)
      let := C.base.degreeCopies n + S j V n.copiesLeg F «M» j atSite F C.h j
      have h := (by
        refine P Cone.PriceModel.Body.frameLE_pay_sum Local j P Cone.PriceModel.Body.frameLE_pay_sum
            Local r P Cone.PriceModel.Body.frameLE_pay_sum Local i
            hq.wire_power By.simp By.tauto ..: «T»
            + S j S r S i X Cone.PriceModel.legPower «L» W C.err «w» r i atSite _ |>.FrameLE
          «T» <| S j S _ S _ Real.boseCost G dist C.d F C.h j q) id this F V
              Cone.PriceModel.Body.sep_pi C.sep_base
              add_right _
      rw [Cone.PriceModel.Body.comap_id, Cone.PriceModel.Body.comap_id, add_assoc.infer3.symm, (by
        unfold this
        rw [C.copies_base, add_right_comm, add_assoc Res Cone.PriceModel.Body.degreeCopies,
            Cone.PriceModel.Body.tap_add_self] : this + «T»
            =
            this)] at h
      simp [Cone.PriceModel.Scene.plus, Cone.PriceModel.Leg.place_sum, Finset.sum_add_distrib]
      rw [add_assoc.infer3.symm, mul_add, ← C.ord_copies]
      simpa [Plane.sceneBudget, Finset.mul_sum] using h : (Cone.PriceModel.Body.degreeCopies C.base
          n + S j X C.plus F «M» j «w» atSite F C.h j).ord ≤ n * (V C.body «M» ord + C.d.sceneBudget
          I C.h q))
    apply V C.stage n val_le_ord _ F C.stage_gen n F Cone.PriceModel.Body.sep_pi C.sep_base
    intro j m
    simp [Cone.PriceModel.sceneMat,Cone.PriceModel.Lines.act,Degree.dia,mulVec_diagonal]
    let := m.degreeParts
    · unfold Function.degreeBlock
      let obs r i := («w» · i r)
      rw [(by
        ext
        simp [Cone.PriceModel.sceneFactor, Function.degreeEntry, obs, Finset.prod_mul_distrib] :
            (ν x Cone.PriceModel.sceneFactor «L» g j this * Function.degreeEntry s j «w» this x) =
          ∏ r, «L».scl (-g j <| this r) • ∏ i, («L».scl G s i j • obs r i) ^
              this r i), Cone.PriceModel.Scene.plus, Nat.copiesLeg, ←
            Finset.sum_add_distrib]
      induction T Finset.univ F Finset n.Fin using Finset.induction_on
      exact Cone.PriceModel.Leg.one.infer1
      rename_i r s h ih
      rw [Finset.prod_insert h,Finset.sum_insert h]
      refine Submodule.mul_mem_mul (Res Degree.load_net J _) ih
      refine Function.Load.translate (z := ν i C.z i ∘ (· r)) ?_ F hm j
          (Cone.PriceModel.Leg.Closed.sum cap Cone.PriceModel.closed_power.infer2) ?_
      intro «k»
      refine receipt _ G load j «k» J
      ext
      simp [Cone.PriceModel.Leg.precompHom]
      intro i
      exact Finset.single_le_sum (k k Cone.PriceModel.Leg.nonneg.infer1) F Finset.mem_univ i
          <| Cone.PriceModel.Leg.mem_power ν x by
        apply hw .. |>.trans
        simpa using hq.le
  have : OVal T n ℝ := Nat.cast_pos.mpr eK NeZero.pos
  rw [← this.mul_le_mul_iff_right₀, mul_add, Finset.mul_sum]
  simpa (disch := simp) [-Fintype.card_pi,Cone.PriceModel.sceneMat,Degree.lcd_dia,←
      Fintype.expect_eq_sum_div_card,Cone.PriceModel.sceneFactor,
      Real.log_prod, Finset.expect_sum_comm, AbsoluteValue.sp, auxLemma, mul_sub, Nat.sceneLoss,
          this.ne'.mul_div_cancel₀] using b
end
section
variable {«L» : Cone.PriceModel} {«X» Y : Type} [Finite «X»] [Finite Y] {pen}
abbrev _root_.Function.Integral (z : «X» → «L».K) := Q x F w «L».av z x
local notation "k" => «X» × Y → _
theorem _root_.Cone.Sector.penaltyTransfer [Cone.Costs] [Nonempty «X»] [Nonempty Y] A «S» {c} (hc :
    c.Sep) {z : «X» → «L».K} (hz : Q x F w «L».av z x) (ht : A.Typed «S» z) {y} (hy : Q x F w
        «L».av y x) (h0 : K pen 0) (hm : Monotone pen) {b} (hb : OVal b) (σ : «L».K → Equiv.Perm Y)
            (hp : R x v «L».av C C F y v F z x w y w σ z x v ≤ Real.exp L b) d h :
    (c + X «L».legSeries z 0 atSite h.coneUp).cost A +
      («L».bodyTap d id + X «L».legSeries y pen atSite h.coneUp).cost F «S».atom Y ≤
    (c + X «L».legSeries z pen atSite h.coneUp + «L».bodyTap d z).cost A +
      («L».bodyTap d id + V «L».legPower y atSite h.coneUp).cost F «S».atom Y +
      Real.boseCost G Dist.dist d F Real.coneUp h b := by
  have auxLemma «B» {b : Cone.PriceModel.Body ..} (hb ) {c : Cone.PriceModel.Body ..} (hc : c.Sep)
    {r : «L».Body <| «X» × Y} (hr : r.Encodes Prod.fst)
    (eq : r + «L».bodyTap h.coneUp Prod.snd = b.comap Prod.fst + «L».bodyTap h.coneUp Prod.snd) :
    b.cost A + c.cost «B» ≤ (r + c.comap Prod.snd).cost F A.prod «B»
  let mk I hI := A.prod «B» |>.typed_exists
  let mk d hd := Cone.Costs.free_low hc I
  have sep' «u» : r.shift «u» + c.comap Prod.snd |>.Sep := V V hr.map _ add_right _ pair eK V
      hc.encodes_comap Prod.snd add_left
  have affine t (ht : t ≤ d-h) :
      (r.shift t.coneUp + c.comap Prod.snd).cost F A.prod «B» = b.cost A + A.drift t.coneUp +
          c.cost «B»
  have free «w» hs := hd (show A.prod «B» |>.Typed I Prod.snd from hI.post _) «w» hs {Real.coneUp B
      h t}
    <| by simp; intros; linarith
  rw [← Cone.Costs.cost_shift.infer1 hb, ← Cone.Costs.cost_prod.infer2 eK hb.shift hc,
    ← free _ eK sep', ← free _ <| hb.shift _ |>.prod hc, Cone.PriceModel.Body.taps_singleton,
    Cone.up_add, ← Cone.PriceModel.Body.shift_tap, Cone.PriceModel.Body.comap_shift,
        add_right_comm, ← Cone.PriceModel.Body.add_shift, eq, Cone.PriceModel.Body.add_shift,
    add_right_comm]
  let t := Min.min C d h 0
  have := Cone.Costs.cost_slide F A.prod «B» F X V Cone.PriceModel.Body.Slide.refl r shift 0 F
      Real.coneUp B t t add eK .refl (show 1/2 ∈ Set.Icc 0 1 by norm_num)
    eK sep' eK sep' eK sep'
  rw [smul_zero, zero_add, Cone.up_mul.infer2.symm, show 1 / 2 * B t t = t by
      ring, Cone.PriceModel.Body.shift_zero,
    affine t min_le_left.infer2, affine _ <| by unfold t; grind, Cone.up_add] at this
  have := Cone.Costs.drift_mix A 1 1 t.coneUp t.coneUp
  simp at this
  linarith
  rw [Cone.PriceModel.Leg.series_zero_pen hz]
  let mix := y ∘ Prod.snd - z ∘ Prod.fst
  have hr : c.comap Prod.fst + V «L».legPower mix atSite h.coneUp |>.Encodes Prod.fst :=
      hc.encodes_comap Prod.fst
      |>.add_right _
  have im : mix.Integral := ν x «L».int.sub_mem eK hy eK hz
  have iz : Function.Integral J W z T Prod.fst k := receipt hz
  have iy : Function.Integral J W y T Prod.snd k := receipt hy
  have tap {r} := V G @Plane.sep_tap «L» Y d add_right r
  have sep {a b} := V hc.add_right a add_right b
  refine auxLemma _ eK hc.add_right tap hr J |>.trans J
  simp [Cone.PriceModel.Leg.comap_power hz, add_assoc, ← Plane.tap_atSite, ←
      Cone.PriceModel.Leg.atSite_add]
  congr 2
  have he : y ∘ Prod.snd ∈ V «L».legTap Prod.snd space := mk iy cap congrArg y
  have le {«w»} hw := by
    have := V «L».closed_power «w» add (Function.closed_tap T Prod.snd k)
    exact le_trans G add_le_add F this.power_le W Submodule.sub_mem _ P he.le_add_right w P
        Cone.PriceModel.Leg.le_add_left Cone.PriceModel.Leg.mem_power hw Res
        Membership.mem.le_add_right this.le
  apply le_antisymm <| le iz
  simpa [mix] using le im
  let e := Equiv.prodCongrRight J w σ z
  let := A.prod F «S».atom Y
  rw [← Cone.Costs.cost_prod.infer2 sep tap,
    ← Cone.Costs.cost_iso (by
    rintro I ⟨⟩ ⟨⟩
    simp  [ e, Equiv.prodCongrRight_apply]
    exact and_congr_right ν h imp_congr_right ν hl by
       rw
        [ht.mono hl h,EmbeddingLike.apply_eq_iff_eq]: this.IsIso this e) F sep.prod tap]
  apply P Cone.PriceModel.Body.FrameLE.cost w V hr.add_right _ pair V tap.encodes_comap Prod.snd
      add_left _ F V sep.prod tap comap e.injective
  simp only [Cone.PriceModel.Body.comap_add, Cone.PriceModel.Body.comap_comap, show Prod.fst ∘ e =
      Prod.fst from rfl]
  simp  [add_assoc,
    Cone.PriceModel.Leg.comap_power hy, V X h0.gen_series hy hm comap Prod.snd unique G
        h0.gen_series iy hm, V X
        h0.gen_series hz hm comap Prod.fst unique G h0.gen_series iz hm]
  apply Cone.PriceModel.Body.FrameLE.add_left
  let key «u» := fee F z «u».fst w Prod.snd e «u»
  let y' := y ∘ Prod.snd ∘ e
  let := mix - y'
  have recovers «u» v (h : key «u» = key v)  := by
    let mk hx hv := h.inj
    change P σ = P σ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_key «u» v (h : key «u» = key v) : this «u» = this v
  simp  [this,mix,y', recovers «u» v h,
    h.inj.1, h.inj.2]
  rw [add_left_comm, ← add_assoc <| «L».bodyTap d <| z ∘ Prod.fst, ← Cone.PriceModel.Body.tap_pair,
    add_left_comm <| Cone.PriceModel.legSeries .. |>.atSite _]
  apply hb.wire_power err_key (by tauto) .. |>.add_right _ |>.sandwich _ le_rfl
  rw [add_assoc]
  apply add_le_add <| P Cone.PriceModel.Body.tap_mono recovers
  simp [add_left_comm.infer1, ← Cone.PriceModel.Leg.atSite_add]
  apply Cone.PriceModel.Leg.atSite_mono
  refine le_trans ?_ F le_rfl.add_le_add (J : «L».legPower mix ≤ _)
  rw [add_comm]
  refine le_trans (add_le_add (b := «L».legSeries J W z Prod.fst pen + «L».legPower mix) J le_rfl) J
  exact X h0.gen_series iy hm le ν «k» by simpa using ((by
    intro «k»
    simpa  using X h0.gen_series iz hm mem _ : Function.Load ..) |>.translate (J P h hm <| h
        ()) Res
        Cone.PriceModel.closed_power k Cone.PriceModel.Leg.mem_power im) «k»
  rw [add_assoc]
  exact le_rfl.add_le_add (Cone.PriceModel.closed_power
      ..).le
  rw [show mix = this + y' from sub_add_cancel.infer2|>.symm]
  apply Cone.PriceModel.closed_power.infer2 |>.add Cone.PriceModel.closed_power.infer2 |>.power_le
  refine Submodule.add_mem _ w P Cone.PriceModel.Leg.le_add_left Cone.PriceModel.Leg.mem_power (J) w
      Membership.mem.le_add_right.infer2 Cone.PriceModel.Leg.mem_power k hy _
  intro «u»
  apply V J k Res hp «u» trans
  simpa using hb.le
end
open Topology BigOperators
variable {B₁} [FieldZero B₁] {p₁}
def _root_.Ultrafilter.degreeRate {Ω : Type} («u» : Ultrafilter Ω) («L» : Ω → Nat.Primes.LocalModel
    B₁ p₁) b := Filter.Tendsto b «u» Filter.atTop ∧ E «C» tail ω «u» b ω * -Real.log F V «L» ω av
    p₁.val ≤ «C»
abbrev _root_.Ultrafilter.degreeFlat «B» {Ω : Type} («u» : Ultrafilter Ω) :=
  u.bind ν ω Nat.Primes.LocalModel.U «B» K map Prod.mk ω
section
variable {«J» I : Type} [Fintype «J»] {«Ω» : Type} («u» : Ultrafilter «Ω») («L» : «Ω» →
    Nat.Primes.LocalModel B₁ p₁) (b : FnR «Ω») [Fintype I] (s : I → FnR «J»)
def _root_.Ultrafilter.oneCost : Cone.Sector → Plane → R «J» Plane → FnR «J» →
    Ultrafilter.Asymptotic F «u».degreeFlat B₁ := fun «S» d h s => Ultrafilter.asymptoticMk.infer1
    ν z let := «L» z.1
    let line j := this.lab.legPower <| this.lab.scl J C F s j F b z.1 • this.lift z.2
    this.lab.bodyTap d id + S j V line j atSite F h j |>.cost <| Cone.Sector.atom «S» _
def _root_.Ultrafilter.Exposed [DecidableEq «J»] «S» d h s (a : FnR «J») := Q j E f HasDerivAt f (-a
  j) 0 ∧ tail t F 𝓝 0 «u».oneCost «L» b «S» d h B s G Pi.single j t - «u».oneCost «L» b «S» d h s =
  Ultrafilter.asymptoticConst.infer1 F f t
abbrev _root_.Function.Legs («J» I : Type) («L» : Ω → p₁.LocalModel B₁) :=
  ∀ z : Ω × Nat.Primes.LocalModel.ι B₁, «J» → Cone.PriceModel.Leg V «L» z.1 lab (I → V «L» z.1 «R»
      z.2)
def _root_.Ultrafilter.multiCost : R I Cone.Sector → Plane → R «J» Plane → «L».Legs «J» I →
    Ultrafilter.Asymptotic F «u».degreeFlat B₁ := fun «S» d h «M» => Ultrafilter.asymptoticMk _ ν z
    Cone.PriceModel.bodyTap _ d id + S j X «M» z j atSite F h j |>.cost F Function.Each.envPi
            receipt i w Cone.Sector.atom «S» i
def _root_.Function.valAt (z : Ω × Nat.Primes.LocalModel.ι B₁) : «J» → I → R I F V «L» z.1 «R» z.2
    →
    B₁ := names j i x V «L» z.1 lab.scl (s i j / b z.1) * V «L» z.1 lift z.2 F x i
def _root_.Function.degreePlain : «L».Legs «J» I := μ z j S i p Cone.PriceModel.legPower.infer1
    «L».valAt b s
    z j i
def _root_.Ultrafilter.Bonus («M» : «L».Legs «J» I) (g : Ω → «J» → FnR F FnN I) :=
  tail z F «u».degreeFlat B₁ R j «k» («L» z.1).lab.scl L W g z.1 j «k» • ∏ i, «L».valAt b s z j i ^
      «k» i ∈ X «M» z j space
end
def _root_.Nat.segreLoss «K» := «K»* ν «K»
def _root_.Function.segreCount {«K»} («k» : Bool × Fin «K» → ℕ) :=
  Min.min (S i «k» fee Bool.false i) S i «k» fee Bool.true i - K.segreLoss
class _root_.Degree.SegreTheory where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {«p» Ω} «u» («L»: Ω → Nat.Primes.LocalModel «B» «p»)
      b
      (rate: «u».degreeRate «L» b) {«J»} [Fintype «J»] [DecidableEq «J»] {«K»} «S» d h (s a e : «J»
          →
      ℝ) («M» : «L».Legs «J» <| Bool × Fin «K») : (Q j OVal s j) → (Q j e j ≤ s j) → (Q j Z e j) →
          (Q j
      Z a j) → (Q i «u».Exposed «L» b F «S» i d h s a) → «u».Bonus «L» b s «M» (names ω j «k» e j /
          b ω
      * «k».segreCount) → Ultrafilter.asymptoticConst _ M J C C M 2 «K» (√ M 2 «K») 2 S j e j * a j
          ≤
      «u».multiCost «L» «S» d h «M» - Ultrafilter.multiCost «u» «L» «S» d h G «L».degreePlain b s
class _root_.Degree.PenaltyTheory where
  bound {«B»: Type} [Field «B»] [CharZero «B»] {«p» Ω} «u» («L»: Ω → Nat.Primes.LocalModel «B» «p»)
      b
      (rate: Ultrafilter.degreeRate «u» «L» b) {«X» : TyOn Ω} [Finite.Each «X»] [Nonempty.Each
          «X»]
      (A : Q ω Cone.Env _) (c : Q ω Cone.PriceModel.Body V «L» ω lab _) «S» («Z» : J Q ω «X» «B») d
      h s (hd : d < h) (hs : OVal s) (pen : Ω → FnR ℕ) «G» (ct : ContinuousAt «G» (0, C h
      d*S.mass/s)) (ok : tail ω «u» V c ω Sep ∧ V A ω Typed «S» F «Z» ω ∧ (Q x V «L» ω av G «Z» ω x
          < Real.exp L X s F b ω) ∧ pen ω 0 = 0 ∧ Monotone F pen ω ∧ ∀ n [NeZero n] «k», 𝔼 «w» :
              Nat.WeakComposition n «k», pen ω mk w.val ≤ «G» (1 / b ω, «k» / n / b ω)) :
                  «u».asymptoticMk names ω (c ω + V w eK Cone.PriceModel.legSeries «Z» ω 0 atSite
                      h.coneUp).cost A ≤ «u».asymptoticMk names ω (c ω + V w eK
                          Cone.PriceModel.legSeries «Z» ω F pen ω atSite h.coneUp +
                              Cone.PriceModel.bodyTap _ d.coneUp F «Z» ω).cost A +
                                  «u».asymptoticConst F «G» fee 0 X M C h d S.mass s
open Matrix
variable («L» : Nat.Primes.LocalModel B₁ p₁) («k») {I «J» : Type} [Fintype I]
def _root_.Nat.Primes.LocalModel.rearRows («S» : I → Cone.Sector) : Cone.Rows <| I → «L».R «k» where
  ι := I
  tag := «S»
  α := «L».R «k»
  equiv := .refl _
variable («S» : I → Cone.Sector) (d) (h : «J» → Plane) (r)
def _root_.Nat.Primes.LocalModel.ι.rearScene : «L».lab.Scene (I → «L».R «k») I «J» where
  c := «L».lab.bodyView F X «L».rearRows «k» «S» backs r
  h
  z i x := «L».lift «k» <| x i
  d
  int _ _ := «L».lift_av _
variable [Fintype «J»] («M» : «J» → p «L».lab.Leg I → «L».R «k»)
def _root_.Nat.Primes.LocalModel.rearFront := «L».lab.bodyTap d id + S j V «M» j atSite F h j
def _root_.Nat.Primes.LocalModel.rearCost :=
  «L».rearFront «k» d h «M» |>.cost F Function.Each.envPi receipt i w Cone.Sector.atom «S» i
def _root_.Nat.Primes.LocalModel.oneBody (s : FnR «J») :=
  «L».lab.bodyTap d id + S j V «L».lab.legPower («L».lab.scl F s j • «L».lift «k») atSite F h j
