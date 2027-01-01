-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
attribute [local simp] Finset.prod_mul_distrib Matrix.one_apply Finset.mul_sum
  Finset.sum_add_distrib
section
open Matrix
variable {K n : Type} [Field K] (v : AbsoluteValue K ℝ)
theorem _root_.IsNonarchimedean.av_sum_le {v : AbsoluteValue ..} (hv : IsNonarchimedean v) {s}
    {f : n → K} {r : ℝ} : 0 ≤ r → (∀ i ∈ s, v (f i) ≤ r) → v (∑ i ∈ s, f i) ≤ r := fun hr h => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      simpa
      exact Trans.trans (hv.apply_sum_le_sup hs) (Finset.sup'_le.infer2 h)
def _root_.AbsoluteValue.sp (x : Kˣ) :=
  Real.log <| v x
theorem _root_.Degree.exp_sp x : Real.exp (v.sp x) = v x :=
  Real.exp_log <| v.pos x.ne_zero
theorem _root_.Degree.sp_mul x y : v.sp (x * y) = v.sp x + v.sp y := Real.exp_injective <| by simp
    [Real.exp_add, Degree.exp_sp]
theorem _root_.Degree.sp_inv x : AbsoluteValue.sp v x⁻¹ = -v.sp x := by
  grind [Degree.sp_mul.infer3.symm, inv_mul_cancel]
variable [DecidableEq n] [Fintype n] (A₁ : GL n K) (d : n → Kˣ)
def _root_.AbsoluteValue.lcd :=
  v.sp (GeneralLinearGroup.det A₁)
theorem _root_.Degree.exp_lcd : Real.exp (v.lcd A₁) = v A₁.val.det :=
  Degree.exp_sp.infer2
theorem _root_.Degree.lcd_mul B : v.lcd (A₁ * B) = v.lcd A₁ + v.lcd B := by
  grind [AbsoluteValue.lcd, Degree.sp_mul]
theorem _root_.Degree.lcd_inv : AbsoluteValue.lcd v A₁⁻¹ = -v.lcd A₁ := by
  grind [AbsoluteValue.lcd, Degree.sp_inv]
def _root_.Degree.dia : (n → Kˣ) →* GL n K
    where
  toFun d := ⟨diagonal (d ·), diagonal fun i => ((d i)⁻¹ :), by simp, by simp⟩
  map_one' := Units.ext diagonal_one
  map_mul' _ _ := Units.ext (by simp)
theorem _root_.Degree.lcd_dia : v.lcd (Degree.dia d) = ∑ i, v.sp (d i) := Real.exp_injective
    <| by simp [Degree.exp_lcd, Degree.dia, Real.exp_sum, Degree.exp_sp]
def _root_.AbsoluteValue.Size b :=
  ∀ i j, v (A₁ i j) ≤ b
theorem _root_.AbsoluteValue.av_det_le (hv : IsNonarchimedean v) (A : Matrix ..) (b : FnR n) :
    (∀ i j, v (A i j) ≤ b j) → v A.det ≤ ∏ j, b j :=
  by
  intro h
  rw [det_apply']
  apply hv.av_sum_le (Finset.prod_nonneg fun i _ => Trans.trans v.nonneg.infer1 (h i i))
  intro
  simpa using Finset.prod_le_prod₀ (by simp) (by solve_by_elim)
variable {A B : GL n K} {a b v}
theorem _root_.AbsoluteValue.Size.det_le :
    v.Size A a → IsNonarchimedean v → Real.exp (v.lcd A) ≤ a ^ Fintype.card n := by
  exact fun hA hv => by simpa [Degree.exp_lcd] using v.av_det_le hv _ _ hA
theorem _root_.AbsoluteValue.Size.mul :
    v.Size A a → IsNonarchimedean v → v.Size B b → v.Size (A * B) (a * b) := by
  intro hA hv hB i j
  have := Trans.trans v.nonneg.infer1 (hA i j)
  exact hv.av_sum_le (this.mul_nonneg (Trans.trans v.nonneg.infer1 (hB i j))) fun _ => by
    simpa using mul_le_mul hA.infer2 hB.infer2 v.nonneg.infer1 this
theorem _root_.Degree.size_one : v.Size (1 : GL n K) <| 1 := fun _ => by
  simp
  grind
def _root_.AbsoluteValue.Iso v (A : GL n K) :=
  v.Size A 1 ∧ AbsoluteValue.Size v A⁻¹ 1
section
variable (hA : v.Iso A)
include hA
theorem _root_.AbsoluteValue.Iso.inv : AbsoluteValue.Iso v A⁻¹ :=
  .intro hA.2 hA.1
theorem _root_.AbsoluteValue.Iso.mul : IsNonarchimedean v → v.Iso B → v.Iso (A * B) :=
    fun hv hB => ⟨by simpa using hA.1.mul hv hB.1, by simpa using hB.2.mul hv hA.2⟩
theorem _root_.AbsoluteValue.Iso.lcd_zero : IsNonarchimedean v → v.lcd A = 0 := by
  refine fun hv => le_antisymm (by simpa using hA.1.det_le hv) ?_
  simpa [Degree.lcd_inv] using hA.2.det_le hv
end
theorem _root_.IsNonarchimedean.isoMk :
    IsNonarchimedean v → v.Size A 1 → v A.val.det = 1 → v.Iso A :=
        fun hv hA h => .intro hA fun i j => by
        rw [← mul_one (v _), h.symm, map_mul.infer3.symm, smul_eq_mul.infer2.symm, ←
          A.val.det_updateCol_sum i (A⁻¹ · j), h, ← Finset.prod_const_one]
        apply v.av_det_le hv
        intro k l
        rw [updateCol_apply]
        split
        have : (A * A⁻¹) k j = ∑ i, A⁻¹ i j • A k i
        simp only [Units.val_mul, Matrix.mul_apply, smul_eq_mul, mul_comm]
        simpa only [this.symm, mul_inv_cancel] using Degree.size_one.infer2
        exact hA k l
def _root_.Matrix.Tri (M : Matrix n n K) :=
  ∀ σ : Equiv.Perm n, (∀ i, σ i ≠ i → M (σ i) i ≠ 0) → σ = 1
theorem _root_.Matrix.Tri.det {M : Matrix n n K} (h : M.Tri) : M.det = ∏ i, M i i := by
  rw [det_apply', Finset.sum_eq_single_of_mem 1 Finset.mem_univ.infer1]
  simp
  exact fun σ _ hσ => mul_eq_zero_of_right.infer1 <| by_contra fun hn => hσ
      (h.infer1 fun i _ => Finset.prod_ne_zero_iff.mp hn i Finset.mem_univ.infer1)
theorem _root_.IsNonarchimedean.iso_rank_one (hv : IsNonarchimedean v) x y :
    (∀ i, v (x i) ≤ 1) →
      (∀ i, v (y i) ≤ 1) →
        v (1 + y ⬝ᵥ x) = 1 → ∃ U : GL n K, v.Iso U ∧ U.val = 1 + vecMulVec x y := fun hx hy hd => by
          have : v (1 + vecMulVec x y).det = 1 := by rw
              [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hd]
          refine
            ⟨GeneralLinearGroup.mkOfDetNeZero _ (v.pos_iff.mp (this.symm ▸ one_pos)),
              hv.isoMk (fun i j => Trans.trans hv.infer2
                  (max_le Degree.size_one.infer2 ?_)) this, rfl⟩
          simpa [vecMulVec_apply] using Trans.trans
              (mul_le_of_le_one_left v.nonneg.infer1 hx.infer1) (hy j)
variable (v₁ : AbsoluteValue K ℝ) (A₂ : GL n K) {d}
def _root_.AbsoluteValue.Sing d :=
  ∃ P Q, v₁.Iso P ∧ v₁.Iso Q ∧ A₂ = P * Degree.dia d * Q
def _root_.AbsoluteValue.TDiag (e : n → Kˣ) :=
  ∃ Q, v₁.Iso Q ∧ Matrix.Tri (A₂ * Q).val ∧ ∀ i, (A₂ * Q) i i = (e i : K)
theorem _root_.IsNonarchimedean.exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) :
    ∃ d, v.Sing A d ∧ v.TDiag A d := by
  have ech A (s : Finset n) (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ Q,
      v.Iso Q ∧
        (∀ k l, l ∉ s → (A * Q) k l = A k l) ∧
          (∀ k l, l ∈ s → v ((A * Q) k l) ≤ v ((A * Q) l l)) ∧
            ∀ σ : Equiv.Perm n, (∀ l ∈ s, σ l ≠ l → (A * Q) (σ l) l ≠ 0) → ∀ l ∈ s, σ l = l
  induction s using Finset.strongInductionOn generalizing A
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  exact ⟨1, .intro Degree.size_one <| inv_one (G := GL n K) ▸ Degree.size_one, by simp⟩
  let ⟨⟨i, j⟩, hij, hmax⟩ :=
    Finset.exists_max_image.infer1 (fun r => v (A r.1 r.2)) (hs.product hs)
  let ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s := by grind
  let := GeneralLinearGroup.swap K i j
  let B := A * this
  have b k l : B k l = A k _ := congrFun vecMul_swap.infer3 l
  have bz k l hk hl := Trans.trans (b k l) (by solve_by_elim)
  have bm k l hl : v (B k l) ≤ v (B i i)
  by_cases hk : k ∈ s
  simpa [b] using hmax (k, Equiv.swap i j l) (Finset.mem_product.mpr ⟨hk, perm hl⟩)
  simp [bz k l hk hl]
  let x l := if l ∈ s ∧ i ≠ l then -B i l / B i i else 0
  have hx l : v (x l) ≤ 1
  unfold x
  split
  rename_i hl
  simpa using div_le_one_of_le₀ (bm _ _ hl.1) v.nonneg.infer1
  simp
  let ⟨Y, iy, Hy⟩ := hv.iso_rank_one (Pi.single i 1) x (by grind) hx <| by simp [x]
  let U := this * Y
  have col k l : (A * U) k l = B k l + B k i * x l
  simp [U, mul_assoc.infer3.symm, Hy, mul_add, mul_vecMulVec, vecMulVec_apply, B]
  have : v.Iso this
  have : v.Size this 1 := fun _ _ => Degree.size_one.infer2
  tauto
  have yoff k l (hl : l ∉ s) : (A * U) k l = A k l
  simp [col, x, hl, b, Equiv.swap_apply_def]
  split_ifs <;> grind
  have yz : ∀ l ∈ s, i ≠ l → (A * U) i l = 0 := fun l hl hil => by
    by_cases h : B i i = 0
    simpa [col] using by simpa [h] using bm i l hl
    grind
  have yi k : v ((A * U) k i) ≤ v ((A * U) i i) := by simpa [col, x] using bm k i hi
  have zz k l (hk : k ∉ s) (hl : l ∈ s) : (A * U) k l = 0 := by grind
  clear col hmax b bz bm perm Hy hx hzero
  let ⟨Z, iz, ⟨zoff, zb, zt⟩⟩ := ih.infer1 hi.erase_ssubset (A * U) (by grind)
  use U * Z, (this.mul hv iy).mul hv iz
  rw [mul_assoc.infer3.symm]
  refine ⟨by grind, by grind, fun σ hn => ?_⟩
  grind [σ.injective]
  let ⟨Q, iq, ⟨_, hb, ht⟩⟩ := ech A Finset.univ (by simp)
  let B := A * Q
  have t : B.val.Tri := fun σ h => Equiv.ext fun i =>
    ht σ (by solve_by_elim) i Finset.mem_univ.infer1
  have hn : B.val.det ≠ 0 := GeneralLinearGroup.det B |>.ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at hn
  let d i := Units.mk0 _ (hn i Finset.mem_univ.infer1)
  refine ⟨d, ?_, Q, iq, t, fun _ => rfl⟩
  let P := B * Degree.dia d⁻¹
  have : P * Degree.dia d = B := by simp [P]
  refine
    .intro P <| .intro _
      ⟨hv.isoMk ?_
          (by
            simp [P, Degree.dia, t.det, d]
            apply mul_inv_cancel₀
            simp [Finset.prod_ne_zero_iff, hn]),
        iq.inv, ?_⟩
  intro i j
  apply le_of_mul_le_mul_right.infer1 <| v.pos (d j).ne_zero
  rw [one_mul, map_mul.infer3.symm, ← show (P * Degree.dia d) i j = _ from mul_diagonal ..,
    this]
  exact hb _ _ Finset.mem_univ.infer1
  simp [this, B]
theorem _root_.AbsoluteValue.Sing.left :
    v.Sing A d → IsNonarchimedean v → v.Iso B → v.Sing (B * A) d := fun ⟨P, Q, hp⟩ hv hB => ⟨B
        * P, Q, hB.mul hv hp, by grind⟩
theorem _root_.AbsoluteValue.Sing.right :
    v.Sing A d → IsNonarchimedean v → v.Iso B → v.Sing (A * B) d := by
  rintro ⟨P, Q, hp, hq, rfl⟩ hv hB
  exact .intro P <| .intro _ ⟨hp, hq.mul hv hB, mul_assoc.infer3⟩
theorem _root_.AbsoluteValue.TDiag.left (h : v.TDiag A d) e :
    v.TDiag (Degree.dia e * A) (e * d) := by
  let ⟨Q, hd⟩ := h
  use Q
  simp_all [Matrix.Tri, mul_assoc, Degree.dia]
end
section
section
open Matrix
variable {K : Type} {n} [Field K] [Fintype n] [DecidableEq n] {v₁ : AbsoluteValue K ℝ}
  {A₁ : GL n K} {d e} (hv : IsNonarchimedean v₁) (hs : v₁.Sing A₁ d) {J : Type} [Fintype J]
  {D : TyOn J} [Fintype.Each D] [DecidableEq.Each D]
def _root_.IsNonarchimedean.hinge_max (he : v₁.TDiag A₁ e) u :
    ∑ i, Max.max (v₁.sp (e i)) (v₁.sp u) ≤ ∑ i, Max.max (v₁.sp (d i)) (v₁.sp u) := by
  let ⟨R, ir, t, td⟩ := he
  let M : Matrix .. :=
    .of fun i j => if v₁.sp u ≤ v₁.sp (e i) then (A₁ * R) i j else if i = j then u else 0
  let ⟨P, Q, ⟨hp, hq, hA⟩⟩ := hs.right hv ir
  rw [Real.exp_le_exp.symm, ←
    (by
      rw [(by
            refine fun σ hn => t σ fun j h he => hn j h ?_
            simp only [M, of_apply, he, ite_eq_right h, ite_self] : Matrix.Tri M).det,
        map_prod, Real.exp_sum]
      exact rfl.prod_congr fun i _ => by
        by_cases hi : v₁.sp u ≤ v₁.sp (e i) <;> simp only [M, of_apply] <;>
        grind [Degree.exp_sp] :
      v₁ M.det = Real.exp _),
    Real.exp_sum, ←
    (by rw [det_mul, map_mul, ← Degree.exp_lcd, hq.inv.lcd_zero hv, Real.exp_zero, mul_one] :
      v₁ (M * Q⁻¹.val).det = v₁ M.det)]
  refine v₁.av_det_le hv _ _ fun i j => ?_
  by_cases hi : v₁.sp u ≤ v₁.sp (e i)
  let := P * Degree.dia d
  have : (M * Q⁻¹.val) i j = this i j
  rw [← mul_inv_cancel_right this Q, hA.symm]
  simp [Matrix.mul_apply, M, ite_eq_left hi]
  rw [this, Units.val_mul]
  simp [Degree.dia]
  apply le_trans (mul_le_of_le_one_left v₁.nonneg.infer1 (hp.1 ..))
  simpa [← Degree.exp_sp]
  rw [(by simp [Matrix.mul_apply, M, hi] : (M * Q⁻¹.val) i j = u * Q⁻¹ i j), map_mul]
  exact le_trans (mul_le_of_le_one_right v₁.nonneg.infer1 (hq.2 ..)) <| by simpa [← Degree.exp_sp]
def _root_.AbsoluteValue.degreeEnergy v (d : n → Kˣ) :=
  ∑ j, ∑ i, 2 * Max.max (v.sp (d i)) (AbsoluteValue.sp v (d j))
structure _root_.AbsoluteValue.MatrixPrice v (f : (∀ j, GL (D j) K) → FnP ℝ) where
  left A B {t} (b : FnR J) :
    (∀ j, AbsoluteValue.Size v (A j) (Real.exp (b j))) → f B t → f (A * B) (t + ∑ j, b j)
  mid A {t} (r m : ∀ j, D j → Kˣ) :
    (∀ j i, v.sp (m j i) = v.sp (r j i) / 2) →
      f A t → f (fun j => Degree.dia (r j) * A j) t → f (fun j => Degree.dia (m j) * A j) t
def _root_.AbsoluteValue.degreeTotal v (d : ∀ j, D j → Kˣ) :=
  ∑ j, AbsoluteValue.degreeEnergy v (d j)
def _root_.AbsoluteValue.SpanTest {Γ : Type} (v : AbsoluteValue K ℝ) (U : Γ → GL n K) loss :=
  ∀ (x : n → n → K) b,
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ b.exp) → ∀ i j, v (x i j) ≤ Real.exp (b + loss)
end
open Matrix
structure _root_.Cone.PriceModel.Stage (L : Cone.PriceModel) (X J : Type) where
  c : Cone.Fam L.K X
  h : J → Plane
variable {L X J} {D E : TyOn J} {W : Type}
abbrev _root_.Cone.PriceModel.Lines (L : Cone.PriceModel) (X : Type) {J : Type}
    (D : TyOn J) :=
  ∀ j, X → D j → L.K
def _root_.Cone.PriceModel.Lines.act [Fintype.Each D] [DecidableEq.Each D] :
    L.Lines X D → (∀ j, GL (D j) L.K) → Cone.PriceModel.Lines L X D := fun f A j x =>
  (A j).val *ᵥ f j x
section
variable [Fintype.Each D] [DecidableEq.Each D] (f : Cone.PriceModel.Lines L X D)
@[simp]
theorem _root_.Cone.PriceModel.Lines.act_one : f.act 1 = f := by
  funext
  simp [Cone.PriceModel.Lines.act]
theorem _root_.Cone.PriceModel.Lines.act_mul A B : f.act (A * B) = (f.act B).act A := by
  funext
  simp [Cone.PriceModel.Lines.act]
end
variable [Fintype J] (S : Cone.PriceModel.Stage L X J) [Finite X] {W : Type}
section
variable [Finite.Each D] (f : L.Lines X D) {f₁ : L.Lines X D}
abbrev _root_.Cone.PriceModel.Stage.fam :=
  S.c.tmul <| Function.famTpi fun j => Plane.atom (S.h j) fun k x => f j x k
def _root_.Cone.PriceModel.Stage.val :=
  L.price.val (S.fam f).lay (S.fam f).total
theorem _root_.Cone.PriceModel.Stage.val_scale (f₁ g : L.Lines X D) (a : J → L.K) :
    (∀ j, a j ≠ 0) →
      (∀ j x k, g j x k = a j * f₁ j x k) →
        S.val g = S.val f₁ + ∑ j, Real.log (L.av (a j)) := by
  intros
  cases nonempty_fintype X
  rw [Cone.PriceModel.Stage.val,
    (funext fun _ => by simp_all [Cone.Fam.total_apply, mul_left_comm] :
      (S.fam g).total = (∏ j, a j) • (S.fam f₁).total),
    AbsoluteValue.FlexPrice.val_smul, add_comm]
  congr
  rw [map_prod, Ne.logBot_of_ne_zero (Finset.prod_ne_zero_iff.mpr (by simp_all)),
    Real.log_prod (by simp_all)]
theorem _root_.Cone.PriceModel.Stage.val_mono [Finite.Each E] {g : L.Lines X E} : (∀ j k,
    (f₁ j · k) ∈ Submodule.span L.int (Set.range fun i x => g j x i)) → S.val f₁ ≤ S.val g :=
  fun h => Cone.Fam.Sim.val_le_of_sim (S.c.sim_refl.tmul (Cone.Fam.Sim.tpi fun j => (by
      let := Fintype.ofFinite
      choose a ha using fun k => Submodule.mem_span_range_iff_exists_fun.infer1 h.infer2
      refine Cone.Fam.sim_iff.mpr ⟨fun p => a p.2 p.1, Layout.At.pure (s := S.h j) ?_, ?_⟩
      exact fun _ => by simp_all
      intro x k
      apply (ha k).symm x |>.trans
      simp
      exact rfl.sum_congr fun _ _ => mul_comm.infer2)))
theorem _root_.Cone.PriceModel.Stage.val_le_ord [Nonempty X]
    (M : J → Cone.PriceModel.Leg ..) {b} :
    b.Gen S.c →
      b.Sep →
        (∀ j k, (f₁ j · k) ∈ (M j).space) →
          S.val f₁ ≤ (b + ∑ j, (M j).atSite (S.h j)).ord := fun hc hb hf => by
            choose n g hg using (M · |>.exists_gen)
            exact
              Cone.PriceModel.Body.Gen.val_ord
                  (hc.add (Cone.PriceModel.Body.gen_sum fun j => (hg j).atSite <| S.h j))
                  hb.add_right.infer1 ▸
                S.val_mono fun j k => hg j |>.symm.le hf.infer2
end
variable [Finite.Each D] [Fintype W] [DecidableEq W] [Nonempty W] in
theorem _root_.Cone.PriceModel.Stage.proj {s : Finset Plane} (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s) (hh : ∀ j, S.h j ∈ s) (label : ∀ j, D j → W) f :
    ∃ d : J → W,
      S.val f ≤
        S.val (fun j x k => if label j k = d j then f j x k else 0) +
          ↑(s.flatWidth * Real.log (Nat.card (J → W))) := by
  classical
  have : (S.fam f).lay.supp ⊆ s := Trans.trans Layout.supp_prod.infer2 (hc.union_subset
      (Trans.trans Layout.supp_pi.infer1
    (Set.iUnion_subset fun j => (Layout.supp_atom.infer2.trans) (by grind))))
  let F (d : J → W) := fun j x k => if label j k = d j then f j x k else 0
  rw [Nat.card_eq_fintype_card, Cone.PriceModel.Stage.val, ←
    (by
      let := Fintype.ofFinite X
      refine funext fun p => (Finset.sum_apply.infer3.trans) ?_
      simp [Cone.Fam.total_apply, F]
      rw [Finset.sum_comm]
      congr with x
      simp [Finset.mul_sum.infer3.symm,
        ← Fintype.prod_sum fun j a => if label j (p.2 j) = a then f j x (p.2 j) else 0] :
      ∑ d, (S.fam (F d)).total = (S.fam f).total)]
  apply L.price.exists_term <;> assumption
variable [Fintype.Each D] [DecidableEq.Each D] (f : W → L.Lines X D)
open Topology
theorem _root_.Cone.PriceModel.Stage.det [Nonempty.Each D] {Γ} (U : Γ → ∀ j, GL _ L.K)
    (hu : ∀ g j, AbsoluteValue.Iso L.av <| U g j)
    (hsymm :
      ∀ w g,
          ∃ w',
            ∃ e : Equiv.Perm X,
              (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : FnR J) (hs : ∀ j, L.av.SpanTest (fun xc => U xc j) (loss j)) A w₀ {r t : ℝ} (lo : ↑r
        ≤ S.val (f w₀)) (hi : (∀ w, S.val ((f w).act A) ≤ ↑t)) : r + ∑ j, (L.av.lcd
        (A j) / Fintype.card (D j) - loss j) ≤ t := by
  have midAux f (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, L.av.sp (r j i) + L.av.sp (s j i) = 0) :
    S.val f ≤
      Max.max (S.val (f.act fun xc => Degree.dia (r xc)))
        (S.val (f.act fun xc => Degree.dia (s xc)))
  let d (t : ∀ j, D j → L.Kˣ) (p : S.fam f |>.idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure t : S.fam f |>.lay.Pure <| d t :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h => by simp_all
  have ne t p : d t p ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  simp
  have e t : (S.fam (f.act fun xc => Degree.dia (t xc))).total = (S.fam f).total * d t
  let := Fintype.ofFinite X
  exact funext fun _ => by
    simp [Cone.Fam.total_apply, d, Cone.PriceModel.Lines.act,
    Degree.dia, mulVec_diagonal, Finset.sum_mul, mul_assoc, mul_comm]
  unfold Cone.PriceModel.Stage.val
  rw [e, e]
  generalize (S.fam f).total = T
  let M := (S.fam f).lay
  by_cases h : T = 0
  simp [h]
  let ⟨y, hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h, L.price.val_eq_real, L.price.val_eq_real,
    WithBot.coe_max.infer2.symm, WithBot.coe_le_coe]
  all_goals try exact Function.ne_iff.mpr ⟨y, (by simp_all)⟩
  have :=
    L.core.diag (M.map fun a => (a, a)) T (d r) (d s) (t := 1 / 2) (by norm_num)
      ((pure r).map _) ((pure s).map _) (ne r) (ne s) fun p => by
      rw [sub_half, mul_add.infer3.symm, map_prod, map_prod, Real.log_prod, Real.log_prod,
          Finset.sum_add_distrib.symm, Finset.sum_eq_zero
          (by solve_by_elim), MulZeroClass.mul_zero] <;>
        simp
  simp [← Layout.map_comp, Function.comp_def, ← add_smul,
    show M.map (·) = M from M.map_id] at this
  grind
  let pr A (x : ℝ) := ∀ w, S.val ((f w).act A) ≤ ↑x
  have hf : AbsoluteValue.MatrixPrice L.av pr := by
    constructor
    intro A B x b hb hx w
    rw [Cone.PriceModel.Lines.act_mul, WithBot.coe_add]
    refine le_trans ?_ <| add_le_add (hx w) le_rfl
    choose a ha using (L.core.onto.infer1 <| Real.exp_pos <| b ·)
    have n j : a j ≠ 0 := L.av.pos_iff.mp <| ha j ▸ Real.exp_pos.infer1
    have :=
      S.val_scale ((f w).act B) (fun j x k => a j * (f w).act B j x k) a n
        (by grind)
    simp_rw [ha, Real.log_exp] at this
    refine this ▸ S.val_mono fun j k => Submodule.mem_span_range_iff_exists_fun.infer1 |>.mpr ?_
    use fun i =>
      ⟨A j k i / a j, by
        simpa [L.core.mem_int, ha, div_le_one <| Real.exp_pos.infer1] using hb.infer3⟩
    funext
    rw [Finset.sum_apply]
    congr with i
    change A j k i / a j * (a j * _) = _
    grind
    intro B x r m hm hx hy w
    specialize hx w
    specialize hy w
    change S.val ((f w).act (_ * B)) ≤ _ at hy ⊢
    rw [Cone.PriceModel.Lines.act_mul] at hy ⊢
    generalize (f w).act B = g at hx hy ⊢
    have :=
      midAux (g.act fun xc => Degree.dia (m xc)) m⁻¹ (r * m⁻¹) <|
        by
        simp [Degree.sp_inv, Degree.sp_mul, hm]
        grind
    rw [Cone.PriceModel.Lines.act_mul.infer3.symm, Cone.PriceModel.Lines.act_mul.infer3.symm,
      show (fun j => Degree.dia _) * _ = 1 by
        exact funext fun _ => by simp,
      show _ * _ = fun xc => Degree.dia (r xc) by
        exact funext fun _ => by simp,
      Cone.PriceModel.Lines.act_one] at this
    exact this.trans <| max_le hx hy
  have hv := L.core.ultra
  have ho : Function.Surjective L.av.sp
  intro x
  let ⟨a, ha⟩ := L.core.onto _ x.exp_pos
  use Units.mk0 a <| L.av.pos_iff.mp <| ha.symm ▸ x.exp_pos,
    Real.exp_injective <| Trans.trans Degree.exp_sp.infer2 ha
  have hiU B g : pr B t → pr (B * U g) t
  intro hx w
  let ⟨w', ⟨e, he, hf⟩⟩ := hsymm w g
  rw [Cone.PriceModel.Lines.act_mul]
  apply le_trans _ (hx w')
  rw [show ((f w).act _).act B = fun j x => (f w').act B j <| e x from
      funext fun j => funext fun x => congrArg (B j |>.val.mulVec ·) hf.infer2]
  let g := (f w').act B
  rw [Cone.PriceModel.Stage.val, Cone.PriceModel.Stage.val, ←
    (by
      let := Fintype.ofFinite X
      funext
      rw [Cone.Fam.total_apply, Cone.Fam.total_apply]
      exact e.sum_equiv _ _ fun _ => rfl : ((S.fam g).comap e).total = (S.fam g).total)]
  exact (he.tmul (by rfl)).val_le_of_sim
  let fees δ j := 2 * δ + loss j - L.av.lcd (A j) / Fintype.card (D j)
  let bound δ := t + ∑ j, fees δ j
  have pos δ (hδ : 0 < δ) : r ≤ bound δ
  let S :=
    {x |
      ∃ B d,
        pr B t ∧
          (∀ j, L.av.lcd (B j) = AbsoluteValue.lcd L.av (A j)) ∧
            (∀ j, AbsoluteValue.Sing L.av (B j) <| d j) ∧ x = L.av.degreeTotal d}
  have lower : BddBelow S
  use ∑ j, ∑ _i : D j, 2 * L.av.lcd (A j)
  rintro _ ⟨B, d, _, h, hs, rfl⟩
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  obtain ⟨P, Q, hp, hq, eq⟩ := hs j
  simp [← h, eq, Degree.lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, Degree.lcd_dia]
  grind [Finset.sum_le_sum]
  let ⟨_, ⟨B, d, hBA, hBl, hBd, rfl⟩, hmin⟩ :=
    exists_lt_of_csInf_lt
        (by
          choose d hd _ using fun xc => hv.exists_sing_tri (A xc)
          exact ⟨_, A, ⟨d, hi, ⟨by simp, hd, rfl⟩⟩⟩ : S.Nonempty) <|
      lt_add_of_pos_right _ hδ
  suffices h : pr 1 (bound δ) from WithBot.coe_le_coe.mp <| lo.trans <| by simpa using h w₀
  rw [← inv_mul_cancel B]
  apply hf.left.infer2 _ _ hBA
  intro j
  unfold fees
  rw [hBl.infer1.symm]
  have h g : AbsoluteValue.Size L.av (B j * U g j * (B j)⁻¹) <| Real.exp <| 2 * δ
  have hu' := hiU B g hBA
  let U := U g
  have hu : ∀ j, AbsoluteValue.Iso L.av (U j) := hu g
  choose r hr _ using fun j => hv.exists_sing_tri <| B j * U j * (B j)⁻¹
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho _
  let C j := Degree.dia (m j) * (Q j * B j)
  have endpoint j : Degree.dia (r j) * (Q j * B j) = (P j)⁻¹ * _
  rw [eq_inv_mul_iff_mul_eq, mul_assoc.infer3.symm, mul_assoc.infer3.symm, ← heq,
    inv_mul_cancel_right]
  have : pr C t := by
    refine
      hf.mid (Q * B) r m hm
        (by simpa using hf.left Q B 0 (fun j => Real.exp_zero ▸ (hq j |>.1)) hBA) ?_
    rw [show (Degree.dia _ * (Q * B) ·) = P⁻¹ * (B * U) from funext endpoint]
    simpa using hf.left P⁻¹ _ 0 (fun j => Real.exp_zero ▸ (hp j).2) hu'
  have hcl j : L.av.lcd (C j) = L.av.lcd (B j)
  have e := congrArg L.av.lcd (heq j)
  simp [Degree.lcd_mul, Degree.lcd_dia, Degree.lcd_inv, hu j |>.lcd_zero hv, hq j |>.lcd_zero hv,
    hp j |>.lcd_zero hv] at e
  simp [C, Degree.lcd_mul, Degree.lcd_dia, hm, ← Finset.sum_div, ← e, hq j |>.lcd_zero hv]
  choose e he het using fun xc => hv.exists_sing_tri (C xc)
  let Dm j := ∑ i, |L.av.sp <| m j i|
  suffices hbound : ∀ i, L.av.sp (r j i) ≤ 2 * δ
    by
    rw [heq]
    simpa using
      ((hp j).1.mul hv <| fun i l => by
        by_cases hij : i = l <;>
        simp [Degree.dia, hij, ← Degree.exp_sp, hbound, Real.exp_pos.infer1.le]).mul
        hv (hq j).1
  intro i
  rw [← div_le_iff₀' (by norm_num), hm.infer2.symm]
  exact
    (le_abs_self.infer1).trans
      ((Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans
        ((Finset.single_le_sum fun _ _ => by positivity (Finset.mem_univ j)).trans
          (le_of_add_le_add_left <|
            (by   rw [AbsoluteValue.degreeTotal, Finset.sum_add_distrib.symm]
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hs := hBd j |>.left hv <| hq j
                  have hr : L.av.Sing (Degree.dia (r j) * (Q j * B j)) (d j) := by
                    simpa [endpoint] using (hBd j |>.right hv <| hu j).left hv (hp j).inv
                  let a := (m j)⁻¹ * e j
                  have := (het j).left (m j)⁻¹
                  simp [C] at this
                  let F u i :=
                    Max.max (L.av.sp (a i)) (L.av.sp u) +
                      Max.max (L.av.sp ((r j * a) i)) (L.av.sp u)
                  have low u i :
                    2 * Max.max (L.av.sp (e j i)) (L.av.sp u) ≤ F u i ∧
                      (u = e j i →
                        F u i = 2 * Max.max (L.av.sp (e j i)) (L.av.sp u) + |L.av.sp (m j i)|)
                  grind [Pi.mul_apply, Pi.inv_apply, Degree.sp_mul, Degree.sp_inv, hm j]
                  have high u : ∑ i, F u i ≤ ∑ i, 2 * Max.max (L.av.sp (d j i)) (L.av.sp u)
                  rw [Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, two_mul]
                  exact add_le_add (hv.hinge_max hs this u) (hv.hinge_max hr (this.left (r j)) u)
                  unfold AbsoluteValue.degreeEnergy Dm
                  calc
                    _ ≤ ∑ l, ∑ i, F (e j l) i := by
                      rw [Finset.sum_add_distrib.symm]
                      exact Finset.sum_le_sum fun l _ => by
                        rw [le_sub_iff_add_le'.symm, Finset.sum_sub_distrib.infer2.symm]
                        apply le_trans.infer1 <|
                          Finset.single_le_sum (by grind) <| Finset.mem_univ l
                        grind
                    _ ≤ ∑ l, ∑ i, 2 * Max.max (L.av.sp (d j i)) (L.av.sp (e j l)) :=
                      Finset.sum_le_sum (by simp_all)
                    _ ≤ _ := by
                      rw [Finset.sum_comm]
                      exact Finset.sum_le_sum fun l _ =>
                        le_trans (Finset.sum_le_sum (by grind)) high.infer1 :
                  AbsoluteValue.degreeTotal .. + ∑ j, Dm j ≤
                    AbsoluteValue.degreeTotal.infer2).trans <|
              hmin.le.trans <|
                add_le_add_left (csInf_le lower ⟨C, e, ⟨this, by grind, ⟨he, rfl⟩⟩⟩) _)))
  let A := B j
  let ⟨(r, i), hm⟩ := Finite.exists_max fun p : D j × D j => L.av <| A p.1 p.2
  intro k l
  rw [Real.exp_sub, le_div_iff₀' Real.exp_pos.infer1]
  apply
    (mul_le_mul_of_nonneg_right
        (by
          have := Fintype.card_ne_zero (α := D j)
          apply this.le_of_pow_le_pow_left₀ (L.av.nonneg _)
          rw [Real.exp_nat_mul.infer2.symm, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr this]
          exact (by
                  intro
                  simp_all : AbsoluteValue.Size L.av A <| L.av <| A r i).det_le hv)
        L.av.nonneg.infer1).trans
  rw [map_mul.infer3.symm]
  apply hs j _ (2 * δ) _ i k
  refine fun g => le_trans (congrArg L.av ?_).le <| h g r l
  simp [A, mul_assoc, Matrix.mul_apply, mul_comm, mul_left_comm]
  have :=
    ge_of_tendsto
        ((by fun_prop : Continuous bound).tendsto 0 |>.mono_left nhdsWithin_le_nhds :
          Filter.Tendsto bound (𝓝[>] 0) _) <|
      eventually_nhdsWithin_of_forall pos
  grind [Finset.sum_neg_distrib]
end
section
variable {n} {R I : Type}
section
open Matrix
variable [CommSemiring R] [CommSemiring I] {d} (m : Nat.WeakComposition n d)
@[simps!]
def _root_.Nat.WeakComposition.homogIdx :=
  Finsupp.equivFunOnFinite.symm m.val
variable (A B : Matrix n.Fin n.Fin R) (φ : R →+* I) (d)
def _root_.Nat.WeakComposition.homogMon (x : n.Fin → R) (m : n.WeakComposition d) :=
  ∏ j, x j ^ m.val j
def _root_.Matrix.lin :=
  A.map MvPolynomial.C *ᵥ MvPolynomial.X
def _root_.Matrix.homogMat : Matrix (n.WeakComposition d) (n.WeakComposition d) <| R :=
  .of fun m l => Nat.WeakComposition.homogMon d A.lin m |>.coeff l.homogIdx
theorem _root_.Matrix.eval_mat x m :
    m.homogMon d (A.map φ *ᵥ x) = ∑ l, φ (A.homogMat d m l) * l.homogMon d x := by
  have hm : m.homogMon d A.lin = ∑ l, MvPolynomial.monomial l.homogIdx (A.homogMat d m l) := by
    ext k
    by_cases e : k.degree = d
    rw [Finsupp.degree_eq_sum] at e
    let : Nat.WeakComposition .. := .mk k e
    simp [show k = this.homogIdx by
          ext
          rfl,
      Subtype.val_inj, Nat.WeakComposition.homogIdx, Matrix.homogMat]
    have ne this : Nat.WeakComposition.homogIdx (d := d) this ≠ k
    rintro rfl
    apply e
    simpa [Finsupp.degree_eq_sum] using this.property
    simp [fun t => (ne t).symm,
      ((Eq.mp <| congrArg.infer1 m.property) <| MvPolynomial.IsHomogeneous.prod _ _ _ fun i => by
        have : Matrix.lin A i |>.IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum.infer2.infer1 fun _ _ =>
            MvPolynomial.isHomogeneous_C_mul_X.infer2
        simpa using this.pow.infer1 :
              Nat.WeakComposition.homogMon d (Matrix.lin A) m |>.IsHomogeneous d).coeff_eq_zero e]
  simpa [Nat.WeakComposition.homogMon, Matrix.lin, Matrix.mulVec, dotProduct] using
    congrArg (φ.eval₂Hom x) hm
theorem _root_.Degree.Homog.mat_mul :
    Matrix.homogMat d (A * B) = A.homogMat d * B.homogMat d := by
  ext
  simp [Matrix.homogMat,
    (by simp [Matrix.lin] : Matrix.lin (A * B) = A.map MvPolynomial.C *ᵥ B.lin),
    Matrix.eval_mat, MvPolynomial.coeff_sum, Matrix.mul_apply]
theorem _root_.Degree.Homog.mat_map : (A.homogMat d).map φ = Matrix.homogMat d (A.map φ) := by
  ext
  simp [Matrix.homogMat, ← MvPolynomial.coeff_map, Nat.WeakComposition.homogMon, Matrix.lin,
    Matrix.mulVec, dotProduct]
@[simp]
theorem _root_.Degree.Homog.mat_one : Matrix.homogMat d (1 : Matrix _ n.Fin R) = 1 := by
  have h m :
    Nat.WeakComposition.homogMon d (Matrix.lin (1 : Matrix n.Fin _ R)) m =
      MvPolynomial.monomial m.homogIdx 1
  simp [MvPolynomial.monomial_eq, Matrix.lin, Nat.WeakComposition.homogMon, Matrix.mulVec,
    dotProduct]
  ext
  simp [Matrix.homogMat, h, Subtype.val_inj, Nat.WeakComposition.homogIdx, eq_comm]
abbrev _root_.Nat.degreeKeys n (d : FnN I) :=
  ∀ i, Nat.WeakComposition n <| d i
variable {I₁} [Fintype I₁] (d : FnN I₁) (G : I₁ → GL (Fin n) R)
def _root_.Function.blockMon (x : I₁ → n.Fin → R) (m : n.degreeKeys d) :=
  ∏ i, ∏ j, x i j ^ (m i).val j
variable [DecidableEq I₁]
def _root_.Function.degreeRep : (I₁ → GL n.Fin R) →* GL (n.degreeKeys d) R :=
  MonoidHom.toHomUnits
    { toFun := fun G => Matrix.of fun m l => ∏ i, Matrix.homogMat.infer1 (G i).val (m i) (l i)
      map_one' := by
        ext
        simp [Fintype.prod_ite_zero, funext_iff]
      map_mul' G
        H := by
        ext
        norm_num [Degree.Homog.mat_mul, Matrix.mul_apply, Fintype.prod_sum] }
theorem _root_.Degree.rep_action x :
    (d.degreeRep G).val *ᵥ d.blockMon x = d.blockMon fun i => (G i).val *ᵥ x i := by
  funext
  change _ = ∏ i, Nat.WeakComposition.homogMon ..
  simp_rw [show ∀ i, Nat.WeakComposition.homogMon.infer1 ((G i).val *ᵥ _) _ = _ from fun i =>
      Matrix.eval_mat.infer2 (RingHom.id R) ..]
  simp [Matrix.mulVec, dotProduct, Function.degreeRep, Fintype.prod_sum,
    Nat.WeakComposition.homogMon, Function.blockMon]
end
open Matrix
variable [Field R] (v : AbsoluteValue R ℝ)
open Finset Classical
def _root_.AbsoluteValue.Spread q (s : Finset R) :=
  ∀ x ∈ s, q ≤ ∏ y ∈ s.erase x, v (x - y)
section
variable (hv : IsNonarchimedean v) {v}
include hv
theorem _root_.IsNonarchimedean.degreeNorm_one {x} : v (x - 1) < 1 → v x = 1 := by
  intro
  simpa using hv.add_eq_right_of_lt AbsoluteValue.map_neg.infer1 (a := x - 1) (b := 1) (by simpa)
end
def _root_.Nat.degreeDefect (p m : ℕ) :=
  (m : ℝ) / (p - 1) - multiplicity p m.factorial
abbrev _root_.AbsoluteValue.Mixers (S : Subring R) I n :=
  { G : I → GL (Fin n) R // ∀ i, AbsoluteValue.Iso v (G i) ∧ ∀ a b, G i a b ∈ S }
end
section
section
variable {L₁ : Cone.PriceModel} {X I J : Type} {n}
section
structure _root_.Cone.PriceModel.Scene L (X I J : Type) where
  c : Cone.PriceModel.Body L X
  h : J → Plane
  z : I → X → L.K
  d : Plane
  int : ∀ i x, L.av (z i x) ≤ 1
variable (C : Cone.PriceModel.Scene L₁ X I J)
def _root_.Cone.PriceModel.Body.degreeCopies (b : L₁.Body X) n :
    Cone.PriceModel.Body L₁ <| Fin n → X :=
  ∑ r, b.comap (· r)
def _root_.Nat.copiesLeg (M : L₁.Leg X) n : Cone.PriceModel.Leg L₁ <| Fin n → X :=
  ∑ r, M.comap (· r)
abbrev _root_.Cone.PriceModel.degreeData (L : Cone.PriceModel) (X I : Type) n :=
  (n.Fin → X) → I → Fin n → L.K
variable [Finite X]
section
def _root_.Cone.PriceModel.Scene.base :=
  C.c + L₁.bodyTap C.d id
theorem _root_.Cone.PriceModel.Scene.sep_base : C.base.Sep :=
  Plane.sep_tap.infer1 |>.add_left _
def _root_.Cone.PriceModel.Scene.stage n : L₁.Stage (Fin n → X) J :=
  ⟨Function.famTpi fun r => C.base.out.comap (· r), C.h⟩
theorem _root_.Cone.PriceModel.Scene.stage_gen n :
    (C.base.degreeCopies n).Gen (C.stage n).c :=
  Cone.PriceModel.Body.gen_sum fun _ => C.base.out_gen.comap.infer1
def _root_.Cone.PriceModel.Scene.data n : L₁.degreeData X I n := fun x i r => C.z i <| x r
def _root_.Cone.PriceModel.Scene.input (s : I → FnR J) j i :=
  L₁.scl (s i j) • C.z i
variable [Fintype J]
def _root_.Cone.PriceModel.Scene.body (M : J → Cone.PriceModel.Leg ..) :=
  C.base + ∑ j, (M j).atSite (C.h j)
theorem _root_.Cone.PriceModel.Scene.ord_copies [Nonempty X] n M :
    (C.base.degreeCopies n + ∑ j, (n.copiesLeg (M j)).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  simp [Nat.copiesLeg, Cone.PriceModel.Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [Cone.PriceModel.Scene.body, Cone.PriceModel.Body.degreeCopies] using
    Cone.Costs.ord_pi fun _ : Fin n => (C.sep_base.add_right.infer1 : (C.body M).Sep)
variable [Fintype I]
def _root_.Cone.PriceModel.Scene.raw s j :=
  ∑ i, L₁.legPower (C.input s j i)
end
section
variable [Fintype I] (s : I → FnR J)
def _root_.Function.degreeEntry j (w : Cone.PriceModel.degreeData L₁ X ..)
    (k : Fin n → FnN I) x :=
  ∏ r, ∏ i, (L₁.scl (s i j) * w x i r) ^ k r i
def _root_.Nat.degreeKeys.degreeParts {d : FnN I} (m : Nat.degreeKeys n d) r i :=
  m i |>.val r
def _root_.Function.degreeBlock (d : J → FnN I) :
    L₁.degreeData X I n → Cone.PriceModel.Lines L₁ (n.Fin → X) fun j => n.degreeKeys <| d j :=
  fun w j x m => s.degreeEntry j w m.degreeParts x
end
variable [Fintype I] {s}
theorem _root_.Cone.PriceModel.Scene.gen_raw {D} n j (e : FnN D)
    (h : ∀ i, (L₁.legPower (C.input s j i)).Gen (C.input s j i ^ e ·)) :
    Nat.copiesLeg (C.raw s j) n |>.Gen fun k : _ → I → D =>
      Function.degreeEntry s j (C.data n) fun r i => e <| k r i := by
  have gen {X I} [Fintype I] {M : I → L₁.Leg X} {D : TyOn I} {f : ∀ i, D i → X → L₁.K}
    (h : ∀ i, (M i).Gen (f i)) : ∑ i, M i |>.Gen fun k : ∀ i, D i => ∏ i, f i k.infer1
  classical
  unfold Cone.PriceModel.Leg.Gen at h ⊢
  simp only [show (∑ i, M i).space = ∏ i, (M i).space by
      induction (Finset.univ : Finset I) using Finset.induction_on <;> simp
          [*], h.infer1.symm, Submodule.prod_span]
  congr
  ext
  rw [Set.mem_finsetProd]
  refine ⟨by grind, ?_⟩
  rintro ⟨g, hg, rfl⟩
  choose k hk using fun ξ₁ => Set.mem_range.mp (hg (Finset.mem_univ ξ₁))
  use k, by simp_all
  refine (congrArg.infer1 ?_).mp (gen fun r => gen h |>.comap _)
  funext
  simp [Function.degreeEntry, Cone.PriceModel.Scene.data, Cone.PriceModel.Scene.input]
variable [Fintype J] [Nonempty X]
def _root_.Cone.PriceModel.Scene.Good s ε n d :=
  ↑(n * ((C.body (C.raw s)).ord - ε)) ≤ (C.stage n).val (s.degreeBlock d (C.data n))
theorem _root_.Cone.PriceModel.Scene.good (hs : 0 ≤ s) {ε} :
    0 < ε → ∃ n, 0 < n ∧ ∃ d, C.Good s ε n d := fun hε => by
      classical
      let this := Insert.insert 0 <| C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h
      have h :=
        (Real.tendsto_log_linear (Nat.card X) (by positivity)).const_mul
          (this.flatWidth * Fintype.card J * Fintype.card I)
      rw [MulZeroClass.mul_zero] at h
      let ⟨n, hn, h⟩ := ((Filter.eventually_gt_atTop 0).and (h.eventually <| ge_mem_nhds hε)).exists
      have ht : this.flatWidth * Real.log (Nat.card <| J → I → Fin (n * Nat.card X + 1)) ≤ n * ε
      rw [← div_le_iff₀' (by positivity)]
      simp [mul_assoc.infer3.symm]
      grind
      let S := C.stage n
      have hh j : C.h j ∈ this := by simp [this]
      let D := n.Fin → I → Fin (Nat.card X)
      let : Cone.PriceModel.Lines L₁ _ D := fun j x k =>
        s.degreeEntry j (C.data n) (fun r i => k r i) x
      let label (_ : J) (k : D) i : Fin _ :=
        .mk _
          <| Nat.lt_succ_of_le <| by
            simpa using Finset.sum_le_sum (s := Finset.univ) fun r _ => k r i |>.isLt.le
      let ⟨a, ha⟩ :=
        S.proj Finset.insert_nonempty.infer2
          (Trans.trans Layout.supp_pi.infer1 (Set.iUnion_subset <| by simp_all [Set.subset_def])) hh
          label this
      use n, hn, fun j i => a j i |>.val
      unfold Cone.PriceModel.Scene.Good
      rw [← WithBot.add_le_add_iff_right WithBot.coe_ne_bot, WithBot.coe_add.infer2.symm, mul_sub,
        sub_add_cancel, ←
        (C.ord_copies.infer2.symm ▸ by
          refine
            Cone.PriceModel.Body.Gen.val_ord
              ((C.stage_gen n).add (Cone.PriceModel.Body.gen_sum fun j => ?_))
              ((Cone.PriceModel.Body.sep_pi C.sep_base).add_right _)
          exact
            (C.gen_raw n j Fin.val fun i =>
                  Cone.PriceModel.Leg.gen_power_card fun x =>
                    L₁.int.mul_mem (L₁.scl_mem_int.mpr hs.infer2) C.int.infer2).atSite
              _ :
          S.val this = ↑(n * C.body.infer1.ord))]
      refine ha.trans <| add_le_add (S.val_mono (fun j k => ?_)) <| WithBot.coe_le_coe.mpr ht
      by_cases hk : label j k = a j <;> simp [hk]
      exact Submodule.subset_span ⟨fun ξ₁ => .mk _ <| congrArg Fin.val <| congrFun hk ξ₁, rfl⟩
      exact Submodule.zero_mem.infer1
variable {C}
theorem _root_.Cone.PriceModel.Scene.Good.perturb [NeZero n] {d ε t} (h : C.Good s ε n d) (ht : 0
    ≤ t) : (C.body (C.raw s)).ord - ε + ∑ j, ∑ i, d j i / n * (s i j - t i j) ≤
          (C.body (C.raw t)).ord := by
  let c j i := L₁.scl (t i j) / L₁.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  let localVal' := C.data n
  have be j x m : t.degreeBlock d localVal' j x m = a j * s.degreeBlock d localVal' j x m
  have scaled i : L₁.scl (t i j) = c j i * L₁.scl (s i j) := by simp [c]
  simp [Function.degreeBlock, Function.degreeEntry, scaled, mul_assoc, mul_pow, a]
  left
  simp [Finset.prod_comm, Finset.prod_pow_eq_pow_sum, Nat.degreeKeys.degreeParts,
    (m · |>.property)]
  have : 0 < (n : ℝ) := Nat.cast_pos.mpr NeZero.pos.infer1
  have logeq j : n * ∑ i, d j i / n * (s .. - t ..) = Real.log (L₁.av (a j))
  rw [map_prod, Real.log_prod, Finset.mul_sum]
  congr with i
  simp [c, Real.log_div]
  field_simp
  ring
  simp [c]
  rw [this.mul_le_mul_iff_right₀.symm, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [WithBot.coe_le_coe.symm, WithBot.coe_add]
  let := C.stage n
  apply
    le_trans.infer1
      (C.ord_copies.infer2.symm ▸ this.val_le_ord.infer1 (C.stage_gen n)
          (Cone.PriceModel.Body.sep_pi C.sep_base) fun j m =>
        (C.gen_raw n j id fun i =>
              Cone.PriceModel.Leg.gen_power fun x =>
                L₁.int.mul_mem (L₁.scl_mem_int.mpr ht.infer2) C.int.infer2).mem
          _ :
        this.val (Function.degreeBlock t d localVal') ≤ ↑(n * (C.body (C.raw t)).ord))
  exact this.val_scale.infer2 a (by simp [a, c, Finset.prod_ne_zero_iff]) be ▸ h.add_le_add le_rfl
end
def _root_.Function.Load [Fintype I] (M : Cone.PriceModel.Leg ..) (z : I → X → L₁.K)
    (pen : FnR <| FnN I) :=
  ∀ k, L₁.scl (pen k) • ∏ i, z i ^ k i ∈ M.space
section
variable [Fintype I]
theorem _root_.Function.Load.translate {M} {z : I → X → L₁.K} {pen} (h : z.Load M pen)
    (hm : Monotone pen) {E} (hc : E.Closed) {y} (hy : ∀ i, y i - z i ∈ E.space) :
    Function.Load (M + E) y pen := by
  classical
  intro
  have e i := by
    simpa [add_sub_cancel, mul_assoc, Fin.sum_univ_eq_sum_range.infer2.symm] using
      add_pow (z i) <| y i - z i
  simp_rw [e, Fintype.prod_sum, Finset.smul_sum]
  exact Submodule.sum_mem _ fun m _ => by
    rw [Finset.prod_mul_distrib, smul_mul_assoc.infer3.symm]
    apply
      Submodule.mul_mem_mul
        (L₁.shrink (by simpa using hm fun i => Nat.lt_succ_iff.mp (m i).isLt) h.infer1)
    exact
      hc.subring.prod_mem fun i _ =>
        hc.mul_mem (hc.subring.pow_mem (hy i) _) (natCast_mem hc.subring _)
def _root_.Function.degreeNet (s : I → FnR J) (g : J → FnR (FnN I)) j k :=
  ∑ i, k i * s i j - g j k
theorem _root_.Degree.load_net M (z : I → X → L₁.K) s g (j : J) :
    z.Load M (Function.degreeNet s g j) ↔
      ∀ k, L₁.scl (-g j k) • ∏ i, (L₁.scl (s i j) • z i) ^ k i ∈ M.space :=
          forall_congr' fun k => by
        simp [smul_pow, Finset.prod_smul, smul_smul]
        have :
          L₁.av (L₁.scl (s.degreeNet g j k)) = L₁.av (L₁.scl (-g j k) * ∏ i, L₁.scl (s i j) ^ k i)
        simp [Function.degreeNet, sub_eq_add_neg, ← Finset.sum_neg_distrib, Real.exp_add,
            Real.exp_sum,
          ← Real.exp_nat_mul]
        use L₁.shrink this.ge, L₁.shrink this.le
end
variable (C : L₁.Scene X I J) (L : Cone.PriceModel)
def _root_.Cone.PriceModel.Scene.err : L₁.degreeData X I n → n.Fin → I → (n.Fin → X) → L₁.K :=
  fun w r i x => w x i r - C.z i (x r)
variable [Finite X]
theorem _root_.Cone.PriceModel.Scene.copies_base n :
    C.base.degreeCopies n = C.c.degreeCopies n + L₁.bodyTap C.d id := by
  simp [Cone.PriceModel.Body.degreeCopies, Cone.PriceModel.Scene.base, ProbeCalculus.tap_pi]
variable [Fintype I] (L : Cone.PriceModel)
def _root_.Cone.PriceModel.Scene.plus M w :=
  Nat.copiesLeg M n + ∑ r, ∑ i, L₁.legPower (C.err w r i)
def _root_.Cone.PriceModel.sceneFactor (g : J → FnR (FnN I)) : J → (Fin n → FnN I) → L.Kˣ :=
  fun j k => ∏ r, Units.mk0 (L.scl <| -g j (k r)) L.scl_ne_zero.infer1
variable [Fintype J] [DecidableEq I]
def _root_.Plane.sceneBudget (I : Type) [Fintype I] d (h : J → Plane) q :=
  ∑ j, ∑ _ : I, Real.boseCost (Dist.dist d (h j)) q
def _root_.Cone.PriceModel.sceneMat (g : J → FnR (FnN I)) n (d : J → FnN I) j :
    GL (Nat.degreeKeys n (d j)) L.K :=
  Degree.dia (L.sceneFactor g j <| Nat.degreeKeys.degreeParts ·)
end
open Matrix BigOperators
variable {L X I J} {n : ℕ}
variable [Finite X] (C : Cone.PriceModel.Scene L X I J) in
def _root_.Cone.PriceModel.Scene.Symmetry q S :=
  ∀ n (G : L.av.Mixers S ..),
    ∃ e : Equiv.Perm _,
      C.base.degreeCopies n ≤ (C.base.degreeCopies n).comap e ∧
        ∀ x i r,
          L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ Real.exp (-q)
variable [Fintype I] [DecidableEq I] [NeZero n]
def _root_.Nat.degreeMean d (n : ℕ) [NeZero n] (g : FnR <| FnN I) :=
  𝔼 m : n.degreeKeys d, g (m.degreeParts 0)
variable [FiniteNE X] [Fintype J] [CharZero L.K]
  {C : Cone.PriceModel.Scene L X I J} {s d}
def _root_.Nat.sceneLoss (n : ℕ) (d : FnN I) (a t w : ℝ) :=
  (∑ i, (3 * a * d i - (n * t + d i / t) * w)) / n
set_option maxHeartbeats 1200000 in
theorem _root_.Cone.PriceModel.Scene.Good.gain {q ε a t} (h : C.Good s ε n d) (hq : 0 < q) {S}
    (hs : S ≤ L.int) (hsym : C.Symmetry q S) (ha : 0 < a)
    (hu : ∃ x ∈ S, L.av x = Real.exp (-a)) {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t) M g (load : ∀ j, Function.Load (M j) C.z (s.degreeNet g j))
    (hm : ∀ j, Monotone <| (s.degreeNet g) j) :
    (C.body (C.raw s)).ord - ε +
        ∑ j, ((n.degreeMean (d j)) (g j) - (n.sceneLoss (d j)) a t (Real.log (L.av p))) ≤
      (C.body M).ord + C.d.sceneBudget I C.h q := by
  have auxLemma d (g : FnR (FnN I)) r :
    𝔼 m : n.degreeKeys d, g (m.degreeParts r) = n.degreeMean d g
  let := Equiv.swap 0 r
  let f (m : Nat.degreeKeys ..) : n.degreeKeys d := fun i =>
    ⟨_, Trans.trans (Equiv.sum_comp this _) (m i).property⟩
  apply
    Fintype.expect_equiv <|
      Function.Involutive.toPerm f fun m => funext fun i => Subtype.ext <| by grind
  tauto
  have hv := L.core.ultra
  have span d :
    L.av.SpanTest (fun G : L.av.Mixers S I n => Function.degreeRep d G.val)
      (∑ i, (3 * a * d i - (n * t + d i / t) * Real.log (L.av p))) := by
    open Finset Classical in
      intro z b hz m l
      let ⟨ϖ, hπ, hp'⟩ := hu
      have extract (d : ℕ) :
        ∃ (s : Finset L.K) (w : s → L.K),
          (∀ x : s, (x : L.K) ∈ S) ∧
            (∀ x, L.av (w x) ≤ Real.exp (a * d)) ∧
              ∀ m ≤ d, ∑ x : s, x ^ m * w x = if m = d then 1 else 0 := by
        have hp := hp'.symm ▸ Real.exp_pos.infer1
        obtain ⟨s, hc, hm, hsp⟩ :
          ∃ s, #s = d + 1 ∧ (∀ x ∈ s, x ∈ S) ∧ AbsoluteValue.Spread L.av (L.av ϖ ^ d) s
        induction d using Nat.strong_induction_on
        rename_i d ih
        obtain rfl | hd := d.eq_zero_or_pos
        exact ⟨{0}, by simp [AbsoluteValue.Spread]⟩
        have hl : L.av ϖ < 1 := by simp_all
        have aux n {z} (hz : z ∈ S) (hm : n + n ≤ d) :
          ∃ t,
            #t = n + 1 ∧
              (∀ x ∈ t, x ∈ S) ∧
                AbsoluteValue.Spread L.av (L.av ϖ ^ d) t ∧ ∀ x ∈ t, L.av (x - z) < 1 := by
          let ⟨s, hsd, hsm, hsp⟩ := ih n (by omega)
          let : L.K ↪ L.K :=
            .mk (z + ϖ * ·) fun _ _ h => mul_left_cancel₀ (L.av.pos_iff.mp hp) h.add_left_cancel
          refine ⟨s.map this, by simp_all, ?_, ?_, ?_⟩
          all_goals
            intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          exact S.add_mem hz <| S.mul_mem hπ <| hsm x hx
          rw [Finset.map_erase.infer3.symm, Finset.prod_map]
          simp [show ∀ t, this t = z + ϖ * t from fun _ => rfl, ← mul_sub,
            Finset.card_erase_of_mem hx, hsd]
          apply (hp.le.pow_le_pow_of_le_one hl.le hm).trans
          simpa [pow_add] using mul_le_mul_of_nonneg_left (hsp x hx) <| pow_nonneg hp.le _
          change L.av (z + ϖ * x - z) < 1
          simpa using Trans.trans (hp.le.mul_le_of_le_one_right (by solve_by_elim)) hl
        let ⟨s₁, hc₁, ⟨hm₁, hp₁, hn₁⟩⟩ := aux (d / 2) S.one_mem (by omega)
        let ⟨s₀, hc₀, ⟨hm₀, hp₀, hn₀⟩⟩ := aux ((d - 1) / 2) S.zero_mem (by omega)
        simp at hn₀
        have hx x h := hv.degreeNorm_one (hn₁ x h)
        have := Finset.disjoint_left.mpr fun x h k => hn₀ x k |>.ne <| hx x h
        refine ⟨s₁ ∪ s₀, ?_, ?_, ?_⟩
        rw [Finset.card_union_of_disjoint this]
        omega
        exact fun x h => Finset.mem_union.mp h |>.elim (hm₁ x) <| hm₀ x
        have hd : ∀ x ∈ s₁, ∀ y ∈ s₀, L.av (x - y) = 1
        intro x h y k
        simp_all [sub_eq_add_neg, hv.add_eq_left_of_lt AbsoluteValue.map_neg.infer1, hx x h]
        intro x hx
        rw [Finset.erase_union_distrib,
          Finset.prod_union (this.mono Finset.erase_subset.infer2 Finset.erase_subset.infer2)]
        rcases Finset.mem_union.mp hx with hx | hx
        rw [Finset.prod_eq_one fun y hy => hd x hx y hy.mem_of_mem_erase, mul_one]
        exact hp₁ x hx
        have e y (hy : y ∈ s₁.erase x) : L.av (x - y) = 1
        rw [← neg_sub y, L.av.map_neg, hd y hy.mem_of_mem_erase x hx]
        simpa [Finset.prod_eq_one e] using hp₀ x hx
        use s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹, (by simp_all)
        constructor
        intro x
        rw [map_inv₀, map_prod, one_div.infer1.symm]
        apply (one_div_le_one_div_of_le hp.pow_pos.infer1 (hsp.infer1 x.property)).trans
        simp [hp', ← Real.exp_nat_mul, Real.exp_neg, mul_comm]
        intro m hmd
        have :=
          Lagrange.coeff_eq_sum Function.injective_id.injOn
            (by
              rw [Polynomial.degree_X_pow, hc]
              exact_mod_cast hmd.lt_succ_of_le : (Polynomial.X ^ m).degree < #s)
        rw [Finset.sum_attach.infer2.symm] at this
        simpa [div_eq_mul_inv, hc, eq_comm]
      have aux {d} (m l : Nat.WeakComposition n d) :
        ∃ (T : Type) (_ : Fintype T) (w : T → L.K) (G : T → GL _ L.K),
          (∀ t, AbsoluteValue.Iso L.av (G t) ∧ ∀ i j, G t i j ∈ S) ∧
            (∀ t, L.av (w t) ≤ Real.exp (2 * a * d)) ∧
              ∀ i j,
                  ∑ t, w t * Matrix.homogMat d (G t).val i j =
                    if (i, j) = (m, l)
                      then ϖ ^ d * ↑(Nat.multinomial Finset.univ l.val) else 0 := by
        have auxLemma (m : Nat.WeakComposition n d) :
          ∃ (s : n.Fin → Finset L.K) (w : (∀ i, s i) → L.K),
            (∀ (x : ∀ i, s i) i, (x i : L.K) ∈ S) ∧
              (∀ x, L.av (w x) ≤ Real.exp (a * d)) ∧
                ∀ {R : Type} [CommRing R] (φ : L.K →+* R) (P : n.Fin → R) Q l,
                  (∑ x, φ (w x) * ∏ i, (P i + φ (x i) * Q) ^ l.val i =
                    if l = m then Q ^ d else 0)
        choose s w hx hw he using fun i => extract _
        use s, fun x => ∏ i, w i (x i), fun x i => hx ..
        constructor
        intro
        rw [map_prod, m.property.symm, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod₀ (by simp) fun _ => fun _ => hw ..
        intro R _ φ P Q l
        have auxLemma i k (hk : k ≤ m.val i) :
          ∑ x, φ (w i x) * (P i + φ x * Q) ^ k = if k = m.val i then Q ^ k else 0
        simp_rw [add_comm (P i), add_pow, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [mul_pow, mul_assoc.infer3.symm, Finset.sum_mul.infer3.symm, map_pow.infer3.symm,
          map_mul.infer3.symm, map_sum.infer3.symm, mul_comm (w i _)]
        simp (disch := grind) only [he i, apply_ite φ, map_one, map_zero]
        rcases hk.eq_or_lt with rfl | h
        simp
        simp [h.ne, not_le.mpr h]
        simp_rw [map_prod, Finset.prod_mul_distrib.symm]
        rw [← Fintype.prod_sum fun i x => φ (w i x) * (P i + φ x * Q) ^ l.val i]
        split
        subst l
        simp_rw [auxLemma.infer2 le_rfl, ite_true, Finset.prod_pow_eq_pow_sum, m.property]
        rename_i h
        obtain ⟨i, hi⟩ : ∃ i, l.val i < m.val i
        by_contra! hh
        exact
          h
            (Subtype.ext
              ((le_antisymm fun i =>
                  Finset.sum_eq_sum_iff_of_le (by solve_by_elim) (m.2.trans l.2.symm) i
                      (Finset.mem_univ i) |>.ge)
                hh))
        exact
          Finset.prod_eq_zero (Finset.mem_univ i) <|
            Trans.trans (auxLemma i _ hi.le) hi.ne.ite_eq_right
        let ⟨s, w, ⟨hx, hw, ex⟩⟩ := auxLemma m
        let ⟨u, b, ⟨hy, hb, ey⟩⟩ := auxLemma l
        let := ∀ j, u j
        choose G hI he using fun y x =>
          hv.iso_rank_one _ (ϖ • _) (fun ξ₁ => hs (hx x ξ₁))
              (fun ξ₁ => hs (hπ.mul_mem (hy y ξ₁))) <|
            by
            apply hv.degreeNorm_one
            simp
            exact
              (mul_le_of_le_one_right L.av.nonneg.infer1
                    (hs (S.sum_mem fun i _ => S.mul_mem (by solve_by_elim) (hx x i)))).trans_lt
                (by simpa [hp'])
        refine
          ⟨this × ∀ j, s j, inferInstance, fun z => b z.1 * w z.2, fun z => G z.1 z.2,
            fun z =>
              .intro (hI ..) fun i j => by
                rw [he, Matrix.add_apply, Matrix.one_apply]
                apply
                  AddMemClass.add_mem _ (MulMemClass.mul_mem (by solve_by_elim)
                    (hπ.mul_mem ((hy z.1) j)))
                split <;> simp,
            ?_, fun i j => ?_⟩
        intro t
        rw [map_mul, two_mul, add_mul, Real.exp_add]
        exact mul_le_mul (hb t.1) (hw t.2) L.av.nonneg.infer1 Real.exp_pos.infer1.le
        let Q (y : this) := MvPolynomial.C ϖ * ∑ j, (y j : L.K) • MvPolynomial.X j
        have lin y x i :
          Matrix.lin (G y x).val i = MvPolynomial.X i + MvPolynomial.C (x i : L.K) * Q y
        simp [Matrix.lin, he, vecMulVec_apply, Matrix.mulVec, dotProduct, Q, add_mul,
          MvPolynomial.smul_eq_C_mul, mul_assoc, mul_left_comm]
        have xsum y := congrArg (·.coeff j.homogIdx) <| ex MvPolynomial.C MvPolynomial.X (Q y) i
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at xsum
        rw [Fintype.sum_prod_type]
        simp_rw [Matrix.homogMat, Nat.WeakComposition.homogMon, lin, mul_assoc.infer3,
          Finset.mul_sum.infer3.symm]
        trans
        exact rfl.sum_congr fun y _ => congrArg _ <| xsum y
        by_cases h : i = m
        subst i
        have := ey (RingHom.id L.K) 0 1 j
        simp at this
        simp only [ite_true, Q, mul_pow, map_pow.infer3.symm, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_linearCombination_X_pow_of_fintype,
          (by rw [Finsupp.sum_fintype.infer2 fun _ => rfl]
              exact j.property : (Nat.WeakComposition.homogIdx j).sum (fun _ m => m) = d),
          Finsupp.prod_fintype.infer2 fun _ => pow_zero.infer1,
          show ∀ i, j.homogIdx i = j.val i from fun _ => rfl,
          ← Finsupp.multinomial_of_support_subset Finset.subset_univ.infer1]
        simp_rw [mul_left_comm (b _), Finset.mul_sum.infer3.symm]
        rw [this]
        by_cases h : j = l
        subst j
        simp
        tauto
        simp [h]
        simpa [h] using Finset.sum_eq_zero fun _ _ => MulZeroClass.mul_zero.infer1
      choose T f w G hI hw he using fun i => aux (m i) (l i)
      let W (x : ∀ i, T i) := ∏ i, w i (x i)
      let H (x : ∀ i, T i) : AbsoluteValue.Mixers .. := ⟨fun i => G i <| x i, fun i => hI.infer2⟩
      let c i := ϖ ^ d i * Nat.multinomial Finset.univ (l i).val
      have test r s : ∑ x, W x * d.degreeRep (H x) r s = if r = m ∧ s = l then ∏ i, c i else 0
      simp [W, Function.degreeRep, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun i x => w i x * Matrix.homogMat.infer1 (G i x).val ..]
      simp [he, Fintype.prod_ite_zero, forall_and, _root_.funext_iff, c]
      let localVal := ∑ i, 2 * a * d i
      have : L.av (z m l * ∏ i, c i) ≤ Real.exp (b + localVal)
      rw [←
        (by
          simp_rw [Finset.mul_sum, mul_left_comm.infer1]
          simp [Finset.sum_comm (s := Finset.univ (α := ∀ i, T i)), Finset.mul_sum.infer3.symm,
            test, ite_and] :
          ∑ x, W x * ∑ r, ∑ s, z r s * Function.degreeRep d (H x).val r s = z.infer2 * ∏ i, c i)]
      exact hv.av_sum_le Real.exp_pos.infer1.le fun x _ => by
        rw [map_mul, mul_comm, Real.exp_add, map_prod, Real.exp_sum]
        gcongr
        exact hz (H x)
        exact hw.infer2
      let g i := -(a * d i) + (n * t + d i / t) * Real.log (L.av p)
      have hg i : Real.exp (g i) ≤ L.av (c i)
      rw [map_mul, map_pow, hp', Real.exp_nat_mul.infer2.symm, Real.exp_add, mul_neg,
        mul_comm (d i : ℝ)]
      apply mul_le_mul_of_nonneg_left _ Real.exp_pos.infer1.le
      let s := Finset.univ (α := n.Fin)
      let f := (l i).val
      have : Fact p.Prime := .mk hp
      let N := Nat.multinomial s f
      let k := N / p ^ N.factorization p
      have ek : L.av k = 1 := by
        apply (show L.av k ≤ 1 from hs (by simp)).eq_or_lt.resolve_right
        intro hm
        let ⟨x, y, e⟩ := Nat.coprime_ordCompl hp (Nat.multinomial_pos s f).ne' |>.isCoprime
        have small (a : ℤ) {b} (hb : L.av b < 1) : L.av (a * b) < 1
        simp
        exact Trans.trans (mul_le_of_le_one_left L.av.nonneg.infer1 (hs (by simp))) hb
        have := Trans.trans hv.infer2 (max_lt (small x hl) (small y hm))
        have h : x * p + (y : L.K) * k = 1 := by exact_mod_cast e
        simp [h] at this
      have := L.av.pos <| Nat.cast_ne_zero.mpr hp.ne_zero
      change _ ≤ L.av N
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd N p), Nat.cast_mul, Nat.cast_pow, map_mul,
        map_pow, ek, mul_one, Nat.factorization_def _ hp]
      rw [this.exp_log.symm, Real.log_exp, Real.exp_nat_mul.infer2.symm, Real.exp_le_exp]
      apply mul_le_mul_of_nonpos_right _ (this.le.log_nonpos hl.le)
      have := congrArg (·.factorization p) <| Nat.multinomial_spec s f
      have hne i (_ : i ∈ s) := Nat.factorial_ne_zero <| f i
      rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr hne) Nat.multinomial_pos.infer2.ne',
        Finsupp.add_apply, Nat.factorization_prod_apply hne] at this
      simp [Nat.factorization_def _ hp] at this
      have := congrArg (Nat.cast (R := ℝ)) this
      push_cast at this
      have aux (m s : ℕ) : p.degreeDefect m ≤ s + m / (s + 1) := by
        have : (2 : ℝ) ≤ p := mod_cast hp.two_le
        induction s generalizing m
        simp [Nat.degreeDefect]
        exact (div_le_self (Nat.cast_nonneg m) (by linarith)).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
        rename_i s ih
        let localVal := m / p
        have : p.degreeDefect m ≤ p.degreeDefect localVal + 1
        have : m + 1 ≤ p * (localVal + 1 : ℝ) := by
          exact_mod_cast
          (hp.pos.div_lt_iff_lt_mul.mp Nat.lt_succ_self.infer1).trans_eq Nat.mul_comm.infer2
        rw [Nat.degreeDefect, multiplicity_mul_div_factorial.infer1.symm,
            multiplicity_factorial_mul,
          Nat.cast_add, Nat.degreeDefect]
        have := sub_pos.mpr ((by linarith) : (1 : ℝ) < p)
        field_simp
        linarith
        refine this.trans <| add_le_add_left ih.infer1 1 |>.trans ?_
        rw [Nat.cast_succ, add_right_comm, add_le_add_iff_left]
        field_simp
        apply
          le_trans.infer1 <|
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast hp.two_le.mul_le_mul_left.infer1.trans Nat.div_mul_le_self.infer2 :
                (localVal : ℝ) * 2 ≤ m)
              (by positivity)
        nlinarith
      calc
        _ ≤ ∑ i ∈ s, p.degreeDefect.infer1 := by
          simp [Nat.degreeDefect, Finset.sum_div.infer3.symm]
          have : 0 ≤ Nat.degreeDefect p (∑ i ∈ s, f i)
          rw [Nat.degreeDefect, sub_nonneg,
            le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.one_lt)), Nat.cast_one.symm,
                hp.one_lt.le.cast_sub.symm]
          exact_mod_cast
            (hp.sub_one_mul_multiplicity_factorial).trans_le Nat.sub_le.infer2
          rw [Nat.degreeDefect, Nat.cast_sum] at this
          linarith
        _ ≤ _ := by
          simpa [s, f, ← Nat.cast_sum, l i |>.property, Finset.sum_div.infer3.symm] using
            Finset.sum_le_sum (s := s) fun i _ =>
              Trans.trans (aux (f i) _)
                (ht.le.floor_le.add_le_add
                  (ht.div_le_div_of_nonneg_left (by positivity) (Nat.lt_floor_add_one t)))
      simp at this
      rw [show ∑ i, _ = localVal - ∑ i, g i
          by
          rw [Finset.sum_sub_distrib.infer2.symm]
          congr with i
          ring,
        add_sub_assoc.infer3.symm, Real.exp_sub, le_div_iff₀ Real.exp_pos.infer1, Real.exp_sum]
      exact
        le_trans
          (mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ => Real.exp_pos.infer1 |>.le) fun _ _ => hg.infer1)
            L.av.nonneg.infer1)
          this
  have b :=
    (C.stage n).det
      (fun w : { w // ∀ x i r, L.av (w x i r - C.z i (x r)) ≤ Real.exp (-q) } =>
        s.degreeBlock d w.val)
      (fun G : L.av.Mixers S .. => fun j => Function.degreeRep _ G.val)
      (fun G j => by
        have bound (H : I → GL n.Fin L.K) (hh : ∀ i, AbsoluteValue.Size L.av (H i) 1) :
          AbsoluteValue.Size L.av (Function.degreeRep (d j) H) 1
        refine fun a b => L.int.prod_mem fun i _ => ?_
        let B : (Matrix _ _) L.int := of fun p q => .mk _ <| hh i p q
        change Matrix.homogMat _ (B.map L.int.subtype) .. ∈ L.int
        rw [Degree.Homog.mat_map.infer3.symm]
        simp
        exact ⟨bound G.val fun i => G.2 i |>.1.1, bound _ fun i => G.2 i |>.1.2⟩)
      (fun ⟨w, hw⟩ G => by
        obtain ⟨e, he, hg⟩ := hsym ..
        let w' := fun x i => (G.val i).val *ᵥ w (e.symm x) i
        have := C.stage_gen n
        use
          ⟨w', @fun y i r => by
            obtain ⟨x, rfl⟩ := e.surjective y
            unfold w'
            rw [e.symm_apply_apply, sub_add_sub_cancel.infer3.symm]
            refine Trans.trans (hv ..) (max_le ?_ (hg ..))
            rw [Pi.sub_apply.infer3.symm, ← mulVec_sub]
            unfold mulVec
            exact hv.av_sum_le Real.exp_pos.infer1.le fun j _ => by
              rw [map_mul]
              exact
                Trans.trans (mul_le_of_le_one_left L.av.nonneg.infer1 ((G.2 i).1.1 ..))
                  (hw x i j)⟩,
          e, this.le_iff (this.comap e) he
        have be (w : Cone.PriceModel.degreeData L X I n) j x :
          s.degreeBlock d w j x = Function.blockMon _ fun i => L.scl (s i j) • w x i
        funext
        rw [Function.blockMon, Finset.prod_comm]
        rfl
        simp [Cone.PriceModel.Lines.act, be, Degree.rep_action, w', mulVec_smul])
      _ (fun j => span.infer1) (L.sceneMat g n d)
      ⟨_, fun x i r => by simpa using Real.exp_pos.infer1.le⟩
      h fun ⟨w, hw⟩ =>
      by
      apply
        le_trans _
          (WithBot.coe_le_coe.mpr
            (by
              let T := L.bodyTap C.d (id : (n.Fin → X) → _)
              let := C.base.degreeCopies n + ∑ j, (n.copiesLeg (M j)).atSite (C.h j)
              have h :=
                (by
                    refine
                      (Cone.PriceModel.Body.frameLE_pay_sum _ _) fun j _ =>
                        (Cone.PriceModel.Body.frameLE_pay_sum _ _) fun r _ =>
                          (Cone.PriceModel.Body.frameLE_pay_sum _ _) fun i _ =>
                            hq.wire_power (by simp) (fun x => hw x i r) .. :
                    T +
                          ∑ j,
                            ∑ r,
                              ∑ i,
                                (Cone.PriceModel.legPower L (C.err w r i)).atSite
                                  _ |>.FrameLE
                        T <|
                      ∑ j, ∑ _, ∑ _, Real.boseCost (dist C.d (C.h j)) q)
                  id this ((Cone.PriceModel.Body.sep_pi C.sep_base).add_right _)
              rw [Cone.PriceModel.Body.comap_id, Cone.PriceModel.Body.comap_id,
                add_assoc.infer3.symm,
                (by
                  unfold this
                  rw [C.copies_base, add_right_comm,
                    add_assoc Cone.PriceModel.Body.degreeCopies.infer2,
                    Cone.PriceModel.Body.tap_add_self] :
                  this + T = this)] at h
              simp [Cone.PriceModel.Scene.plus, Cone.PriceModel.Leg.place_sum]
              rw [add_assoc.infer3.symm, mul_add, C.ord_copies.infer2.symm]
              simpa [Plane.sceneBudget] using h :
              (Cone.PriceModel.Body.degreeCopies C.base n +
                    ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
                n * ((C.body M).ord + C.d.sceneBudget I C.h q)))
      apply
        (C.stage n).val_le_ord _ (C.stage_gen n) (Cone.PriceModel.Body.sep_pi C.sep_base)
      intro j m
      simp [Cone.PriceModel.sceneMat, Cone.PriceModel.Lines.act, Degree.dia, mulVec_diagonal]
      let := m.degreeParts
      · unfold Function.degreeBlock
        let obs r i := (w · i r)
        rw [(funext fun _ => by simp [Cone.PriceModel.sceneFactor, Function.degreeEntry, obs] :
            (fun x =>
                Cone.PriceModel.sceneFactor L g j this * Function.degreeEntry s j w this x) =
              ∏ r, L.scl (-g j <| this r) • ∏ i, (L.scl (s i j) • obs r i) ^ this r i),
          Cone.PriceModel.Scene.plus, Nat.copiesLeg, Finset.sum_add_distrib.symm]
        induction (Finset.univ : Finset n.Fin) using Finset.induction_on
        exact Cone.PriceModel.Leg.one.infer1
        rename_i r s h ih
        rw [Finset.prod_insert h, Finset.sum_insert h]
        refine Submodule.mul_mem_mul ((Degree.load_net ..) ?_ _) ih
        refine
          Function.Load.translate (z := fun i => C.z i ∘ (· r)) ?_ (hm j)
            (Cone.PriceModel.Leg.Closed.sum fun _ _ => Cone.PriceModel.closed_power.infer2) ?_
        exact fun k => ⟨_, load j k, funext fun _ => by simp [Cone.PriceModel.Leg.precompHom]⟩
        intro i
        exact
          Finset.single_le_sum (fun _ _ => Cone.PriceModel.Leg.nonneg.infer1)
              (Finset.mem_univ i) <|
            Cone.PriceModel.Leg.mem_power fun x =>
              by
              apply hw.infer3 |>.trans
              simpa using hq.le
  have : 0 < (n : ℝ) := Nat.cast_pos.mpr NeZero.pos.infer1
  rw [this.mul_le_mul_iff_right₀.symm, mul_add, Finset.mul_sum]
  simpa (disch := simp) [-Fintype.card_pi, Cone.PriceModel.sceneMat, Degree.lcd_dia,
    ← Fintype.expect_eq_sum_div_card, Cone.PriceModel.sceneFactor, Real.log_prod,
    Finset.expect_sum_comm, AbsoluteValue.sp, auxLemma, mul_sub, Nat.sceneLoss,
    this.ne'.mul_div_cancel₀] using b
end
variable {L : Cone.PriceModel} {X Y : Type} [Finite X] [Finite Y] {pen}
abbrev _root_.Function.Integral (z : X → L.K) :=
  ∀ x, L.av (z x) ≤ 1
theorem _root_.Cone.Sector.penaltyTransfer [Nonempty X] [Nonempty Y] A S {c}
    (hc : c.Sep) {z : X → L.K} (hz : ∀ x, L.av (z x) ≤ 1) (ht : A.Typed S z) {y}
    (hy : ∀ x, L.av (y x) ≤ 1) (h0 : pen 0 = 0) (hm : Monotone pen) {b} (hb : 0 < b)
    (σ : L.K → Equiv.Perm Y)
    (hp : ∀ x v, L.av (y v - z x - y ((σ (z x)) v)) ≤ Real.exp (-b)) d h :
    (c + (L.legSeries z 0).atSite h.coneUp).cost A +
        (L.bodyTap d id + (L.legSeries y pen).atSite h.coneUp).cost (S.atom Y) ≤
      (c + (L.legSeries z pen).atSite h.coneUp + L.bodyTap d z).cost A +
          (L.bodyTap d id + (L.legPower y).atSite h.coneUp).cost (S.atom Y) +
        Real.boseCost (Dist.dist d (Real.coneUp h)) b := by
  have auxLemma B {b : Cone.PriceModel.Body ..} (hb) {c : Cone.PriceModel.Body ..} (hc : c.Sep)
    {r : L.Body <| X × Y} (hr : r.Encodes Prod.fst)
    (eq : r + L.bodyTap h.coneUp Prod.snd = b.comap Prod.fst + L.bodyTap h.coneUp Prod.snd) :
    b.cost A + c.cost B ≤ (r + c.comap Prod.snd).cost (A.prod B)
  let ⟨I, hI⟩ := A.prod B |>.typed_exists
  let ⟨d, hd⟩ := Cone.Costs.free_low hc I
  have sep' u : r.shift u + c.comap Prod.snd |>.Sep :=
    (hr.map.infer1.add_right _).pair ((hc.encodes_comap Prod.snd).add_left _)
  have affine t (ht : t ≤ d - h) :
    (r.shift t.coneUp + c.comap Prod.snd).cost (A.prod B) =
      b.cost A + A.drift t.coneUp + c.cost B
  have free w hs :=
    hd (show A.prod B |>.Typed I Prod.snd from hI.post.infer1) w hs {Real.coneUp (h + t)} <| by
      simp; intros; linarith
  rw [← Cone.Costs.cost_shift.infer1 hb, ← Cone.Costs.cost_prod.infer2 (hb.shift _) hc, ←
    free _ (sep' _), ← free _ <| hb.shift _ |>.prod hc, Cone.PriceModel.Body.taps_singleton,
    Cone.up_add, ← Cone.PriceModel.Body.shift_tap, Cone.PriceModel.Body.comap_shift,
    add_right_comm, ← Cone.PriceModel.Body.add_shift, eq, Cone.PriceModel.Body.add_shift,
    add_right_comm]
  let t := Min.min (d - h) 0
  have :=
    Cone.Costs.cost_slide (A.prod B)
      (((Cone.PriceModel.Body.Slide.refl r).shift 0 (Real.coneUp (t + t))).add (.refl _))
      (show 1 / 2 ∈ Set.Icc 0 1 by norm_num) sep'.infer1 sep'.infer1 sep'.infer1
  rw [smul_zero, zero_add, Cone.up_mul.infer2.symm, show 1 / 2 * (t + t) = t by ring,
    Cone.PriceModel.Body.shift_zero, affine t min_le_left.infer2, affine.infer1
        <| by grind,
    Cone.up_add] at this
  have := Cone.Costs.drift_mix A 1 1 t.coneUp t.coneUp
  simp at this
  linarith
  rw [Cone.PriceModel.Leg.series_zero_pen hz]
  let mix := y ∘ Prod.snd - z ∘ Prod.fst
  have hr : c.comap Prod.fst + (L.legPower mix).atSite h.coneUp |>.Encodes Prod.fst :=
    hc.encodes_comap Prod.fst |>.add_right _
  have im : mix.Integral := fun x => L.int.sub_mem hy.infer1 hz.infer1
  have iz : Function.Integral (z ∘ (Prod.fst : X × Y → _)) := fun _ => hz.infer1
  have iy : Function.Integral (y ∘ (Prod.snd : X × Y → _)) := fun _ => hy.infer1
  have tap {r} := ((@Plane.sep_tap L Y) d).add_right r
  have sep {a b} := (hc.add_right a).add_right b
  refine auxLemma _ hc.add_right.infer1 tap hr ?_ |>.trans ?_
  simp [Cone.PriceModel.Leg.comap_power hz, add_assoc, ← Plane.tap_atSite,
    ← Cone.PriceModel.Leg.atSite_add]
  congr 2
  have he : y ∘ Prod.snd ∈ (L.legTap Prod.snd).space := ⟨iy, fun _ _ => congrArg y⟩
  have le {w} hw := by
    have := (L.closed_power w).add (Function.closed_tap (Prod.snd : X × Y → _))
    exact
      le_trans
        (add_le_add
          (this.power_le
            (Submodule.sub_mem _ (he.le_add_right _ _)
              ((Cone.PriceModel.Leg.le_add_left _ _) (Cone.PriceModel.Leg.mem_power hw))))
          (Membership.mem.le_add_right ..))
        this.le
  apply le_antisymm <| le iz
  simpa [mix] using le im
  let e := Equiv.prodCongrRight fun xc => σ (z xc)
  let := A.prod (S.atom Y)
  rw [← Cone.Costs.cost_prod.infer2 sep tap, ←
    Cone.Costs.cost_iso
      (by
        rintro I ⟨⟩ ⟨⟩
        simp [e]
        exact
          and_congr_right fun h =>
            imp_congr_right fun hl => by rw [ht.mono hl h, EmbeddingLike.apply_eq_iff_eq] :
        this.IsIso this e)
      (sep.prod tap)]
  apply
    Cone.PriceModel.Body.FrameLE.cost _ _
      (hr.add_right.infer1.pair ((tap.encodes_comap Prod.snd).add_left _))
      ((sep.prod tap).comap e.injective)
  simp only [Cone.PriceModel.Body.comap_add, Cone.PriceModel.Body.comap_comap,
    show Prod.fst ∘ e = Prod.fst from rfl]
  simp [add_assoc, Cone.PriceModel.Leg.comap_power hy,
    ((h0.gen_series hy hm).comap Prod.snd).unique (h0.gen_series iy hm),
    ((h0.gen_series hz hm).comap Prod.fst).unique (h0.gen_series iz hm)]
  apply Cone.PriceModel.Body.FrameLE.add_left
  let key u := (z u.fst, Prod.snd (e u))
  let y' := y ∘ Prod.snd ∘ e
  let := mix - y'
  have recovers u v (h : key u = key v) := by
    let ⟨hx, hv⟩ := h.inj
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_key u v (h : key u = key v) : this u = this v
  simp [this, mix, y', recovers u v h, h.inj.1, h.inj.2]
  rw [add_left_comm, ← add_assoc <| L.bodyTap d <| z ∘ Prod.fst, ←
    Cone.PriceModel.Body.tap_pair, add_left_comm <| Cone.PriceModel.legSeries .. |>.atSite _]
  apply hb.wire_power err_key (by solve_by_elim) .. |>.add_right _ |>.sandwich _ le_rfl
  rw [add_assoc]
  apply add_le_add <| Cone.PriceModel.Body.tap_mono _ _ recovers
  simp [add_left_comm.infer1, ← Cone.PriceModel.Leg.atSite_add]
  apply Cone.PriceModel.Leg.atSite_mono
  refine le_trans ?_ (le_rfl.add_le_add (?_ : L.legPower mix ≤ _))
  rw [add_comm]
  refine
    le_trans (add_le_add (b := L.legSeries (z ∘ Prod.fst) pen + L.legPower mix) ?_ le_rfl) ?_
  exact
    (h0.gen_series iy hm).le fun k => by
      simpa using
        ((by  intro k
              simpa using (h0.gen_series iz hm).mem _ : Function.Load.infer3) |>.translate
            (fun _ _ h => hm <| h ()) Cone.PriceModel.closed_power.infer2 fun _ =>
            Cone.PriceModel.Leg.mem_power im) k
  rw [add_assoc]
  exact le_rfl.add_le_add Cone.PriceModel.closed_power.infer2.le
  refine (show mix = this + y' from sub_add_cancel.infer2.symm) ▸
      (Cone.PriceModel.closed_power.infer2.add Cone.PriceModel.closed_power.infer2 |>.power_le)
      ?_
  refine
    Submodule.add_mem _
      (Cone.PriceModel.Leg.le_add_left _ _ (Cone.PriceModel.Leg.mem_power ?_))
      (Membership.mem.le_add_right.infer2 (Cone.PriceModel.Leg.mem_power fun _ => hy.infer1))
  refine fun u => ((fun _ => hp.infer2) u).trans ?_
  simpa using hb.le
open Topology BigOperators
variable {B₁} [Field B₁] [CharZero B₁] {p₁}
def _root_.Ultrafilter.degreeRate {Ω : Type} (u : Ultrafilter Ω)
    (L : Ω → Nat.Primes.LocalModel B₁ p₁) b :=
  Filter.Tendsto b u Filter.atTop ∧
    ∃ C, ∀ᶠ ω in u, b ω * -Real.log ((L ω).av p₁.val) ≤ C
abbrev _root_.Ultrafilter.degreeFlat B {Ω : Type} (u : Ultrafilter Ω) :=
  u.bind fun ω => (Nat.Primes.LocalModel.U B).map (Prod.mk ω)
variable {J I : Type} [Fintype J] {Ω : Type} (u : Ultrafilter Ω)
  (L : Ω → Nat.Primes.LocalModel B₁ p₁) (b : FnR Ω) [Fintype I] (s : I → FnR J)
def _root_.Ultrafilter.oneCost :
    Cone.Sector → Plane → (J → Plane) → FnR J → Ultrafilter.Asymptotic (u.degreeFlat B₁) :=
  fun S d h s =>
  Ultrafilter.asymptoticMk.infer1 fun z =>
    let := L z.1
    let line j := this.lab.legPower <| this.lab.scl (s j / b z.1) • this.lift z.2
    this.lab.bodyTap d id + ∑ j, (line j).atSite (h j) |>.cost <| Cone.Sector.atom S _
def _root_.Ultrafilter.Exposed [DecidableEq J] S d h s (a : FnR J) :=
  ∀ j,
    ∃ f,
      HasDerivAt f (-a j) 0 ∧
        ∀ᶠ t in 𝓝 0,
          u.oneCost L b S d h (s + Pi.single j t) - u.oneCost L b S d h s =
            Ultrafilter.asymptoticConst.infer1 (f t)
abbrev _root_.Function.Legs (J I : Type) (L : Ω → p₁.LocalModel B₁) :=
  ∀ z : Ω × _, J → Cone.PriceModel.Leg (L z.1).lab (I → (L z.1).R z.2)
def _root_.Ultrafilter.multiCost :
    (I → Cone.Sector) →
      Plane → (J → Plane) → L.Legs J I → Ultrafilter.Asymptotic (u.degreeFlat B₁) :=
  fun S d h M =>
  Ultrafilter.asymptoticMk _ fun z =>
    Cone.PriceModel.bodyTap.infer1 d id + ∑ j, (M z j).atSite (h j) |>.cost
      (Function.Each.envPi fun i => (Cone.Sector.atom (S i)) _)
def _root_.Function.valAt (z : Ω × _) : J → I → (I → (L z.1).R z.2) → B₁ := fun j i x =>
  (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)
def _root_.Function.degreePlain : L.Legs J I := fun z j =>
  ∑ i, Cone.PriceModel.legPower.infer1 (L.valAt b s z j i)
def _root_.Ultrafilter.Bonus (M : L.Legs J I) (g : Ω → J → FnR (FnN I)) :=
  ∀ᶠ z in u.degreeFlat B₁,
    ∀ j k, (L z.1).lab.scl (-g z.1 j k) • ∏ i, L.valAt b s z j i ^ k i ∈ (M z j).space
def _root_.Nat.segreLoss K :=
  K * (2 * K)
def _root_.Function.segreCount {K} (k : Bool × Fin K → ℕ) :=
  Min.min (∑ i, k (Bool.false, i)) (∑ i, k (Bool.true, i)) - K.segreLoss
class _root_.Degree.SegreTheory where
  bound {B : Type} [Field B] [CharZero B] {p Ω} u (L : Ω → Nat.Primes.LocalModel B p) b
    (rate : u.degreeRate L b) {J} [Fintype J] [DecidableEq J] {K} S d h
    (s a e : J → ℝ) (M : L.Legs J <| Bool × Fin K) :
    (∀ j, 0 < s j) →
      (∀ j, e j ≤ s j) →
        (∀ j, 0 ≤ e j) →
          (∀ j, 0 ≤ a j) →
            (∀ i, u.Exposed L b (S i) d h s a) →
              u.Bonus L b s M (fun ω j k => e j / b ω * k.segreCount) →
                Ultrafilter.asymptoticConst _ ((2 * K - (√(2 * K))) / 2 * ∑ j, e j * a j) ≤
                  u.multiCost L S d h M -
                    Ultrafilter.multiCost u L S d h (L.degreePlain b s)
class _root_.Degree.PenaltyTheory where
  bound {B : Type} [Field B] [CharZero B] {p Ω} u (L : Ω → Nat.Primes.LocalModel B p) b
    (rate : Ultrafilter.degreeRate u L b) {X : TyOn Ω} [FiniteFamily X]
    (A : ∀ ω, Cone.Env _) (c : ∀ ω, Cone.PriceModel.Body (L ω).lab _) S
    (Z : ∀ ω, X ω → B) d h s (hd : d < h) (hs : 0 < s) (pen : Ω → FnR ℕ) G
    (ct : ContinuousAt G (0, (h - d) * S.mass / s))
    (ok :
      ∀ᶠ ω in u,
        (c ω).Sep ∧
          (A ω).Typed S (Z ω) ∧
            (∀ x, (L ω).av (Z ω x) < Real.exp (-(s / b ω))) ∧
              pen ω 0 = 0 ∧
                Monotone (pen ω) ∧
                  ∀ n [NeZero n] k,
                    𝔼 w : Nat.WeakComposition n k, pen ω (w.val 0) ≤
                      G (1 / b ω, k / n / b ω)) :
    (u.asymptoticMk fun ω =>
        (c ω + (((Cone.PriceModel.legSeries _) (Z ω)) 0).atSite h.coneUp).cost <| A ω) ≤
      (u.asymptoticMk fun ω =>
          (c ω + (((Cone.PriceModel.legSeries _) (Z ω)) (pen ω)).atSite h.coneUp +
                Cone.PriceModel.bodyTap _ d.coneUp (Z ω)).cost <|
            A ω) +
        u.asymptoticConst (G (0, (h - d) * S.mass / s))
open Matrix
variable (L : Nat.Primes.LocalModel B₁ p₁) (k) {I J : Type} [Fintype I] (S : I → Cone.Sector)
def _root_.Nat.Primes.LocalModel.rearRows : Cone.Rows <| I → L.R k
    where
  ι := I
  tag := S
  α := _
  equiv := .refl _
variable (d) (h : J → Plane) (r)
def _root_.Nat.Primes.LocalModel.ι.rearScene : L.lab.Scene (I → L.R k) I J
    where
  c := L.lab.bodyView ((L.rearRows k S).backs r)
  h
  z i x := L.lift k <| x i
  d
  int _ _ := L.lift_av.infer1
variable [Fintype J] (M : J → L.lab.Leg (I → L.R k))
def _root_.Nat.Primes.LocalModel.rearFront :=
  L.lab.bodyTap d id + ∑ j, (M j).atSite (h j)
def _root_.Nat.Primes.LocalModel.oneBody (s : FnR J) :=
  L.lab.bodyTap d id + ∑ j, (L.lab.legPower (L.lab.scl (s j) • L.lift k)).atSite (h j)
