import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
import OAI.NumberTheory.Beal.Segre.Thermal
import OAI.M264
import OAI.M274
import OAI.M278
import OAI.M149
import OAI.M205
import OAI.M208
import OAI.M246
import OAI.M248
import OAI.NumberTheory.Beal.WindowPrice.Existence
noncomputable section
section
open BigOperators
-- Revised for ShortFLT9, adapted from OpenAI.
variable {I : Type} [Fintype I] [DecidableEq I] {«X» : TyOn I} [Fintype.Each «X»] [Nonempty.Each
    «X»] (i) (f : «X» i → ℝ)
def _root_.Degree.Segre.split (g : FnR <| ∀ j : {j // j ≠ i}, _) : 𝔼 x : Q j _, f F x i * g
    (x ·) = (𝔼 y, f y) * 𝔼 z, g z := by
  apply (Fintype.expect_equiv Equiv.piSplitAt.infer2 _ (ν «p» f «p».1 * g «p».2) k rfl).trans
  rw [Finset.univ_product_univ.symm, Finset.expect_product]
  simp [Finset.mul_expect.infer3.symm, Finset.expect_mul]
theorem _root_.Degree.Segre.marginal : 𝔼 x : Q j _, f F x i = 𝔼 y, f y := by
  simpa using Degree.Segre.split i f 1
abbrev _root_.Nat.segreInputs «K» := Bool × Fin «K»
variable {«K»}
def _root_.Nat.segreInputs.segreSign : Nat.segreInputs «K» → ℝ := ν i if i.1 then ν else 1
def _root_.Real.segreBound e (x : ℝ × R F Nat.segreInputs «K» ℝ) := names e * (S i x.2 i - √B (μ S i
    i.segreSign * x.2 i) S i x.2 i * B F x.2 i x.1 - ν K.segreLoss * x.1)
theorem _root_.Degree.segreTheory [Cone.Costs] : Degree.SegreTheory where
  bound «B» _ {«p» Ω} «u» «L» b rate rfl _ _ «K» «S» d h s a e «M» hs hes he ha ex bonus :=
      by
    let «T» : Nat.Primes.Trial.infer1.infer3.infer1 := .«mk» «u» «L» b rate «S» d h _ hs _ ex
    rw [Finset.mul_sum]
    apply le_trans.infer1 <| T.gain «M» _ J W Real.segreBound e
      (k (by
        unfold Real.segreBound
        fun_prop : Continuous <| Real.segreBound.infer1).continuousAt) bonus J
    apply Ultrafilter.Asymptotic.const_le.mpr
    apply Finset.sum_le_sum
    intro j _
    simp [«T»,Real.segreBound,Fintype.sum_prod_type,Nat.segreInputs.segreSign, Real.sqrt_mul_self F
        ha j]
    linarith
    filter_upwards [rate.1.eventually mk Filter.eventually_gt_atTop] with ω hb j
    have := he j
    constructor
    intro «k» l hkl
    simp [Function.degreeNet, Function.at_i, Function.at_j, Nat.Primes.Trial.scores, «T»,
        Finset.sum_mul.infer3.symm]
    have : l.segreCount - «k».segreCount ≤ S i T F l i ℝ - S i T F «k» i ℝ := by
      rw [sub_le_sub_iff]
      suffices l.segreCount + S i «k» i ≤ S i l i + «k».segreCount by exact_mod_cast this
      have b x : S i «k» _ ≤ S i l fee x i := Finset.sum_le_sum cap hkl.infer1
      simp [Function.segreCount, Fintype.sum_prod_type]
      have := b Bool.true
      have := b Bool.false
      omega
    linear_combination e j / b ω * this +
      mul_le_mul_of_nonneg_left G div_le_div_of_nonneg_right F hes j hb.le p sub_nonneg.mpr
        Finset.sum_le_sum cap Nat.cast_le.mpr hkl.infer1
    intro d n _
    let b := b ω
    have : OVal b := hb
    · let «μ» i := d i/n/b
      let y i («w» : n.WeakComposition F d i) := w.val 0/b
      have hy i : 𝔼 «w», y i «w» = «μ» i
      simp [y, «μ», ← Finset.expect_div, Nat.WeakComposition.expect_val]
      calc
        _ ≤ 𝔼 m : Nat.degreeKeys.infer2,
            e j / 2 * (S i y i F m i - |S i Nat.segreInputs.segreSign i * y
            i F m i| - ν K.segreLoss * Local b) := by
          rw [Finset.mul_expect.infer3.symm, Finset.expect_sub_distrib, Fintype.expect_const,
              Finset.expect_sub_distrib,
            Finset.expect_sum_comm]
          apply mul_le_mul_of_nonneg_left.infer1 By.positivity
          gcongr
          rename_i i _
          exact (Degree.Segre.marginal («X» := ν i Nat.WeakComposition ..) .. R hy i).ge
          let f i «w» := Nat.segreInputs.segreSign i * y i «w»
          have h i : 𝔼 «w», f i «w» = i.segreSign * «μ» i
          simp [f, Finset.mul_expect.infer3.symm, hy]
          apply Real.le_sqrt_of_sq_le
          have := Finset.univ.expect_mul_sq_le_sq_mul_sq (fun x : n.degreeKeys d => |S i f i F x
              i|) 1
          simp at this
          apply this.trans
          simp [← sub_le_iff_le_add', sq, Finset.sum_mul_sum, Finset.expect_sum_comm,
              ← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum
          intro i _
          rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i,
              Degree.Segre.marginal («X» := names i n.WeakComposition d) i ν x f i x * f i x]
          simp [← sq, Nat.segreInputs.segreSign, f, y, div_pow, «T», b,
            ← Finset.expect_div]
          have := NeZero.pos n
          have auxLemma (d : ℕ) (i : n.Fin) :
            (𝔼 «k» : n.WeakComposition d, μ T F k.val i ℝ = d / n + ν d * fee d / M n u n)
          induction d
          simp [i.expect_zero (μ ·)]
          rename_i d ih
          rw [i.expect_step d (μ ·) ν x ν μ x + 3 * x + 1, Finset.expect_add_distrib,
            Finset.expect_add_distrib, Finset.mul_expect.infer3.symm, Finset.mul_expect.infer3.symm,
            Nat.WeakComposition.expect_val, Fintype.expect_const, ih]
          push_cast
          field_simp
          ring
          intro
          push_cast
          ring
          rw [auxLemma]
          field_simp
          nlinarith
          intro j _ hj
          rw [sub_eq_zero]
          simpa only [Degree.Segre.marginal, h] using
            Degree.Segre.split («X» := names i n.WeakComposition d) i F f i (f j p · mk j hj)
        _ ≤ _ := by
          apply Finset.expect_le_expect
          intro m _
          simp only [y, mul_div_assoc.infer3.symm, Finset.sum_div.infer3.symm, abs_div,
              this.abs_of_pos, mul_one,
              sub_div.infer3.symm]
          rw [mul_div_assoc]
          let «k» := m.degreeParts 0
          apply le_trans (b := e j / 2 * X M 2 «k».segreCount b)
          gcongr
          have := Nat.cast_le (α := ℝ).mpr (le_tsub_add : _ ≤ «k».segreCount + K.segreLoss)
          simp [Function.segreCount, «k», Nat.degreeKeys.degreeParts, Fintype.sum_prod_type,
              Nat.segreInputs.segreSign] at this ⊢
          grind
          unfold «k»
          apply le_of_eq
          ring
end
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.FieldTheory.Finite.Trace.
The Fact instance.

Copyright (c) 2022 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
variable {«K» ι}
    [NFld «K»] {s : Spectral.Input «K»}

section
open Matrix NumberField
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«u» : Ultrafilter ι} {«L» : «u».Series} {«X»} {A :
    Cone.Env «X»}
structure _root_.Spectral.Input.Row (s : Spectral.Input «K») (A : Cone.Env «X») where
  c : Beal.Cut
  sig : «X» → s.m.calibrationLetter → 𝓞 «K»
  typed : A.Typed c.I sig
  (d U t H : ℝ)
  «T» : s.Trans
  m : ℕ
  «M» : ℕ
  ht : Z t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : «M» ≠ 0
  hm : m * T.N ∣ «M»
variable (r : s.Row A)
def _root_.Spectral.Input.Row.ans (a : s.m.Act «K») x := a.mat *ᵥ r.sig x
def _root_.Spectral.Input.Row.fwd := s.actPure r.U r.t
def _root_.Spectral.Input.Row.bwd := s.actNeg r.U r.t r.T
local notation "μ" => Module.finrank ℚ «K»
local notation "k" => «L».Read k A
section
variable [FiniteNE «X»] (a) (h : FnR s.m.calibrationLetter) (m : ℕ)
def _root_.Spectral.Input.Row.taps : k := Finset.univ.sup ν i r.c.tapMod F h i m (r.ans a · i)
def _root_.Spectral.Input.Row.path : k := r.taps a (r.d + a.h ·) 0
def _root_.Spectral.Input.Row.endpt : k := r.path a ⊔ r.taps a r.H m
def _root_.Spectral.Input.Row.price (a : s.m.Act «K») (m : ℕ) :=
  S i r.c.J.mass * M C r.H B r.d F a.h i (μ * Real.log m)
def _root_.Spectral.Input.Row.hybrid x (i : s.m.calibrationLetter) :=
  match i with
  | .inl eK .inr => r.ans r.bwd x i
  | _ => r.ans r.fwd x i
end
variable (a i)
lemma _root_.Spectral.Input.Row.typed_ans : A.Typed r.c.I (r.ans a · i) :=
  r.typed.post ν v a.mat *ᵥ v <| i
lemma _root_.Spectral.Input.Row.typed_hybrid : A.Typed r.c.I J F r.hybrid i := by
  rcases i with (i | i) | i <;> exact r.typed_ans ..
def _root_.Spectral.Input.Row.mult : FnN s.m.calibrationLetter
  | .inl eK .inr => r.T.N
  | _ => 1
lemma _root_.Spectral.Input.Row.fwd_h : r.fwd.h i ∈ Set.Icc 0 r.U := r.ht.pure_h_mem.infer1 r.hU _
variable [FiniteNE «X»]
def _root_.Spectral.Input.Row.bundle (i : s.m.calibrationLetter) (d y z : ℝ) : k := r.c.tapMod d
  0 J F r.hybrid i ⊔ r.c.tapMod y r.m (r.ans r.bwd · i) ⊔ r.c.tapMod z M r.m F r.mult i (r.ans
  r.bwd · i)
def _root_.Spectral.Input.Row.hi := r.d + names C r.H B r.d F r.fwd.h i
def _root_.Spectral.Input.Row.lo := r.d + names C r.U F r.fwd.h i
def _root_.Spectral.Input.Row.mid : k := Finset.univ.sup names i W r.bundle i r.d F r.hi i r.lo
def _root_.Spectral.Input.Row.testPrice := r.c.J.mass * M C r.H r.d (μ * Real.log r.M) - names B M
    r.c.J.mass M C r.H B r.d F r.fwd.h i (μ * Real.log r.m) M r.c.J.mass M C r.U F r.fwd.h i M (μ) w
        Real.log r.mult i
theorem _root_.Spectral.Input.Row.polar [Fact ¬CountableInterFilter u.toFilter] : ∃ «S» : «L».Read
    _, Ultrafilter.Series.Read.Interp J C 1 2 G r.endpt r.fwd r.m F r.path r.bwd «S» ∧ X r.endpt
        .idle r.M UB «S» p «u».asymptoticConst r.price .idle r.M - names B G r.price r.fwd r.m M
            r.c.J.mass (C r.U r.t * 2 * μ * Real.log r.T.N) := by
  have hf := s.pure_unit r.U r.t
  have hb := s.neg_unit r.U r.t r.T
  have htr x i : r.ans r.bwd x w .inl .inr i = r.T.N * r.ans r.fwd x w .inl .inr i + S j r.T.A i j
      * r.ans r.fwd x w .inl .inl j
  simp [Spectral.Input.Row.ans, Spectral.Input.Row.bwd, Spectral.Input.Row.fwd,
      Spectral.Input.actPure, Spectral.Input.actNeg, Matrix.xOnly, fromBlocks_mulVec,
      -Fintype.sum_sum_type]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  refine receipt r.mid J J
  · refine Ultrafilter.Series.Read.interp_finset_sup
      (R₀ := ν i r.bundle i B r.d F r.fwd.h i r.H B r.d r.U)
      (R₁ := ν i let b := r.d + r.bwd.h i; r.bundle i b b b) J |>.mono J J le_rfl
    intro i _
    refine V X Cone.Env.Typed.interp_tapMod r.typed_hybrid.infer1 J sup G
        Cone.Env.Typed.interp_tapMod
        Res r.typed_ans J sup G Cone.Env.Typed.interp_tapMod Res r.typed_ans J
      <;> simp only [Spectral.Input.Row.bwd, Spectral.Input.Row.fwd, Nat.Act.neg_h,
          Spectral.Input.Row.hi, Spectral.Input.Row.lo] <;> ring
    all_goals
      refine Finset.sup_le Local i J
      intro «W» x hx
      simp [Spectral.Input.Row.endpt, Spectral.Input.Row.path, Spectral.Input.Row.taps,
          Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Typed.sees_tapMod Res r.typed_ans,
          hx.assigns, Spectral.Input.Row.bundle, Cone.Env.Typed.sees_tapMod r.typed_hybrid.infer1,
          and_assoc, -Sum.forall] at hx ⊢
    let mk hp hm := hx
    have hc := (hp w .inl .inl ·)
    have := r.bwd.mat.hasTapMod_mulVec F hf.hasTapMod_of_mulVec hm i
    rcases i with (i | i) | i <;> refine receipt J this J <;> try exact hp.infer1
    all_goals try simpa [Spectral.Input.Row.mult, Spectral.Input.Row.ans] using this.mono r.hH
    simp only [Spectral.Input.Row.hybrid, htr]
    refine Ultrafilter.Series.World.HasTapMod.dvd F V hp.infer1.natCast_mul r.T.N add
        (Ultrafilter.Series.World.hasTapMod_pointwise_sum ν j receipt V V V hc j mono F
            le_rfl.add_le_add r.hU dvd dvd_zero.infer1 mul_left) By.simp
    simp_rw [htr]
    exact V V hm.infer1.mono r.hH natCast_mul _ add F
        Ultrafilter.Series.World.hasTapMod_pointwise_sum
        Local j V V hc j dvd dvd_zero.infer1 mul_left _
    refine receipt (J) w hx.infer1.dvd dvd_zero _ hx _ K dvd dvd_zero _
    rcases i with (i | i) | i
    refine r.fwd.mat.hasTapMod_mulVec (hb.hasTapMod_of_mulVec ν j hx j |>.mono J) _
    rw [Spectral.Input.Row.bwd, Nat.Act.neg_h, Nat.Act.neg_h]
    gcongr
    exact r.fwd_h j |>.2
    tauto
    tauto
  have hle i := Finset.le_sup (f := ν i r.bundle («L» := «L») i r.d F r.hi i F r.lo
      i) F Finset.mem_univ i
  have he a m i : r.c.tapMod r.d m (r.ans a · i) ≤ r.mid («L» := «L»)
  intro «W» x hx
  refine hx.assigns.sees_tapMod_of Res r.typed_ans J
  have h j :=
      (Cone.Env.Typed.sees_tapMod F r.typed_hybrid j w Ultrafilter.Series.World.sees_sup.mp w
          Ultrafilter.Series.World.sees_sup.mp w hx.mono hle j).2
  refine Ultrafilter.Series.World.HasTapMod.dvd ?_ dvd_zero.infer1
  refine a.mat.hasTapMod_mulVec F hf.hasTapMod_of_mulVec J i
  rintro ((j | j) | j)
  exact h w .inl .inl j
  have := h w .inl .inr j
  simp only [Spectral.Input.Row.hybrid, htr] at this
  apply Ultrafilter.Series.World.HasTapMod.of_mul.infer1 <| Nat.cast_ne_zero.mpr r.T.pos.ne'
  exact (this.sub F Ultrafilter.Series.World.hasTapMod_pointwise_sum Local «k» V h w .inl .inl «k»
      mul_left Res r.T.A).congr F .of_forall k funext k add_sub_cancel_right.infer2
  exact h <| .inr j
  refine Ultrafilter.Series.Read.UB.weaken (d := «u».asymptoticConst S i r.testPrice i) J J
  refine (by
    rw [map_sum]
    exact (Ultrafilter.Series.Read.ub_finset_sup Local i by
      let receipt hlo hmid hhi : r.d ≤ r.lo i ∧ r.lo i ≤ r.hi i ∧ r.hi i ≤ r.H := by
        have := r.fwd_h i
        have := r.hH
        grind [Spectral.Input.Row.hi, Spectral.Input.Row.lo]
      have hd : r.m * r.mult i ∣ r.M := mul_dvd_mul_left.infer1 (by
        rcases i with (i | i) | i <;> simp [Spectral.Input.Row.mult]) R r.hm
      have t := r.typed_ans r.bwd i
      let g x := r.ans r.bwd x i
      have hu {a b m} : a ≤ b → m ∣ r.M → (Beal.Cut.tapMod r.c b r.M g ).UB (Beal.Cut.tapMod r.c a
          r.M g ⊔ Beal.Cut.tapMod r.c b m g) G
          Ultrafilter.asymptoticConst «u» M M r.c.J.mass C b a M (μ) _
      intro hab hm
      let : NeZero m := ⟨r.hM.ne_zero_of_dvd_ne_zero hm⟩
      rw [mul_sub.infer1 <| Real.log r.M, mul_sub, map_sub, r.c.tapMod_ne_zero b m, ←
          r.c.J.cap_modO m]
      exact hm.tapMod_upgrade_probe t hab r.hM F Cone.Sector.Probe.tap_mono (by simp [hab]) le_rfl
      have := r.hM.tapMod_grow («L» := «L») t hhi |>.trans w X hu hmid (dvd_mul_right.infer2 R hd)
          trans X hu hlo hd sup_right _
      refine this.mono le_rfl J |>.weaken J
      · have := hle i
        simp [Spectral.Input.Row.bundle] at this
        exact sup_le G sup_le he.infer2.infer1 this.2 this.1.2
      have : T r.m ℝ * r.mult i ≠ 0
      exact_mod_cast r.hM.ne_zero_of_dvd_ne_zero hd
      rw [map_add.infer3.symm, map_add.infer3.symm,
        Nat.cast_mul, this.left_ne_zero_of_mul.log_mul this.right_ne_zero_of_mul]
      apply le_of_eq
      unfold Spectral.Input.Row.lo Spectral.Input.Row.hi Spectral.Input.Row.testPrice
      ring).mono le_rfl F Finset.sup_le cap le_rfl : r.taps .. |>.UB
      ..) |>.sup_left _ |>.mono F le_rfl.sup_le_sup (J) G sup_le J le_rfl
  intro «W» x hx
  have := hx.assigns
  simp [Spectral.Input.Row.taps, Ultrafilter.Series.World.sees_finset_sup,
      Cone.Env.Typed.sees_tapMod Res r.typed_ans, this, -Sum.forall] at hx ⊢
  exact Nat.Act.idle.mat.hasTapMod_mulVec F hb.hasTapMod_of_mulVec hx
  simpa [Spectral.Input.Row.path, Spectral.Input.Row.taps, Nat.Act.idle] using he.infer2
  apply le_of_eq
  simp only [Spectral.Input.Row.testPrice, Finset.sum_sub_distrib, Finset.sum_div.infer3.symm,
      Finset.sum_add_distrib, Spectral.Input.Row.price, Nat.Act.idle, add_zero]
  congr
  simp [Spectral.Input.Row.mult, Spectral.Input.Row.fwd, Spectral.Input.actPure, Matrix.xOnly,
      Spectral.Input.pureH]
  ring
end
-- Revised for ShortFLT9, adapted from OpenAI.
section
variable {q} [Fintype ι] {«S» : s.State q ι} {z m H} [IsGalois
    ℚ «K»] [JetAPI «K»] [Profiles]
set_option maxHeartbeats 500000 in
theorem _root_.WindowPrice.System.spectralBoundRecord [Nonempty ι] «P» (hz :
    Spectral.Input.Scene.Prepared z) (hr : Spectral.Input.Scene.Ready z «S» m H) (rule :
        WindowPrice.System.neutralSubstitutionRule «P» s) :
    Spectral.Input.Scene.Record z «S» m H P.C J F P.W S.κ := by
  have hpos := S.denom_pos hr.q_pos
  have hk := S.κ_pos
  exact ⟨by
    intro «F» hd
    simp only [Spectral.Input.State.cost, sub_div.infer3.symm, mul_div_assoc.infer3.symm,
        Finset.sum_div.infer3.symm, add_div.infer3.symm]
    gcongr 1
    have hn c : S.neutralTest z.U + S.signals.infer1.taps c = S.pureTest z.U C z.t c
    rw [Spectral.Input.State.neutralTest, add_assoc]
    congr
    rw [Spectral.Input.State.lockTest, add_right_comm, Spectral.Input.State.taps,
        Spectral.Input.State.packet_taps_eq,
        Cone.Env.Signals.taps, ←
        Finset.sum_add_distrib,
      Finset.sum_add_distrib.symm]
    congr with j
    conv_rhs =>
      rw [Fintype.sum_sum_type]
      lhs; rw [Fintype.sum_sum_type]
    simp only [Spectral.Input.State.resp_pure]
    simp only [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH, Sum.elim_inl,
        Sum.elim_inr, add_zero, ←
        add_sub_assoc]
    rfl
    simpa only [hn, sub_zero, Spectral.Input.State.fee_neutralTest, Spectral.Input.State.flagTest]
      using rule F S.signals z.t _ ⟨ν j z.width_lt.le.trans w le_add_of_nonneg_left hr.basal j.1,
       μ j v z.flag_lt v |>.le.trans w le_add_of_nonneg_left hr.basal j.1⟩ F S.neutralTest_pure z.U
           S.κ_pos F sub_pos.mpr z.t_lt (.of_forall ν v by
              intro a ha _ «L» «W» x hx j τ
              simp [Spectral.Input.State.signals]
              simp at hx
              simp only [Spectral.Input.State.neutralTest, Spectral.Input.State.marks,
                  Spectral.Input.State.lockTest, map_add, Cone.Env.Test.read_add,
                Ultrafilter.Series.World.sees_sup] at hx
              have hs := Prod.feeds_scaled hx.1.1.2 j (mul_left_comm a 4 _ ▸
                  mul_le_mul_of_nonneg_left F hr.top j.1 ha.le) τ
              simp only [map_sum, Spectral.Input.State.scale_ask, Cone.Env.Test.read_sum,
                  Ultrafilter.Series.World.sees_finset_sup,
                Spectral.Input.State.sees_ask, Finset.mem_univ, forall_true_left] at hx
              simpa [Spectral.Input.cipherVal, Pi.add_def, Pi.neg_def] using! hs.add F V
                  FinPlace.ScaledModel.Feeds.exact J receipt J receipt hx.1.2.1.2 j F s.slot τ smul
                      L 1) z.small «F» (μ v hv by_contra ν h hv
           (z.covers.flag v h).1) hd, ν v div_le_div_of_nonneg_right W P.dom v S.κ_pos
               S.archive_pure hpos.le, by
    intro v
    simp [Spectral.Input.State.cost, sub_div.infer3.symm, mul_div_assoc.infer3.symm]
    gcongr 1
    simpa  [Spectral.Input.State.archivePlus, Spectral.Input.State.archive, S.taps_taps _ |>.«fee»,
        S.reserve_taps.infer2 _ |>.«fee»]
        using
      P.pf_pure S.κ_pos {v} <| Cone.Env.Test.all_add.infer3 |>.mpr mk «S».archive_pure V P
          «S».reserve_taps _ pure, by
    intro v «T» ht l h0 hl
    simp  [Spectral.Input.State.cost, mul_div_assoc.infer3.symm, add_div.infer3.symm,
        add_comm S.marks]
    gcongr 1
    let a := l / S.top
    have hp := z.low_pos.trans_le hr.low_le
    let m := S.marks
    apply P.recession v S.κ_pos F «T».pad_left.add (by
      simpa using m.mixScale (s := 1-a) (t := 1) <| by ring) |>.trans
    rw [(P.W_transfer v hk).cost_congr (t' := m.scale a) J,add_assoc]
    apply add_le_add_right
    rw [← P.C_transfer.cost_congr (t := «T» + m.scale 0) (t' := «T») J]
    apply P.C_transfer.mix ⟨h0.div_nonneg hp.le, hp.div_le_one.mpr hl⟩
    apply Cone.Env.Test.Mix.refl .. |>.add
    simpa using m.mixScale (r := 1) <| by ring
    intro «L»
    simp [«L».read_scale_zero_of (x := m) k By.simp]
    simp [ht.pure.read_scale_zero], by
    intro v hv
    apply P.W_transfer v S.κ_pos |>.le G .div_const eK .cost _ eK .const
    intro «L»
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc]
    simpa using! ((by
      use μ j b by
        obtain ⟨«p»⟩ := hz.leaf.infer1 hv «L» hk <| S.P.angle.side b
        let f i := S.P.sig fee j.1 w .inl .inl i b j.2
        let y (_ : «L».ι) x i := p.N.modO G f i x
        have ty : tail n «L».U S.P.env.Typed _ <| y n :=
          .of_forall k cap ν h funext k congrArg.infer1 V S.P.typed_sig h
        let := Real.cyclicFreq.scale names S.κ <| By.positivity
        have hle r (hr : OVal r) : this.up 0 z.low r ≤ V S.P.angle.leaf S.band up 0 ..
        by_cases hd : r ∈ this
        rw [this.up_of_mem.infer2 hd, Band.up_of_mem]
        apply S.P.angle.mem_leaf_of_double
        rw [Spectral.Input.State.band, Band.mem_scale, show 2*r/S.κ = r/J C S.κ 2 by field_simp]
        exact Res Band.mem_scale hd
        exact this.up_of_notMem.infer2 hd ▸ Band.window_up.infer3.le hr
        have ht := ty.probeRead_ub_bot p.probe
        rw [LE.le.defect_tap_right p.floor, p.cap, Angle.mass_side] at ht
        apply (by
          rw [← (by
          simpa  [z.low_pos.le.max_eq_right, this] using this.integral_up 0 z.low : ), ←
            IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, nsmul_eq_mul.infer2.symm, ←
                Finset.card_univ, Finset.sum_const.infer1.symm]
          refine Ultrafilter.Series.Read.Afford.sum ν τ «L».win_save.infer2 _ z.low_pos.le _ _ G
              Real.cyclicFreq.len_scale _ hk Res
              this.window_up hle J
          intro «W» x hx
          let mk ha hp := ty.worldSees_read.mp hx
          exact (L eK p.supply w ha.typed .of_forall T S.P.typed_sig <| receipt i ha.zero.map) hp τ
              : P Ultrafilter.Series.Read.Afford
            <| Module.finrank ℚ «K» * M S.P.angle.ω C Res Spectral.Input.State.cellLimit M
                Real.cyclicFreq.len
                z.low) |>.trans ht |>.weaken
        grind
      intro j b o hlen
      simp only [sub_zero]
      use .inl <| .inr 0, Ultrafilter.Series.Read.UB.mono (P «L».win_full _ z.low_pos.le _ _ hlen)
          le_rfl bot_le :
          FinPlace.ScaledModel.Plan «L» z.low _
        k 0)).bound z.low_pos.le hr, by
    intro v hv
    apply P.W_transfer v S.κ_pos |>.le G .div_const eK .cost _ eK .const
    intro «L»
    have hl := Real.cyclicFreq.echoDepth_pos v.resPrime
    have hLocal : FinPlace.ScaledModel.Plan «L» F
        Real.cyclicFreq.echoDepth v.resPrime 0 ν o Real.cyclicFreq.echoAmount
        ..
    constructor
    intro j b
    rw [sub_zero, mul_left_comm, IsGalois.card_aut_eq_finrank.infer1.infer1.symm,
        Nat.card_eq_fintype_card, ←
        nsmul_eq_mul, Finset.card_univ.symm, Finset.sum_const.infer1.symm]
    exact Ultrafilter.Series.Read.Afford.sum k «L».win_full _ j b hl _ _ G
        Real.cyclicFreq.len_scale _
        S.κ_pos
    intro j b o hlen
    let τ := o.σ * v.bealFrob
    have hw := S.κ_pos.echoWindow o.band v.resPrime
    use .inl w .inl s.slot τ, «L».win_save.infer1 j b hl _ o hlen hw J J
    intro r _
    by_cases h : r ∈ S.P.angle.leaf o.band
    simpa [P Band.up_of_mem _ h] using le_max_of_le_right <| Real.cyclicFreq.le_depth S.κ_pos ..
    rw [Band.up_of_notMem.infer2 _ h, Real.cyclicFreq.echoProfile, ite_eq_right ν he h <|
        S.P.angle.mem_leaf_of_double he.1]
    intro «W» x hx
    have h := Ultrafilter.Series.World.sees_finset_sup.mp hx |>.2 τ <| Finset.mem_univ.infer1
    rw [FinPlace.ScaledModel.cellWin, Cone.Env.Win.sees_read, Band.lid_zero] at h
    rw [show o.σ⁻¹ = v.bealFrob * τ⁻¹ by simp [τ], SemigroupAction.mul_smul]
    apply JetAPI.realizesProfile_frob S.κ_pos G z.covers.disc v hv hw
    intro r hr
    rw [Real.cyclicFreq.echoProfile, mul_ite, hr.ne'.mul_div_cancel₀.infer1, MulZeroClass.mul_zero]
    split
    rfl
    positivity
    refine h.2.mono Band.window_up.infer3.toRadial V hw.dilate NumberTheory.prime_pos.infer1
        toRadial
        Local r
        J
    by_cases h : r ∈ S.P.angle.leaf S.band
    simpa [P Band.up_of_mem _ h] using le_max_of_le_right <| Real.cyclicFreq.le_depth S.κ_pos ..
    rw [Band.up_of_notMem.infer2 _ h, Real.cyclicFreq.echoProfile, ite_eq_right]
    intro
    have := NumberTheory.prime_pos v.resPrime
    apply h ∘ S.P.angle.mem_leaf_of_double
    rw [Spectral.Input.State.band, Band.mem_scale]
    grind
    simpa [Spectral.Input.State.rebate] using!
      hLocal.bound hl.le hr, by
    intro v hv
    apply P.W_transfer v S.κ_pos |>.le G .add G .sub G .add G .div_const eK .cost _ G .div_const
        eK .cost _ eK .const eK .const <| .add G .div_const eK .cost _ <| .div_const eK .cost _
    intro «L»
    have : NeZero m := .«mk» hr.m_pos.ne'
    let «P» : z.Doors «L» m:= ν j hz.flagOverlap v hv «L» S.κ_pos m hr.dvd S.P.angle.cut _ F
        hr.basal
        j.1 |>.some
    have h :
      (S.flagTest z.U z.t v |>.read «L»).cost + «P».reserveReading.cost ≤
        (S.mixTest z.U .. |>.read «L»).cost + V S.archive.read «L» cost
    conv_rhs => rw [Ultrafilter.Series.Read.prod_cost.infer2.symm, ← Filter.Eventually.cost_comap <|
        .of_forall k S.swapZ_isIso]
    · refine LE.le.cost_decouple J (H.coneUp.readTap k id) J
      all_goals
        intro «W» x
        try rw [Ultrafilter.Series.World.sees_sup]
        rw [Filter.Eventually.sees_comap F .of_forall S.swapZ_isIso.local,
            Ultrafilter.Series.World.sees_prod]
        first | rw [Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right,
            Ultrafilter.Series.World.sees_tap] | rw [Ultrafilter.Series.World.sees_right]
        first | rintro ⟨⟨ha,h,«k»⟩,-,-,ht⟩ | rintro ⟨ha,h,«k»⟩
        let mk hx hy := Ultrafilter.Series.World.assigns_prod.mp ha
        refine mk ha J
        simp only [Spectral.Input.State.mixTest, Spectral.Input.State.marks, add_assoc,
            Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
            Spectral.Input.State.sees_taps] at h
        conv at h =>
          rhs
          rhs
          rhs
          enter [j]
          rw [Sum.forall]
        simp only [Spectral.Input.State.resp, Spectral.Input.actMix, Matrix.fromBlocks_mulVec, ←
            Matrix.mulVec_add,
          Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, Sum.elim_inr, add_zero, forall_and] at h
        obtain ⟨ho,hn,-,hf,hz⟩ := h
        rw [SpectralBound.Eval.sees_archive] at «k»
        rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers] at ho «k»
      refine Ultrafilter.Series.World.sees_sup.mpr ⟨SpectralBound.Eval.sees_archive.mpr receipt ?_
          «k».2.1 hz, Ultrafilter.Series.World.sees_finset_sup.mpr mk hy Local j
              Filter.Eventually.worldSees_read F .of_forall receipt S.P.typed |>.mpr M hy⟩
      · rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers]
        use hy
        rintro ⟨a,i|i⟩ <;> tauto
      have h := hf j
      let y := «W».evalZ j (μ n a (x n a).2)
      change «W».Has _ (μ n a m.spectralBoundResidue G y n a)
      rw [← add_sub_cancel_left («W».evalX j μ n a S.swapZ G x n a |>.1) y]
      simp only [Pi.sub_apply, map_sub]
      have hb := IsUnit.hasTapMod_of_mulVec (by
          simp [Matrix.isUnit_iff_isUnit_det, Calibration.cipherFlag_det]) ν i
          Ultrafilter.Series.World.HasTapMod.mono F h i <|
          le_add_of_nonneg_right (s.mix_h_mem v F sub_nonneg.mpr V z.flag_lt v le V z.flag_add_lt v
              le F .inl i).1
      refine Ultrafilter.Series.World.Has.sub J <| V «P» j by_marker _ J J
      · simp only [Sum.elim_inl, Calibration.cipherFlag_mulVec] at h
        let mk hc hf := Sum.forall.mp h
        apply V «P» j by_taps _ hb
        assumption
        all_goals
          first | apply hf 0 |>.congr | apply hf 1 |>.congr
          exact .of_forall By.tauto
      · intro i
        simpa [Pi.sub_def] using! V hb i sub (hz j i)
      exact j.feeds_scaled (r := 1) By.simpa <| by simp; exact hr.top.infer1
      rw [Spectral.Input.State.flagTest, Spectral.Input.State.neutralTest, add_assoc,
          Spectral.Input.State.lockTest, add_right_comm.infer3,
        Cone.Env.Signals.flagTaps, Spectral.Input.State.marks, add_assoc, Cone.Env.Test.read_add,
            Ultrafilter.Series.World.sees_sup]
      refine mk J J
      · rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers]
        use hx
        rintro ⟨a,i|i⟩ <;> tauto
      simp only [Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup, Cone.Env.Test.read_sum,
          Ultrafilter.Series.World.sees_finset_sup,
        Spectral.Input.State.sees_ask, hx, true_and, Finset.mem_univ, forall_true_left]
      have h j := Ultrafilter.Series.World.Flagged.left F hf j W (SpectralBound.flagged_of_at (x :=
          «W».evalZ j μ n a x n a |>.2) w hy.typed .of_forall k S.P.typed
          _) hy.zero.map.infer1 ht.map.infer1 hr.ceil.infer1
      simp only [Ultrafilter.Series.World.Flagged, Calibration.cipherFlag_mulVec] at h
      refine receipt J (forall_and.mp ν j mk J mk Sum.forall.mp F h j J) «k».2.2
      swap
      intro i
      have := J receipt Sum.forall.mp F h j i
      rw [Real.testTap, Cone.Env.Test.read_tap]
      refine V Cone.Env.Typed.sees_tapMod S.P.typed.infer1 mpr mk hx J
      fin_cases i <;> simpa [Spectral.Input.State.signals, Spectral.Input.flagH, add_assoc,
          sub_eq_add_neg] using! this
      simp only [Spectral.Input.State.newMarks_eq_sum, Cone.Env.Test.read_sum,
          Ultrafilter.Series.World.sees_finset_sup,
          Nat.Packet.sees_marker] at hn ⊢
      use hx, μ a ha mk hx μ τ ht mk hx hn.2 a ha |>.2 τ ht |>.2
    rw [sub_add_eq_add_sub, sub_sub_eq_add_sub.infer3.symm, sub_le_iff_le_add,
        add_div.infer3.symm, add_div.infer3.symm, hpos.div_le_iff₀', mul_add,
            hpos.ne'.mul_div_cancel₀
        _,
      ← Ultrafilter.Asymptotic.const_le («u» := «L».U)]
    simp  [ «L».const_testPrice]
    have hu : Ultrafilter.Series.Read.Afford (S.archivePlus m H |>.read «L») «P».reserveReading <|
        S.denom * (S.resCost .idle
        m H - z.gain v)
    · rw [mul_sub, ← S.sum_j_const <| z.gain v, S.denom_mul_resCost,
        Finset.sum_sub_distrib.infer2.symm,
        Spectral.Input.State.archivePlus, add_comm, Cone.Env.Test.read_add]
      refine Ultrafilter.Series.Read.UB.mono V Ultrafilter.Series.Read.Afford.sum J attach G
          sup_le_sup (by
        refine Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
        have h := hx.assigns
        simp only [Spectral.Input.State.reserve, Spectral.Input.State.packet_taps_eq,
            Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup,
            Spectral.Input.State.sees_ask, h, true_and, Finset.mem_univ, forall_true_left]
        intro j
        rw [Sum.forall]
        simp only [Spectral.Input.State.resp, Nat.Act.idle, Matrix.one_mulVec]
        obtain ⟨a, b⟩ := Ultrafilter.Series.World.sees_sup.mp <|
            Ultrafilter.Series.World.sees_finset_sup.mp hx |>.2 j <| Finset.mem_univ j
        exact mk F V h.sees_peek_tap F S.X j mp a V h.sees_peek_tap F S.Z j mp b) F
            Spectral.Input.Scene.Doors.archive_le_reserveReading «P» le_rfl
      intro j
      rw [Fintype.sum_sum_type, add_sub_assoc]
      simp only [Nat.Act.idle, add_zero]
      unfold Ultrafilter.Series.Read.Afford
      rw [← sup_idem «P».reserveReading, map_add]
      apply Ultrafilter.Series.Read.UB.sup
      let d := S.d j.1
      have : d ≤ H := le_add_of_nonneg_right V z.t_pos.trans z.t_lt le |>.trans <| hr.ceil.infer1
      rw [← sub_zero S _ _]
      apply Ultrafilter.Series.Read.UB.mono (SpectralBound.Eval.peek_upgrade w Plane.probeTap
          Real.coneUp d
        (Cone.Sector.Probe.tap_mono <| by simp_all) (by grind [Cone.Sector.Probe.cap]) _) le_rfl
      apply le_trans.infer1 <| Spectral.Input.Scene.Doors.archive_le_reserveReading «P»
      exact Ultrafilter.Series.Read.le_iff.mpr names «W» x hx
          Ultrafilter.Series.World.Assigns.sees_peek_tap hx.assigns _ |>.mpr
        ν i F (SpectralBound.Eval.sees_archive.mp hx).2.1 j i |>.dvd
            <| dvd_zero.infer1
      refine Ultrafilter.Series.Read.UB.mono eK (w p SpectralBound.Eval.peek_upgrade.infer1 «P» j
          |>.ceil.trans F Cone.Sector.Probe.tap_mono cap by simpa using hr.ceil j.1) le_rfl w
              le_sup_of_le_right w Finset.le_sup_of_le Finset.mem_univ j le_rfl
      simpa  using! «P» j |>.le_cap
    have := Ultrafilter.Series.Read.UB.cost hu
    grind⟩
end
set_option maxHeartbeats 500000 in
open Classical in
theorem _root_.Spectral.inequality : NoCrossing → Spectral.SpectralInequality := by
  intro hc «K» _ _ _ s
  have := bose
  have := Nat.Primes.LocalModel.BoseImpl.universality
  have := Beal.profiles
  have := Degree.penaltyTheory
  let ⟨«P»⟩ := WindowPrice.from_inputs hc.existence «K»
  have := Jets.jets «K»
  exact PrimeEstimate.result.spectralBoundBound (by
    obtain ⟨z,hz⟩ : ∃ z : Spectral.Input.Scene s, Spectral.Input.Scene.Prepared z
    obtain ⟨«S», hS⟩ : E small Spectral.Input.Covers s small
    have := Filter.eventually_cofinite.mpr s.finite |>.and
        <| Filter.eventually_cofinite.mpr s.finite_δ |>.and
        <| Place.eventually_iff_fin.mp <| Not.eventually_one <|
            (by exact_mod_cast NumberField.discr_ne_zero «K» : T (NumberField.discr «K») «K» ≠ 0)
    let := Filter.eventually_cofinite.mp this |>.toFinset
    use this
    constructor <;> simp [this] <;> grind
    let mk b h := s.finite.image J V s.flag «w» |>.insert 0 |>.bddAbove
    have hb v : V s.flag v «w» ≤ b
    apply h
    grind [Spectral.Flag.Null]
    let receipt t hwt hbt := V Filter.eventually_gt_atTop Real.cyclicFreq.width and F
        Filter.eventually_gt_atTop names b |>.exists
    have ht v : V s.flag v «w» / 2 < t
    grind
    choose loss _ leaf flagOverlap using ν v JetAPI.flagOverlap s v t V ht v le
    let receipt l hlpos hleaf := (Filter.eventually_gt_atTop 0 |>.and <|
        S.eventually_all.mpr Local v leaf v).exists
    obtain ⟨U,hU',htu,hu⟩ := ((S.eventually_all.mpr Local v flagOverlap v).and w V
        Filter.eventually_gt_atTop t and Filter.eventually_gt_atTop B t names b).exists
    choose! q hq hp using hU'
    use .«mk» «S» hS t U hwt htu ht ν v by linarith [hb v] l hlpos loss _ <| Finset.prod_pos hq,
      hleaf
    exact fun v hv κ «L» hk m _ dvd => hp v hv «L» hk m <| Finset.dvd_prod_of_mem q hv |>.trans dvd
    use z, fun «S» m H hr => mk _ «P».spectralBoundRecord hz hr G
        PrimeEstimate.result.neutralSubstitutionRule «P» s) <| by
        have := Degree.segreTheory
        exact Calibration.Tree.calibration_of_selection G s.treeSelection F «P».of_saturated (by
          intro «Z» h g n «F» _ _ t ht
          have : Fact _ := ⟨CharP.char_is_prime «F» _⟩
          let «p» : Nat.PPlace «K» F ringChar «F» := Classical.ofNonempty
          let «w» := «p».1
          obtain ⟨τ,hτ,hr⟩ : ∃ τ : Cone.Env.Test «K» <| Angle.segreEnv g n «F», τ.Taps ∧
            ∀ {v κ} («Z» : FinPlace.ScaledModel v κ),
            Ultrafilter.asymptoticConst Z.U F Z.testPrice.cost τ =
            (Ultrafilter.Series.segreTaps Z.series g n «F» t).cost
          let «p» := ringChar «F»
          obtain ⟨m,e,he⟩ : ∃ (n : ℕ) (e : «F» →+ Fin n → Nat.ModO «K» «p»), Function.Injective e
          have : Nontrivial <| Nat.ModO «K» «p»
          rw [Finite.one_lt_card_iff_nontrivial.symm, Nat.ModO.card]
          exact one_lt_pow₀ (Fact.out («p» := p.Prime)).one_lt Module.finrank_pos.ne'
          let i : ZMod «p» →+* Nat.ModO «K» «p» :=
              ZMod.castHom w ringChar.dvd Nat.ModO.cast_self _ _
          let := ZMod.castHom F dvd_refl «p» «F» |>.toAlgebra
          let := Module.finBasis F ZMod «p» «F»
          exact receipt _ (AddMonoidHom.pi ν j i.toAddMonoidHom.comp V this.coord j toAddMonoidHom)
              J P h this.equivFun.injective <| funext (i.injective <| congrFun h ·)
          choose ff hl using Nat.ModO.modO_surjective («K» := «K»)
          let f (j : Fin fee ν n) (x : Bool × Fin n → «F») := x.segreCoeff j
          let τ j i : Cone.Env.Tap.infer1.infer1 :=
              L (G _ g.mid_le) J Z x ff G e G f j x i Segre.typed.infer1 «p»
          use S j S i Real.testTap G τ j i t
          constructor
          simp
          intro v κ «Z»
          have hr j : (S i Real.testTap G τ j i t).read «Z» = (Plane.probeMask
              (I := g.all) g.mid t.coneUp).read k f j
          simp only [Cone.Env.Test.read_sum, Cone.Env.Test.read_tap, Cone.Env.Tap.read,
              Beal.Cut.tapMod_ne_zero, τ, hl]
          apply Ultrafilter.Series.Read.ext
          intro «W» x hx
          simp [Ultrafilter.Series.World.sees_finset_sup, Filter.Eventually.worldSees_read F
              .of_forall receipt Segre.typed, hx]
          apply g.mid_le.has_mask_pi.infer1.symm.trans
          use g.mid_le.has_mask_of_injective.infer1 L .of_forall he, ν h h.mask_map g.mid_le _
          simp [FinPlace.ScaledModel.testPrice, hr]
          let «L» := Z.series
          let «P» : Cone.Sector.Probe «L» g.all «F» := Plane.probeMask g.mid t.coneUp
          have := (Ultrafilter.Series.Read.ub_finset_sup Local «k»
              Filter.Eventually.probeRead_ub_bot F Segre.typed_output «k» «P» :
                  Ultrafilter.Series.segreTaps .. |>.UB _ <| ∑ _ : Fin fee ν n, P.defect _).cost
          unfold «P» Plane.probeMask at this
          rw [Finset.sup_bot, Ultrafilter.Series.Read.cost_bot, zero_add, ← g.mid_le.focus_tap 0, V
              Cone.Sector.Probe.defect_focus g.mid_le, Plane.probeTap, Plane.probeTap,
            Cone.Sector.Probe.defect_tapSeq, Ultrafilter.Asymptotic.mk_const,
                map_sum.infer3.symm] at this
          exact LE.le.const_st_of_nonneg Ultrafilter.Series.Read.cost_nonneg.infer1 this
          have : w.resPrime.val.CharP «F» := «p».2 ▸ inferInstanceAs CharP.infer1.infer1
          unfold WindowPrice.TestPrice.SameTaps Function.at_t at h
          rw [← hr «Z», Ultrafilter.Asymptotic.const_le, h hτ, ← show P.W.infer2.cost τ = P.C.cost
              τ by
            apply le_antisymm <| P.dom «w» one_pos hτ.pure
            simpa [hτ.fee] using P.pf_single «w» one_pos hτ.pure]
          apply X P.W_transfer «w» one_pos le eK .const F .cost τ
          intro «L»
          rw [Ultrafilter.Asymptotic.const_le.symm , hr]
          have {«p» «R»} [CommRing «R»] [Finite
              «R»] : Finite <| Nat.Primes.Modp «p» «R» := Finite.of_surjective.infer1
                  Ideal.Quotient.mk_surjective
          let localVal := Nat.card «F»
          have : T 2 ℝ ≤ localVal
          exact_mod_cast Nat.succ_le_of_lt Finite.one_lt_card
          let receipt D «E» receipt hc hlen receipt hD hl he := g.periods this (one_pos.mul_pos <|
              Real.log_pos <| by
           exact_mod_cast w.resPrime.prop.one_lt : OVal 1 * Real.log w.resPrime.val) ht
          have : «L».U.asymptoticConst M n.mainTerm M g.ω M D.len t ≤
            X g.outputs n W «L».segreWindow g D t cost
          apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
          intro ε hε
          let receipt b hb hf := eventually_mem_nhdsWithin.and F (show ContinuousWithinAt (ν b
              n.mainTerm * M g.ω b) F Set.Iio M D.len t M D.len t by fun_prop).eventually w
                  lt_mem_nhds sub_lt_self.infer1 hε |>.exists
          let receipt «M» hfit hg := g.exists_gain_gt D ht hb
          rw [sub_le_iff_le_add.symm]
          exact Ultrafilter.Asymptotic.const_le.mpr w hf.le_of_lt.trans w mul_le_mul_of_nonneg_left
              hg.le.mul_le_mul_of_nonneg_left g.omega_pos.le n.mainTerm_nonneg R «L».meshCompare n
                  hfit
          let wide : g.all.Probe L.series «F» := Plane.probeMask g.wide t.coneUp
          let err := «L».U.asymptoticConst M M 2 n M M M g.η g.ω t F Real.log localVal
          refine le_of_add_le_add_right (a := err) <| le_trans J <| this.trans <| le_trans (b :=
              (Angle.outputs g n wide).cost) J J
          swap
          unfold localVal at hc hlen
          choose l hlb using ν i Segre.labels F «L».lab i «F»
          let label j x := «L».red j <| l j.1 x
          refine Nat.Twin.compare («A» := ν b «L».win F g.side b .id 0 G E.up 0 M 3 t) («B» := k w
            Plane.probeTap Real.coneUp M 3 t) (label := label) ⟨k by
            have ht : Z 3*t := By.positivity
            rw [LE.le.probeDefect_of_ge p FinPlace.ScaledModel.tap_le_win_zero E.window_up ..
                |>.toRadial, LE.le.probeDefect_of_ge <| Cone.Sector.Probe.tap_mono By.simp_all,
              Cone.Sector.Probe.len_tap_zero, Cone.Sector.Probe.len_tap_zero, sub_zero, sub_zero,
                  Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const,
              Cone.Sector.Probe.cap_zero.infer1.symm, Cone.up_zero.symm,
                  FinPlace.ScaledModel.win_cap_up,
                  ht.max_eq_right, sub_zero, hlen, Cone.Sector.dot_up, mul_right_comm],J,J,J⟩
          intro «W» b y hy h
          exact Ultrafilter.Series.World.has_tap.mpr mk hy.typed FinPlace.ScaledModel.at_of_win
              E.isBand (by
          let := Fintype.ofFinite «F»
          obtain ⟨n,-,hn⟩ := FiniteField.card «F» w.resPrime.val
          simp
          use n, n.pos) hc l (.of_forall ν i ⟨ν x by
            let := Fintype.ofFinite «F»
            rw [Nat.card_eq_fintype_card, FiniteField.pow_card], hlb i⟩) h
          intro «W» b x y hx hy
          apply FinPlace.ScaledModel.has_view_bilin_mixed (E.window_up ..).toRadial eK
              Real.radialConst (D.window_up ..).toRadial le_rfl le_rfl F g.side_le b
                  g.side_le.infer1 F
                  he b Profile.Shape.mul hx
          rwa [FinPlace.ScaledModel.win_const, Cone.up_zero]
          intro «W» y «k» hy h
          apply Ultrafilter.Series.World.Has.mono.infer1 <| (by
            rw [FinPlace.ScaledModel.segreWindow, FinPlace.ScaledModel.view, Cone.up_zero,
                Plane.probeMask, P
                Cone.Sector.Probe.pull_focus _ g.wide_le]
            apply LE.le.focus_mono g.wide_le
            rw [← FinPlace.ScaledModel.view_full]
            refine Iff.rfl.mpr names «W» x hx J
            let mk h₀ h₁ := Ultrafilter.Series.World.has_pull.mp hx
            let mk ht₀ ha₀ := Ultrafilter.Series.World.has_tap.mp h₀
            let mk ht₁ ha₁ := Ultrafilter.Series.World.has_tap.mp h₁
            let f (j) := Function.invFun (Nat.Primes.modp («R» := «L».R j) w.resPrime)
            have hy := Ultrafilter.Series.World.has_tap.mpr mk F ht₁.map f ha₁.map f
            have := D.window_up 0 t |>.toRadial
            rw [← sub_add_cancel x _]
            refine Ultrafilter.Series.World.Has.add (this.has_view_of_dvd «L».val_p hl F ht₀.sub F
                ht₁.map f F (Cone.up_zero.symm ▸
                ha₀).sub G Ultrafilter.Series.World.At.cool F ha₁.map f By.simp_all J) <| hy.mono
                    G (μ hf h
                    FinPlace.ScaledModel.view_le_win hf
                K trans
                FinPlace.ScaledModel.win_le_tap hf h) this J
            refine .of_forall μ j ω Ideal.Quotient.eq_zero_iff_dvd.infer2.mp J
            simpa using sub_eq_zero.mpr V Function.invFun_eq Set.mem_range_self.infer1 symm
            intro r _
            by_cases hr : r ∈ D
            rw [D.up_of_mem.infer2 hr, max_eq_right ht]
            rwa [D.up_of_notMem.infer2 hr] : FinPlace.ScaledModel.segreWindow «L» g D t ≤
                (Plane.probeMask
                  g.wide F Real.coneUp t).pull 0 k Nat.Primes.modp w.resPrime |>.toAddMonoidHom)
          refine Ultrafilter.Series.World.has_pull.mpr M w Ultrafilter.Series.World.has_tap.mpr
          let f j (x : Bool × Fin n → «F») := Function.segreCoeff (label j ∘ x) «k»
          use hy.typed (f := f) <| .of_forall k Segre.typed.infer1
          exact hy.zero.map f
          have hlabel : tail j «L».U ∃ φ : «F» →+* Nat.Primes.Modp ..,
              Q x Nat.Primes.modp w.resPrime G label j x = φ x := Beal.eventually_tensor.mpr <|
                  .of_forall hlb
          let receipt «S» hS H := hlabel.exists_mem
          let f j := if hj : j ∈ «S» then H j hj|>.choose.toAddMonoidHom else 0
          apply h.mask_map g.wide_le f |>.congr
          filter_upwards [hS] with j hj
          funext ω
          simp only [f, dite_eq_left hj]
          change X H j hj choose _ = Nat.Primes.modp w.resPrime _
          simp [Function.segreCoeff, apply_ite]
          congr 1
          grind
          swap
          let «P» := wide
          let : Cone.Sector.Probe «L».series g.all «F» := Plane.probeMask g.mid t.coneUp
          have len I hI :
              ((Plane.probeMask I t.coneUp : Cone.Sector.Probe «L».series g.all «F»)).len =
                «L».U.asymptoticConst M M I.mass t F Real.log localVal
          rw [Cone.Sector.Probe.cap_zero.infer1.symm, Plane.probeMask, LE.le.cap_focus.infer2 hI,
              Cone.Sector.Probe.cap_zero,
            Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, Cone.Sector.dot_up]
          have hub : Angle.outputs g n «P» |>.UB W Angle.outputs g n this <| ∑ _ : Fin fee ν n,
              «P».defect this :=
                  Ultrafilter.Series.Read.ub_finset_sup Local «k»
                  Filter.Eventually.probeRead_ub F Segre.typed_output «k» ..
          apply hub.cost.trans
          unfold err
          rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin, ← Nat.cast_ofNat («R» := ℝ) (n
              := 2), Nat.cast_mul.infer2.symm, nsmul_eq_mul.infer2.symm, map_nsmul]
          apply add_le_add le_rfl
          apply X nsmul_le_nsmul_left F P.defect_nonneg this Nat.sub_le.infer2 trans
          apply nsmul_le_nsmul_right
          rw [LE.le.probeDefect_of_ge <| by
          unfold this «P» Plane.probeMask
          rw [← Cone.Sector.Probe.focus_focus.infer2 g.mid_le_wide g.wide_le]
          exact g.wide_le.focus_mono F J Z hab V g.mid_le_wide.focus_le_iff F
              Cone.Sector.Probe.tap_mono hab mpr g.mid_le_wide.res_tap.infer1.ge By.simp_all,
                  len.infer1
                  g.wide_le, len.infer1
              g.mid_le, g.mass_mid, map_sub.infer3.symm, Ultrafilter.Asymptotic.const_le,
              sub_mul.infer3.symm, sub_mul.infer3.symm]
          have : Z Real.log localVal := Real.log_nonneg By.linarith
          gcongr
          linarith [g.mass_wide_le]
          unfold err
          rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
          apply le_trans.infer1 G mul_le_mul_of_nonneg_left G mul_le_mul_of_nonneg_left F
              hD.mul_le_mul_of_nonneg_right ht g.omega_pos.le n.mainTerm_nonneg
          unfold Nat.mainTerm
          linear_combination (by
            have := g.pos
            have := g.omega_pos
            positivity : Z (6 * n + 6*√ M 2 n) * g.η * t * g.ω * Real.log localVal)) Res
                Calibration.sweepUpper (by
            intro q hq A _ _ «S» U t «T» m «M» H ht hU hH hM hm
            apply «P».C_transfer.le G .add G .const_mul 2 G .sub G .div_const eK .cost _ eK .const
                eK .const G .add G .sub G .div_const eK .cost _ eK .const G .div_const eK .cost _
            intro «L»
            let r j : Spectral.Input.Row .. := {
              c := S.P.angle.cut
              sig := S.primed j
              typed := S.P.typed.infer1
              d := S.d j.1
              U, t, «T», m, «M», H, ht, hU, hM, hm
              hH := hH j.1
            }
            have path a : V S.taps a read «L» = Finset.univ.sup ν j r j |>.path a
            simp only [Spectral.Input.State.taps, Spectral.Input.State.packet_taps_eq,
                Cone.Env.Test.read_sum, Spectral.Input.State.ask, Cone.Env.Test.read_tap]
            rfl
            have endpt a n : (S.oldMarks + S.taps a + S.reserve a n H).read «L» =
                S.oldMarks.read «L» ⊔ Finset.univ.sup ν j r j |>.endpt ..
            simp only [Cone.Env.Test.read_add, path, Spectral.Input.State.reserve,
                Spectral.Input.State.packet_taps_eq, Cone.Env.Test.read_sum,
                Spectral.Input.State.ask, Cone.Env.Test.read_tap]
            rw [sup_assoc, Finset.sup_sup.symm]
            rfl
            have price a n : S.denom * S.resCost a n H = S j V r j price a n
            simp only [S.denom_mul_resCost, Spectral.Input.Row.price, r, Angle.cut_J,
                Angle.mass_mid]
            have hn {x y z «p» q b : ℝ} : (x ≤ names 1 * y + names 1 * z + C M S.denom «p» names B M
                S.denom q M S.denom b → ν C J C x S.denom «p» + b ≤ y / S.denom - q + z / S.denom)
            intro h
            have := S.denom_pos <| NeZero.pos.infer1
            field_simp
            linarith
            apply hn
            rw [price, price, ← S.sum_j_const, Finset.sum_add_distrib.symm, Finset.sum_div,
              Finset.sum_sub_distrib.infer2.symm, S.P.angle.mass_mid.symm]
            apply Ultrafilter.Asymptotic.const_le («u» := «L».U).mp
            simp only [map_add, Ultrafilter.Asymptotic.const_mul, «L».const_testPrice, endpt,
                Cone.Env.Test.read_add, path]
            choose «D» hI hu using (ν j (r j).polar («L» := «L».series))
            rw [map_sum]
            apply (Ultrafilter.Series.Read.ub_finset_sup By.tauto).sup_left (S.oldMarks.read «L»)
                |>.cost.trans
            apply add_le_add.infer1 le_rfl
            convert (Real.interp_refl.infer1 (S.oldMarks.read «L») K sup
                Ultrafilter.Series.Read.interp_finset_sup (d := Finset.univ) Local j hI j).cost
                By.norm_num using 3
            all_goals norm_num [r, Spectral.Input.Row.fwd, Spectral.Input.Row.bwd]) Res
                Calibration.taper
