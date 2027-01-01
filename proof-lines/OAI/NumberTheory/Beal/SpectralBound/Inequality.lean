-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
variable {I : Type} [Fintype I] [DecidableEq I] {X : TyOn I} [Fintype.Each X]
  [Nonempty.Each X] (i) (f : X i → ℝ)
def _root_.Degree.Segre.split (g : FnR <| ∀ j : { j // j ≠ i }, _) :
    𝔼 x : ∀ j, _, f (x i) * g (x ·) = (𝔼 y, f y) * 𝔼 z, g z := by
  apply
    (Fintype.expect_equiv Equiv.piSplitAt.infer2 _ (fun p => f p.1 * g p.2) fun _ =>
        rfl).trans
  rw [Finset.univ_product_univ.symm, Finset.expect_product]
  simp [Finset.mul_expect.infer3.symm, Finset.expect_mul]
theorem _root_.Degree.Segre.marginal : 𝔼 x : ∀ j, _, f (x i) = 𝔼 y, f y := by
  simpa using Degree.Segre.split i f 1
abbrev _root_.Nat.segreInputs K :=
  Bool × Fin K
variable {K}
def _root_.Nat.segreInputs.segreSign : Nat.segreInputs K → ℝ := fun i => if i.1 then -1 else 1
def _root_.Real.segreBound e (x : ℝ × (Nat.segreInputs K → ℝ)) :=
  e / 2 *
    (∑ i, x.2 i - √(((∑ i, i.segreSign * x.2 i) ^ 2) + ∑ i, x.2 i * (x.2 i + x.1)) -
      2 * K.segreLoss * x.1)
theorem _root_.Degree.segreTheory [Cone.Costs] : Degree.SegreTheory where
  bound B _ _ {p Ω} u L b rate rfl _ _ K S d h s a e M hs hes he ha ex
    bonus := by
    let T : Nat.Primes.Trial .. := .mk u L b rate S d h _ hs _ ex
    rw [Finset.mul_sum]
    apply
      le_trans.infer1 <|
        T.gain M _ (Real.segreBound ∘ e)
          (fun _ =>
            (by unfold Real.segreBound
                fun_prop : Continuous <| Real.segreBound.infer1).continuousAt)
          bonus ?_
    exact Ultrafilter.Asymptotic.const_le.mpr <| Finset.sum_le_sum fun j _ => by
      simp [T, Real.segreBound, Fintype.sum_prod_type, Nat.segreInputs.segreSign,
        Real.sqrt_mul_self (ha j)]
      linarith
    refine (rate.1.eventually (Filter.eventually_gt_atTop 0)).mono fun ω hb j => ?_
    have := he j
    constructor
    intro k l hkl
    simp [Function.degreeNet, Nat.Primes.Trial.scores, T, Finset.sum_mul.infer3.symm]
    have : l.segreCount - k.segreCount ≤ ∑ i, (l i : ℝ) - ∑ i, (k i : ℝ) := by
      rw [sub_le_sub_iff]
      suffices l.segreCount + ∑ i, k i ≤ ∑ i, l i + k.segreCount by exact_mod_cast this
      have b x : ∑ i, k _ ≤ ∑ i, l (x, i) := Finset.sum_le_sum fun _ _ => hkl.infer1
      simp [Function.segreCount, Fintype.sum_prod_type]
      have := b Bool.true
      have := b Bool.false
      omega
    linear_combination
      e j / b ω * this +
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hes j) hb.le)
          (sub_nonneg.mpr (Finset.sum_le_sum fun _ _ => Nat.cast_le.mpr hkl.infer1))
    intro d n _
    let b := b ω
    have : 0 < b := hb
    · let μ i := d i / n / b
      let y i (w : n.WeakComposition (d i)) := w.val 0 / b
      have hy i : 𝔼 w, y i w = μ i := by simp
          [y, μ, ← Finset.expect_div, Nat.WeakComposition.expect_val]
      calc
        _ ≤
            𝔼 m : Nat.degreeKeys.infer2,
              e j / 2 *
                (∑ i, y i (m i) - |∑ i, Nat.segreInputs.segreSign i * y i (m i)| -
                  2 * K.segreLoss * (1 / b)) := by
          rw [Finset.mul_expect.infer3.symm, Finset.expect_sub_distrib, Fintype.expect_const,
            Finset.expect_sub_distrib, Finset.expect_sum_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
          rename_i i _
          exact
            (Trans.trans (Degree.Segre.marginal (X := fun i => Nat.WeakComposition.infer2) ..)
                (hy i)).ge
          let f i w := Nat.segreInputs.segreSign i * y i w
          have h i : 𝔼 w, f i w = i.segreSign * μ i := by simp
              [f, Finset.mul_expect.infer3.symm, hy]
          apply Real.le_sqrt_of_sq_le
          have :=
            Finset.univ.expect_mul_sq_le_sq_mul_sq (fun x : n.degreeKeys d => |∑ i, f i (x i)|) 1
          simp at this
          apply this.trans
          simp [← sub_le_iff_le_add', sq, Finset.sum_mul_sum, Finset.expect_sum_comm,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun i _ => by
            rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i,
              Degree.Segre.marginal (X := fun i => n.WeakComposition <| d i) i fun x =>
                f i x * f i x]
            simp [← sq, Nat.segreInputs.segreSign, f, y, div_pow, T, b, ← Finset.expect_div]
            have := NeZero.pos n
            have auxLemma (d : ℕ) (i : n.Fin) :
              𝔼 k : n.WeakComposition d, (k.val i : ℝ) ^ 2 =
                d / n + 2 * d * (d - 1) / (n * (n + 1))
            induction d
            simp [i.expect_zero fun ξ₁ => ξ₁ ^ 2]
            rename_i d ih
            rw [i.expect_step d (fun ξ₁ => ξ₁ ^ 2) fun x => 2 * x ^ 2 + 3 * x + 1,
              Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.mul_expect.infer3.symm,
              Finset.mul_expect.infer3.symm, Nat.WeakComposition.expect_val, Fintype.expect_const,
              ih]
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
              Degree.Segre.split (X := fun i => n.WeakComposition <| d i) i (f i)
                fun ξ₁ => f j (ξ₁ <| .mk j hj)
        _ ≤ _ := Finset.expect_le_expect fun m _ => by
          simp only [y, mul_div_assoc.infer3.symm, Finset.sum_div.infer3.symm, abs_div,
            this.abs_of_pos, mul_one, sub_div.infer3.symm]
          rw [mul_div_assoc]
          let k := m.degreeParts 0
          apply le_trans (b := e j / 2 * (2 * k.segreCount / b))
          gcongr
          have := Nat.cast_le (α := ℝ).mpr (le_tsub_add : _ ≤ k.segreCount + K.segreLoss)
          simp [Function.segreCount, k, Nat.degreeKeys.degreeParts, Fintype.sum_prod_type,
            Nat.segreInputs.segreSign] at this ⊢
          grind
          unfold k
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
variable {K ι} [Field K] [NumberField K] {s : Spectral.Input K}
section
open Matrix NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {u : Ultrafilter ι} {L : u.Series} {X} {A : Cone.Env X}
structure _root_.Spectral.Input.Row (s : Spectral.Input K) (A : Cone.Env X) where
  c : Beal.Cut
  sig : X → s.m.calibrationLetter → 𝓞 K
  typed : A.Typed c.I sig
  (d U t H : ℝ)
  T : s.Trans
  m : ℕ
  M : ℕ
  ht : 0 ≤ t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : M ≠ 0
  hm : m * T.N ∣ M
variable (r : s.Row A)
def _root_.Spectral.Input.Row.ans (a : s.m.Act K) x :=
  a.mat *ᵥ r.sig x
def _root_.Spectral.Input.Row.fwd :=
  s.actPure r.U r.t
def _root_.Spectral.Input.Row.bwd :=
  s.actNeg r.U r.t r.T
section
variable [FiniteNE X] (a) (h : FnR s.m.calibrationLetter) (m : ℕ)
def _root_.Spectral.Input.Row.taps : L.Read fun _ => A :=
  Finset.univ.sup fun i => r.c.tapMod (h i) m (r.ans a · i)
def _root_.Spectral.Input.Row.path : L.Read fun _ => A :=
  r.taps a (r.d + a.h ·) 0
def _root_.Spectral.Input.Row.endpt : L.Read fun _ => A :=
  r.path a ⊔ r.taps a r.H m
def _root_.Spectral.Input.Row.price (a : s.m.Act K) (m : ℕ) :=
  ∑ i, r.c.J.mass * ((r.H - (r.d + a.h i)) * (Module.finrank ℚ K * Real.log m))
def _root_.Spectral.Input.Row.hybrid x (i : s.m.calibrationLetter) :=
  match i with
  | .inl (.inr _) => r.ans r.bwd x i
  | _ => r.ans r.fwd x i
end
variable (a i)
lemma _root_.Spectral.Input.Row.typed_ans : A.Typed r.c.I (r.ans a · i) :=
  r.typed.post fun v => a.mat *ᵥ v <| i
lemma _root_.Spectral.Input.Row.typed_hybrid : A.Typed r.c.I fun xc => r.hybrid xc i := by
  rcases i with (i | i) | i <;> exact r.typed_ans.infer2
def _root_.Spectral.Input.Row.mult : FnN s.m.calibrationLetter
  | .inl (.inr _) => r.T.N
  | _ => 1
lemma _root_.Spectral.Input.Row.fwd_h : r.fwd.h i ∈ Set.Icc 0 r.U :=
  r.ht.pure_h_mem.infer1 r.hU _
variable [FiniteNE X]
def _root_.Spectral.Input.Row.bundle (i : s.m.calibrationLetter) (d y z : ℝ) :
    L.Read fun _ => A :=
  (r.c.tapMod d 0 fun xc => r.hybrid xc i) ⊔ r.c.tapMod y r.m (r.ans r.bwd · i) ⊔
    r.c.tapMod z (r.m * r.mult i) (r.ans r.bwd · i)
def _root_.Spectral.Input.Row.hi :=
  r.d + (r.H - (r.d + r.fwd.h i)) / 2
def _root_.Spectral.Input.Row.lo :=
  r.d + (r.U - r.fwd.h i) / 2
def _root_.Spectral.Input.Row.mid : L.Read fun _ => A :=
  Finset.univ.sup fun i => r.bundle i r.d (r.hi i) <| r.lo i
def _root_.Spectral.Input.Row.testPrice :=
  r.c.J.mass * ((r.H - r.d) * (Module.finrank ℚ K * Real.log r.M)) -
    (r.c.J.mass * ((r.H - (r.d + r.fwd.h i)) * (Module.finrank ℚ K * Real.log r.m)) +
        r.c.J.mass * ((r.U - r.fwd.h i) * ((Module.finrank ℚ K) * Real.log (r.mult i)))) /
      2
theorem _root_.Spectral.Input.Row.polar [Fact ¬CountableInterFilter u.toFilter] :
    ∃ S : L.Read _,
      Ultrafilter.Series.Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) S ∧
        (r.endpt .idle r.M).UB S
          (u.asymptoticConst
            (r.price .idle r.M -
              (r.price r.fwd r.m +
                  r.c.J.mass * ((r.U - r.t) * 2 * Module.finrank ℚ K * Real.log r.T.N)) /
                2)) := by
  have hf := s.pure_unit r.U r.t
  have hb := s.neg_unit r.U r.t r.T
  have htr x i :
    r.ans r.bwd x (.inl (.inr i)) =
      r.T.N * r.ans r.fwd x (.inl (.inr i)) + ∑ j, r.T.A i j * r.ans r.fwd x (.inl (.inl j))
  simp [Spectral.Input.Row.ans, Spectral.Input.Row.bwd, Spectral.Input.Row.fwd,
    Spectral.Input.actPure, Spectral.Input.actNeg, Matrix.xOnly, fromBlocks_mulVec,
    -Fintype.sum_sum_type]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  refine ⟨r.mid, ?_, ?_⟩
  · refine
      Ultrafilter.Series.Read.interp_finset_sup (R₀ := fun i =>
          r.bundle i (r.d + r.fwd.h i) r.H (r.d + r.U)) (R₁ := fun i =>
          let b := r.d + r.bwd.h i;
          r.bundle i b b b)
          ?_ |>.mono
        ?_ ?_ le_rfl
    intro i _
    refine
          ((Cone.Env.Typed.interp_tapMod r.typed_hybrid.infer1 ?_).sup
                (Cone.Env.Typed.interp_tapMod r.typed_ans.infer2 ?_)).sup
            (Cone.Env.Typed.interp_tapMod r.typed_ans.infer2 ?_) <;>
        simp only [Spectral.Input.Row.bwd, Spectral.Input.Row.fwd, Nat.Act.neg_h,
          Spectral.Input.Row.hi, Spectral.Input.Row.lo] <;>
      ring
    all_goals
      refine Finset.sup_le fun i _ => ?_
      intro W x hx
      simp [Spectral.Input.Row.endpt, Spectral.Input.Row.path, Spectral.Input.Row.taps,
        Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Typed.sees_tapMod (r.typed_ans ..),
        hx.assigns, Spectral.Input.Row.bundle, Cone.Env.Typed.sees_tapMod (r.typed_hybrid _),
        and_assoc, -Sum.forall] at hx ⊢
    let ⟨hp, hm⟩ := hx
    have hc := fun ξ₁ => hp (.inl (.inl ξ₁))
    have := r.bwd.mat.hasTapMod_mulVec (hf.hasTapMod_of_mulVec hm) i
    rcases i with (i | i) | i <;> refine ⟨?_, this, ?_⟩ <;> try exact hp.infer1
    all_goals try simpa [Spectral.Input.Row.mult, Spectral.Input.Row.ans] using this.mono r.hH
    simp only [Spectral.Input.Row.hybrid, htr]
    refine
      Ultrafilter.Series.World.HasTapMod.dvd
        ((hp.infer1.natCast_mul r.T.N).add
          (Ultrafilter.Series.World.hasTapMod_pointwise_sum fun j _ =>
            (((hc j).mono (le_rfl.add_le_add r.hU)).dvd dvd_zero.infer1).mul_left _))
        (by simp)
    simp_rw [htr]
    exact
      ((hm.infer1.mono r.hH).natCast_mul _).add
        (Ultrafilter.Series.World.hasTapMod_pointwise_sum fun j _ =>
          ((hc j).dvd dvd_zero.infer1).mul_left _)
    refine ⟨?_, hx.infer1.dvd dvd_zero.infer1, hx.infer1.dvd dvd_zero.infer1⟩
    rcases i with (i | i) | i
    refine r.fwd.mat.hasTapMod_mulVec (hb.hasTapMod_of_mulVec fun j => hx j |>.mono ?_) _
    rw [Spectral.Input.Row.bwd, Nat.Act.neg_h, Nat.Act.neg_h]
    gcongr
    exact r.fwd_h j |>.2
    tauto
    tauto
  have hle i :=
    Finset.le_sup (f := fun i => r.bundle (L := L) i r.d (r.hi i) (r.lo i))
      (Finset.mem_univ i)
  have he a m i : r.c.tapMod r.d m (r.ans a · i) ≤ r.mid
  refine fun W x hx => hx.assigns.sees_tapMod_of (r.typed_ans ..) ?_
  have h j :=
    (Cone.Env.Typed.sees_tapMod (r.typed_hybrid j)
        (Ultrafilter.Series.World.sees_sup.mp
            (Ultrafilter.Series.World.sees_sup.mp (hx.mono (hle j)) |>.1) |>.1)).2
  refine Ultrafilter.Series.World.HasTapMod.dvd (a.mat.hasTapMod_mulVec
      (hf.hasTapMod_of_mulVec ?_) i) dvd_zero.infer1
  rintro ((j | j) | j)
  exact h (.inl (.inl j))
  have := h (.inl (.inr j))
  simp only [Spectral.Input.Row.hybrid, htr] at this
  apply Ultrafilter.Series.World.HasTapMod.of_mul.infer1 <| Nat.cast_ne_zero.mpr r.T.pos.ne'
  exact
    (this.sub
          (Ultrafilter.Series.World.hasTapMod_pointwise_sum fun k _ =>
            (h (.inl (.inl k))).mul_left r.T.A.infer2)).congr
      (.of_forall fun _ => funext fun _ => add_sub_cancel_right.infer2)
  exact h <| .inr j
  refine Ultrafilter.Series.Read.UB.weaken (d := u.asymptoticConst (∑ i, r.testPrice i)) ?_ ?_
  refine
    (by   rw [map_sum]
          exact
            (Ultrafilter.Series.Read.ub_finset_sup fun i _ =>
                  by
                  let ⟨hlo, hmid, hhi⟩ : r.d ≤ r.lo i ∧ r.lo i ≤ r.hi i ∧ r.hi i ≤ r.H := by
                    have := r.fwd_h i
                    have := r.hH
                    grind [Spectral.Input.Row.hi, Spectral.Input.Row.lo]
                  have hd : r.m * r.mult i ∣ r.M :=
                    Trans.trans
                      (mul_dvd_mul_left.infer1
                        (by rcases i with (i | i) | i <;> simp [Spectral.Input.Row.mult]))
                      r.hm
                  have t := r.typed_ans r.bwd i
                  let g x := r.ans r.bwd x i
                  have hu {a b m} :
                    a ≤ b →
                      m ∣ r.M →
                        (Beal.Cut.tapMod r.c b r.M g).UB
                          (Beal.Cut.tapMod r.c a r.M g ⊔ Beal.Cut.tapMod r.c b m g)
                          (Ultrafilter.asymptoticConst u
                            (r.c.J.mass * (b - a) * ((Module.finrank ℚ K) * _)))
                  intro hab hm
                  let : NeZero m := ⟨r.hM.ne_zero_of_dvd_ne_zero hm⟩
                  rw [mul_sub.infer1 <| Real.log r.M, mul_sub, map_sub, r.c.tapMod_ne_zero b m, ←
                    r.c.J.cap_modO m]
                  exact
                    hm.tapMod_upgrade_probe t hab r.hM
                      (Cone.Sector.Probe.tap_mono (by simp [hab])) le_rfl
                  have :=
                    r.hM.tapMod_grow (L := L) t hhi |>.trans
                      ((hu hmid (Trans.trans dvd_mul_right.infer2 hd)).trans
                        ((hu hlo hd).sup_right _))
                  refine this.mono le_rfl ?_ |>.weaken ?_
                  · have := hle i
                    simp [Spectral.Input.Row.bundle] at this
                    exact sup_le (sup_le he.infer3 this.2) this.1.2
                  have : (r.m : ℝ) * r.mult i ≠ 0 := mod_cast r.hM.ne_zero_of_dvd_ne_zero hd
                  rw [map_add.infer3.symm, map_add.infer3.symm, Nat.cast_mul,
                    this.left_ne_zero_of_mul.log_mul this.right_ne_zero_of_mul]
                  apply le_of_eq
                  unfold Spectral.Input.Row.lo Spectral.Input.Row.hi Spectral.Input.Row.testPrice
                  ring).mono
              le_rfl (Finset.sup_le fun _ _ => le_rfl) :
          r.taps .. |>.UB ..) |>.sup_left _ |>.mono (le_rfl.sup_le_sup ?_) (sup_le ?_ le_rfl)
  exact fun W x hx => by
    simp [Spectral.Input.Row.taps, Ultrafilter.Series.World.sees_finset_sup,
      Cone.Env.Typed.sees_tapMod r.typed_ans.infer2, hx.assigns, -Sum.forall] at hx ⊢
    exact Nat.Act.idle.mat.hasTapMod_mulVec (hb.hasTapMod_of_mulVec hx)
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
variable {q} [Fintype ι] {S : s.State q ι} {z m H} [IsGalois ℚ K] [JetAPI K] [Profiles]
theorem _root_.WindowPrice.System.spectralBoundRecord [Nonempty ι] P
    (hz : Spectral.Input.Scene.Prepared z) (hr : Spectral.Input.Scene.Ready z S m H)
    (rule : WindowPrice.System.neutralSubstitutionRule P s) :
    Spectral.Input.Scene.Record z S m H P.C fun xc => P.W xc S.κ := by
  have hpos := S.denom_pos hr.q_pos
  have hk := S.κ_pos
  exact
    ⟨fun F hd => by
      simp only [Spectral.Input.State.cost, sub_div.infer3.symm, mul_div_assoc.infer3.symm,
        Finset.sum_div.infer3.symm, add_div.infer3.symm]
      apply div_le_div_of_nonneg_right _ hpos.le
      have hn c : S.neutralTest z.U + S.signals.infer1.taps c = S.pureTest z.U (z.t - c)
      rw [Spectral.Input.State.neutralTest, add_assoc]
      congr
      rw [Spectral.Input.State.lockTest, add_right_comm, Spectral.Input.State.taps,
        Spectral.Input.State.packet_taps_eq, Cone.Env.Signals.taps, ← Finset.sum_add_distrib,
        Finset.sum_add_distrib.symm]
      congr with j
      conv_rhs =>
        rw [Fintype.sum_sum_type]
        lhs; rw [Fintype.sum_sum_type]
      simp only [Spectral.Input.State.resp_pure]
      simp only [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH, Sum.elim_inl,
        Sum.elim_inr, add_zero, ← add_sub_assoc]
      rfl
      simpa only [hn, sub_zero, Spectral.Input.State.fee_neutralTest,
        Spectral.Input.State.flagTest] using
        rule (S.signals z.t) _
          ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)), fun j v =>
            z.flag_lt v |>.le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
          (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
          (.of_forall fun v a ha _ L W x hx j τ => by
            simp [Spectral.Input.State.signals]
            simp at hx
            simp only [Spectral.Input.State.neutralTest, Spectral.Input.State.marks,
              Spectral.Input.State.lockTest, map_add, Cone.Env.Test.read_add,
              Ultrafilter.Series.World.sees_sup] at hx
            have hs :=
              Prod.feeds_scaled hx.1.1.2 j
                (mul_left_comm a 4 _ ▸ mul_le_mul_of_nonneg_left (hr.top j.1) ha.le) τ
            simp only [map_sum, Spectral.Input.State.scale_ask, Cone.Env.Test.read_sum,
              Ultrafilter.Series.World.sees_finset_sup, Spectral.Input.State.sees_ask,
              Finset.mem_univ, forall_true_left] at hx
            simpa [Spectral.Input.cipherVal, Pi.add_def] using!
              hs.add
                ((FinPlace.ScaledModel.Feeds.exact ((hx.1.2.1.2 j).2 (s.slot τ)).2).smul (-1)))
          z.small F (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd,
      fun v => div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hpos.le,
      fun v => by
        simp [Spectral.Input.State.cost, ← sub_div, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hpos.le
        simpa [Spectral.Input.State.archivePlus, Spectral.Input.State.archive,
          S.taps_taps.infer1 |>.fee, S.reserve_taps.infer3 |>.fee] using
          P.pf_pure S.κ_pos { v } <|
            Cone.Env.Test.all_add.infer3 |>.mpr ⟨S.archive_pure, S.reserve_taps.infer3.pure⟩,
      fun v T ht l h0 hl => by
        simp [Spectral.Input.State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
        apply div_le_div_of_nonneg_right _ hpos.le
        let a := l / S.top
        have hp := z.low_pos.trans_le hr.low_le
        let m := S.marks
        apply
          P.recession v S.κ_pos
              (T.pad_left.add
                (by simpa using m.mixScale (s := 1 - a) (t := 1) <| by ring)) |>.trans
        rw [(P.W_transfer v hk).cost_congr (t' := m.scale a) ?_, add_assoc]
        apply add_le_add_right
        rw [← P.C_transfer.cost_congr (t := T + m.scale 0) (t' := T) ?_]
        refine P.C_transfer.mix ⟨h0.div_nonneg hp.le, hp.div_le_one.mpr hl⟩ <|
            (Cone.Env.Test.Mix.refl.infer2 |>.add) ?_
        simpa using m.mixScale (r := 1) <| by ring
        intro L
        simp [L.read_scale_zero_of fun _ => by simp]
        simp [ht.pure.read_scale_zero], by
      refine fun v hv => P.W_transfer v S.κ_pos |>.le (.div_const (.cost _) _)
          (.const _) fun L => ?_
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
      simpa using!
        ((by  use fun j b =>
                by
                obtain ⟨p⟩ := hz.leaf _ hv L hk <| S.P.angle.side b
                let f i := S.P.sig (j.1, .inl (.inl i)) b j.2
                let y (_ : L.ι) x i := p.N.modO (f i x)
                have ty : ∀ᶠ n in L.U, S.P.env.Typed _ <| y n :=
                  .of_forall fun _ _ _ h =>
                    funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
                let := Real.cyclicFreq.scale (S.κ / 2) <| by positivity
                have hle r (hr : 0 < r) : this.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 ..
                by_cases hd : r ∈ this
                rw [(this.up_of_mem _ _) hd, Band.up_of_mem]
                apply S.P.angle.mem_leaf_of_double
                rw [Spectral.Input.State.band, Band.mem_scale,
                  show 2 * r / S.κ = r / (S.κ / 2) by field_simp]
                exact (Band.mem_scale ..) hd
                exact this.up_of_notMem _ _ hd ▸ Band.window_up.infer3.le hr
                have ht := ty.probeRead_ub_bot p.probe
                rw [LE.le.defect_tap_right p.floor, p.cap, Angle.mass_side] at ht
                apply (by
                        rw [←
                          (by
                            simpa [z.low_pos.le.max_eq_right, this] using
                              this.integral_up 0 z.low :),
                          ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
                          nsmul_eq_mul.infer2.symm, ← Finset.card_univ,
                          Finset.sum_const.infer1.symm]
                        refine
                          Ultrafilter.Series.Read.Afford.sum fun τ =>
                            (L.win_save _ _) _ z.low_pos.le _ _ (Real.cyclicFreq.len_scale _ hk)
                              (this.window_up ..) hle ?_
                        intro W x hx
                        let ⟨ha, hp⟩ := ty.worldSees_read.mp hx
                        exact
                          ((p.supply _ fun _ =>
                                ha.typed (.of_forall fun _ => S.P.typed_sig.infer3)) <|
                              fun i => ha.zero.map.infer1)
                            hp τ :
                        Ultrafilter.Series.Read.Afford.infer2 <|
                          Module.finrank ℚ K *
                            (S.P.angle.ω *
                              (Spectral.Input.State.cellLimit .. -
                                Real.cyclicFreq.len * z.low))) |>.trans
                      ht |>.weaken
                grind
              intro j b o hlen
              simp only [sub_zero]
              use .inl <| .inr 0,
                Ultrafilter.Series.Read.UB.mono (L.win_full _ _ _ z.low_pos.le _ _ hlen)
                  le_rfl bot_le :
              FinPlace.ScaledModel.Plan L z.low _ fun _ => 0)).bound z.low_pos.le hr,
      by
      refine fun v hv => P.W_transfer v S.κ_pos |>.le (.div_const (.cost _) _)
          (.const _) fun L => ?_
      have hl := Real.cyclicFreq.echoDepth_pos v.resPrime
      have hLocal :
        FinPlace.ScaledModel.Plan L (Real.cyclicFreq.echoDepth v.resPrime) 0 fun o =>
          Real.cyclicFreq.echoAmount ..
      constructor
      intro j b
      rw [sub_zero, mul_left_comm, IsGalois.card_aut_eq_finrank.infer3.symm,
          Nat.card_eq_fintype_card, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
          Finset.sum_const.infer1.symm]
      exact
        Ultrafilter.Series.Read.Afford.sum fun _ =>
          L.win_full _ j b hl _ _ (Real.cyclicFreq.len_scale _ S.κ_pos)
      intro j b o hlen
      let τ := o.σ * v.bealFrob
      have hw := S.κ_pos.echoWindow o.band v.resPrime
      use .inl (.inl (s.slot τ)), L.win_save _ j b hl _ o hlen hw ?_ ?_
      intro r _
      by_cases h : r ∈ S.P.angle.leaf o.band
      simpa [Band.up_of_mem _ _ _ h] using
        le_max_of_le_right <| Real.cyclicFreq.le_depth S.κ_pos ..
      rw [Band.up_of_notMem _ _ _ h, Real.cyclicFreq.echoProfile,
        ite_eq_right fun he => h <| S.P.angle.mem_leaf_of_double he.1]
      intro W x hx
      have h := Ultrafilter.Series.World.sees_finset_sup.mp hx |>.2 τ <| Finset.mem_univ.infer1
      rw [FinPlace.ScaledModel.cellWin, Cone.Env.Win.sees_read, Band.lid_zero] at h
      have act (f : W.Val fun _ => NumberField.RingOfIntegers K) :
          o.σ⁻¹ • f = v.bealFrob • τ⁻¹ • f := show o.σ⁻¹ = v.bealFrob * τ⁻¹ by simp
              [τ] ▸ funext fun i => funext fun w => rfl
      rw [act]
      apply JetAPI.realizesProfile_frob S.κ_pos (z.covers.disc v hv) hw
      intro r hr
      rw [Real.cyclicFreq.echoProfile, mul_ite, hr.ne'.mul_div_cancel₀.infer1,
          MulZeroClass.mul_zero]
      split
      rfl
      positivity
      refine
        h.2.mono Band.window_up.infer3.toRadial (hw.dilate NumberTheory.prime_pos.infer1).toRadial
          fun r _ => ?_
      by_cases h : r ∈ S.P.angle.leaf S.band
      simpa [Band.up_of_mem _ _ _ h] using
        le_max_of_le_right <| Real.cyclicFreq.le_depth S.κ_pos ..
      rw [Band.up_of_notMem _ _ _ h, Real.cyclicFreq.echoProfile, ite_eq_right]
      intro
      have := NumberTheory.prime_pos v.resPrime
      apply h ∘ S.P.angle.mem_leaf_of_double
      rw [Spectral.Input.State.band, Band.mem_scale]
      grind
      simpa [Spectral.Input.State.rebate] using! hLocal.bound hl.le hr,
      by
      intro v hv
      apply
        P.W_transfer v S.κ_pos |>.le
            (.add (.sub (.add (.div_const (.cost _) _) (.div_const (.cost _) _)) (.const _))
              (.const _)) <|
          .add (.div_const (.cost _) _) <| .div_const (.cost _) _
      intro L
      have : NeZero m := .mk hr.m_pos.ne'
      let P : z.Doors L m := fun j =>
        hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1) |>.some
      have h :
        (S.flagTest z.U z.t v |>.read L).cost + P.reserveReading.cost ≤
          (S.mixTest z.U .. |>.read L).cost + (S.archive.read L).cost
      conv_rhs =>
        rw [Ultrafilter.Series.Read.prod_cost.infer2.symm, ←
          Filter.Eventually.cost_comap <| .of_forall fun _ => S.swapZ_isIso]
      · refine LE.le.cost_decouple ?_ (H.coneUp.readTap fun _ => id) ?_
        all_goals
          intro W x
          try rw [Ultrafilter.Series.World.sees_sup]
          rw [Filter.Eventually.sees_comap (.of_forall S.swapZ_isIso.local),
            Ultrafilter.Series.World.sees_prod]
          first
          |
            rw [Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right,
              Ultrafilter.Series.World.sees_tap]
          | rw [Ultrafilter.Series.World.sees_right]
          first
          | rintro ⟨⟨ha, h, k⟩, -, -, ht⟩
          | rintro ⟨ha, h, k⟩
          let ⟨hx, hy⟩ := Ultrafilter.Series.World.assigns_prod.mp ha
          refine ⟨ha, ?_⟩
          simp only [Spectral.Input.State.mixTest, Spectral.Input.State.marks, add_assoc,
            Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
            Spectral.Input.State.sees_taps] at h
          conv at h =>
            rhs
            rhs
            rhs
            enter [j]
            rw [Sum.forall]
          simp only [Spectral.Input.State.resp, Spectral.Input.actMix, Matrix.fromBlocks_mulVec,
            ← Matrix.mulVec_add, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, Sum.elim_inr,
            add_zero, forall_and] at h
          obtain ⟨ho, hn, -, hf, hz⟩ := h
          rw [SpectralBound.Eval.sees_archive] at k
          rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers] at ho k
        refine
          Ultrafilter.Series.World.sees_sup.mpr
            ⟨SpectralBound.Eval.sees_archive.mpr ⟨?_, k.2.1, hz⟩,
              Ultrafilter.Series.World.sees_finset_sup.mpr
                ⟨hy, fun j _ =>
                  Filter.Eventually.worldSees_read (.of_forall fun _ => S.P.typed.infer1) |>.mpr
                    ⟨hy, ?_⟩⟩⟩
        · rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers]
          exact ⟨hy, by rintro ⟨a, i | i⟩ <;> tauto⟩
        have h := hf j
        let y := W.evalZ j fun n a => (x n a).2
        change W.Has _ fun n a => m.spectralBoundResidue (y n a)
        rw [← add_sub_cancel_left (W.evalX j fun n a => S.swapZ (x n a) |>.1) y]
        simp only [Pi.sub_apply, map_sub]
        have hb :=
          IsUnit.hasTapMod_of_mulVec
            (by simp [Matrix.isUnit_iff_isUnit_det, Calibration.cipherFlag_det]) fun i =>
            Ultrafilter.Series.World.HasTapMod.mono (h i) <|
              le_add_of_nonneg_right
                (s.mix_h_mem v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)).1
        refine Ultrafilter.Series.World.Has.sub ?_ <| (P j).by_marker _ ?_ ?_
        · simp only [Sum.elim_inl, Calibration.cipherFlag_mulVec] at h
          let ⟨hc, hf⟩ := Sum.forall.mp h
          apply (P j).by_taps _ hb
          assumption
          all_goals
            first
            | apply hf 0 |>.congr
            | apply hf 1 |>.congr
            exact .of_forall (by solve_by_elim)
        · exact fun i => by simpa [Pi.sub_def] using! (hb i).sub (hz j i)
        exact j.feeds_scaled (r := 1) (by simpa) <| by simp; exact hr.top.infer1
        rw [Spectral.Input.State.flagTest, Spectral.Input.State.neutralTest, add_assoc,
          Spectral.Input.State.lockTest, add_right_comm.infer3, Cone.Env.Signals.flagTaps,
          Spectral.Input.State.marks, add_assoc, Cone.Env.Test.read_add,
          Ultrafilter.Series.World.sees_sup]
        refine ⟨?_, ?_⟩
        · rw [Spectral.Input.State.oldMarks, Nat.Packet.sees_markers]
          exact ⟨hx, by rintro ⟨a, i | i⟩ <;> tauto⟩
        simp only [Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
          Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup,
          Spectral.Input.State.sees_ask, hx, true_and, Finset.mem_univ, forall_true_left]
        have h j :=
          Ultrafilter.Series.World.Flagged.left (hf j)
            (SpectralBound.flagged_of_at (x := W.evalZ j fun n a => x n a |>.2)
                (hy.typed (.of_forall fun _ => S.P.typed.infer1))
              hy.zero.map.infer1 ht.map.infer1 hr.ceil.infer1)
        simp only [Ultrafilter.Series.World.Flagged, Calibration.cipherFlag_mulVec] at h
        refine ⟨?_, forall_and.mp fun j => ⟨(Sum.forall.mp (h j)).1, ?_⟩, k.2.2⟩
        swap
        intro i
        have := (Sum.forall.mp (h j)).2 i
        rw [Real.testTap, Cone.Env.Test.read_tap]
        exact (Cone.Env.Typed.sees_tapMod S.P.typed.infer1).mpr ⟨hx, by
          fin_cases i <;>
          simpa [Spectral.Input.State.signals, Spectral.Input.flagVal,
            add_assoc] using! this⟩
        simp only [Spectral.Input.State.newMarks_eq_sum, Cone.Env.Test.read_sum,
          Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.sees_marker] at hn ⊢
        use hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, hn.2 a ha |>.2 τ ht |>.2⟩⟩
      rw [sub_add_eq_add_sub, sub_sub_eq_add_sub.infer3.symm, sub_le_iff_le_add,
          add_div.infer3.symm,
        add_div.infer3.symm, hpos.div_le_iff₀', mul_add, hpos.ne'.mul_div_cancel₀.infer1, ←
        Ultrafilter.Asymptotic.const_le (u := L.U)]
      simp [L.const_testPrice]
      have hu :
        Ultrafilter.Series.Read.Afford (S.archivePlus m H |>.read L) P.reserveReading <|
          S.denom * (S.resCost .idle m H - z.gain v)
      · rw [mul_sub, ← S.sum_j_const <| z.gain v, S.denom_mul_resCost,
          Finset.sum_sub_distrib.infer2.symm, Spectral.Input.State.archivePlus, add_comm,
          Cone.Env.Test.read_add]
        refine
          Ultrafilter.Series.Read.UB.mono (Ultrafilter.Series.Read.Afford.sum ?_).attach
            (sup_le_sup
              (by
                refine Ultrafilter.Series.Read.le_iff.mpr fun W x hx => ?_
                have h := hx.assigns
                simp only [Spectral.Input.State.reserve, Spectral.Input.State.packet_taps_eq,
                  Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup,
                  Spectral.Input.State.sees_ask, h, true_and, Finset.mem_univ, forall_true_left]
                intro j
                rw [Sum.forall]
                simp only [Spectral.Input.State.resp, Nat.Act.idle, Matrix.one_mulVec]
                obtain ⟨a, b⟩ :=
                  Ultrafilter.Series.World.sees_sup.mp <|
                    Ultrafilter.Series.World.sees_finset_sup.mp hx |>.2 j <| Finset.mem_univ j
                exact ⟨(h.sees_peek_tap (S.X j)).mp a, (h.sees_peek_tap (S.Z j)).mp b⟩)
              (Spectral.Input.Scene.Doors.archive_le_reserveReading P))
            le_rfl
        intro j
        rw [Fintype.sum_sum_type, add_sub_assoc]
        simp only [Nat.Act.idle, add_zero]
        unfold Ultrafilter.Series.Read.Afford
        rw [← sup_idem P.reserveReading, map_add]
        apply Ultrafilter.Series.Read.UB.sup
        let d := S.d j.1
        have : d ≤ H := le_add_of_nonneg_right (z.t_pos.trans z.t_lt).le |>.trans <| hr.ceil.infer1
        rw [← sub_zero (∑ _, _)]
        apply
          Ultrafilter.Series.Read.UB.mono
            (SpectralBound.Eval.peek_upgrade (Plane.probeTap (Real.coneUp d))
              (Cone.Sector.Probe.tap_mono <| by simp_all) (by grind [Cone.Sector.Probe.cap]) _)
            le_rfl
        apply le_trans.infer1 <| Spectral.Input.Scene.Doors.archive_le_reserveReading P
        exact
          Ultrafilter.Series.Read.le_iff.mpr fun W x hx =>
            Ultrafilter.Series.World.Assigns.sees_peek_tap hx.assigns _ |>.mpr fun i =>
              (SpectralBound.Eval.sees_archive.mp hx).2.1 j i |>.dvd <| dvd_zero.infer1
        refine
          Ultrafilter.Series.Read.UB.mono
            ((SpectralBound.Eval.peek_upgrade.infer1
                  (P j |>.ceil.trans
                    (Cone.Sector.Probe.tap_mono fun _ _ => by simpa using hr.ceil j.1)))
                ?_
              _)
            le_rfl (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
        simpa using! P j |>.le_cap
      have := Ultrafilter.Series.Read.UB.cost hu
      grind⟩
end
set_option maxHeartbeats 500000 in
open Classical in
theorem _root_.Spectral.inequality : NoCrossing → Spectral.SpectralInequality := by
  intro hc K _ _ _ _ s
  have := bose
  have := Nat.Primes.LocalModel.BoseImpl.universality
  have := Beal.profiles
  have := Degree.penaltyTheory
  let ⟨P⟩ := WindowPrice.from_inputs hc.existence K
  have := Jets.jets K
  exact
    PrimeEstimate.result.spectralBoundBound
        (by
          obtain ⟨z, hz⟩ : ∃ z : Spectral.Input.Scene s, Spectral.Input.Scene.Prepared z
          obtain ⟨S, hS⟩ : ∃ small, Spectral.Input.Covers s small
          have :=
            Filter.eventually_cofinite.mpr s.finite |>.and <|
              Filter.eventually_cofinite.mpr s.finite_δ |>.and <|
                Place.eventually_iff_fin.mp <|
                  Not.eventually_one <|
                    (by exact_mod_cast NumberField.discr_ne_zero K :
                      (NumberField.discr K : K) ≠ 0)
          let := Filter.eventually_cofinite.mp this |>.toFinset
          exact ⟨this, by constructor <;> simp [this] <;> grind⟩
          let ⟨b, h⟩ := s.finite.image (s.flag · |>.w) |>.insert 0 |>.bddAbove
          have hb v : (s.flag v).w ≤ b
          apply h
          grind [Spectral.Flag.Null]
          let ⟨t, hwt, hbt⟩ :=
            (Filter.eventually_gt_atTop Real.cyclicFreq.width).and
                (Filter.eventually_gt_atTop (b / 2)) |>.exists
          have ht v : (s.flag v).w / 2 < t := by grind
          choose loss _ leaf flagOverlap using fun v => JetAPI.flagOverlap s v t (ht v).le
          let ⟨l, hlpos, hleaf⟩ :=
            (Filter.eventually_gt_atTop 0 |>.and <|
                S.eventually_all.mpr fun v _ => leaf v).exists
          obtain ⟨U, hU', htu, hu⟩ :=
            ((S.eventually_all.mpr fun v _ => flagOverlap v).and
                ((Filter.eventually_gt_atTop t).and
                  (Filter.eventually_gt_atTop (t + b / 2)))).exists
          choose! q hq hp using hU'
          use
            .mk S hS t U hwt htu ht fun v => by linarith [hb v] l hlpos loss _ <|
              Finset.prod_pos hq,
            hleaf
          exact fun v hv κ L hk m _ dvd =>
            hp v hv L hk m <| Finset.dvd_prod_of_mem q hv |>.trans dvd
          use z, fun S m H hr =>
            .intro _
              <| P.spectralBoundRecord hz hr
                (PrimeEstimate.result.neutralSubstitutionRule P s)) <|
      by
      have := Degree.segreTheory
      exact
        Calibration.Tree.calibration_of_selection
          (s.treeSelection
            (P.of_saturated
              (@fun Z h g n F _ _ t ht => by
                have : Fact _ := ⟨CharP.char_is_prime F _⟩
                let p : Nat.PPlace K (ringChar F) := Classical.ofNonempty
                let w := p.1
                obtain ⟨τ, hτ, hr⟩ :
                  ∃ τ : Cone.Env.Test K <| Angle.segreEnv g n F,
                    τ.Taps ∧
                      ∀ {v κ} (Z : FinPlace.ScaledModel v κ),
                        Ultrafilter.asymptoticConst Z.U (Z.testPrice.cost τ) =
                          (Ultrafilter.Series.segreTaps Z.series g n F t).cost
                let p := ringChar F
                obtain ⟨m, e, he⟩ :
                  ∃ (n : ℕ) (e : F →+ Fin n → Nat.ModO K p), Function.Injective e
                have : Nontrivial <| Nat.ModO K p
                rw [Finite.one_lt_card_iff_nontrivial.symm, Nat.ModO.card]
                exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
                let i : ZMod p →+* Nat.ModO K p :=
                  ZMod.castHom (ringChar.dvd Nat.ModO.cast_self.infer1) _
                let := ZMod.castHom (dvd_refl p) F |>.toAlgebra
                let := Module.finBasis (ZMod p) F
                exact
                  ⟨_,
                    AddMonoidHom.pi fun j =>
                      i.toAddMonoidHom.comp (this.coord j).toAddMonoidHom,
                    fun _ _ h => this.equivFun.injective <| funext (i.injective <| congrFun h ·)⟩
                choose ff hl using Nat.ModO.modO_surjective (K := K)
                let f (j : Fin (2 * n - 1)) (x : Bool × Fin n → F) := x.segreCoeff j
                let τ j i : Cone.Env.Tap .. :=
                  .mk (.mk _ _ g.mid_le) (fun x => ff (e (f j x) i)) Segre.typed.infer1 p
                refine ⟨∑ j, ∑ i, Real.testTap (τ j i) t, ⟨by simp, ?_⟩⟩
                intro v κ Z
                have hr j :
                  (∑ i, Real.testTap (τ j i) t).read Z =
                    (Plane.probeMask (I := g.all) g.mid t.coneUp).read fun _ => f j
                simp only [Cone.Env.Test.read_sum, Cone.Env.Test.read_tap, Cone.Env.Tap.read,
                  Beal.Cut.tapMod_ne_zero, τ, hl]
                refine Ultrafilter.Series.Read.ext fun W x hx => ?_
                simp [Ultrafilter.Series.World.sees_finset_sup,
                  Filter.Eventually.worldSees_read (.of_forall fun _ => Segre.typed.infer1), hx]
                exact g.mid_le.has_mask_pi.infer1 |>.symm.trans ⟨g.mid_le.has_mask_of_injective _
                    (.of_forall fun _ => he), fun h =>
                  h.mask_map g.mid_le _⟩
                simp [FinPlace.ScaledModel.testPrice, hr]
                let L := Z.series
                let P : Cone.Sector.Probe L g.all F := Plane.probeMask g.mid t.coneUp
                have :=
                  (Ultrafilter.Series.Read.ub_finset_sup fun k _ =>
                        Filter.Eventually.probeRead_ub_bot (Segre.typed_output k) P :
                      Ultrafilter.Series.segreTaps .. |>.UB _ <|
                        ∑ _ : Fin (2 * n - 1), P.defect _).cost
                unfold P Plane.probeMask at this
                rw [Finset.sup_bot, Ultrafilter.Series.Read.cost_bot, zero_add, ←
                  g.mid_le.focus_tap 0, Cone.Sector.Probe.defect_focus _ _ _ g.mid_le,
                  Plane.probeTap, Plane.probeTap, Cone.Sector.Probe.defect_tapSeq,
                  Ultrafilter.Asymptotic.mk_const, map_sum.infer3.symm] at this
                exact LE.le.const_st_of_nonneg Ultrafilter.Series.Read.cost_nonneg.infer1 this
                have : w.resPrime.val.CharP F := p.2 ▸ inferInstanceAs CharP.infer3
                rw [← hr Z, Ultrafilter.Asymptotic.const_le, h hτ, ←
                  show P.W.infer2.cost τ = P.C.cost τ
                    by
                    apply le_antisymm <| P.dom w one_pos hτ.pure
                    simpa [hτ.fee] using P.pf_single w one_pos hτ.pure]
                refine (P.W_transfer w one_pos).le (.const _) (.cost τ) fun L => ?_
                rw [Ultrafilter.Asymptotic.const_le.symm, hr]
                have {p R} [CommRing R] [Finite R] : Finite <| Nat.Primes.Modp p R :=
                  Finite.of_surjective.infer1 Ideal.Quotient.mk_surjective
                let localVal := Nat.card F
                have : (2 : ℝ) ≤ localVal := mod_cast Nat.succ_le_of_lt Finite.one_lt_card
                let ⟨D, E, ⟨hc, hlen, ⟨hD, hl, he⟩⟩⟩ :=
                  g.periods this
                    (one_pos.mul_pos <|
                        Real.log_pos <| by exact_mod_cast w.resPrime.prop.one_lt :
                      0 < 1 * Real.log w.resPrime.val)
                    ht
                have :
                  L.U.asymptoticConst (n.mainTerm * (g.ω * (D.len * t))) ≤
                    (g.outputs n (L.segreWindow g D t)).cost
                exact Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => by
                  let ⟨b, hb, hf⟩ :=
                    eventually_mem_nhdsWithin.and
                        ((show
                              ContinuousWithinAt (fun b => n.mainTerm * (g.ω * b))
                                (Set.Iio (D.len * t)) (D.len * t)
                              by fun_prop).eventually
                          (lt_mem_nhds (sub_lt_self _ hε))) |>.exists
                  let ⟨M, hfit, hg⟩ := g.exists_gain_gt D ht hb
                  rw [sub_le_iff_le_add.symm]
                  exact
                    Trans.trans
                      (Ultrafilter.Asymptotic.const_le.mpr
                        (hf.le_of_lt.trans
                          (mul_le_mul_of_nonneg_left
                              (hg.le.mul_le_mul_of_nonneg_left g.omega_pos.le)
                            n.mainTerm_nonneg)))
                      (L.meshCompare n hfit)
                let wide := L.segreWide g F t
                let err := L.U.asymptoticConst (2 * n * (g.η * g.ω * t * Real.log localVal))
                refine
                  le_of_add_le_add_right (a := err) <|
                    le_trans ?_ <|
                      this.trans <| le_trans (b := (Angle.outputs g n wide).cost) ?_ ?_
                swap
                unfold localVal at hc hlen
                choose l hlb using fun i => Segre.labels (L.lab i) F
                let label j x := L.red j <| l j.1 x
                refine
                  Nat.Twin.compare (A := fun b => L.win (g.side b) .id 0 (E.up 0 (3 * t)))
                    (B := fun _ => Plane.probeTap (Real.coneUp (3 * t))) (label := label)
                    <| .mk (fun _ => by
                      have ht : 0 ≤ 3 * t := by positivity
                      rw [LE.le.probeDefect_of_ge
                          (FinPlace.ScaledModel.tap_le_win_zero (E.window_up.infer2 |>.toRadial)),
                        LE.le.probeDefect_of_ge <| Cone.Sector.Probe.tap_mono (by simp_all),
                        Cone.Sector.Probe.len_tap_zero, Cone.Sector.Probe.len_tap_zero, sub_zero,
                        sub_zero, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const,
                            Cone.Sector.Probe.cap_zero.infer1.symm, Cone.up_zero.symm,
                        FinPlace.ScaledModel.win_cap_up, ht.max_eq_right, sub_zero, hlen,
                        Cone.Sector.dot_up, mul_right_comm])
                      ?_ ?_ ?_
                intro W b y hy h
                exact
                  Ultrafilter.Series.World.has_tap.mpr
                    <| .intro hy.typed
                      <| FinPlace.ScaledModel.at_of_win E.isBand
                        (by
                          let := Fintype.ofFinite F
                          obtain ⟨n, -, hn⟩ := FiniteField.card F w.resPrime.val
                          simp
                          use n, n.pos)
                        hc l
                        (.of_forall fun i =>
                          .mk (fun x => by
                            let := Fintype.ofFinite F
                            rw [Nat.card_eq_fintype_card, FiniteField.pow_card]) <| hlb i)
                        h
                intro W b x y hx hy
                apply
                  FinPlace.ScaledModel.has_view_bilin_mixed E.window_up.infer2.toRadial
                    Real.radialConst.infer1 D.window_up.infer2.toRadial le_rfl le_rfl (g.side_le b)
                    g.side_le.infer1 (he b) Profile.Shape.mul hx
                rwa [FinPlace.ScaledModel.win_const, Cone.up_zero]
                intro W y k hy h
                apply
                  Ultrafilter.Series.World.Has.mono _ <|
                    (by
                      rw [FinPlace.ScaledModel.segreWindow, FinPlace.ScaledModel.view,
                        Cone.up_zero, Plane.probeMask,
                        Cone.Sector.Probe.pull_focus.infer2 _ g.wide_le]
                      apply LE.le.focus_mono g.wide_le
                      rw [FinPlace.ScaledModel.view_full.symm]
                      refine Iff.rfl.mpr fun W x hx => ?_
                      let ⟨h₀, h₁⟩ := Ultrafilter.Series.World.has_pull.mp hx
                      let ⟨ht₀, ha₀⟩ := Ultrafilter.Series.World.has_tap.mp h₀
                      let ⟨ht₁, ha₁⟩ := Ultrafilter.Series.World.has_tap.mp h₁
                      let f (j) := Function.invFun (Nat.Primes.modp (R := L.R j) w.resPrime)
                      have hy := Ultrafilter.Series.World.has_tap.mpr ⟨ht₁.map f, ha₁.map f⟩
                      have := D.window_up 0 t |>.toRadial
                      rw [← sub_add_cancel x _]
                      refine
                        Ultrafilter.Series.World.Has.add
                            (this.has_view_of_dvd L.val_p hl (ht₀.sub (ht₁.map f))
                              ((Cone.up_zero.symm ▸ ha₀).sub
                                (Ultrafilter.Series.World.At.cool (ha₁.map f) (by simp_all)))
                              ?_) <|
                          hy.mono
                            ((fun hf h =>
                                (FinPlace.ScaledModel.view_le_win hf).trans
                                  (FinPlace.ScaledModel.win_le_tap hf h))
                              this ?_)
                      refine .of_forall fun j ω => Ideal.Quotient.eq_zero_iff_dvd.infer2.mp ?_
                      simpa using
                        sub_eq_zero.mpr (Function.invFun_eq Set.mem_range_self.infer1).symm
                      intro r _
                      by_cases hr : r ∈ D
                      rw [D.up_of_mem.infer2 hr, max_eq_right ht]
                      rwa [D.up_of_notMem.infer2 hr] :
                      FinPlace.ScaledModel.segreWindow L g D t ≤
                        (Plane.probeMask g.wide (Real.coneUp t)).pull 0 fun _ =>
                          Nat.Primes.modp w.resPrime |>.toAddMonoidHom)
                refine
                  Ultrafilter.Series.World.has_pull.mpr
                    ⟨Ultrafilter.Series.World.has_tap.mpr ?_, ?_⟩
                let f j (x : Bool × Fin n → F) := Function.segreCoeff (label j ∘ x) k
                exact ⟨hy.typed (f := f) <| .of_forall fun _ => Segre.typed.infer1, hy.zero.map f⟩
                have hlabel :
                  ∀ᶠ j in L.U,
                    ∃ φ : F →+* Nat.Primes.Modp ..,
                      ∀ x, Nat.Primes.modp w.resPrime (label j x) = φ x :=
                  Beal.eventually_tensor.mpr <| .of_forall hlb
                let ⟨S, hS, H⟩ := hlabel.exists_mem
                let f j := if hj : j ∈ S then H j hj |>.choose.toAddMonoidHom else 0
                apply h.mask_map g.wide_le f |>.congr
                filter_upwards [hS] with j hj
                funext ω
                simp only [f, dite_eq_left hj]
                change (H j hj).choose _ = Nat.Primes.modp w.resPrime _
                simp [Function.segreCoeff, apply_ite]
                congr 1
                grind
                swap
                let P := wide
                let : Cone.Sector.Probe L.series g.all F := Plane.probeMask g.mid t.coneUp
                have len I hI :
                  ((Plane.probeMask I t.coneUp : Cone.Sector.Probe L.series g.all F)).len =
                    L.U.asymptoticConst (I.mass * t * Real.log localVal)
                rw [Cone.Sector.Probe.cap_zero.infer1.symm, Plane.probeMask,
                  (LE.le.cap_focus _ _) hI, Cone.Sector.Probe.cap_zero, Cone.Sector.Probe.len_tap,
                  Ultrafilter.Asymptotic.mk_const, Cone.Sector.dot_up]
                have hub :
                  Angle.outputs g n P |>.UB (Angle.outputs g n this) <|
                    ∑ _ : Fin (2 * n - 1), P.defect this :=
                  Ultrafilter.Series.Read.ub_finset_sup fun k _ =>
                    Filter.Eventually.probeRead_ub (Segre.typed_output k) ..
                apply hub.cost.trans
                unfold err
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ←
                  Nat.cast_ofNat (R := ℝ) (n := 2), Nat.cast_mul.infer2.symm,
                  nsmul_eq_mul.infer2.symm, map_nsmul]
                refine add_le_add le_rfl <| (nsmul_le_nsmul_left
                    (P.defect_nonneg this) Nat.sub_le.infer2).trans ?_
                apply nsmul_le_nsmul_right
                rw [LE.le.probeDefect_of_ge <|
                    by
                    unfold this P Plane.probeMask
                    rw [← (Cone.Sector.Probe.focus_focus _ _) g.mid_le_wide g.wide_le]
                    exact
                      g.wide_le.focus_mono
                        ((fun hab =>
                            (g.mid_le_wide.focus_le_iff (Cone.Sector.Probe.tap_mono hab)).mpr
                              (g.mid_le_wide.res_tap _).ge)
                          (by simp_all)),
                  len _ g.wide_le, len _ g.mid_le, g.mass_mid, map_sub.infer3.symm,
                  Ultrafilter.Asymptotic.const_le, sub_mul.infer3.symm, sub_mul.infer3.symm]
                have : 0 ≤ Real.log localVal := Real.log_nonneg (by linarith)
                gcongr
                linarith [g.mass_wide_le]
                unfold err
                rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
                apply
                  le_trans _
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (hD.mul_le_mul_of_nonneg_right ht)
                        g.omega_pos.le)
                      n.mainTerm_nonneg)
                unfold Nat.mainTerm
                linear_combination
                  (by
                    have := g.pos
                    have := g.omega_pos
                    positivity : 0 ≤ (6 * n + 6 * √(2 * n)) * g.η * t * g.ω * Real.log localVal)))
            (Calibration.sweepUpper ..))
          (@fun q hq A _ _ S U t T m M H ht hU hH hM hm => by
            apply
              P.C_transfer.le
                (.add (.const_mul 2 (.sub (.div_const (.cost _) _) (.const _))) (.const _))
                (.add (.sub (.div_const (.cost _) _) (.const _)) (.div_const (.cost _) _))
            intro L
            let r j : Spectral.Input.Row .. :=
              { c := S.P.angle.cut
                sig := S.primed j
                typed := S.P.typed _
                d := S.d j.1
                U, t, T, m, M, H, ht, hU, hM, hm
                hH := hH j.1 }
            have path a : (S.taps a).read L = Finset.univ.sup fun j => r j |>.path a
            simp only [Spectral.Input.State.taps, Spectral.Input.State.packet_taps_eq,
              Cone.Env.Test.read_sum, Spectral.Input.State.ask, Cone.Env.Test.read_tap]
            rfl
            have endpt a n :
              (S.oldMarks + S.taps a + S.reserve a n H).read L =
                S.oldMarks.read L ⊔ Finset.univ.sup fun j => r j |>.endpt ..
            simp only [Cone.Env.Test.read_add, path, Spectral.Input.State.reserve,
              Spectral.Input.State.packet_taps_eq, Cone.Env.Test.read_sum,
              Spectral.Input.State.ask, Cone.Env.Test.read_tap]
            rw [sup_assoc, Finset.sup_sup.symm]
            rfl
            have price a n : S.denom * S.resCost a n H = ∑ j, (r j).price a n
            simp only [S.denom_mul_resCost, Spectral.Input.Row.price, r, Angle.cut_J,
              Angle.mass_mid]
            have hn {x y z p q b : ℝ} :
              (x ≤
                  1 / 2 * y + 1 / 2 * z +
                    (S.denom * p - (S.denom * q + S.denom * b) / 2) →
                2 * (x / S.denom - p) + b ≤ y / S.denom - q + z / S.denom)
            intro h
            have := S.denom_pos <| NeZero.pos _
            field_simp
            linarith
            apply hn
            rw [price, price, ← S.sum_j_const, Finset.sum_add_distrib.symm, Finset.sum_div,
              Finset.sum_sub_distrib.infer2.symm, ← S.P.angle.mass_mid]
            apply Ultrafilter.Asymptotic.const_le (u := L.U).mp
            simp only [map_add, Ultrafilter.Asymptotic.const_mul, L.const_testPrice, endpt,
              Cone.Env.Test.read_add, path]
            choose D hI hu using (fun j => (r j).polar (L := L.series))
            rw [map_sum]
            apply
              (Ultrafilter.Series.Read.ub_finset_sup (by solve_by_elim)).sup_left
                  (S.oldMarks.read L) |>.cost.trans
            apply add_le_add _ le_rfl
            convert
              ((Real.interp_refl.infer1 (S.oldMarks.read L)).sup
                    (Ultrafilter.Series.Read.interp_finset_sup (d := Finset.univ) fun j _ =>
                      hI j)).cost
                (by norm_num) using
              3
            all_goals norm_num [r, Spectral.Input.Row.fwd, Spectral.Input.Row.bwd])
          (Calibration.taper ..)
