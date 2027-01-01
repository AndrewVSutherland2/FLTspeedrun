-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.WindowProtocol.Main
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
variable {K} [Field K]
section
variable {ι} (p : Mean ι) (b : ι → WindowPrice.TestPrice K)
def _root_.Mean.testPriceMean : WindowPrice.TestPrice K := ⟨fun t => p fun i => b i |>.cost t⟩
variable [pr : Profiles] [NumberField K] {v κ b} (h : ∀ i, (b i).At v κ)
def _root_.Cone.Env.Test.cost_bdd {X} [FiniteNE X] {A : Cone.Env X} (t : A.Test K) :
    Function.Bdd fun i => b i |>.cost t := by
  obtain ⟨⟩ := t.exists_ub.infer2
  apply Function.Bdd.of_interval fun i => h i |>.cost_nonneg t
  intro i
  simpa [h i |>.cost_zero] using h i |>.cost_le_of_ub (t := t) (t' := 0) fun L => (by solve_by_elim)
def _root_.Mean.mean_transfer : (p.testPriceMean b).Transfer b := by
  have aux {f} (hf : Function.Aff f) :
    (f (p.testPriceMean b) = p fun xc => f (b xc)) ∧ Function.Bdd fun xc => f (b xc)
  induction hf <;> simp_all [Mean.add, Mean.mul, Real.bddConst]
  exact .intro rfl <| Cone.Env.Test.cost_bdd h _
  rename_i a b
  exact a.2.add b.2
  rename_i a
  exact a.2.smul.infer1
  exact ⟨fun hf hg he => by
      obtain := aux hf
      obtain := aux hg
      grind [p.mono]⟩
def _root_.WindowPrice.TestPrice.mean_at :=
  (p.mean_transfer h).trans h
end
section
variable [NumberField K] {F} [Field F] [CharZero F] [IsAlgClosed F] {e : K →+* F}
  {S : e.System} (Z : S.Zoom) (v₀) {κ : ℝ}
def _root_.RingHom.System.Zoom.poolFrozen (g : WindowPrice.Factor) :=
  Z.coldLab v₀ |>.scale g.val g.property
def _root_.RingHom.System.Zoom.scaledWarm v hk (g : WindowPrice.Factor) (z : Z.Z v κ) :=
  Z.thermalLab hk z |>.scale g.val g.property
def _root_.RingHom.System.Zoom.poolThermal v (hk : 0 < κ) g :=
  Mean.testPriceMean (Z.mean ..) (RingHom.System.Zoom.scaledWarm Z v hk g · |>.testPrice)
variable {X} [FiniteNE X] {A : Cone.Env X}
section
variable [pr : Profiles]
def _root_.RingHom.System.Zoom.poolFrame : WindowPrice.Frame K := by
  use WindowPrice.factorMean.testPriceMean (RingHom.System.Zoom.poolFrozen Z v₀ · |>.testPrice),
    fun v k =>
    if hk : 0 < k then WindowPrice.factorMean.testPriceMean (Z.poolThermal v hk)
    else (Z.coldLab v).testPrice,
    v₀, WindowPrice.Factor, Z.poolFrozen v₀,
    Mean.mean_transfer.infer1 fun _ => FinPlace.ScaledModel.testPrice_at.infer1
  exact fun v k hk => by
    exact
    dite_eq_left hk ▸
      WindowPrice.TestPrice.mean_at.infer1 fun _ =>
        WindowPrice.TestPrice.mean_at _ fun _ => FinPlace.ScaledModel.testPrice_at.infer1
variable (t : A.Test K)
def _root_.RingHom.System.Zoom.poolGap s (hk : 0 < κ) g :=
  ∑ v ∈ s,
      v.place.weight *
        ((Z.poolFrozen v₀ g).testPrice.cost t - (Z.poolThermal v hk g).cost t) -
    ((Z.poolFrozen v₀ g).testPrice.cost (t.discount κ) - (Z.poolFrozen v₀ g).testPrice.cost t)
end
variable {D} [Fintype D] (P : A.Mux K Unit D 1) [Cone.Costs] [Bose] [Profiles]
  (hs : S.Valid) {t} (m : P.Match t)
lemma _root_.WindowPrice.Pool.stretch g δ :
    (P.stretch g).cost (Z.coldLab v₀) δ = g.val * P.cost (Z.poolFrozen v₀ g) δ := by
  rw [RingHom.System.Zoom.poolFrozen, P.covary e _ S.arena rfl fun k => S.generic_lab.infer1,
    g.property.ne'.mul_inv_cancel_left₀]
  rfl
lemma _root_.WindowPrice.Pool.stretch_v g v hk (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (Z.scaledWarm v hk g z) 0 := by
  rw [RingHom.System.Zoom.scaledWarm, P.covary e _ S.arena rfl fun k => S.generic_lab.infer1,
    g.property.ne'.mul_inv_cancel_left₀]
  rfl
end
theorem _root_.WindowPrice.from_inputs [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    [Bose] (g : Gauss.Existence) K [Field K] [NumberField K] :
      Nonempty <| WindowPrice.System K := by
  have := Algebra.IsAlgebraic.trans ℚ K
  let ⟨S, hs⟩ := g <| Algebra.algebraMap K <| AlgebraicClosure K
  obtain ⟨Z⟩ := S.exists_zoom
  let v₀ : Nat.PPlace K 2 := Classical.ofNonempty
  let F := Z.poolFrame v₀
  suffices h :
    ∀ {X} [Finite X] [Nonempty X] {A : Cone.Env X} (t : Cone.Env.Test K A), F.OK t by
    exact
      ⟨F.C, F.W, F.v₀, F.ice.trans fun i => Eq.transfer_of_eq (.mk _ <| h.infer1 |>.same i) rfl,
        F.warm, fun hg t => h t |>.hom hg, fun v _ hk _ => h.infer1 |>.dom v hk, fun hk _ _ =>
        h.infer1 |>.pf hk⟩
  intro X _ _ A t
  induction he : WindowPrice.fuel t using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    unfold F
    have hmatch : ∃ D, ∃ (_ : Fintype D) (P : Cone.Env.Mux K A Unit D 1), P.Match t
    · clear he
      induction t using Cone.Env.Test.induct2
      exact ⟨Empty, inferInstance, Empty.elim.muxSolo 0 Empty.elim Empty.elim, by constructor <;>
          simp [Cone.Env.Mux.windows, Function.muxSolo]⟩
      rename_i a h
      let ⟨hm, hj⟩ := hl a h <| by solve_by_elim
      have : NeZero a.m := .mk hm
      use Empty, inferInstance,
        Empty.elim.muxSolo (Function.tapListAsk (fun xc => a.m.modO (a.x xc)) h) Empty.elim
          Empty.elim
      constructor <;>
        simp [Cone.Env.Mux.windows, Function.muxSolo, Cone.Env.Tap.read, Beal.Cut.tapMod_ne_zero,
          hj]
      exact
        fun _ _ =>
          (Filter.Eventually.probeRead_tap (.of_forall fun _ => a.typed.post.infer1)) _
      rename_i w B h
      exact ⟨Unit, inferInstance, Function.muxSolo 0 w B h, by constructor <;> simp
          [Cone.Env.Mux.windows, Function.muxSolo]⟩
      rename_i ih ih'
      let ⟨D, _, P, hP⟩ := ih <| by grind [Cone.Env.Test.Literal]
      let ⟨D', _, Q, hQ⟩ := ih' <| by grind [Cone.Env.Test.Literal]
      let :=
        Function.muxSolo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
            (Sum.elim P.base Q.base) <|
          Sum.elim (fun xc => P.top xc 0) fun xc => Q.top xc 0
      use D ⊕ D', inferInstance, this
      constructor
      intro p hp
      let ⟨hp, hq⟩ := Cone.Env.Test.all_add.infer3 hp
      exact Sum.rec (hP.win p hp) <| hQ.win p hq
      simp [← hP.fee, ← hQ.fee]
      rfl
      intros
      simp [Cone.Env.Mux.windows, Function.muxSolo, this, hP.read, hQ.read]
      exact sup_sup_sup_comm ..
    let ⟨D, _, P, m⟩ := hmatch
    let hb := fun g => RingHom.System.Zoom.poolFrozen Z v₀ g |>.testPrice_at
    constructor
    intro g ht
    have hsame (g : WindowPrice.Factor) :
      (Z.poolFrozen v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t
    apply g.property.ne'.mul_left_cancel₀
    simp [← m.cost₀, ← WindowPrice.Pool.stretch.infer1, Cone.Env.Mux.stretch,
      P.solo_scale_empty <| m.win _ ht]
    exact Z.homogeneous P hs v₀ g.property
    simp [RingHom.System.Zoom.poolFrame, Mean.testPriceMean, hsame]
    exact hsame g
    intro a ha
    simp [RingHom.System.Zoom.poolFrame, Mean.testPriceMean, ← Mean.mul]
    congr with g
    apply g.property.ne'.mul_left_cancel₀
    simp [← m.scaled, ← m.cost₀, mul_left_comm.infer3, ← WindowPrice.Pool.stretch.infer1,
      Cone.Env.Mux.stretch, P.solo_scale_comm]
    apply Z.homogeneous <;> assumption
    intro v _ hk ht
    simp [RingHom.System.Zoom.poolFrame, hk, Mean.testPriceMean]
    apply
      WindowPrice.factorMean.mono
        (t.cost_bdd fun _ =>
          WindowPrice.TestPrice.mean_at _ fun _ => FinPlace.ScaledModel.testPrice_at.infer1)
        (t.cost_bdd hb)
    intro g
    refine
      Z.mean.infer2 |>.le_const (t.cost_bdd fun _ => FinPlace.ScaledModel.testPrice_at.infer1) fun
          z =>
        ?_
    rw [m.cost₀.infer1.symm, m.cost₀.infer1.symm, g.property.mul_le_mul_iff_right₀.symm, ←
        WindowPrice.Pool.stretch .., ←
      WindowPrice.Pool.stretch_v ..]
    have : Function.Tracks .. := fun _ hε =>
      Filter.Eventually.mono (Z.melt (P.stretch g) hs v₀ v hk 0 hε) fun _ h => h z
    simp [Cone.Env.Mux.dues, Cone.Env.Mux.stretch, (m.win _ ht · |>.1)] at this
    exact
      this.le (by simpa [Cone.Env.Mux.correction] using! Z.ice _ hs v₀ 0 0) fun T =>
        sub_le_sub
          (Ultrafilter.Asymptotic.monotone_mk fun j =>
            sub_nonneg.mp <| hs.nonneg _ _ (hk.div_pos (Nat.cast_pos.mpr (Z.b_pos j))) _)
          le_rfl
    intro κ hk V hc
    rw [sub_le_iff_le_add'.symm]
    have : WindowPrice.factorMean (RingHom.System.Zoom.poolGap Z v₀ t V hk) ≤ κ * t.fee
    classical
    refine (ge_of_tendsto' <| Cone.Env.Mux.limit_gridFee P m |>.const_mul κ) fun n => ?_
    rw [sub_nonneg.symm, ← WindowPrice.factorMean.const (κ * P.gridFee n), Mean.sub.infer3.symm]
    refine
      WindowPrice.exists_targets.choose_spec _
        ⟨Real.bddConst.infer1.sub
            ((Finset.bddSum V _ fun v _ =>
                  ((t.cost_bdd hb).sub
                        (t.cost_bdd fun _ =>
                          WindowPrice.TestPrice.mean_at _ fun _ =>
                            FinPlace.ScaledModel.testPrice_at.infer1)).smul
                    v.place.weight).sub
              ((Cone.Env.Test.cost_bdd hb _).sub (t.cost_bdd hb))),
          n.WindowProtocol D, inferInstance, inferInstance, P.ratioProd, fun g => ?_⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul.infer3.symm, sub_nonneg]
      have hline i f (j : Fin (n + 1)) :
        P.factor g (Cone.Env.Mux.line i (j, f)) =
          P.factor g (Cone.Env.Mux.line i (0, f)) * Band.ratio (P.base i) ^ j.val
      simp [Cone.Env.Mux.factor, Cone.Env.Mux.ratioProd,
        Fintype.prod_eq_mul_prod_subtype_ne.infer1 i, Cone.Env.Mux.line]
      grind
      have hgrid {v κ} (L : FinPlace.ScaledModel v κ) δ :
        (P.grid g n).cost L (δ ·.1) = ∑ s, (P.stretch (P.factor g s)).cost L δ
      have auxLemma F j :
        (P.grid g n).band F j =
          (P.stretch (P.factor g (Cone.Env.Mux.line F.1 (j, F.2)))).base F.1
      ext <;>
        simp [Cone.Env.Mux.band, Nat.bandAt, Cone.Env.Mux.grid, Cone.Env.Mux.stretch,
          hline _ _ j, mul_assoc]
      apply rfl.sum_congr
      intro s _
      simp [Cone.Env.Mux.cost]
      congr 2
      conv_rhs => simp [Cone.Env.Mux.read, Cone.Env.Mux.slot, Cone.Env.Mux.band]
      refine
        congrArg (_ ⊔ ·) <|
          le_antisymm (Finset.sup_le fun F _ => Finset.sup_le fun j _ => ?_) <|
            Finset.sup_le fun i _ => ?_
      split
      subst s
      rw [Cone.Env.Mux.slot, auxLemma]
      exact le_rfl.le_sup_of_le (Finset.mem_univ F.1)
      simp
      obtain ⟨⟨j, f⟩, rfl⟩ := Cone.Env.Mux.line i |>.surjective s
      refine
        Finset.le_sup_of_le (Finset.mem_univ <| .mk i f) <| Finset.le_sup_of_le
            (Finset.mem_univ j) ?_
      rw [ite_eq_left <| by rfl, Cone.Env.Mux.slot, auxLemma]
      rfl
      have h0 {v κ} (L : FinPlace.ScaledModel v κ) := hgrid L 0
      simp only [Pi.zero_apply, Pi.zero_def.symm] at h0
      have :=
        Z.sheet (P.grid ..) hs v₀ (m.win _ hc ·.1) hk |>.trans <|
          add_le_add
            (sub_le_sub
              (by
                refine hgrid _ (P.discount κ) |>.trans_le <| Finset.sum_le_sum fun s _ => ?_
                rw [WindowPrice.Pool.stretch ..]
                let := Z.poolFrozen v₀ (P.factor g s)
                refine mul_le_mul_of_nonneg_left ?_ (P.factor g s).property.le
                rw [← Ultrafilter.Asymptotic.const_le (u := this.U), Cone.Env.Mux.cost_eq,
                  Fintype.sum_unique, this.const_testPrice]
                apply LE.le.cost_mono
                rw [← Cone.Env.Test.scale_one <| t.discount κ, m.read]
                conv_lhs => arg 1; rw [P.solo_scale_one.symm]
                conv_lhs => simp [Cone.Env.Mux.read, Cone.Env.Mux.slot, Cone.Env.Mux.band]
                simp only [Cone.Env.Mux.windows, Cone.Env.Test.read_sum, Cone.Env.Test.read_win,
                  one_mul]
                refine
                  le_rfl.sup_le_sup
                    (Finset.sup_mono_fun fun i _ =>
                      Cone.Env.Win.read_mono_top this _ fun r hr => ?_)
                rw [Cone.Env.Win.slope_zero, zero_div, add_zero, Cone.Env.Mux.discount, neg_mul,
                  neg_div, mul_div_assoc]
                refine sub_le_sub le_rfl (?_ : _ ≤ κ * ((P.win i).tau / r))
                gcongr
                exact P.win i |>.nonneg
                exact (P.base i).mem_pos hr
                exact hr.2.le :
                _ ≤
                  ∑ s,
                    (P.factor ..).val *
                      RingHom.System.Zoom.poolFrozen.infer3.testPrice.cost (t.discount κ))
              le_rfl)
            le_rfl
      simp only [h0, WindowPrice.Pool.stretch.infer1, WindowPrice.Pool.stretch_v.infer1, m.cost₀,
        Mean.sum, Mean.mul, sub_le_iff_le_add'.symm] at this
      convert this using 1
      · simp only [RingHom.System.Zoom.poolGap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 2
        all_goals
          rw [Finset.sum_comm]
          simp [mul_left_comm, RingHom.System.Zoom.poolThermal, Mean.testPriceMean,
            Cone.Env.Mux.factor]
      rw [mul_left_comm]
      congr 1
      rw [Cone.Env.Mux.fee, Fintype.sum_sigma, Cone.Env.Mux.gridFee, Finset.mul_sum]
      congr with i
      rw [← Cone.Env.Mux.line i |>.sum_comp _, Fintype.sum_prod_type_right, Finset.sum_mul]
      congr with f
      erw [rfl.sum_congr fun j _ => hline i f j]
      rw [Finset.mul_sum.infer3.symm, mul_assoc,
        mul_div_cancel₀ _ (by have := Band.sensorRatio_pos (P.base i); positivity)]
      simp [Cone.Env.Mux.grid, Cone.Env.Mux.stretch, Cone.Env.Mux.weight, div_eq_mul_inv]
      ring
    unfold RingHom.System.Zoom.poolGap at this
    simpa [RingHom.System.Zoom.poolFrame, hk, Mean.testPriceMean, Mean.sub, Mean.sum,
      Mean.mul] using this
    unfold Cone.Env.Test.Literal at hl
    push Not at hl
    let ⟨a, ⟨d, hm, hbad⟩⟩ := hl
    let ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.singleton_add.infer2.symm, add_comm] at ht'
    change t = t' + Real.testTap .. at ht'
    subst t
    by_cases ha : a.m = 0
    · refine
        F.ok_limit _ (fun n => t' + d.testTap { a with m := n + 1 }) (fun _ => ih _ ?_ _ rfl) 0
          ?_ ?_ ?_ ?_ ?_
      simp [← he, WindowPrice.fuel_run, Cone.Env.Cmd.windowPriceWeight, ha]
      all_goals try simp
      refine @fun b _ _ hb δ g _ =>
        tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
      let ⟨y, hxy, hy⟩ := hx.exists_between
      let := g * d
      let ⟨s, hs, hu⟩ := a.typed.mask_ub_any this _ (sub_pos.mpr hy)
      filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hs.eventually_injOn_modO] with n
        hn
      refine
        hxy.trans_le
          (sub_le_sub_iff_left
            (b.cost (Cone.Env.Test.scale g (Cone.Env.Test.discount δ t') + this.testTap a))
            ?_)
      refine
        sub_le_iff_le_add'.mpr
          (hb.le (.cost _) (.add (.cost _) (.const _)) fun L => L.testPrice_le_of_ub ?_)
      simp [Cone.Env.Tap.read, ha, Ultrafilter.Series.Read.tapMod_exact, Beal.Cut.tapMod_ne_zero]
      exact
        (hu (fun _ => (n + 1).modO.toAddMonoidHom) (.of_forall hn) fun _ =>
              Nat.modO.infer1 |>.toAddMonoidHom).sup_left
          _
      refine
        .of_forall fun n =>
          hx.lt_of_le_of_lt (hb.le (.cost _) (.cost _) fun L => L.testPrice_le ?_)
      simp only [Cone.Env.Test.read_add, Cone.Env.Test.read_tap, Cone.Env.Tap.read, ha]
      apply sup_le_sup_left
      intro W x
      simp [a.typed.sees_tapMod]
      exact fun a h => .intro a <| h.dvd dvd_zero.infer1
    have : NeZero a.m := .mk ha
    have aux :
      ∃ J' T, J'.Bisect a.cut.J T ∧ J' ≤ a.cut.I ∧ a.cut.I.gaps J' < a.cut.I.gaps a.cut.J
    let ⟨hl, hu⟩ := Cone.Sector.le_iff.mp a.cut.le
    rcases hl.eq_or_lt with he | hlt
    have hlt := hu.lt_of_ne fun h => hbad ⟨ha, Cone.Sector.ext he.symm h⟩
    let ⟨T, ht⟩ := he.split_of_left hlt
    use a.cut.I, T, .inl ht
    simp [Cone.Sector.gaps, hlt.ne]
    let : Cone.Sector := .mk a.cut.I.lo a.cut.J.hi <| hlt.trans a.cut.J.lt
    let ⟨T, ht⟩ := hlt.split_of_right (I := this) rfl
    use this, T, .inr ht, Cone.Sector.le_iff.mpr <| .intro le_rfl hu
    simp [this, Cone.Sector.gaps, hlt.ne']
    let ⟨J', T, ⟨s, hi, hg⟩⟩ := aux
    classical
    · refine
        (((((F.ok_limit _
                    (fun _ =>
                      Cone.Env.Test.pull Cone.Env.local_fst t' + d.testTap (a.grow s hi))
                    fun _ => ih _ ?_ _ rfl)
                  (T.mass * Max.max d 0 * Real.log (Nat.card (Nat.ModO K a.m))))
                ?_)
              ?_)
            ?_)
          ?_ ?_
      simpa [← he, WindowPrice.fuel_run, Cone.Env.Cmd.windowPriceWeight, WindowPrice.fuel_pull,
        Cone.Env.Tap.grow]
      all_goals try simp [WindowPrice.all_pull, WindowPrice.fee_left]
      intro b _ _ hb δ g hg
      have hp (t : Cone.Env.Test K A) :
        (t.scale g).pull (Cone.Env.local_fst (B := Cone.Sector.atom T (Nat.ModO K a.m))) =
          (t.pull Cone.Env.local_fst).scale g
      induction t using Cone.Env.Test.induct <;> simp_all
      simp [WindowPrice.discount_pull, ← hp]
      rw [← mul_assoc g, mul_left_comm g, mul_max_of_nonneg _ _ hg.le, MulZeroClass.mul_zero]
      generalize g * d = h
      exact hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => by
        rw [Ultrafilter.Asymptotic.const_inj.symm, map_add, L.const_testPrice,
          L.const_testPrice]
        simp [Cone.Env.Test.read_pull]
        rcases le_total h 0 with hh | hh
        simpa [Cone.Env.Tap.read_bot _ _ hh, hh] using
          Ultrafilter.Series.Read.cost_left.infer2
        simp [hh.max_eq_left, Cone.Env.Tap.read, Cone.Env.Tap.grow, Beal.Cut.tapMod_ne_zero,
          Nat.ModO.modO_surjective.infer1 |>.choose_spec]
        let m U : Cone.Sector.Probe L.series a.cut.I fun _ => Nat.ModO K a.m :=
          Plane.probeMask U <| Real.coneUp h
        have hl := s.left_le.trans hi
        have hr := s.right_le.trans hi
        let := m J'
        have hon {U} hu : this.res U = Plane.probeTap ..
        erw [← LE.le.res_res _ hi hu, hi.res_focus _ _, LE.le.res_tap _ hu]
        have hle : m a.cut.J ≤ this :=
          (LE.le.focus_le_iff hl <|
                hi.focus_tap.infer1.ge.trans
                  (hi.focus_mono (Cone.Sector.Probe.tap_mono fun _ => by simp [hh]))).mpr
            (hon s.left_le).ge
        have len {U} (hu : U ≤ a.cut.I) :=
          LE.le.cap_focus
            (Plane.probeTap (Real.coneUp h) :
              Cone.Sector.Probe L.series U fun _ => Nat.ModO K a.m)
            0 hu
        simp [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const] at len
        have :
          this.defect .. =
            L.U.asymptoticConst (T.mass * h * Real.log (Nat.card (Nat.ModO K a.m)))
        erw [LE.le.probeDefect_of_ge hle, len hi, len hl,
          s.elim (·.mass) fun h => h.mass.trans <| add_comm.infer2, map_sub.infer3.symm]
        ring
        rw [this.symm]
        apply
          LE.le.windowPriceFresh _ a.typed.post.infer1 hr hle <|
            Cone.Sector.Probe.res_focus_apart _ _ hl hr s.apart
        rw [this, hon s.right_le,
          LE.le.probeDefect_of_ge <| Cone.Sector.Probe.tap_mono <| by simp [hh]]
        simp [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const]
