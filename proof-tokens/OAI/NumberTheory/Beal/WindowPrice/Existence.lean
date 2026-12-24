import OAI.NumberTheory.Beal.WindowProtocol.Main
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section

variable {«K» } [Field «K»]
/-! ## Averaging prices and transferring affine bounds -/

section
variable {ι } («p» : Mean ι) (b : ι → WindowPrice.TestPrice «K»)
def _root_.Mean.testPriceMean : WindowPrice.TestPrice «K» where
  cost t := «p» ν i b i |>.cost t

variable [pr : Profiles] [NumberField «K»] {v κ } {b}
variable (h : Q i V b i At v κ)
def _root_.Cone.Env.Test.cost_bdd {«X» } [Finite «X»] [Nonempty «X»] {A :
    Cone.Env «X»} (t : A.Test «K») :
    Function.Bdd ν i b i |>.cost t := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply Function.Bdd.of_interval  ν i h i |>.cost_nonneg t
  intro i
  simpa  [h i |>.cost_zero] using
    h i |>.cost_le_of_ub (t := t)  (t' := 0)
      ν L by tauto

def _root_.Mean.mean_transfer : V p.testPriceMean b Transfer b := by
  have aux {f} (hf : Function.Aff f) : f F p.testPriceMean b = «p» J w f b ∧ Function.Bdd J w f b
  induction hf <;> simp_all [Mean.add, Mean.mul, Real.bddConst]
  exact mk rfl Cone.Env.Test.cost_bdd h _
  rename_i a b
  exact a.2.add b.2
  rename_i a
  exact a.2.smul _
  refine ⟨names hf hg he J⟩
  obtain _ := aux hf
  obtain _ := aux hg
  grind [p.mono]

include h in
def _root_.WindowPrice.TestPrice.mean_at := V p.mean_transfer h trans h
end

section
variable [NumberField «K»] {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
  {e : «K» →+* «F»} {«S» : e.System} («Z» : «S».Zoom)
  (v₀) {κ : ℝ}
/-- Cold lab at given scale. -/
def _root_.RingHom.System.Zoom.poolFrozen (g : WindowPrice.Factor)  := Z.coldLab v₀ |>.scale g.val
    g.property

/-- Thermal lab at given scale. -/
def _root_.RingHom.System.Zoom.scaledWarm v hk  (g : WindowPrice.Factor) (z : Z.Z v κ)  :=
  Z.thermalLab hk z |>.scale g.val g.property

/-- Thermal bill at given scale. -/
def _root_.RingHom.System.Zoom.poolThermal v  (hk : OVal κ) g   :=
  Mean.testPriceMean Res Z.mean (RingHom.System.Zoom.scaledWarm «Z» v hk g · |>.testPrice)

section
variable [pr : Profiles]
def _root_.RingHom.System.Zoom.poolFrame : WindowPrice.Frame «K» := by
  use WindowPrice.factorMean.testPriceMean (RingHom.System.Zoom.poolFrozen «Z» v₀ · |>.testPrice),
      μ v «k» if hk : OVal
      «k» then
    WindowPrice.factorMean.testPriceMean G «Z».poolThermal v hk else V Z.coldLab v testPrice, v₀,
        WindowPrice.Factor,
        «Z».poolFrozen v₀,
          Mean.mean_transfer _ k FinPlace.ScaledModel.testPrice_at _
  intro v «k» hk
  exact dite_eq_left hk ▸ WindowPrice.TestPrice.mean_at _ k WindowPrice.TestPrice.mean_at _ k
      FinPlace.ScaledModel.testPrice_at _

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} (t : A.Test «K»)
/-- product formula gap for a test, before fee. -/
def _root_.RingHom.System.Zoom.poolGap s (hk : OVal κ) g   :=
  (∑ v ∈  s, v.place.weight * ((«Z».poolFrozen v₀ g).testPrice.cost t - («Z».poolThermal v hk
      g).cost
      t))
    - C w («Z».poolFrozen v₀ g).testPrice.cost t.discount κ F («Z».poolFrozen v₀ g).testPrice.cost t

end

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
  {D} [Fintype D] («P» : A.Mux «K» Unit D 1)
  [Cone.Costs] [Bose] [Profiles] (hs : S.Valid)
/-! ## Single-scale properties -/

lemma _root_.WindowPrice.Pool.stretch g δ :
    V P.stretch g cost F Z.coldLab v₀ δ =
      g.val * P.cost G «Z».poolFrozen v₀ g δ := by
  rw [RingHom.System.Zoom.poolFrozen, «P».covary e _ S.arena rfl ν «k» S.generic_lab _,
      g.property.ne'.mul_inv_cancel_left₀]
  rfl

lemma _root_.WindowPrice.Pool.stretch_v g v hk (z : Z.Z v κ) :
    V P.stretch g cost G Z.thermalLab hk z 0 =
      g.val * P.cost («Z».scaledWarm v hk g z) 0 := by
  rw [RingHom.System.Zoom.scaledWarm, «P».covary e _ S.arena rfl ν «k» S.generic_lab _,
      g.property.ne'.mul_inv_cancel_left₀]
  rfl

include hs
variable {t} (m : P.Match t)
include m

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

variable [UnivBose] [Degree.PenaltyTheory]

/- Apply the scale-by-scale criterion to each literal test. -/
end

set_option maxHeartbeats 400000 in
theorem _root_.WindowPrice.from_inputs [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    [Bose] (g : Gauss.Existence) «K» [Field «K»] [NumberField «K»] : Nonempty <|
        WindowPrice.System «K» :=
        by
  have := Algebra.IsAlgebraic.trans ℚ «K» <| AlgebraicClosure «K»
  let mk «S» hs := g <| Algebra.algebraMap «K» <| AlgebraicClosure «K»
  obtain ⟨«Z»⟩ := «S».exists_zoom
  let v₀ : Nat.PPlace «K» 2 := Classical.ofNonempty
  let «F» := «Z».poolFrame v₀
  suffices h : ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} (t : Cone.Env.Test «K» A),
      F.OK t by
    exact ⟨F.C, F.W, F.v₀, F.ice.trans (ν i Eq.transfer_of_eq (mk _ h _ |>.same i) rfl), F.warm, μ
        hg t h t |>.hom
        hg, fun v _ hk _ => h _ |>.dom v hk, names hk _ _ h _ |>.pf hk⟩
  intro «X» _ _ A t
  induction he : WindowPrice.fuel t using Nat.strong_induction_on generalizing «X» with
  | _ n ih =>
    by_cases hl : t.Literal
    unfold «F»
    have hmatch : E D ∃ (_ : Fintype D) («P» : Cone.Env.Mux «K» A Unit D 1), P.Match t
    · clear he
      induction t using Cone.Env.Test.induct2
      use Empty, inferInstance, Empty.elim.muxSolo 0 Empty.elim Empty.elim
      constructor <;> simp [Cone.Env.Mux.windows, Function.muxSolo]
      rename_i a h
      let mk hm hj := hl a h <| by tauto
      have : NeZero a.m := .«mk» hm
      use Empty, inferInstance,
          Empty.elim.muxSolo G Function.tapListAsk J w a.m.modO a.x h Empty.elim Empty.elim
      constructor <;> simp [Cone.Env.Mux.windows, Function.muxSolo, Cone.Env.Tap.read,
          Beal.Cut.tapMod_ne_zero, hj]
      exact k k Filter.Eventually.probeRead_tap (.of_forall k a.typed.post _) _
      rename_i «w» «B» h
      use Unit, inferInstance, Function.muxSolo 0 «w» «B» h
      constructor <;> simp [Cone.Env.Mux.windows, Function.muxSolo]
      rename_i ih ih'
      let mk D receipt _ «P» hP := ih <| by grind [Cone.Env.Test.Literal]
      let mk D' receipt _ «Q» hQ := ih' <| by grind [Cone.Env.Test.Literal]
      let «R» := Function.muxSolo (P.tap () + Q.tap ()) G Sum.elim P.win Q.win
        G Sum.elim P.base Q.base
        <| Sum.elim J F P.top 0 J F Q.top 0
      use D ⊕ D', inferInstance, «R»
      constructor
      intro «p» hp
      let mk hp hq := Res Cone.Env.Test.all_add hp
      exact Sum.rec G hP.win «p» hp <| hQ.win «p» hq
      rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
      rfl
      intros
      simp [Cone.Env.Mux.windows, Function.muxSolo, «R»,hP.read,hQ.read]
      exact sup_sup_sup_comm ..
    let mk D receipt _ «P» m := hmatch
    let hb := ν g RingHom.System.Zoom.poolFrozen «Z» v₀ g |>.testPrice_at
    constructor
    intro g ht
    have hsame (g : WindowPrice.Factor) : («Z».poolFrozen v₀ g).testPrice.cost t = (Z.coldLab
        v₀).testPrice.cost t
    apply g.property.ne'.mul_left_cancel₀
    rw [← m.cost₀, ← m.cost₀, ← WindowPrice.Pool.stretch .., Cone.Env.Mux.stretch,
        P.solo_scale_empty <| m.win _ ht]
    exact Z.homogeneous «P» hs v₀ g.property
    simp [RingHom.System.Zoom.poolFrame, Mean.testPriceMean, hsame]
    exact hsame g
    intro a ha
    simp [RingHom.System.Zoom.poolFrame, Mean.testPriceMean, ← Mean.mul]
    congr with g
    apply g.property.ne'.mul_left_cancel₀
    rw [← m.scaled, ← m.cost₀, mul_left_comm .., ← WindowPrice.Pool.stretch .., ←
        WindowPrice.Pool.stretch .., Cone.Env.Mux.stretch,
      P.solo_scale_comm]
    apply Z.homogeneous <;> assumption
    intro v _ hk ht
    simp [RingHom.System.Zoom.poolFrame, hk, Mean.testPriceMean]
    apply WindowPrice.factorMean.mono F t.cost_bdd (k WindowPrice.TestPrice.mean_at _ k
        FinPlace.ScaledModel.testPrice_at
        _) F t.cost_bdd hb
    intro g
    refine Z.mean .. |>.le_const (t.cost_bdd k FinPlace.ScaledModel.testPrice_at _) ν z J
    rw [← m.cost₀, ← m.cost₀, ← g.property.mul_le_mul_iff_right₀, ← WindowPrice.Pool.stretch .., ←
        WindowPrice.Pool.stretch_v ..]
    have : Function.Tracks .. := μ _ hε Filter.Eventually.mono («Z».melt F P.stretch g hs v₀ v hk
        0
        hε) μ _ h h z
    simp [Cone.Env.Mux.dues, Cone.Env.Mux.stretch, (m.win _ ht · |>.1)] at this
    exact this.le (by
        simpa [Cone.Env.Mux.correction] using! «Z».ice _ hs v₀ 0 0) ν «T» sub_le_sub
            (Ultrafilter.Asymptotic.monotone_mk
        ν j sub_nonneg.mp <| P hs.nonneg F
        hk.div_pos w Nat.cast_pos.mpr «Z».b_pos j _) le_rfl
    intro κ hk «V» hc
    rw [← sub_le_iff_le_add']
    have : WindowPrice.factorMean (RingHom.System.Zoom.poolGap «Z» v₀ t «V» hk) ≤ κ * t.fee
    classical
    apply ge_of_tendsto' <| Cone.Env.Mux.limit_gridFee «P» m |>.const_mul κ
    intro n
    rw [← sub_nonneg, ← WindowPrice.factorMean.const M κ F P.gridFee n, ← Mean.sub]
    refine WindowPrice.exists_targets.choose_spec _ ⟨(Real.bddConst _).sub ((Finset.bddSum «V» _
        Local v V V
        t.cost_bdd hb sub F t.cost_bdd (k WindowPrice.TestPrice.mean_at _ k
            FinPlace.ScaledModel.testPrice_at _) smul
        v.place.weight).sub ((Cone.Env.Test.cost_bdd hb _).sub (t.cost_bdd hb))), n.WindowProtocol
            D,
            inferInstance, inferInstance, «P».ratioProd, ν g J⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_nonneg]
      have hline i f (j : Fin u n) :
        G P.factor g G Cone.Env.Mux.line i (j, f) =
          G P.factor g G Cone.Env.Mux.line i (0, f) * Band.ratio F P.base i ^ j.val
      simp [Cone.Env.Mux.factor, Cone.Env.Mux.ratioProd, Fintype.prod_eq_mul_prod_subtype_ne _ i,
          Cone.Env.Mux.line]
      grind
      have hgrid {v κ} (L : FinPlace.ScaledModel v κ) δ :
        X P.grid g n cost L (δ ·.1) =
          S s V P.stretch G P.factor g s cost L δ
      have auxLemma «F» j : X P.grid g n band «F» j = V P.stretch G P.factor g G Cone.Env.Mux.line
          «F».1 (j,
          «F».2)
          base «F».1
      ext <;> simp [Cone.Env.Mux.band, Nat.bandAt, Cone.Env.Mux.grid, Cone.Env.Mux.stretch, P hline
          j, mul_assoc]
      apply rfl.sum_congr
      intro s _
      simp [Cone.Env.Mux.cost]
      congr 2
      conv_rhs => simp [Cone.Env.Mux.read, Cone.Env.Mux.slot, Cone.Env.Mux.band]
      refine congrArg (_ ⊔ ·) <| le_antisymm (Finset.sup_le Local «F» Finset.sup_le Local j J)
          <| Finset.sup_le Local i J
      split
      subst s
      rw [Cone.Env.Mux.slot, auxLemma]
      exact le_rfl.le_sup_of_le F Finset.mem_univ «F».1
      simp
      obtain ⟨⟨j,f⟩, rfl⟩ := Cone.Env.Mux.line i |>.surjective s
      refine Finset.le_sup_of_le (Finset.mem_univ mk i f)
        <| Finset.le_sup_of_le F Finset.mem_univ j J
      rw [ite_eq_left <| by rfl, Cone.Env.Mux.slot, auxLemma]
      rfl
      have h0 {v κ} (L : FinPlace.ScaledModel v κ) := hgrid L 0
      simp only [Pi.zero_apply, ← Pi.zero_def] at h0
      have := Z.sheet Res P.grid hs v₀  (m.win _ hc ·.1) hk |>.trans
        <| add_le_add G sub_le_sub (by
        refine hgrid _ F P.discount κ |>.trans_le <| Finset.sum_le_sum Local s J
        rw [WindowPrice.Pool.stretch ..]
        let L := «Z».poolFrozen v₀ G P.factor g s
        refine mul_le_mul_of_nonneg_left J (P.factor g s).property.le
        simp [Cone.Env.Mux.cost]
        suffices le : (P.read ..).cost ≤
              L.U.asymptoticConst _ by
          rwa [← Ultrafilter.Asymptotic.const_le , LE.le.const_st_of_nonneg F
              Ultrafilter.Series.Read.cost_nonneg _
              le]
        rw [L.const_testPrice]
        apply LE.le.cost_mono
        rw [← Cone.Env.Test.scale_one <| t.discount κ, m.read]
        conv_lhs => arg 1; rw [← «P».solo_scale_one]
        conv_lhs => simp [Cone.Env.Mux.read, Cone.Env.Mux.slot, Cone.Env.Mux.band]
        simp only [  Cone.Env.Mux.windows, Cone.Env.Test.read_sum, Cone.Env.Test.read_win, one_mul,
            Cone.Env.Mux.base_scale,
            Band.scale_one, Cone.Env.Mux.scale]
        refine le_rfl.sup_le_sup F Finset.sup_mono_fun Local i Cone.Env.Win.read_mono_top L _ μ r
            hr J
        rw [Cone.Env.Win.slope_zero, zero_div, add_zero, Cone.Env.Mux.discount, neg_mul, neg_div,
            mul_div_assoc]
        apply sub_le_sub le_rfl
        gcongr
        exact P.win i |>.nonneg
        exact V P.base i mem_pos hr
        exact hr.2.le : _ ≤
          S s (P.factor ..).val *
            (RingHom.System.Zoom.poolFrozen «Z» v₀ G P.factor g s).testPrice.cost F t.discount κ)
                le_rfl
                le_rfl
      simp only [h0, WindowPrice.Pool.stretch .., WindowPrice.Pool.stretch_v .., m.cost₀, Mean.sum,
          Mean.mul] at this
      rw [← sub_le_iff_le_add'] at this
      convert this using 1
      · simp only [RingHom.System.Zoom.poolGap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 2
        all_goals rw [Finset.sum_comm]; simp  [mul_left_comm, RingHom.System.Zoom.poolThermal,
            Mean.testPriceMean, Cone.Env.Mux.factor]
      rw [mul_left_comm]
      congr 1
      rw [Cone.Env.Mux.fee, Fintype.sum_sigma, Cone.Env.Mux.gridFee, Finset.mul_sum]
      congr with i
      rw [← Cone.Env.Mux.line i |>.sum_comp _, Fintype.sum_prod_type_right,
        Finset.sum_mul]
      congr with f
      erw [rfl.sum_congr Local j hline i f j]
      rw [ ← Finset.mul_sum, mul_assoc,
        mul_div_cancel₀ _ (by have := Band.sensorRatio_pos F P.base i; positivity)]
      simp [Cone.Env.Mux.grid, Cone.Env.Mux.stretch, Cone.Env.Mux.weight, div_eq_mul_inv]
      ring
    unfold RingHom.System.Zoom.poolGap at this
    simpa [RingHom.System.Zoom.poolFrame, hk, Mean.testPriceMean, Mean.sub, Mean.sum, Mean.mul]
        using this
    unfold Cone.Env.Test.Literal at hl
    push Not at hl
    let mk a receipt d hm hbad := hl
    let mk t' ht' := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    change t = t' + Real.testTap .. at ht'
    subst t
    by_cases ha : a.m = 0
    · refine F.ok_limit _ (ν n t' + d.testTap {a with m := u n}) (k ih _ J _ rfl) 0 J J J J J
      simp [← he, WindowPrice.fuel_run, Cone.Env.Cmd.windowPriceWeight, ha]
      all_goals try simp
      intro b _ _ hb δ g _
      refine tendsto_order.2 ⟨μ x hx J, μ x hx J⟩
      let receipt y hxy hy := hx.exists_between
      let := g * d
      let receipt s hs hu := a.typed.mask_ub_any this _ F sub_pos.mpr hy
      filter_upwards [V Filter.tendsto_add_atTop_nat 1 eventually hs.eventually_injOn_modO] with n
          hn
      refine hxy.trans_le G sub_le_sub_iff_left F b.cost B w F Cone.Env.Test.scale g F
          Cone.Env.Test.discount δ t' F
          this.testTap a J
      refine sub_le_iff_le_add'.mpr <| hb.le F .cost _ G .add F .cost _ F .const _
        ν L L.testPrice_le_of_ub J
      simp [Cone.Env.Tap.read, ha, Ultrafilter.Series.Read.tapMod_exact, Beal.Cut.tapMod_ne_zero]
      exact hu (k (u n).modO.toAddMonoidHom) F .of_forall hn (k Nat.modO _ |>.toAddMonoidHom)
          |>.sup_left _
      refine .of_forall ν n hx.lt_of_le_of_lt W hb.le F .cost _ F .cost _ ν L L.testPrice_le J
      simp only [Cone.Env.Test.read_add, Cone.Env.Test.read_tap, Cone.Env.Tap.read, ha]
      apply sup_le_sup_left
      intro «W» x
      simp [a.typed.sees_tapMod]
      exact μ a h mk a h.dvd F dvd_zero _
    have : NeZero a.m := .«mk» ha
    have aux : ∃ J' «T», J'.Bisect a.cut.J «T» ∧ J' ≤ a.cut.I ∧ a.cut.I.gaps J' < a.cut.I.gaps
        a.cut.J
    let mk hl hu := Cone.Sector.le_iff.mp a.cut.le
    rcases hl.eq_or_lt with he | hlt
    have hlt := hu.lt_of_ne (ν h hbad mk ha G Cone.Sector.ext he.symm h)
    let mk «T» ht := he.split_of_left hlt
    use a.cut.I, «T», .inl ht
    simp [Cone.Sector.gaps,  hlt.ne]
    let : Cone.Sector := .«mk» a.cut.I.lo a.cut.J.hi <| hlt.trans a.cut.J.lt
    let mk «T» ht := hlt.split_of_right (I := this) rfl
    use this, «T», .inr ht, Cone.Sector.le_iff.mpr mk le_rfl hu
    simp [this, Cone.Sector.gaps, hlt.ne']
    let receipt J' «T» receipt s hi hg := aux
    open Classical in
    · refine F.ok_limit _ (k (Cone.Env.Test.pull Cone.Env.local_fst t' + d.testTap G a.grow s hi))
        (k ih _ J _
          rfl) (T.mass * Max.max d 0 * Real.log F Nat.card G Nat.ModO «K» a.m) J J J J J
      simpa [← he, WindowPrice.fuel_run, Cone.Env.Cmd.windowPriceWeight, WindowPrice.fuel_pull,
          Cone.Env.Tap.grow]
      all_goals try simp [WindowPrice.all_pull, WindowPrice.fee_left]
      intro b _ _ hb δ g hg
      have hp (t : Cone.Env.Test «K» A) : (t.scale g).pull (Cone.Env.local_fst («B» :=
          Cone.Sector.atom «T» (Nat.ModO «K»
          a.m))) = (t.pull Cone.Env.local_fst).scale g
      induction t using Cone.Env.Test.induct <;> simp_all
      simp [Cone.Env.Cmd.discount, WindowPrice.discount_pull, ← hp]
      rw [← mul_assoc g, mul_left_comm g, P mul_max_of_nonneg hg.le, MulZeroClass.mul_zero]
      generalize g*d = h
      apply hb.eq F .cost _ <| .add F .cost _ <| .const _
      intro L
      rw [← Ultrafilter.Asymptotic.const_inj , map_add, L.const_testPrice, L.const_testPrice]
      simp [Cone.Env.Test.read_pull]
      rcases le_total h 0 with hh|hh
      rw [P Cone.Env.Tap.read_bot hh, P Cone.Env.Tap.read_bot hh]
      simpa [hh] using Ultrafilter.Series.Read.cost_left ..
      simp [hh.max_eq_left, Cone.Env.Tap.read, Cone.Env.Tap.grow, Beal.Cut.tapMod_ne_zero,
          Nat.ModO.modO_surjective _
          |>.choose_spec]
      let m U : Cone.Sector.Probe L.series a.cut.I k (Nat.ModO «K»
          a.m) := Plane.probeMask U 0 <| Real.coneUp h
      have hl := s.left_le.trans hi
      have hr := s.right_le.trans hi
      let := m J'
      have hon {U } hu  : this.res U = Plane.probeTap ..
      erw [← LE.le.res_res _ hi hu, P hi.res_focus, LE.le.res_tap _ hu]
      have hle : m a.cut.J ≤ this :=
        (LE.le.focus_le_iff hl <| (hi.focus_tap _).ge.trans w hi.focus_mono
            Cone.Sector.Probe.tap_mono k
            by simp [hh]).mpr
          V hon s.left_le ge
      have len {U} (hu : U ≤ a.cut.I) := LE.le.cap_focus (Plane.probeTap <|
          Real.coneUp h : Cone.Sector.Probe L.series U k (Nat.ModO «K» a.m)) 0 hu
      simp [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const] at len
      have : this.defect .. =
          L.U.asymptoticConst M M T.mass h w Real.log Nat.card (Nat.ModO «K» a.m)
      erw [LE.le.probeDefect_of_ge hle, len hi, len hl, s.elim (·.mass) ν h h.mass.trans <|
        add_comm .., ← map_sub]
      ring
      rw [← this]
      apply LE.le.windowPriceFresh _ F a.typed.post _ hr hle <| P Cone.Sector.Probe.res_focus_apart
          hl hr s.apart
      rw [this, hon s.right_le, LE.le.probeDefect_of_ge <| Cone.Sector.Probe.tap_mono <| by
          simp [hh]]
      simp [Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const]
