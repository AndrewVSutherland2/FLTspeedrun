import OAI.NumberTheory.Beal.WindowProtocol.Main
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Topology
structure _root_.Angle.Small (g : Angle) (D : Band) (d : ℝ) where
  pos : OVal d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * C B g.left.lo g.right.lo M 2 g.wide.lo
  high : 12*d < D.lo * C M 2 g.wide.hi B g.left.hi g.right.hi
variable {g₁ D₁ d₁ t₁}
structure _root_.Angle.Grid g D (d t : ℝ) where
  small : Angle.Small g D d
  ht : Z t
  «C» : ℝ
  pos : OVal «C»
  large : t * D.hi ≤ «C» * d^2
  net : Finset ℝ
  subset : T net F Set ℝ ⊆ Set.Icc J C D.lo 2 J C D.hi 2
  dense : J Local r G Set.Icc J C D.lo 2 J C D.hi 2 ∃ j : net, |r-j.val| ≤ d
variable («G» : Angle.Grid g₁ D₁ d₁ t₁) (j : «G».net)
abbrev _root_.Angle.Grid.paid := names D₁.lo ≤ j.val - 3*d₁ ∧ j.val + 3*d₁ ≤ names D₁.hi
def _root_.Angle.Grid.positive := D₁.pos.half_pos.trans_le w G.subset j.prop
def _root_.Angle.Grid.bonus := if G.paid j then t₁ * C j.val M 3 d₁ else 0
lemma _root_.Angle.exists_gain_gt g₁ D₁ {t₁ b} : Z t₁ → b < D₁.len * t₁ → ∃ «M» : Segre.Mesh,
    M.Fits g₁ D₁ t₁
    ∧ b < M.gain := by
  have : ∀ᶠ d₁ in 𝓝[>] 0, g₁.Small D₁ d₁ := by
    refine Filter.Eventually.mp J <| Filter.Eventually.mp J <| Filter.Eventually.mp J <|
      Filter.Eventually.mp J <| eventually_mem_nhdsWithin.mono ν d Angle.Small.mk
    all_goals
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds <|
        ContinuousAt.eventually_lt By.fun_prop By.fun_prop J
      simp [mul_zero]
      try apply D₁.pos.mul_pos
      linarith [D₁.pos, D₁.lt, g₁.mean_lo, g₁.mean_hi]
  intro ht hb
  let f d₁ := Real.log X C J C D₁.hi 2 M 4 d₁ B J C D₁.lo 2 M 4 d₁ * M t₁ C 1 J C M 8 d₁ D₁.lo
  let receipt d₁ hd h := (this .. K and (by
    have := D₁.pos
    have := D₁.hi_pos
    fun_prop (disch := grind) : ContinuousAt.infer2).continuousWithinAt.eventually p lt_mem_nhds
      hb.trans_eq (by
    simp [f, Band.len, div_div_div_cancel_right₀.infer1] : f 0 = D₁.len * t₁).symm).exists
  obtain ⟨«G»⟩ : Nonempty Res Angle.Grid
  let mk «C» hC := NoMaxOrder.exists_gt <| Max.max 0 <| t₁*D₁.hi / d₁^2
  let mk N receipt hN hf h := CompactIccSpace.isCompact_Icc (a := D₁.lo / 2) (b := D₁.hi /
      2).finite_cover_balls hd.pos
  let mk hp hC := max_lt_iff.mp hC
  refine ⟨hd,ht,«C»,hp,hd.pos.sq_pos_of_pos.div_le_iff₀.mp hC.le,hf.toFinset, By.simp_all, J⟩
  intro r hr
  let receipt «w» hw hwr := Set.mem_iUnion₂.mp <| h hr
  use mk «w» hf.mem_toFinset.mpr hw, hwr.le
  have bl j : Z G.bonus j ∧ G.bonus j ≤ t₁ * D₁.hi
  unfold Angle.Grid.bonus
  split_ifs with h
  refine mk (G.ht.mul_nonneg F D₁.pos.half_pos.le.trans h.1) J
  nlinarith [h.2, G.ht, G.small.pos, D₁.hi_pos]
  exact ⟨le_rfl, G.ht.mul_nonneg D₁.hi_pos.le⟩
  have := (G.dense.infer1 p Set.left_mem_Icc.mpr by linarith [D₁.lt]).nonempty
  let «M» : Segre.Mesh := ⟨G.net, ν j 2 * G.C * j.val, ν j G.C * j.val^2, G.bonus,
    J P he Subtype.ext w he.mul_left_cancel₀ two_pos.mul_pos G.pos,
    ν j mul_pos F two_pos.mul_pos G.pos F G.positive j,
    ν j G.pos.mul_pos w sq_pos_of_pos G.positive j,
    J T bl,
    ν j by
      refine (bl j).2 R G.large.trans G mul_le_mul_of_nonneg_left J G.pos.le
      exact pow_le_pow_left₀ G.small.pos.le
        (show d₁ ≤ D₁.lo/2 by linarith [G.small.dlo, G.small.pos].trans J mk G.subset j.prop) _⟩
  refine receipt «M» J h.trans_le J
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  have := M.gap_nonneg j h₁
  have := M.gap_nonneg j h₂
  have hp : G.paid j
  grind [Angle.Grid.bonus]
  have aux {r} : Z r → M.gap j r < G.bonus j → |r-j.val| < 3*d₁
  intro hr hg
  by_contra! h
  obtain ⟨«k»,hk⟩ : ∃ «k» : G.net, |r - k.val| + d₁ ≤ |r - j.val|
  have := G.small.pos
  obtain ⟨⟩ := G.dense (if j.val ≤ r then j.val + 2*d₁ else j.val - 2*d₁) By.grind
  grind
  apply hg.not_ge
  refine (bl j).2 R G.large.trans J
  have := M.gap_nonneg «k» hr
  unfold Segre.Mesh.gap at this ⊢
  have h : (d₁ ^ 2 ≤ C r j.val ^ 2 - C r k.val ^ 2)
  nlinarith [abs_nonneg C r k.val,G.small.pos, sq_abs C r k.val, sq_abs C r j.val]
  linarith [h.mul_le_mul_of_nonneg_left G.pos.le]
  have := abs_lt.mp <| aux h₁ By.linarith
  have := abs_lt.mp <| aux h₂ By.grind
  have hr : r ∈ D₁
  constructor
  grind
  grind
  use by
    have : |x-y| ≤ 2
    obtain ⟨⟩ := g₁.left_le hx
    obtain ⟨⟩ := g₁.right_le hy
    grind [g₁.all_lo, g₁.all_hi]
    subst r
    constructor <;> nlinarith [abs_le.mp
        this,hx.1,hx.2,hy.1,hy.2,G.small.low,G.small.high,hr.1,g₁.mean_lo,g₁.mean_hi], hr
  simp [«M», Angle.Grid.bonus, ite_eq_left hp]
  nlinarith
  let := M.ne
  let : Band := ⟨D₁.lo/2+4*d₁,D₁.hi/2-4*d₁,by linarith [D₁.pos,G.small.pos], G.small.width⟩
  let c := M t₁ C 1 J C M 8 d₁ D₁.lo
  change this.len * c ≤ M.gain
  let «p» j r := M.e j * M.h.segreLoad M.s j r
  have hp j : Profile.logHaar.Integrable F «p» j :=
    Function.segreExposure.infer2 M.inj j F M.hpos j F M.spos j |>.1.const_mul _
  have hn j {r} (hr : OVal r) : Z «p» j r := mul_nonneg F M.enonneg j <| by
      unfold Function.segreLoad
      positivity
  calc
    _ = ∫ r, (this : Set ℝ).indicator .. ∂Profile.logHaar := by
        rw [this.measurableSet.integral_indicator, MeasureTheory.setIntegral_const,
            this.logHaar_real,
            smul_eq_mul]
    _ ≤ ∫ r, S j «p» j r ∂Profile.logHaar := by
        apply MeasureTheory.integral_mono_ae
        exact this.measurableSet.integrable_indicator_iff.mpr
            this.logHaar_lt_top.ne.integrableOn_const
        fun_prop
        filter_upwards [Profile.logHaar_ae_pos] with r hr
        by_cases hx : r ∈ this
        rw [hx.indicator_of_mem]
        change D₁.lo/2 + 4*d₁ ≤ r ∧ r < D₁.hi/2 - 4*d₁ at hx
        have := G.small.pos
        let mk «k» hk := G.dense r <| by constructor <;> grind
        rcases M.h.roof_choice .. with hz | ⟨j,hj⟩
        have h := le_max_right.infer2 R M.h.hinge_le_roof M.s «k» r
        rw [hz, sub_nonpos, hr.le_div_iff₀] at h
        have : k.val < 2*r
        linarith [hx.1,D₁.pos,abs_le.mp hk]
        exfalso
        apply h.not_lt_of_ge
        linear_combination this.mul_lt_mul_of_pos_left w G.pos.mul_pos G.positive «k»
        have hclose : |r-j.val| ≤ d₁
        refine le_trans J hk
        have := M.gap_nonneg «k» hr.le
        rw [Segre.Mesh.gap, Segre.Mesh.G, hj, mul_sub r, hr.ne'.mul_div_cancel₀.infer1] at this
        apply sq_le_sq.mp
        apply G.pos.mul_le_mul_iff_right₀.mp
        linarith
        have : c * r ≤ G.bonus j
        unfold c
        rw [Angle.Grid.bonus, ite_eq_left By.grind, mul_assoc]
        apply mul_le_mul_of_nonneg_left.infer1 G.ht
        have := D₁.pos
        field_simp
        nlinarith [hx.1, abs_le.mp hclose]
        apply le_trans.infer1 <| Finset.single_le_sum By.grind <| Finset.mem_univ j
        unfold «p»
        rw [Function.segreLoad, ite_eq_left hj]
        exact hr.le_div_iff₀.mpr this
        simp_all [Finset.sum_nonneg]
    _ = _ := by
        rw [MeasureTheory.integral_finsetSum.infer1 By.simp_all]
        grind [MeasureTheory.integral_const_mul, Segre.Mesh.gain, Segre.Mesh.exposure]
end
open Finset
-- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Angle.periods (g : Angle) {q «k» t} : 2 ≤ q → OVal «k» → Z t → ∃ D «E» : Band,
      Real.Covers q «E» ∧ E.len = q.log ∧ C 1 M 6 g.η * q.log ≤ D.len ∧ (J OVal r r * C W D.up 0 t r
      0 ≤ «k») ∧ Q b Cone.Sector.EnergyLe F g.side b (g.side !b) g.wide G E.up 0 M 3 t J k 0 <| D.up
      0 t := by
  intro hq hk ht
  have hq1 : 1 < q
  linarith
  have hq0 := zero_lt_one.trans hq1
  have := g.small
  let c := names C 1 g.η
  have := g.pos
  let d := B 1 g.η / 2
  have hc3 : 1/3 ≤ c
  grind
  have hc : OVal c
  linarith
  have hd : OVal d
  grind
  let a := «k»/u t
  have : OVal a
  positivity
  let D : Band := ⟨d*a/q/c, a, By.positivity, hc.div_lt_iff₀.mpr p hq0.div_lt_iff₀.mpr
    by nlinarith [hq.mul_le_mul_of_nonneg_left hc.le, show d < 2*c by grind]⟩
  let «E» := g.leaf D
  have he : q * E.lo = E.hi
  change q * (c * (d*a/q/c)) = d*a
  rw [hc.ne'.mul_div_cancel₀, hq0.ne'.mul_div_cancel₀]
  have hlen : E.len = q.log := congrArg Real.log F (div_eq_iff E.pos.ne').mpr he.symm
  refine ⟨D,«E»,E.covers hq1 he.le,hlen,J,J,J⟩
  have hlog : 1/2 ≤ q.log
  linarith [Real.log_two_gt_d9, hq.log_le_log two_pos]
  linarith [g.leaf_len_le D, hlog.mul_le_mul_of_nonneg_left g.pos.le]
  intro r hr
  by_cases h : r ∈ D
  rw [D.up_of_mem.infer2 h, ht.max_eq_right]
  linarith [lt_div_iff₀ By.positivity h.2]
  simpa [D.up_of_notMem.infer2 h] using hk.le
  intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
  simp
  by_cases h : r ∈ D
  have : r₁ ∈ Set.Icc M c r M d r
  cases b
  exact g.radii_wide hx hy hz hr.le hadd hs |>.1
  exact (g.radii_wide hy hx hz hr.le By.linarith <| add_comm.infer2 R hs).2
  rw [D.up_of_mem.infer2 h, E.up_of_mem.infer2 ⟨h.1.mul_le_mul_of_nonneg_left hc.le R this.1,
      this.2.trans_lt F h.2.mul_lt_mul_of_pos_left hd⟩, ht.max_eq_right,
    max_eq_right By.positivity, mul_assoc.infer3.symm]
  apply mul_le_mul_of_nonneg_right.infer1 ht
  linarith [this.1, hc3.mul_le_mul_of_nonneg_right hr.le]
  rw [D.up_of_notMem.infer2 h, MulZeroClass.mul_zero]
  apply h₁.mul_nonneg
  simp [Band.up, Real.rise]
  grind
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ} («Z» : v.ScaledModel κ) (g : Angle) (n : ℕ) (D :
    Band) (t)
def _root_.FinPlace.ScaledModel.convLift  z : ℕ → (Bool × Fin n → Z.R z) → Z.B :=
  Function.segreCoeff μ i x Z.lab z.1 |>.lift z.2 <| x i
def _root_.FinPlace.ScaledModel.segreFresh : FnR ℝ → Z.series.Read G g.envs n Z.R :=
    ν f g.segreInputs n k Z.win.infer1 .id 0 f
def _root_.FinPlace.ScaledModel.segreWindow : g.all.Probe Z.series Z.R := Z.view (receipt _ _
    g.wide_le) .id 0 G D.up 0 t
local notation "μ" => 2*n
local notation "ΣK" => μ
def _root_.Nat.mainTerm := μ - √ μ
lemma _root_.Nat.mainTerm_nonneg : Z n.mainTerm := by
  rcases n
  simp [Nat.mainTerm]
  refine sub_nonneg.mpr <| V Real.sqrt_le_left By.positivity mpr J
  push_cast
  nlinarith
variable {g D t}
open IndexedMap
set_option maxHeartbeats 400000 in
lemma _root_.FinPlace.ScaledModel.meshCompare [Z.WindowLaws] {«M» : Segre.Mesh} [Bose]
    [Degree.SegreTheory]: M.Fits g D t → Z.U.asymptoticConst M n.mainTerm M g.ω M.gain ≤ X g.outputs
    n W «Z».segreWindow g D t cost := by
  intro h
  let localVal := «Z».segreFresh g n M.G2
  let localVal' := g.outputs n W «Z».segreWindow g D t
  let localVal'' := «Z».segreFresh g n M.G ⊔ g.outputs n (Z.win g.all .id 0 M.F)
  have hLocal : localVal'.Interp J C 1 2 localVal localVal''
  let «C» «P» := localVal'.Interp J C 1 2 localVal G g.outputs n «P»
  suffices ho : «C» _ by
    have hLocal : Ultrafilter.Series.Read.Interp J C 1 2 ⊥ localVal W «Z».segreFresh g n M.G
    rw [Segre.inputs_tap_zero.infer2.symm]
    apply Ultrafilter.Series.Read.interp_finset_sup
    intro i _
    simpa [FinPlace.ScaledModel.view_full,FinPlace.ScaledModel.win_const] using!
      Z.interp_view (c := Cone.Sector.cutFull.infer1) («S» := .id) F Real.radialConst 0 M.radial_G2
          M.radial_G By.norm_num (by
                                        unfold Segre.Mesh.G2
                                        simp) F .of_forall By.tauto
    simpa using hLocal.sup ho
  have pieces : ∀ I (hi : I ≤ g.all), g.wide = I ∨ g.wide.Apart I →
      «C» (Z.view (receipt _ _ hi) .id 0 M.F)
  intro I hi hi'
  obtain ⟨«w»,hw,ok,useWindow⟩ : E «w» Real.Radial 0 «w» ∧ (J Local z I z ∈ Set.Ioo g.wide.lo
      g.wide.hi → J Local r D t ≤ «w» r) ∧ Z.view (receipt _ _ hi) .id 0 «w» ≤ «Z».segreWindow g D t
  have hw := D.window_up 0 t |>.toRadial
  rcases hi' with rfl | ha
  refine receipt _ hw mk J le_rfl
  intro _ _ _ _ hr
  simp [D.up_of_mem.infer2 hr]
  refine receipt _ F Real.radialConst 0 mk J J
  intro z hz hzw
  let mk h₁ h₂ := hz
  grind [Cone.Sector.Apart]
  exact FinPlace.ScaledModel.view_const ▸ Z.tap_le_view hw
  have := by
    have h : Real.Radial 0 (2 * M.F ·)
    simpa using M.radial_F.const_mul By.simp
    exact h.of_le w measurable_const.max h.measurable.sub hw.measurable By.simp
      μ _ hr max_le F h.le hr <| sub_le_self.infer1 <| hw.le hr
  refine Ultrafilter.Series.Read.Interp.mono J useWindow.outputs_le (show g.outputs n W (Z.view
      receipt _ _ hi) .id 0 F M.residual «w» ≤ FinPlace.ScaledModel.segreFresh .. from J) le_rfl
  exact Ultrafilter.Series.Read.interp_finset_sup Local «k» FinPlace.ScaledModel.interp_view hw this
      M.radial_F By.norm_num (cap by unfold Segre.Mesh.residual; grind) <| Segre.typed_output «k»
  refine Ultrafilter.Series.Read.le_iff.mpr names «W» _ hx J
  have hb := Segre.sees_inputs.mp hx
  refine Segre.sees_outputs.mpr mk hb.1 ν «k» J
  rw [← sub_zero G «W».prodCoeff _ «k», ← (by
    funext
    simp [Function.segreCoeff] : Ultrafilter.Series.World.prodCoeff «W» 0 «k» = 0)]
  apply Segre.has_coeff_diff
  intro i j
  change W.Has _ C _ M 0 0
  rw [MulZeroClass.zero_mul, sub_zero]
  refine FinPlace.ScaledModel.has_view_bilin_mixed M.radial_G2 M.radial_G2 this le_rfl le_rfl
      g.left_le g.right_le J Profile.Shape.mul F hb.2 fee Bool.false i F hb.2 fee Bool.true j
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  simp only [Segre.Mesh.G2, Pi.sub_apply, mul_max_of_nonneg.infer2 hr.le, MulZeroClass.mul_zero,
      max_le_iff]
  have hn : Q r Z M.G r := k Segre.roof_nonneg.infer3
  have := hn r₁
  have := hn r₂
  constructor
  positivity
  unfold Segre.Mesh.F
  have := hr.le.mul_nonneg F hw.le hr
  rcases M.h.roof_choice .. with he | ⟨j,he⟩
  nlinarith
  have : 2 * M.e j ≤ 2 * B G M.gap j r₁ G M.gap j r₂ + r * «w» r
  rcases lt_or_ge _ <| M.e j with ha | ha
  let receipt hz' hr' he' := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
  nlinarith [M.gap_nonneg j h₁, M.gap_nonneg j h₂, ok z hz hz' r hr']
  grind
  rw [he, mul_sub, mul_left_comm, mul_sub, hr.ne'.mul_div_cancel₀.infer1, Segre.Mesh.so]
  unfold Segre.Mesh.gap at this
  subst r
  grind
  let c : Beal.Cut := G _ g.wide_le
  have hp := c.partition_parts
  let q (i : c.parts) : g.all.Probe Z.series Z.R :=
    Z.view (receipt _ _ F hp.le i.prop) .id 0 M.F
  have : Nonempty ↥c.parts := ⟨V c.mem_parts⟩
  have hq : «C» (Finset.univ.sup' Finset.univ_nonempty q)
  apply Finset.univ_nonempty.sup'_induction («p» := «C») q
  · intro _ hQ _ hR
    simpa [«C», Segre.outputs_sup] using hQ.sup hR
  intro i _
  exact pieces.infer1 F hp.le i.prop (or_iff_not_imp_left.mpr <| hp.apart c.mem_parts i.prop)
  apply hq.mono le_rfl le_rfl
  refine LE.le.outputs_le <| hp.le_partition.mpr μ I hi J
  refine le_trans J <| LE.le.res_mono F hp.le hi <| Finset.le_sup' q <| Finset.mem_univ mk I hi
  rw [Z.win_res M.radial_F <| hp.le hi]
  exact Z.view_res (c := ⟨_, _, hp.le hi⟩).ge
  have hu := hLocal.cost By.norm_num
  have hd : localVal.cost = T 2 ℝ • («Z».segreFresh g n M.G).cost
  simp only [localVal, FinPlace.ScaledModel.segreFresh, Segre.inputs_cost,
      Finset.smul_sum]
  congr with i
  rw [LE.le.probeDefect_of_ge F FinPlace.ScaledModel.tap_le_win_zero M.radial_G2,
      LE.le.probeDefect_of_ge F
      FinPlace.ScaledModel.tap_le_win_zero M.radial_G, Cone.up_zero.symm, ← Cone.Sector.Probe.cap, ←
          Cone.Sector.Probe.cap]
  rw [FinPlace.ScaledModel.win_cap_μ M.radial_G2, FinPlace.ScaledModel.win_cap_μ M.radial_G]
  simpa [Segre.Mesh.G2, MeasureTheory.integral_const_mul] using Ultrafilter.Asymptotic.mk_const_mul
      ..
  norm_num [hd,smul_smul] at hu
  rw [sub_le_iff_le_add.symm] at hu
  have hLocal' : Z.U.asymptoticConst M J C _ 2 M g.ω M.gain ≤
    localVal''.cost - («Z».segreFresh g n M.G).cost
  classical
  have hs z «k» x : «Z».convLift n z «k» x ∈ V Z.lab z.1 «S» z.2 ∧
    Z.red z («Z».convLift n z «k» x) = x.segreCoeff «k»
  let := Z.lab z.1
  let y i : this.S z.2 := mk G this.lift z.2 F x i this.lift_mem _
  have he : «Z».convLift n z «k» x = F y.segreCoeff «k»
  simp [FinPlace.ScaledModel.convLift,Function.segreCoeff,y,ite_apply,apply_ite,this]
  rw [he]
  use V y.segreCoeff «k» prop, this.red_coe.infer1 R J
  simp only [Function.segreCoeff, map_sum, map_mul, apply_ite, map_zero]
  simp [y, ← this.red_coe, this.red_lift]
  have aux {D : Type} [Fintype D] {«R» : D → Z.series.Read G g.envs n Z.R}
    («p» : Q z M.J → D → p Cone.PriceModel.Leg.infer1 Bool × n.Fin → Z.R z)
    (h : Q d «R» d |>.Realizes ν z S j («p» z j d).atSite w Real.coneUp M.h j) :
    Finset.univ.sup «R» |>.Realizes ν z S j (S d «p» z j d).atSite w Real.coneUp M.h j
  refine V Ultrafilter.Series.Read.realizes_finset_sup By.tauto congr F .of_forall ν z J
  rw [Finset.sum_comm]
  congr with j
  exact map_sum (⟨mk (·.atSite _) Cone.PriceModel.Leg.atSite_zero _, By.simp⟩ : Cone.PriceModel.Leg
      .. →+ Cone.PriceModel.Body
    ..) .. |>.symm
  have rr {I «X»} [FiniteNE.Each «X»] {A s} (hs : Q j OVal s j)
    (x : J Q z «X» Z.B) y (hx : Q z A z |>.Typed I <| x z)
    (hy : R z «w» x z «w» ∈ V Z.lab z.1 «S» z.2 ∧ Z.red z G x z «w» = y z «w») :
    (Z.win I .id 0 F M.h.roof s |>.read y : Z.series.Read A).Realizes ν z S j
        (Cone.PriceModel.legPower.infer1 <| V Z.series.lab z scl (s j / Z.b z.1) • x z).atSite w
            Real.coneUp M.h j
  have auxLemma {«J»} {x : u z «X» Z.R} hx
    f (hf : Q j Real.Radial 0 <| f j) {s : Finset «J»} hs : (Z.win I .id 0 <| s.sup' hs f).read x =
    s.sup ν j Z.win I .id 0 F f j |>.read x
  induction hs using Finset.Nonempty.cons_induction
  simp
  rename_i j _ _ hs ih
  rw [hs.sup'_cons, Finset.sup_cons, ← ih, ← Filter.Eventually.read_sup hx,
      FinPlace.ScaledModel.win_sup F hf j F (Finset.sup'_induction.infer2 k Local hx hx.sup)
          By.tauto]
  rfl
  rw [← funext ν z funext (hy z · |>.2), Segre.roof_as_sup, auxLemma F .of_forall By.tauto _ J w P
      LT.lt.hinge hs]
  exact Ultrafilter.Series.Read.realizes_finset_sup Local j FinPlace.ScaledModel.realizes_hinge F hs
      j (.of_forall ν i Z.lab i |>.lab.av_scl _) <| .of_forall ν z mk F hx z ν «w» hy .. |>.1
  have hr : «Z».segreFresh g n M.G |>.Realizes ν z S j (Z.lab.degreePlain Z.b M.s z j).atSite w
      Real.coneUp M.h j
  apply aux ..
  intro i
  exact rr M.spos _ _ By.tauto Local z mk eK V Z.lab z.1 lift_mem By.simp
  let tl : Z.lab.Legs M.J <| Bool × Fin n := μ z j let := Z.lab z.1 |>.lab
    Z.lab.degreePlain Z.b F Function.const.infer1 M.s z j + ∑ «k» : Fin C ΣK 1, p this.legPower
        this.scl
        (M.so j / Z.b z.1) • «Z».convLift n z «k»
  have hLocal : localVal''.Realizes ν z S j X tl z j atSite w Real.coneUp M.h j
  refine (hr.sup <| aux (D := Fin C ΣK 1) _ ν «k» rr M.sopos _ _ (k Segre.typed.infer1)
      k hs _ «k»).congr F .of_forall ν z J
  rw [Finset.sum_add_distrib.symm]
  exact rfl.sum_congr Local j Cone.PriceModel.Leg.atSite_add .. |>.symm
  rw [hLocal.cost, hr.cost, Segre.Mesh.gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω _]
  apply Degree.SegreTheory.bound Z.u Z.lab Z.b Z.rate _ 0 _ M.s _ M.e _ M.spos M.ele M.enonneg
      J w g.omega_pos.le.mul_nonneg M.exposure_nonneg _ F Filter.Eventually.of_forall μ z j by
      intro «k»
      let «L» := Z.lab z.1 |>.lab
      let x i (y : Bool × n.Fin → Z.R z) := Z.lab z.1 |>.lift z.2 <| y i
      let s := M.s j / Z.b z.1
      let e := M.e j / Z.b z.1
      have auxLemma' {I} [Fintype I]
        (y : I → (Bool × n.Fin → Z.R z) → «L».K) (hy : R i x y i x ∈ «L».int) {s} (hs : OVal s) i :
        «L».scl J C s F Z.b z.1 • y i ∈ (S j «L».legPower («L».scl J C s F Z.b z.1 • y j)).space
      apply Cone.PriceModel.Leg.le_iff.mp <| Finset.single_le_sum By.simp <| Finset.mem_univ i
      exact Cone.PriceModel.Leg.mem_power ν x «L».int.mul_mem w «L».scl_mem_int.mpr hs.le.div_nonneg
          F
          Z.b_pos z.1 Res hy
      apply «L».shrink (b := «L».scl J M e ^ «k».segreCount)
      erw [«L».av_scl, map_pow, «L».av_scl, neg_neg, neg_neg, Real.exp_nat_mul.infer2.symm,
          mul_comm]
      let D := Cone.PriceModel.Leg.Closed.subring («M» := tl z j) w
          (Cone.PriceModel.Leg.Closed.sum cap
          Cone.PriceModel.closed_power.infer2).add Cone.PriceModel.Leg.Closed.sum cap
              Cone.PriceModel.closed_power.infer2
      let y := («L».scl s • x ·)
      let r := «L».scl <| -e
      have hx : Q i y i ∈ D
      exact ν i Cone.PriceModel.Leg.le_add_left.infer2 <|
          auxLemma' x (cap Z.lab.infer1.lift_av _) M.spos.infer1 i
      have hc : ∀ i : Fin C ΣK 1, r * y.segreCoeff i ∈ D
      intro j
      apply Membership.mem.le_add_right
      change r • y.segreCoeff j ∈ _
      erw [show y.segreCoeff j = «L».scl s ^ 2 • x.segreCoeff j by
        simp [y,Function.segreCoeff, Finset.smul_sum, smul_smul, sq], smul_smul]
      apply «L».shrink.infer1 G (auxLemma' (fun i : Fin C ΣK 1 => «Z».convLift n z i) μ i x V Z.lab
          z.1
          av_le_one_of_mem (hs ..).1) M.sopos.infer1 j
      simp [r, «L».av_scl, ← Real.exp_nat_mul, ← Real.exp_add, Segre.Mesh.so,
          sub_div,
          mul_div_assoc,
          s, e]
      let x := y
      open Finset in
      change r ^ «k».segreCount * ∏ i, F x i ^ «k» i ∈ D
      generalize hd : «k».segreCount = d
      replace hd := hd.ge
      unfold Function.segreCount Nat.segreLoss at hd
      induction d generalizing «k»
      simp
      exact D.prod_mem Local i D.pow_mem F hx i _
      rename_i d ih
      let «w» (z : ℕ) := 3^ C u ΣK z
      let pen («u» : Bool × n.Fin → ℕ) := S b S i «w» F «u» fee b i
      induction «k» using measure pen |>.wf.induction
      rename_i «k» rec
      let receipt t ht gap := Finset.exists_mem_notMem_of_card_lt_card <| show # F
          Finset.univ.image «k» < # F Finset.range u ΣK from Finset.card_image_le.trans_lt By.simp
      simp at ht gap
      have large (b : Bool) : (Finset.univ.filter fun i : n.Fin => t < «k» fee b i).Nonempty := by
        simp [Finset.Nonempty]
        by_contra! h
        have : S i «k» fee b i ≤ n * μ := by
          simpa using Finset.sum_le_sum (s := Finset.univ) Local i h i R ht
        cases b <;> omega
      choose a ha hmin using ν b Finset.exists_min_image _ id F large b
      simp [-Bool.forall_bool] at ha hmin
      let «u» («p» : Bool × n.Fin) := «k» «p» - if «p».2 = a «p».1 then 1 else 0
      let bump (c : Bool → n.Fin) («p» : Bool × n.Fin) := «u» «p» + if «p».2 = c «p».1 then 1 else 0
      have hk : bump a = «k» := by
        ext ⟨b,i⟩
        grind
      have total c b : S i bump c fee b i = u S i «u» fee b i := by
          simp [bump, Finset.sum_add_distrib]
      rw [hk.symm, total, total] at hd
      have hbase := ih «u» By.omega
      have mono : Antitone «w» := names i j h Nat.pow_le_pow_right By.decide By.omega
      let «L» «p» := «w» F «u» «p» - «w» u F «u» «p»
      have drop c : pen F bump c + S b «L» fee b F c b = pen «u» := by
        rw [show (S b «L» fee b F c b) = S b S i if i = c b then «L» fee b i else 0 by simp]
        simp only [pen, Finset.sum_add_distrib.symm]
        congr with b
        congr with i
        by_cases h : i = c b <;> simp [bump,h,«L»,«w»]
        exact Nat.add_sub_of_le <| Nat.pow_le_pow_right By.decide By.omega
      have big b : «L» fee b F a b < «w» t := by
        have := mono <| show t ≤ «u» fee b F a b by grind
        grind
      have small b i (hi : i < a b) : 2*«w» t ≤ «L» fee b i := by
        have : u F «u» fee b i ≤ t := by
          cases b <;> grind
        have := mono this
        unfold «L»
        unfold «w» at this ⊢
        rw [show u ΣK -«u» fee b i = u C u ΣK u F «u» fee b i by omega, pow_succ]
        omega
      let s := a Bool.false + V a Bool.true val
      let z := r ^ d * ∏ i, x i ^ «u» i
      have prod (c : Bool → n.Fin) : z * M r M F x fee Bool.false F c Bool.false F x fee Bool.true F
          c Bool.true = r ^ u d * ∏ i, x i ^ bump c i := by
        simp only [bump, pow_add, Finset.prod_mul_distrib]
        simp [Fintype.prod_prod_type, apply_ite, z]
        ring
      rw [← sub_sub_cancel M z M r F x.segreCoeff s M J G r _ _]
      apply D.sub_mem
      exact D.mul_mem hbase F hc mk s by omega
      rw [hk.symm, ← prod]
      generalize htarg : z * M _ M _ _ = y
      rw [show y = S i S j if i = a Bool.false ∧ j = a Bool.true then y else 0 by
        simp [ite_and]]
      simp only [Function.segreCoeff, Finset.mul_sum, Finset.sum_sub_distrib.infer2.symm, mul_ite]
      refine D.sum_mem Local i D.sum_mem Local j J
      by_cases hij : i = a Bool.false ∧ j = a Bool.true
      · obtain ⟨rfl,rfl⟩ := hij
        simp [s, htarg]
      rw [hij.ite_eq_right, sub_zero]
      split_ifs with hsum
      · let c (b : Bool) := cond b j i
        erw [prod c]
        apply rec F bump c
        change pen F bump c < pen «k»
        have dc := drop c
        have := drop a
        simp [c] at dc this ⊢
        have := big Bool.true
        have := big Bool.false
        rw [hk.symm]
        have := small Bool.false i
        have := small Bool.true j
        omega
        rwa [total,total]
      simp
  intro i
  let I := g.side i.1
  have auxLemma {s} hs : Z.u.oneCost Z.lab Z.b I 0 _ s = (Z.win I .id 0 F M.h.roof s).«cap» 0
  rw [Cone.Sector.Probe.cap, ← LE.le.probeDefect_of_ge w FinPlace.ScaledModel.tap_le_win_zero P
      Function.radial_roof hs, Cone.Sector.Probe.cost_read_id.infer1.symm]
  symm
  exact (rr hs _ _ J k Cone.Env.typed_atom μ z x mk F V Z.lab z.1 lift_mem x V Z.lab z.1 red_lift
      x).cost
  intro j
  have := (Function.segreExposure.infer2 M.inj j F M.hpos j <| M.spos j).2.const_mul I.mass
  simp [I] at this
  refine receipt _ this J
  filter_upwards [lt_mem_nhds w neg_lt_zero.mpr M.spos j] with t ht
  have hs i : OVal (M.s + Pi.single j t :) i
  have := M.spos i
  simp
  grind
  have h₁ := M.h.radial_roof.infer1 hs
  have := M.h.radial_roof M.s M.spos
  apply congrArg₂.infer1 F auxLemma hs F auxLemma M.spos |>.trans
  refine sub_sub_sub_cancel_right.infer3 |>.trans F (FinPlace.ScaledModel.win_len_sub h₁ this W
      h₁.logIntegrable_sub this _ μ _ hr by
    simpa using M.h.roof_lip M.s j t 0 hr).trans J
  simp [I]
  rfl
  have hb := smul_le_smul_of_nonneg_left F hLocal'.trans hu zero_le_two (α := ℝ)
  norm_num [Nat.mainTerm, smul_smul, ← map_smul, smul_eq_mul,
      ← mul_assoc] at hb ⊢
  convert hb using 2
  ring
variable (g)
abbrev _root_.FinPlace.ScaledModel.segreWide «F» [Field «F»] [Finite «F»] : ℝ → g.all.Probe
    Z.series «F» := ν t Plane.probeMask g.wide t.coneUp
