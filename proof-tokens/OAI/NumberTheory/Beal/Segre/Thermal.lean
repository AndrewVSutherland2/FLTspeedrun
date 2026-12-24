import OAI.NumberTheory.Beal.WindowProtocol.Main
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

open  Topology

structure _root_.Angle.Small (g : Angle) (D : Band) (d : ℝ)  where
  pos : OVal d
  dlo : 8*d < D.lo
  width : D.lo/2 + 4*d < D.hi/2 - 4*d
  low : 12*d < D.lo * C B g.left.lo g.right.lo M 2 g.wide.lo
  high : 12*d < D.lo * C M 2 g.wide.hi B g.left.hi g.right.hi

variable {g D d t}

structure _root_.Angle.Grid g D (d t : ℝ) where
  small : Angle.Small g D d
  ht : Z t
  «C» : ℝ
  pos : OVal «C»
  large : t * D.hi ≤ «C» * d^2
  net : Finset ℝ
  subset : T net F Set ℝ ⊆ Set.Icc J C D.lo 2 J C D.hi 2
  dense : J Local r G Set.Icc J C D.lo 2 J C D.hi 2 ∃ j : net, |r-j.val| ≤ d

section
variable («G» : Angle.Grid g D d t)
section
variable (j : G.net)
abbrev _root_.Angle.Grid.paid := D.lo/2 ≤ j.val - 3*d ∧ j.val + 3*d ≤ D.hi/2
def _root_.Angle.Grid.positive := D.pos.half_pos.trans_le J mk G.subset j.prop
def _root_.Angle.Grid.bonus :=
  if G.paid j then t * C j.val M 3 d else 0
end
lemma _root_.Angle.Grid.bonus_le j : G.bonus j ≤ t * D.hi := by
  unfold Angle.Grid.bonus
  split
  next h =>
            apply mul_le_mul_of_nonneg_left _ G.ht
            linarith [h.2, G.small.pos, D.hi_pos]
  exact G.ht.mul_nonneg D.hi_pos.le

abbrev _root_.Angle.Grid.mesh : Segre.Mesh where
  «J» := G.net
  ne := by
    obtain  := G.dense _ p Set.left_mem_Icc.mpr by linarith [D.lt]
    tauto
  h j := 2 * G.C * j.val
  s j := G.C * j.val^2
  e := G.bonus
  inj := J P he Subtype.ext w he.mul_left_cancel₀ two_pos.mul_pos G.pos
  hpos j := mul_pos F two_pos.mul_pos G.pos F G.positive j
  spos j := G.pos.mul_pos w sq_pos_of_pos G.positive j
  enonneg j := by
    unfold Angle.Grid.bonus
    split
    next h => exact G.ht.mul_nonneg F D.pos.half_pos.le.trans h.1
    rfl
  ele j := by
    refine G.bonus_le j R G.large.trans G mul_le_mul_of_nonneg_left J G.pos.le
    exact pow_le_pow_left₀ G.small.pos.le
      (show d ≤ D.lo/2 by linarith [G.small.dlo, G.small.pos].trans J mk G.subset j.prop) _

end

/-- Mesh gains can approach logarithmic band length times target height. -/
lemma _root_.Angle.exists_gain_gt g D {t b } : Z t → b < D.len * t → ∃ «M» :
    Segre.Mesh, M.Fits g D t ∧ b < M.gain :=
  by
  have  : ∀ᶠ d in 𝓝[>] 0, g.Small D d
  have H (m a : ℝ) ha : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    tendsto_nhdsWithin_of_tendsto_nhds F Filter.tendsto_id.const_mul m K eventually gt_mem_nhds <|
        by simpa
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ <| sub_pos.mpr D.lt,
    H 12 _ F D.pos.mul_pos (by
      linarith [g.mean_lo] : OVal g.left.lo + g.right.lo - 2*g.wide.lo),
    H 12 _ F D.pos.mul_pos (by
      linarith [g.mean_hi] : OVal 2*g.wide.hi - B g.left.hi g.right.hi)] with d h1 h2 h3 h4 h5
  constructor <;> grind
  intro ht hb
  let f d := Real.log J C C J C D.hi 2 M 4 d B J C D.lo 2 M 4 d * M t C 1 J C M 8 d  D.lo
  let receipt d hd h := (this .. K and (by
    have := D.pos
    have := D.hi_pos
    fun_prop (disch := grind) : ContinuousAt ..).continuousWithinAt.eventually p lt_mem_nhds
      hb.trans_eq (by
    simp [f, Band.len, div_div_div_cancel_right₀ _] : f 0 = D.len * t).symm).exists
  obtain ⟨«G»⟩ : Nonempty Res Angle.Grid
  let mk «C» hC := NoMaxOrder.exists_gt <| Max.max 0 <| t*D.hi / d^2
  let mk N receipt hN hf h := CompactIccSpace.isCompact_Icc (a := D.lo / 2) (b := D.hi /
      2).finite_cover_balls hd.pos
  let mk hp hC := max_lt_iff.mp hC
  refine ⟨hd,ht,«C»,hp,hd.pos.sq_pos_of_pos.div_le_iff₀.mp hC.le,hf.toFinset,
    by simp_all, J⟩
  intro r hr
  let receipt «w» hw hwr := Set.mem_iUnion₂.mp <| h hr
  use mk «w» hf.mem_toFinset.mpr hw, hwr.le
  refine receipt G.mesh J h.trans_le J
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  have := G.mesh.gap_nonneg j h₁
  have := G.mesh.gap_nonneg j h₂
  have hp : G.paid j
  grind [Angle.Grid.bonus]
  have aux {r } : Z r → G.mesh.gap j r < G.bonus j → |r-j.val| < 3*d
  intro hr hg
  by_contra! h
  obtain ⟨«k»,hk⟩ : ∃ «k» : G.net, |r - k.val| + d ≤ |r - j.val|
  have := G.small.pos
  obtain ⟨⟩ := G.dense (if j.val ≤ r then j.val + 2*d else j.val - 2*d) <| by grind
  grind
  apply hg.not_ge
  refine G.bonus_le j R G.large.trans J
  have := G.mesh.gap_nonneg «k» hr
  unfold Segre.Mesh.gap at this ⊢
  have h : d^2 ≤ (r-j.val)^2-(r-k.val)^2
  nlinarith [abs_nonneg C r k.val,G.small.pos, sq_abs C r k.val, sq_abs C r j.val]
  linarith [h.mul_le_mul_of_nonneg_left G.pos.le]
  have := abs_lt.mp <| aux h₁ <| by linarith
  have := abs_lt.mp <| aux h₂ <| by grind
  have hr : r ∈ D
  constructor
  grind
  grind
  use by
    have hxy : |x-y| ≤ 2
    obtain ⟨⟩ := g.left_le hx
    obtain ⟨⟩ := g.right_le hy
    grind [ g.all_lo, g.all_hi]
    subst r
    constructor <;> nlinarith [abs_le.mp
        hxy,hx.1,hx.2,hy.1,hy.2,G.small.low,G.small.high,hr.1,g.mean_lo,g.mean_hi], hr
  simp only [Angle.Grid.mesh, Angle.Grid.bonus, ite_eq_left hp]
  nlinarith
  let «M» := G.mesh
  let := M.ne
  let A : Band := ⟨D.lo/2+4*d,D.hi/2-4*d,by linarith [D.pos,G.small.pos], G.small.width⟩
  let c := t * (1-8*d/D.lo)
  change A.len * c ≤ M.gain
  let «p» j r := M.e j * M.h.segreLoad M.s j r
  have hp j : Profile.logHaar.Integrable F «p» j :=
    (P Function.segreExposure M.inj j F M.hpos j <| M.spos j).1.const_mul _
  have hn j {r } (hr : OVal r) : Z «p» j r := mul_nonneg F M.enonneg j <| by
      unfold Function.segreLoad; positivity
  calc
    _ = ∫ r, (A : Set ℝ).indicator .. ∂Profile.logHaar := by
        rw [A.measurableSet.integral_indicator, MeasureTheory.setIntegral_const, A.logHaar_real,
            smul_eq_mul]
    _ ≤ ∫ r, S j «p» j r ∂Profile.logHaar := by
        apply MeasureTheory.integral_mono_ae
        exact A.measurableSet.integrable_indicator_iff.mpr A.logHaar_lt_top.ne.integrableOn_const
        fun_prop
        filter_upwards [Profile.logHaar_ae_pos] with r hr
        by_cases hx : r ∈ A
        rw [hx.indicator_of_mem]
        change D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d at hx
        have := G.small.pos
        let mk «k» hk := G.dense r <| by constructor <;> grind
        rcases G.mesh.h.roof_choice .. with hz | ⟨j,hj⟩
        have h := le_max_right .. R G.mesh.h.hinge_le_roof G.mesh.s «k» r
        rw [hz, sub_nonpos, hr.le_div_iff₀] at h
        have : k.val < 2*r
        linarith [hx.1,D.pos,abs_le.mp hk]
        exfalso
        apply h.not_lt_of_ge
        linear_combination this.mul_lt_mul_of_pos_left w G.pos.mul_pos G.positive «k»
        have hclose : |r-j.val| ≤ d
        refine le_trans J hk
        have := G.mesh.gap_nonneg «k» hr.le
        rw [Segre.Mesh.gap, Segre.Mesh.G, hj, mul_sub r, hr.ne'.mul_div_cancel₀ _] at this
        apply sq_le_sq.mp
        apply G.pos.mul_le_mul_iff_right₀.mp
        linarith
        have : c * r ≤ G.bonus j
        unfold c
        rw [Angle.Grid.bonus, ite_eq_left <| by grind, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ G.ht
        have := D.pos
        field_simp
        nlinarith [hx.1, abs_le.mp hclose]
        apply le_trans _ <| Finset.single_le_sum (by grind) <| Finset.mem_univ j
        unfold «p»
        rw [Function.segreLoad, ite_eq_left hj]
        exact hr.le_div_iff₀.mpr this
        simp_all [Finset.sum_nonneg]
    _ = _ := by
        rw [MeasureTheory.integral_finsetSum _ <| by simp_all]
        grind [MeasureTheory.integral_const_mul, Segre.Mesh.gain, Segre.Mesh.exposure]
end

open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

-- 5
-- 5

lemma _root_.Angle.periods (g : Angle) {q «k» t} : 2 ≤ q → OVal «k» → Z t → ∃ D «E» : Band,
      Real.Covers q «E» ∧ E.len = q.log ∧
      C 1 M 6 g.η * q.log ≤ D.len ∧
      (J OVal r r * C W D.up 0 t r 0 ≤ «k») ∧
      Q b Cone.Sector.EnergyLe F g.side b (g.side !b) g.wide
        G E.up 0 M 3 t J k 0 <| D.up 0 t := by
  intro hq hk ht
  have hq1 : 1 < q
  linarith
  have hq0  := zero_lt_one.trans hq1
  have := g.small
  let c := J C C 1 g.η 2
  have := g.pos
  let d := J C B 1 g.η 2
  have hc3 : 1/3 ≤ c
  grind
  have hc : OVal c
  linarith
  have hd : OVal d
  grind
  let a := «k»/u t
  have : OVal a
  positivity
  let «E» : Band := ⟨_, _, by positivity, div_lt_self F hd.mul_pos this hq1⟩
  let D : Band :=
    ⟨_, a, E.pos.div_pos hc, hc.div_lt_iff₀.mpr p hq0.div_lt_iff₀.mpr
        by nlinarith [hq.mul_le_mul_of_nonneg_left hc.le, show d < 2*c by grind]⟩
  refine ⟨D,«E»,E.covers hq1 V hq0.ne'.mul_div_cancel₀ _ le,J,J,J,J⟩
  exact congrArg Real.log <| show d*a/J C M d a  q = q by field_simp
  rw [Band.len, (by grind : D.hi/D.lo = q/J C d c), hq0.ne'.log_div F hd.div_pos hc,
    div_div_div_cancel_right₀ <| by norm_num]
  linarith  [by
    have : OVal 1 - g.η
    grind
    calc
      _ ≤ J C B 1 g.η C 1 g.η - 1 := Real.log_le_sub_one_of_pos <| by positivity
      _ ≤ 6*g.η * J C 1 2 := by
        rw [sub_le_iff_le_add, this.div_le_iff₀]
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (calc
      _ = 1 - 2⁻¹ := by norm_num
      _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos <| by norm_num
      _ ≤ _ := hq.log_le_log <| by norm_num) <| by positivity]
  intro r hr
  by_cases h : r ∈ D
  rw [P D.up_of_mem h, ht.max_eq_right]
  linarith  [lt_div_iff₀ (by positivity) h.2]
  simpa [P D.up_of_notMem h] using hk.le
  intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
  simp
  by_cases h : r ∈ D
  have : r₁ ∈ Set.Icc M c r M d r
  cases b
  exact g.radii_wide hx hy hz hr.le hadd hs |>.1
  exact (g.radii_wide hy hx hz hr.le (by linarith) <| add_comm .. R hs).2
  rw [P D.up_of_mem h, P E.up_of_mem ⟨hc.div_le_iff₀'.mp h.1 R this.1,
     this.2.trans_lt F h.2.mul_lt_mul_of_pos_left hd⟩, ht.max_eq_right,
    max_eq_right <| by positivity, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht
  linarith  [this.1, hc3.mul_le_mul_of_nonneg_right hr.le]
  rw [P D.up_of_notMem h, MulZeroClass.mul_zero]
  apply h₁.mul_nonneg
  simp [Band.up, Real.rise]
  grind

/-! ## Discounted monomials in the convolution legs -/

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} («Z» : v.ScaledModel κ)
/-- Exact convolution lift for the multi-input space. -/
def _root_.FinPlace.ScaledModel.convLift n z : ℕ → (Bool × Fin n → Z.R z) → Z.B :=
  Function.segreCoeff μ i x Z.lab z.1 |>.lift z.2 <| x i

variable (g : Angle) {n : ℕ} (D : Band) (t) («M» : Segre.Mesh)
/-- The trial legs: input powers together with discounted exact-convolution powers. -/
def _root_.Segre.Mesh.trialLegs n : Z.lab.Legs M.J <| Bool × Fin n :=
  μ z j let := Z.lab z.1 |>.lab
    Z.lab.degreePlain Z.b G Function.const _ M.s z j +
      ∑ «k» : Fin <| 2*n-1, this.legPower (this.scl (M.so j / Z.b z.1) • «Z».convLift n z «k»)

/-! ## Cost and exposure bounds for the trial -/

variable (n)
/-- Same profile on all inputs. -/
def _root_.FinPlace.ScaledModel.segreFresh : FnR ℝ → Z.series.Read G g.envs n Z.R :=
    ν f g.segreInputs n k Z.win _ .id 0 f

/-- Joint trial reading. -/
def _root_.Segre.Mesh.trial :=
  «Z».segreFresh g n M.G ⊔ g.outputs n (Z.win g.all .id 0 M.F)

lemma _root_.FinPlace.ScaledModel.realizes_roof [Z.WindowLaws] {I} {«X» : TyOn Z.ι} [Finite.Each
    «X»] [Nonempty.Each «X»] {A} [Bose] {s } (hs : Q j OVal s j)
    (x : J Q z «X» Z.B) (y : J Q z «X» Z.R z) (hx : Q z A z |>.Typed I <| x z)
    (hy : Q z Q «w» x z «w» ∈ V Z.lab z.1 «S» z.2 ∧ Z.red z G x z «w» = y z «w») :
    (Z.win I .id 0 F M.h.roof s |>.read y : Z.series.Read A) |>.Realizes ν z S j
        (Cone.PriceModel.legPower _
        <| V Z.series.lab z scl (s j / Z.b z.1) • x z).atSite w Real.coneUp M.h j := by
  have auxLemma {«J» } {x : J Q z «X» Z.R z} hx
    f (hf : Q j Real.Radial 0 <| f j) {s : Finset «J»} hs :
    (Z.win I .id 0 <| s.sup' hs f).read x  =
      s.sup ν j Z.win I .id 0 F f j |>.read x
  induction hs using Finset.Nonempty.cons_induction
  simp
  rename_i j _ _ hs ih
  rw [hs.sup'_cons, Finset.sup_cons, ← ih, ← Filter.Eventually.read_sup hx,
      FinPlace.ScaledModel.win_sup F hf j <|
    P Finset.sup'_induction (names _ hx _ hx.sup) (by tauto)]
  rfl
  rw [← funext ν z funext (hy z · |>.2), Segre.roof_as_sup, auxLemma F .of_forall (by tauto) _ J w P
      LT.lt.hinge hs]
  exact Ultrafilter.Series.Read.realizes_finset_sup Local j FinPlace.ScaledModel.realizes_hinge  F
      hs
      j
      (.of_forall ν i Z.lab i |>.lab.av_scl _)
      <| .of_forall ν z mk F hx z ν «w» hy .. |>.1

/-! ## Comparison with the rectangular window -/

/-- Rectangular output probe in the comparison. -/
def _root_.FinPlace.ScaledModel.segreWindow : g.all.Probe Z.series Z.R := Z.view ⟨_, _, g.wide_le⟩
    .id 0 <| D.up 0 t

/-- Square-root degree loss applied. -/
def _root_.Nat.mainTerm   := 2*n - √ M 2 n

lemma _root_.Nat.mainTerm_nonneg : Z n.mainTerm := by
  rcases n with _ | n
  simp [Nat.mainTerm]
  refine sub_nonneg.mpr <| (Real.sqrt_le_left <| by positivity).mpr J
  push_cast
  nlinarith

/-! ## Gluing a condition (joint interpolation) across a cut -/

/-! ## Joint trial interpolation -/

lemma _root_.Segre.half_mem : T J C 1 2 ℝ ∈ Set.Icc 0 1 := by norm_num

variable {g D t}
set_option maxHeartbeats 400000 in
lemma _root_.FinPlace.ScaledModel.meshCompare [Z.WindowLaws] {«M» : Segre.Mesh} [Bose]
    [Degree.SegreTheory]: M.Fits g D t →
    Z.U.asymptoticConst M n.mainTerm M g.ω M.gain ≤
      X g.outputs n W «Z».segreWindow g D t cost := by
  intro h
  let localVal := «Z».segreFresh g n M.G2
  let localVal' := g.outputs n W «Z».segreWindow g D t
  have hLocal : localVal'.Interp J C 1 2 localVal Res M.trial
  let «C» «P» :=
    localVal'.Interp J C 1 2 localVal G g.outputs n «P»
  suffices ho : «C» _ by
    have hLocal : Ultrafilter.Series.Read.Interp J C 1 2 ⊥ localVal W «Z».segreFresh g n M.G
    rw [← Segre.inputs_tap_zero ..]
    apply Ultrafilter.Series.Read.interp_finset_sup
    intro i _
    simpa  [FinPlace.ScaledModel.view_full,FinPlace.ScaledModel.win_const] using!
      Z.interp_view (c := Cone.Sector.cutFull _) («S» := .id) F Real.radialConst 0 M.radial_G2
          M.radial_G Segre.half_mem (by unfold Segre.Mesh.G2; simp) F .of_forall (by tauto)
    simpa  [ Segre.Mesh.trial] using hLocal.sup ho
  let «P» := Z.win g.all .id 0 M.F
  let good I := E «Q» «C» «Q» ∧ P.res I ≤ Q.res I
  have pieces : ∀ I ≤ g.all, g.wide = I ∨ g.wide.Apart I → good I
  intro I hi hi'
  use Z.view ⟨_,_,hi⟩ .id 0 M.F
  constructor
  obtain ⟨«w»,hw,ok,useWindow⟩ : ∃ «w», Real.Radial 0 «w» ∧
    (J Local z I z ∈ Set.Ioo g.wide.lo g.wide.hi → J Local r D t ≤ «w» r) ∧
        Z.view ⟨_,_,hi⟩ .id 0 «w»
    ≤ «Z».segreWindow g D t
  have hw := D.window_up 0 t |>.toRadial
  rcases hi' with rfl | ha
  refine receipt _ hw mk J le_rfl
  intro _ _ _ _ hr
  simpa  [P D.up_of_mem hr]
  refine receipt _ F Real.radialConst 0 mk J J
  intro z hz hzw
  let mk h₁ h₂ := hz
  grind [Cone.Sector.Apart]
  exact FinPlace.ScaledModel.view_const ▸ Z.tap_le_view   hw
  have := by
    have h : Real.Radial 0 (2 * M.F ·)
    simpa using M.radial_F.const_mul <| by simp
    exact h.of_le w measurable_const.max h.measurable.sub hw.measurable
      (by simp)
      μ _ hr max_le F h.le hr <| sub_le_self _ <| hw.le hr
  refine Ultrafilter.Series.Read.Interp.mono J useWindow.outputs_le (show g.outputs n (Z.view ⟨_,
      _, hi⟩ .id 0
      F M.residual «w») ≤ FinPlace.ScaledModel.segreFresh .. from J) le_rfl
  exact Ultrafilter.Series.Read.interp_finset_sup Local «k» FinPlace.ScaledModel.interp_view hw this
      M.radial_F Segre.half_mem
      (cap by unfold Segre.Mesh.residual; grind) <| Segre.typed_output «k»
  refine Ultrafilter.Series.Read.le_iff.mpr names «W» _ hx J
  have hb := Segre.sees_inputs.mp hx
  refine Segre.sees_outputs.mpr mk hb.1 ν «k» J
  rw [← sub_zero G «W».prodCoeff _ «k», ← (by
    funext
    simp [Function.segreCoeff] : Ultrafilter.Series.World.prodCoeff «W» 0 «k» = 0)]
  apply Segre.has_coeff_diff
  intro i j
  change W.Has _ <| _ - 0 * 0
  rw [MulZeroClass.zero_mul, sub_zero]
  refine FinPlace.ScaledModel.has_view_bilin_mixed M.radial_G2 M.radial_G2 this le_rfl le_rfl
      g.left_le g.right_le J Profile.Shape.mul F hb.2 fee Bool.false i F hb.2 fee Bool.true j
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  simp only [Segre.Mesh.G2, Pi.sub_apply, P mul_max_of_nonneg hr.le, MulZeroClass.mul_zero,
      max_le_iff]
  have hn : Q r Z M.G r := k Segre.roof_nonneg ..
  have := hn r₁
  have := hn r₂
  constructor
  positivity
  unfold Segre.Mesh.F
  have  := hr.le.mul_nonneg F hw.le hr
  rcases M.h.roof_choice .. with he | ⟨j,he⟩
  nlinarith
  have : 2 * M.e j ≤ 2 * B G M.gap j r₁ G M.gap j r₂ + r * «w» r
  rcases lt_or_ge _ <| M.e j with ha | ha
  let receipt hz' hr' he' := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
  nlinarith [M.gap_nonneg j h₁, M.gap_nonneg j h₂, ok z hz hz' r hr']
  grind
  rw [he, mul_sub, mul_left_comm, mul_sub, hr.ne'.mul_div_cancel₀ _, Segre.Mesh.so]
  unfold Segre.Mesh.gap at this
  subst r
  grind
  exact FinPlace.ScaledModel.win_res M.radial_F hi |>.le.trans (FinPlace.ScaledModel.view_res (c :=
      .«mk» ..)).ge
  suffices aux : Q I g.wide ≤ I → I ≤ g.all → good I by
    let receipt «Q» hQ hPQ := aux _ g.wide_le le_rfl
    apply hQ.mono le_rfl le_rfl
    apply LE.le.outputs_le
    simpa using hPQ
  intro I hI
  induction hI using Cone.Sector.subsector_induction
  tauto
  rename_i I «J» Kx s hJ _ ih
  intro hi
  let receipt «Q» hQ hPQ := ih <| s.left_le.trans hi
  let receipt «R» hR hPR := pieces Kx F s.right_le.trans hi G s.apart.mono hJ le_rfl
  use «Q» ⊔ «R»
  constructor
  simpa [«C»,Segre.outputs_sup] using hQ.sup hR
  classical
  have hl := hPQ.trans <| LE.le.res_mono F s.left_le.trans hi <| le_sup_left (b := «R»)
  have hr := hPR.trans <| LE.le.res_mono F s.right_le.trans hi <| le_sup_right (a := «Q»)
  rcases s with s|s <;> rw [s.bisect.pair.le_partition] <;> simp [hi.res_res _ s.left_le,
      hi.res_res _ s.right_le,hl,hr]
  have hu := hLocal.cost Segre.half_mem
  have hd : localVal.cost = T 2 ℝ • («Z».segreFresh g n M.G).cost
  simp only [localVal, FinPlace.ScaledModel.segreFresh, Segre.inputs_cost, Cone.up_zero,
      Finset.smul_sum]
  congr with i
  rw [LE.le.probeDefect_of_ge F FinPlace.ScaledModel.tap_le_win_zero M.radial_G2,
      LE.le.probeDefect_of_ge F
      FinPlace.ScaledModel.tap_le_win_zero M.radial_G, ← Cone.up_zero, ← Cone.Sector.Probe.cap, ←
          Cone.Sector.Probe.cap]
  rw [FinPlace.ScaledModel.win_cap_μ M.radial_G2, FinPlace.ScaledModel.win_cap_μ M.radial_G]
  simpa [Segre.Mesh.G2, MeasureTheory.integral_const_mul] using Ultrafilter.Asymptotic.mk_const_mul
      ..
  norm_num [hd,smul_smul] at hu
  rw [← sub_le_iff_le_add] at hu
  let localVal'' := M.trial «Z» g n
  have hLocal' : Z.U.asymptoticConst M J C _ 2 M g.ω M.gain ≤
    localVal''.cost - («Z».segreFresh g n M.G).cost
  classical
  have hs z «k» x :
    «Z».convLift n z «k» x ∈ V Z.lab z.1 «S» z.2 ∧
      Z.red z («Z».convLift n z «k» x) = x.segreCoeff «k»
  let := Z.lab z.1
  let y i : this.S z.2 := mk G this.lift z.2 F x i this.lift_mem _
  have he : «Z».convLift n z «k» x = F y.segreCoeff «k»
  simp [FinPlace.ScaledModel.convLift,Function.segreCoeff,y,ite_apply,apply_ite,this]
  rw [he]
  use V y.segreCoeff «k» prop, this.red_coe _ R J
  simp only [Function.segreCoeff, map_sum, map_mul, apply_ite, map_zero]
  simp [y, ← this.red_coe, this.red_lift]
  have aux {D : Type} [Fintype D] {«R» : D → Z.series.Read G g.envs n Z.R}
    («p» : Q z M.J → D → Cone.PriceModel.Leg _ (Bool × n.Fin → Z.R z))
    (h : Q d «R» d |>.Realizes ν z S j («p» z j d).atSite w Real.coneUp M.h j) :
    Finset.univ.sup «R» |>.Realizes ν z S j (S d «p» z j d).atSite w Real.coneUp M.h j
  refine V Ultrafilter.Series.Read.realizes_finset_sup (by tauto) congr F .of_forall ν z J
  rw [Finset.sum_comm]
  congr with j
  exact map_sum (⟨⟨(·.atSite _), Cone.PriceModel.Leg.atSite_zero _⟩, by simp⟩ : Cone.PriceModel.Leg
      .. →+ Cone.PriceModel.Body
    ..) .. |>.symm
  have hr : «Z».segreFresh g n M.G |>.Realizes ν z S j (Z.lab.degreePlain Z.b M.s z j).atSite w
      Real.coneUp
        M.h j
  apply aux ..
  intro i
  exact «Z».realizes_roof «M» M.spos _ _ (by tauto) Local z ⟨Z.lab z.1
      |>.lift_mem _, by simp⟩
  have hLocal : localVal''.Realizes ν z S j (M.trialLegs «Z» n z j).atSite w Real.coneUp M.h j
  refine (hr.sup <| aux (D := Fin C M 2 n 1) _ ν «k» «Z».realizes_roof «M» M.sopos _ _ (k
      Segre.typed _)
      k hs _ «k»).congr F .of_forall ν z J
  rw [← Finset.sum_add_distrib]
  exact rfl.sum_congr Local j Cone.PriceModel.Leg.atSite_add .. |>.symm
  rw [hLocal.cost, hr.cost, Segre.Mesh.gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω _]
  apply Degree.SegreTheory.bound Z.u Z.lab Z.b Z.rate _ 0 _ M.s _ M.e _ M.spos M.ele M.enonneg
      J w g.omega_pos.le.mul_nonneg M.exposure_nonneg _ F Filter.Eventually.of_forall μ z j by
      intro «k»
      let L := Z.lab z.1 |>.lab
      let x i (y : Bool × n.Fin → Z.R z) := Z.lab z.1 |>.lift z.2 <| y i
      let s := M.s j / Z.b z.1
      let e := M.e j / Z.b z.1
      have auxLemma' {I } [Fintype I]
        (y : I → (Bool × n.Fin → Z.R z) → L.K) (hy : Q i Q x y i x ∈ L.int) {s } (hs : OVal s)  i :
        L.scl J C s F Z.b z.1 • y i ∈ (S j L.legPower (L.scl J C s F Z.b z.1 • y j)).space
      apply Cone.PriceModel.Leg.le_iff.mp <| Finset.single_le_sum (by simp) <| Finset.mem_univ i
      exact Cone.PriceModel.Leg.mem_power ν x L.int.mul_mem w L.scl_mem_int.mpr hs.le.div_nonneg F
          Z.b_pos z.1 Res hy
      apply L.shrink (b := L.scl J M e ^ «k».segreCount)
      erw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← Real.exp_nat_mul, mul_comm]
      let D := Cone.PriceModel.Leg.Closed.subring («M» := M.trialLegs «Z» n z j) w
          (Cone.PriceModel.Leg.Closed.sum cap
          Cone.PriceModel.closed_power ..).add Cone.PriceModel.Leg.Closed.sum cap
              Cone.PriceModel.closed_power ..
      let y := (L.scl s • x ·)
      let r := L.scl <| -e
      have hx : Q i y i ∈ D
      exact ν i P Cone.PriceModel.Leg.le_add_left <|
          auxLemma' x (cap Z.lab _ |>.lift_av _) eK M.spos i
      have hc : ∀ i : Fin C M 2 n  1, r * y.segreCoeff i ∈ D
      intro j
      apply Membership.mem.le_add_right
      change r • y.segreCoeff j ∈ _
      erw [show y.segreCoeff j = L.scl s ^ 2 • x.segreCoeff j by
        simp [y,Function.segreCoeff, Finset.smul_sum, smul_smul, sq], smul_smul]
      apply L.shrink _ <| auxLemma' (fun i : Fin <| 2*n-1 => «Z».convLift n z i) (μ i x Z.lab z.1
          |>.av_le_one_of_mem (hs ..).1) eK M.sopos j
      simp [r, L.av_scl, ← Real.exp_nat_mul, ← Real.exp_add, Segre.Mesh.so, sub_div, mul_div_assoc,
          s, e]
      let x := y
      open Finset in
      change r ^ «k».segreCount * ∏ i, F x i ^ «k» i ∈ D
      generalize hd : «k».segreCount = d
      replace hd := hd.ge
      unfold Function.segreCount Nat.segreLoss at hd
      induction d generalizing «k»
      simp; exact D.prod_mem Local i D.pow_mem F hx i _
      rename_i d ih
      let «w» (z : ℕ) := 3^ C u M 2 n   z
      let pen («u» : Bool × n.Fin → ℕ) := S b S i «w» F «u» fee b i
      induction «k» using measure pen |>.wf.induction
      rename_i «k» rec
      let receipt t ht gap := Finset.exists_mem_notMem_of_card_lt_card <| show # F
          Finset.univ.image «k» < # F Finset.range u M
          2 n from Finset.card_image_le.trans_lt <| by simp
      simp at ht gap
      have large (b : Bool) : V Finset.univ.filter (fun i : n.Fin => t < «k» fee b i) Nonempty := by
        simp [Finset.Nonempty]
        by_contra! h
        have : (S i «k» fee b i) ≤ n*M 2 n := by
          simpa using Finset.sum_le_sum (s := Finset.univ) Local i h i R ht
        cases b <;> omega
      choose a ha hmin using ν b Finset.exists_min_image _ id F large b
      simp [-Bool.forall_bool] at ha hmin
      let «u» («p» : Bool × n.Fin) := «k» «p» - if «p».2 = a «p».1 then 1 else 0
      let bump (c : Bool → n.Fin) («p» : Bool × n.Fin) := «u» «p» + if «p».2 = c «p».1 then 1 else 0
      have hk : bump a = «k» := by
        ext ⟨b,i⟩
        grind
      have total c b : S i bump c fee b i = u (S i «u» fee b i) := by
          simp [bump, Finset.sum_add_distrib]
      rw [← hk, total, total] at hd
      have hbase := ih «u» <| by omega
      -- Adding one copy drops the weight by L. The two selected drops
      -- together are smaller than the drop from any earlier index.
      have mono : Antitone «w» := names i j h Nat.pow_le_pow_right (by decide) <| by omega
      let L «p» := «w» F «u» «p» - «w» u F «u» «p»
      have drop c : pen F bump c + S b L fee b F c b = pen «u» := by
        rw [show (S b L fee b F c b) = S b S i if i = c b then L fee b i else 0 by simp]
        simp only [pen, ← Finset.sum_add_distrib]
        congr with b
        congr with i
        by_cases h : i = c b <;> simp [bump,h,L,«w»]
        exact Nat.add_sub_of_le <| Nat.pow_le_pow_right (by decide) <| by omega
      have big b : L fee b F a b < «w» t := by
        have := mono <| show t ≤ «u» fee b F a b by grind
        grind
      have small b i (hi : i < a b) : 2*«w» t ≤ L fee b i := by
        have : u F «u» fee b i ≤ t := by
          cases b <;> grind
        have := mono this
        unfold L
        unfold «w» at this ⊢
        rw [show u M 2 n  -«u» fee b i = u C u M 2 n   u F «u» fee b i  by omega, pow_succ]
        omega
      -- Subtract the desired monomial from the paid convolution coefficient.
      let s := F a Bool.false + V a Bool.true val
      let z := r^d * ∏ i, F x i^«u» i
      have prod (c : Bool → n.Fin) : z * M r (x fee Bool.false F c Bool.false * x fee Bool.true F c
          Bool.true) =
          r^ u d * ∏ i, F x i^bump c i := by
        simp only [bump, pow_add, Finset.prod_mul_distrib]
        simp [Fintype.prod_prod_type, apply_ite, z]
        ring
      rw [← sub_sub_cancel (z * M r F x.segreCoeff s) <| r^ _ * _]
      apply D.sub_mem
      exact D.mul_mem hbase F hc mk s by omega
      rw [← hk, ← prod]
      generalize htarg : z * (_ * (_ * _)) = y
      rw [show y = S i S j if i = a Bool.false ∧ j = a Bool.true then y else 0 by
        simp [ite_and]]
      simp only [Function.segreCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_ite]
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
        rw [← hk]
        have := small Bool.false i
        have := small Bool.true j
        omega
        rwa [total,total]
      simp
  intro i
  let I := g.side i.1
  have auxLemma {s } hs  :
    Z.u.oneCost Z.lab Z.b I 0 _ s =
      (Z.win I .id 0 F M.h.roof s).«cap» 0
  rw [Cone.Sector.Probe.cap, ← LE.le.probeDefect_of_ge w FinPlace.ScaledModel.tap_le_win_zero P
      Function.radial_roof hs, ←
    Cone.Sector.Probe.cost_read_id]
  symm
  exact («Z».realizes_roof «M» hs _ _ J k Cone.Env.typed_atom μ z x ⟨Z.lab z.1 |>.lift_mem x, Z.lab
      z.1
      |>.red_lift x⟩).cost
  intro j
  have := (P Function.segreExposure M.inj j F M.hpos j <| M.spos j).2.const_mul I.mass
  simp [I] at this
  refine receipt _ this J
  filter_upwards [lt_mem_nhds w neg_lt_zero.mpr M.spos j] with t ht
  have hs i : OVal (M.s + Pi.single j t : ) i
  have := M.spos i
  simp
  grind
  have h₁ := M.h.radial_roof _ hs
  have := M.h.radial_roof M.s M.spos
  apply congrArg₂ _ F auxLemma hs F auxLemma M.spos |>.trans
  refine sub_sub_sub_cancel_right .. |>.trans F (FinPlace.ScaledModel.win_len_sub h₁ this W
      h₁.logIntegrable_sub this _
      μ _ hr by
    simpa using M.h.roof_lip M.s j t 0 hr).trans J
  simp [I]
  rfl
  have hb := smul_le_smul_of_nonneg_left F hLocal'.trans hu zero_le_two (α := ℝ)
  norm_num [Nat.mainTerm, smul_smul, ← map_smul, smul_eq_mul, ← mul_assoc] at hb ⊢
  convert hb using 2
  ring

section

local instance {«p» «R» } [CommRing «R»] [Finite «R»] : Finite <| Nat.Primes.Modp «p» «R» :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

variable (g)
abbrev _root_.FinPlace.ScaledModel.segreWide «F» [Field «F»] [Finite «F»] : ℝ → g.all.Probe
    Z.series «F» := ν t Plane.probeMask g.wide 0 t.coneUp

end
