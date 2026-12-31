import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
open Classical
variable {«p»} {«S» : Profile.Shape} {f₁ : W ℝ} {I₁ J₁}
section

-- Revised for ShortFLT9, adapted from OpenAI.
variable {«B»} [FieldZero «B»]
section
variable {«L» : Nat.Primes.LocalModel «B» «p»} {I} {a₁ «k» : ℝ} {g₁} {«P» «R»
    : «L».Screen I «S»}
local notation "ΣK" "k" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
local notation "μ" => «L».μShape I «S» 1
local notation "names" => ΣK k
structure _root_.Real.Completion a f («P» : «L».Screen I «S») where
  radial : Real.Radial a f
  step ε : OVal ε → ∃ g «R», a.Cert g «R» ∧ f.gCost (μ) g ≤ ε ∧ g.gCost (μ) f ≤ ε ∧ R.Close «P» F
      (names) ε
variable [Bose]
def _root_.Real.Completion.of_cert : a₁.Cert f₁ «P» → a₁.Completion f₁ «P» := by
  intro hf
  use hf.radial, μ ε hε receipt _ _ mk hf J
  simp [Cone.Sector.Probe.Close, hε.le]
variable (hf : a₁.Completion f₁ «P»)
include hf
lemma _root_.Real.Completion.defect : a₁.Completion g₁ «R» → P.defect «R» = (names) G f₁.gCost (μ)
    g₁ :=
    by
  intro hg
  apply eq_of_abs_sub_nonpos
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let d := ε / 4
  have hd : OVal d
  positivity
  have : C d + d + d = ε
  grind
  let receipt f' P' receipt cf ff receipt ff' pf pf' := hf.step d hd
  let receipt g' R' receipt cg gg receipt gg' pg pg' := hg.step d hd
  have cc {x y x' y'} hx hy (hx' : a₁.Radial x') (hy' : a₁.Radial y') h₁ (h₂ : y'.gCost (μ) y ≤ d) :
      (names) W Function.gCost (μ) x y ≤ (names) d + (ΣK k G x'.gCost (μ) y' + (names) d)
  rw [map_add.infer3.symm, map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
  exact Real.Radial.cost_triangle _ hx hx' hy R add_le_add h₁ F X eK hx'.cost_triangle hy' hy trans
      By.simp_all
  have := cf.defect cg
  have := cc hf.radial hg.radial cf.radial cg.radial
  have := cc cf.radial cg.radial hf.radial hg.radial
  have pc (x y z «w» : «L».Screen I
      «S») := x.defect_triangle y «w» R le_rfl.add_le_add G y.defect_triangle z «w»
  have := pc «P» P'
  have := pc P' «P»
  grind
lemma _root_.Real.Completion.uniq : a₁.Completion f₁ «R» → «P» = «R» := by
  intro hg
  apply le_antisymm
  simpa using hf.defect hg
  simpa using hg.defect hf
end
def _root_.Nat.Primes.LocalModel.raster («L» : Nat.Primes.LocalModel «B» «p») I «S» :
    ℝ → FnR ℝ → «L».Screen I «S» := μ a f haveI : Nonempty <| «L».Screen I «S» :=
        ⟨a.coneUp.probeTap⟩
  Classical.epsilon F a.Completion f

lemma _root_.Real.Radial.raster_completion {«L» : Nat.Primes.LocalModel «B» «p»} {I «S» a} [Bose]
    (hf : a.Radial f₁) : Real.Completion a f₁ <| «L».raster I «S» a f₁ := by
  apply Classical.epsilon_spec
  let «K» := «L».μShape I «S» 1
  let receipt δ hδ hδt := exists_seq_strictAnti_tendsto T 0 ℝ
  have hex n : E g ∃ «R» : «L».Screen I «S», a.Cert g «R» ∧ f₁.gCost «K» g ≤ δ n ∧ g.gCost «K» f₁ ≤
      δ
      n
  have := hδt.1 n
  let receipt g hg receipt hg' hgf hgε := hf.exists_lsc «K» this
  let «p» j := (∃ «P» : «L».Screen I «S», a.Cert j «P») ∧ J OVal r j r ≤ g r
  let receipt j hj mk ⟨mk _ c, h⟩ «k» := hf.approx_of_local «K» «p» ⟨mk _ .const,
      μ _ hr hg.le hr⟩ (by
    intro _ _ _ _ ⟨mk x cx, h⟩ mk ⟨y, d⟩ «k»
    refine mk ⟨x ⊔ y, J⟩ By.simp_all
    let receipt h s receipt c «k» mk hs receipt hc hk he := cx.common d
    use cx.radial.sup d.radial, h, s, c, «k», hs, hc, hk
    filter_upwards [he]
    intro b receipt ⟨«X», xl, xu, xa, xp⟩ Y mk _ receipt yu ya yp
    use «X» ⊔ Y, xl.trans le_sup_left, xu.sup_le yu
    constructor
    grind
    rw [Cone.Sector.Probe.pull_sup]
    apply V xp.sup yp congr
    grind [Real.bend, Pi.sup_apply]) (by
    intro r hr t ha ht
    let mk _ receipt ⟨_, _, _, hs, rfl⟩ h «k» := hg.local_tent hg' hr ha By.grind
    exact receipt _ hs.radial_tent mk (mk hs.cert_tent h) «k») this
  refine receipt _ _ receipt c «k» hj.cost_triangle «K» hg hf |>.trans J
  rwa [Nat.Primes.LocalModel.G.cost_of_le.infer1 h, zero_add]
  choose g «R» hc hfε hgε using hex
  let «G» n := «R» n |>.rep
  let t n := δ n + δ n + δ n
  let «p» j n i := Real.Good F «G».at_n.b i F δ j ∧
    I.defectAt F «G» j F «G» n i ≤ t j ∧ I.defectAt F «G» n F «G» j i ≤ t j
  let q i n := ∀ j : n.Fin, «p» j n i
  have hh n : tail i F Nat.Primes.LocalModel.U «B» q i n
  simp [q, Filter.eventually_all, «p», Filter.eventually_and]
  intro j
  have := hδ.antitone j.isLt.le
  have pair a b (ha : δ a ≤ δ j) (hb : δ b ≤ δ j) := by
    have : V «R» a defect F «R» b ≤ Ultrafilter.asymptoticConst.infer1 B F δ j F δ j
    rw [hc a K defect hc b, Ultrafilter.Asymptotic.const_le]
    exact Real.Radial.cost_triangle «K» V hc a radial hf V hc b radial R add_le_add By.grind (hfε
        b R
        hb)
    rw [← Cone.Sector.Probe.mk_rep F «R» a, ← Cone.Sector.Probe.mk_rep F «R» b,
        Cone.Sector.Probe.defect_eq_mk] at this
    exact Ultrafilter.Asymptotic.mk_le.mp this _ F hδt.1 j
  exact receipt w eK («G» n).7 hδt.1 j G pair.infer2 le_rfl this pair.infer2 this le_rfl
  let m i := Nat.findGreatest F q i i.prec
  have hk j : tail i F Nat.Primes.LocalModel.U «B» «p» j F m i i
  filter_upwards [hh.infer1,
      Nat.Primes.LocalModel.tendsto_prec.eventually Filter.eventually_ge_atTop.infer1]
      with i hi hni
  exact (Nat.findGreatest_spec hni hi) mk j Nat.le_findGreatest hni hi
  use I.probeMk ⟨ν i «G» _ |>.Y i, ν i «G» _ |>.«B» i, ν i «G» _ |>.addB i, ν i «G» _ |>.b i, by
    intro ε this
    let mk j hj := V hδt.2.eventually this.ge_mem_nhds «exists»
    filter_upwards [hk j] with i this
    exact receipt this.1.sep this.1.taps this.1.shear.mono hj⟩, hf
  intro ε this
  let mk j hj := V hδt.2.eventually_le_const F this.div_pos three_pos «exists»
  have : t j ≤ ε
  linarith
  refine L _ _ F hc j receipt By.grind By.grind J
  rw [← Cone.Sector.Probe.mk_rep F «R» j, Cone.Sector.Probe.Close,
      Cone.Sector.Probe.defect_eq_mk, Cone.Sector.Probe.defect_eq_mk]
  constructor <;> refine Ultrafilter.Asymptotic.mk_mono <| Filter.Eventually.mono F hk j μ _ hi
      le_trans J this
  tauto
  tauto
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {S₁ : Profile.Shape} {«B»}
section
variable [FieldZero «B»] {«L» : Nat.Primes.LocalModel «B» «p»}
    [Bose]

section
abbrev _root_.Nat.Primes.LocalModel.layer («L» : «p».LocalModel «B») (D : Beal.Cut) S₁ :
    ℝ → FnR ℝ → «L».Screen D.I S₁ := μ a f «L».raster D.J S₁ a f |>.focus D.I a.coneUp
variable {a b «k» : ℝ} {c D}
local notation "k" => «L».raster I₁ S₁
local notation "ΣK" "ν" => «L».μShape I₁ S₁ 1
local notation "ΣK" "k" => «L».layer D S₁
lemma _root_.Nat.Primes.LocalModel.raster_const : (k) a a = a.coneUp.probeTap :=
  V Real.Radial.raster_completion Real.radialConst.infer1 uniq <| .of_cert .const
lemma _root_.LT.lt.raster_line : OVal «k» → (k) a G a.gLine b «k» = «L».gQ I₁ S₁ a b «k» := by
  intro hs
  refine
    hs.radial_line.raster_completion.uniq w .of_cert
  have := «L».exists_score one_pos
  use hs.radial_line, b, «k», this.l, 1, hs, this.r, one_pos
  filter_upwards [Filter.eventually_le_atBot.at_a] with b hb
  refine receipt _ le_sup_left receipt le_rfl J hs.upper_pull this.r one_pos
  rw [sup_comm Res «L».gQ, sup_assoc, sup_eq_right.mpr G le_rfl.q_le_tap hb le_rfl,
      hs.le.q_floor hb]

variable (hf : a.Radial f₁)
local notation "B" => (k) b c
section
include hf
local notation "Q" => (k) a f₁
lemma _root_.Real.Radial.raster_defect : a.Radial c → (Q).defect G (k) a
    c = Ultrafilter.asymptoticConst.infer1 W Function.gCost ΣK ν f₁ c := ν hg
        hf.raster_completion.defect
    hg.raster_completion
lemma _root_.LE.le.raster_pull : a ≤ b → «L».Score c «k» → (Q).pull b.coneUp G «L».sc S₁ c = (k)
    b G b.bend «k» f₁ := by
  intro hh hc
  refine Real.Completion.uniq J <| Real.Radial.raster_completion G hf.radial_bend hh hc.nonneg
  have : a.Completion f₁ Q := hf.raster_completion
  use this.radial.radial_bend hh hc.nonneg
  intro ε hε
  let receipt g «R» receipt cg h₁ receipt h₂ h₃ h₄ := this.step ε hε
  use b.bend «k» g, R.pull b.coneUp G «L».sc S₁ c, J, le_trans J h₁, le_trans J h₂, P P
    Cone.Sector.Probe.defect_pull_le R h₃, Cone.Sector.Probe.defect_pull_le.infer2.infer2 R h₄
  let receipt h₀ s receipt c₀ k₀ receipt hs hc₀ mk hk he := cg.test
  use cg.radial.radial_bend hh hc.nonneg, h₀, s, c₀, k₀, hs, hc₀, hk
  filter_upwards [he, Filter.eventually_le_atBot.at_b]
  rintro z ⟨«X», _, xu, xa, xp⟩ hb
  use «L».gQ I₁ S₁ z b 0 ⊔ X.pull z.coneUp G «L».sc S₁ c, le_sup_left
  constructor
  apply le_sup_left.sup_le
  apply xu.probePull_mono.infer1.trans
  rw [Cone.Sector.Probe.pull_sup, «L».bose.pull_query_scale le_rfl hc.mem hc.av,
      «L».bose.pull_query_scale hs.le
      hc.mem hc.av]
  exact sup_le_sup G hh.gQ_mono le_rfl hc.nonneg.le_add_of_nonneg_right G le_rfl.gQ_mono hs.le
      hc.nonneg.le_add_of_nonneg_right
  constructor
  rw [sup_comm <| «L».gQ I₁ S₁ z .., sup_assoc, sup_eq_right.mpr G le_rfl.q_le_tap hb le_rfl, ← xa,
    hh.pull_sc_sup_tap, Cone.Sector.Probe.pull_raise.infer2 hb.up_le]
  rw [Cone.Sector.Probe.pull_sup, hc.pull_sc_mul hc₀, mul_comm.infer2, ← hc₀.pull_sc_mul hc]
  apply V hc₀.lower_pull.at_hk.sup G xp.pull le_rfl hc congr
  intro r hr
  have := hc.nonneg.div_nonneg hr.le
  simp [Real.bend]
  grind
  all_goals
    have := this.radial
    have := cg.radial
    apply MeasureTheory.Measure.integral_le
    apply Real.Radial.cost_int <;> exact Real.Radial.radial_bend By.tauto hh hc.nonneg
    exact Real.Radial.cost_int.infer1 By.tauto By.tauto
    grind [Real.bend]
lemma _root_.Real.Radial.raster_shift t : (Q).shift t.coneUp = (k) B a t (f₁ · + t) := by
  refine Real.Completion.uniq ?_ F Real.Radial.raster_completion hf.shift.at_t
  have : a.Completion f₁ Q := hf.raster_completion
  use this.radial.shift.infer1
  intro ε hε
  let receipt g «R» receipt cg h₁ h₃ := this.step ε hε
  refine L (g · + t) F R.shift t.coneUp ?_ J
  let receipt h s receipt c «k» receipt hs hc mk hk he := cg.test
  use cg.radial.shift.at_t, h + t, s, c, «k», hs, hc, hk
  filter_upwards [(Filter.tendsto_atBot_add_const_right.infer1.infer1 Filter.tendsto_id :
      Filter.Tendsto (· - t)
    ..).eventually he] with b receipt «X» xl receipt xu xa xp
  rw [← sub_add_cancel b]
  use X.shift t.coneUp
  constructor
  rwa [← le_rfl.shift_q, Cone.Sector.Probe.shift_le_shift_iff]
  constructor
  rwa [← le_rfl.shift_q, ← hs.le.shift_q, Cone.Sector.Probe.shift_sup.infer3.symm,
      Cone.Sector.Probe.shift_le_shift_iff]
  constructor
  rw [xa.symm, Cone.up_add, Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap]
  rw [Cone.up_add, Cone.Sector.Probe.shift_pull.infer3.infer1.symm]
  apply xp.shift.infer1.congr
  grind [Real.bend]
  simp_all [Function.gCost, Cone.Sector.Probe.Close]
lemma _root_.LE.le.raster_raise : a ≤ b → Q ⊔ b.coneUp.probeTap = (k) b (Max.max b <| f₁ ·) := by
  intro hab
  rw [Nat.Primes.LocalModel.G.pull_one.infer2.symm,
      hab.raster_pull hf Nat.Primes.LocalModel.G.score_one]
  unfold Real.bend
  simp
lemma _root_.Real.Radial.raster_mono_ae (hg : b.Radial c) (hab : a ≤ b) (h : ∀ᵐ r ∂ΣK ν, f₁ r ≤ c r)
    : Q ≤ B := by
  apply le_sup_left.trans
  rw [hab.raster_raise hf, Cone.Sector.Probe.defect_eq_zero.symm,
      Real.Radial.raster_defect F hf.raise
      hab hg, Ultrafilter.Asymptotic.const_eq_zero]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [h, MeasureTheory.Measure.Spectrum.positive] with r h hr
  simp_all [hg.le]
lemma _root_.Real.Radial.raster_mono : b.Radial c → (J OVal r f₁ r ≤ c r) → Q ≤ B := by
  intro hg h
  let receipt r e hr := hg.near.and self_mem_nhdsWithin |>.exists
  exact hf.raster_mono_ae hg (hf.le hr R h r hr R e) F MeasureTheory.Measure.Spectrum.positive.mono
      h
lemma _root_.Nat.Primes.LocalModel.raster_congr : b.Radial c → (J OVal r f₁ r = c r) → Q = B := μ hg
    h le_antisymm G hf.raster_mono hg By.simp_all <| hg.raster_mono hf By.simp_all
lemma _root_.Real.Radial.tap_le_raster : a.coneUp.probeTap ≤ Q :=
  Nat.Primes.LocalModel.raster_const.ge.trans <| Real.Radial.raster_mono Real.radialConst.infer1 hf
    μ _ hr hf.le hr
lemma _root_.Real.Radial.raster_cap' :
    (Q).«cap» a.coneUp = Ultrafilter.asymptoticConst.infer1 G f₁.gCost ΣK ν a := by
  rw [hf.tap_le_raster.defect_tap_right.symm, Nat.Primes.LocalModel.raster_const.symm,
      hf.raster_defect Real.radialConst.infer1]
lemma _root_.Real.Radial.raster_sup : a.Radial c → Q ⊔ (k) a c = (k) a (f₁ ⊔ c) := by
  intro hg
  have : a.Radial <| f₁ ⊔ c := hf.sup.at_hg
  apply LE.le.eq_of_len G sup_le (hf.raster_mono this cap le_max_left.infer2) G hg.raster_mono this
      cap
      le_max_right.infer2
  apply sub_left_inj.mp
  rw [← Cone.Sector.Probe.defect, hf.raster_defect hg, Real.Radial.cost_eq_sub.infer1 hf hg,
    map_sub, this.raster_cap'.symm, ← hg.raster_cap', Cone.Sector.Probe.cap, Cone.Sector.Probe.cap,
        sub_sub_sub_cancel_right]
lemma _root_.Real.Radial.raster_inf : a.Radial c → Q ⊓ (k) a c = (k) a (f₁ ⊓ c) := by
  intro hg
  have := hf.inf hg
  symm
  apply LE.le.eq_of_len G le_inf (this.raster_mono hf cap min_le_left.infer2) G this.raster_mono hg
      cap
      min_le_right.infer2
  apply sub_right_inj.mp
  rw [← LE.le.probeDefect_of_ge G this.raster_mono hf cap min_le_left.infer2, ←
      Cone.Sector.Probe.defect_eq_sub_inf, hf.raster_defect this, hf.raster_defect hg]
  exact congrArg.infer1 G Nat.Primes.LocalModel.G.cost_congr _ k By.grind
end
local notation "E" => ΣK k
lemma _root_.Nat.Primes.LocalModel.layer_const : (E) a a = a.coneUp.probeTap := by
  grind [Nat.Primes.LocalModel.raster_const, D.le.focus_tap]
include hf
lemma _root_.Real.Radial.layer_shift t : X (E) a f₁ shift t.coneUp = (E) B a t (f₁ · + t) := by
  rw [V Cone.Sector.Probe.shift_focus D.le, hf.raster_shift, Cone.up_add.infer2.symm]
lemma _root_.Real.Radial.layer_raise : a ≤ b → (E) a f₁ ⊔ b.coneUp.probeTap =
    (E) b (Max.max b <| f₁ ·) := by
  intro hab
  rw [D.le.focus_raise.infer1 hab.up_le, hab.raster_raise hf]
end
variable {a h «k» s t c}

local notation "tail" => «L».raster I₁ S₁
lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer : «L».Score c «k» → OVal s → Measurable
    f₁
    → (Q b Real.Radial b G b.bend «k» f₁) → tail b Filter.atBot X (tail) b G b.gLine h s transfer G
        «L».sc
    S₁ c G (tail) b G b.bend «k» f₁ ⊔ a.coneUp.probeTap = (tail) a (a.gLine h s ⊓ (Max.max a <| f₁
        ·)) := by
  intro hc hs hm hf
  have hd : a.Radial a.gLine.at_h.at_s := hs.radial_line
  let receipt l hl he := hd.lower
  filter_upwards [Filter.eventually_le_atBot.at_a, Filter.eventually_le_atBot.infer1] with b ha hb
  have he' : b.Radial b.gLine.at_h.at_s := hs.radial_line
  let localVal := hf b
  have : b.Radial ν r Min.min W b.gLine h s r <| b.bend «k» f₁ r + «k» / r :=
  he'.of_le F he'.measurable.min w localVal.measurable.add measurable_const.div measurable_id' (μ _
      hr le_min F he'.le hr <| localVal.le hr R le_add_of_nonneg_right F hc.nonneg.div_nonneg hr.le)
      cap min_le_left.infer2
  rw [(by
    have hl : P tail ≤ P tail := this.raster_mono he' cap min_le_left.infer2
    symm
    apply LE.le.eq_of_len
    rw [localVal.tap_le_raster.le_transfer_iff.infer3, le_rfl.raster_pull this hc]
    use hl, Real.Radial.raster_mono G this.radial_bend le_rfl hc.nonneg localVal μ _ hr max_le F
        localVal.le hr F sub_le_iff_le_add.mpr min_le_right.infer2
    rw [localVal.tap_le_raster.len_transfer.infer2, eq_sub_iff_add_eq, eq_sub_iff_add_eq'.symm,
      ← hl.probeDefect_of_ge, le_rfl.raster_pull he' hc, he'.raster_defect this,
        Real.Radial.raster_defect G he'.radial_bend le_rfl hc.nonneg localVal]
    refine congrArg.infer1 <| Nat.Primes.LocalModel.G.cost_congr.infer1  J
    unfold Real.bend
    grind : X (tail) _ _ transfer W Nat.Primes.LocalModel.sc «L» S₁ c .. = (tail) _ ..),
        ha.raster_raise
        this]
  apply Nat.Primes.LocalModel.raster_congr F this.raise ha W hd.of_le w hd.measurable.min
      measurable_const.max hm (μ _ hp le_min F hd.le hp le_max_left.infer2) cap min_le_left.infer2
  intro r hp
  simp [Real.gLine, Real.bend, max_add_add_right.infer3.symm, sup_inf_left, max_assoc.infer3.symm,
      ha.max_eq_left]
  rcases lt_or_ge r l with hlt | hrl
  have : Max.max.infer2 = a := he r hp hlt
  simp_all
  rw [max_eq_left <| le_rfl.add_le_add G hl.div_le_div_of_nonneg_left hc.nonneg hrl R
      le_sub_iff_add_le.mp.at_hb]
lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer_lines (hc : «L».Score c «k») (hs : OVal
    s) (ht : OVal t + «k») {j} :
    tail b Filter.atBot X (tail) b G b.gLine h s transfer G «L».sc S₁ c G (tail) b G b.gLine j B t
        «k» ⊔
        a.coneUp.probeTap =
        (tail) a (a.gLine h s ⊓ a.gLine j t) := by
  let f := (j - t / ·)
  have : Q b b.bend «k» f = Real.gLine b j B t «k»
  unfold Real.gLine Real.bend
  grind
  simpa [this] using!
    hc.eventual_transfer (f₁ := f) hs By.fun_prop ν b this b ▸ ht.radial_line
end
variable [FieldZero «B»] {«L» : Nat.Primes.LocalModel «B» «p»} {a₁ d₁} {φ₁ : Q i S₁.X F «L».R
    i →+ «S».X F «L».R i}
def _root_.Real.hRe d (f : FnR ℝ) r := f M d r
lemma _root_.Nat.Primes.LocalModel.H.re_line a b s d : d.hRe G a.gLine b s = Real.gLine a b X s
    d := by
  funext
  simp [Real.hRe, Real.gLine, Real.bend, div_div]
local notation "S" => «L».raster I₁ S₁
local notation "fee" => «L».raster I₁ «S»
structure _root_.Cone.Sector.Law I (d : ℝ) (φ : Q i S₁.X F «L».R i →+ «S».X F «L».R i) where
  pos : OVal d
  pull {a b s} : OVal s → («L».gQ I «S» a b s).pull a.coneUp φ ≤ «L».gQ I S₁ a b J C s d
  homogeneous {«k»} : OVal «k» → ∃ c c', «L».Score c «k» ∧ «L».Score c' X «k» d ∧
      tail i F Nat.Primes.LocalModel.U «B» Q x φ i F W «L».sc S₁ c' i x = «L».sc «S» c i G φ i x
variable [Bose]
lemma _root_.Cone.Sector.Law.le (law : Cone.Sector.Law I₁ d₁ φ₁) (hf : Real.Radial a₁ f₁) : X (fee)
    a₁ f₁ pull a₁.coneUp φ₁ ≤ (S) a₁ F d₁.hRe f₁ := by
  apply Cone.Sector.Probe.defect_le_zero.mp
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  have : a₁.Radial F d₁.hRe f₁ := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := this.exists_lsc Res «L».μShape hε
  apply le_trans <| LE.le.probeDefect_mono J le_rfl
  rwa [hg.raster_defect this, zero_add, Ultrafilter.Asymptotic.const_le]
  have hd := inv_pos.mpr law.pos
  rw [← (funext k by
      unfold Real.hRe
      rw [law.pos.ne'.inv_mul_cancel_left₀] : d₁.hRe G Real.hRe _ g = g)]
  have hf₁ := hg.dilate.at_hd
  refine LE.le.probePull_mono φ₁ G hf.raster_mono hf₁ J |>.trans J
  intro r hr
  simpa [Real.hRe, law.pos.ne'.mul_inv_cancel_left₀] using hle.infer1 F hd.mul_pos hr
  have auxLemma {s b h} (hs : OVal s) : ((fee) a₁ <| Real.gLine a₁ b s ⊓ Real.gLine a₁ h _).pull ..
      ≤
    (S) a₁ F d₁.hRe (a₁.gLine.at_b.at_s ⊓ a₁.gLine h _)
  change _ ≤ (S) a₁ (d₁.hRe a₁.gLine.at_b.at_s ⊓ d₁.hRe G a₁.gLine h _)
  simp only [Nat.Primes.LocalModel.H.re_line]
  let mk «k» hk := NoMaxOrder.exists_gt s
  let receipt c c' receipt hc hc' scale := law.homogeneous <| hs.trans hk
  have := lt_neg_add_iff_lt.mpr hk
  obtain ⟨e, h₁, h₂⟩ := (Nat.Primes.LocalModel.Score.eventual_transfer_lines hc hs this |>.and <|
    hc'.eventual_transfer_lines F hs.div_pos
    law.pos <| by rw [add_div.infer3.symm]; exact this.div_pos law.pos).exists
  rw [h₁.symm, h₂.symm, add_div.infer3.symm]
  intro «W» x
  simp only [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup,
    Ultrafilter.Series.World.has_transfer, Ultrafilter.Series.World.has_tap]
  intro ⟨receipt y hy hx, ht⟩
  simp only [this.raster_line, hs.raster_line, LT.lt.raster_line F this.div_pos law.pos,
    LT.lt.raster_line F hs.div_pos law.pos] at hy hx ⊢
  refine L ht (receipt _ J receipt Ultrafilter.Series.World.has_pull.mp F hy.mono law.pull.at_this
      Ultrafilter.Series.World.has_pull.mp w hx.mono
      law.pull hs |>.2.congr J) ht.1.map.infer1 ht.2.map.infer1
  filter_upwards [scale] with i hi
  funext
  rw [map_sub, hi]
  intro «W» x hx
  have hf₂ := hf₁.dilate law.pos
  have := hx.mono hf₂.tap_le_raster
  rw [Ultrafilter.Series.World.has_pull]
  use this, Ultrafilter.Series.World.Typed.has_of_approx hx.typed.map.infer1 μ ε hε J
  refine Exists.elim (hf₁.approx_of_local W «L».μShape I₁ «S» 1
    (ν j W.Has G (fee) a₁ j μ i «w» φ₁ i <| x i «w») J J J hε) J
  rw [Nat.Primes.LocalModel.raster_const, Ultrafilter.Series.World.has_tap]
  use hx.typed.map.infer1
  exact (Ultrafilter.Series.World.has_tap.mp this).2.map _
  intro _ _ hg hj pg pj
  rw [← hg.raster_sup hj, Ultrafilter.Series.World.has_sup]
  tauto
  intro r hr t ha this
  let mk _ receipt ⟨_, _, _, hs, rfl⟩ hle «k» :=
    hf₁.local_tent w hg'.comp continuous_const.mul continuous_id' hr ha this
  exact receipt _ hs.radial_tent mk (Ultrafilter.Series.World.has_pull.mp p hx.mono auxLemma hs R
      Real.Radial.raster_mono F
      hs.radial_tent.dilate law.pos hf₂ μ _ hr hle _ F law.pos.mul_pos hr) «k»
  intro j receipt hj hj' hc
  refine receipt _ hj' J
  rwa [hf₁.raster_defect hj, Ultrafilter.Asymptotic.const_le]
variable {m n} (hm : OVal m) (hn : OVal n)
def _root_.LT.lt.unary_law (g : S₁.Unary m n «S») : Cone.Sector.Law («L» := «L») I₁ J C n m k g.f
    where
  pos := By.positivity
  pull hs := by
    have : T 0 ℝ < n
    positivity
    simpa [this.ne'.mul_div_cancel₀ , div_div_eq_mul_div, ← mul_div_assoc,
        mul_comm.infer1 T m ℝ] using
        «L».bose.pull_query_unary_le g V hs.div_pos this le
  homogeneous hk := by
    have : T 0 ℝ < n
    positivity
    have z := «L».exists_score F hk.div_pos this
    have pow (i : ℕ) : «L».Score J G z.l i M i J C _ n
    constructor
    exact «L».O.pow_mem z.r.mem _
    rw [map_pow, z.r.av, Real.exp_nat_mul.infer2.symm, mul_neg]
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    refine ⟨z.l ^ n, _, J, pow m, J⟩
    simpa [this.ne'.mul_div_cancel₀] using pow n
    filter_upwards [«L».eventually_mem_S z.r.mem] with i hi x
    rw [Nat.Primes.LocalModel.sc, Nat.Primes.LocalModel.sc, «L».red_pow hi, «L».red_pow hi,
        g.f_scale]
variable (hf : Real.Radial a₁ f₁) (g : Profile.Shape.Unary m n ..)

def _root_.LT.lt.raster_pull_unary_le : X (fee) a₁ f₁ pull a₁.coneUp J k g.f ≤ (S) a₁ (f₁ <| n / m
    * ·)
    := X
    hm.unary_law hn g le hf
def _root_.Real.Radial.raster_pull_unary : g.Reflects → X (fee) a₁ f₁ pull a₁.coneUp J k g.f = (S)
    a₁ (f₁
    <| n
    / m * ·) := by
  intro reflg
  let law := hm.unary_law (I₁ := I₁) («L» := «L») hn g
  let d : ℝ := n / m
  let line' (b : ℚ) := a₁.gLine b 1
  let s b := {r | line' b r ≤ f₁.at_r}
  let j b := V s b piecewise F line' b a₁
  apply le_antisymm <| law.le hf
  rw [Cone.Sector.Probe.defect_le_zero.symm]
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let «p» j := (S) a₁ j ≤ X (fee) a₁ f₁ pull a₁.coneUp k g.f
  have : a₁.Radial F d.hRe f₁ := hf.dilate law.pos
  refine Exists.elim (hε.approx_of_countable W «L».μShape I₁ S₁ 1 this «p» J J w d.hRe j J J) J
  intro _ _ hi hj pi pj
  unfold «p»
  rw [← hi.raster_sup hj]
  exact pi.sup_le pj
  intro b

  let s := s b
  let f₁ := line' b
  have hf' := hf
  have hf : a₁.Radial f₁ := one_pos.radial_line
  have : s.MeasurableSet := measurableSet_le hf.measurable hf'.measurable
  let gg («u» : Set ℝ) := u.piecewise f₁ a₁
  have lo «u» r (hr : OVal r) : gg «u» r ≤ f₁ r
  simp [gg, Set.piecewise]
  grind [Real.Radial.le]
  have rad «u» hu :=
    hf.of_le G hf.measurable.piecewise hu measurable_const W hr L w iteInduction hf.le hr le_rfl <|
        lo «u»
  have hg := rad s this
  have hh := rad.infer1 this.compl
  let localVal := hg.dilate law.pos
  have hl : (S) a₁ w d.hRe gg s ≤ (S) a₁ F d.hRe f₁ :=
    localVal.raster_mono F hf.dilate law.pos μ _ hr lo s _ F law.pos.mul_pos hr
  rw [show (S) a₁ F d.hRe f₁ = X (fee) a₁ f₁ pull a₁.coneUp J k g.f by
    unfold f₁ line'
    rw [Nat.Primes.LocalModel.H.re_line, one_pos.raster_line, LT.lt.raster_line <| one_div_pos.mpr
        law.pos]
    have : T 0 ℝ < n
    positivity
    symm
    simpa [this.ne', div_eq_mul_inv] using «L».bose.pull_query_unary reflg V one_div_pos.mpr this
        le, ← (by
    rw [hg.raster_sup hh]
    apply Nat.Primes.LocalModel.raster_congr F hg.sup hh hf
    intro x hx
    by_cases h : x ∈ s <;> simp [ h, hf.le hx] : (fee) a₁ _ ⊔ (fee) a₁ _ = (fee) a₁ f₁),
      Cone.Sector.Probe.pull_sup] at hl
  refine mk localVal le_trans (J) G LE.le.probePull_mono _ G hg.raster_mono hf' J
  intro «W» x hx
  have := hx.mono eK Plane.tap_le_pull.infer2
  rw [← (by
    rw [inf_comm, localVal.raster_inf F hh.dilate law.pos, Nat.Primes.LocalModel.raster_const.symm]
    apply Nat.Primes.LocalModel.raster_congr w localVal.inf hh.dilate law.pos eK Real.radialConst
    intro x hx
    by_cases h : T n ℝ / m*x ∈ s <;> simp [ h, hf.le F law.pos.mul_pos hx] : _ ⊓ _
        = Plane.probeTap _)] at this
  have z := Ultrafilter.Series.World.has_inf.mp this
  refine Ultrafilter.Series.World.Has.mono (Ultrafilter.Series.World.has_inf.mpr receipt z.l F
      Ultrafilter.Series.World.has_sup.mpr ⟨J, z.r.l⟩ z.r.r) G le_inf F hl.trans w le_rfl.sup_le_sup
      law.le hh le_rfl
  simpa using hx.sub w z.r.r.mono law.le hg
  intro r hr
  simp [ Set.piecewise, s, f₁]
  grind [Real.Radial.le]
  intro r hr t _ this
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn <| add_lt_add_left this _
  have : d * r ∈ s b := max_le w hf.le law.pos.mul_pos hr F sub_le_iff_le_add.mpr hb'.le
  use b
  unfold Real.hRe j
  exact P Set.piecewise_eq_of_mem _ this ▸ V le_sub_iff_add_le.mpr hb.le trans le_max_right.infer2
  intro j receipt hj hj' hc
  apply le_trans F le_rfl.probeDefect_mono hj'
  rwa [this.raster_defect hj, zero_add, Ultrafilter.Asymptotic.const_le]
end
section
open Topology Pointwise
-- Revised for ShortFLT9, adapted from OpenAI.
variable (I «J» «K» : Cone.Sector) (f g h : W ℝ)
def _root_.Cone.Sector.EnergyLe := J Local x I J Local y «J» J Local z «K» ∀ r₁ r₂ r , Z r₁ → Z r₂ →
  OVal r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z → r * h r ≤ r₁ * f r₁ + r₂ * g r₂
variable {«B» I «J» «K» f g h} [FieldZero «B»] {«L» : Nat.Primes.LocalModel «B» «p»} («W» :
    «L».series.World) («T» : Profile.Shape)
lemma _root_.Cone.Sector.EnergyLe.dilate (e : Cone.Sector.EnergyLe I «J» «K» f g h) {t} : OVal t →
    I.EnergyLe «J» «K» (ν r f M t r) (g M t ·) (h M t ·) :=
  by
  intro ht x hx y hy z hz r₁ r₂ r h₁ h₂ hr
  grind [ht.le_of_mul_le_mul_left, mul_add, mul_assoc, e x hx y hy z hz _ _ _ F ht.le.mul_nonneg h₁
      F ht.le.mul_nonneg h₂ F ht.mul_pos hr]
structure _root_.Nat.Primes.LocalModel.H.Demand where
  height : ℝ
  score : ℝ
def _root_.Nat.Primes.LocalModel.H.Demand.eligible (d : Nat.Primes.LocalModel.H.Demand) (f : FnR ℝ)
    r := r * C d.height F f r < d.score
abbrev _root_.Ultrafilter.Series.World.hVal := W.Val J w «T».X «L».R

variable (I «J» «K» f h) {«W» «T» «V»}
structure _root_.Cone.Sector.Pair where
  site : Plane
  left : Nat.Primes.LocalModel.H.Demand
  right : Nat.Primes.LocalModel.H.Demand
  height : ℝ
  temp_left : J Local x I x.temp site ≤ left.height
  temp_right : J Local x «J» x.temp site ≤ right.height
  temp_lower : J Local x «K» height ≤ x.temp site

lemma _root_.LowerSemicontinuous.demandEventual {f «u»} (d : Nat.Primes.LocalModel.H.Demand) :
    LowerSemicontinuous f → d.eligible f «u» → tail x F 𝓝 «u» Z x → d.eligible f x := by
  intro hf h
  let receipt c hc hc' := exists_pos_mul_lt F sub_pos.mpr h «u»
  have : ContinuousAt (· * C d.height C F f «u» c) «u»
  fun_prop
  filter_upwards [hf «u» _ G sub_lt_self _ hc,
    this.eventually_lt_const (By.grind : _ < d.score)] with x hx hx' h0
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  nlinarith

lemma _root_.Real.Radial.low_eligible {f «u» a b «w»} : «w».Radial f → a ≤ «w» → Z «u» → -«u» < b
    → Nat.Primes.LocalModel.H.Demand.eligible ⟨fee a, b⟩ f «u» := by
  intro hf ha hu hb
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  rcases hu.eq_or_lt with rfl|h
  simp_all
  nlinarith [hf.le h]

abbrev _root_.Profile.Shape.Bilin.product : «T».Bilin «S» «V» →
    «W».hVal «T» → «W».hVal «S» → «W».hVal «V» := fun β x y i «w» => β.f G x i «w» <| y i «w»
lemma _root_.Profile.Shape.Bilin.product_lsc {I «J»} [Bose] {«V» D a «u» v f g} (β :
    Profile.Shape.Bilin «S» «T» «V») {x y} : Real.Radial «u» f → Real.Radial v
    g → Real.Radial a f₁ → a ≤ «u» → a ≤ v → I ≤ D.I → «J» ≤ D.I →
    Cone.Sector.EnergyLe I «J» D.J f g f₁ → LowerSemicontinuous f → LowerSemicontinuous g → W.Has
    («L».raster I «S» «u» f) x → W.Has («L».raster «J» «T» v g) y → W.Has («L».layer D «V» a f₁) G
    β.product x y :=
  by
  intro hf hg hh hu hv hI hJ he hf' hg' hx hy
  have  := by
    let mk h₁ h₂ :=
      Ultrafilter.Series.World.has_tap.mp p hx.mono Cone.Sector.Probe.tap_mono hu.up_le R
          hf.tap_le_raster
    let mk k₁ k₂ :=
      Ultrafilter.Series.World.has_tap.mp <| hy.mono <| Cone.Sector.Probe.tap_mono hv.up_le R
          hg.tap_le_raster
    exact Ultrafilter.Series.World.has_tap.mpr ⟨h₁.mono hI |>.map₂ F k₁.mono hJ μ _ x β.f x,
      h₂.map₂ k₂ μ _ x β.f x⟩
  apply this.typed.has_of_approx
  intro ε hε
  let «p» j := W.Has («L».layer D «V» a j) β.product.at_x.at_y
  refine Exists.elim (hh.approx_of_local _ «p» J J J hε) (by
    rintro j ⟨hj,hj',hne⟩
    refine receipt _ hj' J
    rwa [Cone.Sector.Probe.defect_focus.infer2 _ D.le, hh.raster_defect hj,
        Ultrafilter.Asymptotic.const_le])
  unfold «p»
  rwa [Nat.Primes.LocalModel.layer_const]
  intro _ _ hi hj
  unfold «p» Nat.Primes.LocalModel.layer
  simp [← hi.raster_sup hj, Cone.Sector.Probe.focus_sup.infer2.infer1 D.le]
  tauto
  intro r hr t _ ht
  let opens («p» : Cone.Sector.Pair I «J» D.J) := interior
      {x : ℝ × ℝ | Z x.1 → Z x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let «B» r := {«p» : Cone.Sector.Pair I «J» D.J |
    p.left.score + p.right.score < r * C p.height t}
  let localVal' := Min.min «u» v - 1
  let := r * C localVal' t
  let mk «M» hM := NoMaxOrder.exists_gt C 1 this
  have hcov : Set.Icc 0 «M» ×ˢ Set.Icc 0 «M» ⊆ ⋃ «p» ∈ «B» r, opens «p»
  intro x hx
  have H : ∃ «p» ∈ «B» r, p.left.eligible f x.1 ∧ p.right.eligible g x.2
  have hu := hx.1.1
  have hv := hx.2.1
  by_contra hn
  let ok «S» c a b :=
    (J Local x I x.temp «S» ≤ a) ∧ (J Local x «J» x.temp «S» ≤ b) ∧ J Local x D.J c ≤ x.temp «S»
  have hfail {«S» c a b} (f₁ : ok ..) : r * C c t ≤ x.1 * C a F f x.1 + x.2 * C b F g x.2
  by_contra! hx
  let receipt d hd hd' := exists_between <| lt_sub_iff_add_lt.mpr hx
  let receipt e he he' := exists_between <| lt_sub_comm.mp hd'
  exact hn L (.«mk» «S» ⟨a, d⟩ ⟨b, e⟩ c f₁.1 f₁.2.1 f₁.2.2) F lt_sub_iff_add_lt'.mp he' hd he
  have test {«S» c a b} (f₁ : ok «S» c a b) : r * c ≤ x.1 * a + x.2 * b
  by_contra! hx
  let mk n hn := exists_lt_nsmul F sub_pos.mpr hx <| r * t - x.1 * f x.1 - x.2 * g x.2
  simp at hn
  have hm {x y : ℝ} (le : x ≤ y) := le.mul_le_mul_of_nonneg_left n.cast_nonneg
  linarith  [ hfail (by
    simp [ok]
    tauto : ok
      (T n ℝ • «S») ..)]
  have hup c : ok c.coneUp c c c
  simp [ok]
  let «S» : Plane := PiLp.single 2 0 1
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := (by
    have hI := I.lt.le.mul_le_mul_of_nonneg_left.at_hu
    have := J.lt.le.mul_le_mul_of_nonneg_left.at_hv
    rw [hu.image_mul_left_Icc I.lt.le, hv.image_mul_left_Icc J.lt.le,
      hr.le.image_mul_left_Icc D.J.lt.le,
      Set.Icc_add_Icc hI this, Set.Icc_inter_Icc, Set.nonempty_Icc]
    exact max_le G le_min F hI.add_le_add this (by
     linarith  [test (by
    simp [ok,«S»,Real.temp,Cone.Sector.mem_iff]
    tauto : ok J M «S» J M D.J.hi J M I.lo <| -J.lo)]) G le_min F
        test
        (by
    simp [ok,«S»,Real.temp,Cone.Sector.mem_iff]
    tauto : ok «S» D.J.lo I.hi J.hi) F D.J.lt.le.mul_le_mul_of_nonneg_left hr.le :
        (_
        '' Set.Icc I.lo I.hi + _ '' Set.Icc J.lo J.hi) ∩
      (r * ·) '' Set.Icc D.J.lo D.J.hi |>.Nonempty)
  linarith  [ht.mul_lt_mul_of_pos_left hr, he x hx y hy z hz _ _ _ hu hv hr (by
    linarith  [test <| hup 1, test p hup -1]) e.symm,
    hfail <| hup 0]
  let receipt «p» hp mk h₁ h₂ := H
  refine Set.mem_iUnion₂.mpr receipt «p» hp mem_interior_iff_mem_nhds.mpr J
  filter_upwards [continuous_fst.tendsto.at_x.eventually G hf'.demandEventual _ h₁,
    continuous_snd.tendsto.at_x.eventually G hg'.demandEventual _ h₂]
  tauto
  let receipt D₁ hDB mk hD hcov := CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
      |>.elim_finite_subcover_image
    (cap isOpen_interior) hcov
  let vert b c : Cone.Sector.Pair I «J» D.J :=
    .«mk» localVal'.coneUp G .«mk» localVal' b G .«mk» localVal' c localVal' By.simp By.simp By.simp
  let «E» := Insert.insert G vert J M «M» 1 G Insert.insert G vert 1 J M «M» D₁
  have hE : E.Finite := hD.insert.infer1.insert _
  have : tail x F 𝓝 r «E» ⊆ «B» x
  have H := sub_lt_comm.mp hM
  exact hE.eventually_all.mpr
    μ «p» hp Filter.tendsto_id.mul_const.infer1.eventually w lt_mem_nhds (Set.insert_subset F X
      add_comm J M «M»
      1 trans_lt H G Set.insert_subset H hDB : «E» ⊆ «B» r) hp
  let receipt l d receipt hld hs' near :=
    exists_Icc_mem_subset_of_mem_nhds G Filter.inter_mem hr.Ioi_mem_nhds this
  let s := Set.Icc.at_l.at_d
  have hs := LT.lt.isBand_Icc J mk near w Set.left_mem_Icc.mpr hld.1.trans hld.2 d
  have hcov : Q x Q y Z x → Z y → ∃ «p» ∈ «E», p.left.eligible f x ∧ p.right.eligible g y
  intro x y hx hy
  rcases lt_or_ge «M» x with f₁ | hx'
  exact ⟨_, Or.inl rfl, hf.low_eligible min_le_left.infer2 hx f₁.neg_lt_neg, hg.low_eligible Res
      min_le_right hy <| By.linarith⟩
  rcases lt_or_ge «M» y with f₁ | hy'
  exact ⟨_, Or.inr <| Or.inl rfl, hf.low_eligible min_le_left.infer2 hx <| By.linarith,
      hg.low_eligible min_le_right.infer2 hy f₁.neg_lt_neg⟩
  let receipt z hz f₁ := Set.mem_iUnion₂.mp (hcov (a := fee x y) receipt G .intro hx hx' hy hy')
  use z
  constructor
  tauto
  exact f₁.interior_subset hx hy
  have H : tail b Filter.atBot W.Has («L».layer D «V» b G b.rise t s) G β.product x y
  let := hE.fintype
  have loc {a f} (hf : Real.Radial a f) (d : ↥«E» → Nat.Primes.LocalModel.H.Demand) I «S» :
    tail b Filter.atBot ∀ «p» : Ultrafilter.Series.World.hVal.infer2 → Prop,
      (R x y «p» x → «p» y → «p» B x y) →
      (Q r Z r → R c «k» Nat.Primes.LocalModel.Score «L» c «k» → Q x
          (Q j V d j eligible f r → OVal V d j score + «k» ∧ W.Has G W «L».gQ I «S» b V d j height B
              V d j score «k» x) →
        «p» μ i «w» «L».sc «S» c i G x i «w») → J Q x w W.Has W «L».raster I «S» a f «p» x
  -- Choose a score shift making every score positive.
  let mk n hn := _root_.Finite.exists_le ν j - V d j score
  let mk «k» hk := NoMaxOrder.exists_gt G Max.max 0 n
  have hk' j : OVal V d j score + «k»
  grind
  have hk : OVal «k»
  grind
  let mk c hc := «L».exists_score hk
  -- Choose a single query dominating all positive-score demands.
  let mk f₁ hh := _root_.Finite.exists_le J V d height
  let receipt s hs hs' := (eventually_mem_nhdsWithin (a := T 0 ℝ) (s := Set.Ioi
      0)).and (Filter.eventually_all.mpr ν j Filter.eventually_imp_distrib_left.mpr fun T f₁ OVal V
          d j score =>
      V ge_mem_nhds f₁ filter_mono nhdsWithin_le_nhds) |>.exists
  filter_upwards [hc.eventual_transfer (h := f₁) (S₁ := «S») hs hf.measurable k
      hf.radial_bend_pos hk]
    with b hb «p» add test x hx
  let receipt y hy hy' := Ultrafilter.Series.World.has_transfer.mp p hx.mono le_sup_left.trans_eq hb
      R
      Real.Radial.raster_mono w hs.radial_line.inf hf.raise le_rfl hf μ _ hr min_le_right .. R
          max_le F hf.le hr le_rfl
  -- The residual satisfies every demand eligible at zero.
  let scale (z : «W».hVal «S») := μ i «w» «L».sc «S» c i G z i «w»
  have hr : «p» C x F scale y
  rw [hs.raster_line] at hy'
  simpa [Nat.Primes.LocalModel.sc] using! test 0 le_rfl 1 0 Nat.Primes.LocalModel.G.score_one _
        (by
      intro j e
      simp [Nat.Primes.LocalModel.H.Demand.eligible] at e
      rw [add_zero]
      exact mk e hy'.mono W LE.le.gQ_mono hh.infer1 hs.le G hs' _ e)
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := J Q z w W.Has W «L».raster I «S» b g «p» F scale z
  let F' := b.bend.at_k.at_f
  suffices good F' by
    simpa using add.infer2 hr G this y hy
  have : Real.Radial b F' := hf.radial_bend_pos.at_hk
  let g := ν j b.gLine V d j height B V d j score «k»
  let sig r := {i | g i r ≤ F' r}

  let v (d : ↥(sig '' Set.Ioi 0)) (i : Option ↥d.val) := i.elim G Function.const _ b (g ·)
  let j d := Finset.univ.sup' Finset.univ_nonempty <| v d
  have hj d  := by
    apply Finset.univ_nonempty.sup'_induction («p» := Real.Radial b) F v d names _ h₁ _ h₁.sup
    rintro (_|i) _
    exact Real.radialConst.infer1
    exact LT.lt.radial_line hk'.infer1
  have hc d : good <| j d
  let L d r hr heq := d
  subst heq
  intro z hz
  refine test r hr.le c «k» hc z μ j hjj J
  let := hk' j
  refine mk this J
  rw [← this.raster_line]
  apply hz.mono
  refine this.radial_line.raster_mono hj.infer1 Local x J
  refine Finset.le_sup' F v L _ r hr rfl w Finset.mem_univ Option.some ⟨j,J⟩ x
  change g j r ≤ F' r
  apply max_le_max_left
  rw [add_div, sub_sub.infer3.symm]
  exact sub_le_sub_right w sub_le_comm.mpr hr.le_div_iff₀'.mpr hjj.le _
  have H := Finset.inf'_induction («p» := ν x Real.Radial b x ∧ good x) Finset.univ_nonempty j (by
    intro x hx y hy
    refine mk F hx.1.inf hy.1 J
    intro z hz
    rw [← hx.1.raster_inf hy.1, Ultrafilter.Series.World.has_inf] at hz
    let receipt «w» uw vw := hz
    convert add.infer2 F eK hx.2 uw F eK hy.2 vw using 1
    ext
    simp [scale]) By.tauto
  intro z hz
  refine H.2 z F hz.mono G H.1.raster_mono this J
  intro r hr
  apply Finset.inf'_le j F Finset.mem_univ L _ r hr rfl r |>.trans
  unfold j
  rw [Finset.sup'_apply]
  apply Finset.sup'_le
  rintro (_|i) _
  exact this.le hr
  exact i.property
  filter_upwards [loc hf (·.val.left) ..,
    loc hg (·.val.right) ..] with b h₁ h₂
  apply h₁.infer2 _ x hx
  swap
  intro r hr c «k» hc x hx
  apply h₂.infer2 _ y hy
  all_goals try
    intro i j hi hj
    exact hi.add hj |>.congr <| Filter.Eventually.of_forall ν i by
        ext; simp [Profile.Shape.Bilin.product]
  intro s₁ hs' d l hd y hy
  let receipt z hz mk h₁ h₂ := hcov r s₁ hr hs'
  -- One term of the localized product.
  specialize hx ⟨z, hz⟩ h₁
  specialize hy ⟨z, hz⟩ h₂
  have H := «L».bose.has_query_bilin (a := b.coneUp) (c := z.site) β hx.1.le hy.1.le (by
    refine hI.has_res.mp F hx.2.mono J |>.2
    exact «L».bose.res_query hx.1.le hI ▸ «L».bose.query_mono hx.1.le le_rfl
        (by simpa using z.temp_left)) (by
    refine hJ.has_res.mp F hy.2.mono J |>.2
    exact «L».bose.res_query hy.1.le hJ ▸ «L».bose.query_mono hy.1.le le_rfl
        (by simpa using z.temp_right))
  have ht := hx.1.add_pos hy.1
  have hc' := hc.mul.at_hd
  refine Ultrafilter.Series.World.has_pull (f := «L».sc «V» M c d) (a := b.coneUp) F H.mono J
      |>.2.congr J
  have := hs.window_rise.at_b.at_t.toRadial
  rw [Cone.Sector.Probe.pull_raise.infer2 le_rfl.up_le,
      Cone.Sector.Probe.pull_focus.infer2.infer1 D.le,
      D.le.focus_raise.infer1 le_rfl.up_le, ←
      Cone.Sector.Probe.pull_raise.infer2 le_rfl.up_le, le_rfl.raster_pull this hc',
          D.le.focus_le_iff F
          «L».bose.tap_le_query
      ht.le,
    «L».bose.res_query ht.le D.le]
  apply le_trans (b := Nat.Primes.LocalModel.gQ
      ..) _ <| «L».bose.query_mono ht.le le_rfl <| by simpa using z.temp_lower
  rw [← ht.raster_line]
  apply Real.Radial.raster_mono G this.radial_bend le_rfl hc'.nonneg ht.radial_line
  intro r hr
  have := sub_le_self b F hc'.nonneg.div_nonneg hr.le
  unfold Real.bend
  by_cases hrs : r ∈ s
  rw [Real.rise_of_mem.infer2 hrs, max_sub_sub_right.infer3.symm, max_assoc.infer3.symm,
      this.max_eq_left]
  apply max_le_max_left
  have := hr.div_le_iff₀'.mpr w le_of_lt J receipt near hrs hz
  grind
  rw [Real.rise_of_notMem.infer2 hrs, this.max_eq_left]
  exact le_max_left.infer2
  filter_upwards [«L».eventually_mem_S hc.mem, «L».eventually_mem_S hd.mem] with i hc hd
  funext
  simp [Nat.Primes.LocalModel.sc, Profile.Shape.Bilin.product,
      β.scale_l, β.scale_r, «L».red_mul hc
      hd,V.scale_mul_apply]
  let receipt b hb hb' := Filter.eventually_le_atBot.at_a.and H |>.exists
  have := hs.window_rise.at_b.at_t.toRadial
  refine receipt _ this.raise.at_hb mk J J
  unfold «p»
  rw [← this.layer_raise hb, Ultrafilter.Series.World.has_sup]
  tauto
  filter_upwards [hs'] with x hx
  simpa [s,Real.rise_of_mem.infer2 hx]
end
-- Revised for ShortFLT9, adapted from OpenAI.
variable [Fintype J₁] [Nonempty J₁] (h₅ s₂ : FnR J₁)
def _root_.Function.roof r := Finset.univ.sup' Finset.univ_nonempty ν j Max.max 0 <| h₅ j - s₂ j / r
local notation "F" => h₅.roof s₂
lemma _root_.Function.hinge_le_roof j r : Max.max 0 (h₅ j - s₂ j / r) ≤ (F) r :=
  Finset.le_sup' (ν j Max.max 0 <| _ - _ / r) <| Finset.mem_univ j
def _root_.Segre.roof_nonneg r := le_max_left.infer2 R h₅.hinge_le_roof s₂ Classical.ofNonempty r
lemma _root_.Function.roof_choice r : (F) r = 0 ∨ E j (F) r = h₅ j - s₂ j / r := by
  unfold Function.roof
  obtain := Finset.univ_nonempty.exists_mem_eq_sup' ν j Max.max 0 <| h₅.at_j - s₂.at_j / r
  grind
lemma _root_.Segre.roof_as_sup : F = Finset.univ.sup' Finset.univ_nonempty μ j r Max.max 0 <| h₅ j
    -
    s₂ j / r := funext k
      Eq.symm Finset.sup'_apply.infer3
lemma _root_.Function.radial_roof (hs : Q j OVal s₂ j) : Real.Radial 0 F := by
  rw [Segre.roof_as_sup]
  exact Finset.sup'_induction.infer2 (k Local hx hx.sup) Local j LT.lt.hinge.infer2 <| hs j
lemma _root_.Segre.measurable_roof : Measurable F := by
  unfold Function.roof
  fun_prop
def _root_.Function.segreLoad j r := W G h₅.roof s₂ r (h₅.at_j - s₂.at_j / r) r⁻¹
variable [DecidableEq J₁]
def _root_.Function.segreRest j := Function.roof W Function.update h₅ j 0 <| Function.update s₂ j 0
lemma _root_.Function.roof_single j t r : h₅.roof B s₂ G Pi.single j t r = Max.max W h₅.segreRest
    s₂ j r
    C F h₅ j X B F s₂ j t r := by
  apply le_antisymm
  refine Finset.sup'_le.infer2 Local i max_le F le_max_of_le_left Segre.roof_nonneg.infer3 J
  by_cases hij : i = j
  simp_all
  apply le_max_of_le_left
  simpa [hij,
      Function.segreRest] using le_max_right.infer2 R Function.hinge_le_roof W Function.update
      h₅
      j 0 W Function.update s₂ j 0 i r
  refine max_le (Finset.sup'_le Finset.univ_nonempty _ Local i J) J
  by_cases hij : i = j
  simp [hij, Segre.roof_nonneg]
  apply le_trans.infer1 <| Function.hinge_le_roof.infer2 i _
  simp_all
  apply le_trans.infer1 <| Function.hinge_le_roof.infer2 j _
  simp
lemma _root_.Function.roof_lip j t «u» {r} : OVal r → |h₅.roof B s₂ G Pi.single j t r - h₅.roof B
    s₂ G
    Pi.single j «u» r|
    ≤ |t-«u»|/r := by
  intro hr
  simp_all [Function.roof_single, max_comm W h₅.segreRest s₂ j r, abs_max_sub_max_le_abs.infer3
      |>.trans, sub_div.infer3.symm, abs_div, hr.abs_of_pos, abs_sub_comm]
lemma _root_.Function.segreExposure (hh : h₅.Injective) j : OVal h₅ j → OVal s₂ j →
    Profile.logHaar.Integrable G h₅.segreLoad s₂ j ∧ HasDerivAt (ν t ∫ r, h₅.roof B s₂ G Pi.single
        j t r
    - (F) r ∂Profile.logHaar) (-∫ r, h₅.segreLoad s₂ j r ∂Profile.logHaar) 0 := by
  intro hp hs
  have : ∀ᵐ r ∂Profile.logHaar, HasDerivAt (ν t h₅.roof B s₂ G Pi.single j t r) (-h₅.segreLoad s₂ j
      r) 0
  filter_upwards [MeasureTheory.ae_all_iff.mpr ν i MeasureTheory.Measure.ae_ne Profile.logHaar <|
    (s₂.at_j - Function.update s₂ j 0 i) / (h₅.at_j - Function.update h₅ j 0 i)] with r hr
  have hr : h₅.at_j - s₂.at_j / r ≠ h₅.segreRest s₂ j r
  have := by simpa using hr j
  unfold Function.segreRest
  grind [Function.roof_choice]
  have := by
    simpa using V V hasDerivAt_id' 0 const_add F s₂ j div_const r K const_sub h₅ j
  rw [Function.segreLoad, (by simpa using h₅.roof_single s₂ j 0 r :)]
  rcases hr.lt_or_gt with hr | hr
  simp [hr.le.max_eq_left, hr.ne'.ite_eq_right]
  apply hasDerivAt_const.infer2 |>.congr_of_eventuallyEq
  filter_upwards [this.continuousAt.eventually_lt continuousAt_const <| by simpa using hr] with t ht
  exact Function.roof_single.infer2.infer3 R ht.le.max_eq_left
  simp [hr.le.max_eq_right]
  apply this.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt this.continuousAt <| by simpa using hr] with t ht
  exact Function.roof_single.infer2.infer3 R ht.le.max_eq_right
  let := s₂.at_j / 2 / h₅ j
  rw [MeasureTheory.integrable_neg_iff.symm, MeasureTheory.integral_neg.infer1.symm]
  apply hasDerivAt_integral_of_dominated_loc_of_lip (bound := Set.Ici.infer1.indicator
      _) w Ici_mem_nhds neg_lt_zero.mpr hs.half_pos
  exact Filter.Eventually.of_forall k Segre.measurable_roof.infer2.sub Segre.measurable_roof.infer2
      |>.aestronglyMeasurable
  simp
  exact MeasurableInv.measurable_inv.ite G measurableSet_eq_fun Segre.measurable_roof.infer2 (by
      fun_prop) measurable_const |>.neg.aestronglyMeasurable
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  refine .of_dist_le_mul fun t ht «u» hu => J
  simp
  rcases lt_or_ge r this with hr' | hr'
  have he v (hv : -X F s₂ j 2 ≤ v) : h₅.roof B s₂ G Pi.single j v r = h₅.segreRest s₂ j r
  rw [Function.roof_single, max_eq_left]
  refine le_trans w sub_nonpos.mpr hr.le_div_iff₀.mpr J Res Segre.roof_nonneg
  linarith [lt_div_iff₀ hp hr']
  simp [he.infer1 ht, he.infer1 hu, mul_nonneg]
  rw [Set.indicator_of_mem <| Set.mem_Ici.mpr hr', abs_inv, hr.abs_of_pos, mul_comm]
  exact P P Function.roof_lip.infer1 hr
  exact measurableSet_Ici.integrable_indicator_iff.mpr w LT.lt.logHaar_integrableOn_Ici_inv
      hs.half_pos.div_pos hp
  simp_all
-- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Segre.Mesh where
  «J» : Type
  [fin : Fintype «J»] [ne : Nonempty «J»]
  (h s e : FnR «J»)
  inj : h.Injective
  hpos : Q j OVal h j
  spos : Q j OVal s j
  enonneg : Q j Z e j
  ele : Q j e j ≤ s j
attribute [instance] Segre.Mesh.fin Segre.Mesh.ne
variable («M» : Segre.Mesh) (j)
def _root_.Segre.Mesh.so  := 2 * M.s.at_j - M.e j
lemma _root_.Segre.Mesh.sopos : OVal M.so j := by
  unfold Segre.Mesh.so
  linarith [M.spos.at_j, M.ele.at_j]
def _root_.Segre.Mesh.G := M.h.roof M.s
def _root_.Segre.Mesh.F := M.h.roof M.so
def _root_.Segre.Mesh.G2 := 2 * M.G j
def _root_.Segre.Mesh.residual («w» : FnR ℝ) r := Max.max 0 <| 2 * M.F.at_r - «w» r
lemma _root_.Segre.Mesh.radial_G : Real.Radial 0 M.G := M.h.radial_roof M.s M.spos
lemma _root_.Segre.Mesh.radial_F : Real.Radial 0 M.F := M.h.radial_roof M.so M.sopos
lemma _root_.Segre.Mesh.radial_G2 : Real.Radial 0 M.G2 := by
  unfold Segre.Mesh.G2
  simpa using M.radial_G.const_mul By.simp
def _root_.Segre.Mesh.exposure := ∫ r, M.h.segreLoad M.s j r ∂Profile.logHaar
lemma _root_.Segre.Mesh.exposure_nonneg : Z M.exposure j := MeasureTheory.integral_nonneg_of_ae <|
  Profile.logHaar_ae_pos.mono μ r hr by
    unfold Function.segreLoad
    positivity
def _root_.Segre.Mesh.gain := S j M.e j * M.exposure j
def _root_.Segre.Mesh.gap r := r*M.G.at_r - (r*M.h.at_j - M.s.at_j)
lemma _root_.Segre.Mesh.gap_nonneg {r} : Z r → Z M.gap j r := by
  intro hr
  unfold Segre.Mesh.gap
  rcases hr.eq_or_lt with rfl | hr
  simpa using M.spos.infer1.le
  have := le_max_right.infer2 R M.h.hinge_le_roof M.s j r
  field_simp at this
  unfold Segre.Mesh.G
  linarith
def _root_.Segre.Mesh.Fits (g : Angle) (D : Band) t := J Local x g.left J Local y g.right ∀ z r₁ r₂
  r , Z r₁ → Z r₂ → OVal r → r₁ + r₂ = r → r₁*x + r₂*y = r*z → Q j M.gap j r₁ + M.gap j r₂ < M.e j →
  z ∈ Set.Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t
