import OAI.NumberTheory.Beal.Profile.RasterDensity
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.
section

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {L : Nat.Primes.LocalModel «B» «p»} {I «J» «S»}
  {a h «k»  : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "ΣK" "k" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
local notation "K" => L.μShape I «S» 1
/-- Completion of the correspondence. -/
structure _root_.Real.Completion a f («P» : L.Screen I «S»)  where
  radial : Real.Radial a f
  step ε : OVal ε → ∃ g «R»,
      a.Cert g «R» ∧ f.gCost (K) g ≤ ε ∧ g.gCost (K) f ≤ ε ∧ R.Close «P» F ΣK k ε

variable [Bose]
section
def _root_.Real.Completion.of_cert : a.Cert f «P» → a.Completion f «P» := by
  intro hf
  use hf.radial, μ ε hε receipt _ _ mk hf J
  simp [Cone.Sector.Probe.Close, hε.le]

variable (hf : a.Completion f «P»)
include hf
lemma _root_.Real.Completion.defect : a.Completion g «R» → P.defect «R» = ΣK k G f.gCost K g := by
  intro hg
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  simp only [zero_add]
  intro ε hε
  let d := ε / 4
  have hd : OVal d
  positivity
  have : d + d + d + d = ε
  grind
  let receipt f' P' receipt cf ff receipt ff' pf pf' := hf.step d hd
  let receipt g' R' receipt cg gg receipt gg' pg pg' := hg.step d hd
  have cc {x y x' y' } hx hy
      (hx' : a.Radial x') (hy' : a.Radial y') h₁  (h₂ : y'.gCost (K) y ≤ d) :
      ΣK k W Function.gCost K x y ≤ ΣK k d + (ΣK k G x'.gCost K y' + ΣK k d)
  rw [← map_add, ← map_add, Ultrafilter.Asymptotic.const_le]
  exact Real.Radial.cost_triangle (K) hx hx' hy R add_le_add h₁ <| hx'.cost_triangle (K) hy' hy
      |>.trans <|
      by simp_all
  have := cf.defect cg
  have := cc hf.radial hg.radial cf.radial cg.radial
  have := cc cf.radial cg.radial hf.radial hg.radial
  have pc (x y z «w» : L.Screen I
      «S») := x.defect_triangle y «w» R le_rfl.add_le_add G y.defect_triangle z «w»
  have := pc «P» P'
  have := pc P' «P»
  grind

lemma _root_.Real.Completion.uniq : a.Completion f «R» → «P» = «R» := by
  intro hg
  apply le_antisymm
  simpa using hf.defect hg
  simpa using hg.defect hf

end
end

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
/-- Interpret a physical profile directly by completion, arbitrary off the radial domain. -/
def _root_.Nat.Primes.LocalModel.raster (L : Nat.Primes.LocalModel «B» «p») I «S» :
    ℝ → FnR ℝ → L.Screen I «S» := μ a f haveI : Nonempty <| L.Screen I «S» := ⟨a.coneUp.probeTap⟩
  Classical.epsilon F a.Completion f

open Classical in
lemma _root_.Real.Radial.raster_completion {L : Nat.Primes.LocalModel «B» «p»} {I «S»
    a f} [Bose]
    (hf : a.Radial f) : Real.Completion a f <| L.raster I «S» a f :=
  by
  apply Classical.epsilon_spec
  let «K» := L.μShape I «S» 1
  let receipt δ hδ hδt := exists_seq_strictAnti_tendsto T 0 ℝ
  have hex n : E g ∃ «R» : L.Screen I «S», a.Cert g «R» ∧ f.gCost «K» g ≤ δ n ∧
      g.gCost «K» f ≤ δ n
  have hε := hδt.1 n
  let receipt g hg receipt hg' hgf hgε := hf.exists_lsc «K» hε
  let «p» j := (∃ «P» : L.Screen I «S», a.Cert j «P») ∧ J OVal r j r ≤ g r
  let receipt j hj mk ⟨mk _ c, h⟩ «k» := hf.approx_of_local «K» «p» ⟨mk _ .const,
      μ _ hr hg.le hr⟩ (by
    intro _ _ _ _ ⟨mk x cx, h⟩ mk ⟨y, d⟩ «k»
    refine mk (mk (x ⊔ y) J) by simp_all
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
    let mk _ receipt ⟨_, _, _, hs, rfl⟩ h «k» := hg.local_tent hg' hr ha (by grind)
    exact receipt _ hs.radial_tent mk (mk hs.cert_tent h) «k») hε
  refine receipt _ _ receipt c «k» hj.cost_triangle «K» hg hf |>.trans J
  rwa [Nat.Primes.LocalModel.G.cost_of_le _ h, zero_add]
  choose g «R» hc hfε hgε using hex
  let «G» n := «R» n |>.rep
  let t n := δ n + δ n + δ n
  let «p» j n i := Real.Good F V «G» n b i F δ j ∧
    I.defectAt F «G» j F «G» n i ≤ t j ∧ I.defectAt F «G» n F «G» j i ≤ t j
  let q i n := ∀ j : n.Fin, «p» j n i
  have hh n : tail i F Nat.Primes.LocalModel.U «B» q i n
  simp only [q, Filter.eventually_all, «p», Filter.eventually_and]
  intro j
  have h := hδ.antitone j.isLt.le
  have pair a b (ha : δ a ≤ δ j) (hb : δ b ≤ δ j) := by
    have : V «R» a defect F «R» b ≤ Ultrafilter.asymptoticConst _ B F δ j F δ j
    rw [hc a K defect hc b, Ultrafilter.Asymptotic.const_le]
    exact Real.Radial.cost_triangle «K» V hc a radial hf V hc b radial R add_le_add (by grind) (hfε
        b R
        hb)
    rw [← Cone.Sector.Probe.mk_rep F «R» a, ← Cone.Sector.Probe.mk_rep F «R» b,
        Cone.Sector.Probe.defect_eq_mk] at this
    exact Ultrafilter.Asymptotic.mk_le.mp this _ F hδt.1 j
  exact receipt G («G» n).7 _ F hδt.1 j G P pair le_rfl h P pair h le_rfl
  let m i := Nat.findGreatest F q i i.prec
  have hk j : tail i F Nat.Primes.LocalModel.U «B» «p» j F m i i
  filter_upwards [hh _, Nat.Primes.LocalModel.tendsto_prec.eventually <| Filter.eventually_ge_atTop
      _] with i hi hni
  exact (show q .. from Nat.findGreatest_spec hni hi) mk j Nat.le_findGreatest hni hi
  use I.probeMk ⟨ν i «G» _ |>.Y i, ν i «G» _ |>.«B» i, ν i «G» _ |>.addB i, ν i «G» _ |>.b i, by
    intro ε hε
    let mk j hj := V hδt.2.eventually hε.ge_mem_nhds «exists»
    filter_upwards [hk j] with i h
    exact receipt h.1.sep h.1.taps h.1.shear.mono hj⟩, hf
  intro ε hε
  let mk j hj := V hδt.2.eventually w ge_mem_nhds hε.div_pos (by norm_num : OVal (3:ℝ)) «exists»
  have : t j ≤ ε := by linarith
  refine ⟨_,_,hc j,by grind,by grind,J⟩
  rw [← (Cone.Sector.Probe.mk_rep _ : Cone.Sector.probeMk .. = «R» j), Cone.Sector.Probe.Close,
      Cone.Sector.Probe.defect_eq_mk, Cone.Sector.Probe.defect_eq_mk]
  constructor <;> refine Ultrafilter.Asymptotic.mk_mono <| Filter.Eventually.mono F hk j μ _ hi
      le_trans J this
  tauto
  tauto
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
section
section

variable {«B» } [Field «B»] [CharZero «B»] {«p» }
  {«L» : Nat.Primes.LocalModel «B» «p»} {I «J» } {«S» : Profile.Shape}

section
abbrev _root_.Nat.Primes.LocalModel.layer («L» : «p».LocalModel «B») (D : Beal.Cut) «S» :
    ℝ → FnR ℝ → L.Screen D.I «S» := μ a f L.raster D.J «S» a f |>.focus D.I a.coneUp

variable {a b «k» s  : ℝ} {f g : ℝ → ℝ} {c D } [Bose]
local notation "K" => L.raster I «S»
local notation "ΣK" "ν" => L.μShape I «S» 1
local notation "ΣK" "k" => L.layer D «S»
lemma _root_.Nat.Primes.LocalModel.raster_const : K a a = a.coneUp.probeTap :=
  V Real.Radial.raster_completion eK Real.radialConst uniq <| .of_cert .const
lemma _root_.LT.lt.raster_line : OVal s → K a G a.gLine b s = «L».gQ I «S» a b s := by
  intro hs
  refine
    hs.radial_line.raster_completion.uniq F .of_cert J
  let mk c hc := «L».exists_score one_pos
  use hs.radial_line, b, s, c, 1, hs, hc, one_pos
  filter_upwards [Filter.eventually_le_atBot a] with b hb
  refine receipt _ le_sup_left receipt le_rfl J hs.upper_pull hc one_pos
  rw [sup_comm <| «L».gQ I «S» b .., sup_assoc, sup_eq_right.mpr G le_rfl.q_le_tap hb le_rfl,
      hs.le.q_floor hb]
section
variable (hf : a.Radial f)
include hf
lemma _root_.Real.Radial.raster_defect : a.Radial g → X K a f defect G K a
    g = Ultrafilter.asymptoticConst _ W Function.gCost ΣK ν f g := ν hg hf.raster_completion.defect
    hg.raster_completion

lemma _root_.LE.le.raster_pull : a ≤ b → «L».Score c «k» → X K a f pull b.coneUp G «L».sc «S» c = K
    b G b.bend «k» f := by
  intro hh hc
  refine Real.Completion.uniq J <| Real.Radial.raster_completion G hf.radial_bend hh hc.nonneg
  have : a.Completion f G K a f := hf.raster_completion
  use this.radial.radial_bend hh hc.nonneg
  intro ε hε
  let receipt g «R» receipt cg h₁ receipt h₂ h₃ h₄ := this.step ε hε
  refine ⟨b.bend «k» g, R.pull b.coneUp G L.sc «S» c, J,
    le_trans J h₁, le_trans J h₂,
    P P Cone.Sector.Probe.defect_pull_le R h₃,
    P P Cone.Sector.Probe.defect_pull_le R h₄⟩
  let receipt h₀ s receipt c₀ k₀ receipt hs hc₀ mk hk he := cg.test
  use cg.radial.radial_bend hh hc.nonneg, h₀, s, c₀, k₀, hs, hc₀, hk
  filter_upwards [he, Filter.eventually_le_atBot b]
  rintro z ⟨«X», _, xu, xa, xp⟩ hb
  use L.gQ I «S» z b 0 ⊔ X.pull z.coneUp G «L».sc «S» c, le_sup_left
  constructor
  apply le_sup_left.sup_le
  apply V xu.probePull_mono _ trans
  rw [Cone.Sector.Probe.pull_sup, L.bose.pull_query_scale le_rfl hc.mem hc.av,
      L.bose.pull_query_scale hs.le
      hc.mem hc.av]
  exact sup_le_sup G hh.gQ_mono le_rfl hc.nonneg.le_add_of_nonneg_right G le_rfl.gQ_mono hs.le
      hc.nonneg.le_add_of_nonneg_right
  constructor
  rw [sup_comm <| L.gQ I «S» z .., sup_assoc,
    sup_eq_right.mpr G le_rfl.q_le_tap hb le_rfl,
    ← xa, hh.pull_sc_sup_tap,  P Cone.Sector.Probe.pull_raise hb.up_le]
  rw [Cone.Sector.Probe.pull_sup, hc.pull_sc_mul hc₀, mul_comm .., ← hc₀.pull_sc_mul hc]
  apply V V hc₀.lower_pull hk sup G xp.pull le_rfl hc congr
  intro r hr
  have := hc.nonneg.div_nonneg hr.le
  simp  [Real.bend, add_div]
  grind
  all_goals
    have := this.radial
    have := cg.radial
    apply MeasureTheory.Measure.integral_le
    apply Real.Radial.cost_int <;> exact Real.Radial.radial_bend (by tauto) hh hc.nonneg
    exact Real.Radial.cost_int _ (by tauto) <| by tauto
    grind [Real.bend]

lemma _root_.Real.Radial.raster_shift t :
    X K a f shift t.coneUp = K B a t (f · + t) := by
  refine Real.Completion.uniq (J) w Real.Radial.raster_completion hf.shift t
  have : a.Completion f G K a f := hf.raster_completion
  use this.radial.shift _
  intro ε hε
  let receipt g «R» receipt cg h₁ mk h₂ h₃ := this.step ε hε
  refine ⟨(g · + t), R.shift t.coneUp, J, J, J, J⟩
  let receipt h s receipt c «k» receipt hs hc mk hk he := cg.test
  use cg.radial.shift t, h + t, s, c, «k», hs, hc, hk
  filter_upwards [(P Filter.tendsto_atBot_add_const_right Filter.tendsto_id : Filter.Tendsto (· - t)
    ..).eventually he] with b hb
  rw [← sub_add_cancel b t]
  let receipt «X» xl receipt xu xa xp := hb
  use X.shift t.coneUp
  constructor
  rwa [← le_rfl.shift_q, Cone.Sector.Probe.shift_le_shift_iff]
  constructor
  rwa [← le_rfl.shift_q, ← hs.le.shift_q, ← Cone.Sector.Probe.shift_sup,
      Cone.Sector.Probe.shift_le_shift_iff]
  constructor
  rw [← xa, Cone.up_add, Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap]
  rw [Cone.up_add, ← Cone.Sector.Probe.shift_pull]
  apply V xp.shift t congr
  grind [Real.bend]
  all_goals simp_all [Function.gCost, Cone.Sector.Probe.Close]

lemma _root_.LE.le.raster_raise : a ≤ b → K a f ⊔ b.coneUp.probeTap = K b (Max.max b <| f ·) := by
  intro hab
  rw [← Nat.Primes.LocalModel.G.pull_one, hab.raster_pull hf Nat.Primes.LocalModel.G.score_one]
  unfold Real.bend
  simp

lemma _root_.Real.Radial.raster_mono_ae (hg : b.Radial g) (hab : a ≤ b) (h
    : ∀ᵐ r ∂ΣK ν, f r ≤ g r) :
    K a f ≤ K b g := by
  apply le_sup_left (b := Plane.probeTap _).trans
  rw [hab.raster_raise hf, ← Cone.Sector.Probe.defect_eq_zero, Real.Radial.raster_defect F hf.raise
      hab hg,
    Ultrafilter.Asymptotic.const_eq_zero]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [h, MeasureTheory.Measure.Spectrum.positive] with r h hr
  exact max_eq_right p sub_nonpos.mpr max_le F hg.le hr h

lemma _root_.Real.Radial.raster_mono : b.Radial g → (J OVal r f
    r ≤ g r) → K a f ≤ K b g := by
  intro hg h
  let receipt r e hr := hg.near.and self_mem_nhdsWithin |>.exists
  exact hf.raster_mono_ae hg (hf.le hr R h r hr R e) F MeasureTheory.Measure.Spectrum.positive.mono
      h
lemma _root_.Nat.Primes.LocalModel.raster_congr : b.Radial g → (J OVal r f r = g r) → K a f = K
    b g := μ hg h le_antisymm G hf.raster_mono hg (by simp_all) <| hg.raster_mono hf <| by simp_all

lemma _root_.Real.Radial.tap_le_raster : a.coneUp.probeTap ≤ K a f := by
  rw [← Nat.Primes.LocalModel.raster_const]
  exact Real.Radial.raster_mono eK Real.radialConst hf μ _ hr hf.le hr

lemma _root_.Real.Radial.raster_cap' :
    X K a f «cap» a.coneUp = Ultrafilter.asymptoticConst _ G f.gCost (ΣK ν) a := by
  rw [← hf.tap_le_raster.defect_tap_right, ← Nat.Primes.LocalModel.raster_const,
      hf.raster_defect eK Real.radialConst]

lemma _root_.Real.Radial.raster_sup : a.Radial g → K a f ⊔ K a g = K
    a (f ⊔ g) := by
  intro hg
  have : a.Radial <| f ⊔ g := hf.sup hg
  apply LE.le.eq_of_len G sup_le (hf.raster_mono this cap le_max_left ..) G hg.raster_mono this cap
      le_max_right ..
  apply sub_left_inj.mp
  rw [← Cone.Sector.Probe.defect, hf.raster_defect hg, Real.Radial.cost_eq_sub ΣK ν hf hg,
    map_sub, ← this.raster_cap', ← hg.raster_cap', Cone.Sector.Probe.cap, Cone.Sector.Probe.cap,
        sub_sub_sub_cancel_right]

lemma _root_.Real.Radial.raster_inf : a.Radial g → K a f ⊓ K a g = K
    a (f ⊓ g) := by
  intro hg
  have  := hf.inf hg
  symm
  apply LE.le.eq_of_len G le_inf (this.raster_mono hf cap min_le_left ..) G this.raster_mono hg cap
      min_le_right ..
  apply sub_right_inj (a := K a f |>.len).mp
  rw [← LE.le.probeDefect_of_ge G this.raster_mono hf cap min_le_left .., ←
      Cone.Sector.Probe.defect_eq_sub_inf,
      hf.raster_defect this, hf.raster_defect hg]
  exact congrArg _ G Nat.Primes.LocalModel.G.cost_congr _ k by
    grind
end

lemma _root_.Nat.Primes.LocalModel.layer_const : ΣK k a a = a.coneUp.probeTap := by
  rw [Nat.Primes.LocalModel.layer, Nat.Primes.LocalModel.raster_const, D.le.focus_tap _]

variable (hf : a.Radial f)
include hf
lemma _root_.Real.Radial.layer_shift t :
    X ΣK k a f shift t.coneUp = ΣK k B a t (f · + t) := by
  rw [P Cone.Sector.Probe.shift_focus _ D.le, hf.raster_shift, ← Cone.up_add]

lemma _root_.Real.Radial.layer_raise : a ≤ b → ΣK k a f ⊔ b.coneUp.probeTap =
    ΣK k b (Max.max b <| f ·) := by
  intro hab
  rw [D.le.focus_raise _ hab.up_le, hab.raster_raise hf]

end

variable [Bose]
end

variable {«B» } [Field «B»] [CharZero «B»] {«p» }
  {«L» : Nat.Primes.LocalModel «B» «p»} {I «J» «S» }
  {a  h «k» s t : ℝ} {c } {f g : ℝ → ℝ} [Bose]

def _root_.Real.transferred «k» (f g : FnR ℝ) r := Min.min F f r <| g r + «k» / r

local notation "K" => L.raster I «S»

lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer : «L».Score c «k» → OVal s
    → Measurable f → (Q b Real.Radial b G b.bend «k» f) →
    tail b Filter.atBot X K b G b.gLine h s transfer G «L».sc «S» c G K b G b.bend «k» f ⊔
        a.coneUp.probeTap =
        K a (a.gLine h s ⊓ (Max.max a <| f ·)) := by
  intro hc hs hm hf
  have hd : a.Radial G a.gLine h s := hs.radial_line
  let receipt l hl he := hd.lower
  filter_upwards [Filter.eventually_le_atBot a, Filter.eventually_le_atBot _] with b ha hb
  have he' : b.Radial G b.gLine h s := hs.radial_line
  let localVal := hf b
  have : b.Radial P «k».transferred :=
  he'.of_le F he'.measurable.min w localVal.measurable.add measurable_const.div measurable_id' (μ _
      hr
      le_min F he'.le hr <|
          localVal.le hr R le_add_of_nonneg_right F hc.nonneg.div_nonneg hr.le) cap
      min_le_left ..
  rw [(by
    have hl : P K ≤ P K := this.raster_mono he' cap min_le_left ..
    symm
    apply LE.le.eq_of_len
    rw [P localVal.tap_le_raster.le_transfer_iff _, le_rfl.raster_pull this hc]
    use hl, Real.Radial.raster_mono G this.radial_bend le_rfl hc.nonneg localVal μ _ hr max_le F
        localVal.le hr F sub_le_iff_le_add.mpr Res min_le_right
    rw [P localVal.tap_le_raster.len_transfer, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← hl.probeDefect_of_ge,
      le_rfl.raster_pull he' hc, he'.raster_defect this,
        Real.Radial.raster_defect G he'.radial_bend le_rfl hc.nonneg localVal]
    refine congrArg _ <| Nat.Primes.LocalModel.G.cost_congr _ μ r hr J
    unfold Real.bend Real.transferred
    grind : X K _ _ transfer W Nat.Primes.LocalModel.sc «L» «S» c .. = K _ ..), ha.raster_raise
        this]
  apply Nat.Primes.LocalModel.raster_congr F this.raise ha W hd.of_le w hd.measurable.min
      measurable_const.max hm (μ _ hp
      le_min F hd.le hp Res le_max_left) cap min_le_left ..
  intro r hp
  simp [Real.transferred, Real.gLine, Real.bend, ← max_add_add_right, sup_inf_left, ← max_assoc,
      ha.max_eq_left]
  rcases lt_or_ge r l with hlt | hrl
  have : Max.max .. = a := he r hp hlt
  simp_all
  rw [max_eq_left <| le_rfl.add_le_add G hl.div_le_div_of_nonneg_left hc.nonneg hrl R
      le_sub_iff_add_le.mp hb]

lemma _root_.Nat.Primes.LocalModel.Score.eventual_transfer_lines (hc : «L».Score c «k») (hs : OVal
    s) (ht : OVal t + «k») {j } :
    tail b Filter.atBot X K b G b.gLine h s transfer G «L».sc «S» c G K b G b.gLine j B t «k» ⊔
        a.coneUp.probeTap =
        K a (a.gLine h s ⊓ a.gLine j t) := by
  let f := (j - t / ·)
  have : Q b b.bend «k» f = Real.gLine b j B t «k»
  intro ; funext
  dsimp  [ Real.bend, Real.gLine]
  grind
  simpa only [this] using!
    hc.eventual_transfer (f := f) hs (by fun_prop) ν b F this b ▸ ht.radial_line
end

variable {«B» } [Field «B»] [CharZero «B»] {«p» }
  {«L» : Nat.Primes.LocalModel «B» «p»} {I «J» } {«S» «T» : Profile.Shape} {a d f }
def _root_.Real.hRe d (f : FnR ℝ) r := f <| d * r
lemma _root_.Nat.Primes.LocalModel.H.re_line a b s d : d.hRe G a.gLine b s = Real.gLine a b J C s d
    := by
  funext
  simp only [Real.hRe, Real.gLine, Real.bend, div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : Q i S.X F L.R i →+ T.X F L.R i)
local notation "K" => L.raster I «S»
local notation "L" => L.raster I «T»
/-- Rescale degree `d`. -/
structure _root_.Cone.Sector.Law I (d : ℝ) (φ : Q i S.X F L.R i →+ T.X F L.R i)  where
  pos : OVal d
  pull {a b s } : OVal s → («L».gQ I «T» a b s).pull a.coneUp φ ≤ «L».gQ I «S» a b J C s d
  homogeneous {«k» } : OVal «k» → ∃ c c', «L».Score c «k» ∧ «L».Score c' J C «k» d ∧
      tail i F Nat.Primes.LocalModel.U «B» Q x φ i («L».sc «S» c' i x) = «L».sc «T» c i G φ i x

variable {φ} [Bose]
section
variable (law : Cone.Sector.Law I d φ)
include law

variable (hf : Real.Radial a f)
include hf
lemma _root_.Cone.Sector.Law.le : X L a f pull a.coneUp φ ≤ K a F d.hRe f := by
  rw [← Cone.Sector.Probe.defect_eq_zero]
  refine le_antisymm (Ultrafilter.Asymptotic.le_of_forall_le_add_const μ ε hε J) P
      Cone.Sector.Probe.defect_nonneg
  have : a.Radial F d.hRe f := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := this.exists_lsc Res L.μShape hε
  apply le_trans <| LE.le.probeDefect_mono  J le_rfl
  rwa [hg.raster_defect this, zero_add, Ultrafilter.Asymptotic.const_le]
  have hd := inv_pos.mpr law.pos
  rw [← (funext k by
      unfold Real.hRe; rw [law.pos.ne'.inv_mul_cancel_left₀] : d.hRe G Real.hRe _ g = g)]
  have  := hg.dilate hd
  refine LE.le.probePull_mono φ G hf.raster_mono this J |>.trans J
  intro r hr
  simpa  [Real.hRe, law.pos.ne'.mul_inv_cancel_left₀] using hle _ F hd.mul_pos hr
  have auxLemma {s b h } (hs : OVal s) :
    (L a <| Real.gLine a b s ⊓ Real.gLine a h _).pull .. ≤
      K a F d.hRe (a.gLine b s ⊓ a.gLine h _)
  change _ ≤ K a (d.hRe G a.gLine b s ⊓ d.hRe G a.gLine h _)
  rw [Nat.Primes.LocalModel.H.re_line, Nat.Primes.LocalModel.H.re_line]
  let mk «k» hk := NoMaxOrder.exists_gt s
  let receipt c c' receipt hc hc' scale := law.homogeneous <| hs.trans hk
  have : OVal -s + «k»
  linarith
  obtain ⟨e, h₁, h₂⟩ :=
    (Nat.Primes.LocalModel.Score.eventual_transfer_lines hc hs this |>.and <|
        hc'.eventual_transfer_lines F hs.div_pos
        law.pos <| by rw [← add_div]; exact this.div_pos law.pos).exists
  rw [← h₁, ← h₂, ← add_div]
  intro «W» x
  rw [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_sup,
      Ultrafilter.Series.World.has_sup,
    Ultrafilter.Series.World.has_transfer, Ultrafilter.Series.World.has_transfer,
        Ultrafilter.Series.World.has_tap, Ultrafilter.Series.World.has_tap]
  intro mk ⟨y, hy, hx⟩ ht
  rw [this.raster_line, hs.raster_line]
  rw [LT.lt.raster_line F this.div_pos law.pos] at hy
  rw [LT.lt.raster_line F hs.div_pos law.pos] at hx
  refine ⟨ht, receipt _ J receipt Ultrafilter.Series.World.has_pull.mp w hy.mono law.pull this
      (Ultrafilter.Series.World.has_pull.mp w hx.mono
      law.pull hs).2.congr J, ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext
  rw [map_sub, hi]
  have hf := this
  let := Real.hRe d⁻¹ g
  have hf' : LowerSemicontinuous this := hg'.comp F continuous_const.mul continuous_id'
  intro «W» x hx
  have hf₂  := hf.dilate law.pos
  have := hx.mono hf₂.tap_le_raster
  rw [Ultrafilter.Series.World.has_pull]
  use this, Ultrafilter.Series.World.Typed.has_of_approx eK hx.typed.map μ ε hε J
  let «p» j := W.Has G L a j μ i «w» φ i <| x i «w»
  suffices E j Real.Radial .. ∧ «p» j ∧ Function.gCost .. ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine receipt _ hj' J
    rwa [hf.raster_defect hj, Ultrafilter.Asymptotic.const_le]
  apply hf.approx_of_local _ «p» _ _ _ hε
  unfold «p»
  rw [Nat.Primes.LocalModel.raster_const, Ultrafilter.Series.World.has_tap]
  use hx.typed.map _
  exact (Ultrafilter.Series.World.has_tap.mp this).2.map _
  intro _ _ hg hj pg pj
  unfold «p»
  rw [← hg.raster_sup hj, Ultrafilter.Series.World.has_sup]
  tauto
  intro r hr t ha this
  let mk _ receipt ⟨_, _, _, hs, rfl⟩ hle «k» := hf.local_tent hf' hr ha this
  exact receipt _ hs.radial_tent mk (Ultrafilter.Series.World.has_pull.mp p hx.mono auxLemma hs R
      Real.Radial.raster_mono F
      hs.radial_tent.dilate law.pos hf₂ μ _ hr hle _ F law.pos.mul_pos hr) «k»

end

variable {m n } (hm : OVal m) (hn : OVal n)

def _root_.LT.lt.unary_law (g : «S».Unary m n «T») : Cone.Sector.Law («L» := «L») I J C n m k g.f
    where
  pos := by positivity
  pull  hs := by
    have : T 0 ℝ < n
    positivity
    simpa  [this.ne'.mul_div_cancel₀ _, div_div_eq_mul_div, ← mul_div_assoc,
        mul_comm _ (m : ℝ)] using
      L.bose.pull_query_unary_le g V hs.div_pos this le
  homogeneous  hk := by
    have : T 0 ℝ < n
    positivity
    let mk c hc := «L».exists_score F hk.div_pos this
    have pow (i : ℕ) : «L».Score J G c i <| i * ( _ / n)
    constructor
    exact L.O.pow_mem hc.mem _
    rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    refine ⟨c ^ n, _, J, pow m, J⟩
    simpa  [this.ne'.mul_div_cancel₀ _] using pow n
    filter_upwards [L.eventually_mem_S hc.mem] with i hi x
    rw [Nat.Primes.LocalModel.sc, Nat.Primes.LocalModel.sc, L.red_pow hi, L.red_pow hi, g.f_scale]

section
variable (hf : Real.Radial a f) (g : Profile.Shape.Unary m n ..)
include hf
def _root_.LT.lt.raster_pull_unary_le :
    X L a f pull a.coneUp J k g.f ≤ K a (f <| n / m * ·) :=
  X hm.unary_law hn g le hf

def _root_.Real.Radial.raster_pull_unary : g.Reflects → X L a f pull
    a.coneUp J k g.f = K a (f <| n / m * ·) :=
  by
  intro reflg
  let law := hm.unary_law (I := I) («L» := «L») hn g
  let d : ℝ := n / m
  let line' (b : ℚ) := a.gLine b 1
  let s b := {r | line' b r ≤ f r}
  let j b := V s b piecewise F line' b a
  apply le_antisymm <| law.le hf
  rw [← Cone.Sector.Probe.defect_le_zero]
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let «p» j := K a j ≤ X L a f pull a.coneUp J k g.f
  have : a.Radial F d.hRe f := hf.dilate law.pos
  refine Exists.elim (hε.approx_of_countable W L.μShape I «S» 1 this «p» J J w d.hRe j J J) J
  intro _ _ hi hj pi pj
  unfold «p»
  rw [← hi.raster_sup hj]
  exact pi.sup_le pj
  intro b
  classical
  let s := s b
  let f := line' b
  have hf' := hf
  have hf : a.Radial f := one_pos.radial_line
  have : s.MeasurableSet := measurableSet_le hf.measurable hf'.measurable
  let gg («u» : Set ℝ) := u.piecewise f a
  have lo «u» r (hr : OVal r) : gg «u» r ≤ f r
  simp [gg, Set.piecewise]
  grind [Real.Radial.le]
  have rad «u» hu  :=
    hf.of_le G hf.measurable.piecewise hu measurable_const (μ _ hr iteInduction F hf.le hr k
        le_rfl) F lo «u»
  have hg := rad s this
  have hh := rad _ this.compl
  let localVal := hg.dilate law.pos
  have hl : K a w d.hRe gg s ≤ K a F d.hRe f :=
    localVal.raster_mono F hf.dilate law.pos μ _ hr lo s _ F law.pos.mul_pos hr
  rw [show K a F d.hRe f = X L a f pull a.coneUp J k g.f by
    unfold f line'
    rw [Nat.Primes.LocalModel.H.re_line, one_pos.raster_line, LT.lt.raster_line <| one_div_pos.mpr
        law.pos]
    have : T 0 ℝ < n
    positivity
    symm
    simpa [this.ne', div_eq_mul_inv, d
        ] using L.bose.pull_query_unary reflg V
        one_div_pos.mpr this le, ← (by
    rw [hg.raster_sup hh]
    apply Nat.Primes.LocalModel.raster_congr F hg.sup hh hf
    intro x hx
    by_cases h : x ∈ s <;> simp [gg, h, hf.le hx] : L a _ ⊔ L a _ = L a f),
      Cone.Sector.Probe.pull_sup] at hl
  refine mk localVal le_trans (J) G LE.le.probePull_mono _ G hg.raster_mono hf' J
  intro «W» x hx
  have := hx.mono eK P Plane.tap_le_pull
  rw [← (by
    rw [inf_comm, localVal.raster_inf F hh.dilate law.pos, ← Nat.Primes.LocalModel.raster_const]
    apply Nat.Primes.LocalModel.raster_congr w localVal.inf hh.dilate law.pos eK Real.radialConst
    intro x hx
    by_cases h : T n ℝ / m*x ∈ s <;> simp [gg, h, hf.le F law.pos.mul_pos hx, Real.hRe] : _ ⊓ _
        = Plane.probeTap _)] at this
  let receipt y hy hz := Ultrafilter.Series.World.has_inf.mp this
  refine Ultrafilter.Series.World.Has.mono (Ultrafilter.Series.World.has_inf.mpr receipt y F
      Ultrafilter.Series.World.has_sup.mpr ⟨J, hy⟩ hz) G le_inf F hl.trans w le_rfl.sup_le_sup
      law.le hh le_rfl
  simpa using hx.sub w hz.mono law.le hg
  intro r hr
  simp [gg, Set.piecewise, s, f]
  grind [Real.Radial.le]
  intro r hr t _ this
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn <| add_lt_add_left this _
  have : d * r ∈ s b := max_le w hf.le law.pos.mul_pos hr F sub_le_iff_le_add.mpr hb'.le
  use b
  unfold Real.hRe j
  exact P Set.piecewise_eq_of_mem _ this ▸ V le_sub_iff_add_le.mpr hb.le trans Res le_max_right
  intro j receipt hj hj' hc
  apply le_trans F le_rfl.probeDefect_mono hj'
  rwa [this.raster_defect hj, zero_add, Ultrafilter.Asymptotic.const_le]
end
end

section
open Topology Pointwise

-- Revised for ShortFLT9, adapted from OpenAI.

variable (I «J» «K» : Cone.Sector) (f g h : ℝ → ℝ)
/-- If two momenta in sectors `I` and `J` sum to one in `K`, the output
energy is at most the sum of input energies.

We include zero radii (zero energy); slope sectors are closed. -/
def _root_.Cone.Sector.EnergyLe :=
  J Local x I J Local y «J» J Local z «K» ∀ r₁ r₂ r ,
    Z r₁ → Z r₂ → OVal r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂

section
variable {I «J» «K» f g h}
lemma _root_.Cone.Sector.EnergyLe.dilate (e : Cone.Sector.EnergyLe I «J» «K» f g h) {t } : OVal t →
    I.EnergyLe «J» «K» (ν r f <| t
    * r) (g <| t * ·) (h <| t * ·) :=
  by
  intro ht x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply ht.le_of_mul_le_mul_left _
  simp only [mul_add, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ F ht.le.mul_nonneg h₁ F ht.le.mul_nonneg h₂ F ht.mul_pos hr
  grind
  grind

/-- Additive localization for binary products. -/
structure _root_.Nat.Primes.LocalModel.H.Demand where
  height : ℝ
  score : ℝ

/-- A demand is eligible at a radius if the target energy strictly
exceeds the affine energy. This includes the test at zero. -/
def _root_.Nat.Primes.LocalModel.H.Demand.eligible (d : Nat.Primes.LocalModel.H.Demand) (f : FnR ℝ)
    r   := r * C d.height F f r < d.score

end
variable {«B»} [Field «B»] [CharZero «B»] {«p»} {«L» : Nat.Primes.LocalModel «B» «p»} («W» :
    L.series.World) («S» : Profile.Shape)
abbrev _root_.Ultrafilter.Series.World.hVal := W.Val J w S.X L.R

variable {D : Type} («W» : L.series.World)
/-- `x` is ready at radius `r` if it has all eligible queries,
with scores shifted by `k` to account for a scalar. -/
def _root_.Ultrafilter.Series.World.hReady I  «S» f
    (d : D → Nat.Primes.LocalModel.H.Demand) b r «k»  (x : «W».hVal «S»)  :=
  Q j V d j eligible f r →
    OVal V d j score + «k» ∧ W.Has (L.gQ I «S» b V d j height <| V d j score + «k») x

/-- A simultaneous pair of demands, and separating site. -/
structure _root_.Cone.Sector.Pair where
  site : Plane
  left : Nat.Primes.LocalModel.H.Demand
  right : Nat.Primes.LocalModel.H.Demand
  height : ℝ
  temp_left : J Local x I x.temp site ≤ left.height
  temp_right : J Local x «J» x.temp site ≤ right.height
  temp_lower : J Local x «K» height ≤ x.temp site

def _root_.Cone.Sector.Pair.reaches {I «J» «K»} («p» : Cone.Sector.Pair I «J» «K») r t   :=
  p.left.score + p.right.score < r * C p.height t

lemma _root_.LowerSemicontinuous.demandEventual {f «u»} (d : Nat.Primes.LocalModel.H.Demand) :
    LowerSemicontinuous f → d.eligible f
    «u» → tail x F 𝓝 «u» Z x →
    d.eligible f x :=
  by
  intro hf h
  have : Continuous ν y «u» * C d.height y
  fun_prop
  let receipt y hy hy' := ((show ∀ᶠ y in 𝓝[<] f «u», y < f «u» from self_mem_nhdsWithin).and
    <| V V this.tendsto _ eventually F gt_mem_nhds h filter_mono nhdsWithin_le_nhds).exists
  filter_upwards [hf «u» y hy, (by fun_prop : Continuous (· * C d.height y)).tendsto
    _ K eventually gt_mem_nhds hy'] with x hx hx' h0
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  nlinarith

/-- Low vertical site for tails. -/
def _root_.Cone.Sector.vertical (a b c : ℝ) : Cone.Sector.Pair I «J» «K» :=
  ⟨a.coneUp, .«mk» a b, .«mk» a c, a, by simp, by simp, by simp⟩

lemma _root_.Real.Radial.low_eligible {f «u»} {a b «w» } : «w».Radial f → a ≤ «w»
    → Z «u» → -«u» < b →
    Nat.Primes.LocalModel.H.Demand.eligible ⟨a - 1, b⟩ f «u» :=
  by
  intro hf ha hu hb
  unfold Nat.Primes.LocalModel.H.Demand.eligible
  rcases hu.eq_or_lt with h|h
  simp [← h] at *
  assumption
  dsimp only
  nlinarith [hf.le h]

variable {«S» «W»}
abbrev _root_.Ultrafilter.Series.World.Val.hScale : «B» → «W».hVal «S» → «W».hVal
    «S» := fun c x i «w» => L.sc «S» c i G x i «w»

abbrev _root_.Profile.Shape.Bilin.product {«T» «V»} {«W» : L.series.World} : «S».Bilin «T» «V» →
    «W».hVal «S»
    → «W».hVal «T» → «W».hVal «V» :=
  fun β x y i «w» => β.f G x i «w» <| y i «w»

lemma _root_.Profile.Shape.Bilin.product_lsc {I «J» «S»} [Bose] {«T» «V» D} {«W» : L.series.World}
    {a «u» v f g h} (β : Profile.Shape.Bilin «S» «T» «V») {x y} : Real.Radial «u» f → Real.Radial v
    g →
    Real.Radial a h → a ≤ «u» → a ≤ v → I ≤ D.I → «J» ≤ D.I →
    Cone.Sector.EnergyLe I «J» D.J f g h → LowerSemicontinuous f → LowerSemicontinuous g → W.Has
    (L.raster I «S» «u» f) x → W.Has (L.raster «J» «T» v g) y → W.Has (L.layer D «V» a h) G
        β.product x y :=
  by
  intro hf hg hh hu hv hI hJ he hf' hg' hx hy
  have  := by
    let mk h₁ h₂ :=
      Ultrafilter.Series.World.has_tap.mp <| hx.mono <| Cone.Sector.Probe.tap_mono hu.up_le R
          hf.tap_le_raster
    let mk k₁ k₂ :=
      Ultrafilter.Series.World.has_tap.mp <| hy.mono <| Cone.Sector.Probe.tap_mono hv.up_le R
          hg.tap_le_raster
    exact Ultrafilter.Series.World.has_tap.mpr ⟨h₁.mono hI |>.map₂ F k₁.mono hJ μ _ x β.f x,
      h₂.map₂ k₂ μ _ x β.f x⟩
  apply this.typed.has_of_approx
  intro ε hε
  let «p» j := W.Has (L.layer D «V» a j) G β.product x y
  refine Exists.elim (hh.approx_of_local _ «p» J J J hε) (by
    rintro j ⟨hj,hj',hne⟩
    refine receipt _ hj' J
    rwa [P Cone.Sector.Probe.defect_focus _ D.le, hh.raster_defect hj,
        Ultrafilter.Asymptotic.const_le])
  unfold «p»
  rwa [Nat.Primes.LocalModel.layer_const]
  intro _ _ hi hj
  unfold «p» Nat.Primes.LocalModel.layer
  rw [← hi.raster_sup hj, P Cone.Sector.Probe.focus_sup _ D.le, Ultrafilter.Series.World.has_sup]
  tauto
  intro r hr t _ ht
  let opens («p» : Cone.Sector.Pair I «J» D.J) := interior
      {x : ℝ × ℝ | Z x.1 → Z x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let «B» := {«p» : Cone.Sector.Pair I «J» D.J | p.reaches r t}
  let localVal' := Min.min «u» v - 1
  let := r * C localVal' t
  let mk «M» hM := NoMaxOrder.exists_gt <| 1 - this
  have hcov : Set.Icc 0 «M» ×ˢ Set.Icc 0 «M» ⊆ ⋃ «p» ∈ «B», opens «p»
  intro x hx
  have H : ∃ «p» ∈ «B», p.left.eligible f x.1 ∧ p.right.eligible g x.2
  have hu := hx.1.1
  have hv := hx.2.1
  by_contra hn
  let ok «S» c a b :=
    (J Local x I x.temp «S» ≤ a) ∧ (J Local x «J» x.temp «S» ≤ b) ∧ J Local x D.J c ≤ x.temp «S»
  have hfail {«S» c a b} (h : ok ..) : r * C c t ≤ x.1 * C a F f x.1 + x.2 * C b F g x.2
  by_contra! hx
  let receipt d hd hd' := exists_between <| lt_sub_iff_add_lt.mpr hx
  let receipt e he he' := exists_between <| lt_sub_comm.mp hd'
  exact hn ⟨.«mk» «S» ⟨a, d⟩ ⟨b, e⟩ c h.1 h.2.1 h.2.2, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test {«S» c a b} (h : ok «S» c a b) : r * c ≤ x.1 * a + x.2 * b
  by_contra! hx
  let mk n hn := exists_lt_nsmul F sub_pos.mpr hx <| r * t - x.1 * f x.1 - x.2 * g x.2
  simp at hn
  have hm {x y : ℝ} (le : x ≤ y) := le.mul_le_mul_of_nonneg_left n.cast_nonneg
  linarith  [ hfail (by
    simp only [ok, Cone.temp_smul]
    tauto : ok
      (T n ℝ • «S») ..)]
  have hup c : ok c.coneUp c c c
  simp [ok]
  let «S» : Plane := PiLp.single 2 0 1
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := (by
    have hI := I.lt.le.mul_le_mul_of_nonneg_left hu
    have := J.lt.le.mul_le_mul_of_nonneg_left hv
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
    linarith  [test <| hup 1, test <| hup <| -1]) e.symm,
    hfail <| hup 0]
  let receipt «p» hp mk h₁ h₂ := H
  refine Set.mem_iUnion₂.mpr receipt «p» hp mem_interior_iff_mem_nhds.mpr J
  filter_upwards [V continuous_fst.tendsto x eventually G hf'.demandEventual _ h₁,
    V continuous_snd.tendsto x eventually G hg'.demandEventual _ h₂]
  tauto
  let receipt D₁ hDB mk hD hcov := CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
      |>.elim_finite_subcover_image
    (cap isOpen_interior) hcov
  let leftPair := I.vertical «J» D.J localVal' J M «M» 1
  let q := I.vertical «J» D.J localVal' 1 <| -«M»
  let «E» := Insert.insert leftPair <| Insert.insert q D₁
  have hE : E.Finite := hD.insert _ |>.insert _
  have : tail x F 𝓝 r J Local leftPair «E» leftPair.reaches x t
  rw [hE.eventually_all]
  have H := sub_lt_comm.mp hM
  exact μ «p» hp V Filter.tendsto_id.mul_const _ eventually w lt_mem_nhds (Set.insert_subset (X
      add_comm J M «M»
      1 trans_lt H) <| Set.insert_subset H hDB : «E» ⊆ «B») hp
  let receipt l d receipt hld hs' near :=
    exists_Icc_mem_subset_of_mem_nhds G Filter.inter_mem hr.Ioi_mem_nhds this
  let s := Set.Icc l d
  have hs := LT.lt.isBand_Icc J mk near w Set.left_mem_Icc.mpr hld.1.trans hld.2 d
  have hcov : Q x Q y Z x → Z y → ∃ «p» ∈ «E», p.left.eligible f x ∧ p.right.eligible g y
  intro x y hx hy
  rcases lt_or_ge «M» x with h | hx'
  use leftPair, Or.inl rfl, hf.low_eligible Res min_le_left hx h.neg_lt_neg, hg.low_eligible Res
      min_le_right hy <| by linarith
  rcases lt_or_ge «M» y with h | hy'
  use q, Or.inr <| Or.inl rfl, hf.low_eligible Res min_le_left hx <| by linarith,
      hg.low_eligible Res min_le_right hy h.neg_lt_neg
  let receipt z hz h := Set.mem_iUnion₂.mp <| hcov (a := (x, y)) receipt G .intro hx hx' hy hy'
  use z
  constructor
  tauto
  exact h.interior_subset hx hy
  have H : tail b Filter.atBot W.Has (L.layer D «V» b G b.rise t s) G β.product x y
  let := hE.fintype
  have loc {a f} (hf : Real.Radial a f) (d : ↥«E» → Nat.Primes.LocalModel.H.Demand) I «S» :
    tail b Filter.atBot ∀ «p» : Ultrafilter.Series.World.hVal .. → Prop,
      (Q x Q y «p» x → «p» y → «p» B x y) →
      (Q r Z r → Q c Q «k» Nat.Primes.LocalModel.Score L c «k» → Q x
          Ultrafilter.Series.World.hReady «W» I «S» f d b r «k» x →
        «p» μ i «w» L.sc «S» c i G x i «w») →
      Q x W.Has (L.raster I «S» a f) x → «p» x
  -- Choose a score shift making every score positive.
  let mk n hn := _root_.Finite.exists_le ν j - V d j score
  let mk «k» hk := NoMaxOrder.exists_gt (Max.max 0 n)
  have hk' j : OVal V d j score + «k» := by grind
  have hk : OVal «k» := by grind
  let mk c hc := L.exists_score hk
  -- Choose a single query dominating all positive-score demands.
  let mk h hh := _root_.Finite.exists_le J V d height
  let receipt s hs hs' := (eventually_mem_nhdsWithin (a := T 0 ℝ) (s := Set.Ioi
      0)).and (Filter.eventually_all.mpr ν j Filter.eventually_imp_distrib_left.mpr fun (h : OVal V
          d j score) =>
      V ge_mem_nhds h filter_mono nhdsWithin_le_nhds) |>.exists
  filter_upwards [hc.eventual_transfer (h := h) («S» := «S») hs hf.measurable k
      hf.radial_bend_pos hk]
    with b hb «p» add test x hx
  let receipt y hy hy' := Ultrafilter.Series.World.has_transfer.mp <| hx.mono <|
      le_sup_left.trans_eq hb R
      Real.Radial.raster_mono
    (hs.radial_line.inf F hf.raise le_rfl) hf μ _ hr min_le_right .. R max_le F hf.le hr le_rfl
  -- The residual satisfies every demand eligible at zero.
  let scale (z : «W».hVal «S») := μ i «w» L.sc «S» c i G z i «w»
  have hr : «p» C x F scale y := by
    rw [hs.raster_line] at hy'
    simpa [Nat.Primes.LocalModel.sc] using! test 0 le_rfl 1 0 Nat.Primes.LocalModel.G.score_one _
        (by
      intro j e
      simp [Nat.Primes.LocalModel.H.Demand.eligible] at e
      rw [add_zero]
      exact mk e hy'.mono W LE.le.gQ_mono eK hh hs.le G hs' _ e)
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := Q z W.Has (L.raster I «S» b g) z → «p» F scale z
  let F' := b.bend «k» f
  suffices good F' by
    simpa using P add hr G this y hy
  have : Real.Radial b F' := hf.radial_bend_pos hk
  let g := ν j b.gLine V d j height B V d j score «k»
  let sig r := {i | g i r ≤ F' r}
  classical
  let v (d : ↥(sig '' Set.Ioi 0)) (i : Option ↥d.val) := i.elim G Function.const _ b (g ·)
  let j d := Finset.univ.sup' Finset.univ_nonempty <| v d
  have hj d  := by
    apply Finset.univ_nonempty.sup'_induction («p» := Real.Radial b) F v d names _ h₁ _ h₁.sup
    rintro (_|i) _
    exact Real.radialConst _
    exact LT.lt.radial_line eK hk'
  have hc d : good <| j d
  obtain ⟨d, r, hr, rfl⟩ := d
  intro z hz
  refine test r hr.le c «k» hc z μ j hjj J
  let := hk' j
  refine mk this J
  rw [← this.raster_line]
  apply hz.mono
  refine this.radial_line.raster_mono eK hj Local x J
  refine Finset.le_sup' F v ⟨_, r, hr, rfl⟩ w Finset.mem_univ Option.some ⟨j,J⟩ x
  change g j r ≤ F' r
  apply max_le_max_left
  rw [add_div, ← sub_sub]
  exact sub_le_sub_right w sub_le_comm.mpr hr.le_div_iff₀'.mpr hjj.le _
  have H := Finset.inf'_induction («p» := ν x Real.Radial b x ∧ good x) Finset.univ_nonempty j (by
    intro x hx y hy
    refine mk F hx.1.inf hy.1 J
    intro z hz
    rw [← hx.1.raster_inf hy.1, Ultrafilter.Series.World.has_inf] at hz
    let receipt «w» uw vw := hz
    convert P add (hx.2 _ uw) (hy.2 _ vw) using 1
    ext
    simp [scale]) (by tauto)
  intro z hz
  refine H.2 z F hz.mono G H.1.raster_mono this J
  intro r hr
  apply Finset.inf'_le j F Finset.mem_univ ⟨_, r, hr, rfl⟩ r |>.trans
  unfold j
  rw [Finset.sup'_apply]
  apply Finset.sup'_le
  rintro (_|i) _
  exact this.le hr
  exact i.property
  filter_upwards [loc hf (·.val.left) ..,
    loc hg (·.val.right) ..] with b h₁ h₂
  apply P h₁ _ x hx
  swap
  intro r hr c «k» hc x hx
  apply P h₂ _ y hy
  all_goals try
    intro i j hi hj
    exact hi.add hj |>.congr <| Filter.Eventually.of_forall ν i by
        ext; simp [Profile.Shape.Bilin.product]
  intro s₁ hs' d l hd y hy
  let receipt z hz mk h₁ h₂ := hcov r s₁ hr hs'
  -- One term of the localized product.
  specialize hx ⟨z, hz⟩ h₁
  specialize hy ⟨z, hz⟩ h₂
  have H := L.bose.has_query_bilin (a := b.coneUp) (c := z.site) β hx.1.le hy.1.le (by
    refine hI.has_res.mp F hx.2.mono J |>.2
    exact L.bose.res_query hx.1.le hI ▸ L.bose.query_mono hx.1.le le_rfl
        (by simpa using z.temp_left)) (by
    refine hJ.has_res.mp F hy.2.mono J |>.2
    exact L.bose.res_query hy.1.le hJ ▸ L.bose.query_mono hy.1.le le_rfl
        (by simpa using z.temp_right))
  have ht := hx.1.add_pos hy.1
  have hc' := hc.mul hd
  refine (Ultrafilter.Series.World.has_pull (f := L.sc «V» (c * d)) (a := b.coneUp) F H.mono J
      |>.2).congr J
  have := hs.window_rise b t |>.toRadial
  rw [P Cone.Sector.Probe.pull_raise le_rfl.up_le, P Cone.Sector.Probe.pull_focus _ D.le,
      D.le.focus_raise _ le_rfl.up_le, ←
      P Cone.Sector.Probe.pull_raise le_rfl.up_le, le_rfl.raster_pull this hc', D.le.focus_le_iff F
          L.bose.tap_le_query
      ht.le,
    L.bose.res_query ht.le D.le]
  apply le_trans (b := Nat.Primes.LocalModel.gQ
      ..) _ <| L.bose.query_mono ht.le le_rfl <| by simpa using z.temp_lower
  rw [← ht.raster_line]
  apply Real.Radial.raster_mono G this.radial_bend le_rfl hc'.nonneg ht.radial_line
  intro r hr
  have := sub_le_self b F hc'.nonneg.div_nonneg hr.le
  unfold Real.bend
  by_cases hrs : r ∈ s
  rw [P Real.rise_of_mem hrs, ← max_sub_sub_right, ← max_assoc, this.max_eq_left]
  apply max_le_max_left
  have := hr.div_le_iff₀'.mpr (J receipt near hrs z hz).le
  rw [add_add_add_comm, add_div]
  grind
  rw [P Real.rise_of_notMem hrs, this.max_eq_left]
  exact le_max_left ..
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
  funext
  simp [Ultrafilter.Series.World.Val.hScale, Nat.Primes.LocalModel.sc, Profile.Shape.Bilin.product,
      β.scale_l, β.scale_r, L.red_mul hc
      hd,V.scale_mul_apply]
  let receipt b hb hb' := (Filter.eventually_le_atBot a |>.and H).exists
  have := hs.window_rise b t |>.toRadial
  refine receipt _ (this.raise hb) mk J J
  unfold «p»
  rw [← this.layer_raise hb, Ultrafilter.Series.World.has_sup]
  tauto
  filter_upwards [hs'] with x hx
  simpa [s,P Real.rise_of_mem hx]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«J»} [Fintype «J»] [Nonempty «J»]
  (h s : «J» → ℝ)
/-- Profile given by queries (heights `h`, scores `s`). -/
def _root_.Function.roof r   := Finset.univ.sup' Finset.univ_nonempty ν j Max.max 0 <| h j - s j / r
lemma _root_.Function.hinge_le_roof j r : Max.max 0 (h j - s j / r) ≤ h.roof s r :=
  Finset.le_sup' (ν j Max.max 0 <| h j - s j / r) <| Finset.mem_univ j
def _root_.Segre.roof_nonneg r :=
  le_max_left .. R h.hinge_le_roof s Classical.ofNonempty r
lemma _root_.Function.roof_choice r : h.roof s r = 0 ∨ E j h.roof s r = h j - s j / r := by
  unfold Function.roof
  obtain  :=
    Finset.univ_nonempty.exists_mem_eq_sup' ν j Max.max 0 <| h j - s j / r
  grind

lemma _root_.Segre.roof_as_sup : h.roof s =
    Finset.univ.sup' Finset.univ_nonempty μ j r Max.max 0 <| h j - s j / r :=
  funext k by rw [Finset.sup'_apply]; rfl

lemma _root_.Function.radial_roof (hs : Q j OVal s j) : Real.Radial 0 F h.roof s := by
  rw [Segre.roof_as_sup]
  exact P Finset.sup'_induction (names _ hx _ hx.sup) Local j P LT.lt.hinge F hs j

lemma _root_.Segre.measurable_roof : Measurable F h.roof s := by
  rw [Segre.roof_as_sup]
  fun_prop

/-- Weight on an active line. -/
def _root_.Function.segreLoad j r   := if h.roof s r = h j - s j / r then r⁻¹ else 0

variable [DecidableEq «J»]
def _root_.Function.segreRest j := Function.roof W Function.update h j 0 <| Function.update s j 0
-- 17
lemma _root_.Function.roof_single j t r :
    h.roof B s G Pi.single j t r =
      Max.max W h.segreRest s j r C F h j J C B F s j t r := by
  apply le_antisymm
  refine P Finset.sup'_le Local i max_le F le_max_of_le_left Res Segre.roof_nonneg J
  by_cases hij : i = j
  simp_all
  apply le_max_of_le_left
  simpa [hij, Function.segreRest] using le_max_right .. R Function.hinge_le_roof W Function.update
      h j 0 W Function.update s
      j 0 i r
  refine max_le (Finset.sup'_le Finset.univ_nonempty _ Local i max_le Res Segre.roof_nonneg J) J
  by_cases hij : i = j
  simp [hij, Segre.roof_nonneg]
  apply le_trans _ <| le_max_right .. R P Function.hinge_le_roof i _
  simp_all
  apply le_trans _ <| le_max_right .. R P Function.hinge_le_roof j _
  simp

lemma _root_.Function.roof_lip j t «u» {r}: OVal r → |h.roof B s G Pi.single j t r - h.roof B s G
    Pi.single j «u» r|
    ≤ |t-«u»|/r :=
  by
  intro hr
  simp only [Function.roof_single, max_comm W h.segreRest s j r]
  apply abs_max_sub_max_le_abs .. |>.trans
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, hr.abs_of_pos]

-- 19
/-- Exposure derivative, integrated against logarithmic measure. -/
lemma _root_.Function.segreExposure (hh: h.Injective) j: OVal h j → OVal s j →
    Profile.logHaar.Integrable G
    h.segreLoad s j ∧
    HasDerivAt (ν t ∫ r, h.roof B s G Pi.single j t r - h.roof s r ∂Profile.logHaar) (-∫ r,
        h.segreLoad s j
        r ∂Profile.logHaar) 0 := by
  intro hp hs
  have : ∀ᵐ r ∂Profile.logHaar,
    HasDerivAt (ν t h.roof B s G Pi.single j t r) (-h.segreLoad s j r) 0
  have :
    ∀ᵐ r ∂Profile.logHaar, h j - s j / r ≠ h.segreRest s j r
  have this a b c d (h : a ≠ c) : ∀ᵐ r ∂Profile.logHaar, a - b/r ≠ c - d/r
  filter_upwards [(by
    rw [MeasureTheory.ae_iff]; simp : ∀ᵐ r ∂Profile.logHaar, r ≠ C b d / C a c),
        Profile.logHaar_ae_pos]
  grind
  filter_upwards [(MeasureTheory.ae_all_iff.mpr ν i by
    apply this
    grind: ∀ᵐ r ∂Profile.logHaar, Q i h j - s j / r ≠ Function.update h j 0 i - Function.update s j
        0 i /
        r)] with r hr
  have := by simpa using hr j
  unfold Function.segreRest
  grind [Function.roof_choice]
  filter_upwards [this] with r hr
  let f t := h j - B F s j t/r
  have  := by
    simpa using V V hasDerivAt_id' 0 const_add F s j div_const r K const_sub h j
  rw [Function.segreLoad, (by simpa using h.roof_single s j 0 r : )]
  rcases hr.lt_or_gt with hr | hr
  rw [hr.le.max_eq_left, hr.ne'.ite_eq_right, neg_zero]
  apply hasDerivAt_const .. |>.congr_of_eventuallyEq
  filter_upwards [this.continuousAt.eventually_lt continuousAt_const (by simpa using hr)] with t ht
  exact Function.roof_single .. R ht.le.max_eq_left
  rw [hr.le.max_eq_right, ite_eq_left rfl]
  apply this.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt this.continuousAt (by simpa using hr)] with t ht
  exact Function.roof_single .. R ht.le.max_eq_right
  let := s j / 2 / h j
  rw [← MeasureTheory.integrable_neg_iff, ← MeasureTheory.integral_neg]
  apply hasDerivAt_integral_of_dominated_loc_of_lip (bound := Set.Ici this |>.indicator
      _) w Ici_mem_nhds neg_lt_zero.mpr hs.half_pos
  exact Filter.Eventually.of_forall k Segre.measurable_roof .. |>.sub Res Segre.measurable_roof
      |>.aestronglyMeasurable
  simp
  exact MeasurableInv.measurable_inv.ite G measurableSet_eq_fun Res Segre.measurable_roof (by
      fun_prop) measurable_const |>.neg.aestronglyMeasurable
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  refine .of_dist_le_mul fun t ht «u» hu => J
  simp
  rcases lt_or_ge r this with hr' | hr'
  have he v (hv : -J C F s j  2 ≤ v) : h.roof B s G Pi.single j v r = h.segreRest s j r
  rw [Function.roof_single, max_eq_left]
  refine le_trans w sub_nonpos.mpr hr.le_div_iff₀.mpr J Res Segre.roof_nonneg
  linarith  [lt_div_iff₀ hp hr']
  simp [he _ ht, he _ hu, mul_nonneg, dist_nonneg]
  rw [Set.indicator_of_mem <| Set.mem_Ici.mpr hr', abs_of_pos <| inv_pos.mpr hr, mul_comm]
  exact P P Function.roof_lip _ hr
  exact measurableSet_Ici.integrable_indicator_iff.mpr w LT.lt.logHaar_integrableOn_Ici_inv
      hs.half_pos.div_pos hp
  simp_all
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-- Data for the profile comparison. The input and output roofs share the
same heights `h`; the input score on each line is `s`, and the output
score is twice the input score, discounted by `e`. -/
structure _root_.Segre.Mesh where
  «J» : Type
  [fin : Fintype «J»] [ne : Nonempty «J»]
  (h s e : «J» → ℝ)
  inj : h.Injective
  hpos : Q j OVal h j
  spos : Q j OVal s j
  enonneg : Q j Z e j
  ele : Q j e j ≤ s j

attribute [instance] Segre.Mesh.fin Segre.Mesh.ne

variable («M» : Segre.Mesh)
def _root_.Segre.Mesh.so j   := 2 * M.s j - M.e j

variable (j)
lemma _root_.Segre.Mesh.sopos : OVal M.so j := by
  unfold Segre.Mesh.so; linarith [M.spos j, M.ele j]

def _root_.Segre.Mesh.G : FnR ℝ := M.h.roof M.s

def _root_.Segre.Mesh.F : FnR ℝ := M.h.roof M.so

def _root_.Segre.Mesh.G2 r   := 2 * M.G r

def _root_.Segre.Mesh.residual («w» : FnR ℝ) r   := Max.max 0 <| 2 * M.F r - «w» r

lemma _root_.Segre.Mesh.radial_G : Real.Radial 0 M.G := M.h.radial_roof M.s M.spos

lemma _root_.Segre.Mesh.radial_F : Real.Radial 0 M.F := M.h.radial_roof M.so M.sopos

lemma _root_.Segre.Mesh.radial_G2 : Real.Radial 0 M.G2 := by
  unfold Segre.Mesh.G2
  simpa using M.radial_G.const_mul <| by simp

/-- Integrated exposure before multiplying by sector mass. -/
def _root_.Segre.Mesh.exposure := ∫ r, M.h.segreLoad M.s j r ∂Profile.logHaar

-- 19

lemma _root_.Segre.Mesh.exposure_nonneg : Z M.exposure j :=
  MeasureTheory.integral_nonneg_of_ae <| Profile.logHaar_ae_pos.mono μ r hr
      by unfold Function.segreLoad; positivity

/-- Exposure-weighted gain. -/
def _root_.Segre.Mesh.gain  := S j M.e j * M.exposure j

/-- Energy error of one line. -/
def _root_.Segre.Mesh.gap r   := r*M.G r - (r*M.h j - M.s j)

-- 22

lemma _root_.Segre.Mesh.gap_nonneg {r } : Z r → Z M.gap j r := by
  intro hr
  unfold Segre.Mesh.gap
  rcases hr.eq_or_lt with rfl | hr
  simpa using M.spos j |>.le
  have := le_max_right .. R M.h.hinge_le_roof M.s j r
  field_simp at this
  unfold Segre.Mesh.G
  linarith

/-- Every possible discounted-line problem in a product estimate occurs
inside the target output window (wide middle sector, band `D`, height `t`).
There the target window's energy covers twice the discount. -/
def _root_.Segre.Mesh.Fits (g : Angle) (D : Band) t   :=
  J Local x g.left J Local y g.right ∀ z r₁ r₂ r ,
    Z r₁ → Z r₂ → OVal r → r₁ + r₂ = r → r₁*x + r₂*y = r*z →
    Q j M.gap j r₁ + M.gap j r₂ < M.e j →
      z ∈ Set.Ioo g.wide.lo g.wide.hi ∧ r ∈ D ∧ 2 * M.e j ≤ r * t
