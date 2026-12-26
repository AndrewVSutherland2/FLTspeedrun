import OAI.NumberTheory.Beal.WindowPrice.Recession
noncomputable section
section
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«K»} [NFld «K»] {«X»} {A : Cone.Env «X»} {«J» D N} {«P» : A.Mux «K» «J» D N} {v κ «L»}
    {«S» : «P».Schedule v κ} {«T»} («R» : «S».Run «T» «L»)
abbrev _root_.Cone.Env.Mux.Schedule.Run.Random («k» : «L».ι) := P.Noise → Real.Seed F R.b «k».1
abbrev _root_.Cone.Env.Mux.Schedule.Run.Data «k» := R «J» «X» × R.Random «k»
local notation "μ" => S.Run «T» «L»
abbrev _root_.Cone.Env.Mux.Schedule.Run.onPage (_R : μ) (_ : «L».ι) := A
abbrev _root_.Cone.Env.Mux.Schedule.Run.atom («u» : P.Noise) («k» : «L».ι) : Cone.Env w Real.Seed
    R.b
    «k».1 := «u».2.2.val.atom _
abbrev _root_.Cone.Env.Mux.Schedule.Run.pageEnv [Fintype «J»] («k» : «L».ι) : Cone.Env <| «J» → «X»
    := Function.Each.envPi k R.onPage «k»
section
variable [Fintype D]
abbrev _root_.Cone.Env.Mux.Schedule.Run.seedEnv «k» : Cone.Env <| R.Random «k» :=
    Function.Each.envPi J F R.atom «k»
abbrev _root_.Cone.Env.Mux.Schedule.Run.env [Fintype «J»] «k» : Cone.Env <| R.Data «k» := R.pageEnv
    «k» K prod R.seedEnv «k»
variable («P»)
abbrev _root_.Cone.Env.Mux.runFocus i : P.Piece i → Beal.Cut :=
    ν a .«mk» _ a <| P.win i |>.cut.partition_parts.le a.property
end
def _root_.Cone.Env.Mux.Schedule.Run.gauge : μ → D → «L».I → «L».B :=
  names _R i «k» «L».lab «k» K lab.scl P.floorScore S.h «T» i / «L».b «k»
local notation "cap" => P.Noise → FnR ℝ
section
variable (i)
def _root_.Cone.Env.Mux.Schedule.Run.phase t «k» := R.z «k» i t / R.gauge i «k»
def _root_.Cone.Env.Mux.Schedule.Run.sigCoeff (j : N.Fin) «k» := «L».red «k» W R.phase i fee
    j.castSucc Option.none «k».1
variable («k»)
def _root_.Cone.Env.Mux.Schedule.Run.sig x := μ R.live G «L».glob «k» F V P.win i x x
def _root_.Cone.Env.Mux.Schedule.Run.noiseCoeff j a «k» :=
  «L».red «k» W R.phase i fee j F Option.some a «k».1 * «L».glob «k» V P.win i d
def _root_.Cone.Env.Mux.Schedule.Run.noise (x : Real.Seed <| R.b «k».1) : «L».R «k» := «L».red «k» w
    R.σ x.value R.F
def _root_.Cone.Env.Mux.Schedule.Run.sigMix (x : «J» → «X») :=
  S j R.sigCoeff i j «k» * R.sig i «k» p x P.page i j
def _root_.Cone.Env.Mux.Schedule.Run.noiseMix a «k» (x : R.Random «k») :=
  S j R.noiseCoeff i j a «k» * R.noise «k» F x receipt i j a
def _root_.Cone.Env.Mux.Schedule.Run.mix (x : R.Data «k») := R.sigMix i «k» x.1 + S a R.noiseMix i
    a «k» x.2
variable [FiniteNE «X»]
def _root_.Cone.Env.Mux.Schedule.Run.bare : «J» → «L».series.Read R.onPage := ν s μ R.live F P.tap s
    |>.read ..
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.Run.pageRead (f : D → N.Fin → FnR ℝ) s := R.bare s ⊔
  Finset.univ.sup ν i Finset.univ.sup ν j if P.page i j = s then «L».view V P.win i cut .id 0 G f i
  j |>.read F R.sig i
      else ⊥
variable [Fintype «J»]
def _root_.Cone.Env.Mux.Schedule.Run.pageBase : «L».series.Read R.pageEnv :=
    Ultrafilter.Series.Read.pi ν s R.bare s K raise S.raiseBy «T» s
def _root_.Cone.Env.Mux.Schedule.Run.pages : Bool → «L».series.Read R.pageEnv :=
    ν lower Ultrafilter.Series.Read.pi ν s R.pageRead G S.depth «T» lower s K raise S.raiseBy «T» s
def _root_.Cone.Env.Mux.Schedule.Run.ear (_R : μ) «u» f :=
  Function.sensorListen W P.level S.h «T» «u» (S.curve «T» «u».1 «u».2.2 |>.slope «u».2.1) f
def _root_.Cone.Env.Mux.Schedule.Run.noiseRead «u» : FnR ℝ → «L».series.Read F R.atom «u» :=
    ν f «L».win «u».2.2.val .id 0 G R.ear «u» f |>.read R.noise
def _root_.Cone.Env.Mux.Schedule.Run.noiseBase : «L».series.Read R.seedEnv :=
  Ultrafilter.Series.Read.pi (Ultrafilter.Series.Read.raise ⊥ <| P.level S.h «T» ·)
def _root_.Cone.Env.Mux.Schedule.Run.noises : cap → «L».series.Read R.seedEnv :=
    ν f Ultrafilter.Series.Read.pi ν «u» R.noiseRead «u» F f «u» K raise P.level S.h «T» «u»
def _root_.Cone.Env.Mux.Schedule.Run.extraMode : μ → cap := μ _R «u» S.curve
    «T» «u».1 «u».2.2 |>.comp «u».2.1
def _root_.Cone.Env.Mux.Schedule.Run.winMode : μ → cap := μ _R «u» S.curve «T» «u».1 «u».2.2 |>.full
def _root_.Cone.Env.Mux.Schedule.Run.base : «L».series.Read R.env := R.pageBase.prod R.noiseBase
def _root_.Cone.Env.Mux.Schedule.Run.send (f : P.Piece i → FnR ℝ) : «L».series.Read R.env :=
  Finset.univ.sup ν a «L».view G «P».runFocus i a .id 0 F f a |>.read F R.mix i
def _root_.Cone.Env.Mux.Schedule.Run.transcript (f : J Q i P.Piece FnR ℝ) :=
  R.base ⊔ Finset.univ.sup names i F R.send i f
def _root_.Cone.Env.Mux.Schedule.Run.full (_R : μ) i := ν a S.curve «T» i a |>.full
def _root_.Cone.Env.Mux.Schedule.Run.cap (_R : μ) i := ν a S.curve «T» i a |>.«cap»
def _root_.Cone.Env.Mux.Schedule.Run.padded := R.transcript R.full ⊔ V R.noises R.extraMode right
    R.pageEnv
def _root_.Cone.Env.Mux.Schedule.Run.side : «L».series.Read R.pageEnv := Finset.univ.sup ν i
  Finset.univ.sup ν a «L».view G «P».runFocus i a .id 0 G R.full i a |>.read F R.sigMix i
def _root_.Cone.Env.Mux.Schedule.Run.gap (_R : μ) i t := P.score S.h «T» S.δ S.β i t -
    P.floorScore S.h «T» i
end
section
variable (i : D) («u»)
theorem _root_.Cone.Env.Mux.Schedule.Run.phase_O «k» : R.phase i «u» «k» ∈ V «L».lab «k» O := by
  apply «L».lab «k» |>.mem_O_of_lt
  rw [Cone.Env.Mux.Schedule.Run.phase, map_div₀, R.av, Cone.Env.Mux.Schedule.Run.gauge, «L».lab «k»
      |>.lab.av_scl, ← Real.exp_sub, neg_sub'.infer2.symm, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact sub_pos.mpr <| div_lt_div_of_pos_right Res R.ok.score_gt F «L».b_pos «k»
theorem _root_.Cone.Env.Mux.Schedule.Run.val_phase : «L».Val (ν j «L».red j <| R.phase i «u» j.1) <|
    R.gap i «u» := by
  refine ⟨_, .of_forall ν «k» M Res R.phase_O, .of_forall k rfl, J⟩
  exact div_ne_zero w ne_zero_of_map (R.av ..).trans_ne V Real.exp_pos _ ne' <| «L».lab «k»
      |>.lab.scl_ne_zero _
  apply tendsto_const_nhds.congr
  intro «k»
  rw [Cone.Env.Mux.Schedule.Run.phase, map_div₀, R.av, Cone.Env.Mux.Schedule.Run.gauge, «L».lab «k»
      |>.lab.av_scl, ← Real.exp_sub, Cone.Env.Mux.Schedule.Run.gap, neg_sub'.infer2.symm, ←
      sub_div, Real.log_exp, neg_neg, mul_div_cancel₀ _ F «L».b_pos «k»]
theorem _root_.Cone.Env.Mux.Schedule.Run.val_sigCoeff : «L».Val G R.sigCoeff i «u» <| S.port «T» i
    |>.slope «u» := by
  simpa [Cone.Env.Mux.Schedule.Run.gap, Cone.Env.Mux.score, add_sub_assoc] using! R.val_phase ..
def _root_.Cone.Env.Mux.Schedule.Run.val_noiseCoeff j a := (by
    simp [Cone.Env.Mux.curve, Cone.Env.Mux.Schedule.γ, Cone.Env.Mux.Schedule.Run.gap,
        Cone.Env.Mux.score, add_assoc] : (S.curve «T» i a).slope j = R.gap i (j,
      a) + V P.win i slope v κ) ▸ (R.val_phase ..).mul <| «L».val_glob V P.win i ne
theorem _root_.Cone.Env.Mux.Schedule.Run.sig_typed : tail j «L».U A.Typed V P.win i cut.I <| R.sig i
    j := by
  refine .of_forall fun j x y h => J
  rw [Cone.Env.Mux.Schedule.Run.sig, Cone.Env.Mux.Schedule.Run.sig, P.win i |>.typed h]
section
variable [Fintype «J»]
theorem _root_.Cone.Env.Mux.Schedule.Run.sigMix_typed :
    tail j «L».U V R.pageEnv j Typed V P.win i cut.I <| R.sigMix i j := by
  filter_upwards [R.sig_typed i] with j h
  exact names x y e rfl.sum_congr By.tauto
theorem _root_.Cone.Env.Mux.Schedule.Run.mix_typed [Fintype D] :
    tail j «L».U V R.env j Typed V P.win i cut.I <| R.mix i j := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [Cone.Env.Mux.Schedule.Run.mix, h e.1]
  congr with
  apply rfl.sum_congr
  intro n _
  rw [e.2 _ (Cone.Env.Mux.runFocus ..).le]
end
include «R»
theorem _root_.Cone.Env.Mux.Schedule.Run.raise_nonneg : Z S.raiseBy «T» «u» :=
  X mul_pos eK P.off_pos F S.pos.mul_pos R.ok.t_pos le
theorem _root_.Cone.Env.Mux.Schedule.Run.level_nonneg : Z P.level S.h «T» «u» := R.ok.curve ..
    |>.level «u».2.1
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_full : Real.Radial 0 <| R.full i «u» := R.ok.curve
    .. |>.radial_full
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_cap : Real.Radial 0 <| R.cap i «u» := R.ok.curve ..
    |>.radial_cap
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_extra : Real.Radial 0 <| R.extraMode «u» :=
  R.ok.curve .. |>.radial_comp «u».2.1
theorem _root_.Cone.Env.Mux.Schedule.Run.radial_win : Real.Radial 0 <| R.winMode «u» :=
    R.radial_full ..
end
variable {«W» : «L».series.World}
theorem _root_.Ultrafilter.Series.World.Has.has_of_sum {I} {«p» : Cone.Sector.Probe «L».series I
    «L».R} [Fintype «X»] j {f : «X» → W.Val «L».R} : W.Has «p» S i f i → (∀ i ≠ j, W.Has «p» <| f i)
        →
    W.Has «p» F f j := by
  intro hs hf
  rw [← P Finset.add_sum_erase <| Finset.mem_univ j] at hs
  have : W.Has «p» L i F Finset.univ.erase j F f i := Ultrafilter.Series.World.has_sum <| by
      simp_all
  simpa using hs.sub this
variable (x : «W».Val k «J» → «X») (lower «W»)
def _root_.Cone.Env.Mux.Schedule.Run.sIn : N.Fin → W.Val «L».R :=
    names j «k» «w» R.sig lower «k» W x «k» «w» G P.page lower j
def _root_.Cone.Env.Mux.Schedule.Run.sOut : N.Fin → W.Val «L».R :=
    names j «k» «w» R.sigCoeff lower j «k» * R.sIn «W» x lower j «k» «w»
def _root_.Cone.Env.Mux.Schedule.Run.sMix : W.Val «L».R := μ «k» «w» R.sigMix lower «k» <| x «k» «w»
section
variable {«W» x}
theorem _root_.Cone.Env.Mux.Schedule.Run.sMix_eq : R.sMix «W» x lower = S j R.sOut «W» x lower j
    := by
  funext
  simp [Cone.Env.Mux.Schedule.Run.sMix, Cone.Env.Mux.Schedule.Run.sOut,
      Cone.Env.Mux.Schedule.Run.sIn, Cone.Env.Mux.Schedule.Run.sigMix]
variable [FiniteNE «X»] [Fintype «J»]
theorem _root_.Cone.Env.Mux.Schedule.Run.sIn_tap (hx : W.Sees R.pageBase x) i j : W.Typed V P.win i
    cut.I (R.sIn «W» x i j) ∧ W.At w Real.coneUp X S.port «T» i level j (R.sIn «W» x i j) := by
  use Ultrafilter.Series.World.assigns_pi.mp hx.assigns _ K typed R.sig_typed i
  have : W.shift _ |>.At .. :=
    LE.le.sees_raise eK R.raise_nonneg G Ultrafilter.Series.World.sees_pi.mp hx G P.page i j
        |>.assigns.zero.map F R.sig i
  rwa [Ultrafilter.Series.World.shift_at, sub_neg_eq_add, zero_add, Cone.Env.Mux.Schedule.raiseBy,
      P.page_off] at this
def _root_.Cone.Env.Mux.Schedule.Run.channel : μ → Bool → D → N.Fin → FnR ℝ :=
  names _R lower i S.port «T» i |>.channel W S.curve «T» i F P.core i lower
theorem _root_.Cone.Env.Mux.Schedule.Run.sees_pages [Profiles] [Fintype D] :
    W.Sees F R.pages lower x ↔ W.Sees R.pageBase x ∧
      R i j W.Has («L».view V P.win i cut .id 0 <| R.channel lower i j) <| R.sOut «W» x i j := by
  have auxLemma hx i j :
    W.Has _ (R.sOut «W» x i j) ↔
      (W.shift <| -Real.coneUp G S.raiseBy «T» G P.page i j).Has
        («L».view V P.win i cut .id 0 <| S.depth «T» lower i j) _
  rw [Cone.Env.Mux.Schedule.raiseBy, P.page_off]
  exact Real.Radial.has_mul_iff F P (S.port ..).radial_channel Res R.ok.curve F V R.ok.port i level
      j
      Res R.val_sigCoeff (R.sIn_tap hx ..).1 (R.sIn_tap hx ..).2
  simp [Cone.Env.Mux.Schedule.Run.pages, Ultrafilter.Series.World.sees_pi, LE.le.sees_raise eK
      R.raise_nonneg, Cone.Env.Mux.Schedule.Run.pageRead,
    Ultrafilter.Series.World.sees_finset_sup]
  constructor
  intro h
  have hb :=
      Ultrafilter.Series.World.sees_pi.mpr ν s V LE.le.sees_raise eK R.raise_nonneg mpr J mk h s
  use hb, μ i j auxLemma hb .. |>.mpr J
  have hh := (h <| P.page i j).2.2 i |>.2 j
  rw [ite_eq_left rfl, Filter.Eventually.worldSees_read <| R.sig_typed i] at hh
  tauto
  rintro ⟨hb, hh⟩ s
  have := LE.le.sees_raise eK R.raise_nonneg G Ultrafilter.Series.World.sees_pi.mp hb s
  use this, this.assigns, ν i mk this.assigns ν j J
  split
  subst s
  exact V Filter.Eventually.worldSees_read F R.sig_typed i mpr mk this.assigns auxLemma hb .. |>.mp
      Res hh
  exact Ultrafilter.Series.World.sees_bot.mpr this.assigns
end
variable (x₁ : «W».Val «R».Random)
def _root_.Cone.Env.Mux.Schedule.Run.nIn : P.Noise → W.Val «L».R := names «u» «k» «w» R.noise «k» W
    x₁
    «k» «w» «u»
def _root_.Cone.Env.Mux.Schedule.Run.nOut i : P.Piece i → Fin u N → W.Val «L».R :=
    fun a j «k» «w» => R.noiseCoeff i j a «k» * R.nIn «W» x₁ (receipt i j a) «k» «w»
def _root_.Cone.Env.Mux.Schedule.Run.nBlock i a := S j R.nOut «W» x₁ i a j
def _root_.Cone.Env.Mux.Schedule.Run.nMix i := S a R.nBlock «W» x₁ i a
variable [Fintype D]
section
variable (hx : «W».Sees «R».noiseBase x₁) {«W» x₁}
include hx
theorem _root_.Cone.Env.Mux.Schedule.Run.nIn_tap «u» : W.Typed «u».2.2.val W R.nIn «W» x₁ «u» ∧ W.At
    F Real.coneUp W P.level S.h «T» «u» W R.nIn «W» x₁ «u» := by
  use X Ultrafilter.Series.World.assigns_pi.mp hx.assigns «u» typed Beal.etype
  simp only [Cone.Env.Mux.Schedule.Run.noiseBase, Ultrafilter.Series.World.sees_pi,
      LE.le.sees_raise eK R.level_nonneg, Ultrafilter.Series.World.sees_bot] at hx
  have : W.shift _ |>.At .. := hx «u» |>.zero.map R.noise
  rwa [Ultrafilter.Series.World.shift_at, sub_neg_eq_add, zero_add] at this
theorem _root_.Cone.Env.Mux.Schedule.Run.apart_block i a b (hne : b ≠ a) f : W.Has («L».view G
    «P».runFocus i a .id 0 f) <| R.nBlock «W» x₁ i b := by
  apply Ultrafilter.Series.World.has_sum
  intro j _
  have ha := P.win i |>.cut.partition_parts.apart a.property b.property By.grind
  have := X «P».runFocus i b le
  refine this.has_res.mp J |>.2
  rw [FinPlace.ScaledModel.view, P Cone.Sector.Probe.res_focus_apart X «P».runFocus i a le this ha]
  apply Ultrafilter.Series.World.has_tap.mpr
  use (R.nIn_tap hx _).1.map _
  simp
  exact hx.assigns.zero.map μ «k» y R.noiseCoeff .. * R.noise «k» eK y
omit hx in
theorem _root_.Cone.Env.Mux.Schedule.Run.auto_cap [Profiles] (hx : W.Sees R.noiseBase x₁) lower a :
    W.Has («L».view G «P».runFocus lower a .id 0 G R.cap lower a) W R.nMix «W» x₁ lower := by
  apply Ultrafilter.Series.World.has_sum
  intro b _
  by_cases h : b = a
  subst b
  exact Ultrafilter.Series.World.has_sum Local j Real.Radial.has_mul_auto Res R.radial_cap eK
      R.level_nonneg Res R.val_noiseCoeff F (R.nIn_tap hx _).1.mono (Cone.Env.Mux.runFocus ..).le
      (R.nIn_tap hx _).2 Local r Sensor.listen_eq_zero.mpr Nat.Curve.cap_le_line.infer3
  exact eK V F R.apart_block hx h
end
variable [Fintype «J»] [FiniteNE «X»] {«W» lower}
theorem _root_.Cone.Env.Mux.Schedule.Run.sees_transcript f : W.Sees F
    R.transcript f lower ↔ W.Sees R.pageBase μ «k» «w» lower «k» «w» |>.1 ∧ W.Sees R.noiseBase μ
        «k» «w» lower
    «k» «w» |>.2 ∧ R i a W.Has («L».view G «P».runFocus i a .id 0 G f i a) <| R.sMix «W» (μ «k» «w»
    lower «k» «w» |>.1) i + R.nMix «W» (μ «k» «w» lower «k» «w» |>.2) i := by
  rw [Cone.Env.Mux.Schedule.Run.transcript, Ultrafilter.Series.World.sees_sup, and_assoc.symm, ←
      Ultrafilter.Series.World.sees_prod]
  apply and_congr_right
  intro h
  simp only [Cone.Env.Mux.Schedule.Run.send, Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read eK R.mix_typed,
      h.assigns,
    Finset.mem_univ, forall_true_left, true_and]
  congr! 
  simp [Cone.Env.Mux.Schedule.Run.mix, Cone.Env.Mux.Schedule.Run.nMix,
      Cone.Env.Mux.Schedule.Run.nBlock, Cone.Env.Mux.Schedule.Run.sMix,
      Cone.Env.Mux.Schedule.Run.nIn, Cone.Env.Mux.Schedule.Run.nOut,
      Cone.Env.Mux.Schedule.Run.noiseMix]
variable [Profiles]
theorem _root_.Cone.Env.Mux.Schedule.Run.cap_upper : R.transcript R.cap ≤ V R.pages Bool.false prod
    R.noiseBase := by
  intro «W» z hz
  let mk hx hy := Ultrafilter.Series.World.sees_prod.mp hz
  let mk hb hs := R.sees_pages Bool.false hx
  refine R.sees_transcript _ |>.mpr receipt hb hy μ i a Ultrafilter.Series.World.Has.add J <|
      R.auto_cap hy ..
  rw [Cone.Env.Mux.Schedule.Run.sMix_eq]
  apply Ultrafilter.Series.World.has_sum
  intro j _
  by_cases ha : a = P.core i
  subst a
  tauto
  exact Real.Radial.has_mul_auto Res R.radial_cap F V R.ok.port i level j Res R.val_sigCoeff
      (R.sIn_tap
      hb ..).1 (R.sIn_tap hb ..).2 μ r hr Sensor.listen_eq_zero.mpr <| R.ok.exterior i j ha r hr
theorem _root_.Cone.Env.Mux.Schedule.Run.padded_lower : V R.pages Bool.true cost + V R.noises
    R.winMode cost ≤ R.padded.cost := LE.le.cost_decouple' ((by
    refine Ultrafilter.Series.Read.le_iff.mpr names «W» z hz Ultrafilter.Series.World.sees_left.mpr
        M hz.assigns
    let receipt hb hy h := R.sees_transcript _ hz
    refine R.sees_pages Bool.true |>.mpr mk hb μ i j J
    have hc := R.ok.curve i <| P.core i
    have hs := (h .. |>.mono W «L».view_mono hc.radial_cap hc.radial_full Local r S.curve ..
        |>.cap_le_full r).sub <| R.auto_cap hy ..
    rw [add_sub_cancel_right, Cone.Env.Mux.Schedule.Run.sMix_eq] at hs
    have := S.port «T» i |>.radial_channel Bool.true j hc
    refine Ultrafilter.Series.World.Has.has_of_sum j F hs.mono J J
    exact «L».view_mono this hc.radial_cap k S.port .. |>.channel_le Bool.true j hc
    exact μ «k» hne this.has_mul_auto F V R.ok.port i level «k» Res R.val_sigCoeff (R.sIn_tap hb
        ..).1 (R.sIn_tap hb ..).2 k by
          intro hr
          apply Sensor.listen_eq_zero.mpr
          unfold Nat.Port.channel
          split
          tauto
          exact R.ok.port i |>.line_nonneg «k» hr ) R le_sup_left) R.side <| by
  refine Ultrafilter.Series.Read.le_iff.mpr names «W» z hz Ultrafilter.Series.World.sees_right.mpr
      mk hz.assigns J
  rw [Cone.Env.Mux.Schedule.Run.padded, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_sup, R.sees_transcript, Ultrafilter.Series.World.sees_right,
      Ultrafilter.Series.World.sees_left] at hz
  have := hz.2.2
  simp only [Cone.Env.Mux.Schedule.Run.side, Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read eK R.sigMix_typed, this.assigns, true_and, Finset.mem_univ,
      forall_true_left] at this
  have hb := hz.1.1.2.1
  have hn := hz.1.2.2
  simp only [Cone.Env.Mux.Schedule.Run.noises, Ultrafilter.Series.World.sees_pi, LE.le.sees_raise eK
      R.level_nonneg, Cone.Env.Mux.Schedule.Run.noiseRead, Beal.etype.worldSees_read] at hn ⊢
  let ear {f : cap} (hf : X «u» F Real.Radial 0 f) i a j := (hf receipt i j a).has_mul_iff Res
      R.level_nonneg W R.val_noiseCoeff i j a F (R.nIn_tap hb receipt i j a).1.mono X «P».runFocus i
          a le (R.nIn_tap hb ..).2 R Sensor.has_piece_iff p Ultrafilter.Series.World.shift_typed.mpr
              R.nIn_tap hb .. |>.1
  have h i a j := ear R.radial_extra i a j |>.mpr J receipt hn _
  intro receipt i j a
  refine mk J mk hn _ ear R.radial_win i a j J
  have hc := R.ok.curve i a
  let c := S.curve «T» i a
  have H := hc.radial_pay j
  rw [(funext ν r by
      unfold Cone.Env.Mux.Schedule.Run.winMode
      grind [Nat.Curve.pay, Nat.Curve.comp,
          Nat.Curve.full_nonneg] : R.winMode _ = ν r Max.max
      G c.pay j r G c.comp j r),
      ← «L».view_sup H <| hc.radial_comp j, Ultrafilter.Series.World.has_sup]
  refine mk J h ..
  have := X hz.1.1.2.2 i a sub G this i a
  erw [add_sub_cancel_left] at this
  refine Ultrafilter.Series.World.Has.has_of_sum j F (this.has_of_sum a μ _ hne R.apart_block hb _ _
      _ hne _).mono («L».view_mono H hc.radial_full Local r by
        unfold Nat.Curve.pay
        split
        rfl
        exact c.full_nonneg r) J
  exact μ «k» hne h .. K mono «L».view_mono H F hc.radial_comp «k» Local r
      (by grind [Nat.Curve.pay, Nat.Curve.comp, Nat.Curve.full_nonneg] : c.pay j
        r ≤ c.comp ..)
end
-- From OAI/NumberTheory/Beal/Sensor/FormulaLimit.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Sensor/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁}
section
open Topology Classical
variable [NFld K₁] {«X»} {A : Cone.Env «X»} {«J» D N} {«P» : A.Mux K₁ «J» D N} {v κ} («S» :
    «P».Schedule v κ)
def _root_.Cone.Env.Mux.Schedule.path i : P.Piece i → N.Trajectory := ν a ⟨P.base i, S.h, S.pos,
    if a.val = V P.win i cut.J then P.start i else N, by split; exact P.start_gt i |>.le; rfl,
    (W a.val (P.win i).cut.J W Fin.lastCases 0 F P.top i ·), By.simp⟩
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.adjustment «T» := S i S a a.val.mass * ∫ r, X S.path i a reduction
  F S.γ i «T» r ∂Profile.logHaar
variable [FiniteNE «X»] (v₁ : FinPlace K₁) (κ₁ δ «P») [Profiles] [Cone.Costs]
theorem _root_.Cone.Env.Mux.read_bounded s : E «M» ∀ «L» : FinPlace.ScaledModel v₁ κ₁, (P.read «L» δ
    s).cost ≤ Ultrafilter.asymptoticConst «L».U «M» := by
  have aux {Y a t} (h : a ≤ t) {«L» : FinPlace.ScaledModel v₁ κ₁} (f : «X» → Y) :
    (a.coneUp.readTap k f : Ultrafilter.Series.Read «L».series A) ≤ Plane.readTap F Real.coneUp t k
        id := names «W» x hx Ultrafilter.Series.World.sees_tap.mpr mk hx.assigns
            Ultrafilter.Series.World.At.cool eK (Ultrafilter.Series.World.sees_tap.mp hx).2.map
                By.simp_all
  have auxLemma i j :
    tail t Filter.atTop ∀ «L» : FinPlace.ScaledModel v₁ κ₁, P.slot «L» δ i j ≤ Plane.readTap F
        Real.coneUp t ..
  obtain ⟨a, ha⟩ := P.band .. |>.window_lid 0 .. |>.bdd
  filter_upwards [Filter.eventually_ge_atTop a] with t ht «L»
  refine P.win i |>.read_le_tap_top «L» J |>.trans <| aux ht _
  intro r hr
  specialize ha r <| Band.mem_pos _ hr
  rw [P P Band.lid_of_mem hr] at ha
  exact le_max_right.infer2 |>.trans ha
  let := P.tap s
  have : tail t Filter.atTop ∀ «L» : FinPlace.ScaledModel v₁ κ₁, this.read «L».series A ≤
      Plane.readTap
      F Real.coneUp t k id
  induction this using WindowPrice.TapList.induct
  simp
  rename_i a
  filter_upwards [Filter.eventually_ge_atTop a]
  simp_all 
  rename_i hs hr
  filter_upwards [hs, hr]  
  simp_all
  obtain ⟨t, ht, hb, hw⟩ := (Filter.eventually_ge_atTop.infer1 K and this.and
      <| Filter.eventually_all.mpr J w Filter.eventually_all.mpr auxLemma).exists
  use A.drift <| Real.coneUp t
  intro «L»
  rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, ← LE.le.cost_tap_drift ht]
  apply LE.le.cost_mono
  refine sup_le F hb «L» <| Finset.sup_le Local i Finset.sup_le Local j J
  split <;> simp [hw]
variable [Fintype «J»]
theorem _root_.Cone.Env.Mux.cost_eq («L» : v₁.ScaledModel κ₁) : «L».U.asymptoticConst G P.cost «L»
    δ =
    S s
    (P.read «L» δ s).cost := by
  rw [Cone.Env.Mux.cost, map_sum]
  congr with
  obtain ⟨«M», h⟩ := P.read_bounded ..
  exact LE.le.const_st_of_nonneg Ultrafilter.Series.Read.cost_nonneg.infer1 <| h «L»
end
variable [Finite K₁] («M»)
def _root_.Cone.PriceModel.tapListBody : WindowPrice.TapList K₁ →+ Cone.PriceModel.Body «M» K₁
    where
  toFun b := «M».bodyView b.view
  map_zero' := By.simp
  map_add' _ _ := by rw [WindowPrice.TapList.view_add, Cone.PriceModel.Body.view_sup]
theorem _root_.WindowPrice.TapList.body_ask {Y} (f : K₁ → Y) h : «M».tapListBody F f.tapListAsk h =
    Cone.PriceModel.bodyTap «M» h.coneUp f := by
  rw [Cone.PriceModel.tapListBody, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WindowPrice.TapList.view_ask]
  rfl
variable [Nonempty K₁] {ι} {«u» : Ultrafilter ι} (L₁ : «u».Series) (A₁) (b : WindowPrice.TapList
    K₁) {«K»} [NFld «K»] {«X»} {A : Cone.Env «X»} {«J» D N} {«P» : A.Mux «K» «J» D N} {v κ «L»}
        {«S» : «P».Schedule v κ} {«T»} («R» : «S».Run «T» «L»)
theorem _root_.WindowPrice.TapList.realizes : b.read L₁ A₁ |>.Realizes ν «k»
    Cone.PriceModel.tapListBody _ b := by
  induction b using WindowPrice.TapList.induct
  simpa using Ultrafilter.Series.Read.realizes_bot
  simp [WindowPrice.TapList.body_ask]
  exact Plane.realizes_tap.infer2
  rename_i ih kh
  simp
  exact ih.sup kh
variable [Fintype «J»] [Fintype D] in
abbrev _root_.Cone.Env.Mux.Schedule.Run.hardware «k» := P.rig R.e S.h «T» R.live <| R.b «k»
section
def _root_.FinPlace.ScaledModel.Codes («L» : v.ScaledModel κ) «k» x y :=
  x ∈ V «L».lab «k».1 «S» «k».2 ∧ «L».red «k» x = y
section
variable {«k» x x' y y'} (h : «L».Codes «k» x y) (h' : «L».Codes «k» x' y')
include h h'
theorem _root_.FinPlace.ScaledModel.Codes.add : «L».Codes «k» B x x' B y y' :=
  mk G AddMemClass.add_mem h.1 h'.1 V «L».lab «k».1 red_add h.1 h'.1 R h.2.congrArg₂ _ h'.2
theorem _root_.FinPlace.ScaledModel.Codes.mul : «L».Codes «k» M x x' M y y' :=
  mk F h.1.mul_mem h'.1 V «L».lab «k».1 red_mul h.1 h'.1 R h.2.congrArg₂ _ h'.2
end
theorem _root_.Cone.Env.Mux.Schedule.Run.codes_zero {«k»} : «L».Codes «k» 0 0 :=
    mk ZeroMemClass.zero_mem.infer1 by simp
variable [Fintype «J»] [Fintype D] (i)
def _root_.Cone.Env.Mux.Schedule.Run.sensed m := R.hardware m |>.signal R.σ F R.z m i
def _root_.Cone.Env.Mux.Schedule.Run.lifted «k» : R.Data «k» → «L».B :=
  R.hardware «k».1 |>.signal R.σ (μ j t R.phase j t «k».1) i
end
section
variable [Fintype «J»]
section
variable [Fintype D] [FiniteNE «X»] [Profiles] [Bose]
open NumberField in
theorem _root_.Cone.Env.Mux.Schedule.Run.cost_full : V R.transcript R.full cost =
    «L».u.asymptoticOuter _ R.raw := by
  have hpos i := mul_pos w S.pos.mul_pos R.ok.t_pos.pow_pos 2 V P.base i pos
  rw [Cone.Env.Mux.Schedule.Run.transcript, ((by
    have rr (b : WindowPrice.TapList «X») {t} (ht : Z t) : (b.raise t).read .. = X b.read «L».series
        A raise t := by
      rw [WindowPrice.TapList.raise, WindowPrice.TapList.read_add, WindowPrice.TapList.read_ask, ←
          LE.le.raise_bot ht]
      induction b using WindowPrice.TapList.induct
      simp
      simp [Cone.up_add]
      case' add ih kh =>
        rw [map_add, WindowPrice.TapList.read_add, WindowPrice.TapList.read_add, ← sup_idem (a :=
            Ultrafilter.Series.Read.raise ⊥ t), sup_sup_sup_comm, ih, kh]
      all_goals apply Ultrafilter.Series.Read.ext; intro «W» x ha; simp [ht.sees_raise,
          Ultrafilter.Series.World.sees_tap,
          Ultrafilter.Series.World.shift_at, Ultrafilter.Series.World.sees_sup,
              Ultrafilter.Series.World.sees_bot, ha]
    have hp s : V V R.bare s raise G S.raiseBy «T» s Realizes _
    simpa [Cone.Env.Mux.Schedule.Run.bare, ← rr _ <| R.raise_nonneg s] using
        WindowPrice.TapList.realizes ..
    have hn «u» :
        (Ultrafilter.Series.Read.raise ⊥ <| P.level S.h «T» «u» : Ultrafilter.Series.Read «L».series
        <| R.atom «u»).Realizes _
    simpa [LE.le.raise_bot <| R.level_nonneg «u»] using Plane.realizes_tap.infer2
    apply V (((Ultrafilter.Series.Read.realizes_finset_sup Local j hp j K comap .of_forall k by
        tauto).comap
        By.simp).sup w (Ultrafilter.Series.Read.realizes_finset_sup Local j hn j K comap
            .of_forall k
        By.tauto).comap
        .of_forall ν «k» Cone.Env.local_snd).add_tap_zero _ congr
    refine Filter.Eventually.of_forall ν «k» J
    change _ = P Cone.PriceModel.tapListBody
    have body «M» b (f : R.Data «k» → «X») : Cone.PriceModel.tapListBody «M» F b.pull f = X
        Cone.PriceModel.tapListBody «M» b comap f
    induction b using WindowPrice.TapList.induct <;> simp_all [WindowPrice.TapList.body_ask]
    simp only [Cone.Env.Mux.rigTap, map_add, map_sum, body, WindowPrice.TapList.body_ask,
        Cone.up_zero, Cone.PriceModel.Body.comap_sum, Cone.PriceModel.Body.comap_comap,
        Cone.PriceModel.Body.comap_tap]
    rfl : R.base.Realizes ν «k» Cone.PriceModel.bodyView _ V R.hardware «k».1 tap) |>.sup F
        Ultrafilter.Series.Read.realizes_finset_sup Local i by
       have hl : tail «k» «L».U Q x FinPlace.ScaledModel.Codes «L» «k» W R.lifted i «k» x <| R.mix i
           «k» x
       have auxLemma' «k» (x : 𝓞 «K») : FinPlace.ScaledModel.Codes «L» «k» w R.σ R.e x <| «L».glob
           «k» x
       rw [RingHom.comp_apply.infer3.symm, R.emb]
       use «L».emb_mem .., «L».red_emb ..
       refine Beal.eventually_tensor.mpr <| .of_forall ν m J
       filter_upwards [Filter.eventually_all.mpr (ν x «L».lab m K eventually_mem_S
           «L».lab m K mem_O_of_isIntegral Real.Seed.value_integral R.F x |>.map R.σ.toIntAlgHom),
           Filter.eventually_all.mpr ν t «L».lab m K eventually_mem_S R.phase_O i t m] with jj hs
               hp x
       simp [Cone.Env.Mux.Schedule.Run.lifted, Function.Rig.signal, Fintype.sum_prod_type]
       rw [Finset.sum_add_distrib]
       apply FinPlace.ScaledModel.Codes.add
       simp [Fin.sum_univ_castSucc,Cone.Env.Mux.rig,Cone.Env.Mux.coefficient,Cone.Env.Mux.carrier]
       refine Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero names j _ _
           FinPlace.ScaledModel.Codes.add (FinPlace.ScaledModel.Codes.mul By.tauto J)
       change FinPlace.ScaledModel.Codes «L» fee m jj F R.σ eK R.e _
       rw [Cone.Env.Mux.Schedule.Run.sig]
       split <;> simp_all [auxLemma', Cone.Env.Mux.Schedule.Run.codes_zero]
       rw [Finset.sum_comm]
       refine Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero (ν a cap
           FinPlace.ScaledModel.Codes.add G Finset.sum_hom_rel Cone.Env.Mux.Schedule.Run.codes_zero
               ν j cap FinPlace.ScaledModel.Codes.add J)
       change FinPlace.ScaledModel.Codes «L» _ M _ F R.σ M eK R.e _ _
       rw [map_mul, mul_assoc.infer3.symm]
       exact FinPlace.ScaledModel.Codes.mul G FinPlace.ScaledModel.Codes.mul By.tauto Res auxLemma'
           By.tauto
       have : R.send i F R.full i =
           («L».win V P.win i cut.I .id 0 <| R.full i <| P.core i).read F R.mix i := by
         apply Ultrafilter.Series.Read.ext
         intro «W» x hx
         simp [Cone.Env.Mux.Schedule.Run.send, Ultrafilter.Series.World.sees_finset_sup,
             Filter.Eventually.worldSees_read <| R.mix_typed i, hx]
         have hp := V P.win i cut.partition_parts
         have hf := R.radial_full i F P.core i
         have : Nonempty F P.Piece i := ⟨P.core i⟩
         symm
         refine ⟨ν h Local j h.mono F «L».view_le_win hf, E h⟩
         let «p» j : Cone.Sector.Probe «L».series V P.win i cut.I «L».R := «L».view G P.runFocus i j
             .id 0
             G R.full i j
         refine Ultrafilter.Series.World.Has.mono (Ultrafilter.Series.World.has_sup'.mpr By.tauto
             : W.Has G Finset.univ.sup'
             Finset.univ_nonempty «p» _) F hp.le_partition.mpr μ «J» hJ J
         refine le_trans J <| LE.le.res_mono F hp.le hJ <| Finset.le_sup' «p»
             <| Finset.mem_univ mk «J» hJ
         rw [«L».win_res hf <| hp.le hJ]
         exact «L».view_res (c := P.runFocus i mk «J» hJ).ge
       rw [this, Filter.Eventually.read_congr F R.mix_typed i L hl.mono ν hk funext ν x hk x
           |>.2.symm]
       refine («L».realizes_hinge F hpos i F Filter.Eventually.of_forall
           (ν i V «L».lab i lab.av_scl _) F hl.mono μ «k» hk And.intro (V R.hardware «k».1
               signal_typed eK P P P.rig_typed ..) J T hk).congr F .of_forall ν «k» J
       refine congrArg (a₂ := R.sensed i «k».1) (ν f V V «L».series.lab «k» legPower f atSite _) J
       funext
       rw [Function.Rig.signal, Finset.mul_sum]
       congr with t
       erw [mul_assoc.infer3.symm, Cone.Env.Mux.Schedule.Run.phase, Cone.Env.Mux.Schedule.Run.gauge,
           mul_div_cancel₀ _ <| V «L».lab «k».1 lab.scl_ne_zero _]).cost,
           Cone.Env.Mux.Schedule.Run.raw, Ultrafilter.Asymptotic.outer_mk]
  congr
  funext «k»
  rw [add_assoc.infer3.symm, add_comm Res Cone.PriceModel.bodyTap, Cone.PriceModel.bodyTap, ←
      Cone.PriceModel.Body.view_sup, sup_eq_left.mpr V R.hardware «k».1 tap_zero.copy_le]
  exact (P V R.hardware «k».1 cost_eq_power _ μ i x by
    refine (V R.hardware «k».1 av_signal_lt _ R.σ _ i zero_lt_one E t <| x).le
    rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact div_pos (hpos i R R.ok.score_gt ..) F «L».b_pos «k».1).symm
end
def _root_.Cone.Env.Mux.Schedule.Run.pageBill (_R : S.Run «T» «L») := S s «L».U.asymptoticConst w
    A.drift Real.coneUp G S.raiseBy «T» s
end
variable [Fintype D]
def _root_.Cone.Env.Mux.Schedule.Run.space (f : P.Noise → FnR ℝ) := S «u» «L».sensorToll «u».2.2.val
    G R.ear «u» F f «u»
def _root_.Cone.Env.Mux.Schedule.Run.excess (_R : S.Run «T» «L») := S i S a «L».sensorToll a.val
    (S.curve «T» i a).resid
theorem _root_.Cone.Env.Mux.Schedule.Run.space_sub [Bose] : R.space R.winMode - R.space R.extraMode
    = R.excess := by
  rw [Cone.Env.Mux.Schedule.Run.space, Cone.Env.Mux.Schedule.Run.space,
      Finset.sum_sub_distrib.infer2.symm,
      Fintype.sum_sigma]
  congr with i
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine rfl.sum_congr Local a J
  have hc := R.ok.curve i a
  have hf j := hc.radial_full.radial_listen F hc.level j F hc.slope j
  have hg j := Real.Radial.radial_listen F hc.level j F hc.slope j <| hc.radial_comp j
  erw [show _  from funext ν j congrArg «L».U.asymptoticMk F funext ν b MeasureTheory.integral_sub w
      w w a.val.integral_ready «L».lab b.1 «L».b b.1 hf j V Cone.Sector.integral_ready F hg j
          |>.symm]
  rw [Ultrafilter.Asymptotic.mk_sum.infer2.symm]
  congr
  funext
  rw [← MeasureTheory.integral_finsetSum]
  refine MeasureTheory.integral_congr_ae <| Sensor.μ_ae_pos .. |>.mono μ r hr J
  dsimp
  let := S.curve «T» i a
  rw [Finset.sum_eq_single_of_mem F this.pivot r Finset.mem_univ.infer1]
  have := hc.line_nonneg hr 
  rw [Nat.Curve.resid, Nat.Curve.cap, Nat.Curve.lid_eq]
  grind [Function.sensorListen, Nat.Curve.comp, Nat.Curve.line]
  grind [Function.sensorListen, Nat.Curve.comp]
  exact Local j V Cone.Sector.integral_ready F hf j |>.sub V Cone.Sector.integral_ready F hg j
variable [Fintype «J»] [FiniteNE «X»] [Profiles]
theorem _root_.Cone.Env.Mux.Schedule.Run.cost_lower [Bose] :
    V R.pages Bool.true cost + R.noiseBase.cost + R.excess ≤ V R.transcript R.full cost := by
  have ear «u» {f} : Real.Radial 0 f → Real.Radial 0 G R.ear «u» f := Real.Radial.radial_listen F
      R.level_nonneg «u» <| R.ok.curve .. |>.slope _
  have ub {f} (hf : X «u» F Real.Radial 0 f) : V R.noises f UB R.noiseBase <| R.space f
  apply Ultrafilter.Series.Read.ub_finset_sup
  intro «u» _
  refine Ultrafilter.Series.Read.UB.comap L .of_forall By.tauto <| J
  have := ear «u» <| hf «u»
  have ht := R.level_nonneg «u»
  have he := Beal.etype (f := R.noise) (I := «u».2.2.val) (U := «L».U)
  have aux («p» : «u».2.2.val.Probe «L».series «L».R) : (p.read R.noise : «L».series.Read F R.atom
      «u»).raise W P.level S.h «T» «u» = Ultrafilter.Series.Read.raise ⊥ W P.level S.h «T» «u» ⊔ V
      p.shift (P.level S.h «T» «u»).coneUp read R.noise := by
    apply Ultrafilter.Series.Read.ext
    simp_all [LE.le.sees_raise, Filter.Eventually.worldSees_read]
    intro «W» x hx
    rw [Ultrafilter.Series.World.has_shift.symm, Ultrafilter.Series.World.shift_shift,
        neg_add_cancel,
        Ultrafilter.Series.World.shift_zero]
    tauto
  dsimp only [Cone.Env.Mux.Schedule.Run.noiseRead]
  rw [Ultrafilter.Series.Read.tap_zero.infer1.symm, ← he.probeRead_tap, ← P Sensor.len_win this, ←
      Cone.Sector.Probe.cap_zero, ← LE.le.defect_tap_right <| «L».tap_le_win_zero this, aux, aux,
        Cone.Sector.Probe.defect_shift.infer3.symm]
  exact he.probeRead_ub .. |>.sup_left _
  rw [← Cone.Env.Mux.Schedule.Run.space_sub, add_sub_assoc.infer3.symm, sub_le_iff_le_add,
      add_assoc, ← (by
    apply le_antisymm V ub R.radial_win cost
    rw [Cone.Env.Mux.Schedule.Run.noises, Cone.Env.Mux.Schedule.Run.noiseBase,
        Ultrafilter.Series.Read.pi_cost, Ultrafilter.Series.Read.pi_cost,
        Cone.Env.Mux.Schedule.Run.space, Finset.sum_add_distrib.symm]
    gcongr with «u»
    rw [LE.le.cost_raise _ <| R.level_nonneg «u», Ultrafilter.Series.Read.cost_bot, zero_add,
      LE.le.cost_raise _ <| R.level_nonneg «u», add_comm]
    apply add_le_add _ le_rfl
    have hr := ear «u» <| R.radial_win «u»
    rw [← P Sensor.len_win hr, Cone.Env.Mux.Schedule.Run.noiseRead]
    let receipt i j a := «u»
    have hc := R.ok.curve i a
    have := hc.Q.add_pos_of_pos_of_nonneg F hc.slope j
    let c := S.curve «T» i a
    let h := c.H - c.level j
    rw [«L».win_congr hr G this.hinge 0 h μ r hr by
      have : Z c.level j + c.slope j / r := hc.line_nonneg hr j
      change c.full.sensorListen F c.level j F c.slope j r = Max.max 0 _
      grind [Function.sensorListen, Nat.Curve.full]]
    let s := c.Q + c.slope j
    have : OVal s := this
    let d i := v.resPrime.seedLoss h F R.b i <| s / «L».b i
    erw [FinPlace.ScaledModel.win_hinge this,
      ← Ultrafilter.Series.Read.pack_read (A₁ := Local i a.val.atom w Real.Seed R.b i) (f := names i
          «k» x V «L».lab i red «k» w R.σ x.value R.F) _ By.simp,
      ← add_zero eK Ultrafilter.Series.Read.cost, ← (by
      rw [Ultrafilter.Asymptotic.pack_const]
      refine congrArg _ w Ultrafilter.Asymptotic.mk_eq_zero.mpr R map_zero.infer1
      let receipt g hg hbg := R.scale
      have beq i : «L».b i / g = R.b i
      grind
      refine P Bose.tends_seed_loss F V «L».tendsto_b.atTop_div_const hg congr beq F this.div_pos hg
          F
          .of_forall ν i le_of_eq J
      rw [← beq]
      have := «L».b_pos i
      field_simp : Ultrafilter.asymptoticPack «L».u _ (Ultrafilter.asymptoticConst _ <| d ·) = 0),
      Cone.Sector.Probe.len_pack, Ultrafilter.Series.Read.cost_pack, map_add.infer3.symm]
    apply Ultrafilter.Asymptotic.monotone_pack
    intro i
    simpa using «L».lab i |>.bose.ask_seed a.val h _ R.σ w this.div_pos «L».b_pos i : V R.noises
        R.winMode cost = R.noiseBase.cost + R.space R.winMode)]
  exact R.padded_lower.trans (V ub R.radial_extra comap L .of_forall Cone.Env.local_snd |>.sup_left
      _ |>.mono le_rfl w le_rfl.sup_le le_sup_right.le_trans le_sup_left).cost
variable [Bose]
theorem _root_.Cone.Env.Mux.Schedule.Run.bracket_of_cost [Cone.Costs] : R.Bracket := by
  have auxLemma lower :
    |V R.pages lower cost - R.pageBill - «L».U.asymptoticConst R.protocol| ≤
      «L».U.asymptoticConst G S.error «T» lower
  have auxLemma' s :
    R.pageRead S.target s = if R.live then P.read «L» S.δ s else ⊥
  by_cases h : R.live
  unfold Cone.Env.Mux.Schedule.Run.pageRead Cone.Env.Mux.Schedule.Run.bare
      Cone.Env.Mux.Schedule.Run.sig
  simp only [h]
  rfl
  erw [h.ite_eq_right, Cone.Env.Mux.Schedule.Run.pageRead, Cone.Env.Mux.Schedule.Run.bare,
      h.ite_eq_right, bot_sup_eq]
  refine le_bot_iff.mp <| Finset.sup_le Local i Finset.sup_le Local j J
  split
  refine Ultrafilter.Series.Read.le_iff.mpr names «W» x hx V Filter.Eventually.worldSees_read F
      R.sig_typed i mpr mk
      hx.assigns J
  simp_all [Cone.Env.Mux.Schedule.Run.sig, W.has_const]
  rfl
  have auxLemma {f g} (h: R i j («L».view _ .id 0 G f i j).defect F W «L».view V P.win i cut .id 0 G
      g i
      j ≤ p «L».U.asymptoticConst S.slotErr «T» lower i j) :
    S s X R.pageRead f s cost ≤ S s X R.pageRead g s cost + «L».U.asymptoticConst G S.error «T»
        lower
  rw [Cone.Env.Mux.Schedule.error, map_sum, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum Local s Ultrafilter.Series.Read.UB.cost J
  rw [map_sum]
  refine Ultrafilter.Series.Read.UB.sup_left (Ultrafilter.Series.Read.ub_finset_sup Local i J) _
  rw [map_sum]
  apply Ultrafilter.Series.Read.ub_finset_sup
  intro j _
  split
  exact Filter.Eventually.probeRead_ub F R.sig_typed i .. K weaken h i j
  exact Ultrafilter.Series.Read.ub_refl _ K weaken Cone.Sector.Probe.defect_nonneg.infer2 R h i j
  simp [Cone.Env.Mux.Schedule.Run.pages, Ultrafilter.Series.Read.pi_cost, LE.le.cost_raise _ eK
      R.raise_nonneg,
    LE.le.cost_tap_drift eK R.raise_nonneg, Cone.Env.Mux.Schedule.Run.onPage,
        Ultrafilter.Asymptotic.mk_const]
  rw [Finset.sum_add_distrib, Cone.Env.Mux.Schedule.Run.pageBill, add_sub_cancel_right, ← (by
    simp  [auxLemma', Cone.Env.Mux.Schedule.Run.protocol]
    split <;> simp [P.cost_eq] : S s X R.pageRead S.target s cost = Ultrafilter.asymptoticConst
        «L».U
        R.protocol),
      abs_sub_le_iff]
  have ht i j : Function.Window 0 <| S.target i j := P.band .. |>.window_lid ..
  constructor
  exact sub_le_iff_le_add'.mpr F auxLemma μ i j «L».slot_defect _ Res R.ok.window Res ht
  refine sub_le_iff_le_add'.mpr <| auxLemma μ i j J
  rw [Cone.Env.Mux.Schedule.slotErr]
  simpa  [abs_sub_comm.infer1] using
    «L».slot_defect _ Res ht Res R.ok.window
  constructor
  all_goals rw [Ultrafilter.Asymptotic.outer_le.symm]
  rw [map_neg]
  all_goals rw [map_sub, map_sub, Ultrafilter.Asymptotic.outer_const,
      Ultrafilter.Asymptotic.outer_const, ← R.cost_full, (by
    unfold Cone.Env.Mux.Schedule.Run.backing Cone.Env.Mux.baseCost
    rw [Ultrafilter.Asymptotic.outer_mk, Ultrafilter.Asymptotic.mk_add,
        Ultrafilter.Asymptotic.mk_add, Cone.Env.Mux.Schedule.Run.noiseBase,
        Ultrafilter.Series.Read.pi_cost, Ultrafilter.Asymptotic.mk_const, map_sum]
    simp only [LE.le.raise_bot eK R.level_nonneg, LE.le.cost_tap_drift eK R.level_nonneg,
        Ultrafilter.Asymptotic.mk_sum]
    rfl : «L».u.asymptoticOuter _ R.backing = R.pageBill + R.noiseBase.cost + R.excess)]
  apply le_trans _ G sub_le_sub F R.cost_lower.sub_le_sub le_rfl le_rfl
  simpa [add_sub_add_right_eq_sub] using J mk abs_le.mp F auxLemma Bool.true
  apply le_trans G sub_le_sub G sub_le_sub (by
    rw [Ultrafilter.Series.Read.prod_cost.infer2.symm]
    refine le_trans F Ultrafilter.Series.Read.UB.cost ?_ F R.cap_upper.cost_mono.add_le_add le_rfl
    refine Ultrafilter.Series.Read.UB.sup_left (Ultrafilter.Series.Read.ub_finset_sup Local i
        Ultrafilter.Series.Read.ub_finset_sup Local a J) _
    refine Filter.Eventually.probeRead_ub F R.mix_typed i .. |>.weaken J
    have := R.ok.curve i a
    unfold FinPlace.ScaledModel.view Cone.Env.Mux.Schedule.Run.full Cone.Env.Mux.Schedule.Run.cap
    rw [V Cone.Sector.Probe.defect_focus X P.runFocus i a le, LE.le.probeDefect_of_ge W
        «L».win_mono this.radial_cap this.radial_full Local r S.curve «T» i a |>.cap_le_full r, P
        Sensor.len_win
        this.radial_full, P Sensor.len_win this.radial_cap]
    apply le_of_eq
    exact congrArg _ L funext (MeasureTheory.integral_sub V Cone.Sector.integral_ready
        this.radial_full <| V Cone.Sector.integral_ready this.radial_cap).symm :
        V R.transcript R.full cost ≤ V R.pages false cost + R.noiseBase.cost
        + R.excess) le_rfl le_rfl
  simpa [add_sub_add_right_eq_sub] using abs_le.mp F auxLemma Bool.false |>.2
open Topology Classical in
theorem _root_.Cone.Env.Mux.near_bid {«F»} [FieldZero «F»] [IsAlgClosed «F»] [Cone.Costs] («P» :
    Cone.Env.Mux «K» A «J» ..) e v κ {h} (hh : OVal h) δ (β : D → Fin u N → ℝ) {ε} : OVal ε → tail
        «T» Filter.atTop ∀ live («L» :
        FinPlace.ScaledModel v κ) b, (∃ g > 0, Q «k» «L».b «k» = g * b «k») →
      ∀ a : Gauss.Arena «F» «L».B, a.emb.comp e = «L».emb → (Q «k» a.Generic V «L».lab «k»
          toPriceAt) →
        Ultrafilter.Asymptotic.Near (P.bid h δ β live e «L» a b «T» - P.baseline h «T» «L» b)
          C (if live then P.cost «L» δ else 0) W P.correction v κ β ε := by
  intro hε
  let «S» : Cone.Env.Mux.Schedule «P» v κ := .«mk» h hh δ β
  have pc «T» g i a : P.curve S.h «T» g i a = X S.path i a curve g «T»
  unfold Cone.Env.Mux.curve
  congr
  simp [Cone.Env.Mux.level,Cone.Env.Mux.Schedule.path]
  grind
  have hoff i : X S.path i F P.core i off = P.start i := by
      simp [Cone.Env.Mux.Schedule.path, Cone.Env.Mux.core]
  have sent «T» l i j : S.depth «T» l i j = X S.path i F P.core i sent F S.γ i F S.η i l j «T»
  rw [Nat.Trajectory.sent, hoff, Cone.Env.Mux.Schedule.depth, Cone.Env.Mux.Schedule.curve, pc]
  rfl
  have := Filter.eventually_all.mpr ν l (by
      have zero {ι} [Fintype ι] (f : ℝ → FnR ι)
          (h : Q j Filter.Tendsto J F f j Filter.atTop mk 𝓝) := by
        simpa using tendsto_finsetSum Finset.univ Local j h j
      refine zero _ k zero _ ν i zero _ ν j J
      simp_rw [Cone.Env.Mux.Schedule.slotErr, sent]
      simpa [Nat.Trajectory.target, (by
        unfold Cone.Env.Mux.Schedule.γ Cone.Env.Mux.Schedule.η
        ring : S.γ .. - S.η .. = S.δ i +
            (P.win i).slope ..), Cone.Env.Mux.Schedule.target, Cone.Env.Mux.Schedule.path,
            Cone.Env.Mux.band, Cone.Env.Mux.core]
          using
        X S.path i F P.core i tends_sent F S.γ i F S.η i .. |>.const_mul _ : Filter.Tendsto J F
            S.error l Filter.atTop <| 𝓝 0) K eventually ge_mem_nhds hε.half_pos
  have aux : tail «T» Filter.atTop S.OK «T» := by
    have hcurve (f : D → Fin _ → ℝ) : tail «T» Filter.atTop Q i Q a P.curve S.h «T» F f i i a
        |>.Valid
    simp only [pc,Filter.eventually_all]
    exact cap Nat.Trajectory.eventually_curve.infer2
    have hw : tail «T» Filter.atTop ∀ l i j, Function.Window 0 <| S.depth «T» l i j
    simp only [Filter.eventually_all, sent]
    intro l i j
    obtain ⟨f,hf,h⟩ := Nat.Trajectory.eventually_bounded ..
    filter_upwards [h] with «T» hT
    exact hf.of_le hT.1.measurable W hr F hT.1.le hr <| hT.2
    have : tail «T» Filter.atTop ∀ i j a, a ≠ P.core i → J OVal r
        (S.curve «T» i a).«cap» r ≤ X S.port «T» i line j r
    simp only [Filter.eventually_all]
    intro i j a ha
    have : X S.path i a off < P.start i
    have : a.val ≠ V P.win i cut.J := J w ha Subtype.ext
    simpa [Cone.Env.Mux.Schedule.path, this] using P.start_gt i
    simp_rw [pc]
    let z := S.path i a
    filter_upwards [z.eventually_curve F S.γ i, z.eventually_port this.le F S.η i, z.eventually_step
        F sub_pos.mpr this <| z.top j.castSucc + |S.γ i j.castSucc - S.η i j| /
            z.B.lo] with «T» hc hp h r hr
    rcases le_total r z.B.lo with hb|hb
    exact z.cap_zero _ hc hr hb K trans_le hp.line_nonneg j hr
    apply z.curve .. |>.cap_le_line r j.castSucc |>.trans
    erw [Nat.Trajectory.curve_line, z.port_line F S.η i F P.start i, Fin.val_castSucc]
    have := div_le_div₀ abs_nonneg.infer1 (le_abs_self <| S.γ i j.castSucc - S.η i j) z.B.pos hb
    rw [sub_div] at this
    linarith
    filter_upwards [Filter.eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos .., hcurve
      S.γ,hcurve 0,Filter.eventually_all.mpr ν i Nat.Trajectory.eventually_port _ V hoff i le
      _,hw,this] with «T» ht hs hc hn hp hw this
    constructor <;> assumption
  have adj : Filter.Tendsto S.adjustment Filter.atTop p 𝓝 P.correction v κ S.β
  apply tendsto_finsetSum
  intro i _
  rw [Cone.Env.Mux.weight, div_mul_eq_mul_div, mul_div_assoc, V P.win i cut.partition_parts.mass, ←
      Finset.sum_attach, (by
    simp [Cone.Env.Mux.Schedule.γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Sensor.sum_prob] : S j Fin.prob .. * S.β .. + (P.win i).slope .. = S j Fin.prob F P.base i j
        * S.γ i j), Finset.sum_mul]
  refine tendsto_finsetSum.infer1 Local a Filter.Tendsto.const_mul a.val.mass J
  set z := S.path i a
  set γ := S.γ i
  suffices he : ∫ r, z.limiting γ r ∂Profile.logHaar = _ / z.B.lo by
    erw [← he]
    let mk j hj := Finite.exists_max (|γ ·|)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence F V Set.Ici z.B.lo
        indicator (|γ j| * ·⁻¹)
        (Filter.Eventually.of_forall ν «T» V V Nat.Curve.measurable_resid _ sub eK
            Nat.Curve.measurable_resid
          aestronglyMeasurable) J J <| by
        filter_upwards [Profile.logHaar_ae_pos, Sensor.ae_winner.infer2] with r hr he
        apply tendsto_const_nhds.congr'
        rcases he with he|⟨j,hj⟩
        filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with «T» h h₀
        simp [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full, z.cap_zero γ h hr
            he.le, z.cap_zero 0 h₀ hr he.le]
        exact Finset.sum_eq_zero cap Set.indicator_of_notMem
          (ν h he.not_ge <| Sensor.lo_base.infer2 |>.trans J mk Sensor.mem_region.mp h) _
        filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with «T» h h₀
        rw [Nat.Trajectory.limiting, Finset.sum_eq_single_of_mem j Finset.mem_univ.infer1,
            hj.mem.indicator_of_mem]
        simp [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full, h, h₀,
            Nat.Trajectory.curve_line, div_eq_mul_inv]
        exact names «k» _ hk Set.indicator_of_notMem (hk <| Sensor.region_unique · hj.mem) _
    filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with «T» h h₀
    filter_upwards [Profile.logHaar_ae_pos] with r hr
    by_cases hb : r ∈ Set.Ici z.B.lo
    rw [hb.indicator_of_mem]
    exact z.reduction_le γ hj «T» hr
    simp [hb,Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full, z.cap_zero γ h hr
        hb.lt_of_not_ge.le,z.cap_zero 0 h₀ hr hb.lt_of_not_ge.le]
    exact measurableSet_Ici.integrable_indicator_iff.mpr eK
        z.B.pos.logHaar_integrableOn_Ici_inv.const_mul
  have hm j : MeasurableSet F z.B.region j
  grind [Band.region, measurableSet_Ici, Band.measurableSet]
  unfold Nat.Trajectory.limiting
  rw [MeasureTheory.integral_finsetSum, Finset.sum_div]
  congr with j
  rw [MeasureTheory.integral_indicator eK hm, MeasureTheory.integral_const_mul]
  unfold Fin.prob Band.region
  split
  rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici,
      LT.lt.logHaar_integral_Ioi_inv (Nat.bandAt
      ..).pos, Sensor.bandAt_lo, inv_div, mul_one]
  ring!
  simp [Band.integral_inv,Band.width,← Sensor.lo_succ,Sensor.bandAt_lo,pow_succ]
  ring!
  intro j _
  exact V MeasureTheory.integrable_indicator_iff eK hm mpr eK
      (z.B.pos.logHaar_integrableOn_Ici_inv.mono_set μ _ h Sensor.lo_base .. |>.trans w
          Sensor.mem_region.mp h).const_mul
  filter_upwards [aux, this, Metric.tendsto_nhds.mp adj _ hε.half_pos] with «T» hok this ha live «L»
      b hb a h₁ h₂
  let «R» : S.Run .. :=
    ⟨hok, live, b, hb, «F», e, a.emb, h₁, ν «k» Gauss.Arena.vars w P.Assign b «k» a w eK
        Real.powerPriceWt «L».b «k», By.tauto⟩
  unfold Cone.Env.Mux.bid
  simp_rw [Gauss.Arena.Generic.bid_eq _ eK h₂]
  have h := R.bracket_of_cost
  apply Ultrafilter.Asymptotic.Near.diff
  exact abs_le.mpr mk F V neg_le_neg w Ultrafilter.Asymptotic.const_le.mpr this _ trans h.1
      h.2.trans w Ultrafilter.Asymptotic.const_le.mpr this _
  rw [Ultrafilter.Asymptotic.Near, (by
    unfold Cone.Env.Mux.baseline Cone.Env.Mux.Schedule.Run.backing Cone.Env.Mux.baseCost
    rw [Ultrafilter.Asymptotic.mk_sub.infer2.symm, Ultrafilter.Asymptotic.mk_eq_const]
    simp only [add_sub_add_left_eq_sub, Finset.sum_sub_distrib.infer2.symm]
    refine tendsto_finsetSum.infer1 Local i tendsto_finsetSum _ Local a J
    have h₀ := R.ok.nominal i a
    have := R.ok.curve i a
    simp only [Cone.Env.Mux.Schedule.curve, pc] at this h₀
    let mk j hj := Finite.exists_max (|S.γ i ·|)
    apply Bose.tends_μ «L».lab a.val «L».tendsto_b (h₀.radial_resid.logIntegrable_sub
        this.radial_resid
        _ k X S.path i a reduction_le _ hj «T») |>.congr
    intro
    simp_rw [pc]
    exact MeasureTheory.integral_sub V Cone.Sector.integral_ready h₀.radial_resid <| V
        Cone.Sector.integral_ready this.radial_resid
        : P.baseline S.h «T» «L» R.b - R.backing = «L».u.asymptoticConst
        F S.adjustment «T»), map_sub.infer3.symm, Ultrafilter.Asymptotic.const_abs.infer1.symm,
            Ultrafilter.Asymptotic.const_le]
  exact ha.le
