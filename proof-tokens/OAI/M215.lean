import OAI.NumberTheory.Beal.Sensor.Readings
import OAI.NumberTheory.Beal.Sensor.Toll
import OAI.NumberTheory.Beal.Sensor.Trajectory
import OAI.NumberTheory.Beal.WindowProtocol.Near
-- From OAI/NumberTheory/Beal/Sensor/FormulaLimit.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Taking the large-spacing limit

 We finish the sensor formula, given the
bracket estimate.
-/
-- From OAI/NumberTheory/Beal/Sensor/Main.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! Main theorem on sensor costs. -/
/-! Boundedness of the protocol reading's price. -/
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor MeasureTheory Profile Asymptotic Filter Topology Classical
section

variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J» D N} {«P» : Mux K A «J» D N}
namespace Schedule
variable {v κ} («S» : Schedule «P» v κ)

def path i (a : P.Piece i) : Trajectory N := ⟨P.base i,
    S.h,
    S.pos,
    if a.val = (P.win i).cut.J then P.start i else N,
    by split; exact P.start_gt i |>.le; rfl,
    (if a.val = (P.win i).cut.J then Fin.lastCases 0 F P.top i · else 0),
    by simp⟩

omit [NumberField K] in
theorem path_curve «T» g i a :
    P.curve S.h «T» g i a = X S.path i a curve g «T» := by
  unfold Mux.curve
  congr
  dsimp  [level, path]
  grind

omit [NumberField K] in
theorem off_core i : X S.path i F P.core i off = P.start i := by simp [path, core]

theorem sent_core «T» lower i j :
    S.depth «T» lower i j =
      X S.path i F P.core i sent F S.γ i F S.η i lower j «T» := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

theorem eventually_ok [Finite D] : tail «T» atTop S.OK «T» := by
  have hcurve (f : D → Fin _ → ℝ) : tail «T» atTop R i a P.curve S.h «T» F f i i a |>.Valid
  simp_rw [S.path_curve]
  exact eventually_all.mpr k eventually_all.mpr k Trajectory.eventually_curve ..
  have hw : tail «T» atTop ∀ l i j, Window 0 <| S.depth «T» l i j
  simp_rw [sent_core]
  exact eventually_all.mpr k eventually_all.mpr k eventually_all.mpr k
      Trajectory.eventually_window ..
  have he : tail «T» atTop ∀ i j a, a ≠ P.core i → Q r OVal r →
      (S.curve «T» i a).«cap» r ≤ X S.port «T» i line j r
  refine eventually_all.mpr ν i eventually_all.mpr ν j eventually_all.mpr ν a eventually_all.mpr ν
      ha J
  have ho : X S.path i a off < P.start i
  have hne : a.val ≠ (P.win i).cut.J := (ha <| Subtype.ext ·)
  simpa [path, hne] using P.start_gt i
  simp_rw [S.path_curve]
  apply Trajectory.eventually_exterior <;> assumption
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos ..,
    hcurve S.γ,hcurve 0,eventually_all.mpr ν i Trajectory.eventually_port _ V S.off_core i le
        _,hw,he]
    with «T» ht hs hc hn hp hw he
  constructor
  assumption
  assumption
  assumption
  assumption
  assumption
  assumption
  omega
variable [Fintype D]

/-- Exact residual reduction, across sensors and pieces. -/
def adjustment «T»   :=
  S i S a a.val.mass *
    ∫ r, X S.path i a reduction F S.γ i «T» r ∂logHaar

theorem tends_adjustment : Tendsto S.adjustment atTop <| 𝓝 <| P.correction v κ S.β := by
  apply tendsto_finsetSum
  intro i _
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, (by
    simpa [P.win i |>.cut.partition_parts.mass] using Finset.sum_attach .. |>.symm : (P.win
      i).cut.I.mass = ∑ a : P.Piece i, a.val.mass), (by
    simp  [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob] : S j prob .. *
      S.β .. + (P.win i).slope .. =
      S j prob F P.base i j * S.γ i j), Finset.sum_mul]
  exact tendsto_finsetSum _ μ a _ S.path .. |>.tends_reduction _ |>.const_mul a.val.mass

variable [Bose] {«T» L}
  [Fintype «J»]

variable {«S»} in
theorem Run.final_bound [Finite «X»] [Nonempty «X»] («R» : S.Run «T» L) (h : R.Bracket) {ε } :
    (Q lower S.error «T» lower ≤ ε / 2) → |S.adjustment «T» - P.correction v κ S.β| ≤ ε / 2 → Near
    (R.raw - P.baseline S.h «T» L R.b) C R.protocol W P.correction v κ S.β ε :=
  by
  intro he ha
  apply Near.diff
  exact abs_le.mpr mk F V neg_le_neg w const_le.mpr he _ trans h.1 h.2.trans <| const_le.mpr <| he
    _
  rwa [Near, (by
    unfold baseline backing baseCost
    rw [← mk_sub, mk_eq_const]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine tendsto_finsetSum _ μ i _ tendsto_finsetSum _ μ a _ J
    have h₀ := R.ok.nominal i a
    have h := R.ok.curve i a
    rw [curve, S.path_curve] at h
    rw [S.path_curve] at h₀
    apply (Bose.tends_μ L.lab a.val L.tendsto_b <| Trajectory.integrable_reduction _ _ h₀ h).congr
    intro
    simp_rw [S.path_curve]
    exact integral_sub (integral_ready _ _ _ h₀.radial_resid)
        <| integral_ready _ _ _ h.radial_resid : P.baseline .. - R.backing = const L.u
        F S.adjustment «T»), ← map_sub, ← const_abs, const_le]
end Schedule
end
open ProbeCalculus OAI.NumberTheory.Transcendence.Arith

variable {K} [Field K] [NumberField K] {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J» D N} («P» : Mux K A «J» D N) (v : FinPlace K) (κ δ)

theorem tap_le_id {Y a t } (h : a ≤ t) {L : ScaledModel v κ} (f : «X» → Y) :
    (Read.tap F up a k f : Read L.series k A) ≤
      Read.tap F up t k id := names «W» x hx World.sees_tap.mpr mk hx.assigns World.At.cool
        F (World.sees_tap.mp hx).2.map _ <| by simp [h]

variable [Profiles]
  [Fintype D] [Costs]

theorem read_bounded s : E «M» ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U «M» := by
  have auxLemma i j :
    tail t atTop ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap F up t ..
  obtain ⟨a, ha⟩ := P.band .. |>.window_lid 0 .. |>.bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  refine P.win i |>.read_le_tap_top L J |>.trans <| tap_le_id _ _ ht _
  intro r hr
  specialize ha r <| P.band .. |>.pos.trans_le hr.1
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact le_max_right .. |>.trans ha
  let localVal := P.tap s
  have hLocal : tail t atTop ∀ L : ScaledModel v κ, localVal.read L.series A ≤ Read.tap
      F up t k id
  induction localVal using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a]
    simp_all [ tap_le_id]
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    simpa   using sup_le F h₁ L <| h₂ L
  obtain ⟨t, ht, hb, hw⟩ := (eventually_ge_atTop _ |>.and
    <| hLocal.and
      <| eventually_all.mpr (eventually_all.mpr <| auxLemma ·)).exists
  use A.drift <| up t
  intro L
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le F hb L <| Finset.sup_le μ i _ Finset.sup_le μ j _ J
  split
  exact hw i j L
  exact bot_le
variable [Fintype «J»]

theorem cost_eq (L : ScaledModel v κ) : const L.U G P.cost L δ = S s (P.read L δ s).cost := by
  rw [cost, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨«M», h⟩ := P.read_bounded ..
  exact const_st_of_nonneg F Read.cost_nonneg _ <| h L

theorem bounded v κ :
    E «M» ∀ L : ScaledModel v κ, |P.cost L δ| ≤ «M» := by
  choose «M» hM using P.read_bounded v κ δ
  use S s «M» s, ν L const_le («u» := L.U).mp J
  rw [const_abs, cost_eq, abs_of_nonneg <| Finset.sum_nonneg μ _ _ Read.cost_nonneg _, map_sum]
  exact Finset.sum_le_sum μ s _ hM s L
end OAI.NumberTheory.Beal.WindowPrice.Mux
namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open Cone ProbeCalculus
variable {«X»} [Finite «X»] («M»)

def body : TapList «X» →+ Body «M» «X» where
  toFun b := Body.view «M» b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

theorem body_ask {Y } (f : «X» → Y) h : body «M» G ask f h = Body.tap «M» F up h f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl

theorem body_pull {Y } [Finite Y] b (f : Y → «X») :
    body «M» F b.pull f = X body «M» b comap f := by
  induction b using induct <;> simp_all [body_ask]

variable [Nonempty «X»] {ι} {«u» : Ultrafilter ι} (L : Series «u») (A)
  (b : TapList «X»)

theorem realizes : b.read L A |>.Realizes ν «k» body _ b := by
  induction b using induct with
  | zero => simpa   using Read.realizes_bot ..
  | ask => simp  [ body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp; exact ih.sup kh

theorem read_raise {t } : Z t → (b.raise t).read .. = X b.read L A raise t := by
  intro ht
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm, sup_idem]
end OAI.NumberTheory.Beal.WindowPrice.TapList
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile  Asymptotic Filter

variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J» D N} {«P» : Mux K A «J» D N} {v κ L}
  {«S» : Schedule «P» v κ} {«T»} («R» : S.Run «T» L)
/-! ## Realizing the base reading by the taps in the rig. -/
section
variable {ι} {«u» : Ultrafilter ι} {«C» : Series «u»}

theorem realize_pi {α } [Fintype α] {«X» : α → ι → Type}
    [R j «k» Finite <| «X» j «k»] [R j «k» Nonempty <| «X» j «k»] {A : R j «k» Env _}
    {p : Q j Read «C» <| A j} {b : R j «k» Body _ <| «X» j «k»} (h : Q j p j |>.Realizes <| b j) :
    Read.pi p |>.Realizes ν «k» S j (b ..).comap (· j) := Read.realizes_finset_sup

    μ j _ h j |>.comap <| .of_forall fun _ _ _ _ hr => hr j
variable [Fintype «J»] [Fintype D]
abbrev hardware «k» := P.rig R.e S.h «T» R.live <| R.b «k»
variable [Finite «X»] [Nonempty «X»]
end
/-! ## Lifting the sensor mix. -/
section
open NumberField

/-! ## Reductions at one stage -/

def Codes (L : ScaledModel v κ) «k» x y   :=
  x ∈ V L.lab «k».1 «S» «k».2 ∧ L.red «k» x = y
section
variable {«k» x x' } {y y' } (h : Codes L «k» x y) (h' : Codes L «k» x' y')
include h h'

theorem Codes.add : Codes L «k» B x x' <| y + y' :=
  mk G add_mem h.1 h'.1 L.lab «k».1 |>.red_add h.1 h'.1 |>.trans <| congrArg₂ _ h.2 h'.2

theorem Codes.mul : Codes L «k» M x x' <| y * y' :=
  mk G mul_mem h.1 h'.1 L.lab «k».1 |>.red_mul h.1 h'.1 |>.trans <| congrArg₂ _ h.2 h'.2
end
theorem codes_zero {«k» } : Codes L «k» 0 0 := mk F zero_mem _ L.lab «k».1 |>.red_zero _

theorem codes_sum {«k» } {ι : Type} {x : ι → L.B} {y : ι → L.R «k»}
    {s } (h : Q j Codes L «k» F x j <| y j) : Codes L «k» fee j  s x j <| fee j  s y j :=
  Finset.sum_hom_rel codes_zero names j _ _ h j |>.add

/-! ## Sensor polynomials -/

variable [Fintype «J»] [Fintype D]
variable (i )
def sensed m : P.Assign F R.b m → L.B := R.hardware m |>.signal R.σ F R.z m i

def lifted «k» : R.Data «k» → L.B :=
  R.hardware «k».1 |>.signal R.σ (μ j t R.phase j t «k».1) i

theorem lift i :
    tail «k» L.U Q x R.lifted i «k» x ∈ V L.lab «k».1 «S» «k».2 ∧ L.red «k» W R.lifted i «k» x
        = R.mix i «k» x:= by
  have auxLemma' «k» (x : 𝓞 K) : Codes L «k» w R.σ R.e x <| L.glob «k» x
  rw [← RingHom.comp_apply, R.emb]
  use L.emb_mem .., L.red_emb ..
  have auxLemma {α : L.I → Type} [Q m Finite <| α m]
    {g : Q m α m → L.B} (hg : R m t g m t ∈ V L.lab m O) :
    tail «k» L.U Q t Codes L «k» G g «k».1 t <| L.red «k» <| g «k».1 t
  rw [eventually_tensor]
  apply Eventually.of_forall
  intro m
  dsimp
  exact eventually_all.mpr ν t V V L.lab m eventually_mem_S Res hg mono μ _ hk .intro hk rfl
  have hs m (x : Seed <| R.b m)  :=
    L.lab m |>.mem_O_of_isIntegral <| Seed.value_integral R.F x |>.map R.σ.toIntAlgHom
  filter_upwards [auxLemma hs, auxLemma μ m t R.phase_O i t m]
    with «k» hs hp x
  rw [lifted, PowerPrice.Rig.signal, Fintype.sum_prod_type]
  simp 
  rw [Finset.sum_add_distrib]
  apply Codes.add
  rw [Fin.sum_univ_castSucc, (by
    simp [rig,coefficient, carrier] : (R.hardware «k».1).coeff .. = 0), map_zero, mul_zero,
      add_zero]
  refine codes_sum ν j Codes.mul F hp _ J
  change Codes L «k» w R.σ R.e _ _
  rw [carrier, sig]
  split
  simp [ auxLemma']
  simp [ codes_zero]
  rw [Finset.sum_comm]
  refine codes_sum ν a codes_sum ν j J
  change Codes L «k» M _ F R.σ M F R.e _ _ _
  rw [map_mul, ← mul_assoc]
  exact V V hp _ mul Res auxLemma' mul <| hs _
end
/-! ## Identification of the full transcript with the sensor rig. -/
section
variable [Fintype «J»] [Fintype D] [Finite «X»] [Nonempty «X»] [Profiles]

theorem send_full i :
    R.send i F R.full i =
      (L.win (P.win i).cut.I .id 0 <| R.full i <| P.core i).read F R.mix i := by
  apply Read.ext
  intro «W» x hx
  simp only [send, World.sees_finset_sup, World.sees_read <| R.mix_typed i, hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ <| R.radial_full ..).symm
variable [Bose]

theorem cost_full : V R.transcript R.full cost = outer L.u _ R.raw := by
  rw [transcript, ((by
    have hp s :
        V V R.bare s raise G S.raiseBy «T» s Realizes
          _
    simpa  [bare, ← TapList.read_raise _ _ _ <| R.raise_nonneg s] using TapList.realizes ..
    have hn «u» :
        (Read.raise ⊥ <| P.level S.h «T» «u» : Read L.series <| R.atom «u»).Realizes
          _
    simpa  [Read.raise_bot <| R.level_nonneg «u»] using Read.realizes_tap ..
    apply ((realize_pi hp |>.comap <| .of_forall ν «k» Env.local_fst ).sup
      <| realize_pi hn |>.comap <| .of_forall ν «k» Env.local_snd ).add_tap_zero _ |>.congr
    apply Eventually.of_forall
    intro «k»
    change _ = TapList.body _ _
    simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
      Body.comap_sum, Body.comap_comap, Body.comap_tap]
    rfl : R.base.Realizes ν «k» Body.view _ V R.hardware «k».1 tap).sup <| Read.realizes_finset_sup
     μ i _ by
       rw [send_full, Probe.read_congr F R.mix_typed i <|
           R.lift i |>.mono μ _ hk funext ν x (hk
         x).2.symm]
       refine (L.realizes_hinge
         W P.floorScore_pos S.pos R.ok.t_pos i w Eventually.of_forall R.av_gauge i <|
             R.lift i |>.mono
           μ «k» hk And.intro
         (R.hardware «k».1 |>.signal_typed (P.rig_typed _ _ _ _ _) ..)
         (hk · |>.1)).congr <| .of_forall ν «k» J
       suffices he : (ν x R.gauge .. * R.lifted ..) = R.sensed i «k».1 by
         exact congrArg (ν f Leg.power _ f |>.atSite _) he
       funext
       rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro t _
       rw [← mul_assoc, phase, mul_div_cancel₀ _ <| R.gauge_ne i «k».1]).cost, raw, outer_mk]
  congr
  funext «k»
  rw [← add_assoc, add_comm <| Body.tap .., PowerPrice.Rig.absorb_tap]
  exact (R.hardware «k».1 |>.cost_eq_power _ _ _ μ i x by
    refine R.hardware «k».1 |>.av_signal_lt _ R.σ _ i zero_lt_one
      (ν t J) x |>.le
    rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact div_pos (P.floorScore_pos S.pos R.ok.t_pos i |>.trans <| R.ok.score_gt ..)
        <| L.b_pos «k».1).symm
end
/-! ## Accounting for pages in the sensor transmission. -/
section
variable   
  [Fintype «J»]

/-- Page floor cost. -/
def pageBill (_R : S.Run «T» L) := S s const L.U w A.drift up G S.raiseBy «T» s
end
/-! ## Accounting for noise and residual costs. -/
section
variable [Fintype D]

/-- Noise capacities (relative to seed floors). -/
def space (f : P.Noise → ℝ → ℝ) := S «u» toll L «u».2.2.val G R.ear «u» F f «u»

/-- Residual space, total. -/
def excess (_R : S.Run «T» L) := S i S a toll L a.val (S.curve «T» i a).resid

/-- Net noise capacity: full less extra. -/
theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl μ a _ toll_savings (c := S.curve ..) L a.val <| R.ok.curve ..
variable [Profiles]

theorem noises_ub {f } (hf : Q «u» Radial 0 <| f «u») :
    R.noises f |>.UB R.noiseBase <| R.space f := by
  apply Read.ub_finset_sup
  intro «u» _
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h «u») J
  have h := Probe.ub_raise_read (L.win «u».2.2.val .id 0 <| R.ear «u» <| f «u») F .tap 0
    (etype (f := R.noise)) <| R.level_nonneg «u»
  have hr := R.radial_ear «u» <| hf «u»
  rwa [Probe.read_tap etype, Read.tap_zero,
    Probe.defect_tap_right <| L.tap_le_win_zero hr, Probe.cap_zero, len_win _ _ hr] at h
end

/-! ## Bracket inequality from recovery and accounting. -/

variable [Fintype «J»] [Fintype D] [Finite «X»] [Nonempty «X»]

omit [Finite «X»] [Nonempty «X»] in
theorem outer_backing [Costs] :
    outer L.u _ R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  unfold backing baseCost
  rw [outer_mk, mk_add, mk_add, noiseBase, Read.pi_cost, mk_const, map_sum]
  simp only [Read.raise_bot <| R.level_nonneg _, Read.cost_tap_drift <| R.level_nonneg _, mk_sum]
  rfl
variable [Profiles]

/-- Cost of padding with complementary profiles. -/
theorem cost_lower [Bose] :
    V R.pages true cost + R.noiseBase.cost + R.excess ≤ V R.transcript R.full cost := by
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add, add_assoc, ← (by
    apply le_antisymm V R.noises_ub R.radial_win cost
    rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro «u» _
    rw [Read.cost_raise _ <| R.level_nonneg «u», Read.cost_bot, zero_add,
      Read.cost_raise _ <| R.level_nonneg «u», add_comm]
    apply add_le_add _ le_rfl
    have hr := R.radial_ear «u» <| R.radial_win «u»
    rw [← len_win _ _ hr, noiseRead]
    rcases «u» with ⟨i,j,a⟩
    have hc  := R.ok.curve i a
    have hpos := add_pos_of_pos_of_nonneg hc.Q <| hc.slope j
    rw [L.win_congr hr W Radial.hinge 0 _ hpos μ _ h hc.listen_full h j]
    exact L.win_seed R.scale _ R.σ _ hpos : V R.noises R.winMode cost = R.noiseBase.cost
        + R.space R.winMode)]
  exact R.padded_lower.trans ((R.noises_ub R.radial_extra |>.comap
      <| .of_forall k Env.local_snd).sup_left
    _ |>.mono le_rfl <| sup_le le_rfl <| le_trans  le_sup_right le_sup_left).cost
variable [Bose]

theorem bracket_of_cost [Costs] : R.Bracket := by
  have auxLemma'' {«G» : Type} [AddCommGroup «G»] (p b e a z : «G») :
    p + b + e - B B a b e - z = p - a - z
  abel
  have auxLemma lower :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U G S.error «T» lower
  have auxLemma' s :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥
  by_cases h : R.live
  unfold pageRead bare sig
  simp only [h]
  rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp <| Finset.sup_le μ i _ Finset.sup_le μ j _ J
  split
  refine Read.le_iff.mpr names «W» x hx V World.sees_read F R.sig_typed i mpr mk hx.assigns J
  simp_all [sig, W.has_const]
  rfl
  have auxLemma lower {f g} (h: R i j (L.view _ .id 0 <| f i j).defect
      (L.view V P.win i cut .id 0 <| g i j) ≤
        const L.U (S.slotErr «T» lower i j)) :
    S s X R.pageRead f s cost ≤ S s X R.pageRead g s cost + const L.U G S.error «T» lower
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum μ s _ Read.UB.cost J
  rw [map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup μ i _ J) _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro j _
  split
  exact Probe.read_ub F R.sig_typed i .. |>.weaken <| h i j
  exact Read.ub_refl _ |>.weaken <| Probe.defect_nonneg _ _ |>.trans <| h i j
  rw [pages, Read.pi_cost]
  simp  [Read.cost_raise _ <| R.raise_nonneg _,
    Read.cost_tap_drift <| R.raise_nonneg _, onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← (by
    simp  [auxLemma', protocol]
    split <;> simp [P.cost_eq] : S s X R.pageRead S.target s cost = const L.U R.protocol),
      abs_sub_le_iff]
  have ht i j : Window 0 <| S.target i j := P.band .. |>.window_lid ..
  constructor
  exact sub_le_iff_le_add'.mpr <| auxLemma lower μ i j slot_defect L _ Res R.ok.window <| ht ..
  refine sub_le_iff_le_add'.mpr <| auxLemma lower μ i j J
  rw [slotErr]
  simpa  [abs_sub_comm _] using
    slot_defect L _ Res ht <| R.ok.window ..
  constructor
  rw [← outer_le , map_neg, map_sub, map_sub,
    outer_const, outer_const, ← R.cost_full, R.outer_backing]
  apply le_trans _ <| sub_le_sub G sub_le_sub R.cost_lower le_rfl le_rfl
  simpa  using (abs_le.mp <| auxLemma true).1
  rw [← outer_le , map_sub, map_sub,
    outer_const, outer_const, ← R.cost_full, R.outer_backing]
  apply le_trans <| sub_le_sub G sub_le_sub (by
    rw [← Read.prod_cost]
    refine le_trans  F Read.UB.cost J
      <| add_le_add F Read.cost_mono R.cap_upper le_rfl
    refine Read.UB.sup_left (Read.ub_finset_sup μ i _ Read.ub_finset_sup μ a _ J) _
    exact Probe.read_ub F R.mix_typed i .. |>.weaken (toll_resid L _ <| R.ok.curve ..).le :
        V R.transcript R.full cost ≤ V R.pages false cost + R.noiseBase.cost
        + R.excess) le_rfl le_rfl
  simpa  using (abs_le.mp <| auxLemma false).2

open MeasureTheory Topology Classical OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule in
/-- At large spacing, each bid is uniformly close to its baseline plus
the live protocol price less the correction. -/
theorem _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.near_bid
    {«F» } [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
    [Costs] («P» : Mux K A «J» ..) e v κ
    {h } (hh : OVal h) δ (β : D → Fin u N → ℝ) {ε } : OVal ε → tail «T» atTop ∀ live (L :
        ScaledModel v κ) b,
      (∃ g > 0, Q «k» L.b «k» = g * b «k») →
      ∀ a : Gauss.Arena «F» L.B, a.emb.comp e = L.emb →
        (Q «k» a.Generic V L.lab «k» toPriceAt) →
        Near (P.bid h δ β live e L a b «T» - P.baseline h «T» L b)
          C (if live then P.cost L δ else 0) W P.correction v κ β ε := by
  intro hε
  let «S» : Schedule «P» v κ := .«mk» h hh δ β
  have he  :=
    eventually_all.mpr ν l (by
      have zero {ι } [Fintype ι] (f : ℝ → ι → ℝ)
          (h : Q j Tendsto (f · j) atTop <| 𝓝 0)  := by
        simpa using tendsto_finsetSum Finset.univ μ j _ h j
      refine zero _ k zero _ ν i zero _ ν j J
      simp_rw [slotErr, sent_core]
      simpa  [Trajectory.target, (by
        unfold γ η; ring : S.γ .. - S.η .. = S.δ i + (P.win i).slope ..), target, path, band, core]
          using
        X S.path i F P.core i tends_sent F S.γ i F S.η i .. |>.const_mul _ : Tendsto (S.error · l)
            atTop <| 𝓝 0) |>.eventually <| ge_mem_nhds <| half_pos hε
  filter_upwards [S.eventually_ok, he,
    Metric.tendsto_nhds.mp S.tends_adjustment _ <| half_pos hε]
    with «T» hok he ha live L b hb a h₁ h₂
  let «R» : S.Run .. :=
    { ok := hok, live, b, scale := hb, «F», e, σ := a.emb, emb := h₁,
      z := ν «k» PowerPrice.vars w P.Assign b «k» a _
      av := ν «k» PowerPrice.av_vars F h₂ «k» _ }
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ <| h₂ _]
  exact R.final_bound R.bracket_of_cost he ha.le
