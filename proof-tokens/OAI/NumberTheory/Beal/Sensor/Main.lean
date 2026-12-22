-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Readings
import OAI.NumberTheory.Beal.Sensor.FormulaLimit

/-! Main theorem on sensor costs. -/

noncomputable section
/-! Boundedness of the protocol reading's price. -/

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N) (v : FinPlace K) (κ : ℝ) (δ : D → ℝ)

theorem tap_le_id {Y } {a t } (h : a ≤ t) {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) fun _ => f : Read L.series fun _ => A) ≤
      Read.tap (up t) fun _ => id := fun W x hx => World.sees_tap.mpr ⟨hx.assigns, World.At.cool
        ((World.sees_tap.mp hx).2.map _) <| by simp [h]⟩

theorem eventually_list (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) fun _ => id := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] 
    simp_all [TapList.read_ask, tap_le_id]
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    simpa   using sup_le (h₁ L) <| h₂ L

variable [Profiles]
theorem eventually_slot i j :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap (up t) fun _ => id := by
  obtain ⟨a, ha⟩ := ((P.band ..).window_lid 0 ..).bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  refine ((P.win i).read_le_tap_top L ?_).trans <| tap_le_id _ _ ht _
  intro r hr
  specialize ha r <| (P.band ..).pos.trans_le hr.1
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact (le_max_right ..).trans ha

variable [Fintype D] [Costs]
theorem read_bounded s : ∃ M, ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U M := by
  obtain ⟨t, ht, hb, hw⟩ := ((eventually_ge_atTop _).and
    <| (eventually_list  v κ <| P.tap s).and
      <| eventually_all.mpr fun i => eventually_all.mpr <| P.eventually_slot v κ δ i).exists
  use A.drift <| up t
  intro L
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le (hb L) <| Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  split
  exact hw i j L
  exact bot_le

variable [Fintype J] {v κ}
theorem cost_eq (L : ScaledModel v κ) : const L.U (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  rw [cost, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨M, h⟩ := P.read_bounded ..
  exact const_st_of_nonneg (Read.cost_nonneg _) <| h L

theorem bounded v κ :
    ∃ M , ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M := by
  choose M hM using P.read_bounded v κ δ
  use ∑ s, M s, fun L => const_le (u := L.U).mp ?_
  rw [const_abs, cost_eq, abs_of_nonneg <| Finset.sum_nonneg fun _ _ => Read.cost_nonneg _, map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L
end OAI.NumberTheory.Beal.WindowPrice.Mux

namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open Cone ProbeCalculus
variable {X : Type} [Finite X] (M : PriceModel)
def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

theorem body_ask {Y } (f : X → Y) h : body M (ask f h) = Body.tap M (up h) f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl

theorem body_pull {Y } [Finite Y] b (f : Y → X) :
    body M (b.pull f) = (body M b).comap f := by
  induction b using induct <;> simp_all [body_ask]

variable [Nonempty X] {ι : Type} {u : Ultrafilter ι} (L : Series u) (A : Env X)
theorem realizes (b : TapList X) : (b.read L A).Realizes fun k => body _ b := by
  induction b using induct with
  | zero => simpa   using Read.realizes_bot ..
  | ask => simp  [read_ask, body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp; exact ih.sup kh

theorem read_raise (b : TapList X) {t } (ht : 0 ≤ t) :
    (b.raise t).read .. = (b.read L A).raise t := by
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm, sup_idem]
end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ} (R : S.Run T L)

/-! ## Realizing the base reading by the taps in the rig. -/

section BaseReading
section Realize
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
theorem realize_pi {α } [Fintype α] {X : α → ι → Type}
    [∀ j k, Finite <| X j k] [∀ j k, Nonempty <| X j k] {A : ∀ j k, Env _}
    {p : ∀ j, Read C <| A j} {b : ∀ j k, Body _ <| X j k} (h : ∀ j, (p j).Realizes <| b j) :
    (Read.pi p).Realizes fun k => ∑ j, (b ..).comap fun x => x j := Read.realizes_finset_sup 
    
    
    fun j _ => (h j).comap <| .of_forall fun _ _ _ _ hr => hr j
end Realize

variable [Fintype J] [Fintype D]
abbrev hardware k := P.rig R.e S.h T R.live <| R.b k

variable [Finite X] [Nonempty X]
theorem realizes_base :
    R.base.Realizes fun k => Body.view _ (R.hardware k.1).tap := by
  have hp s :
      ((R.bare s).raise <| S.raiseBy T s).Realizes
        _
  simpa  [bare, ← TapList.read_raise _ _ _ <| R.raise_nonneg s] using TapList.realizes ..
  have hn u :
      (Read.raise ⊥ <| P.level S.h T u : Read L.series <| R.atom u).Realizes
        _
  simpa  [Read.raise_bot <| R.level_nonneg u] using Read.realizes_tap ..
  apply ((((realize_pi hp).comap <| .of_forall fun k => Env.local_fst ).sup
    <| (realize_pi hn).comap <| .of_forall fun k => Env.local_snd ).add_tap_zero _).congr
  apply Eventually.of_forall
  intro k
  change _ = TapList.body _ _
  simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
    Body.comap_sum, Body.comap_comap, Body.comap_tap]
  rfl
end BaseReading

/-! ## Lifting the sensor mix. -/

section Lift
open NumberField
/-! ## Reductions at one stage -/

def Codes (L : ScaledModel v κ) k (x : L.B) (y : L.R k)  :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y
theorem Codes.add {k } {x x' } {y y' }
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x + x') <| y + y' :=
  ⟨add_mem h.1 h'.1, ((L.lab k.1).red_add h.1 h'.1).trans <| congrArg₂ _ h.2 h'.2⟩

theorem Codes.mul {k } {x x' } {y y' }
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x * x') <| y * y' :=
  ⟨mul_mem h.1 h'.1, ((L.lab k.1).red_mul h.1 h'.1).trans <| congrArg₂ _ h.2 h'.2⟩

theorem codes_zero {k } : Codes L k 0 0 := ⟨zero_mem _, (L.lab k.1).red_zero _⟩
theorem codes_sum {k } {ι : Type} {x : ι → L.B} {y : ι → L.R k}
    {s } (h : ∀ j, Codes L k (x j) <| y j) : Codes L k (∑ j ∈ s, x j) <| ∑ j ∈ s, y j :=
  Finset.sum_hom_rel codes_zero fun j _ _ => (h j).add

theorem codes_glob k (x : 𝓞 K) : Codes L k (R.σ <| R.e x) <| L.glob k x := by
  rw [← RingHom.comp_apply, R.emb]
  use L.emb_mem .., L.red_emb ..

theorem eventually_codes {α : L.I → Type} [∀ m, Finite <| α m]
    {g : ∀ m, α m → L.B} (hg : ∀ m t, g m t ∈ (L.lab m).O) :
    ∀ᶠ k in L.U, ∀ t, Codes L k (g k.1 t) <| L.red k <| g k.1 t := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro m
  dsimp 
  exact eventually_all.mpr fun t =>
    ((L.lab m).eventually_mem_S <| hg ..).mono fun _ hk => .intro hk rfl

/-! ## Sensor polynomials -/

variable [Fintype J] [Fintype D]
def sensed (i : D) m : P.Assign (R.b m) → L.B := (R.hardware m).signal R.σ (R.z m) i
def lifted (i : D) k : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i
theorem sensed_integral i m x :
    (L.lab m).av (R.sensed i m x) ≤ 1 := by
  refine ((R.hardware m).av_signal_lt _ R.σ _ i zero_lt_one
    (fun t => ?_) x).le
  rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos ((P.floorScore_pos S.pos R.ok.t_pos i).trans <| R.ok.score_gt ..) <| L.b_pos m

theorem lift i :
    ∀ᶠ k in L.U, ∀ x,
      R.lifted i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (R.lifted i k x) = R.mix i k x := by
  have hs m (x : Seed <| R.b m)  :=
    (L.lab m).mem_O_of_isIntegral <| (Seed.value_integral R.F x).map R.σ.toIntAlgHom
  filter_upwards [eventually_codes hs, eventually_codes fun m t => R.phase_O i t m]
    with k hs hp x
  rw [lifted, PowerPrice.Rig.signal, Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib]
  apply Codes.add
  rw [Fin.sum_univ_castSucc, (by
    simp [hardware, rig, coefficient, carrier] : (R.hardware k.1).coeff .. = 0), map_zero, mul_zero,
      add_zero]
  refine codes_sum fun j => Codes.mul (hp _) ?_
  change Codes L k (R.σ <| R.e _) _
  rw [carrier, sig]
  split
  simp [Fin.lastCases_castSucc, R.codes_glob]
  simp [map_zero, codes_zero]
  rw [Finset.sum_comm]
  refine codes_sum fun a => codes_sum fun j => ?_
  change Codes L k (_ * R.σ (R.e _ * _)) _
  rw [map_mul, ← mul_assoc]
  exact ((hp _).mul <| R.codes_glob ..).mul <| hs _
end Lift

/-! ## Identification of the full transcript with the sensor rig. -/

section Send
variable [Fintype J] [Fintype D] [Finite X] [Nonempty X] [Profiles]
theorem send_full i :
    R.send i (R.full i) =
      (L.win (P.win i).cut.I .id 0 <| R.full i <| P.core i).read (R.mix i) := by
  apply Read.ext
  intro W x hx
  simp only [send, World.sees_finset_sup, World.sees_read <| R.mix_typed i, hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ <| R.radial_full ..).symm

def signalBody (i : D) k : Body (L.series.lab k) <| R.Data k :=
  (Leg.power (L.series.lab k) <| R.sensed i k.1).atSite <| up <| height S.h T

variable [Bose]
theorem realizes_send i : (R.send i <| R.full i).Realizes <| R.signalBody i := by
  rw [send_full, Probe.read_congr (R.mix_typed i) <| (R.lift i).mono fun _ hk => funext fun x => (hk
    x).2.symm]
  refine (L.realizes_hinge 
    (P.floorScore_pos S.pos R.ok.t_pos i) (Eventually.of_forall  <| R.av_gauge i) <| (R.lift i).mono
      fun k hk => And.intro
    ((R.hardware k.1).signal_typed (P.rig_typed _ _ _ _ _) ..)
    fun x => (hk x).1).congr <| .of_forall fun k => ?_
  suffices he : (fun x => R.gauge .. * R.lifted ..) = R.sensed i k.1 by
    exact congrArg (fun f => (Leg.power _ f).atSite _) he
  funext 
  rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_assoc, phase, mul_div_cancel₀ _ <| R.gauge_ne i k.1]

theorem cost_full : (R.transcript R.full).cost = outer L.u _ R.raw := by
  rw [transcript, (R.realizes_base.sup <| Read.realizes_finset_sup
     fun i _ => R.realizes_send i).cost, raw, outer_mk]
  congr 
  funext k
  rw [← add_assoc, add_comm <| Body.tap .., PowerPrice.Rig.absorb_tap]
  exact ((R.hardware k.1).cost_eq_power _ _ _ fun i => R.sensed_integral i k.1).symm
end Send

/-! ## Accounting for pages in the sensor transmission. -/

section PageCost
open MeasureTheory
variable [Finite X] [Nonempty X] [Fintype D]
theorem at_target s :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥ := by
  by_cases h : R.live
  unfold pageRead bare sig
  simp only [h, ite_true]
  rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp <| Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  split
  refine Read.le_iff.mpr fun W x hx => (World.sees_read <| R.sig_typed i).mpr ⟨hx.assigns, ?_⟩
  simp_all [sig, W.has_const]
  rfl

variable [Fintype J]
theorem sum_price_le lower {f g } (h : ∀ i j,
      (L.view _ .id 0 <| f i j).defect (L.view (P.win i).cut .id 0 <| g i j) ≤
        const L.U (S.slotErr T lower i j)) :
    ∑ s, (R.pageRead f s).cost ≤ ∑ s, (R.pageRead g s).cost + const L.U (S.error T lower) := by
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
  rw [map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
  rw [map_sum]
  apply Read.ub_finset_sup
  intro j _
  split
  exact (Probe.read_ub (R.sig_typed i) ..).weaken <| h i j
  exact (Read.ub_refl _).weaken <| (Probe.defect_nonneg _ _).trans <| h i j

/-- Page floor cost. -/
def pageBill (_R : S.Run T L) := ∑ s, const L.U (A.drift <| up <| S.raiseBy T s)

variable [Costs] [Profiles]
/-- Cost of shifted pages, with error. -/
theorem pages_cost lower :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U (S.error T lower) := by
  rw [pages, Read.pi_cost]
  simp only [Read.cost_raise _ <| R.raise_nonneg _,
    Read.cost_tap_drift <| R.raise_nonneg _, onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← (by
    simp only [R.at_target, protocol]
    split <;> simp [P.cost_eq] : ∑ s, (R.pageRead S.target s).cost = const L.U R.protocol),
      abs_sub_le_iff]
  have ht i j : Window 0 <| S.target i j := (P.band ..).window_lid ..
  constructor
  exact sub_le_iff_le_add'.mpr <| R.sum_price_le lower fun i j =>
    slot_defect L _ (R.ok.window ..) <| ht ..
  refine sub_le_iff_le_add'.mpr <| R.sum_price_le lower fun i j => ?_
  rw [slotErr]
  simpa only [abs_sub_comm _] using
    slot_defect L _ (ht ..) <| R.ok.window ..
end PageCost

/-! ## Accounting for noise and residual costs. -/

section NoiseCost
variable [Fintype D]
/-- Noise capacities (relative to seed floors). -/
def space (f : P.Noise → ℝ → ℝ) := ∑ u , toll L u.2.2.val (R.ear u <| f u)

/-- Residual space, total. -/
def excess (_R : S.Run T L) := ∑ i, ∑ a , toll L a.val (S.curve T i a).resid

/-- Net noise capacity: full less extra. -/
theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    toll_savings (c := S.curve ..) L a.val <| R.ok.curve ..

variable [Profiles]
theorem noises_ub {f } (hf : ∀ u, Radial 0 <| f u) :
    (R.noises f).UB R.noiseBase <| R.space f := by
  apply Read.ub_finset_sup
  intro u _
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
  have h := Probe.ub_raise_read (L.win u.2.2.val .id 0 <| R.ear u <| f u) (.tap 0)
    (R.noise_typed u) <| R.level_nonneg u
  have hr := R.radial_ear u <| hf u
  rwa [Probe.read_tap <| R.noise_typed u, Read.tap_zero,
    Probe.defect_tap_right <| L.tap_le_win_zero hr, Probe.cap_zero, len_win _ _ hr] at h

variable [Bose]
/-- The seed noise fills all of the space heard on it through the full profile. -/
theorem noise_full : (R.noises R.winMode).cost = R.noiseBase.cost + R.space R.winMode := by
  apply le_antisymm (R.noises_ub R.radial_win).cost
  rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [Read.cost_raise _ <| R.level_nonneg u, Read.cost_bot, zero_add,
    Read.cost_raise _ <| R.level_nonneg u, add_comm]
  apply add_le_add _ le_rfl
  have hr := R.radial_ear u <| R.radial_win u
  rw [← len_win _ _ hr, noiseRead]
  rcases u with ⟨i,j,a⟩
  have hc  := R.ok.curve i a
  have hpos := add_pos_of_pos_of_nonneg hc.Q <| hc.slope j
  rw [L.win_congr hr (Radial.hinge 0 _ hpos) fun _ h => hc.listen_full h j]
  exact L.win_seed R.scale _ R.σ _ hpos
end NoiseCost

/-! ## Bracket inequality from recovery and accounting. -/

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
omit [Finite X] [Nonempty X] in
theorem outer_backing [Costs] :
    outer L.u _ R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  unfold backing baseCost
  rw [outer_mk, mk_add, mk_add, noiseBase, Read.pi_cost, mk_const, map_sum]
  simp only [Read.raise_bot <| R.level_nonneg _, Read.cost_tap_drift <| R.level_nonneg _, mk_sum]
  rfl

variable [Profiles]
/-- Cost of padding with complementary profiles. -/
theorem cost_lower [Bose] :
    (R.pages true).cost + R.noiseBase.cost + R.excess ≤ (R.transcript R.full).cost := by
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add, add_assoc, ← R.noise_full]
  exact R.padded_lower.trans ((((R.noises_ub R.radial_extra).comap <| .of_forall fun _ =>
    Env.local_snd).sup_left
    _).mono le_rfl <| sup_le le_rfl <| le_trans  le_sup_right le_sup_left).cost

variable [Bose]
/-- The part above the noise cap costs at most the residual capacities. -/
theorem cost_upper :
    (R.transcript R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  refine le_trans  (Read.UB.cost ?_)
    <| add_le_add (Read.cost_mono R.cap_upper) le_rfl
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (R.mix_typed i) ..).weaken (toll_resid L _ <| R.ok.curve ..).le

omit [Profiles] [Bose] in
theorem subBacking {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel
theorem bracket_of_cost [Costs] : R.Bracket := by
  constructor
  rw [← outer_le , map_neg, map_sub, map_sub,
    outer_const, outer_const, ← R.cost_full, R.outer_backing]
  apply le_trans _ <| sub_le_sub (sub_le_sub R.cost_lower le_rfl) le_rfl
  simpa only [subBacking] using (abs_le.mp <| R.pages_cost true).1
  rw [← outer_le , map_sub, map_sub,
    outer_const, outer_const, ← R.cost_full, R.outer_backing]
  apply le_trans <| sub_le_sub (sub_le_sub R.cost_upper le_rfl) le_rfl
  simpa only [subBacking] using (abs_le.mp <| R.pages_cost false).2

/-- At large spacing, each bid is uniformly close to its baseline plus
the live protocol price less the correction. -/
theorem _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.near_bid
    {F } [Field F] [CharZero F] [IsAlgClosed F]
    [Costs] (P : Mux K A J ..) e v κ
    {h } (hh : 0 < h) δ (β : D → Fin (N+1) → ℝ) {ε } (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ live (L : ScaledModel v κ) b,
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Gauss.Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid h δ β live e L a b T - P.baseline h T L b)
          ((if live then P.cost L δ else 0) - P.correction v κ β) ε := by
  let S : Schedule P v κ := .mk h hh δ β
  have he  :=
    eventually_all.mpr fun l => (S.tends_error l).eventually <| ge_mem_nhds <| half_pos hε
  filter_upwards [S.eventually_ok, he,
    Metric.tendsto_nhds.mp S.tends_adjustment _ <| half_pos hε]
    with T hok he ha live L b hb a h₁ h₂
  let R : S.Run .. :=
    { ok := hok, live, b, scale := hb, F, e, σ := a.emb, emb := h₁,
      z := fun k => PowerPrice.vars (P.Assign <| b k) a _
      av := fun k => PowerPrice.av_vars (h₂ k) _ }
  unfold Mux.bid
  simp_rw [PowerPrice.Rig.bid_eq _ <| h₂ _]
  exact R.final_bound R.bracket_of_cost he ha.le
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
