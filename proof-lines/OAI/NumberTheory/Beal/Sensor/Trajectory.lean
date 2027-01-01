-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M86
noncomputable section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
@[ext]
structure _root_.Beal.Cut where
  I : Cone.Sector
  J : Cone.Sector
  le : J ≤ I
@[simps]
def _root_.Cone.Sector.cutFull : Cone.Sector → Beal.Cut := fun I => .mk I I le_rfl
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Classical BigOperators
variable (K) [Field K] {X} (A : Cone.Env X)
@[ext]
structure _root_.Cone.Env.Tap where
  cut : Beal.Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  m : ℕ
@[ext]
structure _root_.Cone.Env.Win where
  cut : Beal.Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  d : 𝓞 K
  ne : d ≠ 0
  tau : ℝ
  nonneg : 0 ≤ tau
inductive _root_.Cone.Env.Cmd
  | tap (t : A.Tap K)
  | win (w : A.Win K) (D : Band)
abbrev _root_.Cone.Env.Test :=
  Multiset <| A.Cmd K × ℝ
variable [NumberField K] {Y K A} {E : Cone.Env Y} {f} (hf : E.Local A f)
  (t t' : A.Test K)
@[simps!]
def _root_.Cone.Env.Win.marker I (x : X → 𝓞 K) : A.Typed I x → A.Win K := fun tx =>
  .mk I.cutFull x tx 1 one_ne_zero 0 le_rfl
@[simps]
def _root_.Cone.Env.Tap.pull (t : A.Tap K) :=
  { t with x := _, typed := t.typed.comp hf }
@[simps]
def _root_.Cone.Env.Win.pull (w : A.Win K) :=
  { w with x := _, typed := w.typed.comp hf }
def _root_.Cone.Env.Cmd.pull : A.Cmd K → E.Cmd K
  | .tap t => .tap <| t.pull hf
  | .win w D => .win (w.pull hf) D
section
variable [Finite X]
def _root_.Cone.Env.Win.rms (w : A.Win K) :=
  letI := Fintype.ofFinite
  Real.log
      ((if w.cut.J = w.cut.I then 1 else 3) +
        (Real.exp (2 * w.tau) * 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (w.x x / w.d)‖ ^ 2)) /
    2
def _root_.Cone.Env.Cmd.fee : A.Cmd K → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (Real.windowPricePsi (D.lo / D.hi) + w.rms)
end
def _root_.Cone.Env.Cmd.discount : A.Cmd K → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi
def _root_.Cone.Env.Cmd.testRun : A.Cmd K → ℝ → A.Test K := fun c h => {(c, h)}
abbrev _root_.Real.testTap (t : A.Tap K) := Cone.Env.Cmd.testRun <| .tap t
abbrev _root_.Real.testWin (w : A.Win K) (D : Band) := Cone.Env.Cmd.testRun <| .win w D
def _root_.Cone.Env.Test.pull : A.Test K →+ E.Test K :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)
def _root_.Cone.Env.Test.scale : ℝ → A.Test K →+ A.Test K := fun g =>
  Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)
def _root_.Cone.Env.Test.discount : ℝ → A.Test K →+ A.Test K := fun κ =>
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)
def _root_.Cone.Env.Test.fee [Finite X] : A.Test K →+ ℝ :=
  Multiset.sumAddMonoidHom.comp <| Multiset.mapAddMonoidHom fun ch => ch.1.fee
def _root_.Cone.Env.Test.All (p : _ → Prop) (t : A.Test K) :=
  ∀ w D h, (.win w D, h) ∈ t → p w
abbrev _root_.Cone.Env.Test.Taps : A.Test K → Prop :=
  Cone.Env.Test.All False
abbrev _root_.Cone.Env.Test.Pure : A.Test K → Prop :=
  Cone.Env.Test.All fun w => w.d = 1 ∧ w.tau = 0
abbrev _root_.Cone.Env.Test.Covered (s : Finset <| FinPlace K) : A.Test K → Prop :=
  Cone.Env.Test.All fun w => ∀ v ∉ s, v.abv w.d = 1
attribute [simp] Cone.Env.Cmd.pull Cone.Env.Cmd.fee Cone.Env.Cmd.discount
omit [NumberField K] in
@[simp]
theorem _root_.Cone.Env.Test.pull_run (c : Cone.Env.Cmd K A) h :
    (Cone.Env.Cmd.testRun c h).pull hf = Cone.Env.Cmd.testRun (c.pull hf) h := by
  simp [Cone.Env.Cmd.testRun, Cone.Env.Test.pull]
theorem _root_.Cone.Env.Test.fee_run [Finite X] (c : A.Cmd K) h : (c.testRun h).fee = c.fee :=
  by simp [Cone.Env.Cmd.testRun, Cone.Env.Test.fee]
section
omit [NumberField K]
@[elab_as_elim]
theorem _root_.Cone.Env.Test.induct {p : _ → Prop} (t : A.Test K) (zero : p 0)
    (run : ∀ c h, p <| Cone.Env.Cmd.testRun c h)
    (add : ∀ a b, p a → p b → p (a + b)) : p t :=
  t.induction_on zero fun _ _ => add.infer2 (run ..)
@[elab_as_elim]
theorem _root_.Cone.Env.Test.induct2 {p : _ → Prop} (t : A.Test K) (zero : p 0)
    (tap : ∀ x h, p <| Real.testTap x h) (win : ∀ x D h, p <| Real.testWin x D h)
    (add : ∀ a b, p a → p b → p (a + b)) : p t :=
  t.induct zero (Cone.Env.Cmd.rec tap win) add
theorem _root_.Cone.Env.Test.scale_run g (c : Cone.Env.Cmd K A) h :
    (Cone.Env.Cmd.testRun c h).scale g = Cone.Env.Cmd.testRun c (g * h) :=
  rfl
theorem _root_.Cone.Env.Test.discount_run κ (c : Cone.Env.Cmd K A) h :
    (Cone.Env.Cmd.testRun c h).discount κ = Cone.Env.Cmd.testRun c (h - κ * c.discount) :=
  rfl
attribute [simp] Cone.Env.Test.fee_run Cone.Env.Test.scale_run Cone.Env.Test.discount_run
theorem _root_.Cone.Env.Test.scale_one : t.scale 1 = t := by
  induction t using Cone.Env.Test.induct <;> simp_all
variable (p : A.Win K → Prop)
theorem _root_.Cone.Env.Test.all_zero : Cone.Env.Test.All p 0 :=
  by simp [Cone.Env.Test.All]
theorem _root_.Cone.Env.Test.all_tap c h : Real.testTap c h |>.All p :=
  by simp [Cone.Env.Test.All, Cone.Env.Cmd.testRun]
theorem _root_.Cone.Env.Test.all_win w D h : (Real.testWin w D h).All p ↔ p w := by
  simp [Cone.Env.Test.All, Cone.Env.Cmd.testRun]

theorem _root_.Cone.Env.Test.all_add : (t + t').All p ↔ t.All p ∧ t'.All p := by
  simp [Cone.Env.Test.All, or_imp, forall_and]
attribute [simp] Cone.Env.Test.scale_one Cone.Env.Test.all_zero Cone.Env.Test.all_tap
  Cone.Env.Test.all_win Cone.Env.Test.all_add
theorem _root_.Cone.Env.Test.all_sum {ι} s (f : ι → Cone.Env.Test ..) :
    (∑ i ∈ s, f i).All p ↔ ∀ i ∈ s, (f i).All p := by
  induction s using Finset.induction_on <;> simp_all
theorem _root_.Cone.Env.Test.all_scale g : (t.scale g).All p ↔ t.All p := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
variable {t} in
theorem _root_.Cone.Env.Test.Taps.pure : t.Taps → t.Pure :=
  fun ht _ _ _ h => (ht _ _ _ h).elim
variable {t} in
theorem _root_.Cone.Env.Test.Pure.discount (ht : t.Pure) κ : t.discount κ = t := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
end
variable {t} in
theorem _root_.Cone.Env.Test.Taps.fee [Finite X] : t.Taps → t.fee = 0 := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (B₁ : Band) {N₁} (n)
section
def _root_.Band.ratio :=
  B₁.lo / B₁.hi
theorem _root_.Band.sensorRatio_pos : 0 < Band.ratio B₁ :=
  B₁.pos.div_pos B₁.hi_pos
theorem _root_.Band.ratio_lt : Band.ratio B₁ < 1 :=
  B₁.hi_pos.div_lt_one.mpr B₁.lt
def _root_.Nat.bandAt j :=
  B₁.scale (Band.ratio B₁ ^ j)⁻¹ (inv_pos.mpr (pow_pos Band.sensorRatio_pos.infer1 _))
theorem _root_.Sensor.bandAt_lo j : (j.bandAt B₁).lo = B₁.lo / Band.ratio B₁ ^ j := by
  simp [Nat.bandAt, div_eq_inv_mul]
theorem _root_.Sensor.bandAt_zero : Nat.bandAt B₁ 0 = B₁ := by simp [Nat.bandAt]
theorem _root_.Sensor.ratio_scale d hd : Band.ratio (B₁.scale d hd) = Band.ratio B₁ := by
  simp [Band.ratio, mul_div_mul_left.infer2 hd.ne']
def _root_.Fin.prob B j :=
  B.ratio ^ j.val * if j = Fin.last N₁ then 1 else 1 - Band.ratio B
variable (j₂ : Fin (N₁ + 1))
theorem _root_.Sensor.prob_pos : 0 < j₂.prob n := mul_pos n.sensorRatio_pos.pow_pos.infer1
    <| by grind [n.ratio_lt]
theorem _root_.Sensor.prob_zero : Fin.prob n (0 : Fin (N₁ + 2)) = 1 - n.ratio := by
  simp [Fin.prob]
theorem _root_.Sensor.prob_succ : j₂.succ.prob n = n.ratio * j₂.prob n := by grind [Fin.prob]
theorem _root_.Sensor.sum_prob N : ∑ j : Fin (N + 1), j.prob n = 1 := by
  induction N
  simp [Fin.prob]
  simp_all [Fin.sum_univ_succ, Sensor.prob_zero, Sensor.prob_succ, Finset.mul_sum.infer3.symm]
structure _root_.Nat.Curve N where
  H : ℝ
  Q : ℝ
  (level slope : Fin (N + 1) → ℝ)
variable (c : Nat.Curve N₁) (d) {a y f r₂} (j₁ r₁)
def _root_.Nat.Curve.full :=
  Max.max 0 (c.H - c.Q / d)
def _root_.Nat.Curve.line r :=
  c.level d + c.slope d / r
def _root_.Nat.Curve.lid :=
  Finset.univ.inf' Finset.univ_nonempty fun xc => c.line xc d
def _root_.Nat.Curve.cap :=
  Min.min (c.full d) <| c.lid d
def _root_.Nat.Curve.resid :=
  c.full d - c.cap d
structure _root_.Nat.Curve.Valid where
  Q : 0 < c.Q
  level j : 0 ≤ c.level j
  slope j : 0 ≤ c.slope j
def _root_.Function.sensorListen (f : FnR ℝ) r :=
  Max.max 0 (f r - (n + d / r))
theorem _root_.Sensor.listen_eq_zero : Function.sensorListen a y f r₂ = 0 ↔ f r₂ ≤ a + y / r₂ :=
  by simp [Function.sensorListen]
theorem _root_.Real.Radial.radial_listen :
    0 ≤ a → 0 ≤ y → Real.Radial 0 f → Real.Radial 0 (f.sensorListen a y) := fun ha hd hf =>
  hf.of_le
    (measurable_const.max
      (hf.measurable.sub (measurable_const.add (measurable_const.div measurable_id'))))
    (fun _ _ => le_max_left ..) fun _ hr =>
    max_le (hf.le hr) (sub_le_self.infer1 (ha.add_nonneg (hd.div_nonneg hr.le)))
theorem _root_.Real.Radial.radial_split (hf : Real.Radial 0 <| f) {p} [DecidablePred p] :
    MeasurableSet {r | p r} → Real.Radial 0 fun r => if p r then f r else 0 := fun hp => (hf.of_le
        (hf.measurable.ite hp measurable_const) fun _ hr => ite_nonneg
      (hf.le hr) le_rfl) (by
        have := hf.le
        grind)
theorem _root_.Nat.Curve.full_nonneg : 0 ≤ c.full d :=
  le_max_left.infer2
theorem _root_.Nat.Curve.lid_le_line : c.lid d ≤ c.line j₁ d :=
  Finset.inf'_le.infer1 <| Finset.mem_univ j₁
theorem _root_.Nat.Curve.cap_le_full : c.cap d ≤ c.full d :=
  min_le_left.infer2
theorem _root_.Nat.Curve.cap_le_line : c.cap d ≤ c.line j₁ d :=
  Trans.trans (min_le_right ..) (c.lid_le_line ..)
theorem _root_.Nat.Curve.measurable_full : Measurable c.full :=
  measurable_const.max (measurable_const.sub (measurable_const.div measurable_id'))
theorem _root_.Nat.Curve.measurable_line : Measurable <| c.line j₁ :=
  measurable_const.add <| measurable_const.div measurable_id'
theorem _root_.Nat.Curve.measurable_lid : Measurable c.lid := by
  unfold Nat.Curve.lid
  simpa [Finset.inf'_univ_eq_ciInf] using Measurable.iInf c.measurable_line
def _root_.Nat.Curve.measurable_cap :=
  c.measurable_full.min c.measurable_lid
def _root_.Nat.Curve.measurable_resid :=
  c.measurable_full.sub c.measurable_cap
theorem _root_.Nat.Curve.le_lid (h : ∀ j, y ≤ c.line j a) : y ≤ c.lid a :=
  Finset.le_inf'.infer2 (by solve_by_elim)
theorem _root_.Nat.Curve.pivot_aux : ∃ n, c.lid d = c.line (Fin.ofNat _ n) d := by
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun xc => c.line xc d
  use j.val
  simp
  assumption
def _root_.Nat.Curve.pivot r :=
  Fin.ofNat (N₁ + 1) (Nat.find (c.pivot_aux r))
theorem _root_.Nat.Curve.lid_eq : c.lid d = c.line (c.pivot d) d :=
  Nat.find_spec <| c.pivot_aux d
theorem _root_.Nat.Curve.measurable_pivot : Measurable c.pivot :=
  measurable_of_countable.infer1.comp
    (measurable_find c.pivot_aux fun _ =>
      measurableSet_eq_fun c.measurable_lid c.measurable_line.infer1)
def _root_.Nat.Curve.pay :=
  if c.pivot r₁ = j₁ then c.full r₁ else 0
def _root_.Nat.Curve.comp :=
  if c.pivot r₁ = j₁ then 0 else c.full r₁
section
variable (h : c.Valid) {r c}
include h
theorem _root_.Nat.Curve.Valid.line_nonneg (hr : 0 < r) j : 0 ≤ c.line j r :=
  add_nonneg h.level.infer1 <| div_nonneg h.slope.infer1 hr.le
theorem _root_.Nat.Curve.Valid.radial_full : Real.Radial 0 <| c.full :=
  h.Q.hinge.infer2
theorem _root_.Nat.Curve.Valid.radial_cap : Real.Radial 0 <| c.cap :=
  h.radial_full.of_le c.measurable_cap
    (fun r hr => le_min c.full_nonneg.infer1 (c.le_lid (h.line_nonneg hr))) fun r _ =>
    c.cap_le_full r
def _root_.Nat.Curve.Valid.radial_resid :=
  h.radial_full.of_le c.measurable_resid (fun r _ => sub_nonneg.mpr
      (c.cap_le_full r)) fun _ hr => sub_le_self.infer1 <| h.radial_cap.le hr
theorem _root_.Nat.Curve.Valid.radial_pay j : Real.Radial 0 <| c.pay j :=
  h.radial_full.radial_split (measurableSet_eq_fun c.measurable_pivot measurable_const)
theorem _root_.Nat.Curve.Valid.radial_comp j : Real.Radial 0 <| c.comp j := by
  unfold Nat.Curve.comp
  simpa using
    h.radial_full.radial_split (measurableSet_eq_fun c.measurable_pivot measurable_const).compl
end
structure _root_.Nat.Port N where
  level : Fin N → ℝ
  slope : N.Fin → ℝ
variable (p : N₁.Port) (c₁ : Nat.Curve N₁)
def _root_.Nat.Port.line j r :=
  p.level j + p.slope j / r
variable (lower : Bool) (j)
def _root_.Nat.Port.channel r :=
  if lower → ∀ k ≠ j, c₁.cap r ≤ p.line k r then c₁.cap r else 0
def _root_.Nat.Port.depth :=
  Function.sensorListen (p.level j) (p.slope j) <| p.channel c₁ lower j
structure _root_.Nat.Port.Valid where
  level j : 0 ≤ p.level j
  slope j : 0 ≤ p.slope j
variable {r}
section
variable (hc : c₁.Valid) {c₁}
include hc
theorem _root_.Nat.Port.channel_le : 0 < r → p.channel c₁ lower j r ≤ c₁.cap r := fun hr => by
  unfold Nat.Port.channel
  split
  rfl
  exact hc.radial_cap.le hr
theorem _root_.Nat.Port.radial_channel : Real.Radial 0 <| p.channel c₁ lower j := by
  apply hc.radial_cap.radial_split
  simp_rw [Set.ofPred_forall]
  exact
    .iInter fun _ =>
      .iInter fun k =>
        .iInter fun _ =>
          measurableSet_le c₁.measurable_cap
            (measurable_const.add (measurable_const.div measurable_id'))
theorem _root_.Nat.Port.depth_zero :
    0 < r → c₁.cap r ≤ p.line j r → p.depth c₁ lower j r = 0 := fun hr h =>
  Sensor.listen_eq_zero.mpr <| Trans.trans (p.channel_le lower j hc hr) h
end
variable (hp : p.Valid) {p c₁}
include hp
theorem _root_.Nat.Port.Valid.line_nonneg : 0 < r → 0 ≤ p.line j r := fun hr =>
  add_nonneg (hp.level j) <| div_nonneg hp.slope.infer1 hr.le
end
structure _root_.WindowPrice.BareTap (X : Type) where
  Y : Type
  f : X → Y
  h : ℝ
abbrev _root_.WindowPrice.TapList X :=
  Multiset <| WindowPrice.BareTap X
variable {K₁ Y}
def _root_.Function.tapListAsk (f : K₁ → Y) : ℝ → WindowPrice.TapList K₁ := fun h => {.mk Y f h}
def _root_.WindowPrice.TapList.scale (g : ℝ) : WindowPrice.TapList K₁ →+ WindowPrice.TapList K₁ :=
    Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }
theorem _root_.WindowPrice.TapList.scale_ask g (f : K₁ → Y) h :
    (Function.tapListAsk f h).scale g = Function.tapListAsk f (g * h) :=
  rfl
@[elab_as_elim]
theorem _root_.WindowPrice.TapList.induct {P : _ → Prop} t (zero : P 0)
    (ask : ∀ {Y} (f : K₁ → Y) h, P (f.tapListAsk h))
    (add : ∀ s t, P s → P t → P (s + t)) : P t :=
  t.induction_on zero fun _ _ => add _ _ (ask ..)
structure _root_.Cone.Env.Mux K [Field K] {X} (A : Cone.Env X) (J D : Type)
    (N : ℕ) where
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  tap : J → WindowPrice.TapList X
  win : D → A.Win K
  base : D → Band
  start : D → ℝ
  start_gt : ∀ i, N < start i
  page : D → N.Fin → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  top : D → N.Fin → ℝ
variable [Field K₁] {A : Cone.Env Y} {J D} (P : A.Mux K₁ J D N₁) (i) (g d : ℝ) (hd)
def _root_.Cone.Env.Mux.band (j : N₁.Fin) :=
  j.val.bandAt (P.base i)
def _root_.Cone.Env.Mux.weight :=
  (P.win i).cut.I.mass / (P.base i).lo
@[implicit_reducible]
def _root_.Cone.Env.Mux.scale (hd : 0 < d) :=
  { P with
    tap := fun s => P.tap s |>.scale g
    base := fun i => P.base i |>.scale d hd
    top := fun i j => g * P.top i j }
    -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
def _root_.Band.sensorRate :=
  (Nat.bandAt B₁ n).lo / (1 - B₁.ratio)
def _root_.Band.lead r :=
  B₁.sensorRate n / r - n
theorem _root_.Band.rate_pos : 0 < B₁.sensorRate n :=
  div_pos (Nat.bandAt ..).pos (sub_pos.mpr Band.ratio_lt.infer1)
theorem _root_.Sensor.lo_succ : (Nat.bandAt B₁ (n + 1)).lo = (n.bandAt B₁).hi := by
  grind [Sensor.bandAt_lo,
    show (n.bandAt B₁).hi = B₁.hi / B₁.ratio ^ n by simp [Nat.bandAt, div_eq_inv_mul],
    show B₁.lo / B₁.ratio = B₁.hi by
        unfold Band.ratio
        field_simp [B₁.pos.ne']]
def _root_.Band.lo_mono :=
  monotone_nat_of_le_succ fun n => n.bandAt B₁ |>.lt.le.trans_eq Sensor.lo_succ.infer2.symm
attribute [simp] Cone.Env.Test.all_sum Cone.Env.Test.all_scale Sensor.bandAt_zero
  Sensor.ratio_scale WindowPrice.TapList.scale_ask
attribute [simps -fullyApplied] Cone.Env.Mux.scale
theorem _root_.Sensor.lo_base : B₁.lo ≤ (Nat.bandAt B₁ n).lo := by
  simpa using B₁.lo_mono n.zero_le
theorem _root_.Sensor.lead_succ r : B₁.lead (n + 1) r - B₁.lead n r = (n.bandAt B₁).hi / r - 1 := by
  have : 0 < 1 - B₁.ratio := sub_pos.mpr Band.ratio_lt.infer1
  grind [Band.sensorRate, Sensor.lo_succ,
    div_eq_iff Nat.bandAt.infer2.hi_pos.ne' <|
        show n.bandAt.infer1.ratio = B₁.ratio from Sensor.ratio_scale.infer3,
    Band.lead]
def _root_.Band.region :=
  if i = Fin.last N₁ then Set.Ici (i.val.bandAt B₁).lo else i.val.bandAt B₁
variable {B₁}
theorem _root_.Sensor.mem_region {j r} :
    r ∈ B₁.region j ↔ (j.val.bandAt B₁).lo ≤ r ∧ (j ≠ Fin.last N₁ → r < (j.val.bandAt B₁).hi) :=
  by by_cases j = N₁.last <;> simp_all [Band.region, Band.mem_iff]
theorem _root_.Sensor.region_unique {j : Fin (N₁ + 1)} {k r} :
    r ∈ B₁.region j → r ∈ B₁.region k → j = k := fun hj hk => by
      wlog h : j ≤ k
      grind
      by_contra hne
      have := (Sensor.mem_region.mp hj).2 (by grind)
      rw [Sensor.lo_succ.infer2.symm] at this
      exact not_lt_of_ge ((B₁.lo_mono (h.lt_of_le_of_ne hne)).trans (Sensor.mem_region.mp hk)) this
variable (B₁)
structure _root_.Band.Winner j r where
  gt : B₁.lo < r
  mem : r ∈ B₁.region j
  lt {k : Fin (N₁ + 1)} : k ≠ j → B₁.lead j.val r < B₁.lead k.val r
theorem _root_.Sensor.ae_winner :
    ∀ᵐ r ∂Profile.logHaar, r < B₁.lo ∨ ∃ j : Fin (i + 1), B₁.Winner j r := by
  filter_upwards [MeasureTheory.ae_all_iff.mpr fun n =>
      MeasureTheory.Measure.ae_ne Profile.logHaar (Nat.bandAt B₁ n).lo] with
    r he
  have hr : r ≠ B₁.lo := by simpa using he 0
  rcases hr.lt_or_gt with hr | hr
  grind
  let := Fin (i + 1)
  have auxLemma {j} (hj : ∀ k : this, B₁.lead j.val r ≤ B₁.lead k.val r) : r ∈ B₁.region j
  rw [Sensor.mem_region]
  constructor
  cases j using Fin.cases
  simpa using hr.le
  rename_i j
  simpa [Sensor.lo_succ, div_le_one <| B₁.pos.trans hr, Sensor.lead_succ] using
    sub_nonpos.mpr <| hj j.castSucc
  refine fun h => Sensor.lo_succ.infer2.symm ▸ ?_
  apply lt_of_le_of_ne.infer1 he.infer1
  simpa [Sensor.lo_succ, one_le_div <| B₁.pos.trans hr, Sensor.lead_succ] using
    sub_nonneg.mpr <| hj (j.castPred h).succ
  obtain ⟨j, hj⟩ := Finite.exists_min fun j : this => Band.lead ..
  have := auxLemma hj
  exact .inr ⟨j, hr, this, fun hk => lt_of_not_ge fun h => hk <| Sensor.region_unique
      (by grind) this⟩
structure _root_.Nat.Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : N ≤ off
  top : Fin _ → ℝ
  last : top N.last = 0
variable (z : Nat.Trajectory N₁) (γ : Fin (N₁ + 1) → ℝ) (σ : FnR N₁.Fin) {K a}
def _root_.Nat.Trajectory.curve : ℝ → N₁.Curve := fun T =>
  .mk (z.h * T ^ 2) (z.h * T ^ 2 * z.B.lo) (fun j => (z.off - j.val) * (z.h * T) + z.top j)
    fun j => z.B.sensorRate j.val * (z.h * T) + γ j
def _root_.Nat.Trajectory.port : ℝ → FnR N₁.Fin → ℝ → N₁.Port :=
  fun d σ T => ⟨fun j => (d - j.val) * (z.h * T),
      fun j => z.B.sensorRate j.val * (z.h * T) + σ j⟩
theorem _root_.Nat.Trajectory.eventually_step (ha : 0 < a) b :
    ∀ᶠ T in Filter.atTop, b ≤ a * (z.h * T) :=
  Filter.tendsto_id.const_mul_atTop z.pos |>.const_mul_atTop ha <| Filter.eventually_ge_atTop b
theorem _root_.Nat.Trajectory.eventually_curve : ∀ᶠ T in Filter.atTop, (z.curve γ T).Valid := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    Filter.eventually_all.mpr fun j : N₁.Fin =>
      z.eventually_step (sub_pos.mpr ((Nat.cast_lt.mpr j.isLt).trans_le z.large)) <|
        -z.top j.castSucc,
    Filter.eventually_all.mpr fun i => z.eventually_step z.B.rate_pos.infer1 <| -γ i] with T h
    hl hs
  refine
    ⟨mul_pos (z.pos.mul_pos (h.pow_pos _)) z.B.pos, fun j => ?_, fun i =>
      neg_le_iff_add_nonneg.mp <| hs i⟩
  cases j using Fin.lastCases
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.large) (z.pos.le.mul_nonneg h.le)) z.last.ge
  exact neg_le_iff_add_nonneg.mp hl.infer1
theorem _root_.Nat.Trajectory.eventually_port (hd : z.off ≤ a) σ :
    ∀ᶠ T in Filter.atTop, z.port a σ T |>.Valid := by
  filter_upwards [Filter.eventually_ge_atTop 0,
    Filter.eventually_all.mpr fun i => z.eventually_step (z.B.rate_pos i.val) <| -σ i] with T h
    hs
  refine ⟨fun j => ?_, fun i => neg_le_iff_add_nonneg.mp <| hs i⟩
  exact
    mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr j.isLt.le).trans (z.large.trans hd)))
      (z.pos.le.mul_nonneg h)
theorem _root_.Nat.Trajectory.curve_line T j r :
    (z.curve γ T).line j r = (z.off + z.B.lead j.val r) * (z.h * T) + (z.top j + γ j / r) := by
  unfold Nat.Trajectory.curve Nat.Curve.line Band.lead
  ring
theorem _root_.Nat.Trajectory.port_line d T j r :
    (z.port d σ T).line j r = (d + z.B.lead j.val r) * (z.h * T) + σ j / r := by
  unfold Nat.Trajectory.port Nat.Port.line Band.lead
  ring
theorem _root_.Nat.Trajectory.full T r :
    (z.curve γ T).full r = Max.max 0 ((1 - z.B.lo / r) * (z.h * T ^ 2)) := by
  grind [Nat.Trajectory.curve, Nat.Curve.full]
theorem _root_.Nat.Trajectory.cap_zero {T} :
    (z.curve γ T).Valid → 0 < K → K ≤ z.B.lo → (z.curve γ T).cap K = 0 := by
  refine fun hc hr hb => Nat.Curve.cap_le_full.infer2.trans ?_ |>.antisymm <| hc.radial_cap.le hr
  rw [Nat.Trajectory.full]
  exact
    le_rfl.max_le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((one_le_div hr).mpr hb))
        (z.pos.le.mul_nonneg (sq_nonneg T)))
theorem _root_.Nat.Trajectory.eventually_cap {j} (hj : z.B.Winner j K) : ∀ᶠ T in Filter.atTop,
    (z.curve γ T).cap K = (z.curve γ T).line j K := by
  have hl :
    ∀ᶠ T in Filter.atTop, ∀ k, (z.curve γ T).line j K ≤ (z.curve γ T).line k K
  exact Filter.eventually_all.mpr fun k => by
    by_cases hk : k = j
    simp_all
    simp_rw [Nat.Trajectory.curve_line]
    filter_upwards [z.eventually_step (sub_pos.mpr (hj.lt hk)) <|
        z.top j + γ j / K - (z.top k + γ k / K)] with
      T h
    linarith
  have : ∀ᶠ T in Filter.atTop, (z.curve γ T).line j K ≤ (z.curve γ T).full K
  have := sub_pos.mpr <| (div_lt_one (z.B.pos.trans hj.gt)).mpr hj.gt
  filter_upwards [(Filter.tendsto_atTop_add_const_right.infer1 (-(z.off + z.B.lead j.val K)) <|
            Filter.tendsto_id.const_mul_atTop this).atTop_mul_atTop₀
        (Filter.tendsto_id.const_mul_atTop z.pos) |>.eventually_ge_atTop
      (z.top j + γ j / K)] with
    T h
  simp [Nat.Trajectory.curve_line, Nat.Trajectory.full] at *
  grind
  filter_upwards [hl, this] with T hl this
  exact le_antisymm Nat.Curve.cap_le_line.infer3 (this.le_min (Nat.Curve.le_lid _ hl))
variable (lower j)
abbrev _root_.Nat.Trajectory.sent T :=
  z.port z.off σ T |>.depth (z.curve γ T) lower j
abbrev _root_.Nat.Trajectory.target :=
  Nat.bandAt z.B j.val |>.lid 0 (z.top j.castSucc) <| γ j.castSucc - σ j
theorem _root_.Nat.Trajectory.eventually_bounded :
    ∃ f,
      Function.Window 0 f ∧
        ∀ᶠ T in Filter.atTop,
          Real.Radial 0 (z.sent γ σ lower j T) ∧ ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let := Set.Icc z.B.lo (2 * (j.val.bandAt z.B).hi)
  refine
    ⟨_,
      (z.B.pos.isBand_Icc.infer1 : this.IsBand) |>.window_rise 0 <|
        z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo,
      ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, Filter.eventually_ge_atTop 0,
    z.eventually_step one_pos.half_pos <| z.top j.succ + |γ j.succ - σ j| / z.B.lo] with T hc hp
    hT hstep
  use
    Real.Radial.radial_listen hp.level.infer1 (hp.slope j) <|
      z.port.infer3.radial_channel lower j hc
  intro r hr
  by_cases h : r ∈ this
  refine
    Real.rise_of_mem _ _ h ▸
      max_le_max_left _
        ((sub_le_sub_right
              (Trans.trans (z.port.infer3.channel_le lower j hc hr)
                ((z.curve ..).cap_le_line r j.castSucc))
              (z.port.infer3.line j r)).trans
          ?_)
  rw [Nat.Trajectory.curve_line, Nat.Trajectory.port_line, Fin.val_castSucc,
    add_sub_add_left_eq_sub, add_sub_assoc, sub_div.infer3.symm]
  exact le_rfl.add_le_add (z.B.pos.div_le_div₀ abs_nonneg.infer1 le_abs_self.infer1 h.1)
  rw [Real.rise_of_notMem.infer2 h]
  refine le_of_eq <| Nat.Port.depth_zero.infer1 _ _ hc hr ?_
  rcases le_total r z.B.lo with hb | hb
  exact Trans.trans (z.cap_zero.infer1 hc hr hb) (hp.line_nonneg j hr)
  have hlead : z.B.lead j.succ.val r - z.B.lead j.val r ≤ -1 / 2 := by
    rw [Fin.val_succ, Sensor.lead_succ, sub_le_iff_le_add, div_le_iff₀ hr]
    grind
  apply z.curve .. |>.cap_le_line .. |>.trans
  rw [Nat.Trajectory.curve_line, Nat.Trajectory.port_line]
  have := z.B.pos.div_le_div₀ abs_nonneg.infer1 (le_abs_self (γ j.succ - σ j)) hb
  simp [sub_div] at this
  linarith [mul_le_mul_of_nonneg_right hlead (z.pos.le.mul_nonneg hT)]
theorem _root_.Nat.Trajectory.tends_sent :
    Filter.atTop.Tendsto (∫ r, |z.sent γ σ lower j · r - z.target γ σ j r| ∂Profile.logHaar)
      (𝓝 0) := by
  obtain ⟨f, hf, h⟩ := z.eventually_bounded ..
  have : Function.Window 0 (z.target γ σ j) := Band.window_lid ..
  rw [← MeasureTheory.integral_zero]
  simp_rw [← Real.norm_eq_abs]
  refine
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence.infer1
      (h.mono fun _ hT => hT.1.measurable.sub this.measurable |>.norm.aestronglyMeasurable)
      (h.mono fun T hT => ?_) (by simpa using hf.logIntegrable.add this.logIntegrable.norm) ?_
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  simp
  exact
    Trans.trans norm_sub_le.infer2
      (add_le_add ((Real.norm_of_nonneg (hT.1.le hr)).trans_le (hT.2 r hr)) le_rfl)
  filter_upwards [Profile.logHaar_ae_pos, Sensor.ae_winner.infer2] with r hr he
  refine tendsto_iff_norm_sub_tendsto_zero.mp <| tendsto_nhds_of_eventually_eq ?_
  unfold Nat.Trajectory.sent Nat.Trajectory.target
  rcases he with he | ⟨k, hk⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
  rw [(Nat.Port.depth_zero.infer1 _ _) hc hr <|
      Trans.trans (z.cap_zero.infer1 hc hr he.le) (hp.line_nonneg j hr),
    Band.lid_of_notMem]
  exact fun hj => he.not_ge <| Trans.trans Sensor.lo_base.infer2 hj.1
  filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk,
    Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun hi : Fin.castSucc i ≠ k =>
        z.eventually_step (sub_pos.mpr (hk.lt hi)) <| z.top k + γ k / r - σ i / r] with
    T hc he hs
  have : ∀ i, i.castSucc ≠ k → (z.curve γ T).cap r ≤ (z.port z.off σ T).line i r
  intro i hi
  rw [he, Nat.Trajectory.curve_line, Nat.Trajectory.port_line]
  grind
  by_cases e : j.castSucc = k
  subst k
  rw [Band.lid_of_mem _ _ _ _ <| by simpa [Band.region] using hk.mem]
  show Max.max 0 (_ - (z.port ..).line ..) = _
  rw [Nat.Port.channel, if_pos fun _ => by simp_all, he, Nat.Trajectory.curve_line,
    Nat.Trajectory.port_line, Fin.val_castSucc, add_sub_add_left_eq_sub, add_sub_assoc, sub_div]
  rw [Nat.Port.depth_zero.infer1 _ _ hc hr <| this j e, Band.lid_of_notMem]
  exact fun hj => e <| Sensor.region_unique (by simpa [Band.region]) hk.mem
def _root_.Nat.Trajectory.reduction :=
  (z.curve 0 lower).resid j - (z.curve γ lower).resid j
theorem _root_.Nat.Trajectory.reduction_le (hK : ∀ j, |γ j| ≤ K) T {r} :
    0 < r → |z.reduction γ T r| ≤ K / r := fun hr => by
      simp [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full, Nat.Curve.cap]
      have h j : |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ _
      simpa [Nat.Trajectory.curve_line, abs_div, hr.abs_of_pos] using
        div_le_div_of_nonneg_right hK.infer1 hr.le
      grind [Nat.Curve.lid_eq, Nat.Curve.lid_le_line]
def _root_.Nat.Trajectory.limiting :=
  ∑ j,
    (z.B.region j).indicator (γ j * ·⁻¹)
      lower
        -- Revised for ShortFLT9, adapted from OpenAI.
variable {D₁} [Field Y] [NumberField Y] {A₁ : Cone.Env J} (P₁ : A₁.Mux Y D D₁ N₁)
def _root_.Cone.Env.Mux.fee [Finite J] [Fintype D₁] :=
  ∑ i, P₁.weight i * (Real.windowPricePsi (Band.ratio (P₁.base i)) + (P₁.win i).rms)
def _root_.Cone.Env.Mux.discount κ i :=
  -κ * (P₁.win i).tau
def _root_.Cone.Env.Mux.Covered (V : Finset <| FinPlace Y) :=
  ∀ i v, v ∉ V → v.abv (P₁.win i).d = 1
def _root_.Cone.Env.Mux.weight_pos i : 0 < P₁.weight i :=
  div_pos (P₁.win i).cut.I.mass_pos (P₁.base i).pos
