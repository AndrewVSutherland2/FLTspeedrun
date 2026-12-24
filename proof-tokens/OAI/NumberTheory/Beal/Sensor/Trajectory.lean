import OAI.M86
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- A reading has input type `I`, and is asked for across `J`. -/
@[ext] structure _root_.Beal.Cut where
  I : Cone.Sector
  «J» : Cone.Sector
  le : «J» ≤ I

@[simps] def _root_.Cone.Sector.cutFull : Cone.Sector → Beal.Cut := ν I .«mk» I I le_rfl
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Classical BigOperators

/-- Multiplexed variant of ψ, taking the ratio (lo / hi) as argument. -/
def _root_.Real.windowPricePsi z   :=
  (1 - Real.eulerMascheroniConstant - Real.log C 1 z - z * z.log / C 1 z) / 2

section
variable («K») [Field «K»]  {«X»} (A : Cone.Env «X»)
@[ext] structure _root_.Cone.Env.Tap where
  cut : Beal.Cut
  x : «X» → 𝓞 «K»
  typed : A.Typed cut.I x
  /-- Ask for the output mod `m`; `m=0` denotes an exact tap. -/
  m : ℕ

@[ext] structure _root_.Cone.Env.Win where
  cut : Beal.Cut
  x : «X» → 𝓞 «K»
  typed : A.Typed cut.I x
  /-- Denominator. Ask for the window on integral signal `x`, with
  `κ * ν(d) / r` added to its top at frequency `r`. -/
  d : 𝓞 «K»
  ne : d ≠ 0
  /-- Requested archimedean discount, in units of `κ / band.hi`.
  Not used at runtime. -/
  tau : ℝ
  nonneg : Z tau

inductive _root_.Cone.Env.Cmd
  | tap (t : A.Tap «K»)
  | win («w» : A.Win «K») (D : Band)

/-- Instructions for a joint measurement. Later we restrict to finite nonempty `X`. -/
abbrev _root_.Cone.Env.Test := Multiset <| A.Cmd «K» × ℝ
end

variable {«K»} [Field «K»] [NumberField «K»] {«X» Y} {A : Cone.Env «X»} {«E» : Cone.Env Y}
@[simps!] def _root_.Cone.Env.Win.marker I (x : «X» → 𝓞 «K») : A.Typed I x → A.Win «K» :=
    ν tx .«mk» I.cutFull x tx 1 one_ne_zero 0 le_rfl
variable {f } (hf : E.Local A f)
@[simps] def _root_.Cone.Env.Tap.pull (t : A.Tap «K»)  :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}
@[simps] def _root_.Cone.Env.Win.pull («w» : A.Win «K»)  :=
  {«w» with x := w.x ∘ f, typed := w.typed.comp hf}
@[simp] def _root_.Cone.Env.Cmd.pull  : A.Cmd «K» → «E».Cmd «K»
  | .tap t => .tap <| t.pull hf
  | .win «w» D => .win F w.pull hf D

/-- Fee's intrinsic size term for a window. -/
def _root_.Cone.Env.Win.rms [Finite «X»] («w» : A.Win «K»)  :=
  letI := Fintype.ofFinite «X»
  Real.log ((if w.cut.J = w.cut.I then 1 else 3) + Real.exp M 2 w.tau *
    𝔼 σ : «K» →+* ℂ, 𝔼 x, ‖σ <| w.x x / w.d‖ ^ 2) / 2

@[simp] def _root_.Cone.Env.Cmd.fee [Finite «X»] : A.Cmd «K» → ℝ
  | .tap _ => 0
  | .win «w» D => w.cut.I.mass * D.width * B F Real.windowPricePsi J C D.lo D.hi w.rms

@[simp] def _root_.Cone.Env.Cmd.discount : A.Cmd «K» → ℝ
  | .tap _ => 0
  | .win «w» D => w.tau / D.hi

def _root_.Cone.Env.Cmd.testRun : A.Cmd «K» → ℝ → A.Test «K» := μ c h {fee c h}
abbrev _root_.Real.testTap : A.Tap «K» → ℝ → A.Test «K» := ν t Cone.Env.Cmd.testRun <| .tap t
abbrev _root_.Real.testWin : A.Win «K» → Band → ℝ → A.Test «K» :=
    μ «w» D Cone.Env.Cmd.testRun <| .win
    «w» D
def _root_.Cone.Env.Test.pull  : A.Test «K» →+ «E».Test «K» :=
  Multiset.mapAddMonoidHom ν ch fee F ch.1.pull hf ch.2
def _root_.Cone.Env.Test.scale : ℝ → A.Test «K» →+ A.Test «K» := ν g Multiset.mapAddMonoidHom ν ch
    (ch.1, g * ch.2)
def _root_.Cone.Env.Test.discount : ℝ → A.Test «K» →+ A.Test «K» :=
    ν κ Multiset.mapAddMonoidHom ν ch (ch.1, ch.2 - κ * ch.1.discount)

/-- Sum of window fees, before multiplication by `κ`. -/
def _root_.Cone.Env.Test.fee [Finite «X»] : A.Test «K» →+ ℝ :=
  Multiset.sumAddMonoidHom.comp <| Multiset.mapAddMonoidHom ν ch ch.1.«fee»
def _root_.Cone.Env.Test.All («p» : A.Win «K» → Prop) (t : A.Test «K»)  :=
    ∀ «w» D h, fee G .win «w» D h
    ∈ t → «p» «w»

/-- Only taps -/
abbrev _root_.Cone.Env.Test.Taps : A.Test «K» → Prop := Cone.Env.Test.All False

/-- Integral (trivial denominators) with no requested discount -/
abbrev _root_.Cone.Env.Test.Pure : A.Test «K» → Prop := Cone.Env.Test.All ν «w» w.d = 1 ∧ w.tau = 0

/-- No denominators outside `s` -/
abbrev _root_.Cone.Env.Test.Covered (s : Finset <| FinPlace «K») : A.Test «K» → Prop :=
  Cone.Env.Test.All ν «w» ∀ v ∉ s , v.abv w.d = 1

omit [NumberField «K»] in
@[simp] theorem _root_.Cone.Env.Test.pull_run  (c : Cone.Env.Cmd «K» A) h :
    (Cone.Env.Cmd.testRun c h).pull hf = Cone.Env.Cmd.testRun F c.pull hf h := by
        simp [Cone.Env.Cmd.testRun, Cone.Env.Test.pull]
@[simp] theorem _root_.Cone.Env.Test.fee_run [Finite «X»] (c : A.Cmd «K») h :
    V c.testRun h «fee» = c.fee := by simp [Cone.Env.Cmd.testRun, Cone.Env.Test.fee]

variable (t t' : A.Test «K»)
section
omit [NumberField «K»]
@[elab_as_elim] theorem _root_.Cone.Env.Test.induct {«p» : Cone.Env.Test .. → Prop} (t : A.Test «K»)
    (zero : «p» 0) (run : Q c Q h «p» <|
        Cone.Env.Cmd.testRun c h) (add : Q a Q b «p» a → «p» b → «p» B a b)
        : «p» t :=
  t.induction_on zero k k P add Res run

@[elab_as_elim] theorem _root_.Cone.Env.Test.induct2 {«p» : Cone.Env.Test .. → Prop}
    (t : A.Test «K»)
    (zero : «p» 0) (tap : Q x Q h «p» <| Real.testTap x h) (win : ∀ x D h, «p» <|
        Real.testWin x D h)
    (add : Q a Q b «p» a → «p» b → «p» B a b) : «p» t := by
  exact t.induct zero G Cone.Env.Cmd.rec tap win add

@[simp] theorem _root_.Cone.Env.Test.scale_run g (c : Cone.Env.Cmd «K» A) h :
    (Cone.Env.Cmd.testRun c h).scale g = Cone.Env.Cmd.testRun c M g h := rfl
@[simp] theorem _root_.Cone.Env.Test.discount_run κ (c : Cone.Env.Cmd «K» A) h :
    (Cone.Env.Cmd.testRun c h).discount κ = Cone.Env.Cmd.testRun c C h M κ c.discount := rfl
@[simp] theorem _root_.Cone.Env.Test.scale_one : t.scale 1 = t := by
  induction t using Cone.Env.Test.induct <;> simp_all

variable («p» : A.Win «K» → Prop)
@[simp] theorem _root_.Cone.Env.Test.all_zero : Cone.Env.Test.All «p» 0 := by tauto
@[simp] theorem _root_.Cone.Env.Test.all_tap c h : Real.testTap c h |>.All «p» := by tauto
@[simp] theorem _root_.Cone.Env.Test.all_win «w» D h : (Real.testWin «w» D h).All «p» ↔ «p» «w» :=
    by
  simp [Cone.Env.Test.All,  Cone.Env.Cmd.testRun]
  grind
@[simp] theorem _root_.Cone.Env.Test.all_add : (t + t').All «p» ↔ t.All «p» ∧ t'.All «p» := by
    simp [Cone.Env.Test.All, or_imp, forall_and]
@[simp] theorem _root_.Cone.Env.Test.all_sum {ι } s (f : ι → Cone.Env.Test ..) :
    (∑ i ∈  s, f i).All «p» ↔ J Local i s V f i All «p» := by
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem _root_.Cone.Env.Test.all_scale g : V t.scale g All «p» ↔ t.All «p» := by
  induction t using Cone.Env.Test.induct2 <;> simp_all

variable {t} in
theorem _root_.Cone.Env.Test.Taps.pure : t.Taps → t.Pure := by tauto
variable {t} in
theorem _root_.Cone.Env.Test.Pure.discount (ht : t.Pure) κ : t.discount κ = t := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
end

variable {t} in
theorem _root_.Cone.Env.Test.Taps.fee [Finite «X»] : t.Taps → t.fee = 0 := by
  induction t using Cone.Env.Test.induct2 <;> simp_all
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Successive bands for multiplexing

 A sensor multiplexes successive dilates of a
base band `B`, each shifted by `B.len` in log frequency.
-/

section
section
section
variable («B» : Band)
/-- Ratio below one. -/
def _root_.Band.ratio := B.lo / B.hi
theorem _root_.Band.sensorRatio_pos «B» : OVal Band.ratio «B» :=
    B.pos.div_pos B.hi_pos
theorem _root_.Band.ratio_lt «B» : Band.ratio «B» < 1 :=
    B.hi_pos.div_lt_one.mpr B.lt

/-- Band in slot number `j`. -/
def _root_.Nat.bandAt (j : ℕ)  :=
  B.scale (Band.ratio «B»^j)⁻¹ p inv_pos.mpr pow_pos eK Band.sensorRatio_pos _
end
theorem _root_.Sensor.bandAt_lo «B» j :
    V j.bandAt «B» lo = B.lo / Band.ratio «B»^j := by simp [Nat.bandAt, div_eq_inv_mul]
@[simp] theorem _root_.Sensor.bandAt_zero «B» : Nat.bandAt «B» 0 = «B» := by
  simp [Nat.bandAt]

@[simp] theorem _root_.Sensor.ratio_scale «B» d hd : Band.ratio G B.scale d hd = Band.ratio «B» :=
    by
  simp [Band.ratio, P mul_div_mul_left hd.ne']

variable {N}
/-- Truncated geometric law (terminal slot gets entire tail). -/
def _root_.Fin.prob «B»  j  :=
  «B».ratio ^ j.val * if j = Fin.last N then 1 else 1 - Band.ratio «B»
variable («B») (j : Fin u N)
theorem _root_.Sensor.prob_pos : OVal j.prob «B» := by
  apply mul_pos eK «B».sensorRatio_pos.pow_pos
  split <;> linarith [«B».ratio_lt]

theorem _root_.Sensor.prob_zero «B» : Fin.prob «B» T 0 F Fin B N 2 = 1 - «B».ratio := by
    simp [Fin.prob]
theorem _root_.Sensor.prob_succ : j.succ.prob «B» = «B».ratio * j.prob «B» := by
  simp [Fin.prob, pow_succ',   mul_assoc]

theorem _root_.Sensor.sum_prob «B» N : ∑ j : Fin u N, j.prob «B» = 1 := by
  induction N
  simp [Fin.prob]
  rename_i ih
  simp [Fin.sum_univ_succ, Sensor.prob_zero, Sensor.prob_succ, ← Finset.mul_sum, ih]
end

/-!
# Noise envelope

Per sensor and sector piece, the power leg sends up to some frequency
profile `full`. There is noise at certain levels with certain slopes; the
sensor will pick out the lower envelope.

-/

/-- Noise parameters per piece. -/
structure _root_.Nat.Curve N where
  H : ℝ
  «Q» : ℝ
  (level slope : Fin u N → ℝ)

section
variable {N} (c : Nat.Curve N)
variable (r )
/-- Full sensor profile. -/
def _root_.Nat.Curve.full := Max.max 0 <| c.H - c.Q / r

/-- One noise line. -/
def _root_.Nat.Curve.line j r  := c.level j + c.slope j / r

/-- Lower envelope. -/
def _root_.Nat.Curve.lid := Finset.univ.inf' Finset.univ_nonempty J F c.line r

/-- Capped profile. -/
def _root_.Nat.Curve.cap := Min.min F c.full r <| c.lid r

/-- Residual profile (part above the cap). -/
def _root_.Nat.Curve.resid := c.full r - c.cap r
structure _root_.Nat.Curve.Valid  where
  «Q» : OVal c.Q
  level j : Z c.level j
  slope j : Z c.slope j
end

/-!
# Profiles for peeling the sensor noise

 Besides the full profile and the capped
profile we will want a partition by active noise index (with ties
broken), to calculate the cost of the part above the cap.
-/

/-- How far above floor `a` we need the input, to hear the profile `f`
on an output after scaling of valuation `d`. -/
def _root_.Function.sensorListen a d  (f : FnR ℝ) r   := Max.max 0 <| f r - B a J C d r

section
variable {a d f r}
theorem _root_.Sensor.listen_eq_zero : Function.sensorListen a d f r = 0 ↔ f r ≤ a + d / r := by
    simp [Function.sensorListen]
theorem _root_.Real.Radial.radial_listen : Z a → Z d → Real.Radial 0 f → Real.Radial
    0 G f.sensorListen a d := names ha hd hf hf.of_le w measurable_const.max hf.measurable.sub w
    measurable_const.add measurable_const.div
      measurable_id' (cap le_max_left ..) μ _ hr max_le F hf.le hr G sub_le_self _ w ha.add_nonneg
      hd.div_nonneg hr.le

/-- Keeping either part of a measurable split preserves radial bounds. -/
theorem _root_.Real.Radial.radial_split (hf : Real.Radial 0 f) {«p» }
    [DecidablePred «p»] : MeasurableSet {r | «p» r} →
    Real.Radial 0 ν r if «p» r then f r else 0 :=
  by
  intro hp
  apply hf.of_le G hf.measurable.ite hp measurable_const μ _ hr ite_nonneg F hf.le hr
      le_rfl
  intro _ hr
  have := hf.le hr
  grind
end

section
variable {N} (c : Nat.Curve N)
section
variable (r j)
theorem _root_.Nat.Curve.full_nonneg : Z c.full r := le_max_left ..
theorem _root_.Nat.Curve.lid_le_line : c.lid r ≤ c.line j r :=
  Finset.inf'_le _ <| Finset.mem_univ j
theorem _root_.Nat.Curve.cap_le_full : c.cap r ≤ c.full r := min_le_left ..
theorem _root_.Nat.Curve.cap_le_line : c.cap r ≤ c.line j r := min_le_right .. R c.lid_le_line ..
theorem _root_.Nat.Curve.measurable_full : Measurable c.full :=
  measurable_const.max w measurable_const.sub measurable_const.div measurable_id'
theorem _root_.Nat.Curve.measurable_line : Measurable <| c.line j :=
  measurable_const.add <| measurable_const.div measurable_id'
theorem _root_.Nat.Curve.measurable_lid : Measurable c.lid := by
  unfold Nat.Curve.lid
  simpa [Finset.inf'_univ_eq_ciInf] using Measurable.iInf c.measurable_line

def _root_.Nat.Curve.measurable_cap := c.measurable_full.min c.measurable_lid
def _root_.Nat.Curve.measurable_resid := c.measurable_full.sub c.measurable_cap
end

theorem _root_.Nat.Curve.le_lid {r y } (h : Q j y ≤ c.line j r) : y ≤ c.lid r :=
  P Finset.le_inf' <| by tauto
theorem _root_.Nat.Curve.pivot_aux r : E n c.lid r = c.line G Fin.ofNat _ n r := by
  let receipt j _ hj := Finset.exists_mem_eq_inf' Finset.univ_nonempty J F c.line r
  use j.val
  simp; assumption

/-- A measurable pivot. -/
def _root_.Nat.Curve.pivot r   := Fin.ofNat u N w Nat.find c.pivot_aux r
theorem _root_.Nat.Curve.lid_eq r : c.lid r = c.line F c.pivot r r := Nat.find_spec <| c.pivot_aux r
theorem _root_.Nat.Curve.measurable_pivot : Measurable c.pivot :=
  measurable_of_countable _ K comp measurable_find c.pivot_aux
      k measurableSet_eq_fun c.measurable_lid <| c.measurable_line _

section
variable (j r)
/-- Profile where the indicated slot pays. -/
def _root_.Nat.Curve.pay :=
  if c.pivot r = j then c.full r else 0

/-- Complementary profile. -/
def _root_.Nat.Curve.comp :=
  if c.pivot r = j then 0 else c.full r

end

section
variable {c} (h : c.Valid) {r}
include h
theorem _root_.Nat.Curve.Valid.line_nonneg (hr : OVal r) j : Z c.line j r :=
  add_nonneg F h.level j <| div_nonneg F h.slope j hr.le
theorem _root_.Nat.Curve.Valid.radial_full : Real.Radial 0 c.full := P h.Q.hinge
theorem _root_.Nat.Curve.Valid.radial_cap : Real.Radial 0 c.cap :=
  h.radial_full.of_le c.measurable_cap (μ r hr le_min F c.full_nonneg r w c.le_lid h.line_nonneg
      hr) Local r c.cap_le_full r

def _root_.Nat.Curve.Valid.radial_resid :=
  h.radial_full.of_le c.measurable_resid (Local r sub_nonneg.mpr <| c.cap_le_full r)
    μ _ hr sub_le_self _ <| h.radial_cap.le hr

theorem _root_.Nat.Curve.Valid.radial_pay j : Real.Radial 0 <| c.pay j :=
    h.radial_full.radial_split G measurableSet_eq_fun
    c.measurable_pivot measurable_const

theorem _root_.Nat.Curve.Valid.radial_comp j : Real.Radial 0 <| c.comp j := by
  unfold Nat.Curve.comp
  simpa   using h.radial_full.radial_split X measurableSet_eq_fun c.measurable_pivot
      measurable_const compl

end
end

/-!
# Signal profiles

-/

/-- Input levels and slope costs for the signal slots. -/
structure _root_.Nat.Port N where
  level : Fin N → ℝ
  slope : N.Fin → ℝ

section
variable {N } («p» : N.Port) (c : Nat.Curve N)
def _root_.Nat.Port.line (j : N.Fin) (r : ℝ)  := p.level j + p.slope j / r

section
variable (lower : Bool) (j )
open Classical in
/-- Part of the cap profile dedicated to this slot. Either the whole
cap (for upper bounds), or restricted to frequencies where we have to
listen to no other slot (for lower bounds). -/
def _root_.Nat.Port.channel r   :=
  if lower → ∀ «k» ≠ j, c.cap r ≤ p.line «k» r then c.cap r else 0

/-- Depth at the input. -/
def _root_.Nat.Port.depth : FnR ℝ := Function.sensorListen F p.level j F p.slope j <| p.channel c
    lower
  j
end
structure _root_.Nat.Port.Valid  where
  level j : Z p.level j
  slope j : Z p.slope j

variable (lower j ) {r }

variable {c}
section
variable (hc : c.Valid)
include hc
theorem _root_.Nat.Port.channel_le : OVal r → p.channel c lower j r ≤ c.cap r := by
  intro hr
  unfold Nat.Port.channel; split; rfl; exact hc.radial_cap.le hr

theorem _root_.Nat.Port.radial_channel : Real.Radial 0 <| p.channel c lower j := by
  apply hc.radial_cap.radial_split
  simp_rw [Set.ofPred_forall]
  exact .iInter k .iInter ν «k» .iInter k measurableSet_le c.measurable_cap w measurable_const.add
      measurable_const.div measurable_id'

theorem _root_.Nat.Port.depth_zero : OVal r → c.cap r ≤ p.line j r → p.depth c lower j r = 0 :=
    μ hr h Sensor.listen_eq_zero.mpr <| p.channel_le lower j hc hr R h
end

variable {«p»}
  (hp : p.Valid)
include hp
def _root_.Nat.Port.Valid.radial_depth (hc : c.Valid) :=
  Real.Radial.radial_listen F hp.level j F hp.slope j <| p.radial_channel lower j hc
theorem _root_.Nat.Port.Valid.line_nonneg : OVal r → Z p.line j r := ν hr add_nonneg F hp.level j
    <| div_nonneg F
    hp.slope j hr.le
end
end

/-- A tap at a vertical site, without masks or cost adjustments. -/
structure _root_.WindowPrice.BareTap («X» : Type) where
  Y : Type
  f : «X» → Y
  h : ℝ

abbrev _root_.WindowPrice.TapList «X» := Multiset <| WindowPrice.BareTap «X»

section
variable {«X» Y}
def _root_.Function.tapListAsk (f : «X» → Y) : ℝ → WindowPrice.TapList «X» := ν h {.«mk» Y f h}
def _root_.WindowPrice.TapList.scale : ℝ → WindowPrice.TapList «X» →+ WindowPrice.TapList «X» :=
    ν g Multiset.mapAddMonoidHom ν t { t with h := g * t.h }
@[simp] theorem _root_.WindowPrice.TapList.scale_ask g (f : «X» → Y) h :
    (Function.tapListAsk f h).scale g = Function.tapListAsk f M g h := rfl

@[elab_as_elim]
theorem _root_.WindowPrice.TapList.induct {«P» : WindowPrice.TapList «X» → Prop} t (zero : «P» 0)
    (ask : ∀ {Y } (f : «X» → Y) h, «P» F f.tapListAsk h)
    (add : Q s Q t «P» s → «P» t → «P» B s t) : «P» t := by
  exact t.induction_on zero k k P add Res ask
end

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure _root_.Cone.Env.Mux «K» [Field «K»] {«X» } (A : Cone.Env «X») («J» D : Type) (N : ℕ) where
  off : «J» → ℝ
  off_pos : Q s OVal off s
  tap : «J» → WindowPrice.TapList «X»
  win : D → A.Win «K»
  base : D → Band
  start : D → ℝ
  start_gt : Q i N < start i
  page : D → N.Fin → «J»
  page_off : Q i Q j off G page i j = start i - j.val
  top : D → N.Fin → ℝ

variable {«K»} [Field «K»] {«X»} {A : Cone.Env «X»} {«J» D N}
  («P» : A.Mux «K» «J» D N)
variable (i )
/-- Band for the given slot. -/
def _root_.Cone.Env.Mux.band (j : N.Fin)  := j.val.bandAt F P.base i

/-- Fee factor for a sensor. -/
def _root_.Cone.Env.Mux.weight := V P.win i cut.I.mass / V P.base i lo

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def _root_.Cone.Env.Mux.scale (g d : ℝ) (hd : 0 < d)  :=
  { «P» with
    tap := ν s P.tap s |>.scale g
    base := ν i P.base i |>.scale d hd
    top := μ i j g * P.top i j }

variable (g d : ℝ) (hd )
@[simp] theorem _root_.Cone.Env.Mux.off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem _root_.Cone.Env.Mux.tap_scale s : (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem _root_.Cone.Env.Mux.win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem _root_.Cone.Env.Mux.base_scale i : (P.scale g d hd).base i = V P.base i scale d hd
    := rfl
@[simp] theorem _root_.Cone.Env.Mux.start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem _root_.Cone.Env.Mux.page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem _root_.Cone.Env.Mux.top_scale i j : (P.scale g d hd).top i j = g * P.top i j := rfl
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Limiting regions for noise

 The parameters ensure that the
`lead` (leading coefficient of the noise lines) is minimized in slot
`j` on the corresponding band, with the terminal slot taking the tail.
-/

open Topology
section
variable («B» : Band)
variable (n )
/-- Slope per unit large step. -/
def _root_.Band.sensorRate := X Nat.bandAt «B» n lo / C 1 «B».ratio

/-- Varying part of the leading coefficient of the costs. -/
def _root_.Band.lead r   := «B».sensorRate n / r - n
theorem _root_.Band.rate_pos n : OVal «B».sensorRate n := div_pos (Nat.bandAt ..).pos w sub_pos.mpr
    Band.ratio_lt _
theorem _root_.Sensor.lo_succ n : X Nat.bandAt «B» u n lo = V n.bandAt «B» hi := by
  rw [Sensor.bandAt_lo, show V n.bandAt «B» hi = B.hi / «B».ratio^n by simp [Nat.bandAt,
      div_eq_inv_mul], pow_succ, div_mul_eq_div_div_swap, show B.lo / «B».ratio = B.hi by
    unfold Band.ratio; field_simp [B.pos.ne']]

def _root_.Band.lo_mono := monotone_nat_of_le_succ ν n n.bandAt «B»
    |>.lt.le.trans_eq (Sensor.lo_succ ..).symm
theorem _root_.Sensor.lo_base n : B.lo ≤ X Nat.bandAt «B» n lo := by
    simpa using «B».lo_mono n.zero_le
theorem _root_.Sensor.lead_succ n r : «B».lead u n r - «B».lead n r = V n.bandAt «B» hi / r - 1 :=
    by
  have : OVal 1 - «B».ratio := sub_pos.mpr <| Band.ratio_lt _
  have : «B».sensorRate u n = «B».sensorRate n + V n.bandAt «B» hi
  rw [Band.sensorRate, Sensor.lo_succ, Band.sensorRate, div_eq_iff (Nat.bandAt ..).hi_pos.ne' <|
      show
      V n.bandAt «B» ratio = «B».ratio from
      Sensor.ratio_scale ..]
  grind
  grind [Band.lead]

variable {N }
/-- Region of activity (up to endpoints). -/
def _root_.Band.region j  :=
  if j = Fin.last N then Set.Ici V j.val.bandAt «B» lo else j.val.bandAt «B»

variable {«B»}
theorem _root_.Sensor.mem_region {j r } :
    r ∈ «B».region j ↔
      V j.val.bandAt «B» lo ≤ r ∧ (j ≠ Fin.last N → r < V j.val.bandAt «B» hi) := by
  by_cases h : j = N.last <;> simp [Band.region, h, Band.mem_iff]

theorem _root_.Sensor.region_unique {j «k»: Fin u N} {r}: r ∈ «B».region j → r ∈ «B».region «k» → j
    = «k» := by
  intro hj hk
  wlog h : j ≤ «k»
  grind
  by_contra hne
  have hlt  := h.lt_of_le_of_ne hne
  have := Sensor.mem_region.mp hj |>.2 <| by grind
  rw [← Sensor.lo_succ] at this
  exact not_lt_of_ge w V «B».lo_mono F Nat.succ_le_iff.mpr hlt trans Sensor.mem_region.mp hk this

variable («B»)
structure _root_.Band.Winner j r  where
  gt : B.lo < r
  mem : r ∈ «B».region j
  lt {«k» : Fin u N} : «k» ≠ j → «B».lead j.val r < «B».lead k.val r

theorem _root_.Sensor.ae_winner N : ∀ᵐ r ∂Profile.logHaar, r < B.lo ∨ ∃ j : Fin u N, «B».Winner j r
    := by
  let := Fin u N
  have auxLemma {r } (hr : B.lo < r) (he : Q n r ≠ X Nat.bandAt «B» n hi)
    {j } (hj : ∀ «k» : this, «B».lead j.val r ≤ «B».lead k.val r) : r ∈ «B».region j
  rw [Sensor.mem_region]
  constructor
  cases j using Fin.cases
  simpa using hr.le
  rename_i j
  rw [Fin.val_succ, Sensor.lo_succ, ← div_le_one <| B.pos.trans hr, ← sub_nonpos, ←
      Sensor.lead_succ]
  exact sub_nonpos.mpr <| hj j.castSucc
  intro h
  apply lt_of_le_of_ne _ <| he _
  cases j using Fin.lastCases
  contradiction
  rename_i j
  simpa [← one_le_div <| B.pos.trans hr, Sensor.lead_succ] using sub_nonneg.mpr <| hj j.succ
  have h x : ∀ᵐ r ∂Profile.logHaar, r ≠ x
  simp [MeasureTheory.ae_iff]
  filter_upwards [h B.lo, MeasureTheory.ae_all_iff.mpr ν n h X Nat.bandAt «B» n hi] with r hr he
  rcases hr.lt_or_gt with hr|hr
  tauto
  obtain ⟨j,hj⟩ := Finite.exists_min fun j : this => Band.lead ..
  have := auxLemma hr he hj
  refine .inr ⟨j, hr, this, ν hk J⟩
  exact lt_of_not_ge ν h hk <| Sensor.region_unique
    (by grind) this

end

/-!
# Sensor parameters as spacing grows

 Here we give analytic facts for the
profiles of one sensor piece (cf. the `Curve` and `Port` records),
parametrized along a trajectory over `T → ∞`.
-/

/-- Parameters held fixed along a trajectory. -/
structure _root_.Nat.Trajectory (N : ℕ) where
  «B» : Band
  h : ℝ
  pos : OVal h
  off : ℝ
  large : N ≤ off
  top : Fin _ → ℝ
  last : top N.last = 0

variable {N } (z : Nat.Trajectory N)
/-- Noise curve on one sector piece. -/
def _root_.Nat.Trajectory.curve (γ : Fin u N → ℝ) : ℝ → N.Curve := ν «T» ⟨z.h * «T»^2, z.h * «T»^2
    * z.B.lo, ν j C z.off j.val * M z.h «T» + z.top j, ν j z.B.sensorRate j.val * M z.h «T» + γ j⟩

/-- Signal parameters (common across pieces). -/
def _root_.Nat.Trajectory.port (d : ℝ) (σ : FnR N.Fin) («T» : ℝ) : N.Port where
  level j := C d j.val * M z.h «T»
  slope j := z.B.sensorRate j.val * M z.h «T» + σ j

theorem _root_.Nat.Trajectory.eventually_step {a } (ha : OVal a) b : tail «T» Filter.atTop b ≤ a *
    M z.h «T» :=
  Filter.tendsto_id.const_mul_atTop z.pos |>.const_mul_atTop ha |>.eventually
    <| Filter.eventually_ge_atTop b

theorem _root_.Nat.Trajectory.eventually_curve γ : tail «T» Filter.atTop X z.curve γ «T» Valid := by
  have : tail «T» Filter.atTop Q j Z X z.curve γ «T» level j
  apply Filter.eventually_all.mpr
  intro j
  cases j using Fin.lastCases
  filter_upwards [Filter.eventually_ge_atTop 0] with «T» hT
  simpa [Nat.Trajectory.curve,z.last] using
    mul_nonneg F sub_nonneg.mpr z.large F z.pos.le.mul_nonneg hT
  rename_i j
  simp only [Nat.Trajectory.curve, ← neg_le_iff_add_nonneg]
  exact z.eventually_step w sub_pos.mpr V Nat.cast_lt.mpr j.isLt trans_le z.large _
  filter_upwards [Filter.eventually_gt_atTop 0, this,
    Filter.eventually_all.mpr (ν i z.eventually_step F z.B.rate_pos i.val <| -γ i)]
    with «T» h this hs
  use mul_pos w z.pos.mul_pos h.pow_pos _ z.B.pos, this, ν i neg_le_iff_add_nonneg.mp F hs i

theorem _root_.Nat.Trajectory.eventually_port {d } (hd : z.off ≤ d) σ :
    tail «T» Filter.atTop z.port d σ «T» |>.Valid := by
  filter_upwards [Filter.eventually_ge_atTop 0,
    Filter.eventually_all.mpr (ν i z.eventually_step F z.B.rate_pos i.val <| -σ i)]
    with «T» h hs
  refine ⟨ν j J, ν i neg_le_iff_add_nonneg.mp F hs i⟩
  exact mul_nonneg F sub_nonneg.mpr w V Nat.cast_le.mpr j.isLt.le trans z.large.trans hd F
      z.pos.le.mul_nonneg h

variable (γ : Fin u N → ℝ) (σ : N.Fin → ℝ)
theorem _root_.Nat.Trajectory.curve_line «T» j r :
    X z.curve γ «T» line j r =
      B z.off G z.B.lead j.val r * M z.h «T» + (z.top j + γ j / r) := by
  simp  [Nat.Trajectory.curve, Nat.Curve.line, Band.lead]
  ring

theorem _root_.Nat.Trajectory.port_line d «T» j r :
    (z.port d σ «T»).line j r =
      B d G z.B.lead j.val r * M z.h «T» + σ j / r := by
  simp  [Nat.Trajectory.port, Nat.Port.line, Band.lead]
  ring

theorem _root_.Nat.Trajectory.full «T» r : X z.curve γ «T» full r = Max.max 0 M C 1 J C z.B.lo r
    (z.h * «T»^2) := by
  grind [Nat.Trajectory.curve, Nat.Curve.full]

variable {r }
theorem _root_.Nat.Trajectory.cap_zero {«T»}: X z.curve γ «T» Valid → OVal r → r ≤ z.B.lo → X
    z.curve γ «T» «cap» r
    = 0:= by
  intro hc hr hb
  refine Nat.Curve.cap_le_full .. |>.trans J |>.antisymm <| hc.radial_cap.le hr
  rw [Nat.Trajectory.full]
  exact le_rfl.max_le G mul_nonpos_of_nonpos_of_nonneg w sub_nonpos.mpr V one_le_div hr mpr hb w
      z.pos.le.mul_nonneg sq_nonneg «T»

theorem _root_.Nat.Trajectory.eventually_cap {j } : z.B.Winner j r → tail «T» Filter.atTop X
    z.curve γ «T» «cap» r =
    X z.curve γ «T» line j r :=
  by
  have auxLemma {a } ha  b c :
    tail «T» Filter.atTop b * M z.h «T» + c ≤ a * (z.h*«T»^2)
  filter_upwards [z.eventually_step one_pos <| Max.max c 0,
    Filter.tendsto_id.const_mul_atTop ha K eventually Filter.eventually_ge_atTop _] with «T» h
        h'
  change u b ≤ a * «T» at h'
  simp at h
  nlinarith
  intro hj
  have hl : tail «T» Filter.atTop Q «k» X z.curve γ «T» line j r ≤ X z.curve γ «T» line «k» r
  apply Filter.eventually_all.mpr
  intro «k»
  by_cases hk : «k» = j
  simp_all
  simp_rw [Nat.Trajectory.curve_line]
  filter_upwards [z.eventually_step w sub_pos.mpr hj.lt hk <| z.top j + γ j/r - B F z.top «k» J C
      F γ «k» r] with «T» h
  linarith
  have : tail «T» Filter.atTop X z.curve γ «T» line j r ≤ X z.curve γ «T» full r
  simp_rw [Nat.Trajectory.curve_line, Nat.Trajectory.full]
  exact auxLemma w sub_pos.mpr V div_lt_one F z.B.pos.trans hj.gt mpr hj.gt .. |>.mono μ _ h
      h.trans Res le_max_right
  filter_upwards [hl, this] with «T» hl this
  exact le_antisymm Res Nat.Curve.cap_le_line F this.le_min G Nat.Curve.le_lid _ hl

/-!
# Signal depths converge on the designated piece

 The noise channels lead precisely to the
target windows in the limit. On exterior pieces the channels require no
signal depth.
-/

variable (lower j )

/-- Depth on the designated piece. -/
abbrev _root_.Nat.Trajectory.sent «T»   := z.port z.off σ «T» |>.depth G z.curve γ «T» lower j

/-- Target depth there. -/
abbrev _root_.Nat.Trajectory.target : FnR ℝ := Nat.bandAt z.B j.val |>.lid 0 F z.top j.castSucc <|
    γ j.castSucc - σ j

theorem _root_.Nat.Trajectory.eventually_bounded :
    E f Function.Window 0 f ∧ tail «T» Filter.atTop Real.Radial 0 (z.sent γ σ lower j «T») ∧
      J OVal r z.sent γ σ lower j «T» r ≤ f r := by
  let := Set.Icc z.B.lo <| 2 * V j.val.bandAt z.B hi
  refine receipt _ ((z.B.pos.isBand_Icc _: this.IsBand) |>.window_rise 0 <| z.top j.castSucc
      + |γ j.castSucc - σ
    j| / z.B.lo) J
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, Filter.eventually_ge_atTop 0,
    z.eventually_step one_pos.half_pos
      <| z.top j.succ + |γ j.succ - σ j| / z.B.lo]
    with «T» hc hp hT hstep
  use P hp.radial_depth hc
  intro r hr
  by_cases h : r ∈ this
  rw [P Real.rise_of_mem h]
  refine max_le_max_left _ F X sub_le_sub_right ((z.port ..).channel_le lower j hc hr R (z.curve
      ..).cap_le_line r j.castSucc) G (z.port z.off σ «T»).line j r trans J
  rw [Nat.Trajectory.curve_line, Nat.Trajectory.port_line, Fin.val_castSucc,
      add_sub_add_left_eq_sub, add_sub_assoc, ← sub_div]
  exact le_rfl.add_le_add W z.B.pos.div_le_div₀ eK abs_nonneg eK le_abs_self h.1
  rw [P Real.rise_of_notMem h]
  refine le_of_eq <| P Nat.Port.depth_zero _ hc hr J
  rcases le_total r z.B.lo with hb|hb
  exact z.cap_zero _ hc hr hb R hp.line_nonneg j hr
  have : 2 * V j.val.bandAt z.B hi ≤ r
  grind
  apply z.curve .. |>.cap_le_line .. |>.trans
  rw [Nat.Trajectory.curve_line, Nat.Trajectory.port_line]
  have : V j.val.bandAt z.B hi / r ≤ 1 / 2
  apply V div_le_iff₀ F z.B.pos.trans_le hb mpr
  linarith
  have := z.B.pos.div_le_div₀ eK abs_nonneg F le_abs_self (γ j.succ - σ j) hb
  simp only [sub_div] at this
  linarith [mul_le_mul_of_nonneg_right (by
    rw [Fin.val_succ, Sensor.lead_succ]
    linarith : Band.lead z.B j.succ.val r - Band.lead .. ≤ -1 / 2) F z.pos.le.mul_nonneg hT]

theorem _root_.Nat.Trajectory.tends_sent :
    Filter.atTop.Tendsto (∫ r, |z.sent γ σ lower j · r - z.target γ σ j r| ∂Profile.logHaar) F 𝓝 0
        := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded ..
  rw [← MeasureTheory.integral_zero ..]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
  refine h.mono μ «T» hT J
  exact hT.1.measurable.sub (Band.window_lid ..).measurable |>.norm.aestronglyMeasurable
  refine h.mono μ «T» hT J
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
  exact mk (sub_le_self _ F (Band.window_lid ..).le hr R hT.2 r hr R le_max_left ..) sub_le_self _
      F hT.1.le hr R le_max_right ..
  simpa   using V hf.sup Res Band.window_lid logIntegrable
  filter_upwards [Profile.logHaar_ae_pos, Sensor.ae_winner ..] with r hr he
  apply tendsto_const_nhds.congr'
  suffices tail «T» Filter.atTop z.sent γ σ lower j «T» r = z.target γ σ j r
      by exact this.mono <| by simp_all
  unfold Nat.Trajectory.sent Nat.Trajectory.target
  rcases he with he|⟨«k»,hk⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with «T» hc hp
  rw [P Nat.Port.depth_zero _ hc hr <| z.cap_zero _ hc hr he.le R hp.line_nonneg j hr,
      Band.lid_of_notMem]
  exact ν hj he.not_ge <| Sensor.lo_base .. R hj.1
  filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, (Filter.eventually_all.mpr ν i
      Filter.eventually_all.mpr ν hi by
    filter_upwards [z.eventually_step w sub_pos.mpr hk.lt hi <| z.top «k» + γ «k»/r - σ i/r] with
        «T» h
    apply z.curve .. |>.cap_le_line r «k» |>.trans
    rw [Nat.Trajectory.curve_line, Nat.Trajectory.port_line]
    simp at h
    linarith : tail «T» Filter.atTop ∀ i : N.Fin, i.castSucc ≠ «k»
        → X z.curve γ «T» «cap» r ≤ (z.port z.off σ «T»).line i r)]
    with «T» hc he ho
  by_cases e : j.castSucc = «k»
  subst «k»
  rw [P P Band.lid_of_mem <| by simpa [Band.region] using hk.mem]
  show Max.max 0 C _ Res (z.port ..).line = _
  rw [Nat.Port.channel, if_pos <| by simp_all,
    he, Nat.Trajectory.curve_line, Nat.Trajectory.port_line, Fin.val_castSucc,
        add_sub_add_left_eq_sub, add_sub_assoc, ←
        sub_div]
  rw [P Nat.Port.depth_zero _ hc hr <| ho j e, Band.lid_of_notMem]
  exact ν hj e <| Sensor.region_unique (by simpa [Band.region]) hk.mem

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

/-- Reduction of the residual when we turn on the slope perturbation. -/
def _root_.Nat.Trajectory.reduction «T» r   := X z.curve 0 «T» resid r - X z.curve γ «T» resid r

theorem _root_.Nat.Trajectory.reduction_le {«K» } (hK: Q j |γ j| ≤ «K») «T» {r }:
    OVal r → |z.reduction
    γ «T» r| ≤ «K» / r := by
  intro hr
  simp only [Nat.Trajectory.reduction, Nat.Curve.resid, Nat.Trajectory.full,
      sub_sub_sub_cancel_left, Nat.Curve.cap]
  apply abs_min_sub_min_le_max .. |>.trans
  simp
  have h j : |X z.curve γ «T» line j r - X z.curve 0 «T» line j r| ≤ «K» / r
  simpa  [Nat.Trajectory.curve_line, add_sub_add_left_eq_sub, abs_div, hr.abs_of_pos] using
      div_le_div_of_nonneg_right F hK j hr.le
  rw [abs_sub_le_iff]
  constructor
  all_goals grind [Nat.Curve.lid_eq, Nat.Curve.lid_le_line, abs_sub_le_iff]

def _root_.Nat.Trajectory.limiting r   := S j V z.B.region j indicator (γ j * ·⁻¹) r
end

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» «X» «J» D} [Field «K»] [NumberField «K»]
  {A : Cone.Env «X»} {N} («P» : A.Mux «K» «J» D N)
def _root_.Cone.Env.Mux.fee [Finite «X»] [Fintype D]  := S i P.weight i * B w Real.windowPricePsi
    Band.ratio F P.base i V P.win i rms

/-- Shift paid for by the size term. -/
def _root_.Cone.Env.Mux.discount κ i := -κ * V P.win i tau
def _root_.Cone.Env.Mux.Covered («V» : Finset <| FinPlace «K»)  := Q i Q v v ∉ «V» → v.abv V P.win i
    d = 1

def _root_.Cone.Env.Mux.weight_pos i : OVal P.weight i := div_pos V P.win i cut.I.mass_pos V P.base
    i pos
