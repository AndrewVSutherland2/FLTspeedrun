-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Covers
import OAI.NumberTheory.Beal.WindowPrice.Test
noncomputable section
/-!
# Successive bands for multiplexing

 A sensor multiplexes successive dilates of a
base band `B`, each shifted by `B.len` in log frequency.
-/

namespace OAI.NumberTheory.Beal.Sensor
section
section
variable («B» : Band)
/-- Ratio below one. -/
def ratio := B.lo / B.hi
theorem ratio_pos «B» : OVal ratio «B» := div_pos B.pos B.hi_pos
theorem ratio_lt «B» : ratio «B» < 1 := div_lt_one B.hi_pos |>.mpr B.lt

/-- Band in slot number `j`. -/
def bandAt (j : ℕ)  :=
  B.scale (ratio «B»^j)⁻¹ <| inv_pos.mpr <| pow_pos F ratio_pos _ _
end
theorem bandAt_lo «B» j :
    X bandAt «B» j lo = B.lo / ratio «B»^j := by simp [bandAt, div_eq_inv_mul]
theorem bandAt_hi «B» j :
    X bandAt «B» j hi = B.hi / ratio «B»^j := by simp [bandAt, div_eq_inv_mul]
@[simp] theorem bandAt_zero «B» : bandAt «B» 0 = «B» := by
  simp [bandAt]

@[simp] theorem ratio_scale «B» d hd : ratio G B.scale d hd = ratio «B» := by
  simp [ratio, mul_div_mul_left _ _ hd.ne']

@[simp] theorem bandAt_scale «B» d hd j :
    bandAt G B.scale d hd j = X bandAt «B» j scale d hd := by
  ext <;> simp [bandAt, mul_left_comm]

@[simp] theorem ratio_bandAt «B» j : ratio G bandAt «B» j = ratio «B» := ratio_scale ..

variable {N}
/-- Truncated geometric law (terminal slot gets entire tail). -/
def prob («B» : Band) j  :=
  ratio «B» ^ j.val * if j = Fin.last N then 1 else 1 - ratio «B»
section
variable («B») (j : Fin <| u N)
theorem prob_pos : OVal prob «B» j := by
  apply mul_pos <| pow_pos F ratio_pos «B» _
  split <;> linarith [ratio_lt «B»]

theorem prob_zero «B» : prob «B» T 0 F Fin B N 2 = 1 - ratio «B» := by simp [prob]
theorem prob_succ : prob «B» j.succ = ratio «B» * prob «B» j := by
  simp [prob, pow_succ',  Fin.succ_last, mul_assoc]
end

theorem sum_prob «B» N : ∑ j : Fin <| u N, prob «B» j = 1 := by
  induction N with
  | zero => simp [prob]
  | succ N ih => simp [Fin.sum_univ_succ, prob_zero, prob_succ, ← Finset.mul_sum, ih]
end

/-!
# Noise envelope

Per sensor and sector piece, the power leg sends up to some frequency
profile `full`. There is noise at certain levels with certain slopes; the
sensor will pick out the lower envelope.

-/

/-- Noise parameters per piece. -/
structure Curve N where
  H : ℝ
  «Q» : ℝ
  level : Fin u N → ℝ
  slope : Fin u N → ℝ

namespace Curve
variable {N} (c : Curve N)
section
variable (r : ℝ)
/-- Full sensor profile. -/
def full := max 0 <| c.H - c.Q / r

/-- One noise line. -/
def line j r  := c.level j + c.slope j / r

/-- Lower envelope. -/
def lid := Finset.univ.inf' Finset.univ_nonempty (c.line · r)

/-- Capped profile. -/
def «cap» := min F c.full r <| c.lid r

/-- Residual profile (part above the cap). -/
def resid := c.full r - c.cap r
end
structure Valid  where
  «Q» : OVal c.Q
  level j : Z c.level j
  slope j : Z c.slope j
end Curve

open Profile MeasureTheory
/-!
# Profiles for peeling the sensor noise

 Besides the full profile and the capped
profile we will want a partition by active noise index (with ties
broken), to calculate the cost of the part above the cap.
-/

/-- How far above floor `a` we need the input, to hear the profile `f`
on an output after scaling of valuation `d`. -/
def listen (a d : ℝ) (f : ℝ → ℝ) (r : ℝ)  := max 0 <| f r - B a cap d r

section
variable {a d f r}
theorem listen_eq_zero : listen a d f r = 0 ↔ f r ≤ a + d / r := by simp [listen]
theorem radial_listen (ha : Z a) (hd : Z d) (hf : Radial 0 f) : Radial 0 <| listen a d f :=
  hf.of_le
    w measurable_const.max hf.measurable.sub w measurable_const.add measurable_const.div
        measurable_id'
    (μ _ _ le_max_left ..)
    μ _ hr max_le F hf.le hr
      <| sub_le_self _ <| add_nonneg ha <| div_nonneg hd hr.le

/-- Keeping either part of a measurable split preserves radial bounds. -/
theorem radial_split (hf : Radial 0 f) {p } [DecidablePred p] : MeasurableSet {r | p r} →
    Radial 0 ν r if p r then f r else 0 :=
  by
  intro hp
  apply hf.of_le W Measurable.ite hp hf.measurable measurable_const μ _ hr ite_nonneg F hf.le hr
      le_rfl
  intro _ hr
  split <;> first | rfl | exact hf.le hr
end

namespace Curve
variable {N} (c : Curve N)
section
variable (r j)
theorem full_nonneg : Z c.full r := le_max_left ..
theorem lid_le_line : c.lid r ≤ c.line j r :=
  Finset.inf'_le _ <| Finset.mem_univ j
theorem cap_le_full : c.cap r ≤ c.full r := min_le_left ..
theorem cap_le_line : c.cap r ≤ c.line j r := min_le_right .. |>.trans <| c.lid_le_line ..
theorem listen_cap : listen F c.level j F c.slope j c.cap r = 0 :=
  listen_eq_zero.mpr <| c.cap_le_line ..
theorem measurable_full : Measurable c.full :=
  measurable_const.max <| measurable_const.sub <| measurable_const.div measurable_id'
theorem measurable_line : Measurable <| c.line j :=
  measurable_const.add <| measurable_const.div measurable_id'
theorem measurable_lid : Measurable c.lid := by
  unfold lid
  simpa [Finset.inf'_univ_eq_ciInf] using Measurable.iInf c.measurable_line

def measurable_cap := c.measurable_full.min c.measurable_lid
theorem measurable_resid : Measurable c.resid := c.measurable_full.sub c.measurable_cap
end

theorem le_lid {r y } (h : Q j y ≤ c.line j r) : y ≤ c.lid r :=
  Finset.le_inf' _ _ μ j _ h j
theorem pivot_aux r : E n c.lid r = c.line G Fin.ofNat _ n r := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (c.line · r)
  use j.val
  simp; assumption

/-- A measurable pivot. -/
def pivot (r : ℝ)  := Fin.ofNat u N <| Nat.find <| c.pivot_aux r
theorem lid_eq r : c.lid r = c.line F c.pivot r r := Nat.find_spec <| c.pivot_aux r
theorem measurable_pivot : Measurable c.pivot :=
  measurable_of_countable _ |>.comp
    <| measurable_find c.pivot_aux
      k measurableSet_eq_fun c.measurable_lid <| c.measurable_line _

section
variable (j r)
/-- Profile where the indicated slot pays. -/
def pay :=
  if c.pivot r = j then c.full r else 0

/-- Complementary profile. -/
def comp :=
  if c.pivot r = j then 0 else c.full r
theorem pay_le_full : c.pay j r ≤ c.full r := by
  unfold pay; split; rfl; exact c.full_nonneg r

theorem pay_le_comp {j «k» } (h : j ≠ «k») r : c.pay j r ≤ c.comp «k» r := by
  grind [pay, comp, full_nonneg]

theorem max_pay_comp : max G c.pay j r G c.comp j r = c.full r := by
  grind [pay, comp, full_nonneg]
end

namespace Valid
variable {c} (h : c.Valid) {r}
include h
theorem line_nonneg (hr : OVal r) j : Z c.line j r :=
  add_nonneg F h.level j <| div_nonneg F h.slope j hr.le
theorem radial_full : Radial 0 c.full := Radial.hinge _ _ h.Q
theorem radial_cap : Radial 0 c.cap :=
  h.radial_full.of_le c.measurable_cap
    (μ r hr le_min F c.full_nonneg r <| c.le_lid <| h.line_nonneg hr)
    μ r _ c.cap_le_full r

theorem radial_resid : Radial 0 c.resid :=
  h.radial_full.of_le c.measurable_resid (μ r _ sub_nonneg.mpr <| c.cap_le_full r)
    μ _ hr sub_le_self _ <| h.radial_cap.le hr

/-- Listening to the full profile gives another hinge. -/
theorem listen_full (hr : OVal r) j :
    listen F c.level j F c.slope j c.full r =
      max 0 C C c.H F c.level j cap B c.Q F c.slope j r := by
  have hl : Z c.level j + c.slope j / r := h.line_nonneg hr j
  grind [listen, full, add_div]

theorem radial_pay j : Radial 0 <| c.pay j := radial_split h.radial_full <| measurableSet_eq_fun
  c.measurable_pivot measurable_const

theorem radial_comp j : Radial 0 <| c.comp j := by
  unfold comp
  simpa   using radial_split h.radial_full

    X measurableSet_eq_fun c.measurable_pivot measurable_const compl

/-- Total savings when we withhold, for each noise, the part where that
noise pays. -/
theorem sum_savings : OVal r → S j (listen F c.level j F c.slope j c.full r -
      listen F c.level j F c.slope j F c.comp j r) = c.resid r := by
  intro hr
  rw [Finset.sum_eq_single_of_mem F c.pivot r <| Finset.mem_univ _]
  have hl := h.line_nonneg hr <| c.pivot r
  rw [resid, «cap», ← max_sub_sub_left, lid_eq]
  grind [listen, comp, line]
  grind [listen, comp]
end Valid
end Curve

/-!
# Signal profiles

-/

/-- Input levels and slope costs for the signal slots. -/
structure Port N where
  level : Fin N → ℝ
  slope : Fin N → ℝ

namespace Port
variable {N : ℕ} (p : Port N) (c : Curve N)
def line (j : Fin N) (r : ℝ)  := p.level j + p.slope j / r

section
variable (lower : Bool) (j : Fin N)
open Classical in
/-- Part of the cap profile dedicated to this slot. Either the whole
cap (for upper bounds), or restricted to frequencies where we have to
listen to no other slot (for lower bounds). -/
def channel (r : ℝ)  :=
  if lower → ∀ «k» ≠ j, c.cap r ≤ p.line «k» r then c.cap r else 0

/-- Depth at the input. -/
def depth : ℝ → ℝ := listen F p.level j F p.slope j <| p.channel c lower
  j
end
structure Valid  where
  level j : Z p.level j
  slope j : Z p.slope j

variable (lower : Bool) (j : Fin N) {r : ℝ}
theorem channel_eq_cap (h : ∀ «k» ≠ j, c.cap r ≤ p.line «k» r) : p.channel c lower j r = c.cap r :=
  ite_eq_left k h

variable {c}
section
variable (hc : c.Valid)
include hc
theorem channel_le (hr : OVal r) : p.channel c lower j r ≤ c.cap r := by
  unfold channel; split; rfl; exact hc.radial_cap.le hr

theorem radial_channel : Radial 0 <| p.channel c lower j := by
  apply radial_split hc.radial_cap
  simp_rw [Set.ofPred_forall]
  exact .iInter k .iInter ν «k» .iInter k measurableSet_le c.measurable_cap
      <| measurable_const.add <| measurable_const.div measurable_id'

theorem depth_le (hr : OVal r) : p.depth c lower j r ≤ max 0 (c.cap r - p.line j r) :=
  max_le_max_left _ <| sub_le_sub_right (p.channel_le lower j hc hr) _
theorem depth_zero (hr : OVal r) (h : c.cap r ≤ p.line j r) :
    p.depth c lower j r = 0 := listen_eq_zero.mpr <| p.channel_le lower j hc hr |>.trans h
end

variable {p}
variable (hp : p.Valid)
include hp
theorem Valid.radial_depth (hc : c.Valid) : Radial 0 <| p.depth c lower j :=
  radial_listen F hp.level j F hp.slope j <| p.radial_channel lower j hc
theorem Valid.line_nonneg (hr : OVal r) : Z p.line j r :=
  add_nonneg F hp.level j <| div_nonneg F hp.slope j hr.le
theorem Valid.listen_other {«k» } : «k» ≠ j → OVal r → listen F p.level «k» F p.slope «k»
    W p.channel c true j r = 0 :=
  by
  intro hne hr
  apply listen_eq_zero.mpr
  unfold channel
  split
  rename_i h; exact h rfl «k» hne
  exact hp.line_nonneg «k» hr
end Port
end OAI.NumberTheory.Beal.Sensor

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
/-- A tap at a vertical site, without masks or cost adjustments. -/
structure BareTap («X» : Type) where
  Y : Type
  f : «X» → Y
  h : ℝ

abbrev TapList «X» := Multiset <| BareTap «X»

namespace TapList
variable {«X» Y}
def ask (f : «X» → Y) (h : ℝ) : TapList «X» := {.«mk» Y f h}
def scale (g : ℝ) : TapList «X» →+ TapList «X» :=
  Multiset.mapAddMonoidHom ν t { t with h := g * t.h }
@[simp] theorem scale_ask g (f : «X» → Y) h :
    (ask f h).scale g = ask f M g h := by simp [ask, scale]

@[elab_as_elim]
theorem induct {«P» : TapList «X» → Prop} t (zero : «P» 0)
    (ask : ∀ {Y } (f : «X» → Y) h, «P» <| ask f h)
    (add : R s t «P» s → «P» t → «P» B s t) : «P» t := by
  induction t using Multiset.induction_on with
  | empty => assumption
  | cons b t ih => exact add _ _ Res ask ih
end TapList

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure Mux K [Field K] {«X» } (A : Env «X») («J» D : Type) (N : ℕ) where
  off : «J» → ℝ
  off_pos : Q s OVal off s
  tap : «J» → TapList «X»
  win : D → Win K A
  base : D → Band
  start : D → ℝ
  start_gt : Q i N < start i
  page : D → Fin N → «J»
  page_off : R i j off G page i j = start i - j.val
  top : D → Fin N → ℝ

namespace Mux
variable {K} [Field K] {«X»} {A : Env «X»} {«J» D N}
  («P» : Mux K A «J» D N)

section
variable (i : D)
/-- Band for the given slot. -/
def band (j : Fin N)  := Sensor.bandAt F P.base i j.val

/-- Fee factor for a sensor. -/
def weight := (P.win i).cut.I.mass / V P.base i lo
end

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def scale (g d : ℝ) (hd : 0 < d)  :=
  { «P» with
    tap := fun s => P.tap s |>.scale g
    base := fun i => P.base i |>.scale d hd
    top := fun i j => g * P.top i j }

variable (g d : ℝ) (hd : OVal d)
@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale s : (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale i : (P.scale g d hd).base i = V P.base i scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale i j : (P.scale g d hd).top i j = g * P.top i j := rfl
