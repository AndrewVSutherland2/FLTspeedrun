-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing

/-!
# Limiting regions for noise

 The parameters ensure that the
`lead` (leading coefficient of the noise lines) is minimized in slot
`j` on the corresponding band, with the terminal slot taking the tail.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open MeasureTheory Profile Set Filter Topology
section
variable (B : Band)
/-- Slope per unit large step. -/
def rate (n : ℕ)  := (bandAt B n).lo / (1 - ratio B)

/-- Varying part of the leading coefficient of the costs. -/
def lead (n : ℕ) (r : ℝ)  := rate B n / r - n
theorem rate_pos n : 0 < rate B n := div_pos (bandAt ..).pos <| sub_pos.mpr <| ratio_lt _
theorem lo_succ n : (bandAt B <| n+1).lo = (bandAt B n).hi := by
  rw [bandAt_lo, bandAt_hi, pow_succ, div_mul_eq_div_div_swap, show B.lo / ratio B = B.hi by
    unfold ratio; field_simp [B.pos.ne']]

theorem lo_mono : Monotone fun n => (bandAt B n).lo :=
  monotone_nat_of_le_succ fun n => (bandAt ..).lt.le.trans_eq (lo_succ ..).symm
theorem lo_base n : B.lo ≤ (bandAt B n).lo := by simpa using lo_mono B <| Nat.zero_le n
theorem lead_succ n r : lead B (n+1) r - lead B n r = (bandAt B n).hi / r - 1 := by
  have : 0 < 1 - ratio B := sub_pos.mpr <| ratio_lt _
  have e : rate B (n+1) = rate B n + (bandAt B n).hi
  rw [rate, lo_succ, rate, (div_eq_iff (bandAt ..).hi_pos.ne').mp <| ratio_bandAt ..]
  field_simp
  ring
  grind [lead, add_div]

variable {N : ℕ}
/-- Region of activity (up to endpoints). -/
def region j  :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else bandAt B j.val

variable {B}
theorem mem_region {j } {r } :
    r ∈ region B j ↔
      (bandAt B j.val).lo ≤ r ∧ (j ≠ Fin.last N → r < (bandAt B j.val).hi) := by
  by_cases h : j = Fin.last N <;> simp [region, h, Band.mem_iff]

theorem region_subset B (j : Fin <| N+1) :
    region B j ⊆ Ici B.lo := fun _ h => (lo_base ..).trans (mem_region.mp h).1
theorem region_unique {j k : Fin <| N+1} {r }
    (hj : r ∈ region B j) (hk : r ∈ region B k) : j = k := by
  wlog h : j ≤ k
  exact (this hk hj <| le_of_not_ge h).symm
  by_contra hne
  have hlt  := lt_of_le_of_ne h hne
  have hj' := (mem_region.mp hj).2 <| ne_of_lt <| lt_of_lt_of_le hlt <| Fin.le_last _
  rw [← lo_succ] at hj'
  exact not_lt_of_ge ((lo_mono B <| Nat.succ_le_iff.mpr hlt).trans (mem_region.mp hk).1) hj'

theorem mem_region_of_min {r } (hr : B.lo < r) (he : ∀ n, r ≠ (bandAt B n).hi)
    {j : Fin <| N+1} (hj : ∀ k : Fin <| N+1, lead B j.val r ≤ lead B k.val r) : r ∈ region B j := by
  have hp := B.pos.trans hr
  rw [mem_region]
  constructor
  cases j using Fin.cases with
  | zero => simpa using hr.le
  | succ j =>
    rw [Fin.val_succ, lo_succ, ← div_le_one hp, ← sub_nonpos, ← lead_succ]
    exact sub_nonpos.mpr <| hj j.castSucc
  intro h
  apply lt_of_le_of_ne _ <| he _
  cases j using Fin.lastCases with
  | last => exact False.elim <| h rfl
  | cast j => simpa [← one_le_div hp, lead_succ] using sub_nonneg.mpr <| hj j.succ

variable (B)
structure Winner j r  where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin <| N+1} : k ≠ j → lead B j.val r < lead B k.val r

theorem ae_winner N : ∀ᵐ r ∂logHaar, r < B.lo ∨ ∃ j : Fin <| N+1, Winner B j r := by
  have h x : ∀ᵐ r ∂logHaar, r ≠ x
  simp [ae_iff]
  filter_upwards [h B.lo, ae_all_iff.mpr fun n => h (bandAt B n).hi] with r hr he
  rcases hr.lt_or_gt with hr|hr
  exact .inl hr
  obtain ⟨j,hj⟩ := Finite.exists_min fun j : Fin <| N+1 => lead ..
  have hj' := mem_region_of_min hr he hj
  refine .inr ⟨j, hr, hj', fun {k} hk => ?_⟩
  exact lt_of_not_ge fun h => hk <| region_unique
    (mem_region_of_min hr he fun _ => h.trans <| hj _) hj'

theorem integral_region_inv (j : Fin <| N+1) :
    ∫ r in region B j, r⁻¹ ∂logHaar = prob B j / B.lo := by
  unfold prob region
  split
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    logHaar_integral_Ioi_inv (bandAt ..).pos, bandAt_lo, inv_div, mul_one]
  rw [Band.integral_inv, Band.width, ← lo_succ, one_div, one_div,
    bandAt_lo, bandAt_lo, inv_div, inv_div]
  ring
end

/-!
# Sensor parameters as spacing grows

 Here we give analytic facts for the
profiles of one sensor piece (cf. the `Curve` and `Port` records),
parametrized along a trajectory over `T → ∞`.
-/

/-- Parameters held fixed along a trajectory. -/
structure Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : N ≤ off
  top : Fin _ → ℝ
  last : top (Fin.last N) = 0

namespace Trajectory
variable {N : ℕ} (z : Trajectory N)
/-- Noise curve on one sector piece. -/
def curve (γ : Fin (N+1) → ℝ) (T : ℝ) : Curve N where
  H := z.h*T^2
  Q := z.h*T^2 * z.B.lo
  level j := (z.off - j.val) * (z.h*T) + z.top j
  slope j := rate z.B j.val * (z.h*T) + γ j

/-- Signal parameters (common across pieces). -/
def port (d : ℝ) (σ : Fin N → ℝ) (T : ℝ) : Port N where
  level j := (d - j.val) * (z.h*T)
  slope j := rate z.B j.val * (z.h*T) + σ j

theorem eventually_step {a } (ha : 0 < a) b : ∀ᶠ T in atTop, b ≤ a * (z.h*T) :=
  ((tendsto_id.const_mul_atTop z.pos).const_mul_atTop ha).eventually
    <| eventually_ge_atTop b

theorem eventually_nonneg {a } (ha : 0 < a) b :
    ∀ᶠ T in atTop, 0 ≤ a * (z.h*T) + b := (z.eventually_step ha <| -b).mono fun _ h => by linarith
theorem eventually_affine {a a' } (ha : a < a') b b' :
    ∀ᶠ T in atTop, a * (z.h*T) + b ≤ a' * (z.h*T) + b' := by
  filter_upwards [z.eventually_step (sub_pos.mpr ha) <| b-b'] with T h
  linarith

theorem eventually_quadratic {a } (ha : 0 < a) b c :
    ∀ᶠ T in atTop, b * (z.h*T) + c ≤ a * (z.h*T^2) := by
  filter_upwards [z.eventually_step one_pos <| max c 0,
    (tendsto_id.const_mul_atTop ha).eventually <| eventually_ge_atTop _] with T h h'
  change b + 1 ≤ a * T at h'
  simp at h
  linarith [mul_le_mul_of_nonneg_right h' h.2]

theorem eventually_curve γ : ∀ᶠ T in atTop, (z.curve γ T).Valid := by
  have hl : ∀ᶠ T in atTop, ∀ j, 0 ≤ (z.curve γ T).level j
  apply eventually_all.mpr
  intro j
  cases j using Fin.lastCases with
  | last =>
    filter_upwards [eventually_ge_atTop 0] with T hT
    simpa only [curve, Fin.val_last, z.last, add_zero] using
      mul_nonneg (sub_nonneg.mpr z.large) <| mul_nonneg z.pos.le hT
  | cast j =>
    exact z.eventually_nonneg (sub_pos.mpr <| (Nat.cast_lt.mpr j.isLt).trans_le z.large) _
  filter_upwards [eventually_gt_atTop 0, hl,
    eventually_all.mpr fun j => z.eventually_nonneg (rate_pos ..) <| γ j]
    with T h hl hs
  use mul_pos (mul_pos z.pos <| pow_pos h _) z.B.pos, hl, hs

theorem eventually_port {d } (hd : z.off ≤ d) σ :
    ∀ᶠ T in atTop, (z.port d σ T).Valid := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr fun j => z.eventually_nonneg (rate_pos ..) <| σ j]
    with T h hs
  refine ⟨fun j => ?_, hs⟩
  exact mul_nonneg (sub_nonneg.mpr <| (Nat.cast_le.mpr j.isLt.le).trans <| z.large.trans hd)
    <| mul_nonneg z.pos.le h

variable (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ)
theorem curve_line T j r :
    (z.curve γ T).line j r =
      (z.off + lead z.B j.val r) * (z.h*T) + (z.top j + γ j / r) := by
  simp  [curve, Curve.line, lead]
  ring

theorem port_line d T j r :
    (z.port d σ T).line j r =
      (d + lead z.B j.val r) * (z.h*T) + σ j / r := by
  simp  [port, Port.line, lead]
  ring

theorem line_gap d T j r :
    (z.curve γ T).line j.castSucc r - (z.port d σ T).line j r =
      z.top j.castSucc + (γ j.castSucc - σ j) / r - (d - z.off) * (z.h*T) := by
  grind [curve_line, port_line, Fin.val_castSucc]

theorem full T r : (z.curve γ T).full r = max 0 ((1 - z.B.lo / r) * (z.h*T^2)) := by
  grind [curve, Curve.full]

variable {r : ℝ}
theorem cap_zero {T } (hc : (z.curve γ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r = 0 := by
  refine ((Curve.cap_le_full ..).trans ?_).antisymm <| hc.radial_cap.le hr
  rw [full]
  exact max_le le_rfl <| mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr <| (one_le_div hr).mpr hb) <| mul_nonneg z.pos.le <| sq_nonneg T

theorem eventually_cap {j } (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).cap r = (z.curve γ T).line j r := by
  have hl : ∀ᶠ T in atTop, ∀ k, (z.curve γ T).line j r ≤ (z.curve γ T).line k r
  apply eventually_all.mpr
  intro k
  by_cases hk : k = j
  subst k; exact Eventually.of_forall fun _ => le_rfl
  simpa only [curve_line] using z.eventually_affine (add_lt_add_right (hj.lt hk) _) ..
  have hu : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.curve γ T).full r
  simp_rw [curve_line, full]
  exact (z.eventually_quadratic (sub_pos.mpr <| (div_lt_one <| z.B.pos.trans hj.gt).mpr hj.gt)
    ..).mono fun _ h => h.trans <| le_max_right ..
  filter_upwards [hl, hu] with T hl hu
  exact le_antisymm (Curve.cap_le_line ..) <| le_min hu <| Curve.le_lid _ hl

theorem eventually_other {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, ∀ k : Fin N, k.castSucc ≠ j →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line k r := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun hk => ?_
  have hl : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.port z.off σ T).line k r := by
    simpa [curve_line, port_line] using z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  exact hl.mono fun _ h => (Curve.cap_le_line ..).trans h

/-!
# Signal depths converge on the designated piece

 The noise channels lead precisely to the
target windows in the limit. On exterior pieces the channels require no
signal depth.
-/

variable (lower : Bool) (j : Fin N)
theorem div_bound {r } (hb : z.B.lo ≤ r) x : x / r ≤ |x| / z.B.lo :=
  div_le_div₀ (abs_nonneg _) (le_abs_self _) z.B.pos hb
theorem cheap {r T d } (hc : (z.curve γ T).Valid)
    (hp : (z.port d σ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r ≤ (z.port d σ T).line j r :=
  (z.cap_zero γ hc hr hb).trans_le <| hp.line_nonneg j hr

theorem eventually_exterior {d } (hd : z.off < d) :
    ∀ᶠ T in atTop, ∀ r, 0 < r → (z.curve γ T).cap r ≤ (z.port d σ T).line j r := by
  filter_upwards [z.eventually_curve γ, z.eventually_port hd.le σ,
    z.eventually_step (sub_pos.mpr hd)
      _]
    with T hc hp h r hr
  rcases le_total r z.B.lo with hb|hb
  exact z.cheap γ σ j hc hp hr hb
  apply ((z.curve ..).cap_le_line ..).trans
  rw [← sub_nonpos, z.line_gap]
  exact sub_nonpos.mpr <| (add_le_add le_rfl <| z.div_bound hb _).trans h

/-- Depth on the designated piece. -/
abbrev sent (T : ℝ)  := (z.port z.off σ T).depth (z.curve γ T) lower j

/-- Target depth there. -/
abbrev target : ℝ → ℝ := (bandAt z.B j.val).lid 0 (z.top j.castSucc) <| γ j.castSucc - σ j
theorem ae_sent_eq :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, z.sent γ σ lower j T r = z.target γ σ j r := by
  filter_upwards [logHaar_ae_pos, ae_winner ..] with r hr he
  unfold sent target
  rcases he with he|⟨k,hk⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
  rw [Port.depth_zero _ _ _ hc hr <| z.cheap γ σ j hc hp hr he.le, Band.lid_of_notMem]
  exact fun hj => he.not_ge <| (lo_base ..).trans hj.1
  filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, z.eventually_other γ σ hk]
    with T hc he ho
  by_cases e : j.castSucc = k
  subst k
  have hb := hk.mem
  simp [region] at hb
  rw [Band.lid_of_mem _ _ _ _ hb]
  show max 0 (_ - (z.port ..).line ..) = _
  rw [Port.channel_eq_cap _ _ _ _
      fun k h => ho k <| Fin.castSucc_injective _ |>.ne h,
    he, z.line_gap, sub_self, zero_mul, sub_zero]
  rw [Port.depth_zero _ _ _ hc hr <| ho j e, Band.lid_of_notMem]
  exact fun hj => e <| region_unique (by simpa [region] ) hk.mem

/-- Compact tail cutoff. -/
theorem eventually_tail :
    ∀ᶠ T in atTop, ∀ r, z.B.lo ≤ r → 2 * (bandAt z.B j.val).hi ≤ r →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line j r := by
  filter_upwards [eventually_ge_atTop 0,
    z.eventually_step (show 0 < 1/2 by norm_num)
      <| z.top j.succ + |γ j.succ - σ j| / z.B.lo]
    with T hT h r hb hr
  apply ((z.curve ..).cap_le_line ..).trans
  rw [curve_line, port_line]
  have hdiv : (bandAt z.B j.val).hi / r ≤ 1 / 2
  apply (div_le_iff₀ <| z.B.pos.trans_le hb).mpr
  linarith
  have hb' := z.div_bound hb <| γ j.succ - σ j
  rw [sub_div] at hb'
  linarith [mul_le_mul_of_nonneg_right (by
    rw [Fin.val_succ, lead_succ]
    linarith : lead z.B j.succ.val r - lead .. ≤ -1 / 2) <| mul_nonneg z.pos.le hT]

theorem eventually_bounded :
    ∃ f , Window 0 f ∧ ∀ᶠ T in atTop,
      Radial 0 (z.sent γ σ lower j T) ∧
      ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let s := Icc z.B.lo <| 2 * (bandAt z.B j.val).hi
  refine ⟨_, (isBand_Icc z.B.pos _ : IsBand s).window_rise 0 <| z.top j.castSucc + |γ j.castSucc - σ
    j| / z.B.lo, ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, z.eventually_tail ..]
    with T hc hp ht
  use hp.radial_depth _ _ hc
  intro r hr
  by_cases h : r ∈ s
  rw [rise_of_mem _ _ h]
  refine (Port.depth_le _ _ _ hc hr).trans <| max_le_max_left _ <|
    (sub_le_sub_right ((z.curve ..).cap_le_line r j.castSucc) _).trans ?_
  rw [line_gap, sub_self, zero_mul, sub_zero]
  exact add_le_add le_rfl <| z.div_bound h.1 _
  rw [rise_of_notMem _ _ h]
  refine le_of_eq <| Port.depth_zero _ _ _ hc hr ?_
  rcases le_total r z.B.lo with hb|hb
  exact z.cheap γ σ j hc hp hr hb
  exact ht r hb <| le_of_not_ge fun hr => h ⟨hb,hr⟩

theorem eventually_window : ∀ᶠ T in atTop, Window 0 <| z.sent γ σ lower j T := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded ..
  filter_upwards [h] with T hT
  exact hf.of_le hT.1.measurable (fun _ hr => hT.1.le hr) hT.2

theorem tends_sent :
    Tendsto (fun T => ∫ r, |z.sent γ σ lower j T r - z.target γ σ j r| ∂logHaar)
      atTop <| 𝓝 0 := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded ..
  have ht : Window 0 <| z.target γ σ j := Band.window_lid ..
  rw [← integral_zero ..]
  apply tendsto_integral_filter_of_dominated_convergence _
  filter_upwards [h] with T hT
  exact (hT.1.measurable.sub ht.measurable).norm.aestronglyMeasurable
  filter_upwards [h] with T hT
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
  exact ⟨(sub_le_self _ <| ht.le hr).trans <| (hT.2 r hr).trans <| le_max_left ..,
    (sub_le_self _ <| hT.1.le hr).trans <| le_max_right ..⟩
  simpa   using (hf.sup ht).logIntegrable
  filter_upwards [z.ae_sent_eq γ σ lower j] with r hr
  exact tendsto_const_nhds.congr' <| hr.mono fun _ hT => by simp [hT]

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

/-- Reduction of the residual when we turn on the slope perturbation. -/
def reduction (T r : ℝ)  := (z.curve 0 T).resid r - (z.curve γ T).resid r
theorem reduction_eq T r : z.reduction γ T r = (z.curve γ T).cap r - (z.curve 0 T).cap r := by
  simp_all [reduction, Curve.resid, full]

theorem line_shift T r j :
    (z.curve γ T).line j r - (z.curve 0 T).line j r = γ j / r := by
  rw [curve_line, curve_line, Pi.zero_apply, zero_div]
  abel

theorem reduction_le {K } (hK : ∀ j, |γ j| ≤ K) T {r } (hr : 0 < r) :
    |z.reduction γ T r| ≤ K / r := by
  rw [reduction_eq, Curve.cap, Curve.cap, full, full]
  apply (abs_min_sub_min_le_max ..).trans
  simp
  have h j : |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ K / r
  simpa  [line_shift, abs_div, abs_of_pos hr] using div_le_div_of_nonneg_right (hK j) hr.le
  rw [abs_sub_le_iff]
  constructor
  exact (z.curve 0 T).lid_eq r ▸ (sub_le_sub_right (Curve.lid_le_line ..) _).trans
    (abs_sub_le_iff.mp <| h _).1
  exact (z.curve γ T).lid_eq r ▸ (sub_le_sub_right (Curve.lid_le_line ..) _).trans
    (abs_sub_le_iff.mp <| h _).2

theorem integrable_reduction {T } (h₀ : (z.curve 0 T).Valid) (h : (z.curve γ T).Valid) :
    Integrable (z.reduction γ T) logHaar := by
  obtain ⟨j,hj⟩ := Finite.exists_max fun j => |γ j|
  exact h₀.radial_resid.logIntegrable_sub h.radial_resid _ fun _ => z.reduction_le γ hj T

def limiting (r : ℝ)  := ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r
theorem ae_limit :
    ∀ᵐ r ∂logHaar, Tendsto (fun T => z.reduction γ T r) atTop <| 𝓝 <| z.limiting γ r := by
  filter_upwards [logHaar_ae_pos, ae_winner ..] with r hr he
  apply tendsto_const_nhds.congr'
  rcases he with he|⟨j,hj⟩
  filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
  rw [reduction_eq, z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le, sub_zero]
  exact Finset.sum_eq_zero fun _ _ => indicator_of_notMem
    (fun hk => he.not_ge <| region_subset _ _ hk) _
  filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
  rw [reduction_eq, h, h₀, line_shift,
    limiting, Finset.sum_eq_single_of_mem j <| Finset.mem_univ _, indicator_of_mem hj.mem,
      div_eq_mul_inv]
  exact fun k _ hk => indicator_of_notMem (fun hm => hk <| region_unique hm hj.mem) _

theorem tends_reduction :
    Tendsto (fun T => ∫ r, z.reduction γ T r ∂logHaar) atTop
      <| 𝓝 <| (∑ j, prob z.B j * γ j) / z.B.lo := by
  suffices he : ∫ r, z.limiting .. ∂logHaar = (∑ j, prob .. * γ j) / z.B.lo by
    rw [← he]
    obtain ⟨j,hj⟩ := Finite.exists_max fun j => |γ j|
    refine tendsto_integral_filter_of_dominated_convergence
      ((Ici z.B.lo).indicator fun r => |γ j| * r⁻¹)
      (Eventually.of_forall fun T => ((Curve.measurable_resid _).sub
        <| Curve.measurable_resid _).aestronglyMeasurable)
      ?_ ?_ <| z.ae_limit γ
    filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    filter_upwards [logHaar_ae_pos] with r hr
    by_cases hb : r ∈ Ici z.B.lo
    rw [indicator_of_mem hb]
    exact z.reduction_le γ hj T hr
    have hlt : r < z.B.lo := lt_of_not_ge hb
    rw [indicator_of_notMem hb, reduction_eq, z.cap_zero γ h hr hlt.le,
      z.cap_zero 0 h₀ hr hlt.le, sub_zero, norm_zero]
    exact (integrable_indicator_iff measurableSet_Ici).mpr
      <| (logHaar_integrableOn_Ici_inv z.B.pos).const_mul _
  have hm j : MeasurableSet <| region z.B j
  grind [region, measurableSet_Ici, Band.measurableSet]
  unfold limiting
  rw [integral_finsetSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator <| hm _, integral_const_mul, integral_region_inv]
  ring
  intro j _
  exact (integrable_indicator_iff <| hm _).mpr
    <| ((logHaar_integrableOn_Ici_inv z.B.pos).mono_set <| region_subset ..).const_mul _
end Trajectory
end OAI.NumberTheory.Beal.Sensor
