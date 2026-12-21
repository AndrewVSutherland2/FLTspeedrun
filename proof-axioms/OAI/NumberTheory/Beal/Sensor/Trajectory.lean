module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.Arithmetic

/-!
# Limiting regions for noise

 The parameters ensure that the
`lead` (leading coefficient of the noise lines) is minimized in slot
`j` on the corresponding band, with the terminal slot taking the tail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open MeasureTheory Profile Set Filter Topology

section

variable (B : Band)

/-- Slope per unit large step. -/
def rate (n : ℕ) : ℝ := (bandAt B n).lo / (1 - ratio B)

/-- Varying part of the leading coefficient of the costs. -/
def lead (n : ℕ) (r : ℝ) : ℝ := rate B n / r - n

theorem rate_pos (n : ℕ) : 0 < rate B n := div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _))

theorem lo_succ (n : ℕ) : (bandAt B (n+1)).lo = (bandAt B n).hi := by
  rw [bandAt_lo, bandAt_hi, pow_succ, div_mul_eq_div_div_swap]
  rw [show B.lo / ratio B = B.hi by
    rw [ratio, div_div_eq_mul_div, mul_div_cancel_left₀ _ B.pos.ne']]

theorem lo_mono : Monotone (fun n => (bandAt B n).lo) :=
  monotone_nat_of_le_succ fun n => (bandAt B n).lt.le.trans_eq (lo_succ ..).symm

theorem lo_base (n : ℕ) : B.lo ≤ (bandAt B n).lo := by simpa using lo_mono B (Nat.zero_le n)

theorem lead_succ (n : ℕ) (r : ℝ) : lead B (n+1) r - lead B n r = (bandAt B n).hi / r - 1 := by
  have h : (bandAt B n).lo = ratio B * (bandAt B n).hi :=
    (div_eq_iff (bandAt B n).hi_pos.ne').mp (ratio_bandAt B n)
  have : 0 < 1 - ratio B := sub_pos.mpr (ratio_lt _)
  have e : rate B (n+1) = rate B n + (bandAt B n).hi := by
    rw [rate, lo_succ, rate, h]
    rw [← sub_eq_iff_eq_add', ← sub_div, ← one_sub_mul, mul_div_cancel_left₀ _ this.ne']
  rw [lead, lead, e, add_div, Nat.cast_succ, add_sub_add_comm, add_sub_cancel_left]

variable {N : ℕ}

/-- Region of activity (up to endpoints). -/
def region (j : Fin (N+1)) : Set ℝ :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else (bandAt B j.val : Set ℝ)

variable {B}

theorem mem_region {j : Fin (N+1)} {r : ℝ} :
    r ∈ region B j ↔
      (bandAt B j.val).lo ≤ r ∧ (j ≠ Fin.last N → r < (bandAt B j.val).hi) := by
  by_cases h : j = Fin.last N <;> simp [region, h, Band.mem_iff]

theorem region_subset (B : Band) (j : Fin (N+1)) :
    region B j ⊆ Ici B.lo := fun _ h => (lo_base ..).trans (mem_region.mp h).1

theorem region_unique {j k : Fin (N+1)} {r : ℝ}
    (hj : r ∈ region B j) (hk : r ∈ region B k) : j = k := by
  wlog h : j ≤ k
  · exact (this hk hj (le_of_not_ge h)).symm
  by_contra hne
  have hlt : j < k := lt_of_le_of_ne h hne
  have hj' := (mem_region.mp hj).2 (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))
  rw [← lo_succ] at hj'
  exact (not_lt_of_ge ((lo_mono B (Nat.succ_le_iff.mpr hlt)).trans (mem_region.mp hk).1)) hj'

private theorem mem_region_of_min {r : ℝ} (hr : B.lo < r) (he : ∀ n, r ≠ (bandAt B n).hi)
    {j : Fin (N+1)} (hj : ∀ k : Fin (N+1), lead B j.val r ≤ lead B k.val r) : r ∈ region B j := by
  have hp := B.pos.trans hr
  rw [mem_region]
  constructor
  · cases j using Fin.cases with
    | zero => simpa using hr.le
    | succ j =>
      rw [Fin.val_succ, lo_succ, ← div_le_one hp, ← sub_nonpos, ← lead_succ]
      exact sub_nonpos.mpr (hj j.castSucc)
  · intro h
    refine lt_of_le_of_ne ?_ (he _)
    cases j using Fin.lastCases with
    | last => exact False.elim (h rfl)
    | cast j => simpa [← one_le_div hp, ← sub_nonneg, ← lead_succ] using sub_nonneg.mpr (hj j.succ)

variable (B)

structure Winner (j : Fin (N+1)) (r : ℝ) : Prop where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin (N+1)} : k ≠ j → lead B j.val r < lead B k.val r

theorem ae_winner (N : ℕ) : ∀ᵐ r ∂logHaar, r < B.lo ∨ ∃ j : Fin (N+1), Winner B j r := by
  have h (x : ℝ) : ∀ᵐ r ∂logHaar, r ≠ x := Measure.ae_ne logHaar _
  filter_upwards [h B.lo, ae_all_iff.mpr (fun n => h (bandAt B n).hi)] with r hr he
  rcases hr.lt_or_gt with hr|hr
  · exact .inl hr
  · obtain ⟨j,hj⟩ := Finite.exists_min (fun j : Fin (N+1) => lead B j.val r)
    have hj' := mem_region_of_min hr he hj
    refine .inr ⟨j, hr, hj', fun {k} hk => ?_⟩
    exact lt_of_not_ge fun h => hk <| region_unique
      (mem_region_of_min hr he fun _ => h.trans (hj _)) hj'

theorem integral_region_inv (j : Fin (N+1)) :
    ∫ r in region B j, r⁻¹ ∂logHaar = prob B j / B.lo := by
  unfold prob region
  split
  · rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      logHaar_integral_Ioi_inv (bandAt _ _).pos, bandAt_lo, inv_div, mul_one]
  · rw [Band.integral_inv, Band.width, ← lo_succ, one_div, one_div,
      bandAt_lo, bandAt_lo, inv_div, inv_div, pow_succ]
    rw [← sub_div, mul_one_sub]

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
  large : (N : ℝ) ≤ off
  top : Fin (N+1) → ℝ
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

theorem eventually_step {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ T in atTop, b ≤ a * (z.h*T) :=
  ((tendsto_id.const_mul_atTop z.pos).const_mul_atTop ha).eventually
    (eventually_ge_atTop b)

private theorem eventually_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, 0 ≤ a * (z.h*T) + b :=
  (z.eventually_step ha (-b)).mono fun _ h => neg_le_iff_add_nonneg.mp h

private theorem eventually_affine {a a' : ℝ} (ha : a < a') (b b' : ℝ) :
    ∀ᶠ T in atTop, a * (z.h*T) + b ≤ a' * (z.h*T) + b' := by
  filter_upwards [z.eventually_step (sub_pos.mpr ha) (b-b')] with T h
  rw [sub_mul, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, add_comm b] at h
  exact h

private theorem eventually_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ T in atTop, b * (z.h*T) + c ≤ a * (z.h*T^2) := by
  filter_upwards [z.eventually_step one_pos (max c 0),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (b+1))] with T h h'
  change b + 1 ≤ a * T at h'
  rw [one_mul, max_le_iff] at h
  have hm := mul_le_mul_of_nonneg_right h' h.2
  rw [add_mul, one_mul, mul_assoc a, mul_left_comm T, ← sq] at hm
  exact (add_le_add le_rfl h.1).trans hm

theorem eventually_curve (γ : Fin (N+1) → ℝ) : ∀ᶠ T in atTop, (z.curve γ T).Valid := by
  have hl : ∀ᶠ T in atTop, ∀ j, 0 ≤ (z.curve γ T).level j := by
    refine eventually_all.mpr fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      filter_upwards [eventually_ge_atTop 0] with T hT
      simpa only [curve, Fin.val_last, z.last, add_zero] using
        mul_nonneg (sub_nonneg.mpr z.large) (mul_nonneg z.pos.le hT)
    | cast j =>
      exact z.eventually_nonneg (sub_pos.mpr ((Nat.cast_lt.mpr j.isLt).trans_le z.large)) _
  filter_upwards [eventually_gt_atTop 0, hl,
    eventually_all.mpr (fun j => z.eventually_nonneg (rate_pos z.B j.val) (γ j))]
    with T h hl hs
  exact ⟨mul_pos (mul_pos z.pos (pow_pos h _)) z.B.pos, hl, hs⟩

theorem eventually_port {d : ℝ} (hd : z.off ≤ d) (σ : Fin N → ℝ) :
    ∀ᶠ T in atTop, (z.port d σ T).Valid := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun j => z.eventually_nonneg (rate_pos z.B j.val) (σ j))]
    with T h hs
  refine ⟨fun j => ?_, hs⟩
  exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr j.isLt.le).trans (z.large.trans hd)))
    (mul_nonneg z.pos.le h)

variable (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ)

theorem curve_line (T : ℝ) (j : Fin (N+1)) (r : ℝ) :
    (z.curve γ T).line j r =
      (z.off + lead z.B j.val r) * (z.h*T) + (z.top j + γ j / r) := by
  simp only [curve, Curve.line, lead]
  rw [add_div, add_add_add_comm, mul_div_right_comm, ← add_mul, ← add_sub_assoc,
    sub_add_eq_add_sub]

theorem port_line (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.port d σ T).line j r =
      (d + lead z.B j.val r) * (z.h*T) + σ j / r := by
  simp only [port, Port.line, lead]
  rw [add_div, ← add_assoc, mul_div_right_comm, ← add_mul, ← add_sub_assoc, sub_add_eq_add_sub]

theorem line_gap (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.curve γ T).line j.castSucc r - (z.port d σ T).line j r =
      (z.top j.castSucc + (γ j.castSucc - σ j) / r) - (d - z.off) * (z.h*T) := by
  rw [curve_line, port_line, Fin.val_castSucc, add_sub_add_comm, ← sub_mul,
    add_sub_add_right_eq_sub, ← neg_sub d, neg_mul, neg_add_eq_sub, sub_div, add_sub_assoc]

theorem full (T r : ℝ) : (z.curve γ T).full r = max 0 ((1 - z.B.lo / r) * (z.h*T^2)) := by
  simp only [curve, Curve.full]
  rw [sub_mul, one_mul, ← mul_div_right_comm, mul_comm z.B.lo]

variable {r : ℝ}

theorem cap_zero {T : ℝ} (hc : (z.curve γ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r = 0 := by
  refine ((Curve.cap_le_full ..).trans ?_).antisymm (hc.radial_cap.le hr)
  rw [full]
  exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hr).mpr hb)) (mul_nonneg z.pos.le (sq_nonneg T)))

theorem eventually_cap {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).cap r = (z.curve γ T).line j r := by
  have hl : ∀ᶠ T in atTop, ∀ k, (z.curve γ T).line j r ≤ (z.curve γ T).line k r := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = j
    · subst k; exact Eventually.of_forall fun _ => le_rfl
    · simpa only [curve_line] using z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  have hu : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.curve γ T).full r := by
    simp_rw [curve_line, full]
    have : 0 < 1 - z.B.lo / r := sub_pos.mpr ((div_lt_one (z.B.pos.trans hj.gt)).mpr hj.gt)
    exact (z.eventually_quadratic this _ _).mono fun _ h => h.trans (le_max_right ..)
  filter_upwards [hl, hu] with T hl hu
  exact le_antisymm (Curve.cap_le_line ..) (le_min hu (Curve.le_lid _ hl))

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

private theorem div_bound {r : ℝ} (hb : z.B.lo ≤ r) (x : ℝ) : x / r ≤ |x| / z.B.lo :=
  div_le_div₀ (abs_nonneg _) (le_abs_self _) z.B.pos hb

private theorem cheap {r T d : ℝ} (hc : (z.curve γ T).Valid)
    (hp : (z.port d σ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r ≤ (z.port d σ T).line j r :=
  (z.cap_zero γ hc hr hb).trans_le (hp.line_nonneg j hr)

theorem eventually_exterior {d : ℝ} (hd : z.off < d) :
    ∀ᶠ T in atTop, ∀ r, 0 < r → (z.curve γ T).cap r ≤ (z.port d σ T).line j r := by
  filter_upwards [z.eventually_curve γ, z.eventually_port hd.le σ,
    z.eventually_step (sub_pos.mpr hd)
      (z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo)]
    with T hc hp h r hr
  rcases le_total r z.B.lo with hb|hb
  · exact z.cheap γ σ j hc hp hr hb
  · refine ((z.curve γ T).cap_le_line r j.castSucc).trans ?_
    rw [← sub_nonpos, z.line_gap]
    exact sub_nonpos.mpr ((add_le_add le_rfl (z.div_bound hb _)).trans h)

/-- Depth on the designated piece. -/
abbrev sent (T : ℝ) : ℝ → ℝ := (z.port z.off σ T).depth (z.curve γ T) lower j

/-- Target depth there. -/
abbrev target : ℝ → ℝ := (bandAt z.B j.val).lid 0 (z.top j.castSucc) (γ j.castSucc - σ j)

private theorem ae_sent_eq :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, z.sent γ σ lower j T r = z.target γ σ j r := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  unfold sent target
  rcases he with he|⟨k,hk⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
    rw [Port.depth_zero _ _ _ hc hr (z.cheap γ σ j hc hp hr he.le), Band.lid_of_notMem]
    exact fun hj => he.not_ge ((lo_base ..).trans hj.1)
  · filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, z.eventually_other γ σ hk]
      with T hc he ho
    by_cases e : j.castSucc = k
    · subst k
      have hb := hk.mem
      simp [region] at hb
      rw [Band.lid_of_mem _ _ _ _ hb]
      show max 0 (_ - (z.port z.off σ T).line j r) = _
      rw [Port.channel_eq_cap _ _ _ _
          (fun k h => ho k (Fin.castSucc_injective _ |>.ne h)),
        he, z.line_gap, sub_self, zero_mul, sub_zero]
    · rw [Port.depth_zero _ _ _ hc hr (ho j e), Band.lid_of_notMem]
      exact fun hj => e (region_unique (by simpa [region] using hj) hk.mem)

/-- Compact tail cutoff. -/
private theorem eventually_tail :
    ∀ᶠ T in atTop, ∀ r, z.B.lo ≤ r → 2 * (bandAt z.B j.val).hi ≤ r →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line j r := by
  filter_upwards [eventually_ge_atTop 0,
    z.eventually_step (half_pos zero_lt_one)
      (z.top j.succ + |γ j.succ - σ j| / z.B.lo)]
    with T hT h r hb hr
  refine ((z.curve γ T).cap_le_line r j.succ).trans ?_
  rw [curve_line, port_line]
  -- Past twice the upper endpoint, the next lead is cheaper by at least half a step.
  have hdiv : (bandAt z.B j.val).hi / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (z.B.pos.trans_le hb) zero_lt_two, one_mul, mul_comm]
    exact hr
  have hgap : lead z.B j.succ.val r + 1 / 2 ≤ lead z.B j.val r := by
    rw [← sub_nonpos, add_sub_right_comm, Fin.val_succ, lead_succ,
      sub_add_eq_add_sub, sub_nonpos]
    exact (add_le_add hdiv le_rfl).trans_eq (add_halves _)
  have hshift : z.top j.succ + γ j.succ / r ≤ (1/2) * (z.h*T) + σ j / r := by
    rw [← sub_le_iff_le_add, add_sub_assoc, ← sub_div]
    exact (add_le_add le_rfl (z.div_bound hb _)).trans h
  refine (add_le_add le_rfl hshift).trans ?_
  rw [← add_assoc, ← add_mul, add_assoc z.off]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hgap) (mul_nonneg z.pos.le hT)) le_rfl

private theorem eventually_bounded :
    ∃ f : ℝ → ℝ, Window 0 f ∧ ∀ᶠ T in atTop,
      Radial 0 (z.sent γ σ lower j T) ∧
      ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let K := z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo
  let s := Icc z.B.lo (2 * (bandAt z.B j.val).hi)
  have hs : IsBand s := isBand_Icc z.B.pos _
  refine ⟨_, hs.window_rise 0 K, ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, z.eventually_tail γ σ j]
    with T hc hp ht
  refine ⟨hp.radial_depth _ _ hc, fun r hr => ?_⟩
  by_cases h : r ∈ s
  · rw [rise_of_mem _ _ h]
    refine (Port.depth_le _ _ _ hc hr).trans <| max_le_max_left _ <|
      (sub_le_sub_right ((z.curve γ T).cap_le_line r j.castSucc) _).trans ?_
    rw [line_gap, sub_self, zero_mul, sub_zero]
    exact add_le_add le_rfl (z.div_bound h.1 _)
  · rw [rise_of_notMem _ _ h]
    refine le_of_eq (Port.depth_zero _ _ _ hc hr ?_)
    rcases le_total r z.B.lo with hb|hb
    · exact z.cheap γ σ j hc hp hr hb
    · exact ht r hb (le_of_not_ge (fun hr => h ⟨hb,hr⟩))

theorem eventually_window : ∀ᶠ T in atTop, Window 0 (z.sent γ σ lower j T) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  filter_upwards [h] with T hT
  exact hf.of_le hT.1.measurable (fun _ hr => hT.1.le hr) hT.2

theorem tends_sent :
    Tendsto (fun T => ∫ r, |z.sent γ σ lower j T r - z.target γ σ j r| ∂logHaar)
      atTop (𝓝 0) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  have ht : Window 0 (z.target γ σ j) := Band.window_lid ..
  rw [← integral_zero ℝ ℝ (μ := logHaar)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => max (f r) (z.target γ σ j r)) ?_ ?_ ?_ ?_
  · filter_upwards [h] with T hT
    exact (hT.1.measurable.sub ht.measurable).norm.aestronglyMeasurable
  · filter_upwards [h] with T hT
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (ht.le hr)).trans ((hT.2 r hr).trans (le_max_left ..)),
      (sub_le_self _ (hT.1.le hr)).trans (le_max_right ..)⟩
  · simpa only [sub_zero] using (hf.sup ht).logIntegrable
  · filter_upwards [z.ae_sent_eq γ σ lower j] with r hr
    exact tendsto_const_nhds.congr' (hr.mono fun _ hT => by simp [hT])

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

/-- Reduction of the residual when we turn on the slope perturbation. -/
def reduction (T r : ℝ) : ℝ := (z.curve 0 T).resid r - (z.curve γ T).resid r

theorem reduction_eq (T r : ℝ) : z.reduction γ T r = (z.curve γ T).cap r - (z.curve 0 T).cap r := by
  simp_all [reduction, Curve.resid, full]

theorem line_shift (T r : ℝ) (j : Fin (N+1)) :
    (z.curve γ T).line j r - (z.curve 0 T).line j r = γ j / r := by
  rw [curve_line, curve_line, Pi.zero_apply, zero_div]
  rw [add_zero, add_sub_add_left_eq_sub, add_sub_cancel_left]

private theorem reduction_le {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |z.reduction γ T r| ≤ K / r := by
  rw [reduction_eq, Curve.cap, Curve.cap, full, full]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have h (j : Fin (N+1)) : |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ K / r := by
    simpa only [line_shift, abs_div, abs_of_pos hr] using div_le_div_of_nonneg_right (hK j) hr.le
  rw [abs_sub_le_iff]
  constructor
  · rw [(z.curve 0 T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).1)
  · rw [(z.curve γ T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).2)

theorem integrable_reduction {T : ℝ} (h₀ : (z.curve 0 T).Valid) (h : (z.curve γ T).Valid) :
    Integrable (z.reduction γ T) logHaar := by
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  exact h₀.radial_resid.logIntegrable_sub h.radial_resid _ (fun _ => z.reduction_le γ hj T)

private def limiting (r : ℝ) : ℝ := ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r

private theorem ae_limit :
    ∀ᵐ r ∂logHaar, Tendsto (fun T => z.reduction γ T r) atTop (𝓝 (z.limiting γ r)) := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  refine tendsto_const_nhds.congr' ?_
  rcases he with he|⟨j,hj⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    rw [reduction_eq, z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le, sub_zero]
    exact Finset.sum_eq_zero (fun _ _ => indicator_of_notMem
      (fun hk => he.not_ge (region_subset _ _ hk)) _)
  · filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
    rw [reduction_eq, h, h₀, line_shift,
      limiting, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [indicator_of_mem hj.mem, div_eq_mul_inv]
    · exact fun k _ hk => indicator_of_notMem (fun hm => hk (region_unique hm hj.mem)) _

theorem tends_reduction :
    Tendsto (fun T => ∫ r, z.reduction γ T r ∂logHaar) atTop
      (𝓝 ((∑ j, prob z.B j * γ j) / z.B.lo)) := by
  suffices he : ∫ r, z.limiting γ r ∂logHaar = (∑ j, prob z.B j * γ j) / z.B.lo by
    rw [← he]
    obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
    refine tendsto_integral_filter_of_dominated_convergence
      ((Ici z.B.lo).indicator (fun r => |γ j| * r⁻¹))
      (Eventually.of_forall fun T => ((Curve.measurable_resid _).sub
        (Curve.measurable_resid _)).aestronglyMeasurable)
      ?_ ?_ (z.ae_limit γ)
    · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
      filter_upwards [logHaar_ae_pos] with r hr
      by_cases hb : r ∈ Ici z.B.lo
      · rw [indicator_of_mem hb, Real.norm_eq_abs, ← div_eq_mul_inv]
        exact z.reduction_le γ hj T hr
      · have hlt : r < z.B.lo := lt_of_not_ge hb
        rw [indicator_of_notMem hb, reduction_eq, z.cap_zero γ h hr hlt.le,
          z.cap_zero 0 h₀ hr hlt.le, sub_zero, norm_zero]
    · exact (integrable_indicator_iff measurableSet_Ici).mpr
        ((logHaar_integrableOn_Ici_inv z.B.pos).const_mul _)
  have hm (j : Fin (N+1)) : MeasurableSet (region z.B j) := by
    unfold region
    split
    · exact measurableSet_Ici
    · exact Band.measurableSet _
  unfold limiting
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (hm _), integral_const_mul, integral_region_inv]
    rw [← mul_div_assoc, mul_comm]
  · intro j _
    exact (integrable_indicator_iff (hm _)).mpr
      (((logHaar_integrableOn_Ici_inv z.B.pos).mono_set (region_subset ..)).const_mul _)

end Trajectory

end OAI.NumberTheory.Beal.Sensor
