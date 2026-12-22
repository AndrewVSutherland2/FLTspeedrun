module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.NumberTheory.Beal.Bose
import Mathlib.MeasureTheory.Integral.Layercake
import OAI.Arithmetic

public noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

section

variable {F G : ℝ → ℝ} {x : ℝ}

private theorem diff_of_sum (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G)
    (h : Differentiable ℝ (F + G)) : Differentiable ℝ F := by
  intro x
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have dl := (uniqueDiffWithinAt_Iio x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (l.add (hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx))
  have dr := (uniqueDiffWithinAt_Ioi x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (r.add (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx))
  have e : derivWithin F (Iio x) x = derivWithin F (Ioi x) x := by
    -- Both derivative jumps are nonnegative, but their sum vanishes.
    exact ((add_eq_add_iff_eq_and_eq (hF.leftDeriv_le_rightDeriv_of_mem_interior hx)
      (hG.leftDeriv_le_rightDeriv_of_mem_interior hx)).mp (dl.symm.trans dr)).1
  refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp l, ?_⟩)
  rw [e]
  exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp r

/-- Convergence of derivatives by secant squeezing. -/
theorem deriv_limit {Z : Type*} {l : Filter Z} {f : Z → ℝ → ℝ} {d y : Z → ℝ} {a : ℝ}
    (hf : ∀ᶠ i in l, ConvexOn ℝ univ (f i) ∧ HasDerivAt (f i) (d i) (y i)) (hF : HasDerivAt F a x)
    (h : ∀ᶠ t in 𝓝 x, Tendsto (fun i => f i t) l (𝓝 (F t))) (hy : Tendsto y l (𝓝 x))
    (hv : Tendsto (fun i => f i (y i)) l (𝓝 (F x))) : Tendsto d l (𝓝 a) := by
  obtain ⟨L,R⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have slopes : ∀ᶠ t in 𝓝 x, t ≠ x →
      Tendsto (fun i => slope (f i) (y i) t) l (𝓝 (slope F x t)) := by
    filter_upwards [h] with t ht ne
    simp_rw [slope_def_field]
    exact (ht.sub hv).div (tendsto_const_nhds.sub hy) (sub_ne_zero.mpr ne)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t,st,bt,tx⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((L.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (lt_mem_nhds tx), (st tx.ne).eventually (lt_mem_nhds bt)]
      with i hi yi si
    apply si.trans_le
    simpa only [slope_comm] using hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  · intro b hb
    obtain ⟨t,st,tb,xt⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((R.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (gt_mem_nhds xt), (st xt.ne').eventually (gt_mem_nhds tb)]
      with i hi yi si
    exact (hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2).trans_lt si

/-- Regularity of a radial potential (as function of height at score 1). -/
structure Radial (F : ℝ → ℝ) : Prop where
  nonpos {x : ℝ} : x ≤ 0 → F x = 0
  convex : ConvexOn ℝ univ F
  diff : Differentiable ℝ F
  bound {x y : ℝ} : x ≤ y → deriv F (exp y) - deriv F (exp x) ≤ y - x

theorem Radial.mono_deriv (h : Radial F) : Monotone (deriv F) :=
  fun _ _ => h.convex.monotoneOn_deriv (fun x _ => h.diff x) trivial trivial

theorem Radial.cont_deriv (h : Radial F) : Continuous (deriv F) :=
  continuous_iff_continuousAt.mpr fun x =>
    deriv_limit (f := fun _ => F)
      (Eventually.of_forall fun y => ⟨h.convex, (h.diff y).hasDerivAt⟩)
      (h.diff x).hasDerivAt
      (Eventually.of_forall fun _ => tendsto_const_nhds) tendsto_id
      (h.diff x).continuousAt

theorem Radial.deriv_zero (h : Radial F) (hx : x ≤ 0) : deriv F x = 0 :=
  (uniqueDiffWithinAt_Iio x).eq_deriv _ (h.diff x).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr
      (fun _ hy => h.nonpos (le_trans hy.le hx)) (h.nonpos hx))

private def cost (x : ℝ) := boseCost x 1
private def q (x : ℝ) := exp (-x⁻¹)
private def d (x : ℝ) := - log (1 - q x) + q x / (x * (1 - q x))

private theorem gap (hx : 0 < x) : 0 < 1 - q x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx)))

private theorem dq (hx : 0 < x) : HasDerivAt q (q x * x⁻¹ ^ 2) x := by
  unfold q
  simpa using (hasDerivAt_inv hx.ne').neg.exp

private theorem dc (hx : 0 < x) : HasDerivAt cost (d x) x := by
  have l := ((dq hx).const_sub 1).log (gap hx).ne'
  refine (((hasDerivAt_id' x).neg.mul l).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have := gap hx
    dsimp [d]
    field_simp
  · filter_upwards [lt_mem_nhds hx] with t ht
    simp [cost, boseCost_of_nonneg, ht.le, q, neg_div]

private theorem dd (hx : 0 < x) : HasDerivAt d (q x / (x ^ 3 * (1 - q x)^2)) x := by
  have q' := (dq hx).const_sub 1
  have := gap hx
  refine ((q'.log this.ne').neg.add
    ((dq hx).div ((hasDerivAt_id' x).mul q') (mul_pos hx this).ne')).congr_deriv ?_
  dsimp
  field_simp
  grobner

private theorem bound_dd (hx : 0 < x) : q x / (x ^ 3 * (1 - q x)^2) * x ≤ 1 := by
  let t := x⁻¹ / 2
  have h := self_le_sinh_iff.mpr (show 0 ≤ t by unfold t; positivity)
  have id : exp (-t) ^ 2 = q x := by
    rw [sq, ← exp_add, ← neg_add, q, show t + t = x⁻¹ from add_halves _]
  have h' : exp (-t) ≤ x * (1 - q x) := by
    rw [sinh_eq] at h
    rw [← id]
    calc
      exp (-t) = x * exp (-t) * (2*t) := by unfold t; field_simp
      _ ≤ x * exp (-t) * (exp t - exp (-t)) :=
        mul_le_mul_of_nonneg_left ((mul_comm 2 t).le.trans ((le_div_iff₀ two_pos).mp h))
          (by positivity)
      _ = _ := by rw [mul_assoc, mul_sub (exp (-t)), ← exp_add, neg_add_cancel, exp_zero, sq]
  have h2 := pow_le_pow_left₀ (exp_pos _).le h' 2
  rw [id, mul_pow] at h2
  have := gap hx
  field_simp
  exact h2

private theorem mono_d : Monotone (fun x => x - d (exp x)) :=
  monotone_of_hasDerivAt_nonneg
    (fun x => (hasDerivAt_id' x).sub ((dd (exp_pos x)).comp x (hasDerivAt_exp x)))
    (fun x => sub_nonneg.mpr (bound_dd (exp_pos x)))

private theorem cost_diff : Differentiable ℝ cost := by
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · refine DifferentiableAt.congr_of_eventuallyEq (differentiableAt_const (0 : ℝ)) ?_
    filter_upwards [gt_mem_nhds hn] with t ht
    exact boseCost_of_nonpos ht.le _
  · apply HasDerivAt.differentiableAt (f' := (0:ℝ))
    rw [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field]
    simp only [cost, boseCost_zero_left, sub_zero]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [boseCost_of_nonpos hx.le]
    · have h : Tendsto q (𝓝[>] 0) (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
      have h2 := (((tendsto_const_nhds (x := (1:ℝ))).sub h).log (by simp)).neg
      simp only [sub_zero, log_one, neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [boseCost_of_nonneg hx.le, neg_div, one_div, q]
      rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (show x ≠ 0 from hx.ne')]
  · exact (dc hp).differentiableAt

theorem radial_of_convex (hz : ∀ x ≤ 0, F x = 0) (hF : ConvexOn ℝ univ F)
    (hG : ConvexOn ℝ univ (fun x => boseCost x 1 - F x)) : Radial F := by
  change ConvexOn ℝ univ (cost - F) at hG
  have df := diff_of_sum hF hG (by simpa using cost_diff)
  refine ⟨fun {x} => hz x, hF, df, ?_⟩
  intro a b hab
  have r (x : ℝ) := ((dc (exp_pos x)).sub (df _).hasDerivAt).deriv
  have k := hG.monotoneOn_deriv (fun x _ => (cost_diff x).sub (df x)) trivial trivial
    (exp_le_exp.mpr hab)
  rw [r, r] at k
  -- Monotonicity of each remainder compares two successive increments.
  have compare {a b c d : ℝ} (he : a - b ≤ c - d) : d - b ≤ c - a := by
    rwa [← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
  exact (compare k).trans (compare (mono_d hab))

end

open BoseDist Profile MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {b s : ℝ}

namespace Radial

private theorem cdf_eq (h : Radial F) (x : ℝ) : cdf F x = deriv F x := by
  rw [cdf, dite_eq_left h.mono_deriv, Monotone.stieltjesFunction_eq]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

private theorem Ioc_eq (h : Radial F) (x y : ℝ) :
    (cdf F).measure (Ioc x y) = ENNReal.ofReal (deriv F y - deriv F x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

theorem zoom_sum (h : Radial F) {ι : Type*} {G : ι → ℝ → ℝ}
    (hg : ∀ i, Radial (G i)) {s : Finset ι} (e : ∀ x, F x = ∑ i ∈ s, G i x) (b : ℝ) :
    zoom F b = ∑ i ∈ s, zoom (G i) b := by
  have ed (x) : deriv F x = ∑ i ∈ s, deriv (G i) x := by
    simpa [funext e] using (HasDerivAt.fun_sum fun i _ => ((hg i).diff x).hasDerivAt).deriv
  have em : (cdf F).measure = ∑ i ∈ s, (cdf (G i)).measure := by
    refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
    simp_rw [Measure.finsetSum_apply, h.Ioc_eq, fun i => (hg i).Ioc_eq]
    rw [ed, ed, ← Finset.sum_sub_distrib]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr ((hg i).mono_deriv hxy.le)
  unfold zoom
  split
  · rw [em, Measure.map_finset_sum (by fun_prop)]
  · simp

theorem zoom_add (h : Radial F) {G H : ℝ → ℝ} (hg : Radial G) (hh : Radial H)
    (e : ∀ x, F x = G x + H x) (b : ℝ) : zoom F b = zoom G b + zoom H b := by
  let g (i : Bool) := if i then G else H
  have r (i) : Radial (g i) := by cases i; exact hh; exact hg
  simpa [g] using h.zoom_sum (s := Finset.univ) r (by simp [g, e]) b

theorem zoom_mul (F : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    zoom F (b*t) = (zoom F b).map (fun r => t*r) := by
  simp only [zoom, mul_pos_iff_of_pos_right ht]
  split
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_div_assoc, mul_comm t b]
  · simp

private theorem Iic_eq (h : Radial F) (x : ℝ) :
    (cdf F).measure (Iic x) = ENNReal.ofReal (deriv F x) := by
  rw [StieltjesFunction.measure_Iic (l := 0), sub_zero, h.cdf_eq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

private theorem pos (h : Radial F) : ∀ᵐ x ∂(cdf F).measure, 0 < x := by
  simp only [ae_iff, not_lt]
  change (cdf F).measure (Iic 0) = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

theorem zoom_tail (h : Radial F) (b : ℝ) {r : ℝ} (hr : 0 < r) : zoom F b (Ici r) < ∞ := by
  unfold zoom
  split
  · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    refine lt_of_le_of_lt (measure_mono_ae (t := Iic (b/r)) ?_) (by rw [h.Iic_eq]; simp)
    filter_upwards [h.pos] with x hx hrx
    change x ≤ b/r
    simp_all [mul_comm, le_div_iff₀]
  · simp

private theorem hinge_int (h : Radial F) (a : ℝ) :
    Integrable (fun x => max (a - x) 0) (cdf F).measure := by
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 a)
  · exact ContinuousOn.integrableOn_Icc (by fun_prop)
  filter_upwards [h.pos] with x hx ha
  exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun e => ha ⟨hx.le,e⟩))

/-- A function with increments bounded by the variation of `g` on every step vanishes. -/
private theorem eq_zero_of_steps {G g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h0 : G 0 = 0)
    (h : ∀ x y, x ≤ y → |G y - G x| ≤ (y - x) * (g y - g x)) : G a = 0 := by
  have key (n : ℕ) : |G a| ≤ a * (g a - g 0) / (n + 1) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    let x (i : ℕ) : ℝ := i * (a / (n + 1))
    have hx (i) : x (i + 1) - x i = a / (n + 1) := by simp only [x]; push_cast; ring
    have h1 := (Finset.abs_sum_le_sum_abs _ (Finset.range (n + 1))).trans
      (Finset.sum_le_sum fun i _ => (h (x i) (x (i + 1))
        (sub_nonneg.mp (by rw [hx]; positivity))).trans_eq (by rw [hx]))
    have e0 : x 0 = 0 := by simp [x]
    have e1 : x (n + 1) = a := by simp only [x]; push_cast; exact mul_div_cancel₀ _ hn.ne'
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => G (x i)),
      Finset.sum_range_sub (fun i => g (x i)), e0, e1, h0, sub_zero] at h1
    exact h1.trans_eq (by ring)
  have := ge_of_tendsto' ((tendsto_const_div_atTop_nhds_zero_nat (a * (g a - g 0))).comp
    (tendsto_add_atTop_nat 1)) fun n => (key n).trans_eq (by simp)
  exact abs_nonpos_iff.mp this

private theorem hinge_eq (h : Radial F) (a : ℝ) : ∫ x, max (a - x) 0 ∂(cdf F).measure = F a := by
  rcases le_total a 0 with ha | ha
  · rw [h.nonpos ha]
    exact integral_eq_zero_of_ae (h.pos.mono fun x hx =>
      max_eq_right (sub_nonpos.mpr (ha.trans hx.le)))
  have n (x) : 0 ≤ deriv F x := by
    rw [← h.deriv_zero (min_le_right x 0)]; exact h.mono_deriv (min_le_left x 0)
  -- Both sides grow on `[x, y]` by an amount between `(y-x) F'(x)` and `(y-x) F'(y)`.
  refine sub_eq_zero.mp (eq_zero_of_steps (g := deriv F) (G := fun a =>
    (∫ x, max (a - x) 0 ∂(cdf F).measure) - F a) ha ?_ fun x y hxy => ?_)
  · rw [h.nonpos le_rfl, sub_zero]
    exact integral_eq_zero_of_ae (h.pos.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.le))
  have hi (z : ℝ) : Integrable ((Iic z).indicator fun _ => y - x) (cdf F).measure :=
    (integrableOn_const (by rw [h.Iic_eq]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Iic
  have he (z : ℝ) : ∫ t, (Iic z).indicator (fun _ => y - x) t ∂(cdf F).measure =
      (y - x) * deriv F z := by
    rw [integral_indicator_const _ measurableSet_Iic, Measure.real, h.Iic_eq,
      ENNReal.toReal_ofReal (n _), smul_eq_mul, mul_comm]
  have hs := (h.hinge_int y).sub (h.hinge_int x)
  have lo := integral_mono (hi x) hs fun t => by
    simp only [Pi.sub_apply, indicator, mem_Iic]
    split_ifs with ht
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  have up := integral_mono hs (hi y) fun t => by
    simp only [Pi.sub_apply, indicator, mem_Iic]
    split_ifs with ht
    · rw [max_eq_left (by linarith)]
      linarith [le_max_left (x - t) 0]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  rw [he, integral_sub' (h.hinge_int y) (h.hinge_int x)] at lo up
  have mv : (y - x) * deriv F x ≤ F y - F x ∧ F y - F x ≤ (y - x) * deriv F y := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope F hlt h.diff.continuous.continuousOn
      h.diff.differentiableOn
    rw [eq_div_iff (sub_pos.mpr hlt).ne', mul_comm] at e
    rw [← e]
    exact ⟨mul_le_mul_of_nonneg_left (h.mono_deriv hc.1.le) (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_left (h.mono_deriv hc.2.le) (sub_nonneg.mpr hxy)⟩
  exact abs_le.mpr ⟨by linarith [mv.1, mv.2], by linarith [mv.1, mv.2]⟩

private theorem hinge_id (a x : ℝ) (ht : 0 < s / b) :
    max (a - s / (b/x)) 0 = (s/b) * max (a / (s/b) - x) 0 := by
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]

theorem integrable_hinge (h : Radial F) (a b : ℝ) (hs : 0 < s) :
    Integrable (fun r => max (a - s / r) 0) (zoom F b) := by
  unfold zoom
  split
  next hb =>
    rw [integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
    simpa only [fun x => hinge_id a x (div_pos hs hb)] using (h.hinge_int _).const_mul _
  · simp

theorem integral_hinge (h : Radial F) (a : ℝ) (hb : 0 < b) (hs : 0 < s) :
    ∫ r, max (a - s / r) 0 ∂(zoom F b) = (s/b) * F (a / (s/b)) := by
  rw [zoom, ite_eq_left hb, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [fun x => hinge_id a x (div_pos hs hb)]
  rw [integral_const_mul, h.hinge_eq]

/-- Radial measure in the negative log frequency coordinate. For positive b. -/
def ν (F : ℝ → ℝ) (b : ℝ) : Measure ℝ := (cdf F).measure.map (fun x => log (x / b))

theorem zoom_eq (h : Radial F) (hb : 0 < b) : zoom F b = (ν F b).map (fun x => exp (-x)) := by
  rw [zoom, ite_eq_left hb, ν, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log (div_pos hx hb), inv_div]

private theorem ν_Ioc (h : Radial F) (hb : 0 < b) (x y : ℝ) :
    ν F b (Ioc x y) = ENNReal.ofReal (deriv F (b * exp y) - deriv F (b * exp x)) := by
  rw [ν, Measure.map_apply (by fun_prop) measurableSet_Ioc, ← h.Ioc_eq]
  apply measure_congr
  filter_upwards [h.pos] with z hz
  apply propext
  change log (z / b) ∈ Ioc x y ↔ z ∈ Ioc (b * exp x) (b * exp y)
  rw [mem_Ioc, mem_Ioc, lt_log_iff_exp_lt (div_pos hz hb), log_le_iff_le_exp (div_pos hz hb),
    lt_div_iff₀' hb, div_le_iff₀' hb]

theorem ν_real (h : Radial F) (hb : 0 < b) {x y} (hxy : x ≤ y) :
    (ν F b).real (Ioc x y) = deriv F (b * exp y) - deriv F (b * exp x) := by
  rw [Measure.real, h.ν_Ioc hb, ENNReal.toReal_ofReal]
  apply sub_nonneg.mpr
  apply h.mono_deriv
  gcongr

theorem ν_le (h : Radial F) (hb : 0 < b) : ν F b ≤ volume := by
  let g x := x - deriv F (b * exp x)
  have gm : Monotone g := by
    intro x y hxy
    have k := h.bound (add_le_add_right hxy (log b))
    rw [exp_add, exp_add, exp_log hb] at k
    rw [add_sub_add_left_eq_sub] at k
    unfold g
    rw [← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
    exact k
  have gc := continuous_id'.sub (h.cont_deriv.comp (continuous_const.mul continuous_exp :
    Continuous (fun x => b * exp x)))
  let G : StieltjesFunction ℝ := ⟨g, gm, fun _ => gc.continuousAt.continuousWithinAt⟩
  have e : volume = ν F b + G.measure := by
    refine Measure.ext_of_Ioc _ _ fun x y hxy => ?_
    have k := h.mono_deriv (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy.le) hb.le)
    rw [volume_Ioc, Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr k) (sub_nonneg.mpr (G.mono hxy.le))]
    change _ = ENNReal.ofReal (_ + ((y - _) - (x - _)))
    rw [sub_sub_sub_comm y, add_sub_cancel]
  rw [e]
  intro s
  simp

theorem negExp_me : MeasurableEmbedding (fun x => exp (-x)) :=
  Profile.exp_measurableEmbedding.comp (MeasurableEquiv.neg ℝ).measurableEmbedding

theorem negExp_eq : logHaar = volume.map (fun x => exp (-x)) := by
  change volume.map exp = volume.map (exp ∘ Neg.neg)
  have h : (volume : Measure ℝ).map Neg.neg = volume := by
    have := Real.map_volume_mul_left (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
      using this
  rw [← Measure.map_map measurable_exp measurable_neg, h]

theorem zoom_le (h : Radial F) (b : ℝ) : zoom F b ≤ logHaar := by
  by_cases hb : 0 < b
  · rw [h.zoom_eq hb, negExp_eq]
    exact Measure.map_mono (h.ν_le hb) negExp_me.measurable
  · rw [zoom, ite_eq_right hb]
    exact bot_le

end Radial

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
