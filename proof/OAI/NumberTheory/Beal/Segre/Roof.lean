module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.Covers
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Segre

open Profile Filter MeasureTheory Set
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)

/-- Profile given by queries (heights `h`, scores `s`). -/
def roof (r : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j => max 0 (h j - s j / r)

lemma hinge_le_roof (j : J) (r : ℝ) : max 0 (h j - s j / r) ≤ roof h s r :=
  Finset.le_sup' (fun j => max 0 (h j - s j / r)) (Finset.mem_univ j)

lemma line_le_roof (j : J) (r : ℝ) : h j - s j / r ≤ roof h s r :=
  (le_max_right ..).trans (hinge_le_roof h s j r)

lemma roof_nonneg (r : ℝ) : 0 ≤ roof h s r :=
  (le_max_left ..).trans (hinge_le_roof h s (Classical.ofNonempty) r)

lemma roof_choice (r : ℝ) : roof h s r = 0 ∨ ∃ j, roof h s r = h j - s j / r := by
  unfold roof
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => max 0 (h j - s j / r))
  rcases max_choice 0 (h j - s j / r) with h₀ | h₁
  · exact .inl (hj.trans h₀)
  · exact .inr ⟨j, hj.trans h₁⟩

lemma roof_le {r c : ℝ} (hc : 0 ≤ c) (he : ∀ j, h j - s j / r ≤ c) : roof h s r ≤ c :=
  Finset.sup'_le _ _ fun j _ => max_le hc (he j)

lemma roof_as_sup : roof h s =
    Finset.univ.sup' Finset.univ_nonempty (fun j r => max 0 (h j - s j / r)) :=
  funext fun _ => by rw [Finset.sup'_apply]; rfl

lemma radial_roof (hs : ∀ j, 0 < s j) : Radial 0 (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => .hinge _ _ (hs j))

lemma measurable_roof : Measurable (roof h s) := by
  rw [roof_as_sup]
  fun_prop

/-- Weight on an active line. -/
def load (j : J) (r : ℝ) : ℝ := if roof h s r = h j - s j / r then r⁻¹ else 0

lemma measurable_load (j : J) : Measurable (load h s j) :=
  Measurable.ite (measurableSet_eq_fun (measurable_roof ..) (by fun_prop))
    measurable_inv measurable_const

lemma load_nonneg (j : J) {r : ℝ} (hr : 0 < r) : 0 ≤ load h s j r := by
  exact ite_nonneg (inv_nonneg.mpr hr.le) le_rfl

section exposure
variable [DecidableEq J]

private def rest (j : J) := roof (Function.update h j 0) (Function.update s j 0)

private lemma roof_single (j : J) (t r : ℝ) :
    roof h (s + Pi.single j t) r =
      max (rest h s j r) (h j - (s j + t)/r) := by
  unfold rest
  apply le_antisymm
  · refine roof_le _ _ (le_max_of_le_left (roof_nonneg ..)) fun i => ?_
    by_cases hij : i = j
    · simp [hij]
    · apply le_max_of_le_left
      simpa [hij] using line_le_roof (Function.update h j 0) (Function.update s j 0) i r
  · refine max_le (roof_le _ _ (roof_nonneg ..) fun i => ?_) ?_
    · by_cases hij : i = j
      · simp [hij, roof_nonneg]
      · refine le_trans ?_ (line_le_roof _ _ i _)
        simp [hij]
    · refine le_trans ?_ (line_le_roof _ _ j _)
      simp

lemma roof_lip (j : J) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    |roof h (s + Pi.single j t) r - roof h (s + Pi.single j u) r| ≤ |t-u|/r := by
  rw [roof_single, roof_single, max_comm, max_comm _ (h j - (s j + u) / r)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos hr]

private lemma ae_no_tie_aux (a b c d : ℝ) (h : a ≠ c) : ∀ᵐ r ∂logHaar, a - b/r ≠ c - d/r := by
  have hn : ∀ᵐ r ∂logHaar, r ≠ (b-d)/(a-c) := by
    exact Measure.ae_ne logHaar _
  filter_upwards [hn, logHaar_ae_pos] with r hr hr'
  -- Two lines of different heights can agree at just one positive radius.
  intro e
  rw [sub_eq_sub_iff_sub_eq_sub, ← sub_div, eq_div_iff hr'.ne'] at e
  exact hr ((eq_div_iff (sub_ne_zero.mpr h)).mpr ((mul_comm ..).trans e))

private lemma ae_no_tie (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar, h j - s j / r ≠ rest h s j r := by
  have H : ∀ᵐ r ∂logHaar, ∀ i,
      h j - s j / r ≠ Function.update h j 0 i - Function.update s j 0 i / r := by
    refine ae_all_iff.mpr fun i => ae_no_tie_aux _ _ _ _ ?_
    by_cases e : i = j
    · simpa [e] using hp.ne'
    · simpa [e] using hh.ne (Ne.symm e)
  filter_upwards [H] with r hr
  have hn : h j - s j / r ≠ 0 := by simpa using hr j
  unfold rest
  rcases roof_choice (Function.update h j 0) (Function.update s j 0) r with e | ⟨i,e⟩
  · exact hn.trans_eq e.symm
  · exact (hr i).trans_eq e.symm

private lemma deriv_roof (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar,
      HasDerivAt (fun t => roof h (s + Pi.single j t) r) (-load h s j r) 0 := by
  filter_upwards [ae_no_tie h s hh j hp] with r hr
  let f (t : ℝ) := h j - (s j + t)/r
  have hf : HasDerivAt f (-r⁻¹) 0 := by
    simpa using ((((hasDerivAt_id' 0).const_add (s j)).div_const r).const_sub (h j))
  have hf0 : f 0 = h j - s j / r := by simp [f]
  have he : roof h s r = max (rest h s j r) (f 0) := by
    simpa only [Pi.single_zero, add_zero, f] using roof_single h s j 0 r
  rw [load, he, ← hf0]
  rw [← hf0] at hr
  rcases hr.lt_or_gt with hr | hr
  · rw [max_eq_left hr.le, ite_eq_right hr.ne', neg_zero]
    refine (hasDerivAt_const 0 (rest h s j r)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (roof_single ..).trans (max_eq_left ht.le)
  · rw [max_eq_right hr.le, ite_eq_left rfl]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hr] with t ht
    exact (roof_single ..).trans (max_eq_right ht.le)

/-- Exposure derivative, integrated against logarithmic measure. -/
lemma exposure (hh : Function.Injective h) (j : J) (hp : 0 < h j) (hs : 0 < s j) :
    Integrable (load h s j) logHaar ∧
    HasDerivAt (fun t => ∫ r, roof h (s + Pi.single j t) r - roof h s r ∂logHaar)
      (-∫ r, load h s j r ∂logHaar) 0 := by
  let l := (s j / 2) / h j
  have hl : 0 < l := div_pos (half_pos hs) hp
  rw [← integrable_neg_iff, ← integral_neg]
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := (Ici l).indicator (fun r => r⁻¹))
    (s := Ici (-(s j/2))) (Ici_mem_nhds (neg_lt_zero.mpr (half_pos hs)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ =>
      ((measurable_roof ..).sub (measurable_roof ..)).aestronglyMeasurable
  · simp
  · exact (measurable_load ..).neg.aestronglyMeasurable
  · filter_upwards [logHaar_ae_pos] with r hr
    refine .of_dist_le_mul fun t ht u hu => ?_
    rw [dist_sub_right, Real.coe_nnabs]
    rcases lt_or_ge r l with hr' | hr'
    · have he (v) (hv : -(s j/2) ≤ v) : roof h (s + Pi.single j v) r = rest h s j r := by
        rw [roof_single, max_eq_left]
        refine le_trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr ?_)) (roof_nonneg ..)
        rw [mul_comm]
        refine ((lt_div_iff₀ hp).mp hr').le.trans ?_
        rw [← sub_le_iff_le_add', ← neg_sub, sub_half]
        exact hv
      simpa only [he _ ht, he _ hu, dist_self] using mul_nonneg (abs_nonneg _) dist_nonneg
    · rw [indicator_of_mem (mem_Ici.mpr hr')]
      rw [abs_of_pos (inv_pos.mpr hr), Real.dist_eq, Real.dist_eq, mul_comm, ← div_eq_mul_inv]
      exact roof_lip _ _ _ _ _ hr
  · exact (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hl)
  · filter_upwards [deriv_roof h s hh j hp] with r hr
    exact hr.sub_const _

end exposure

end OAI.NumberTheory.Beal.Segre
