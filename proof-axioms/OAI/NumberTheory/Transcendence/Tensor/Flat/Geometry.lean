module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

section

open MeasureTheory
open scoped RealInnerProductSpace Classical

/-- Lebesgue measure on the unit disc. Only its invariance under isometries matters. -/
abbrev Cap.μ : Measure Plane := volume.restrict (Metric.closedBall 0 1)

/-- Fix the scale by requiring a unit segment to have width one. -/
def widthFactor : ℝ := 2 / ∫ g, |⟪EuclideanSpace.single 0 1, g⟫| ∂Cap.μ

def Cap.support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

/-- Mean width, normalized to agree with distance on pairs. -/
def width (s : Finset Plane) : ℝ := widthFactor * ∫ g, Cap.support s g ∂Cap.μ

lemma width_scale [DecidableEq Plane] (s : Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    width (s.image (r • ·)) = r * width s := by
  rw [width, width, mul_left_comm r, ← integral_const_mul r]
  by_cases hs : s.Nonempty
  · simp only [Cap.support, dite_eq_left (hs.image _), dite_eq_left hs,
      Finset.sup'_image, Function.comp_def, real_inner_smul_left, Finset.mul₀_sup' hr]
  simp [Cap.support, hs]

end

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

To add a new point of maximal norm, argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  (show Continuous fun g => ⟪x, g⟫ by fun_prop).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

lemma preserving (A : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving A μ μ := by
  have h := A.measurePreserving.restrict_preimage
    (measurableSet_closedBall (x := (0 : Plane)) (ε := 1))
  rwa [A.preimage_closedBall, map_zero] at h

lemma abs_inner (x : Plane) :
    ∫ g, |⟪x, g⟫| ∂μ = ‖x‖ * ∫ g, |⟪EuclideanSpace.single 0 1, g⟫| ∂μ := by
  let y : Plane := ‖x‖ • EuclideanSpace.single 0 1
  have hy : ‖y‖ = ‖x‖ := by simp [y, norm_smul]
  -- A reflection takes the standard direction to that of `x`.
  let A := (ℝ ∙ (y - x))ᗮ.reflection
  have hA : A y = x := Submodule.reflection_sub hy
  rw [← (preserving A).integral_comp A.toHomeomorph.measurableEmbedding, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have h := A.inner_map_map y g
  rw [hA, real_inner_smul_left] at h
  exact (congrArg _ h).trans (by rw [abs_mul, abs_norm])

lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  refine ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
    (Measure.addHaar_submodule volume (ℝ ∙ x)ᗮ fun h => ?_) |>.mono fun g hg h => hg ?_)
  · have : x ∈ (ℝ ∙ x)ᗮ := h ▸ Submodule.mem_top
    exact hx (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this))
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h

lemma moment_pos : 0 < ∫ g, |⟪EuclideanSpace.single 0 1, g⟫| ∂μ := by
  refine (integral_nonneg fun _ => abs_nonneg _).lt_of_ne' fun h => ?_
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (integ _).abs).1 h
  have : ∀ᵐ g ∂μ, False := by
    filter_upwards [h, projection_ae (x := EuclideanSpace.single 0 1) (by simp)] with g a b
    exact b (abs_eq_zero.1 a)
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at this
  exact (Metric.measure_closedBall_pos volume 0 one_pos).ne' this

lemma abs_projection (x : Plane) : widthFactor * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  rw [abs_inner, mul_left_comm, widthFactor, div_mul_cancel₀ _ moment_pos.ne', mul_comm]

variable {s : Finset Plane}

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) : support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma _root_.OAI.NumberTheory.Transcendence.Tensor.Flat.widthFactor_pos : 0 < widthFactor :=
  div_pos zero_lt_two moment_pos

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

/-- A trip through three real points and back covers the interval between the
extremes twice. This is the one-dimensional calculation behind `width_triangle`. -/
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  -- When x is the largest point, the two shorter intervals telescope.
  have top {x y z : ℝ} (hy : y ≤ x) (hz : z ≤ x) :
      x + max (-y) (-z) = (|x-y| + |y-z| + |z-x|) / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_sub_comm z x, abs_of_nonneg (sub_nonneg.mpr hz)]
    rcases le_total y z with h | h
    · rw [max_eq_left (neg_le_neg h), abs_sub_comm y z, abs_of_nonneg (sub_nonneg.mpr h),
        add_assoc, add_comm (z-y), sub_add_sub_cancel, add_self_div_two, sub_eq_add_neg]
    · rw [max_eq_right (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h),
        sub_add_sub_cancel, add_self_div_two, sub_eq_add_neg]

  -- Rotate the cycle so it starts at the largest point.
  rcases le_total (max b c) a with ha | ha
  · obtain ⟨hb, hc⟩ := max_le_iff.mp ha
    rw [max_eq_left ha, max_eq_right (le_max_of_le_left (neg_le_neg hb))]
    exact top hb hc
  rw [max_eq_right ha]
  rcases le_total c b with h | h
  · rw [max_eq_left h] at ha ⊢
    rw [max_eq_right (neg_le_neg h), max_comm (-a), top h ha,
      add_assoc |a-b|, add_comm |a-b|]
  · rw [max_eq_right h] at ha ⊢
    rw [max_eq_left (neg_le_neg h), top ha h, add_assoc |c-a|, add_comm |c-a|]

lemma width_triangle (a b c : Plane) : width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ := preserving (LinearIsometryEquiv.neg ℝ)
  have hn : Integrable (fun g => support s (-g)) μ := by
    simpa only [Function.comp_def] using hμ.integrable_comp_of_integrable (integrable s)
  have hm := hμ.integral_comp measurableEmbedding_neg (support s)
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ := (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (widthFactor * ·) heq
  -- The integral over opposite directions counts the same width twice.
  rw [mul_add, ← mul_div_assoc, mul_add, mul_add, abs_projection, abs_projection,
    abs_projection, ← mul_add 2, ← mul_add 2, mul_div_cancel_left₀ _ two_ne_zero] at hlin
  change width s = _
  rw [width, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm, ← hlin, add_self_div_two]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) : D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    -- Adding the two opposite points clips the excess support at zero.
    rw [← max_assoc, ← max_sub_sub_right, sub_self, max_comm (-_), ← abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))

    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul widthFactor
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width, width, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  grobner

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real, sub_add_eq_add_sub, sub_pos] at hpos
    apply sub_neg.mpr
    apply (mul_lt_mul_iff_right₀ two_pos).mp
    refine hpos.trans_le ?_
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2) le_rfl
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    -- In the tilted frame the two terms involving the slope m cancel.
    rw [← sub_add_cancel ⟪v, g⟫ ⟪z, g⟫]
    congr 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div ⟪orth z, g⟫, ← add_div,
      eq_div_iff (pow_ne_zero _ nz), e]
    rw [sub_mul, mul_sub, mul_neg, mul_neg, sub_neg_eq_add, mul_left_comm _ m, ← mul_assoc m,
      ← add_assoc, add_right_comm, sub_add_cancel]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left,
        mul_sub, mul_left_comm _ m, mul_neg (t / h a)]
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  simp only [win, Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simpa only [h, true_and, slope] using isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m) (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by
  rw [← max_assoc]
  have hmono := max_le_max_left a hm
  rcases lt_or_ge (max a b) c with hlt | hle
  · -- A genuine gain forces the old maximum to agree with the two-point support.
    have hm' := h ((le_max_left ..).trans_lt hlt) ((le_max_right ..).trans_lt hlt)
    rw [max_eq_right hlt.le, max_eq_left (hm'.trans hlt.le),
      le_antisymm (max_le (le_max_left a b) hm') hmono]
  · -- Otherwise neither support increases.
    have heq := le_antisymm (max_le (hle.trans hmono) (le_max_right ..))
      (max_le hc (le_max_right ..))
    rw [heq, sub_self, max_eq_left hle, sub_self]

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t ≤ u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · simpa only [he, he] using le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      exact add_le_add (mul_le_mul_of_nonpos_left ht hr) le_rfl
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    exact htu.not_ge (add_le_add (mul_le_mul_of_nonpos_left hu hr.le) le_rfl)
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz, mul_zero, add_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr) le_rfl
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    -- Cross multiplication makes the q-terms agree, leaving the winning slope inequality.
    rw [he, hg, hg, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    simp only [add_sub_right_comm, ← mul_sub, add_mul, mul_assoc]
    rw [mul_comm (k.y b) (k.y c)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr) le_rfl
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left (sub_nonpos.mp ?_)
    rw [← mul_le_mul_iff_left₀ hb', zero_mul]
    exact (proj htb).trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)
  · -- Compare at the endpoint where the sign of the projection offsets the height order.
    refine le_max_of_le_right ?_
    rcases le_total (k.y b) (k.y c) with h' | h'
    · rw [← sub_le_sub_iff_right ⟪k.x u, g⟫, ← mul_le_mul_iff_left₀ hb']
      exact (proj hub).trans (mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le))
    · rw [← sub_le_sub_iff_right ⟪k.x t, g⟫, ← mul_le_mul_iff_left₀ hb']
      exact (proj htb).trans (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h))

end Frame

/-- A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t ≤ u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))

end Frame

/-- Any quantity decreasing under cap steps decreases when we add an exposed point.
At a first increase, all nearby winning lines still win at the limiting parameter,
so we could already have found an earlier increase. -/
theorem chain (q : Finset Plane → ℝ) {z : Plane} (hs : s.Nonempty)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) (h : ∀ ⦃s t a b c⦄, Step s t a b c → q t ≤ q s) :
    q (insert z s) ≤ q s := by
  by_cases hz : z ∈ s
  · simp [hz]
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  by_contra! bad
  let F := {t | k.start ≤ t ∧ q s < q (k.stage t)}
  have hn : F.Nonempty := ⟨0, hk.le, by simpa [Frame.stage, e] using bad⟩
  have hb : k.start ∈ lowerBounds F := fun _ ht => ht.1
  have hl := le_csInf hn hb
  have hw : ∀ᶠ t in 𝓝 (sInf F), ∀ b ∈ s, t ∈ k.win b → sInf F ∈ k.win b := by
    refine (eventually_all_finset s).mpr fun b _ => ?_
    by_cases h : sInf F ∈ k.win b
    · exact .of_forall fun _ _ => h
    · exact ((k.closed_win b).isOpen_compl.eventually_mem h).mono fun _ hu ht => (hu ht).elim
  obtain ⟨u, hu, he⟩ := ((mem_closure_iff_frequently.mp
    (csInf_mem_closure hn ⟨_, hb⟩)).and_eventually hw).exists
  obtain ⟨b, hb', hw'⟩ := k.cover u
  have hq := hu.2.trans_le (h (k.step hl (csInf_le ⟨_, hb⟩ hu) hb' (he b hb' hw') hw'))
  rcases hl.eq_or_lt with e|lt
  · simp [Frame.stage, ← e, Finset.insert_eq_of_mem k.contact] at hq
  obtain ⟨v, hv, h₁, h₂⟩ := ((eventually_nhdsWithin_of_eventually_nhds hw).and
    (Ioo_mem_nhdsLT lt)).exists
  obtain ⟨c, hc, hc'⟩ := k.cover v
  exact h₂.not_ge (csInf_le ⟨_, hb⟩
    ⟨h₁.le, hq.trans_le (h (k.step h₁.le h₂.le hc hc' (hv c hc hc')))⟩)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
