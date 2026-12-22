-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane)  :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    ∫ g, S.sup' h fun x => ⟪g, x⟫ ∂stdGaussian Plane
  else 0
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

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
abbrev μ := stdGaussian Plane
lemma integ x : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ <| InnerProductSpace.toDual ℝ _ x
lemma marginal x : μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian] using!
    IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      <| InnerProductSpace.toDual ℝ _ x

lemma abs_projection x : √(2 * Real.pi) * ∫ g, |⟪x, g⟫| ∂μ = 2 * ‖x‖ := by
  rw [← integral_map   (by fun_prop) <| by fun_prop, (by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 
    ext
    apply Real.coe_toNNReal
    positivity : μ.map _ = (gaussianReal ..).map _),
    integral_map (by fun_prop) <| by fun_prop]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x } (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (by positivity : (‖x‖^2).toNNReal ≠ 0)
  apply (ae_map_iff  
    (by fun_prop) (measurableSet_singleton _).compl).mp
  simp [marginal, ae_iff]

variable {s : Finset Plane}
def support (s : Finset Plane) g :=
  if h : s.Nonempty then s.sup' h fun x => ⟪x, g⟫ else 0
lemma width_eq s : width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  simp only [width, support, dite_eq_left h]
  exact congrArg _ <| integral_congr_ae <| .of_forall fun g =>
    congrArg _ <| funext fun x => real_inner_comm ..
  simp [width, support, h]

lemma support_one x g : support {x} g = ⟪x, g⟫ := by simp [support]
lemma ins (hs : s.Nonempty) x g : support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left <| Finset.insert_nonempty .., Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x } (hx : x ∈ s) g : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left _]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma integrable s : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext <| ins hs x]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) <| -c) =
      (|a-b|+|b-c|+|c-a|) / 2 := by grind 

lemma width_triangle a b c : width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq g : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2
  simp [s, ins _, ins _,
    support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ
  constructor
  fun_prop
  exact stdGaussian_map <| LinearIsometryEquiv.neg ℝ
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support ..) μ := (hμ.integrable_comp hi).mpr <| integrable s
  have heq := integral_congr_ae (μ := μ) <| .of_forall eq
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ := (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, (by
    rw [← integral_map hμ.measurable.aemeasurable  <| by rwa [hμ.map_eq], hμ.map_eq] : ∫ g, support
      s (-g) ∂μ = ∫ g, support s g ∂μ), integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith  [congrArg (√(2 * Real.pi) * ·) heq, abs_projection <| a-b, abs_projection <| b-c,
    abs_projection <| c-a]

lemma width_pair a b : width {a, b} = dist a b := by
  simpa [perim3, dist_comm ..] using width_triangle a b b

lemma far (hs : s.Nonempty) {ε } (he : 0 < ε) :
    ∃ z , (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) <| insert z s) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D r g :=
    support (insert (-z r) <| insert (z r) s) g - support {-z r, z r} g
  have hd r g : D r g = max 0 (support s g - |r * ⟪u, g⟫|)
  unfold D
  rw [ins <| Finset.insert_nonempty .., ins hs, ins <| Finset.singleton_nonempty _,
    support_one, inner_neg_left, real_inner_smul_left]
  grind 
  have ev := (by
    rw [← integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable s).abs ?_
    exact .of_forall fun _ => ((integrable _).sub <| integrable _).aestronglyMeasurable
    refine .of_forall fun r => .of_forall fun g => ?_
    rw [hd, Real.norm_eq_abs, abs_of_nonneg <| le_max_left ..]
    exact max_le (abs_nonneg _) <| (sub_le_self _ <| abs_nonneg _).trans <| le_abs_self _

    filter_upwards [projection_ae hu] with g hg
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop _] with r hr
    rw [hd, abs_mul, max_eq_left]
    exact sub_nonpos.mpr <| (div_le_iff₀ <| abs_pos.mpr hg).mp <| hr.trans <| le_abs_self _ :
      Tendsto (fun r => ∫ g, D r g ∂μ) atTop <| 𝓝 0).const_mul √(2 * Real.pi)
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually <| ge_mem_nhds he).and
    <| eventually_gt_atTop <| s.sup' hs norm / ‖u‖).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  rw [norm_smul]
  exact (div_lt_iff₀ <| norm_pos_iff.mpr hu).mp <| hr.trans_le <| le_abs_self _
  rwa [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) <| integrable _]

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr g : ∃ r q k , ∀ v , ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx t : h (x t) = t
  yx t : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above v : v ∈ s → 0 ≤ y v
  nearest v : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-z 1, z 0]
lemma projection v g z :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

lemma frame {z } (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h v := ⟪v-z, z⟫
  let j v := ⟪v-z, orth z⟫
  have hn v (hv : v ∈ s) : h v < 0
  have hne : v-z ≠ 0 := fun g => hz <| sub_eq_zero.mp g ▸ hv
  have hpos : 0 < ‖v-z‖^2
  positivity
  unfold h
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real] at hpos
  linarith  [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y v := j v - m * -h v
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter fun v => y v = 0) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, sub_eq_zero.mpr (div_mul_cancel₀ _ <| neg_ne_zero.mpr (hn u
      hu).ne).symm⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0
  apply norm_ne_zero_iff.mpr
  intro e; simpa [h, e] using hn a has
  let x t := (t / h a) • (a-z) + z
  have hx t : h (x t) = t
  unfold h 
  rw [add_sub_cancel_right, real_inner_smul_left]
  exact div_mul_cancel₀ _ (hn a has).ne
  use ⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has
  simp [x]
  intro g
  use (⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫
  intro v
  have e := projection (v-z) g z
  rw [inner_sub_left] at e
  field_simp
  linarith  
  intro t
  rw [(by
    unfold y j h 
    rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
    ring : y _ = t / h a * y a), hya, mul_zero]
  simpa [x, (hn a has).ne]
  exact fun v hv => sub_nonneg.mpr <| (le_div_iff₀ <| neg_pos.mpr <| hn _ hv).mp <| hslope _ hv
  exact fun v hv e => ha' v <| Finset.mem_filter.mpr ⟨hv, e⟩

namespace Frame
variable (k : Frame s)
def slope b t := (k.h b - t) / k.y b
def win (b : Plane)  :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win b : IsClosed <| k.win b := by
  simp only [win, Set.ofPred_forall]
  refine isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  by_cases h : 0 < k.y b
  simpa  [h, slope] using isClosed_le (by fun_prop) <| by fun_prop
  simp [h]

lemma cover t : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter fun b => 0 < k.y b).Nonempty
  obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope ..) h
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
  use b, hs, fun c hc hg => ⟨hp, hw _ <| Finset.mem_filter.mpr ⟨hc, hg⟩⟩
  exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m) (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
lemma increment {t u } (ht : k.start ≤ t) (hu : t ≤ u)
    {b } (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) g :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := .intro _ hb
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he z : ⟪k.x z, g⟫ = r * z + p
  rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins <| Finset.insert_nonempty .., ins <| Finset.singleton_nonempty _,
    support_one]
  apply max_diff <| le_support hb g
  rcases le_total 0 r with hr|hr
  simpa only [he] using le_max_of_le_left <| by gcongr
  refine le_max_of_le_right <| le_trans ?_ <| le_support k.contact g
  rw [he, he]
  linarith  [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r
  rw [he, he] at htu
  by_contra! hr
  linarith  [htu, mul_le_mul_of_nonpos_left hu hr.le]
  rw [support, dite_eq_left hs]
  apply Finset.sup'_le
  intro c hc

  rcases (k.above c hc).eq_or_lt with hz|hp
  apply le_max_of_le_left
  rw [he, hg, ← hz]
  linarith  [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z } (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c
  rw [he, hg, hg]
  linarith  [mul_le_mul_of_nonneg_left
    ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  refine le_max_of_le_left <| (mul_le_mul_iff_left₀ hb').mp ?_
  linarith  [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  refine le_max_of_le_right <| (mul_le_mul_iff_left₀ hb').mp ?_
  rcases le_total (k.y b) _ with h'|h'
  linarith only [proj hub, mul_le_mul_of_nonpos_left h' <| sub_nonpos.mpr hbu.le]
  linarith  [proj htb, mul_le_mul_of_nonneg_left h' <| sub_nonneg.mpr h]
end Frame

/-- A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) a b c  where
  left : a ∈ s
  right : b ∈ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

namespace Frame
variable (k : Frame s)
def stage t := insert (k.x t) s
lemma step {t u } (ht : k.start ≤ t) (hu : t ≤ u)
    {b } (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b <| k.x u := by
  use Finset.mem_insert_self .., Finset.mem_insert_of_mem hb, Finset.insert_nonempty ..,
    Finset.insert_subset_insert _ <| Finset.subset_insert ..
  rw [← width_triangle, ← width_pair]
  simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) <| integrable _]
  exact congrArg _ <| integral_congr_ae <| .of_forall <| k.increment ht hu hb htb hub
end Frame

/-- Any quantity decreasing under cap steps decreases when we add an exposed point.
At a first increase, all nearby winning lines still win at the limiting parameter,
so we could already have found an earlier increase. -/
theorem chain (q : Finset Plane → ℝ) {z } (hs : s.Nonempty)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) (h : ∀ ⦃s t a b c⦄, Step s t a b c → q t ≤ q s) :
    q (insert z s) ≤ q s := by
  by_cases hz : z ∈ s
  simp [hz]
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  by_contra! bad
  let F := {t | k.start ≤ t ∧ q s < q (k.stage t)}
  have hn : F.Nonempty
  use 0
  constructor
  exact hk.le
  simpa [Frame.stage, e] 
  have hb : k.start ∈ lowerBounds F := fun _ ht => ht.1
  have hl := le_csInf hn hb
  have hw : ∀ᶠ t in 𝓝 <| sInf F, ∀ b ∈ s, t ∈ k.win b → sInf F ∈ k.win b
  apply (eventually_all_finset s).mpr
  intro b _
  by_cases h : sInf F ∈ k.win b
  exact .of_forall fun _ _ => h
  exact ((k.closed_win b).isOpen_compl.eventually_mem h).mono fun _ hu ht => (hu ht).elim
  obtain ⟨u, hu, he⟩ := ((mem_closure_iff_frequently.mp
    <| csInf_mem_closure hn ⟨_, hb⟩).and_eventually hw).exists
  obtain ⟨b, hb', hw'⟩ := k.cover u
  have hq := hu.2.trans_le <| h <| k.step hl (csInf_le ⟨_, hb⟩ hu) hb' (he b hb' hw') hw'
  rcases hl.eq_or_lt with e|lt
  simp [Frame.stage, ← e, Finset.insert_eq_of_mem k.contact] at hq
  obtain ⟨v, hv, h₁, h₂⟩ := ((eventually_nhdsWithin_of_eventually_nhds hw).and
    <| Ioo_mem_nhdsLT lt).exists
  obtain ⟨c, hc, hc'⟩ := k.cover v
  exact h₂.not_ge <| csInf_le ⟨_, hb⟩
    ⟨h₁.le, hq.trans_le <| h <| k.step h₁.le h₂.le hc hc' <| hv c hc hc'⟩
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
