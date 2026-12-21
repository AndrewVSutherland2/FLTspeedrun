module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import OAI.NumberTheory.Beal.Spectral

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Profile

section

open MeasureTheory Set Filter Real
open scoped ENNReal

/-- Logarithmic measure on positive reals, as a measure on `ℝ`. -/
def logHaar : Measure ℝ := volume.map exp

variable {a b : ℝ}

lemma exp_measurableEmbedding : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective

lemma logHaar_apply (s : Set ℝ) : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply _ _

lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, 0 < r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos

instance : NullSingletonClass logHaar where
  measure_singleton r := by
    rw [logHaar_apply]
    exact (Set.subsingleton_singleton.preimage exp_injective).countable.measure_zero _

instance : SigmaFinite logHaar := exp_measurableEmbedding.sigmaFinite_map

lemma logHaar_Icc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Icc a b) = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Icc a b = Icc (log a) (log b) from by
    ext x; rw [mem_preimage, mem_Icc, mem_Icc, log_le_iff_le_exp ha, le_log_iff_exp_le hb],
    volume_Icc]

lemma logHaar_mul (ha : 0 < a) : MeasurePreserving (fun r => a * r) logHaar logHaar := by
  have m := (measurePreserving_add_left volume (log a))
  refine ⟨by fun_prop, ?_⟩
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (fun r => a * r) ∘ exp = exp ∘ (fun x => log a + x) from by
      ext x; simp only [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]

lemma mul_me (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)

lemma logHaar_integral_mul (ha : 0 < a) (f : ℝ → ℝ) : ∫ r, f (a * r) ∂logHaar = ∫ r, f r ∂logHaar :=
  (logHaar_mul ha).integral_comp (mul_me ha) _

lemma logHaar_integrable_mul (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable (fun r => f (a * r)) logHaar ↔ Integrable f logHaar :=
  (logHaar_mul ha).integrable_comp_emb (mul_me ha)

lemma logHaar_integrableOn_Ioi_inv (ha : 0 < a) : IntegrableOn (fun r => r⁻¹) (Ioi a) logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [IntegrableOn, Function.comp_def, ← exp_neg] using integrableOn_exp_neg_Ioi (log a)

lemma logHaar_integral_Ioi_inv (ha : 0 < a) : ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [exp_neg, exp_log ha] using integral_exp_neg_Ioi (log a)

lemma logHaar_integrableOn_Ici_inv (ha : 0 < a) : IntegrableOn (fun r => r⁻¹) (Ici a) logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha

end

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Radial profile at floor `a`. -/
structure Radial (a : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  le ⦃r : ℝ⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r : ℝ, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = a

/-- Radial profile equal to its floor off a compact range. -/
structure Window (a : ℝ) (f : ℝ → ℝ) : Prop extends Radial a f where
  far : ∀ᶠ r in atTop, f r = a

/-- A measurable frequency set in a compact range. -/
structure IsBand (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  lower : ∃ a : ℝ, 0 < a ∧ s ⊆ Ici a
  upper : ∃ b : ℝ, s ⊆ Iic b

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.const (a : ℝ) : Radial a (fun _ => a) :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, Eventually.of_forall (fun _ => rfl)⟩

lemma Window.const (a : ℝ) : Window a (fun _ => a) :=
  ⟨.const _, Eventually.of_forall (fun _ => rfl)⟩

lemma Radial.lower (hf : Radial a f) : ∃ l : ℝ, 0 < l ∧ ∀ r, 0 < r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ hp hq => h ⟨hp, hq⟩⟩

lemma Radial.of_le (hf : Radial a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) : Radial a g := by
  refine ⟨hg, hl, ?_, ?_⟩

  · obtain ⟨M, h⟩ := hf.bdd
    exact ⟨_, fun r hr => (hu r hr).trans (h r hr)⟩
  · filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    exact ((hu r hr).trans_eq he).antisymm (hl r hr)

lemma Window.of_le (hf : Window a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) : Window a g := by
  refine ⟨hf.toRadial.of_le hg hl hu, ?_⟩
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact ((hu r hr).trans_eq he).antisymm (hl r hr)

/-- Stability under any monotone operation. -/
lemma Radial.map₂ (hf : Radial a f) (hg : Radial b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ)) (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hm.comp (hf.measurable.prodMk hg.measurable), fun _ hr => h (hf.le hr) (hg.le hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨_, fun r hr => h (hM r hr) (hN r hr)⟩
  · filter_upwards [hf.near, hg.near] with r he he'
    exact congrArg₂ φ he he'

lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ)) (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hf.toRadial.map₂ hg.toRadial hm h, ?_⟩
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'

lemma Radial.sup₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Radial.sup (hf : Radial a f) (hg : Radial a g) : Radial a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Radial.inf₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Radial.inf (hf : Radial a f) (hg : Radial a g) : Radial a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Window.sup (hf : Window a f) (hg : Window a g) : Window a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Window.inf (hf : Window a f) (hg : Window a g) : Window a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Radial.raise (hf : Radial a f) (h : a ≤ b) : Radial b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Radial.const b).sup₂ hf

lemma Radial.shift (hf : Radial a f) (t : ℝ) : Radial (a + t) (fun r => f r + t) :=
  hf.map₂ (φ := (· + ·)) (.const t) (measurable_fst.add measurable_snd) add_le_add

lemma Radial.const_mul (hf : Radial a f) (ht : 0 ≤ t) : Radial (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Radial.tilt (hf : Radial a f) (ht : 0 ≤ t) : Radial a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Radial.dilate (hf : Radial a f) (ht : 0 < t) : Radial a (fun r => f (t * r)) := by
  refine ⟨hf.measurable.comp (by fun_prop), fun _ hr => hf.le (mul_pos ht hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨_, fun _ hr => hM _ (mul_pos ht hr)⟩
  · have h : Tendsto (fun r => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa only [id_eq, mul_zero] using (@tendsto_id ℝ (𝓝 0)).const_mul t
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr
    exact h.eventually hf.near

lemma Window.dilate (hf : Window a f) (ht : 0 < t) : Window a (fun r => f (t * r)) :=
  ⟨hf.toRadial.dilate ht,
    (tendsto_id.const_mul_atTop ht).eventually hf.far⟩

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) : Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

open Classical in
/-- Height `t` on `s`, clipped below at `a`; height `a` elsewhere. -/
def rise (a t : ℝ) (s : Set ℝ) (r : ℝ) : ℝ :=
  if r ∈ s then max a t else a

lemma radial_rise (a t : ℝ) (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) : Radial a (rise a t s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, ?_, ⟨max a t, ?_⟩, ?_⟩
  · intro r _; unfold rise; split <;> simp
  · intro r _; unfold rise; split <;> simp
  · filter_upwards [h] with r hr using ite_eq_right hr

lemma rise_of_mem (a t : ℝ) {r : ℝ} (h : r ∈ s) : rise a t s r = max a t := ite_eq_left h

lemma rise_of_notMem (a t : ℝ) {r : ℝ} (h : r ∉ s) : rise a t s r = a := ite_eq_right h

lemma integral_rise {μ : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂μ = μ.real s * (max a t - a) := by
  have e : (fun r => rise a t s r - a) = s.indicator (fun _ => max a t - a) := by
    classical
    ext r; by_cases h : r ∈ s
    · rw [rise_of_mem _ _ h, indicator_of_mem h]
    · rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma IsBand.compactRange (h : IsBand s) : ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Icc l u := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt (max l u)
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  exact ⟨l, v, hl, hv₁, fun _ hr => ⟨hl' hr, (hu hr).trans hv₂.le⟩⟩

lemma IsBand.mass_lt_top (h : IsBand s) : logHaar s < ∞ := by
  obtain ⟨l, u, hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [logHaar_Icc hl (hl.trans hlu)]
  exact ENNReal.ofReal_lt_top

lemma IsBand.subset {s' : Set ℝ} (h : IsBand s) (hs : s' ⊆ s)
    (hm : MeasurableSet s') : IsBand s' := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  exact ⟨hm, ⟨l, hl, hs.trans hl'⟩, ⟨u, hs.trans hu⟩⟩

lemma isBand_Icc (ha : 0 < a) (b : ℝ) : IsBand (Icc a b) :=
  ⟨measurableSet_Icc, ⟨a, ha, fun _ h => h.1⟩, ⟨b, fun _ h => h.2⟩⟩

lemma IsBand.dilate (h : IsBand s) (ht : 0 < t) : IsBand ((fun r => t * r) ⁻¹' s) := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨u, hus⟩ := h.upper
  exact ⟨h.measurable.preimage (by fun_prop), ⟨l / t, div_pos hl ht,
    fun _ h => (div_le_iff₀' ht).mpr (hls h)⟩, ⟨u / t, fun _ h => (le_div_iff₀' ht).mpr (hus h)⟩⟩

lemma IsBand.window_rise (h : IsBand s) (a t : ℝ) : Window a (rise a t s) := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  refine ⟨radial_rise a t h.measurable ?_, ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with r hr
    exact fun hr' => not_lt.mpr (hl' hr') hr
  · filter_upwards [eventually_gt_atTop u] with r hr
    exact rise_of_notMem _ _ fun hr' => not_lt.mpr (hu hr') hr

lemma IsBand.window (h : IsBand s) (hm : Measurable f) (hout : ∀ r, 0 < r → r ∉ s → f r = a)
    (hlo : ∀ r ∈ s, a ≤ f r) (M : ℝ) (hhi : ∀ r ∈ s, f r ≤ M) : Window a f := by
  apply (h.window_rise a M).of_le hm
  · intro r hr
    exact (em (r ∈ s)).elim (hlo r) fun hs => (hout r hr hs).ge
  · intro r hr; by_cases hs : r ∈ s
    · rw [rise_of_mem _ _ hs]; exact (hhi r hs).trans (le_max_right ..)
    · rw [hout r hr hs, rise_of_notMem _ _ hs]

lemma Window.band (hf : Window a f) : IsBand {r | 0 < r ∧ f r ≠ a} := by
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨u, h'⟩ := eventually_atTop.mp hf.far

  refine ⟨measurableSet_Ioi.inter (measurableSet_eq_fun hf.measurable measurable_const).compl,
    ⟨l, hl, fun r hr => ?_⟩, ⟨u, fun r hr => ?_⟩⟩
  · exact mem_Ici.mpr <| le_of_not_gt fun hr' => hr.2 (h r hr.1 hr')
  · exact mem_Iic.mpr <| le_of_not_gt fun hr' => hr.2 (h' r hr'.le)

lemma Radial.integrable_of_support (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a) : Integrable (fun r => f r - a) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hint : Integrable (s.indicator (fun _ => M - a)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne)
  apply hint.mono' (hf.measurable.sub measurable_const).aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hr))]
  by_cases h : r ∈ s
  · simpa [indicator_of_mem h] using sub_le_sub_right (hM r hr) a
  · rw [indicator_of_notMem h, hout r hr h, sub_self]

lemma Radial.integrable (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hμ : ∀ l, 0 < l → μ (Ici l) < ∞) : Integrable (fun r => f r - a) μ := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici (hμ l hl)
    fun r hr hlo => h r hr (not_le.mp hlo)

lemma Window.logIntegrable (hf : Window a f) : Integrable (fun r => f r - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    fun _ hr hlo => by_contra fun hh => hlo ⟨hr, hh⟩

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) : Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · simpa [indicator_of_mem (mem_Ici.mpr hhi)] using hk r hr

end OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.Beal.Band

open Profile MeasureTheory

variable (I : Band)

lemma isBand : IsBand I := (isBand_Icc I.pos I.hi).subset Set.Ico_subset_Icc_self measurableSet_Ico

lemma measurableSet : MeasurableSet (I : Set ℝ) := I.isBand.measurable

lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top

lemma logHaar_real : logHaar.real I = I.len := by
  rw [Measure.real, coe_eq, measure_congr Ico_ae_eq_Icc, logHaar_Icc I.pos (I.pos.trans I.lt),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log I.pos I.lt.le)), I.len_eq]

lemma integrable_inv : IntegrableOn (fun r => r⁻¹) I logHaar :=
  (logHaar_integrableOn_Ici_inv I.pos).mono_set Set.Ico_subset_Ici_self

lemma integral_inv : ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Set.Ioi_sdiff_Ioi, setIntegral_sdiff measurableSet_Ioi (logHaar_integrableOn_Ioi_inv I.pos)
      (Set.Ioi_subset_Ioi I.lt.le),
    logHaar_integral_Ioi_inv I.pos, logHaar_integral_Ioi_inv (I.pos.trans I.lt),
      width, one_div, one_div]

/-- Rectangular profile. -/
def up (a t : ℝ) : ℝ → ℝ := rise a t I

open Classical in
/-- Profile with top height `t + c/r` on the band. -/
def lid (a t c : ℝ) (r : ℝ) : ℝ :=
  if r ∈ I then max a (t + c / r) else a

variable (a t c : ℝ) {r : ℝ}

lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t := rise_of_mem a t h

lemma up_of_notMem (h : r ∉ I) : I.up a t r = a := rise_of_notMem a t h

lemma window_up : Window a (I.up a t) := I.isBand.window_rise ..

lemma integral_up : ∫ r, I.up a t r - a ∂logHaar = I.len * (max a t - a) := by
  rw [up, integral_rise I.measurableSet, logHaar_real]

lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a (t + c / r) := ite_eq_left h

lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a := ite_eq_right h

lemma lid_le (r : ℝ) : I.lid a t c r ≤ max a (t + |c| / I.lo) := by
  by_cases h : r ∈ I
  · rw [I.lid_of_mem _ _ _ h]
    exact max_le_max_left _ (by gcongr; exact I.pos; exact le_abs_self c; exact h.1)
  · rw [I.lid_of_notMem _ _ _ h]
    exact le_max_left ..

lemma window_lid : Window a (I.lid a t c) := by
  classical
  refine I.isBand.window ?_ (fun _ _ h => I.lid_of_notMem _ _ _ h) ?_ _
    (fun r _ => I.lid_le _ _ _ _)
  · exact Measurable.ite I.measurableSet
      (measurable_const.max (measurable_const.add (measurable_const.div measurable_id')))
      measurable_const
  · intro r hr
    simpa only [I.lid_of_mem _ _ _ hr] using le_max_left ..

lemma lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  by_cases h : r ∈ I
  · rw [lid_of_mem _ _ _ _ h, up_of_mem _ _ _ h, zero_div, add_zero]
  · rw [lid_of_notMem _ _ _ _ h, up_of_notMem _ _ _ h]

lemma integral_lid (ht : ∀ r ∈ I, a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * (t - a) + c * I.width := by
  have e : (fun r => I.lid a t c r - a) = (I : Set ℝ).indicator (fun r => t - a + c * r⁻¹) := by
    funext r
    by_cases h : r ∈ I
    · rw [lid_of_mem _ _ _ _ h, max_eq_right (ht r h),
        Set.indicator_of_mem (show r ∈ (I : Set ℝ) from h), div_eq_mul_inv, add_sub_right_comm]
    · rw [lid_of_notMem _ _ _ _ h, sub_self, Set.indicator_of_notMem (show r ∉ (I : Set ℝ) from h)]
  rw [e, integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  · exact integrableOn_const I.logHaar_lt_top.ne
  · exact I.integrable_inv.const_mul _

end OAI.NumberTheory.Beal.Band

namespace OAI.NumberTheory.Beal.Profile

open Set

/-- Every positive frequency is in the set up to a power of `q`. -/
def Covers (q : ℝ) (s : Set ℝ) : Prop := ∀ r : ℝ, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.dilate (h : Covers q s) (ha : 0 < a) : Covers q ((fun r => a * r) ⁻¹' s) := fun r hr =>
  (h (a * r) (mul_pos ha hr)).imp fun _ h => mem_preimage.mpr (mul_left_comm a _ r ▸ h)

lemma _root_.OAI.NumberTheory.Beal.Band.covers (I : Band) (hq : 1 < q) (h : q * I.lo ≤ I.hi) :
    Covers q I := by
  intro r hr
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hr I.pos) hq
  have hq0 := zero_lt_one.trans hq
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ I.pos] at h₁
  rw [div_lt_iff₀ I.pos, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  exact ⟨(le_div_iff₀' (zpow_pos hq0 _)).mpr h₁,
    ((div_lt_iff₀' (zpow_pos hq0 _)).mpr h₂).trans_le h⟩

lemma Covers.finite_tail (h : Covers q s) (hq : 1 < q) (hs : IsBand s) :
    ∃ A > 0, ∀ D : ℝ, ∃ N : ℕ, ∀ r ∈ Icc A D, ∃ n < N, r / q ^ n ∈ s := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨l, u, hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt (max u 0)
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  refine ⟨A, hA0, fun D => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / l) hq
  rw [div_lt_iff₀ hl] at hN
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r (hA0.trans_le hr.1)
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : k ≤ 0 := by
    by_contra! hk0
    have hr' : r ≤ q ^ k * r :=
      le_mul_of_one_le_left (hA0.trans_le hr.1).le (one_le_zpow₀ hq.le hk0.le)
    exact (hr'.trans h₂).not_gt (hAu.trans_le hr.1)

  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk0
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine ⟨n, ?_, hk⟩
  rw [le_div_iff₀' (pow_pos hq0 _)] at h₁
  by_contra! hn
  exact hN.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hn) hl.le).trans
    (h₁.trans hr.2))

end OAI.NumberTheory.Beal.Profile
