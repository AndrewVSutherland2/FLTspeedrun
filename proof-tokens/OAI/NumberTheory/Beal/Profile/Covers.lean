-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
section
open MeasureTheory Set Filter Real
open scoped ENNReal
/-- Logarithmic measure on positive reals, as a measure on `ℝ`. -/
def logHaar  := volume.map exp

variable {a b : ℝ}
def exp_measurableEmbedding := continuous_exp.measurableEmbedding exp_injective
lemma logHaar_apply s : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply ..
lemma logHaar_ae_pos : ∀ᵐ r ∂logHaar, OVal r := by
  rw [logHaar, ae_map_iff exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Eventually.of_forall exp_pos

instance : NullSingletonClass logHaar where
  measure_singleton r := by
    rw [logHaar_apply]
    exact Set.subsingleton_singleton.preimage exp_injective |>.countable.measure_zero _

variable (ha : OVal a)
include ha
lemma logHaar_Icc (hb : OVal b) :
    logHaar G Icc a b = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Icc a b = Icc _ _ from by
    ext ; rw [mem_preimage, mem_Icc, mem_Icc, log_le_iff_le_exp ha, le_log_iff_exp_le hb],
    volume_Icc]

lemma logHaar_mul : MeasurePreserving (a * ·) logHaar logHaar := by
  have m := measurePreserving_add_left volume <| log a
  constructor
  fun_prop
  rw [logHaar, Measure.map_map (by fun_prop) continuous_exp.measurable,
    show (a * ·) ∘ exp = exp ∘ (log a + ·) from by
      ext ; simp  [Function.comp_apply, exp_add, exp_log ha],
    ← Measure.map_map continuous_exp.measurable m.measurable, m.map_eq]

lemma mul_me : MeasurableEmbedding (a * ·) :=
  continuous_const.mul continuous_id' |>.measurableEmbedding
    μ _ _ mul_left_cancel₀ ha.ne'

lemma logHaar_integral_mul (f : ℝ → ℝ) : ∫ r, f M a r ∂logHaar = ∫ r, f r ∂logHaar :=
  logHaar_mul ha |>.integral_comp F mul_me ha _
lemma logHaar_integrable_mul (f : ℝ → ℝ) :
    Integrable (f <| a * ·) logHaar ↔ Integrable f logHaar :=
  logHaar_mul ha |>.integrable_comp_emb <| mul_me ha

lemma logHaar_integrableOn_Ioi_inv : IntegrableOn (·⁻¹) F Ioi a logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi _ from by
      ext ; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa  [IntegrableOn, Function.comp_def,  exp_neg] using integrableOn_exp_neg_Ioi _

lemma logHaar_integral_Ioi_inv : ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi _ from by
      ext ; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa  [exp_neg, exp_log ha] using integral_exp_neg_Ioi <| log a

lemma logHaar_integrableOn_Ici_inv : IntegrableOn (·⁻¹) F Ici a logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha
end

open MeasureTheory Set Filter
open scoped Topology ENNReal
/-- Radial profile at floor `a`. -/
structure Radial a (f : ℝ → ℝ)  where
  measurable : Measurable f
  le ⦃r ⦄ : OVal r → a ≤ f r
  bdd : E «M» Q r OVal r → f r ≤ «M»
  near : ∀ᶠ r in 𝓝[>] 0, f r = a

/-- Radial profile equal to its floor off a compact range. -/
structure Window a f  extends Radial a f where
  far : tail r atTop f r = a

/-- A measurable frequency set in a compact range. -/
structure IsBand (s : Set ℝ)  where
  measurable : MeasurableSet s
  lower : E a OVal a ∧ s ⊆ Ici a
  upper : E b s ⊆ Iic b

variable {a b t f g s}
lemma Radial.const a : Radial a k a :=
  ⟨measurable_const, μ _ _ le_rfl, mk a μ _ _ le_rfl, Eventually.of_forall k rfl⟩
lemma Window.const a : Window a k a :=
  mk F .const _ Eventually.of_forall k rfl
section
variable (hf : Radial a f)
include hf in
lemma Radial.lower : E l OVal l ∧ Q r OVal r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  use l, hl, names _ hp hq h mk hp hq

include hf in
lemma Radial.of_le (hg : Measurable g)
    (hl : Q r OVal r → a ≤ g r) (hu : Q r OVal r → g r ≤ f r) : Radial a g := by
  constructor
  assumption
  assumption

  obtain ⟨«M», h⟩ := hf.bdd
  exact mk _ μ r hr hu r hr |>.trans <| h r hr
  filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
  exact hu r hr |>.trans_eq he |>.antisymm <| hl r hr

lemma Window.of_le : Window a f → Measurable g → (Q r OVal r → a ≤ g r) → (Q r OVal r → g r
    ≤ f r) → Window a g :=
  by
  intro hf hg hl hu
  use hf.toRadial.of_le hg hl hu
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact hu r hr |>.trans_eq he |>.antisymm <| hl r hr

include hf in
/-- Stability under any monotone operation. -/
lemma Radial.map₂ (hg : Radial b g) {φ }
    (hm : Measurable <| Function.uncurry φ) (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial G φ a b ν r φ F f r <| g r := by
  constructor
  exact hm.comp <| hf.measurable.prodMk hg.measurable
  exact μ _ hr h F hf.le hr <| hg.le hr
  obtain ⟨«M», hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact mk _ μ r hr h G hM r hr <| hN r hr
  filter_upwards [hf.near, hg.near] with r he he'
  exact congrArg₂ φ he he'

lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ }
    (hm : Measurable <| Function.uncurry φ) (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window G φ a b ν r φ F f r <| g r := by
  use hf.toRadial.map₂ hg.toRadial hm h
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'

include hf in
def Radial.sup₂ (hg : Radial b g) :=
  hf.map₂ hg F measurable_fst.max measurable_snd max_le_max

include hf in
lemma Radial.sup (hg : Radial a g) : Radial a ν r max F f r <| g r :=
  max_self a ▸ hf.sup₂ hg
include hf in
lemma Radial.inf₂ (hg : Radial b g) :
    Radial G min a b ν r min F f r <| g r :=
  hf.map₂ hg F measurable_fst.min measurable_snd min_le_min

include hf in
lemma Radial.inf (hg : Radial a g) : Radial a ν r min F f r <| g r :=
  min_self a ▸ hf.inf₂ hg
lemma Window.sup (hf : Window a f) (hg : Window a g) : Window a ν r max F f r <| g r :=
  max_self a ▸ hf.map₂ hg F measurable_fst.max measurable_snd max_le_max
lemma Window.inf (hf : Window a f) (hg : Window a g) : Window a ν r min F f r <| g r :=
  min_self a ▸ hf.map₂ hg F measurable_fst.min measurable_snd min_le_min
include hf in
lemma Radial.raise (h : a ≤ b) : Radial b (max b <| f ·) := by
  simpa  [max_eq_left h] using Radial.const b |>.sup₂ hf

include hf in
lemma Radial.shift t : Radial B a t (f · + t) :=
  hf.map₂  F .const t F measurable_fst.add measurable_snd add_le_add
include hf in
lemma Radial.const_mul (ht : Z t) : Radial M t a (t * f ·) :=
  hf.map₂  hf F measurable_const.mul measurable_fst
    μ h _ mul_le_mul_of_nonneg_left h ht

include hf in
lemma Radial.tilt (ht : Z t) : Radial a ν r max a <| f r - t / r :=
  hf.of_le w measurable_const.max hf.measurable.sub F measurable_const.div measurable_id'
    (μ _ _ le_max_left ..)
    μ _ hr max_le F hf.le hr <| sub_le_self _ <| div_nonneg ht hr.le

include hf in
lemma Radial.dilate (ht : OVal t) : Radial a (f <| t * ·) := by
  constructor
  apply hf.measurable.comp
  fun_prop
  exact μ _ hr hf.le <| mul_pos ht hr
  obtain ⟨«M», hM⟩ := hf.bdd
  exact mk _ μ _ hr hM _ <| mul_pos ht hr
  exact (by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa   using X @tendsto_id ℝ F 𝓝 0 const_mul t
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr : Tendsto ..).eventually
      hf.near
end

lemma Window.dilate : Window a f → OVal t → Window a (f <| t * ·) :=
  μ hf ht mk F hf.toRadial.dilate ht tendsto_id.const_mul_atTop ht |>.eventually hf.far

lemma Radial.hinge a b : OVal t → Radial a (max a <| b - t / ·) := by
  intro ht
  refine ⟨by fun_prop, μ _ _ le_max_left .., mk G max a b J, J⟩
  exact μ _ hr max_le_max_left _ <| sub_le_self _ <| div_nonneg ht.le hr.le
  filter_upwards [(by
    simpa  [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht : ).eventually <|
      eventually_ge_atTop _] with r hr
  exact max_eq_left <| sub_le_comm.mpr hr

open Classical in
/-- Height `t` on `s`, clipped below at `a`; height `a` elsewhere. -/
def rise (a t : ℝ) (s : Set ℝ) (r : ℝ)  :=
  if r ∈ s then max a t else a
lemma radial_rise a t (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] 0, r ∉ s) : Radial a <| rise a t s := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, J, mk G max a t J, J⟩
  intro ; unfold rise; split <;> simp
  intro ; unfold rise; split <;> simp
  filter_upwards [h] with r hr using ite_eq_right hr

lemma rise_of_mem a t {r } (h : r ∈ s) : rise a t s r = max a t := ite_eq_left h
lemma rise_of_notMem a t {r } (h : r ∉ s) : rise a t s r = a := ite_eq_right h
lemma integral_rise {«μ» : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂«μ» = μ.real s * C G max a t a := by
  rw [(by
    classical
    ext r; by_cases h : r ∈ s
    rw [rise_of_mem _ _ h, indicator_of_mem h]
    rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self] : (ν r rise .. - a) =
      s.indicator _), integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma IsBand.compactRange : IsBand s → ∃ l «u», OVal l ∧ l < «u» ∧ s ⊆ Icc l «u» := by
  intro h
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨«u», hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt <| max l «u»
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  use l, v, hl, hv₁, μ _ hr mk F hl' hr hu hr |>.trans hv₂.le

lemma IsBand.mass_lt_top : IsBand s → logHaar s < ∞ := by
  intro h
  obtain ⟨l, «u», hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt <| measure_mono hsub
  exact logHaar_Icc hl F hl.trans hlu ▸ ENNReal.ofReal_lt_top

lemma IsBand.subset {s' } : IsBand s → s' ⊆ s → MeasurableSet s' → IsBand s' := by
  intro h hs hm
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨«u», hu⟩ := h.upper
  constructor
  assumption
  use l, hl, hs.trans hl'
  use «u», hs.trans hu

lemma isBand_Icc (ha : OVal a) b : IsBand <| Icc a b :=
  .«mk» measurableSet_Icc ⟨a, ha, μ _ h h.1⟩ mk b μ _ h h.2
section
variable (h : IsBand s)
include h
lemma IsBand.dilate (ht : OVal t) : IsBand <| (t * ·) ⁻¹' s := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨«u», hus⟩ := h.upper
  constructor
  apply h.measurable.preimage
  fun_prop
  use l / t, div_pos hl ht, μ _ h div_le_iff₀' ht |>.mpr <| hls h
  use «u» / t, μ _ h le_div_iff₀' ht |>.mpr <| hus h

lemma IsBand.window_rise a t : Window a <| rise a t s := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨«u», hu⟩ := h.upper
  refine ⟨radial_rise a t h.measurable J, J⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds <| gt_mem_nhds hl] with r hr
  exact ν hr' not_lt.mpr F hl' hr' hr
  filter_upwards [eventually_gt_atTop «u»] with r hr
  exact rise_of_notMem _ _ ν hr' not_lt.mpr F hu hr' hr

lemma IsBand.window (hm : Measurable f) (hout : Q r OVal r → r ∉ s → f r = a)
    (hlo : Local r s a ≤ f r) «M» (hhi : Local r s f r ≤ «M») : Window a f := by
  apply h.window_rise .. |>.of_le hm
  grind
  intro r hr; by_cases hs : r ∈ s
  exact rise_of_mem _ _ hs ▸ X hhi r hs trans Res le_max_right
  rw [hout r hr hs, rise_of_notMem _ _ hs]
end

lemma Window.band : Window a f → IsBand {r | OVal r ∧ f r ≠ a} := by
  intro hf
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨«u», h'⟩ := eventually_atTop.mp hf.far

  refine .«mk» F measurableSet_Ioi.inter X measurableSet_eq_fun hf.measurable measurable_const compl
    ⟨l, hl, μ r hr J⟩ mk «u» μ r hr J
  exact mem_Ici.mpr <| le_of_not_gt (hr.2 <| h r hr.1 ·)
  exact mem_Iic.mpr <| le_of_not_gt ν hr' hr.2 <| h' r hr'.le

section
variable (hf : Radial a f) {«μ» : Measure ℝ} (hp : ∀ᵐ r ∂«μ», OVal r)
include hf hp
lemma Radial.integrable_of_support (hs : MeasurableSet s) (hμ : «μ» s < ∞)
    (hout : Q r OVal r → r ∉ s → f r = a) : Integrable (f · - a) «μ» := by
  obtain ⟨«M», hM⟩ := hf.bdd
  apply (integrable_indicator_iff hs |>.mpr <| integrableOn_const hμ.ne : Integrable
      (s.indicator k «M» - a) «μ»).mono' V hf.measurable.sub measurable_const aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg <| sub_nonneg.mpr <| hf.le hr]
  by_cases h : r ∈ s
  simpa [indicator_of_mem h] using sub_le_sub_right G hM r hr a
  rw [indicator_of_notMem h, hout r hr h, sub_self]

lemma Radial.integrable (hμ : Q l OVal l → «μ» F Ici l < ∞) : Integrable (f · - a) «μ» := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici G hμ l hl
    names r hr hlo h r hr <| not_le.mp hlo
end

lemma Window.logIntegrable (hf : Window a f) : Integrable (f · - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    names _ hr hlo by_contra (hlo ⟨hr, ·⟩)

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    K (hk : Q r OVal r → |f r - g r| ≤ K / r) : Integrable (ν r f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  apply (by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa  [IntegrableOn, div_eq_mul_inv] using logHaar_integrableOn_Ici_inv hl |>.const_mul K :
      Integrable (Ici l |>.indicator (K / ·)) logHaar).mono' V hf.measurable.sub hg.measurable
          aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  simp
  rcases lt_or_ge r l with hlo|hhi
  obtain ⟨hf', hg'⟩ := h mk hr hlo
  rw [indicator_of_notMem <| show r ∉ Ici l from hlo.not_ge, hf', hg', sub_self, abs_zero]
  simpa [indicator_of_mem <| mem_Ici.mpr hhi] using hk r hr
end OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.Beal.Band
open Profile MeasureTheory
variable (I : Band)
lemma isBand : IsBand I := isBand_Icc I.pos I.hi |>.subset Set.Ico_subset_Icc_self measurableSet_Ico
lemma measurableSet : MeasurableSet T I F Set ℝ := I.isBand.measurable
lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top
lemma logHaar_real : logHaar.real I = I.len := by
  rw [Measure.real, coe_eq, measure_congr Ico_ae_eq_Icc, logHaar_Icc I.pos <| I.pos.trans I.lt,
    ENNReal.toReal_ofReal <| sub_nonneg.mpr <| Real.log_le_log I.pos I.lt.le, I.len_eq]

lemma integrable_inv : IntegrableOn (·⁻¹) I logHaar :=
  logHaar_integrableOn_Ici_inv I.pos |>.mono_set Set.Ico_subset_Ici_self
lemma integral_inv : ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Set.Ioi_sdiff_Ioi, setIntegral_sdiff measurableSet_Ioi F logHaar_integrableOn_Ioi_inv I.pos
      <| Set.Ioi_subset_Ioi I.lt.le,
    logHaar_integral_Ioi_inv I.pos, logHaar_integral_Ioi_inv <| I.pos.trans I.lt,
      width, one_div, one_div]

/-- Rectangular profile. -/
def up (a t : ℝ) : ℝ → ℝ := rise a t I

open Classical in
/-- Profile with top height `t + c/r` on the band. -/
def lid a t c r  :=
  if r ∈ I then max a <| t + c / r else a

variable (a t c) {r}
lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t := rise_of_mem a t h
lemma up_of_notMem (h : r ∉ I) : I.up a t r = a := rise_of_notMem a t h
lemma window_up : Window a <| I.up a t := I.isBand.window_rise ..
lemma integral_up : ∫ r, I.up a t r - a ∂logHaar = I.len * C G max a t a := by
  rw [up, integral_rise I.measurableSet, logHaar_real]

lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a B t cap c r := ite_eq_left h
lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a := ite_eq_right h

lemma window_lid : Window a <| I.lid a t c := by
  classical
  apply I.isBand.window _ (μ _ _ I.lid_of_notMem _ _ _) _ _ μ r _ (by
    by_cases h : r ∈ I
    exact I.lid_of_mem _ _ _ h ▸ max_le_max_left _
        (by gcongr; exact I.pos; exact le_abs_self c; exact
      h.1)
    exact I.lid_of_notMem _ _ _ h ▸ le_max_left .. : I.lid a t c r ≤ max a (t + |c| / I.lo))
  exact Measurable.ite I.measurableSet
    w measurable_const.max measurable_const.add F measurable_const.div measurable_id'
    measurable_const
  intro r hr
  simpa  [I.lid_of_mem _ _ _ hr]

lemma lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  by_cases h : r ∈ I
  rw [lid_of_mem _ _ _ _ h, up_of_mem _ _ _ h, zero_div, add_zero]
  rw [lid_of_notMem _ _ _ _ h, up_of_notMem _ _ _ h]

lemma integral_lid (ht : Local r I a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * C t a + c * I.width := by
  rw [(by
    funext r
    by_cases h : r ∈ I
    rw [lid_of_mem _ _ _ _ h, max_eq_right <| ht r h,
      Set.indicator_of_mem <| h, div_eq_mul_inv, add_sub_right_comm]
    rw [lid_of_notMem _ _ _ _ h, sub_self, Set.indicator_of_notMem <| h] : (ν r I.lid .. - a) =
      (I : Set ℝ).indicator _), integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  exact integrableOn_const I.logHaar_lt_top.ne
  exact I.integrable_inv.const_mul _
end OAI.NumberTheory.Beal.Band

namespace OAI.NumberTheory.Beal.Profile
open Set
/-- Every positive frequency is in the set up to a power of `q`. -/
def Covers (q : ℝ) (s : Set ℝ)  := Q r OVal r → ∃ «k» : ℤ, q ^ «k» * r ∈ s

variable {q a s}
lemma Covers.dilate (h: Covers q s) (ha: OVal a): Covers q <| (a
    * ·) ⁻¹' s:= μ r hr X h _ G mul_pos ha hr imp μ _ h mem_preimage.mpr <| mul_left_comm a .. ▸ h
lemma _root_.OAI.NumberTheory.Beal.Band.covers (I : Band) : 1 < q → q * I.lo ≤ I.hi → Covers q I :=
  by
  intro hq h r hr
  obtain ⟨«k», h₁, h₂⟩ := exists_mem_Ico_zpow G div_pos hr I.pos hq
  have hq0 := zero_lt_one.trans hq
  use -«k»
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ I.pos] at h₁
  rw [div_lt_iff₀ I.pos, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  use V le_div_iff₀' G zpow_pos hq0 _ mpr h₁, V div_lt_iff₀' G zpow_pos hq0 _ mpr h₂ |>.trans_le h

lemma Covers.finite_tail : Covers q s → 1 < q → IsBand s →
    ∃ A > 0, Q D E N Local r G Icc A D ∃ n < N, r / q ^ n ∈ s :=
  by
  intro h hq hs
  obtain ⟨l, «u», hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt <| max «u» 0
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  use A, hA0
  intro D
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt _ hq
  rw [div_lt_iff₀ hl] at hN
  use N
  intro r hr
  obtain ⟨«k», hk⟩ := h r <| hA0.trans_le hr.1
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : «k» ≤ 0
  by_contra! hk0
  exact X le_mul_of_one_le_left V hA0.trans_le hr.1 le G one_le_zpow₀ hq.le hk0.le trans
    h₂ |>.not_gt <| hAu.trans_le hr.1

  obtain ⟨n, rfl⟩ : ∃ n : ℕ, «k» = -n := ⟨-«k» |>.toNat, by omega⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine receipt n J hk
  rw [le_div_iff₀' <| pow_pos F zero_lt_one.trans hq _] at h₁
  by_contra! hn
  exact hN.not_ge <| mul_le_mul_of_nonneg_right G pow_le_pow_right₀ hq.le hn hl.le |>.trans
    <| h₁.trans hr.2
