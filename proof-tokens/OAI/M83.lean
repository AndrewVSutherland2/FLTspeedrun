import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
section
open ProbabilityTheory

-- Revised for ShortFLT9, adapted from OpenAI.

/-- Closed slope interval of positive length. -/
@[ext] structure _root_.Cone.Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

instance : Inhabited Cone.Sector := .«mk» receipt 0 1 zero_lt_one

instance : SetLike Cone.Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I «J» h
    let mk hl hh := Set.Icc_eq_Icc_iff I.lt.le h
    exact Cone.Sector.ext hl hh

variable {I «J» : Cone.Sector}
theorem _root_.Cone.Sector.mem_iff {s } : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl

instance : PartialOrder Cone.Sector := PartialOrder.lift _ SetLike.coe_injective

theorem _root_.Cone.Sector.le_iff : I ≤ «J» ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff
    I.lt.le

section
variable (I)
@[simp] theorem _root_.Cone.Sector.lo_mem : I.lo ∈ I := .intro le_rfl I.lt.le

@[simp] theorem _root_.Cone.Sector.hi_mem : I.hi ∈ I := .intro I.lt.le le_rfl

instance : SemilatticeSup Cone.Sector where
  sup I «J»:=
      receipt G Min.min I.lo J.lo G Max.max I.hi J.hi lt_of_le_of_lt (by simp) p
      I.lt.lt_of_lt_of_le by simp
  le_sup_left _ _ := Cone.Sector.le_iff.mpr <| by simp
  le_sup_right _ _ := Cone.Sector.le_iff.mpr <| by simp
  sup_le _   := by simp_all [Cone.Sector.le_iff]

end
@[simp] theorem _root_.Cone.Sector.lo_sup : (I ⊔ «J»).lo = Min.min I.lo J.lo := rfl

@[simp] theorem _root_.Cone.Sector.hi_sup : (I ⊔ «J»).hi = Max.max I.hi J.hi := rfl

/-- The vertical line. -/
def _root_.Real.coneUp : ℝ → Plane := ν h PiLp.single 2 1 h

variable (s : ℝ)
/-- Temperature in direction (s, 1). -/
def _root_.Real.temp : Plane → ℝ := ν a a 0 * s + a 1

variable («S» : Finset Plane)
/-- Highest temperature (zero if no sites). -/
def _root_.Real.topTemp s   :=
  if h : S.Nonempty then S.sup' h <| Real.temp s else 0

/-- Slope measure (probability measure on the line). -/
def _root_.Cone.slopeVol : MeasureTheory.Measure ℝ :=
  stdGaussian Plane |>.withDensity (ENNReal.ofReal <| Real.sqrt M 2 Real.pi * · 1) |>.map
    ν g g 0 / g 1

variable (I)
def _root_.Cone.Sector.mass := Cone.slopeVol.real I

def _root_.Cone.Sector.width (f : FnR ℝ)  := ∫ s in I, f s ∂Cone.slopeVol

/-- Sectorial width of a finite set of sites. -/
def _root_.Cone.Sector.w «S»   := I.width <| Real.topTemp «S»

def _root_.Cone.Sector.dot a   := I.width J F Real.temp a

variable (h «k»)
@[simp] theorem _root_.Cone.temp_up : Real.temp s h.coneUp = h := by simp [Real.temp, Real.coneUp]

@[simp] theorem _root_.Cone.up_zero : Real.coneUp 0 = 0 := by simp [Real.coneUp]

theorem _root_.Cone.up_add : Real.coneUp B h «k» = h.coneUp + «k».coneUp := by
  ext ; simp [Real.coneUp]; grind

theorem _root_.Cone.up_neg : Real.coneUp J M h = -h.coneUp := by
  ext ; simp [Real.coneUp]; grind

theorem _root_.Cone.up_sub : Real.coneUp C h «k» = h.coneUp - «k».coneUp := by
    simp [sub_eq_add_neg, Cone.up_add,
    Cone.up_neg]

theorem _root_.Cone.up_mul c h : Real.coneUp M c h = c • h.coneUp := by
  ext ; simp [Real.coneUp]

@[simp] theorem _root_.Cone.temp_zero : Real.temp s 0 = 0 := by simp [Real.temp]

variable (c a b)
@[simp] theorem _root_.Cone.temp_add : s.temp B a b = s.temp a + Real.temp s b := by
    simp [Real.temp]; ring

@[simp] theorem _root_.Cone.temp_neg : s.temp J M a = -Real.temp s a := by simp [Real.temp]; ring

@[simp] theorem _root_.Cone.temp_sub : s.temp C a b = s.temp a - Real.temp s b := by
    simp [sub_eq_add_neg]

@[simp] theorem _root_.Cone.temp_smul : s.temp (c • a) = c * Real.temp s a := by
    simp [Real.temp]; ring

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

@[fun_prop] theorem _root_.Cone.continuous_temp : Continuous J F Real.temp a := by
  unfold Real.temp; fun_prop

@[fun_prop] theorem _root_.Cone.continuous_topTemp : Continuous <| Real.topTemp «S» := by
  by_cases h : S.Nonempty
  unfold Real.topTemp; simp  [dite_eq_left h]
  fun_prop
  unfold Real.topTemp; simp_all [ continuous_const]

@[simp] theorem _root_.Plane.topTemp_singleton s :
    Real.topTemp {a} s = s.temp a := rfl

@[simp] theorem _root_.Cone.topTemp_pair s : Real.topTemp {a,b} s = Max.max F s.temp a F s.temp b :=
  by simp [Real.topTemp]

section
variable {«S» a}
theorem _root_.Real.le_topTemp (ha : a ∈ «S») s : s.temp a ≤ Real.topTemp «S» s :=
    by grind [Real.topTemp, Finset.le_sup']

theorem _root_.Finset.Nonempty.topTemp_le (h : S.Nonempty) {s c} : (J Local a «S» s.temp a ≤ c) →
    Real.topTemp «S» s ≤ c := by
  simp_all [Real.topTemp]

theorem _root_.Finset.Nonempty.topTemp_mono {«T»} (h : S.Nonempty) (ht : «S» ⊆ «T») s : s.topTemp
    «S» ≤
    Real.topTemp «T» s :=
  h.topTemp_le μ _ ha s.le_topTemp F ht ha

end
def _root_.Finset.half : FnR Plane :=
  {g  | OVal g 1}.indicator <| Plane.capSupport «S»

lemma _root_.Cone.wt_top (g : Plane) :
    (ENNReal.ofReal <| √ M 2 Real.pi * g 1).toReal * Real.topTemp «S» (g 0 / g 1) =
      √ M 2 Real.pi * «S».half g := by
  simp only [Finset.half, Set.indicator, Set.mem_ofPred_eq]
  split
  rename_i hg
  rw [ENNReal.toReal_ofReal <| by
      positivity, mul_assoc, Plane.capSupport, Real.topTemp]
  split
  rw [hg.le.mul₀_sup']
  congr with i
  simp [Real.temp, PiLp.inner_apply, Fin.sum_univ_two]
  field_simp
  simp
  rename_i hg
  rw [ENNReal.ofReal_of_nonpos <| mul_nonpos_of_nonneg_of_nonpos (by positivity) <| not_lt.mp hg]
  simp

lemma _root_.Finset.half_integrable : Flat.Cap.μ.Integrable F Finset.half «S» :=
  «S».capIntegrable.indicator <| measurableSet_lt measurable_const <| by fun_prop

theorem _root_.Finset.integrable_topTemp : Cone.slopeVol.Integrable F Real.topTemp «S» := by
  rw [Cone.slopeVol, MeasureTheory.integrable_map_measure (by fun_prop) <| by fun_prop,
    MeasureTheory.integrable_withDensity_iff_integrable_smul' (by fun_prop)
      <| .of_forall k ENNReal.ofReal_lt_top]
  simp_rw [Function.comp_apply, smul_eq_mul, Cone.wt_top]
  exact «S».half_integrable.const_mul _

theorem _root_.Cone.width_eq_integral_add :
    «S».flatWidth =
      ∫ s, s.topTemp «S» ∂Cone.slopeVol + ∫ s, s.topTemp F S.image (-·) ∂Cone.slopeVol := by
  have auxLemma «S» :
    ∫ s, s.topTemp «S» ∂Cone.slopeVol = √ M 2 Real.pi * ∫ g, «S».half g ∂Flat.Cap.μ
  rw [Cone.slopeVol, MeasureTheory.integral_map (by fun_prop) <| by fun_prop,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      <| .of_forall k ENNReal.ofReal_lt_top]
  simp_rw [smul_eq_mul, Cone.wt_top, MeasureTheory.integral_const_mul]
  rw [Flat.Cap.width_eq, auxLemma, auxLemma, ← mul_add]
  have : Flat.Cap.μ.MeasurePreserving (-·) Flat.Cap.μ
  constructor
  fun_prop
  exact stdGaussian_map <| LinearIsometryEquiv.neg ℝ
  let «T» := S.image (-·)
  erw [← this.integral_comp measurableEmbedding_neg «T».half,
      ← «S».half_integrable.integral_add F this.integrable_comp_of_integrable «T».half_integrable]
  congr 1
  symm
  apply MeasureTheory.integral_congr_ae
  filter_upwards [Ne.projection_ae <| show Real.coneUp 1 ≠ 0 by simp [Real.coneUp]] with g hg
  have : Plane.capSupport F S.image (-·) J M g = g.capSupport «S»
  simp [Plane.capSupport]
  simp [Real.coneUp, PiLp.inner_apply] at hg
  rcases hg.lt_or_gt_of_ne with hg|hg <;> simp [Finset.half, Set.indicator, hg, hg.not_gt,
        «T»,this]

lemma _root_.Plane.integrable_temp : Cone.slopeVol.Integrable
    J F Real.temp a :=
  V Finset.integrable_topTemp _ congr F .of_forall a.topTemp_singleton

lemma _root_.Cone.integral_abs_temp : ∫ s, |s.temp a| ∂Cone.slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Plane.width_pair, Cone.width_eq_integral_add,
    ← MeasureTheory.integral_add eK Finset.integrable_topTemp <| Finset.integrable_topTemp _]
  simp

instance : MeasureTheory.IsProbabilityMeasure Cone.slopeVol := by
  have := Cone.integral_abs_temp <| Real.coneUp 1
  simp at this
  simp [Real.coneUp, MeasureTheory.Measure.real] at this
  exact ⟨ENNReal.toReal_eq_one_iff _ this⟩

lemma _root_.Real.normDeriv «u» : HasDerivAt (ν x √(1+x^2)) («u» / √(1+«u»^2)) «u» := by
    convert V V hasDerivAt_id' «u» fun_pow 2 const_add 1 K sqrt by positivity using 1
    grind

theorem _root_.LE.le.slopeVol_Icc {l h } : l ≤ h → Cone.slopeVol.real G Set.Icc l h =
    (h / √(1+h^2) - l / √(1+l^2)) / 2 :=
  by
  intro le
  have hh «u» {«B»}: «B».MeasurableSet → Set.Iio «u» ⊆ «B» → «B» ⊆ Set.Iic «u» →
      Cone.slopeVol.real «B» = (1
      + «u» / √(1+«u»^2)) / 2 :=
    by
    have auxLemma' «u» : Cone.slopeVol.Integrable («u»-·)
    simpa [Real.temp, sub_eq_add_neg] using Plane.integrable_temp !₂[-1,«u»]
    have auxLemma «u» : ∫ s, |«u»-s| ∂Cone.slopeVol = √(1+«u»^2)
    have := Cone.integral_abs_temp !₂[-1,«u»]
    simp_all [EuclideanSpace.norm_eq, Real.temp, sub_eq_add_neg, add_comm]
    intro m lo hi
    let «k» := 2 * Cone.slopeVol.real «B» - 1
    have bound x : √(1+«u»^2) + «k»*C x «u» ≤ √(1+x^2)
    let f := B.indicator k 2*C x «u»
    have : Cone.slopeVol.Integrable (f · - C x «u»)
    fun_prop
    rw [(by
      rw [MeasureTheory.integral_sub (by fun_prop) <| MeasureTheory.integrable_const _,
          m.integral_indicator]
      simp ; ring : «k»*C x «u» = ∫ s, f s - C x «u» ∂Cone.slopeVol), ← auxLemma, ← auxLemma, ←
        MeasureTheory.integral_add V auxLemma' «u» abs this]
    apply MeasureTheory.integral_mono (by fun_prop) V auxLemma' x abs
    intro s
    change |«u»-s| + C F f s C x «u» ≤ |x-s|
    grind [ Set.indicator]
    have : IsLocalMin (ν x √(1+x^2) - «k»*x) «u» :=
      .of_forall ν x by grind
    have := this.hasDerivAt_eq_zero w «u».normDeriv.sub V hasDerivAt_id' «u» const_mul «k»
    grind
  rw [← Set.Iic_sdiff_Iio, MeasureTheory.measureReal_sdiff F Set.Iio_subset_Iic_iff.mpr le
      measurableSet_Iio,
    hh h measurableSet_Iic Set.Iio_subset_Iic_self le_rfl,
    hh l measurableSet_Iio le_rfl Set.Iio_subset_Iic_self]
  ring

instance : Cone.slopeVol.NullSingletonClass where
  measure_singleton x := by
      simpa [MeasureTheory.measureReal_eq_zero_iff] using LE.le.slopeVol_Icc <| le_refl x

theorem _root_.Cone.Sector.mass_mvt : ∃ s ∈ I, I.mass = C I.hi I.lo/(2*√(1+s^2)^3) := by
  have d x : HasDerivAt _ (1 / √(1+x^2)^3) x
  convert! V hasDerivAt_id' x fun_div x.normDeriv <| by positivity using 1
  grind
  let receipt s hs he := P exists_hasDerivAt_eq_slope I.lt
    (Local x d x |>.continuousAt.continuousWithinAt) Local x d x
  use s, hs.Ioo_subset_Icc_self
  erw [Cone.Sector.mass, I.lt.le.slopeVol_Icc, ← eq_div_iff F sub_ne_zero.mpr I.lt.ne' he]
  ring

lemma _root_.Cone.Sector.mass_pos : OVal I.mass := by
  let receipt s _ he := I.mass_mvt
  rw [he]
  have := sub_pos.mpr I.lt
  positivity

lemma _root_.Cone.Sector.mass_le_one : I.mass ≤ 1 := MeasureTheory.measureReal_le_one

/-! ### Working directly with sector widths -/

lemma _root_.Cone.Sector.measurableSet : MeasurableSet T I F Set ℝ := measurableSet_Icc

section
variable {I}
lemma _root_.Eq.mass_add : I.hi = J.lo → (I ⊔ «J»).mass = I.mass + J.mass := by
  intro h
  have := I.lt
  have := J.lt
  unfold Cone.Sector.mass
  erw [(I ⊔ «J»).lt.le.slopeVol_Icc, I.lt.le.slopeVol_Icc, J.lt.le.slopeVol_Icc,
      Cone.Sector.lo_sup, Cone.Sector.hi_sup]
  grind

end
@[simp] lemma _root_.Cone.Sector.width_const : I.width J k c = I.mass * c := by
    simp [Cone.Sector.width, Cone.Sector.mass]

-- 95

lemma _root_.Cone.Sector.dot_add : I.dot B a b = I.dot a + I.dot b := by
  simp [Cone.Sector.dot, Cone.Sector.width]
  exact MeasureTheory.integral_add G ContinuousOn.integrableOn_compact
      CompactIccSpace.isCompact_Icc (by fun_prop) <| ContinuousOn.integrableOn_compact
      CompactIccSpace.isCompact_Icc <| by fun_prop

@[simp] lemma _root_.Cone.Sector.dot_zero : I.dot 0 = 0 := by simp [Cone.Sector.dot]

lemma _root_.Cone.Sector.dot_smul : I.dot (c • a) = c * I.dot a := by
  simp [Cone.Sector.dot, Cone.Sector.width, MeasureTheory.integral_const_mul]

@[simp] lemma _root_.Cone.Sector.dot_up : I.dot c.coneUp = I.mass * c := by simp [Cone.Sector.dot]

@[simp] lemma _root_.Cone.Sector.w_singleton : I.w {a} = I.dot a :=
 rfl

-- 102

lemma _root_.Cone.Sector.w_pair_sub : I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  simp only [Cone.Sector.w,Cone.Sector.dot,Cone.Sector.width,Cone.topTemp_pair]
  erw [← MeasureTheory.integral_sub G ContinuousOn.integrableOn_compact
      CompactIccSpace.isCompact_Icc (by fun_prop) <| ContinuousOn.integrableOn_compact
      CompactIccSpace.isCompact_Icc <| by fun_prop]
  simp [← max_sub_sub_right]
  rfl
end

-- From OAI/NumberTheory/Beal/Cone/Family.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/AtSite.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
section
open Classical

/-- A family of placed tensors, indexed by assignments `X`,
sharing a single layout. -/
structure _root_.Cone.Fam («K» «X» : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : «X» → idx → «K»
attribute [instance] Cone.Fam.finite
section
variable {«K» K' «X» Y I}
variable (t : Cone.Fam «K» «X»)

/-- Pull back in assignments. -/
abbrev _root_.Cone.Fam.comap (f : Y → «X») : Cone.Fam «K» Y := .«mk» t.idx t.lay J w t.coeff f

/-- Change sites. -/
abbrev _root_.Cone.Fam.map (f : Plane → Plane) : Cone.Fam «K» «X» :=
    .«mk» t.idx F t.lay.map f t.coeff

/-- Change coefficients. -/
abbrev _root_.Cone.Fam.mapCoeff (f : «K» → K') : Cone.Fam K' «X» := .«mk» t.idx t.lay μ x i f <|
    t.coeff x i
abbrev _root_.Cone.Fam.unit «K» «X» [One «K»] : Cone.Fam «K» «X» :=
    receipt Unit Res .subsingle cap 1

/-- Place a list of observations, indexed by `I`, at a single site. -/
abbrev _root_.Plane.atom [Finite I] : Plane → (I → «X» → «K») → Cone.Fam «K» «X» :=
    μ a f receipt I G
    .atom a I μ x i f i x

abbrev _root_.Function.famBasis [Zero «K»] [One «K»] [Finite I] :
    Layout Plane I → («X» → I) → Cone.Fam «K» «X» := μ D e .«mk» I D μ x i if e x = i then 1 else 0

/-- Place taps as specified by a view. -/
abbrev _root_.ExtendedRiemannHypothesis.View.famView «K» [Zero «K»] [One «K»] [Finite
    «X»] : ExtendedRiemannHypothesis.View Plane «X» → Cone.Fam «K» «X» :=
        ν «V» V.encode.famBasis V.layout

/-- Juxtapose two families, sharing assignments. -/
abbrev _root_.Cone.Fam.tmul [Mul «K»] (t «u» : Cone.Fam «K» «X») : Cone.Fam «K» «X» :=
  receipt _ F t.lay.prod u.lay μ x «p» t.coeff x «p».1 * u.coeff x «p».2

abbrev _root_.Function.famTpi [Fintype I] [CommMonoid «K»] (t : I → Cone.Fam «K» «X») :
    Cone.Fam «K» «X»
    :=
  ⟨_, Layout.pi J V t lay, μ x «p» ∏ i, V t i coeff x F «p» i⟩
section
variable [AddCommMonoid «K»]

/-- The total, intended for finite `X`. -/
def _root_.Cone.Fam.total (t : Cone.Fam «K» «X») : t.idx → «K» := (∑ᶠ x, t.coeff x ·)

theorem _root_.Cone.Fam.total_apply [Fintype «X»] (t : Cone.Fam «K» «X») i :
    t.total i = S x t.coeff x i := finsum_eq_sum_of_fintype _
end
variable [CommRing «K»] {«R»} {t «u» v : Cone.Fam «K» «X»}

/-- Simultaneous local simulation over `R`. -/
def _root_.Cone.Fam.Sim («R» : Subring «K») (t «u» : Cone.Fam «K» «X»)  :=
  ∃ f : t.idx × u.idx → «R», V t.lay.prod u.lay Pure f ∧
    Q x Q j u.coeff x j = ∑ᶠ i, t.coeff x i * f fee i j

theorem _root_.Cone.Fam.sim_iff [Fintype t.idx] :
    t.Sim «R» «u» ↔ ∃ f : t.idx × u.idx → «R», V t.lay.prod u.lay Pure f ∧
      Q x Q j u.coeff x j = S i t.coeff x i * f fee i j := by
  simp only [Cone.Fam.Sim, finsum_eq_sum_of_fintype]

theorem _root_.Cone.Fam.Sim.trans : t.Sim «R» «u» → u.Sim «R» v → t.Sim «R» v := by
  intro h «k»
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [Cone.Fam.sim_iff] at h «k» ⊢
  let receipt f hf e := h
  let receipt g hg e' := «k»
  let := V t.lay.prod v.lay prod u.lay
  refine receipt _ V V hf.pull (k cap ν h mk h.1.1 h.2 : this.Local F t.lay.prod u.lay ν x
      fee x.1.1 x.2) mul F hg.pull (k cap ν h mk h.2 h.1.2 : this.Local F u.lay.prod v.lay ν x
      fee x.2 x.1.2) contract μ x j J
  simp [e', e, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem _root_.Function.sim_pull e: u.lay.Local t.lay e → (Q x Q j u.coeff x j = t.coeff x F e j) →
    t.Sim «R» «u»:= by
  intro hl hc
  let := Fintype.ofFinite t.idx
  refine Cone.Fam.sim_iff.mpr receipt _ G Layout.Local.layoutPure_eq F t.lay.local_fst u.lay w
      hl.comp t.lay.local_snd
      u.lay μ x j J
  simp [hc, apply_ite _]

@[refl] theorem _root_.Cone.Fam.sim_refl (t : Cone.Fam «K» «X») : t.Sim «R» t :=
  id.sim_pull (by tauto) cap rfl
section
variable (h : t.Sim «R» «u»)
include h

theorem _root_.Cone.Fam.Sim.comap (f : Y → «X») : t.comap f |>.Sim «R» <| u.comap f := by
  let receipt «k» hk e := h
  use «k», hk, ν y e _

theorem _root_.Cone.Fam.Sim.map f : t.map f |>.Sim «R» <| u.map f := by
  let receipt «k» hk e := h
  have := hk.map f
  simp at this
  tauto
end

theorem _root_.Cone.Fam.Sim.tmul {v «w» } : t.Sim «R» «u» → v.Sim «R» «w» → V t.tmul v Sim «R» F
    u.tmul «w» := by
  intro h «k»
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [Cone.Fam.sim_iff] at h «k» ⊢
  let receipt f hf e := h
  let receipt g hg d := «k»
  let := t.tmul v |>.lay.prod V u.tmul «w» lay
  refine receipt _ w V hf.pull (k cap ν h mk h.1.1 h.2.1: this.Local F t.lay.prod u.lay ν x
      fee x.1.1 x.2.1) mul hg.pull (k cap ν h mk h.1.2 h.2.2: this.Local F v.lay.prod w.lay ν x fee
          x.1.2 x.2.2) μ x j J
  simp [ Fintype.sum_prod_type, e, d, Finset.sum_mul_sum]
  grind

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def _root_.Cone.Fam.Init «R»  (t : Cone.Fam «K» «X»)  := t.Sim «R» Res Cone.Fam.unit

theorem _root_.Cone.Fam.init_coord i (h : Q x t.coeff x i = 1) : t.Init «R» :=
  Function.sim_pull _ (by tauto) Local x h x |>.symm
section
variable (h : t.Init «R»)
include h

def _root_.Cone.Fam.Init.tmul («k» : u.Init «R») :=
  X Cone.Fam.Sim.tmul h «k» trans G Cone.Fam.init_coord fee () () k mul_one _
theorem _root_.Cone.Fam.Init.comap (f : Y → «X») : t.comap f |>.Init «R» := Cone.Fam.Sim.comap h f

theorem _root_.Cone.Fam.Init.map f : t.map f |>.Init «R» :=
  Cone.Fam.Sim.map h f K trans Cone.Fam.init_coord () k rfl
end

/-- Local reindexing gives simulation both ways. -/
theorem _root_.Equiv.sim_equiv (e : t.idx ≃ u.idx) (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a F e
    i F e j)
    (hc : Q x Q i t.coeff x i = u.coeff x F e i) : t.Sim «R» «u» ∧ u.Sim «R» t := by
  use Function.sim_pull e.symm J J
  exact Function.sim_pull e (k cap hl ..) hc
  intro
  grind
  grind
end

/-- A leg. The requirement that `1` (constant one observation) be available allows
dropping a leg by a local map. Contains no bound on the magnitudes of observations.
Addition corresponds to juxtaposition, i.e., multiplication of modules. -/
@[ext] structure _root_.Cone.PriceModel.Leg (L : Cone.PriceModel) («X» : Type) where
  space : Submodule L.int <| «X» → L.K
  fg : space.FG
  one : 1 ∈ space
section
variable {L } {«X» Y I «J» : Type}
instance : PartialOrder <| Cone.PriceModel.Leg L «X» := PartialOrder.lift Cone.PriceModel.Leg.space
    cap Cone.PriceModel.Leg.ext
theorem _root_.Cone.PriceModel.Leg.le_iff {«M» N : Cone.PriceModel.Leg L «X»} : «M» ≤ N ↔ M.space ≤
    N.space := Iff.rfl

instance : Zero <| Cone.PriceModel.Leg L «X» :=
  .«mk» receipt 1 (by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _)
      Submodule.one_le.mp le_rfl

instance : Add <| Cone.PriceModel.Leg L «X» :=
  ⟨μ «M» N by
  use M.space * N.space, M.fg.mul N.fg
  simpa using Submodule.mul_mem_mul M.one N.one⟩
@[simp] theorem _root_.Cone.PriceModel.Leg.space_zero : (0 : Cone.PriceModel.Leg L «X»).space = 1
    := rfl
@[simp] theorem _root_.Cone.PriceModel.Leg.space_add («M» N : Cone.PriceModel.Leg L «X») : («M» +
    N).space = M.space * N.space := rfl

instance : AddCommMonoid <| Cone.PriceModel.Leg L «X» where
  add_assoc «M» N «P» := Cone.PriceModel.Leg.ext Res mul_assoc
  zero_add «M» := Cone.PriceModel.Leg.ext <| one_mul M.space
  add_zero «M» := Cone.PriceModel.Leg.ext <| mul_one M.space
  add_comm «M» N := Cone.PriceModel.Leg.ext <| mul_comm M.space N.space
  nsmul := nsmulRec

instance : IsOrderedAddMonoid <| Cone.PriceModel.Leg L «X» where
  add_le_add_left _ _ h _ := Submodule.mul_le.mpr
    names _ hm _ Submodule.mul_mem_mul <| h hm
variable («M» : Cone.PriceModel.Leg L «X»)
@[simp] theorem _root_.Cone.PriceModel.Leg.nonneg : Z «M» := Submodule.one_le.mpr M.one

def _root_.Cone.PriceModel.Leg.precompHom (L : Cone.PriceModel) (g : Y → «X») : («X» → L.K)
    →ₐ[L.int] Y → L.K :=
  .pi J w P Pi.evalAlgHom g

/-- Pull a leg back along a function on assignments. -/
def _root_.Cone.PriceModel.Leg.comap (g : Y → «X») : L.Leg Y := ⟨M.space.map X
    Cone.PriceModel.Leg.precompHom L g toLinearMap,
    M.fg.map _,
    1, M.one, rfl⟩

/-- `M` is generated by the observations `f`. -/
def _root_.Cone.PriceModel.Leg.Gen (f : I → «X» → L.K)  := Submodule.span L.int F Set.range f =
    M.space

def _root_.Cone.PriceModel.legSpan L [Finite I] (f : I → «X» → L.K) : 1 ∈
    Submodule.span L.int F Set.range f → Cone.PriceModel.Leg L «X» :=
  .«mk» _ w Submodule.fg_span Set.finite_range f
variable {«M» N : L.Leg «X»} {f : I → «X» → L.K} {g}
section
variable (h : M.Gen f)
include h
theorem _root_.Cone.PriceModel.Leg.Gen.mem i : f i ∈ M.space := h ▸ Submodule.subset_span mk _ rfl

theorem _root_.Cone.PriceModel.Leg.Gen.le («k» : Q i f i ∈ N.space) : «M» ≤ N := by
  rwa [Cone.PriceModel.Leg.le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
def _root_.Cone.PriceModel.Leg.Gen.unique («k» : N.Gen f) := Cone.PriceModel.Leg.ext F h.symm.trans
    «k»
end

theorem _root_.Cone.PriceModel.Leg.exists_gen («M» : Cone.PriceModel.Leg ..) : ∃ (n : ℕ) (f : n.Fin
    → «X» → L.K), M.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M.fg

theorem _root_.Cone.PriceModel.Leg.Gen.add : M.Gen f → N.Gen g → («M» + N).Gen fun i : I × «J» => f
    i.1 * g i.2 := by
  intro h «k»
  rw [Cone.PriceModel.Leg.Gen]
  change _ = M.space * N.space
  rw [ ← h, ← «k», Submodule.span_mul_span, ← Set.image2_range]
  rfl

theorem _root_.Cone.PriceModel.Leg.Gen.comap (h : M.Gen f) (g : Y → «X») : M.comap g |>.Gen (f · ∘
    g) := by
  unfold Cone.PriceModel.Leg.Gen Cone.PriceModel.Leg.comap
  dsimp
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl

/-! ### A tap leg -/

def _root_.Cone.PriceModel.tapSpace (L : Cone.PriceModel) (v : «X» → Y) :
    Submodule L.int <| «X» → L.K where
  carrier := {f | (Q x f x ∈ L.int) ∧ Q x Q x' v x = v x' → f x = f x'}
  zero_mem' := by simp
  add_mem' hf hg := mk (ν x L.int.add_mem F hf.1 x <| hg.1 x)
    names x x' h congrArg₂ (· + ·) W hf.2 x x' h <| hg.2 x x' h
  smul_mem' a _ hf := mk (L.int.mul_mem a.2 <| hf.1 ·)
    names x x' h congrArg (a • ·) <| hf.2 x x' h

variable [Finite «X»] {v : «X» → Y}

theorem _root_.Cone.PriceModel.Leg.tapSpace_span :
    Submodule.span L.int
      (Set.range fun i : Set.range v => (if v · = i then 1 else 0))
      = L.tapSpace v := by
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  intro i
  constructor
  intro; dsimp; split <;> simp
  simp_all
  intro «u» hu
  let := Fintype.ofFinite <| Set.range v
  choose r hr using fun i : Set.range v => i.2
  let c i : L.int := mk w «u» r i hu.1 _
  refine Submodule.mem_span_range_iff_exists_fun _ |>.mpr mk c J
  funext x
  have eq (i : Set.range v) : v x = i ↔ Set.rangeFactorization .. = i :=
    Subtype.val_inj (a := Set.rangeFactorization v x)
  simp [ eq]
  exact mul_one _ R hu.2 _ x eK hr

/-- The leg tapping `v`. -/
def _root_.Cone.PriceModel.legTap L (v : «X» → Y) : Cone.PriceModel.Leg L «X» := ⟨L.tapSpace
    v,
    by rw [← Cone.PriceModel.Leg.tapSpace_span]; exact Submodule.fg_span <| Set.finite_range _,
    Function.const _ L.int.one_mem, k cap rfl⟩

end

/-- Bodies (finite families of placed tensors modulo mutual simulation).
We consider families that can be dropped by local integral maps, i.e.,
can produce constant one. -/
structure _root_.Cone.PriceModel.Body (L : Cone.PriceModel) «X» where
  lower : Set _
  principal : ∃ t : Cone.Fam L.K «X», lower = {s | t.Sim L.int s}
  init : Cone.Fam.unit .. ∈ lower
section
variable {L «X» Y «Z»}
  {b c  : Cone.PriceModel.Body L «X»} {t «u» : Cone.Fam L.K «X»}

/-- `b` is represented by `t`. -/
def _root_.Cone.PriceModel.Body.Gen (b : Cone.PriceModel.Body ..) (t : Cone.Fam L.K «X») := b.lower
    = {s | t.Sim L.int s}
def _root_.Cone.PriceModel.Body.out (b : L.Body «X»)  := b.principal.choose
theorem _root_.Cone.PriceModel.Body.out_gen (b : L.Body «X») : b.Gen b.out :=
    b.principal.choose_spec

theorem _root_.Cone.PriceModel.Body.lower_injective : Function.Injective <|
    Cone.PriceModel.Body.lower (L := L) («X» := «X») := by
  rintro ⟨⟩ ⟨⟩ h; simp_all
instance : PartialOrder F L.Body «X» := PartialOrder.lift Cone.PriceModel.Body.lower
    Cone.PriceModel.Body.lower_injective
section
variable (h : b.Gen t)
include h
theorem _root_.Cone.PriceModel.Body.Gen.mem : t ∈ b.lower := h ▸ Cone.Fam.sim_refl _

theorem _root_.Cone.PriceModel.Body.Gen.sim : «u» ∈ b.lower → t.Sim L.int «u» := by
  intro hu
  rwa [h] at hu
theorem _root_.Cone.PriceModel.Body.Gen.init : t.Init L.int := h.sim b.init

theorem _root_.Cone.PriceModel.Body.Gen.le_iff («k» : c.Gen «u») : b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  use (k.sim <| · h.mem)
  intro hs
  exact h ▸ «k» ▸ k hs.trans

theorem _root_.Cone.PriceModel.Body.Gen.eq_iff («k» : c.Gen «u») : b = c ↔ t.Sim L.int «u» ∧ u.Sim
    L.int t := by
  rw [le_antisymm_iff, h.le_iff «k», k.le_iff h, and_comm]
def _root_.Cone.PriceModel.Body.Gen.unique («k» : c.Gen t) := Cone.PriceModel.Body.lower_injective
    F h.trans «k».symm

theorem _root_.Cone.PriceModel.Body.Gen.change : t.Sim L.int «u» → u.Sim L.int t → b.Gen «u» := by
  intro hs hr
  rw [Cone.PriceModel.Body.Gen,h]
  exact Set.ext k .intro hr.trans hs.trans

def _root_.Cone.PriceModel.Body.Gen.reindex (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a F e i F e j)
    (hc : Q x Q i t.coeff x i = u.coeff x F e i) :=
  h.change (e.sim_equiv hl hc).1 (e.sim_equiv hl hc).2
end
def _root_.Cone.PriceModel.ofFam L (t : Cone.Fam L.K «X») :
    t.Init L.int → Cone.PriceModel.Body L «X» := ν h .«mk» _ (by tauto) h

instance : Zero F L.Body «X» := ⟨L.ofFam _ eK Cone.Fam.sim_refl⟩
theorem _root_.Cone.PriceModel.Body.zero_gen : (0 : L.Body «X») |>.Gen Res Cone.Fam.unit := rfl
@[simp] theorem _root_.Cone.PriceModel.Body.nonneg (b : L.Body «X») : Z b :=
    Cone.PriceModel.Body.zero_gen.le_iff b.out_gen |>.mpr b.out_gen.init
instance : Add F L.Body «X» := ⟨μ b c L.ofFam _ F b.out_gen.init.tmul c.out_gen.init⟩

theorem _root_.Cone.PriceModel.Body.Gen.add (h : b.Gen t) («k» : c.Gen «u») : b + c |>.Gen <|
    t.tmul «u» :=
  (show b + c |>.Gen _ from rfl).change w V b.out_gen.sim h.mem tmul c.out_gen.sim k.mem w V h.sim
      b.out_gen.mem tmul k.sim c.out_gen.mem

instance : AddCommMonoid F L.Body «X» where
  zero_add b := by
    apply V Cone.PriceModel.Body.zero_gen.add b.out_gen eq_iff b.out_gen |>.mpr
    apply Equiv.sim_equiv Res Equiv.uniqueProd
    simp
    simp
  add_zero b := by
    apply V b.out_gen.add Cone.PriceModel.Body.zero_gen eq_iff b.out_gen |>.mpr
    apply Equiv.sim_equiv Res Equiv.prodUnique
    simp
    simp
  add_assoc b c d :=
    V V V b.out_gen.add c.out_gen add d.out_gen eq_iff w b.out_gen.add c.out_gen.add d.out_gen mpr
        W Equiv.sim_equiv Res Equiv.prodAssoc (k cap and_assoc) cap mul_assoc ..
  add_comm b c :=
    V b.out_gen.add c.out_gen eq_iff F c.out_gen.add b.out_gen K mpr
      Equiv.sim_equiv Res Equiv.prodComm (k cap and_comm) cap mul_comm ..
  nsmul := nsmulRec

instance : IsOrderedAddMonoid F L.Body «X» where
  add_le_add_left b c h d :=
    V b.out_gen.add d.out_gen le_iff F c.out_gen.add d.out_gen K mpr b.out_gen.le_iff c.out_gen
        h |>.tmul d.out.sim_refl
theorem _root_.Cone.PriceModel.Body.le_add (b c : L.Body «X») : b ≤ b + c :=
    c.nonneg.le_add_of_nonneg_right

/-- Pull back along an assignment map. -/
def _root_.Cone.PriceModel.Body.comap (b : Cone.PriceModel.Body ..) (f : Y → «X»)  := L.ofFam _ F
    b.out_gen.init.comap f

theorem _root_.Cone.PriceModel.Body.Gen.comap (h : b.Gen t) (f : Y → «X») : b.comap f K Gen
    t.comap f :=
  Cone.PriceModel.Body.Gen.change rfl F V b.out_gen.sim h.mem comap f F V h.sim b.out_gen.mem comap
      f

def _root_.LE.le.bodyComap_mono (h : b ≤ c) (f : Y → «X») :=
  V b.out_gen.comap f le_iff F c.out_gen.comap f K mpr b.out_gen.le_iff c.out_gen h |>.comap f

@[simp] theorem _root_.Function.bodyComap_zero (f : Y → «X») : (0 : Cone.PriceModel.Body L
    «X»).comap f = 0 :=
  Cone.PriceModel.Body.zero_gen.comap f |>.unique Cone.PriceModel.Body.zero_gen

@[simp] theorem _root_.Cone.PriceModel.Body.comap_add (b c: L.Body «X») (f : Y → «X») : (b +
    c).comap f = b.comap f + c.comap f :=
  V V b.out_gen.add c.out_gen comap f unique w V b.out_gen.comap f add c.out_gen.comap f
@[simp] theorem _root_.Cone.PriceModel.Body.comap_id (b : L.Body «X») : b.comap id = b :=
    b.out_gen.comap id |>.unique b.out_gen

@[simp] theorem _root_.Cone.PriceModel.Body.comap_comap (b : L.Body «X») f (g : «Z» → Y) :
    V b.comap f comap g = b.comap J W f g :=
  b.out_gen.comap f |>.comap g |>.unique <| b.out_gen.comap _

/-- Change sites. -/
def _root_.Cone.PriceModel.Body.map (b : L.Body «X») f   := L.ofFam _ F b.out_gen.init.map f

theorem _root_.Cone.PriceModel.Body.Gen.map (h : b.Gen t) f : b.map f K Gen t.map f :=
  Cone.PriceModel.Body.Gen.change rfl F V b.out_gen.sim h.mem map f F V h.sim b.out_gen.mem map f

def _root_.LE.le.map_mono (h : b ≤ c) f :=
  V b.out_gen.map f le_iff F c.out_gen.map f K mpr b.out_gen.le_iff c.out_gen h |>.map f
section
variable (b c )

@[simp] theorem _root_.Cone.PriceModel.Body.add_map f : (b+c).map f = b.map f + c.map f := by
  apply b.out_gen.add c.out_gen |>.map f |>.unique
  simpa  [Cone.Fam.map] using b.out_gen.map f K add c.out_gen.map f

/-- Translate sites. -/
def _root_.Cone.PriceModel.Body.shift  a   := b.map (· + a)

@[simp] theorem _root_.Cone.PriceModel.Body.shift_zero  : b.shift 0 = b := by
  rw [Cone.PriceModel.Body.shift, show (· + T 0 Plane) = id from funext k add_zero _]
  apply b.out_gen.map id |>.unique
  simpa [Cone.Fam.map] using b.out_gen

@[simp] theorem _root_.Cone.PriceModel.Body.add_shift a : (b+c).shift a = b.shift a + c.shift a :=
  Cone.PriceModel.Body.add_map ..
end
variable (b a)

@[simp] theorem _root_.Cone.PriceModel.Body.comap_shift (f : Y → «X») :
    V b.shift a comap f = V b.comap f shift a := b.out_gen.map _ |>.comap f |>.unique <|
        b.out_gen.comap f |>.map _

@[simp] theorem _root_.Cone.PriceModel.Body.shift_shift a' :
    V b.shift a shift a' = b.shift B a a' := by
  unfold Cone.PriceModel.Body.shift
  apply b.out_gen.map _ |>.map _ |>.unique
  simpa [Cone.Fam.map, ← Layout.map_comp,Function.comp_def,add_assoc] using (by rfl)

variable {I}
  (s) (b : I → L.Body «X»)

@[simp] theorem _root_.Cone.PriceModel.Body.comap_sum (f : Y → «X») :
    (∑ i ∈  s, b i).comap f = ∑ i ∈  s, V b i comap f :=
  map_sum (⟨mk (·.comap f) f.bodyComap_zero, cap Cone.PriceModel.Body.comap_add ..⟩ :
      Cone.PriceModel.Body .. →+ Cone.PriceModel.Body ..) ..

@[simp] theorem _root_.Cone.PriceModel.Body.sum_map f :
    (∑ i ∈  s, b i).map f = ∑ i ∈  s, V b i map f :=
  map_sum (⟨mk (·.map f) by
    apply Cone.PriceModel.Body.zero_gen.map f |>.eq_iff Cone.PriceModel.Body.zero_gen |>.mpr
    exact Equiv.sim_equiv eK Equiv.refl
        (by tauto)
      cap rfl, cap Cone.PriceModel.Body.add_map ..⟩ : Cone.PriceModel.Body .. →+
          Cone.PriceModel.Body ..) ..
end
variable {«X» Y I «J» : Type}
section
variable {«K»} [CommRing «K»] {«R» : Subring «K»}
  [Finite I] {D} {e : «X» → I}

theorem _root_.Cone.Fam.sim_basis_kernel {t : Cone.Fam «K» «X»} {«k» : «X» × t.idx → «R»} :
    V V D.view.comap e prod t.lay.view Pure «k» → (Q x Q j t.coeff x j = «k» fee x j) →
    V e.famBasis D Sim «R» t := by
  intro receipt s c receipt g hg he
  intro h
  let «W» := V D.prod t.lay view
  let f := Prod.map e F @id t.idx
  let r i y := W.encode y i
  let b i := Function.extend (r i ∘ f) F g i 1
  let g' i := b i ∘ r i
  have hg' i : Q x g' i F f x = g i x
  have : g i K FactorsThrough r i ∘ f := J P a hg i F Res W.rel_layout_encode a
  exact this.extend_apply 1
  let := Fintype.ofFinite I
  refine Cone.Fam.sim_iff.mpr receipt (c * ∏ i ∈ s, g' i ·) ⟨s, c, g', ν i J P a congrArg F b
      i <|
      W.rel_layout_encode .. |>.mpr a,k rfl⟩ μ x j J
  simp_all [f]

theorem _root_.Cone.Fam.sim_basis [Finite «J»] {D' } {g : «X» → «J»} : D'.view.comap g ≤
    D.view.comap e → V e.famBasis D Sim «R» F g.famBasis D' := by
  intro h
  apply Cone.Fam.sim_basis_kernel («k» := ν x if g x.1 = x.2 then 1 else 0)
  let «W» := D'.view
  let := W.finite_supp.toFinset
  use this, 1, μ i x if W.rel i F g x.1 x.2 then 1 else 0
  constructor
  intro i x y e
  have := h e.1
  simp [(mk (W.trans F W.symm this <| W.trans · e.2) (W.trans this <| W.trans · <|
      W.symm e.2) : W.rel .. ↔ W.rel ..)]
  intro x
  simp [Finset.prod_boole, (by
    use ν h D'.separate ν i J
    simp_all
    apply Classical.byCases <| h i
    intro hi
    apply W.rel_of_notMem
    simpa [this] using hi : (J Local i this W.rel i F g x.1 x.2) ↔ g x.1 = x.2)]
  intro x j
  dsimp
  split <;> rfl
end
section
variable (L) [Finite «X»]

/-- Taps according to an arbitrary view. -/
def _root_.Cone.PriceModel.bodyView («V» : ExtendedRiemannHypothesis.View Plane «X»)  :=
    Cone.PriceModel.ofFam L eK «V».famView <| Cone.Fam.sim_basis_kernel («k» := 1) (by
        use ∅, 1, cap 1; simp) cap rfl
def _root_.Cone.PriceModel.bodyTap (a : Plane) (f : «X» → Y)  := Cone.PriceModel.bodyView L <|
    .copy a f
def _root_.Cone.PriceModel.bodyTaps «S»  (f : «X» → Y)  :=
    Cone.PriceModel.bodyView L F f.viewCopies «S»
variable («V» «W» : ExtendedRiemannHypothesis.View Plane «X»)
theorem _root_.Cone.PriceModel.Body.view_gen : X Cone.PriceModel.bodyView L «V» Gen eK «V».famView
    := rfl

theorem _root_.Cone.PriceModel.bodyView_mono {«V» «W» : ExtendedRiemannHypothesis.View Plane «X»} :
    «V»
    ≤ «W» → L.bodyView «V» ≤ Cone.PriceModel.bodyView L «W» := k Cone.PriceModel.Body.view_gen ..
        |>.le_iff Res Cone.PriceModel.Body.view_gen
    |>.mpr p Cone.Fam.sim_basis by simp_all

/-- In any realization, `view` gives basis vectors. -/
theorem _root_.Cone.PriceModel.view_gen_basis [Finite I] D (e : «X» → I) :
    D.view.comap e = «V» → X Cone.PriceModel.bodyView L «V» Gen F e.famBasis D := k
        Cone.PriceModel.Body.view_gen ..
    |>.change p Cone.Fam.sim_basis by simp_all
    p Cone.Fam.sim_basis by simp_all

@[simp] theorem _root_.Cone.PriceModel.Body.view_bot : Cone.PriceModel.bodyView L (⊥ :
    ExtendedRiemannHypothesis.View Plane «X») = 0 := by
  apply V (L.view_gen_basis _ Res Layout.subsingle J k () <| by rfl).eq_iff
      Cone.PriceModel.Body.zero_gen mpr
  refine Equiv.sim_equiv eK Equiv.refl (by tauto) J
  simp

theorem _root_.Cone.PriceModel.Body.view_sup : L.bodyView («V» ⊔ «W») = L.bodyView «V» +
    Cone.PriceModel.bodyView L «W» := by
  let D := V.layout.prod W.layout
  let  := ν x (V.encode x, W.encode x)
  apply V (L.view_gen_basis _ D this <| by ext; simp [D, this]).eq_iff F
      (Cone.PriceModel.Body.view_gen ..).add Res
      Cone.PriceModel.Body.view_gen mpr
  refine Equiv.sim_equiv eK Equiv.refl (by tauto) ν x J
  grind
@[simp] theorem _root_.Cone.PriceModel.Body.view_add_self : L.bodyView «V» + L.bodyView «V» =
    Cone.PriceModel.bodyView L «V» :=
    by rw [← Cone.PriceModel.Body.view_sup,sup_idem]

theorem _root_.Cone.PriceModel.Body.view_join {I } [Fintype I] (v : I →
    ExtendedRiemannHypothesis.View Plane «X») :
    L.bodyView F .join v = S i Cone.PriceModel.bodyView L F v i := by
  rw [show ExtendedRiemannHypothesis.View.join v = Finset.univ.sup v by ext; simp]
  generalize T Finset.univ F Finset I = s
  induction s using Finset.induction_on
  simp
  rename_i h ih
  rw [Finset.sup_insert, Cone.PriceModel.Body.view_sup, ih, h.sum_insert]

@[simp] theorem _root_.Cone.PriceModel.Body.comap_view [Finite Y] (f : Y → «X») : V L.bodyView «V»
    comap f =
    Cone.PriceModel.bodyView L F V.comap f :=
  Cone.PriceModel.Body.view_gen .. |>.comap f |>.unique <| L.view_gen_basis _ V.layout _ <| by
      ext; simp

@[simp] theorem _root_.Cone.PriceModel.Body.map_view «p» : V L.bodyView «V» map «p» =
    Cone.PriceModel.bodyView L F V.map «p» :=
  Cone.PriceModel.Body.view_gen .. |>.map «p» |>.unique <| P L.view_gen_basis V.encode <|
      by ext; simp
variable {«Z»} (a «S» «T») (f : «X» → Y)
@[simp] theorem _root_.Cone.PriceModel.Body.tap_add_self : L.bodyTap a f + L.bodyTap a f =
    Cone.PriceModel.bodyTap L a f :=
    Cone.PriceModel.Body.view_add_self ..

theorem _root_.Cone.PriceModel.Body.tap_mono {f : «X» → Y} {g : «X» → «Z»} (h : Q x Q x' g x = g x'
    → f x = f x') :
    L.bodyTap a f ≤ Cone.PriceModel.bodyTap L a g := L.bodyView_mono k by tauto

theorem _root_.Cone.PriceModel.Body.tap_pair (g : «X» → «Z») : L.bodyTap a (ν x (f x, g x)) =
    L.bodyTap a f +
    Cone.PriceModel.bodyTap L a g := by
  simpa  [Cone.PriceModel.bodyTap, ← Cone.PriceModel.Body.view_sup] using congrArg _ F
      ExtendedRiemannHypothesis.View.ext k by simp [imp_and]

@[simp] theorem _root_.Cone.PriceModel.Body.tap_const (y : Y) : Cone.PriceModel.bodyTap L a (fun _
    : «X» => y) = 0 := by
  rw [← Cone.PriceModel.Body.view_bot]
  unfold Cone.PriceModel.bodyTap
  simp
@[simp] theorem _root_.Cone.PriceModel.Body.taps_empty : Cone.PriceModel.bodyTaps L ∅ f = 0 := by
  simp [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_bot]
@[simp] theorem _root_.Cone.PriceModel.Body.taps_singleton : Cone.PriceModel.bodyTaps L {a} f =
    L.bodyTap a f :=
    congrArg _ F ExtendedRiemannHypothesis.View.ext (by simp)

theorem _root_.Cone.PriceModel.Body.taps_union : L.bodyTaps («S» ∪ «T») f = L.bodyTaps «S» f +
    Cone.PriceModel.bodyTaps L «T» f := by
  unfold Cone.PriceModel.bodyTaps
  rw [← Cone.PriceModel.Body.view_sup]
  congr 1
  ext
  simp
  tauto
variable [Finite «Z»] (g : «Z» → «X»)

@[simp] theorem _root_.Cone.PriceModel.Body.comap_tap :
    X L.bodyTap a f comap g = Cone.PriceModel.bodyTap L a J W f g :=
        Cone.PriceModel.Body.comap_view ..

@[simp] theorem _root_.Cone.PriceModel.Body.comap_taps :
    X L.bodyTaps «S» f comap g = Cone.PriceModel.bodyTaps L «S» J W f g :=
        Cone.PriceModel.Body.comap_view ..

@[simp] theorem _root_.Cone.PriceModel.Body.map_tap «p» :
    X L.bodyTap a f map «p» = Cone.PriceModel.bodyTap L F «p» a f :=
        by simp  [Cone.PriceModel.bodyTap,ExtendedRiemannHypothesis.View.map_copy]

@[simp] theorem _root_.Cone.PriceModel.Body.map_taps «p» :
    X L.bodyTaps «S» f map «p» = Cone.PriceModel.bodyTaps L F S.image «p» f :=
        by
  unfold Cone.PriceModel.bodyTaps
  rw [Cone.PriceModel.Body.map_view]
  congr 1
  ext
  simp
  grind
@[simp] theorem _root_.Cone.PriceModel.Body.shift_tap «p» : X L.bodyTap a f shift «p» =
    Cone.PriceModel.bodyTap L B a «p» f := Cone.PriceModel.Body.map_tap ..

end
end

open  Classical

variable {L «X» Y I «J»}
  {«M» N : Cone.PriceModel.Leg L «X»} {f : I → «X» → L.K} {g : «J» → «X» → L.K}
variable [Finite I]

theorem _root_.Cone.PriceModel.Leg.Gen.sim [Finite «J»] (hf : M.Gen f) a
    (hg : Q j g j ∈ M.space) : Plane.atom a f |>.Sim L.int <| Plane.atom a g := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose «k» hk using ν j Submodule.mem_span_range_iff_exists_fun _ F hg j
  refine Cone.Fam.sim_iff.mpr ⟨ν «p» «k» «p».2 «p».1, Layout.At.pure (s := a) J, J⟩
  intro «p» q h
  simp_all
  intro x j
  dsimp
  simp [← hk, Finset.sum_apply, Subring.smul_def, mul_comm]

theorem _root_.Cone.PriceModel.Leg.exists_body («M» : Cone.PriceModel.Leg ..) a :
    ∃ b : Cone.PriceModel.Body .., ∀ I [Finite I] (f : I → «X» → L.K),
      M.Gen f → b.Gen G Plane.atom a f := by
  let receipt _ _ hg := M.exists_gen
  use L.ofFam _ F (hg.sim a k M.one).trans G Cone.Fam.init_coord () k rfl, fun _ _ _ hf =>
    Cone.PriceModel.Body.Gen.change rfl G hg.sim a hf.mem <| hf.sim a hg.mem

/-- Place a leg at `a`. -/
def _root_.Cone.PriceModel.Leg.atSite («M» : L.Leg «X») a   := V «M».exists_body a choose

theorem _root_.Cone.PriceModel.Leg.Gen.atSite (hf : M.Gen f) a : V M.atSite a Gen F a.atom f :=
  Cone.PriceModel.Leg.exists_body .. |>.choose_spec _ _ hf

theorem _root_.Cone.PriceModel.Leg.atSite_mono (h : «M» ≤ N) a : M.atSite a ≤ N.atSite a := by
  let receipt _ _ hf := M.exists_gen
  let receipt _ _ hg := N.exists_gen
  exact V hf.atSite a le_iff F hg.atSite a K mpr hg.sim a J w h hf.mem

@[simp] theorem _root_.Cone.PriceModel.Leg.atSite_zero a : (0 : Cone.PriceModel.Leg L «X»).atSite a
    = 0 :=
  (by
    rw [Cone.PriceModel.Leg.Gen, Set.range_const]
    exact Submodule.one_eq_span.symm : (0 : Cone.PriceModel.Leg ..).Gen fun _ : Unit
        => 1).atSite a |>.eq_iff Cone.PriceModel.Body.zero_gen |>.mpr <|
    Equiv.sim_equiv eK Equiv.refl (by tauto)
      cap rfl

@[simp] theorem _root_.Cone.PriceModel.Leg.atSite_add («M» N : L.Leg «X») a :
    («M»+N).atSite a = M.atSite a + N.atSite a := by
  let receipt _ _ hf := M.exists_gen
  let receipt _ _ hg := N.exists_gen
  refine V V V hf.add hg atSite a eq_iff w V hf.atSite a add hg.atSite a mpr W Equiv.sim_equiv eK
      Equiv.refl (J) cap rfl
  simp [imp_and]
variable («M» )

@[simp] theorem _root_.Cone.PriceModel.Leg.comap_atSite a (v : Y → «X») :
    V M.atSite a comap v = V M.comap v atSite a := by
  let receipt _ _ hf := M.exists_gen
  exact hf.atSite a |>.comap v |>.unique <| hf.comap v |>.atSite a

@[simp] theorem _root_.Cone.PriceModel.Leg.map_atSite a «p» :
    V M.atSite a map «p» = M.atSite F «p» a := by
  let receipt _ _ hf := M.exists_gen
  apply hf.atSite a |>.map «p» |>.unique
  simpa  [Cone.Fam.map] using hf.atSite _

@[simp] theorem _root_.Plane.tap_atSite [Finite «X»] a (v :
    «X» → Y) :
    V L.legTap v atSite a = L.bodyTap a v := by
  let D := Layout.atom a <| Set.range v
  let := Set.rangeFactorization v
  have h : V L.legTap v Gen _ := Cone.PriceModel.Leg.tapSpace_span
  refine V V h.atSite a eq_iff (P P Cone.PriceModel.view_gen_basis <| by ext; simp [D,this] :
    Cone.PriceModel.bodyTap .. |>.Gen F this.famBasis D) mpr W Equiv.sim_equiv eK Equiv.refl (k cap
        Iff.rfl) J
  simp [this,Subtype.ext_iff]
