-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
@[ext]
structure _root_.Cone.Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
instance : Inhabited Cone.Sector :=
  ⟨0, 1, zero_lt_one⟩
instance : SetLike Cone.Sector ℝ
    where
  coe I := Set.Icc I.lo I.hi
  coe_injective := fun I J h => by
    exact (Set.Icc_eq_Icc_iff I.lt.le h).elim fun hl hh =>
      Cone.Sector.ext hl hh
variable {I J : Cone.Sector}
theorem _root_.Cone.Sector.mem_iff {s} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi :=
  Iff.rfl
instance : PartialOrder Cone.Sector :=
  PartialOrder.lift.infer1 SetLike.coe_injective
theorem _root_.Cone.Sector.le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi :=
  Set.Icc_subset_Icc_iff I.lt.le
variable (I)
theorem _root_.Cone.Sector.lo_mem : I.lo ∈ I :=
  .intro le_rfl I.lt.le
theorem _root_.Cone.Sector.hi_mem : I.hi ∈ I :=
  .intro I.lt.le le_rfl
instance : SemilatticeSup Cone.Sector
    where
  sup I
    J :=
    ⟨Min.min I.lo J.lo, Max.max I.hi J.hi,
      lt_of_le_of_lt (min_le_left _ _) (I.lt.lt_of_lt_of_le (le_max_left _ _))⟩
  le_sup_left _ _ := Cone.Sector.le_iff.mpr (by simp)
  le_sup_right _ _ := Cone.Sector.le_iff.mpr (by simp)
  sup_le := by simp_all [Cone.Sector.le_iff]
variable (s : ℝ) {I}
theorem _root_.Cone.Sector.lo_sup : (I ⊔ J).lo = Min.min I.lo J.lo :=
  rfl
theorem _root_.Cone.Sector.hi_sup : (I ⊔ J).hi = Max.max I.hi J.hi :=
  rfl
def _root_.Real.coneUp : ℝ → Plane := fun h => PiLp.single 2 1 h
def _root_.Real.temp : Plane →ₗ[ℝ] ℝ :=
  (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0).smulRight s + PiLp.projₗ 2 _ 1
variable (S : Finset Plane) (h c a b I)
def _root_.Real.topTemp s :=
  if h : S.Nonempty then S.sup' h <| Real.temp s else 0
def _root_.Cone.slopeVol : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.stdGaussian Plane |>.withDensity
      (ENNReal.ofReal <| Real.sqrt (2 * Real.pi) * · 1) |>.map
    fun g => g 0 / g 1
def _root_.Cone.Sector.mass :=
  Cone.slopeVol.real I
def _root_.Cone.Sector.width (f : FnR ℝ) :=
  ∫ s in I, f s ∂Cone.slopeVol
def _root_.Cone.Sector.w :=
  I.width <| Real.topTemp S
theorem _root_.Cone.temp_up : Real.temp s h.coneUp = h := by simp [Real.temp, Real.coneUp]
theorem _root_.Cone.up_zero : Real.coneUp 0 = 0 := by simp [Real.coneUp]
theorem _root_.Cone.up_add : Real.coneUp (h + c) = h.coneUp + c.coneUp :=
  PiLp.single_add ..
theorem _root_.Cone.up_neg : Real.coneUp (-h) = -h.coneUp :=
  PiLp.single_neg ..
theorem _root_.Cone.up_sub : Real.coneUp (h - c) = h.coneUp - c.coneUp :=
  PiLp.single_sub ..
theorem _root_.Cone.up_mul : Real.coneUp (s * h) = s • h.coneUp := by
  ext
  simp [Real.coneUp]
attribute [simp] Cone.Sector.lo_mem Cone.Sector.lo_sup Cone.Sector.hi_sup Cone.temp_up
  Cone.up_zero
@[fun_prop]
theorem _root_.Cone.continuous_temp : Continuous fun xc => Real.temp xc a := by
  change Continuous (fun s : ℝ => a 0 * s + a 1)
  fun_prop
@[fun_prop]
theorem _root_.Cone.continuous_topTemp : Continuous <| Real.topTemp S := by
  by_cases h : S.Nonempty
  unfold Real.topTemp
  simp_all
  fun_prop
  unfold Real.topTemp
  simp_all [continuous_const]
theorem _root_.Plane.topTemp_singleton : Real.topTemp { a } b = b.temp a :=
  rfl
theorem _root_.Cone.topTemp_pair s : Real.topTemp { a, b } s = Max.max (s.temp a) (s.temp b) := by
  simp [Real.topTemp]
variable {S a}
theorem _root_.Real.le_topTemp (ha : a ∈ S) s : s.temp a ≤ Real.topTemp S s := by
  grind [Real.topTemp, Finset.le_sup']
theorem _root_.Finset.Nonempty.topTemp_le (h : S.Nonempty) {s c} :
    (∀ a ∈ S, s.temp a ≤ c) → Real.topTemp S s ≤ c := by simp_all [Real.topTemp]
theorem _root_.Finset.Nonempty.topTemp_mono (h : S.Nonempty) (ht : S ⊆ a) s :
    s.topTemp S ≤ Real.topTemp a s :=
  h.topTemp_le fun _ ha => s.le_topTemp <| ht ha
variable (S a)
def _root_.Finset.half :=
  {g | 0 < g 1}.indicator <| Plane.capSupport S
lemma _root_.Cone.wt_top g :
    (ENNReal.ofReal <| √(2 * Real.pi) * g 1).toReal * Real.topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * S.half g := by
  simp only [Finset.half, Set.indicator, Set.mem_ofPred_eq]
  split
  rename_i hg
  rw [ENNReal.toReal_ofReal <| (by simp_all), mul_assoc, Plane.capSupport, Real.topTemp]
  split
  rw [hg.le.mul₀_sup']
  congr with
  all_goals simp_all [Real.temp, PiLp.inner_apply, ENNReal.ofReal_of_nonpos]
  field_simp
lemma _root_.Finset.half_integrable : Flat.Cap.μ.Integrable (Finset.half S) :=
  S.capIntegrable.indicator <| measurableSet_lt measurable_const (by fun_prop)
theorem _root_.Finset.integrable_topTemp : Cone.slopeVol.Integrable (Real.topTemp S) := by
  rw [Cone.slopeVol, MeasureTheory.integrable_map_measure (by fun_prop) (by fun_prop),
    MeasureTheory.integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [Function.comp_apply, smul_eq_mul, Cone.wt_top] using
      S.half_integrable.const_mul.infer1
theorem _root_.Cone.width_eq_integral_add :
    S.flatWidth =
      ∫ s, s.topTemp S ∂Cone.slopeVol + ∫ s, s.topTemp (S.image (-·)) ∂Cone.slopeVol := by
  have auxLemma S :
    ∫ s, s.topTemp S ∂Cone.slopeVol = √(2 * Real.pi) * ∫ g, S.half g ∂Flat.Cap.μ
  rw [Cone.slopeVol, MeasureTheory.integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, Cone.wt_top, MeasureTheory.integral_const_mul]
  rw [Flat.Cap.width_eq, auxLemma, auxLemma, mul_add.infer3.symm]
  have : Flat.Cap.μ.MeasurePreserving (-·) Flat.Cap.μ :=
      ⟨by fun_prop, ProbabilityTheory.stdGaussian_map <| LinearIsometryEquiv.neg ℝ⟩
  let T := S.image (-·)
  erw [← this.integral_comp measurableEmbedding_neg T.half, ←
    S.half_integrable.integral_add (this.integrable_comp_of_integrable T.half_integrable)]
  congr 1
  refine MeasureTheory.integral_congr_ae <| (Ne.projection_ae <| show Real.coneUp 1 ≠ 0 by simp
      [Real.coneUp]).mono fun g hg => ?_
  have : Plane.capSupport (S.image (-·)) (-g) = g.capSupport S := by simp [Plane.capSupport]
  simp_all [Real.coneUp, PiLp.inner_apply]
  rcases hg.lt_or_gt_of_ne with hg | hg <;> simp_all [Finset.half, Set.indicator, hg.not_gt, T]
lemma _root_.Plane.integrable_temp : Cone.slopeVol.Integrable fun xc => Real.temp xc a :=
  (Finset.integrable_topTemp _).congr (.of_forall a.topTemp_singleton)
attribute [simp] Plane.topTemp_singleton Cone.topTemp_pair
lemma _root_.Cone.integral_abs_temp : ∫ s, |s.temp a| ∂Cone.slopeVol = ‖a‖ := by
  rw [dist_zero_right.infer1.symm, Plane.width_pair.infer2.symm, Cone.width_eq_integral_add, ←
    MeasureTheory.integral_add Finset.integrable_topTemp.infer1 Finset.integrable_topTemp.infer1]
  simp
instance : MeasureTheory.IsProbabilityMeasure Cone.slopeVol := by
  have := Cone.integral_abs_temp <| Real.coneUp 1
  simp at this
  simp [Real.coneUp] at this
  exact ⟨ENNReal.toReal_eq_one_iff.infer1 this⟩
lemma _root_.Real.normDeriv : HasDerivAt (fun x => √(1 + x ^ 2)) (s / √(1 + s ^ 2)) s := by
  grind [(((hasDerivAt_id' s).fun_pow 2).const_add 1).sqrt (by positivity)]
theorem _root_.LE.le.slopeVol_Icc {l h} (le : l ≤ h) : Cone.slopeVol.real (Set.Icc l h) =
    (h / √(1 + h ^ 2) - l / √(1 + l ^ 2)) / 2 := by
  have hh u {B} :
    B.MeasurableSet →
      Set.Iio u ⊆ B →
        B ⊆ Set.Iic u → Cone.slopeVol.real B = (1 + u / √(1 + u ^ 2)) / 2 := by
    have auxLemma' u : Cone.slopeVol.Integrable (u - ·) := by simpa
        [Real.temp, sub_eq_add_neg] using Plane.integrable_temp !₂[-1, u]
    have auxLemma u : ∫ s, |u - s| ∂Cone.slopeVol = √(1 + u ^ 2)
    have := Cone.integral_abs_temp !₂[-1, u]
    simp_all [EuclideanSpace.norm_eq, Real.temp, sub_eq_add_neg, add_comm]
    intro m lo hi
    let k := 2 * Cone.slopeVol.real B - 1
    have bound x : √(1 + u ^ 2) + k * (x - u) ≤ √(1 + x ^ 2)
    let f := B.indicator fun _ => 2 * (x - u)
    have : Cone.slopeVol.Integrable (f · - (x - u)) := by fun_prop
    rw [(by
        rw [MeasureTheory.integral_sub (by fun_prop) MeasureTheory.integrable_const.infer1,
          m.integral_indicator]
        simp; ring : k * (x - u) = ∫ s, f s - (x - u) ∂Cone.slopeVol),
      ← auxLemma, ← auxLemma]
    apply
      MeasureTheory.integral_add (auxLemma' u).abs this ▸
        MeasureTheory.integral_mono (by fun_prop) auxLemma'.infer1.abs
    exact fun s => (by grind [Set.indicator])
    have : IsLocalMin (fun x => √(1 + x ^ 2) - k * x) u := .of_forall fun x => by grind
    have := this.hasDerivAt_eq_zero (u.normDeriv.sub ((hasDerivAt_id' u).const_mul k))
    grind
  rw [Set.Iic_sdiff_Iio.symm,
    MeasureTheory.measureReal_sdiff (Set.Iio_subset_Iic_iff.mpr le) measurableSet_Iio
      (MeasureTheory.measure_ne_top _ _),
    hh h measurableSet_Iic Set.Iio_subset_Iic_self le_rfl,
    hh l measurableSet_Iio le_rfl Set.Iio_subset_Iic_self]
  ring
instance : Cone.slopeVol.NullSingletonClass := ⟨fun x => by
    simpa [MeasureTheory.measureReal_eq_zero_iff] using LE.le.slopeVol_Icc <| le_refl.infer1⟩
theorem _root_.Cone.Sector.mass_mvt :
    ∃ s ∈ I, I.mass = (I.hi - I.lo) / (2 * (√(1 + s ^ 2) ^ 3)) := by
  have d x : HasDerivAt.infer1 ((1 / √(1 + x ^ 2)) ^ 3) x
  convert! hasDerivAt_id'.infer1.fun_div x.normDeriv <| (by positivity) using 1
  grind
  let ⟨s, hs, he⟩ :=
    exists_hasDerivAt_eq_slope _ _ I.lt (fun x _ => d.infer1.continuousAt.continuousWithinAt)
      fun x _ => d x
  use s, hs.Ioo_subset_Icc_self
  erw [Cone.Sector.mass, I.lt.le.slopeVol_Icc, ← eq_div_iff (sub_ne_zero.mpr I.lt.ne') he]
  ring
lemma _root_.Cone.Sector.mass_pos : 0 < I.mass := by
  let ⟨s, _, he⟩ := I.mass_mvt
  have := I.lt
  simp_all
  positivity
lemma _root_.Cone.Sector.mass_le_one : I.mass ≤ 1 :=
  MeasureTheory.measureReal_le_one
lemma _root_.Cone.Sector.measurableSet : MeasurableSet (I : Set ℝ) :=
  measurableSet_Icc
variable {I} in
lemma _root_.Eq.mass_add : I.hi = J.lo → (I ⊔ J).mass = I.mass + J.mass := by
  have := I.lt
  have := J.lt
  unfold Cone.Sector.mass
  erw [I ⊔ J |>.lt.le.slopeVol_Icc, I.lt.le.slopeVol_Icc, J.lt.le.slopeVol_Icc,
    Cone.Sector.lo_sup, Cone.Sector.hi_sup]
  grind
@[simp]
lemma _root_.Cone.Sector.width_const : (I.width fun _ => c) = I.mass * c := by
  simp [Cone.Sector.width, Cone.Sector.mass]
def _root_.Cone.Sector.dot : Plane →ₗ[ℝ] ℝ where
  toFun a := I.width fun s => Real.temp s a
  map_add' := @fun a b => by
    simp
    exact MeasureTheory.integral_add (ContinuousOn.integrableOn_Icc (by fun_prop))
      (ContinuousOn.integrableOn_Icc (by fun_prop))
  map_smul' := @fun c a => by
    simp [Cone.Sector.width, MeasureTheory.integral_const_mul]
lemma _root_.Cone.Sector.dot_up : I.dot c.coneUp = I.mass * c := by simp [Cone.Sector.dot]
lemma _root_.Cone.Sector.w_singleton : I.w { a } = I.dot a :=
  rfl
lemma _root_.Cone.Sector.w_pair_sub : I.w { a, b } - I.dot b = I.w {a - b, 0} := by
  simp [Cone.Sector.w, Cone.Sector.width]
  erw [←
    MeasureTheory.integral_sub
      (ContinuousOn.integrableOn_compact CompactIccSpace.isCompact_Icc (by fun_prop))
      (ContinuousOn.integrableOn_compact CompactIccSpace.isCompact_Icc (by fun_prop))]
  simp [← max_sub_sub_right]
  rfl
end
  -- From OAI/NumberTheory/Beal/Cone/Family.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Cone/AtSite.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
structure _root_.Cone.Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K
attribute [instance] Cone.Fam.finite
section
variable {K Y X} (t₁ : Cone.Fam K X)
abbrev _root_.Cone.Fam.comap (f : Y → X) : Cone.Fam K Y :=
  .mk t₁.idx t₁.lay fun xc => t₁.coeff (f xc)
abbrev _root_.Cone.Fam.map (f : Plane → Plane) : Cone.Fam K X :=
  .mk t₁.idx (t₁.lay.map f) t₁.coeff
abbrev _root_.Cone.Fam.mapCoeff (f : K → Y) : Cone.Fam Y X :=
  .mk t₁.idx t₁.lay fun x i => f <| t₁.coeff x i
abbrev _root_.Cone.Fam.unit K X [One K] : Cone.Fam K X :=
  .mk Unit (.subsingle ..) fun _ _ => 1
abbrev _root_.Plane.atom [Finite Y] : Plane → (Y → (X → K)) → Cone.Fam K X := fun a f =>
  .mk Y (.atom a Y) fun x i => f i x
abbrev _root_.Function.famBasis [Zero K] [One K] [Finite Y] :
    Layout Plane Y → (X → Y) → Cone.Fam K X := fun D e =>
  .mk Y D fun x i => if e x = i then 1 else 0
abbrev _root_.ExtendedRiemannHypothesis.View.famView K [Zero K] [One K] [Finite X] :
    ExtendedRiemannHypothesis.View Plane X → Cone.Fam K X := fun V =>
  V.encode.famBasis V.layout
abbrev _root_.Cone.Fam.tmul [Mul K] (t u : Cone.Fam K X) : Cone.Fam K X :=
  .mk _ (t.lay.prod u.lay) fun x p => t.coeff x p.1 * u.coeff x p.2
abbrev _root_.Function.famTpi [Fintype Y] [CommMonoid K] (t : Y → Cone.Fam K X) :
    Cone.Fam K X :=
  .mk _ (Layout.pi (t · |>.lay)) fun x p => ∏ i, (t i).coeff x (p i)
section
variable [AddCommMonoid K]
def _root_.Cone.Fam.total (t₁ : Cone.Fam K X) :=
  (∑ᶠ x, t₁.coeff x ·)
theorem _root_.Cone.Fam.total_apply [Fintype X] (t : Cone.Fam K X) i :
    t.total i = ∑ x, t.coeff x i :=
  finsum_eq_sum_of_fintype.infer1
end
variable [CommRing K] {R} {t u v : Cone.Fam K X}
def _root_.Cone.Fam.Sim (R : Subring K) (t u : Cone.Fam K X) :=
  ∃ f : _ → R,
    (t.lay.prod u.lay).Pure f ∧ ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i, j)
theorem _root_.Cone.Fam.sim_iff [Fintype t.idx] :
    t.Sim R u ↔
      ∃ f : _ → R,
        (t.lay.prod u.lay).Pure f ∧ ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i, j) :=
  by grind [Cone.Fam.Sim, finsum_eq_sum_of_fintype]
theorem _root_.Cone.Fam.Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  rw [Cone.Fam.sim_iff] at h k ⊢
  let ⟨f, hf, e⟩ := h
  let ⟨g, hg, e'⟩ := k
  exact ⟨_, hf.chain hg, fun x j => by simpa
      [e', e, Finset.sum_mul, Finset.mul_sum, mul_assoc] using Finset.sum_comm⟩
theorem _root_.Function.sim_pull e :
    u.lay.Local t.lay e → (∀ x j, u.coeff x j = t.coeff x (e j)) → t.Sim R u := fun hl hc => by
      refine
        Cone.Fam.sim_iff.mpr
          ⟨_,
            Layout.Local.layoutPure_eq (t.lay.local_fst u.lay) (hl.comp (t.lay.local_snd u.lay)),
            ?_⟩
      simp_all [apply_ite]
@[refl]
theorem _root_.Cone.Fam.sim_refl (t : Cone.Fam K X) : t.Sim R t :=
  id.sim_pull (by solve_by_elim) fun _ _ => rfl
section
variable (h : t.Sim R u)
include h
theorem _root_.Cone.Fam.Sim.comap (f : Y → X) : t.comap f |>.Sim R <| u.comap f :=
    h.imp fun _ => And.imp_right fun e y => e.infer1
theorem _root_.Cone.Fam.Sim.map f : t.map f |>.Sim R <| u.map f := by
  let ⟨k, hk, e⟩ := h
  have := hk.map f
  simp_all
  tauto
end
theorem _root_.Cone.Fam.Sim.tmul {w} :
    t.Sim R u → v.Sim R w → (t.tmul v).Sim R (u.tmul w) := by
  intro h k
  rw [Cone.Fam.sim_iff] at h k ⊢
  refine h.elim fun f ⟨hf, e⟩ => k.elim fun g ⟨hg, d⟩ => ?_
  let := t.tmul v |>.lay.prod (u.tmul w).lay
  refine
    ⟨_,
      (hf.pull
            (fun _ _ _ h => ⟨h.1.1, h.2.1⟩ :
              this.Local (t.lay.prod u.lay) fun x => (x.1.1, x.2.1))).mul
        (hg.pull
          (fun _ _ _ h => ⟨h.1.2, h.2.2⟩ :
            this.Local (v.lay.prod w.lay) fun x => (x.1.2, x.2.2))),
      fun x j => ?_⟩
  simp [Fintype.sum_prod_type, *, Finset.sum_mul_sum]
  grind
def _root_.Cone.Fam.Init R (t : Cone.Fam K X) :=
  t.Sim R (Cone.Fam.unit ..)
theorem _root_.Cone.Fam.init_coord i (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  Function.sim_pull (fun _ => i) (fun _ _ _ _ => t.lay.refl ..) fun x _ => (h x).symm
section
variable (h : t.Init R)
include h
theorem _root_.Cone.Fam.Init.comap (f : Y → X) : t.comap f |>.Init R :=
  Cone.Fam.Sim.comap h f
theorem _root_.Cone.Fam.Init.map f : t.map f |>.Init R :=
  (Cone.Fam.Sim.map h f).trans (Cone.Fam.init_coord () fun _ => rfl)
end
theorem _root_.Equiv.sim_equiv (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : t.Sim R u ∧ u.Sim R t := by
  use Function.sim_pull e.symm ?_ ?_
  exact Function.sim_pull e (fun _ _ _ => hl.infer3) hc
  exact fun _ => by grind
  grind
end
@[ext]
structure _root_.Cone.PriceModel.Leg (L : Cone.PriceModel) (X : Type) where
  space : Submodule L.int <| X → L.K
  fg : space.FG
  one : 1 ∈ space
section
variable {L} {X Y I : Type} (M₁ : Cone.PriceModel.Leg L X) (L₁ : Cone.PriceModel)
  (g : Y → X)
instance : PartialOrder (Cone.PriceModel.Leg L X) :=
  PartialOrder.lift Cone.PriceModel.Leg.space fun _ _ => Cone.PriceModel.Leg.ext
theorem _root_.Cone.PriceModel.Leg.le_iff {M N : Cone.PriceModel.Leg L X} :
    M ≤ N ↔ M.space ≤ N.space :=
  Iff.rfl
instance : Zero (Cone.PriceModel.Leg L X) :=
  ⟨1,
    by
      simpa [Submodule.one_eq_span] using Submodule.fg_span_singleton.infer1,
    Submodule.one_le.mp le_rfl⟩
instance : Add (Cone.PriceModel.Leg L X) :=
  ⟨fun M N => ⟨M.space * N.space, M.fg.mul N.fg, by simpa using Submodule.mul_mem_mul M.one N.one⟩⟩
theorem _root_.Cone.PriceModel.Leg.space_zero : (0 : Cone.PriceModel.Leg L X).space = 1 :=
  rfl
theorem _root_.Cone.PriceModel.Leg.space_add (M : Cone.PriceModel.Leg L X) N :
    (M + N).space = M.space * N.space :=
  rfl
instance : AddCommMonoid (Cone.PriceModel.Leg L X)
    where
  add_assoc M N P := Cone.PriceModel.Leg.ext mul_assoc.infer3
  zero_add M := Cone.PriceModel.Leg.ext <| one_mul M.space
  add_zero M := Cone.PriceModel.Leg.ext <| mul_one M.space
  add_comm M N := Cone.PriceModel.Leg.ext <| mul_comm M.space N.space
  nsmul := nsmulRec
instance : IsOrderedAddMonoid (Cone.PriceModel.Leg L X) where
  add_le_add_left _ _ h
    _ := Submodule.mul_le.mpr fun _ hm _ => Submodule.mul_mem_mul (h hm)
theorem _root_.Cone.PriceModel.Leg.nonneg : 0 ≤ M₁ :=
  Submodule.one_le.mpr M₁.one
def _root_.Cone.PriceModel.Leg.precompHom : (X → L₁.K) →ₐ[L₁.int] Y → L₁.K :=
  .pi fun xc => Pi.evalAlgHom _ _ (g xc)
def _root_.Cone.PriceModel.Leg.comap : L.Leg Y :=
  .mk (M₁.space.map (Cone.PriceModel.Leg.precompHom L g).toLinearMap) M₁.fg.map.infer1 ⟨1, M₁.one,
      rfl⟩
def _root_.Cone.PriceModel.Leg.Gen (f : I → _) :=
  Submodule.span L.int (Set.range f) = M₁.space
def _root_.Cone.PriceModel.legSpan [Finite I] (f : I → X → L₁.K) :
    1 ∈ Submodule.span L₁.int (Set.range f) → Cone.PriceModel.Leg L₁ X :=
  .mk _ (Submodule.fg_span (Set.finite_range f))
variable {M N : L.Leg X} {f : I → X → L.K} {g₁}
section
variable (h : M.Gen f)
include h
theorem _root_.Cone.PriceModel.Leg.Gen.mem i : f i ∈ M.space :=
  h ▸ Submodule.subset_span <| .intro _ rfl
theorem _root_.Cone.PriceModel.Leg.Gen.le (k : ∀ i, f i ∈ N.space) : M ≤ N := by
  rwa [Cone.PriceModel.Leg.le_iff, h.symm, Submodule.span_le, Set.range_subset_iff]
def _root_.Cone.PriceModel.Leg.Gen.unique (k : N.Gen f) :=
  Cone.PriceModel.Leg.ext (h.symm.trans k)
end
theorem _root_.Cone.PriceModel.Leg.exists_gen : ∃ (n : ℕ) (f : n.Fin → _), M₁.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M₁.fg
theorem _root_.Cone.PriceModel.Leg.Gen.add (h : M.Gen f) (k : N.Gen g₁) : (M + N).Gen fun i :
    I × Y => f i.1 * g₁ i.2 := ((by simp
        [h.symm, k.symm, Submodule.span_mul_span, Set.image2_range.infer3.symm]) : _ = M.space
        * N.space)
theorem _root_.Cone.PriceModel.Leg.Gen.comap (h : M.Gen f) (g : Y → X) :
    M.comap g |>.Gen (f · ∘ g) := by
  unfold Cone.PriceModel.Leg.Gen Cone.PriceModel.Leg.comap
  dsimp
  rw [h.symm, Submodule.map_span, Set.range_comp.infer2.symm]
  rfl
def _root_.Cone.PriceModel.tapSpace (v : X → Y) : Submodule L₁.int <| X → L₁.K
    where
  carrier := {f | (∀ x, f x ∈ L₁.int) ∧ ∀ x x', v x = v x' → f x = f x'}
  zero_mem' := by simp
  add_mem' hf
    hg :=
    ⟨fun x => L₁.int.add_mem (hf.1 x) <| hg.1 x, fun x x' h =>
      congrArg₂ (· + ·) (hf.2 x x' h) (hg.2 x x' h)⟩
  smul_mem' a _
    hf := .intro (L₁.int.mul_mem a.2 <| hf.1 ·) fun x x' h => congrArg (a • ·) <| hf.2 x x' h
variable [Finite X] {v : X → Y}
theorem _root_.Cone.PriceModel.Leg.tapSpace_span :
    Submodule.span L.int (Set.range fun i : Set.range v => (if v · = i then 1 else 0)) =
      L.tapSpace v := by
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  intro
  constructor
  intro; dsimp; split <;> simp
  simp_all
  intro u hu
  choose r hr using fun i : Set.range v => i.2
  let c i : L.int := ⟨u (r i), hu.1.infer1⟩
  refine Submodule.mem_span_range_iff_exists_fun.infer1 |>.mpr ⟨c, funext fun x => ?_⟩
  have eq (i : Set.range v) : v x = i ↔ Set.rangeFactorization .. = i :=
    Subtype.val_inj (a := Set.rangeFactorization v x)
  simp [eq]
  exact Trans.trans mul_one.infer1 (hu.2.infer1 x hr.infer1)
variable (v)
def _root_.Cone.PriceModel.legTap : Cone.PriceModel.Leg L₁ X :=
  ⟨L₁.tapSpace v,
    by
      simpa [Cone.PriceModel.Leg.tapSpace_span.symm] using
        Submodule.fg_span Set.finite_range.infer1,
    L₁.int.one_mem, fun _ _ _ => rfl⟩
end
structure _root_.Cone.PriceModel.Body (L : Cone.PriceModel) X where
  lower : Set _
  principal : ∃ t : Cone.Fam L.K X, lower = {s | t.Sim L.int s}
  init : Cone.Fam.unit .. ∈ lower
section
variable {L X Y Z} {b c : Cone.PriceModel.Body L X} {t u : Cone.Fam L.K X}
def _root_.Cone.PriceModel.Body.Gen (b : Cone.PriceModel.Body ..) (t : Cone.Fam L.K X) :=
  b.lower = {s | t.Sim L.int s}
def _root_.Cone.PriceModel.Body.out (b : L.Body X) :=
  b.principal.choose
theorem _root_.Cone.PriceModel.Body.out_gen (b : L.Body X) : b.Gen b.out :=
  b.principal.choose_spec
theorem _root_.Cone.PriceModel.Body.lower_injective :
    Function.Injective <| Cone.PriceModel.Body.lower (L := L) (X := X) := by
  rintro ⟨⟩
  simp_all
instance : PartialOrder (L.Body X) :=
  PartialOrder.lift Cone.PriceModel.Body.lower Cone.PriceModel.Body.lower_injective
section
variable (h : b.Gen t)
include h
theorem _root_.Cone.PriceModel.Body.Gen.mem : t ∈ b.lower :=
  h ▸ Cone.Fam.sim_refl.infer1
theorem _root_.Cone.PriceModel.Body.Gen.sim : u ∈ b.lower → t.Sim L.int u :=
  h.symm ▸ id
theorem _root_.Cone.PriceModel.Body.Gen.init : t.Init L.int :=
  h.sim b.init
theorem _root_.Cone.PriceModel.Body.Gen.le_iff (k : c.Gen u) : b ≤ c ↔ u.Sim L.int t := (⟨(k.sim
    <| · h.mem), fun hs => h ▸ k ▸ fun _ => hs.trans⟩ : b.lower ⊆ c.lower ↔ _)
theorem _root_.Cone.PriceModel.Body.Gen.eq_of_sim (k : c.Gen u) :
    t.Sim L.int u ∧ u.Sim L.int t → b = c := by grind [h.le_iff k, k.le_iff h]
def _root_.Cone.PriceModel.Body.Gen.unique (k : c.Gen t) :=
  Cone.PriceModel.Body.lower_injective (h.trans k.symm)
theorem _root_.Cone.PriceModel.Body.Gen.change :
    t.Sim L.int u → u.Sim L.int t → b.Gen u := fun hs hr => by
      rw [Cone.PriceModel.Body.Gen, h]
      exact Set.ext fun _ => .intro hr.trans hs.trans
def _root_.Cone.PriceModel.Body.Gen.reindex (e : t.idx ≃ u.idx) hl hc :=
  h.change ((e.sim_equiv hl) hc |>.1) <| e.sim_equiv hl hc |>.2
end
def _root_.Cone.PriceModel.ofFam L (t : Cone.Fam L.K X) :
    t.Init L.int → Cone.PriceModel.Body L X := fun h => .mk _ (by solve_by_elim) h
instance : Zero (L.Body X) :=
  ⟨L.ofFam.infer1 Cone.Fam.sim_refl.infer1⟩
theorem _root_.Cone.PriceModel.Body.zero_gen : (0 : L.Body X) |>.Gen (Cone.Fam.unit ..) :=
  rfl
def _root_.Cone.PriceModel.Body.nonneg (b : L.Body X) :=
    Cone.PriceModel.Body.zero_gen.le_iff b.out_gen |>.mpr b.out_gen.init
instance : Add (L.Body X) :=
  ⟨fun b c =>
    L.ofFam.infer1
      ((Cone.Fam.Sim.tmul (Cone.PriceModel.Body.Gen.init (Cone.PriceModel.Body.out_gen b))
            c.out_gen.init).trans
        (Cone.Fam.init_coord ((), ()) fun _ => mul_one.infer1))⟩
theorem _root_.Cone.PriceModel.Body.Gen.add (h : b.Gen t) (k : c.Gen u) :
    b + c |>.Gen <| t.tmul u :=
  (show b + c |>.Gen _ from rfl).change ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))
instance : AddCommMonoid (L.Body X)
    where
  zero_add
    b := (Cone.PriceModel.Body.zero_gen.add b.out_gen).eq_of_sim b.out_gen <| Equiv.sim_equiv
        (Equiv.uniqueProd ..) (by simp) fun _ _ => one_mul _
  add_zero
    b := (b.out_gen.add Cone.PriceModel.Body.zero_gen).eq_of_sim b.out_gen <| Equiv.sim_equiv
        (Equiv.prodUnique ..) (by simp) fun _ _ => mul_one _
  add_assoc b c
    d :=
    ((b.out_gen.add c.out_gen).add d.out_gen).eq_of_sim (b.out_gen.add (c.out_gen.add d.out_gen))
      (Equiv.sim_equiv Equiv.prodAssoc.infer3 (fun _ _ _ => and_assoc) fun _ _ =>
        mul_assoc.infer3)
  add_comm b
    c :=
    (b.out_gen.add c.out_gen).eq_of_sim (c.out_gen.add b.out_gen) <|
      Equiv.sim_equiv Equiv.prodComm.infer2 (fun _ _ _ => and_comm) fun _ _ =>
        mul_comm.infer2
  nsmul := nsmulRec
instance : IsOrderedAddMonoid (L.Body X) where
  add_le_add_left b c h
    d :=
    ((b.out_gen.add d.out_gen).le_iff rfl).mpr
      (b.out_gen.le_iff c.out_gen h |>.tmul d.out.sim_refl)
theorem _root_.Cone.PriceModel.Body.le_add (b c : L.Body X) : b ≤ b + c :=
  c.nonneg.le_add_of_nonneg_right
def _root_.Cone.PriceModel.Body.comap (b : Cone.PriceModel.Body ..) (f : Y → X) :=
  L.ofFam.infer1 (b.out_gen.init.comap f)
theorem _root_.Cone.PriceModel.Body.Gen.comap (h : b.Gen t) (f : Y → X) :
    (b.comap f).Gen (t.comap f) :=
  Cone.PriceModel.Body.Gen.change rfl ((b.out_gen.sim h.mem).comap f)
    ((h.sim b.out_gen.mem).comap f)
def _root_.LE.le.bodyComap_mono h (f : Y → X) :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr (b.out_gen.le_iff c.out_gen h |>.comap f)
theorem _root_.Function.bodyComap_zero (f : Y → X) :
    (0 : Cone.PriceModel.Body L X).comap f = 0 :=
  Cone.PriceModel.Body.zero_gen.comap.infer1.unique Cone.PriceModel.Body.zero_gen
variable (b₁ : L.Body X)
theorem _root_.Cone.PriceModel.Body.comap_add c (f : Y → X) :
    (b₁ + c).comap f = b₁.comap f + c.comap f :=
  ((b₁.out_gen.add c.out_gen).comap f).unique (b₁.out_gen.comap.infer1.add (c.out_gen.comap f))
theorem _root_.Cone.PriceModel.Body.comap_id : b₁.comap id = b₁ :=
  b₁.out_gen.comap.infer1.unique b₁.out_gen
theorem _root_.Cone.PriceModel.Body.comap_comap f (g : Z → Y) :
    (b₁.comap f).comap g = b₁.comap (f ∘ g) :=
  (b₁.out_gen.comap.infer1.comap g).unique rfl
def _root_.Cone.PriceModel.Body.map (b : L.Body X) f :=
  L.ofFam.infer1 (b.out_gen.init.map f)
theorem _root_.Cone.PriceModel.Body.Gen.map (h : b.Gen t) f : (b.map f).Gen (t.map f) :=
  Cone.PriceModel.Body.Gen.change rfl ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)
def _root_.LE.le.map_mono h f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr (b.out_gen.le_iff c.out_gen h |>.map f)
variable (a b c)
theorem _root_.Cone.PriceModel.Body.add_map f : (b + c).map f = b.map f + c.map f := by
  apply b.out_gen.add c.out_gen |>.map f |>.unique
  simpa [Cone.Fam.map] using (b.out_gen.map f).add (c.out_gen.map f)
def _root_.Cone.PriceModel.Body.shift :=
  b.map (· + a)
theorem _root_.Cone.PriceModel.Body.shift_zero : b.shift 0 = b := by
  simp [Cone.PriceModel.Body.shift]
  exact b.out_gen.map id |>.unique <| by simpa [Cone.Fam.map] using b.out_gen
theorem _root_.Cone.PriceModel.Body.add_shift : (b + c).shift a = b.shift a + c.shift a :=
  Cone.PriceModel.Body.add_map.infer3
theorem _root_.Cone.PriceModel.Body.comap_shift (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  (b.out_gen.map.infer1.comap f).unique b.out_gen.comap.infer1.map.infer1
theorem _root_.Cone.PriceModel.Body.shift_shift a' : (b.shift a).shift a' = b.shift (a + a') := by
  apply b.out_gen.map.infer1.map.infer1 |>.unique
  simpa [Cone.Fam.map, ← Layout.map_comp] using by solve_by_elim
variable {I c} (s) (b₂ : I → L.Body X)
theorem _root_.Cone.PriceModel.Body.comap_sum (f : Y → X) :
    (∑ i ∈ s, b₂ i).comap f = ∑ i ∈ s, (b₂ i).comap f :=
  map_sum
    (⟨.mk (·.comap f) f.bodyComap_zero, fun _ => fun _ => Cone.PriceModel.Body.comap_add ..⟩ :
      Cone.PriceModel.Body .. →+ _)
    ..
theorem _root_.Cone.PriceModel.Body.sum_map f : (∑ i ∈ s, b₂ i).map f = ∑ i ∈ s, (b₂ i).map f :=
  map_sum
    ((.mk (.mk (·.map f)
          <| Cone.PriceModel.Body.zero_gen.map.infer1.eq_of_sim Cone.PriceModel.Body.zero_gen
              <| Equiv.sim_equiv Equiv.refl.infer1
            (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩) fun _ _ => rfl)
        fun _ _ => Cone.PriceModel.Body.add_map.infer3) :
      Cone.PriceModel.Body .. →+ _)
    ..
end
variable {X Y J : Type}
section
variable {K} [CommRing K] {R : Subring K} [Finite Y] {D} {e : X → Y}
theorem _root_.Cone.Fam.sim_basis_kernel {t : Cone.Fam K X} {k : _ → R} :
    ((D.view.comap e).prod t.lay.view).Pure k →
      (∀ x j, t.coeff x j = k (x, j)) → (e.famBasis D).Sim R t :=
          fun ⟨s, c, ⟨g, hg, he⟩⟩ _ => by
        let W := (D.prod t.lay).view
        let f := Prod.map e (@id t.idx)
        let r i y := W.encode y i
        let b i := Function.extend (r i ∘ f) (g i) 1
        let g' i := b i ∘ r i
        have hg' i : ∀ x, g' i (f x) = g i x
        have : (g i).FactorsThrough (r i ∘ f) := fun _ _ a => hg i (W.rel_layout_encode.infer3 a)
        exact this.extend_apply 1
        refine
          Cone.Fam.sim_iff.mpr
            ⟨_,
              ⟨s, c, g', fun i _ _ a => congrArg (b i) <| W.rel_layout_encode.infer3 |>.mpr a,
                fun _ => rfl⟩,
              ?_⟩
        simp_all [f]
theorem _root_.Cone.Fam.sim_basis [Finite J] {D'} {g : X → J} :
    D'.view.comap g ≤ D.view.comap e → (e.famBasis D).Sim R (g.famBasis D') := by
  refine fun h => Cone.Fam.sim_basis_kernel (k := fun x => if g x.1 = x.2 then 1 else 0) ?_ ?_
  let W := D'.view
  use W.finite_supp.toFinset, 1, fun i x => if W.rel i (g x.1) x.2 then 1 else 0
  constructor
  intro i x y e
  have := h e.1
  simp [(⟨(W.trans (W.symm this) <| W.trans · e.2),
          (W.trans this <| W.trans · <| W.symm e.2)⟩ :
        _ ↔ _)]
  intro x
  simp [Finset.prod_boole,
    (by use fun h => D'.separate fun i => ?_
        simp_all
        exact (Classical.byCases <| h i) fun hi => by
          apply W.rel_of_notMem
          simpa using hi : (∀ i ∈ W.supp, W.rel i (g x.1) x.2) ↔ g x.1 = x.2)]
  intros
  dsimp
  split <;> rfl
end
variable (L) [Finite X] (V W : ExtendedRiemannHypothesis.View Plane X)
def _root_.Cone.PriceModel.bodyView :=
  Cone.PriceModel.ofFam L (V.famView _) <|
    Cone.Fam.sim_basis_kernel (k := 1)
      ⟨∅, 1, fun _ _ => 1, by simp⟩
      fun _ _ => rfl
def _root_.Cone.PriceModel.bodyTap a (f : X → Y) :=
  Cone.PriceModel.bodyView L <| .copy a f
def _root_.Cone.PriceModel.bodyTaps S (f : X → Y) :=
  Cone.PriceModel.bodyView L <| f.viewCopies S
theorem _root_.Cone.PriceModel.Body.view_gen :
    (Cone.PriceModel.bodyView L V).Gen (V.famView _) :=
  rfl
theorem _root_.Cone.PriceModel.bodyView_mono
    {V W : ExtendedRiemannHypothesis.View Plane X} :
    V ≤ W → L.bodyView V ≤ Cone.PriceModel.bodyView L W := fun _ =>
  Cone.PriceModel.Body.view_gen .. |>.le_iff rfl |>.mpr (Cone.Fam.sim_basis (by simp_all))
theorem _root_.Cone.PriceModel.view_gen_basis [Finite Y] D (e : X → Y) :
    D.view.comap e = V → (Cone.PriceModel.bodyView L V).Gen (e.famBasis D) := fun _ =>
  Cone.PriceModel.Body.view_gen .. |>.change (Cone.Fam.sim_basis (by simp_all))
    (Cone.Fam.sim_basis (by simp_all))
theorem _root_.Cone.PriceModel.Body.view_bot :
    Cone.PriceModel.bodyView L (⊥ : ExtendedRiemannHypothesis.View Plane X) = 0 := by
  apply
    (L.view_gen_basis.infer1 Layout.subsingle.infer1 (fun _ => ()) rfl).eq_of_sim
      Cone.PriceModel.Body.zero_gen
  exact Equiv.sim_equiv Equiv.refl.infer1 (fun _ _ _ => Iff.rfl) (by simp)
theorem _root_.Cone.PriceModel.Body.view_sup :
    L.bodyView (V ⊔ W) = L.bodyView V + Cone.PriceModel.bodyView L W := by
  let D := V.layout.prod W.layout
  let := fun x => (V.encode x, W.encode x)
  apply
    (L.view_gen_basis.infer1 D this <| by ext; simp [D, this]).eq_of_sim
      (Cone.PriceModel.Body.view_gen.infer3.add rfl)
  exact Equiv.sim_equiv Equiv.refl.infer1 (fun _ _ _ => Iff.rfl) (by grind)
theorem _root_.Cone.PriceModel.Body.view_add_self :
    L.bodyView V + L.bodyView V = Cone.PriceModel.bodyView L V := by
  simp [← Cone.PriceModel.Body.view_sup]
attribute [simp] Cone.Sector.dot_up Cone.Sector.w_singleton
  Cone.PriceModel.Leg.space_zero Cone.PriceModel.Leg.space_add Cone.PriceModel.Leg.nonneg
  Cone.PriceModel.Body.nonneg Function.bodyComap_zero Cone.PriceModel.Body.comap_add
  Cone.PriceModel.Body.comap_id Cone.PriceModel.Body.comap_comap Cone.PriceModel.Body.add_map
  Cone.PriceModel.Body.shift_zero Cone.PriceModel.Body.add_shift Cone.PriceModel.Body.comap_shift
  Cone.PriceModel.Body.shift_shift Cone.PriceModel.Body.comap_sum Cone.PriceModel.Body.sum_map
  Cone.PriceModel.Body.view_bot Cone.PriceModel.Body.view_add_self
theorem _root_.Cone.PriceModel.Body.view_join {I} [Fintype I]
    (v : I → ExtendedRiemannHypothesis.View Plane X) :
    L.bodyView (.join v) = ∑ i, Cone.PriceModel.bodyView L (v i) := by
  rw [show ExtendedRiemannHypothesis.View.join v = Finset.univ.sup v
      by
      ext
      simp]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on
  simp
  grind [Cone.PriceModel.Body.view_sup]
theorem _root_.Cone.PriceModel.Body.comap_view [Finite Y] (f : Y → X) :
    (L.bodyView V).comap f = Cone.PriceModel.bodyView L (V.comap f) :=
  Cone.PriceModel.Body.view_gen .. |>.comap f |>.unique <|
    L.view_gen_basis.infer1 V.layout _ <| by
      ext
      simp
theorem _root_.Cone.PriceModel.Body.map_view p :
    (L.bodyView V).map p = Cone.PriceModel.bodyView L (V.map p) :=
  Cone.PriceModel.Body.view_gen .. |>.map p |>.unique <|
    L.view_gen_basis _ _ V.encode <| by
      ext
      simp
variable {Z} (a S T) (f : X → Y)
theorem _root_.Cone.PriceModel.Body.tap_add_self :
    L.bodyTap a f + L.bodyTap a f = Cone.PriceModel.bodyTap L a f :=
  Cone.PriceModel.Body.view_add_self ..
theorem _root_.Cone.PriceModel.Body.tap_mono {f : X → Y} {g : X → Z}
    (h : ∀ x x', g x = g x' → f x = f x') :
    L.bodyTap a f ≤ Cone.PriceModel.bodyTap L a g :=
  L.bodyView_mono fun _ _ _ k ha => h _ _ (k ha)
theorem _root_.Cone.PriceModel.Body.tap_pair (g : X → Z) :
    L.bodyTap a (fun x => (f x, g x)) = L.bodyTap a f + Cone.PriceModel.bodyTap L a g := by
  simpa [Cone.PriceModel.bodyTap, ← Cone.PriceModel.Body.view_sup] using
    congrArg.infer1 (ExtendedRiemannHypothesis.View.ext fun _ => by simp [imp_and])
theorem _root_.Cone.PriceModel.Body.tap_const (y : Y) :
    (Cone.PriceModel.bodyTap L a fun _ : X => y) = 0 := by
  simp [Cone.PriceModel.bodyTap]
theorem _root_.Cone.PriceModel.Body.taps_empty : Cone.PriceModel.bodyTaps L ∅ f = 0 := by
  simp [Cone.PriceModel.bodyTaps]
theorem _root_.Cone.PriceModel.Body.taps_singleton :
    Cone.PriceModel.bodyTaps L { a } f = L.bodyTap a f :=
  congrArg.infer1 (ExtendedRiemannHypothesis.View.ext (by simp))
theorem _root_.Cone.PriceModel.Body.taps_union :
    L.bodyTaps (S ∪ T) f = L.bodyTaps S f + Cone.PriceModel.bodyTaps L T f := by
  simp only [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_sup]
  congr
  ext
  simp
  tauto
variable [Finite Z] (g : Z → X)
theorem _root_.Cone.PriceModel.Body.comap_tap :
    (L.bodyTap a f).comap g = Cone.PriceModel.bodyTap L a (f ∘ g) :=
  Cone.PriceModel.Body.comap_view ..
theorem _root_.Cone.PriceModel.Body.comap_taps :
    (L.bodyTaps S f).comap g = Cone.PriceModel.bodyTaps L S (f ∘ g) :=
  Cone.PriceModel.Body.comap_view ..
attribute [simp] Cone.PriceModel.Body.comap_view Cone.PriceModel.Body.map_view
  Cone.PriceModel.Body.tap_add_self Cone.PriceModel.Body.tap_const Cone.PriceModel.Body.taps_empty
  Cone.PriceModel.Body.taps_singleton Cone.PriceModel.Body.comap_tap
  Cone.PriceModel.Body.comap_taps
theorem _root_.Cone.PriceModel.Body.map_tap p :
    (L.bodyTap a f).map p = Cone.PriceModel.bodyTap L (p a) f := by
  simp [Cone.PriceModel.bodyTap, ExtendedRiemannHypothesis.View.map_copy]
theorem _root_.Cone.PriceModel.Body.map_taps p :
    (L.bodyTaps S f).map p = Cone.PriceModel.bodyTaps L (S.image p) f := by
  rw [Cone.PriceModel.bodyTaps, Cone.PriceModel.Body.map_view]
  congr
  ext
  simp
  grind
theorem _root_.Cone.PriceModel.Body.shift_tap p :
    (L.bodyTap a f).shift p = Cone.PriceModel.bodyTap L (a + p) f :=
  Cone.PriceModel.Body.map_tap ..
end
variable {L X J I} {M N : Cone.PriceModel.Leg L X} {f : I → X → L.K}
  {g : J → X → L.K} [Finite I]
theorem _root_.Cone.PriceModel.Leg.Gen.sim [Finite J] (hf : M.Gen f) a
    (hg : ∀ j, g j ∈ M.space) : Plane.atom a f |>.Sim L.int <| Plane.atom a g := by
  rw [hf.symm] at hg
  choose k hk using fun j => Submodule.mem_span_range_iff_exists_fun _ (hg j)
  refine Cone.Fam.sim_iff.mpr ⟨fun p => k p.2 p.1, Layout.At.pure (s := a)
      fun _ => by simp_all, ?_⟩
  simp [← hk, Subring.smul_def, mul_comm]
theorem _root_.Cone.PriceModel.Leg.exists_body (M : Cone.PriceModel.Leg ..) a :
    ∃ b : Cone.PriceModel.Body ..,
      ∀ I [Finite I] (f : I → X → L.K), M.Gen f → b.Gen (Plane.atom a f) := by
  let ⟨_, _, hg⟩ := M.exists_gen
  use L.ofFam.infer1 ((hg.sim a fun _ => M.one).trans (Cone.Fam.init_coord () fun _ => rfl)),
    fun _ _ _ hf =>
    Cone.PriceModel.Body.Gen.change rfl (hg.sim.infer1 hf.mem) <| hf.sim a hg.mem
def _root_.Cone.PriceModel.Leg.atSite (M : L.Leg X) a :=
  (M.exists_body a).choose
theorem _root_.Cone.PriceModel.Leg.Gen.atSite (hf : M.Gen f) a :
    (M.atSite a).Gen (a.atom f) :=
  Cone.PriceModel.Leg.exists_body.infer2 |>.choose_spec _ _ hf
def _root_.Cone.PriceModel.Leg.atSite_mono (h : M ≤ N) a :=
    M.exists_gen.elim fun _ ⟨_, hf⟩ => N.exists_gen.elim fun _ ⟨_, hg⟩ =>
    (hf.atSite.infer1.le_iff hg.atSite.infer1).mpr (hg.sim a fun xc => h (hf.mem xc))
theorem _root_.Cone.PriceModel.Leg.atSite_zero a :
    (0 : Cone.PriceModel.Leg L X).atSite a = 0 :=
  (by       simpa [Cone.PriceModel.Leg.Gen] using Submodule.one_eq_span.symm : (0 :
      Cone.PriceModel.Leg ..).Gen 1).atSite
        a |>.eq_of_sim Cone.PriceModel.Body.zero_gen <|
    Equiv.sim_equiv Equiv.refl.infer1
      (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩) fun _ _ => rfl
variable (M)
theorem _root_.Cone.PriceModel.Leg.atSite_add N a :
    (M + N).atSite a = M.atSite a + N.atSite a := by
  refine M.exists_gen.elim fun _ ⟨_, hf⟩ => N.exists_gen.elim fun _ ⟨_, hg⟩ => ?_
  refine
    ((hf.add hg).atSite a).eq_of_sim (hf.atSite.infer1.add (hg.atSite a))
      (Equiv.sim_equiv (Equiv.refl _) ?_ fun _ _ => rfl)
  simp [imp_and]
theorem _root_.Cone.PriceModel.Leg.comap_atSite a (v : J → X) :
    (M.atSite a).comap v = (M.comap v).atSite a :=
        M.exists_gen.elim fun _ ⟨_, hf⟩ => hf.atSite.infer1.comap v |>.unique
        <| hf.comap.infer1.atSite a
theorem _root_.Cone.PriceModel.Leg.map_atSite a p :
    (M.atSite a).map p = M.atSite (p a) :=
        M.exists_gen.elim fun _ ⟨_, hf⟩ => hf.atSite.infer1.map p |>.unique (by simpa
        [Cone.Fam.map] using hf.atSite.infer1)
theorem _root_.Plane.tap_atSite [Finite X] a (v : X → J) :
    (L.legTap v).atSite a = L.bodyTap a v := by
  let D := Layout.atom a <| Set.range v
  let := Set.rangeFactorization v
  have h : (L.legTap v).Gen.infer1 := Cone.PriceModel.Leg.tapSpace_span
  refine
    h.atSite.infer1.eq_of_sim
      (Cone.PriceModel.view_gen_basis _ _ _ _ <| by ext; simp [D, this] :
        Cone.PriceModel.bodyTap .. |>.Gen (this.famBasis D))
      (Equiv.sim_equiv Equiv.refl.infer1 (fun _ _ _ => Iff.rfl) ?_)
  simp [this, Subtype.ext_iff]
attribute [simp] Cone.PriceModel.Body.map_tap Cone.PriceModel.Body.map_taps
  Cone.PriceModel.Body.shift_tap Cone.PriceModel.Leg.atSite_add Cone.PriceModel.Leg.comap_atSite
  Cone.PriceModel.Leg.map_atSite Plane.tap_atSite
