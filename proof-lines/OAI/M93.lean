-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M86

-- Shared assumptions for finite families used by the Beal modules below.
class FiniteFamily {ι : Type*} (A : ι → Type*) : Prop where
  [fin : Finite.Each A]
  [inh : Nonempty.Each A]
attribute [instance 10] FiniteFamily.fin FiniteFamily.inh FiniteFamily.mk
class FiniteGroups {ι : Type*} (A : ι → Type*) where
  [fin : Finite.Each A]
  [grp : AddCommGroup.Each A]
attribute [instance 10] FiniteGroups.fin FiniteGroups.grp FiniteGroups.mk
noncomputable section
open Classical
section
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Cone.Rows.costsTendsto_cost [Cone.Costs] {L X} [FiniteNE X]
    {b : Cone.PriceModel.Body L X} R :
    b.Sep →
      Filter.atTop.Tendsto (fun r => (b.backed R r).ord - r * R.base) (𝓝 (b.cost R.env)) :=
  R.proofTendsto_cost
variable {L X} {b c : Cone.PriceModel.Body L X}
theorem _root_.LE.le.frameLE_of_le : b ≤ c → b.FrameLE c 0 := fun h Y _ _ f s hs => by
  simp
  exact Cone.Costs.ord_mono hs.add_right.infer1 (le_rfl.add_le_add (h.bodyComap_mono f))
variable [Cone.Costs] [FiniteNE X]
theorem _root_.Cone.PriceModel.Body.FrameLE.cost {d} (h : b.FrameLE c d) A :
    b.Sep → c.Sep → b.cost A ≤ c.cost A + d := by
  intro hb hc
  obtain ⟨R, rfl⟩ := A.rows_exists
  grind [le_of_tendsto_of_tendsto' (R.costsTendsto_cost hb)
        ((R.costsTendsto_cost hc).add_const d),
    sub_add_eq_add_sub, sub_le_sub_right h.stage.infer2]
theorem _root_.Cone.Costs.drift_tap L (A : Cone.Env X) a :
    (Cone.PriceModel.bodyTap L a id).cost A = A.drift a := by
  simpa [Cone.Costs.cost_tap_zero] using Cone.Costs.cost_shift A (Plane.sep_tap 0) a
def _root_.Cone.Rows.stage_antitone R hb :=
  LE.le.antitone_of_convex_bdd (b.stage_convex R) (R.costsTendsto_cost hb).isBoundedUnder_le
end
section
open BigOperators Topology
  -- From OAI/NumberTheory/Beal/Gauss/Zoom.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Gauss/Mirror.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K A} [Field K] [NumberField K]
theorem _root_.RingHom.System.exists_zoom [Field A] {i : K →+* A} (S : i.System) :
    Nonempty S.Zoom := by
  let F : Filter <| ℕ × ℕ := Filter.atTop.curry Filter.atTop
  have : F.NeBot := Mean.curry_neBot ..
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ) := 1 / (m + 1 : ℝ)
  have tp m : 0 < t m := by positivity
  have tt : Filter.Tendsto t .. := tendsto_one_div_add_atTop_nhds_zero_nat
  let (o : Option ℝ) x := o.elim (t x.2) (· / b x)
  obtain ⟨R⟩ :=
    Filter.exists_refinement F fun (p : _ × _) x => S.mean p.1 <| this p.2 x
  let z v := Classical.choice (R.mean (v, Option.none)).nonempty
  refine
    ⟨R.I, R.U, _, by simp,
      (Filter.tendsto_add_atTop_nat.infer1.comp
            (Filter.tendsto_fst.mono_left Filter.curry_le_prod)).comp
        R.tendsto,
      _, by solve_by_elim,
      (by   intro s hs
            exact Filter.mem_curry_iff.mpr <| Filter.Eventually.of_forall fun n => by
              have := tt.const_mul ↑(n + 1)
              rw [MulZeroClass.mul_zero] at this
              tauto : Filter.Tendsto (fun x => b x * t x.2) ..).comp R.tendsto, fun xc =>
      R.pr (z xc), ?_, _, _, _, fun {v κ} f hb hn g => R.fatou (p := (v, κ)) f hb hn g⟩
  intro v f hb hn this
  refine (R.calm (z v) _ (by grind) fun x => hn.infer1 Nat.succ_pos.infer1 _
      <| tp.infer1) fun s hs => ?_
  exact
    Filter.mem_curry_iff.mpr
      (Filter.Eventually.of_forall fun n =>
        (this _ n.succ_pos).comp (tendsto_nhdsWithin_iff.mpr ⟨tt, by simp_all⟩) hs)
variable {B} [Field A] [Field B] {i : K →+* A} {ν X} [Finite ν] [Finite X]
  (T : Gauss.Trial A ν X) (a) (p : Cone.PriceAt B) (w₃) (S : i.System)
  (T₁ : Gauss.Trial A ν X)
def _root_.Gauss.Trial.body :=
  p.lab.bodyView T.tap + ∑ s, (T.leg a p w₃ s).atSite (T.site s)
theorem _root_.Gauss.Trial.body_sep : T.body a p w₃ |>.Sep :=
  (ExtendedRiemannHypothesis.View.Separates.sep_view T.sep).add_right.infer1
def _root_.Gauss.Trial.price :=
  T.body a p w₃ |>.cost T.env
def _root_.RingHom.System.coldPrice w :=
  T₁.price S.arena S.cold w
def _root_.RingHom.System.loss w {v t} (s : S.Ω v t) :=
  S.coldPrice T₁ w - T₁.price S.arena (S.lab s) w
structure _root_.RingHom.System.Valid where
  hom {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T₁ : Gauss.Trial A ν X) w
    {g} : 0 < g → S.coldPrice (T₁.scale g) (g • w) = g * S.coldPrice T₁ w
  nonneg {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T₁ : Gauss.Trial A ν X)
    w {v t} (ht : 0 < t) (s : S.Ω v t) : 0 ≤ S.loss T₁ w s
  bdd {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T₁ : Gauss.Trial A ν X) w v
    {t} : 0 < t → Function.Bdd (S.loss T₁ w : S.Ω v t → ℝ)
  bound {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T₁ : Gauss.Trial A ν X) v :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T₁ w) ≤ t * C
  pf {ν X : Type} [Finite ν] [Fintype X] [Nonempty X] (T₁ : Gauss.Trial A ν X) w
    V {t} (ht : 0 < t) M (w₁ w₂ : (K →+* ℂ) → FnR ν) q (hq : 0 ≤ q) {J} [Fintype J]
    [Nonempty J] (sign : J → FnB ν) :
    T₁.Arch i (fun σ j => (w₁ σ j - w j + q * (w₂ σ j - w j)) / t) M sign →
      ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T₁ w) ≤
        𝔼 σ,
          (t * (M σ + T₁.dim) + (S.coldPrice T₁ (w₁ σ) - S.coldPrice T₁ w) +
            q * (S.coldPrice T₁ (w₂ σ) - S.coldPrice T₁ w))
def _root_.Gauss.Existence :=
  ∀ {K A} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A), ∃ S : i.System, S.Valid
variable {S}
theorem _root_.RingHom.System.Zoom.loss_cold (Q : S.Zoom) (h : S.Valid) v {ν X}
    [Finite.Each ν] [FiniteFamily X] (T : ∀ n, Gauss.Trial A _ <| X n)
    (w : ∀ n, ν n → ℝ) :
    Filter.Tendsto (fun j => (S.loss (T _) (w (Q.b j))) (Q.cold v j)) Q.U (𝓝 0) := by
  refine
    Q.calm_cold (fun n _ => S.loss (T n) (w n)) (fun _ _ _ => h.bdd.infer3)
      (fun _ _ _ => h.nonneg.infer2) fun n _ => ?_
  let ⟨c, hc⟩ := h.bound (T n) v
  let ⟨ht, hpos⟩ :=
    tendsto_nhdsWithin_iff.mp (Filter.tendsto_id : (Filter.Tendsto id) (𝓝[>] (0 : ℝ)) _)
  have := ht.mul_const c
  simp at this
  exact tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' this
      (hpos.mono fun d hd => S.mean.infer2 |>.nonneg (h.bdd.infer2 _ hd) (h.nonneg.infer2 hd))
          (by grind [hpos.mono])
theorem _root_.Gauss.Trial.price_scale [Cone.Costs] [Nonempty X] {g} (hg : 0 < g) :
    T.price (a.scale g) (p.scale hg) w₃ = g⁻¹ * (T.scale g).price a p (g • w₃) := by
  let b q := T.body a q (g • w₃)
  let c := (T.scale g).body a p (g • w₃)
  change b.infer1.cost T.env = g⁻¹ * c.cost T.env
  generalize T.env = E
  obtain ⟨R, rfl⟩ := E.rows_exists
  apply tendsto_nhds_unique (R.costsTendsto_cost T.body_sep.infer3)
  apply
    (((R.costsTendsto_cost ((T.scale g).body_sep ..)).comp
            (Filter.tendsto_id.const_mul_atTop hg)).const_mul
        _).congr
  intro r
  have gen q : ((b q).backed R r).Gen.infer1 :=
    .add (.add rfl (Cone.PriceModel.Body.gen_sum fun s => T.gen_leg .. |>.atSite _)) rfl
  have : (R.backs r).map (g • ·) = R.backs (g * r)
  simp [Cone.Rows.backs, ExtendedRiemannHypothesis.View.map]
  grind [smul_smul]
  have eq : ((b p).backed R r).map (g • ·) = c.backed R (g * r)
  simp [Cone.PriceModel.Body.backed, b, c, Gauss.Trial.body, this]
  rfl
  simp [mul_sub, mul_assoc, hg.ne']
  rw [eq.symm, Cone.Costs.ord_eq (gen (p.scale hg)), Cone.Costs.ord_eq ((gen p).map _)]
  exact (p.scale_real hg ..).symm
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
variable {ι : Type*} (u : Ultrafilter ι)
def _root_.Ultrafilter.vanishing : Submodule ℝ <| ι → ℝ
    where
  carrier := {f | Filter.Tendsto f u (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by simpa using! hf.add hg
  smul_mem' c f hf := by simpa using! hf.const_mul c
def _root_.Ultrafilter.Asymptotic :=
  _ ⧸ u.vanishing
instance : AddCommGroup u.Asymptotic :=
  inferInstanceAs (AddCommGroup (_ ⧸ u.vanishing))
instance : Module ℝ u.Asymptotic :=
  inferInstanceAs (Module.infer1 (_ ⧸ u.vanishing))
def _root_.Ultrafilter.asymptoticMk : FnR ι →ₗ[ℝ] u.Asymptotic :=
  u.vanishing.mkQ
theorem _root_.Ultrafilter.Asymptotic.mk_surjective : Function.Surjective u.asymptoticMk :=
  u.vanishing.mkQ_surjective
def _root_.Ultrafilter.asymptoticConst :=
  u.asymptoticMk.comp (LinearMap.pi fun _ => .id)
theorem _root_.Ultrafilter.Asymptotic.mk_const a :
    (u.asymptoticMk fun _ => a) = u.asymptoticConst a :=
  rfl
variable {b g a u}
theorem _root_.Ultrafilter.Asymptotic.mk_eq :
    u.asymptoticMk b = u.asymptoticMk g ↔ Filter.Tendsto (fun i => b i - g i) u (𝓝 0) :=
  Submodule.Quotient.eq.infer1
theorem _root_.Ultrafilter.Asymptotic.mk_eq_const :
    u.asymptoticMk b = u.asymptoticConst a ↔ Filter.Tendsto b u (𝓝 a) := by
  rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.Asymptotic.mk_eq,
    tendsto_sub_nhds_zero_iff]
theorem _root_.Ultrafilter.Asymptotic.mk_eq_zero :
    u.asymptoticMk b = 0 ↔ Filter.Tendsto b u (𝓝 0) :=
  Ultrafilter.Asymptotic.mk_eq_const
theorem _root_.Ultrafilter.Asymptotic.mk_congr :
    b =ᶠ[u] g → u.asymptoticMk b = u.asymptoticMk g := fun h =>
  Ultrafilter.Asymptotic.mk_eq.mpr (tendsto_const_nhds.congr' (h.mono (by simp_all)))
theorem _root_.Ultrafilter.Asymptotic.const_inj :
    u.asymptoticConst a = u.asymptoticConst b ↔ a = b :=
  ⟨fun h => tendsto_nhds_unique tendsto_const_nhds <| Ultrafilter.Asymptotic.mk_eq_const.mp h,
    by solve_by_elim⟩
theorem _root_.Ultrafilter.Asymptotic.const_eq_zero : u.asymptoticConst a = 0 ↔ a = 0 :=
  Ultrafilter.Asymptotic.const_inj
def _root_.Ultrafilter.Asymptotic.rep x :=
  Ultrafilter.Asymptotic.mk_surjective u x |>.choose
theorem _root_.Ultrafilter.Asymptotic.mk_rep x : u.asymptoticMk x.rep = x :=
  Ultrafilter.Asymptotic.mk_surjective .. |>.choose_spec
def _root_.Ultrafilter.Pre (u : Ultrafilter ι) (f g : FnR ι) :=
  ∀ ε, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε
theorem _root_.Eq.pre_eq : u.asymptoticMk b = u.asymptoticMk g → u.Pre b g := fun h _ hε =>
  ((Ultrafilter.Asymptotic.mk_eq.mp h).eventually hε.ge_mem_nhds).mono (by grind)
theorem _root_.Filter.EventuallyLE.pre_ev : b ≤ᶠ[u] g → u.Pre b g := fun h _ hε =>
  h.mono <| by grind
theorem _root_.Ultrafilter.Pre.trans : u.Pre b g → u.Pre g a → u.Pre b a := fun h h' ε hε => by
  filter_upwards [h.infer1 hε.half_pos, h'.infer1 hε.half_pos] with i hi hi'
  linarith
instance : LinearOrder u.Asymptotic
    where
  le x y := u.Pre x.rep y.rep
  le_refl _ := rfl.pre_eq
  le_trans _ _ _ := Ultrafilter.Pre.trans
  le_antisymm x y h
    h' := by
    rw [← x.mk_rep, ← y.mk_rep]
    apply Ultrafilter.Asymptotic.mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.infer1 hε.half_pos, h'.infer1 hε.half_pos]
    grind [Real.dist_eq]
  le_total x
    y :=
    (Ultrafilter.eventually_or.mp <| .of_forall fun i => le_total ..).imp
      Filter.EventuallyLE.pre_ev Filter.EventuallyLE.pre_ev
  toDecidableLE := Classical.decRel.infer1
theorem _root_.Ultrafilter.Asymptotic.mk_le :
    u.asymptoticMk b ≤ u.asymptoticMk g ↔ ∀ ε, 0 < ε → ∀ᶠ i in u, b i ≤ g i + ε := by
  use fun h =>
    ((Eq.pre_eq Ultrafilter.Asymptotic.mk_rep.infer1.symm).trans h).trans
      (Eq.pre_eq Ultrafilter.Asymptotic.mk_rep.infer1),
    fun h =>
    ((Eq.pre_eq Ultrafilter.Asymptotic.mk_rep.infer1).trans h).trans
      (Eq.pre_eq Ultrafilter.Asymptotic.mk_rep.infer1.symm)
theorem _root_.Ultrafilter.Asymptotic.mk_mono :
    b ≤ᶠ[u] g → u.asymptoticMk b ≤ u.asymptoticMk g := fun h =>
  Ultrafilter.Asymptotic.mk_le.mpr h.pre_ev
theorem _root_.Ultrafilter.Asymptotic.monotone_mk : Monotone u.asymptoticMk :=
    fun _ _ h => Ultrafilter.Asymptotic.mk_mono <| Filter.Eventually.of_forall h
instance : IsOrderedAddMonoid u.Asymptotic where
  add_le_add_left x y h
    z := by
    rw [x.mk_rep.symm, y.mk_rep.symm, z.mk_rep.symm, map_add.infer3.symm, map_add.infer3.symm,
      Ultrafilter.Asymptotic.mk_le]
    intro ε hε
    filter_upwards [h ε hε]
    simp
    grind
instance : IsStrictOrderedModule ℝ u.Asymptotic := by
  have aux {a : ℝ} (ha : 0 < a) (x : u.Asymptotic) : 0 < x → 0 < a • x
  intro hx
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp only [map_smul.infer3.symm, ← map_zero u.asymptoticMk, not_le.symm,
    Ultrafilter.Asymptotic.mk_le] at *
  push Not at hx ⊢
  let ⟨ε, hε, hm⟩ := hx
  use a * ε
  simp_all
  exact
    { smul_lt_smul_of_pos_left _ ha _ _ h := by simpa [smul_sub] using aux ha _ (sub_pos.mpr h)
      smul_lt_smul_of_pos_right _ hx _ _ h := by simpa [sub_smul] using aux (sub_pos.mpr h) _ hx }
theorem _root_.Ultrafilter.Asymptotic.const_strictMono : StrictMono u.asymptoticConst :=
  fun _ _ h =>
  lt_of_le_of_ne (Ultrafilter.Asymptotic.monotone_mk fun _ => h.le) <| fun xc =>
    h.ne (Ultrafilter.Asymptotic.const_inj.mp xc)
theorem _root_.Ultrafilter.Asymptotic.const_le :
    u.asymptoticConst a ≤ u.asymptoticConst b ↔ a ≤ b :=
  Ultrafilter.Asymptotic.const_strictMono.le_iff_le
theorem _root_.Ultrafilter.Asymptotic.const_nonneg : 0 ≤ u.asymptoticConst a ↔ 0 ≤ a := by
  grind [map_zero u.asymptoticConst, Ultrafilter.Asymptotic.const_le]
theorem _root_.Ultrafilter.Asymptotic.const_abs x :
    u.asymptoticConst |x| = |u.asymptoticConst x| := by
  simp [abs_eq_max_neg, Ultrafilter.Asymptotic.const_strictMono.monotone.map_max]
attribute [simp] Ultrafilter.Asymptotic.const_inj Ultrafilter.Asymptotic.const_eq_zero
  Ultrafilter.Asymptotic.mk_rep Ultrafilter.Asymptotic.const_le
  Ultrafilter.Asymptotic.const_nonneg
theorem _root_.Ultrafilter.Asymptotic.le_of_forall_le_add_const
    (h : ∀ ε, 0 < ε → g ≤ b + u.asymptoticConst ε) : g ≤ b := by
  rw [g.mk_rep.symm, b.mk_rep.symm] at *
  intro ε hε
  specialize h _ hε.half_pos
  rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, map_add.infer3.symm,
    Ultrafilter.Asymptotic.mk_le] at h
  simpa [add_assoc] using h.infer1 hε.half_pos
def _root_.Ultrafilter.Asymptotic.st : u.Asymptotic →ₗ[ℝ] ℝ :=
  u.asymptoticConst.leftInverse
theorem _root_.Ultrafilter.Asymptotic.const_st :
    u.asymptoticConst a ≤ g →
      g ≤ u.asymptoticConst b → u.asymptoticConst (Ultrafilter.Asymptotic.st g) = g :=
          fun hx hx' => by
        obtain ⟨f, rfl⟩ := g.mk_surjective
        rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.Asymptotic.mk_le] at hx hx'
        obtain ⟨c, -, hc⟩ :=
          isCompact_iff_ultrafilter_le_nhds.mp CompactIccSpace.isCompact_Icc (u.map f) <|
            by
            simp
            change ∀ᶠ i in u, f i ∈ Set.Icc (a - 1) (b + 1)
            simp_all
        exact
          Ultrafilter.Asymptotic.mk_eq_const.mpr hc ▸
            congrArg.infer1
              (LinearMap.leftInverse_apply_of_inj
                  (LinearMap.ker_eq_bot.mpr Ultrafilter.Asymptotic.const_strictMono.injective)
                _)
def _root_.LE.le.const_st_of_nonneg (hx : 0 ≤ g) (hx' : g ≤ u.asymptoticConst b) :=
  Ultrafilter.Asymptotic.const_st (by simpa) hx'
theorem _root_.Ultrafilter.Asymptotic.const_mul a b :
    u.asymptoticConst (a * b) = a • u.asymptoticConst b :=
  rfl
theorem _root_.Ultrafilter.Asymptotic.mk_add f g :
    u.asymptoticMk (fun i => f i + g i) = u.asymptoticMk f + u.asymptoticMk g :=
  rfl
theorem _root_.Ultrafilter.Asymptotic.mk_sub f g :
    u.asymptoticMk (fun i => f i - g i) = u.asymptoticMk f - u.asymptoticMk g :=
  rfl
theorem _root_.Ultrafilter.Asymptotic.mk_const_mul a f :
    u.asymptoticMk (a * f ·) = a • u.asymptoticMk f :=
  rfl
theorem _root_.Ultrafilter.Asymptotic.mk_sum s (f : b → FnR ι) :
    u.asymptoticMk (fun ξ₁ => ∑ j ∈ s, f j ξ₁) = ∑ j ∈ s, u.asymptoticMk (f j) := by
  simp [← Finset.sum_apply]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)
def _root_.Ultrafilter.bealTensor : Ultrafilter <| ι × κ :=
  u.bind fun xc => v.map (Prod.mk xc)
variable {u v} in
theorem _root_.Beal.eventually_tensor {p : ι × κ → Prop} :
    (∀ᶠ ik in u.bealTensor v, p ik) ↔ ∀ᶠ i in u, ∀ᶠ k in v, p (i, k) :=
  Iff.rfl
def _root_.Ultrafilter.Asymptotic.iterMono {f g : ι × κ → ℝ}
    (h : ∀ᶠ i in u, (v.asymptoticMk fun k => f (i, k)) ≤ v.asymptoticMk fun k => g _) :=
  Ultrafilter.Asymptotic.mk_le.mpr fun ε hε =>
    (Beal.eventually_tensor).mpr (h.mono fun _ hi => Ultrafilter.Asymptotic.mk_le.mp hi ε hε)
theorem _root_.Ultrafilter.Asymptotic.iterEq {f g}
    (h : ∀ i, (v.asymptoticMk fun k => f (i, k)) = v.asymptoticMk fun k => g (i, k)) :
    Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) f =
      Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) g :=
  by apply le_antisymm <;> apply Ultrafilter.Asymptotic.iterMono <;> simp_all
def _root_.Ultrafilter.asymptoticPack :
    (ι → v.Asymptotic) →ₗ[ℝ] Ultrafilter.Asymptotic <| Ultrafilter.bealTensor u v
    where
  toFun
    x := Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) fun ik => x ik.1 |>.rep ik.2
  map_add' x
    y := by
    apply Ultrafilter.Asymptotic.iterEq
    simp_all [Ultrafilter.Asymptotic.mk_add]
  map_smul' c
    x := by
    apply Ultrafilter.Asymptotic.iterEq
    simp [Ultrafilter.Asymptotic.mk_const_mul]
theorem _root_.Ultrafilter.pack_mk (f : ι → _) :
    (u.asymptoticPack v fun xc => v.asymptoticMk (f xc)) =
      Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) fun ik => f ik.1 ik.2 := by
  apply Ultrafilter.Asymptotic.iterEq
  simp
theorem _root_.Ultrafilter.Asymptotic.pack_const_const a :
    u.asymptoticPack v (v.asymptoticConst a) = Ultrafilter.asymptoticConst.infer1 a := by
  simp_rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.pack_mk]
variable {x y u v}
theorem _root_.Filter.EventuallyLE.asymptoticPack_mono :
    x ≤ᶠ[u] y → u.asymptoticPack v x ≤ u.asymptoticPack v y := fun _ => by
      apply Ultrafilter.Asymptotic.iterMono
      simpa
theorem _root_.Ultrafilter.Asymptotic.pack_congr :
    x =ᶠ[u] y → u.asymptoticPack v x = u.asymptoticPack v y := fun h =>
  h.le.asymptoticPack_mono.le_antisymm h.ge.asymptoticPack_mono
theorem _root_.Ultrafilter.Asymptotic.monotone_pack : Monotone (u.asymptoticPack v) :=
  fun _ _ h => Filter.EventuallyLE.asymptoticPack_mono <| .of_forall h
variable (u v)
def _root_.Ultrafilter.outerFn (z : u.Asymptotic) :=
  u.asymptoticPack v fun xc => v.asymptoticConst (z.rep xc)
theorem _root_.Ultrafilter.Asymptotic.outerFn_mk f :
    u.outerFn v (u.asymptoticMk f) =
      Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) fun ik => f ik.1 := by
  simp_rw [Ultrafilter.outerFn, Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.pack_mk,
    le_antisymm_iff, Ultrafilter.Asymptotic.mk_le, Beal.eventually_tensor]
  simp [← Ultrafilter.Asymptotic.mk_le]
def _root_.Ultrafilter.asymptoticOuter :
    u.Asymptotic →ₗ[ℝ] Ultrafilter.Asymptotic <| Ultrafilter.bealTensor u v
    where
  toFun := u.outerFn v
  map_add' :=
    Ultrafilter.Asymptotic.mk_surjective.infer1.forall₂.mpr fun f g =>
      by
      simp [← map_add, Ultrafilter.Asymptotic.outerFn_mk]
      rfl
  map_smul'
    c :=
    Ultrafilter.Asymptotic.mk_surjective.infer1.forall.mpr fun f =>
      by
      simp only [map_smul.infer3.symm, Ultrafilter.Asymptotic.outerFn_mk]
      rfl
theorem _root_.Ultrafilter.Asymptotic.outer_mk f :
    u.asymptoticOuter v (u.asymptoticMk f) =
      Ultrafilter.asymptoticMk (Ultrafilter.bealTensor u v) fun ik => f ik.1 :=
  Ultrafilter.Asymptotic.outerFn_mk.infer3
theorem _root_.Ultrafilter.Asymptotic.pack_const f :
    (u.asymptoticPack v fun xc => v.asymptoticConst (f xc)) =
      u.asymptoticOuter v (u.asymptoticMk f) := by
  simp_rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.pack_mk,
    Ultrafilter.Asymptotic.outer_mk]
theorem _root_.Ultrafilter.Asymptotic.outer_const a :
    u.asymptoticOuter v (u.asymptoticConst a) = Ultrafilter.asymptoticConst _ a := by
  simp_rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.Asymptotic.outer_mk]
variable {u v}
theorem _root_.Ultrafilter.Asymptotic.outer_le :
    u.asymptoticOuter v x ≤ u.asymptoticOuter v y ↔ x ≤ y := by
  rcases x.mk_surjective, y.mk_surjective with ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩
  simp [Ultrafilter.Asymptotic.outer_mk, Ultrafilter.Asymptotic.mk_le, Beal.eventually_tensor]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Cone.costs : Cone.Costs :=
  .mk Cone.Proof.slide_ord

  -- Revised for ShortFLT9, adapted from OpenAI.
section
def _root_.Cone.Sector.Apart (I J : Cone.Sector) :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo
def _root_.Cone.Sector.Split (I J K : Cone.Sector) :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi
structure _root_.Cone.Sector.Partition I (p : Finset Cone.Sector) where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J
variable {I J K : Cone.Sector} (h : I.Split J K)
theorem _root_.Cone.Sector.Apart.symm : I.Apart J → J.Apart I :=
  or_comm.mp
def _root_.Cone.Sector.Split.left_le :=
  Cone.Sector.le_iff.mpr ⟨h.1.le, h.2.1.le.trans <| K.lt.le.trans h.2.2.le⟩
def _root_.Cone.Sector.Split.right_le :=
  Cone.Sector.le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩
theorem _root_.Cone.Sector.Split.apart : I.Split J K → J.Apart K := fun h => .inl h.2.1.le
end
section
variable {I J K : Cone.Sector} {J' p}
theorem _root_.Cone.Sector.Apart.mono : I.Apart J → K ≤ I → J' ≤ J → K.Apart J' := by
  grind [Cone.Sector.le_iff, Cone.Sector.Apart]
theorem _root_.Cone.Sector.Apart.not_le : I.Apart J → ¬I ≤ J := by
  grind [Cone.Sector.le_iff, Cone.Sector.Apart, I.lt]
theorem _root_.Eq.split_of_left : I.lo = J.lo → J.hi < I.hi → ∃ K, I.Split J K :=
  fun hl hh => ⟨.mk _ _ hh, hl, by simp⟩
theorem _root_.LT.lt.split_of_right : I.lo < K.lo → K.hi = I.hi → ∃ J, I.Split J K :=
  fun hl hh => ⟨.mk _ _ hl, rfl, by solve_by_elim⟩
def _root_.Cone.Sector.Bisect (I : Cone.Sector) J K :=
  I.Split J K ∨ I.Split K J
theorem _root_.Cone.Sector.Bisect.symm : I.Bisect J K → I.Bisect K J :=
  or_comm.mp
def _root_.Cone.Sector.Bisect.left_le (h : I.Bisect J K) :=
    h.elim Cone.Sector.Split.left_le Cone.Sector.Split.right_le
def _root_.Cone.Sector.Bisect.right_le (h : I.Bisect J K) := h.symm.left_le
def _root_.Cone.Sector.Bisect.apart (h : I.Bisect J K) :=
    h.elim Cone.Sector.Split.apart fun e => e.apart.symm
def _root_.Cone.Sector.Bisect.mem (h : I.Bisect J K) r : r ∈ I ↔ r ∈ J ∨ r ∈ K := by
  grind [Cone.Sector.Bisect, Cone.Sector.Split, Cone.Sector.mem_iff, J.lt, K.lt]
theorem _root_.Cone.Sector.subsector_induction {motive : ∀ I, _ → Prop} h
    (self : motive J le_rfl)
    (split :
      ∀ {I I' K} (s : I.Bisect I' K) h,
        (∀ U ≤ I, J.Apart U → U ≤ I' ∨ U ≤ K) → motive I' h → motive I (h.trans s.left_le)) :
    motive I h := by
  have : ∀ I h, J.hi = I.hi → motive I h
  intro I h hh
  rcases Cone.Sector.le_iff.mp h |>.1.eq_or_lt with hl | hl
  grind [Cone.Sector.ext]
  refine (hl.split_of_right hh).elim fun K s =>
    split (.inr s) le_rfl ?_ self
  grind [Cone.Sector.Split, Cone.Sector.Apart, Cone.Sector.le_iff]
  rcases Cone.Sector.le_iff.mp h |>.2.eq_or_lt with hh | hh
  grind
  let ⟨_, s⟩ :=
    rfl.split_of_left (I := I) (J := .mk I.lo J.hi <| by grind [Cone.Sector.le_iff, J.lt])
      hh
  refine split (.inl s) (by grind [Cone.Sector.le_iff]) ?_ <| by grind
  grind [Cone.Sector.Split, Cone.Sector.Apart, Cone.Sector.le_iff, J.lt]
variable [DecidableEq Cone.Sector] in
theorem _root_.Cone.Sector.Bisect.pair : I.Bisect J K → I.Partition { J, K } := fun h => ⟨by simp
    [h.left_le, h.right_le], by simp [h.apart, h.apart.symm], by grind [h.mem]⟩
theorem _root_.Cone.Sector.Partition.sum {α} [AddCommMonoid α] (h : I.Partition p)
    (f : Cone.Sector → α) : (∀ ⦃I J K⦄, I.Split J K → f I = f J + f K) → f I = ∑ J ∈ p, f J :=
        fun hf => by
      induction p using Finset.strongInductionOn generalizing I
      rename_i p ih
      let ⟨J, hj, e⟩ := h.cover.infer1 I.lo_mem
      let ⟨hl, hh⟩ := Cone.Sector.le_iff.mp <| h.le hj
      have := hl.antisymm e.1
      rcases hh.eq_or_lt with eq | lt
      obtain rfl := Cone.Sector.ext this eq.symm
      exact
        (hj.sum_eq_single_of_mem _ fun _ hu ne => h.apart hu hj ne |>.not_le (h.le hu) |>.elim).symm
      let ⟨K, s⟩ := this.split_of_left lt
      rw [hf s, ih.infer1 hj.erase_ssubset (I := K), Finset.add_sum_erase.infer2 hj]
      constructor
      intro U
      have := h.le
      have := h.apart
      grind [Cone.Sector.Apart, Cone.Sector.Split, U.lt, Cone.Sector.le_iff]
      exact fun _ hu _ hv => h.apart hu.mem_of_mem_erase hv.mem_of_mem_erase
      intro r hr
      suffices r ∈ ⋃ U ∈ p.erase J, U by simp_all
      refine
        closure_minimal ?_ (p.erase J |>.finite_toSet.isClosed_biUnion fun U _ => isClosed_Icc) <|
          by rwa [closure_Ioc K.lt.ne]
      intro t ht
      let ⟨U, hu, e⟩ := h.cover t <| s.right_le <| .intro ht.1.le ht.2
      exact
        Set.mem_iUnion₂.mpr
          ⟨U, Finset.mem_erase.mpr ⟨fun eq => ht.1.not_ge <| eq ▸ e |>.2.trans s.2.1.le, hu⟩, e⟩
theorem _root_.Cone.Sector.Split.mass : I.Split J K → I.mass = J.mass + K.mass := fun h => by
  simpa [show I = J ⊔ K by ext <;> simp <;> grind
      [Cone.Sector.Split, J.lt, K.lt]] using h.2.1.mass_add
def _root_.Cone.Sector.Partition.mass (h : I.Partition p) :=
  h.sum.infer1 fun _ _ _ s => s.mass
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
attribute [instance 1] Cone.costs
variable {ι : Type} {u}
structure _root_.Ultrafilter.Series (u : Ultrafilter ι) where
  lab : ι → Cone.PriceModel
structure _root_.Real.Good {K X} [Finite X] [AddCommGroup X]
    (b : Cone.PriceModel.Body K X) ε where
  sep : b.Sep
  taps : ∃ s, b ≤ K.bodyTaps s id
  shear :
    (b.comap Prod.fst + b.comap fun p : X × X => p.1 - p.2).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε
def _root_.Ultrafilter.Series.probeCalculusValid (L : Ultrafilter.Series u) {X : TyOn ι}
    [FiniteGroups X] (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i) :=
  ∀ ε, 0 < ε → ∀ᶠ i in u, Real.Good (b i) ε
variable {κ} (u₁ : Ultrafilter ι) {v : Ultrafilter κ} in
abbrev _root_.Ultrafilter.seriesPack (L : ι → v.Series) :
    Ultrafilter.Series (u₁.bealTensor v) :=
  ⟨fun z => L z.1 |>.lab z.2⟩
variable {L : Ultrafilter.Series u} {X Y₁ : TyOn ι} {A} {C : TyOn ι} [FiniteFamily C]
  {D : TyOn ι} [FiniteFamily D] {E : TyOn ι} [FiniteFamily E]
@[ext]
structure _root_.Ultrafilter.Series.Ctx (L : u.Series) (C : TyOn ι) [FiniteFamily C] where
  A : ∀ i, Cone.Env <| C i
  b : ∀ i, Cone.PriceModel.Body (L.lab i) <| C i
  sep : ∀ᶠ i in u, (b i).Sep
def _root_.Ultrafilter.Series.Ctx.price (Γ : L.Ctx C) :=
  u.asymptoticMk fun i => (Γ.b i).cost (Γ.A i)
@[simps]
def _root_.Ultrafilter.Series.Ctx.prod (Γ : L.Ctx C) (Δ : L.Ctx D) :
    L.Ctx fun i => C i × D i
    where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd
@[simps]
def _root_.Ultrafilter.Series.Ctx.more :
    L.Ctx C → (∀ i, Cone.PriceModel.Body (L.lab i) <| C i) → L.Ctx C := fun Γ b =>
  ⟨Γ.A, fun i => Γ.b i + b i, Γ.sep.mono fun _ h => h.add_right.infer1⟩
@[simps]
def _root_.Ultrafilter.Series.Ctx.shift : L.Ctx C → (ι → Plane) → L.Ctx C := fun Γ s =>
  ⟨Γ.A, fun i => (Γ.b i).shift (s i), Γ.sep.mono fun _ h => h.shift.infer1⟩
variable (Γ : L.Ctx C)
def _root_.Ultrafilter.Series.Ctx.Typed I (x : ∀ i, C i → X i) :=
  ∀ᶠ i in u, (Γ.A i).Typed I <| x i
def _root_.Ultrafilter.Series.Ctx.Local (A : Cone.Env.Each X) (x : ∀ i, C i → _) :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) <| x i
structure _root_.Ultrafilter.Series.Ctx.Ext (Γ : L.Ctx C) (Δ : L.Ctx D) f where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'
structure _root_.Ultrafilter.Series.Ctx.Iso (Γ : L.Ctx C) (Δ : L.Ctx D)
    (e : ∀ i, D i ≃ C i) where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) <| e i
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)
def _root_.Ultrafilter.Series.Ctx.Free (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| C i) :=
  ∀ ⦃D⦄ [Finite.Each D] [Nonempty.Each D] ⦃Δ : L.Ctx D⦄ ⦃f⦄,
    Γ.Ext Δ f → (Δ.more fun i => (b i).comap (f i)).price = Δ.price
def _root_.Ultrafilter.Series.Ctx.At (s : ι → Plane) (x : ∀ i, C i → X i) :=
  Γ.Free fun i => Cone.PriceModel.bodyTap _ (s i) <| x i
def _root_.Ultrafilter.Series.Ctx.Assigns A (x : ∀ i, C i → X i) :=
  Γ.Local A x ∧ Γ.At 0 x
structure _root_.Cone.Env.AdditiveEnv {X} [AddCommGroup X] (A : Cone.Env X) where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')
structure _root_.Ultrafilter.Series.Raw (L : u.Series) (X : TyOn ι) [FiniteGroups X] where
  Y : ι → Type
  [fin : Finite.Each Y]
  [grp : AddCommGroup.Each Y]
  B : ∀ i, Cone.Env <| Y i
  addB : ∀ i, Cone.Env.AdditiveEnv <| B i
  b : ∀ i, Cone.PriceModel.Body _ <| X i × Y i
  valid : L.probeCalculusValid b
attribute [instance] Ultrafilter.Series.Raw.fin Ultrafilter.Series.Raw.grp
section
variable [FiniteGroups X]
def _root_.Ultrafilter.Series.probeCalculusValid.valid_sep
    {b : ∀ i, Cone.PriceModel.Body _ <| X i} (h : L.probeCalculusValid b) :=
  (h _ one_pos).mono fun _ g => g.sep
def _root_.Ultrafilter.Series.Raw.sep (P : L.Raw X) :=
  P.valid.valid_sep
variable (P : L.Raw X)
@[simps]
def _root_.Ultrafilter.Series.Raw.seed : L.Ctx P.Y :=
  .mk P.B (fun i => (P.b i).comap fun y => (0, y))
    <| P.sep.mono fun _ h => h.comap fun _ _ => by simp
@[simps]
def _root_.Ultrafilter.Series.Ctx.att (Γ : L.Ctx C) (P : L.Raw X)
    (x : ∀ i, C i → X i) : L.Ctx fun i => C i × P.Y i
    where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap.infer1
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    exact
      ((hg.encodes_comap _).add_right _).pair
        (((hp.encodes_comap _).mono fun _ => fun _ e => e.inj.2 :
              ((P.b i).comap fun p => (x i p.1, p.2)).Encodes Prod.snd).add_left
          _)
variable (x : ∀ i, C i → X i) {κ v}
def _root_.Ultrafilter.Series.Ctx.inc :=
  (Γ.att P x).price - Γ.price - P.seed.price
def _root_.Ultrafilter.Series.Ctx.Supplies :=
  ∀ ⦃D⦄ [Finite.Each D] [Nonempty.Each D] ⦃Δ : L.Ctx D⦄ ⦃f⦄,
    Γ.Ext Δ f → (Δ.inc P fun i d => x i (f.infer1 d)) = 0
def _root_.Ultrafilter.Series.Ctx.Occurs :=
  ∃ y, Γ.Local P.B y ∧ Γ.Free fun i => (P.b i).comap fun c => (x i c, y i c)
abbrev _root_.Ultrafilter.Series.Raw.pack u {L : ι → Ultrafilter.Series v} {X : ι → TyOn κ}
    [∀ i j, Finite <| X i j] [∀ i j, AddCommGroup <| X i j]
    (P : ∀ i, Ultrafilter.Series.Raw (L i) <| X i) :
    Ultrafilter.Series.Raw (Ultrafilter.seriesPack u L) fun z => X z.1 z.2
    where
  Y z := _
  B z := _
  addB z := P z.1 |>.addB z.2
  b z := P z.1 |>.b z.2
  valid ε hε := (Filter.Eventually.of_forall fun i => P i |>.valid ε hε :)
end
variable {Δ : L.Ctx D} {Θ : L.Ctx E} {U s I f e} {x : ∀ i, C i → X i}
  {y : ∀ i, C i → Y₁ i}
theorem _root_.Ultrafilter.Series.Ctx.ext_refl : Γ.Ext Γ fun _ => id :=
  ⟨Filter.Eventually.of_forall fun _ _ _ _ h => h,
    Filter.Eventually.of_forall fun _ => ⟨0, by simp⟩⟩
variable {Γ}
theorem _root_.Ultrafilter.Series.Ctx.Ext.trans (h : Γ.Ext Δ f) {g} :
    Δ.Ext Θ g → Γ.Ext Θ fun i c => f i <| g i c := by
  refine fun k => ⟨(h.local'.and k.local').mono fun _ h => h.1.comp h.2, ?_⟩
  filter_upwards [h.more, k.more] with i ⟨b, hb⟩ ⟨c, hc⟩
  use b.comap g.infer1 + c
  simp [hc, hb, add_assoc]
  rfl
section
variable (h : Γ.Iso Δ e)
include h
theorem _root_.Ultrafilter.Series.Ctx.Iso.symm : Δ.Iso Γ (e · |>.symm) := by
  use h.env.mono fun _ hi => hi.symm
  filter_upwards [h.body]
  simp_all
theorem _root_.Ultrafilter.Series.Ctx.Iso.ext : Γ.Ext Δ (e ·) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by simp_all⟩⟩
end
variable (Γ Δ)
theorem _root_.Ultrafilter.Series.Ctx.prod_ext_left : Γ.Ext (Γ.prod Δ) fun _ => Prod.fst :=
  ⟨Filter.Eventually.of_forall (by simp), by simp⟩
theorem _root_.Ultrafilter.Series.Ctx.prod_ext_right : Δ.Ext (Γ.prod Δ) fun _ => Prod.snd :=
  ⟨Filter.Eventually.of_forall (by simp),
    Filter.Eventually.of_forall fun _ => .intro _ add_comm.infer2⟩
theorem _root_.Ultrafilter.Series.Ctx.iso_swap :
    Γ.prod Δ |>.Iso (Δ.prod Γ) fun _ => Equiv.prodComm .. :=
  .mk (Filter.Eventually.of_forall fun _ _ _ _ => and_comm)
    <| Filter.Eventually.of_forall fun _ => by
      simp
      exact add_comm.infer2
theorem _root_.Ultrafilter.Series.Ctx.more_ext b : Γ.Ext (Γ.more b) fun _ => id :=
  ⟨Filter.Eventually.of_forall fun _ _ _ _ h => h, by simp⟩
@[simp]
theorem _root_.Ultrafilter.Series.Ctx.shift_zero : Γ.shift 0 = Γ :=
  Ultrafilter.Series.Ctx.ext rfl (funext fun _ => by simp)
theorem _root_.Ultrafilter.Series.Ctx.shift_shift s t : (Γ.shift s).shift t = Γ.shift (s + t) :=
  Ultrafilter.Series.Ctx.ext rfl (funext fun _ => by simp)
variable {Γ Δ}
theorem _root_.Ultrafilter.Series.Ctx.Ext.shift (h : Γ.Ext Δ f) s :
    Γ.shift s |>.Ext (Δ.shift s) f := .mk h.local' <| h.more.mono fun i hi => by
        obtain ⟨⟩ := hi
        simp_all
theorem _root_.Ultrafilter.Series.Ctx.Typed.ext :
    Γ.Typed U x → Γ.Ext Δ f → Δ.Typed U fun i d => x i <| f i d := fun h e =>
  (h.and e.local').mono fun _ h => h.1.comp h.2
theorem _root_.Ultrafilter.Series.Ctx.Local.ext :
    Γ.Local A x → Γ.Ext Δ f → Δ.Local A fun i d => x i <| f i d := fun h e =>
  (h.and e.local').mono fun _ h => h.1.comp h.2
theorem _root_.Ultrafilter.Series.Ctx.local_const (Γ : L.Ctx C) A (x : ∀ i, X i) :
    Γ.Local A fun i _ => x i :=
  Filter.Eventually.of_forall fun _ _ _ => by simp
theorem _root_.Ultrafilter.Series.Ctx.Iso.price : Γ.Iso Δ e → Δ.price = Γ.price := fun h => by
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [h.env, h.body, Γ.sep]
  grind [Cone.Costs.cost_iso]
variable (Γ Δ)
theorem _root_.Ultrafilter.Series.Ctx.price_prod : (Γ.prod Δ).price = Γ.price + Δ.price :=
  Ultrafilter.Asymptotic.mk_congr
    ((Γ.sep.and Δ.sep).mono fun _ a => Cone.Costs.cost_prod.infer2 a.1 a.2)
theorem _root_.Ultrafilter.Series.Ctx.price_shift s :
    (Γ.shift s).price = Γ.price + u.asymptoticMk fun i => (Γ.A i).drift (s i) :=
  Ultrafilter.Asymptotic.mk_congr (Γ.sep.mono fun _ h => Cone.Costs.cost_shift.infer1 h _)
theorem _root_.ProbeCalculus.drift_atom (K : Cone.PriceModel) {X₁} [FiniteNE X₁] I a :
    (Cone.Sector.atom I X₁).drift a = I.dot a * Real.log (Nat.card X₁) := by
  simp [Cone.Rows.env_atom.symm, Cone.Costs.drift K, Cone.Rows.drift, Cone.Rows.atom]
theorem _root_.ProbeCalculus.tap_pi [Fintype ι] K {X} [Finite X] {Y : TyOn ι} a
    (f : X → ∀ j, Y j) :
    K.bodyTap a f = ∑ j, Cone.PriceModel.bodyTap K a fun xc => f xc j := by
  simp only [Cone.PriceModel.bodyTap, ← Cone.PriceModel.Body.view_join]
  congr
  ext
  simpa [funext_iff] using forall_comm
def _root_.ProbeCalculus.env_i_exists (A : Cone.Env.Each X) :=
  Classical.axiomOfChoice (A · |>.typed_exists)
variable {b Γ Δ}
theorem _root_.Eq.price_congr {Δ : Ultrafilter.Series.Ctx ..} :
    Γ.A = Δ.A → (∀ᶠ i in u, Γ.b i = Δ.b i) → Γ.price = Δ.price := fun e h =>
  Ultrafilter.Asymptotic.mk_congr (h.mono fun _ hi => by grind)
theorem _root_.Ultrafilter.Series.Ctx.more_more (Γ : Ultrafilter.Series.Ctx ..)
    (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| C i) c :
    (Γ.more b).more c = Γ.more fun i => b i + c i :=
  Ultrafilter.Series.Ctx.ext rfl add_assoc.infer3
theorem _root_.Ultrafilter.Series.Ctx.Free.ext :
    Γ.Free b → Γ.Ext Δ f → Δ.Free fun i => (b i).comap (f i) := @fun h k E _ _ Θ g k' => by
  simpa [Function.comp_def] using h <| k.trans k'
theorem _root_.Ultrafilter.Series.Ctx.Free.price : Γ.Free b → (Γ.more b).price = Γ.price :=
    fun h => by simpa using h Γ.ext_refl
theorem _root_.Ultrafilter.Series.Ctx.free_zero (Γ : L.Ctx C) : Γ.Free fun _ => 0 :=
  fun D _ _ Δ f e => Eq.price_congr rfl <| by simp
theorem _root_.Ultrafilter.Series.Ctx.At.ext :
    Γ.At s x → Γ.Ext Δ f → Δ.At s fun i d => x i <| f i d := by
  exact fun h k => by simpa [Ultrafilter.Series.Ctx.At, Function.comp_def] using
      Ultrafilter.Series.Ctx.Free.ext h k
theorem _root_.Ultrafilter.Series.Ctx.Assigns.ext :
    Γ.Assigns A x → Γ.Ext Δ f → Δ.Assigns A fun i d => x i <| f i d := fun h k =>
  ⟨h.1.ext k, h.2.ext k⟩
theorem _root_.Eq.price_mono {Δ : Ultrafilter.Series.Ctx ..} :
    Γ.A = Δ.A → (∀ᶠ i in u, Γ.b i ≤ Δ.b i) → Γ.price ≤ Δ.price := fun e h =>
  Ultrafilter.Asymptotic.mk_mono
    (((h.and Γ.sep).and Δ.sep).mono fun _ a =>
      e ▸ Cone.Costs.cost_mono.infer1 a.1.2 a.2 a.1.1)
theorem _root_.Ultrafilter.Series.Ctx.price_le_more (Γ : Ultrafilter.Series.Ctx ..)
    (b : ∀ i, Cone.PriceModel.Body (L.lab i) <| C i) : Γ.price ≤ (Γ.more b).price :=
  Eq.price_mono rfl (Filter.Eventually.of_forall fun _ => Cone.PriceModel.Body.le_add ..)
theorem _root_.Ultrafilter.Series.Ctx.Free.mono :
    Γ.Free b → (∀ᶠ i in u, I i ≤ b i) → Γ.Free I := fun h k D _ _ Δ f e => le_antisymm (le_trans
        (by exact Eq.price_mono rfl (k.mono fun _ hi => le_rfl.add_le_add
        hi.bodyComap_mono.infer1)) (h e).le) Ultrafilter.Series.Ctx.price_le_more.infer2
theorem _root_.Ultrafilter.Series.Ctx.Free.congr :
    Γ.Free b → (∀ᶠ i in u, b i = I i) → Γ.Free I := fun h k => h.mono (k.mono (by grind))
theorem _root_.Ultrafilter.Series.Ctx.free_add :
    Γ.Free (fun i => b i + I i) ↔ Γ.Free b ∧ Γ.Free I := by
  use fun h =>
    ⟨h.mono <| .of_forall fun _ => Cone.PriceModel.Body.le_add.infer2,
      h.mono <| .of_forall fun _ => le_add_of_nonneg_left <| Cone.PriceModel.Body.nonneg.infer1⟩
  rintro ⟨h, k⟩ D _ _ Δ f e
  simpa [Ultrafilter.Series.Ctx.more_more] using
    Trans.trans (k (e.trans Δ.more_ext.infer1)) (by solve_by_elim)
theorem _root_.Ultrafilter.Series.Ctx.free_sum {b : A → ∀ i, _} :
    Γ.Free (fun ξ₁ => ∑ j ∈ U, b j ξ₁) ↔ ∀ j ∈ U, Γ.Free <| b j := by
  induction U using Finset.induction <;>
    simp_all [Ultrafilter.Series.Ctx.free_zero, Ultrafilter.Series.Ctx.free_add]
theorem _root_.Ultrafilter.Series.Ctx.free_shift_imp
    (h : Γ.shift s |>.Free fun i => (b i).shift (s i)) : Γ.Free b := by
  refine fun D _ _ Δ f e => add_right_cancel (Eq.trans ?_ (Δ.price_shift s))
  erw [Ultrafilter.Series.Ctx.price_shift.infer2.symm]
  refine Eq.trans ?_ (h (e.shift s))
  congr
  ext <;> simp
theorem _root_.Ultrafilter.Series.Ctx.free_shift :
    (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  use Ultrafilter.Series.Ctx.free_shift_imp, fun h =>
    Ultrafilter.Series.Ctx.free_shift_imp (s := -s) ?_
  simpa [Ultrafilter.Series.Ctx.shift_shift]
theorem _root_.Ultrafilter.Series.Ctx.at_shift : (Γ.shift I).At s x ↔ Γ.At (s - I) x := by
  simp [Ultrafilter.Series.Ctx.At, ← Ultrafilter.Series.Ctx.free_shift (Γ := Γ) (s := I)]
section
variable (hx : Γ.At s x) {I₁ : ι → Cone.Sector} (hi : ∀ᶠ i in u, (Γ.A i).Typed (I₁ i) <| x i)
include hx
theorem _root_.Ultrafilter.Series.Ctx.At.map (f : ∀ i, X i → Y₁ i) :
    Γ.At s fun i c => f i <| x i c :=
  hx.mono (.of_forall fun _ => (Cone.PriceModel.Body.tap_mono _ _) (by grind))
theorem _root_.Ultrafilter.Series.Ctx.At.pair :
    Γ.At s y → Γ.At s fun i c => (x i c, y i c) := by
  simp_all [Ultrafilter.Series.Ctx.At, Cone.PriceModel.Body.tap_pair,
    Ultrafilter.Series.Ctx.free_add]
include hx hi
theorem _root_.Ultrafilter.Series.Ctx.At.free_taps_of_at {T : ι → _} :
    (∀ᶠ i in u, ∀ r ∈ I₁ i, ∀ a ∈ T i, r.temp a ≤ r.temp (s i)) →
    Γ.Free fun i => Cone.PriceModel.bodyTaps _ (T i) <| x i :=
  fun h D _ _ Δ f e => by
      let b i := Cone.PriceModel.bodyTap (L.lab i) (s i) <| x i ∘ f i
      simp
      refine
        le_antisymm (le_trans ?_ (Ultrafilter.Series.Ctx.Free.price (hx.ext e)).le)
          Ultrafilter.Series.Ctx.price_le_more.infer2
      let c i := Cone.PriceModel.bodyTaps (L.lab i) (T i) <| x i ∘ f i
      apply
        (rfl.price_mono (Γ := Δ.more c) (Δ := Δ.more b |>.more c)
            (.of_forall fun _ => add_le_add Cone.PriceModel.Body.le_add.infer2 le_rfl)).trans_eq
      apply Ultrafilter.Asymptotic.mk_congr
      filter_upwards [Δ.more b |>.sep, hi, h, e.local'] with i hd hi h he
      apply Cone.Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
      simp [b, add_assoc]
      simpa using h
theorem _root_.Ultrafilter.Series.Ctx.At.cool_typed
    (h : ∀ᶠ i in u, ∀ r ∈ I₁ i, r.temp (I i) ≤ r.temp (s i)) : Γ.At I x := by
  simpa [Ultrafilter.Series.Ctx.At] using hx.free_taps_of_at hi (T := ({I ·})) <| by grind
end
theorem _root_.Ultrafilter.Series.Ctx.At.cool :
    Γ.At s x → (∀ᶠ i in u, ∀ r, r.temp (I i) ≤ Real.temp r (s i)) → Γ.At I x := fun hx h => by
      let ⟨t, hi⟩ := ProbeCalculus.env_i_exists Γ.A
      exact hx.cool_typed (.of_forall fun i => (hi i).post (x i)) (h.mono fun _ e r _ => e r)
theorem _root_.Ultrafilter.Series.Ctx.at_body
    (h : ∀ᶠ i in u, Γ.b i + Cone.PriceModel.bodyTap _ (s i) (x i) ≤ Γ.b i) : Γ.At s x := by
  refine fun D _ _ Δ f e => le_antisymm
      (Eq.price_mono rfl ?_) Ultrafilter.Series.Ctx.price_le_more.infer2
  filter_upwards [h, e.more] with i hi
  grind [Ultrafilter.Series.Ctx.more_b, add_right_comm,
    Cone.PriceModel.Body.comap_add.infer3.symm, add_le_add hi.bodyComap_mono.infer1]
variable (Γ)
theorem _root_.Ultrafilter.Series.Ctx.exists_at :
    ∃ t : FnR ι, Γ.At (fun xc => Real.coneUp (t xc)) fun _ => id := by
  let ⟨I, hI⟩ := ProbeCalculus.env_i_exists Γ.A
  use fun i => if hs : (Γ.b i).Sep then (Cone.Costs.free_low hs (I i)).choose else 0
  refine fun D _ _ Δ f e => Ultrafilter.Asymptotic.mk_congr ?_
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd ⟨c, hc⟩ he
  rw [add_comm] at hc
  rw [hc] at hd
  simp [hc, ← Cone.PriceModel.Body.taps_singleton, hg]
  exact (Cone.Costs.free_low hg (I i)).choose_spec ((hI i).comp he) c hd _ (by simp)
theorem _root_.Beal.etype {X Y : TyOn A} {f : ∀ i, X i → Y i} :
    ∀ᶠ i in U, (Cone.Sector.atom I _).Typed I (f i) :=
  by simp
end
section
  -- From OAI/NumberTheory/Beal/ProbeCalculus/Constructors.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/ProbeCalculus/Decoupling.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/ProbeCalculus/SaturationWorld.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/ProbeCalculus/SaturationSupplies.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {ι u} {L : Ultrafilter.Series u}
section
variable {X Y Z : TyOn ι}
section
variable {b₁ c b' c' : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i}
def _root_.Ultrafilter.Series.FLE (L : u.Series)
    (b c : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i) :=
  ∀ ε, 0 < ε → ∀ᶠ i in u, (b i).FrameLE (c i) ε
theorem _root_.ProbeCalculus.fle_eq (h : ∀ᶠ i in u, b₁ i = c i) : L.FLE b₁ c := fun ε hε =>
  h.mono fun i hi => hi ▸ fun _ _ _ _ _ _ => hε.le.le_add_of_nonneg_right
section
variable (h : L.FLE b₁ c)
include h
theorem _root_.Ultrafilter.Series.FLE.add (k : L.FLE b' c') : L.FLE (fun i => b₁ i
    + b' i) fun i => c i + c' i := by
  intro ε hε
  filter_upwards [h.infer1 hε.half_pos, k.infer1 hε.half_pos] with i hi ki
  simpa using hi.add_right.infer1.trans ki.add_left.infer1
theorem _root_.Ultrafilter.Series.FLE.comap (f : ∀ i, Y i → _) :
    L.FLE (fun i => (b₁ i).comap (f i)) fun i => (c i).comap (f i) := fun ε hε =>
  (h ε hε).mono fun _ hi => hi.comap.infer1
end
variable [Finite.Each X]
theorem _root_.Eq.price_le_of_fle [Nonempty.Each X] {Γ Δ : L.Ctx X} :
    Γ.A = Δ.A → L.FLE Γ.b Δ.b → Γ.price ≤ Δ.price := by
  intros
  apply Ultrafilter.Asymptotic.mk_le.mpr
  intros
  filter_upwards [by solve_by_elim, Γ.sep, Δ.sep] with i hi
  grind [hi.cost]
variable [AddCommGroup.Each X]
structure _root_.Ultrafilter.Series.Weak (L : u.Series)
    (b : ∀ i, Cone.PriceModel.Body _ <| X i) where
  taps : ∀ᶠ i in u, ∃ s, b i ≤ Cone.PriceModel.bodyTaps _ s id
  shear :
    L.FLE (fun i => (b i).comap Prod.fst + (b i).comap fun p => p.1 - p.2) fun i =>
      (b i).comap Prod.fst + (b i).comap Prod.snd
theorem _root_.Ultrafilter.Series.probeCalculusValid.weak (h : L.probeCalculusValid b₁) :
    L.Weak b₁ where
  taps := h 1 one_pos |>.mono fun _ hi => hi.taps
  shear ε hε := (h ε hε).mono fun _ hi => hi.shear
theorem _root_.Ultrafilter.Series.Weak.valid :
    L.Weak b₁ → (∀ᶠ i in u, (b₁ i).Sep) → L.probeCalculusValid b₁ := by
  intro h hs ε hε
  filter_upwards [hs, h.taps, h.shear ε hε] with i hs ht he
  use hs
theorem _root_.Ultrafilter.Series.Weak.diff (h : L.Weak b₁) (x y : ∀ i, Y i → _) :
    L.FLE (fun i => (b₁ i).comap (x i) + (b₁ i).comap fun c => x i c - y i c) fun i =>
      (b₁ i).comap (x i) + (b₁ i).comap (y i) :=
  by simpa [Function.comp_def] using h.shear.comap fun i c => (_, _)
variable (h : L.Weak b₁)
include h
variable [Finite.Each Y]
theorem _root_.Ultrafilter.Series.Weak.const (x : ∀ i, _) :
    ∀ᶠ i in u, ((b₁ i).comap fun _ : Y i => x i) = 0 := by
  refine h.taps.mono fun i ⟨s, hs⟩ => le_antisymm (hs.bodyComap_mono.infer1.trans ?_) (by simp)
  simp [← Cone.PriceModel.Body.view_bot]
  exact le_of_eq (congrArg.infer1 (ExtendedRiemannHypothesis.View.ext fun _ => by simp))
theorem _root_.Ultrafilter.Series.Weak.comap [AddCommGroup.Each Y] {f : ∀ i, Y i → _} :
    (∀ i x y, f i (x + y) = f i x + f i y) → L.Weak fun i => (b₁ i).comap (f i) :=
  fun hf => by
    constructor
    filter_upwards [h.taps] with i ⟨s, hs⟩
    use s, hs.bodyComap_mono.infer1.trans ?_
    simp
    exact Cone.PriceModel.bodyView_mono.infer1 fun _ _ _ k ha => congrArg (f i) (k ha)
    have hs i x y := map_sub (AddMonoidHom.mk'.infer1 (hf i)) x y
    simp_all [Function.comp_def, h.diff]
theorem _root_.Ultrafilter.Series.Weak.add : L.Weak c → L.Weak fun i => b₁ i + c i := fun k => by
  constructor
  filter_upwards [h.taps, k.taps] with i ⟨s, hs⟩ ⟨t, ht⟩
  exact ⟨s ∪ t, by simp_all [Cone.PriceModel.Body.taps_union, add_le_add]⟩
  simpa [add_add_add_comm] using h.shear.add k.shear
end
variable {X₁ Y₁} [AddCommGroup X₁] [AddCommGroup Y₁] {A : Cone.Env X₁} {B : Cone.Env Y₁}
  [FiniteGroups X] [FiniteGroups Y] [FiniteGroups Z]
  {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i} (s : ι → Plane)
theorem _root_.Cone.Env.AdditiveEnv.prod (ha : A.AdditiveEnv) (hb : B.AdditiveEnv) :
    Cone.Env.AdditiveEnv <| A.prod B
    where
  add _ _ _ _ _ hx hy := ⟨ha.add hx.1 hy.1, hb.add hx.2 hy.2⟩
  neg _ _ _ hx := ⟨ha.neg hx.1, hb.neg hx.2⟩
theorem _root_.Cone.Sector.additiveEnv_atom I : Cone.Env.AdditiveEnv <| Cone.Sector.atom I X₁
    := ⟨by simp_all, by simp_all⟩
def _root_.Ultrafilter.Series.probeCalculusValid.valid_comap (hb : L.probeCalculusValid b)
    {f : ∀ i, Z i → X i} (add : ∀ i x y, _ = _ + f i y)
    (inj : ∀ i, Function.Injective <| f i) :=
  (hb.weak.comap add).valid (hb.valid_sep.mono fun _ hs => hs.comap inj.infer1)
theorem _root_.ProbeCalculus.valid_tap :
    L.probeCalculusValid fun i => Cone.PriceModel.bodyTap _ (s i) (id : X i → X i) := by
  refine fun ε hε => Filter.Eventually.of_forall fun i => .mk Plane.sep_tap.infer1 ⟨{s i}, by simp⟩
      ?_
  simp [← Cone.PriceModel.Body.tap_pair]
  exact
    (by apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono
        exact fun x y (h : x = y) => (by simp_all)
        simp_all :
        Cone.PriceModel.bodyTap _ _ (fun p : X i × _ => (p.1, p.1 - p.2)) = _) ▸
      fun _ _ _ _ _ _ => hε.le.le_add_of_nonneg_right
theorem _root_.Ultrafilter.Series.probeCalculusValid.valid_shift (hb : L.probeCalculusValid b)
    (s : ι → Plane) : L.probeCalculusValid fun i => (b i).shift (s i) := fun ε hε => by
      filter_upwards [by solve_by_elim] with i hi
      let ⟨t, ht⟩ := hi.taps
      use hi.sep.shift.infer1,
        .intro _ <| by simpa [Cone.PriceModel.Body.shift] using ht.map_mono.infer1
      simpa using hi.shear.frame_shift.infer1
abbrev _root_.Ultrafilter.Series.probeCalculusValid.rawOfBody :
    L.probeCalculusValid b → L.Raw X := fun hb =>
  .mk Unit (Cone.Sector.atom Inhabited.default Unit)
      (fun _ => Cone.Sector.additiveEnv_atom.infer1) _
    <| hb.valid_comap (by solve_by_elim) fun _ _ _ e => Prod.ext e Subsingleton.elim.infer2
abbrev _root_.Ultrafilter.Series.Raw.tap : L.Raw X :=
  Ultrafilter.Series.probeCalculusValid.rawOfBody <| ProbeCalculus.valid_tap s
variable (P : L.Raw X)
abbrev _root_.Ultrafilter.Series.Raw.shift s :=
  { P with b := _, valid := P.valid.valid_shift s }
abbrev _root_.Ultrafilter.Series.Raw.prod (Q : L.Raw Y) : L.Raw fun i => X i × Y i
    where
  Y i := P.Y i × Q.Y i
  B i := P.B i |>.prod _
  addB i := (P.addB i).prod (Q.addB i)
  b i := (P.b i).comap.infer1 + (Q.b i).comap.infer1
  valid := by
    let f i (p : (X i × Y i) × P.Y i × Q.Y i) := (p.1.1, p.2.1)
    let g i (p : (X i × Y i) × P.Y i × Q.Y i) := (p.1.2, p.2.2)
    apply
      ((P.valid.weak.comap (f := f) fun _ => fun _ _ => rfl).add
          (Q.valid.weak.comap (f := g) fun _ => fun _ _ => rfl)).valid
    filter_upwards [P.sep, Q.sep] with i hp hq
    exact ((hp.encodes_comap.infer1.add_right _).pair (hq.encodes_comap.infer1.add_left _)).mono
        <| by grind
abbrev _root_.Ultrafilter.Series.Raw.pi {κ} [Fintype κ] {X : κ → TyOn ι}
    [∀ j i, Finite <| X j i] [∀ j i, AddCommGroup <| X j i]
    (P : ∀ j, L.Raw <| X j) : L.Raw fun i => ∀ j, X j i
    where
  Y i := ∀ j, P j |>.Y i
  B i := Function.Each.envPi.infer1
  addB
    i :=
    ⟨fun _ _ _ _ _ hx hy j => ((P j).addB i).add (hx j) <| hy j,
      fun _ _ _ hx j => ((P j).addB i).neg <| hx j⟩
  b i := ∑ j, ((P j).b i).comap fun p => (p.1 j, p.2 j)
  valid := by
    apply Ultrafilter.Series.Weak.valid
    generalize (Finset.univ : Finset κ) = s
    induction s using Finset.induction_on
    exact ⟨by simp, ProbeCalculus.fle_eq (by simp)⟩
    rename_i j _ hj ih
    simp_rw [hj.sum_insert]
    exact
      Ultrafilter.Series.Weak.add
        (Ultrafilter.Series.probeCalculusValid.weak (P j).valid |>.comap (by simp)) ih
    filter_upwards [Filter.eventually_all.mpr (P · |>.sep)] with i hi
    simpa [Function.comp_def] using
      (Cone.PriceModel.Body.sep_pi hi).comap fun x y e => by
        ext j <;> have := Prod.mk.inj (e.congrFun j) <;> tauto
end
variable {X Y C : TyOn ι} [FiniteFamily C] {D : TyOn ι} [FiniteFamily D] (Γ₀ : L.Ctx C)
section
variable {Γ : L.Ctx C} {Δ : L.Ctx D} {s f e} {x : ∀ i, C i → X i} [FiniteGroups X] [FiniteGroups Y]
  (P : L.Raw X) (h₂ : Γ.Supplies P x)
theorem _root_.Ultrafilter.Series.Raw.shift_zero : P.shift 0 = P := by
  simp [Ultrafilter.Series.Raw.shift]
theorem _root_.Ultrafilter.Series.Raw.shift_shift s t :
    (P.shift s).shift t = P.shift (s + t) :=
  by simp
theorem _root_.Ultrafilter.Series.Raw.seed_shift s : (P.shift s).seed = P.seed.shift s :=
  Ultrafilter.Series.Ctx.ext rfl (funext (by simp))
section
theorem _root_.Ultrafilter.Series.Ctx.att_ext x : Γ₀.Ext (Γ₀.att P x) fun _ => Prod.fst :=
  ⟨Filter.Eventually.of_forall (by simp), by simp⟩
theorem _root_.Ultrafilter.Series.Ctx.Iso.att (h : Γ.Iso Δ e) P (x : ∀ i, C i → X i) :
    Γ.att P x |>.Iso (Δ.att P fun i d => x i <| e i d) fun i =>
      (e i).prodCongr (Equiv.refl _) :=
  .mk (h.env.mono fun _ hi _ _ _ => and_congr (hi ..) Iff.rfl)
    <| h.body.mono fun _ hi => by
      simp_all
      rfl
theorem _root_.Ultrafilter.Series.Ctx.att_swap (Γ : Ultrafilter.Series.Ctx ..) P
    (Q : L.Raw Y) (x : ∀ i, C i → X i) y :
    (Γ.att P x |>.att Q fun i p => y i p.1).Iso
      (Γ.att Q y |>.att P fun i p => x i p.1) fun _ =>
      { toFun x := ((x.1.1, x.2), x.1.2), invFun y := ((y.1.1, y.2), y.1.2) } :=
  .mk (Filter.Eventually.of_forall fun _ _ _ _ => and_right_comm)
    <| Filter.Eventually.of_forall fun _ => by
      simp
      exact add_right_comm.infer3
section
variable (h : Γ.Supplies P x) {P}
include h
theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc : Γ.inc P x = 0 :=
  h Γ.ext_refl
theorem _root_.Ultrafilter.Series.Ctx.Supplies.ext :
    Γ.Ext Δ f → Δ.Supplies P fun i d => x i <| f i d := fun k _ _ _ _ _ e =>
  h <| k.trans e
end
theorem _root_.Ultrafilter.Series.Ctx.inc_shift x s :
    (Γ₀.shift s).inc (P.shift s) x = Γ₀.inc P x := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [(show (Γ₀.att P x).shift s = Γ₀.shift.infer1.att P.shift.infer1 x by
        exact Ultrafilter.Series.Ctx.ext rfl (funext (by simp))).symm,
    Ultrafilter.Series.Raw.seed_shift, Ultrafilter.Series.Ctx.price_shift,
    Ultrafilter.Series.Ctx.price_shift, Ultrafilter.Series.Ctx.price_shift,
    (funext fun i => by
        let ⟨R, h⟩ := (Γ₀.A i).rows_exists
        let ⟨S, e⟩ := (P.B i).rows_exists
        simp [h.symm, e.symm, ← Cone.Rows.env_prod, Cone.Costs.drift (L.lab i)]
        exact Fintype.sum_sum_type.infer1 :
      fun i => Γ₀.att.infer2 |>.A i |>.drift _ = fun i =>
        (Γ₀.A i).drift.infer1 + (P.seed.A i).drift.infer1),
    Ultrafilter.Asymptotic.mk_add]
  abel
variable {P}
theorem _root_.Ultrafilter.Series.Ctx.supplies_shift :
    (Γ.shift s).Supplies (P.shift s) x ↔ Γ.Supplies P x := by
  constructor <;> intro h D _ _ Δ f he
  rw [← Ultrafilter.Series.Ctx.inc_shift]
  exact h <| he.shift s
  rw [← Ultrafilter.Series.Ctx.inc_shift, Ultrafilter.Series.Raw.shift_shift, add_neg_cancel,
    Ultrafilter.Series.Raw.shift_zero]
  exact h <| by simpa [Ultrafilter.Series.Ctx.shift_shift] using he.shift (-s)
theorem _root_.Ultrafilter.Series.Ctx.Iso.inc (h : Γ.Iso Δ e) P (x : ∀ i, C i → X i) :
    Δ.inc P (fun i d => x i <| e i d) = Γ.inc P x := by
  simp only [Ultrafilter.Series.Ctx.inc, h.att.infer2 |>.price, h.price]
theorem _root_.Ultrafilter.Series.Ctx.inc_prod_right Δ P (x : ∀ i, D i → X i) :
    (Γ₀.prod Δ).inc P (fun i p => x i p.2) = Δ.inc P x := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [((.mk (Filter.Eventually.of_forall fun _ _ _ _ => and_assoc)
          <| Filter.Eventually.of_forall fun _ => by
            simp
            abel) :
        (Γ₀.prod (Δ.att P x)).Iso.infer1 fun _ => Equiv.prodAssoc.infer3) |>.price,
    Ultrafilter.Series.Ctx.price_prod, Ultrafilter.Series.Ctx.price_prod]
  abel
def _root_.Ultrafilter.Series.Ctx.inc_prod_left (Δ : L.Ctx D) P (x : ∀ i, C i → X i) :=
  ((Δ.iso_swap Γ₀).inc P fun i p => x i p.2).trans
    (Ultrafilter.Series.Ctx.inc_prod_right ..)
theorem _root_.Ultrafilter.Series.Ctx.inc_zero (P : L.Raw X) : Γ₀.inc P 0 = 0 := by
  have : Γ₀.att P 0 = Γ₀.prod P.seed := by ext <;> simp <;> rfl
  grind [Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.price_prod]
theorem _root_.Ultrafilter.Series.Ctx.inc_swap P (Q : L.Raw Y) (x : ∀ i, C i → X i) y :
    Γ₀.inc P x + (Γ₀.att P x).inc Q (fun i p => y i p.1) =
      Γ₀.inc Q y + (Γ₀.att Q y).inc P fun i p => x i p.1 := by
  unfold Ultrafilter.Series.Ctx.inc
  grind [Γ₀.att_swap .. |>.price]
include h₂
theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_att Q (y : ∀ i, C i → Y i) :
    (Γ.att P x).inc Q (fun i p => y i p.1) = Γ.inc Q y := by
  simpa [h₂.inc, (h₂.ext Γ.att_ext.infer2).inc] using Γ.inc_swap P Q x y
end
def _root_.ProbeCalculus.shearEquiv {U V : Type} [AddCommGroup V] (f : U → V) :
    U × V ≃ U × V :=
  ⟨fun p => (p.1, f p.1 - p.2), fun p => (p.1, f p.1 - p.2), fun _ => by simp,
    fun _ => by simp⟩
theorem _root_.Ultrafilter.Series.probeCalculusValid.free_valid :
    L.probeCalculusValid s →
      (∀ᶠ i in u, ∃ d, Γ.b i = d + (s i).comap (x i)) → Γ.Free fun i => (s i).comap (x i) := by
  refine fun hv h D _ _ Δ f e => le_antisymm
      (Eq.price_le_of_fle rfl ?_) Ultrafilter.Series.Ctx.price_le_more.infer2
  have : L.FLE.infer2
  intro ε hε
  filter_upwards [hv.weak.diff (fun _ => id) (fun _ _ => 0) ε hε,
    hv.weak.const (Y := X) fun _ => 0] with i hi h₀
  simpa only [sub_zero, Cone.PriceModel.Body.comap_id, h₀, add_zero] using hi
  intro ε hε
  filter_upwards [h, e.more, (this.comap x).comap f ε hε] with i ⟨c, hc⟩ ⟨d, hd⟩ this
  rw [Ultrafilter.Series.Ctx.more_b, hd, hc, Cone.PriceModel.Body.comap_add,
    add_right_comm.infer2 d, add_assoc]
  simpa using this.add_left.infer1
theorem _root_.Ultrafilter.Series.Ctx.occurs_att x :
    Γ₀.att P x |>.Occurs P fun i p => x i p.1 := ⟨fun _ => Prod.snd, Filter.Eventually.of_forall
        (by simp), P.valid.free_valid (Filter.Eventually.of_forall fun _ => .intro _ rfl)⟩
theorem _root_.Ultrafilter.Series.Ctx.price_le_on (h : L.FLE s f) (e : ∀ i, D i ≃ C i)
    (he : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) <| e i) (hb : ∀ i, (Γ.b i).comap (e i) = s i)
    (hc : ∀ i, Δ.b i = f i) : Γ.price ≤ Δ.price := by
  let : Ultrafilter.Series.Ctx .. :=
    .mk Δ.A _ <| Γ.sep.mono fun i hi => hi.comap e.infer1.injective
  exact
    (⟨he, .of_forall fun _ => rfl⟩ : Γ.Iso this e).price.symm.trans_le <|
      Eq.price_le_of_fle rfl <| by simpa [this, hb, funext hc]
variable {P}
section
variable (h : Γ.Occurs P x)
include h
theorem _root_.Ultrafilter.Series.Ctx.Occurs.inc_sub x' : Γ.inc P (x - x') = Γ.inc P x' := by
  have aux x' : Γ.inc P (x - x') ≤ Γ.inc P x' := by
    refine sub_le_sub ?_ le_rfl
    let ⟨y, hy, hf⟩ := h
    simp [← (hf.ext Γ.att_ext.infer2).price]
    let a i (p : _ × P.Y i) := (x i p.1, y i p.1)
    let b i (p : _ × P.Y i) :=
      (x' i p.1,
        p.2
          -- Reindex the seed: shear by the occurring seed.
          )
    apply
      Ultrafilter.Series.Ctx.price_le_on
          (ProbeCalculus.fle_eq (Filter.Eventually.of_forall fun _ => rfl) (b₁ := _).add
            (P.valid.weak.diff a b))
          _ <|
        hy.mono fun i hf =>
          by
          have :
            Γ.A i |>.prod .. |>.Local (Γ.A.infer1.prod (P.B i)) (ProbeCalculus.shearEquiv _)
          intro _ _ _ e
          use e.1
          simpa [ProbeCalculus.shearEquiv, sub_eq_add_neg] using
            P.addB i |>.add (hf e.1) <| P.addB i |>.neg e.2
          exact Cone.Env.isIso_iff.mpr (by solve_by_elim)
    all_goals
      intro i
      simp
      rw [add_assoc, add_comm.infer1 (P.b.infer1.comap _)]
      rfl
  apply le_antisymm (by solve_by_elim)
  simpa using aux (x - x')
end
theorem _root_.Ultrafilter.Series.Ctx.Occurs.supplies : Γ.Occurs P x → Γ.Supplies P x := by
  intro ⟨y, hy, hf⟩ D _ _ Δ f e
  have : Δ.Occurs P _ :=
    ⟨_, hy.ext e, (by simpa [Function.comp_def] using hf.ext e)⟩
  simpa [Ultrafilter.Series.Ctx.inc_zero] using this.inc_sub 0
theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_sub (h : Γ.Supplies P x) x' :
    Γ.inc P (x - x') = Γ.inc P x' := by
  simp [← h.inc_att]
  exact Γ.occurs_att.infer2 |>.inc_sub _
theorem _root_.Ultrafilter.Series.Ctx.supplies_const P (x : ∀ i, X i) :
    Γ₀.Supplies P fun i _ => x i :=
  Ultrafilter.Series.Ctx.Occurs.supplies
    ⟨_, Γ₀.local_const P.B 0,
      Γ₀.free_zero.congr (P.valid.weak.const.infer1.mono (by solve_by_elim))⟩
include h₂
theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_add x' : Γ.inc P (x + x') = Γ.inc P x' :=
  by simpa using Trans.trans (h₂.inc_sub (0 - x')) ((Γ.supplies_const P 0).inc_sub x')
theorem _root_.Ultrafilter.Series.Ctx.Supplies.neg : Γ.Supplies P (-x) := fun D _ _ Δ f e => by
  have := (h₂.ext e).inc_add (-fun i d => x i <| f i d)
  simp [Ultrafilter.Series.Ctx.inc_zero] at this
  exact this.symm
end
variable {κ} {x : ∀ i, C i → X i} [FiniteGroups X] [FiniteGroups Y]
theorem _root_.LE.le.ray_bound {F : FnR ι → u.Asymptotic}
    (rep : ∃ f : ι → FnR ℝ, ∀ t, F t = u.asymptoticMk fun i => f i <| t i)
    (mid : ∀ t, 0 ≤ t → F t + F t ≤ F 0 + F (t + t))
    (bd : ∃ c, ∀ᶠ t in Filter.atTop, F t ≤ c) {t} : 0 ≤ t → F t ≤ F 0 := by
  have auxLemma s (p : ι → FnP ℝ) (h : ∀ t : FnR ι, s ≤ t → ∀ᶠ i in u, p i <| _) : _
  choose t hst ht using
    (by
      intro i
      by_cases ∀ t, s i ≤ t → p i t
      tauto
      grind : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t))
  exact (h t hst).mono ht
  intro ht
  let ⟨f, hf⟩ := rep
  let ⟨c, hc⟩ := bd
  obtain ⟨c, rfl⟩ := c.mk_surjective
  let ⟨s, hs⟩ := Filter.eventually_atTop.1 hc
  simp [hf, ← Ultrafilter.Asymptotic.mk_add, Ultrafilter.Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [auxLemma 0 (fun i t => _ + _ ≤ _ + f i (t + t) + ε) fun t ht => mid t ht ε hε,
    auxLemma s (fun i t => f i t ≤ c i + ε) (by solve_by_elim)] with i h k
  have ht : 0 ≤ t i := ht i
  rcases ht.eq_or_lt with ht | ht
  grind
  let g := (f i · - (f i 0 + ε))
  by_contra!
  have h z hz : 2 * g z ≤ g (z + z)
  linarith [h z hz]
  let ⟨n, hn, hn'⟩ :=
    ((((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht :
                Filter.Tendsto (fun ξ₁ => 2 ^ ξ₁ * t i) ..).eventually
            (Filter.eventually_ge_atTop.infer1.mono k)).and
        ((tendsto_atTop_of_geom_le (by grind) (show 1 < 2 by norm_num) fun n => by
                simp_all [pow_succ', two_mul, add_mul] :
              Filter.Tendsto (fun n => g <| 2 ^ n * t i) ..).eventually <|
          Filter.eventually_gt_atTop (c i - f i 0))).exists
  linarith
theorem _root_.Ultrafilter.Series.Ctx.price_mid (Γ₁ Γm : L.Ctx C) :
    Γ₀.A = Γm.A →
      Γ₁.A = Γm.A →
        (∀ᶠ i in u, Cone.PriceModel.Body.Slide (1 / 2) (Γ₀.b i) (Γ₁.b i) (Γm.b i)) →
          Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price := fun e₀ e₁ h => by
            simp [Ultrafilter.Series.Ctx.price, *, ← Ultrafilter.Asymptotic.mk_add]
            apply Ultrafilter.Asymptotic.mk_mono
            filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
            linarith [Cone.Costs.cost_slide Γm.A.infer1 hi (by norm_num) h₀ h₁ hm]
theorem _root_.ProbeCalculus.slide_mid_shift (b : Cone.PriceModel.Body κ ι) s :
    b.Slide (1 / 2) (b.shift (s + s)) <| b.shift s := by
  simpa [← two_smul ℝ] using Cone.PriceModel.Body.Slide.refl (t := 1 / 2) b |>.shift 0 (s + s)
theorem _root_.Ultrafilter.Series.Ctx.price_shift_double s :
    (Γ₀.shift s).price + (Γ₀.shift s).price = Γ₀.price + (Γ₀.shift (s + s)).price := by
  simp [← Ultrafilter.Series.Ctx.shift_shift, Ultrafilter.Series.Ctx.price_shift]
  abel
theorem _root_.Ultrafilter.Series.Raw.exists_high_var P (I : ι → Cone.Sector) :
    ∃ t : FnR ι,
      ∀ ⦃C⦄ [Finite.Each C] [Nonempty.Each C] ⦃Γ : L.Ctx C⦄ ⦃x : ∀ i, C i → X i⦄,
        (∀ᶠ i in u, (Γ.A i).Typed (I i) <| x i) →
          Γ.At (fun xc => Real.coneUp (t xc)) x → Γ.Supplies P x := by
  let ⟨S, hS⟩ := P.valid.weak.taps.choice
  choose t ht using fun i =>
    CompactIccSpace.isCompact_Icc |>.bddAbove_image Cone.continuous_topTemp.infer1.continuousOn
  use t, fun _ _ _ Γ x hx ha =>
    Ultrafilter.Series.Ctx.Occurs.supplies ⟨_, Γ.local_const P.B 0, ?_⟩
  apply
    (ha.free_taps_of_at hx
        (Filter.Eventually.of_forall fun i r hr a ha => by
          simpa using Trans.trans (r.le_topTemp ha) (ht i ⟨r, hr, rfl⟩))).mono
  filter_upwards [hS] with i hi
  apply hi.bodyComap_mono.infer1.trans
  simp
  exact Cone.PriceModel.bodyView_mono.infer1 fun _ _ _ k ha => Prod.ext (k ha) rfl
theorem _root_.Ultrafilter.Series.Ctx.supplies_shift_up P (x : ∀ i, C i → X i) :
    ∀ᶠ t : ι → ℝ in Filter.atTop, (Γ₀.shift fun xc => Real.coneUp (t xc)) |>.Supplies P x := by
  let ⟨I, hI⟩ := ProbeCalculus.env_i_exists Γ₀.A
  let ⟨s, hs⟩ := P.exists_high_var I
  let ⟨r, hr⟩ := Γ₀.exists_at
  filter_upwards [Filter.eventually_ge_atTop.infer1] with t ht
  refine hs (.of_forall fun i => (hI i).post (x i)) ?_
  exact
    (Ultrafilter.Series.Ctx.at_shift.mpr
          (hr.cool
            (Filter.Eventually.of_forall fun i _ => by simpa using sub_le_comm.mp ht i))).map
      x
theorem _root_.Ultrafilter.Series.Ctx.inc_prod_shift_le Δ P (z : ∀ i, _ × D i → X i)
    {t : FnR ι} (ht : 0 ≤ t) : (Γ₀.prod (Δ.shift fun xc => Real.coneUp (t xc))).inc P z ≤
        (Γ₀.prod Δ).inc P z := by
  let G (s : FnR ι) := Γ₀.prod <| Δ.shift fun xc => Real.coneUp (s xc)
  have : G 0 = Γ₀.prod Δ := by simp [G, ← Pi.zero_def]
  rw [this.symm]
  apply
    ht.ray_bound.infer2 <|
      by
      let ⟨I, hI⟩ := ProbeCalculus.env_i_exists (Γ₀.prod Δ).A
      let ⟨s, hs⟩ := P.exists_high_var I
      let Γ' := Γ₀.more fun i => Cone.PriceModel.bodyTap.infer1 (Real.coneUp (s i)) id
      refine ⟨Γ'.price - Γ₀.price, Δ.exists_at.elim fun r hr => ?_⟩
      filter_upwards [Filter.eventually_ge_atTop.infer1] with t ht
      let := Δ.shift fun xc => Real.coneUp (t xc)
      apply
        (sub_le_sub
            (sub_le_sub
              (Eq.price_mono rfl <|
                  Filter.Eventually.of_forall fun _ =>
                    add_le_add
                      (LE.le.bodyComap_mono
                        (add_le_add (LE.le.bodyComap_mono Cone.PriceModel.Body.le_add.infer2 _)
                          le_rfl)
                        _)
                      le_rfl :
                (Γ₀.prod this |>.att ..).price ≤ (Γ'.prod.infer1.att P z).price)
              le_rfl)
            le_rfl).trans
      rw [← zero_add Γ'.price, ←
        (hs (Γ := Γ'.prod this) (.of_forall fun i => (hI i).post (z i)) <|
              (((Ultrafilter.Series.Ctx.at_body <|
                              Filter.Eventually.of_forall fun _ => by simp [Γ', add_assoc] :
                            Γ'.At.infer1 fun _ => id).ext
                        (Γ'.prod_ext_left this)).pair
                    ((Ultrafilter.Series.Ctx.at_shift.mpr
                            (hr.cool
                              (Filter.Eventually.of_forall fun i _ => by
                                simpa using sub_le_comm.mp ht i)) :
                          _).ext
                      (Γ'.prod_ext_right this))).map
                z :
            Γ'.prod this |>.Supplies P z).inc,
        Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.price_prod,
        Ultrafilter.Series.Ctx.price_prod]
      grind
  let cost {E} [FiniteFamily E] (Θ : L.Ctx E) i := (Θ.b i).cost (Θ.A i)
  use fun i r => cost ((G r).att P z) i - cost (G r) i - cost P.seed i
  exact fun t => rfl
  intro s _
  simp [← Pi.zero_def, Cone.up_add]
  simp only [Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.price_prod, sub_add_sub_comm]
  apply sub_le_sub.infer1 le_rfl
  apply sub_le_sub
  apply Ultrafilter.Series.Ctx.price_mid
  · exact funext fun _ => by simp
  · exact funext fun _ => by simp
  exact
    Filter.Eventually.of_forall fun i =>
      (((Cone.PriceModel.Body.Slide.refl.infer1).add
                (ProbeCalculus.slide_mid_shift.infer2 |>.comap _)).comap
            _).add
        Cone.PriceModel.Body.Slide.refl.infer1
  simp [add_add_add_comm, Ultrafilter.Series.Ctx.price_shift_double]
  rfl
theorem _root_.Ultrafilter.Series.Ctx.inc_nonneg P (x : ∀ i, C i → X i) :
    0 ≤ Γ₀.inc P x := by
  let ⟨t, ht, k⟩ := ((Filter.eventually_ge_atTop 0).and (Γ₀.supplies_shift_up P x)).exists
  grind [Γ₀.inc_prod_shift_le Γ₀ P fun i p => x i p.2,
    Ultrafilter.Series.Ctx.inc_prod_right, k.inc]
@[simps]
def _root_.Ultrafilter.Series.Ctx.pi [Fintype κ] {C : κ → TyOn ι} [∀ j i, Finite <| C j i]
    [∀ j i, Nonempty <| C j i] (Γ : ∀ j, L.Ctx <| C j) : L.Ctx fun i => ∀ j, C j i
    where
  A i := Function.Each.envPi fun j => Γ j |>.A i
  b i := ∑ j, ((Γ j).b i).comap.infer1
  sep := (Filter.eventually_all.mpr (Γ · |>.sep)).mono fun _ => Cone.PriceModel.Body.sep_pi
theorem _root_.Ultrafilter.Series.Ctx.price_pi [Fintype κ] {C : κ → TyOn ι}
    [∀ j i, Finite <| C j i] [∀ j i, Nonempty <| C j i] (Γ : ∀ j, L.Ctx <| C j) :
    (Ultrafilter.Series.Ctx.pi Γ).price = ∑ j, (Γ j).price := by
  exact
    Ultrafilter.Asymptotic.mk_sum.infer2.symm ▸
      Ultrafilter.Asymptotic.mk_congr
        ((Filter.eventually_all.mpr (Γ · |>.sep)).mono fun _ => Cone.Costs.cost_pi.infer1)
variable {b : ∀ i, Cone.PriceModel.Body (L.lab i) <| X i} (h : L.probeCalculusValid b)
  {κ₁ Γ₀} [Fintype κ₁] {X₁ : κ₁ → TyOn ι} [∀ j, ∀ i, Finite (X₁ j i)]
  [∀ j, ∀ i, AddCommGroup (X₁ j i)]
theorem _root_.Ultrafilter.Series.Raw.seed_price_ofBody : h.rawOfBody.seed.price = 0 := by
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [h.weak.const (Y := Unit) 0] with i hi
  rw [(by simpa : Ultrafilter.Series.probeCalculusValid.rawOfBody.infer1.seed.b i = 0), ←
    Cone.PriceModel.Body.tap_const (y := ())]
  exact Cone.Costs.cost_tap_zero.infer2
theorem _root_.Ultrafilter.Series.Ctx.inc_ofBody (Γ : Ultrafilter.Series.Ctx ..)
    (h : L.probeCalculusValid b) (x : ∀ i, C i → _) :
    Γ.inc h.rawOfBody x = (Γ.more fun i => (b i).comap (x i)).price - Γ.price := by
  simp [Ultrafilter.Series.Ctx.inc,
    ((.mk (Filter.Eventually.of_forall fun _ _ => _)
            <| Filter.Eventually.of_forall fun _ => by
              simp
              rfl) :
          (Γ.more fun i => b i |>.comap _).Iso (Γ.att h.rawOfBody x) fun _ =>
            Equiv.prodPUnit.infer1) |>.price,
    Ultrafilter.Series.Raw.seed_price_ofBody]
theorem _root_.Ultrafilter.Series.Ctx.supplies_tap :
    Γ₀.Supplies (Ultrafilter.Series.Raw.tap κ) x ↔ Γ₀.At κ x := by
  simp [Ultrafilter.Series.Ctx.Supplies, Ultrafilter.Series.Ctx.inc_ofBody,
    Ultrafilter.Series.Ctx.Free, sub_eq_zero, Function.comp_def, Ultrafilter.Series.Ctx.At]
theorem _root_.Ultrafilter.Series.Raw.seed_price_prod (P : L.Raw X) (Q : L.Raw Y) :
    (P.prod Q).seed.price = P.seed.price + Q.seed.price := by
  rw [(by
      ext <;> simp
      rfl : P.prod.infer1.seed = P.seed.prod Q.seed),
    Ultrafilter.Series.Ctx.price_prod]
variable (Γ₀)
theorem _root_.Ultrafilter.Series.Ctx.inc_prod P Q (x : ∀ i, C i → X i)
    (y : ∀ i, C i → Y i) :
    Γ₀.inc (P.prod Q) (fun i => fun c => ((x i) c, y i c)) =
      Γ₀.inc P x + (Γ₀.att P x).inc Q fun i p => y i p.1 := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [((.mk (Filter.Eventually.of_forall fun _ _ _ _ => and_assoc)
          <| Filter.Eventually.of_forall fun _ => by
            simp
            abel) :
        (Γ₀.att (P.prod Q) fun i c => (_, _)).Iso _ fun _ => Equiv.prodAssoc.infer3).price,
    Ultrafilter.Series.Raw.seed_price_prod]
  abel
theorem _root_.Ultrafilter.Series.Raw.seed_price_pi (P : ∀ j, L.Raw <| X₁ j) :
    (Ultrafilter.Series.Raw.pi P).seed.price = ∑ j, (P j).seed.price := by
  rw [(by
      ext <;> simp
      rfl : Ultrafilter.Series.Raw.pi.infer1.seed = Ultrafilter.Series.Ctx.pi (P · |>.seed)),
    Ultrafilter.Series.Ctx.price_pi]
end
section
variable {ι} {u : Ultrafilter ι} {L : u.Series} {X C : TyOn ι} [FiniteFamily C]
section
variable {Tag : Type 1}
inductive _root_.Function.Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) tag n (f : ∀ i, (n.Fin → ℕ) → Args tag i) (children : Fin n → Address Args)
abbrev _root_.Function.saturationSample (Args : Tag → TyOn ι) :=
  FnN Args.Address
variable {Args : Tag → TyOn ι}
def _root_.Function.Address.nonce : FnN Args.Address
  | .root => 0
  | .fresh r .. => r
def _root_.Function.Address.request :
    Args.Address → Option (Σ tag, ∀ i, Args.saturationSample → Args tag i)
  | .root => Option.none
  | .fresh _ tag _ f children => Option.some <| .mk tag fun i ω => f i <| ω ∘ children
structure _root_.Function.Projection (Args : Tag → ι → Type) (C : ι → Type) where
  map : ∀ i, Args.saturationSample → C i
  surj : ∀ i, Function.Surjective <| map i
  supp : Finset Args.Address
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'
variable {C₁ : TyOn ι} (p : Args.Projection C₁) (Y : TyOn ι) [FiniteFamily Y]
def _root_.ProbeCalculus.Saturation.letter a i (ω : Args.saturationSample) :=
  (exists_surjective_nat (Y i)).choose (ω a)
def _root_.Function.Projection.root : Args.Projection Y
    where
  map := ProbeCalculus.Saturation.letter Y .root
  surj i
    y := by
    let := exists_surjective_nat.infer1 |>.choose_spec y
    tauto
  supp := _
  dep i _ _ e := congrArg exists_surjective_nat.infer1.choose (e Finset.mem_singleton_self.infer1)
def _root_.Function.Projection.fresh a (ha : a ∉ p.supp) : Args.Projection fun i => C₁ i × Y i
    where
  map i ω := (p.map i ω, ProbeCalculus.Saturation.letter ..)
  surj i
    z := by
    obtain ⟨ω, hω⟩ := p.surj ..
    let ⟨r, hr⟩ := exists_surjective_nat.infer1 |>.choose_spec z.2
    use Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_
    intro _ hk
    apply Function.update_of_ne
    first | gcongr | grind
    simpa [ProbeCalculus.Saturation.letter]
  supp := Insert.insert a p.supp
  dep i _ _
    e :=
    Prod.ext (p.dep i fun _ h => e h.mem_insert_of_mem) <|
      congrArg exists_surjective_nat.infer1.choose (e Finset.mem_insert_self.infer2)
end
structure _root_.Ultrafilter.Series.Tag (L : u.Series) where
  X : ι → Type
  [fin : Finite.Each X]
  [grp : AddCommGroup.Each X]
  probe : L.Raw X
attribute [instance] Ultrafilter.Series.Tag.fin Ultrafilter.Series.Tag.grp
section
variable (L : u.Series)
abbrev _root_.Ultrafilter.Series.Args : L.Tag → TyOn ι :=
  Ultrafilter.Series.Tag.X
abbrev _root_.Ultrafilter.Series.Samples :=
  L.Args.saturationSample
end
structure _root_.Ultrafilter.Series.Chart (L : u.Series) where
  C : ι → Type
  [fin : Finite.Each C]
  [ne : Nonempty.Each C]
  ctx : L.Ctx C
  proj : L.Args.Projection C
attribute [instance] Ultrafilter.Series.Chart.fin Ultrafilter.Series.Chart.ne
structure _root_.Ultrafilter.Series.Chart.Edge (c : L.Chart) where
  tag : L.Tag
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Function.Address _
  fresh : addr ∉ c.proj.supp
  request : addr.request = Option.some ⟨tag, fun i ω => x i <| c.proj.map i ω⟩
variable {c : L.Chart}
theorem _root_.Eq.addr_injective :
    Function.Injective <| Ultrafilter.Series.Chart.Edge.addr (c := c) := by
  rintro ⟨t, x, _, a, _, hx⟩ ⟨t', x', _, a', _, hx'⟩ rfl
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))
  obtain rfl := by
    funext i b
    obtain ⟨ω, rfl⟩ := c.proj.surj i b
    exact congrFun (eq_of_heq hx) i ω
  rfl
def _root_.Ultrafilter.Series.Chart.Edge.target : c.Edge → L.Chart := fun f =>
  ⟨_, c.ctx.att f.tag.probe f.x, c.proj.fresh.infer1 f.addr f.fresh⟩
structure _root_.Ultrafilter.Series.Chart.Iso (c d : L.Chart) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp
inductive _root_.ProbeCalculus.Saturation.Step c : L.Chart → Prop
  | iso {d : L.Chart} : Ultrafilter.Series.Chart.Iso c d → Step c d
  | edge (f : c.Edge) : Step c f.target
instance : Preorder L.Chart
    where
  le := Relation.ReflTransGen ProbeCalculus.Saturation.Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
section
variable (c : L.Chart) (x : ∀ i, L.Samples → X i)
def _root_.Ultrafilter.Series.Chart.sectionMap i : c.C i → L.Samples := fun t =>
  c.proj.surj i t |>.choose
theorem _root_.Ultrafilter.Series.Chart.map_sectionMap i t :
    c.proj.map i (c.sectionMap i t) = t :=
  c.proj.surj .. |>.choose_spec
def _root_.Ultrafilter.Series.Chart.eval i t :=
  x i <| c.sectionMap i t
def _root_.Ultrafilter.Series.Chart.Recovers :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map.infer1 ω) = x i ω
def _root_.Ultrafilter.Series.Chart.lift (x : ∀ i, c.C i → X i) i (ω : L.Samples) :=
  x i <| c.proj.map i ω
end
structure _root_.Ultrafilter.Series.World (L : u.Series) where
  root : L.Chart
  offset : ι → Plane
def _root_.Ultrafilter.Series.Ctx.ofCtx : L.Ctx C → L.World := fun Γ =>
  .mk ⟨C, Γ, Function.Projection.root C⟩ 0
variable (W : L.World)
def _root_.Ultrafilter.Series.World.shiftSeq (s : ι → Plane) : L.World :=
  .mk W.root <| W.offset + s
def _root_.Ultrafilter.Series.World.shift a :=
  W.shiftSeq fun _ => a
abbrev _root_.Ultrafilter.Series.World.Ω (_W : L.World) :=
  L.Samples
abbrev _root_.Ultrafilter.Series.World.Val (X : TyOn ι) :=
  ∀ i, W.Ω → X i
def _root_.Ultrafilter.Series.World.charts :=
  Filter.atTop.map (Subtype.val : Set.Ici W.root → _)
def _root_.Ultrafilter.Series.World.ctx (c : L.Chart) :=
  c.ctx.shift W.offset
def _root_.Ultrafilter.Series.World.Adm (x : W.Val X) :=
  ∀ᶠ c in W.charts, c.Recovers x
def _root_.Ultrafilter.Series.World.Known (k : Cone.Sector ⊕ _) (x : W.Val X) :=
  W.Adm x ∧
    ∀ᶠ c in W.charts,
      k.elim (fun I => W.ctx c |>.Typed I <| c.eval x) fun s => W.ctx c |>.At s <| c.eval x
abbrev _root_.Ultrafilter.Series.World.Typed I (x : W.Val X) :=
  W.Known (.inl I) x
def _root_.Ultrafilter.Series.World.Local A (x : W.Val X) :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A <| c.eval x
abbrev _root_.Ultrafilter.Series.World.AtSeq s (x : W.Val X) :=
  W.Known (.inr s) x
abbrev _root_.Ultrafilter.Series.World.At a (x : W.Val X) :=
  W.AtSeq (fun _ => a) x
def _root_.Ultrafilter.Series.World.Assigns A (x : W.Val X) :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A <| c.eval x
def _root_.Ultrafilter.Series.World.Supplies [FiniteGroups X] (W : L.World)
    (P : L.Raw X) x :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P <| c.eval x
def _root_.Ultrafilter.Series.World.Free (b : ∀ i, Cone.PriceModel.Body _ <| X i) x :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free fun i => (b i).comap (c.eval x i)
variable {c d : L.Chart}
def _root_.Ultrafilter.Series.Chart.Edge.transport : c.Edge → c.Iso d → d.Edge := fun f h => by
  use f.tag, fun i t => f.x i <| h.e i t, f.supplies.ext h.ctx.ext, f.addr, h.supp ▸ f.fresh
  simpa [h.map] using f.request
def _root_.Ultrafilter.Series.Chart.Edge.after (f g : c.Edge) : f.addr ≠ g.addr → g.target.Edge :=
  fun h =>
  .mk f.tag _ (f.supplies.ext (c.ctx.att_ext ..)) f.addr
    (fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)) f.request
variable (c)
instance : IsDirectedOrder <| Set.Ici c := ⟨fun ⟨d, hd⟩ ⟨e, he⟩ => by
    have : ∃ k, d ≤ k ∧ _
    apply Relation.church_rosser.infer1 hd he
    rintro c d e hd (h | g)
    use d, .refl,
      .tail
        (.single
          (.iso
            <| .mk _ h.ctx.symm (fun i ω => h.e i |>.symm_apply_eq.mpr h.map.infer2.symm)
                h.supp.symm))
        hd
    rcases hd with h | f
    exact
      ⟨_, .single (.edge _),
        .single
          (.iso
            (⟨_, h.ctx.att.infer2, fun i ω => Prod.ext (h.map ..) rfl,
                (congrArg (Insert.insert g.addr)) h.supp⟩ :
              g.target.Iso (g.transport h).target))⟩
    by_cases h : f.addr = g.addr
    obtain rfl := h.addr_injective
    tauto
    exact
      ⟨_, .single (.edge (g.after f h)),
        .tail (.single (.edge (f.after g h)))
          (.iso ⟨_, c.ctx.att_swap .., fun _ _ => rfl, Finset.insert_comm.infer3⟩)⟩
    let ⟨k, hdk, hek⟩ := this
    use ⟨k, by grind⟩, hdk, hek⟩
instance (W : L.World) : W.charts.NeBot := by
  unfold Ultrafilter.Series.World.charts
  infer_instance
variable {W : L.World}
theorem _root_.LE.le.eventually_ge {c} : W.root ≤ c → ∀ᶠ d in W.charts, c ≤ d := fun hc =>
  Filter.eventually_ge_atTop (.mk c hc : Set.Ici W.root)
variable (W)
theorem _root_.Ultrafilter.Series.World.eventually_root_le : ∀ᶠ c in W.charts, W.root ≤ c :=
  le_rfl.eventually_ge
end
variable {ι u} {L : Ultrafilter.Series u} {X Y Z : TyOn ι} {A : Cone.Env.Each X} {B : Cone.Env.Each
  Y} {C : TyOn ι} [FiniteFamily C] {I J} {W : L.World} {a b s} {x x' : W.Val X} {y : W.Val Y} {κ :
  Type} {k}
section
variable (hx : W.Adm x)
include hx
theorem _root_.Ultrafilter.Series.World.Adm.map (f : ∀ i, X i → Y i) :
    W.Adm fun i w => f i <| x i w :=
  hx.mono fun _ hc => hc.mono (by grind [Ultrafilter.Series.Chart.eval])
theorem _root_.Ultrafilter.Series.World.Adm.pair :
    W.Adm y → W.Adm fun i w => (x i w, y i w) := fun hy =>
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) <| h.2 ω
end
theorem _root_.Ultrafilter.Series.World.adm_pi [Finite κ] {X : κ → TyOn ι}
    {x : W.Val fun i => ∀ j, X j i} : (∀ j, W.Adm fun i w => x i w j) → W.Adm x :=
  fun h =>
  (Filter.eventually_all.mpr h).mono fun _ hc =>
    (Filter.eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω
theorem _root_.Ultrafilter.Series.World.Local.map (hx : W.Local A x) {f : ∀ i, X i → _}
    (hf : ∀ᶠ i in u, (A i).Local (B i) <| f i) : W.Local B fun i w => f i <| x i w :=
  .intro hx.1.map.infer1 <| hx.2.mono fun _ hc => (hc.and hf).mono fun _ h => h.2.comp h.1
theorem _root_.Ultrafilter.Series.World.local_prod :
    W.Local (fun i => (A i).prod (B i)) a ↔
      W.Local A fun i w => a i w |>.1 ∧ W.Local B fun i w => a i w |>.2 := by
  refine ⟨fun h => ⟨h.map <| by simp, h.map <| by simp⟩, fun ⟨.intro hx hx', hy, hy'⟩ => ?_⟩
  use hx.pair hy, (hx'.and hy').mono fun _ hc =>
     (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r, h.2 r⟩
theorem _root_.Ultrafilter.Series.World.local_pi [Finite I] {X : I → TyOn ι}
    {A : ∀ j i, Cone.Env _} {x : W.Val fun i => ∀ j, X ..} :
    W.Local (fun i => Function.Each.envPi fun j => A ..) x ↔
      ∀ j, W.Local (A j) fun i w => x i w j := by
  refine ⟨fun h j => h.map <| .of_forall fun _ _ _ _ r => r j, fun h => ?_⟩
  use Ultrafilter.Series.World.adm_pi (h · |>.1),
    (Filter.eventually_all.mpr (h · |>.2)).mono fun _ hc =>
      (Filter.eventually_all.mpr hc).mono fun _ h _ _ _ r j => h j r
theorem _root_.Ultrafilter.Series.World.local_atom :
    W.Local (fun i => I.atom _) x ↔ W.Typed I x := by
  simp [Ultrafilter.Series.World.Local, Ultrafilter.Series.World.Known,
    Ultrafilter.Series.Ctx.Local, Ultrafilter.Series.Ctx.Typed]
theorem _root_.Ultrafilter.Series.World.Typed.mono : W.Typed I x → I ≤ J → W.Typed J x :=
  fun hx h => .intro hx.1 <| hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h
theorem _root_.Ultrafilter.Series.World.typed_const (W : L.World) I (f : ∀ i, X i) :
    W.Typed I fun i _ => f i :=
  Ultrafilter.Series.World.local_atom.mp
    ⟨.of_forall fun _ => .of_forall fun _ _ => rfl,
      .of_forall fun _ => Ultrafilter.Series.Ctx.local_const ..⟩
section
variable (hx : W.Known k x)
include hx
theorem _root_.Ultrafilter.Series.World.Known.of_factors
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) : W.Known k y := by
  use hx.1.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω), hx.2.mono fun _ hc => ?_
  cases k
  exact (hc.and h).mono fun _ h _ _ e => h.2 _ _ (h.1 e)
  exact hc.mono (h.mono fun _ h => Cone.PriceModel.Body.tap_mono _ _ fun _ _ => h.infer2)
theorem _root_.Ultrafilter.Series.World.Known.congr (h : ∀ᶠ i in u, x i = x' i) :
    W.Known k x' :=
  hx.of_factors (h.mono (by simp_all))
theorem _root_.Ultrafilter.Series.World.Known.map (f : ∀ i, X i → Y i) :
    W.Known k fun i w => f i (x i w) :=
  hx.of_factors (by simp_all)
theorem _root_.Ultrafilter.Series.World.Known.pair :
    W.Known k y → W.Known k fun i w => (x i w, y i w) := by
  intro hy
  use hx.1.pair hy.1, hx.2.and hy.2 |>.mono fun _ hc => ?_
  cases k
  exact (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) <| h.2 r
  exact hc.1.pair hc.2
def _root_.Ultrafilter.Series.World.Known.map₂ (hy : W.Known k y)
    (f : ∀ i, X i → _ → Z i) :=
  hx.pair hy |>.map fun i z => f i z.1 z.2
end
variable [Finite κ] {X₁ : κ → TyOn ι} {x₂ : W.Val fun i => ∀ j, X₁ j i}
theorem _root_.Ultrafilter.Series.World.known_pi :
    W.Known k x₂ ↔ ∀ j, W.Known k fun i w => x₂ i w j := by
  refine ⟨fun h j => h.map fun _ x₂ => x₂ j, fun h => ?_⟩
  use Ultrafilter.Series.World.adm_pi (h · |>.1),
    Filter.eventually_all.mpr (h · |>.2) |>.mono fun _ hc => ?_
  cases k
  exact (Filter.eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r
  let := Fintype.ofFinite κ
  simp [Ultrafilter.Series.Ctx.At, ProbeCalculus.tap_pi, Ultrafilter.Series.Ctx.free_sum]
  assumption
section
theorem _root_.Ultrafilter.Series.World.Known.add [Add.Each X] :
    W.Known k x → W.Known k x' → W.Known k (x + x') := fun hx hx' => hx.map₂ hx' _
theorem _root_.Ultrafilter.Series.World.Known.sub [Sub.Each X] :
    W.Known k x → W.Known k x' → W.Known k (x - x') := fun hx hx' => hx.map₂ hx' _
theorem _root_.Ultrafilter.Series.World.Known.mul [Mul.Each X] :
    W.Known k x → W.Known k x' → W.Known k (x * x') := fun hx hx' => hx.map₂ hx' _
end
variable (W)
theorem _root_.Ultrafilter.Series.World.shiftSeq_zero : W.shiftSeq 0 = W := by
  simp [Ultrafilter.Series.World.shiftSeq]
theorem _root_.Ultrafilter.Series.World.shift_zero : W.shift 0 = W :=
  W.shiftSeq_zero
theorem _root_.Ultrafilter.Series.World.shiftSeq_shiftSeq s t :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s + t) := by
  grind [Ultrafilter.Series.World.shiftSeq]
theorem _root_.Ultrafilter.Series.World.shift_shift a b :
    (W.shift a).shift b = W.shift (a + b) :=
  Ultrafilter.Series.World.shiftSeq_shiftSeq.infer3
variable {c₁ d₁ : L.Chart} {x₁ : ∀ i, c₁.C i → X i} {W}
theorem _root_.Ultrafilter.Series.World.shiftSeq_typed :
    (W.shiftSeq s).Typed I x ↔ W.Typed I x :=
  Iff.rfl
theorem _root_.Ultrafilter.Series.World.shift_typed : (W.shift a).Typed I x ↔ W.Typed I x :=
  Iff.rfl
theorem _root_.Ultrafilter.Series.World.assigns_iff :
    W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  simp only [Ultrafilter.Series.World.Assigns, Ultrafilter.Series.World.Local,
    Ultrafilter.Series.World.Known, Ultrafilter.Series.Ctx.Assigns, Filter.eventually_and,
    and_and_and_comm, and_self]
  rfl
structure _root_.Ultrafilter.Series.Chart.Transition (c d : L.Chart) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : TyOn ι} [FiniteGroups X] P (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i <| f i t) ↔ c.ctx.Supplies P x
theorem _root_.LE.le.transition : c₁ ≤ d₁ → Nonempty (c₁.Transition d₁) := fun h => by
  induction h
  use fun _ => id, by simp, Ultrafilter.Series.Ctx.ext_refl.infer1, by simp
  rename_i h ih
  obtain ⟨g⟩ := ih
  obtain ⟨k⟩ :=
    (by
      rcases h with h | f
      refine ⟨_, h.map, h.ctx.ext, fun _ _ => ⟨fun k => ?_, fun k => k.ext h.ctx.ext⟩⟩
      simpa using k.ext h.ctx.symm.ext
      refine ⟨_, by solve_by_elim, Ultrafilter.Series.Ctx.att_ext .., fun _ _ => .intro ?_ fun k =>
          k.ext (Ultrafilter.Series.Ctx.att_ext ..)⟩
      intro k D _ _ Δ f' he
      have :=
        k
          (by
            use he.local'.mono (fun _ hi => fun _ _ => fun _ e => ⟨hi e.1, e.2⟩)
            filter_upwards [he.more] with i ⟨b, hb⟩
            use b.comap Prod.fst
            simp [Ultrafilter.Series.Chart.Edge.target, hb]
            exact add_right_comm .. :
            f.target.ctx.Ext (Δ.att f.tag.probe fun i d₁ => f.x i <| _) fun i p => (_, p.2))
      exact f.supplies.ext he |>.inc_att .. |>.symm.trans this :
      Nonempty (Ultrafilter.Series.Chart.Transition ..))
  exact ⟨_, fun i ω => by rw [k.map, g.map], g.ext.trans k.ext, by grind [k.supplies, g.supplies]⟩
theorem _root_.Ultrafilter.Series.Chart.Transition.eval_lift
    (g : Ultrafilter.Series.Chart.Transition ..) (x : ∀ i, c₁.C i → X i) :
    d₁.eval (c₁.lift x) = fun i t => x i <| g.f i t := by
  grind [Ultrafilter.Series.Chart.eval, Ultrafilter.Series.Chart.lift, g.map,
    Ultrafilter.Series.Chart.map_sectionMap]
theorem _root_.LE.le.lift_adm (hc : W.root ≤ c₁) (x : ∀ i, c₁.C i → X i) :
    W.Adm <| c₁.lift x := hc.eventually_ge.mono fun d hd => by
      obtain ⟨g⟩ := hd.transition
      simpa [Ultrafilter.Series.Chart.Recovers, g.eval_lift] using .of_forall fun i ω =>
          congrArg.infer1 g.map.infer2
section
variable (hc : W.root ≤ c₁)
include hc
theorem _root_.LE.le.lift_local : (W.ctx c₁).Local A x₁ → W.Local A (c₁.lift x₁) := fun h => by
  use hc.lift_adm.infer1, hc.eventually_ge.mono fun d₁ hd => ?_
  obtain ⟨g⟩ := hd.transition
  exact g.eval_lift.infer1 ▸ h.ext g.ext.shift.infer1
theorem _root_.LE.le.lift_at : (W.ctx c₁).At s x₁ → W.AtSeq s (c₁.lift x₁) := fun h => by
  use hc.lift_adm.infer1, hc.eventually_ge.mono fun d₁ hd => ?_
  obtain ⟨g⟩ := hd.transition
  exact g.eval_lift.infer1 ▸ h.ext g.ext.shift.infer1
end
section
variable [FiniteGroups X] {P}
theorem _root_.Ultrafilter.Series.World.ctx_supplies :
    (W.ctx c₁).Supplies P x₁ ↔ c₁.ctx.Supplies (P.shift (-W.offset)) x₁ := by
  rw [Ultrafilter.Series.Ctx.supplies_shift.symm, Ultrafilter.Series.World.ctx,
    Ultrafilter.Series.Ctx.shift_shift, add_neg_cancel, Ultrafilter.Series.Ctx.shift_zero]
theorem _root_.LE.le.lift_supplies (hc : W.root ≤ c₁) :
    W.Supplies P (c₁.lift x₁) ↔ (W.ctx c₁).Supplies P x₁ := by
  rw [Ultrafilter.Series.World.Supplies, and_iff_right hc.lift_adm.infer1]
  apply Iff.trans.infer1 <| Filter.eventually_const (f := W.charts)
  exact Filter.eventually_congr <| hc.eventually_ge.mono fun d hd => by
    obtain ⟨g⟩ := hd.transition
    simp [g.eval_lift, Ultrafilter.Series.World.ctx_supplies, g.supplies]
end
theorem _root_.Ultrafilter.Series.World.ctx_ofCtx (Γ : L.Ctx C) :
    Γ.ofCtx.ctx Γ.ofCtx.root = Γ :=
  Γ.shift_zero
variable {Γ : L.Ctx C} {x₃ : ∀ i, C i → X i} (W)
theorem _root_.Ultrafilter.Series.World.generic_supplies [FiniteGroups X] {P} :
    Γ.ofCtx.Supplies P (fun i ω => x₃ i (Γ.ofCtx.root.proj.map i ω)) ↔ Γ.Supplies P x₃ := by
  exact
    (le_rfl.lift_supplies (W := Γ.ofCtx) (x₁ := x₃)).trans
      (by rw [Ultrafilter.Series.World.ctx_ofCtx])
theorem _root_.Ultrafilter.Series.World.at_const a (f : ∀ i, X i) : W.At a fun i _ => f i :=
  .intro (.of_forall fun _ => .of_forall fun _ _ => rfl)
    <| .of_forall fun c => by
      change W.ctx.infer1.At.infer1 fun i _ => f i
      simpa [Ultrafilter.Series.Ctx.At] using W.ctx.infer1.free_zero
variable {W}
section
variable (hx : W.Assigns A x)
include hx
theorem _root_.Ultrafilter.Series.World.Assigns.zero : W.At 0 x :=
  Ultrafilter.Series.World.assigns_iff.mp hx
theorem _root_.Ultrafilter.Series.World.Assigns.loc : W.Local A x :=
  Ultrafilter.Series.World.assigns_iff.mp hx
def _root_.Ultrafilter.Series.World.Assigns.typed {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I <| f i) :=
  Ultrafilter.Series.World.local_atom.mp (hx.loc.map (hf.mono fun _ => Cone.Env.local_atom.mpr))
end
theorem _root_.Ultrafilter.Series.World.assigns_atom :
    W.Assigns (fun i => I.atom _) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.local_atom]
theorem _root_.Ultrafilter.Series.World.At.cool :
    W.At a x → (∀ r, r.temp b ≤ Real.temp r a) → W.At b x := fun hx h =>
  .intro hx.1 <| hx.2.mono fun _ hc => hc.cool h
theorem _root_.Ultrafilter.Series.World.At.cool_on :
    W.At a x → W.Typed I x → (∀ r ∈ I, r.temp b ≤ r.temp a) → W.At b x := fun hx hi h =>
  ⟨hx.1, (hx.2.and hi.2).mono fun _ hc => hc.1.cool_typed hc.2 h⟩
def _root_.Ultrafilter.Series.World.Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → _}
    (hf : ∀ᶠ i in u, (A i).Local (B i) <| f i) :=
  Ultrafilter.Series.World.assigns_iff.mpr ⟨hx.loc.map hf, hx.zero.map.infer1⟩
theorem _root_.Ultrafilter.Series.World.assigns_prod :
    W.Assigns (fun i => (A i).prod (B i)) a ↔
      W.Assigns A fun i w => a i w |>.1 ∧ W.Assigns B fun i w => a i w |>.2 := by
  use fun h => ⟨h.map <| by simp, h.map <| by simp⟩
  exact fun ⟨hx, hy⟩ =>
    Ultrafilter.Series.World.assigns_iff.mpr
      ⟨Ultrafilter.Series.World.local_prod.mpr <| .intro hx.loc hy.loc, hx.zero.pair hy.zero⟩
theorem _root_.Ultrafilter.Series.World.assigns_pi [Finite I] {X : I → TyOn ι}
    {A : ∀ j i, Cone.Env _} {x : W.Val fun i => ∀ j, X ..} :
    W.Assigns (fun i => Function.Each.envPi fun j => A ..) x ↔
      ∀ j, W.Assigns (A j) fun i w => x i w j := by
  simp [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.local_pi,
    Ultrafilter.Series.World.known_pi, forall_and]
theorem _root_.Ultrafilter.Series.World.shiftSeq_atSeq :
    (W.shiftSeq I).AtSeq s x ↔ W.AtSeq (s - I) x := by
  simp [Ultrafilter.Series.World.Known, Ultrafilter.Series.World.ctx,
    Ultrafilter.Series.World.shiftSeq, ← Ultrafilter.Series.Ctx.shift_shift,
    Ultrafilter.Series.Ctx.at_shift]
  rfl
theorem _root_.Ultrafilter.Series.World.shift_at : (W.shift b).At a x ↔ W.At (a - b) x :=
  Ultrafilter.Series.World.shiftSeq_atSeq
theorem _root_.Ultrafilter.Series.World.assigns_shift :
    (W.shiftSeq s).Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  simp [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.shiftSeq_atSeq,
    ← Pi.zero_def]
  tauto
theorem _root_.Ultrafilter.Series.World.free_comap {f : ∀ i, Y i → X i} :
    W.Free (fun i => (I i).comap (f i)) y ↔
      W.Adm y ∧ W.Free I fun i w => f i <| y i w := by
  simp only [Ultrafilter.Series.World.Free, Cone.PriceModel.Body.comap_comap]
  use fun h => ⟨h.1, h.1.map.infer1, h.2⟩, fun h => .intro h.1 h.2.2
variable [FiniteGroups X] [FiniteGroups Y] {P Q} (h : W.Supplies P x)
def _root_.Ultrafilter.Series.World.Supplies.congr (he : ∀ᶠ i in u, x i = x' i) :
    W.Supplies P x' :=
  .intro (h.1.mono fun _ hc =>
      (hc.and he).mono
        (by
          simp [Ultrafilter.Series.Chart.eval]
          grind))
    <| h.2.mono fun _ hc D _ _ Δ f e =>
      by
      refine Eq.trans ?_ (hc e)
      exact
        congrArg₂ HSub.hSub
          (congrArg₂ HSub.hSub
            (Eq.price_congr rfl (he.mono (by simp_all [Ultrafilter.Series.Chart.eval]))) rfl)
          rfl
def _root_.Ultrafilter.Series.World.Supplies.neg : W.Supplies P (-x) :=
  ⟨h.1.map _, h.2.mono fun _ hc => hc.neg⟩
def _root_.Ultrafilter.Series.World.Supplies.add (h' : W.Supplies P x') :
    W.Supplies P (x + x') :=
  .intro (h.1.pair h'.1 |>.map fun _ z => z.1 + z.2)
    <| h.2.and h'.2 |>.mono fun _ hc D _ _ Δ f e =>
      Trans.trans (hc.1.ext e).inc_add.infer1 (hc.2.ext e).inc
theorem _root_.Ultrafilter.Series.World.supplies_shift :
    (W.shiftSeq s).Supplies (P.shift s) x ↔ W.Supplies P x := by
  unfold Ultrafilter.Series.World.Supplies
  simp_rw [Ultrafilter.Series.World.ctx, Ultrafilter.Series.World.shiftSeq,
      Ultrafilter.Series.Ctx.shift_shift.infer3.symm, Ultrafilter.Series.Ctx.supplies_shift]
  rfl
theorem _root_.Ultrafilter.Series.World.supplies_tap :
    W.Supplies (Ultrafilter.Series.Raw.tap s) x ↔ W.AtSeq s x := by
  simp [Ultrafilter.Series.World.Supplies, Ultrafilter.Series.World.Known,
    Ultrafilter.Series.Ctx.supplies_tap]
theorem _root_.Ultrafilter.Series.World.supplies_prod :
    W.Supplies (P.prod Q) (fun i w => ((x i) w, y i w)) ↔
      W.Supplies P x ∧ W.Supplies Q y := by
  simp only [Ultrafilter.Series.World.Supplies, and_and_and_comm, Filter.eventually_and.symm]
  refine
    and_congr ⟨fun h => ⟨h.map fun _ => Prod.fst, h.map fun _ => Prod.snd⟩, fun h => h.1.pair h.2⟩
      (Filter.eventually_congr (.of_forall fun c => ?_))
  constructor
  · intro h
    constructor <;> intro D _ _ Δ f e <;> have := h e <;>
      rw [Ultrafilter.Series.Ctx.inc_prod] at this
    swap
    erw [((Ultrafilter.Series.Ctx.inc_swap _ _) _ _) fun i d => c.eval y i _] at this
    all_goals
      exact
        add_eq_zero_iff_of_nonneg (Ultrafilter.Series.Ctx.inc_nonneg _ _ _)
            (Ultrafilter.Series.Ctx.inc_nonneg _ _ _) this |>.1
  intro h D _ _ Δ f e
  erw [Ultrafilter.Series.Ctx.inc_prod, h.1.ext e |>.inc,
    (h.1.ext e).inc_att _ fun i d => c.eval y i _, h.2.ext e |>.inc, add_zero]
def _root_.Ultrafilter.Series.World.Supplies.eval {c} :
    W.root ≤ c → c.Recovers x → (W.ctx c).Supplies P (c.eval x) := fun hc r =>
  hc.lift_supplies.mp (h.congr (r.mono fun _ hi => (funext hi).symm))
attribute [simp] Ultrafilter.Series.Chart.map_sectionMap Ultrafilter.Series.World.shiftSeq_zero
  Ultrafilter.Series.World.shiftSeq_typed Ultrafilter.Series.World.shift_typed
theorem _root_.Ultrafilter.Series.World.supplies_iff :
    W.Supplies P x ↔
      ∃ y, W.Local P.B y ∧ W.Free P.b fun i w => (x i w, y i w) := by
  constructor
  intro h
  let ⟨c, hc, r⟩ := W.eventually_root_le.and h.1 |>.exists
  let := P.shift <| -W.offset

  let ⟨n, hn⟩ := Infinite.exists_notMem_finset <| c.proj.supp.image Function.Address.nonce
  let e := Fintype.equivFin c.proj.supp |>.symm
  let g := Subtype.val ∘ e
  let : L.Tag := .mk X this
  let f : c.Edge := by
    refine
      .mk this _ (Ultrafilter.Series.World.ctx_supplies.mp <| h.eval hc r)
        (Function.Address.fresh n this _ (fun i y => c.eval x i (c.proj.map i (g.extend y 0))) g)
        (hn ∘ Finset.mem_image_of_mem.infer1) ?_
    rw [Function.Address.request]
    congr
    funext
    exact congrArg.infer1 <| c.proj.dep _ fun a ha => by
      rw [← show g (e.symm <| .mk a ha) = a by simp [g]]
      exact Subtype.val_injective.comp e.injective |>.extend_apply ..
  let d := f.target
  have hd : W.root ≤ d := Relation.ReflTransGen.tail hc <| .edge f
  let : ∀ i, d.C i → X i := fun i this => c.eval x i this.1
  let ⟨y, hy, hf⟩ :=
    (by
      let ⟨y, hy, hf⟩ := c.ctx.occurs_att (P.shift (-W.offset)) (c.eval x)
      use y, hy
      rw [Ultrafilter.Series.Ctx.free_shift.symm, Ultrafilter.Series.World.ctx,
        Ultrafilter.Series.Ctx.shift_shift, add_neg_cancel]
      simpa using! hf : W.ctx d |>.Occurs P this)
  use d.lift y, hd.lift_local hy, h.1.pair (hd.lift_adm y), hd.eventually_ge.mono fun z hz => ?_
  obtain ⟨g⟩ := hz.transition
  refine (hf.ext (g.ext.shift W.offset)).congr <| r.mono fun i hi => ?_
  have : d.lift this i = x i := funext hi
  simp
  exact congrArg.infer1 <| funext fun _ => by simp
      [Ultrafilter.Series.Chart.eval, this.symm, Ultrafilter.Series.Chart.lift, ← g.map]
  intro ⟨y, hy, hf⟩
  use hf.1.map fun _ => Prod.fst,
    (hy.2.and hf.2).mono fun _ hc => Ultrafilter.Series.Ctx.Occurs.supplies ⟨_, hc.1, hc.2⟩
theorem _root_.Ultrafilter.Series.World.supplies_pi [Fintype I] {X : I → TyOn ι}
    [∀ j i, Finite <| X j i] [∀ j i, AddCommGroup <| X j i] {P}
    {x : W.Val fun i => ∀ j, X j i} :
    W.Supplies (Ultrafilter.Series.Raw.pi P) x ↔
      ∀ j, W.Supplies (P j) fun i w => x i w j := by
  have aux {b : I → ∀ i, _} {x} :
    W.Free (fun ξ₁ => ∑ j, b j ξ₁) x ↔ W.Adm x ∧ ∀ j, W.Free (b j) x
  simp_all [Ultrafilter.Series.World.Free, Ultrafilter.Series.Ctx.free_sum]
  simp_rw [Ultrafilter.Series.World.supplies_iff]
  constructor
  exact fun ⟨y, hy, hf⟩ j =>
    ⟨_, Ultrafilter.Series.World.local_pi.mp hy j,
      Ultrafilter.Series.World.free_comap.mp <| aux.mp hf |>.2 j⟩
  intro h
  choose y hy hf using h
  have hl := Ultrafilter.Series.World.local_pi.mpr hy
  have := (Ultrafilter.Series.World.adm_pi fun j => (hf j).1.map fun _ => Prod.fst).pair hl.1
  exact
    ⟨_, hl, aux.mpr <| .intro this fun j => Ultrafilter.Series.World.free_comap.mpr ⟨this, hf j⟩⟩
end
section
open Topology
  -- Omitted unused declarations for ShortFLT, adapted from OpenAI.
def _root_.Real.boseCost d s :=
  -Max.max d 0 * Real.log (1 - Real.exp (-s / Max.max d 0))
variable {t s : ℝ}
theorem _root_.LE.le.boseCost_of_nonneg (hd : 0 ≤ t) s :
    t.boseCost s = -t * Real.log (1 - Real.exp (-s / t)) := by grind [Real.boseCost]
theorem _root_.LE.le.boseCost_of_nonpos (hd : t ≤ 0) s : t.boseCost s = 0 := by
  grind [Real.boseCost]
@[simp]
theorem _root_.Beal.boseCost_zero_left s : Real.boseCost 0 s = 0 :=
  le_rfl.boseCost_of_nonpos.infer1
def _root_.LT.lt.bealAux (hd : 0 < t) (hs : 0 < s) :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hs.neg_neg_of_pos hd)
theorem _root_.LT.lt.boseCost_nonneg d : 0 < s → 0 ≤ Real.boseCost d s := fun _ => by
  refine
    mul_nonneg_of_nonpos_of_nonpos (by simp) <|
      Real.log_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) <|
        sub_le_self.infer1 (by positivity)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) le_max_right.infer2
theorem _root_.LE.le.boseCost_scale (ht : 0 ≤ t) d s :
    Real.boseCost (t * d) (t * s) = t * d.boseCost s := by
  grind [mul_max_of_nonneg d 0 ht, Real.boseCost]
theorem _root_.Real.boseCost_tendsto_atTop d : Filter.atTop.Tendsto (Real.boseCost d) (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  simp_all [tendsto_const_nhds.congr, LE.le.boseCost_of_nonpos]
  unfold Real.boseCost
  simpa [hd.le] using
    tendsto_const_nhds (x := 1).sub
          (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.atBot_div_const hd)) |>.log
        (by simp) |>.const_mul
      (-d)
theorem _root_.LE.le.boseCost_sub_nat (hd : 0 ≤ t) (hs : 0 < s) {n : ℕ} (_ : 0 < n) :
    t.boseCost s - t.boseCost (n * s) = t * Real.log (∑ i ∈ n.range, Real.exp (-(i*s) / t)) := by
  rcases hd.eq_or_lt with h | h
  simp [← h]
  have hpow i : _ = Real.exp (-s / t) ^ i
  rw [Real.exp_nat_mul.infer2.symm, mul_div_assoc.infer3.symm, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (h.bealAux hs), neg_div_neg_eq.infer2.symm, neg_sub, neg_sub,
      hpow.infer1.symm,
    hd.boseCost_of_nonneg, hd.boseCost_of_nonneg,
    Real.log_div (sub_pos.mpr (h.bealAux (by positivity))).ne' (sub_pos.mpr (h.bealAux hs))]
  ring
end
variable {I : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (L : Cone.PriceModel) {X : Type}
def _root_.Cone.PriceModel.scl t :=
  if t = 0 then 1 else L.core.onto _ (Real.exp_pos <| -t) |>.choose
theorem _root_.Cone.PriceModel.scl_zero : L.scl 0 = 1 := by simp [Cone.PriceModel.scl]
theorem _root_.Cone.PriceModel.av_scl t : L.av (L.scl t) = Real.exp (-t) := by
  unfold Cone.PriceModel.scl
  split
  simp_all
  grind
theorem _root_.Cone.PriceModel.scl_ne_zero t : L.scl t ≠ 0 :=
  L.av.pos_iff.mp <| L.av_scl t ▸ by positivity
attribute [simp] Cone.PriceModel.scl_zero Cone.PriceModel.av_scl Cone.PriceModel.scl_ne_zero
theorem _root_.Cone.PriceModel.scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by
  simp [L.core.mem_int]
theorem _root_.Cone.PriceModel.shrink {M : Submodule L.int <| X → L.K} {f a b} :
    L.av a ≤ L.av b → b • f ∈ M → a • f ∈ M := fun hab h => by
      by_cases ha : a = 0
      simp_all
      have := Trans.trans (L.av.pos ha) hab
      have : (a / b) • _ ∈ M :=
        M.smul_mem
          ⟨_, by
            change L.av _ ≤ 1
            simp_all [this.div_le_one.mpr]⟩
          h
      grind [smul_smul]
variable (M : Cone.PriceModel.Leg L X) {L}
def _root_.Cone.PriceModel.Leg.Closed :=
  M + M = M
variable {f : X → L.K} {s M} (h : M.Closed)
def _root_.Cone.PriceModel.Leg.Closed.mul_mem (hf : f ∈ M.space) (hg : s ∈ M.space) :=
  (congrArg Cone.PriceModel.Leg.space h).le (Submodule.mul_mem_mul hf hg)
variable (N M)
theorem _root_.Cone.PriceModel.Leg.le_add_left : M ≤ M + N :=
  N.nonneg.le_add_of_nonneg_right
theorem _root_.Membership.mem.le_add_right : N ≤ M + N :=
  M.nonneg.le_add_of_nonneg_left
@[simp]
theorem _root_.Cone.PriceModel.Leg.closed_zero : Cone.PriceModel.Leg.Closed (0 : L.Leg X) :=
  zero_add.infer1
variable {A : I → L.Leg X} {M N}
theorem _root_.Cone.PriceModel.Leg.Closed.add (h : M.Closed) (k : N.Closed) :
    M + N |>.Closed :=
  Trans.trans (add_add_add_comm ..) (h.congrArg₂.infer1 k)
theorem _root_.Cone.PriceModel.Leg.Closed.sum :
    (∀ i ∈ s, A i |>.Closed) → (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction.infer2 (fun _ _ => Cone.PriceModel.Leg.Closed.add) (by simp)
def _root_.Cone.PriceModel.Leg.Closed.sum_le : (∀ i ∈ N, A i ≤ M) → ∑ i ∈ N, A i ≤ M :=
  Finset.sum_induction.infer1 (· ≤ M) (fun _ _ => fun a b => Trans.trans (a.add_le_add b) h.le)
    M.nonneg
theorem _root_.Cone.PriceModel.Leg.const_mem (M : Cone.PriceModel.Leg ..) a :
    L.av a ≤ 1 → (fun _ : X => a) ∈ M.space := fun ha =>
  (mul_one.infer1 : _ = a) ▸ M.space.smul_mem ⟨a, ha⟩ M.one
def _root_.Cone.PriceModel.Leg.Closed.subalgebra : Subalgebra L.int <| X → L.K
    where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2
def _root_.Cone.PriceModel.Leg.Closed.subring : Subring <| X → L.K :=
  h.subalgebra.toSubring
variable [Finite X] {pen : FnR ℕ} (L₁ : Cone.PriceModel) (f₁ : X → L₁.K)
  (hf : ∀ x, L.av (f x) ≤ 1)
theorem _root_.Function.closed_tap (p : X → I) : (L.legTap p).Closed := by
  refine le_antisymm (Submodule.mul_le.mpr fun f hf g hg => ?_)
      Cone.PriceModel.Leg.le_add_left.infer2
  use fun x => L.int.mul_mem (hf.1 x) <| hg.1 x, by have := hf.2; have := hg.2; simp; grind
theorem _root_.Cone.PriceModel.series_one :
    pen 0 = 0 →
      1 ∈
        Submodule.span L₁.int
          (Set.range fun i : Fin (Nat.card X) => L₁.scl (pen i.val) • f₁ ^ i.val) := by
  intro
  cases isEmpty_or_nonempty X
  simpa [Subsingleton.elim (1 : X → L₁.K) 0]
  exact Submodule.subset_span ⟨0, by simp_all⟩
def _root_.Cone.PriceModel.legSeries (pen : FnR ℕ) := if h : pen 0
    = 0 then L₁.legSpan.infer1 (L₁.series_one f₁ h) else 0
theorem _root_.Cone.PriceModel.gen_series_card (h : pen 0 = 0) :
    (Cone.PriceModel.legSeries L₁ f₁ pen).Gen fun i : Fin <| Nat.card X =>
        L₁.scl (pen i.val) • f₁ ^ i.val := by
  simp [Cone.PriceModel.legSeries, h]
  rfl
theorem _root_.Eq.gen_series (hf : (∀ x, L.av (f x) ≤ 1)) (h : s 0 = 0) (hm : Monotone s) :
    (L.legSeries f s).Gen fun i => L.scl (s i) • f ^ i := by
        have H := L.gen_series_card f h
        apply le_antisymm
        · rw [Submodule.span_le, Set.range_subset_iff]
          intro i
          by_cases hi : i < Nat.card X
          · exact H.mem <| .mk i hi
          let := (L.legSeries f s).space
          have hspan :
            (Algebra.adjoin L.int { f }).toSubmodule ≤
              this.comap (LinearMap.mulLeft L.int fun _ => L.scl (s i)) := by
            let := Fintype.ofFinite X
            let a x : L.int := .mk _ <| hf x
            let := ∏ x, (Polynomial.X - Polynomial.C (a x))
            rw [←
              Submodule.span_range_natDegree_eq_adjoin
                (Polynomial.monic_prod_of_monic.infer2 fun x _ => Polynomial.monic_X_sub_C.infer1)
                (funext fun x => by
                  rw [map_prod, Finset.prod_apply]
                  apply Finset.prod_eq_zero <| Finset.mem_univ x
                  simp
                  exact sub_self.infer1 : Polynomial.aeval f this = 0),
              (by simp [this] : this.natDegree = Nat.card X), Submodule.span_le]
            simp only [Finset.coe_image, Finset.coe_range, Set.image_subset_iff]
            intro j hj
            exact L.shrink (by simpa using hm (le_trans (le_of_lt hj) (not_lt.mp hi)))
                (H.mem <| .mk j hj)
          exact hspan <| pow_mem (Algebra.self_mem_adjoin_singleton _ _) _
        exact H ▸ Submodule.span_mono (by grind)
def _root_.Cone.PriceModel.legPower :=
  if ∀ x, L₁.av (f₁ x) ≤ 1 then L₁.legSeries f₁ 0 else 0
def _root_.Cone.PriceModel.Leg.series_zero_pen : L.legSeries f 0 = L.legPower f :=
  ite_eq_left hf |>.symm
def _root_.Cone.PriceModel.Leg.gen_power_card := by
  simpa [Cone.PriceModel.Leg.series_zero_pen hf] using L.gen_series_card f (pen := 0) rfl
def _root_.Cone.PriceModel.Leg.gen_power := by
  simpa [Cone.PriceModel.Leg.series_zero_pen hf] using rfl.gen_series hf (s := 0) monotone_const
def _root_.Cone.PriceModel.Leg.mem_power := by
  simpa using Cone.PriceModel.Leg.gen_power hf |>.mem 1
theorem _root_.Cone.PriceModel.Leg.comap_power {f} [Finite I] (hf : ∀ x, L.av (f x) ≤ 1)
    (p : X → I) : (L.legPower f).comap p = L.legPower (f ∘ p) :=
  ((Cone.PriceModel.Leg.gen_power hf).comap p).unique
    (Cone.PriceModel.Leg.gen_power fun i => hf (p i))
theorem _root_.Cone.PriceModel.closed_power : Cone.PriceModel.legPower L₁ f₁ |>.Closed := by
  by_cases hf : ∀ x, L₁.av (f₁ x) ≤ 1
  have := Cone.PriceModel.Leg.gen_power hf
  exact le_antisymm (this.add this |>.le fun ij => by simpa [pow_add] using this.mem (ij.1
      + ij.2)) Cone.PriceModel.Leg.le_add_left.infer2
  simp [Cone.PriceModel.legPower, hf]
def _root_.Cone.PriceModel.Leg.Closed.power_le (h : M.Closed) (hf : f ∈ M.space) := by
      by_cases hb : ∀ x, L.av (f x) ≤ 1
      exact (Cone.PriceModel.Leg.gen_power hb).le (h.subring.pow_mem hf)
      simp [Cone.PriceModel.legPower, hb]
theorem _root_.LT.lt.wire_power [Cone.Costs] {v : X → I} (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ Real.exp (-s)) a p :
    L.bodyTap a v + (L.legPower f).atSite p |>.FrameLE (L.bodyTap a v)
      (Real.boseCost (Dist.dist a p) s) := by
  have hb x := Trans.trans (hf x) (Real.exp_le_one_iff.mpr (by linarith))
  by_cases h : a = p
  subst p
  simp
  apply LE.le.frameLE_of_le
  rw [Plane.tap_atSite.infer2.symm, Cone.PriceModel.Leg.atSite_add.infer3.symm]
  exact
    Cone.PriceModel.Leg.atSite_mono
      (Trans.trans (le_rfl.add_le_add (v.closed_tap.power_le (by solve_by_elim))) v.closed_tap.le) _
  refine Cone.Costs.wire (Cone.PriceModel.Leg.gen_power_card hb) v ?_ (· * s) ?_ h |>.mono ?_
  exact fun x y e => by simp [hv x y e]
  simpa [← mul_neg, Real.exp_nat_mul] using fun i x => pow_le_pow_left₀ apply_nonneg.infer2 (hf x) _
  simp [Fin.sum_univ_eq_sum_range fun i => Real.exp <| -(i * s) / Dist.dist a p]
  rcases (Nat.card X).eq_zero_or_pos with hn | hn
  simp [hn, hs.boseCost_nonneg]
  simp_all [← dist_nonneg.boseCost_sub_nat, LT.lt.boseCost_nonneg]
theorem _root_.Cone.PriceModel.Body.frameLE_pay_sum S b {f : s → L.Body I} {e : FnR s}
    (h : ∀ i ∈ S, b + f i |>.FrameLE b (e i)) :
    b + ∑ i ∈ S, f i |>.FrameLE b (∑ i ∈ S, e i) := by
  induction S using Finset.induction_on <;>
    simp_all [add_assoc.infer3.symm, le_rfl.frameLE_of_le]
  exact h.1.add_right _ |>.trans ‹_›
theorem _root_.Cone.PriceModel.Body.FrameLE.sandwich {X} {a b c d : L.Body X} {e} :
    b.FrameLE c e → a ≤ b → c ≤ d → a.FrameLE d e := @fun h hab hcd => by
  simpa using (hab.frameLE_of_le.trans h).trans hcd.frameLE_of_le
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι : Type} [Field I] {u : Ultrafilter ι}
noncomputable section
variable {ν X} [Field ι] (T : Gauss.Trial I ν X)
abbrev _root_.Gauss.Trial.gears :=
  Function.famTpi fun s => Plane.atom (T.site s) <| T.coeff s
theorem _root_.Gauss.Trial.gears_unit : ∃ k, ∀ x, T.gears.coeff x k = 1 := by
  choose k hk using T.unit
  use k, by simp_all
variable [Finite X] (R : Cone.Rows X) (r : ℝ) {n} (s : Finset <| Fin n → X)
def _root_.Gauss.Trial.listen :=
  T.tap ⊔ R.backs r
def _root_.Gauss.Trial.listen_sep : T.listen R r |>.Separates := fun _ _ h =>
  T.sep _ _ (h · |>.1)
def _root_.Gauss.Trial.tape :=
  (ExtendedRiemannHypothesis.View.famView _ (T.listen R r)).tmul T.gears
def _root_.Gauss.Trial.batchTape :=
  T.tape R r |>.batch s
theorem _root_.Gauss.Trial.tape_coeff_int x i : (T.tape R r).coeff x i ∈ Gauss.intPoly .. := by
  apply mul_mem.infer1 <| Gauss.intPoly ν I |>.prod_mem fun s _ => T.integral.infer3
  simp
  split <;> simp
variable [Finite ν] (a) (p : Cone.PriceAt ι) (w)
theorem _root_.Gauss.Trial.tape_gen :
    T.body a p w |>.backed R r |>.Gen
      ((ExtendedRiemannHypothesis.View.famView _ (T.listen R r)).tmul
        (T.gears.mapCoeff (a.eval w))) := by
  rw [Cone.PriceModel.Body.backed, Gauss.Trial.body, add_right_comm, ←
    Cone.PriceModel.Body.view_sup]
  exact
    Cone.PriceModel.Body.view_gen.infer3.add
      (by
        refine
          (Cone.PriceModel.Body.gen_sum fun s => T.gen_leg .. |>.atSite _).reindex
            Equiv.refl.infer1 (fun _ _ _ => Iff.rfl) ?_
        simp)
theorem _root_.Gauss.Trial.tape_ord :
    (T.body a p w |>.backed R r).ord =
      a.poly p (T.tape ..).lay (T.tape R r).total w := by
  rw [Cone.Costs.ord_eq (T.tape_gen ..)]
  congr
  ext
  cases nonempty_fintype X
  simp [Cone.Fam.total_apply, Gauss.Trial.tape, apply_ite]
end
noncomputable section
variable {B ν X} [Field B] [Field ι] [NumberField ι] {i : ι →+* I} [Finite ν] [Finite X]
  (T : Gauss.Trial I ν X)
def _root_.Gauss.Trial.stage a R r (p : Cone.PriceAt B) w :=
  (T.body a p w |>.backed R r).ord - r * R.base
variable [Cone.Costs] [Nonempty X] {S : i.System} (hs : S.Core)
theorem _root_.Gauss.Arena.Dominates.price_le {a b} {p q : Cone.PriceAt B}
    (h : a.Dominates p b q) (hp : a.Good p) (hq : b.Good q) w :
    T.price b q w ≤ T.price a p w := by
  let ⟨R, hR⟩ := T.env.rows_exists
  simp [Gauss.Trial.price, hR.symm]
  apply
    le_of_tendsto_of_tendsto' (R.costsTendsto_cost T.body_sep.infer3)
      (R.costsTendsto_cost T.body_sep.infer3)
  intro r
  simp only [T.tape_ord]
  have : (T.tape R r).total ≠ 0
  let ⟨k, hk⟩ := T.gears_unit
  unfold Gauss.Trial.tape
  refine Function.ne_iff.mpr <| .intro (T.listen .. |>.encode Classical.ofNonempty, k) ?_
  rw [Cone.Fam.total_view_tmul_encode.infer1 T.listen_sep.infer2, hk]
  simp
  exact
    sub_le_sub_right
      (h.eval hp _
        fun i => by
          let := Fintype.ofFinite
          rw [Cone.Fam.total_apply]
          exact sum_mem fun _ _ => T.tape_coeff_int ..
        _ _ (hq.generic.av_x w) (this.eval_ne (hq.inj w)))
      _
include hs
def _root_.RingHom.System.Core.price_le w {v t} (s : S.Ω v t) :=
  Gauss.Arena.Dominates.price_le T hs.dom.infer1 hs.cold_good (hs.good s) w
theorem _root_.RingHom.System.Core.bounded_price : S.gaussBounded (T.price S.arena) :=
  fun _ _ w =>
  Function.Bdd.of_interval
    (fun s =>
      le_trans (neg_le_neg (hs.price_le _ w s)) <|
        by
        let p := S.lab s
        let U := T.scale (-1)
        have :
          Cone.PriceModel.Body.Slide (1 / 2) (p.lab.bodyView (T.tap.map id))
            (p.lab.bodyView (T.tap.map ((-1 : ℝ) • ·)))
            (p.lab.bodyView (T.tap.map (0 : Plane)))
        let := T.tap.finite_supp.fintype
        have eq (f : Plane → Plane) :
          T.tap.map f =
            .join fun a : T.tap.supp => .copy (f a.val) fun xc => T.tap.encode xc a := by
          ext a x y
          simp
          have he b : T.tap.encode x b = T.tap.encode y b ↔ T.tap.rel b x y :=
            T.tap.rel_layout_encode.infer3
          grind [T.tap.rel_of_notMem]
        simp [eq, Cone.PriceModel.Body.view_join]
        refine Cone.PriceModel.Body.slide_sum _ fun i _ => ?_
        simpa [Cone.PriceModel.bodyTap, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using
          i.val.slide_tap (1 / 2) (fun xc => T.tap.encode xc i) (-i.val)
        have h : (T.tap.map fun _ => (0 : Plane)) = .copy 0 id
        ext
        use fun h hz => T.sep.infer2 <| by simp_all
        simp_all
        rw [h, ExtendedRiemannHypothesis.View.map_id] at this
        change
          (Cone.PriceModel.Body.Slide _ _) (Cone.PriceModel.bodyView _ U.tap)
            (Cone.PriceModel.bodyTap ..) at this
        have :=
          Cone.Costs.cost_slide T.env this (by norm_num)
            (ExtendedRiemannHypothesis.View.Separates.sep_view T.sep)
            (ExtendedRiemannHypothesis.View.Separates.sep_view U.sep) Plane.sep_tap.infer1
        rw [Cone.Costs.cost_tap_zero] at this
        refine
          (Trans.trans
            (neg_le_neg
              (((Cone.Costs.cost_mono _)
                  (ExtendedRiemannHypothesis.View.Separates.sep_view U.sep))
                (U.body_sep ..) Cone.PriceModel.Body.le_add.infer2))
            (le_trans ?_ <|
              Cone.Costs.cost_mono _ (ExtendedRiemannHypothesis.View.Separates.sep_view T.sep)
                (T.body_sep ..) Cone.PriceModel.Body.le_add.infer2))
        rw [show U.env = T.env from rfl]
        linarith)
    (hs.price_le T w)
end
section
variable {L : Ultrafilter.Series u}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {W : L.World} {X Y Z : TyOn ι} {A : Cone.Env.Each X} {B : Cone.Env.Each Y}
  {C : Cone.Env.Each Z} {D} [FiniteFamily D] {H : TyOn ι} [FiniteFamily H] (Γ : L.Ctx D)
  {Δ : L.Ctx H}
section
structure _root_.Ultrafilter.Series.ProbeRequest (L : u.Series) (X : TyOn ι) where
  Y : ι → Type
  [fin : Finite.Each Y]
  [grp : AddCommGroup.Each Y]
  P : L.Raw Y
  f : ∀ i, X i → Y i
attribute [instance] Ultrafilter.Series.ProbeRequest.fin Ultrafilter.Series.ProbeRequest.grp
def _root_.Function.Each.semantics A (p : L.ProbeRequest X) (W : L.World) x :=
  W.Assigns A x ∧ W.Supplies p.P fun i w => p.f i <| x i w
abbrev _root_.Ultrafilter.Series.ProbeRequest.join (p q : L.ProbeRequest X) :
    L.ProbeRequest X :=
  .mk _ (p.P.prod q.P) fun i x => (p.f.infer1 x, q.f i x)
variable (L₁ : u.Series)
abbrev _root_.Ultrafilter.Series.probeRequestEmpty X : L₁.ProbeRequest X :=
  .mk _ (Ultrafilter.Series.Raw.tap 0) fun _ _ => ()
def _root_.Ultrafilter.Series.Read {X} (A : Cone.Env.Each X) [FiniteFamily X] :=
  ↥(Set.range (A.semantics (L := L₁)))
variable [FiniteFamily X] (R : L.Read A) {S : L.Read A} {p : L.ProbeRequest X}
  {q x}
def _root_.Ultrafilter.Series.World.Sees W (R : L.Read A) x :=
  R.1 W x
def _root_.Ultrafilter.Series.ProbeRequest.readMk (A : Cone.Env.Each X) :
    L.ProbeRequest X → L.Read A := fun p => ⟨_, p, rfl⟩
def _root_.Ultrafilter.Series.Read.rep :=
  R.2.choose
theorem _root_.Ultrafilter.Series.Read.mk_rep : R.rep.readMk A = R :=
  Subtype.ext R.2.choose_spec
@[elab_as_elim, cases_eliminator]
theorem _root_.Ultrafilter.Series.Read.ind {M : _ → Prop} (R : L.Read A) :
    (∀ p, M <| (Ultrafilter.Series.ProbeRequest.readMk A) p) → M R := by
  grind [R.mk_rep]
theorem _root_.Ultrafilter.Series.World.sees_mk :
    W.Sees (p.readMk A) x ↔
      W.Assigns A x ∧ W.Supplies p.P fun i w => p.f i (x i w) :=
  Iff.rfl
variable {R}
attribute [simp] Cone.PriceModel.closed_power Ultrafilter.Series.Read.mk_rep
  Ultrafilter.Series.World.sees_mk
theorem _root_.Ultrafilter.Series.World.Sees.assigns : W.Sees R x → W.Assigns A x := by
  cases R
  simp_all
theorem _root_.Ultrafilter.Series.Read.ext
    (h : ∀ (W : L.World) x, W.Assigns A x → (W.Sees R x ↔ W.Sees S x)) :
    R = S := by
  apply Subtype.ext
  funext W x
  change W.Sees .. = W.Sees ..
  grind [Ultrafilter.Series.World.Sees.assigns]
theorem _root_.Ultrafilter.Series.World.sees_join_rep :
    W.Sees (Ultrafilter.Series.ProbeRequest.readMk A (R.rep.join S.rep)) x ↔
      W.Sees R x ∧ W.Sees S x := by
  conv_rhs => rw [R.mk_rep.symm, S.mk_rep.symm]
  simp only [Ultrafilter.Series.World.sees_mk, Ultrafilter.Series.World.supplies_prod]
  tauto
theorem _root_.Ultrafilter.Series.World.sees_empty :
    W.Sees
        (Ultrafilter.Series.ProbeRequest.readMk A Ultrafilter.Series.probeRequestEmpty.infer2) x ↔
      W.Assigns A x := by
  rw [Ultrafilter.Series.World.sees_mk,
    and_iff_left
      ⟨.of_forall fun _ => .of_forall fun _ _ => rfl,
        .of_forall fun _ => Ultrafilter.Series.Ctx.supplies_const ..⟩]
instance : SemilatticeSup (L.Read A)
    where
  le R S := ∀ (W : L.World) (x : W.Val X), W.Sees S x → W.Sees R x
  le_refl _ _ _ := id
  le_trans _ _ _ h k W x e := h W x (k W x e)
  le_antisymm _ _ h k := Ultrafilter.Series.Read.ext fun W x _ => ⟨k W x, h W x⟩
  sup R S := Ultrafilter.Series.ProbeRequest.readMk A (R.rep.join S.rep)
  le_sup_left _ _ _ _ hx := Ultrafilter.Series.World.sees_join_rep.mp hx |>.1
  le_sup_right _ _ _ _ hx := Ultrafilter.Series.World.sees_join_rep.mp hx |>.2
  sup_le _ _ _ h k _ _ hx := Ultrafilter.Series.World.sees_join_rep.mpr ⟨h _ _ hx, k _ _ hx⟩
instance : OrderBot (L.Read A) where
  bot := Ultrafilter.Series.ProbeRequest.readMk A (L.probeRequestEmpty X)
  bot_le _ _ _ hx := Ultrafilter.Series.World.sees_empty.mpr hx.assigns
theorem _root_.Ultrafilter.Series.Read.le_iff :
    R ≤ S ↔ ∀ (W : L.World) x, W.Sees S x → W.Sees R x :=
  Iff.rfl
def _root_.Ultrafilter.Series.World.Sees.mono (h : W.Sees S x) (e : R ≤ S) := e W x h
@[simp]
theorem _root_.Ultrafilter.Series.World.sees_bot :
    W.Sees (⊥ : L.Read A) x ↔ W.Assigns A x :=
  Ultrafilter.Series.World.sees_empty
@[simp]
theorem _root_.Ultrafilter.Series.World.sees_sup :
    W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  Ultrafilter.Series.World.sees_join_rep
theorem _root_.Ultrafilter.Series.World.sees_finset_sup {κ} {d : Finset κ}
    {R : κ → L.Read A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  induction d using Finset.induction
  simp
  simp_all [and_left_comm]
theorem _root_.Ultrafilter.Series.Read.mk_empty :
    Ultrafilter.Series.ProbeRequest.readMk A (L.probeRequestEmpty X) = ⊥ :=
  rfl
theorem _root_.Ultrafilter.Series.Read.mk_join :
    Ultrafilter.Series.ProbeRequest.readMk A (p.join q) = p.readMk A ⊔ q.readMk A :=
        Ultrafilter.Series.Read.ext <| by simp_all [Ultrafilter.Series.World.supplies_prod]
end
section
variable (p : Ultrafilter.Series.ProbeRequest ..) (x : ∀ i, D i → X i)
abbrev _root_.Ultrafilter.Series.Ctx.request :=
  Γ.att p.P fun i z => p.f i <| x i z
abbrev _root_.Ultrafilter.Series.Ctx.charge :=
  Γ.inc p.P fun i z => p.f i <| x i z
abbrev _root_.Ultrafilter.Series.Ctx.Fills :=
  Γ.Supplies p.P fun i z => p.f i <| x i z
end
variable {p q}
theorem _root_.Ultrafilter.Series.Ctx.request_ext p (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.request p x) fun _ => Prod.fst :=
  Ultrafilter.Series.Ctx.att_ext ..
variable [FiniteFamily X] {R S : L.Read A} {R' S' Γ} {d e : u.Asymptotic} {x}
  (hx : Γ.Assigns A x) (L₁ : u.Series) (A₁ : Cone.Env.Each X)
def _root_.Ultrafilter.Series.Ctx.eval (Γ : L.Ctx D) (R : L.Read A) x :=
  Γ.charge R.rep x
theorem _root_.Ultrafilter.Series.Read.mk_le_iff :
    p.readMk A ≤ q.readMk A ↔
      ∀ D [Finite.Each D] [Nonempty.Each D] (Γ : L.Ctx D) x,
        Γ.Assigns A x → Γ.Fills q x → Γ.Fills p x := by
  constructor
  intro h D _ _ Γ x hx hq
  exact
    Ultrafilter.Series.World.generic_supplies.mp
      (h.infer2
          ⟨(Ultrafilter.Series.World.assigns_iff.mpr
                (.intro (le_rfl.lift_local hx.1)
                  <| le_rfl.lift_at <| by
                    rw [Ultrafilter.Series.World.ctx_ofCtx]
                    exact hx.2) :
              Γ.ofCtx.Assigns.infer2),
            Ultrafilter.Series.World.generic_supplies.mpr hq⟩).2
  intro h W x ⟨hx, hq⟩
  exact
    ⟨hx, hx.1.map p.f, Filter.Eventually.mono (hx.2.and hq.2) fun _ hc => h _ _ _ hc.1 hc.2⟩
def _root_.Ultrafilter.Series.Ctx.Assigns.charge_le_add :
    Γ.Assigns A x →
      (∀ D [Finite.Each D] [Nonempty.Each D] (Γ : L.Ctx D) x,
          Γ.Assigns A x → Γ.Fills q x → Γ.charge p x ≤ d) →
        Γ.charge p x ≤ Γ.charge q x + d := fun hx h => by
          apply
            le_trans _
              (le_rfl.add_le_add ((h.infer1 _ _) (hx.ext Γ.request_ext.infer2)
                  Γ.occurs_att.infer2.supplies))
          simpa only [(Ultrafilter.Series.Ctx.inc_swap _ _) _ _ fun i z => p.f ..] using
              le_add_of_nonneg_right (Ultrafilter.Series.Ctx.inc_nonneg _ _ _)
def _root_.Ultrafilter.Series.Ctx.Assigns.charge_mono (h : p.readMk A ≤ q.readMk A) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero <| Γ.charge q x]
  exact
    Ultrafilter.Series.Ctx.Assigns.charge_le_add hx fun _ _ _ _ _ hy k =>
      Ultrafilter.Series.Read.mk_le_iff.mp h _ _ _ hy k |>.inc.le
def _root_.Ultrafilter.Series.Ctx.Assigns.eval_mk p :
    Γ.eval (p.readMk A) x = Γ.charge p x :=
  le_antisymm (hx.charge_mono Ultrafilter.Series.Read.mk_rep.infer1.le)
    (hx.charge_mono Ultrafilter.Series.Read.mk_rep.infer1.ge)
def _root_.LE.le.eval_mono (h : R ≤ S) : Γ.eval R x ≤ Γ.eval S x := hx.charge_mono <| by simpa
def _root_.Ultrafilter.Series.Ctx.Assigns.eval_bot : (Γ.eval (⊥ : L.Read A) <| x) = 0 := by
  simpa [Ultrafilter.Series.Read.mk_empty.symm, hx.eval_mk] using
      Ultrafilter.Series.Ctx.supplies_const .. |>.inc
def _root_.Ultrafilter.Series.Ctx.Assigns.eval_mk_sup p S :
    Γ.eval (p.readMk A ⊔ S) x =
      Γ.charge p x + (Γ.request p x).eval S fun i z => x i z.1 := by
  cases S
  simpa [Ultrafilter.Series.Read.mk_join.symm, hx.eval_mk,
    Ultrafilter.Series.Ctx.Assigns.eval_mk
        (hx.ext Γ.request_ext.infer2)] using Ultrafilter.Series.Ctx.inc_prod ..
theorem _root_.Ultrafilter.Series.Ctx.Assigns.ctxEval_sup (hx : Γ.Assigns A x) (R : L.Read A)
    S :
    Γ.eval (R ⊔ S) x = Γ.eval R x + (Γ.request R.rep x).eval S fun i z => x i z.1 := by
  simpa [Ultrafilter.Series.Ctx.eval] using hx.eval_mk_sup R.rep S
theorem _root_.Ultrafilter.Series.Read.le_of_eval
    (h :
      ∀ D [Finite.Each D] [Nonempty.Each D] (Γ : L.Ctx D) x,
        Γ.Assigns A x → Γ.eval S x = 0 → Γ.eval R x ≤ 0) :
    R ≤ S := by
  rw [R.mk_rep.symm, S.mk_rep.symm, Ultrafilter.Series.Read.mk_le_iff]
  intro D _ _ Γ x hx k D' _ _ Δ f e
  exact le_antisymm (h _ _ _ (hx.ext e) (k e)) (Ultrafilter.Series.Ctx.inc_nonneg _ _ _)
theorem _root_.Ultrafilter.Series.Ctx.Iso.eval (h : Γ.Iso Δ p) (R : L.Read A) x :
    Δ.eval R (fun i z => x i <| p i z) = Γ.eval R x :=
  h.inc R.rep.P fun i z => R.rep.f ..
@[simps]
def _root_.Ultrafilter.Series.ctxBase (L : u.Series) (A : Cone.Env.Each X) : L.Ctx X
    := ⟨A,
      fun i => Cone.PriceModel.bodyTap.infer1 0 id,
      Filter.Eventually.of_forall fun _ => Plane.sep_tap.infer1⟩
theorem _root_.Ultrafilter.Series.Ctx.price_base : (L₁.ctxBase A₁ |>.price) = 0 := by
  simp [Ultrafilter.Series.Ctx.price, Cone.Costs.cost_tap_zero, Ultrafilter.Asymptotic.mk_const]
theorem _root_.Ultrafilter.Series.assigns_base : (L₁.ctxBase A₁).Assigns A₁ fun _ => id :=
  ⟨Filter.Eventually.of_forall fun _ _ _ _ h => h, Ultrafilter.Series.Ctx.at_body (by simp)⟩
def _root_.Ultrafilter.Series.Read.cost (R : L.Read A) :=
  (L.ctxBase A).eval R fun _ => id
variable (R S d)
def _root_.Ultrafilter.Series.Read.UB :=
  ∀ ⦃D⦄ [Finite.Each D] [Nonempty.Each D] ⦃Γ : L.Ctx D⦄ ⦃x⦄,
    Γ.Assigns A x → Γ.eval R x ≤ Γ.eval S x + d
def _root_.Ultrafilter.Series.Read.Bound :=
  ∀ T, (R ⊔ T).cost ≤ (S ⊔ T).cost + d
@[simp]
theorem _root_.Ultrafilter.Series.Read.cost_bot : (⊥ : Ultrafilter.Series.Read L A).cost = 0 :=
  Ultrafilter.Series.Ctx.Assigns.eval_bot Ultrafilter.Series.assigns_base.infer2
variable {R S d}
theorem _root_.LE.le.cost_mono : R ≤ S → R.cost ≤ S.cost :=
  LE.le.eval_mono (Ultrafilter.Series.assigns_base ..)
theorem _root_.Ultrafilter.Series.Read.cost_nonneg (R : L.Read A) : 0 ≤ R.cost :=
  Ultrafilter.Series.Ctx.inc_nonneg.infer1 _ _
theorem _root_.Ultrafilter.Series.Read.le_iff_ub_zero : R ≤ S ↔ R.UB S 0 := by
  refine ⟨fun h _ _ _ _ _ hx => by simpa using h.eval_mono hx, ?_⟩
  exact fun h =>
    Ultrafilter.Series.Read.le_of_eval fun _ _ _ _ _ hx k => by simpa [k] using h hx
theorem _root_.Ultrafilter.Series.Read.UB.cost : R.UB S d → R.cost ≤ S.cost + d :=
  fun h => h (Ultrafilter.Series.assigns_base ..)
theorem _root_.Ultrafilter.Series.Read.ub_refl (R : L.Read A) : R.UB R 0 :=
  Ultrafilter.Series.Read.le_iff_ub_zero.mp le_rfl
section
variable (h : R.UB S d)
include h
theorem _root_.Ultrafilter.Series.Read.UB.trans : S.UB R' e → R.UB R' (d + e) :=
    fun k D _ _ Γ x hx => by grind [Trans.trans (h hx) (add_le_add (k hx) le_rfl)]
def _root_.Ultrafilter.Series.Read.UB.mono (hr : R' ≤ R) (hs : S ≤ S') := by
  simpa using
  (Ultrafilter.Series.Read.le_iff_ub_zero.mp hr).trans
    (h.trans (Ultrafilter.Series.Read.le_iff_ub_zero.mp hs))
theorem _root_.Ultrafilter.Series.Read.UB.weaken : d ≤ e → R.UB S e :=
    fun hd _ _ _ _ _ hx => Trans.trans (h hx) (le_rfl.add_le_add hd)
theorem _root_.Ultrafilter.Series.Read.UB.sup_left T : T ⊔ R |>.UB (T ⊔ S) d :=
    fun D _ _ Γ x hx => by simp [hx.ctxEval_sup, add_assoc, h (hx.ext Γ.request_ext.infer2)]
theorem _root_.Ultrafilter.Series.Read.UB.sup_right T : R ⊔ T |>.UB (S ⊔ T) d := by
  grind [sup_comm, h.sup_left]
theorem _root_.Ultrafilter.Series.Read.UB.sup (k : R'.UB S' e) :
    R ⊔ R' |>.UB (S ⊔ S') (d + e) :=
  (h.sup_right.infer1).trans k.sup_left.infer1
end
theorem _root_.Ultrafilter.Series.Read.ub_of_approx
    (h : ∀ ε, 0 < ε → R.UB S (d + u.asymptoticConst ε)) : R.UB S d := by
  refine fun D _ _ Γ x hx => Ultrafilter.Asymptotic.le_of_forall_le_add_const fun _ => ?_
  rw [add_assoc]
  tauto
theorem _root_.Ultrafilter.Series.Read.ub_finset_sup {d : Finset p} {R : p → L.Read A}
    (h : ∀ j ∈ d, (R j).UB (R' j) <| q j) : d.sup R |>.UB (d.sup R') <| d.sum q := by
  induction d using Finset.induction
  exact Ultrafilter.Series.Read.ub_refl.infer1
  rename_i j _ hj ih
  grind [h.infer2.sup]
theorem _root_.Ultrafilter.Series.Read.UB.bound : R.UB S d → R.Bound S d := fun h =>
  (h.sup_right · |>.cost)
section
variable (h : R.Bound S d)
include h
theorem _root_.Ultrafilter.Series.Read.Bound.trans : S.Bound R' e → R.Bound R' (d + e) :=
    fun k U => by grind [Trans.trans (h U) (add_le_add k.infer1 le_rfl)]
def _root_.Ultrafilter.Series.Read.Bound.mono (hr : R' ≤ R) (hs : S ≤ S') := by
  simpa using
  (Ultrafilter.Series.Read.le_iff_ub_zero.mp hr).bound.trans
    (h.trans (Ultrafilter.Series.Read.le_iff_ub_zero.mp hs).bound)
theorem _root_.Ultrafilter.Series.Read.Bound.weaken : d ≤ e → R.Bound S e := fun hd T =>
  Trans.trans (h T) (le_rfl.add_le_add hd)
theorem _root_.Ultrafilter.Series.Read.Bound.sup_right T : R ⊔ T |>.Bound (S ⊔ T) d := fun _ => by
  simp [sup_assoc]
  tauto
theorem _root_.Ultrafilter.Series.Read.Bound.sup_left T : T ⊔ R |>.Bound (T ⊔ S) d := by
  grind [sup_comm, h.sup_right]
end
theorem _root_.Ultrafilter.Series.Read.bound_finset_sup {d : Finset p} {R : p → L.Read A}
    {S} (h : ∀ j ∈ d, (R j).Bound (S j) <| q j) :
    d.sup R |>.Bound (d.sup S) <| d.sum q := by
  induction d using Finset.induction
  exact (Ultrafilter.Series.Read.le_iff_ub_zero.mp le_rfl).bound
  rename_i j _ hj ih
  grind [h.infer2.sup_right.infer1.trans ih.infer1.sup_left.infer1]
abbrev _root_.Ultrafilter.Series.ProbeRequest.comap :
    L.ProbeRequest X → (∀ i, Y i → X i) → L.ProbeRequest Y := fun p f =>
  .mk _ p.P fun i y => p.f i <| f i y
variable [FiniteFamily Y]
def _root_.Ultrafilter.Series.Read.comap (R : L.Read A) f :=
  Ultrafilter.Series.ProbeRequest.readMk B <| R.rep.comap f
theorem _root_.Filter.Eventually.sees_comap (hf : ∀ᶠ i in u, (A i).Local (B i) <| p i)
    {T : L.Read B} :
    W.Sees (T.comap p : L.Read A) q ↔
      W.Assigns A q ∧ W.Sees T fun i w => p i (q i w) := and_congr_right fun hx => by
        conv_rhs => rw [T.mk_rep.symm]
        rw [Ultrafilter.Series.World.sees_mk, and_iff_right <| hx.map hf]
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_comap (hx : Γ.Assigns A x) (S : L.Read B)
    f : Γ.eval (S.comap f : L.Read A) x = Γ.eval S fun i z => f i (x i z) :=
  hx.eval_mk.infer1
section
variable {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf
theorem _root_.Filter.Eventually.comap_mk p :
    (Ultrafilter.Series.ProbeRequest.readMk A p |>.comap f : L.Read B) =
      Ultrafilter.Series.ProbeRequest.readMk B (p.comap f) := Ultrafilter.Series.Read.ext
          <| by simp_all [hf.sees_comap, Ultrafilter.Series.World.Assigns.map _ hf]
theorem _root_.Filter.Eventually.comap_bot :
    ((⊥ : Ultrafilter.Series.Read L A).comap f : L.Read B) = ⊥ := Ultrafilter.Series.Read.ext
        <| by simp_all [hf.sees_comap, Ultrafilter.Series.World.Assigns.map _ hf]
theorem _root_.Filter.Eventually.comap_sup (R : L.Read A) S :
    (R ⊔ S |>.comap f : L.Read B) = R.comap f ⊔ S.comap f := Ultrafilter.Series.Read.ext
        <| by simp_all [hf.sees_comap]
theorem _root_.Filter.Eventually.readComap_comap [FiniteFamily Z] {g}
    (hg : ∀ᶠ i in u, (C i).Local (B i) <| g i) (R : L.Read A) :
    ((R.comap f : Ultrafilter.Series.Read L B).comap g : L.Read C) =
      R.comap fun i z => f i <| g i z :=
  hg.comap_mk.infer1
theorem _root_.LE.le.readComap_mono : R ≤ S → (R.comap f : L.Read B) ≤ S.comap f :=
    fun h => sup_eq_right.mp <| by grind [hf.comap_sup, sup_eq_right.mpr h]
theorem _root_.Ultrafilter.Series.Read.UB.comap :
    R.UB S d → (R.comap f : Ultrafilter.Series.Read L B).UB (S.comap f) d := by
  intro h D _ _ Γ x hx
  simpa [hx.eval_comap] using! h ⟨(hx.1.and hf).mono fun _ h => h.2.comp h.1, hx.2.map f⟩
end
theorem _root_.Filter.Eventually.cost_comap {f : ∀ i, _}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) <| f i) (R : L.Read A) :
    (R.comap (f ·) : Ultrafilter.Series.Read L B).cost = R.cost := by
  rw [Ultrafilter.Series.Read.cost,
    Ultrafilter.Series.Ctx.Assigns.eval_comap Ultrafilter.Series.assigns_base.infer2]
  exact (by
          use hf, Filter.Eventually.of_forall fun i => ?_
          simp
          apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono
          simp
          tauto : Ultrafilter.Series.ctxBase.infer2 |>.Iso ..).inc R.rep.P R.rep.f
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {X Y : TyOn ι} {A : Cone.Env.Each X} {B : Cone.Env.Each Y} {D} [FiniteFamily D] {H}
  [FiniteFamily H] {Γ : L.Ctx D} {Δ : L.Ctx H}
abbrev _root_.ProbeCalculus.grid (x : ∀ i, D i → X i) (y : ∀ i, H i → Y i) i (z : _ × _) :=
  (x i z.1, y i z.2)
theorem _root_.Ultrafilter.Series.Ctx.Assigns.prod {x y} :
    Γ.Assigns A x →
      Δ.Assigns B y →
        (Γ.prod Δ).Assigns (fun i => (A i).prod (B i)) (ProbeCalculus.grid x y) := by
  refine fun hx hy => .intro ?_ <| (hx.2.ext Γ.prod_ext_left.infer1).pair (hy.2.ext
      <| Γ.prod_ext_right Δ)
  filter_upwards [hx.1, hy.1] with i hx hy
  exact fun _ _ _ h => ⟨hx h.1, hy h.2⟩
variable [FiniteFamily X] (S₁ : L.Read A) {S d e x} [FiniteFamily Y] {y}
  (B₁ : Cone.Env.Each Y)
abbrev _root_.Ultrafilter.Series.Read.left (R : L.Read A) : L.Read fun i => (A i).prod (B₁ i) :=
    R.comap fun _ => Prod.fst
abbrev _root_.Ultrafilter.Series.Read.right (A : Cone.Env.Each X) :
    L.Read B → L.Read fun i => (A i).prod (B i) := fun S => S.comap fun _ => Prod.snd
section
variable (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
include hx hy
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_left (S : L.Read A) :
    (Γ.prod Δ).eval (S.left B) (ProbeCalculus.grid x y) = Γ.eval S x := by
  rw [Ultrafilter.Series.Ctx.Assigns.eval_comap <| hx.prod hy]
  exact Ultrafilter.Series.Ctx.inc_prod_left _ _ _ fun i z => S.rep.f.infer2
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_sup_right T
    (R : L.Read fun i => (A i).prod (B i)) :
    (Γ.prod Δ).eval (T.right A ⊔ R) (ProbeCalculus.grid x y) =
      Δ.eval T y +
        (Γ.prod (Δ.request T.rep y)).eval R (ProbeCalculus.grid x fun i z => y i z.1) := by
  rw [Ultrafilter.Series.Read.right, Ultrafilter.Series.Read.comap,
    Ultrafilter.Series.Ctx.Assigns.eval_mk_sup <| hx.prod hy]
  let r i z := T.rep.f i <| y i z
  exact
    congrArg₂ _ (Ultrafilter.Series.Ctx.inc_prod_right _ _ _ r) <|
      ((.mk (Filter.Eventually.of_forall fun _ _ _ _ => and_assoc)
              <| Filter.Eventually.of_forall fun _ => by
                simp
                abel) :
            Ultrafilter.Series.Ctx.Iso.infer2 fun _ => Equiv.prodAssoc.infer3).eval
        R (ProbeCalculus.grid x fun i z => y i z.1)
end
theorem _root_.Ultrafilter.Series.Read.cost_on_prod (R : L.Read fun i => (A i).prod (B i)) :
    R.cost =
      ((L.ctxBase A).prod (L.ctxBase B)).eval R
        (ProbeCalculus.grid (fun _ => id) fun _ => id) := by
  rw [Ultrafilter.Series.Read.cost]
  congr
  exact Ultrafilter.Series.Ctx.ext rfl <| funext fun _ => by
    simp [← Cone.PriceModel.Body.tap_pair]
    rfl
theorem _root_.Ultrafilter.Series.Read.cost_prod (S : L.Read B) :
    (S₁.left B ⊔ S.right A).cost = S₁.cost + S.cost := by
  have hx := L.assigns_base A
  have := L.assigns_base B
  rw [Ultrafilter.Series.Read.cost_on_prod, sup_comm, hx.eval_sup_right this,
    hx.eval_left (this.ext (Ultrafilter.Series.ctxBase.infer2 |>.request_ext ..)), add_comm]
  rfl
theorem _root_.Ultrafilter.Series.Read.cost_left (R : L.Read A) :
    (R.left B₁).cost = R.cost := by
  rw [Ultrafilter.Series.Read.cost_on_prod,
    Ultrafilter.Series.Ctx.Assigns.eval_left Ultrafilter.Series.assigns_base.infer2
      Ultrafilter.Series.assigns_base.infer2];
  rfl
variable {κ} [Fintype κ] {X₁ : κ → TyOn ι} [∀ j, ∀ i, Finite (X₁ j i)]
  [∀ j, ∀ i, Nonempty (X₁ j i)] {A₁ : ∀ j, ∀ i, Cone.Env (X₁ j i)} (R₁ : ∀ j, L.Read <| A₁ j)
abbrev _root_.Ultrafilter.Series.ProbeRequest.pi (p : ∀ j, L.ProbeRequest <| X₁ j) :
    L.ProbeRequest fun i => ∀ j, X₁ j i :=
  .mk _ (Ultrafilter.Series.Raw.pi (p · |>.P)) fun i x j => p j |>.f i <| x j
theorem _root_.Ultrafilter.Series.Read.sup_pi :
    (Finset.univ.sup fun j => R₁ j |>.comap fun _ x => x j :
        L.Read fun i => Function.Each.envPi fun j => A₁ ..) =
      Ultrafilter.Series.ProbeRequest.readMk.infer1
        (Ultrafilter.Series.ProbeRequest.pi (R₁ · |>.rep)) :=
            Ultrafilter.Series.Read.ext fun W x hx => by
            simp [Ultrafilter.Series.World.sees_finset_sup, hx,
                Ultrafilter.Series.World.supplies_pi]
            exact forall_congr' fun j => by
              rw [Filter.Eventually.sees_comap, and_iff_right hx]
              conv_lhs => rw [← Ultrafilter.Series.Read.mk_rep <| R₁ j]
              rw [Ultrafilter.Series.World.sees_mk,
                and_iff_right <| Ultrafilter.Series.World.assigns_pi.mp hx j]
              exact Filter.Eventually.of_forall fun _ _ _ _ h => h j
theorem _root_.Ultrafilter.Series.Read.cost_pi :
    (Finset.univ.sup fun j => R₁ j |>.comap fun _ x => x j :
          Ultrafilter.Series.Read L fun i => Function.Each.envPi fun j => A₁ ..).cost =
      ∑ j, (R₁ j).cost := by
  rw [Ultrafilter.Series.Read.sup_pi, Ultrafilter.Series.Read.cost,
    Ultrafilter.Series.Ctx.Assigns.eval_mk Ultrafilter.Series.assigns_base.infer2]
  simp only [Ultrafilter.Series.Read.cost, Ultrafilter.Series.Ctx.eval,
    Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.price_base,
    sub_zero]
  rw [←
    ((.mk (Filter.Eventually.of_forall fun _ _ _ _ => forall_and)
          <| Filter.Eventually.of_forall fun _ =>
            by
            simp [Finset.sum_add_distrib, ProbeCalculus.tap_pi]
            rfl) :
        L.ctxBase (fun i => Function.Each.envPi fun j => A₁ j i) |>.att
            (Ultrafilter.Series.Raw.pi (R₁ · |>.rep.P)) _ |>.Iso
          (Ultrafilter.Series.Ctx.pi fun j => L.ctxBase.infer1 |>.att ..) fun _ =>
          Equiv.arrowProdEquivProdArrow.infer3).price,
    Ultrafilter.Series.Ctx.price_pi, Ultrafilter.Series.Raw.seed_price_pi, Finset.sum_sub_distrib]
  rfl
section
variable {R T S₁} (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
include hx hy
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_unlock (U : Ultrafilter.Series.Read ..) (hs :
    S₁.left B ≤ R ⊔ U.right A) : Γ.eval S₁ x ≤ (Γ.prod Δ).eval R (ProbeCalculus.grid x y) := by
  obtain ⟨t, ht, h⟩ :=
    ((Filter.eventually_ge_atTop 0).and
        (Δ.supplies_shift_up U.rep.P fun i z => U.rep.f ..)).exists
  let Δ' := Δ.shift fun xc => Real.coneUp (t xc)
  have hy' : Δ'.Assigns .. :=
    .intro hy.1
      <| Ultrafilter.Series.Ctx.at_shift.mpr (hy.2.cool (Filter.Eventually.of_forall (by simpa)))
  have := Γ.prod Δ' |>.request_ext R.rep (ProbeCalculus.grid x y)
  rw [← hx.eval_left hy']
  apply (hs.eval_mono (hx.prod hy')).trans
  rw [Ultrafilter.Series.Ctx.Assigns.ctxEval_sup <| hx.prod hy',
    Ultrafilter.Series.Ctx.Assigns.eval_comap <| hx.prod hy' |>.ext this]
  exact
    Trans.trans (add_eq_left.mpr ((h.ext Γ.prod_ext_right.infer1).ext this).inc)
      (((Ultrafilter.Series.Ctx.inc_prod_shift_le _ _) _ _) ht)
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_decouple (ht : T.right A ≤ R)
    (U : Ultrafilter.Series.Read ..) (hs : S₁.left B ≤ R ⊔ U.right A) : Γ.eval S₁ x + Δ.eval T y ≤
        (Γ.prod Δ).eval R (ProbeCalculus.grid x y) := by
  rw [← sup_eq_right.mpr ht, hx.eval_sup_right hy, add_comm]
  exact le_rfl.add_le_add (hx.eval_unlock (hy.ext Δ.request_ext.infer2) U hs)
theorem _root_.LE.le.eval_decouple' (hs : S₁.left B ≤ R) (U : Ultrafilter.Series.Read ..) (ht :
    T.right A ≤ R ⊔ U.left B) : Γ.eval S₁ x + Δ.eval T y ≤ (Γ.prod Δ).eval R
    (ProbeCalculus.grid x y) := by
  let f i := Prod.swap (α := Y i) (β := X i)
  have hf : ∀ᶠ i in u, (B.infer1.prod _).Local (A.infer1.prod _) (f i) :=
    Filter.Eventually.of_forall fun _ _ _ _ h => .intro h.2 h.1
  rw [add_comm]
  refine
    (by rw [Ultrafilter.Series.Ctx.Assigns.eval_comap <| hy.prod hx]
        exact (Γ.iso_swap Δ).eval R (ProbeCalculus.grid x y) :
        (Δ.prod Γ).eval (R.comap f) _ = Γ.prod.infer1.eval ..) ▸
      Ultrafilter.Series.Ctx.Assigns.eval_decouple hy hx ?_ U ?_
  have := hs.readComap_mono hf
  rwa [Filter.Eventually.readComap_comap (by simp) hf] at this
  have := ht.readComap_mono hf
  rwa [hf.comap_sup, Filter.Eventually.readComap_comap (by simp) hf,
    Filter.Eventually.readComap_comap (by simp) hf] at this
end
variable {R}
theorem _root_.LE.le.cost_decouple {S T : Ultrafilter.Series.Read ..} (ht : T.right A ≤ R)
    (D : L.Read B) : S.left B ≤ R ⊔ D.right A → S.cost + T.cost ≤ R.cost := by
  exact
    R.cost_on_prod ▸
      Ultrafilter.Series.Ctx.Assigns.eval_decouple Ultrafilter.Series.assigns_base.infer2
        Ultrafilter.Series.assigns_base.infer2 ht D
variable {S₁}
theorem _root_.LE.le.cost_decouple' {T : Ultrafilter.Series.Read ..} (hs : S₁.left B ≤ R)
    (D : L.Read A) : T.right A ≤ R ⊔ D.left B → S₁.cost + T.cost ≤ R.cost := by
  exact
    R.cost_on_prod ▸
      hs.eval_decouple' Ultrafilter.Series.assigns_base.infer2
          Ultrafilter.Series.assigns_base.infer2
        D
theorem _root_.Ultrafilter.Series.Read.UB.ub_fresh {D T : Ultrafilter.Series.Read ..} {E} :
    E.UB ⊥ e →
      T.right A ≤ E ⊔ D.left B →
        (S₁.left B).UB (S.left B ⊔ E) d → S₁.UB S (d + (e - T.cost)) :=
            fun he ht h X _ _ Γ x hx => by
          simp [add_sub_assoc.infer3.symm, le_sub_iff_add_le]
          rcases L.assigns_base B, h.sup_right E with ⟨hy, k⟩
          simp at k
          exact
            Trans.trans (le_sup_left.eval_decouple' hx hy D (ht.trans
                (le_sup_right.sup_le_sup le_rfl)))
              (by simpa [hx.eval_left hy] using k.trans (he.sup_left _) <| hx.prod hy)
theorem _root_.Ultrafilter.Series.Read.Bound.bound_fresh {D T : Ultrafilter.Series.Read ..}
    {E} :
    E.Bound ⊥ e →
      T.right A ≤ E ⊔ D.left B →
        (S₁.left B).Bound (S.left B ⊔ E) d → S₁.Bound S (d + (e - T.cost)) := fun he ht h U => by
          simp [add_sub_assoc.infer3.symm, le_sub_iff_add_le]
          have k := h.sup_right E
          simp at k
          have := k.trans he.sup_left.infer1 <| U.left B
          rw [sup_bot_eq, sup_right_comm, ← Filter.Eventually.comap_sup <| by simp_all, ←
            Filter.Eventually.comap_sup (by simp), Ultrafilter.Series.Read.cost_left] at this
          exact
            le_trans (le_sup_left.cost_decouple'.infer1 (ht.trans
                (le_sup_right.sup_le_sup le_rfl))) this
end
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {x : u.Asymptotic} {y b r s ε}
def _root_.Ultrafilter.Asymptotic.Near x r ε :=
  |x - u.asymptoticConst r| ≤ u.asymptoticConst ε
section
variable (h : x.Near r ε)
include h
lemma _root_.Ultrafilter.Asymptotic.Near.lower : u.asymptoticConst (r - ε) ≤ x := by
  simpa [sub_le_comm] using (abs_le.mp h).1
lemma _root_.Ultrafilter.Asymptotic.Near.upper : x ≤ u.asymptoticConst (r + ε) := by
  simpa only [map_add, sub_le_iff_le_add'] using Trans.trans le_abs_self.infer1 h
end
lemma _root_.Ultrafilter.Asymptotic.Near.diff (h : Ultrafilter.Asymptotic.Near (x - b) r (ε / 2))
    (h' : Ultrafilter.Asymptotic.Near (y - b) s (ε / 2)) : Ultrafilter.Asymptotic.Near (x - y)
    (r - s) ε := by
  simpa using
  (by
    simpa [Ultrafilter.Asymptotic.Near, map_sub, sub_sub_sub_comm, ← map_add] using Trans.trans
        abs_sub.infer2 (h.add_le_add h') :
    Ultrafilter.Asymptotic.Near (x - b - (y - b)) ..)
def _root_.Function.Tracks (f : ℝ → u.Asymptotic) r :=
  ∀ ε, 0 < ε → ∀ᶠ t in Filter.atTop, Ultrafilter.Asymptotic.Near (f t) r ε
variable {f g : ℝ → u.Asymptotic} (h : f.Tracks r) (h' : g.Tracks s)
lemma _root_.Function.Tracks.smul : f.Tracks r → 0 < y → Function.Tracks (y • f ·) (y * r) := by
  refine fun h ha ε hε => (h _ (hε.div_pos ha)).mono fun i hi => ?_
  rw [Ultrafilter.Asymptotic.Near, Ultrafilter.Asymptotic.const_mul, smul_sub.infer3.symm, abs_smul,
    abs_of_pos ha]
  simpa [← Ultrafilter.Asymptotic.const_mul, mul_div_cancel₀ _ ha.ne'] using
    smul_le_smul_of_nonneg_left hi ha.le
include h h'
lemma _root_.Function.Tracks.le (hle : ∀ t, f t ≤ g t) : r ≤ s :=
    le_of_forall_pos_le_add fun ε hε => by
  let ⟨t, ht, ht'⟩ := ((h.infer1 (half_pos hε)).and (h'.infer1 <| half_pos hε)).exists
  grind [Ultrafilter.Asymptotic.const_le.mp (ht.lower.trans (hle t |>.trans ht'.upper))]
def _root_.Function.Tracks.eq (he : ∀ t, f t = g t) :=
  le_antisymm (h.le h' (by simp_all)) <| h'.le h (by simp_all)
