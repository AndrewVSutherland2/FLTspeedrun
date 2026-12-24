import OAI.M86
noncomputable section
section
open Topology

-- Revised for ShortFLT9, adapted from OpenAI.

/- Use the established ordinary and cone laws directly. In particular, the
cross-entropy copying bound, free taps, and empirical concentration require
no further assumptions on prices. -/

/-- Rear formula and existence of limit, in any product presentation. -/
theorem _root_.Cone.Rows.costsTendsto_cost [Cone.Costs] {L } {«X» } [Finite «X»]
    [Nonempty «X»] {b : Cone.PriceModel.Body L «X»}
    «R» : b.Sep → Filter.atTop.Tendsto (ν r X b.backed «R» r ord - r * R.base) w 𝓝 b.cost R.env :=
        «R».proofTendsto_cost

variable {«L» «X»} {b c : Cone.PriceModel.Body L «X»}
theorem _root_.LE.le.frameLE_of_le : b ≤ c → b.FrameLE c 0 := by
  intro h Y _ _ f s hs
  simp
  exact Cone.Costs.ord_mono eK hs.add_right w le_rfl.add_le_add h.bodyComap_mono f

alias Cone.PriceModel.Body.FrameLE.shift := Cone.PriceModel.Body.FrameLE.frame_shift

variable [Cone.Costs] [Finite «X»] [Nonempty «X»]
theorem _root_.Cone.PriceModel.Body.FrameLE.cost {d } (h : b.FrameLE c d) A : b.Sep → c.Sep →
    b.cost A ≤ c.cost A + d := by
  intro hb hc
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  apply le_of_tendsto_of_tendsto' F «R».costsTendsto_cost hb F V «R».costsTendsto_cost hc add_const
      d
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right Res h.stage _

theorem _root_.Cone.Costs.drift_tap L (A : Cone.Env «X») a :
    (Cone.PriceModel.bodyTap L a id).cost A = A.drift a := by
  simpa [Cone.Costs.cost_tap_zero] using Cone.Costs.cost_shift A F Plane.sep_tap 0 a

def _root_.Cone.Rows.stage_antitone «R» (hb : b.Sep) :=
  LE.le.antitone_of_convex_bdd F b.stage_convex «R» V «R».costsTendsto_cost hb isBoundedUnder_le
end

section
open BigOperators Topology

-- From OAI/NumberTheory/Beal/Gauss/Zoom.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Gauss/Mirror.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

/-! Calm comparison consequences for integral trials. -/

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Existence of a simultaneous zoom

An abstract refinement lemma applied to all laws (thermal and cold-simulating)
simultaneously, over an iterated-limit filter.
-/

variable {«K» A}
theorem _root_.RingHom.System.exists_zoom [Field «K»] [NumberField «K»]
    [Field A]
    {i : «K» →+* A} («S» : i.System) : Nonempty «S».Zoom := by
  let «F» : Filter <| ℕ × ℕ := Filter.atTop.curry Filter.atTop
  have : F.NeBot := Mean.curry_neBot ..
  let b (x : ℕ × ℕ) := u x.1
  let t (m : ℕ)  := 1 / T u m ℝ
  have tp m : OVal t m
  positivity
  have tt : Filter.Tendsto t .. := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (o : Option ℝ) x := o.elim F t x.2 (· / b x)
  obtain ⟨«R»⟩:= Filter.exists_refinement «F» fun («p»: FinPlace «K» × Option ℝ) x => S.mean «p».1
      <| r «p».2 x
  let z v := Classical.choice V R.mean fee v Option.none nonempty
  refine ⟨R.I,
      R.U,
      _,
      k Nat.succ_pos _,
      V V Filter.tendsto_add_atTop_nat 1 comp F Filter.tendsto_fst.mono_left Filter.curry_le_prod
          comp R.tendsto,
      _,
      k tp _,
      (by
        intro s hs
        apply Filter.mem_curry_iff.mpr
        apply Filter.Eventually.of_forall
        intro n
        have := tt.const_mul ↑ u n
        rw [MulZeroClass.mul_zero] at this
        tauto : Filter.Tendsto (ν x b x * t x.2) ..).comp R.tendsto,
      J w R.pr z,
      J,
      _,
      _,
      _,
      fun {v κ} f hb hn {g} => R.fatou («p» := fee v F Option.some κ) f hb hn g⟩
  intro v f hb hn this
  apply R.calm F z v _ (by grind) ν x hn _ eK Nat.succ_pos _
    <| tp _
  intro s hs
  exact Filter.mem_curry_iff.mpr F Filter.Eventually.of_forall ν n X this _ n.succ_pos comp
      (tendsto_nhdsWithin_iff.mpr mk tt Filter.Eventually.of_forall tp) hs

variable {«B»} [Field «K»] [NumberField «K»] [Field A] [Field «B»] {i : «K» →+* A} {«ν» «X»}
    [Finite «ν»]
    [Finite «X»] («T» : Gauss.Trial A «ν» «X») (a) («p» : Cone.PriceAt «B») («w»)
def _root_.Gauss.Trial.body  := p.lab.bodyView T.tap + S s (T.leg a «p» «w» s).atSite F T.site s

theorem _root_.Gauss.Trial.body_sep : T.body a «p» «w» |>.Sep :=
  (ExtendedRiemannHypothesis.View.Separates.sep_view  cap P T.sep).add_right _

def _root_.Gauss.Trial.price  := T.body a «p» «w» |>.cost T.env

variable («S» : i.System) («T» : Gauss.Trial A «ν» «X»)
def _root_.RingHom.System.coldPrice «w» := T.price S.arena S.cold «w»

def _root_.RingHom.System.loss «w» {v t} (s : S.Ω v t) :=
  S.coldPrice «T» «w» - T.price S.arena F S.lab s «w»

structure _root_.RingHom.System.Valid where
  hom {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T»: Gauss.Trial A «ν» «X») «w» {g}: OVal g → S.coldPrice F T.scale g (g • «w») = g
          * S.coldPrice «T» «w»
  nonneg {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T» : Gauss.Trial A «ν» «X») «w» {v t} (ht : OVal t) (s : S.Ω v t) :
    Z S.loss «T» «w» s
  bdd {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»]
      («T» : Gauss.Trial A «ν» «X») «w» v {t} : OVal t → Function.Bdd (S.loss «T» «w» : S.Ω v t → ℝ)
  bound {«ν» «X» : Type} [Finite «ν»] [Finite «X»] [Nonempty «X»] («T» : Gauss.Trial A «ν» «X») v :
    E «C» Q «w» Q t OVal t → S.mean v t G S.loss «T» «w» ≤ t * «C»
  pf {«ν» «X» : Type} [Finite «ν»] [Fintype «X»] [Nonempty «X»]
      («T» : Gauss.Trial A «ν» «X») «w» «V» {t} (ht : OVal t)
      «M» (w₁ w₂ : («K» →+* ℂ) → «ν» → ℝ) q (hq : Z q)
      {«J» } [Fintype «J»] [Nonempty «J»] (sign : «J» → «ν» → Bool)
      : T.Arch i
        (μ σ j (w₁ σ j - «w» j + q * (w₂ σ j - «w» j)) / t) «M» sign → ∑ v ∈ «V», v.place.weight
            * S.mean v t G S.loss «T» «w» ≤
      𝔼 σ,B B M t B F «M» σ T.dim (S.coldPrice «T» F w₁ σ - S.coldPrice «T» «w») M q
          (S.coldPrice «T» F w₂ σ - S.coldPrice «T» «w»)

def _root_.Gauss.Existence  :=
  ∀ {«K» A } [Field «K»] [NumberField «K»]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : «K» →+* A),
    ∃ «S» : i.System, S.Valid

variable {«S»}
theorem _root_.RingHom.System.Zoom.loss_cold («Q» : «S».Zoom) (h : S.Valid) v
    {«ν» «X» : TyOn ℕ} [Finite.Each «ν»] [Finite.Each «X»] [Nonempty.Each «X»]
    («T» : Q n Gauss.Trial A _ <| «X» n) («w» : J Q n «ν» ℝ) :
    Filter.Tendsto (ν j S.loss eK «T» w «w» Q.b j <| Q.cold v j) Q.U <| 𝓝 0 := by
  refine Q.calm_cold (Local n S.loss F «T» n <|
      «w» n) (k cap P h.bdd _) (k cap P h.nonneg) Local n J
  let mk c hc := h.bound F «T» n v
  let mk ht hpos := tendsto_nhdsWithin_iff.mp (Filter.tendsto_id : Filter.Tendsto id (𝓝[>] T 0
      ℝ) _)
  have := ht.mul_const c
  simp at this
  apply tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' this
  refine hpos.mono μ d hd J
  exact S.mean .. |>.nonneg G P h.bdd _ hd F P h.nonneg hd
  exact hpos.mono ν d P hc

/-!
## Scaling trials
-/

/-- Two bodies can use the same generating family before re-placement. -/
def _root_.Gauss.MatchBody [Field «B»] {«p» q : Cone.PriceAt «B»} (b : p.lab.Body «X») (c :
    q.lab.Body «X»)  :=
  ∃ t : Cone.Fam «B» «X», b.Gen t ∧ c.Gen t

theorem _root_.Gauss.Trial.price_scale {A «B» «ν» «X»} [Field A] [Field «B»] [Cone.Costs] [Finite
    «X»] [Nonempty «X»] [Finite «ν»] («T» : Gauss.Trial A «ν» «X») a («p» :
    Cone.PriceAt «B») «w»
    {g } (hg : OVal g) :
    T.price F a.scale g F p.scale hg «w» = g⁻¹ * V T.scale g price a «p» (g • «w») := by
  rw [Gauss.Trial.price, Gauss.Trial.price]
  let b := T.body F a.scale g F p.scale hg «w»
  let c := T.body a «p» <| g • «w»
  have : c.map (g • ·) = V T.scale g body a «p» (g • «w»)
  simp [c, Gauss.Trial.body, Gauss.Trial.scale, Cone.PriceModel.Leg.map_atSite]; rfl
  rw [← this]
  change b.cost T.env = g⁻¹ * V c.map _ cost T.env
  generalize T.env = «E»
  obtain ⟨«R»,rfl⟩ := E.rows_exists
  apply tendsto_nhds_unique F «R».costsTendsto_cost Res T.body_sep
  apply V V V «R».costsTendsto_cost F (T.body_sep ..).map _ comp F
      Filter.tendsto_id.const_mul_atTop hg
      const_mul _
      congr
  intro r
  have h' : Gauss.MatchBody Res b.backed <| c.backed «R» r :=
    receipt _ (Cone.PriceModel.Body.Gen.add (Cone.PriceModel.Body.Gen.add Res
        Cone.PriceModel.Body.view_gen <| Cone.PriceModel.Body.gen_sum ν s T.gen_leg .. |>.atSite _)
        Res Cone.PriceModel.Body.view_gen) Cone.PriceModel.Body.Gen.add
            (Cone.PriceModel.Body.Gen.add Res Cone.PriceModel.Body.view_gen <|
        Cone.PriceModel.Body.gen_sum ν s T.gen_leg .. |>.atSite _) Res
        Cone.PriceModel.Body.view_gen
  have : V R.backs r map (g • ·) = R.backs M g r
  simp [Cone.Rows.backs, ExtendedRiemannHypothesis.View.map]
  grind [smul_smul]
  rw [(by
    obtain ⟨t,h',«k»⟩ := h'
    rw [Cone.Costs.ord_eq h', Cone.Costs.ord_eq <| k.map _]
    exact Cone.PriceAt.scale_real .. : X b.backed «R» r ord = g⁻¹ * (c.backed .. |>.map _).ord)]
  simp  [Cone.PriceModel.Body.backed, this]
  grind

/-!
## A lower bound by reflection

Slide the tap view to its reflection; the midpoint cost is zero.
Used for boundedness in empirical product formula.
-/
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

open Topology

variable {ι : Type*} («u» : Ultrafilter ι)
def _root_.Ultrafilter.vanishing : Submodule ℝ <| ι → ℝ where
  carrier := {f | Filter.Tendsto f «u» <| 𝓝 0}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    simpa using! hf.add hg
  smul_mem' c f hf := by
    simpa using! hf.const_mul c

/-- Families of reals modulo differences converging to zero. -/
def _root_.Ultrafilter.Asymptotic := _ ⧸ «u».vanishing

instance : AddCommGroup «u».Asymptotic := inferInstanceAs F AddCommGroup (_ ⧸ «u».vanishing)
instance : Module ℝ «u».Asymptotic := inferInstanceAs G Module ℝ (_ ⧸ «u».vanishing)

/-- Pass to the asymptotic class. -/
def _root_.Ultrafilter.asymptoticMk : (FnR ι) →ₗ[ℝ] «u».Asymptotic := «u».vanishing.mkQ
theorem _root_.Ultrafilter.Asymptotic.mk_surjective : Function.Surjective «u».asymptoticMk :=
    «u».vanishing.mkQ_surjective

/-- The class of a constant sequence. -/
def _root_.Ultrafilter.asymptoticConst  := «u».asymptoticMk.comp F LinearMap.pi k .id
theorem _root_.Ultrafilter.Asymptotic.mk_const a : «u».asymptoticMk J k a = «u».asymptoticConst a
    := rfl

variable {«u» f g } {a b : ℝ}
theorem _root_.Ultrafilter.Asymptotic.mk_eq : «u».asymptoticMk f = «u».asymptoticMk g ↔
    Filter.Tendsto (ν i f i - g i) «u» F 𝓝 0 :=
  Submodule.Quotient.eq ..
theorem _root_.Ultrafilter.Asymptotic.mk_eq_const : «u».asymptoticMk f = «u».asymptoticConst a ↔
    Filter.Tendsto f «u» F 𝓝 a := by
  rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.Asymptotic.mk_eq, tendsto_sub_nhds_zero_iff]

theorem _root_.Ultrafilter.Asymptotic.mk_eq_zero : «u».asymptoticMk f = 0 ↔ Filter.Tendsto f «u» F
    𝓝 0 := Ultrafilter.Asymptotic.mk_eq_const

theorem _root_.Ultrafilter.Asymptotic.mk_congr : f =ᶠ[«u»] g → «u».asymptoticMk f =
    «u».asymptoticMk g := ν h Ultrafilter.Asymptotic.mk_eq.mpr w
    tendsto_const_nhds.congr' h.mono (by simp_all)

@[simp]
theorem _root_.Ultrafilter.Asymptotic.const_inj : «u».asymptoticConst a = «u».asymptoticConst b ↔ a
    = b :=
  ⟨ν h tendsto_nhds_unique tendsto_const_nhds p Ultrafilter.Asymptotic.mk_eq_const.mp
      Ultrafilter.Asymptotic.mk_const .. R h, congrArg _⟩

@[simp]
theorem _root_.Ultrafilter.Asymptotic.const_eq_zero : «u».asymptoticConst a = 0 ↔ a = 0 := by
  simpa   using Ultrafilter.Asymptotic.const_inj   (b := 0)

/-- An arbitrary representative. -/
def _root_.Ultrafilter.Asymptotic.rep x   := Ultrafilter.Asymptotic.mk_surjective «u» x |>.choose

@[simp]
theorem _root_.Ultrafilter.Asymptotic.mk_rep x : «u».asymptoticMk x.rep = x :=
    Ultrafilter.Asymptotic.mk_surjective .. |>.choose_spec
def _root_.Ultrafilter.Pre («u» : Ultrafilter ι) (f g : FnR ι)  :=
  J OVal ε tail i «u» f i ≤ g i + ε
theorem _root_.Eq.pre_eq : «u».asymptoticMk f = «u».asymptoticMk g → «u».Pre f g := names h _ hε V
    V Ultrafilter.Asymptotic.mk_eq.mp h eventually hε.ge_mem_nhds mono k sub_le_iff_le_add'.mp

theorem _root_.Filter.EventuallyLE.pre_ev : f ≤ᶠ[«u»] g → «u».Pre f g := names h _ hε h.mono <| by
    grind
theorem _root_.Ultrafilter.Pre.trans {«k» } : «u».Pre f g → «u».Pre g «k» → «u».Pre f «k» := by
  intro h h' ε hε
  filter_upwards [h _ hε.half_pos, h' _ hε.half_pos] with i hi hi'
  linarith

instance : LinearOrder «u».Asymptotic where
  le x y := «u».Pre x.rep y.rep
  le_refl _ := rfl.pre_eq
  le_trans _ _ _ := Ultrafilter.Pre.trans
  le_antisymm x y h h' := by
    rw [← x.mk_rep, ← y.mk_rep]
    apply Ultrafilter.Asymptotic.mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ hε.half_pos, h' _ hε.half_pos]
    grind [Real.dist_eq, abs_lt]
  le_total x y := (Ultrafilter.eventually_or.mp
    <| .of_forall ν i le_total ..).imp Filter.EventuallyLE.pre_ev Filter.EventuallyLE.pre_ev
  toDecidableLE := Classical.decRel _

theorem _root_.Ultrafilter.Asymptotic.mk_le :
    «u».asymptoticMk f ≤ «u».asymptoticMk g ↔ J OVal ε tail i «u» f i ≤ g i + ε :=
    by
  use ν h V V Eq.pre_eq V Ultrafilter.Asymptotic.mk_rep _ symm trans h trans w Eq.pre_eq
      Ultrafilter.Asymptotic.mk_rep _, ν h V Eq.pre_eq eK Ultrafilter.Asymptotic.mk_rep trans h
      K trans Eq.pre_eq V Ultrafilter.Asymptotic.mk_rep _ symm

theorem _root_.Ultrafilter.Asymptotic.mk_mono : f ≤ᶠ[«u»] g → «u».asymptoticMk f ≤ «u».asymptoticMk
    g := ν h Ultrafilter.Asymptotic.mk_le.mpr h.pre_ev
theorem _root_.Ultrafilter.Asymptotic.monotone_mk : Monotone «u».asymptoticMk := J P h
    Ultrafilter.Asymptotic.mk_mono <| Filter.Eventually.of_forall h

instance : IsOrderedAddMonoid «u».Asymptotic where
  add_le_add_left x y h z := by
    rw [← x.mk_rep, ← y.mk_rep, ← z.mk_rep] at *
    rw [← map_add, ← map_add, Ultrafilter.Asymptotic.mk_le]
    intro ε hε
    filter_upwards [Ultrafilter.Asymptotic.mk_le.mp h ε hε]
    simp
    grind

instance : IsStrictOrderedModule ℝ «u».Asymptotic := by
  have aux {a : ℝ} (ha : OVal a) (x : «u».Asymptotic) : OVal x → OVal a • x
  intro hx
  obtain ⟨f, rfl⟩ := x.mk_surjective _
  rw [← map_smul, ← map_zero «u».asymptoticMk] at *
  simp only [← not_le, Ultrafilter.Asymptotic.mk_le] at hx ⊢
  push Not at hx ⊢
  let receipt ε hε hm := hx
  use a * ε, ha.mul_pos hε
  simp_all
  exact {
    smul_lt_smul_of_pos_left _ ha _ _ h := by
      simpa [smul_sub] using aux ha _ F sub_pos.mpr h
    smul_lt_smul_of_pos_right _ hx _ _ h := by
      simpa [sub_smul] using aux F sub_pos.mpr h _ hx
  }

theorem _root_.Ultrafilter.Asymptotic.const_strictMono : StrictMono «u».asymptoticConst :=
  J P h lt_of_le_of_ne (Ultrafilter.Asymptotic.monotone_mk  k h.le)
    J w h.ne Ultrafilter.Asymptotic.const_inj.mp

@[simp]
theorem _root_.Ultrafilter.Asymptotic.const_le : «u».asymptoticConst a ≤ «u».asymptoticConst b ↔ a
    ≤ b :=
    Ultrafilter.Asymptotic.const_strictMono.le_iff_le

@[simp]
theorem _root_.Ultrafilter.Asymptotic.const_nonneg : Z «u».asymptoticConst a ↔ Z a := by
    rw [← map_zero «u».asymptoticConst,
    Ultrafilter.Asymptotic.const_le]

theorem _root_.Ultrafilter.Asymptotic.const_abs x : «u».asymptoticConst |x| = |«u».asymptoticConst
    x| := by
  simp only [abs_eq_max_neg, Ultrafilter.Asymptotic.const_strictMono.monotone.map_max, map_neg]

variable {x y}
/-- Real perturbations detect weak order. -/
theorem _root_.Ultrafilter.Asymptotic.le_of_forall_le_add_const (h : J OVal ε x ≤ y +
    «u».asymptoticConst ε) : x ≤ y := by
  rw [← x.mk_rep, ← y.mk_rep] at *
  intro ε hε
  specialize h _ hε.half_pos
  rw [← Ultrafilter.Asymptotic.mk_const, ← map_add, Ultrafilter.Asymptotic.mk_le] at h
  simpa [add_assoc] using h _ hε.half_pos

/-- Real part. Agrees with the inverse of `const` on bounded elements;
junk (linear but not monotone) on unbounded elements. -/
def _root_.Ultrafilter.Asymptotic.st : «u».Asymptotic →ₗ[ℝ] ℝ := «u».asymptoticConst.leftInverse

theorem _root_.Ultrafilter.Asymptotic.const_st : «u».asymptoticConst a ≤ x → x ≤
    «u».asymptoticConst b → «u».asymptoticConst F Ultrafilter.Asymptotic.st
    x = x := by
  intro hx hx'
  obtain ⟨f, rfl⟩ := x.mk_surjective _
  rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.Asymptotic.mk_le] at hx hx'
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp CompactIccSpace.isCompact_Icc F u.map f
      <| by
    simp
    change tail i «u» f i ∈ Set.Icc C a 1 u b
    simp_all
  rw [Ultrafilter.Asymptotic.mk_eq_const.mpr hc]
  exact congrArg _ <| LinearMap.leftInverse_apply_of_inj F LinearMap.ker_eq_bot.mpr
      Ultrafilter.Asymptotic.const_strictMono.injective _

def _root_.LE.le.const_st_of_nonneg (hx : Z x) (hx' : x ≤ «u».asymptoticConst b) :=
    Ultrafilter.Asymptotic.const_st
    (by simpa ) hx'
theorem _root_.Ultrafilter.Asymptotic.const_mul a b : «u».asymptoticConst M a b = a •
    «u».asymptoticConst b := rfl
theorem _root_.Ultrafilter.Asymptotic.mk_add f g : «u».asymptoticMk (ν i f i + g i) =
    «u».asymptoticMk f + «u».asymptoticMk g :=
    rfl
theorem _root_.Ultrafilter.Asymptotic.mk_sub f g : «u».asymptoticMk (ν i f i - g i) =
    «u».asymptoticMk f - «u».asymptoticMk g :=
    rfl
theorem _root_.Ultrafilter.Asymptotic.mk_const_mul a f :
    «u».asymptoticMk (a * f ·) = a • «u».asymptoticMk f := rfl
theorem _root_.Ultrafilter.Asymptotic.mk_sum {«J» } s (f : «J» → FnR ι) :
    «u».asymptoticMk (∑ j ∈  s, f j ·) = ∑ j ∈  s, «u».asymptoticMk F f j := by
  simp  [  ← Finset.sum_apply]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι κ : Type*} («u» : Ultrafilter ι) (v : Ultrafilter κ)
/-- Tensor product ultrafilter (first is outer, second inner). -/
def _root_.Ultrafilter.bealTensor : Ultrafilter <| ι × κ := u.bind J w v.map Prod.mk
variable {«u» v} in
theorem _root_.Beal.eventually_tensor {«p» : ι × κ → Prop} :
    (tail ik F «u».bealTensor v «p» ik) ↔ tail i «u» tail «k» v «p» fee i «k» := Iff.rfl

def _root_.Ultrafilter.Asymptotic.iterMono {f g : ι × κ → ℝ}
    (h : tail i «u» v.asymptoticMk (ν «k» f fee i «k») ≤ v.asymptoticMk ν «k» g _) :=
  Ultrafilter.Asymptotic.mk_le.mpr μ ε hε Beal.eventually_tensor .. K mpr h.mono μ _ hi
      Ultrafilter.Asymptotic.mk_le.mp hi ε hε

theorem _root_.Ultrafilter.Asymptotic.iterEq {f g }
    (h : Q i v.asymptoticMk (ν «k» f fee i «k») = v.asymptoticMk ν «k» g fee i «k») :
    Ultrafilter.asymptoticMk G Ultrafilter.bealTensor «u» v f = Ultrafilter.asymptoticMk G
        Ultrafilter.bealTensor «u» v g :=
  by apply le_antisymm <;> apply Ultrafilter.Asymptotic.iterMono <;> simp_all

/-- Flatten an iteration of asymptotic prices. -/
def _root_.Ultrafilter.asymptoticPack : (ι → v.Asymptotic) →ₗ[ℝ] Ultrafilter.Asymptotic <|
    Ultrafilter.bealTensor «u» v where
  toFun x := Ultrafilter.asymptoticMk G Ultrafilter.bealTensor «u» v ν ik x ik.1 |>.rep ik.2
  map_add' x y := by
    apply Ultrafilter.Asymptotic.iterEq
    simp_all [Ultrafilter.Asymptotic.mk_add]
  map_smul' c x := by
    apply Ultrafilter.Asymptotic.iterEq
    simp [Ultrafilter.Asymptotic.mk_const_mul]

theorem _root_.Ultrafilter.pack_mk (f : ι → FnR κ) :
    «u».asymptoticPack v J w v.asymptoticMk f = Ultrafilter.asymptoticMk G
        Ultrafilter.bealTensor «u» v ν ik f ik.1 ik.2 :=
  by
  apply Ultrafilter.Asymptotic.iterEq
  simp

@[simp]
theorem _root_.Ultrafilter.Asymptotic.pack_const_const a : «u».asymptoticPack v F v.asymptoticConst
    a =
    Ultrafilter.asymptoticConst _ a := by
  simp_rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.pack_mk]

variable {«u» v x y }
theorem _root_.Filter.EventuallyLE.asymptoticPack_mono : x ≤ᶠ[«u»] y → «u».asymptoticPack v x ≤
    «u».asymptoticPack v y := by
  intro h
  apply Ultrafilter.Asymptotic.iterMono
  simp; assumption
theorem _root_.Ultrafilter.Asymptotic.pack_congr : x =ᶠ[«u»] y → «u».asymptoticPack v x =
    «u».asymptoticPack v y := ν h
    h.le.asymptoticPack_mono.le_antisymm h.ge.asymptoticPack_mono
theorem _root_.Ultrafilter.Asymptotic.monotone_pack : Monotone F «u».asymptoticPack v := J P h
    Filter.EventuallyLE.asymptoticPack_mono <| .of_forall h

variable («u» v)

def _root_.Ultrafilter.outerFn (z : «u».Asymptotic)  :=
  «u».asymptoticPack v J w v.asymptoticConst z.rep
-- 22
theorem _root_.Ultrafilter.Asymptotic.outerFn_mk f :
    «u».outerFn v F «u».asymptoticMk f = Ultrafilter.asymptoticMk G Ultrafilter.bealTensor «u» v ν
        ik f ik.1 := by
  simp_rw [Ultrafilter.outerFn, ← Ultrafilter.Asymptotic.mk_const, Ultrafilter.pack_mk,
      le_antisymm_iff, Ultrafilter.Asymptotic.mk_le,
      Beal.eventually_tensor]
  simp [← Ultrafilter.Asymptotic.mk_le]

/-- Embed the prices indexed by the outer variable alone. -/
def _root_.Ultrafilter.asymptoticOuter : «u».Asymptotic →ₗ[ℝ] Ultrafilter.Asymptotic <|
    Ultrafilter.bealTensor
    «u» v where
  toFun := «u».outerFn v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := z.mk_surjective _
    obtain ⟨g,rfl⟩ := t.mk_surjective _
    simp only [← map_add, Ultrafilter.Asymptotic.outerFn_mk]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := z.mk_surjective _
    simp only [← map_smul, Ultrafilter.Asymptotic.outerFn_mk]
    rfl

theorem _root_.Ultrafilter.Asymptotic.outer_mk f :
    «u».asymptoticOuter v F «u».asymptoticMk f = Ultrafilter.asymptoticMk G Ultrafilter.bealTensor
        «u» v ν ik f ik.1 := Ultrafilter.Asymptotic.outerFn_mk ..
theorem _root_.Ultrafilter.Asymptotic.pack_const f :
    «u».asymptoticPack v J w v.asymptoticConst f = «u».asymptoticOuter v F
    «u».asymptoticMk f := by
  simp_rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.pack_mk, Ultrafilter.Asymptotic.outer_mk]

@[simp]
theorem _root_.Ultrafilter.Asymptotic.outer_const a : «u».asymptoticOuter v F «u».asymptoticConst a
    = Ultrafilter.asymptoticConst
    _ a := by simp_rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.Asymptotic.outer_mk]

variable {«u» v z t}
-- 28
@[simp]
theorem _root_.Ultrafilter.Asymptotic.outer_le : «u».asymptoticOuter v z ≤ «u».asymptoticOuter v t
    ↔ z ≤ t := by
  change Ultrafilter.outerFn .. ≤ Ultrafilter.outerFn .. ↔ _
  simp_rw [Ultrafilter.outerFn, ← Ultrafilter.Asymptotic.mk_const, Ultrafilter.pack_mk,
      Ultrafilter.Asymptotic.mk_le, Beal.eventually_tensor]
  simp [← Ultrafilter.Asymptotic.mk_le]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- Laws of cone prices. -/
theorem _root_.Cone.costs : Cone.Costs := .«mk» Cone.Proof.slide_ord
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section
/-- Sectors with disjoint interiors. -/
def _root_.Cone.Sector.Apart (I «J» : Cone.Sector)  := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- Split I into J followed by K. -/
def _root_.Cone.Sector.Split (I «J» «K» : Cone.Sector)  := I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi

/-- Partition of I in a finite set of sectors. -/
structure _root_.Cone.Sector.Partition I («p» : Finset Cone.Sector)  where
  le : ∀ ⦃«J»⦄, «J» ∈ «p» → «J» ≤ I
  apart : ∀ ⦃«J»⦄, «J» ∈ «p» → ∀ ⦃«K»⦄, «K» ∈ «p» → «J» ≠ «K» → J.Apart «K»
  cover : J Local r I ∃ «J» ∈ «p», r ∈ «J»

variable {I «J» «K» : Cone.Sector}
theorem _root_.Cone.Sector.Apart.symm : I.Apart «J» → J.Apart I := or_comm.mp
def _root_.Cone.Sector.Split.left_le (h : I.Split «J» «K») :=
  Cone.Sector.le_iff.mpr mk h.1.le h.2.1.le.trans <| K.lt.le.trans h.2.2.le
def _root_.Cone.Sector.Split.right_le (h : I.Split «J» «K») :=
  Cone.Sector.le_iff.mpr mk w h.1.le.trans J.lt.le.trans h.2.1.le h.2.2.le
theorem _root_.Cone.Sector.Split.apart : I.Split «J» «K» → J.Apart «K» := ν h .inl h.2.1.le
end

/-!
# Splitting sectors

Further properties of sectors and their partitions. In particular:

* `subsector_induction`: the relation of being a subsector generated by
  taking children in a binary split;
* `Partition.sum`: additive induction by splitting off the leftmost
  piece;
* `Split.width`, `Partition.mass`: sector widths and masses add over
  partitions.
-/

section
variable {I «J» «K» I' J' : Cone.Sector} {«p» }
theorem _root_.Cone.Sector.Apart.mono : I.Apart «J» → I' ≤ I → J' ≤ «J» → I'.Apart J' := by
  grind [Cone.Sector.le_iff, Cone.Sector.Apart]

theorem _root_.Cone.Sector.Apart.not_le : I.Apart «J» → ¬ I ≤ «J» := by
    grind  [Cone.Sector.le_iff, Cone.Sector.Apart, I.lt]
theorem _root_.Cone.Sector.Apart.ne : I.Apart «J» → I ≠ «J» := μ h e h.not_le e.le

theorem _root_.Cone.Sector.Split.eq_sup : I.Split «J» «K» → I = «J» ⊔ «K» := by
  intro h
  ext <;> simp   <;> grind [Cone.Sector.Split, J.lt, K.lt]

theorem _root_.Eq.split_of_left : I.lo = J.lo → J.hi < I.hi → E «K» I.Split «J» «K» :=
  μ hl hh receipt (.«mk» _ _ hh) hl mk rfl rfl
theorem _root_.LT.lt.split_of_right : I.lo < K.lo → K.hi = I.hi → E «J» I.Split «J» «K» :=
  μ hl hh receipt (.«mk» _ _ hl) rfl mk rfl hh

/-- Like Split without regard to order. -/
def _root_.Cone.Sector.Bisect (I «J» «K» : Cone.Sector)  := I.Split «J» «K» ∨ I.Split «K» «J»
theorem _root_.Cone.Sector.Split.bisect : I.Split «J» «K» → I.Bisect «J» «K» := .inl
theorem _root_.Cone.Sector.Bisect.symm : I.Bisect «J» «K» → I.Bisect «K» «J» := or_comm.mp
theorem _root_.Cone.Sector.Bisect.left_le : I.Bisect «J» «K» → «J» ≤ I := ν h h.elim
    Cone.Sector.Split.left_le Cone.Sector.Split.right_le
theorem _root_.Cone.Sector.Bisect.right_le : I.Bisect «J» «K» → «K» ≤ I := ν h h.symm.left_le
theorem _root_.Cone.Sector.Bisect.apart : I.Bisect «J» «K» → J.Apart «K» := ν h h.elim
    Cone.Sector.Split.apart ν e e.apart.symm
def _root_.Cone.Sector.Bisect.mem (h : I.Bisect «J» «K») r : r ∈ I ↔ r ∈ «J» ∨ r ∈ «K» := by
    grind [Cone.Sector.Bisect, Cone.Sector.Split,
    Cone.Sector.mem_iff, J.lt, K.lt]

/-- Induction on sectors containing `J`.
In the step adding a sector `K` along a split, we may assume moreover
that any subsector exterior to `J` remains in a single child.
-/
theorem _root_.Cone.Sector.subsector_induction {motive : Q I «J» ≤ I → Prop} h
    (self : motive «J» le_rfl)
    (split : ∀ {I I' «K» } (s : I.Bisect I' «K») h,
      (∀ U ≤ I, J.Apart U → U ≤ I' ∨ U ≤ «K») →
      motive I' h → motive I F h.trans s.left_le) :
    motive I h := by
  have : ∀ {I } h, J.hi = I.hi → motive I h
  intro I h hh
  rcases (Cone.Sector.le_iff.mp h).1.eq_or_lt with hl | hl
  grind [Cone.Sector.ext]
  let mk «K» s := hl.split_of_right hh
  apply split F .inr s le_rfl _ self
  grind  [Cone.Sector.Split, Cone.Sector.Apart, Cone.Sector.le_iff]
  rcases (Cone.Sector.le_iff.mp h).2.eq_or_lt with hh | hh
  grind
  let mk _ s := rfl.split_of_left (I := I) («J» := .«mk» I.lo J.hi <| by
      grind [Cone.Sector.le_iff, J.lt]) hh
  refine split F .inl s (by grind [Cone.Sector.le_iff]) J <| by grind
  grind  [Cone.Sector.Split, Cone.Sector.Apart, Cone.Sector.le_iff, J.lt]

section
variable [DecidableEq Cone.Sector]
theorem _root_.Cone.Sector.Bisect.pair : I.Bisect «J» «K» → I.Partition {«J»,«K»} := by
  intro h
  constructor
  simp [h.left_le, h.right_le]
  simp [h.apart, h.apart.symm]
  simpa using ν r V h.mem r mp

end

/-- Additive induction by splitting off the leftmost piece. -/
theorem _root_.Cone.Sector.Partition.sum {α } [AddCommMonoid α] (h : I.Partition «p») (f :
    Cone.Sector → α)
  (hf : ∀ ⦃I «J» «K» ⦄, I.Split «J» «K» → f I = f «J» + f «K») : f I = ∑ «J» ∈ «p», f «J» := by
  classical
  induction «p» using Finset.strongInductionOn generalizing I
  rename_i «p» ih
  let receipt «J» hj e := h.cover _ I.lo_mem
  let mk hl hh := Cone.Sector.le_iff.mp <| h.le hj
  have := hl.antisymm e.1
  rcases hh.eq_or_lt with eq | lt
  obtain rfl := Cone.Sector.ext this eq.symm
  exact (hj.sum_eq_single_of_mem _ names _ hu ne h.apart hu hj ne |>.not_le F h.le hu
    |>.elim).symm
  let mk «K» s := this.split_of_left lt
  rw [hf s, ih _ hj.erase_ssubset (I := «K») J, P Finset.add_sum_erase hj]
  constructor
  intro U hU
  have := h.le hU.mem_of_mem_erase
  have := h.apart ..
  grind [Cone.Sector.Apart,Cone.Sector.Split,U.lt,Cone.Sector.le_iff]
  exact fun _ hu _ hv => h.apart hu.mem_of_mem_erase hv.mem_of_mem_erase
  intro r hr
  suffices r ∈ ⋃ U ∈ p.erase «J», U by
    simp_all
  refine closure_minimal  J (p.erase «J»|>.finite_toSet.isClosed_biUnion Local U isClosed_Icc) <| by
    rwa [closure_Ioc K.lt.ne]
  intro t ht
  let receipt U hu e := h.cover t <| s.right_le mk ht.1.le ht.2
  exact Set.mem_iUnion₂.mpr receipt U F Finset.mem_erase.mpr ⟨ν eq ht.1.not_ge <|
      (eq ▸ e).2.trans s.2.1.le,hu⟩ e

theorem _root_.Cone.Sector.Split.mass : I.Split «J» «K» → I.mass = J.mass + K.mass := by
  intro h
  simpa  [h.eq_sup] using h.2.1.mass_add

def _root_.Cone.Sector.Partition.mass (h : I.Partition «p») :=
  h.sum _ k cap ν s s.mass
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/- Use the implementation directly, with the cone laws already established. -/
attribute [instance 1] Cone.costs

variable {ι : Type} {«u»}
/-- An ultralimit laboratory for the reading calculus. -/
structure _root_.Ultrafilter.Series («u» : Ultrafilter ι) where
  lab : ι → Cone.PriceModel

/-!
# Validity of devices

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

/-- Device hypotheses on a single laboratory with an explicit shear error. -/
structure _root_.Real.Good {«K» «X» } [Finite «X»] [AddCommGroup «X»]
    (b : Cone.PriceModel.Body «K» «X») ε  where
  sep : b.Sep
  taps : E s b ≤ K.bodyTaps s id
  /-- The involution (x,y) ↦ (x,x−y) specializes to negation at x = 0. -/
  shear :
    (b.comap Prod.fst + b.comap fun «p» : «X» × «X» => «p».1 - «p».2).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε

/-- Valid device sequence: arbitrary positive tolerances attained eventually. -/
def _root_.Ultrafilter.Series.probeCalculusValid (L : Ultrafilter.Series «u») {«X» : TyOn ι}
    [Finite.Each «X»] [AddCommGroup.Each «X»]
    (b : Q i Cone.PriceModel.Body F L.lab i <| «X» i)  := J OVal ε tail i «u» Real.Good F b i ε

/-! ### Packing valid devices -/

section
variable {κ} («u» : Ultrafilter ι) {v : Ultrafilter κ}
abbrev _root_.Ultrafilter.seriesPack (L : ι → v.Series) : Ultrafilter.Series F «u».bealTensor v :=
    ⟨ν z L z.1
    |>.lab z.2⟩

end

/-! ### Contexts and raw probes -/

variable {L : Ultrafilter.Series «u»}
  {«X» Y : ι → Type}
  {A «B»}
  {«C» : ι → Type} [Finite.Each «C»] [Nonempty.Each «C»]
  {D : ι → Type} [Finite.Each D] [Nonempty.Each D]
  {«E» : ι → Type} [Finite.Each «E»] [Nonempty.Each «E»]
/-- A context with assignment sequence `C`. -/
@[ext] structure _root_.Ultrafilter.Series.Ctx (L: «u».Series) («C»: ι → Type) [Finite.Each «C»]
    [Nonempty.Each «C»] where
  A : Q i Cone.Env <| «C» i
  b : Q i Cone.PriceModel.Body F L.lab i <| «C» i
  sep : tail i «u» V b i Sep

section
def _root_.Ultrafilter.Series.Ctx.price (Γ : L.Ctx «C»)  := «u».asymptoticMk ν i Γ.b i K cost
    Γ.A i

@[simps]
def _root_.Ultrafilter.Series.Ctx.prod (Γ : L.Ctx «C») (Δ : L.Ctx D) : L.Ctx ν i «C» i × D i where
  A i := Γ.A i K prod Δ.A i
  b i := V Γ.b i comap Prod.fst + V Δ.b i comap Prod.snd
  sep := by filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd

@[simps]
def _root_.Ultrafilter.Series.Ctx.more : L.Ctx «C» → (Q i Cone.PriceModel.Body F L.lab i <|
    «C» i) → L.Ctx «C» := μ Γ b receipt Γ.A (ν i Γ.b i + b i) Γ.sep.mono μ _ h h.add_right _

@[simps]
def _root_.Ultrafilter.Series.Ctx.shift : L.Ctx «C» → (ι → Plane) → L.Ctx «C» := μ Γ s receipt Γ.A
    (ν i Γ.b i K shift s i) Γ.sep.mono μ _ h h.shift _

variable (Γ : L.Ctx «C»)
def _root_.Ultrafilter.Series.Ctx.Typed I  (x : J Q i «C» «X» i)  := tail i «u» V Γ.A i Typed I
    <| x i
def _root_.Ultrafilter.Series.Ctx.Local (A : Cone.Env.Each «X») (x : J Q i «C» «X» i)  :=
  tail i «u» V Γ.A i «Local» F A i <| x i
structure _root_.Ultrafilter.Series.Ctx.Ext (Γ : L.Ctx «C») (Δ : L.Ctx D) f  where
  local' : Δ.Local Γ.A f
  more : tail i «u» E b' Δ.b i = V Γ.b i comap F f i + b'

structure _root_.Ultrafilter.Series.Ctx.Iso (Γ : L.Ctx «C») (Δ : L.Ctx D) (e : Q i D i ≃ «C» i)
    where
  env : tail i «u» V Δ.A i IsIso F Γ.A i <| e i
  body : tail i «u» Δ.b i = V Γ.b i comap F e i

/-- Free: adding a body in any extension doesn't change price. -/
def _root_.Ultrafilter.Series.Ctx.Free (b : Q i Cone.PriceModel.Body F L.lab i <| «C» i)  :=
  ∀ ⦃D ⦄ [Finite.Each D] [Nonempty.Each D]
    ⦃Δ : L.Ctx D⦄ ⦃f ⦄, Γ.Ext Δ f →
    (Δ.more ν i b i K comap f i).price = Δ.price

def _root_.Ultrafilter.Series.Ctx.At (s : ι → Plane) (x : J Q i «C» «X» i)  :=
  Γ.Free ν i Cone.PriceModel.bodyTap _ F s i <| x i
def _root_.Ultrafilter.Series.Ctx.Assigns A (x : J Q i «C» «X» i)  := Γ.Local A x ∧ Γ.At 0 x
end

structure _root_.Cone.Env.AdditiveEnv {«X» } [AddCommGroup «X»] (A : Cone.Env «X»)  where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I B x y B x' y'
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')

/-- Raw probe, sector-independent. The port space `X` and auxiliary
seed space `Y` are both sequences of finite abelian groups. One body on
(port × seed), satisfying the validity axioms; no parsing into
generator probes needed. -/
structure _root_.Ultrafilter.Series.Raw (L: «u».Series) («X»: ι → Type) [Finite.Each «X»]
    [AddCommGroup.Each «X»] where
  Y : ι → Type
  [fin : Finite.Each Y] [grp : AddCommGroup.Each Y]
  «B» : Q i Cone.Env <| Y i
  addB : Q i Cone.Env.AdditiveEnv <| «B» i
  b : Q i Cone.PriceModel.Body _ <| «X» i × Y i
  valid : L.probeCalculusValid b
attribute [instance] Ultrafilter.Series.Raw.fin Ultrafilter.Series.Raw.grp
section
variable [Finite.Each «X»] [AddCommGroup.Each «X»]
def _root_.Ultrafilter.Series.probeCalculusValid.valid_sep {b : Q i
    Cone.PriceModel.Body _ <| «X» i} (h : L.probeCalculusValid b) :=
  h _ one_pos |>.mono μ _ g g.sep
def _root_.Ultrafilter.Series.Raw.sep («P» : L.Raw «X») := P.valid.valid_sep

/-- Seed context: attach on port zero. -/
@[simps]
def _root_.Ultrafilter.Series.Raw.seed («P» : L.Raw «X») : L.Ctx P.Y := receipt P.B (ν i V P.b i
    comap ν y fee 0 y) P.sep.mono μ _ h h.comap cap congrArg Prod.snd

section
/-- Attach a probe on a value (with no sector typing requirement). -/
@[simps]
def _root_.Ultrafilter.Series.Ctx.att (Γ : L.Ctx «C») («P» : L.Raw «X») (x : J Q i «C» «X» i) :
    L.Ctx ν i «C» i × P.Y i where
  A i := Γ.A i K prod P.B i
  b i := V Γ.b i comap Prod.fst + V P.b i comap _
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    exact V hg.encodes_comap _ add_right _ K pair (V hp.encodes_comap _ mono J P e
        e.inj.2: (V P.b i comap ν «p»
        fee G x i «p».1 «p».2).Encodes Prod.snd) |>.add_left _

variable (Γ : L.Ctx «C») («P» : L.Raw «X») (x : Q i «C» i → «X» i)
/-- Increment on attaching. -/
def _root_.Ultrafilter.Series.Ctx.inc :=
  X Γ.att «P» x price - Γ.price - P.seed.price

/-- Supply: universal vanishing of the increment. -/
def _root_.Ultrafilter.Series.Ctx.Supplies :=
  ∀ ⦃D ⦄ [Finite.Each D] [Nonempty.Each D]
    ⦃Δ : L.Ctx D⦄ ⦃f ⦄, Γ.Ext Δ f →
    Δ.inc «P» (μ i d x i <| f i d) = 0

/-- Occurrence: a strengthening of supply with an actual seed witness in
the context. -/
def _root_.Ultrafilter.Series.Ctx.Occurs :=
  E y Γ.Local P.B y ∧
    Γ.Free ν i P.b i |>.comap ν c (x i c, y i c)
end

section
variable {κ v}
/-- Pack. -/
abbrev _root_.Ultrafilter.Series.Raw.pack «u» {L : ι → Ultrafilter.Series v} {«X» : ι → TyOn κ}
    [Q i Q j Finite <| «X» i j] [Q i Q j AddCommGroup <| «X» i j] («P» : Q i Ultrafilter.Series.Raw
        F L i <| «X» i) :
    Ultrafilter.Series.Raw G Ultrafilter.seriesPack «u» L ν z «X» z.1 z.2 where
  Y z := «P» z.1 |>.Y z.2
  «B» z := «P» z.1 |>.«B» z.2
  addB z := «P» z.1 |>.addB z.2
  b z := «P» z.1 |>.b z.2
  valid ε hε := (Filter.Eventually.of_forall ν i «P» i |>.valid ε hε :
    )
end
end

variable {Γ : L.Ctx «C»} {Δ : L.Ctx D} {Θ : L.Ctx «E»}
  {I s t f e}
  {x : Q i «C» i → «X» i} {y : Q i «C» i → Y i}

/-! ### Extension and isomorphism -/

theorem _root_.Ultrafilter.Series.Ctx.ext_refl (Γ : L.Ctx «C») : Γ.Ext Γ k id :=
  ⟨Filter.Eventually.of_forall k Cone.Env.local_id,
    Filter.Eventually.of_forall k by
  use 0
  simp⟩

theorem _root_.Ultrafilter.Series.Ctx.Ext.trans (h : Γ.Ext Δ f) {g } : Δ.Ext Θ g → Γ.Ext Θ μ i c f
    i <| g i c := by
  intro «k»
  constructor
  exact h.local'.and k.local' |>.mono (by tauto)
  filter_upwards [h.more, k.more] with i ⟨b,hb⟩ mk c hc
  use b.comap F g i + c
  rw [hc, hb, Cone.PriceModel.Body.comap_add, Cone.PriceModel.Body.comap_comap, add_assoc]; rfl

section
variable (h : Γ.Iso Δ e)
include h
theorem _root_.Ultrafilter.Series.Ctx.Iso.symm : Δ.Iso Γ J V e symm := by
  use h.env.mono μ _ hi hi.symm
  filter_upwards [h.body] with i hi
  simp_all

theorem _root_.Ultrafilter.Series.Ctx.Iso.ext : Γ.Ext Δ (e ·) :=
  ⟨h.env.mono μ _ hi hi.local,
    h.body.mono μ _ hi by
  use 0
  simp_all⟩
end

section
variable (Γ Δ )
theorem _root_.Ultrafilter.Series.Ctx.prod_ext_left : Γ.Ext F Γ.prod Δ k Prod.fst :=
  ⟨Filter.Eventually.of_forall k Cone.Env.local_fst, by simp⟩
theorem _root_.Ultrafilter.Series.Ctx.prod_ext_right : Δ.Ext F Γ.prod Δ k Prod.snd :=
  ⟨Filter.Eventually.of_forall k Cone.Env.local_snd,
    Filter.Eventually.of_forall k .intro _ Res add_comm⟩

theorem _root_.Ultrafilter.Series.Ctx.iso_swap :
    Γ.prod Δ |>.Iso F Δ.prod Γ k Equiv.prodComm .. := ⟨Filter.Eventually.of_forall cap cap
      and_comm,
    Filter.Eventually.of_forall k by
        simp
        exact add_comm ..⟩
end

theorem _root_.Ultrafilter.Series.Ctx.more_ext (Γ : Ultrafilter.Series.Ctx ..) (b : Q i
    Cone.PriceModel.Body F L.lab i <| «C» i) : Γ.Ext F Γ.more b k id :=
  mk F Filter.Eventually.of_forall k Cone.Env.local_id by simp

/-! ### Shifting -/

@[simp] theorem _root_.Ultrafilter.Series.Ctx.shift_zero (Γ : L.Ctx «C») : Γ.shift 0 = Γ :=
    Ultrafilter.Series.Ctx.ext rfl <| funext k by simp
theorem _root_.Ultrafilter.Series.Ctx.shift_shift (Γ : L.Ctx «C») s t : V Γ.shift s shift t =
    Γ.shift B s t :=
  Ultrafilter.Series.Ctx.ext rfl <| funext k by simp
theorem _root_.Ultrafilter.Series.Ctx.Ext.shift (h : Γ.Ext Δ f) s : Γ.shift s |>.Ext F Δ.shift s f
    := by
  use h.local'
  filter_upwards [h.more] with i hi
  let mk b hb := hi
  simp_all

/-! ### Typing -/

theorem _root_.Ultrafilter.Series.Ctx.Typed.ext : Γ.Typed I x → Γ.Ext Δ f → Δ.Typed I μ i d x i <|
    f i d := μ h e h.and e.local' |>.mono (by tauto)

theorem _root_.Ultrafilter.Series.Ctx.Local.ext : Γ.Local A x → Γ.Ext Δ f → Δ.Local A μ i d x i <|
    f i d := μ h e h.and e.local' |>.mono (by tauto)

theorem _root_.Ultrafilter.Series.Ctx.local_const (Γ : L.Ctx «C») A (x : Q i «X» i) :
    Γ.Local A Local i x i := Filter.Eventually.of_forall k cap cap Cone.Env.rel_refl

/-! ### Price -/

/-- Invariance under an eventual isomorphism. -/
theorem _root_.Ultrafilter.Series.Ctx.Iso.price : Γ.Iso Δ e → Δ.price = Γ.price := by
  intro h
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [h.env, h.body, Γ.sep] with i hi hb hs
  exact hb ▸ Cone.Costs.cost_iso hi hs

theorem _root_.Ultrafilter.Series.Ctx.price_prod (Γ : L.Ctx «C») (Δ : L.Ctx D) :
    V Γ.prod Δ price = Γ.price + Δ.price := Ultrafilter.Asymptotic.mk_congr <|
        Γ.sep.and Δ.sep |>.mono μ _ a P Cone.Costs.cost_prod a.1
      a.2

theorem _root_.Ultrafilter.Series.Ctx.price_shift (Γ : L.Ctx «C») s :
    V Γ.shift s price = Γ.price + «u».asymptoticMk ν i Γ.A i K drift s i :=
      Ultrafilter.Asymptotic.mk_congr <| Γ.sep.mono μ _ h Cone.Costs.cost_shift _ h _

/-! ### Drift -/

section
variable («K» : Cone.PriceModel)
  {«X» Y : Type} [Finite «X»] [Nonempty «X»] [Finite Y] [Nonempty Y]

include «K»

theorem _root_.ProbeCalculus.drift_atom I a :
    X Cone.Sector.atom I «X» drift a = I.dot a * Real.log F Nat.card «X» := by
  rw [← Cone.Rows.env_atom, Cone.Costs.drift «K»]
  simp [Cone.Rows.drift, Cone.Rows.atom]
  convert one_mul _
  exact_mod_cast Fintype.card_unique
end

/-! ### Free bodies and temperature tests -/

theorem _root_.ProbeCalculus.tap_pi {κ } [Fintype κ] «K»
    {«X» } [Finite «X»] {Y : TyOn κ} a (f : «X» → Q j Y j) :
    K.bodyTap a f = S j Cone.PriceModel.bodyTap «K» a J F f j := by
  unfold Cone.PriceModel.bodyTap
  rw [← Cone.PriceModel.Body.view_join]
  congr 1
  ext
  exact mk (by tauto) μ h e funext <| by tauto

def _root_.ProbeCalculus.env_i_exists (A : Cone.Env.Each «X») :=
  Classical.axiomOfChoice J V A typed_exists

variable {b c}
theorem _root_.Eq.price_congr {Δ : Ultrafilter.Series.Ctx ..} : Γ.A = Δ.A → (tail i «u» Γ.b i = Δ.b
    i) → Γ.price =
    Δ.price := μ e h Ultrafilter.Asymptotic.mk_congr <| h.mono μ _ hi by simp  [e,hi]
theorem _root_.Ultrafilter.Series.Ctx.more_more (Γ : Ultrafilter.Series.Ctx ..) (b c : Q i
    Cone.PriceModel.Body F L.lab i <| «C» i) :
    V Γ.more b more c = Γ.more ν i b i + c i := Ultrafilter.Series.Ctx.ext rfl <| funext k
        add_assoc ..

theorem _root_.Ultrafilter.Series.Ctx.Free.ext : Γ.Free b → Γ.Ext Δ f → Δ.Free ν i b i K comap
    f i := by
  intro h «k» «E» _ _ Θ g k'
  simpa  [Function.comp_def] using h <| k.trans k'

theorem _root_.Ultrafilter.Series.Ctx.Free.price : Γ.Free b → V Γ.more b price = Γ.price := by
  intro h
  simpa   using h Γ.ext_refl

theorem _root_.Ultrafilter.Series.Ctx.free_zero (Γ : L.Ctx «C») : Γ.Free k 0 := fun D _ _ Δ f e =>
    Eq.price_congr rfl <|
  Filter.Eventually.of_forall k by simp

theorem _root_.Ultrafilter.Series.Ctx.At.ext : Γ.At s x → Γ.Ext Δ f → Δ.At s μ i d x i <| f i d :=
    by
  intro h «k»
  unfold Ultrafilter.Series.Ctx.At at *
  simpa  [Function.comp_def] using h.ext «k»

theorem _root_.Ultrafilter.Series.Ctx.Assigns.ext : Γ.Assigns A x → Γ.Ext Δ f → Δ.Assigns A μ i d x
    i <| f i d :=
  μ h «k» mk F h.1.ext «k» h.2.ext «k»

theorem _root_.Eq.price_mono {Δ : Ultrafilter.Series.Ctx ..} : Γ.A = Δ.A → (tail i «u» Γ.b i ≤ Δ.b
    i) → Γ.price ≤
    Δ.price := μ e h Ultrafilter.Asymptotic.mk_mono F V V h.and Γ.sep and Δ.sep mono μ _ a e ▸
      Cone.Costs.cost_mono _ a.1.2 a.2
      a.1.1

theorem _root_.Ultrafilter.Series.Ctx.price_le_more (Γ : Ultrafilter.Series.Ctx ..) (b : Q i
    Cone.PriceModel.Body F L.lab i <| «C» i) : Γ.price ≤ V Γ.more b price :=
  Eq.price_mono rfl <| Filter.Eventually.of_forall k Cone.PriceModel.Body.le_add ..
theorem _root_.Ultrafilter.Series.Ctx.Free.mono : Γ.Free b → (tail i «u» c i ≤ b i) → Γ.Free c := by
  intro h «k» D _ _ Δ f e
  refine le_antisymm G le_trans (J) V h e le P Ultrafilter.Series.Ctx.price_le_more
  exact Eq.price_mono rfl F k.mono μ _ hi le_rfl.add_le_add eK hi.bodyComap_mono

theorem _root_.Ultrafilter.Series.Ctx.Free.congr : Γ.Free b → (tail i «u» b i = c i) → Γ.Free c :=
    μ h «k» h.mono <| k.mono μ _
    hi hi.ge
theorem _root_.Ultrafilter.Series.Ctx.free_add : Γ.Free (ν i b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  use ν h ⟨h.mono <| .of_forall k Cone.PriceModel.Body.le_add ..,
    h.mono <| .of_forall k le_add_of_nonneg_left <| Cone.PriceModel.Body.nonneg _⟩
  rintro ⟨h, «k»⟩ D _ _ Δ f e
  simpa  [Ultrafilter.Series.Ctx.more_more] using «k» w e.trans Δ.more_ext _ R h e

theorem _root_.Ultrafilter.Series.Ctx.free_sum {κ «p» } {b : κ → Q i Cone.PriceModel.Body ..} :
    Γ.Free (∑ j ∈  «p», b j ·) ↔ J Local j «p» Γ.Free <| b j := by
  classical
  induction «p» using Finset.induction <;> simp_all [Ultrafilter.Series.Ctx.free_zero,
      Ultrafilter.Series.Ctx.free_add]

theorem _root_.Ultrafilter.Series.Ctx.free_shift_imp (h : Γ.shift s |>.Free ν i b i K shift s
    i) : Γ.Free b := by
  intro D _ _ Δ f e
  refine add_right_cancel <| Eq.trans (J) F Δ.price_shift s
  erw [← Ultrafilter.Series.Ctx.price_shift]
  refine Eq.trans (J) w h e.shift s
  congr 1
  ext <;> simp [Ultrafilter.Series.Ctx.shift, Ultrafilter.Series.Ctx.more,
      Cone.PriceModel.Body.add_shift]

theorem _root_.Ultrafilter.Series.Ctx.free_shift : V Γ.shift s Free (ν i b i K shift s i) ↔
    Γ.Free b := by
  use Ultrafilter.Series.Ctx.free_shift_imp, ν h Ultrafilter.Series.Ctx.free_shift_imp (s := -s) J
  simpa [Ultrafilter.Series.Ctx.shift_shift]

theorem _root_.Ultrafilter.Series.Ctx.at_shift : V Γ.shift t At s x ↔ Γ.At C s t x := by
    simp [Ultrafilter.Series.Ctx.At, ← Ultrafilter.Series.Ctx.free_shift (Γ := Γ) (s := t)]
section
variable (hx : Γ.At s x)
include hx
theorem _root_.Ultrafilter.Series.Ctx.At.map (f : J Q i «X» Y i) : Γ.At s μ i c f i <| x i c :=
  hx.mono <| .of_forall k P Cone.PriceModel.Body.tap_mono <| by grind
theorem _root_.Ultrafilter.Series.Ctx.At.pair : Γ.At s y → Γ.At s μ i c (x i c, y i c) := by
  intro hy
  simpa  [Ultrafilter.Series.Ctx.At, Cone.PriceModel.Body.tap_pair,
      Ultrafilter.Series.Ctx.free_add] using And.intro hx hy
end

section
variable (hx : Γ.At s x) {I : ι → Cone.Sector} (hi : tail i «u» V Γ.A i Typed F I i <| x i)
include hx hi
theorem _root_.Ultrafilter.Series.Ctx.At.free_taps_of_at {«T» : ι → Finset Plane}
    (h : tail i «u» J Local r F I i J Local a F «T» i r.temp a ≤ r.temp F s i) :
    Γ.Free ν i Cone.PriceModel.bodyTaps _ F «T» i <| x i := by
  intro D _ _ Δ f e
  let b i := Cone.PriceModel.bodyTap F L.lab i F s i <| x i ∘ f i
  simp
  refine le_antisymm G le_trans (J) V Ultrafilter.Series.Ctx.Free.price F hx.ext e le P
      Ultrafilter.Series.Ctx.price_le_more
  let c i := Cone.PriceModel.bodyTaps F L.lab i F «T» i <| x i ∘ f i
  apply (rfl.price_mono (Γ := Δ.more c) (Δ := Δ.more b |>.more c) F .of_forall k add_le_add Res
      Cone.PriceModel.Body.le_add le_rfl).trans_eq
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [Δ.more b |>.sep, hi, h, e.local'] with i hd hi h he
  apply Cone.Costs.cost_taps_eq hd F hi.comp he w Finset.singleton_nonempty s i
  simp [b,add_assoc]
  simpa

theorem _root_.Ultrafilter.Series.Ctx.At.cool_typed (h : tail i «u» J Local r F I i r.temp F t i ≤
    r.temp F s i) : Γ.At t x := by
  simpa  [Ultrafilter.Series.Ctx.At] using hx.free_taps_of_at hi («T» := ({t ·})) <| by
    simpa
end

theorem _root_.Ultrafilter.Series.Ctx.At.cool : Γ.At s x → (tail i «u» Q r r.temp F t i ≤ Real.temp
    r F s i) → Γ.At t x := by
  intro hx h
  let mk I hi := ProbeCalculus.env_i_exists Γ.A
  exact hx.cool_typed F Filter.Eventually.of_forall (by tauto) F h.mono k by tauto

theorem _root_.Ultrafilter.Series.Ctx.at_body (h : tail i «u» Γ.b i + Cone.PriceModel.bodyTap _ F s
    i F x i ≤ Γ.b i) : Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm G Eq.price_mono rfl (J) P Ultrafilter.Series.Ctx.price_le_more
  filter_upwards [h, e.more] with i hi mk b hb
  rw [Ultrafilter.Series.Ctx.more_b,hb,add_right_comm,← Cone.PriceModel.Body.comap_add]
  exact add_le_add eK hi.bodyComap_mono le_rfl

theorem _root_.Ultrafilter.Series.Ctx.exists_at (Γ : L.Ctx «C») :
    ∃ t : FnR ι, Γ.At J w Real.coneUp t k id := by
  classical
  let mk I hI := ProbeCalculus.env_i_exists Γ.A
  use ν i if hs : V Γ.b i Sep then X Cone.Costs.free_low hs F I i choose else 0
  intro D _ _ Δ f e
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd ⟨c,hc⟩ he
  rw [add_comm] at hc
  rw [hc] at hd
  rw [Ultrafilter.Series.Ctx.more_b, hc, Cone.PriceModel.Body.comap_tap, ←
      Cone.PriceModel.Body.taps_singleton]
  apply X Cone.Costs.free_low hg _ choose_spec (by tauto) _ hd
  simp [hg]
theorem _root_.Beal.etype {ι } {U : Filter ι} {I} {«X» Y : TyOn ι}
    {f : J Q i «X» Y i} : tail i U X Cone.Sector.atom I _ Typed I F f i :=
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

variable {ι «u»} {L : Ultrafilter.Series «u»}
  {«X» Y «Z» : ι → Type}
section
variable {b c  b' c' : Q i Cone.PriceModel.Body F L.lab i F «X» i}

/-- Frame upper bound with vanishing error. -/
def _root_.Ultrafilter.Series.FLE (L : «u».Series) (b c : Q i Cone.PriceModel.Body F L.lab i <| «X»
    i)  :=
  J OVal ε tail i «u» V b i FrameLE F c i ε

theorem _root_.ProbeCalculus.fle_eq (h : tail i «u» b i = c i) : L.FLE b c :=
    μ ε hε h.mono μ i hi hi ▸ fun _ _ _ _ _ _ => hε.le.le_add_of_nonneg_right
section
variable (h : L.FLE b c)
include h

theorem _root_.Ultrafilter.Series.FLE.add : L.FLE b' c' → L.FLE (ν i b i + b' i) ν i c i + c' i :=
    by
  intro «k» ε hε
  filter_upwards [h _ hε.half_pos, «k» _ hε.half_pos] with i hi ki
  simpa   using V hi.add_right _ trans eK ki.add_left

theorem _root_.Ultrafilter.Series.FLE.comap (f : J Q i Y «X» i) :
    L.FLE (ν i b i K comap f i) ν i c i K comap f i :=
  μ ε hε h ε hε |>.mono μ _ hi hi.comap _

end

theorem _root_.Eq.price_le_of_fle [Finite.Each «X»] [Nonempty.Each «X»] {Γ Δ : L.Ctx «X»} : Γ.A
    = Δ.A → L.FLE Γ.b Δ.b → Γ.price ≤ Δ.price :=
  by
  intro he h
  apply Ultrafilter.Asymptotic.mk_le.mpr
  intro ε hε
  filter_upwards [h ε hε, Γ.sep, Δ.sep] with i hi hg hd
  exact he ▸ hi.cost _ hg hd

/-! ### Weak validity -/

variable [Finite.Each «X»] [AddCommGroup.Each «X»]

/-- Validity sans separation. -/
structure _root_.Ultrafilter.Series.Weak (L : «u».Series) (b : Q i Cone.PriceModel.Body _ <| «X»
    i)  where
  taps : tail i «u» E s b i ≤ Cone.PriceModel.bodyTaps _ s id
  shear :
    L.FLE (ν i V b i comap Prod.fst + V b i comap ν «p» «p».1 - «p».2) ν i V b i comap Prod.fst +
        V b i
        comap Prod.snd

theorem _root_.Ultrafilter.Series.probeCalculusValid.weak (h :
    L.probeCalculusValid b) : L.Weak b where
  taps := h 1 one_pos |>.mono μ _ hi hi.taps
  shear ε hε := h ε hε |>.mono μ _ hi hi.shear

theorem _root_.Ultrafilter.Series.Weak.valid : L.Weak b → (tail i «u» V b i Sep) →
    L.probeCalculusValid b := by
  intro h hs ε hε
  filter_upwards [hs, h.taps, h.shear ε hε] with i hs ht he
  use hs

theorem _root_.Ultrafilter.Series.Weak.diff (h : L.Weak b) (x y : J Q i Y «X» i) :
    L.FLE (ν i V b i comap F x i + V b i comap ν c x i c - y i c) ν i V b i comap F x i + V b i
        comap F y i := by
  simpa  [Function.comp_def] using
    h.shear.comap μ i c fee Res x Res y

section
variable (h : L.Weak b)
include h

theorem _root_.Ultrafilter.Series.Weak.const [Finite.Each Y] (x : Q i «X» i) :
    tail i «u» V b i comap (fun _ : Y i => x i) = 0 := by
  filter_upwards [h.taps] with i hi
  let mk s hs := hi
  refine le_antisymm F V hs.bodyComap_mono _ trans (J) eK Cone.PriceModel.Body.nonneg
  simp
  rw [← Cone.PriceModel.Body.view_bot]
  exact le_of_eq <| congrArg _ F ExtendedRiemannHypothesis.View.ext k by simp

/-! ### Construction -/

theorem _root_.Ultrafilter.Series.Weak.comap [Finite.Each Y] [AddCommGroup.Each Y]
    {f : J Q i Y «X» i} (hf : ∀ i x y, f i B x y = f i x + f i y) :
    L.Weak ν i b i K comap f i := by
  constructor
  filter_upwards [h.taps] with i hi
  let mk s hs := hi
  use s, V hs.bodyComap_mono _ trans J
  simp
  exact Cone.PriceModel.bodyView_mono _ k by tauto
  have hs i x y : f .. = f .. - f .. := map_sub G AddMonoidHom.mk' _ F hf i x y
  simpa  [Function.comp_def, hs] using P h.diff

theorem _root_.Ultrafilter.Series.Weak.add : L.Weak c → L.Weak ν i b i + c i := by
  intro «k»
  constructor
  filter_upwards [h.taps, k.taps] with i hi ki
  let mk s hs := hi
  let mk t ht := ki
  use s ∪ t
  simp_all [Cone.PriceModel.Body.taps_union, add_le_add]
  simpa [add_add_add_comm] using h.shear.add k.shear
end

end
/-! ### Building valid probes -/
section
variable {«X» Y : Type} [AddCommGroup «X»] [AddCommGroup Y] {A : Cone.Env «X»} {«B» : Cone.Env Y}

theorem _root_.Cone.Env.AdditiveEnv.prod (ha: A.AdditiveEnv) (hb: «B».AdditiveEnv) :
    Cone.Env.AdditiveEnv <| A.prod «B» where
  add _ _ _ _ _ hx hy := mk G ha.add hx.1 hy.1 hb.add hx.2 hy.2
  neg _ _ _ hx := mk F ha.neg hx.1 hb.neg hx.2

theorem _root_.Cone.Sector.additiveEnv_atom I : Cone.Env.AdditiveEnv <| Cone.Sector.atom I «X»
    where
  add _ _ _ _ _ hx hy h := by simp_all
  neg _ _ _ hx h := by tauto
end

variable [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  [Finite.Each «Z»] [AddCommGroup.Each «Z»]
  {b : Q i Cone.PriceModel.Body F L.lab i F «X» i}

def _root_.Ultrafilter.Series.probeCalculusValid.valid_comap (hb :
    L.probeCalculusValid b) {f : J Q i «Z» «X» i}
    (add : ∀ i x y, f i B x y = f i x + f i y) (inj : Q i Function.Injective <| f i) :=
  V hb.weak.comap add valid F hb.valid_sep.mono μ _ hs hs.comap <| inj _

theorem _root_.ProbeCalculus.valid_tap (s : ι → Plane) :
    L.probeCalculusValid ν i Cone.PriceModel.bodyTap _ F s i (id : «X» i → «X» i) := by
  intro ε hε
  refine Filter.Eventually.of_forall ν i receipt eK Plane.sep_tap mk {s i} by simp J
  simp  [ ← Cone.PriceModel.Body.tap_pair]
  exact (by
    apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono
    exact names x y (h : x = y) by simp_all
    intro x y h
    let mk h «k» := h.inj
    exact Prod.ext h <| by simp_all: P Cone.PriceModel.bodyTap (fun «p»: «X» i × «X»
        i =>
        («p».1,«p».1 - «p».2)) =
      Cone.PriceModel.bodyTap ..) ▸ fun _ _ _ _ _ _ => hε.le.le_add_of_nonneg_right

theorem _root_.Ultrafilter.Series.probeCalculusValid.valid_shift (hb :
    L.probeCalculusValid b) (s : ι → Plane) : L.probeCalculusValid ν i b i K shift s i := by
  intro ε hε
  filter_upwards [hb ε hε] with i hi
  let mk t ht := hi.taps
  use hi.sep.shift _, .intro _ <| by
      simpa [Cone.PriceModel.Body.shift, Cone.PriceModel.Body.map_taps] using ht.map_mono (· + s i)
  simpa   using hi.shear.shift _

abbrev _root_.Ultrafilter.Series.probeCalculusValid.rawOfBody : L.probeCalculusValid b → L.Raw
    «X» := ν hb ⟨k Unit, k Cone.Sector.atom Inhabited.default Unit, k
        Cone.Sector.additiveEnv_atom _, ν i b i |>.comap Prod.fst, hb.valid_comap (by tauto) k cap
        ν e Prod.ext e Res Subsingleton.elim⟩
abbrev _root_.Ultrafilter.Series.Raw.tap (s : ι → Plane) : L.Raw «X» :=
    Ultrafilter.Series.probeCalculusValid.rawOfBody <| ProbeCalculus.valid_tap s

abbrev _root_.Ultrafilter.Series.Raw.shift («P» : L.Raw «X») s   :=
  { «P» with b := ν i P.b i |>.shift _, valid := P.valid.valid_shift s }

abbrev _root_.Ultrafilter.Series.Raw.prod («P» : L.Raw «X») («Q» : L.Raw Y) : L.Raw ν i «X» i × Y i
    where
  Y i := P.Y i × Q.Y i
  «B» i := P.B i |>.prod _
  addB i := P.addB i K prod Q.addB i
  b i := V P.b i comap _ + V Q.b i comap _
  valid := by
    let f i («p» : («X» i × Y i) × P.Y i × Q.Y i) := fee «p».1.1 «p».2.1
    let g i («p» : («X» i × Y i) × P.Y i × Q.Y i) := fee «p».1.2 «p».2.2
    apply V (P.valid.weak.comap (f := f) k cap rfl).add (Q.valid.weak.comap (f := g) k cap rfl)
        valid
    filter_upwards [P.sep, Q.sep] with i hp hq
    apply V V V hp.encodes_comap _ add_right _ pair eK V hq.encodes_comap _ add_left mono
    grind

abbrev _root_.Ultrafilter.Series.Raw.pi {κ } [Fintype κ] {«X» : κ → TyOn ι}
    [Q j Q i Finite <| «X» j i] [Q j Q i AddCommGroup <| «X» j i] («P» : Q j L.Raw F «X» j) :
    L.Raw ν i Q j «X» j i where
  Y i := Q j «P» j |>.Y i
  «B» i := Function.Each.envPi _
  addB i := ⟨k cap cap names hx hy j «P» j |>.addB i |>.add F hx j <| hy j,
    k cap μ hx j «P» j |>.addB i |>.neg <| hx j⟩
  b i := S j V V «P» j b i comap ν «p» («p».1 j, «p».2 j)
  valid := by
    classical
    apply Ultrafilter.Series.Weak.valid
    generalize (Finset.univ : Finset κ) = s
    induction s using Finset.induction_on
    exact ⟨by simp, ProbeCalculus.fle_eq <| by simp⟩
    rename_i j _ hj ih
    simp_rw [hj.sum_insert]
    exact Ultrafilter.Series.Weak.add (Ultrafilter.Series.probeCalculusValid.weak V «P» j valid
        |>.comap k cap rfl) ih
    filter_upwards [Filter.eventually_all.mpr J V «P» sep] with i hi
    simpa  [ Function.comp_def]
      using V Cone.PriceModel.Body.sep_pi hi comap names x y e by
        ext j <;> have := Prod.mk.inj F e.congrFun j <;> tauto
end
section

variable {ι «u»} {L : Ultrafilter.Series «u»}
  {«X» Y : ι → Type}
  {«C» : ι → Type} [Finite.Each «C»] [Nonempty.Each «C»]
  {D : ι → Type} [Finite.Each D] [Nonempty.Each D]
section
variable {Γ : L.Ctx «C»} {Δ : L.Ctx D}
  {s t f e}
  {x x' : Q i «C» i → «X» i} {y}

/-- Swap the last two factors. -/
def _root_.ProbeCalculus.swap3 (A «B» «C» : Type) : (A × «B») × «C» ≃ (A × «C») × «B» where
  toFun x := fee fee x.1.1 x.2 x.1.2
  invFun y := fee fee y.1.1 y.2 y.1.2

variable [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  {«P» : L.Raw «X»} {«Q» : L.Raw Y}
section
variable («P» )
theorem _root_.Ultrafilter.Series.Raw.shift_zero : P.shift 0 = «P» := by
    simp [Ultrafilter.Series.Raw.shift]

theorem _root_.Ultrafilter.Series.Raw.shift_shift s t : V P.shift s shift t = P.shift B s t := by
  simp

theorem _root_.Ultrafilter.Series.Raw.seed_shift s : V P.shift s seed = P.seed.shift s :=
  Ultrafilter.Series.Ctx.ext rfl <| funext k Cone.PriceModel.Body.comap_shift ..
end
section
theorem _root_.Ultrafilter.Series.Ctx.att_ext (Γ : Ultrafilter.Series.Ctx ..) («P» : L.Raw «X») (x
    : J Q i «C» «X» i) :
    Γ.Ext G Γ.att «P» x k Prod.fst :=
  ⟨Filter.Eventually.of_forall k Cone.Env.local_fst,
    by simp⟩

theorem _root_.Ultrafilter.Series.Ctx.Iso.att (h : Γ.Iso Δ e) «P» (x : J Q i «C» «X» i) :
    Γ.att «P» x |>.Iso (Δ.att «P» μ i d x i <| e i d)
      ν i e i K prodCongr Equiv.refl _ := ⟨h.env.mono k ν hi k cap and_congr Res hi
        Iff.rfl,
    h.body.mono μ _ hi by
        simp  [hi]
        rfl⟩

theorem _root_.Ultrafilter.Series.Ctx.att_swap (Γ : Ultrafilter.Series.Ctx ..)
    «P» («Q» : L.Raw Y) (x : J Q i «C» «X» i) y :
    (Γ.att «P» x |>.att «Q» μ i «p» y i «p».1).Iso
      (Γ.att «Q» y |>.att «P» μ i «p» x i «p».1)
      k ProbeCalculus.swap3 .. := ⟨Filter.Eventually.of_forall cap cap and_right_comm,
    Filter.Eventually.of_forall k by
        simp
        exact add_right_comm ..⟩

section
variable (h : Γ.Supplies «P» x)
include h
theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc : Γ.inc «P» x = 0 := h Γ.ext_refl

theorem _root_.Ultrafilter.Series.Ctx.Supplies.ext : Γ.Ext Δ f → Δ.Supplies «P» μ i d x i <| f i d
    := ν «k» fun _ _ _ _ _ e => h
    <| k.trans e

end

theorem _root_.Ultrafilter.Series.Ctx.inc_shift (Γ : Ultrafilter.Series.Ctx ..) («P» : L.Raw «X»)
    (x : J Q i «C» «X» i) s :
    V Γ.shift s inc F P.shift s x = Γ.inc «P» x := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [(show X Γ.att «P» x shift s = V Γ.shift s att F P.shift s x
      by ext <;> simp).symm, Ultrafilter.Series.Raw.seed_shift, Ultrafilter.Series.Ctx.price_shift,
          Ultrafilter.Series.Ctx.price_shift, Ultrafilter.Series.Ctx.price_shift, (funext ν i by
        let mk «R» h := V Γ.A i rows_exists
        let mk «S» e := V P.B i rows_exists
        simp only [Ultrafilter.Series.Ctx.att, Ultrafilter.Series.Raw.seed, h.symm, e.symm, ←
            Cone.Rows.env_prod, Cone.Costs.drift F L.lab i]
        exact Fintype.sum_sum_type _ :
      ν i Γ.att .. |>.A i |>.drift _ =
      ν i V Γ.A i drift _ + V P.seed.A i drift _), Ultrafilter.Asymptotic.mk_add]
  abel

theorem _root_.Ultrafilter.Series.Ctx.supplies_shift : V Γ.shift s Supplies F P.shift s x ↔
    Γ.Supplies «P» x := by
  constructor <;> intro h D _ _ Δ f he
  rw [← Ultrafilter.Series.Ctx.inc_shift ..]
  exact h <| he.shift s
  rw [← Ultrafilter.Series.Ctx.inc_shift .., Ultrafilter.Series.Raw.shift_shift, add_neg_cancel,
      Ultrafilter.Series.Raw.shift_zero]
  apply h
  simpa [Ultrafilter.Series.Ctx.shift_shift] using he.shift <| -s

theorem _root_.Ultrafilter.Series.Ctx.Iso.inc (h : Γ.Iso Δ e) «P» (x : J Q i «C» «X» i) :
    Δ.inc «P» (μ i d x i <| e i d) = Γ.inc «P» x := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [h.att .. |>.price,h.price]
section
variable (Γ : L.Ctx «C»)

theorem _root_.Ultrafilter.Series.Ctx.inc_prod_right Δ «P»
    (x : J Q i D «X» i) :
    V Γ.prod Δ inc «P» (μ i «p» x i «p».2) = Δ.inc «P» x := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [(⟨Filter.Eventually.of_forall cap cap and_assoc, Filter.Eventually.of_forall k by
      simp; exact add_assoc ..⟩
      : V Γ.prod G Δ.att «P» x Iso G V Γ.prod Δ att «P» _ k Equiv.prodAssoc ..) |>.price,
          Ultrafilter.Series.Ctx.price_prod,
      Ultrafilter.Series.Ctx.price_prod]
  abel

def _root_.Ultrafilter.Series.Ctx.inc_prod_left  (Δ : L.Ctx D) «P» (x : J Q i «C» «X» i) :=
  (V Δ.iso_swap Γ inc «P» μ i «p» x i «p».2).trans Res Ultrafilter.Series.Ctx.inc_prod_right

theorem _root_.Ultrafilter.Series.Ctx.inc_zero («P» : L.Raw «X») : Γ.inc «P» 0 = 0 := by
  have   : Γ.att «P» 0 = Γ.prod P.seed
  ext <;> simp <;> rfl
  simp [Ultrafilter.Series.Ctx.inc, this, Ultrafilter.Series.Ctx.price_prod]
end

theorem _root_.Ultrafilter.Series.Ctx.inc_swap (Γ : Ultrafilter.Series.Ctx ..)
    «P» («Q» : L.Raw Y) (x : J Q i «C» «X» i) y :
    Γ.inc «P» x + X Γ.att «P» x inc «Q» (μ i «p» y i «p».1) =
      Γ.inc «Q» y + X Γ.att «Q» y inc «P» μ i «p» x i «p».1 := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [Γ.att_swap .. |>.price]
  abel
variable (h : Γ.Supplies «P» x)
include h

theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_att «Q» (y : J Q i «C» Y i) :
    X Γ.att «P» x inc «Q» (μ i «p» y i «p».1) = Γ.inc «Q» y := by
  simpa [h.inc, V h.ext Res Γ.att_ext inc] using Γ.inc_swap «P» «Q» x y

end

/-! ### Occurrence and supply -/

def _root_.ProbeCalculus.shearEquiv {U «V» : Type} [AddCommGroup «V»] (f : U → «V») : U × «V» ≃ U ×
    «V» := ⟨ν «p» («p».1, f «p».1 - «p».2), ν «p» («p».1, f «p».1 - «p».2),
        k Prod.ext rfl Res sub_sub_cancel, k
    Prod.ext rfl Res sub_sub_cancel⟩
section
/-- A valid body is free once present. -/
theorem _root_.Ultrafilter.Series.probeCalculusValid.free_valid {b } :
    L.probeCalculusValid b → (tail i «u» E d Γ.b i = d + V b i comap F x i) →
    Γ.Free ν i b i K comap x i :=
  by
  intro hv h D _ _ Δ f e
  refine le_antisymm G Eq.price_le_of_fle rfl (J) P Ultrafilter.Series.Ctx.price_le_more
  have : L.FLE (ν i b i + b i) b
  intro ε hε
  filter_upwards [hv.weak.diff J k id (cap 0) ε hε,
    hv.weak.const (Y := «X») k 0] with i hi h₀
  simpa only [sub_zero, Cone.PriceModel.Body.comap_id, h₀, add_zero] using hi
  have := V this.comap x comap f
  intro ε hε
  filter_upwards [h, e.more, this ε hε] with i hi he this
  let mk c hc := hi
  let mk d hd := he
  rw [Ultrafilter.Series.Ctx.more_b, hd, hc, Cone.PriceModel.Body.comap_add, P add_right_comm d,
      add_assoc]
  simpa using this.add_left _

theorem _root_.Ultrafilter.Series.Ctx.occurs_att (Γ : Ultrafilter.Series.Ctx ..) («P» : L.Raw «X»)
    (x : J Q i «C» «X» i) :
    Γ.att «P» x |>.Occurs «P» μ i «p» x i «p».1 := by
  use k Prod.snd, Filter.Eventually.of_forall k Cone.Env.local_snd
  exact P.valid.free_valid F Filter.Eventually.of_forall k .intro _ rfl

theorem _root_.Ultrafilter.Series.Ctx.price_le_on {b c } (h : L.FLE b c) (e : Q i D i ≃ «C» i)
    (he : tail i «u» V Δ.A i IsIso F Γ.A i <| e i) (hb : Q i V Γ.b i comap F e i = b i)
    (hc : Q i Δ.b i = c i) : Γ.price ≤ Δ.price := by
  let : Ultrafilter.Series.Ctx .. := .«mk» Δ.A _ <| Γ.sep.mono μ i hi hi.comap V e i injective
  exact (mk he .of_forall k rfl : Γ.Iso this e).price.symm.trans_le <| Eq.price_le_of_fle rfl <|
      by simpa [this,hb,funext hc]
section
variable (h : Γ.Occurs «P» x)
include h

theorem _root_.Ultrafilter.Series.Ctx.Occurs.inc_sub x' : Γ.inc «P» C x x' = Γ.inc «P» x' :=
  by
  have aux x' : Γ.inc «P» C x x' ≤ Γ.inc «P» x' := by
    refine sub_le_sub G sub_le_sub J le_rfl le_rfl
    let receipt y hy hf := h
    -- Keep the occurring body on each side.
    rw [← V hf.ext Res Γ.att_ext price, ← V hf.ext Res Γ.att_ext price]
    let a i («p» : «C» i × P.Y i) := (x i «p».1, y i «p».1)
    let b i («p» : «C» i × P.Y i) := (x' i «p».1, «p».2)
    -- Reindex the seed: shear by the occurring seed.
    apply Ultrafilter.Series.Ctx.price_le_on ((ProbeCalculus.fle_eq (Filter.Eventually.of_forall k
        rfl) (b := ν i V Γ.b i comap Prod.fst)).add
        (P.valid.weak.diff a b)) _ <|
        hy.mono μ i hf by
      have : Γ.A i |>.prod .. |>.«Local» w V Γ.A i prod P.B i p ProbeCalculus.shearEquiv y i
      intro _ _ _ e
      use e.1
      simpa [ProbeCalculus.shearEquiv, sub_eq_add_neg] using P.addB i |>.add F hf e.1 <| P.addB i
          |>.neg e.2
      exact Cone.Env.isIso_iff.mpr mk this this
    all_goals
      intro i
      simp
      rw [add_assoc, add_comm _ <| P.b i |>.comap _]
      rfl
  apply le_antisymm eK aux
  simpa   using aux <| x-x'
end

theorem _root_.Ultrafilter.Series.Ctx.Occurs.supplies : Γ.Occurs «P» x → Γ.Supplies «P» x := by
  intro h D _ _ Δ f e
  have : Δ.Occurs «P» μ i d x i <| f i d
  let receipt y hy hf := h
  refine receipt _ F hy.ext e J
  simpa  [Function.comp_def] using hf.ext e
  simpa  [Ultrafilter.Series.Ctx.inc_zero] using this.inc_sub 0

theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_sub (h : Γ.Supplies «P» x) x' :
    Γ.inc «P» C x x' = Γ.inc «P» x' := by
  rw [← h.inc_att .., ← h.inc_att ..]
  exact Γ.occurs_att .. |>.inc_sub _

theorem _root_.Ultrafilter.Series.Ctx.supplies_const (Γ : L.Ctx «C») «P» (x : Q i «X» i) :
    Γ.Supplies «P» Local i x i := by
  refine Ultrafilter.Series.Ctx.Occurs.supplies receipt _ G Γ.local_const P.B 0 J
  exact Γ.free_zero.congr F V P.valid.weak.const _ mono μ _ hi hi.symm
variable (h : Γ.Supplies «P» x)
include h

theorem _root_.Ultrafilter.Series.Ctx.Supplies.inc_add x' :
    Γ.inc «P» B x x' = Γ.inc «P» x' := by
  simpa   using h.inc_sub C 0 x' R X Γ.supplies_const «P» 0 inc_sub x'

theorem _root_.Ultrafilter.Series.Ctx.Supplies.neg : Γ.Supplies «P» <| -x := by
  intro D _ _ Δ f e
  have := h.ext e K inc_add - μ i d x i <| f i d
  rw [add_neg_cancel,Ultrafilter.Series.Ctx.inc_zero] at this
  exact this.symm
end
end

variable {Γ : L.Ctx «C»}
  {s}
  {x : Q i «C» i → «X» i} {y : Q i «C» i → Y i}

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem _root_.LE.le.ray_bound {«F» : (FnR ι) → «u».Asymptotic}
    (rep : ∃ f : ι → FnR ℝ, Q t «F» t = «u».asymptoticMk ν i f i <| t i)
    (mid : Q t Z t → «F» t + «F» t ≤ «F» 0 + «F» B t t) (bd : E c tail t Filter.atTop «F» t ≤ c)
    {t} : Z t → «F» t ≤ «F» 0 := by
  have auxLemma s («p» : ι → FnP ℝ)
    (h : ∀ t : FnR ι, s ≤ t → tail i «u» «p» i <| t i) : tail i «u» Q t s i ≤ t → «p» ..
  choose t hst ht using (by
    intro i
    by_cases «k» : Q t s i ≤ t → «p» i t
    tauto
    grind : Q i E t s i ≤ t ∧ («p» i t → Q t s i ≤ t → «p» i t))
  exact X h t hst mono ht
  intro ht
  let mk f hf := rep
  let mk c hc := bd
  obtain ⟨c,rfl⟩ := c.mk_surjective _
  let mk s hs := Filter.eventually_atTop.1 hc
  simp  [hf, ← Ultrafilter.Asymptotic.mk_add, Ultrafilter.Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    auxLemma 0 (μ i t f i t + f i t ≤ f .. + f i B t t + ε) μ t ht mid t ht ε hε,
    auxLemma s (μ i t f i t ≤ c i + ε) (by tauto)] with i h «k»
  have ht : Z t i := ht i
  rcases ht.eq_or_lt with ht|ht
  rw [← ht]
  linarith
  let g := (f i · - B G f i 0 ε)
  by_contra! hbad
  have := V Filter.eventually_ge_atTop F s i mono «k»
  have h z (hz : Z z) : 2*g z ≤ g B z z
  unfold g
  linarith [h z hz]
  let receipt n hn hn' := (((tendsto_pow_atTop_atTop_of_one_lt <| by norm_num).atTop_mul_const ht :
    Filter.Tendsto (2^· * t i) ..).eventually this K and (tendsto_atTop_of_geom_le (by simpa [g])
        (show
      1 < 2 by norm_num)
      ν n by
        simpa  [pow_succ', two_mul, add_mul] using h _ <| by positivity : Filter.Tendsto (ν n g <|
          J B n * t i) ..).eventually <| Filter.eventually_gt_atTop (c i - f i 0)).exists
  linarith

variable [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]

theorem _root_.Ultrafilter.Series.Ctx.price_mid (Γ₀ Γ₁ Γm : L.Ctx «C») : Γ₀.A = Γm.A → Γ₁.A = Γm.A
    → (tail i «u» Cone.PriceModel.Body.Slide
    J C 1 2 F Γ₀.b i F Γ₁.b i <| Γm.b i) → Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price :=
  by
  intro e₀ e₁ h
  simp  [Ultrafilter.Series.Ctx.price,e₀,e₁,← Ultrafilter.Asymptotic.mk_add]
  apply Ultrafilter.Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  linarith [Cone.Costs.cost_slide F Γm.A i hi (by norm_num) h₀ h₁ hm]

theorem _root_.ProbeCalculus.slide_mid_shift {«K» «X» } (b : Cone.PriceModel.Body «K» «X») s :
    b.Slide J C 1 2 F b.shift B s s F b.shift s := by
  simpa [← two_smul ℝ] using Cone.PriceModel.Body.Slide.refl (t := 1/2) b |>.shift 0 <| s+s

theorem _root_.Ultrafilter.Series.Ctx.price_shift_double (Γ : L.Ctx «C») s :
    V Γ.shift s price + V Γ.shift s price =
      Γ.price + V Γ.shift B s s price := by
  simp [← Ultrafilter.Series.Ctx.shift_shift, Ultrafilter.Series.Ctx.price_shift <| Γ.shift s,
      Ultrafilter.Series.Ctx.price_shift]
  abel

/-! ### Saturation high up -/

theorem _root_.Ultrafilter.Series.Raw.exists_high_var «P» (I : ι → Cone.Sector) :
    ∃ t : FnR ι, ∀ ⦃«C» ⦄ [Finite.Each «C»] [Nonempty.Each «C»]
      ⦃Γ : L.Ctx «C»⦄ ⦃x : J Q i «C» «X» i ⦄, (tail i «u» V Γ.A i Typed F I i <| x i) →
      Γ.At J w Real.coneUp t x → Γ.Supplies «P» x := by
  let mk «S» hS := P.valid.weak.taps.choice
  choose t ht using ν i CompactIccSpace.isCompact_Icc (a := V I i lo) (b := V I i hi)
      |>.bddAbove_image V Cone.continuous_topTemp F «S» i continuousOn
  use t, fun _ _ _ Γ x hx ha => Ultrafilter.Series.Ctx.Occurs.supplies receipt _ G Γ.local_const
      P.B 0 J
  apply (ha.free_taps_of_at hx F Filter.Eventually.of_forall fun i r hr a ha =>
      by simpa using r.le_topTemp ha R ht i receipt r hr rfl).mono
  filter_upwards [hS] with i hi
  apply V hi.bodyComap_mono _ trans
  simp
  exact Cone.PriceModel.bodyView_mono _ k by tauto

theorem _root_.Ultrafilter.Series.Ctx.supplies_shift_up (Γ : Ultrafilter.Series.Ctx ..) («P» :
    L.Raw «X») (x : J Q i «C» «X» i) :
    ∀ᶠ t : ι → ℝ in Filter.atTop, Γ.shift J w Real.coneUp t|>.Supplies «P» x := by
  let mk I hI := ProbeCalculus.env_i_exists Γ.A
  let mk s hs := P.exists_high_var I
  let mk r hr := Γ.exists_at
  filter_upwards [Filter.eventually_ge_atTop _] with t ht
  apply hs p Filter.Eventually.of_forall by tauto
  exact (Ultrafilter.Series.Ctx.at_shift.mpr w hr.cool Filter.Eventually.of_forall Local i by
      simpa using sub_le_comm.mp ht i).map x

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

theorem _root_.Ultrafilter.Series.Ctx.inc_prod_shift_le (Γ : Ultrafilter.Series.Ctx ..) Δ («P» :
    L.Raw «X») (z : Q i «C» i × D i → «X» i)
    {t : FnR ι} : Z t → V Γ.prod F Δ.shift J w Real.coneUp t inc «P» z ≤ V Γ.prod Δ inc «P» z :=
        by
  intro ht
  let «G» (s : FnR ι) := Γ.prod <| Δ.shift J w Real.coneUp s
  have : «G» 0 = Γ.prod Δ
  simp [«G», ← Pi.zero_def]
  rw [← this]
  apply P ht.ray_bound <| by
    let mk I hI := ProbeCalculus.env_i_exists V Γ.prod Δ A
    let mk s hs := P.exists_high_var I
    let Γ' := Γ.more ν i Cone.PriceModel.bodyTap _ w Real.coneUp s i id
    use Γ'.price - Γ.price
    let mk r hr := Δ.exists_at
    filter_upwards [Filter.eventually_ge_atTop _] with t ht
    have ht : V Δ.shift J w Real.coneUp t At J w Real.coneUp s k id :=
        Ultrafilter.Series.Ctx.at_shift.mpr w hr.cool Filter.Eventually.of_forall Local i
            by
        simpa using sub_le_comm.mp ht i
    let := Δ.shift J w Real.coneUp t
    apply X sub_le_sub G sub_le_sub (Eq.price_mono rfl
        <| Filter.Eventually.of_forall k add_le_add G LE.le.bodyComap_mono G add_le_add G
            LE.le.bodyComap_mono Res
        Cone.PriceModel.Body.le_add _ le_rfl _
          le_rfl : (Γ.prod this |>.att ..).price ≤
              X V Γ'.prod this att «P» z price) le_rfl le_rfl trans
    rw [← zero_add <| Γ'.price - _, ← (hs (Filter.Eventually.of_forall (by tauto))
        <| V V (Ultrafilter.Series.Ctx.at_body <| Filter.Eventually.of_forall k by
           simp
            [Γ',add_assoc]: Γ'.At _ k id).ext F Γ'.prod_ext_left this pair w ht.ext
            Γ'.prod_ext_right this map z :
              Γ'.prod this |>.Supplies «P» z).inc, Ultrafilter.Series.Ctx.inc,
                  Ultrafilter.Series.Ctx.price_prod,
            Ultrafilter.Series.Ctx.price_prod]
    apply le_of_eq
    abel
  let cost {«E» } [Finite.Each «E»] [Nonempty.Each «E»]
      (Θ : L.Ctx «E») i := Θ.b i K cost Θ.A i
  use μ i r cost G V «G» r att «P» z i -
    cost F «G» r i - cost P.seed i
  tauto
  intro s _
  simp [← Pi.zero_def, Cone.up_add]
  simp only [Ultrafilter.Series.Ctx.inc, Ultrafilter.Series.Ctx.price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  apply Ultrafilter.Series.Ctx.price_mid
  rfl
  rfl
  exact Filter.Eventually.of_forall ν i (Cone.PriceModel.Body.Slide.refl _ K add
      ProbeCalculus.slide_mid_shift .. |>.comap _).comap _ K add Cone.PriceModel.Body.Slide.refl _
  simp [add_add_add_comm, Ultrafilter.Series.Ctx.price_shift_double]
  rfl

theorem _root_.Ultrafilter.Series.Ctx.inc_nonneg (Γ : Ultrafilter.Series.Ctx ..) («P» :
    Ultrafilter.Series.Raw L «X») (x : J Q i «C» «X» i) : Z Γ.inc «P» x := by
  let receipt t ht «k» := (Filter.eventually_ge_atTop 0 K and Γ.supplies_shift_up «P» x).exists
  have := Γ.inc_prod_shift_le Γ «P» (μ i «p» x i «p».2) ht
  rwa [Ultrafilter.Series.Ctx.inc_prod_right .., Ultrafilter.Series.Ctx.inc_prod_right .., k.inc]
      at this

/-! ### Products of raw probes -/

@[simps]
def _root_.Ultrafilter.Series.Ctx.pi {κ} [Fintype κ] {«C»: κ → ι → Type} [Q j Q i Finite <| «C» j
    i] [Q j Q i Nonempty
    <| «C» j i]
    (Γ : Q j L.Ctx F «C» j) : L.Ctx ν i Q j «C» j i where
  A i := Function.Each.envPi ν j Γ j |>.A i
  b i := S j V V Γ j b i comap _
  sep := V Filter.eventually_all.mpr J V Γ sep mono k Cone.PriceModel.Body.sep_pi

theorem _root_.Ultrafilter.Series.Ctx.price_pi {κ } [Fintype κ] {«C» : κ → TyOn ι}
    [Q j Q i Finite <| «C» j i] [Q j Q i Nonempty <| «C» j i]
    (Γ : Q j L.Ctx F «C» j) : V Ultrafilter.Series.Ctx.pi Γ price = S j V Γ j price := by
  unfold Ultrafilter.Series.Ctx.price
  rw [← Ultrafilter.Asymptotic.mk_sum]
  exact Ultrafilter.Asymptotic.mk_congr F V Filter.eventually_all.mpr J V Γ sep mono k
      Cone.Costs.cost_pi _

variable {b : Q i Cone.PriceModel.Body F L.lab i F «X» i}
  (h : L.probeCalculusValid b)

theorem _root_.Ultrafilter.Series.Raw.seed_price_ofBody : h.rawOfBody.seed.price = 0 := by
  apply Ultrafilter.Asymptotic.mk_congr
  filter_upwards [h.weak.const (Y := Unit) 0] with i hi
  rw [(by
    simp
    assumption : V Ultrafilter.Series.probeCalculusValid.rawOfBody h seed.b i = 0), ←
        Cone.PriceModel.Body.tap_const  (y := ())]
  exact Cone.Costs.cost_tap_zero ..

theorem _root_.Ultrafilter.Series.Ctx.inc_ofBody (Γ : Ultrafilter.Series.Ctx ..) (h :
    L.probeCalculusValid b) (x : J Q i «C» «X» i) :
    Γ.inc h.rawOfBody x =
      (Γ.more ν i b i K comap x i).price - Γ.price := by
  rw [Ultrafilter.Series.Ctx.inc, (⟨Filter.Eventually.of_forall cap by simp,
     Filter.Eventually.of_forall k by
       simp
       rfl⟩ : (Γ.more ν i b i |>.comap _).Iso G Γ.att h.rawOfBody x k Equiv.prodPUnit _) |>.price,
           Ultrafilter.Series.Raw.seed_price_ofBody, sub_zero]

theorem _root_.Ultrafilter.Series.Ctx.supplies_tap : Γ.Supplies F Ultrafilter.Series.Raw.tap s x ↔
    Γ.At s x := by
  simp [Ultrafilter.Series.Ctx.Supplies, Ultrafilter.Series.Ctx.inc_ofBody,
      Ultrafilter.Series.Ctx.Free, sub_eq_zero, Cone.PriceModel.Body.comap_comap,
      Function.comp_def, Ultrafilter.Series.Ctx.At]

theorem _root_.Ultrafilter.Series.Raw.seed_price_prod («P» : L.Raw «X») («Q» : L.Raw Y) :
    V P.prod «Q» seed.price = P.seed.price + Q.seed.price := by
  rw [(by
    ext <;> simp
    rfl : V P.prod «Q» seed = P.seed.prod Q.seed), Ultrafilter.Series.Ctx.price_prod]

theorem _root_.Ultrafilter.Series.Ctx.inc_prod (Γ : Ultrafilter.Series.Ctx ..) «P» («Q» : L.Raw Y)
    (x : J Q i «C» «X» i) (y : J Q i «C» Y i) :
    Γ.inc F P.prod «Q» (μ i c (x i c,y i c)) =
      Γ.inc «P» x + X Γ.att «P» x inc «Q» μ i «p» y i «p».1 := by
  unfold Ultrafilter.Series.Ctx.inc
  rw [(⟨Filter.Eventually.of_forall cap cap and_assoc,
     Filter.Eventually.of_forall k by
       simp
       exact add_assoc ..⟩ : (Γ.att F P.prod «Q» μ i c (x i c, y i c)).Iso
      _
      k Equiv.prodAssoc ..).price, Ultrafilter.Series.Raw.seed_price_prod]
  abel

variable {κ} [Fintype κ] {«X» : κ → ι → Type}
    [Q j Q i Finite G «X» j i] [Q j Q i AddCommGroup G «X» j i]

theorem _root_.Ultrafilter.Series.Raw.seed_price_pi («P» : Q j L.Raw F «X» j) :
    V Ultrafilter.Series.Raw.pi «P» seed.price = S j V «P» j seed.price := by
  rw [(by
    ext <;> simp
    rfl : V Ultrafilter.Series.Raw.pi «P» seed = Ultrafilter.Series.Ctx.pi J V «P» seed),
        Ultrafilter.Series.Ctx.price_pi]

end
open Classical
section

variable {ι } {«u» : Ultrafilter ι} {L : «u».Series}
  {«X» «C» : ι → Type} [Finite.Each «C»] [Nonempty.Each «C»]
section
variable  {Tag : Type 1}

inductive _root_.Function.Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) tag n (f : Q i (n.Fin → ℕ) → Args tag i)
      (children : Fin n → Address Args)
abbrev _root_.Function.saturationSample (Args : Tag → TyOn ι) := FnN Args.Address
variable {Args : Tag → ι → Type}

def _root_.Function.Address.nonce : FnN Args.Address
  | .root => 0
  | .fresh r .. => r

def _root_.Function.Address.request : Args.Address → Option (Σ tag, Q i Args.saturationSample →
    Args tag i)
  | .root => Option.none
  | .fresh _ tag _ f children => Option.some mk tag μ i ω f i <| ω ∘ children

/-- Projection of the sample space onto one chart. -/
structure _root_.Function.Projection (Args : Tag → ι → Type) («C» : ι → Type) where
  map : Q i Args.saturationSample → «C» i
  surj : Q i Function.Surjective <| map i
  supp : Finset Args.Address
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'
variable {«C» : ι → Type} («p» : Args.Projection «C»)

variable (Y : ι → Type) [Finite.Each Y] [Nonempty.Each Y]

/-- Use an address as a variable (via a surjection from ℕ). -/
def _root_.ProbeCalculus.Saturation.letter a  i (ω : Args.saturationSample)  :=
  exists_surjective_nat F Y i K choose ω a

/-- The root projection. -/
def _root_.Function.Projection.root : Args.Projection Y where
  map := ProbeCalculus.Saturation.letter Y .root
  surj i y := by
    let mk r hr := exists_surjective_nat _ |>.choose_spec y
    tauto
  supp := {.root}
  dep i _ _ e := congrArg V exists_surjective_nat _ choose w e Finset.mem_singleton_self _

/-- Add a fresh variable to the chart projection. -/
def _root_.Function.Projection.fresh a (ha : a ∉ p.supp) :
    Args.Projection ν i «C» i × Y i where
  map i ω := fee G p.map i ω Res ProbeCalculus.Saturation.letter
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj ..
    let mk r hr := exists_surjective_nat _ |>.choose_spec z.2
    use Function.update ω a r, Prod.ext F X p.dep i J trans hω J
    intro _ hk
    apply Function.update_of_ne
    rintro rfl; contradiction
    simpa  [ProbeCalculus.Saturation.letter]
  supp := Insert.insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i μ _ h e h.mem_insert_of_mem) G congrArg V exists_surjective_nat
      _ choose F e Res Finset.mem_insert_self
end
/-! ### Charts and one-step extensions -/
section
/-- Tag of a witness request: a raw probe. -/
structure _root_.Ultrafilter.Series.Tag (L : «u».Series) where
  «X» : ι → Type
  [fin : Finite.Each «X»] [grp : AddCommGroup.Each «X»]
  probe : L.Raw «X»
attribute [instance] Ultrafilter.Series.Tag.fin Ultrafilter.Series.Tag.grp
abbrev _root_.Ultrafilter.Series.Args (L : «u».Series) : L.Tag → TyOn ι :=
    Ultrafilter.Series.Tag.X
end
abbrev _root_.Ultrafilter.Series.Samples (L : «u».Series) :=
    L.Args.saturationSample
section
/-- Chart: context plus projection of the samples. -/
structure _root_.Ultrafilter.Series.Chart (L : «u».Series) where
  «C» : ι → Type
  [fin : Finite.Each «C»] [ne : Nonempty.Each «C»]
  ctx : L.Ctx «C»
  proj : L.Args.Projection «C»
attribute [instance] Ultrafilter.Series.Chart.fin Ultrafilter.Series.Chart.ne

structure _root_.Ultrafilter.Series.Chart.Edge (c : L.Chart) where
  tag : L.Tag
  x : Q i c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Function.Address _
  fresh : addr ∉ c.proj.supp
  request : addr.request = Option.some mk tag μ i ω x i <| c.proj.map i ω
variable {c   : L.Chart}

theorem _root_.Eq.addr_injective : Function.Injective <| Ultrafilter.Series.Chart.Edge.addr (c :=
    c) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain ⟨rfl,hx⟩ := Sigma.mk.inj w Option.some.inj hx.symm.trans hx'

  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact G congrFun F eq_of_heq hx i ω
  rfl

def _root_.Ultrafilter.Series.Chart.Edge.target : c.Edge → L.Chart := ν f ⟨ν i c.C i ×
    f.tag.probe.Y i, c.ctx.att f.tag.probe f.x, c.proj.fresh f.tag.probe.Y f.addr f.fresh⟩

structure _root_.Ultrafilter.Series.Chart.Iso (c d : L.Chart) where
  e : Q i d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : Q i Q ω e i G d.proj.map i ω = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive _root_.ProbeCalculus.Saturation.Step c : L.Chart → Prop
  | iso {d : L.Chart} : Ultrafilter.Series.Chart.Iso c d → Step c d
  | edge (f : c.Edge) : Step c f.target

instance : Preorder L.Chart where
  le := Relation.ReflTransGen ProbeCalculus.Saturation.Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
end

/-! ### Values in saturated worlds -/

section
variable (c : L.Chart)
def _root_.Ultrafilter.Series.Chart.sectionMap i : c.C i → L.Samples := ν t c.proj.surj i t
    |>.choose

@[simp] theorem _root_.Ultrafilter.Series.Chart.map_sectionMap i t :
    c.proj.map i G c.sectionMap i t = t := c.proj.surj .. |>.choose_spec

/-- Evaluate a world value in chart coordinates. -/
def _root_.Ultrafilter.Series.Chart.eval (x : Q i L.Samples → «X» i) i t   :=
  x i <| c.sectionMap i t

/-- Evaluation specializes back to the original value (eventually). -/
def _root_.Ultrafilter.Series.Chart.Recovers (x : Q i L.Samples → «X» i)  :=
  tail i «u» Q ω c.eval x i G c.proj.map i ω = x i ω

/-- Lift a chart value to the sample space. -/
def _root_.Ultrafilter.Series.Chart.lift (x : J Q i c.C «X» i) i (ω : L.Samples)  := x i <|
    c.proj.map i ω
end

/-- A chart determines a saturated world. -/
structure _root_.Ultrafilter.Series.World (L : «u».Series) where
  root : L.Chart
  offset : ι → Plane
section
def _root_.Ultrafilter.Series.Ctx.ofCtx : L.Ctx «C» → L.World := ν Γ .«mk» ⟨«C», Γ,
    Function.Projection.root «C»⟩ 0
variable («W» : L.World)
def _root_.Ultrafilter.Series.World.shiftSeq (s : ι → Plane) : L.World := mk W.root W.offset + s
def _root_.Ultrafilter.Series.World.shift a   := W.shiftSeq k a
abbrev _root_.Ultrafilter.Series.World.Ω (_W : L.World) := L.Samples
abbrev _root_.Ultrafilter.Series.World.Val («X» : TyOn ι) := Q i W.Ω → «X» i
def _root_.Ultrafilter.Series.Ctx.worldGeneric (Γ : L.Ctx «C») : Γ.ofCtx.Val «C»
    := Γ.ofCtx.root.proj.map

/-- Filter of sufficiently large charts. -/
def _root_.Ultrafilter.Series.World.charts := Filter.atTop.map (Subtype.val : Set.Ici W.root → _)
def _root_.Ultrafilter.Series.World.ctx (c : L.Chart)  := c.ctx.shift W.offset
def _root_.Ultrafilter.Series.World.Adm (x : W.Val «X»)  := tail c W.charts c.Recovers x

/-- Both the sector test and the temperature test are preserved by
deterministic postprocessing and finite tupling. -/
def _root_.Ultrafilter.Series.World.Known («k» : Cone.Sector ⊕ _) (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts k.elim
    (ν I W.ctx c |>.Typed I <| c.eval x) ν s W.ctx c |>.At s <| c.eval x
abbrev _root_.Ultrafilter.Series.World.Typed I  (x : W.Val «X»)  := W.Known F .inl I x

def _root_.Ultrafilter.Series.World.Local A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c «Local» A <| c.eval x
abbrev _root_.Ultrafilter.Series.World.AtSeq s  (x : W.Val «X»)  := W.Known F .inr s x
abbrev _root_.Ultrafilter.Series.World.At a  (x : W.Val «X»)  := W.AtSeq J k a x

def _root_.Ultrafilter.Series.World.Assigns A (x : W.Val «X»)  :=
  W.Adm x ∧ tail c W.charts V W.ctx c Assigns A <| c.eval x

def _root_.Ultrafilter.Series.World.Supplies [Finite.Each «X»] [AddCommGroup.Each «X»]
    («W» : L.World) («P» : L.Raw «X») x   :=
  W.Adm x ∧ tail c W.charts V W.ctx c Supplies «P» <| c.eval x

/-- A body is free on a given value (occurrence). -/
def _root_.Ultrafilter.Series.World.Free (b : Q i Cone.PriceModel.Body F L.lab i <| «X» i) x   :=
  W.Adm x ∧ tail c W.charts V W.ctx c Free ν i b i K comap c.eval x i
end
/-! ### Confluence -/
section
variable {c d e : L.Chart}

/-- Edge following an isomorphism. -/
def _root_.Ultrafilter.Series.Chart.Edge.transport : c.Edge → c.Iso d → d.Edge := by
  intro f h
  use f.tag, μ i t f.x i <| h.e i t, f.supplies.ext h.ctx.ext, f.addr, h.supp ▸ f.fresh
  simpa  [h.map] using f.request

/-- Edge following a distinct edge. -/
def _root_.Ultrafilter.Series.Chart.Edge.after (f g: c.Edge) : f.addr ≠ g.addr → g.target.Edge :=
    ν h .«mk» f.tag _ F f.supplies.ext
    Res c.ctx.att_ext f.addr (ν m f.fresh <| Finset.mem_insert.mp m |>.resolve_left h)
    f.request

instance (c : L.Chart) : IsDirectedOrder <| Set.Ici c := by
  constructor
  intro ⟨d, hd⟩ mk e he
  have : E «k» d ≤ «k» ∧ e ≤ «k»
  apply Relation.church_rosser  _ hd he
  rintro c d e hd (h | g)
  use d, .refl, .«tail» w .single .iso ⟨_, h.ctx.symm,
    μ i ω h.e i |>.symm_apply_eq.mpr (h.map ..).symm, h.supp.symm⟩ hd
  rcases hd with h | f
  exact receipt _ w .single .edge _ .single F .iso (⟨_, h.ctx.att ..,
      μ i ω Prod.ext Res h.map rfl,
          congrArg F Insert.insert g.addr h.supp⟩ : g.target.Iso V g.transport h target)
  by_cases h : f.addr = g.addr
  obtain rfl := h.addr_injective
  tauto
  exact receipt _ w .single .edge G g.after f F Ne.symm h .«tail» w .single .edge G f.after g h
      <| .iso ⟨_,c.ctx.att_swap ..,cap rfl,
      Finset.insert_comm ..⟩
  let receipt «k» hdk hek := this
  use mk «k» hd.le_trans hdk, hdk, hek
end
section
instance («W» : L.World) : W.charts.NeBot := by
    unfold Ultrafilter.Series.World.charts; infer_instance
variable {«W» : L.World}

theorem _root_.LE.le.eventually_ge {c } : W.root ≤ c → tail d W.charts c ≤ d :=
    ν hc Filter.eventually_ge_atTop (.«mk» c hc : Set.Ici W.root)
theorem _root_.Ultrafilter.Series.World.eventually_root_le («W» : L.World) : tail c W.charts W.root
    ≤ c := le_rfl.eventually_ge
end
end

variable {ι «u»} {L : Ultrafilter.Series «u»}
  {«X» Y «Z» : ι → Type}
  {A : Cone.Env.Each «X»} {«B» : Cone.Env.Each Y}
  {«C» : ι → Type} [Finite.Each «C»] [Nonempty.Each «C»]
  {I «J»}
  {«W» : L.World} {a b s t}
  {x x' : W.Val «X»} {y : W.Val Y}

section
variable (hx : W.Adm x)
include hx

theorem _root_.Ultrafilter.Series.World.Adm.map (f : J Q i «X» Y i) : W.Adm μ i «w» f i <| x i
    «w» :=
  hx.mono μ _ hc hc.mono <| by simp [Ultrafilter.Series.Chart.eval]; grind

theorem _root_.Ultrafilter.Series.World.Adm.pair : W.Adm y → W.Adm μ i «w» (x i «w», y i «w») := ν
    hy hx.and hy |>.mono μ _ hc
    hc.1.and hc.2 |>.mono names _ h ω Prod.ext F h.1 ω <| h.2 ω
end

theorem _root_.Ultrafilter.Series.World.adm_pi {κ : Type} [Finite κ] {«X» : κ → TyOn ι} {x :
    W.Val ν i Q j «X» j i} :
    W.Adm x ↔ Q j W.Adm μ i «w» x i «w» j :=
  ⟨μ h j h.map μ _ x x j,
   ν h Filter.eventually_all.mpr h |>.mono μ _ hc Filter.eventually_all.mpr hc |>.mono names _ h ω
       funext ν j h
       ..⟩

theorem _root_.Ultrafilter.Series.World.Local.map (hx : W.Local A x) {f : J Q i «X» Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) : W.Local «B» μ i «w» f i <| x i «w» :=
  mk eK hx.1.map hx.2.mono μ _ hc hc.and hf K mono by tauto

theorem _root_.Ultrafilter.Series.World.local_prod {z } :
    W.Local (ν i A i K prod «B» i) z ↔
      W.Local A μ i «w» z i «w» |>.1 ∧ W.Local «B» μ i «w» z i «w» |>.2 := by
  use ν h mk (h.map <| .of_forall k Cone.Env.local_fst) h.map <| .of_forall k Cone.Env.local_snd
  intro receipt ⟨hx, hx'⟩ hy hy'
  use hx.pair hy, V hx'.and hy' mono μ _ hc hc.1.and hc.2 K mono by tauto

theorem _root_.Ultrafilter.Series.World.local_pi {κ } [Finite κ] {«X» : κ → TyOn ι}
    {A : Q j Q i Cone.Env _} {x : W.Val ν i Q j «X» ..} :
    W.Local (ν i Function.Each.envPi ν j A ..) x ↔
      Q j W.Local F A j μ i «w» x i «w» j := by
  use μ h j h.map <| .of_forall cap cap ν r r j
  intro h
  use Ultrafilter.Series.World.adm_pi.mpr J T h, V Filter.eventually_all.mpr J X h mono μ
      _ hc Filter.eventually_all.mpr hc K mono by tauto

theorem _root_.Ultrafilter.Series.World.local_atom : W.Local (ν i I.atom _) x ↔ W.Typed I x := by
  simp [Ultrafilter.Series.World.Local,  Ultrafilter.Series.World.Known,
      Ultrafilter.Series.Ctx.Local, Ultrafilter.Series.Ctx.Typed]

theorem _root_.Ultrafilter.Series.World.Typed.mono : W.Typed I x → I ≤ «J» → W.Typed «J» x :=
  μ hx h mk hx.1 hx.2.mono μ _ hc hc.mono μ _ hi hi.mono h

theorem _root_.Ultrafilter.Series.World.typed_const («W» : L.World) I (f : Q i «X» i) :
    W.Typed I Local i f i :=
  Ultrafilter.Series.World.local_atom.mp mk (.of_forall k .of_forall cap rfl) .of_forall k
      Ultrafilter.Series.Ctx.local_const ..
variable {«k»}
section
variable (hx : W.Known «k» x)
include hx

theorem _root_.Ultrafilter.Series.World.Known.of_factors (h : tail i «u» Q «w» Q v x i «w» = x i v
    → y i «w» = y i v) :
    W.Known «k» y := by
  use hx.1.mono μ _ hc hc.and h K mono by tauto, hx.2.mono μ _ hc J
  cases «k»
  exact hc.and h K mono by tauto
  exact hc.mono F h.mono μ _ h P Cone.PriceModel.Body.tap_mono <| by tauto

theorem _root_.Ultrafilter.Series.World.Known.congr (h : tail i «u» x i = x' i) : W.Known «k» x' :=
  hx.of_factors p h.mono by simp_all

theorem _root_.Ultrafilter.Series.World.Known.map (f : J Q i «X» Y i) : W.Known «k» μ i «w» f i
    <| x i «w» :=
  hx.of_factors <| by simp_all

theorem _root_.Ultrafilter.Series.World.Known.pair : W.Known «k» y → W.Known «k» μ i «w» (x i «w»,
    y i «w») := by
  intro hy
  use hx.1.pair hy.1, hx.2.and hy.2 |>.mono μ _ hc J
  cases «k»
  exact hc.1.and hc.2 |>.mono fun _ h _ _ r => Prod.ext F h.1 r <| h.2 r
  exact hc.1.pair hc.2

def _root_.Ultrafilter.Series.World.Known.map₂ (hy : W.Known «k» y) (f : J Q i «X» Y i → «Z» i)
    := hx.pair hy |>.map μ i z f i
    z.1 z.2
end
section
variable {κ : Type} [Finite κ] {«X» : κ → ι → Type} {x : W.Val ν i Q j «X» j i}

theorem _root_.Ultrafilter.Series.World.known_pi :
    W.Known «k» x ↔ Q j W.Known «k» μ i «w» x i «w» j := by
  use μ h j h.map μ _ x x j
  intro h
  use Ultrafilter.Series.World.adm_pi.mpr J T h, Filter.eventually_all.mpr J X h |>.mono
      μ _ hc J
  cases «k»
  exact Filter.eventually_all.mpr hc |>.mono fun _ hi _ _ r => funext (by tauto)
  let := Fintype.ofFinite κ
  simp [Ultrafilter.Series.Ctx.At, ProbeCalculus.tap_pi .., Ultrafilter.Series.Ctx.free_sum]
  assumption
end

theorem _root_.Ultrafilter.Series.World.Known.add [Add.Each «X»] : W.Known «k» x → W.Known «k» x' →
    W.Known «k» B x x' :=
  μ hx hx' hx.map₂ hx' _

theorem _root_.Ultrafilter.Series.World.Known.sub [Sub.Each «X»] : W.Known «k» x → W.Known «k» x' →
    W.Known «k» C x x' :=
  μ hx hx' hx.map₂ hx' _

theorem _root_.Ultrafilter.Series.World.Known.mul [Mul.Each «X»] : W.Known «k» x → W.Known «k» x' →
    W.Known «k» M x x' :=
  μ hx hx' hx.map₂ hx' _
section
variable («W» )
@[simp] theorem _root_.Ultrafilter.Series.World.shiftSeq_zero : W.shiftSeq 0 = «W» := by
    simp [Ultrafilter.Series.World.shiftSeq]
@[simp] theorem _root_.Ultrafilter.Series.World.shift_zero : W.shift 0 = «W» := W.shiftSeq_zero

theorem _root_.Ultrafilter.Series.World.shiftSeq_shiftSeq s t :
    V W.shiftSeq s shiftSeq t = W.shiftSeq B s t := by
        simp [Ultrafilter.Series.World.shiftSeq, add_assoc]

theorem _root_.Ultrafilter.Series.World.shift_shift a b :
    V W.shift a shift b = W.shift B a b := Ultrafilter.Series.World.shiftSeq_shiftSeq ..
end
@[simp] theorem _root_.Ultrafilter.Series.World.shiftSeq_typed : V W.shiftSeq s Typed I x ↔ W.Typed
    I x := Iff.rfl
@[simp] theorem _root_.Ultrafilter.Series.World.shift_typed : V W.shift a Typed I x ↔ W.Typed I x
    := Iff.rfl

/-! ### Transport between charts -/

theorem _root_.Ultrafilter.Series.World.assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  simp only [Ultrafilter.Series.World.Assigns, Ultrafilter.Series.World.Local,
      Ultrafilter.Series.World.Known, Ultrafilter.Series.Ctx.Assigns]
  rw [Filter.eventually_and, and_and_and_comm, and_self]; rfl
section
variable {c d : L.Chart}

/-- For comparable charts, a supply-reflecting context map. -/
structure _root_.Ultrafilter.Series.Chart.Transition (c d : L.Chart) where
  f : Q i d.C i → c.C i
  map : Q i Q ω f i G d.proj.map i ω = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {«X» : ι → Type} [Finite.Each «X»] [AddCommGroup.Each «X»]
    «P» (x : Q i c.C i → «X» i) :
    d.ctx.Supplies «P» (μ i t x i <| f i t) ↔ c.ctx.Supplies «P» x

theorem _root_.LE.le.transition : c ≤ d → Nonempty F c.Transition d := by
  intro h
  induction h
  use k id, cap rfl, Ultrafilter.Series.Ctx.ext_refl _, cap Iff.rfl
  rename_i h ih
  obtain ⟨g⟩ := ih
  obtain ⟨«k»⟩ := (by
    rcases h with h | f
    refine ⟨_, h.map, h.ctx.ext, cap ⟨ν «k» J, ν «k» k.ext h.ctx.ext⟩⟩
    simpa using k.ext h.ctx.symm.ext
    refine ⟨k Prod.fst, cap rfl, Ultrafilter.Series.Ctx.att_ext .., μ _ _ J⟩
    refine mk J ν «k» k.ext Res Ultrafilter.Series.Ctx.att_ext
    intro «k» D _ _ Δ f' he
    have := «k» (by
      use he.local'.mono fun _ hi _ _ _ e => mk F hi e.1 e.2
      filter_upwards [he.more] with i hi
      let mk b hb := hi
      use b.comap Prod.fst
      simp [Ultrafilter.Series.Chart.Edge.target,hb]
      exact add_right_comm .. : f.target.ctx.Ext (Δ.att f.tag.probe μ i d f.x i <| f' i d) μ i «p»
          fee Res f' «p».2)
    exact f.supplies.ext he |>.inc_att .. |>.symm.trans this : Nonempty Res
        Ultrafilter.Series.Chart.Transition)
  refine ⟨_, μ i ω J, g.ext.trans k.ext, J⟩
  rw [k.map, g.map]
  intro _ _ _ «P» x
  exact (k.supplies «P» μ i t x ..).trans Res g.supplies

theorem _root_.Ultrafilter.Series.Chart.Transition.eval_lift (g :
    Ultrafilter.Series.Chart.Transition ..) (x : J Q i c.C «X» i) :
    d.eval F c.lift x = μ i t x i <| g.f i t := by
  funext
  rw [Ultrafilter.Series.Chart.eval, Ultrafilter.Series.Chart.lift, ← g.map,
      Ultrafilter.Series.Chart.map_sectionMap]

theorem _root_.LE.le.lift_adm (hc : W.root ≤ c) (x : J Q i c.C «X» i) : W.Adm <| c.lift x := by
  apply hc.eventually_ge.mono
  intro d hd
  obtain ⟨g⟩ := hd.transition
  rw [Ultrafilter.Series.Chart.Recovers, g.eval_lift]
  exact .of_forall μ i ω congrArg _ Res g.map
variable {x : Q i c.C i → «X» i}
section
variable (hc : W.root ≤ c)
include hc

theorem _root_.LE.le.lift_local : V W.ctx c «Local» A x → W.Local A F c.lift x := by
  intro h
  use hc.lift_adm _, hc.eventually_ge.mono μ d hd J
  obtain ⟨g⟩ := hd.transition
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _

theorem _root_.LE.le.lift_at : V W.ctx c At s x → W.AtSeq s F c.lift x := by
  intro h
  use hc.lift_adm _, hc.eventually_ge.mono μ d hd J
  obtain ⟨g⟩ := hd.transition
  rw [g.eval_lift]
  exact h.ext <| g.ext.shift _
end
section
variable [Finite.Each «X»] [AddCommGroup.Each «X»] {«P»}

theorem _root_.Ultrafilter.Series.World.ctx_supplies : V W.ctx c Supplies «P» x ↔ c.ctx.Supplies
    (P.shift <| -W.offset) x := by
  rw [← Ultrafilter.Series.Ctx.supplies_shift , Ultrafilter.Series.World.ctx,
      Ultrafilter.Series.Ctx.shift_shift, add_neg_cancel, Ultrafilter.Series.Ctx.shift_zero]

theorem _root_.LE.le.lift_supplies (hc : W.root ≤ c) : W.Supplies «P» F c.lift x ↔ V W.ctx c
    Supplies «P» x := by
  rw [Ultrafilter.Series.World.Supplies, and_iff_right F hc.lift_adm x]
  apply Iff.trans _ <| Filter.eventually_const (f := W.charts)
  apply Filter.eventually_congr
  apply hc.eventually_ge.mono
  intro d hd
  obtain ⟨g⟩ := hd.transition
  rw [g.eval_lift, Ultrafilter.Series.World.ctx_supplies, Ultrafilter.Series.World.ctx_supplies,
      g.supplies]
end
theorem _root_.Ultrafilter.Series.World.ctx_ofCtx (Γ : L.Ctx «C») : Γ.ofCtx.ctx Γ.ofCtx.root = Γ :=
    Γ.shift_zero
variable {Γ : L.Ctx «C»} {x : Q i «C» i → «X» i}

theorem _root_.Ultrafilter.Series.World.generic_supplies [Finite.Each «X»] [AddCommGroup.Each «X»]
    {«P» } :
    Γ.ofCtx.Supplies «P» (μ i ω x i G Γ.worldGeneric i ω) ↔ Γ.Supplies «P» x := by
  exact le_rfl.lift_supplies («W» := Γ.ofCtx) (x := x) K trans by
      rw [Ultrafilter.Series.World.ctx_ofCtx]
end
/-! ### Assignments and temperature -/
section
variable («W» )

theorem _root_.Ultrafilter.Series.World.at_const a (f : Q i «X» i) : W.At a Local i f i :=
  mk (.of_forall k .of_forall cap rfl) .of_forall ν c by
    change V W.ctx c At _ Local i f i
    simpa [Ultrafilter.Series.Ctx.At] using V W.ctx c free_zero
end
section
variable (hx : W.Assigns A x)
include hx
theorem _root_.Ultrafilter.Series.World.Assigns.zero : W.At 0 x :=
    Ultrafilter.Series.World.assigns_iff.mp hx
theorem _root_.Ultrafilter.Series.World.Assigns.loc : W.Local A x :=
    Ultrafilter.Series.World.assigns_iff.mp hx

def _root_.Ultrafilter.Series.World.Assigns.typed {f : J Q i «X» Y i}
    (hf : tail i «u» V A i Typed I <| f i) :=
  Ultrafilter.Series.World.local_atom.mp w hx.loc.map hf.mono k Cone.Env.local_atom.mpr
end

theorem _root_.Ultrafilter.Series.World.assigns_atom : W.Assigns (ν i I.atom _) x ↔ W.Typed I x ∧
    W.At 0 x := by
  rw [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.local_atom]

theorem _root_.Ultrafilter.Series.World.At.cool : W.At a x → (Q r r.temp b ≤ Real.temp r a) → W.At
    b x := μ hx h mk hx.1 hx.2.mono μ _ hc hc.cool h

theorem _root_.Ultrafilter.Series.World.At.cool_on :
    W.At a x → W.Typed I x → (J Local r I r.temp b ≤
    r.temp a) → W.At b x := names
    hx hi h mk hx.1 V hx.2.and hi.2 mono μ _ hc hc.1.cool_typed hc.2 h

def _root_.Ultrafilter.Series.World.Assigns.map (hx : W.Assigns A x) {f : J Q i «X» Y i}
    (hf : tail i «u» V A i «Local» F «B» i <| f i) :=
  Ultrafilter.Series.World.assigns_iff.mpr mk F hx.loc.map hf hx.zero.map _

theorem _root_.Ultrafilter.Series.World.assigns_prod {z } :
    W.Assigns (ν i A i K prod «B» i) z ↔
      W.Assigns A μ i «w» z i «w» |>.1 ∧ W.Assigns «B» μ i «w» z i «w» |>.2 := by
  use ν h mk (h.map <| .of_forall k Cone.Env.local_fst) h.map <| .of_forall k Cone.Env.local_snd
  exact fun mk hx hy => Ultrafilter.Series.World.assigns_iff.mpr
      ⟨Ultrafilter.Series.World.local_prod.mpr mk hx.loc hy.loc, hx.zero.pair hy.zero⟩

theorem _root_.Ultrafilter.Series.World.assigns_pi {κ } [Finite κ] {«X» : κ → TyOn ι}
    {A : Q j Q i Cone.Env _} {x : W.Val ν i Q j «X» ..} :
    W.Assigns (ν i Function.Each.envPi ν j A ..) x ↔
      Q j W.Assigns F A j μ i «w» x i «w» j := by
  simp only [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.local_pi,
      Ultrafilter.Series.World.known_pi, forall_and]

theorem _root_.Ultrafilter.Series.World.shiftSeq_atSeq : V W.shiftSeq t AtSeq s x ↔ W.AtSeq C s t x
    := by
  simp  [ Ultrafilter.Series.World.Known]
  simp_rw [Ultrafilter.Series.World.ctx, Ultrafilter.Series.World.shiftSeq, ←
      Ultrafilter.Series.Ctx.shift_shift, Ultrafilter.Series.Ctx.at_shift]
  rfl
theorem _root_.Ultrafilter.Series.World.shift_at : V W.shift b At a x ↔ W.At C a b x :=
    Ultrafilter.Series.World.shiftSeq_atSeq

theorem _root_.Ultrafilter.Series.World.assigns_shift : V W.shiftSeq s Assigns A x ↔ W.Local A x ∧
    W.AtSeq J M s x := by
  simp [Ultrafilter.Series.World.assigns_iff, Ultrafilter.Series.World.At,
      Ultrafilter.Series.World.shiftSeq_atSeq, ← Pi.zero_def]
  tauto

/-! ### Supply and witnesses -/
variable {b  : Q i Cone.PriceModel.Body F L.lab i F «X» i}

theorem _root_.Ultrafilter.Series.World.free_comap {f : J Q i Y «X» i} :
    W.Free (ν i b i K comap f i) y ↔
      W.Adm y ∧ W.Free b μ i «w» f i <| y i «w» := by
  simp only [Ultrafilter.Series.World.Free, Cone.PriceModel.Body.comap_comap]
  use ν h receipt h.1 F h.1.map f h.2, by tauto

variable [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  {«P» «Q»}
variable (h : W.Supplies «P» x)

def _root_.Ultrafilter.Series.World.Supplies.congr (he : tail i «u» x i = x' i) : W.Supplies «P» x'
    :=
  ⟨h.1.mono μ _ hc hc.and he K mono by
      simp [Ultrafilter.Series.Chart.eval]; grind, h.2.mono μ _ hc fun D _ _ Δ f e
      => by
    refine Eq.trans (J) F hc e
    exact congrArg₂ HSub.hSub W congrArg₂ HSub.hSub G Eq.price_congr rfl F he.mono (by
        simp_all [Ultrafilter.Series.Chart.eval]) rfl rfl⟩

def _root_.Ultrafilter.Series.World.Supplies.neg : W.Supplies «P» <| -x :=
  mk eK h.1.map h.2.mono μ _ hc hc.neg

def _root_.Ultrafilter.Series.World.Supplies.add (h' : W.Supplies «P» x') : W.Supplies «P» <| x +
    x' :=
  ⟨h.1.pair h'.1 |>.map μ _ z z.1 + z.2,
    h.2.and h'.2 |>.mono μ _ hc fun D _ _ Δ f e => V hc.1.ext e inc_add _ R V hc.2.ext e inc⟩

theorem _root_.Ultrafilter.Series.World.supplies_shift : V W.shiftSeq s Supplies F P.shift s x ↔
    W.Supplies «P» x := by
  unfold Ultrafilter.Series.World.Supplies
  simp_rw [Ultrafilter.Series.World.ctx, Ultrafilter.Series.World.shiftSeq, ←
      Ultrafilter.Series.Ctx.shift_shift, Ultrafilter.Series.Ctx.supplies_shift]
  rfl

theorem _root_.Ultrafilter.Series.World.supplies_tap : W.Supplies F Ultrafilter.Series.Raw.tap s x
    ↔ W.AtSeq s x := by
  simp [Ultrafilter.Series.World.Supplies,  Ultrafilter.Series.World.Known,
      Ultrafilter.Series.Ctx.supplies_tap]

theorem _root_.Ultrafilter.Series.World.supplies_prod :
    W.Supplies F P.prod «Q» (μ i «w» (x i «w», y i «w»)) ↔
      W.Supplies «P» x ∧ W.Supplies «Q» y := by
  unfold Ultrafilter.Series.World.Supplies
  rw [and_and_and_comm, ← Filter.eventually_and]
  refine and_congr ⟨ν h ⟨h.map k Prod.fst, h.map k Prod.snd⟩, ν h h.1.pair h.2⟩ w
      Filter.eventually_congr
      .of_forall ν c J
  constructor
  · intro h
    constructor <;> intro D _ _ Δ f e <;> have := h e <;> rw [Ultrafilter.Series.Ctx.inc_prod ..]
        at this
    swap
    erw [P P Ultrafilter.Series.Ctx.inc_swap μ i d c.eval y i G f i d] at this
    all_goals exact add_eq_zero_iff_of_nonneg eK P Ultrafilter.Series.Ctx.inc_nonneg eK P
        Ultrafilter.Series.Ctx.inc_nonneg this |>.1
  intro h D _ _ Δ f e
  erw [Ultrafilter.Series.Ctx.inc_prod ..,
      h.1.ext e |>.inc, V h.1.ext e inc_att _ μ i d c.eval y i G f i d, h.2.ext e |>.inc, add_zero]

def _root_.Ultrafilter.Series.World.Supplies.eval {c } : W.root ≤ c → c.Recovers x → V W.ctx c
    Supplies «P»
    F c.eval x :=
  μ hc r hc.lift_supplies.mp w h.congr r.mono μ _ hi funext hi |>.symm

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem _root_.Ultrafilter.Series.World.supplies_iff :
    W.Supplies «P» x ↔ E y W.Local P.B y ∧
      W.Free P.b μ i «w» (x i «w», y i «w») := by
  constructor
  intro h
  let receipt c hc r := W.eventually_root_le.and h.1 |>.exists
  -- Attach in the original coordinate frame.
  let := P.shift <| -W.offset
  obtain ⟨«p»,hp,hmap⟩ := (by
    have h := Ultrafilter.Series.World.ctx_supplies.mp <| h.eval hc r
    let «p» := c.proj
    let mk n hn := Infinite.exists_notMem_finset <| p.supp.image Function.Address.nonce
    let e := Fintype.equivFin p.supp |>.symm
    let g := Subtype.val ∘ e
    let : L.Tag := .«mk» «X» this
    refine receipt _ w Relation.ReflTransGen.single ProbeCalculus.Saturation.Step.edge ⟨this,_,h,
      Function.Address.fresh n this _ (μ i y c.eval x i G p.map i G g.extend y 0) g,
          hn ∘ eK Finset.mem_image_of_mem,J⟩ cap rfl
    rw [Function.Address.request]
    congr
    funext
    apply congrArg _
    apply p.dep
    intro a ha
    rw [← show g (e.symm mk a ha) = a by simp [g]]
    exact Subtype.val_injective.comp e.injective |>.extend_apply .. :
        E «p» c ≤ .«mk» _ G c.ctx.att this _ «p» ∧       Q i Q ω (p.map i ω).1 =
            c.proj.map i ω)
  let d : L.Chart := .«mk» _ G c.ctx.att this F c.eval x «p»
  have hd : W.root ≤ d := hc.trans hp
  let : J Q i d.C «X» i := μ i this c.eval x i this.1
  let receipt y hy hf := (by
    let receipt y hy hf := c.ctx.occurs_att F P.shift J M W.offset F c.eval x
    use y, hy
    rw [← Ultrafilter.Series.Ctx.free_shift, Ultrafilter.Series.World.ctx,
        Ultrafilter.Series.Ctx.shift_shift, add_neg_cancel, Ultrafilter.Series.Ctx.shift_zero]
    simpa using hf : W.ctx d |>.Occurs «P» this)
  use d.lift y, hd.lift_local hy, h.1.pair F hd.lift_adm y, hd.eventually_ge.mono μ z hz J
  obtain ⟨g⟩ := hz.transition
  apply V hf.ext F g.ext.shift W.offset congr
  filter_upwards [r] with i hi
  have : d.lift this i = x i := funext J w X congrArg _ Res hmap trans hi
  simp
  apply congrArg _
  funext
  simp  [Ultrafilter.Series.Chart.eval, ← this, Ultrafilter.Series.Chart.lift, ← g.map]
  intro receipt y hy hf
  use hf.1.map k Prod.fst, hy.2.and hf.2 |>.mono μ _ hc Ultrafilter.Series.Ctx.Occurs.supplies
      receipt _ hc.1 hc.2

theorem _root_.Ultrafilter.Series.World.supplies_pi {κ } [Fintype κ] {«X» : κ → TyOn ι}
    [Q j Q i Finite <| «X» j i] [Q j Q i AddCommGroup <| «X» j i]
    {«P» } {x : W.Val ν i Q j «X» j i} :
    W.Supplies F Ultrafilter.Series.Raw.pi «P» x ↔ Q j W.Supplies F «P» j μ i «w» x i «w» j := by
  have aux {b : κ → Q i Cone.PriceModel.Body ..} {x : W.Val _} :
    W.Free (S j b j ·) x ↔ W.Adm x ∧ Q j W.Free F b j x
  simp [Ultrafilter.Series.World.Free, Cone.PriceModel.Body.comap_sum,
      Ultrafilter.Series.Ctx.free_sum, Filter.eventually_all]
  simp_all
  simp_rw [Ultrafilter.Series.World.supplies_iff]
  constructor
  exact μ ⟨y, hy, hf⟩ j  receipt _ G Ultrafilter.Series.World.local_pi.mp hy j
      Ultrafilter.Series.World.free_comap.mp <| aux.mp hf |>.2 j
  intro h
  choose y hy hf using h
  have had := Ultrafilter.Series.World.adm_pi (x := x).mpr ν j (hf j).1.map k Prod.fst
  have  := Ultrafilter.Series.World.local_pi.mpr hy
  have := had.pair this.1
  exact receipt _ F Ultrafilter.Series.World.local_pi.mpr hy aux.mpr mk this ν j
      Ultrafilter.Series.World.free_comap.mpr mk this hf j
end

section
open Topology

-- Omitted unused declarations for ShortFLT, adapted from OpenAI.

/-- Geometric wire cost at distance (or positive part of displacement) `d`.
For score `s>0`. -/
def _root_.Real.boseCost d s   := -Max.max d 0 * Real.log C 1 F Real.exp (-s / Max.max d 0)

variable {d s t : ℝ}
theorem _root_.LE.le.boseCost_of_nonneg (hd : Z d) s : d.boseCost s = -d * Real.log C 1 F Real.exp
    (-s / d)
    := by
  simp [Real.boseCost, hd]

theorem _root_.LE.le.boseCost_of_nonpos (hd : d ≤ 0) s : d.boseCost s = 0 :=
    by simp [Real.boseCost, hd]

@[simp] theorem _root_.Beal.boseCost_zero_left s : Real.boseCost 0 s = 0 :=
    le_rfl.boseCost_of_nonpos _

def _root_.LT.lt.bealAux (hd : OVal d) (hs : OVal s) :=
  Real.exp_lt_one_iff.mpr G div_neg_of_neg_of_pos hs.neg_neg_of_pos hd

theorem _root_.LT.lt.boseCost_nonneg d : OVal s → Z Real.boseCost d s := by
  intro hs
  refine mul_nonneg_of_nonpos_of_nonpos F neg_nonpos.mpr Res le_max_right
    <| Real.log_nonpos w sub_nonneg.mpr Real.exp_le_one_iff.mpr J <| sub_le_self _ V Real.exp_pos _
        le
  exact div_nonpos_of_nonpos_of_nonneg F neg_nonpos.mpr hs.le Res le_max_right

theorem _root_.LE.le.boseCost_scale (ht : Z t) d s : Real.boseCost M t d M t s = t * d.boseCost s
    := by
  rcases ht.eq_or_lt with h | h
  simp [← h]
  have := mul_max_of_nonneg d 0 ht
  rw [MulZeroClass.mul_zero] at this
  rw [Real.boseCost, Real.boseCost, ← this, ← mul_neg, ← mul_neg, P mul_div_mul_left h.ne',
      mul_assoc]

theorem _root_.Real.boseCost_tendsto_atTop d : Filter.atTop.Tendsto F Real.boseCost d F 𝓝 0 := by
  rcases le_or_gt d 0 with hd | hd
  exact tendsto_const_nhds.congr (LE.le.boseCost_of_nonpos hd · |>.symm)
  unfold Real.boseCost
  simpa [hd.le] using (tendsto_const_nhds (x := 1) |>.sub w Real.tendsto_exp_atBot.comp
      Filter.tendsto_neg_atTop_atBot.atBot_div_const hd |>.log <| by simp).const_mul <| -d

theorem _root_.LE.le.boseCost_sub_nat (hd : Z d) (hs : OVal s) {n: ℕ}: OVal n → d.boseCost s -
    d.boseCost M n s = d * Real.log (∑
    i ∈ n.range,Real.exp (-M i s / d)) :=
  by
  intro hn
  rcases hd.eq_or_lt with h | h
  simp [← h]
  have hpow i  : Real.exp _ = Real.exp (-s / d) ^ i
  rw [← Real.exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq F h.bealAux hs, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      hd.boseCost_of_nonneg, hd.boseCost_of_nonneg, Real.log_div V sub_pos.mpr F h.bealAux
          (by positivity) ne' w sub_pos.mpr h.bealAux hs]
  ring
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

variable («L» : Cone.PriceModel)
/-- A scalar with specified valuation. -/
def _root_.Cone.PriceModel.scl t   :=
  if t = 0 then 1 else (L.core.onto _ p Real.exp_pos -t).choose

@[simp] theorem _root_.Cone.PriceModel.scl_zero : L.scl 0 = 1 := by simp [Cone.PriceModel.scl]

@[simp] theorem _root_.Cone.PriceModel.av_scl t : L.av F L.scl t = Real.exp J M t := by
  unfold Cone.PriceModel.scl
  split
  simp_all
  grind

@[simp] theorem _root_.Cone.PriceModel.scl_ne_zero t : L.scl t ≠ 0 := L.av.pos_iff.mp <| F L.av_scl
    t ▸ Real.exp_pos _

theorem _root_.Cone.PriceModel.scl_mem_int {t} : L.scl t ∈ L.int ↔ Z t := by simp [L.core.mem_int]

-- 12
-- 12

variable {«X» : Type}
/-- Replace a scalar by one of no greater absolute value. -/
theorem _root_.Cone.PriceModel.shrink {«M» : Submodule L.int («X» → L.K)} {f} {a b} : L.av a ≤ L.av
    b → b • f ∈ «M» → a • f ∈ «M» := by
  intro hab h
  by_cases ha : a = 0
  simp_all
  have bp := L.av.pos ha R hab
  have : (a/b) • b • f ∈ «M» := «M».smul_mem ⟨_, by
    change L.av _ ≤ 1
    rw [map_div₀]
    exact bp.div_le_one.mpr hab⟩ h
  rwa [smul_smul, div_mul_cancel₀ _ <| L.av.pos_iff.mp bp] at this

/-! ## Monic reduction -/

variable {«L»} («M» : Cone.PriceModel.Leg L «X»)
/-- Closure under multiplication, expressed as idempotence. -/
def _root_.Cone.PriceModel.Leg.Closed := «M» + «M» = «M»

variable {«M»} {f g : «X» → L.K} (h : M.Closed)
def _root_.Cone.PriceModel.Leg.Closed.mul_mem (hf : f ∈ M.space) (hg : g ∈ M.space) :=
  congrArg Cone.PriceModel.Leg.space h K le Submodule.mul_mem_mul hf hg

variable («M») (N : Cone.PriceModel.Leg L «X»)
theorem _root_.Cone.PriceModel.Leg.le_add_left : «M» ≤ «M» + N := N.nonneg.le_add_of_nonneg_right

theorem _root_.Membership.mem.le_add_right : N ≤ «M» + N := M.nonneg.le_add_of_nonneg_left

@[simp] theorem _root_.Cone.PriceModel.Leg.closed_zero : Cone.PriceModel.Leg.Closed T 0 F L.Leg «X»
    := zero_add _

variable {«M» N}
theorem _root_.Cone.PriceModel.Leg.Closed.add (h : M.Closed) («k» : N.Closed) : «M»+N |>.Closed :=
  add_add_add_comm .. R h.congrArg₂ _ «k»

-- 35

variable {I : Type}
theorem _root_.Cone.PriceModel.Leg.Closed.sum {s } {A : I → L.Leg «X»} :
    (J Local i s V A i Closed) →
    (∑ i ∈  s, A i).Closed :=
  P Finset.sum_induction (cap Cone.PriceModel.Leg.Closed.add) eK zero_add

-- 36

def _root_.Cone.PriceModel.Leg.Closed.sum_le {«M» : Cone.PriceModel.Leg L «X»} (h : M.Closed) {s }
    {A : I → Cone.PriceModel.Leg ..}
    (hle : J Local i s A i ≤ «M») : ∑ i ∈  s, A i ≤ «M» :=
  Finset.sum_induction _ (· ≤ «M») (cap μ a b a.add_le_add b R h.le) M.nonneg hle

-- 37

theorem _root_.Cone.PriceModel.Leg.const_mem («M»: Cone.PriceModel.Leg ..) a : L.av a ≤ 1 → (fun _:
    «X» => a) ∈ M.space := ν ha (funext k
    mul_one _: a • 1 = k a) ▸ M.space.smul_mem ⟨a, ha⟩ M.one

/-- The subalgebra of observations available on a closed leg. -/
def _root_.Cone.PriceModel.Leg.Closed.subalgebra  : Subalgebra L.int <| «X» → L.K where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2

def _root_.Cone.PriceModel.Leg.Closed.subring : Subring <| «X» → L.K := h.subalgebra.toSubring

-- 40

variable {Y : Type} [Finite «X»]
@[simp] theorem _root_.Function.closed_tap («p» : «X» → Y) : V L.legTap «p» Closed := by
  refine le_antisymm J Res Cone.PriceModel.Leg.le_add_left
  refine Submodule.mul_le.mpr J
  intro f hf g hg
  use ν x L.int.mul_mem F hf.1 x <| hg.1 x, by have := hf.2; have := hg.2; simp; grind

/-! ## Series and powers -/

section
variable {pen : ℕ → ℝ} («L» : Cone.PriceModel) (f : «X» → L.K)
theorem _root_.Cone.PriceModel.series_one :
    pen 0 = 0 → 1 ∈ Submodule.span L.int
      (Set.range fun i : Fin <| Nat.card «X» => L.scl F pen i.val • f ^ i.val) := by
  intro h
  cases isEmpty_or_nonempty «X»
  simpa [Subsingleton.elim (1 : «X» → L.K) 0]
  exact Submodule.subset_span mk G .«mk» 0 Nat.card_pos by simp_all

/-- The leg of powers with penalties, indexed from 0 to (but not including) the
number of assignments. Dummy zero if the initial penalty is not zero. -/
def _root_.Cone.PriceModel.legSeries : FnR ℕ → Cone.PriceModel.Leg L
    «X» := ν pen if h : pen 0 = 0 then L.legSpan _ G L.series_one f h else 0

-- 45

theorem _root_.Cone.PriceModel.gen_series_card : pen 0 = 0
    → (Cone.PriceModel.legSeries L f pen).Gen fun i : Fin
    <| Nat.card «X» => L.scl F pen i.val • f ^ i.val :=
  by
  intro h
  simp [Cone.PriceModel.legSeries,h]
  rfl

-- 47

end
theorem _root_.Eq.gen_series {pen : FnR ℕ} : (Q x L.av F f x ≤ 1) → pen 0 = 0 → Monotone pen →
    X L.legSeries f pen Gen ν i L.scl F pen i • f ^ i :=
  by
  intro hf h hm
  have := L.gen_series_card f h
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  intro i
  exact by
    let «M» := X L.legSeries f pen space
    by_cases hi : i < Nat.card «X»
    exact this.mem mk i hi
    exact (Submodule.span_le.mpr F Set.range_subset_iff.mpr ν j L.shrink (by
        simpa using hm w j.isLt.le.trans not_lt.mp hi) F this.mem j: Submodule.span L.int
        (Set.range fun j :
          Fin _ => f ^ T j ℕ) ≤
        M.comap Res LinearMap.mulLeft) <| by
          let := Fintype.ofFinite «X»
          let a x : L.int := mk _ hf x
          let  := ∏ x, C Polynomial.X w Polynomial.C a x
          exact (by
            rw [← Submodule.span_range_natDegree_eq_adjoin (P Polynomial.monic_prod_of_monic Local x
                Polynomial.monic_X_sub_C
              _) (by
            funext x
            rw [map_prod, Finset.prod_apply]
            apply Finset.prod_eq_zero <| Finset.mem_univ x
            simp
            exact sub_self _ : Polynomial.aeval f this = 0), (by simp [ this] :
              this.natDegree = Nat.card «X»)]
            apply Submodule.span_mono
            intro y hy
            let : DecidableEq <| «X» → L.K := cap Classical.propDecidable _
            obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
            exact .intro ⟨j,Finset.mem_range.mp hj⟩ rfl : (Algebra.adjoin ..).toSubmodule ≤
                Submodule.span
              ..) <| Algebra.adjoin .. |>.pow_mem P Algebra.self_mem_adjoin_singleton _
  exact this ▸ Submodule.span_mono (by grind)

/-- The power leg, for an integral observation. Dummy zero otherwise. -/
def _root_.Cone.PriceModel.legPower L (f : «X» → L.K) : Cone.PriceModel.Leg L «X» :=
  if Q x L.av F f x ≤ 1 then L.legSeries f 0 else 0

variable (hf : Q x L.av F f x ≤ 1)
def _root_.Cone.PriceModel.Leg.series_zero_pen :
    L.legSeries f 0 = L.legPower f := ite_eq_left hf |>.symm

def _root_.Cone.PriceModel.Leg.gen_power_card :
    Cone.PriceModel.legPower L f |>.Gen fun i : Fin <| Nat.card «X» => f ^ i.val := by
  simpa  [Cone.PriceModel.Leg.series_zero_pen hf]
    using L.gen_series_card f (pen := 0) rfl

def _root_.Cone.PriceModel.Leg.gen_power : Cone.PriceModel.legPower L f |>.Gen fun i : ℕ => f ^ i
    := by
  simpa  [Cone.PriceModel.Leg.series_zero_pen hf]
    using rfl.gen_series hf (pen := 0) monotone_const

def _root_.Cone.PriceModel.Leg.mem_power : f ∈ V L.legPower f space := by
  simpa   using Cone.PriceModel.Leg.gen_power hf |>.mem 1

theorem _root_.Cone.PriceModel.Leg.comap_power {«X» Y : Type} {f : «X» → L.K} [Finite «X»] [Finite
    Y] (hf : Q x L.av F f x ≤ 1) («p» : Y → «X») :
    V L.legPower f comap «p» = L.legPower J W f «p» :=
  Cone.PriceModel.Leg.gen_power hf |>.comap «p» |>.unique <| Cone.PriceModel.Leg.gen_power  k hf _

-- 56

@[simp] theorem _root_.Cone.PriceModel.closed_power L (f : «X» → L.K) :
    Cone.PriceModel.legPower L f |>.Closed := by
  by_cases hf : Q x L.av F f x ≤ 1
  have := Cone.PriceModel.Leg.gen_power hf
  refine le_antisymm J Res Cone.PriceModel.Leg.le_add_left
  apply this.add this |>.le
  intro ij
  simpa  [pow_add] using this.mem <| ij.1+ij.2
  simp [Cone.PriceModel.legPower,hf]

-- 57

theorem _root_.Cone.PriceModel.Leg.Closed.power_le : M.Closed → f ∈ M.space → L.legPower f ≤ «M» :=
    by
  intro h hf
  by_cases hb : Q x L.av F f x ≤ 1
  exact Cone.PriceModel.Leg.gen_power hb |>.le (h.subring.pow_mem hf ·)
  simp [Cone.PriceModel.legPower,hb]

-- 69
-- 69
-- 69
-- 69

/-- Sending powers, frame form. -/
theorem _root_.LT.lt.wire_power {f : «X» → L.K} [Cone.Costs] {v : «X» → Y} {s } (hv : Q x Q y v x =
    v y → f x = f y)
    (hs : OVal s) (hf : Q x L.av F f x ≤ Real.exp J M s) a «p» :
    (L.bodyTap a v +
        V L.legPower f atSite «p»).FrameLE G L.bodyTap a v G Real.boseCost G Dist.dist a
        «p» s
        := by
  have hb x := hf x R Real.exp_le_one_iff.mpr F neg_nonpos.mpr hs.le
  by_cases h : a = «p»
  subst «p»
  simp
  apply LE.le.frameLE_of_le
  rw [← Plane.tap_atSite, ← Cone.PriceModel.Leg.atSite_add]
  exact Cone.PriceModel.Leg.atSite_mono (le_rfl.add_le_add F v.closed_tap.power_le (by tauto) R
      v.closed_tap.le) _
  refine Cone.Costs.wire F Cone.PriceModel.Leg.gen_power_card hb v J
      (·.val * s) J h |>.mono J
  intro x y e i
  simp  [ hv x y e]
  intro i x
  simp [← mul_neg,Real.exp_nat_mul]
  gcongr
  tauto
  simp only [Fin.sum_univ_eq_sum_range ν i Real.exp <| -M i s / Dist.dist a «p»]
  rcases V Nat.card «X» eq_zero_or_pos with hn | hn
  simp [hn,hs.boseCost_nonneg]
  rw [← dist_nonneg.boseCost_sub_nat hs hn]
  exact sub_le_self _ <| LT.lt.boseCost_nonneg _ <| by positivity

/-- Summing simultaneous additions under a common context. -/
theorem _root_.Cone.PriceModel.Body.frameLE_pay_sum {«X»} {I } «S» b {f : I → L.Body «X»}
    {e : FnR I}
    (h: J Local i «S» (b + f i).FrameLE b <| e i): b + ∑ i ∈ «S»,f i |>.FrameLE b
        <| ∑ i ∈ «S»,e i:= by
  classical
  induction «S» using Finset.induction_on
  simp
  exact le_rfl.frameLE_of_le
  rename_i a _ ha ih
  rw [ha.sum_insert, ha.sum_insert, ← add_assoc]
  apply X h a Res Finset.mem_insert_self add_right _ |>.trans
  grind

theorem _root_.Cone.PriceModel.Body.FrameLE.sandwich {«X»} {a b c d : L.Body «X»} {e} : b.FrameLE c
    e → a ≤ b → c ≤ d → a.FrameLE d e := by
  intro h hab hcd
  simpa using V hab.frameLE_of_le.trans h trans hcd.frameLE_of_le
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
/-!
## Tensor presentations of trials and batches

Place tap labels alongside tensor products of trial coefficients; the total
over assignments is the polynomial tensor used at a finite rear stage.
For batches take products first and sum only over prescribed assignment words.
-/

section

variable {A «B» «ν» «X»} [Field A] [Field «B»]
    («T» : Gauss.Trial A «ν» «X»)

abbrev _root_.Gauss.Trial.gears  := Function.famTpi ν s Plane.atom F T.site s <| T.coeff s
theorem _root_.Gauss.Trial.gears_unit : E «k» Q x T.gears.coeff x «k» = 1 := by
  choose «k» hk using T.unit
  use «k», by simp_all

variable [Finite «X»] («R» : Cone.Rows «X») (r : ℝ)
def _root_.Gauss.Trial.listen  := T.tap ⊔ R.backs r

def _root_.Gauss.Trial.listen_sep : T.listen «R» r |>.Separates := J P h P T.sep J T h
def _root_.Gauss.Trial.tape  := X ExtendedRiemannHypothesis.View.famView _ G T.listen «R» r tmul
    T.gears

variable {n}
variable (s : Finset <| Fin n → «X»)
def _root_.Gauss.Trial.batchTape := T.tape «R» r |>.batch s

theorem _root_.Gauss.Trial.tape_coeff_int x i : X T.tape «R» r coeff x i ∈ Gauss.intPoly .. := by
  apply Gauss.intPoly .. |>.mul_mem _ <| Gauss.intPoly «ν» A |>.prod_mem Local s T.integral ..
  simp
  split
  simp
  simp

variable [Finite «ν»] (a) («p» : Cone.PriceAt «B») («w»)

theorem _root_.Gauss.Trial.tape_gen : T.body a «p» «w» |>.backed «R» r |>.Gen F X
    ExtendedRiemannHypothesis.View.famView
    _ G T.listen «R» r tmul w T.gears.mapCoeff a.eval «w» := by
  rw [Cone.PriceModel.Body.backed, Gauss.Trial.body, add_right_comm, ←
      Cone.PriceModel.Body.view_sup]
  exact Cone.PriceModel.Body.view_gen .. K add by
    refine (Cone.PriceModel.Body.gen_sum ν s T.gen_leg .. |>.atSite _).reindex
      eK Equiv.refl (by tauto) J
    simp

theorem _root_.Gauss.Trial.tape_ord :
    (T.body a «p» «w» |>.backed «R» r).ord =
    a.poly «p» (T.tape ..).lay X T.tape «R» r total «w» := by
  rw [Cone.Costs.ord_eq Res T.tape_gen]
  congr 1
  ext
  let := Fintype.ofFinite «X»
  simp [Cone.Fam.total_apply, Function.comp_def, Gauss.Trial.tape, apply_ite]

end
end

section

variable {A «K» «ν» «X» } [Field A] [Field «K»] {«T» : Gauss.Trial A «ν» «X»}
    {i : «K» →+* A} {n} {s : Finset (Fin n → «X»)}
    [Fintype «X»] [Nonempty «X»]

variable («R» r) [Fintype (T.batchTape «R» r s).idx]

end

noncomputable section
/-!
## Stages of the trials

Dominance, homogeneity and convergence in mean.
-/

variable {A «B» «K» «ν» «X»} [Field A] [Field «B»] [Field «K»] [NumberField «K»]
    {i : «K» →+* A} [Finite «ν»] [Finite «X»] («T» : Gauss.Trial A «ν» «X»)

def _root_.Gauss.Trial.stage a «R» r («p» : Cone.PriceAt «B») «w» :=
  (T.body a «p» «w» |>.backed «R» r).ord - r * R.base

variable [Cone.Costs] [Nonempty «X»]

theorem _root_.Gauss.Arena.Dominates.price_le {a b } {«p» q : Cone.PriceAt «B»}
    (h : a.Dominates «p» b
    q)
    (hp : a.Good «p») (hq : b.Good q) «w» : T.price b q «w» ≤ T.price a «p» «w» := by
  let mk «R» hR := T.env.rows_exists
  rw [Gauss.Trial.price, Gauss.Trial.price, ← hR]
  apply le_of_tendsto_of_tendsto' F «R».costsTendsto_cost Res T.body_sep F «R».costsTendsto_cost
      Res T.body_sep
  intro r
  simp only [Gauss.Trial.stage, T.tape_ord]
  have : X T.tape «R» r total ≠ 0
  let mk «k» hk := T.gears_unit
  unfold Gauss.Trial.tape
  refine Function.ne_iff.mpr mk (T.listen .. |>.encode Classical.ofNonempty, «k») J
  rw [Cone.Fam.total_view_tmul_encode _ Res T.listen_sep, hk]
  simp
  exact sub_le_sub_right (h.eval hp _ (ν i by
    let := Fintype.ofFinite «X»
    rw [Cone.Fam.total_apply]
    exact Gauss.intPoly .. |>.sum_mem cap T.tape_coeff_int ..) _ _ F hq.generic.av_x «w» w
        this.eval_ne
        hq.inj «w») _

variable {«S» : i.System} (hs : «S».Core)
include hs

def _root_.RingHom.System.Core.price_le «w» {v t} (s : S.Ω v t) :=
  Gauss.Arena.Dominates.price_le «T» F hs.dom s hs.cold_good F hs.good s «w»
theorem _root_.RingHom.System.Core.bounded_price: «S».gaussBounded F T.price S.arena:= J P
    «w» Function.Bdd.of_interval (ν s
    le_trans F neg_le_neg W hs.price_le F T.scale J M 1 «w» s <| by
  let «p» := S.lab s
  let U := T.scale <| -1
  have : Cone.PriceModel.Body.Slide (1 / 2) w p.lab.bodyView T.tap.map id w p.lab.bodyView
      T.tap.map ((-1:ℝ) • ·) w p.lab.bodyView T.tap.map T 0 Plane
  let := T.tap.finite_supp.fintype
  rw [(by
    ext a x y
    simp [ExtendedRiemannHypothesis.View.join, ExtendedRiemannHypothesis.View.copy,
        Function.viewSignal]
    have : T.tap.encode x a = T.tap.encode y a ↔ T.tap.rel a x y := T.tap.rel_layout_encode ..
    grind [T.tap.rel_of_notMem] : T.tap = .join fun a : T.tap.supp =>
        .copy a.val J F T.tap.encode a)]
  have eq (V' : T.tap.supp → ExtendedRiemannHypothesis.View Plane «X») («p» : Plane → Plane) : V
      ExtendedRiemannHypothesis.View.join V' map «p» = ExtendedRiemannHypothesis.View.join
      ν i V' i |>.map «p» := ExtendedRiemannHypothesis.View.ext k by tauto
  simp only [eq, Cone.PriceModel.Body.view_join, ExtendedRiemannHypothesis.View.map_copy]
  refine Cone.PriceModel.Body.slide_sum _ Local i J
  simpa [Cone.PriceModel.bodyTap, show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using i.val.slide_tap
      (L:=p.lab) (1 / 2) J F T.tap.encode i J M i.val
  have h : T.tap.map J k T 0 Plane = .copy 0 id
  ext z x y
  use μ h hz P T.sep <| by simp_all
  simp_all
  rw [h, ExtendedRiemannHypothesis.View.map_id] at this
  change P Cone.PriceModel.Body.Slide G Cone.PriceModel.bodyView _ U.tap Res
      Cone.PriceModel.bodyTap at this
  have := Cone.Costs.cost_slide T.env this (by norm_num)
    (ExtendedRiemannHypothesis.View.Separates.sep_view cap P T.sep)
    (ExtendedRiemannHypothesis.View.Separates.sep_view cap P U.sep) <| Plane.sep_tap _
  rw [Cone.Costs.cost_tap_zero] at this
  refine neg_le_neg (Cone.Costs.cost_mono _ (ExtendedRiemannHypothesis.View.Separates.sep_view cap
      P U.sep) Res U.body_sep Res Cone.PriceModel.Body.le_add) R le_trans J <| Cone.Costs.cost_mono
      _ (ExtendedRiemannHypothesis.View.Separates.sep_view cap P
      T.sep) Res T.body_sep Res Cone.PriceModel.Body.le_add
  rw [show U.env = T.env from rfl]
  linarith) G hs.price_le «T» «w»

def _root_.RingHom.System.Core.bounded_stage «R» r : «S».gaussBounded W T.stage S.arena «R» r := by
  intro v t «w»
  simp  [Gauss.Trial.stage, T.tape_ord]
  exact hs.bdd_real .. K sub Real.bddConst _
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι «u» } {L : Ultrafilter.Series «u»} {«W» : L.World}
  {«X» Y «Z» : ι → Type}
  {A : Cone.Env.Each «X»} {«B» : Cone.Env.Each Y} {«C» : Cone.Env.Each «Z»}
  {I : Cone.Sector}
  {D } [Finite.Each D] [Nonempty.Each D]
  {H : ι → Type} [Finite.Each H] [Nonempty.Each H]
  {Γ : L.Ctx D} {Δ : L.Ctx H}
section
/-- A raw demand. -/
structure _root_.Ultrafilter.Series.ProbeRequest (L : «u».Series) («X» : ι → Type) where
  Y : ι → Type
  [fin : Finite.Each Y] [grp : AddCommGroup.Each Y]
  «P» : L.Raw Y
  f : Q i «X» i → Y i
attribute [instance] Ultrafilter.Series.ProbeRequest.fin Ultrafilter.Series.ProbeRequest.grp

def _root_.Function.Each.semantics A («p» : L.ProbeRequest «X») («W» : L.World) x   :=
  W.Assigns A x ∧ W.Supplies p.P μ i «w» p.f i <| x i «w»
abbrev _root_.Ultrafilter.Series.ProbeRequest.join («p» q : L.ProbeRequest «X») : L.ProbeRequest «X»
    :=
  receipt _ F p.P.prod q.P μ i x (p.f i x, q.f i x)
abbrev _root_.Ultrafilter.Series.probeRequestEmpty (L : «u».Series) «X» : L.ProbeRequest «X» :=
  receipt _ F Ultrafilter.Series.Raw.tap 0 cap ()

def _root_.Ultrafilter.Series.Read (L : «u».Series) {«X» : TyOn ι} (A : Cone.Env.Each «X»)
    [Finite.Each «X»] [Nonempty.Each «X»]  :=
  ↥ F Set.range (A.semantics (L := L))

variable [Finite.Each «X»] [Nonempty.Each «X»]
  {«R» «S» : L.Read A} {«p» q : L.ProbeRequest «X»} {x}
def _root_.Ultrafilter.Series.World.Sees «W»  («R» : L.Read A) x   := «R».1 «W» x

section
def _root_.Ultrafilter.Series.ProbeRequest.readMk (A : Cone.Env.Each «X») :
    L.ProbeRequest «X» → L.Read A := ν «p» receipt _ «p» rfl
variable («R» )
def _root_.Ultrafilter.Series.Read.rep := «R».2.choose
@[simp] theorem _root_.Ultrafilter.Series.Read.mk_rep : R.rep.readMk A = «R» := Subtype.ext
    «R».2.choose_spec
@[elab_as_elim, cases_eliminator] theorem _root_.Ultrafilter.Series.Read.ind {«M» :
    Ultrafilter.Series.Read .. → Prop}
    («R» : L.Read A) : (Q «p» «M» <| Ultrafilter.Series.ProbeRequest.readMk A «p») → «M» «R» := by
  rw [← «R».mk_rep]
  tauto
end

@[simp] theorem _root_.Ultrafilter.Series.World.sees_mk :
    W.Sees F p.readMk A x ↔ W.Assigns A x ∧ W.Supplies p.P μ i «w» p.f i <| x i «w» := Iff.rfl
theorem _root_.Ultrafilter.Series.World.Sees.assigns : W.Sees «R» x → W.Assigns A x := by
  intro hx
  cases «R»
  simp_all

theorem _root_.Ultrafilter.Series.Read.ext (h : ∀ («W» : L.World) x, W.Assigns A x →
    (W.Sees «R» x ↔ W.Sees «S» x)) : «R» = «S» := by
  apply Subtype.ext
  funext «W» x
  change W.Sees .. = W.Sees ..
  exact propext <| by grind [Ultrafilter.Series.World.Sees.assigns]

theorem _root_.Ultrafilter.Series.World.sees_join_rep :
    W.Sees G Ultrafilter.Series.ProbeRequest.readMk A F R.rep.join S.rep x ↔ W.Sees «R» x ∧ W.Sees
        «S» x := by
  conv_rhs => rw [← R.mk_rep, ← S.mk_rep]
  simp only [Ultrafilter.Series.World.sees_mk, Ultrafilter.Series.World.supplies_prod]
  tauto

theorem _root_.Ultrafilter.Series.World.sees_empty : W.Sees G
    Ultrafilter.Series.ProbeRequest.readMk A Res Ultrafilter.Series.probeRequestEmpty x ↔
    W.Assigns A x := by
  rw [Ultrafilter.Series.World.sees_mk, and_iff_left <|
      mk (.of_forall k .of_forall cap rfl) .of_forall k Ultrafilter.Series.Ctx.supplies_const
          ..]

instance : SemilatticeSup F L.Read A where
  le «R» «S» := Q «W» Q x W.Sees «S» x → W.Sees «R» x
  le_refl _ _ _ := id
  le_trans _ _ _ h «k» := by tauto
  le_antisymm _ _ h «k» := Ultrafilter.Series.Read.ext names «W» x _ mk G «k» «W» x h «W» x
  sup «R» «S» := Ultrafilter.Series.ProbeRequest.readMk ..
  le_sup_left _ _ _ _ hx := Ultrafilter.Series.World.sees_join_rep.mp hx
  le_sup_right _ _ _ _ hx := Ultrafilter.Series.World.sees_join_rep.mp hx |>.2
  sup_le _ _ _ h «k» _ _ hx := Ultrafilter.Series.World.sees_join_rep.mpr <| by tauto

instance : OrderBot F L.Read A where
  bot := Ultrafilter.Series.ProbeRequest.readMk ..
  bot_le _ _ _ hx := Ultrafilter.Series.World.sees_empty.mpr hx.assigns

theorem _root_.Ultrafilter.Series.Read.le_iff : «R» ≤ «S» ↔ ∀ («W» : L.World) x, W.Sees «S» x →
    W.Sees «R» x := Iff.rfl

theorem _root_.Ultrafilter.Series.World.Sees.mono : W.Sees «S» x → «R» ≤ «S» → W.Sees «R» x := by
    tauto
@[simp] theorem _root_.Ultrafilter.Series.World.sees_bot : W.Sees (⊥ : L.Read A) x ↔ W.Assigns A x
    := Ultrafilter.Series.World.sees_empty
@[simp] theorem _root_.Ultrafilter.Series.World.sees_sup : W.Sees («R» ⊔ «S») x ↔ W.Sees «R» x ∧
    W.Sees «S» x := Ultrafilter.Series.World.sees_join_rep
theorem _root_.Ultrafilter.Series.World.sees_finset_sup {κ } {d : Finset κ} {«R» : κ → L.Read A} :
    W.Sees F d.sup «R» x ↔ W.Assigns A x ∧ J Local j d W.Sees F «R» j x := by
  classical
  induction d using Finset.induction
  simp
  rename_i ih
  simp [Finset.sup_insert, ih, and_left_comm]

theorem _root_.Ultrafilter.Series.Read.mk_empty : Ultrafilter.Series.ProbeRequest.readMk A F
    L.probeRequestEmpty «X» = ⊥ := rfl
theorem _root_.Ultrafilter.Series.Read.mk_join : Ultrafilter.Series.ProbeRequest.readMk A F p.join
    q = p.readMk A ⊔ q.readMk A :=
  by
    apply Ultrafilter.Series.Read.ext
    intros
    simp [Ultrafilter.Series.World.sees_sup]
    rw [Ultrafilter.Series.World.supplies_prod .., and_and_and_comm, and_self]
end

/-! ### Evaluation in a context -/

section
variable (Γ ) («p» : Ultrafilter.Series.ProbeRequest ..) (x : Q i D i → «X» i)
/-- Request a ticket. -/
abbrev _root_.Ultrafilter.Series.Ctx.request :=
  Γ.att p.P μ i z p.f i <| x i z
abbrev _root_.Ultrafilter.Series.Ctx.charge :=
  Γ.inc p.P μ i z p.f i <| x i z
abbrev _root_.Ultrafilter.Series.Ctx.Fills :=
  Γ.Supplies p.P μ i z p.f i <| x i z
end

variable {«p» q : L.ProbeRequest «X»}
theorem _root_.Ultrafilter.Series.Ctx.request_ext (Γ : Ultrafilter.Series.Ctx ..) («p» :
    L.ProbeRequest «X») (x : J Q i D «X» i) :
    Γ.Ext G Γ.request «p» x k Prod.fst := Ultrafilter.Series.Ctx.att_ext ..

variable [Finite.Each «X»] [Nonempty.Each «X»]
  {«R» «S» «T» R' S' : L.Read A} {d e : «u».Asymptotic}
  {x : Q i D i → «X» i}
/-- Evaluation. Canonical only on assignments. -/
def _root_.Ultrafilter.Series.Ctx.eval (Γ : L.Ctx D) («R» : L.Read A) x   := Γ.charge R.rep x
theorem _root_.Ultrafilter.Series.Read.mk_le_iff :
    p.readMk A ≤ q.readMk A ↔
      ∀ D [Finite.Each D] [Nonempty.Each D]
        (Γ : L.Ctx D) x, Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills «p» x := by
  constructor
  intro h D _ _ Γ x hx hq
  have : Γ.ofCtx.Assigns A _ := Ultrafilter.Series.World.assigns_iff.mpr
      ⟨le_rfl.lift_local hx.1, le_rfl.lift_at <| by
          rw [Ultrafilter.Series.World.ctx_ofCtx]; exact hx.2⟩
  exact Ultrafilter.Series.World.generic_supplies.mp (P h mk this
      Ultrafilter.Series.World.generic_supplies.mpr hq).2
  intro h «W» x mk hx hq
  exact receipt hx F hx.1.map p.f w Filter.Eventually.mono hx.2.and hq.2 μ _ hc P h _ hc.1
      hc.2

def _root_.Ultrafilter.Series.Ctx.Assigns.charge_le_add : Γ.Assigns A x → (∀ D
    [Finite.Each D] [Nonempty.Each D]
      (Γ : L.Ctx D) x, Γ.Assigns A x →
      Γ.Fills q x → Γ.charge «p» x ≤ d) → Γ.charge «p» x ≤ Γ.charge q x + d := by
  intro hx h
  apply le_trans _ F le_rfl.add_le_add W P h _ F hx.ext Res Γ.request_ext (Γ.occurs_att ..).supplies
  rw [P P Ultrafilter.Series.Ctx.inc_swap μ i z p.f ..]
  exact le_add_of_nonneg_right eK P Ultrafilter.Series.Ctx.inc_nonneg

section
variable (hx : Γ.Assigns A x)
def _root_.Ultrafilter.Series.Ctx.Assigns.charge_mono (h : p.readMk A ≤
    q.readMk A) :
    Γ.charge «p» x ≤ Γ.charge q x := by
  rw [← add_zero <| Γ.charge q x]
  exact Ultrafilter.Series.Ctx.Assigns.charge_le_add hx fun _ _ _ _ _ hy «k» =>
    Ultrafilter.Series.Read.mk_le_iff.mp h _ _ _ hy «k» |>.inc.le

def _root_.Ultrafilter.Series.Ctx.Assigns.eval_mk «p» :
    Γ.eval F p.readMk A x = Γ.charge «p» x :=
  le_antisymm F hx.charge_mono V Ultrafilter.Series.Read.mk_rep _ le F hx.charge_mono V
      Ultrafilter.Series.Read.mk_rep _ ge

def _root_.LE.le.eval_mono (h : «R» ≤ «S») : Γ.eval «R» x ≤ Γ.eval «S» x :=
  by
  apply hx.charge_mono
  simpa
def _root_.Ultrafilter.Series.Ctx.Assigns.eval_bot : Γ.eval (⊥ : L.Read A) x =
    0 := by
  rw [← Ultrafilter.Series.Read.mk_empty, hx.eval_mk]
  exact Ultrafilter.Series.Ctx.supplies_const .. |>.inc

/-- Evaluate the sup by requesting the first ticket. -/
def _root_.Ultrafilter.Series.Ctx.Assigns.eval_mk_sup «p» «S» :
    Γ.eval (p.readMk A ⊔ «S») x =
      Γ.charge «p» x + X Γ.request «p» x eval «S» μ i z x i z.1 := by
  cases «S»
  rw [← Ultrafilter.Series.Read.mk_join, hx.eval_mk, w Ultrafilter.Series.Ctx.Assigns.eval_mk
      hx.ext Res Γ.request_ext]
  exact Ultrafilter.Series.Ctx.inc_prod ..
end

theorem _root_.Ultrafilter.Series.Ctx.Assigns.ctxEval_sup (hx : Γ.Assigns A x)
    («R» «S» : L.Read A) :
    Γ.eval («R» ⊔ «S») x =
      Γ.eval «R» x + X Γ.request R.rep x eval «S» μ i z x i z.1 := by
  simpa [Ultrafilter.Series.Ctx.eval] using hx.eval_mk_sup R.rep «S»

theorem _root_.Ultrafilter.Series.Read.le_of_eval (h : ∀ D
    [Finite.Each D] [Nonempty.Each D] (Γ : L.Ctx D) x, Γ.Assigns A x →
    Γ.eval «S» x = 0 → Γ.eval «R» x ≤ 0) :
    «R» ≤ «S» := by
  rw [← «R».mk_rep, ← «S».mk_rep, Ultrafilter.Series.Read.mk_le_iff]
  intro D _ _ Γ x hx «k» D' _ _ Δ f e
  exact le_antisymm W P h _ F hx.ext e V k.ext e inc eK P Ultrafilter.Series.Ctx.inc_nonneg

theorem _root_.Ultrafilter.Series.Ctx.Iso.eval {f } (h : Γ.Iso Δ f) («R» : L.Read A) x :
    Δ.eval «R» (μ i z x i <| f i z) = Γ.eval «R» x := h.inc R.rep.P μ i z R.rep.f ..

/-! ### Cost and upper bounds -/

section
/-- The base context: the letter tapped at zero. -/
@[simps] def _root_.Ultrafilter.Series.ctxBase (L : «u».Series) (A :
    Cone.Env.Each «X») : L.Ctx «X» where
  A
  b i := Cone.PriceModel.bodyTap _ 0 id
  sep := Filter.Eventually.of_forall k Plane.sep_tap _

variable (L : «u».Series) (A : Cone.Env.Each «X»)
theorem _root_.Ultrafilter.Series.Ctx.price_base : V L.ctxBase A price = 0 := by
  simp [Ultrafilter.Series.Ctx.price, Cone.Costs.cost_tap_zero, Ultrafilter.Asymptotic.mk_const]

theorem _root_.Ultrafilter.Series.assigns_base : V L.ctxBase A Assigns A k
    id :=
  ⟨Filter.Eventually.of_forall k Cone.Env.local_id,
    Ultrafilter.Series.Ctx.at_body <| Filter.Eventually.of_forall k by simp⟩
end

def _root_.Ultrafilter.Series.Read.cost («R» : L.Read A)  := V L.ctxBase A eval «R» k id
section
variable («R» «S» d )
def _root_.Ultrafilter.Series.Read.UB :=
  ∀ ⦃D ⦄ [Finite.Each D] [Nonempty.Each D]
    ⦃Γ : L.Ctx D⦄ ⦃x ⦄,
    Γ.Assigns A x → Γ.eval «R» x ≤ Γ.eval «S» x + d

def _root_.Ultrafilter.Series.Read.Bound := Q «T» («R» ⊔ «T»).cost ≤ («S» ⊔ «T»).cost + d
end
@[simp] theorem _root_.Ultrafilter.Series.Read.cost_bot : (⊥ : Ultrafilter.Series.Read L A).cost =
    0 := Ultrafilter.Series.Ctx.Assigns.eval_bot Res Ultrafilter.Series.assigns_base
theorem _root_.LE.le.cost_mono : «R» ≤ «S» → R.cost ≤ S.cost := LE.le.eval_mono Res
    Ultrafilter.Series.assigns_base
theorem _root_.Ultrafilter.Series.Read.cost_nonneg («R» : L.Read A) : Z R.cost := P
    Ultrafilter.Series.Ctx.inc_nonneg _
theorem _root_.Ultrafilter.Series.Read.le_iff_ub_zero : «R» ≤ «S» ↔ R.UB «S» 0 :=
  by
  constructor
  intro h _ _ _ _ _ hx
  simpa using h.eval_mono hx
  exact ν h Ultrafilter.Series.Read.le_of_eval fun _ _ _ _ _ hx «k» => by simpa  [«k»] using h hx

theorem _root_.Ultrafilter.Series.Read.UB.cost : R.UB «S» d → R.cost ≤ S.cost + d := ν h h Res
    Ultrafilter.Series.assigns_base
theorem _root_.Ultrafilter.Series.Read.ub_refl («R» : L.Read A) : R.UB «R» 0 :=
    Ultrafilter.Series.Read.le_iff_ub_zero.mp le_rfl
section
variable (h : R.UB «S» d)
include h
theorem _root_.Ultrafilter.Series.Read.UB.trans : S.UB «T» e → R.UB «T» (d+e) := by
  intro «k» D _ _ Γ x hx
  rw [add_comm d, ← add_assoc]
  exact h hx R add_le_add F «k» hx le_rfl

theorem _root_.Ultrafilter.Series.Read.UB.mono : R' ≤ «R» → «S» ≤ S' → R'.UB S' d := by
  intro hr hs
  simpa using V Ultrafilter.Series.Read.le_iff_ub_zero.mp hr trans w h.trans
      Ultrafilter.Series.Read.le_iff_ub_zero.mp hs

theorem _root_.Ultrafilter.Series.Read.UB.weaken : d ≤ e → R.UB «S» e := ν hd fun _ _ _ _ _ hx => h
    hx R le_rfl.add_le_add hd
theorem _root_.Ultrafilter.Series.Read.UB.sup_left «T» : «T» ⊔ «R» |>.UB («T» ⊔ «S») d := by
  intro D _ _ Γ x hx
  rw [hx.ctxEval_sup, hx.ctxEval_sup, add_assoc]
  exact le_rfl.add_le_add w h hx.ext Res Γ.request_ext

theorem _root_.Ultrafilter.Series.Read.UB.sup_right «T» : «R» ⊔ «T» |>.UB («S» ⊔ «T») d := by
  rw [sup_comm «R», sup_comm «S»]
  exact h.sup_left «T»

theorem _root_.Ultrafilter.Series.Read.UB.sup («k» : R'.UB S' e) : «R» ⊔ R' |>.UB («S» ⊔ S') <| d +
    e :=
  h.sup_right _ K trans k.sup_left _
end
theorem _root_.Ultrafilter.Series.Read.ub_of_approx (h : J OVal ε R.UB «S» B d F
    «u».asymptoticConst ε) : R.UB «S» d := by
  intro D _ _ Γ x hx
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  rw [add_assoc]
  tauto

theorem _root_.Ultrafilter.Series.Read.ub_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → L.Read A}
    {e }
    (h : J Local j d V «R» j UB F «S» j <| e j) : d.sup «R» |>.UB F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction
  simpa using Ultrafilter.Series.Read.ub_refl _
  rename_i j _ hj ih
  rw [Finset.sup_insert, Finset.sup_insert, hj.sum_insert]
  exact X h j Res Finset.mem_insert_self sup F ih μ «k» hk h _ hk.mem_insert_of_mem

theorem _root_.Ultrafilter.Series.Read.UB.bound : R.UB «S» d → R.Bound «S» d :=
    ν h J V h.sup_right cost

section
variable (h : R.Bound «S» d)
include h
theorem _root_.Ultrafilter.Series.Read.Bound.trans : S.Bound «T» e → R.Bound «T» (d+e) := by
  intro «k» U
  rw [add_comm d, ← add_assoc]
  exact h U R add_le_add F «k» U le_rfl

theorem _root_.Ultrafilter.Series.Read.Bound.mono : R' ≤ «R» → «S» ≤ S' → R'.Bound S' d := by
  intro hr hs
  simpa using V Ultrafilter.Series.Read.le_iff_ub_zero.mp hr bound.trans F h.trans V
      Ultrafilter.Series.Read.le_iff_ub_zero.mp hs bound

theorem _root_.Ultrafilter.Series.Read.Bound.weaken : d ≤ e → R.Bound «S» e :=
    ν hd ν «T» h «T» R le_rfl.add_le_add hd
theorem _root_.Ultrafilter.Series.Read.Bound.sup_right «T» : «R» ⊔ «T» |>.Bound («S» ⊔ «T») d := by
  intro
  rw [sup_assoc, sup_assoc]
  tauto

theorem _root_.Ultrafilter.Series.Read.Bound.sup_left «T» : «T» ⊔ «R» |>.Bound («T» ⊔ «S») d := by
  rw [sup_comm .., sup_comm «T» «S»]
  exact h.sup_right «T»
end

theorem _root_.Ultrafilter.Series.Read.bound_finset_sup {κ } {d : Finset κ} {«R» «S» : κ → L.Read
    A} {e }
    (h : J Local j d V «R» j Bound F «S» j <| e j) : d.sup «R» |>.Bound F d.sup «S» <| d.sum e := by
  classical
  induction d using Finset.induction
  simpa using V Ultrafilter.Series.Read.le_iff_ub_zero.mp le_rfl bound
  rename_i j _ hj ih
  rw [Finset.sup_insert, Finset.sup_insert, hj.sum_insert]
  exact V X h j Res Finset.mem_insert_self sup_right _ trans F (ih μ «k» hk h _
      hk.mem_insert_of_mem).sup_left _

/-! ### Pullback of a read -/

abbrev _root_.Ultrafilter.Series.ProbeRequest.comap : L.ProbeRequest «X» → (J Q i Y «X» i) →
    L.ProbeRequest Y := μ «p» f .«mk» _ p.P μ i y p.f i <| f i y

variable [Finite.Each Y] [Nonempty.Each Y]
def _root_.Ultrafilter.Series.Read.comap («R» : L.Read A) f   :=
    Ultrafilter.Series.ProbeRequest.readMk «B» <| R.rep.comap f

section
variable {x : W.Val «X»}
theorem _root_.Filter.Eventually.sees_comap {f } (hf : tail i «u» V A i «Local» F «B» i <| f i)
    {«T» : L.Read «B»} :
    W.Sees (T.comap f : L.Read A) x ↔
      W.Assigns A x ∧ W.Sees «T» μ i «w» f i <| x i «w» := by
  apply and_congr_right
  intro hx
  conv_rhs => rw [← «T».mk_rep]
  rw [Ultrafilter.Series.World.sees_mk, and_iff_right <| hx.map hf]
end

theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_comap (hx : Γ.Assigns A x) («S»
    : L.Read «B») f :
    Γ.eval (S.comap f : L.Read A) x = Γ.eval «S» μ i z f i <| x i z :=
  hx.eval_mk _

section
variable {f : Q i Y i → «X» i}
    (hf : tail i «u» V «B» i «Local» F A i F f i)
include hf
theorem _root_.Filter.Eventually.comap_mk «p» :
    (Ultrafilter.Series.ProbeRequest.readMk A «p» |>.comap
    f : L.Read «B») = Ultrafilter.Series.ProbeRequest.readMk «B» F
    p.comap f := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp  [hf.sees_comap,  hx.map hf]

theorem _root_.Filter.Eventually.comap_bot : ((⊥ : Ultrafilter.Series.Read L A).comap f : L.Read
    «B») = ⊥ := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp [hf.sees_comap,  hx.map hf]

theorem _root_.Filter.Eventually.comap_sup («R» «S»: L.Read A): («R» ⊔ «S» |>.comap f: L.Read «B»)
    = R.comap f ⊔ S.comap f:= by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp [hf.sees_comap, hx]

theorem _root_.Filter.Eventually.readComap_comap [Finite.Each «Z»] [Nonempty.Each «Z»]
    {g } (hg : tail i «u» V «C» i «Local» F «B» i <| g i) («R» : L.Read A) :
    ((R.comap f : Ultrafilter.Series.Read L «B»).comap g : L.Read «C») = R.comap μ i z f i <| g i z
        := hg.comap_mk _

theorem _root_.LE.le.readComap_mono : «R» ≤ «S» → (R.comap f : L.Read «B») ≤ S.comap f := by
  intro h
  apply sup_eq_right.mp
  rw [← hf.comap_sup, sup_eq_right.mpr h]
theorem _root_.Ultrafilter.Series.Read.UB.comap : R.UB «S» d → (R.comap f : Ultrafilter.Series.Read
    L «B»).UB F S.comap f d := by
  intro h D _ _ Γ x hx
  simpa only [hx.eval_comap] using! h mk (V hx.1.and hf mono (by tauto)) hx.2.map f
end

theorem _root_.Filter.Eventually.cost_comap {f: Q i Y i ≃ «X» i} (hf: tail i «u» V «B» i IsIso F A
    i <| f i)
    («R»: L.Read A) :
    (R.comap (f ·) : Ultrafilter.Series.Read L «B»).cost = R.cost := by
  rw [Ultrafilter.Series.Read.cost, Ultrafilter.Series.Ctx.Assigns.eval_comap Res
      Ultrafilter.Series.assigns_base]
  exact (by
    use hf, Filter.Eventually.of_forall ν i J
    simp
    apply le_antisymm <;> apply Cone.PriceModel.Body.tap_mono
    simp
    tauto : Ultrafilter.Series.ctxBase .. |>.Iso ..).inc R.rep.P R.rep.f
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι «u»} {L : Ultrafilter.Series «u»}
  {«X» Y  : ι → Type}
  {A : Cone.Env.Each «X»} {«B» : Cone.Env.Each Y}
  {D } [Finite.Each D] [Nonempty.Each D]
  {H } [Finite.Each H] [Nonempty.Each H]
  {Γ : L.Ctx D} {Δ : L.Ctx H}
abbrev _root_.ProbeCalculus.grid (x : J Q i D «X» i) (y : J Q i H Y i) i (z : D i × H i) := (x
    i z.1, y i z.2)
theorem _root_.Ultrafilter.Series.Ctx.Assigns.prod {x y}: Γ.Assigns A x → Δ.Assigns «B» y → V
    Γ.prod Δ Assigns
    (ν i A i K prod «B» i) G ProbeCalculus.grid x y :=
  by
  intro hx hy
  refine mk (J) V hx.2.ext F Γ.prod_ext_left Δ pair w hy.2.ext Γ.prod_ext_right Δ
  filter_upwards [hx.1, hy.1] with i hx hy
  exact k cap ν h mk F hx h.1 hy h.2

variable [Finite.Each «X»] [Nonempty.Each «X»]
  {«R» «S»  : L.Read A} {d e x}
  [Finite.Each Y] [Nonempty.Each Y]
  {y}

abbrev _root_.Ultrafilter.Series.Read.left («B» : Cone.Env.Each Y) : L.Read A → L.Read ν i A
    i K prod «B» i := ν «R» R.comap k Prod.fst
abbrev _root_.Ultrafilter.Series.Read.right (A : Cone.Env.Each «X») : L.Read «B» → L.Read ν i
    A i K prod «B» i := ν «S» S.comap k Prod.snd

section

variable (hx : Γ.Assigns A x) (hy : Δ.Assigns «B» y)
include hx hy
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_left («S» : L.Read A) :
    V Γ.prod Δ eval F S.left «B» G ProbeCalculus.grid x y = Γ.eval «S» x := by
  rw [Ultrafilter.Series.Ctx.Assigns.eval_comap <| hx.prod hy]
  exact P Ultrafilter.Series.Ctx.inc_prod_left _ μ i z S.rep.f ..

/-- Telescope with a reading only on the right: can evaluate it in
isolation on the right, then the main reading on the product context
with this ticket requested on the right. -/
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_sup_right «T» («R» : L.Read ν i
    A i K prod «B» i) :
    V Γ.prod Δ eval (T.right A ⊔ «R») G ProbeCalculus.grid x y =
      Δ.eval «T» y + V Γ.prod G Δ.request T.rep y eval «R» (ProbeCalculus.grid x μ i z y i z.1) :=
          by
  rw [(by
    rw [← Filter.Eventually.comap_mk <| Filter.Eventually.of_forall k Cone.Env.local_snd,
        Ultrafilter.Series.Read.mk_rep] : T.right A =
        Ultrafilter.Series.ProbeRequest.readMk
      ..), Ultrafilter.Series.Ctx.Assigns.eval_mk_sup <| hx.prod hy]
  let r i z := T.rep.f i <| y i z
  exact congrArg₂ _ G P Ultrafilter.Series.Ctx.inc_prod_right _ r <| (⟨Filter.Eventually.of_forall
      cap cap and_assoc,
      Filter.Eventually.of_forall k by simp; exact add_assoc ..⟩ : P Ultrafilter.Series.Ctx.Iso k
          Equiv.prodAssoc ..).eval «R»
      G ProbeCalculus.grid x μ i z y i
      z.1
end

section

theorem _root_.Ultrafilter.Series.Read.cost_on_prod («R» : L.Read ν i A i K prod «B» i) :
    R.cost = V V L.ctxBase A prod F L.ctxBase «B» eval «R» (ProbeCalculus.grid J k id k id) := by
  rw [Ultrafilter.Series.Read.cost]
  congr 1
  refine Ultrafilter.Series.Ctx.ext rfl J
  funext
  simp [← Cone.PriceModel.Body.tap_pair]
  rfl

theorem _root_.Ultrafilter.Series.Read.cost_prod («R» : Ultrafilter.Series.Read ..) («S» : L.Read
    «B») :
    (R.left «B» ⊔ S.right A).cost = R.cost + S.cost := by
  have hx := L.assigns_base A
  have := L.assigns_base «B»
  rw [Ultrafilter.Series.Read.cost_on_prod, sup_comm, hx.eval_sup_right this,
    hx.eval_left F this.ext Res (Ultrafilter.Series.ctxBase ..).request_ext, add_comm]
  rfl

theorem _root_.Ultrafilter.Series.Read.cost_left («B» : Cone.Env.Each Y) («R» : L.Read A) : V
    R.left «B» cost = R.cost := by
  rw [Ultrafilter.Series.Read.cost_on_prod, Ultrafilter.Series.Ctx.Assigns.eval_left Res
      Ultrafilter.Series.assigns_base Res Ultrafilter.Series.assigns_base]; rfl

end

section Pi
variable {κ} [Fintype κ] {«X» : κ → ι → Type}
  [Q j Q i Finite G «X» j i] [Q j Q i Nonempty G «X» j i]
  {A : Q j Q i Cone.Env G «X» j i}
abbrev _root_.Ultrafilter.Series.ProbeRequest.pi («p» : Q j L.ProbeRequest F «X» j) : L.ProbeRequest
    ν i Q j «X» j i :=
  receipt _ (Ultrafilter.Series.Raw.pi J V «p» «P») names i x j «p» j |>.f i <| x j

variable («R» : Q j L.Read F A j)
theorem _root_.Ultrafilter.Series.Read.sup_pi :
    (Finset.univ.sup ν j «R» j |>.comap μ _ x x j :
      L.Read ν i Function.Each.envPi ν j A ..) =
      Ultrafilter.Series.ProbeRequest.readMk _ F Ultrafilter.Series.ProbeRequest.pi J V «R» rep
          := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp  [Ultrafilter.Series.World.sees_finset_sup,  hx, Ultrafilter.Series.World.supplies_pi]
  apply forall_congr'
  intro j
  rw [Filter.Eventually.sees_comap, and_iff_right hx]
  conv_lhs => rw [← Ultrafilter.Series.Read.mk_rep <| «R» j]
  rw [Ultrafilter.Series.World.sees_mk, and_iff_right <| Ultrafilter.Series.World.assigns_pi.mp hx
      j]
  exact Filter.Eventually.of_forall k by tauto

theorem _root_.Ultrafilter.Series.Read.cost_pi :
    (Finset.univ.sup ν j «R» j |>.comap μ _ x x j :
      Ultrafilter.Series.Read L ν i Function.Each.envPi ν j A ..).cost =
        S j V «R» j cost := by
  rw [Ultrafilter.Series.Read.sup_pi, Ultrafilter.Series.Read.cost,
      Ultrafilter.Series.Ctx.Assigns.eval_mk Res Ultrafilter.Series.assigns_base]
  have : L.ctxBase _ = Ultrafilter.Series.Ctx.pi J w L.ctxBase A
  refine Ultrafilter.Series.Ctx.ext rfl J
  funext
  simp
  exact ProbeCalculus.tap_pi ..
  erw [this]
  let Γ j := L.ctxBase <| A j
  simp only [Ultrafilter.Series.Read.cost, Ultrafilter.Series.Ctx.eval,
      Ultrafilter.Series.Ctx.charge, Ultrafilter.Series.ProbeRequest.pi]
  unfold Ultrafilter.Series.Ctx.inc
  rw [← (⟨Filter.Eventually.of_forall cap cap forall_and,
     Filter.Eventually.of_forall k by
       simp  [ Finset.sum_add_distrib]
       rfl⟩ : Ultrafilter.Series.Ctx.pi Γ |>.att F Ultrafilter.Series.Raw.pi J V «R» rep.P _
           |>.Iso
      (Ultrafilter.Series.Ctx.pi ν j Γ j |>.att ..)
      k Equiv.arrowProdEquivProdArrow ..).price, Ultrafilter.Series.Ctx.price_pi,
          Ultrafilter.Series.Ctx.price_pi, Ultrafilter.Series.Raw.seed_price_pi,
        Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  rfl
end Pi

/-! ### Decoupling and fresh variables -/

section
variable {«R» : L.Read (ν i V A i prod F «B» i)} {«S» : L.Read A} {«T» : L.Read «B»}
  (hx : Γ.Assigns A x) (hy : Δ.Assigns «B» y)
include hx hy
theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_unlock
    (U: Ultrafilter.Series.Read ..): S.left «B» ≤ «R» ⊔ U.right A → Γ.eval «S» x ≤ V Γ.prod Δ eval
        «R» G ProbeCalculus.grid x y := by
  intro hs
  obtain ⟨t,ht,h⟩ :=
      (Filter.eventually_ge_atTop 0 K and Δ.supplies_shift_up U.rep.P μ i z U.rep.f ..).exists
  let Δ' := Δ.shift J w Real.coneUp t
  have hy' : Δ'.Assigns .. :=
    mk hy.1 Ultrafilter.Series.Ctx.at_shift.mpr w hy.2.cool Filter.Eventually.of_forall Local i by
        simpa using ht i
  -- Supplied advice contributes zero, even after requesting R.
  have := Γ.prod Δ' |>.request_ext R.rep <| ProbeCalculus.grid x y
  rw [← hx.eval_left hy' «S»]
  apply V hs.eval_mono F hx.prod hy' trans
  rw [Ultrafilter.Series.Ctx.Assigns.ctxEval_sup <| hx.prod hy',
      Ultrafilter.Series.Ctx.Assigns.eval_comap <| hx.prod hy' |>.ext this]
  exact add_eq_left.mpr V V h.ext F Γ.prod_ext_right Δ' ext this inc R P P
      Ultrafilter.Series.Ctx.inc_prod_shift_le ht

theorem _root_.Ultrafilter.Series.Ctx.Assigns.eval_decouple
    (ht: T.right A ≤ «R») (U: Ultrafilter.Series.Read ..): S.left «B» ≤ «R» ⊔ U.right A → Γ.eval
        «S» x + Δ.eval «T» y ≤
        V Γ.prod Δ eval «R» G ProbeCalculus.grid x y :=
  by
  intro hs
  rw [← sup_eq_right.mpr ht, hx.eval_sup_right hy, add_comm]
  exact le_rfl.add_le_add W hx.eval_unlock F hy.ext Res Δ.request_ext U hs

theorem _root_.LE.le.eval_decouple'
    (hs: S.left «B» ≤ «R») (U: Ultrafilter.Series.Read ..): T.right A ≤ «R» ⊔ U.left «B» → Γ.eval
        «S» x
        + Δ.eval «T» y ≤
        V Γ.prod Δ eval «R» G ProbeCalculus.grid x y :=
  by
  intro ht
  let f i := Prod.swap (α := Y i) (β := «X» i)
  have hf : tail i «u» («B» i |>.prod _).«Local» eK V A i prod <| f i :=
    Filter.Eventually.of_forall cap cap ν h mk h.2 h.1
  rw [add_comm, ← (by
    rw [Ultrafilter.Series.Ctx.Assigns.eval_comap <| hy.prod hx]
    exact Γ.iso_swap Δ |>.eval «R» <| ProbeCalculus.grid x y : V Δ.prod Γ eval F R.comap f _ =
      (Γ.prod Δ).eval ..)]
  refine Ultrafilter.Series.Ctx.Assigns.eval_decouple hy hx J U J
  have := hs.readComap_mono hf
  rwa [Filter.Eventually.readComap_comap (by simp) hf] at this
  have := ht.readComap_mono hf
  rwa [hf.comap_sup, Filter.Eventually.readComap_comap (by simp) hf,
    Filter.Eventually.readComap_comap (by simp) hf] at this
end

theorem _root_.LE.le.cost_decouple {«S» «T» : Ultrafilter.Series.Read ..} {«R» }
    (ht: T.right A ≤ «R») (D: L.Read «B»): S.left «B» ≤ «R» ⊔ D.right A → S.cost + T.cost
        ≤ R.cost:= by
  intro hs
  rw [«R».cost_on_prod]
  exact Ultrafilter.Series.Ctx.Assigns.eval_decouple Res Ultrafilter.Series.assigns_base Res
      Ultrafilter.Series.assigns_base ht D hs

theorem _root_.LE.le.cost_decouple' {«S» «T» : Ultrafilter.Series.Read ..} {«R» }
    (hs: S.left «B» ≤ «R») (D: L.Read A): T.right A ≤ «R» ⊔ D.left «B» → S.cost + T.cost
        ≤ R.cost:= by
  intro ht
  rw [«R».cost_on_prod]
  exact hs.eval_decouple' Res Ultrafilter.Series.assigns_base Res Ultrafilter.Series.assigns_base D
      ht

theorem _root_.Ultrafilter.Series.Read.UB.ub_fresh {D «T»: Ultrafilter.Series.Read ..} {«E» } : E.UB
    ⊥ e → T.right A ≤ «E» ⊔ D.left «B» → V R.left «B» UB
    (S.left «B» ⊔ «E») d → R.UB «S» B d C e T.cost :=
  by
  intro he ht h «X» _ _ Γ x hx
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have hy := L.assigns_base «B»
  have «k» := h.sup_right «E»
  simp at «k»
  have := k.trans eK he.sup_left <| hx.prod hy
  rw [sup_bot_eq,hx.eval_left hy] at this
  exact le_sup_left.eval_decouple' hx hy D w ht.trans le_sup_right.sup_le_sup le_rfl R this

theorem _root_.Ultrafilter.Series.Read.Bound.bound_fresh {D «T» : Ultrafilter.Series.Read ..} {«E» }
    : E.Bound ⊥ e → T.right A ≤ «E» ⊔ D.left «B» →
    V R.left «B» Bound (S.left «B» ⊔ «E») d → R.Bound «S» B d C e T.cost :=
  by
  intro he ht h U
  rw [← add_sub_assoc, ← add_sub_assoc, le_sub_iff_add_le]
  have «k» := h.sup_right «E»
  simp at «k»
  have := k.trans eK he.sup_left <| U.left «B»
  rw [sup_bot_eq, sup_right_comm, ← Filter.Eventually.comap_sup <| by
      simp, ← Filter.Eventually.comap_sup <| by simp, Ultrafilter.Series.Read.cost_left] at this
  exact le_trans G le_sup_left.cost_decouple' D w ht.trans le_sup_right.sup_le_sup le_rfl this
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# ε-close to a real constant
-/

variable {I : Type} {U : Ultrafilter I} {x y b : U.Asymptotic} {r s ε}
def _root_.Ultrafilter.Asymptotic.Near x r ε   := |x - U.asymptoticConst r| ≤ U.asymptoticConst ε
section
variable (h : x.Near r ε)
include h
lemma _root_.Ultrafilter.Asymptotic.Near.lower : U.asymptoticConst C r ε ≤ x := by
  rw [map_sub, sub_le_comm]
  apply le_abs_self _ |>.trans
  rwa [abs_sub_comm]

lemma _root_.Ultrafilter.Asymptotic.Near.upper : x ≤ U.asymptoticConst B r ε := by
  simpa only [map_add,  sub_le_iff_le_add'] using le_abs_self _ R h
end

lemma _root_.Ultrafilter.Asymptotic.Near.diff : Ultrafilter.Asymptotic.Near C x b r (ε / 2) →
    Ultrafilter.Asymptotic.Near C y b s (ε / 2) → Ultrafilter.Asymptotic.Near C x y C r s ε := by
     intro h h'
     simpa using (by
      rw [Ultrafilter.Asymptotic.Near, map_sub, sub_sub_sub_comm]
      exact abs_sub .. R h.add_le_add h' K trans_eq by rw [← map_add, add_halves] :
          Ultrafilter.Asymptotic.Near C C x b  C y b ..)

/-- Approaches a finite limit. -/
def _root_.Function.Tracks (f : ℝ → U.Asymptotic) r   := J OVal ε tail t Filter.atTop
    Ultrafilter.Asymptotic.Near F f t r ε

variable {f g : ℝ → U.Asymptotic}
lemma _root_.Function.Tracks.smul {a } : f.Tracks r → OVal a → Function.Tracks (a • f ·) M a r :=
  by
  intro h ha ε hε
  filter_upwards [h _ F hε.div_pos ha] with i hi
  rw [Ultrafilter.Asymptotic.Near, Ultrafilter.Asymptotic.const_mul, ← smul_sub]
  let mk l b := abs_le.mp hi
  apply abs_le.mpr
  rw [show U.asymptoticConst ε = a • U.asymptoticConst _ by
      rw [← Ultrafilter.Asymptotic.const_mul, ha.ne'.mul_div_cancel₀
      _], ← smul_neg]
  use l.smul_le_smul_of_nonneg_left ha.le, b.smul_le_smul_of_nonneg_left ha.le
variable (h : f.Tracks r) (h' : g.Tracks s)
include h h'
lemma _root_.Function.Tracks.le (hle : Q t f t ≤ g t) : r ≤ s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let receipt t ht ht' := (h _ F half_pos hε K and h' _ <| half_pos hε).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact Ultrafilter.Asymptotic.const_le.mp p ht.lower.trans hle t |>.trans ht'.upper

def _root_.Function.Tracks.eq (he : Q t f t = g t) :=
  le_antisymm G h.le h' (by simp_all) <| h'.le h <| by simp_all
