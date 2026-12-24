import OAI.NumberTheory.Beal.WindowProtocol.Main
-- From OAI/NumberTheory/Beal/Bose/Angular.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/RadialBounds.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/SeedTest.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Universality.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Measure.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Bose/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
section
open Topology
section

/-- Sector additivity. -/
def _root_.Function.Angular (f : FnR Cone.Sector)  :=
    ∀ ⦃I «J» «K» ⦄, I.Split «J» «K» → f I = f «J» + f
    «K»
variable {f g }

theorem _root_.Function.Angular.sub : Function.Angular f → Function.Angular g → Function.Angular ν
    I f I - g I := by
  intro hf hg _ _ _ h
  dsimp ; rw [hf h, hg h]; abel

theorem _root_.Nat.Primes.LocalModel.BoseImpl.angular_mass: Cone.Sector.mass.Angular:= fun I «J» «K»
    h => le_antisymm F h.left_le.sup_le h.right_le F Cone.Sector.le_iff.mpr (by
      simp; use h.1.ge, h.2.2.ge) ▸ h.2.1.mass_add

/-- Every sufficiently large sector can be split around `I`. -/
theorem _root_.Cone.Sector.eventually_split I :
    tail D T Filter.atTop F Filter Cone.Sector ∃ «J» «K» «E», D.Split «J» «E» ∧ E.Split I «K» := by
  filter_upwards [Filter.eventually_ge_atTop receipt C I.lo 1 u I.hi by linarith [I.lt]] with D h
  let localVal := Cone.Sector.le_iff.mp h
  have : I.hi < D.hi
  grind
  exact ⟨.«mk» _ _ <| lt_of_le_of_lt localVal.1 <| sub_lt_self _ one_pos, .«mk» _ _ this, .«mk»
    _ _ <| I.lt.trans this, receipt rfl rfl rfl, rfl,rfl,rfl⟩

theorem _root_.Function.Angular.le_of_tendsto (hf : Function.Angular f)
    (hf0 : Q I Z f I) (hg : Q I f I ≤ g I) {b }
    (h : Filter.atTop.Tendsto g F 𝓝 b) I : f I ≤ b := by
  apply h.ge_of_tendsto
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  apply le_trans _ F hg D
  rw [hf h₁, hf h₂]
  grind

theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_mass : Filter.atTop.Tendsto Cone.Sector.mass F
    𝓝 1 := by
  let «J» (n : ℕ) : Cone.Sector
  use -u n, u n
  linarith
  let localVal := fun I : Cone.Sector => Cone.slopeVol I
  have := tendsto_atTop_iSup (f := localVal) cap MeasureTheory.measure_mono
  rw [(by
    apply le_antisymm <| iSup_le k MeasureTheory.prob_le_one
    rw [← MeasureTheory.IsProbabilityMeasure.measure_univ («μ» := Cone.slopeVol), ← (by
    apply Set.eq_univ_of_forall
    intro x
    let mk n hn := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr mk n Cone.Sector.mem_iff.mpr J
    grind : ⋃ n, «J» n = Set.univ), (by
    intro _ _ h
    apply Cone.Sector.le_iff.mpr
    dsimp [«J»]; constructor <;> gcongr : Monotone «J»).measure_iUnion]
    exact iSup_le ν n le_iSup localVal _ : ⨆ I : Cone.Sector, Cone.slopeVol I = 1)]
      at this
  exact (ENNReal.tendsto_toReal <| by simp).comp this
end

section
section
/-! ## Testing at a fresh letter -/
section
variable {ι U } {L : Ultrafilter.Series U} {I}
  {«X» Y : ι → Type}

abbrev _root_.Ultrafilter.Series.boseImplTest (L : U.Series) I («X» : TyOn ι) [Finite.Each «X»]
    [Nonempty.Each «X»] :=
  L.Read (Cone.Sector.atom I <| «X» ·)

variable [Finite.Each «X»] [AddCommGroup.Each «X»]
  {«P» «Q» : Cone.Sector.Probe L I «X»}

/-- Read probe on fresh letter. -/
abbrev _root_.Cone.Sector.Probe.boseImplTest : I.Probe L «X» → L.boseImplTest I «X» :=
    ν «P» P.read k id

theorem _root_.LE.le.cost_test : Plane.probeTap 0 ≤ «P» → «P».boseImplTest.cost = P.len :=
    by
  intro hp
  rw [Cone.Sector.Probe.cost_read_id, hp.defect_tap_right, Cone.Sector.Probe.cap_zero]

theorem _root_.LE.le.le_of_test : Plane.probeTap 0 ≤ «Q» → «P».boseImplTest ≤
    «Q».boseImplTest → «P» ≤ «Q» := fun hq h «W» x hx =>
  Beal.etype.worldSees_read.mp F V Beal.etype.worldSees_read.mpr
      ⟨Ultrafilter.Series.World.assigns_atom.mpr w Ultrafilter.Series.World.has_tap.mp
      hx.mono hq, hx⟩ mono h |>.2

def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_shift {a } (h : P.shift a = Q.shift a) :=
  le_antisymm F Cone.Sector.Probe.shift_le_shift_iff.mp h.le <|
      Cone.Sector.Probe.shift_le_shift_iff.mp h.ge

variable [Finite.Each Y] [AddCommGroup.Each Y]
  {«Z» : ι → Type} [Finite.Each «Z»] [Nonempty.Each «Z»] {A : Cone.Env.Each «Z»}
variable («P» : I.Probe L «X»)

theorem _root_.Nat.Primes.LocalModel.BoseImpl.read_pull f
    {g : J Q i «Z» Y i} (hg : tail i U V A i Typed I <| g i) :
    (P.pull 0 f |>.read g : L.Read A) = P.read μ i z f i <| g i z := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  rw [hg.worldSees_read, Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap,
    Filter.Eventually.worldSees_read (f := μ i z f i _) <| hg.mono μ i hi hi.post _]
  have := hx.typed hg
  have := hx.zero.map g
  tauto

def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_realizes {«R» «S» : L.Read A} {b c }
    (hr : R.Realizes b) (hs : S.Realizes c) (h : tail i U b i = c i) :=
  le_antisymm (hr.le hs <| h.mono μ _ hi hi.le) <| hs.le hr <| h.mono μ _ hi hi.ge
end

/-! ## Query and tap -/

variable {«B»} [Field «B»] [CharZero «B»] {«p»} [Cone.Costs]
  {L : Nat.Primes.LocalModel «B» «p»} {s I «S» a b c d}

theorem _root_.LE.le.realizes_test_leg : Z s → (Cone.Sector.Probe.boseImplTest <| L.query I «S» 0 c
    s).Realizes
    ν i L.queryLeg «S» s i |>.atSite c := ν hs V Ultrafilter.Series.Read.realizes_add_tap_zero_iff
        _ mp w V
    hs.realizes_query_body Beal.etype congr .of_forall k
      Cone.PriceModel.Body.comap_id _

theorem _root_.LE.le.tap_zero_le : Z s → Plane.probeTap 0 ≤ L.query I «S» 0 c
    s := by
  intro hs
  have : (L.query I «S» 0 c s).len = (Cone.Sector.Probe.boseImplTest <| L.query I «S» ..).cost
  rw [hs.realizes_test_leg.cost, Nat.Primes.LocalModel.query_def, hs.valid_query.len_ofBody _]
  rfl
  rw [Cone.Sector.Probe.cost_read_id, Cone.Sector.Probe.defect, Cone.Sector.Probe.len_tap_zero,
      sub_zero] at this
  exact sup_eq_left.mp F le_sup_left.eq_of_len this

theorem _root_.LE.le.boseImplTap_le_query : Z s → a.probeTap ≤ L.query I «S» a c s := by
  intro hs
  rw [← Cone.Sector.Probe.shift_le_shift_iff , Cone.Sector.Probe.shift_tap, hs.boseImplShift_query,
      add_neg_cancel]
  exact hs.tap_zero_le

-- 40
-- 40
theorem _root_.LE.le.boseImplQuery_le_taps : Z s → L.query I «S» a c s ≤ a.probeTap ⊔ c.probeTap :=
    by
  intro hs
  rw [← Cone.Sector.Probe.shift_le_shift_iff , hs.boseImplShift_query, Cone.Sector.Probe.shift_sup,
      Cone.Sector.Probe.shift_tap,
    Cone.Sector.Probe.shift_tap, add_neg_cancel]
  apply le_sup_left.le_of_test
  simp only [Cone.Sector.Probe.boseImplTest, Beal.etype.read_sup, Beal.etype.probeRead_tap]
  exact (V hs.realizes_query_body Beal.etype congr F .of_forall k Cone.PriceModel.Body.comap_id
      _).le F (Plane.realizes_tap
      ..).sup Res Plane.realizes_tap F .of_forall k Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps

-- 41
-- 41
theorem _root_.LE.le.boseImplQuery_floor : Z s → (J Local r I r.temp a ≤ r.temp b) → L.query I «S» a
    c s ⊔ b.probeTap
    = L.query I «S» b c s :=
  by
  intro hs h
  apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
  rw [Cone.Sector.Probe.shift_sup, hs.boseImplShift_query, Cone.Sector.Probe.shift_tap,
      hs.boseImplShift_query,
      add_neg_cancel]
  have hb r hr  : r.temp 0 ≤ Real.temp r (b + -a)
  simpa  using h r hr
  refine (ν h le_antisymm G LE.le.le_of_test (Cone.Sector.Probe.tap_mono hb R
      hs.boseImplTap_le_query) h.le G LE.le.le_of_test F hs.tap_zero_le.trans le_sup_left F Eq.ge
      h) J
  rw [sup_comm, Cone.Sector.Probe.boseImplTest, Beal.etype.read_sup, Beal.etype.probeRead_tap]
  exact Nat.Primes.LocalModel.BoseImpl.eq_of_realizes F (Plane.realizes_tap ..).sup
      hs.realizes_test_leg (V
      hs.realizes_query_body Beal.etype congr F .of_forall k Cone.PriceModel.Body.comap_id _) F
          .of_forall k rfl

theorem _root_.LE.le.boseImplQuery_mono {s' } : Z s' → s' ≤ s → (J Local r I r.temp c ≤ r.temp d) →
    L.query I «S» a c s
    ≤ L.query I «S» a d s' :=
  by
  intro hs' hs h
  have ht r hr  : r.temp C c d ≤ Real.temp r 0
  simpa using h r hr
  have hh := L.query I «S» a d s' |>.shift_mono ht
  rw [Cone.Sector.Probe.shift_zero, hs'.boseImplShift_query, add_sub_cancel] at hh
  have : L.query I «S» a c s ≤ L.query I «S» a c s'
  have := hs'.trans hs
  rw [← Cone.Sector.Probe.shift_le_shift_iff , this.boseImplShift_query, hs'.boseImplShift_query,
      add_neg_cancel]
  refine hs'.boseImplTap_le_query.le_of_test G this.realizes_test_leg.le hs'.realizes_test_leg J
  refine .of_forall k Cone.PriceModel.Leg.atSite_mono J _
  simp_all [Nat.Primes.LocalModel.BoseImpl.queryLeg_eq, Nat.Primes.LocalModel.BoseImpl.av_scl,
      Profile.Shape.weighted_mono]
  apply this.trans
  rw [← hs'.boseImplQuery_floor (a := B a C c d) (by simp_all)]
  exact hh.sup_le hs'.boseImplTap_le_query

end
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
section
variable {L : Nat.Primes.LocalModel «B» «p»} {I «S» s t a c}
open Real

theorem _root_.Nat.boseImplScore_pow {«u» } (hu : L.av «u» = exp J M s) (m : ℕ) : L.av J G «u» m =
    exp J M M m s := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]
variable [Cone.Costs]

variable {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»] [Nonempty.Each «X»]
  {A : Cone.Env.Each «X»}
section
variable (hs : Z s) {«u» } (hu : L.av «u» = exp (-s)) {f }
include hs hu

theorem _root_.LE.le.realizes_select (hf : tail i F Nat.Primes.LocalModel.U «B» V A i Typed I <| f
    i) :
    (L.query I «S» 0 c s |>.read f : L.series.Read A) |>.Realizes ν i X «S».weighted «u»
        («S».select <| f i ·) atSite c :=
  hf.realizes_weighted hs hu <| by simp
end

-- 59
theorem _root_.LE.le.read_coord [Fintype S.D] (hs : Z s)
    {f } (hf : tail i F Nat.Primes.LocalModel.U «B» V A i Typed I <| f i) :
    (L.query I «S» 0 c s |>.read f : L.series.Read A) =
      Finset.univ.sup ν d (L.ask I 0 c <| S.w d * s).read μ i z S.coord G f i z d := by
  refine Nat.Primes.LocalModel.BoseImpl.eq_of_realizes G hs.realizes_select Res
      Nat.Primes.LocalModel.BoseImpl.av_scl hf (Ultrafilter.Series.Read.realizes_finset_sup Local d
      Filter.Eventually.realizes_weighted («S» := Profile.Shape.id) (by positivity) G
          Nat.boseImplScore_pow Res
          Nat.Primes.LocalModel.BoseImpl.av_scl _ J (x := μ i z S.coord F
      «S».select G f i z d) J) J
  exact hf.mono μ _ hi hi.post J F S.coord d
  exact .of_forall cap by erw [← S.coord_map, Nat.Primes.LocalModel.BoseImpl.π_select]
  exact .of_forall k by
      simp only [Nat.Primes.LocalModel.BoseImpl.weighted_id]; rw
          [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.place_sum]; rfl
theorem _root_.LE.le.tap_le_ask : Z s → a.probeTap ≤ L.ask I a c s := LE.le.boseImplTap_le_query
    («S» := Profile.Shape.id)

theorem _root_.LE.le.cap_eq_len_query : Z s → (L.query I «S» a c s).«cap» a = (L.query I «S» 0 C c
    a s).len := by
  have auxLemma hs  d :
    (L.query I «S» B a d ..).«cap» .. = (L.query I «S» a ..).«cap» a
  rw [Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, ← LE.le.boseImplShift_query hs, ←
      Cone.Sector.Probe.shift_tap, Cone.Sector.Probe.len_shift, Cone.Sector.Probe.len_shift,
  add_sub_add_right_eq_sub]
  intro hs
  rw [← auxLemma hs _, add_neg_cancel, Cone.Sector.Probe.cap_zero, sub_eq_add_neg]

end
section
variable [Cone.Costs] {L : Nat.Primes.LocalModel «B» «p»} {I «S» «T» «V» a c d}
  {s s' t : ℝ}

-- 68
-- 68
-- 68
theorem _root_.LE.le.boseImplPull_query_scale {«k» «u» } : Z s → «u» ∈ L.O → L.av «u» = Real.exp
    J M «k» →
    (L.query I «S» a c s).pull a (S.scale <| L.red · «u») = L.query I «S» a c B s «k» :=
  by
  intro hs hu hk
  have := hs.add_nonneg <| by simpa [hk] using L.av_le_one hu
  apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
  rw [Cone.Sector.Probe.shift_pull, hs.boseImplShift_query, this.boseImplShift_query,
      add_neg_cancel]
  refine (ν h le_antisymm F this.boseImplTap_le_query.le_of_test h.le G LE.le.le_of_test eK P
      Plane.tap_le_pull F Eq.ge h) J
  rw [Cone.Sector.Probe.boseImplTest, P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
  refine Nat.Primes.LocalModel.BoseImpl.eq_of_realizes (Beal.etype.realizes_weighted hs Res
      Nat.Primes.LocalModel.BoseImpl.av_scl (x := μ i x S.scale G L.approxStage
      i «u» F «S».select x) J) G this.realizes_select (by
          rw [map_mul, Nat.Primes.LocalModel.BoseImpl.av_scl, hk, ← Real.exp_add]; ring : L.av M F
              L.lab.scl s «u» = _) Beal.etype J
  all_goals filter_upwards [L.eventually_mem_S hu] with i hi
  intro x
  apply S.ext
  simp [← S.coord_map, hi.π_approxStage]
  let := Fintype.ofFinite S.D
  simp [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Profile.Shape.obs, mul_pow, mul_assoc,
      hi.approxStage_val]
variable {m n}
section
variable (g : Profile.Shape.Unary m n ..) (hs : Z s)
include hs

-- 73
theorem _root_.Profile.Shape.Unary.realizes_unary :
    (Cone.Sector.Probe.boseImplTest G (L.query I «T» 0 c <| n * s).pull 0 k g.f).Realizes k X
        «T».weighted
        (L.lab.scl s ^ n) (g.f <| Profile.Shape.select «S» ·) atSite c := by
  rw [Cone.Sector.Probe.boseImplTest, P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
  apply Beal.etype.realizes_weighted (by positivity) F n.boseImplScore_pow Res
      Nat.Primes.LocalModel.BoseImpl.av_scl
  exact .of_forall μ i x by simp [g.map_f, Nat.Primes.LocalModel.BoseImpl.π_select]

theorem _root_.Profile.Shape.Unary.boseImplPull_query_unary_le :
    (L.query I «T» a c <| n*s).pull a J k g.f ≤ L.query I «S» a c M m s := by
  have : Z m*s
  positivity
  rw [← Cone.Sector.Probe.shift_le_shift_iff , Cone.Sector.Probe.shift_pull,
      LE.le.boseImplShift_query <| by positivity,
    this.boseImplShift_query, add_neg_cancel]
  refine this.boseImplTap_le_query.le_of_test G V g.realizes_unary hs le G this.realizes_select F
      m.boseImplScore_pow Res Nat.Primes.LocalModel.BoseImpl.av_scl Beal.etype J
  refine .of_forall ν i Cone.PriceModel.Leg.atSite_mono J _
  let mk x' hx := «S».presents_of_le («S».closed_weighted (L.lab.scl s ^ m) ν z «S».select (i :=
      i) z) G L.int.pow_mem F L.int_scl hs m le_rfl
  apply «T».le_of_presents
  intro e
  rw [g.map_f, hx e, g.f_scale, g.map_f]
end

-- 77
-- 77
-- 77
theorem _root_.Profile.Shape.Bilin.boseImplHas_query_bilin {«W» : Ultrafilter.Series.World
    L.series} {x y} (g : Profile.Shape.Bilin ..) : Z s → Z t → W.Has
    (L.query I «S» a c s) x → W.Has (L.query I «T» a c t) y → W.Has (L.query I «V» a c
    <| s+t) μ i z g.f G x i z <| y i z :=
  by
  intro hs ht hx hy
  rw [← Ultrafilter.Series.World.has_shift (a := -a)] at hx hy ⊢
  simp only [hs.boseImplShift_query, ht.boseImplShift_query, LE.le.boseImplShift_query F
      hs.add_nonneg ht, add_neg_cancel] at hx hy ⊢
  have:= Ultrafilter.Series.World.assigns_atom.mpr mk F hx.typed.pair hy.typed
      (Ultrafilter.Series.World.has_tap.mp p hx.mono LE.le.boseImplTap_le_query hs).2.pair
    (Ultrafilter.Series.World.has_tap.mp p hy.mono LE.le.boseImplTap_le_query ht).2
  let := c + -a
  have := Ultrafilter.Series.Read.le_iff.mp (by
    refine Filter.Eventually.realizes_weighted G add_nonneg hs ht (by
        rw [map_mul, Nat.Primes.LocalModel.BoseImpl.av_scl, Nat.Primes.LocalModel.BoseImpl.av_scl,
            ← Real.exp_add]; ring : L.av M F L.lab.scl s F L.lab.scl t = _) Beal.etype
      (x := μ _ z g.f G Profile.Shape.select «S» z.1 <| Profile.Shape.select «T» z.2) J |>.le
        (LE.le.realizes_select hs Res Nat.Primes.LocalModel.BoseImpl.av_scl Beal.etype K sup
            LE.le.realizes_select ht Res Nat.Primes.LocalModel.BoseImpl.av_scl
            Beal.etype) J
    exact .of_forall μ i z by
        rw [g.map_f, Nat.Primes.LocalModel.BoseImpl.π_select,
            Nat.Primes.LocalModel.BoseImpl.π_select]
    refine .of_forall ν i J
    rw [← Cone.PriceModel.Leg.atSite_add]
    apply Cone.PriceModel.Leg.atSite_mono
    let x (z : S.X F L.R i × T.X F L.R i) := «S».select z.1
    let y (z : S.X F L.R i × T.X F L.R i) := «T».select z.2
    have := X «S».closed_weighted F L.lab.scl s x add G «T».closed_weighted F L.lab.scl t y
    let mk x' hx := «S».presents_of_le this F L.int_scl hs Res Cone.PriceModel.Leg.le_add_left
    let mk y' hy := «T».presents_of_le this F L.int_scl ht Res Membership.mem.le_add_right
    apply «V».le_of_presents
    intro e
    rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply] :
        ((L.query I «V» 0 this <| s+t).read μ _ z g.f z.1 z.2 ) ≤
        (L.query I «S» 0 this s).read J k Prod.fst ⊔
        (L.query I «T» 0 this t).read k Prod.snd)
    (W.shift <| -a) μ i z (x i z, y i z)
  simp only [Ultrafilter.Series.World.sees_sup, Filter.Eventually.worldSees_read Beal.etype] at this
  tauto

variable {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»] [Nonempty.Each «X»]
  {A : Cone.Env.Each «X»} {f }

section
variable (hs : Z s) (hs' : Z s') (ht : t ∈ Set.Icc 0 1)
include hs hs' ht

omit [Cone.Costs] in
def _root_.LE.le.mix_nonneg :=
  add_nonneg G mul_nonneg F sub_nonneg.mpr ht.2 hs F ht.1.mul_nonneg hs'

-- 85
theorem _root_.Filter.Eventually.interp_ask (hf : tail i F Nat.Primes.LocalModel.U «B» V A i Typed
    I <| f i) :
    Ultrafilter.Series.Read.Interp t (L.ask I 0 c s |>.read f : L.series.Read A) F (L.ask I 0 d
        s').read f F (L.ask I 0 (C 1 t • c + t • d) <| C 1 t * s + t * s').read f := by
  have := hs.mix_nonneg hs' ht
  have eq {r} hr  z :
      (L.ask I 0 z r).read f =
        Ultrafilter.Series.ProbeRequest.readMk A G
            Ultrafilter.Series.probeCalculusValid.probeRequestOfBody (LE.le.valid_query
            («S» := Profile.Shape.id)   hr) f
  rw [Nat.Primes.LocalModel.ask, Nat.Primes.LocalModel.query_def, ←
      Ultrafilter.Series.probeCalculusValid.mk_ofBody _, hf.read_mk _]
  rw [eq hs, eq hs', eq this]
  refine Ultrafilter.Series.Read.Blend.interp ⟨_, _, _, _, _, rfl, rfl, rfl, .of_forall ν i J, J⟩
  swap
  change this.valid_query.rawOfBody.seed.price = _ + t • hs'.valid_query.rawOfBody.seed.price
  simp [Ultrafilter.Series.Raw.seed_price_ofBody]
  apply Cone.PriceModel.Body.Slide.comap
  simp  [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq,
      Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply Cone.PriceModel.Body.Slide.refl _ |>.add
  have int {r} (hr : Z r) (x : L.R i) : L.lab.av (L.lab.scl r * L.lift i x) ≤ 1 := hr.int_mul F
      L.lab.av_scl r eK L.lift_av
  let c r (j : Fin w Nat.card L.R i) := L.lab.scl r ^ j.val
  have ne r j : c r j ≠ 0 := pow_ne_zero _ <| L.lab.scl_ne_zero r
  have gen {r} (hr : Z r) : V L.lab.legPower (L.lab.scl r • L.lift i) Gen ν j c r j • L.lift i ^
      j.val
  simpa [smul_pow, c] using Cone.PriceModel.Leg.gen_power_card (L := L.lab) (f := L.lab.scl r •
      L.lift i) F int hr
  apply P P P Cone.PriceModel.Body.Slide.leg eK ne eK ne eK ne F gen hs F gen hs' F gen this
  intro
  simp [c,L.lab.av_scl]
  ring
end

-- 88
theorem _root_.Filter.Eventually.boseImplUb_tap_read_ask {Y } [Finite Y]
    {f } (hf : tail i F Nat.Primes.LocalModel.U «B» V A i Typed I <| f i) {x : Q i Y → L.R i}
    (hx : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ y z L.av (L.lift i G x i y - L.lift i G x
        i z) = 1)
    (hs : Z s) :
    (c.readTap f : L.series.Read A) |>.UB (L.ask I a c s |>.read μ i z x i <| f i z) <|
        Ultrafilter.asymptoticConst _ <| C F Nat.card Y 1 * s := by
  apply Plane.realizes_tap .. |>.ub w hs.realizes_query_body hf.mono μ i hi
      hi.post _
  filter_upwards [hx] with i hi
  rw [hs.comap_queryBody, Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply Cone.PriceModel.Body.FrameLE.sandwich _ le_rfl w le_add_of_nonneg_left
      Cone.PriceModel.Body.nonneg _
  let x y := L.lift i G x i y
  let hu := L.lab.av_scl s
  have hx (y : Y) : L.lab.av F x y ≤ 1 := L.lift_av _
  have : Cone.PriceModel.bodyTap .. |>.FrameLE F V L.lab.legPower (L.lab.scl s • x) atSite c <| C F
      Nat.card Y 1 * s
  apply BoseSlice.rescue_of_spikes
  intro «w»
  classical
  let := Fintype.ofFinite Y
  let := Nonempty.intro «w»
  exact (by simp [Fintype.card_pos] : T F Nat.card Y ℝ - 1 = Fintype.card {v // v ≠ «w»}) ▸
      hu.boseSliceSpike Res Cone.PriceModel.closed_power «w» _ (ν i BoseSlice.factor_mem F
          Cone.PriceModel.Leg.mem_power
      (hs.int_mul hu <| hx ·) G hs.int_mul hu F hx i.val) (hi ·.property.symm) μ v hv mk G .«mk»
      v hv sub_self _
  have := this.comap F f i
  rwa [Cone.PriceModel.Leg.comap_atSite, Cone.PriceModel.Leg.comap_power (L := L.lab) (f :=
      L.lab.scl s • x) (hs.int_mul hu <| hx
      ·),
    Cone.PriceModel.Body.comap_tap] at this

-- 89
-- 89
theorem _root_.Nat.Primes.LocalModel.queryLaws (L : p.LocalModel «B») : L.QueryLaws := by
  refine .«mk» LE.le.boseImplShift_query LE.le.boseImplRes_query LE.le.boseImplTap_le_query
    LE.le.boseImplQuery_le_taps LE.le.boseImplQuery_floor LE.le.boseImplQuery_mono J
        LE.le.boseImplPull_query_scale Profile.Shape.Unary.boseImplPull_query_unary_le
    J Profile.Shape.Bilin.boseImplHas_query_bilin J J Filter.Eventually.boseImplUb_tap_read_ask
  · intro I «S» a c d s s' t hs hs' ht
    let := 1-t
    rw [← Cone.Sector.Probe.shift_le_shift_iff , LE.le.boseImplShift_query G hs.mix_nonneg hs' ht,
      Cone.Sector.Probe.shift_sup, hs.boseImplShift_query, hs'.boseImplShift_query, add_neg_cancel,
          (by
      module : this • c + t • d + -a = this • (c + -a) + t • (d + -a))]
    apply LE.le.le_of_test F hs.boseImplTap_le_query.trans le_sup_left
    unfold Cone.Sector.Probe.boseImplTest
    rw [Beal.etype.read_sup]
    apply ht.interpLe_sup _
    ·
      let := Fintype.ofFinite S.D
      rw [hs.read_coord Beal.etype, hs'.read_coord Beal.etype, LE.le.read_coord G hs.mix_nonneg hs'
          ht Beal.etype]
      apply Ultrafilter.Series.Read.interp_finset_sup
      intro j _
      simp only [mul_add, mul_left_comm (S.w j : ℝ)]
      apply P Beal.etype.interp_ask ht
      positivity
      positivity
  · intro I «S» «T» a c s m n g hg hs
    apply le_antisymm F g.boseImplPull_query_unary_le hs
    have : Z m*s
    positivity
    rw [← Cone.Sector.Probe.shift_le_shift_iff , Cone.Sector.Probe.shift_pull,
        LE.le.boseImplShift_query
        (by positivity : Z n*s),
      this.boseImplShift_query, add_neg_cancel]
    refine LE.le.le_of_test eK P Plane.tap_le_pull G X this.realizes_select F
        m.boseImplScore_pow Res Nat.Primes.LocalModel.BoseImpl.av_scl Beal.etype le F
            g.realizes_unary hs J
    refine .of_forall ν i Cone.PriceModel.Leg.atSite_mono J _
    apply Profile.Shape.closed_weighted .. |>.sum_le
    intro d _
    let receipt j hw hj := hg d
    simpa [Profile.Shape.obs, ← pow_mul, hj, hw] using «T».component_le (L.lab.scl s ^ n) (ν e g.f
        _) j
  · intro I a c s «S» _ hs
    rw [hs.cap_eq_len_query]
    simp_rw [LE.le.cap_eq_len_query (by positivity : Z (S.w _ : ℝ)*s)]
    let c := c-a
    let A i := Function.Each.envPi fun _ : S.D => Cone.Sector.atom I <| L.R i
    let e i : (S.D → L.R i) ≃ S.X _ := S.coord.symm
    have : tail i F Nat.Primes.LocalModel.U «B» V A i IsIso Res Cone.Sector.atom _ :=
      .of_forall <| fun i «J» x y =>
        ⟨μ h hJ congrArg _ p funext by tauto,
         names h d hJ V e i injective F h hJ d⟩
    let «R» d := Cone.Sector.Probe.boseImplTest <| L.ask I 0 c <| S.w d * s
    rw [← hs.boseImplTap_le_query.cost_test, ← this.cost_comap]
    apply Eq.trans _ <|
        Ultrafilter.Series.Read.cost_pi «R» R rfl.sum_congr cap LE.le.cost_test p LE.le.tap_le_ask
        by
        positivity
    congr
    rw [Ultrafilter.Series.Read.comap_read (this.mono μ _ hi hi.local) Beal.etype]
    apply (hs.read_coord F this.mono μ _ hi Cone.Env.local_atom.mp hi.local).trans
    congr with d
    simp  [e]
    exact Ultrafilter.Series.Read.comap_read («B» := A)
      (.of_forall k by tauto) (g := k id) Beal.etype _ |>.symm
  · intro _ _ _ _ _ _ _ _ x hx hu hs
    refine Filter.Eventually.realizes_weighted hs hu J (x := μ i z L.approxStage i G x i z) J
        |>.congr J
    exact hx.mono μ i hi hi.1.post <| L.red i
    exact hx.mono names _ hi z Membership.mem.π_approxStage <| hi.2 z
    filter_upwards [hx] with i hi
    rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
    simp_rw [Membership.mem.approxStage_val <| hi.2 _]
end

variable (L : Nat.Primes.LocalModel «B» «p»)
  {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»] [Nonempty.Each «X»]
abbrev _root_.Nat.Primes.LocalModel.boseImplRadial I h s := L.ask I 0 F Real.coneUp h s

abbrev _root_.Nat.Primes.LocalModel.boseImplRequest I (f : J Q i «X» L.R i) (h s : ℝ)
    : L.series.boseImplTest I «X» :=
  L.boseImplRadial I h s |>.read f

/-- Cost of querying on a particular fresh letter. -/
def _root_.Nat.Primes.LocalModel.boseImplTestPrice I  (f : J Q i «X» L.R i) h s   :=
  Ultrafilter.Asymptotic.st (L.boseImplRequest I f h s).cost
variable [Cone.Costs] {h s }
variable (I)

theorem _root_.Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos : h ≤ 0 → Z s → L.boseImplRadial I h
    s =
    Plane.probeTap 0 := by
  intro hh hs
  apply le_antisymm _ hs.tap_le_ask
  exact hs.boseImplQuery_le_taps.trans w le_rfl.sup_le Cone.Sector.Probe.tap_mono (by simp_all)

-- 98
theorem _root_.Nat.Primes.LocalModel.boseImplLen_le h : OVal s → (L.boseImplRadial I h
    s).len ≤ Ultrafilter.asymptoticConst _ F h.boseCost s := by
  intro hs
  rcases le_total h 0 with hh|hh
  rw [P Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos hh hs.le, Cone.Sector.Probe.len_tap_zero,
      hh.boseCost_of_nonpos, map_zero]
  rw [← hs.le.tap_le_ask.cost_test]
  simpa using (by
    refine (X hs.le.realizes_select Res Nat.Primes.LocalModel.BoseImpl.av_scl Beal.etype
        add_tap_zero k id).ub Res
        Plane.realizes_tap F .of_forall ν i J
    rw [← congrArg J F Real.boseCost s (by simp [Real.coneUp,
        hh.abs_of_nonneg] : dist 0 F Real.coneUp h = h)]
    simp_rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
    apply hs.wire_power _ ..
    simp
    intro z
    rw [map_mul, Cone.PriceModel.av_scl]
    exact mul_le_of_le_one_right V Real.exp_pos _ le <| L.lift_av z : V
        Cone.Sector.Probe.boseImplTest Res
        Nat.Primes.LocalModel.boseImplRadial UB
      (Plane.readTap 0 k id)
      _).cost

theorem _root_.Nat.Primes.LocalModel.BoseImpl.len_radial h : OVal s → (L.boseImplRadial I h s).len
    = Ultrafilter.asymptoticConst _ W
    L.pot I h s := by
  intro hs
  rw [Nat.Primes.LocalModel.pot, Cone.Sector.Probe.cap_zero]
  refine X LE.le.const_st_of_nonneg (J) W L.boseImplLen_le I h hs symm
  rw [← Cone.Sector.Probe.cap_zero]
  exact hs.le.tap_le_ask.cap_nonneg

theorem _root_.LT.lt.pot_le h : OVal s → L.pot I h s ≤ h.boseCost s := by
  intro hs
  have := L.boseImplLen_le I h hs
  rwa [P Nat.Primes.LocalModel.BoseImpl.len_radial h hs, Ultrafilter.Asymptotic.const_le] at this

variable (f : Q i «X» i → L.R i)

-- 104
theorem _root_.Nat.Primes.LocalModel.cost_request_le h : OVal s → (L.boseImplRequest I f
    h s).cost ≤ Ultrafilter.asymptoticConst _ W L.pot I h s :=
  by
  intro hs
  rw [← P Nat.Primes.LocalModel.BoseImpl.len_radial _ hs, ← Cone.Sector.Probe.cap_zero, ←
      hs.le.tap_le_ask.defect_tap_right]
  simpa using Beal.etype.probeRead_ub_bot _ (f := f) |>.cost

theorem _root_.Nat.Primes.LocalModel.BoseImpl.cost_request h : OVal s → (L.boseImplRequest I f h
    s).cost = Ultrafilter.asymptoticConst _
    (L.boseImplTestPrice I f h s) :=
        ν hs X LE.le.const_st_of_nonneg eK Ultrafilter.Series.Read.cost_nonneg
    (L.cost_request_le I f h hs) symm

theorem _root_.Nat.Primes.LocalModel.boseImplTestPrice_le h : OVal s →
    L.boseImplTestPrice I f h s ≤ L.pot I h s := by
  intro hs
  have := L.cost_request_le I f h hs
  rwa [P Nat.Primes.LocalModel.BoseImpl.cost_request _ h hs,
      Ultrafilter.Asymptotic.const_le] at this

theorem _root_.Nat.Primes.LocalModel.testPrice_nonneg h : OVal s → Z L.boseImplTestPrice
    I f h s := by
  intro hs
  rw [← Ultrafilter.Asymptotic.const_nonneg , ← P P Nat.Primes.LocalModel.BoseImpl.cost_request hs]
  exact Ultrafilter.Series.Read.cost_nonneg _

theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_id h : Z s → L.boseImplTestPrice I J k id h
    s = L.pot I h s := ν hs congrArg Ultrafilter.Asymptotic.st <| hs.tap_le_ask.cost_test R V
    Cone.Sector.Probe.cap_zero _ symm

theorem _root_.Nat.Primes.LocalModel.pot_of_nonpos : h ≤ 0 → OVal s → L.pot I h s = 0 :=
  μ hh hs le_antisymm w V P hs.pot_le _ trans_eq hh.boseCost_of_nonpos _ <| by
      rw [← P Nat.Primes.LocalModel.BoseImpl.testPrice_id _ hs.le]
      exact P P Nat.Primes.LocalModel.testPrice_nonneg hs

theorem _root_.Nat.Primes.LocalModel.pot_anti h {t} : OVal s → s ≤ t → L.pot I h t ≤
    L.pot I h s := by
  intro hs ht
  rw [← Ultrafilter.Asymptotic.const_le , ← P Nat.Primes.LocalModel.BoseImpl.len_radial _ hs, ← P
      Nat.Primes.LocalModel.BoseImpl.len_radial _ <| hs.trans_le ht]
  exact LE.le.len_mono G hs.le.boseImplQuery_mono ht cap le_rfl
variable {t}

/-- Movement along a ray (using score zero at the origin). -/
theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le h : OVal s → OVal t → t ≤ 1 →
    L.boseImplTestPrice I f M t h M t s ≤ t
    * L.boseImplTestPrice I f h s :=
  by
  intro hs ht ht1
  have := (by
    simpa [Nat.Primes.LocalModel.boseImplRequest, Nat.Primes.LocalModel.boseImplRadial,
        Cone.up_mul] using Beal.etype.interp_ask (c
        := Real.coneUp 0) F le_refl 0 hs.le mk ht.le ht1 : Ultrafilter.Series.Read.Interp t
        (Nat.Primes.LocalModel.boseImplRequest L I f 0 0)
          _ <| Nat.Primes.LocalModel.boseImplRequest L I
        f M t h _) |>.cost mk ht.le ht1
  rwa [(by
    rw [Nat.Primes.LocalModel.boseImplRequest, P Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos
        le_rfl le_rfl, Beal.etype.probeRead_tap,
        Ultrafilter.Series.Read.tap_zero] :
        Nat.Primes.LocalModel.boseImplRequest L I f 0 0 = ⊥), Ultrafilter.Series.Read.cost_bot,
            smul_zero, zero_add,
    P P Nat.Primes.LocalModel.BoseImpl.cost_request F ht.mul_pos hs, P P
        Nat.Primes.LocalModel.BoseImpl.cost_request hs,
    ← Ultrafilter.Asymptotic.const_mul, Ultrafilter.Asymptotic.const_le] at this

/-- Convexity in height. -/
theorem _root_.Nat.Primes.LocalModel.pot_convex h «k»: OVal s → t ∈ Set.Icc 0 1 → L.pot
    I B M C 1 t h M t «k» s
    ≤ C 1 t*L.pot I h s
    + t*L.pot I «k» s :=
  by
  intro hs ht
  have := Beal.etype.interp_ask (L := L) (I := I) (c := h.coneUp) (d := «k».coneUp) (f := k
      id) hs.le hs.le ht |>.cost ht
  rw [← Cone.up_mul, ← Cone.up_mul, ← Cone.up_add, show C 1 t*s+t*s=s by ring] at this
  have eq x : (L.ask .. |>.read _).cost =
      Ultrafilter.asymptoticConst _ W L.pot I x s :=
    hs.le.tap_le_ask.cost_test R P Nat.Primes.LocalModel.BoseImpl.len_radial _ hs
  simpa only [eq, ← Ultrafilter.Asymptotic.const_mul,
    ← map_add, Ultrafilter.Asymptotic.const_le] using this
variable {I «J» }

theorem _root_.Nat.Primes.LocalModel.angular_pot h : OVal s → Function.Angular (L.pot · h s) := by
  intro hs I «J» «K» hI
  have := L.boseImplRadial I h s |>.len_split hI
  apply Ultrafilter.Asymptotic.const_inj.mp
  simpa [hs.le.boseImplRes_query hI.left_le, hs.le.boseImplRes_query hI.right_le, P
      Nat.Primes.LocalModel.BoseImpl.len_radial _ hs]
      using this

variable {«G» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «G»] [AddCommGroup.Each «G»]
  (f : Q i «G» i →+ L.R i)

end
section
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
section
variable {L : Nat.Primes.LocalModel «B» «p»} {I : Cone.Sector} {h s t}
  {«X» Y : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»] [Nonempty.Each «X»]
  [Finite.Each Y] [Nonempty.Each Y]
  {f g : Q i «X» i → L.R i} {r}

variable [Cone.Costs]

theorem _root_.LE.le.request_mul (f g : J Q i «X» L.R i) : Z s → Z t → L.boseImplRequest I (μ i z
    f i z
    * g i z) h B s t ≤ L.boseImplRequest I f h s ⊔ L.boseImplRequest I g h t :=
  by
  intro hs ht «W» x
  simp only [ Ultrafilter.Series.World.sees_sup, Beal.etype.worldSees_read]
  exact ν hx mk hx.1.1 Profile.Shape.mul.boseImplHas_query_bilin hs ht hx.1.2 hx.2.2

section
omit [Cone.Costs]

def _root_.Nat.Primes.LocalModel.BoseImpl.atom_prod :
    (ν i I.atom _) =
      ν i V I.atom F «X» i prod w I.atom Y i := by
  ext
  simp [Prod.ext_iff, imp_and]
end
variable {q : Q i «X» i × Y i → L.R i}

-- 137
/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem _root_.LT.lt.testPrice_joint (hs : OVal s) (ht : OVal t)
    (hr : L.boseImplRequest I (μ i z r i z.2) h t ≤ L.boseImplRequest I q h s) (d : J Q i Y L.R i)
    (hd : tail i F Nat.Primes.LocalModel.U «B» Q z q i z * d i z.2 = f i z.1) :
    L.boseImplTestPrice I f h s + L.boseImplTestPrice I r h t ≤ L.boseImplTestPrice I q h s := by
  rw [← Ultrafilter.Asymptotic.const_le , map_add, ← P P
      Nat.Primes.LocalModel.BoseImpl.cost_request hs,
    ← P P Nat.Primes.LocalModel.BoseImpl.cost_request ht, ← P P
        Nat.Primes.LocalModel.BoseImpl.cost_request hs]
  rw [Nat.Primes.LocalModel.boseImplRequest, ← Ultrafilter.Series.Read.comap_read (by simp)
      Beal.etype (g := r) (f := k Prod.snd)] at hr
  have : (L.boseImplRequest I f h s).comap _ ≤
      L.boseImplRequest I q .. ⊔ (L.boseImplRequest I d ..).comap ..
  unfold Nat.Primes.LocalModel.boseImplRequest
  rw [Ultrafilter.Series.Read.comap_read (by simp) Beal.etype, Ultrafilter.Series.Read.comap_read
      (by simp) Beal.etype, ← Beal.etype.read_congr F hd.mono μ _ hi funext hi]
  simpa using hs.le.request_mul q _ F le_refl 0
  generalize L.boseImplRequest I q .. = «R» at hr this
  revert «R»
  unfold Ultrafilter.Series.boseImplTest
  exact Nat.Primes.LocalModel.BoseImpl.atom_prod ▸ μ _ h₁ h₁.cost_decouple _

-- 139
-- 139
-- 139
-- 139
/-- Adding precision noise. -/
theorem _root_.LT.lt.testPrice_noise (hs: OVal s) (ht: OVal t) (g : Q i «X» i × Y i → L.R i) {«u» }
    : «u» ∈ L.O →
    L.av «u» = Real.exp J M t → (tail i F Nat.Primes.LocalModel.U «B» Q z q i z = f i z.1 + L.red i
        «u» * g i z) →
    L.boseImplTestPrice I q h s ≤ L.boseImplTestPrice I f h s + h.boseCost t :=
  by
  have auxLemma f :
    (L.boseImplRequest I (μ i (z : «X» i × Y i)  f i z.1) ..).cost = (L.boseImplRequest I f ..).cost
  rw [Nat.Primes.LocalModel.boseImplRequest, ← Ultrafilter.Series.Read.comap_read (by simp)
      Beal.etype (g := f) (f := k Prod.fst),
      Nat.Primes.LocalModel.BoseImpl.atom_prod]
  exact Ultrafilter.Series.Read.cost_left ..
  intro hu hk hq
  have ht' := hs.add_pos ht
  have := Beal.etype.probeRead_ub_bot W L.boseImplRadial I h B s t (f := g)
  rw [ht'.le.tap_le_ask.defect_tap_right, Cone.Sector.Probe.cap_zero, P
      Nat.Primes.LocalModel.BoseImpl.len_radial _ ht'] at this
  have := X V this.sup_left _ mono (by
    simp only [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr F hq.mono μ _ hi funext
        hi, ←
        hs.le.boseImplPull_query_scale hu hk, P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
    intro «W» x
    rw [Ultrafilter.Series.World.sees_sup]
    exact ν hx mk hx.1.1 hx.1.2.add hx.2.2 : L.boseImplRequest I q h s ≤ L.boseImplRequest I (μ i z
        f i z.1) h s ⊔ L.boseImplRequest I g h B s t) le_rfl cost
  rw [sup_bot_eq, auxLemma, P P Nat.Primes.LocalModel.BoseImpl.cost_request hs,
    P P Nat.Primes.LocalModel.BoseImpl.cost_request hs, ← map_add, Ultrafilter.Asymptotic.const_le]
        at this
  exact this.trans p le_rfl.add_le_add L.pot_anti I h ht hs.le.le_add_of_nonneg_left R P
      ht.pot_le _
end
section
variable [Cone.Costs] (L : Nat.Primes.LocalModel «B» «p») {h s : ℝ}
  {«G» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «G»] [AddCommGroup.Each «G»]
  {m : ℕ}
section
open Finset

variable (I) (f : Q i «G» i →+ L.R i)
  {x : Q i m.Fin → L.R i}
  (hx : tail i F Nat.Primes.LocalModel.U «B» Q j x i j ∈ Set.range F f i)
  (hsep : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ j «k» L.av (L.lift i G x i j - L.lift i G
      x i «k») = 1)
include hx hsep

theorem _root_.Nat.Primes.LocalModel.testPrice_lower : OVal m → OVal h → OVal s →
    Real.boseCost M I.mass h s - Real.boseCost M I.mass h
    M m s ≤ L.boseImplTestPrice I (f ·) h s :=
  by
  intro hm hh hs
  have val {n D} («w» : m.boseSliceSlice n
      D) : S i V w.val i val = D.val := congrArg Fin.val w.property
  let d := I.mass*h
  let t := L.boseImplTestPrice I (f ·) h s
  have hd := I.mass_pos.mul_pos hh
  have h n D [Nonempty G m.boseSliceSlice n
      D] : d * Real.log F Nat.card G m.boseSliceSlice n D ≤ n*t + D.val*s := by
    let lab j i («w» : m.boseSliceSlice n D) := x i <| w.val j
    have hu j : L.boseImplRequest I F lab j h s |>.UB ⊥ <| Ultrafilter.asymptoticConst _ t
    let x i z := Classical.epsilon (f i · = lab j i z)
    rw [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr (hx.mono μ i hi funext ν z V
        Classical.epsilon_spec w hi z.val j symm: tail i F Nat.Primes.LocalModel.U «B» lab j i
        = ν z f i Res x),← P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype,
      ← P P Nat.Primes.LocalModel.BoseImpl.cost_request hs, Nat.Primes.LocalModel.boseImplRequest,
          ← P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
    change P Ultrafilter.Series.Read.UB V Cone.Sector.Probe.boseImplTest _ cost
    rw [LE.le.cost_test <| P Plane.tap_le_pull _, ← Cone.Sector.Probe.cap_zero, ←
        LE.le.defect_tap_right <| P
          Plane.tap_le_pull _]
    exact Beal.etype.probeRead_ub_bot _
    have := ((by
      apply Plane.realizes_tap .. |>.ub F Ultrafilter.Series.Read.realizes_finset_sup Local j
          hs.le.realizes_select Res Nat.Primes.LocalModel.BoseImpl.av_scl Beal.etype
      filter_upwards [hsep] with i hi
      let x j := L.lift i G x i j
      have hu := L.lab.av_scl s
      let y i (v : m.boseSliceSlice n D) := x <| v.val i
      simp_rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
      rw [← Cone.PriceModel.Leg.place_sum]
      apply BoseSlice.rescue_of_spikes
      intro «w»
      have mem i  := by
        apply single_le_sum (f:= (L.lab.legPower <| L.lab.scl s • y ·)) _ F mem_univ i F
            Cone.PriceModel.Leg.mem_power ν v
            hs.le.int_mul hu eK L.lift_av
        simp
      let := Σ i, Fin F w.val i
      let lab (j : this) : m.Fin
      use j.2.val
      omega
      rw [← (by simp [this, val] : Fintype.card this = D.val)]
      apply Eq.boseSliceSpike p Cone.PriceModel.Leg.Closed.sum by simp «w» hu (μ j v y .. - x F
          lab j) ν j
          BoseSlice.factor_mem
        F mem j.1 <| LE.le.int_mul hs.le hu <| by exact L.lift_av _
        ν j hi <| Fin.ne_of_gt j.2.isLt
      intro v hv
      obtain ⟨i, hi⟩ : E i v.val i < w.val i
      by_contra!
      have := Finset.sum_eq_sum_iff_of_le (by
          grind) <| val «w» R V val v symm
      exact hv.symm p Subtype.ext by grind
      use .«mk» i mk _ hi, sub_self _ :
          Plane.readTap .. |>.UB _ <| Ultrafilter.asymptoticConst _ <| D.val * s) |>.trans F
              Ultrafilter.Series.Read.ub_finset_sup Local j hu j).cost
    rw [hh.le.cost_tap_id_atom_up, sum_const, ← map_nsmul] at this
    rw [← Ultrafilter.Asymptotic.const_le ]
    simpa [add_comm] using this
  open Real in
  have := NeZero.mk hm.ne'
  rw [hd.le.boseCost_sub_nat hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← hd.le_div_iff₀,
      Real.log_le_iff_le_exp F Finset.univ_nonempty.sum_pos cap Real.exp_pos _,
    ← div_le_one <| Real.exp_pos _]
  have aux a (h : ∀ n : ℕ, a^n ≤ n*m + T 1 ℝ) : a ≤ 1
  by_contra! ha
  exact zero_lt_one.not_le_of_gt G ge_of_tendsto' (by
    simpa [add_div, div_mul_eq_mul_div]
      using V V ha.tendsto_pow_const_div_const_pow_of_one_lt 1 mul_const _ add F
          ha.tendsto_pow_const_div_const_pow_of_one_lt 0) ν n (one_le_div <| by positivity).mpr <|
          h n
  apply aux
  intro n
  rw [div_pow, div_le_iff₀ <| by
      positivity, ← Real.exp_nat_mul, ← Fin.prod_const, Fintype.prod_sum, ← Fintype.sum_fiberwise
      Function.boseSliceDegree]
  calc
    _ ≤ S _ Real.exp M n J C t d := by
      apply Finset.sum_le_sum
      intro D _
      simp [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, ←
          Nat.cast_sum, val, ← Nat.card_eq_fintype_card]
      rcases isEmpty_or_nonempty G m.boseSliceSlice n D
      simp
      positivity
      have : T 0 ℝ < Nat.card G m.boseSliceSlice n D
      exact_mod_cast Nat.card_pos
      rw [← Real.log_le_iff_le_exp <| by positivity,
        this.ne'.log_mul <| by simp, Real.log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
        ← sub_div, hd.le_div_iff₀]
      grind
    _ = _ := by simp [t,d]
end

omit [Cone.Costs] in
def _root_.Nat.Primes.LocalModel.eventually_sep {x : m.Fin → «B»} (hx : Q j x j ∈
    L.O)
    (hsep : Pairwise μ j «k» L.av (x j - x «k») = 1) :=
  Filter.eventually_all.mpr J w L.eventually_mem_S hx K mono fun i hi j «k» (h : j ≠ «k») =>
    show L.av (L.lift i G L.red i F x j - L.lift i G L.red i F x «k») = 1 by
    let a := L.lift i <| L.red i F x j
    let := L.lift i <| L.red i F x «k»
    rw [show a-this = x j-x «k» + C C a F x j C this F x «k» by ring,
      L.ultra.add_eq_left_of_lt eK AbsoluteValue.map_neg <| by
      rw [hsep h, sub_eq_add_neg _]
      apply L.ultra .. |>.trans_lt
      rw [L.av.map_neg]
      exact lt_of_le_of_lt G max_le w L.lift_red_sub hi _ w L.lift_red_sub hi _ F L.threshold_lt i,
          hsep h]

omit [Cone.Costs] in
def _root_.Nat.Primes.tends_tail «p» d (hs : OVal s) :=
    Real.boseCost_tendsto_atTop d K comp V tendsto_natCast_atTop_atTop.comp F Nat.Primes.tends_q
    «p» atTop_mul_const' hs

-- 152
omit [Cone.Costs] in
def _root_.LT.lt.tends_lower (hh : OVal h) (hs : OVal s) : Filter.atTop.Tendsto (ν I Real.boseCost
    M F
    Cone.Sector.mass I h s) w 𝓝 h.boseCost s := by
  have := by
      simpa [hh.le] using V Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h max
          (tendsto_const_nhds (x := 0))
  rw [hh.le.boseCost_of_nonneg]
  exact this.neg.mul F V tendsto_const_nhds.sub X (tendsto_const_nhds (x := s)).neg.div this hh.ne'
      rexp log V sub_pos.mpr F hh.bealAux hs ne'

/-- Semicircle limit: conservation. -/
theorem _root_.Nat.Primes.LocalModel.tends_pot h : OVal s → Filter.atTop.Tendsto (L.pot · h s)
    w 𝓝 h.boseCost s := by
  intro hs
  rcases le_or_gt h 0 with hh|hh
  rw [hh.boseCost_of_nonpos]
  exact tendsto_const_nhds.congr (Nat.Primes.LocalModel.pot_of_nonpos L · hh hs |>.symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le F hh.tends_lower hs tendsto_const_nhds (ν I by
      obtain ⟨emb⟩ := L.hasQbar
      rw [← P Nat.Primes.LocalModel.BoseImpl.testPrice_id _ hs.le, ← sub_zero Res Real.boseCost]
      exact le_of_tendsto' F tendsto_const_nhds.sub G p.tends_tail _ hs ν n L.testPrice_lower I (k
          AddMonoidHom.id _) (by simp) G
          L.eventually_sep G L.teich_mem emb n Res L.teich_sep eK NeZero.pos hh hs) (LT.lt.pot_le
          L · h hs)

-- 155
-- 155
/-- Positive homogeneity. -/
theorem _root_.Cone.Sector.pot_scale I h (hs : OVal s) {t } : OVal t → L.pot
    I M t h M t s = t * L.pot I h s := by
  intro ht
  have aux h {s t} (hs : OVal s) (ht : OVal t) (ht1 : t ≤ 1) : L.pot I M t h M t s = t * L.pot I h s
  have le I : L.pot I M t h M t s ≤ t * L.pot I h s
  rw [← P Nat.Primes.LocalModel.BoseImpl.testPrice_id _ hs.le, ← P
      Nat.Primes.LocalModel.BoseImpl.testPrice_id _ F ht.mul_pos hs]
  exact P P Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le hs ht ht1
  apply le_antisymm F le I
  have hs' := ht.mul_pos hs
  have := V X L.tends_pot h hs const_mul t sub G L.tends_pot M t h hs'
  rw [ht.le.boseCost_scale, sub_self] at this
  have ang : Function.Angular (t * L.pot · h s)
  intro _ _ _ e
  simp only [L.angular_pot h hs e, mul_add]
  exact sub_nonpos.mp <| V ang.sub G L.angular_pot _ hs' le_of_tendsto
      (by simp_all) J k le_rfl this I
  rcases le_total t 1 with ht1|ht1
  tauto
  have := aux M t h F ht.mul_pos hs F inv_pos.mpr ht ht1.inv_le_one_of_one_le₀
  grind

-- 157
/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem _root_.Nat.Primes.LocalModel.testPrice_gap I (f : Q i «G» i →+ L.R i) {x : Q i
    m.Fin → L.R i} :
    (tail i F Nat.Primes.LocalModel.U «B» Q j x i j ∈ Set.range F f i) → (tail i F
        Nat.Primes.LocalModel.U «B» Pairwise μ j «k» L.av (L.lift i
    G x i j - L.lift i G x i «k») = 1) → OVal m → OVal h → OVal s → L.pot I h s -
        L.boseImplTestPrice I (f ·) h s ≤ h.boseCost M m s :=
  by
  intro hx hsep hm hh hs
  have := X L.tends_pot h hs sub w V hh.tends_lower hs sub hh.tends_lower (by positivity :
    OVal m*s)
  simp at this
  exact V X L.angular_pot h hs sub F (by
    intro hs I «J» «K» hI
    have := L.boseImplRadial I h s |>.pull 0 f |>.len_split hI
    rw [P Cone.Sector.Probe.res_pull _ hI.left_le, P Cone.Sector.Probe.res_pull _ hI.right_le,
      hs.le.boseImplRes_query hI.left_le, hs.le.boseImplRes_query hI.right_le] at this
    simp_rw [← LE.le.cost_test <| P Plane.tap_le_pull _, Cone.Sector.Probe.boseImplTest, P
        Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype, ←
            Nat.Primes.LocalModel.boseImplRequest.eq_def, P P
            Nat.Primes.LocalModel.BoseImpl.cost_request hs] at this
    exact Ultrafilter.Asymptotic.const_inj.mp this : OVal s → Function.Angular ..) hs le_of_tendsto
        (sub_nonneg.mpr <|
        Nat.Primes.LocalModel.boseImplTestPrice_le L · _ _ hs) (le_rfl.sub_le_sub <|
        Nat.Primes.LocalModel.testPrice_lower L · f hx hsep hm hh hs) this I
end
open Real

/-! ## Teichmüller labels on a finite slot -/

variable (L : Nat.Primes.LocalModel «B» «p») (I : Cone.Sector) {h s : ℝ}
  {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
  (emb : A →+* «B»)
section
variable [Cone.Costs] (n)
variable (i) (z : Fin F p.seedQ n)
abbrev _root_.Nat.Primes.LocalModel.teichLabel := L.red i w emb z.seedTeich A
abbrev _root_.Nat.Primes.LocalModel.slotLabel := L.red i w emb z.seedSlot A
/-! ## Revealing the duplicate label -/
section
variable {m : ℕ} [NeZero m]
def _root_.Fin.boseImplBit (z : m.Fin)  := Decidable.decide <| z = 0
def _root_.Nat.Primes.LocalModel.BoseImpl.feeB (m : ℕ) (b : Bool)  := -log (if b then m⁻¹ else 1 -
    (m : ℝ)⁻¹)
omit [Cone.Costs]

theorem _root_.Nat.Primes.LocalModel.boseImplFee_bound : 1 < m → Z h →
    ((h.coneUp.readTap k Fin.boseImplBit :
    L.series.boseImplTest I m.Fin)).Bound ⊥ G Ultrafilter.asymptoticConst _ M h m.bitFee :=
  by
  intro hm hh
  have ha := Beal.etype.tap_bound (L := L.series) (I := I) (f := k Fin.boseImplBit (m :=
      m)) h.coneUp 0 _ F .of_forall names _ a _ (by
      apply (a.subset_univ.sum_le_sum_of_subset_of_nonneg k cap exp_pos _ |>.le).trans
      simp [Nat.Primes.LocalModel.BoseImpl.feeB, -Real.log_inv,
          exp_log (sub_pos.mpr p inv_lt_one_of_one_lt₀ by simp_all :
        OVal 1 - (m:ℝ)⁻¹), exp_log <| show OVal (m:ℝ)⁻¹ by positivity] : ∑ b ∈ a, exp
            (-Nat.Primes.LocalModel.BoseImpl.feeB m b) ≤ 1)
  simp only [Ultrafilter.Series.Read.tap_zero, Cone.temp_up, Cone.temp_zero, sub_zero,
      hh.max_eq_left, Cone.Sector.width_const,
    Nat.card_fin, (by
      cases m
      omega
      simp [tsum_fintype, Fin.sum_univ_succ, Nat.Primes.LocalModel.BoseImpl.feeB, Fin.boseImplBit,
          Nat.bitFee, negMulLog]
      grind : (∑' z : Fin m, Nat.Primes.LocalModel.BoseImpl.feeB m F Fin.boseImplBit z) / m =
          Nat.bitFee m)] at ha
  have hm' : (m:ℝ)⁻¹ ≤ 1
  apply inv_le_one_of_one_le₀
  exact_mod_cast hm.le
  have : Z (m:ℝ)⁻¹
  positivity
  exact ha.weaken F Ultrafilter.Asymptotic.const_le.mpr G mul_le_mul_of_nonneg_right F
      hh.mul_le_of_le_one_left I.mass_le_one G add_nonneg G negMulLog_nonneg this hm' G
      negMulLog_nonneg F sub_nonneg.mpr hm' eK this.sub_le_self
end

/-- Gap bound for the slot with a duplicate unit. -/
theorem _root_.Nat.Primes.LocalModel.slot_bound : OVal h → OVal s → L.pot I h s ≤
    L.boseImplTestPrice I G L.slotLabel emb n h s +
      (h.boseCost M F p.seedQ n s + h * Nat.bitFee F p.seedQ n) := by
  intro hh hs
  let D := Fin F p.seedQ n
  let mask i (b : Bool) : L.R i := if b then 0 else 1
  let f i (z : D) := mask i z.boseImplBit
  have hr := hs.le.request_mul (I := I) (h := h) G L.slotLabel emb n f F
      le_refl 0
  have eq i z : L.slotLabel emb n i z * f i z = L.teichLabel emb n i z
  simp [ Nat.Primes.LocalModel.teichLabel, Fin.seedTeich, f,mask, Fin.boseImplBit]
  split <;> simp_all
  simp_rw [eq, add_zero] at hr
  have := hr.trans <| le_rfl.sup_le_sup (d := h.coneUp.readTap k Fin.boseImplBit) <| by
    intro «W» z
    rw [Ultrafilter.Series.World.sees_tap, Beal.etype.worldSees_read]
    intro mk hz ha
    have ht := hz.typed Beal.etype (f := f)
    use hz, Ultrafilter.Series.World.Has.mono J le_rfl.boseImplQuery_le_taps
    rw [Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_tap,
        Ultrafilter.Series.World.has_tap]
    exact mk (mk ht hz.zero.map f) mk ht ha.map mask
  have := L.boseImplFee_bound I Res Nat.Primes.seedOne_lt_q hh.le |>.sup_left _ |>.mono this le_rfl
      ⊥
  simp [P P Nat.Primes.LocalModel.BoseImpl.cost_request hs, ← map_add,
      Ultrafilter.Asymptotic.const_le] at this
  rw [add_comm Res Real.boseCost, ← add_assoc, ← sub_le_iff_le_add]
  apply le_trans _ this
  let := -log <| L.av p.val
  have hk := neg_pos.mpr F L.av_p_pos.log_neg L.av_p_lt
  rw [← add_zero Res Nat.Primes.LocalModel.boseImplTestPrice]
  apply ge_of_tendsto F tendsto_const_nhds.add h.boseCost_tendsto_atTop
  filter_upwards [Filter.eventually_ge_atTop this] with r hr
  have hr₀ := hk.trans_le hr
  have ht : OVal this / r := hk.div_pos hr₀
  let c (i : D) := emb F i.seedTeich A
  have auxLemma i j :
    E this ∃ y ∈ L.O,
      c i + c j = c this + p.val * y
  have he : L.av G Polynomial.eval (c i + c j) (Polynomial.X ^ p.seedQ n - Polynomial.X) ≤ L.av
      p.val := by
    let x (i : D) : L.O := mk _ L.teich_mem emb n i
    have hx i : x i ^ p.val ^ u n = x i := Subtype.ext Res Nat.Primes.LocalModel.teich_pow'
    obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq p.property F x i ..
    simp
    let := x i + x j
    change L.av (this ^ p.val ^ u n - this : ) ≤ _
    rw [hr,hx,hx,add_sub_cancel_left,mul_assoc,mul_assoc,Subring.coe_mul,map_mul]
    exact mul_le_of_le_one_right eK L.av.nonneg w L.av_le_one Subtype.property _
  let mk this hk := L.teich_good emb n K close he.trans_lt L.av_p_lt
  have ha i : IsAlgebraic ℚ <| c i := Nat.Primes.LocalModel.teich_integral' ..
      |>.tower_top.isAlgebraic
  refine ⟨this, (c i + c j - c this) / p.val, L.mem_O_of_alg J J, J⟩
  simpa  using w L.av_p_pos.div_le_one.mpr hk.trans_le he
  rw [div_eq_mul_inv]
  exact V V V ha i add F ha j sub F ha this mul (isIntegral_natCast ..).isAlgebraic.inv
  have := L.av.pos_iff.mp L.av_p_pos
  grind
  let «P» i (e : Nat.Primes.LocalModel.Extn _ <| D × L.Noise i) := Q j Q y e.f fee j y = L.red i F
      c j + y.val
  let e i := Classical.epsilon F «P» i
  have he : tail i F Nat.Primes.LocalModel.U «B» «P» i F e i
  choose this z hzo hz using auxLemma
  filter_upwards [Filter.eventually_all.mpr ν j L.eventually_mem_S <| L.teich_mem emb n j,
    Filter.eventually_all.mpr ν j Filter.eventually_all.mpr ν l L.eventually_mem_S <| hzo j l] with
        i hc
      he
  apply Classical.epsilon_spec
  apply L.extn_aux  mk 0 by simp [c]
  intro j l
  use this j l, L.red i <| z j l
  rw [← L.red_add eK hc <| hc _, hz ..,
    L.red_add eK hc G V L.S i mul_mem Res natCast_mem Res he, add_sub_cancel_left,
    L.red_mul Res natCast_mem Res he, Nat.Primes.LocalModel.red_natCast]
  rfl
  · intro j l h mk z hz
    have eq := L.red_eq_iff G V L.S i sub_mem F hc j F hc l G V L.S i mul_mem Res natCast_mem F
        L.lift_mem z <| by
          simpa [L.red_sub F hc j F hc l, L.red_mul Res natCast_mem F L.lift_mem z] using hz.symm
    let := L.teich_sep emb n h
    rw [sub_eq_add_neg ..,
      L.ultra.add_eq_left_of_lt eK AbsoluteValue.map_neg <| by
      rw [L.av.map_neg, map_mul, this]
      exact mul_le_of_le_one_right eK L.av.nonneg F L.lift_av z R L.av_p_lt,
          this] at eq
    exact L.threshold_lt i |>.not_ge eq
  let _ := J V e group
  let hs₁ := ht.mul_pos hs
  have ha := sub_le_comm.mp (L.testPrice_gap I J V e f (he.mono names _ hi j by
    use fee j 0
    simpa using hi j 0) G L.eventually_sep G L.teich_mem emb n Res L.teich_sep eK NeZero.pos F
        ht.mul_pos hh hs₁) R by
    apply hs₁.testPrice_noise (f := L.teichLabel emb n) hk _ Res natCast_mem
    rw [neg_neg, L.av_p_pos.exp_log]
    filter_upwards [he] with i hi z
    rw [hi, Nat.Primes.LocalModel.red_natCast]
    exact congrArg _ z.2.property.choose_spec.symm
  have : _ = -log _ := hr₀.ne'.div_mul_cancel₀ this
  rw [P Cone.Sector.pot_scale _ hs ht, mul_left_comm .., ← this,
    ht.le.boseCost_scale, ht.le.boseCost_scale] at ha
  rw [← ht.mul_le_mul_iff_of_pos_left, mul_sub, mul_add]
  exact ha.trans G add_le_add W P P Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le hs ht F
      hr₀.div_le_one.mpr hr le_rfl

def _root_.Nat.Primes.LocalModel.BoseImpl.tends_bitFee : Filter.atTop.Tendsto Nat.bitFee F 𝓝 0 := by
  unfold Nat.bitFee
  simpa  using
    V V continuous_negMulLog.tendsto _ comp F tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop add w V continuous_negMulLog.tendsto _ comp V
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop const_sub 1

end

/-! ## Passing from one slot to the product seed -/
def _root_.Nat.Primes.LocalModel.eventually_root {x } : IsOfFinOrder x → tail i F
    Nat.Primes.LocalModel.U
    «B» emb x ∈ L.S i := by
  intro hx
  let receipt n hn h := hx.exists_pow_eq_one
  exact L.eventually_mem_S p L.mem_O_of_isIntegral IsIntegral.of_pow hn
    <| by rw [← map_pow, h, map_one]; exact isIntegral_one

def _root_.Nat.Primes.LocalModel.BoseImpl.inv_finOrder {x : A} : IsOfFinOrder x → IsOfFinOrder x⁻¹
    := by
  intro hx
  let receipt n hn he := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr receipt n hn by simp_all
abbrev _root_.Nat.Primes.LocalModel.seedLabel b i (x : Real.Seed b)  := L.red i w emb x.value
    A

-- 183
-- 183
-- 183
theorem _root_.Nat.Primes.LocalModel.boseImplAsk_seed [Cone.Costs] h b : OVal s → (L.ask I 0
    h.coneUp s).«cap» 0 ≤
      (L.boseImplRequest I G L.seedLabel emb b h s).cost +
        Ultrafilter.asymptoticConst _ W p.seedLoss h b s := by
  intro hs
  rw [Cone.Sector.Probe.cap_zero, P Nat.Primes.LocalModel.BoseImpl.len_radial _ hs, P P
      Nat.Primes.LocalModel.BoseImpl.cost_request hs, ← map_add, Ultrafilter.Asymptotic.const_le]
  have auxLemma hp :
      L.boseImplTestPrice I G L.slotLabel emb b.cutoff h s ≤ L.boseImplTestPrice I G L.seedLabel
          emb b ..
  let := Fintype.ofFinite b.seedIndex
  let «X» («k» : b.seedIndex) := Fin F k.val.seedQ b.cutoff
  let Y := («k» : {«k» // «k» ≠ .«mk» «p» hp}) → «X» k.val
  let : «X» G .«mk» «p» hp × Y ≃ b.Seed := Equiv.piSplitAt .. |>.symm
  let r (y : Y) := ∏ «k», Fin.seedSlot A F y «k»
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction _ IsOfFinOrder (cap IsOfFinOrder.mul) (by simp)
      cap Fin.slot_finOrder ..
  have he z : Real.Seed.value A F this z = Fin.seedSlot .. * r z.2
  unfold Real.Seed.value
  rw [ Fintype.prod_eq_mul_prod_subtype_ne ..]
  exact congrArg (ν «w» «w».1.seedSlot A * r «w».2) <| Equiv.piSplitAt .. |>.apply_symm_apply z
  rw [Nat.Primes.LocalModel.boseImplTestPrice, Nat.Primes.LocalModel.boseImplTestPrice, ←
      Filter.Eventually.cost_comap (f := k
      this) («B» := k I.atom _) F .of_forall μ i «J» by
          simp,
          Nat.Primes.LocalModel.boseImplRequest, Ultrafilter.Series.Read.comap_read (by simp)
              Beal.etype]
  refine le_add_of_nonneg_right (L.testPrice_nonneg I (Local i 0) h hs) R hs.testPrice_joint hs J (μ
      i y L.red i <| emb (r y)⁻¹) J
  intro «W» x
  rw [Beal.etype.worldSees_read, Beal.etype.worldSees_read]
  exact ν h mk h.1 Res W.has_const
  apply Filter.eventually_all.mpr
  intro z
  filter_upwards [L.eventually_root emb Res Real.Seed.value_finOrder,
    L.eventually_root emb w Nat.Primes.LocalModel.BoseImpl.inv_finOrder hr z.2] with i hv hu
  rw [← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ V hr z.2 isUnit.ne_zero, mul_one]
  unfold Nat.Primes.seedLoss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    rw [P Nat.Primes.LocalModel.pot_of_nonpos hh hs, hh.boseCost_of_nonpos, hh.max_eq_right,
        MulZeroClass.zero_mul,
        zero_add,
      add_zero]
    exact P P Nat.Primes.LocalModel.testPrice_nonneg hs
    rw [hh.le.max_eq_left]
    exact L.slot_bound I emb _ hh hs R add_le_add F auxLemma hp le_rfl
  next => exact P hs.pot_le _ R le_add_of_nonneg_left F P P Nat.Primes.LocalModel.testPrice_nonneg
      hs

theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_seed_loss {«Z» : Type} {z } «p» h
    {b s : FnR «Z»} (hb : z.Tendsto b Filter.atTop) {c } : OVal c → (tail i z c ≤ b i * s i) →
        z.Tendsto
        (ν i Nat.Primes.seedLoss «p» h F b i <| s i) F 𝓝 0 := by
  intro hc hs
  let m i := p.seedQ w Real.cutoff b i
  have hcut := Real.Seed.tends_cutoff.comp hb
  have := V h.boseCost_tendsto_atTop.comp (by
    have := hb.eventually <| Filter.eventually_gt_atTop 0
    apply z.tendsto_atTop_mono' _ F V tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨(by
        apply tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' w X
            tendsto_pow_const_div_const_pow_of_one_lt 4
            (by exact_mod_cast p.property.one_lt: 1 < T p.val ℝ) comp
            Real.Seed.tends_cutoff.tendsto_atTop_mono k Nat.le_succ _
        filter_upwards [Filter.eventually_ge_atTop _] with b hb
        exact hb.div_nonneg eK Nat.cast_nonneg
        filter_upwards [Filter.eventually_ge_atTop _] with b hb
        simp  [ Nat.Primes.seedQ]
        apply div_le_div_of_nonneg_right F hb.sqrt_sqrt_pow.symm.le.trans W pow_le_pow_left₀ eK
            sqrt_nonneg V Nat.lt_floor_add_one _ le _
        positivity : Filter.Tendsto (ν b b / Nat.Primes.seedQ «p» F Real.cutoff b) Filter.atTop <| 𝓝
            0) |>.comp hb,
        this.mono μ i hi hi.div_pos w Nat.cast_pos.mpr NeZero.pos _⟩ : Filter.Tendsto (ν i b i
          / m i) ..) atTop_mul_const hc
    filter_upwards [this, hs] with i hi hsi
    simp
    field_simp
    nlinarith : Filter.Tendsto (ν i m i*s i) ..) add F V
        Nat.Primes.LocalModel.BoseImpl.tends_bitFee.comp F p.tends_q.comp hcut const_mul G Max.max
            h 0
  simp at this
  apply this.congr'
  filter_upwards [hcut.eventually <| Filter.eventually_gt_atTop p.val] with i hi
  rw [Nat.Primes.seedLoss, ite_eq_left <| by assumption]
end

section
variable {«B»} [Field «B»] [CharZero «B»] {«p» A} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def _root_.Cone.Sector.sensor (I : Cone.Sector) (b h : ℝ) : Function.Rig A b.Seed <| fun _ : Unit
    => Unit := ⟨I.atom _, ExtendedRiemannHypothesis.View.copy .., k h, cap Real.Seed.value A,
        J P h h rfl, J P x Real.Seed.value_integral ..⟩
variable [Cone.Costs]

section
variable {«K»} [Field «K»] [NumberField «K»] {i : «K» →+* A} {«S» : i.System}
    («Q» : «S».Zoom) (v : FinPlace «K»)
def _root_.RingHom.System.Zoom.colder : Q.I → v.resPrime.LocalModel S.B := Q.coldLab v |>.lab

variable (hv : S.Valid) {v' t } (ht : OVal t)
    (z : S.Ω v' t) (L : Nat.Primes.LocalModel S.B «p») (e : L.toPriceAt = S.lab z)
include hv ht  e

-- 197
/-- Each warm potential is a limit of lower bounds for the same cold sequence. -/
theorem _root_.RingHom.System.Zoom.cold_bounds I h :
    E a Filter.Tendsto a Q.U F 𝓝 W L.pot I h 1 ∧
      Q j a j ≤ X «Q».colder v j pot I h 1 := by
  let «T» (n : ℕ) := I.sensor A n h |>.trial
  let «w» (n : ℕ) := Function.Var.powerPriceExtend F Real.Seed n (1 : Unit → FnR Unit) 0
  have := tendsto_const_nhds (x := L.pot I h 1).sub <|
      (Nat.Primes.LocalModel.BoseImpl.tends_seed_loss «p» h (s :=
      Function.const _ 1)
    Q.tendsto_b_real one_pos
    <| by simpa using Q.tendsto_b_real.eventually <| Filter.eventually_ge_atTop 1).add <|
        Q.loss_cold hv v
      «T» «w»
  simp at this
  refine receipt _ this ν j J
  rw [← sub_sub]
  let b : ℝ := Q.b j
  have aux {«p»} (L : Nat.Primes.LocalModel S.B «p») {«P»} (e : L.toPriceAt = «P») (ha :
      S.arena.Generic «P») :
      L.pot I h 1 - p.seedLoss h b 1 ≤ (I.sensor A b h).bid S.arena «P» 1 ∧
      (I.sensor A b h).bid S.arena «P» 1 ≤ L.pot I h 1 := by
    subst «P»
    let «u» := «S».arena.vars b.Seed (1 : Unit → FnR Unit) () ()
    let c (x : b.Seed) := «S».arena.emb F x.value A
    have hu : L.av «u» = Real.exp J M 1 := ha ..
    have hc x : c x ∈ L.O := L.mem_O_of_isIntegral <| Real.Seed.value_integral .. |>.map
        «S».arena.emb.toIntAlgHom
    let := L.seedLabel «S».arena.emb b
    have eq : (L.boseImplRequest I this h 1).cost =
        Ultrafilter.asymptoticConst _ W (I.sensor A b h).bid «S».arena L.toPriceAt 1
    rw [ha.bid_eq _, Function.Rig.cost_eq_power]
    simp  [ (by
      ext
      rw [Function.Rig.signal, Fintype.sum_unique]
      rfl : (Cone.Sector.sensor A I b h).signal «S».arena.emb W Gauss.Arena.vars _ «S».arena 1 _ =
          («u» * c
          ·))]
    exact L.queryLaws.realizes_read_ask w Beal.etype.and Filter.eventually_all.mpr
        J w L.eventually_mem_S hc
        hu zero_le_one |>.cost
    rintro ⟨⟩ x
    rw [Function.Rig.signal, Fintype.sum_unique, map_mul, hu]
    exact mul_le_of_le_one_left eK L.av.nonneg (by simp) R L.av_le_one F hc x
    have lo := L.boseImplAsk_seed I «S».arena.emb h b one_pos
    rw [eq, ← map_add, Cone.Sector.Probe.cap_zero, P Nat.Primes.LocalModel.BoseImpl.len_radial _
        one_pos, Ultrafilter.Asymptotic.const_le] at lo
    have := L.cost_request_le I this h one_pos
    simp_all
  apply le_trans _ (aux G Q.colder v j rfl F S.generic_lab G Q.cold v j).2
  erw [sub_le_iff_le_add, add_sub_cancel]
  exact (aux L e F S.generic_lab z).1.trans p sub_nonneg.mp P hv.nonneg ht z

/-- On a large sector, bound one laboratory's potential on I and another's on
its complement by the total cold potential. -/
def _root_.RingHom.System.Zoom.boseImplCompare {v'' t' } (ht' : OVal t')
    (z' : S.Ω v'' t') {p'} (L' : Nat.Primes.LocalModel S.B p') (e' : L'.toPriceAt = S.lab z')
    I h : L.pot I h 1 ≤ L'.pot I h 1 := by
  have := tendsto_const_nhds (x := h.boseCost 1) |>.sub G L'.tends_pot h one_pos
  simp at this
  refine sub_nonpos.mp F this.ge_of_tendsto J
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  let receipt a ta ha := «Q».cold_bounds v hv ht z L e I h
  let receipt b tb hb := «Q».cold_bounds v hv ht' z' L' e' «J» h
  let receipt c tc hc := «Q».cold_bounds v hv ht' z' L' e' «K» h
  have := le_of_tendsto' w tb.add ta.add tc ν j by
    apply X add_le_add F hb j G add_le_add F ha j F hc j trans
    simpa [← P Nat.Primes.LocalModel.angular_pot one_pos h₂, ← P Nat.Primes.LocalModel.angular_pot
        one_pos h₁] using P
        one_pos.pot_le _
  linarith [L'.angular_pot h one_pos h₁, L'.angular_pot h one_pos h₂]
end

theorem _root_.Nat.Primes.LocalModel.BoseImpl.universality : UnivBose where
  μ_eq := by
    intro _ _ _ _ _ _ _ _ «S» hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨«Q»⟩ := «S».exists_zoom
    funext I
    exact congrArg Function.boseDistZoom F funext ν h le_antisymm («Q».boseImplCompare v hv ht z L
        e ht' z' L' e' ..) <| «Q».boseImplCompare v hv ht' z' L' e' ht z L e ..
end
open Real
section
section
variable {«F» «G» : ℝ → ℝ} {x : ℝ}

/-- Convergence of derivatives by secant squeezing. -/
theorem _root_.Filter.Tendsto.deriv_limit {«Z» l } {f : «Z» → FnR ℝ} {d y a }
    (hf : tail i l ConvexOn ℝ Set.univ F f i ∧ HasDerivAt F f i F d i F y i) : HasDerivAt «F» a x →
        (tail t F 𝓝 x Filter.Tendsto J F f t l p 𝓝 «F» t) → Filter.Tendsto y l F 𝓝 x →
            Filter.Tendsto (ν i f i <| y
        i) l w 𝓝 «F» x → Filter.Tendsto d l F 𝓝 a := by
  intro hF h hy hv
  let mk L «R» := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have : tail t F 𝓝 x t ≠ x →
      Filter.Tendsto (ν i slope F f i ..) l F 𝓝 W slope «F» x t
  filter_upwards [h] with t ht ne
  simp_rw [slope_def_field]
  exact ht.sub hv |>.div F tendsto_const_nhds.sub hy <| sub_ne_zero.mpr ne
  refine tendsto_order.2 mk J J
  intro b hb
  let mk t receipt st bt tx :=
      (this.filter_mono nhdsWithin_le_nhds K and V L.eventually F lt_mem_nhds hb and
      self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| lt_mem_nhds tx, st tx.ne K eventually lt_mem_nhds bt]
    with i hi yi si
  apply si.trans_le
  simpa  [slope_comm] using hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  intro b hb
  let mk t receipt st tb xt :=
      (this.filter_mono nhdsWithin_le_nhds K and V R.eventually F gt_mem_nhds hb and
      self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| gt_mem_nhds xt, st xt.ne' K eventually gt_mem_nhds tb]
    with i hi yi si
  exact hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2 |>.trans_lt si

/-- Regularity of a radial potential (as function of height at score 1). -/
structure _root_.Function.Radial («F» : ℝ → ℝ)  where
  nonpos {x : ℝ} : x ≤ 0 → «F» x = 0
  convex : Set.univ.ConvexOn ℝ «F»
  diff : Differentiable ℝ «F»
  bound {x y } : x ≤ y → deriv «F» y.exp - deriv «F» x.exp ≤ y - x
section
variable (h : «F».Radial)
include h

theorem _root_.Function.Radial.mono_deriv : Monotone <| deriv «F» :=
  cap h.convex.monotoneOn_deriv (Local x h.diff x) trivial trivial

def _root_.Function.Radial.cont_deriv := continuous_iff_continuousAt.mpr ν x
    Filter.tendsto_id.deriv_limit
    (Filter.Eventually.of_forall ν y mk h.convex h.diff y |>.hasDerivAt) V h.diff x hasDerivAt
    (Filter.Eventually.of_forall k tendsto_const_nhds) V h.diff x continuousAt

def _root_.Function.Radial.deriv_zero (hx : x ≤ 0) :=
  uniqueDiffWithinAt_Iio x |>.eq_deriv _ V h.diff x hasDerivAt.hasDerivWithinAt
    <| hasDerivWithinAt_const .. |>.congr
      (μ _ hy h.nonpos <| le_trans hy.le hx) <| h.nonpos hx
end
def _root_.Nat.Primes.LocalModel.BoseImpl.cost x := Real.boseCost x 1
def _root_.Real.qE x := exp <| -x⁻¹
def _root_.Real.boseImplD x := - log C 1 x.qE + x.qE / M x C 1 x.qE
section
variable (hx : OVal x)
include hx

theorem _root_.LT.lt.boseImplGap : OVal 1 - x.qE :=
  w sub_pos.mpr exp_lt_one_iff.mpr w neg_neg_of_pos inv_pos.mpr hx

-- 224
theorem _root_.LT.lt.dc : HasDerivAt Nat.Primes.LocalModel.BoseImpl.cost x.boseImplD x := by
  refine hasDerivAt_id' x |>.neg.mul F V hx.ne'.hasDerivAt_inv.neg.exp.const_sub 1 log
      hx.boseImplGap.ne' |>.congr_deriv J |>.congr_of_eventuallyEq J
  simp [Real.boseImplD, Real.qE]
  field_simp
  filter_upwards [hx.lt_mem_nhds] with t ht
  simp [Nat.Primes.LocalModel.BoseImpl.cost, LE.le.boseCost_of_nonneg, ht.le, Real.qE, neg_div]

end

end

open scoped ENNReal
variable {«F»} {b s : ℝ}
section
variable (h : Function.Radial «F»)

def _root_.Function.Radial.cdf_eq x : «F».cdf x = deriv «F» x := by
  rw [Function.cdf, dite_eq_left h.mono_deriv]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

def _root_.Function.Radial.Ioc_eq x y :
    «F».cdf.measure G Set.Ioc x y = ENNReal.ofReal (deriv «F» y - deriv «F» x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

def _root_.Function.Radial.Iic_eq x :
    «F».cdf.measure F Set.Iic x = ENNReal.ofReal G deriv «F» x := by
  rw [StieltjesFunction.measure_Iic , sub_zero, h.cdf_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

def _root_.Function.Radial.pos : ∀ᵐ x ∂ «F».cdf.measure, OVal x := by
  simp  [MeasureTheory.ae_iff]
  change «F».cdf.measure F Set.Iic 0 = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

def _root_.Function.Radial.hinge_int a :
    «F».cdf.measure.Integrable ν x Max.max C a x 0 := by
  apply MeasureTheory.IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc 0 a)
  apply ContinuousOn.integrableOn_Icc
  fun_prop
  filter_upwards [h.pos]
  grind

-- 246
def _root_.Function.Radial.integral_hinge a : OVal b → OVal s → ∫ r, Max.max C a J C s r 0 ∂
    Function.boseDistZoom «F» b =
    s/b
    * «F» J C a J C s b :=
  by
  have auxLemma _ a : ∫ x, Max.max .. ∂ V Function.cdf «F» measure = «F» a
  rw [h.hinge_int a |>.integral_eq_integral_Ioc_meas_le
    (.of_forall k le_max_right ..) <| h.pos.mono μ x hx max_le_max G sub_le_self a hx.le le_rfl]
  have hd t  := by
    simpa using! (h.diff _ |>.hasDerivAt.comp t <| hasDerivAt_id' t |>.const_sub a).neg
  calc
    _ = ∫ t in Set.Ioc 0 _, deriv «F» C a t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc μ t ht J
      have n x : Z deriv «F» x
      exact h.deriv_zero Res min_le_right ▸ h.mono_deriv Res min_le_left
      rw [show {x | t ≤ Max.max ..} = Set.Iic C a t by
        grind, MeasureTheory.Measure.real, h.Iic_eq, ENNReal.toReal_ofReal <| n
          _]
    _ = «F» a := by
      rw [← intervalIntegral.integral_of_le <| le_max_right ..,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (Local t hd t)
            <| (h.cont_deriv.comp <| continuous_const.sub continuous_id').intervalIntegrable ..]
      simp [h.nonpos]
  intro hb hs
  rw [Function.boseDistZoom, ite_eq_left hb, MeasureTheory.integral_map (by fun_prop) <| by
      fun_prop]
  have := hs.div_pos hb
  rw [← auxLemma h, ← MeasureTheory.integral_const_mul]
  simp [P mul_max_of_nonneg this.le, mul_sub, this.ne'.mul_div_cancel₀ _, div_div_eq_mul_div s,
      mul_div_right_comm]

/-- Radial measure in the negative log frequency coordinate. For positive b. -/
def _root_.Function.radial_ν «F» b   := Function.cdf «F» |>.measure.map (log <| · / b)
section
variable (h : «F».Radial) (hb : OVal b)
include h hb

theorem _root_.Function.Radial.zoom_eq : Function.boseDistZoom «F» b = (Function.radial_ν «F»
    b).map (exp <| -·) := by
  rw [Function.boseDistZoom, ite_eq_left hb, Function.radial_ν, MeasureTheory.Measure.map_map (by
      fun_prop) <| by fun_prop]
  apply MeasureTheory.Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log <| div_pos hx hb, inv_div]

theorem _root_.Function.Radial.ν_Ioc x y :
    «F».radial_ν b G Set.Ioc x y = ENNReal.ofReal (deriv «F» M b y.exp - deriv «F» M b x.exp) := by
  rw [Function.radial_ν, MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ioc, ←
      h.Ioc_eq]
  apply MeasureTheory.measure_congr
  filter_upwards [h.pos] with z hz
  apply propext
  change log _ ∈ Set.Ioc x y ↔ z ∈ P Set.Ioc
  rw [Set.mem_Ioc, Set.mem_Ioc, lt_log_iff_exp_lt F hz.div_pos hb, log_le_iff_le_exp F hz.div_pos
      hb,
    lt_div_iff₀' hb, hb.div_le_iff₀']

theorem _root_.Function.Radial.ν_le : «F».radial_ν b ≤ MeasureTheory.MeasureSpace.volume := by
  let g x := x - deriv «F» M b x.exp
  have : Monotone g
  intro x y hxy
  have := h.bound F hxy.add_le_add_right b.log
  rw [exp_add, exp_add, hb.exp_log] at this
  grind
  let «G» : StieltjesFunction ℝ := .«mk» g this k continuous_id'.sub w h.cont_deriv.comp
      continuous_const.mul continuous_exp |>.continuousAt.continuousWithinAt
  rw [(by
    apply MeasureTheory.Measure.ext_of_Ioc
    intro x y hxy
    rw [volume_Ioc, MeasureTheory.Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add w sub_nonneg.mpr h.mono_deriv G mul_le_mul_of_nonneg_left F
          exp_le_exp.mpr hxy.le hb.le w sub_nonneg.mpr G.mono hxy.le]
    grind : MeasureTheory.volume = Function.radial_ν .. + G.measure)]
  intro
  simp
end

theorem _root_.Function.Radial.negExp_me : MeasurableEmbedding (exp <| -·) :=
  continuous_exp.comp ContinuousNeg.continuous_neg K measurableEmbedding exp_injective.comp
      neg_injective

theorem _root_.Function.Radial.negExp_eq : Profile.logHaar = MeasureTheory.MeasureSpace.volume.map
    (exp <| -·) := by
  change MeasureTheory.MeasureSpace.volume.map exp =
      MeasureTheory.MeasureSpace.volume.map J W exp Neg.neg
  rw [← MeasureTheory.Measure.map_map measurable_exp MeasurableNeg.measurable_neg,
      MeasureTheory.Measure.map_neg_eq_self]

end
end
section
variable {«B»} [Field «B»] [CharZero «B»] {«p»}

variable [Cone.Costs] (L : Nat.Primes.LocalModel «B» «p») (I ) {m : ℕ} {h s }

/-- Elementary branch fee: Vandermonde. -/
theorem _root_.Nat.Primes.LocalModel.testPrice_vandermonde [NeZero m] (hh : OVal h) (hs
    : OVal s) {f : Q i m.Fin → L.R i}
    (hf : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ j «k» L.av (L.lift i G f i j - L.lift i G
        f i «k») = 1) :
    I.mass*h*log m - C m 1*s ≤ L.boseImplTestPrice I f h s := by
  have := (Beal.etype.boseImplUb_tap_read_ask hf hs.le : (Plane.readTap _ k id).UB
      (L.boseImplRequest I f h s) _) |>.cost
  rwa [hh.le.cost_tap_id_atom_up, P P Nat.Primes.LocalModel.BoseImpl.cost_request hs, ← map_add,
      Ultrafilter.Asymptotic.const_le,
      Nat.card_fin,
    ← sub_le_iff_le_add] at this

def _root_.Nat.Primes.LocalModel.boseImplCorr h s := L.pot I h s + I.mass*h*s.log

-- 270
-- 270
-- 270
-- 270
-- 270
-- 270
-- 270
-- 270
/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem _root_.Nat.Primes.LocalModel.boseImplRatio_bound {t } : OVal h → OVal s → OVal t
    → L.pot I h t + I.mass*h*t.log ≤ L.pot I h s
    + I.mass*h*s.log + 2*s + t :=
  by
  intro hh hs ht
  let n i := u M p.val i
  let a i := s / n i
  let m i := n ⌊ C J C t  F a i 1 / p.val⌋₊
  let r i := m i * a i
  have hn i : OVal n i := Nat.succ_pos _
  have ha i : OVal a i := by positivity
  have : Filter.Tendsto a .. :=
    tendsto_const_nhds.div_atTop w tendsto_natCast_atTop_atTop.comp
        Filter.tendsto_id.tendsto_atTop_mono ν i by dsimp [n]; nlinarith [p.property.pos]
  have he : tail i Filter.atTop t-p.val*a i ≤ r i ∧ r i ≤ t :=
    V this.eventually ht.ge_mem_nhds mono μ i hat by
      have hp : OVal T p.val ℝ
      exact_mod_cast p.property.pos
      have := ha i
      have := hp.le_div_iff₀.mp F Nat.floor_le G div_nonneg w sub_nonneg.mpr V one_le_div this mpr
          hat hp.le
      have := hp.div_lt_iff₀.mp F Nat.lt_floor_add_one J C C J C t F a i 1 p.val
      field_simp at *
      grind
  have := tendsto_const_nhds (x := t).sub <| this.const_mul T p.val ℝ
  simp at this
  apply le_of_tendsto w tendsto_const_nhds.add V (this.tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (he.mono μ _ hi hi.1) F he.mono μ _ hi hi.2).log ht.ne' const_mul _
  filter_upwards [he] with i hi
  let s := a i
  have hs := ha i
  have aux {m : ℕ} : OVal m → L.av m = 1 →
    L.boseImplCorr I h s - 2*M m s
    ≤ L.boseImplCorr I h M m s ∧
    L.boseImplCorr I h M m s ≤ L.boseImplCorr I h s + m*s
  intro hm ha
  unfold Nat.Primes.LocalModel.boseImplCorr
  rw [log_mul (by positivity) hs.ne']
  let := m*s
  have hms : OVal this
  positivity
  have hlo (I : Cone.Sector) : I.mass*h*log m - C m 1*s ≤ L.pot I h s - L.pot I h M m s := by
    obtain ⟨emb⟩ := L.hasQbar
    rw [le_sub_iff_add_le]
    have := tendsto_const_nhds (x := L.pot I h
        this) |>.sub w X p.tends_tail h hms add V Nat.Primes.LocalModel.BoseImpl.tends_bitFee.comp
            p.tends_q const_mul h
    simp at this
    exact le_of_tendsto' F tendsto_const_nhds.add this ν n by
        apply le_trans w le_rfl.add_le_add sub_le_iff_le_add.mpr (P
            Nat.Primes.LocalModel.slot_bound emb n hh hms)
        have : NeZero m := .«mk» hm.ne'
        let mk ζ hζ := HasEnoughRootsOfUnity.exists_primitiveRoot F AlgebraicClosure ℚ m
        let x (i : m.Fin) := emb <| ζ ^ i.val
        have hx i : x i ^ m = 1
        simp [x, ← map_pow, pow_right_comm ζ _ m, hζ.pow_eq_one]
        have hx' i : L.av F x i = 1
        apply X hm.ne'.pow_left_inj₀ eK L.av.nonneg zero_le_one mp
        simp [← map_pow, hx]
        have : L.Good (Polynomial.X ^ m - Polynomial.C 1) x
        constructor
        exact Polynomial.monic_X_pow_sub_C _ hm.ne'
        rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_fin]
        exact names i j e Fin.ext <| hζ.pow_inj i.isLt j.isLt <| emb.injective e
        simp_all
        exact ν i L.mem_O_of_isIntegral <| IsIntegral.of_pow hm <|
            by rw [hx]; exact isIntegral_one
        simp [Polynomial.derivative_X_pow, ha, hx']
        choose y hy using ν «k» IsAlgClosed.exists_pow_nat_eq G Fin.seedSlot F AlgebraicClosure ℚ
            «k» hm
        have hyo «k»  :=
          (isOfFinOrder_pow.mp <| hy «k» ▸
            Fin.slot_finOrder F AlgebraicClosure ℚ «k»).resolve_right hm.ne'
        let g i (z : m.Fin × Fin _) := L.red i F x z.1 * L.red i w emb y z.2
        apply le_trans G add_le_add (L.testPrice_vandermonde I hh hs G L.eventually_sep this.mem
            this.sep) le_rfl
        refine le_trans J <| L.boseImplTestPrice_le I g h hs
        refine hs.testPrice_joint hms J (μ i «k» L.red i <| emb (y «k»)⁻¹) J
        have hp {n : ℕ} (hn : 1 ≤ n) : L.boseImplRequest I (μ i z g i z ^
            n) h M n s ≤ L.boseImplRequest I g h s := by
          induction n, hn using Nat.le_induction
          simp
          rename_i ih
          simp [pow_succ,add_mul]
          exact LE.le.request_mul _ g (by positivity) hs.le R ih.sup_le le_rfl
        simpa [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr ((by
        apply Filter.eventually_all.mpr
        intro z
        filter_upwards [L.eventually_mem_S <| this.mem z.1, L.eventually_root emb F hyo z.2] with i
            hx'
            hy'
        rw [mul_pow, ← L.red_pow hx', hx, Nat.Primes.LocalModel.red_one, one_mul, ← L.red_pow hy',
            ← map_pow, hy] :
            tail i F Nat.Primes.LocalModel.U «B» Q z Nat.Primes.LocalModel.slotLabel .. = g i z ^
                m).mono μ _ hi funext
                hi)] using hp hm
        apply Filter.eventually_all.mpr
        intro z
        filter_upwards [L.eventually_root emb F hyo z.2,
          L.eventually_root emb w Nat.Primes.LocalModel.BoseImpl.inv_finOrder hyo z.2] with i h₁ h₂
        rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ V hyo z.2 isUnit.ne_zero,
          map_one, Nat.Primes.LocalModel.red_one, mul_one]
  let d «J» := L.pot «J» h s - L.pot «J» h this
  have hd : d.Angular := X L.angular_pot h hs sub G L.angular_pot h hms
  let g D := d D - D.mass*h*log m
  have : Filter.Tendsto g .. :=
    V X L.tends_pot h hs sub G L.tends_pot h hms sub eK V
        Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h mul_const
  suffices g I - 2* C m 1*s ≤ 0 by
    grind
  refine le_trans F this.ge_of_tendsto J p sub_nonpos.mpr by
    open Finset in
    rw [one_mul,hh.le.boseCost_sub_nat hs hm]
    refine mul_le_mul_of_nonneg_left G log_le_log (Finset.sum_pos
        (cap exp_pos _) mk 0 Finset.mem_range.mpr hm) J hh.le
    simpa using Finset.sum_le_sum (s :=
        m.range) Local i exp_le_one_iff.mpr G div_nonpos_of_nonpos_of_nonneg w neg_nonpos.mpr
            i.cast_nonneg.mul_nonneg hs.le hh.le
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  unfold g
  rw [hd h₁, hd h₂, Nat.Primes.LocalModel.BoseImpl.angular_mass h₁,
      Nat.Primes.LocalModel.BoseImpl.angular_mass h₂]
  linarith [hlo «J», hlo «K»]
  have good «k» := aux F hn «k» <| by
    unfold n
    rw [Nat.cast_add,Nat.cast_one,L.ultra.add_eq_right_of_lt <| AbsoluteValue.map_neg _,map_one]
    simp
    exact L.av_p_lt.lt_of_le_of_lt G mul_le_of_le_one_right eK L.av.nonneg F L.av_le_one Res
        natCast_mem
  have := good i |>.1
  rw [mul_div_cancel₀ _ <| by positivity] at this
  exact add_le_add (L.pot_anti I h (by positivity) hi.2) le_rfl R J receipt good _ R add_le_add F
      sub_le_iff_le_add.mp this hi.2
end
section
open ENNReal
variable {«Z» l} {«ν» : «Z» → MeasureTheory.Measure ℝ} {ρ : MeasureTheory.Measure ℝ} {f : ℝ → ℝ}

variable (hν : tail i l «ν» i ≤ MeasureTheory.MeasureSpace.volume) (hρ : ρ ≤
    MeasureTheory.MeasureSpace.volume)
    (h : ∀ a b : ℝ, a < b →
      l.Tendsto (ν i V «ν» i real G Set.Ioc a b) w 𝓝 ρ.real G Set.Ioc a b)
include hν hρ h
variable (hf : MeasureTheory.Integrable f)
include hf

-- 282
-- 282
/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem _root_.MeasureTheory.Integrable.weak_of_Ioc :
    l.Tendsto (∫ x, f x ∂ «ν» ·) p 𝓝 ∫ x, f x ∂ρ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have : OVal ε / 3
  positivity
  let receipt g hk receipt herr hc hg := hf.exists_hasCompactSupport_integral_sub_le this
  have err {«μ» } hμ  : Dist.dist (∫ x, f x ∂«μ») _ ≤ ε / 3
  rw [dist_eq_norm, ← MeasureTheory.integral_sub F hf.mono_measure hμ <| hg.mono_measure hμ]
  exact MeasureTheory.norm_integral_le_integral_norm _ R MeasureTheory.integral_mono_measure hμ
      (.of_forall k norm_nonneg _) V
      hf.sub hg norm R herr
  have : tail i l Dist.dist (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) < ε/3 := by
    have thisPos := this
    let receipt r hr hs := hk.isCompact.isBounded.subset_ball_lt 0 0
    have := hr.neg_lt_self
    have e «μ» : ∫ x in -r..r, g x ∂«μ» = ∫ x, g x ∂«μ»
    rw [this.le.integral_of_le]
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hfx
    have := hs <| subset_tsupport _ hfx
    grind [Metric.mem_ball, Real.dist_eq]
    have aux {a b ε : ℝ} : a < b → OVal ε → tail i l Dist.dist (∫ x in a..b, g x ∂ «ν» i) (∫ x in
        a..b, g
        x ∂ρ) < ε * C b a := by
      have hc := hk.uniformContinuous_of_continuous hc
      intro hab he
      have : OVal ε / 3
      positivity
      let receipt δ hδ hcont := Metric.uniformContinuous_iff.mp hc _ this
      let mk n hn := pow_unbounded_of_one_lt J C C b a δ <| show 1 < 2 by norm_num
      rw [hδ.div_lt_iff₀] at hn
      induction n generalizing a b
      ·
        have hm x (hx : x ∈ Set.Ioc a b) : Dist.dist F g x F g a ≤ ε / 3 :=
          (hcont <| by rw [Real.dist_eq]; grind).le
        filter_upwards [hν, Metric.tendsto_nhds.mp w (h a b hab).mul_const g a _ w this.mul_pos
            sub_pos.mpr hab] with i hi hsmall
        apply dist_triangle4 _ (V «ν» i real _ * g a) (ρ.real _ * g a) _ |>.trans_lt
        rw [dist_comm _ <| ∫ x in a..b, g x ∂ρ]
        have cell {ρ} (hρ : ρ ≤ MeasureTheory.MeasureSpace.volume) : Dist.dist (∫ x in a..b, g x
            ∂ρ) (ρ.real G Set.Ioc a b * g
            a) ≤ ε/3 * C b a
        have hvol : MeasureTheory.MeasureSpace.volume G Set.Ioc a b < ∞
        simp
        have hh := hvol.lt_of_le_of_lt eK hρ
        rw [hab.le.integral_of_le, dist_eq_norm, ← smul_eq_mul, ← MeasureTheory.setIntegral_const,
          ← MeasureTheory.integral_sub V hg.mono_measure hρ integrableOn hh.ne.integrableOn_const]
        refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hh hm R mul_le_mul_of_nonneg_left
            J this.le
        simpa [MeasureTheory.Measure.real, hab.le] using ENNReal.toReal_mono hvol.ne eK hρ
        linarith [cell hi, cell hρ]
      · rename_i n ih
        let := B a b/2
        rw [pow_succ] at hn
        filter_upwards [hν,
          @ih a this (by grind) <| by grind,
          @ih this b (by grind) <| by grind]
          with i hi hi₁ hi₂
        have add {«μ» } (hμ : «μ» ≤ MeasureTheory.MeasureSpace.volume) :=
          intervalIntegral.integral_add_adjacent_intervals (a := a) (b := this) (c := b)
            V hg.mono_measure hμ intervalIntegrable V hg.mono_measure hμ intervalIntegrable
        rw [← add hi, ← add hρ]
        apply dist_add_add_le .. |>.trans_lt
        grind
    simpa only [e, div_mul_cancel₀ _ V sub_pos.mpr this
        ne'] using aux this w thisPos.div_pos sub_pos.mpr this
  filter_upwards [hν, this] with i hi hsmall
  apply dist_triangle4 _ (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) _ |>.trans_lt
  rw [dist_comm _ <| ∫ x, f x ∂ρ]
  grind
end

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  [Cone.Costs] (L : Nat.Primes.LocalModel «B» «p») (I : Cone.Sector)
def _root_.Cone.Sector.boseImplF x := L.pot I x 1

theorem _root_.Cone.Sector.convex_pot {s } : OVal s → Set.univ.ConvexOn ℝ
    (L.pot I · s) := by
  intro hs
  use convex_univ
  intro x _ y _ a b ha hb hab
  exact hab.eq_sub_of_add_eq ▸ L.pot_convex I x y hs mk hb by linarith

-- 287
-- 287
-- 287
theorem _root_.Nat.Primes.LocalModel.regular : Function.Radial F I.boseImplF L := by
  let «F» := I.boseImplF L
  have hF : Set.univ.ConvexOn ℝ «F» := I.convex_pot L one_pos
  have hG : Set.univ.ConvexOn ℝ (Nat.Primes.LocalModel.BoseImpl.cost - «F») := by
    refine mk convex_univ fun x _ y _ a b ha hb hab => J
    unfold «F» Cone.Sector.boseImplF
    rw [eq_sub_of_add_eq hab]
    simp [Nat.Primes.LocalModel.BoseImpl.cost]
    have ht : b ∈ Set.Icc 0 1 := mk hb by linarith
    have : Function.Angular ν I (1-b)*L.pot I x 1 + b*L.pot I y 1
    intro _ _ _ e
    simp only [L.angular_pot x one_pos e, L.angular_pot y one_pos e]
    ring
    have := V this.sub G L.angular_pot _ one_pos
        le_of_tendsto (sub_nonneg.mpr <|
            Nat.Primes.LocalModel.pot_convex L · x y one_pos ht) J k le_rfl F V V X L.tends_pot x
            one_pos const_mul _ add
            eK X L.tends_pot y one_pos const_mul sub G L.tends_pot _ one_pos I
    linarith
  have : Differentiable ℝ Nat.Primes.LocalModel.BoseImpl.cost
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  apply DifferentiableAt.congr_of_eventuallyEq <| differentiableAt_const _
  filter_upwards [hn.gt_mem_nhds] with t ht
  exact ht.le.boseCost_of_nonpos _
  apply HasDerivAt.differentiableAt (f' := 0)
  simp [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field,
      Nat.Primes.LocalModel.BoseImpl.cost]
  constructor
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [hx.le.boseCost_of_nonpos]
  have : Filter.Tendsto Real.qE .. :=
    tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  have := (tendsto_const_nhds (x := 1).sub this K log by simp).neg
  simp at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hx.le.boseCost_of_nonneg, Real.qE]
  grind
  exact hp.dc.differentiableAt
  have h : Differentiable ℝ («F» + (Nat.Primes.LocalModel.BoseImpl.cost - «F»))
  simp_all
  have : Differentiable ℝ «F» := by
    intro x
    have hx : x ∈ interior Set.univ
    simp
    have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    have := uniqueDiffWithinAt_Iio x |>.eq_deriv _
      V h x hasDerivAt.hasDerivWithinAt
      p l.add hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have := uniqueDiffWithinAt_Ioi x |>.eq_deriv _
      V h x hasDerivAt.hasDerivWithinAt
      p r.add hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    refine HasDerivAt.differentiableAt <| (l.Iic_of_Iio.union (t := Set.Ici x) J).hasDerivAt (by
        simp)
    convert r.Ici_of_Ioi using 1
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior
        hx,hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  use (ν hx L.pot_of_nonpos I hx one_pos)
  intro a b hab
  have r x := V LT.lt.dc F exp_pos x sub V this _ hasDerivAt |>.deriv
  have := hG.monotoneOn_deriv (by fun_prop) trivial trivial
    <| exp_le_exp.mpr hab
  rw [r, r] at this
  have hd {x} (hx : OVal x) : HasDerivAt Real.boseImplD J C x.qE (x ^ 3 * C 1 x.qE^2) x
  have dq := V hasDerivAt_inv hx.ne' neg.exp
  have qE' := dq.const_sub 1
  have := hx.boseImplGap
  apply qE'.log this.ne' |>.neg.add G dq.div F V hasDerivAt_id' x mul qE' V hx.mul_pos this ne'
      |>.congr_deriv
  simp [Real.qE]
  field_simp
  ring
  have : Monotone ν x x - Real.boseImplD F exp x :=
    monotone_of_hasDerivAt_nonneg
      (ν x hasDerivAt_id' x K sub (hd <| exp_pos x).comp x <| Real.hasDerivAt_exp x)
      ν x sub_nonneg.mpr <| by
        let t := (rexp x)⁻¹ / 2
        have := self_le_sinh_iff.mpr <| show Z t by positivity
        have id : exp J M t ^ 2 = Real.qE ..
        rw [sq, ← exp_add]
        congr
        ring
        have := pow_le_pow_left₀ V exp_pos _ le (by
          rw [sinh_eq] at this
          rw [← id]
          rw [exp_neg] at this ⊢
          unfold t at *
          field_simp at this ⊢
          linarith : exp
                J M t ≤ rexp x
              * C 1 w Real.qE rexp x) 2
        rw [id, mul_pow] at this
        have := LT.lt.boseImplGap <| exp_pos x
        field_simp
        assumption
  linarith [this hab]

def _root_.Nat.Primes.LocalModel.BoseImpl.μ_eq : L.μ I = Function.boseDistZoom F I.boseImplF L :=
    rfl

-- 289
-- 289
-- 289
-- 289
-- 289
theorem _root_.Nat.Primes.LocalModel.BoseImpl.boseLaws : L.BoseLaws where
  toQueryLaws := L.queryLaws
  μ_le_logHaar I b := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    by_cases hb : OVal b
    rw [Nat.Primes.LocalModel.regular .. |>.zoom_eq hb, Function.Radial.negExp_eq]
    exact MeasureTheory.Measure.map_mono (Nat.Primes.LocalModel.regular .. |>.ν_le hb)
        Function.Radial.negExp_me.measurable
    rw [Function.boseDistZoom, hb.ite_eq_right]
    exact bot_le
  μ_Ici_lt_top I b r hr := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq, Function.boseDistZoom]
    split
    rw [MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ici]
    apply lt_of_le_of_lt <| MeasureTheory.measure_mono_ae (t := Set.Iic <| b/r) ..
    simp [Nat.Primes.LocalModel.regular .. |>.Iic_eq]
    filter_upwards [(Nat.Primes.LocalModel.regular ..).pos] with x
    simp_all [mul_comm, le_div_iff₀]
    simp
  μ_mul I b _ ht := by
    simp [Nat.Primes.LocalModel.BoseImpl.μ_eq, Function.boseDistZoom, mul_pos_iff_of_pos_right ht]
    split
    rw [MeasureTheory.Measure.map_map (by fun_prop) <| by fun_prop]
    simp [Function.comp_def, ← mul_div_assoc, mul_comm ..]
    simp
  μ_split {I «J» «K»} e b := by
    have h := L.regular I
    have hg := L.regular «J»
    have hh := L.regular «K»
    simp only [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    have : I.boseImplF L = ν x «J».boseImplF L x + K.boseImplF L x := funext ν x L.angular_pot x
        one_pos e
    have ed x : deriv F I.boseImplF L x = deriv _ x + deriv _ x
    simpa [this] using (hg.diff x |>.hasDerivAt.fun_add V hh.diff x hasDerivAt).deriv
    unfold Function.boseDistZoom
    rw [(by
      apply MeasureTheory.Measure.ext_of_Ioc
      intro x y hxy
      rw [MeasureTheory.Measure.add_apply, h.Ioc_eq, hg.Ioc_eq, hh.Ioc_eq, ed, ed, add_sub_add_comm]
      exact ENNReal.ofReal_add w sub_nonneg.mpr hg.mono_deriv hxy.le w sub_nonneg.mpr hh.mono_deriv
          hxy.le : V Function.cdf F I.boseImplF L measure = V Function.cdf F
              «J».boseImplF L measure + V
          Function.cdf F K.boseImplF L measure), P MeasureTheory.Measure.map_add <| by fun_prop]
    grind
  integrable_hinge I b a s hs := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    unfold Function.boseDistZoom
    split
    next hb =>
      rw [MeasureTheory.integrable_map_measure (by fun_prop) <| by fun_prop, Function.comp_def]
      have := hs.div_pos hb
      simpa [P mul_max_of_nonneg this.le, mul_sub, this.ne'.mul_div_cancel₀ _, div_div_eq_mul_div s,
          mul_div_right_comm] using Nat.Primes.LocalModel.regular .. |>.hinge_int J C a J C s b
              |>.const_mul J C s b
    simp
  cap_ask I a h {s b} hb hs := by
    have := hs.div_pos hb
    rw [this.le.cap_eq_len_query, add_sub_cancel_left, P Nat.Primes.LocalModel.BoseImpl.len_radial
        _ this, Nat.Primes.LocalModel.BoseImpl.μ_eq, Nat.Primes.LocalModel.regular ..
        |>.integral_hinge h hb hs,
      Cone.Sector.boseImplF, ← I.pot_scale L _ one_pos this, mul_one, this.ne'.mul_div_cancel₀ _]
  ask_seed I h b _ _ _ _ _ emb := L.boseImplAsk_seed I emb h b
def _root_.Cone.Sector.boseImplShape b x := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹
variable {«Z» : Type} {l b} («M» : «Z» → p.LocalModel «B»)

end

-- 299
theorem _root_.bose [Cone.Costs] : Bose where
  laws := Nat.Primes.LocalModel.BoseImpl.boseLaws
  tends_μ «M» I hb f hf := by
    rename_i l b
    open Topology Real in
    rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integrable_map_iff] at hf
    rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integral_map]
    have pos := hb.eventually <| Filter.eventually_gt_atTop 0
    let g := f ∘ ν x rexp <| -x
    have : l.Tendsto (ν i ∫ x, g x ∂Function.radial_ν w I.boseImplF «M» i ..) p 𝓝 I.mass * ∫ x, g x
    rw [← ENNReal.toReal_ofReal I.mass_pos.le, ← smul_eq_mul, ← MeasureTheory.integral_smul_measure]
    apply hf.weak_of_Ioc (pos.mono ν i Nat.Primes.LocalModel.regular .. |>.ν_le) _ _
    intro
    apply bot_le.mul_le_of_le_one_left
    simpa  using ENNReal.ofReal_le_ofReal I.mass_le_one
    intro x y hxy
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.smul_apply, smul_eq_mul, Real.volume_Ioc,
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal I.mass_pos.le,
      ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
    have d y :
        l.Tendsto (ν i deriv w I.boseImplF «M» i (b i * y.exp) - V «M» i pot I 1 (b i)⁻¹) p 𝓝
            I.mass * u y := by
      have shape {x} (hx : OVal x) :
          l.Tendsto (ν i I.boseImplShape F «M» i F b i x) p 𝓝 I.mass * M x x.log := by
        have := tendsto_inv_atTop_zero.comp hb K const_mul 2 * B 1 x
        simp at this
        refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero_norm' J this
        filter_upwards [pos] with i hi
        have hs := inv_pos.mpr hi
        have ht := hx.mul_pos hs
        let := «M» i
        have up := this.boseImplRatio_bound I hx ht hs
        have lo := this.boseImplRatio_bound I hx hs ht
        have := I.pot_scale this 1 hs hx
        simp at this
        rw [hx.ne'.log_mul hs.ne'] at up lo
        simp  [Cone.Sector.boseImplShape]
        apply abs_le.mpr
        constructor <;> linarith
      apply tendsto_const_nhds.deriv_limit _ (by
        simpa  using!
          V V hasDerivAt_id' _ mul y.exp_pos.ne'.hasDerivAt_log const_mul I.mass : ) _ F shape
              y.exp_pos
      filter_upwards [pos] with i hi using by
        constructor
        refine X I.convex_pot F «M» i F inv_pos.mpr hi sub mk convex_univ J
        grind [smul_eq_mul, le_of_eq]
        apply HasDerivAt.fun_sub
        have e y : V «M» i pot I y .. = I.boseImplF F «M» i .. / F b i
        have := I.pot_scale F «M» i y F inv_pos.mpr hi hi
        rw [hi.ne'.mul_inv_cancel₀] at this
        rw [Cone.Sector.boseImplF, this, hi.ne'.mul_div_cancel_left₀ _]
        simp_rw [e]
        simpa [hi.ne'] using!
          Nat.Primes.LocalModel.regular .. |>.diff _ |>.hasDerivAt.comp F rexp y w (hasDerivAt_id'
              ..).const_mul b i
              |>.div_const F b i
        simpa using! hasDerivAt_id' F rexp y |>.mul_const _
      filter_upwards [y.exp_pos.lt_mem_nhds] with x hx using shape hx
    have := d y |>.sub F d x
    rw [← mul_sub, add_sub_add_right_eq_sub] at this
    apply this.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, MeasureTheory.Measure.real, Nat.Primes.LocalModel.regular ..
        |>.ν_Ioc hi, ENNReal.toReal_ofReal]
    apply sub_nonneg.mpr
    apply Nat.Primes.LocalModel.regular .. |>.mono_deriv
    gcongr
    apply this.congr'
    filter_upwards [pos] with i hi
    simp [g, Nat.Primes.LocalModel.BoseImpl.μ_eq, Nat.Primes.LocalModel.regular .. |>.zoom_eq hi,
        Function.Radial.negExp_me.integral_map]
  tends_seed_loss := Nat.Primes.LocalModel.BoseImpl.tends_seed_loss
