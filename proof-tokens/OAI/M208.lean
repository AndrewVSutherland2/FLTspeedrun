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
def _root_.Function.Angular (f : FnR Cone.Sector) := ∀ ⦃I «J» «K»⦄, I.Split «J» «K» → f I = f «J» +
    f «K»
variable {f g}
theorem _root_.Function.Angular.sub : Function.Angular f → Function.Angular g → Function.Angular ν
    I f I - g I := by
  intro hf hg _ _ _ h
  dsimp
  rw [hf h, hg h]
  abel
theorem _root_.Nat.Primes.LocalModel.BoseImpl.angular_mass : Cone.Sector.mass.Angular:= fun I «J»
    «K»
    h => le_antisymm F h.left_le.sup_le h.right_le F Cone.Sector.le_iff.mpr (by
      simp
      use h.1.ge, h.2.2.ge) ▸ h.2.1.mass_add
theorem _root_.Cone.Sector.eventually_split I :
    tail D T Filter.atTop F Filter Cone.Sector ∃ «J» «K» «E», D.Split «J» «E» ∧ E.Split I «K» := by
  filter_upwards [Filter.eventually_ge_atTop receipt C I.lo 1 u I.hi by linarith [I.lt]] with D h
  let localVal := Cone.Sector.le_iff.mp h
  have : I.hi < D.hi
  grind
  exact ⟨.«mk» _ _ <| lt_of_le_of_lt localVal.1 <| sub_lt_self _ one_pos, .«mk» _ _ this, .«mk»
    _ _ <| I.lt.trans this, receipt rfl rfl rfl, rfl,rfl,rfl⟩
theorem _root_.Function.Angular.le_of_tendsto (hf : Function.Angular f) (hf0 : Q I Z f I) (hg : Q I
    f I ≤ g I) {b} (h : Filter.atTop.Tendsto g F 𝓝 b) I : f I ≤ b := by
  apply h.ge_of_tendsto
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  apply le_trans _ F hg D
  rw [hf h₁, hf h₂]
  grind
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_mass : Filter.atTop.Tendsto Cone.Sector.mass F
    𝓝 1 := by
  let «J» (n : ℕ) : Cone.Sector
  use -u n, n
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
  exact V ENNReal.tendsto_toReal By.simp comp this
end
section
variable {I «p» «k» «S» a c}
section
variable {ι U} («L» : Ultrafilter.Series U) {«X» Y : TyOn ι}
abbrev _root_.Ultrafilter.Series.boseImplTest I («X» : TyOn ι) [Finite.Each «X»] [Nonempty.Each
    «X»] := «L».Read (Cone.Sector.atom I <| «X» ·)
variable [Finite.Each «X»] [AddCommGroup.Each «X»] {«P» «Q» : Cone.Sector.Probe «L» I «X»}
    [Finite.Each Y] [AddCommGroup.Each Y] {«Z» : TyOn ι} [Finite.Each «Z»] [Nonempty.Each «Z»] {A
        : Cone.Env.Each «Z»} (P₁ : I.Probe «L» «X») {«L»}
abbrev _root_.Cone.Sector.Probe.boseImplTest : I.Probe «L» «X» → «L».boseImplTest I «X» :=
    ν «P» P.read k id
theorem _root_.LE.le.cost_test : Plane.probeTap 0 ≤ «P» → «P».boseImplTest.cost = P.len := by
  intro hp
  rw [Cone.Sector.Probe.cost_read_id, hp.defect_tap_right, Cone.Sector.Probe.cap_zero]
theorem _root_.LE.le.le_of_test : Plane.probeTap 0 ≤ «Q» → «P».boseImplTest ≤
    «Q».boseImplTest → «P» ≤ «Q» := fun hq h «W» x hx =>
  Beal.etype.worldSees_read.mp F V Beal.etype.worldSees_read.mpr
      ⟨Ultrafilter.Series.World.assigns_atom.mpr w Ultrafilter.Series.World.has_tap.mp
      hx.mono hq, hx⟩ mono h |>.2
def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_shift {a} (h : P.shift a = Q.shift a) := le_antisymm
  F Cone.Sector.Probe.shift_le_shift_iff.mp h.le <| Cone.Sector.Probe.shift_le_shift_iff.mp h.ge
theorem _root_.Nat.Primes.LocalModel.BoseImpl.read_pull f {g : J Q i «Z» Y i} (hg : tail i U V A i
    Typed I <| g i) : (P₁.pull 0 f |>.read g : «L».Read A) = P₁.read μ i z f i <| g i z := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  rw [hg.worldSees_read, Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap,
    Filter.Eventually.worldSees_read (f := μ i z f i _) <| hg.mono μ i hi hi.post _]
  have := hx.typed hg
  have := hx.zero.map g
  tauto
def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_realizes {«R» «S» : «L».Read A} {b c} (hr :
    R.Realizes b) (hs : S.Realizes c) (h : tail i U b i = c i) :=
  le_antisymm G hr.le hs F h.mono W hi hi.le <| hs.le hr F h.mono W hi hi.ge
variable [FieldZero ι] [Cone.Costs] {L₁ : Nat.Primes.LocalModel ι «p»} {c₁}
local notation "μ" => L₁.query I «S»
theorem _root_.LE.le.realizes_test_leg : Z «k» → V Cone.Sector.Probe.boseImplTest W (μ) 0 c₁
    «k» Realizes ν i L₁.queryLeg «S» «k» i |>.atSite c₁ := ν hs V
        Ultrafilter.Series.Read.realizes_add_tap_zero_iff
        _ mp w V
    hs.realizes_query_body Beal.etype congr .of_forall receipt Cone.PriceModel.Body.comap_id
theorem _root_.LE.le.tap_zero_le : Z «k» → Plane.probeTap 0 ≤ (μ) 0 c₁ «k» := by
  intro hs
  have : (L₁.query I «S» 0 c₁ «k»).len = (Cone.Sector.Probe.boseImplTest <| L₁.query I «S» ..).cost
  rw [hs.realizes_test_leg.cost, Nat.Primes.LocalModel.query_def, hs.valid_query.len_ofBody]
  rfl
  rw [Cone.Sector.Probe.cost_read_id, Cone.Sector.Probe.defect, Cone.Sector.Probe.len_tap_zero,
      sub_zero] at this
  exact sup_eq_left.mp F le_sup_left.eq_of_len this
theorem _root_.LE.le.boseImplTap_le_query : Z «k» → a.probeTap ≤ (μ) a c₁ «k» := by
  intro hs
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm , Cone.Sector.Probe.shift_tap,
      hs.boseImplShift_query,
      add_neg_cancel]
  exact hs.tap_zero_le
theorem _root_.LE.le.boseImplQuery_le_taps : Z «k» → (μ) a c₁ «k» ≤ a.probeTap ⊔ c₁.probeTap := by
  intro hs
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm , hs.boseImplShift_query,
      Cone.Sector.Probe.shift_sup,
      Cone.Sector.Probe.shift_tap, Cone.Sector.Probe.shift_tap, add_neg_cancel]
  apply le_sup_left.le_of_test
  simp only [Beal.etype.read_sup, Beal.etype.probeRead_tap]
  exact V hs.realizes_query_body Beal.etype congr F .of_forall receipt Cone.PriceModel.Body.comap_id
      |>.le F (Plane.realizes_tap
      ..).sup Plane.realizes_tap.infer2 L .of_forall
          Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps
theorem _root_.LE.le.boseImplQuery_floor : Z «k» → (J Local r I r.temp a ≤ r.temp c) → (μ) a
    c₁ «k» ⊔ c.probeTap
    = (μ) c c₁ «k» :=
  by
  intro hs h
  apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
  rw [Cone.Sector.Probe.shift_sup, hs.boseImplShift_query, Cone.Sector.Probe.shift_tap,
      hs.boseImplShift_query,
      add_neg_cancel]
  have hb r hr  : r.temp 0 ≤ Real.temp r (c  -a)
  simpa  using h r hr
  refine J Z h w le_antisymm w LE.le.le_of_test w Trans.trans Cone.Sector.Probe.tap_mono hb
      hs.boseImplTap_le_query h.le w w LE.le.le_of_test hs.tap_zero_le.trans le_sup_left Eq.ge
      h ?_
  rw [sup_comm, Cone.Sector.Probe.boseImplTest, Beal.etype.read_sup, Beal.etype.probeRead_tap]
  exact Nat.Primes.LocalModel.BoseImpl.eq_of_realizes F (Plane.realizes_tap.infer2).sup
      hs.realizes_test_leg w V
      hs.realizes_query_body Beal.etype congr .of_forall receipt
          Cone.PriceModel.Body.comap_id <| .of_forall k rfl
theorem _root_.LE.le.boseImplQuery_mono {s'} : Z s' → s' ≤ «k» → (J Local r I r.temp c₁ ≤ r.temp c)
    →
    (μ)
    a c₁ «k» ≤ (μ) a c s' := by
  intro hs' hs h
  have ht r hr : r.temp C c₁ c ≤ Real.temp r 0
  simpa using h r hr
  have hh := (μ) a c s' |>.shift_mono ht
  rw [Cone.Sector.Probe.shift_zero, hs'.boseImplShift_query, add_sub_cancel] at hh
  have : (μ) a c₁ «k» ≤ (μ) a c₁ s'
  have := hs'.trans hs
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm , this.boseImplShift_query, hs'.boseImplShift_query,
      add_neg_cancel]
  refine hs'.boseImplTap_le_query.le_of_test G this.realizes_test_leg.le hs'.realizes_test_leg J
  refine .of_forall k Cone.PriceModel.Leg.atSite_mono J _
  simp_all [Nat.Primes.LocalModel.BoseImpl.queryLeg_eq, Nat.Primes.LocalModel.BoseImpl.av_scl,
      Profile.Shape.weighted_mono]
  apply this.trans
  rw [← hs'.boseImplQuery_floor (a := B a C c₁ c) By.simp_all]
  exact hh.sup_le hs'.boseImplTap_le_query
end
variable {«B»} [FieldZero «B»] {«L» : Nat.Primes.LocalModel «B» «p»}
section
local notation "names" => Nat.Primes.LocalModel.U «B»
section
theorem _root_.Nat.boseImplScore_pow {«u»} (hu : «L».av «u» = Real.exp L «k») (m : ℕ) : «L».av J G
    «u»
    m
  = Real.exp L M m «k» := by
  rw [map_pow, hu, mul_neg.infer2.symm, Real.exp_nat_mul]
variable [Cone.Costs] {«X»} [Finite.Each «X»] [Nonempty.Each «X»] {A : Cone.Env.Each «X»}
section
variable (hs : Z «k») {«u»} (hu : «L».av «u» = Real.exp L «k») {f}
include hs hu
theorem _root_.LE.le.realizes_select (hf : tail i (names) V A i Typed I <| f i) : («L».query I «S» 0
    c «k»
    |>.read f : «L».series.Read A).Realizes ν i X «S».weighted «u» («S».select <| f i ·) atSite
    c := hf.realizes_weighted hs hu By.simp
end
theorem _root_.LE.le.read_coord [Fintype S.D] (hs : Z «k») {f} (hf : tail i (names) V A i Typed I
    <| f
    i) :
    («L».query I «S» 0 c «k» |>.read f : «L».series.Read A) = Finset.univ.sup ν d «L».ask I 0 c M F
        S.w d «k»
        |>.read μ i z S.coord G f i z d := by
  refine Nat.Primes.LocalModel.BoseImpl.eq_of_realizes G hs.realizes_select Res
      Nat.Primes.LocalModel.BoseImpl.av_scl hf (Ultrafilter.Series.Read.realizes_finset_sup Local d
      Filter.Eventually.realizes_weighted («S» := Profile.Shape.id) By.positivity G
          Nat.boseImplScore_pow Res
          Nat.Primes.LocalModel.BoseImpl.av_scl _ J (x := μ i z S.coord F
      «S».select G f i z d) J) J
  exact hf.mono μ _ hi hi.post J F S.coord d
  exact .of_forall cap by erw [← S.coord_map, Nat.Primes.LocalModel.BoseImpl.π_select]
  exact .of_forall k by
      simp [Nat.Primes.LocalModel.BoseImpl.weighted_id]
      rw
          [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.place_sum]; rfl
theorem _root_.LE.le.tap_le_ask : Z «k» → a.probeTap ≤ «L».ask I a c «k» :=
    LE.le.boseImplTap_le_query
    («S» := Profile.Shape.id)
theorem _root_.LE.le.cap_eq_len_query : Z «k» → («L».query I «S» a c «k»).«cap» a = («L».query I
    «S» 0 C
    c
    a «k»).len := by
  have auxLemma hs d : («L».query I «S» B a d ..).«cap» .. = («L».query I «S» a ..).«cap» a
  rw [Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, ← LE.le.boseImplShift_query hs, ←
      Cone.Sector.Probe.shift_tap, Cone.Sector.Probe.len_shift, Cone.Sector.Probe.len_shift,
  add_sub_add_right_eq_sub]
  intro hs
  rw [← auxLemma hs , add_neg_cancel, Cone.Sector.Probe.cap_zero, sub_eq_add_neg]
end
variable [Cone.Costs] {«T» «V»} {s s' t : ℝ} {m n}
theorem _root_.LE.le.boseImplPull_query_scale : Z s → «T» ∈ «L».O → «L».av «T» = Real.exp
    L «k» → («L».query I «S» a c s).pull a (S.scale <| «L».red · «T») = «L».query I «S» a c B s «k»
        := by
  intro hs hu hk
  have := hs.add_nonneg <| by simpa [hk] using «L».av_le_one hu
  apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
  rw [Cone.Sector.Probe.shift_pull, hs.boseImplShift_query, this.boseImplShift_query,
      add_neg_cancel]
  refine (ν h le_antisymm F this.boseImplTap_le_query.le_of_test h.le G LE.le.le_of_test eK P
      Plane.tap_le_pull F Eq.ge h) J
  rw [Cone.Sector.Probe.boseImplTest, P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
  refine Nat.Primes.LocalModel.BoseImpl.eq_of_realizes (Beal.etype.realizes_weighted hs Res
      Nat.Primes.LocalModel.BoseImpl.av_scl (x := μ i x S.scale G «L».approxStage
      i «T» F «S».select x) J) G this.realizes_select (by
          rw [map_mul, Nat.Primes.LocalModel.BoseImpl.av_scl, hk, Real.exp_add.infer2.symm]
          ring : «L».av M F
              «L».lab.scl s «T» = _) Beal.etype J
  all_goals filter_upwards [«L».eventually_mem_S hu] with i hi
  intro 
  apply S.ext
  simp [← S.coord_map, hi.π_approxStage]
  let := Fintype.ofFinite S.D
  simp [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Profile.Shape.obs, mul_pow, mul_assoc,
      hi.approxStage_val]
section
variable (g : Profile.Shape.Unary m n ..) (hs : Z s)
include hs
theorem _root_.Profile.Shape.Unary.realizes_unary : (Cone.Sector.Probe.boseImplTest G («L».query I
    «T»
    0 c <| n * s).pull 0 k g.f).Realizes k X «T».weighted («L».lab.scl s ^ n) (g.f <|
    Profile.Shape.select «S» ·) atSite c := by
  rw [Cone.Sector.Probe.boseImplTest, P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
  apply Beal.etype.realizes_weighted By.positivity F n.boseImplScore_pow Res
      Nat.Primes.LocalModel.BoseImpl.av_scl
  exact .of_forall μ i x by simp [g.map_f]
theorem _root_.Profile.Shape.Unary.boseImplPull_query_unary_le :
    («L».query I «T» a c M n s).pull a J k g.f ≤ «L».query I «S» a c M m s := by
  have : Z m*s
  positivity
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm , Cone.Sector.Probe.shift_pull,
      LE.le.boseImplShift_query By.positivity, this.boseImplShift_query, add_neg_cancel]
  refine this.boseImplTap_le_query.le_of_test G V g.realizes_unary hs le G this.realizes_select F
      m.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype J
  refine .of_forall ν i Cone.PriceModel.Leg.atSite_mono J _
  let mk x' hx := «S».presents_of_le («S».closed_weighted _ ν z «S».select (i :=
      i) z) G «L».int.pow_mem F «L».int_scl hs m le_rfl
  apply «T».le_of_presents
  intro
  rw [g.map_f, hx , g.f_scale, g.map_f]
end
theorem _root_.Profile.Shape.Bilin.boseImplHas_query_bilin {«W» : Ultrafilter.Series.World
    «L».series} {x y} (g : Profile.Shape.Bilin ..) : Z s → Z t → W.Has G W «L».query I «S» a c s x →
        W.Has G W «L».query I «T» a c t y → W.Has G W «L».query I «V» a c B s t μ i z g.f G x i z G
            y i
            z :=
  by
  intro hs ht hx hy
  rw [← Ultrafilter.Series.World.has_shift (a := -a)] at hx hy ⊢
  simp only [hs.boseImplShift_query, ht.boseImplShift_query, LE.le.boseImplShift_query F
      hs.add_nonneg ht, add_neg_cancel] at hx hy ⊢
  have:= Ultrafilter.Series.World.assigns_atom.mpr mk F hx.typed.pair hy.typed
      Ultrafilter.Series.World.has_tap.mp w hx.mono LE.le.boseImplTap_le_query hs |>.2.pair J
          receipt Ultrafilter.Series.World.has_tap.mp w hy.mono LE.le.boseImplTap_le_query ht
  let := c + -a
  have := Ultrafilter.Series.Read.le_iff.mp (by
    refine Filter.Eventually.realizes_weighted G add_nonneg hs ht (by
        rw [map_mul, Nat.Primes.LocalModel.BoseImpl.av_scl, Nat.Primes.LocalModel.BoseImpl.av_scl,
            ← Real.exp_add]; ring : «L».av M F «L».lab.scl s F «L».lab.scl t = _) Beal.etype
      (x := μ _ z g.f G Profile.Shape.select «S» z.1 <| Profile.Shape.select «T» z.2) J |>.le
        (LE.le.realizes_select hs Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype K sup
            LE.le.realizes_select ht Nat.Primes.LocalModel.BoseImpl.av_scl.infer2
            Beal.etype) J
    exact .of_forall μ i z by
        rw [g.map_f, Nat.Primes.LocalModel.BoseImpl.π_select,
            Nat.Primes.LocalModel.BoseImpl.π_select]
    refine .of_forall ν i J
    rw [Cone.PriceModel.Leg.atSite_add.infer3.symm]
    apply Cone.PriceModel.Leg.atSite_mono
    let x (z : S.X F «L».R i × T.X F «L».R i) := «S».select z.1
    let y (z : S.X F «L».R i × T.X F «L».R i) := «T».select z.2
    have := X «S».closed_weighted F «L».lab.scl s x add G «T».closed_weighted F «L».lab.scl t y
    let mk x' hx := «S».presents_of_le this F «L».int_scl hs Cone.PriceModel.Leg.le_add_left.infer2
    let mk y' hy := «T».presents_of_le this F «L».int_scl ht Membership.mem.le_add_right.infer2
    apply «V».le_of_presents
    intro e
    rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply] :
        ((«L».query I «V» 0 this <| s+t).read μ _ z g.f z.1 z.2 ) ≤
        («L».query I «S» 0 this s).read J k Prod.fst ⊔
        («L».query I «T» 0 this t).read k Prod.snd)
    (W.shift <| -a) μ i z (x i z, y i z)
  simp only [Ultrafilter.Series.World.sees_sup, Filter.Eventually.worldSees_read Beal.etype] at this
  tauto
variable {«X»} [Finite.Each «X»] [Nonempty.Each «X»] {A : Cone.Env.Each «X»} {f}
section
variable (hs : Z s) (hs' : Z s') (ht : t ∈ Set.Icc 0 1)
include hs hs' ht
omit [Cone.Costs] in
def _root_.LE.le.mix_nonneg :=
  add_nonneg G mul_nonneg F sub_nonneg.mpr ht.2 hs F ht.1.mul_nonneg hs'
theorem _root_.Filter.Eventually.interp_ask (hf : tail i (names) V A i Typed
    I <| f i) :
    Ultrafilter.Series.Read.Interp t («L».ask I 0 c s |>.read f : «L».series.Read A) F («L».ask I 0
        a s').read f <| «L».ask I 0 (B t • c + t • a) B M C 1 t s M t s' |>.read f := by
  have := hs.mix_nonneg hs' ht
  have eq {r} hr z : («L».ask I 0 z r).read f = Ultrafilter.Series.ProbeRequest.readMk A G
      Ultrafilter.Series.probeCalculusValid.probeRequestOfBody (LE.le.valid_query
      («S» := Profile.Shape.id) hr) f
  rw [Nat.Primes.LocalModel.ask, Nat.Primes.LocalModel.query_def, ←
      Ultrafilter.Series.probeCalculusValid.mk_ofBody , hf.read_mk ]
  rw [eq hs, eq hs', eq this]
  refine Ultrafilter.Series.Read.Blend.interp ⟨_, _, _, _, _, rfl, rfl, rfl, .of_forall E i, J⟩
  swap
  change this.valid_query.rawOfBody.seed.price = _ + t • hs'.valid_query.rawOfBody.seed.price
  simp [Ultrafilter.Series.Raw.seed_price_ofBody]
  apply Cone.PriceModel.Body.Slide.comap
  simp [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq,
      Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply Cone.PriceModel.Body.Slide.refl.infer1 |>.add
  have int {r} (hr : Z r) x : F p «L».lab.av «L».lab.scl r * «L».lift i x := hr.int_mul F
      «L».lab.av_scl r eK «L».lift_av
  let c r (j : Fin w Nat.card «L».R i) := «L».lab.scl r ^ j.val
  have ne r j : c r j ≠ 0 := pow_ne_zero _ <| «L».lab.scl_ne_zero r
  have gen {r} hr : V «L».lab.legPower _ Gen ν j c r j • «L».lift i ^ j.val
  simpa [smul_pow] using Cone.PriceModel.Leg.gen_power_card («L» := «L».lab) (f := «L».lab.scl r •
      «L».lift i) F int hr
  apply P P Cone.PriceModel.Body.Slide.leg.infer2 eK ne eK ne eK ne F gen hs F gen hs' F gen this
  intro
  simp [c,«L».lab.av_scl]
  ring
end
theorem _root_.Filter.Eventually.boseImplUb_tap_read_ask [Finite «S»] (hf : tail i (names) V A i
    Typed I <| f i) {x : Q i «S» → «L».R i} (hx : ∀ᶠ i in names, Pairwise μ y z G p «L».av «L».lift
        i G x i y - «L».lift i G x i z) (hs : Z s) :
    (c.readTap f : «L».series.Read A).UB («L».ask I a c s |>.read μ i z x i G f i z) p eK
        Ultrafilter.asymptoticConst fee F Nat.card «S» * s := by
  apply Plane.realizes_tap.infer2 |>.ub w hs.realizes_query_body hf.mono μ i hi
      hi.post _
  filter_upwards [hx] with i hi
  rw [hs.comap_queryBody, Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply Cone.PriceModel.Body.FrameLE.sandwich _ le_rfl w le_add_of_nonneg_left
      Cone.PriceModel.Body.nonneg _
  let x y := «L».lift i G x i y
  let hu := «L».lab.av_scl s
  have hx y  : F w «L».lab.av x y := «L».lift_av _
  have : Cone.PriceModel.bodyTap .. |>.FrameLE F V «L».lab.legPower («L».lab.scl s • x) atSite c <|
      C F
      Nat.card «S» 1 * s
  apply BoseSlice.rescue_of_spikes
  intro «w»
  classical
  let := Fintype.ofFinite «S»
  let := Nonempty.intro «w»
  exact (by simp [Fintype.card_pos] : fee T F Nat.card «S» ℝ = Fintype.card {v // v ≠ «w»}) ▸
      hu.boseSliceSpike Cone.PriceModel.closed_power.infer2 «w» _ J Z i w BoseSlice.factor_mem
          Cone.PriceModel.Leg.mem_power (hs.int_mul hu <| hx ·) G hs.int_mul hu F hx i.val (hi
              ·.property.symm) μ v hv mk G .«mk» v hv sub_self _
  have := this.comap F f i
  rwa [Cone.PriceModel.Leg.comap_atSite, Cone.PriceModel.Leg.comap_power («L» := «L».lab) (f :=
      «L».lab.scl s • x) (hs.int_mul hu <| hx
      ·),
    Cone.PriceModel.Body.comap_tap] at this
variable («L»)
theorem _root_.Nat.Primes.LocalModel.queryLaws : «L».QueryLaws := by
  refine .«mk» LE.le.boseImplShift_query LE.le.boseImplRes_query LE.le.boseImplTap_le_query
    LE.le.boseImplQuery_le_taps LE.le.boseImplQuery_floor LE.le.boseImplQuery_mono J
        LE.le.boseImplPull_query_scale Profile.Shape.Unary.boseImplPull_query_unary_le
    J Profile.Shape.Bilin.boseImplHas_query_bilin J J Filter.Eventually.boseImplUb_tap_read_ask
  · intro I «S» a c d s s' t hs hs' ht
    let := 1-t
    rw [Cone.Sector.Probe.shift_le_shift_iff.symm ,
        LE.le.boseImplShift_query G hs.mix_nonneg hs' ht,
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
      simp only [mul_add, mul_left_comm.infer1]
      apply P Beal.etype.interp_ask ht
      positivity
      positivity
  · intro I «S» «T» a c s m n g hg hs
    apply le_antisymm F g.boseImplPull_query_unary_le hs
    have : Z m*s
    positivity
    rw [Cone.Sector.Probe.shift_le_shift_iff.symm , Cone.Sector.Probe.shift_pull,
        LE.le.boseImplShift_query
        (by positivity : Z n*s), this.boseImplShift_query, add_neg_cancel]
    refine LE.le.le_of_test eK Plane.tap_le_pull.infer2 G X this.realizes_select F
        m.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype le F
            g.realizes_unary hs J
    refine .of_forall ν i Cone.PriceModel.Leg.atSite_mono J _
    apply Profile.Shape.closed_weighted.infer3 |>.sum_le
    intro d _
    let receipt j hw hj := hg d
    simpa [Profile.Shape.obs, ← pow_mul, hj,
        hw] using «T».component_le J G F «L».lab.scl s n J Z e
        g.f _ j
  · intro I a c s «S» _ hs
    rw [hs.cap_eq_len_query]
    simp_rw [LE.le.cap_eq_len_query (by positivity : Z S.w _ *s)]
    let c := c-a
    let A i := Function.Each.envPi fun _ : S.D => Cone.Sector.atom I <| «L».R i
    let e i : (S.D → «L».R i) ≃ S.X _ := S.coord.symm
    have : tail i (names) V A i IsIso Res Cone.Sector.atom _ := .of_forall fun i «J» x y =>
        ⟨μ h hJ congrArg _ p funext by tauto, names h d hJ V e i injective F h hJ d⟩
    let «R» d := Cone.Sector.Probe.boseImplTest <| «L».ask I 0 c <| S.w d * s
    rw [← hs.boseImplTap_le_query.cost_test, ← this.cost_comap]
    apply Eq.trans _ <| Ultrafilter.Series.Read.cost_pi «R» R rfl.sum_congr cap LE.le.cost_test p
        LE.le.tap_le_ask by
        positivity
    congr
    rw [Ultrafilter.Series.Read.comap_read (this.mono W hi hi.local) Beal.etype]
    apply (hs.read_coord L this.mono ν hi Cone.Env.local_atom.mp hi.local).trans
    congr with d
    simp [e]
    exact Ultrafilter.Series.Read.comap_read («B» := A)
      (.of_forall k By.tauto) (g := k id) Beal.etype _ |>.symm
  · intro _ _ _ _ _ _ _ _ x hx hu hs
    refine Filter.Eventually.realizes_weighted hs hu J (x := μ i z «L».approxStage i G x i z) J
        |>.congr J
    exact hx.mono μ i hi hi.1.post <| «L».red i
    exact hx.mono names _ hi z Membership.mem.π_approxStage <| hi.2 z
    filter_upwards [hx] with i hi
    rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
    simp_rw [Membership.mem.approxStage_val eK hi.2]
end
variable {«X»} [Finite.Each «X»] [Nonempty.Each «X»] («L»)
abbrev _root_.Nat.Primes.LocalModel.boseImplRadial I h s := «L».ask I 0 F Real.coneUp h s
abbrev _root_.Nat.Primes.LocalModel.boseImplRequest I (f : J Q i «X» «L».R i) (h s : ℝ) :
    «L».series.boseImplTest I «X» := «L».boseImplRadial I h s |>.read f
def _root_.Nat.Primes.LocalModel.boseImplTestPrice I (f : J Q i «X» «L».R i) h s :=
  Ultrafilter.Asymptotic.st («L».boseImplRequest I f h s).cost
variable [Cone.Costs] {h s} (I₁) (f : J Q i «X» «L».R i) {t}
theorem _root_.Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos : h ≤ 0 → Z s → «L».boseImplRadial I₁
    h
    s = Plane.probeTap 0 := by
  intro hh hs
  apply le_antisymm _ hs.tap_le_ask
  exact hs.boseImplQuery_le_taps.trans w le_rfl.sup_le Cone.Sector.Probe.tap_mono By.simp_all
local notation "k" => OVal s
theorem _root_.Nat.Primes.LocalModel.boseImplLen_le h : k → («L».boseImplRadial I₁ h
    s).len ≤ Ultrafilter.asymptoticConst.infer1 F h.boseCost s := by
  intro hs
  rcases le_total h 0 with hh|hh
  rw [P Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos hh hs.le, Cone.Sector.Probe.len_tap_zero,
      hh.boseCost_of_nonpos, map_zero]
  rw [← hs.le.tap_le_ask.cost_test]
  simpa using (by
    refine (X hs.le.realizes_select Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype
        add_tap_zero k id).ub Plane.realizes_tap.infer2 F .of_forall ν i J
    rw [← congrArg J F Real.boseCost s (by simp [Real.coneUp,
        hh.abs_of_nonneg] : dist 0 F Real.coneUp h = h)]
    simp_rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
    apply hs.wire_power
    simp
    intro z
    rw [map_mul, Cone.PriceModel.av_scl]
    exact mul_le_of_le_one_right V Real.exp_pos _ le <| «L».lift_av z : V
        Cone.Sector.Probe.boseImplTest Res Nat.Primes.LocalModel.boseImplRadial UB (Plane.readTap 0
        k id) _).cost
theorem _root_.Nat.Primes.LocalModel.BoseImpl.len_radial h : k → («L».boseImplRadial I₁ h s).len
    = Ultrafilter.asymptoticConst.infer1 W
    «L».pot I₁ h s := by
  intro hs
  rw [Nat.Primes.LocalModel.pot, Cone.Sector.Probe.cap_zero]
  refine (LE.le.const_st_of_nonneg J <| «L».boseImplLen_le I₁ h hs).symm
  rw [Cone.Sector.Probe.cap_zero.infer1.symm]
  exact hs.le.tap_le_ask.cap_nonneg
theorem _root_.LT.lt.pot_le h : k → «L».pot I₁ h s ≤ h.boseCost s := by
  intro hs
  have := «L».boseImplLen_le I₁ h hs
  rwa [P Nat.Primes.LocalModel.BoseImpl.len_radial h hs, Ultrafilter.Asymptotic.const_le] at this
theorem _root_.Nat.Primes.LocalModel.cost_request_le h : k → («L».boseImplRequest I₁ f h s).cost ≤
    Ultrafilter.asymptoticConst.infer1 W «L».pot I₁ h s :=
  by
  intro hs
  rw [← V Nat.Primes.LocalModel.BoseImpl.len_radial hs, Cone.Sector.Probe.cap_zero.infer1.symm, ←
      hs.le.tap_le_ask.defect_tap_right]
  simpa using Beal.etype.probeRead_ub_bot _ (f := f).cost
theorem _root_.Nat.Primes.LocalModel.BoseImpl.cost_request h : k → («L».boseImplRequest I₁ f h
    s).cost = p Ultrafilter.asymptoticConst.infer1 «L».boseImplTestPrice I₁ f h s :=
        ν hs X LE.le.const_st_of_nonneg Ultrafilter.Series.Read.cost_nonneg.infer1
    («L».cost_request_le I₁ f h hs) symm
theorem _root_.Nat.Primes.LocalModel.boseImplTestPrice_le h : k →
    «L».boseImplTestPrice I₁ f h s ≤ «L».pot I₁ h s := by
  intro hs
  have := «L».cost_request_le I₁ f h hs
  rwa [P Nat.Primes.LocalModel.BoseImpl.cost_request _ h hs,
      Ultrafilter.Asymptotic.const_le] at this
theorem _root_.Nat.Primes.LocalModel.testPrice_nonneg h : k → Z «L».boseImplTestPrice I₁ f h s := by
  intro hs
  rw [Ultrafilter.Asymptotic.const_nonneg.symm ,
      ← P P Nat.Primes.LocalModel.BoseImpl.cost_request hs]
  exact Ultrafilter.Series.Read.cost_nonneg.infer1
theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_id h : Z s → «L».boseImplTestPrice I₁ J k id
    h
    s = «L».pot I₁ h s := ν hs congrArg Ultrafilter.Asymptotic.st <| hs.tap_le_ask.cost_test R V
    Cone.Sector.Probe.cap_zero _ symm
theorem _root_.Nat.Primes.LocalModel.pot_of_nonpos : h ≤ 0 → k → K «L».pot I₁ h s :=
  μ hh hs le_antisymm w V P hs.pot_le _ trans_eq hh.boseCost_of_nonpos _ <| by
      rw [← V Nat.Primes.LocalModel.BoseImpl.testPrice_id hs.le]
      exact P P Nat.Primes.LocalModel.testPrice_nonneg hs
theorem _root_.Nat.Primes.LocalModel.pot_anti h {t} : k → s ≤ t → «L».pot I₁ h t ≤ «L».pot I₁ h s :=
    by
  intro hs ht
  rw [Ultrafilter.Asymptotic.const_le.symm , ← V Nat.Primes.LocalModel.BoseImpl.len_radial hs, ← V
      Nat.Primes.LocalModel.BoseImpl.len_radial F hs.trans_le ht]
  exact LE.le.len_mono G hs.le.boseImplQuery_mono ht cap le_rfl
theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le h : k → OVal t → F t →
    «L».boseImplTestPrice I₁ f M t h M t s ≤ t * «L».boseImplTestPrice I₁ f h s := by
  intro hs ht ht1
  have := (by
    simpa [Nat.Primes.LocalModel.boseImplRequest, Nat.Primes.LocalModel.boseImplRadial, Cone.up_mul]
        using Beal.etype.interp_ask (c := 0) F le_refl 0 hs.le mk ht.le ht1 :
        Ultrafilter.Series.Read.Interp t (Nat.Primes.LocalModel.boseImplRequest «L» I₁ f 0 0)
          _ <| Nat.Primes.LocalModel.boseImplRequest «L» I₁
        f M t h _) |>.cost mk ht.le ht1
  rwa [(by
    rw [Nat.Primes.LocalModel.boseImplRequest, P Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos
        le_rfl le_rfl, Beal.etype.probeRead_tap, Ultrafilter.Series.Read.tap_zero] :
        Nat.Primes.LocalModel.boseImplRequest «L» I₁ f 0 0 = ⊥), Ultrafilter.Series.Read.cost_bot,
            smul_zero, zero_add,
    P P Nat.Primes.LocalModel.BoseImpl.cost_request F ht.mul_pos hs, P P
        Nat.Primes.LocalModel.BoseImpl.cost_request hs,
    Ultrafilter.Asymptotic.const_mul.infer2.symm, Ultrafilter.Asymptotic.const_le] at this
theorem _root_.Nat.Primes.LocalModel.pot_convex h «k» : k → t ∈ Set.Icc 0 1 → «L».pot I₁ B M C 1 t
    h M
    t
    «k» s ≤ B t*«L».pot I₁ h s + t*«L».pot I₁ «k» s := by
  intro hs ht
  have := Beal.etype.interp_ask («L» := «L») (I := I₁) (c := h.coneUp) (a := «k».coneUp) (f := k
      id) hs.le hs.le ht |>.cost ht
  rw [← Cone.up_mul, ← Cone.up_mul, Cone.up_add.infer2.symm, show C 1 t*s+t*s=s by ring] at this
  have eq x : («L».ask .. |>.read _).cost = Ultrafilter.asymptoticConst.infer1 W «L».pot I₁ x s :=
      hs.le.tap_le_ask.cost_test R P Nat.Primes.LocalModel.BoseImpl.len_radial _ hs
  simpa only [eq, Ultrafilter.Asymptotic.const_mul.infer2.symm, map_add.infer3.symm,
      Ultrafilter.Asymptotic.const_le]
theorem _root_.Nat.Primes.LocalModel.angular_pot : k → Function.Angular («L».pot · I₁ s) := by
  intro hs I «J» «K» hI
  have := «L».boseImplRadial I I₁ s |>.len_split hI
  apply Ultrafilter.Asymptotic.const_inj.mp
  simpa [hs.le.boseImplRes_query hI.left_le, hs.le.boseImplRes_query hI.right_le, V
      Nat.Primes.LocalModel.BoseImpl.len_radial hs]
end
section
variable {«B»} [FieldZero «B»] {«p»} {«L» : Nat.Primes.LocalModel «B» «p»}
local notation "Q" => P P Nat.Primes.LocalModel.BoseImpl.cost_request
section
variable {I : Cone.Sector} {h s t} {«X» Y : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»]
    [Nonempty.Each «X»] [Finite.Each Y] [Nonempty.Each Y] {f r} [Cone.Costs] {q : Q i «X» i × Y i →
        «L».R i}
theorem _root_.LE.le.request_mul (f : J Q i «X» «L».R i) g : Z s → Z t → «L».boseImplRequest I (μ i
    z f
    i z * g i z) h B s t ≤ «L».boseImplRequest I f h s ⊔ «L».boseImplRequest I g h t := by
  intro hs ht «W» x
  simp only [Ultrafilter.Series.World.sees_sup, Beal.etype.worldSees_read]
  exact ν hx mk hx.1.1 Profile.Shape.mul.boseImplHas_query_bilin hs ht hx.1.2 hx.2.2
omit [Cone.Costs] in
def _root_.Nat.Primes.LocalModel.BoseImpl.atom_prod : receipt i I.atom = ν i V I.atom F «X» i prod w
    I.atom Y i := by
  ext
  simp [Prod.ext_iff, imp_and]
theorem _root_.LT.lt.testPrice_joint (hs : OVal s) (ht : OVal t) (hr : «L».boseImplRequest I (μ i z
    r i z.2) h t ≤ «L».boseImplRequest I q h s) (d : J Q i Y
        «L».R i) (hd : tail i F Nat.Primes.LocalModel.U «B» Q z q i z * d i z.2 = f i z.1) :
    «L».boseImplTestPrice I f h s + «L».boseImplTestPrice I r h t ≤ «L».boseImplTestPrice I q h s :=
        by
  rw [Ultrafilter.Asymptotic.const_le.symm , map_add, ← Q <| hs, ← Q <| ht, ← Q <| hs]
  rw [Nat.Primes.LocalModel.boseImplRequest, ← Ultrafilter.Series.Read.comap_read By.simp
      Beal.etype ] at hr
  have : («L».boseImplRequest I f h s).comap _ ≤
      «L».boseImplRequest I q .. ⊔ («L».boseImplRequest I d ..).comap ..
  rw [Ultrafilter.Series.Read.comap_read By.simp Beal.etype, Ultrafilter.Series.Read.comap_read
      By.simp Beal.etype, ← Beal.etype.read_congr L hd.mono ν hi funext hi]
  simpa using hs.le.request_mul q _ F le_refl 0
  generalize «L».boseImplRequest I q = «R» at hr this
  revert «R»
  unfold Ultrafilter.Series.boseImplTest
  exact Nat.Primes.LocalModel.BoseImpl.atom_prod ▸ k receipt h₁ h₁.cost_decouple
theorem _root_.LT.lt.testPrice_noise (hs : OVal s) (ht : OVal t) (g : Q i «X» i × Y i → «L».R i)
    {«u»}
    :
    «u» ∈ «L».O → «L».av «u» = Real.exp L t → (tail i F Nat.Primes.LocalModel.U «B» Q z q i z = f i
    z.1 + «L».red i «u» * g i z) → «L».boseImplTestPrice I q h s ≤ «L».boseImplTestPrice I f h s +
    h.boseCost t := by
  have auxLemma f :
    («L».boseImplRequest I (μ i (z : «X» i × Y i) f i z.1) ..).cost = («L».boseImplRequest I f
        ..).cost
  rw [Nat.Primes.LocalModel.boseImplRequest, ← Ultrafilter.Series.Read.comap_read By.simp
      Beal.etype  , Nat.Primes.LocalModel.BoseImpl.atom_prod]
  exact Ultrafilter.Series.Read.cost_left.infer2
  intro hu hk hq
  have ht' := hs.add_pos ht
  have := Beal.etype.probeRead_ub_bot W «L».boseImplRadial I h B s t (f := g)
  rw [ht'.le.tap_le_ask.defect_tap_right, Cone.Sector.Probe.cap_zero, V
      Nat.Primes.LocalModel.BoseImpl.len_radial ht'] at this
  have := X V this.sup_left _ mono (by
    simp [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr L hq.mono ν hi funext hi, ←
        hs.le.boseImplPull_query_scale hu hk,  Nat.Primes.LocalModel.BoseImpl.read_pull ]
    intro «W» x
    rw [Ultrafilter.Series.World.sees_sup]
    exact ν hx mk hx.1.1 hx.1.2.add hx.2.2 : «L».boseImplRequest I q h s ≤ «L».boseImplRequest I (μ
        i z
        f i z.1) h s ⊔ «L».boseImplRequest I g h B s t) le_rfl cost
  rw [sup_bot_eq, auxLemma, Q <| hs, Q <| hs, map_add.infer3.symm,
      Ultrafilter.Asymptotic.const_le] at this
  exact this.trans p le_rfl.add_le_add «L».pot_anti I h ht hs.le.le_add_of_nonneg_left R P ht.pot_le
      _
end
variable {m : ℕ}
section
variable [Cone.Costs] {h s : ℝ} {«G» : Nat.Primes.LocalModel.ι
  «B» → Type} [Finite.Each «G»] [AddCommGroup.Each «G»]
section
variable (I «L») (f : Q i «G» i →+ «L».R i) {x : Q i m.Fin → «L».R i} (hx : tail i F
    Nat.Primes.LocalModel.U
  «B» Q j x i j ∈ Set.range F f i) (hsep : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ j «k» G p
      «L».av «L».lift i G x i j - «L».lift i G x i «k»)
include hx hsep
theorem _root_.Nat.Primes.LocalModel.testPrice_lower : OVal m → OVal h → OVal s → Real.boseCost M
    I.mass h s - Real.boseCost M I.mass h M m s ≤ «L».boseImplTestPrice I (f ·) h s := by
  intro hm hh hs
  have val {n D} («w» : m.boseSliceSlice n
      D) : S i V w.val i val = D.val := congrArg Fin.val w.property
  let d := I.mass*h
  let t := «L».boseImplTestPrice I (f ·) h s
  have hd := I.mass_pos.mul_pos hh
  have h n D [Nonempty G m.boseSliceSlice n
      D] : d * Real.log F Nat.card G m.boseSliceSlice n D ≤ n*t + D.val*s := by
    let lab j i («w» : m.boseSliceSlice n D) := x i <| w.val j
    have hu j : «L».boseImplRequest I F lab j h s |>.UB ⊥ <| Ultrafilter.asymptoticConst.infer1 t
    let x i z := Classical.epsilon (f i · = lab j i z)
    rw [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr (hx.mono μ i hi funext ν z V
        Classical.epsilon_spec w hi z.val j symm: tail i F Nat.Primes.LocalModel.U «B» lab j i
        = ν z f i Res x),← P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype,
      ← Q <| hs, Nat.Primes.LocalModel.boseImplRequest,
          ← P Nat.Primes.LocalModel.BoseImpl.read_pull Beal.etype]
    change P Ultrafilter.Series.Read.UB V Cone.Sector.Probe.boseImplTest _ cost
    rw [LE.le.cost_test P Plane.tap_le_pull.infer1, Cone.Sector.Probe.cap_zero.infer1.symm, ←
        LE.le.defect_tap_right P Plane.tap_le_pull.infer1]
    exact Beal.etype.probeRead_ub_bot _
    have := ((by
      apply Plane.realizes_tap.infer2 |>.ub F Ultrafilter.Series.Read.realizes_finset_sup Local j
          hs.le.realizes_select Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype
      filter_upwards [hsep] with i hi
      let x j := «L».lift i G x i j
      have hu := «L».lab.av_scl s
      let y i (v : m.boseSliceSlice n D) := x <| v.val i
      simp_rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
      rw [Cone.PriceModel.Leg.place_sum.infer3.symm]
      apply BoseSlice.rescue_of_spikes
      intro «w»
      have mem i := by
        apply Finset.single_le_sum (f:= («L».lab.legPower <| «L».lab.scl s • y ·)) _ F
            Finset.mem_univ i
          F Cone.PriceModel.Leg.mem_power ν v hs.le.int_mul hu eK «L».lift_av
        simp
      let := Σ i, Fin F w.val i
      let lab (j : this) : m.Fin
      use j.2.val
      omega
      rw [← (by simp [this, val] : Fintype.card this = D.val)]
      apply Eq.boseSliceSpike p Cone.PriceModel.Leg.Closed.sum by simp «w» hu (μ j v y .. - x F
          lab j) ν j
          BoseSlice.factor_mem
        F mem j.1 <| LE.le.int_mul hs.le hu <| by exact «L».lift_av _
        ν j hi <| Fin.ne_of_gt j.2.isLt
      intro v hv
      obtain ⟨i, hi⟩ : E i v.val i < w.val i
      by_contra!
      have := Finset.sum_eq_sum_iff_of_le (by
          grind) <| val «w» R V val v symm
      exact hv.symm p Subtype.ext by grind
      use .«mk» i V hi, sub_self.infer1 :
          Plane.readTap .. |>.UB _ <| Ultrafilter.asymptoticConst.infer1 <| D.val * s) |>.trans F
              Ultrafilter.Series.Read.ub_finset_sup Local j hu j).cost
    rw [hh.le.cost_tap_id_atom_up, Finset.sum_const, map_nsmul.infer3.symm] at this
    rw [Ultrafilter.Asymptotic.const_le.symm]
    simpa [add_comm] using this
  have := NeZero.mk hm.ne'
  rw [hd.le.boseCost_sub_nat hs hm, Fin.sum_univ_eq_sum_range.infer2.symm, mul_comm d,
    ← hd.le_div_iff₀, Real.log_le_iff_le_exp L Finset.univ_nonempty.sum_pos receipt Real.exp_pos,
    ← div_le_one Real.exp_pos.infer1]
  have aux a (h : ∀ n : ℕ, a^n ≤ n*m + T 1 ℝ) : a ≤ 1
  by_contra! ha
  exact zero_lt_one.not_le_of_gt G ge_of_tendsto' (by
    simpa [add_div, div_mul_eq_mul_div]
      using V V ha.tendsto_pow_const_div_const_pow_of_one_lt 1 mul_const _ add mk
          ha.tendsto_pow_const_div_const_pow_of_one_lt) ν n (one_le_div By.positivity).mpr <|
          h n
  apply aux
  intro n
  rw [div_pow, div_le_iff₀ <| by
      positivity, ← Real.exp_nat_mul, ← Fin.prod_const, Fintype.prod_sum, ← Fintype.sum_fiberwise
      Function.boseSliceDegree]
  calc
    _ ≤ S _ Real.exp M n X t d := by
      apply Finset.sum_le_sum
      intro D _
      simp [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ←
          Nat.cast_sum, val, ← Nat.card_eq_fintype_card]
      rcases isEmpty_or_nonempty G m.boseSliceSlice n D
      simp
      positivity
      have : T 0 ℝ < Nat.card G m.boseSliceSlice n D
      exact_mod_cast Nat.card_pos
      rw [← Real.log_le_iff_le_exp By.positivity,
        this.ne'.log_mul By.simp, Real.log_exp, mul_div_assoc.infer3.symm, le_sub_iff_add_le.symm,
        sub_div.infer3.symm, hd.le_div_iff₀]
      grind
    p _ := by simp [t,d]
end
variable («L»)
omit [Cone.Costs] in
def _root_.Nat.Primes.LocalModel.eventually_sep {x : m.Fin → «B»} (hx : Q j x j ∈ «L».O) (hsep :
    Pairwise μ j «k» G p «L».av x j - x «k») := Filter.eventually_all.mpr J w «L».eventually_mem_S
        hx
    K mono fun i hi j «k» h =>
    show «L».av («L».lift i G «L».red i F x j - «L».lift i G «L».red i F x «k») = 1 by
    let a := «L».lift i <| «L».red i F x j
    let := «L».lift i <| «L».red i F x «k»
    rw [show a-this = x j-x «k» + C C a F x j C this F x «k» by ring,
      «L».ultra.add_eq_left_of_lt eK AbsoluteValue.map_neg <| by
      rw [hsep h, sub_eq_add_neg]
      apply «L».ultra .. |>.trans_lt
      rw [«L».av.map_neg]
      exact lt_of_le_of_lt names max_le F «L».lift_red_sub eK hi <| «L».threshold_lt i,
          hsep h]
omit [Cone.Costs] in
def _root_.Nat.Primes.tends_tail «p» d (hs : OVal s) := Real.boseCost_tendsto_atTop d K comp V
    tendsto_natCast_atTop_atTop.comp F Nat.Primes.tends_q «p» atTop_mul_const' hs
omit [Cone.Costs] in
def _root_.LT.lt.tends_lower (hh : OVal h) (hs : OVal s) : Filter.atTop.Tendsto (ν I Real.boseCost M
    F Cone.Sector.mass I h s) w 𝓝 h.boseCost s := by
  have := by
      simpa [hh.le] using Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h K max
          tendsto_const_nhds (x := 0)
  rw [hh.le.boseCost_of_nonneg]
  exact this.neg.mul F V tendsto_const_nhds.sub (tendsto_const_nhds (x := s).neg.div this
      hh.ne').rexp log V sub_pos.mpr F hh.bealAux hs ne'
theorem _root_.Nat.Primes.LocalModel.tends_pot h : OVal s → Filter.atTop.Tendsto («L».pot · h s)
    w 𝓝 h.boseCost s := by
  intro hs
  rcases le_or_gt h 0 with hh|hh
  rw [hh.boseCost_of_nonpos]
  exact tendsto_const_nhds.congr (Nat.Primes.LocalModel.pot_of_nonpos «L» · hh hs)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le F hh.tends_lower hs tendsto_const_nhds (ν I by
      obtain ⟨emb⟩ := «L».hasQbar
      rw [← V Nat.Primes.LocalModel.BoseImpl.testPrice_id hs.le, ← sub_zero Real.boseCost]
      exact le_of_tendsto' w tendsto_const_nhds.sub eK p.tends_tail hs ν n «L».testPrice_lower I J k
          eK AddMonoidHom.id By.simp G
          «L».eventually_sep G «L».teich_mem emb n Res «L».teich_sep eK NeZero.pos hh hs)
              (LT.lt.pot_le
          «L» · h hs)
theorem _root_.Cone.Sector.pot_scale I h (hs : OVal s) {t} : OVal t → «L».pot
    I M t h M t s = t * «L».pot I h s := by
  intro ht
  have aux h {s t} (hs : OVal s) (ht : OVal t) ht1 : «L».pot I M t h M t s = t * «L».pot I h s
  have le I : «L».pot I M t h M t s ≤ t * «L».pot I h s
  rw [← V Nat.Primes.LocalModel.BoseImpl.testPrice_id hs.le, ← V
      Nat.Primes.LocalModel.BoseImpl.testPrice_id F ht.mul_pos hs]
  exact P P Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le hs ht ht1
  apply le_antisymm F le I
  have hs' := ht.mul_pos hs
  have := V X «L».tends_pot h hs const_mul t sub G «L».tends_pot M t h hs'
  rw [ht.le.boseCost_scale, sub_self] at this
  have ang : Function.Angular (t * «L».pot · h s)
  intro _ _ _ e
  simp [«L».angular_pot h hs e, mul_add]
  exact sub_nonpos.mp <| V ang.sub G «L».angular_pot _ hs' le_of_tendsto
      By.simp_all J k le_rfl this I
  rcases le_total t 1 with ht1|ht1
  tauto
  have := aux M t h F ht.mul_pos hs F inv_pos.mpr ht ht1.inv_le_one_of_one_le₀
  grind
theorem _root_.Nat.Primes.LocalModel.testPrice_gap I (f : Q i «G» i →+ «L».R i) {x : Q i m.Fin →
    «L».R
    i} : (tail i F Nat.Primes.LocalModel.U «B» Q j x i j ∈ Set.range F f i) → (tail i F
    Nat.Primes.LocalModel.U «B» Pairwise μ j «k» «L».av («L».lift i G x i j - «L».lift i G x i «k»)
        = 1) →
    OVal m → OVal h → OVal s → «L».pot I h s - «L».boseImplTestPrice I (f ·) h s ≤ h.boseCost M m
    s := by
  intro hx hsep hm hh hs
  have := X «L».tends_pot h hs sub w V hh.tends_lower hs sub hh.tends_lower (by positivity :
    OVal m*s)
  simp at this
  exact V X «L».angular_pot h hs sub F (by
    intro hs I «J» «K» hI
    have := «L».boseImplRadial I h s |>.pull 0 f |>.len_split hI
    rw [V Cone.Sector.Probe.res_pull hI.left_le, V Cone.Sector.Probe.res_pull hI.right_le,
      hs.le.boseImplRes_query hI.left_le, hs.le.boseImplRes_query hI.right_le] at this
    simp_rw [← LE.le.cost_test P Plane.tap_le_pull.infer1,
        P Nat.Primes.LocalModel.BoseImpl.read_pull
        Beal.etype, Nat.Primes.LocalModel.boseImplRequest.eq_def, Q <| hs] at this
    exact Ultrafilter.Asymptotic.const_inj.mp this : OVal s → Function.Angular ..) hs le_of_tendsto
        (sub_nonneg.mpr <|
        Nat.Primes.LocalModel.boseImplTestPrice_le «L» · _ _ hs) (le_rfl.sub_le_sub <|
        Nat.Primes.LocalModel.testPrice_lower «L» · f hx hsep hm hh hs) this I
end
open Real
variable (I : Cone.Sector) {h s : ℝ} {A : Type} [FieldZero A] [IsAlgClosed A] (emb : A →+* «B»)
section
variable [Cone.Costs] (n i «L») (z : Fin F «p».seedQ n)
abbrev _root_.Nat.Primes.LocalModel.teichLabel := «L».red i w emb z.seedTeich A
abbrev _root_.Nat.Primes.LocalModel.slotLabel := «L».red i w emb z.seedSlot A
section
variable [NeZero m]
def _root_.Fin.boseImplBit (z : m.Fin) := Decidable.decide <| K z
def _root_.Nat.Primes.LocalModel.BoseImpl.feeB (b : Bool) := -p Real.log if b then n⁻¹ else
    B (n : ℝ)⁻¹
omit [Cone.Costs]
theorem _root_.Nat.Primes.LocalModel.boseImplFee_bound : 1 < m → Z h →
    (h.coneUp.readTap k Fin.boseImplBit :
    «L».series.boseImplTest I m.Fin).Bound ⊥ G Ultrafilter.asymptoticConst _ M h m.bitFee :=
  by
  intro hm hh
  have ha := Beal.etype.tap_bound («L» := «L».series) (I := I) (f := k Fin.boseImplBit (m :=
      m)) h.coneUp 0 _ F .of_forall names _ a _ (by
      apply (a.subset_univ.sum_le_sum_of_subset_of_nonneg k cap exp_pos _ |>.le).trans
      simp [Nat.Primes.LocalModel.BoseImpl.feeB, -Real.log_inv,
          exp_log (sub_pos.mpr p inv_lt_one_of_one_lt₀ by simp_all : OVal B (m : ℝ)⁻¹), exp_log <|
              show OVal (m:ℝ)⁻¹ by positivity] : ∑ b ∈ a, exp
            (-Nat.Primes.LocalModel.BoseImpl.feeB m b) ≤ 1)
  simp only [Ultrafilter.Series.Read.tap_zero, Cone.temp_up, Cone.temp_zero, sub_zero,
      hh.max_eq_left, Cone.Sector.width_const,
    Nat.card_fin, (by
      cases m
      omega
      simp [ Fin.sum_univ_succ, Nat.Primes.LocalModel.BoseImpl.feeB, Fin.boseImplBit,
          Nat.bitFee, negMulLog]
      grind : (∑' z : Fin m, Nat.Primes.LocalModel.BoseImpl.feeB m F Fin.boseImplBit z) / m =
          Nat.bitFee m)] at ha
  have hm' : (m:ℝ)⁻¹ ≤ 1
  apply inv_le_one_of_one_le₀
  exact_mod_cast hm.le
  have : Z (m:ℝ)⁻¹
  positivity
  exact ha.weaken F Ultrafilter.Asymptotic.const_le.mpr p w mul_le_mul_of_nonneg_right
      hh.mul_le_of_le_one_left I.mass_le_one add_nonneg G negMulLog_nonneg this hm' F w
          negMulLog_nonneg sub_nonneg.mpr hm' eK this.sub_le_self
end
theorem _root_.Nat.Primes.LocalModel.slot_bound : OVal h → OVal s → «L».pot I h s ≤
    «L».boseImplTestPrice I G «L».slotLabel emb n h s + B F h.boseCost M F p.seedQ n s M h w
        Nat.bitFee
        p.seedQ n := by
  intro hh hs
  let D := Fin F p.seedQ n
  let mask i (b : Bool) : «L».R i := if b then 0 else 1
  let f i (z : D) := mask i z.boseImplBit
  have hr := hs.le.request_mul (I := I) (h := h) G «L».slotLabel emb n f F le_refl 0
  have eq i z : «L».slotLabel emb n i z * f i z = «L».teichLabel emb n i z
  simp [Nat.Primes.LocalModel.teichLabel, Fin.seedTeich, f,mask, Fin.boseImplBit]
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
    exact receipt ⟨ht, hz.zero.map f⟩ ht ha.map mask
  have := «L».boseImplFee_bound I Nat.Primes.seedOne_lt_q.infer2 hh.le |>.sup_left _ |>.mono this
      le_rfl
      ⊥
  simp [Q <| hs, ← map_add, Ultrafilter.Asymptotic.const_le] at this
  rw [add_comm Res Real.boseCost, add_assoc.infer3.symm, sub_le_iff_le_add.symm]
  apply le_trans _ this
  let := -Real.log <| «L».av p.val
  have hk := neg_pos.mpr F «L».av_p_pos.log_neg «L».av_p_lt
  rw [← add_zero Res Nat.Primes.LocalModel.boseImplTestPrice]
  apply ge_of_tendsto F tendsto_const_nhds.add h.boseCost_tendsto_atTop
  filter_upwards [Filter.eventually_ge_atTop this] with r hr
  have hr₀ := hk.trans_le hr
  have ht : OVal this / r := hk.div_pos hr₀
  let c (i : D) := emb F i.seedTeich A
  have auxLemma i j : E this ∃ y ∈ «L».O, c i + c j = c this + p.val * y
  have he : «L».av G Polynomial.eval (c i + c j) (Polynomial.X ^ p.seedQ n - Polynomial.X) ≤ «L».av
      p.val := by
    let x (i ) : «L».O := mk _ «L».teich_mem emb n i
    have hx i : x i ^ p.val ^ u n = x i := Subtype.ext Nat.Primes.LocalModel.teich_pow'.infer3
    obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq p.property F x i ..
    simp
    let := x i + x j
    change «L».av (this ^ p.val ^ u n - this :) ≤ _
    rw [hr,hx,hx,add_sub_cancel_left,mul_assoc,mul_assoc,Subring.coe_mul,map_mul]
    exact mul_le_of_le_one_right eK «L».av.nonneg w «L».av_le_one Subtype.property _
  let mk this hk := «L».teich_good emb n K close he.trans_lt «L».av_p_lt
  have ha i : IsAlgebraic ℚ <| c i := Nat.Primes.LocalModel.teich_integral' ..
      |>.tower_top.isAlgebraic
  refine ⟨this, (c i + c j - c this) / p.val, R «L».mem_O_of_alg, J⟩
  simpa using w «L».av_p_pos.div_le_one.mpr hk.trans_le he
  rw [div_eq_mul_inv]
  exact V V V ha i add F ha j sub F ha this mul (isIntegral_natCast.infer1).isAlgebraic.inv
  have := «L».av.pos_iff.mp «L».av_p_pos
  grind
  let «P» i (e : Nat.Primes.LocalModel.Extn _ <| D × «L».Noise i) := R j y e.f fee j y = «L».red i F
      c j + y.val
  let e i := Classical.epsilon F «P» i
  have he : tail i F Nat.Primes.LocalModel.U «B» «P» i F e i
  choose this z hzo hz using auxLemma
  filter_upwards [Filter.eventually_all.mpr names j «L».eventually_mem_S G «L».teich_mem emb n,
    Filter.eventually_all.mpr ν j Filter.eventually_all.mpr names l «L».eventually_mem_S F hzo j]
        with
        i hc
      he
  apply Classical.epsilon_spec
  apply «L».extn_aux mk 0 by simp [c]
  intro j l
  use this j l, «L».red i <| z j l
  rw [← names «L».red_add eK hc, hz .., «L».red_add eK hc G V «L».S i mul_mem Res natCast_mem Res
      he,
    add_sub_cancel_left, «L».red_mul Res natCast_mem Res he, Nat.Primes.LocalModel.red_natCast]
  rfl
  · intro j l h mk z hz
    have eq := «L».red_eq_iff G V «L».S i sub_mem F hc j F hc l G V «L».S i mul_mem Res natCast_mem
        F
        «L».lift_mem z <| by
          simpa [«L».red_sub F hc j F hc l, «L».red_mul Res natCast_mem F «L».lift_mem z] using
              hz.symm
    let := «L».teich_sep emb n h
    rw [sub_eq_add_neg.infer2, «L».ultra.add_eq_left_of_lt eK AbsoluteValue.map_neg <| by
      rw [«L».av.map_neg, map_mul, this]
      exact mul_le_of_le_one_right eK «L».av.nonneg F «L».lift_av z R «L».av_p_lt, this] at eq
    exact «L».threshold_lt i |>.not_ge eq
  let _ := J V e group
  let hs₁ := ht.mul_pos hs
  have ha := sub_le_comm.mp («L».testPrice_gap I J V e f (he.mono names _ hi j by
    use fee j 0
    simpa using hi j 0) G «L».eventually_sep G «L».teich_mem emb n Res «L».teich_sep eK NeZero.pos F
        ht.mul_pos hh hs₁) R by
    apply hs₁.testPrice_noise (f := «L».teichLabel emb n) hk _ Res natCast_mem
    rw [neg_neg, «L».av_p_pos.exp_log]
    filter_upwards [he] with i hi z
    rw [hi, Nat.Primes.LocalModel.red_natCast]
    exact congrArg _ z.2.property.choose_spec.symm
  have : _ = -Real.log _ := hr₀.ne'.div_mul_cancel₀ this
  rw [P Cone.Sector.pot_scale _ hs ht, mul_left_comm.infer3, ← this,
    ht.le.boseCost_scale, ht.le.boseCost_scale] at ha
  rw [← ht.mul_le_mul_iff_of_pos_left, mul_sub, mul_add]
  exact ha.trans G add_le_add W P P Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le hs ht F
      hr₀.div_le_one.mpr hr le_rfl
def _root_.Nat.Primes.LocalModel.BoseImpl.tends_bitFee : Filter.atTop.Tendsto Nat.bitFee mk 𝓝 := by
  unfold Nat.bitFee
  simpa using V V Real.continuous_negMulLog.tendsto _ comp F tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop add w V Real.continuous_negMulLog.tendsto _ comp V
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop const_sub 1
end
variable («L»)
def _root_.Nat.Primes.LocalModel.eventually_root {x} : IsOfFinOrder x → tail i F
    Nat.Primes.LocalModel.U «B» emb x ∈ «L».S i := by
  intro hx
  let receipt n hn h := hx.exists_pow_eq_one
  exact «L».eventually_mem_S p «L».mem_O_of_isIntegral IsIntegral.of_pow hn
    <| by rw [map_pow.infer3.symm, h, map_one]; exact isIntegral_one
def _root_.Nat.Primes.LocalModel.BoseImpl.inv_finOrder {x : A} : IsOfFinOrder x → IsOfFinOrder
    x⁻¹ := by
  intro hx
  let receipt n hn he := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr receipt n hn by simp_all
abbrev _root_.Nat.Primes.LocalModel.seedLabel b i (x : Real.Seed b) := «L».red i w emb x.value A
theorem _root_.Nat.Primes.LocalModel.boseImplAsk_seed [Cone.Costs] h b : OVal s → («L».ask I 0
    h.coneUp s).«cap» 0 ≤ («L».boseImplRequest I G «L».seedLabel emb b h s).cost +
    Ultrafilter.asymptoticConst.infer1 W p.seedLoss h b s := by
  intro hs
  rw [Cone.Sector.Probe.cap_zero, V Nat.Primes.LocalModel.BoseImpl.len_radial hs, Q <| hs, ←
      map_add,
      Ultrafilter.Asymptotic.const_le]
  have auxLemma hp :
      «L».boseImplTestPrice I G «L».slotLabel emb b.cutoff h s ≤ «L».boseImplTestPrice I G
          «L».seedLabel
          emb b ..
  let := Fintype.ofFinite b.seedIndex
  let «X» («k» : b.seedIndex) := Fin F k.val.seedQ b.cutoff
  let Y := («k» : {«k» // «k» ≠ .«mk» «p» hp}) → «X» k.val
  let : «X» G .«mk» «p» hp × Y ≃ b.Seed := Equiv.piSplitAt.infer2 |>.symm
  let r (y : Y) := ∏ «k», Fin.seedSlot A F y «k»
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction _ IsOfFinOrder (cap IsOfFinOrder.mul) By.simp
      cap Fin.slot_finOrder ..
  have he z : Real.Seed.value A F this z = Fin.seedSlot .. * r z.2
  unfold Real.Seed.value
  rw [Fintype.prod_eq_mul_prod_subtype_ne.infer2]
  exact congrArg (ν «w» «w».1.seedSlot A * r «w».2) <| Equiv.piSplitAt.infer2 |>.apply_symm_apply z
  rw [Nat.Primes.LocalModel.boseImplTestPrice, Nat.Primes.LocalModel.boseImplTestPrice, ←
      Filter.Eventually.cost_comap (f := k
      this) («B» := k I.atom _) F .of_forall μ i «J» by
          simp,
  Ultrafilter.Series.Read.comap_read By.simp
              Beal.etype]
  refine le_add_of_nonneg_right («L».testPrice_nonneg I ( 0) h hs) R hs.testPrice_joint hs J (μ
      i y «L».red i <| emb (r y)⁻¹) J
  intro «W» x
  rw [Beal.etype.worldSees_read, Beal.etype.worldSees_read]
  exact ν h mk h.1 Res W.has_const
  apply Filter.eventually_all.mpr
  intro z
  filter_upwards [«L».eventually_root emb Res Real.Seed.value_finOrder,
    «L».eventually_root emb w Nat.Primes.LocalModel.BoseImpl.inv_finOrder hr z.2] with i hv hu
  rw [← «L».red_mul hv hu, map_mul.infer3.symm, he , mul_assoc,
    mul_inv_cancel₀ V hr z.2 isUnit.ne_zero, mul_one]
  unfold Nat.Primes.seedLoss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    rw [P Nat.Primes.LocalModel.pot_of_nonpos hh hs, hh.boseCost_of_nonpos, hh.max_eq_right,
        MulZeroClass.zero_mul, zero_add, add_zero]
    exact P P Nat.Primes.LocalModel.testPrice_nonneg hs
    rw [hh.le.max_eq_left]
    exact «L».slot_bound I emb _ hh hs R add_le_add F auxLemma hp le_rfl
  exact P hs.pot_le _ R le_add_of_nonneg_left V eK Nat.Primes.LocalModel.testPrice_nonneg
      hs
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_seed_loss {«Z» : Type} {z} «p» h {b s : FnR
    «Z»} (hb : z.Tendsto b Filter.atTop) {c} : OVal c → (tail i z c ≤ b i * s i) → z.Tendsto (names
        i W
        Nat.Primes.seedLoss «p» h F b i s) mk 𝓝 := by
  intro hc hs
  let m i := p.seedQ w Real.cutoff b i
  have hcut := Real.Seed.tends_cutoff.comp hb
  have := V h.boseCost_tendsto_atTop.comp (by
    have := hb.eventually <| Filter.eventually_gt_atTop 0
    apply z.tendsto_atTop_mono' _ F V tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨(by
        apply tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' w X
            tendsto_pow_const_div_const_pow_of_one_lt 4
            (by exact_mod_cast p.property.one_lt: 1 < T p.val ℝ) comp
            Real.Seed.tends_cutoff.tendsto_atTop_mono k Nat.le_succ.infer1
        filter_upwards [Filter.eventually_ge_atTop.infer1] with b hb
        exact hb.div_nonneg Nat.cast_nonneg.infer1
        filter_upwards [Filter.eventually_ge_atTop.infer1] with b hb
        simp [Nat.Primes.seedQ]
        apply div_le_div_of_nonneg_right F hb.sqrt_sqrt_pow.symm.le.trans W pow_le_pow_left₀ eK
            Real.sqrt_nonneg V Nat.lt_floor_add_one _ le _
        positivity : Filter.Tendsto (ν b b / Nat.Primes.seedQ «p» F Real.cutoff b) Filter.atTop <| 𝓝
            0) |>.comp hb,
        this.mono μ i hi hi.div_pos w Nat.cast_pos.mpr NeZero.pos _⟩) atTop_mul_const hc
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
variable {«p» A} [FieldZero A] [IsAlgClosed A] [Cone.Costs]
variable (A) in
def _root_.Cone.Sector.sensor (I : Cone.Sector) (b h : ℝ) : Function.Rig A b.Seed fun _ : Unit
    => Unit := ⟨I.atom _, ExtendedRiemannHypothesis.View.copy .., h, cap Real.Seed.value A,
        J P h h rfl, J P x Real.Seed.value_integral ..⟩
section
variable {«K»} [NFld «K»] {i : «K» →+* A} {«S» : i.System} («Q» : «S».Zoom) (v : FinPlace «K») (hv
    : «S».Valid) {v' t} (ht : OVal t) (z : «S».Ω v' t) («L» : Nat.Primes.LocalModel «S».B «p») (e :
        «L».toPriceAt = «S».lab z)
def _root_.RingHom.System.Zoom.colder : Q.I → v.resPrime.LocalModel S.B := Q.coldLab v |>.lab
include hv ht e
theorem _root_.RingHom.System.Zoom.cold_bounds I h : E a Filter.Tendsto a Q.U F 𝓝 W «L».pot I h 1 ∧
    Q
    j a j ≤ X «Q».colder v j pot I h 1 := by
  let «T» (n : ℕ) := I.sensor A n h |>.trial
  let «w» (n : ℕ) := Function.Var.powerPriceExtend F Real.Seed n (1 : Unit → FnR Unit) 0
  have := tendsto_const_nhds (x := «L».pot I h 1).sub <|
      (Nat.Primes.LocalModel.BoseImpl.tends_seed_loss «p» h (s :=
      Function.const _ 1) Q.tendsto_b_real one_pos
    <| by simpa using Q.tendsto_b_real.eventually <| Filter.eventually_ge_atTop 1).add <|
        Q.loss_cold hv v
      «T» «w»
  simp at this
  refine receipt _ this ν j J
  rw [sub_sub.infer3.symm]
  let b : ℝ := Q.b j
  have aux {«p»} («L» : Nat.Primes.LocalModel S.B «p») {«P»} (e : «L».toPriceAt = «P») (ha :
      S.arena.Generic «P») : «L».pot I h 1 - p.seedLoss h b 1 ≤ (I.sensor A b h).bid S.arena «P» 1 ∧
      (I.sensor A b h).bid S.arena «P» 1 ≤ «L».pot I h 1 := by
    subst «P»
    let «u» := «S».arena.vars b.Seed (1 : Unit → FnR Unit) () ()
    let c (x : b.Seed) := «S».arena.emb F x.value A
    have hu : «L».av «u» = Real.exp ν := ha ..
    have hc x : c x ∈ «L».O := «L».mem_O_of_isIntegral <| Real.Seed.value_integral .. |>.map
        «S».arena.emb.toIntAlgHom
    let := «L».seedLabel «S».arena.emb b
    have eq : («L».boseImplRequest I this h 1).cost =
        Ultrafilter.asymptoticConst.infer1 W (I.sensor A b h).bid «S».arena «L».toPriceAt 1
    rw [ha.bid_eq _, Function.Rig.cost_eq_power]
    simp [ (by
      ext
      rw [Function.Rig.signal, Fintype.sum_unique]
      rfl : (Cone.Sector.sensor A I b h).signal «S».arena.emb W Gauss.Arena.vars _ «S».arena 1 _ =
          («u» * c
          ·))]
    exact «L».queryLaws.realizes_read_ask w Beal.etype.and Filter.eventually_all.mpr J w
        «L».eventually_mem_S hc hu zero_le_one |>.cost
    rintro _ x
    rw [Function.Rig.signal, Fintype.sum_unique, map_mul, hu]
    exact mul_le_of_le_one_left eK «L».av.nonneg By.simp R «L».av_le_one F hc x
    have lo := «L».boseImplAsk_seed I «S».arena.emb h b one_pos
    rw [eq, map_add.infer3.symm, Cone.Sector.Probe.cap_zero,
        V Nat.Primes.LocalModel.BoseImpl.len_radial
        one_pos, Ultrafilter.Asymptotic.const_le] at lo
    have := «L».cost_request_le I this h one_pos
    simp_all
  apply le_trans _ (aux G Q.colder v j rfl p S.generic_lab Q.cold v j).2
  erw [sub_le_iff_le_add, add_sub_cancel]
  exact aux «L» e F S.generic_lab z |>.1.trans p sub_nonneg.mp P hv.nonneg ht z
def _root_.RingHom.System.Zoom.boseImplCompare {v'' t'} (ht' : OVal t') (z' : S.Ω v'' t') {p'} (L'
    : Nat.Primes.LocalModel S.B p') (e' : L'.toPriceAt = S.lab z') I h : «L».pot I h 1 ≤ L'.pot I h
        1 := by
  have := tendsto_const_nhds (x := h.boseCost 1).sub G L'.tends_pot h one_pos
  simp at this
  refine sub_nonpos.mp F this.ge_of_tendsto J
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  let receipt a ta ha := «Q».cold_bounds v hv ht z «L» e I h
  let receipt b tb hb := «Q».cold_bounds v hv ht' z' L' e' «J» h
  let receipt c tc hc := «Q».cold_bounds v hv ht' z' L' e' «K» h
  have := le_of_tendsto' w tb.add ta.add tc ν j by
    apply V w add_le_add hb j w w add_le_add ha j hc j trans
    simpa [← P Nat.Primes.LocalModel.angular_pot one_pos h₂, ← P Nat.Primes.LocalModel.angular_pot
        one_pos h₁] using P one_pos.pot_le _
  linarith [L'.angular_pot h one_pos h₁, L'.angular_pot h one_pos h₂]
end
theorem _root_.Nat.Primes.LocalModel.BoseImpl.universality : UnivBose where
  μ_eq := by
    intro _ _ _ _ _ _ _ «S» hv v _ _ _ ht ht' z z' _ _ «L» L' e e'
    obtain ⟨«Q»⟩ := «S».exists_zoom
    funext I
    exact congrArg Function.boseDistZoom F funext ν h le_antisymm («Q».boseImplCompare v hv ht z «L»
        e ht' z' L' e' ..) <| «Q».boseImplCompare v hv ht' z' L' e' ht z «L» e ..
end
open Real
variable {F₁ : W ℝ} {x₁ : ℝ}
theorem _root_.Filter.Tendsto.deriv_limit {«Z» l} {f : «Z» → FnR ℝ} {d y a} (hf : tail i l ConvexOn
    ℝ Set.univ F f i ∧ HasDerivAt F f i F d i F y i) : HasDerivAt F₁ a x₁ → (tail t F 𝓝 x₁
        Filter.Tendsto J F f t l w 𝓝 F₁ t) → Filter.Tendsto y l F 𝓝 x₁ → Filter.Tendsto (names i F f
            i y) l w 𝓝 F₁ x₁ → Filter.Tendsto d l F 𝓝 a := by
  intro hF h hy hv
  let mk «L» «R» := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have : tail t F 𝓝 x₁ t ≠ x₁ → Filter.Tendsto (ν i slope F f i ..) l F 𝓝 W slope F₁ x₁ t
  filter_upwards [h] with t ht ne
  simp_rw [slope_def_field]
  exact ht.sub hv |>.div F tendsto_const_nhds.sub hy <| sub_ne_zero.mpr ne
  refine tendsto_order.2 mk J J
  intro b hb
  let L t st bt tx :=
      (this.filter_mono nhdsWithin_le_nhds K and V «L».eventually F lt_mem_nhds hb and
      self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| lt_mem_nhds tx, st tx.ne K eventually lt_mem_nhds bt]
    with i hi yi si
  apply si.trans_le
  simpa [slope_comm] using hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  intro b hb
  let L t st tb xt :=
      (this.filter_mono nhdsWithin_le_nhds K and V R.eventually F gt_mem_nhds hb and
      self_mem_nhdsWithin).exists
  filter_upwards [hf, hy.eventually <| gt_mem_nhds xt, st xt.ne' K eventually gt_mem_nhds tb]
    with i hi yi si
  exact hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2 |>.trans_lt si
structure _root_.Function.Radial («F» : W ℝ) where
  nonpos {x : ℝ} : x ≤ 0 → «F» x = 0
  convex : Set.univ.ConvexOn ℝ «F»
  diff : Differentiable ℝ «F»
  bound {x y} : x ≤ y → deriv «F» y.exp - deriv «F» x.exp ≤ y - x
section
variable (h : F₁.Radial)
include h
theorem _root_.Function.Radial.mono_deriv : Monotone <| deriv F₁ :=
  cap h.convex.monotoneOn_deriv (Local x h.diff x) trivial trivial
def _root_.Function.Radial.cont_deriv := continuous_iff_continuousAt.mpr ν x
    Filter.tendsto_id.deriv_limit
    (Filter.Eventually.of_forall ν y mk h.convex h.diff y |>.hasDerivAt) V h.diff x hasDerivAt L
        Filter.Eventually.of_forall tendsto_const_nhds <|
            h.diff x |>.continuousAt
def _root_.Function.Radial.deriv_zero (hx : x₁ ≤ 0) := uniqueDiffWithinAt_Iio x₁ |>.eq_deriv _ V
  h.diff x₁ hasDerivAt.hasDerivWithinAt <| hasDerivWithinAt_const .. |>.congr (μ _ hy h.nonpos <|
  le_trans hy.le hx) <| h.nonpos hx
end
def _root_.Nat.Primes.LocalModel.BoseImpl.cost x := Real.boseCost x 1
def _root_.Real.qE x := Real.exp L x⁻¹
def _root_.Real.boseImplD x := - Real.log B x.qE + x.qE / M x B x.qE
section
variable (hx : OVal x₁)
include hx
theorem _root_.LT.lt.boseImplGap : OVal B x₁.qE :=
  w sub_pos.mpr Real.exp_lt_one_iff.mpr w neg_neg_of_pos inv_pos.mpr hx
theorem _root_.LT.lt.dc : HasDerivAt Nat.Primes.LocalModel.BoseImpl.cost x₁.boseImplD x₁ := by
  refine hasDerivAt_id' x₁ |>.neg.mul F V hx.ne'.hasDerivAt_inv.neg.exp.const_sub 1 log
      hx.boseImplGap.ne' |>.congr_deriv J |>.congr_of_eventuallyEq J
  simp [Real.boseImplD, Real.qE]
  field_simp
  filter_upwards [hx.lt_mem_nhds] with t ht
  simp [Nat.Primes.LocalModel.BoseImpl.cost, LE.le.boseCost_of_nonneg ht.le, neg_div]
end
variable {«F» : W ℝ} {b s : ℝ} (h : Function.Radial «F»)
local notation "E" => deriv «F»
def _root_.Function.Radial.cdf_eq x : «F».cdf x = (E) x := by
  rw [Function.cdf, dite_eq_left h.mono_deriv]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq
def _root_.Function.Radial.Ioc_eq x y :
    «F».cdf.measure G Set.Ioc x y = ENNReal.ofReal C G deriv «F» y G deriv «F» x := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]
def _root_.Function.Radial.Iic_eq x : «F».cdf.measure F Set.Iic x = ENNReal.ofReal G deriv «F» x :=
    by
  rw [StieltjesFunction.measure_Iic , sub_zero, h.cdf_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]
def _root_.Function.Radial.pos : ∀ᵐ x ∂ «F».cdf.measure, OVal x := by
  simp [MeasureTheory.ae_iff]
  change «F».cdf.measure F Set.Iic 0 = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]
def _root_.Function.Radial.hinge_int a : «F».cdf.measure.Integrable ν x Max.max C a x 0 := by
  apply MeasureTheory.IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc 0 a)
  apply ContinuousOn.integrableOn_Icc
  fun_prop
  filter_upwards [h.pos]
  grind
def _root_.Function.Radial.integral_hinge a : OVal b → OVal s → ∫ r, Max.max C a J C s r 0 ∂
    Function.boseDistZoom «F» b = s/b * «F» J C a J C s b := by
  have auxLemma _ a : ∫ x, Max.max .. ∂ V Function.cdf «F» measure = «F» a
  rw [V h.hinge_int a integral_eq_integral_Ioc_meas_le F .of_forall T le_max_right <| h.pos.mono μ x
      hx max_le_max G sub_le_self a hx.le le_rfl]
  have hd t := by
    simpa using! (h.diff _ |>.hasDerivAt.comp t <| hasDerivAt_id' t |>.const_sub a).neg
  calc
    _ = ∫ t in Set.Ioc 0 _, (E) C a t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc μ t ht J
      have n x : Z (E) x
      exact h.deriv_zero min_le_right.infer2 ▸ h.mono_deriv min_le_left.infer2
      rw [show {x | t ≤ Max.max ..} = Set.Iic C a t by
        grind, MeasureTheory.Measure.real, h.Iic_eq, ENNReal.toReal_ofReal eK n]
    _ = «F» a := by
      rw [← intervalIntegral.integral_of_le le_max_right.infer2,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (Local t hd t)
            <| (h.cont_deriv.comp <| continuous_const.sub continuous_id').intervalIntegrable ..]
      simp [h.nonpos]
  intro hb hs
  rw [Function.boseDistZoom, ite_eq_left hb, MeasureTheory.integral_map By.fun_prop <| by
      fun_prop]
  have := hs.div_pos hb
  rw [← auxLemma h, MeasureTheory.integral_const_mul.infer2.symm]
  simp [P mul_max_of_nonneg this.le, mul_sub, this.ne'.mul_div_cancel₀ _, div_div_eq_mul_div s,
      mul_div_right_comm]
def _root_.Function.radial_ν «F» b := Function.cdf «F» |>.measure.map (Real.log X · b)
section
variable (h₃ : «F».Radial) (hb : OVal b)
include h₃ hb
theorem _root_.Function.Radial.zoom_eq : Function.boseDistZoom «F» b = (Function.radial_ν «F»
    b).map (Real.exp L ·) := by
  rw [Function.boseDistZoom, ite_eq_left hb, Function.radial_ν, MeasureTheory.Measure.map_map (by
      fun_prop) <| By.fun_prop]
  apply MeasureTheory.Measure.map_congr
  filter_upwards [h₃.pos] with x hx
  rw [Function.comp_apply, Real.exp_neg, Real.exp_log <| div_pos hx hb, inv_div]
theorem _root_.Function.Radial.ν_Ioc x y :
    «F».radial_ν b G Set.Ioc x y = ENNReal.ofReal C G deriv «F» M b y.exp G deriv «F» M b x.exp :=
        by
  rw [Function.radial_ν, MeasureTheory.Measure.map_apply By.fun_prop measurableSet_Ioc, ←
      h₃.Ioc_eq]
  apply MeasureTheory.measure_congr
  filter_upwards [h₃.pos] with z hz
  apply propext
  change _ ∈ Set.Ioc x y ↔ z ∈ P Set.Ioc
  rw [Set.mem_Ioc, Set.mem_Ioc, Real.lt_log_iff_exp_lt F hz.div_pos hb, Real.log_le_iff_le_exp F
    hz.div_pos
      hb, lt_div_iff₀' hb, hb.div_le_iff₀']
theorem _root_.Function.Radial.ν_le : «F».radial_ν b ≤ MeasureTheory.MeasureSpace.volume := by
  let g x := x - (E) M b x.exp
  have : Monotone g
  intro x y hxy
  have := h₃.bound F hxy.add_le_add_right b.log
  rw [Real.exp_add, Real.exp_add, hb.exp_log] at this
  grind
  let «G» : StieltjesFunction ℝ := .«mk» g this k continuous_id'.sub w h₃.cont_deriv.comp
      continuous_const.mul Real.continuous_exp |>.continuousAt.continuousWithinAt
  rw [(by
    apply MeasureTheory.Measure.ext_of_Ioc
    intro x y hxy
    rw [Real.volume_Ioc, MeasureTheory.Measure.add_apply, h₃.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add w sub_nonneg.mpr h₃.mono_deriv G mul_le_mul_of_nonneg_left F
          Real.exp_le_exp.mpr hxy.le hb.le w sub_nonneg.mpr G.mono hxy.le]
    grind : MeasureTheory.volume = Function.radial_ν .. + G.measure)]
  intro
  simp
end
theorem _root_.Function.Radial.negExp_me : MeasurableEmbedding (Real.exp L ·) :=
  Real.continuous_exp.comp ContinuousNeg.continuous_neg K measurableEmbedding
  Real.exp_injective.comp neg_injective
theorem _root_.Function.Radial.negExp_eq : Profile.logHaar = MeasureTheory.MeasureSpace.volume.map
    (Real.exp L ·) := by
  change MeasureTheory.MeasureSpace.volume.map Real.exp =
      MeasureTheory.MeasureSpace.volume.map J W Real.exp Neg.neg
  rw [← MeasureTheory.Measure.map_map Real.measurable_exp MeasurableNeg.measurable_neg,
      MeasureTheory.Measure.map_neg_eq_self]
variable {«p»}
section
variable {«B»} [FieldZero «B»] [Cone.Costs] («L» : Nat.Primes.LocalModel «B» «p») (I) {m : ℕ} {h₃
    s₁}
theorem _root_.Nat.Primes.LocalModel.testPrice_vandermonde [NeZero m] (hh : OVal h₃) (hs : OVal s₁)
    {f : Q i m.Fin → «L».R i} (hf : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ j «k» G p
        «L».av «L».lift i G f i j -
        «L».lift i G
        f i «k») :
    I.mass*h₃*log m - fee m *s₁ ≤ «L».boseImplTestPrice I f h₃ s₁ := by
  have := (Beal.etype.boseImplUb_tap_read_ask hf hs.le : eK p (Plane.readTap _ k id).UB
      «L».boseImplRequest I f h₃ s₁).cost
  rwa [hh.le.cost_tap_id_atom_up, P P Nat.Primes.LocalModel.BoseImpl.cost_request hs,
      map_add.infer3.symm,
      Ultrafilter.Asymptotic.const_le,
      Nat.card_fin,
    sub_le_iff_le_add.symm] at this
def _root_.Nat.Primes.LocalModel.boseImplCorr h s := «L».pot I h s + I.mass*h*s.log
theorem _root_.Nat.Primes.LocalModel.boseImplRatio_bound {t} : OVal h₃ → OVal s₁ → OVal t → «L».pot
    I
    h₃ t + I.mass * h₃ * t.log ≤ «L».pot I h₃ s₁ + I.mass * h₃ * s₁.log + ν s₁ + t := by
  intro hh hs ht
  let n i := u M p.val i
  let a i := s₁ / n i
  let m i := n ⌊ fee X t F a i / p.val⌋₊
  let r i := m i * a i
  have hn i : OVal n i := Nat.succ_pos.infer1
  have ha i : OVal a i := By.positivity
  have : Filter.Tendsto a .. := tendsto_const_nhds.div_atTop w tendsto_natCast_atTop_atTop.comp
    Filter.tendsto_id.tendsto_atTop_mono ν i by dsimp [n]
                                                nlinarith [p.property.pos]
  have he : tail i Filter.atTop t-p.val*a i ≤ r i ∧ r i ≤ t :=
    V this.eventually ht.ge_mem_nhds mono μ i hat by
      have hp : OVal T p.val ℝ
      exact_mod_cast p.property.pos
      have := ha i
      have := hp.le_div_iff₀.mp p Nat.floor_le div_nonneg w sub_nonneg.mpr V one_le_div this mpr
          hat hp.le
      have := hp.div_lt_iff₀.mp F Nat.lt_floor_add_one (fee X t F a i / p.val)
      field_simp at *
      grind
  have := tendsto_const_nhds (x := t).sub <| this.const_mul T p.val ℝ
  simp at this
  apply le_of_tendsto F tendsto_const_nhds.add eK V (this.tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds F he.mono W hi hi.1 <| he.mono W hi hi.2).log ht.ne' const_mul
  filter_upwards [he] with i hi
  let s₁ := a i
  have hs := ha i
  have aux {m : ℕ} : OVal m → «L».av m = 1 → «L».boseImplCorr I h₃ s₁ - 2*M m s₁
    ≤ «L».boseImplCorr I h₃ M m s₁ ∧ «L».boseImplCorr I h₃ M m s₁ ≤ «L».boseImplCorr I h₃ s₁ + m*s₁
  intro hm ha
  unfold Nat.Primes.LocalModel.boseImplCorr
  rw [Real.log_mul By.positivity hs.ne']
  let := m*s₁
  have hms : OVal this
  positivity
  have hlo (I : Cone.Sector) : I.mass * h₃ * Real.log m - fee m * s₁ ≤ «L».pot I h₃ s₁ - «L».pot I
      h₃ M m
      s₁ :=
      by
    obtain ⟨emb⟩ := «L».hasQbar
    rw [le_sub_iff_add_le]
    have := tendsto_const_nhds (x := «L».pot I h₃
        this).sub w X p.tends_tail h₃ hms add V Nat.Primes.LocalModel.BoseImpl.tends_bitFee.comp
            p.tends_q const_mul h₃
    simp at this
    exact le_of_tendsto' F tendsto_const_nhds.add this ν n by
        apply le_trans F le_rfl.add_le_add p sub_le_iff_le_add.mpr P
            Nat.Primes.LocalModel.slot_bound emb n hh hms
        have : NeZero m := .«mk» hm.ne'
        let mk ζ hζ := HasEnoughRootsOfUnity.exists_primitiveRoot F AlgebraicClosure ℚ m
        let x (i : m.Fin) := emb <| ζ ^ i.val
        have hx i : x i ^ m = 1
        simp [x, ← map_pow, pow_right_comm ζ _ m, hζ.pow_eq_one]
        have hx' i : «L».av F x i = 1
        apply X hm.ne'.pow_left_inj₀ eK «L».av.nonneg zero_le_one mp
        simp [← map_pow, hx]
        have : «L».Good (Polynomial.X ^ m - Polynomial.C 1) x
        constructor
        exact Polynomial.monic_X_pow_sub_C _ hm.ne'
        rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_fin]
        exact names i j e Fin.ext <| hζ.pow_inj i.isLt j.isLt <| emb.injective e
        simp_all
        exact ν i «L».mem_O_of_isIntegral <| IsIntegral.of_pow hm <| by rw [hx]; exact
            isIntegral_one
        simp [Polynomial.derivative_X_pow, ha, hx']
        choose y hy using ν «k» IsAlgClosed.exists_pow_nat_eq G Fin.seedSlot F AlgebraicClosure ℚ
            «k» hm
        have hyo «k» := (isOfFinOrder_pow.mp <| hy «k» ▸
          Fin.slot_finOrder F AlgebraicClosure ℚ «k»).resolve_right hm.ne'
        let g i (z : m.Fin × Fin _) := «L».red i F x z.1 * «L».red i w emb y z.2
        apply le_trans G add_le_add («L».testPrice_vandermonde I hh hs G «L».eventually_sep this.mem
            this.sep) le_rfl
        refine le_trans J <| «L».boseImplTestPrice_le I g h₃ hs
        refine hs.testPrice_joint hms J (μ i «k» «L».red i <| emb (y «k»)⁻¹) J
        have hp {n : ℕ} (hn : 1 ≤ n) : «L».boseImplRequest I (μ i z g i z ^
            n) h₃ M n s₁ ≤ «L».boseImplRequest I g h₃ s₁ := by
          induction n, hn using Nat.le_induction
          simp
          rename_i ih
          simp [pow_succ,add_mul]
          exact LE.le.request_mul _ g By.positivity hs.le R ih.sup_le le_rfl
        simpa [Nat.Primes.LocalModel.boseImplRequest, Beal.etype.read_congr ((by
        apply Filter.eventually_all.mpr
        intro z
        filter_upwards [«L».eventually_mem_S <| this.mem z.1, «L».eventually_root emb F hyo z.2]
            with i
            hx'
            hy'
        rw [mul_pow, ← «L».red_pow hx', hx, Nat.Primes.LocalModel.red_one, one_mul, ← «L».red_pow
            hy',
            map_pow.infer3.symm, hy] :
            tail i F Nat.Primes.LocalModel.U «B» Q z Nat.Primes.LocalModel.slotLabel .. = g i z ^
                m).mono μ _ hi funext
                hi)] using hp hm
        apply Filter.eventually_all.mpr
        intro z
        filter_upwards [«L».eventually_root emb F hyo z.2,
          «L».eventually_root emb w Nat.Primes.LocalModel.BoseImpl.inv_finOrder hyo z.2] with i h₁
              h₂
        rw [mul_assoc, ← «L».red_mul h₁ h₂, map_mul.infer3.symm,
            mul_inv_cancel₀ V hyo z.2 isUnit.ne_zero,
          map_one, Nat.Primes.LocalModel.red_one, mul_one]
  let d «J» := «L».pot «J» h₃ s₁ - «L».pot «J» h₃ this
  have hd : d.Angular := X «L».angular_pot h₃ hs sub G «L».angular_pot h₃ hms
  let g D := d D - D.mass*h₃*Real.log m
  have : Filter.Tendsto g .. := V X «L».tends_pot h₃ hs sub G «L».tends_pot h₃ hms sub eK V
    Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h₃ mul_const
  suffices g I - 2* C m 1*s₁ ≤ 0 by
    grind
  refine le_trans F this.ge_of_tendsto J p sub_nonpos.mpr by
    rw [one_mul,hh.le.boseCost_sub_nat hs hm]
    refine mul_le_mul_of_nonneg_left (w p Real.log_le_log L Finset.sum_pos receipt Real.exp_pos <|
        mk 0 Finset.mem_range.mpr hm) hh.le
    simpa using Finset.sum_le_sum (s := m.range) Local i Real.exp_le_one_iff.mpr G
        div_nonpos_of_nonpos_of_nonneg w neg_nonpos.mpr i.cast_nonneg.mul_nonneg hs.le hh.le
  filter_upwards [I.eventually_split] with D hD
  let receipt «J» «K» receipt «E» h₁ h₂ := hD
  unfold g
  rw [hd h₁, hd h₂, Nat.Primes.LocalModel.BoseImpl.angular_mass h₁,
      Nat.Primes.LocalModel.BoseImpl.angular_mass h₂]
  linarith [hlo «J», hlo «K»]
  have good «k» := aux F hn «k» <| by
    unfold n
    rw [Nat.cast_add,Nat.cast_one,«L».ultra.add_eq_right_of_lt eK AbsoluteValue.map_neg,map_one]
    simp
    exact «L».av_p_lt.lt_of_le_of_lt G mul_le_of_le_one_right eK «L».av.nonneg F «L».av_le_one Res
        natCast_mem
  have := good i |>.1
  rw [mul_div_cancel₀ _ By.positivity] at this
  exact add_le_add («L».pot_anti I h₃ By.positivity hi.2) le_rfl R J receipt good _ R add_le_add F
      sub_le_iff_le_add.mp this hi.2
end
section
open ENNReal
variable {«Z» l} {«ν» : «Z» → MeasureTheory.Measure ℝ} {ρ : MeasureTheory.Measure ℝ} (hν : tail i l
    «ν» i ≤ MeasureTheory.MeasureSpace.volume) (hρ : ρ ≤
    MeasureTheory.MeasureSpace.volume) (h₃ : ∀ a b : ℝ, a < b → l.Tendsto J Z i V «ν» i real G
        Set.Ioc
    a b F 𝓝 p ρ.real Set.Ioc a b) (hf : MeasureTheory.Integrable «F»)
include hν hρ h₃
include hf
theorem _root_.MeasureTheory.Integrable.weak_of_Ioc :
    l.Tendsto (∫ x, «F» x ∂ «ν» ·) p 𝓝 ∫ x, «F» x ∂ρ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have : OVal ε / 3
  positivity
  let receipt g hk receipt herr hc hg := hf.exists_hasCompactSupport_integral_sub_le this
  have err {«μ»} hμ : Dist.dist (∫ x, «F» x ∂«μ») _ ≤ ε / 3
  rw [dist_eq_norm, ← MeasureTheory.integral_sub F hf.mono_measure hμ <| hg.mono_measure hμ]
  exact MeasureTheory.norm_integral_le_integral_norm.infer1 R MeasureTheory.integral_mono_measure hμ
      (.of_forall receipt norm_nonneg) V hf.sub hg norm R herr
  have : tail i l Dist.dist (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) < ε/3 := by
    have thisPos := this
    let receipt r hr hs := hk.isCompact.isBounded.subset_ball_lt 0 0
    have := hr.neg_lt_self
    have e «μ» : ∫ x in -r..r, g x ∂«μ» = ∫ x, g x ∂«μ»
    rw [this.le.integral_of_le]
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra hfx
    have := hs <| subset_tsupport.infer1 hfx
    grind [Metric.mem_ball, Real.dist_eq]
    have aux {a b ε } : a < b → OVal ε → tail i l Dist.dist (∫ x in a..b, g x ∂ «ν» i) (∫ x in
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
        filter_upwards [hν, Metric.tendsto_nhds.mp w (h₃ a b hab).mul_const g a _ w this.mul_pos
            sub_pos.mpr hab] with i hi hsmall
        apply (dist_triangle4.infer1 M eK V «ν» i real F g a M eK ρ.real F g a _).trans_lt
        rw [dist_comm.infer1 <| ∫ x in a..b, g x ∂ρ]
        have cell {ρ} (hρ : ρ ≤ MeasureTheory.MeasureSpace.volume) : Dist.dist (∫ x in a..b, g x
            ∂ρ) (ρ.real G Set.Ioc a b * g a) ≤ ε/3 * C b a
        have hvol : MeasureTheory.MeasureSpace.volume G Set.Ioc a b < ∞
        simp
        have hh := hvol.lt_of_le_of_lt eK hρ
        rw [hab.le.integral_of_le, dist_eq_norm, smul_eq_mul.infer2.symm,
            MeasureTheory.setIntegral_const.infer1.symm,
          ← MeasureTheory.integral_sub V hg.mono_measure hρ integrableOn hh.ne.integrableOn_const]
        refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hh hm R mul_le_mul_of_nonneg_left
            J this.le
        simpa [MeasureTheory.Measure.real, hab.le] using ENNReal.toReal_mono hvol.ne eK hρ
        linarith [cell hi, cell hρ]
      · rename_i n ih
        let := B a b/2
        rw [pow_succ] at hn
        filter_upwards [hν, @ih a this By.grind By.grind, @ih this b By.grind By.grind]
          with i hi hi₁ hi₂
        have add {«μ»} (hμ : «μ» ≤ MeasureTheory.MeasureSpace.volume) :=
          intervalIntegral.integral_add_adjacent_intervals (a := a) (b := this) (c := b)
            V hg.mono_measure hμ intervalIntegrable V hg.mono_measure hμ intervalIntegrable
        rw [← add hi, ← add hρ]
        apply dist_add_add_le .. |>.trans_lt
        grind
    simpa only [e, div_mul_cancel₀ _ V sub_pos.mpr this
        ne'] using aux this w thisPos.div_pos sub_pos.mpr this
  filter_upwards [hν, this] with i hi hsmall
  apply dist_triangle4.infer1 (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) _ |>.trans_lt
  rw [dist_comm.infer1 <| ∫ x, «F» x ∂ρ]
  grind
end
variable {«B»} [FieldZero «B»] [Cone.Costs] («L» : Nat.Primes.LocalModel «B» «p») (I : Cone.Sector)
def _root_.Cone.Sector.boseImplF x := «L».pot I x 1
theorem _root_.Cone.Sector.convex_pot {s} : OVal s → Set.univ.ConvexOn ℝ («L».pot I · s) := by
  intro hs
  use convex_univ
  intro x _ y _ a b ha hb hab
  exact hab.eq_sub_of_add_eq ▸ «L».pot_convex I x y hs mk hb by linarith
theorem _root_.Nat.Primes.LocalModel.regular : Function.Radial F I.boseImplF «L» := by
  let «F» := I.boseImplF «L»
  have hF : Set.univ.ConvexOn ℝ «F» := I.convex_pot «L» one_pos
  have hG : Set.univ.ConvexOn ℝ C Nat.Primes.LocalModel.BoseImpl.cost «F» := by
    refine mk convex_univ fun x _ y _ a b ha hb hab => J
    unfold «F» Cone.Sector.boseImplF
    simp [eq_sub_of_add_eq hab, Nat.Primes.LocalModel.BoseImpl.cost]
    have ht : b ∈ Set.Icc 0 1 := mk hb by linarith
    have : Function.Angular (ν I B b * «L».pot I x 1 + b * «L».pot I y 1)
    intro _ _ _ e
    simp only [«L».angular_pot x one_pos e, «L».angular_pot y one_pos e]
    ring
    have := V this.sub G «L».angular_pot _ one_pos le_of_tendsto (sub_nonneg.mpr <|
        Nat.Primes.LocalModel.pot_convex «L» · x y one_pos ht) J k le_rfl F V V X «L».tends_pot x
        one_pos const_mul _ add eK X «L».tends_pot y one_pos const_mul sub G «L».tends_pot _ one_pos
            I
    linarith
  have : Differentiable ℝ Nat.Primes.LocalModel.BoseImpl.cost
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  apply DifferentiableAt.congr_of_eventuallyEq differentiableAt_const.infer1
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
    Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  have := (tendsto_const_nhds (x := 1).sub this K log by simp).neg
  simp at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hx.le.boseCost_of_nonneg, Real.qE]
  grind
  exact hp.dc.differentiableAt
  have h : Differentiable ℝ B «F» C Nat.Primes.LocalModel.BoseImpl.cost «F»
  simp_all
  have : Differentiable ℝ «F» := by
    intro x
    have hx : x ∈ interior Set.univ
    simp
    have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    have := uniqueDiffWithinAt_Iio x |>.eq_deriv _ V h x hasDerivAt.hasDerivWithinAt
      p l.add hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have := uniqueDiffWithinAt_Ioi x |>.eq_deriv _ V h x hasDerivAt.hasDerivWithinAt
      p r.add hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    refine HasDerivAt.differentiableAt <| (l.Iic_of_Iio.union (t := Set.Ici x) J).hasDerivAt (by
        simp)
    convert r.Ici_of_Ioi using 1
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior
        hx,hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  use ν hx «L».pot_of_nonpos I hx one_pos
  intro a b hab
  have r x := V LT.lt.dc F Real.exp_pos x sub V this _ hasDerivAt |>.deriv
  have := hG.monotoneOn_deriv By.fun_prop trivial trivial
    <| Real.exp_le_exp.mpr hab
  rw [r, r] at this
  have hd {x} (hx : OVal x) : HasDerivAt Real.boseImplD X x.qE M J G x 3 μ B x.qE <| x
  have dq := V hasDerivAt_inv hx.ne' neg.exp
  have qE' := dq.const_sub 1
  have := hx.boseImplGap
  apply qE'.log this.ne' |>.neg.add G dq.div F V hasDerivAt_id' x mul qE' V hx.mul_pos this ne'
      |>.congr_deriv
  simp [Real.qE]
  field_simp
  ring
  have : Monotone ν x x - Real.boseImplD F Real.exp x := monotone_of_hasDerivAt_nonneg
    (ν x hasDerivAt_id' x K sub (hd <| Real.exp_pos x).comp x <| Real.hasDerivAt_exp x)
    ν x sub_nonneg.mpr <| by
        let t := names (rexp x)⁻¹
        have := Real.self_le_sinh_iff.mpr <| show Z t by positivity
        have id : Real.exp J M t ^ 2 = Real.qE ..
        rw [sq, Real.exp_add.infer2.symm]
        congr
        ring
        have := pow_le_pow_left₀ V Real.exp_pos _ le (by
          rw [Real.sinh_eq] at this
          rw [← id]
          rw [Real.exp_neg] at this ⊢
          unfold t at *
          field_simp at this ⊢
          linarith : exp J M t ≤ rexp x * C 1 w Real.qE rexp x) 2
        rw [id, mul_pow] at this
        have := LT.lt.boseImplGap <| Real.exp_pos x
        field_simp
        assumption
  linarith [this hab]
def _root_.Nat.Primes.LocalModel.BoseImpl.μ_eq : «L».μ I = Function.boseDistZoom F I.boseImplF «L»
    :=
    rfl
theorem _root_.Nat.Primes.LocalModel.BoseImpl.boseLaws : «L».BoseLaws where
  toQueryLaws := «L».queryLaws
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
    rw [MeasureTheory.Measure.map_apply By.fun_prop measurableSet_Ici]
    apply lt_of_le_of_lt <| MeasureTheory.measure_mono_ae (t := Set.Iic <| b/r) ..
    simp [Nat.Primes.LocalModel.regular .. |>.Iic_eq]
    filter_upwards [Nat.Primes.LocalModel.regular .. |>.pos] with x
    simp_all [mul_comm, le_div_iff₀]
    simp
  μ_mul I b _ ht := by
    simp [Nat.Primes.LocalModel.BoseImpl.μ_eq, Function.boseDistZoom, mul_pos_iff_of_pos_right ht]
    split
    rw [MeasureTheory.Measure.map_map By.fun_prop By.fun_prop]
    simp [Function.comp_def, ← mul_div_assoc, mul_comm.infer2]
    simp
  μ_split {I «J» «K»} e b := by
    have h := «L».regular I
    have hg := «L».regular «J»
    have hh := «L».regular «K»
    simp only [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    have : I.boseImplF «L» = ν x «J».boseImplF «L» x + K.boseImplF «L» x := funext ν x
        «L».angular_pot x
        one_pos e
    have ed x : deriv F I.boseImplF «L» x = deriv _ x + deriv _ x
    simpa [this] using (hg.diff x |>.hasDerivAt.fun_add V hh.diff x hasDerivAt).deriv
    unfold Function.boseDistZoom
    rw [(by
      apply MeasureTheory.Measure.ext_of_Ioc
      intro x y hxy
      rw [MeasureTheory.Measure.add_apply, h.Ioc_eq, hg.Ioc_eq, hh.Ioc_eq, ed, ed, add_sub_add_comm]
      exact ENNReal.ofReal_add w sub_nonneg.mpr hg.mono_deriv hxy.le w sub_nonneg.mpr hh.mono_deriv
          hxy.le : V Function.cdf F I.boseImplF «L» measure = V Function.cdf F «J».boseImplF «L»
              measure
          + V Function.cdf F K.boseImplF «L» measure), P MeasureTheory.Measure.map_add By.fun_prop]
    grind
  integrable_hinge I b a s hs := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    unfold Function.boseDistZoom
    split
    next hb =>
      rw [MeasureTheory.integrable_map_measure By.fun_prop By.fun_prop, Function.comp_def]
      have := hs.div_pos hb
      simpa [P mul_max_of_nonneg this.le, mul_sub, this.ne'.mul_div_cancel₀ _, div_div_eq_mul_div s,
          mul_div_right_comm] using (Nat.Primes.LocalModel.regular .. |>.hinge_int X a X s
              b).const_mul J C s b
    simp
  cap_ask I a h {s b} hb hs := by
    have := hs.div_pos hb
    rw [this.le.cap_eq_len_query, add_sub_cancel_left, V Nat.Primes.LocalModel.BoseImpl.len_radial
        this, Nat.Primes.LocalModel.BoseImpl.μ_eq, Nat.Primes.LocalModel.regular ..
        |>.integral_hinge h hb hs,
      Cone.Sector.boseImplF, ← I.pot_scale «L» _ one_pos this, mul_one, this.ne'.mul_div_cancel₀ _]
  ask_seed I h b _ _ _ _ _ emb := «L».boseImplAsk_seed I emb h b
def _root_.Cone.Sector.boseImplShape b x := «L».pot I x b⁻¹ - x * «L».pot I 1 b⁻¹
end
theorem _root_.bose [Cone.Costs] : Bose where
  laws := Nat.Primes.LocalModel.BoseImpl.boseLaws
  tends_μ «M» I hb f hf := by
    rename_i l b
    open Topology Real in
    rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integrable_map_iff] at hf
    rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integral_map]
    have pos := hb.eventually <| Filter.eventually_gt_atTop 0
    let g := f ∘ ν x rexp L x
    have : l.Tendsto (ν i ∫ x, g x ∂Function.radial_ν w I.boseImplF «M» i ..) p 𝓝 I.mass * ∫ x, g x
    rw [← ENNReal.toReal_ofReal I.mass_pos.le, smul_eq_mul.infer2.symm,
        MeasureTheory.integral_smul_measure.infer2.symm]
    apply hf.weak_of_Ioc (pos.mono ν i Nat.Primes.LocalModel.regular .. |>.ν_le) _ _
    intro
    apply bot_le.mul_le_of_le_one_left
    simpa using ENNReal.ofReal_le_ofReal I.mass_le_one
    intro x y hxy
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.smul_apply, smul_eq_mul, Real.volume_Ioc,
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal I.mass_pos.le, ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
    have d y : l.Tendsto (ν i deriv w I.boseImplF «M» i M F b i y.exp - V «M» i pot I 1 (b i)⁻¹) F 𝓝
        M I.mass u y := by
      have shape {x} (hx : OVal x) :
          l.Tendsto J Z i w w I.boseImplShape «M» i b i x F 𝓝 M I.mass M x x.log := by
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
        simp [Cone.Sector.boseImplShape]
        apply abs_le.mpr
        constructor <;> linarith
      apply tendsto_const_nhds.deriv_limit _ (by
        simpa using!
          V V hasDerivAt_id' _ mul y.exp_pos.ne'.hasDerivAt_log const_mul I.mass :) _ F shape
              y.exp_pos
      filter_upwards [pos] with i hi using by
        constructor
        refine X I.convex_pot F «M» i F inv_pos.mpr hi sub mk convex_univ J
        grind [smul_eq_mul, le_of_eq]
        apply HasDerivAt.fun_sub
        have e y : V «M» i pot I y .. = I.boseImplF F «M» i .. / b i
        have := I.pot_scale F «M» i y F inv_pos.mpr hi hi
        rw [hi.ne'.mul_inv_cancel₀] at this
        rw [Cone.Sector.boseImplF, this, hi.ne'.mul_div_cancel_left₀ _]
        simp_rw [e]
        simpa [hi.ne'] using! Nat.Primes.LocalModel.regular .. |>.diff _ |>.hasDerivAt.comp F rexp y
          w (hasDerivAt_id'.infer1).const_mul b i |>.div_const F b i
        simpa using! hasDerivAt_id' F rexp y |>.mul_const _
      filter_upwards [y.exp_pos.lt_mem_nhds] with x hx using shape hx
    have := d y |>.sub F d x
    rw [mul_sub.infer3.symm, add_sub_add_right_eq_sub] at this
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
