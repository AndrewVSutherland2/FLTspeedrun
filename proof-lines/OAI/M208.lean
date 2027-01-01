-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
def _root_.Function.Angular (f : FnR Cone.Sector) :=
  ∀ ⦃I J K⦄, I.Split J K → f I = f J + f K
variable {f g}
theorem _root_.Function.Angular.sub :
    Function.Angular f → Function.Angular g → Function.Angular fun I => f I - g I := by
  exact fun hf hg _ _ _ h => by grind [hf h, hg h]
theorem _root_.Nat.Primes.LocalModel.BoseImpl.angular_mass : Cone.Sector.mass.Angular :=
  fun I J K h =>
  le_antisymm (h.left_le.sup_le h.right_le)
      (Cone.Sector.le_iff.mpr
        (by
          simp
          use h.1.ge, h.2.2.ge)) ▸
    h.2.1.mass_add
theorem _root_.Cone.Sector.eventually_split I :
    ∀ᶠ D in (Filter.atTop : Filter Cone.Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  filter_upwards [Filter.eventually_ge_atTop ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩] with D h
  let localVal := Cone.Sector.le_iff.mp h
  have : I.hi < D.hi := by grind
  exact
    ⟨.mk _ _ <| lt_of_le_of_lt localVal.1 <| sub_lt_self.infer1 one_pos, .mk _ _ this,
      .mk _ _ <| I.lt.trans this, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
theorem _root_.Function.Angular.le_of_tendsto (hf : Function.Angular f) (hf0 : ∀ I, 0 ≤ f I)
    (hg : ∀ I, f I ≤ g I) {b} (h : Filter.atTop.Tendsto g (𝓝 b)) I : f I ≤ b := h.ge_of_tendsto
        <| I.eventually_split.mono fun D ⟨J, K, ⟨E, h₁, h₂⟩⟩ => by grind [hf h₁, hf h₂]
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_mass :
    Filter.atTop.Tendsto Cone.Sector.mass (𝓝 1) := by
  let localVal := fun I : Cone.Sector => Cone.slopeVol I
  have h : ⨆ I : Cone.Sector, Cone.slopeVol I = 1
  apply le_antisymm <| iSup_le fun _ => MeasureTheory.prob_le_one
  rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := Cone.slopeVol),
    isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun s => iSup_le fun _ => iSup_le fun hs => ?_
  let ⟨r, hr, hsub⟩ := hs.isBounded.subset_closedBall_lt 0 0
  rw [Real.closedBall_zero_eq_Icc] at hsub
  exact (MeasureTheory.measure_mono hsub).trans <| le_iSup localVal ⟨-r, r, hr.neg_lt_self⟩
  have := tendsto_atTop_iSup (f := localVal) fun _ _ => MeasureTheory.measure_mono
  rw [h] at this
  exact (ENNReal.tendsto_toReal (by simp)).comp this
end
section
variable {I p k S a c}
section
variable {ι U} (L : Ultrafilter.Series U) {X Y : TyOn ι}
abbrev _root_.Ultrafilter.Series.boseImplTest I (X : TyOn ι) [Finite.Each X]
    [Nonempty.Each X] :=
  L.Read (Cone.Sector.atom I <| X ·)
variable [Finite.Each X] [AddCommGroup.Each X] {P Q : Cone.Sector.Probe L I X}
  [Finite.Each Y] [AddCommGroup.Each Y] {Z : TyOn ι} [Finite.Each Z] [Nonempty.Each Z]
  {A : Cone.Env.Each Z} (P₁ : I.Probe L X) {L}
abbrev _root_.Cone.Sector.Probe.boseImplTest : I.Probe L X → L.boseImplTest I X :=
  fun P => P.read fun _ => id
theorem _root_.LE.le.cost_test : Plane.probeTap 0 ≤ P → P.boseImplTest.cost = P.len :=
    fun hp => by simp [Cone.Sector.Probe.cost_read_id, hp.defect_tap_right]
theorem _root_.LE.le.le_of_test :
    Plane.probeTap 0 ≤ Q → P.boseImplTest ≤ Q.boseImplTest → P ≤ Q :=
  fun hq h W x hx =>
  Beal.etype.worldSees_read.mp
      ((Beal.etype.worldSees_read.mpr
            ⟨Ultrafilter.Series.World.assigns_atom.mpr
                (Ultrafilter.Series.World.has_tap.mp (hx.mono hq)),
              hx⟩).mono
        h) |>.2
def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_shift {a} (h : P.shift a = Q.shift a) :=
  le_antisymm (Cone.Sector.Probe.shift_le_shift_iff.mp h.le) <|
    Cone.Sector.Probe.shift_le_shift_iff.mp h.ge
theorem _root_.Nat.Primes.LocalModel.BoseImpl.read_pull f {g : ∀ i, Z i → Y i}
    (hg : ∀ᶠ i in U, (A i).Typed I <| g i) :
    (P₁.pull 0 f |>.read g : L.Read A) = P₁.read fun i z => f i <| g i z :=
        Ultrafilter.Series.Read.ext fun W x hx => by
      simp [hg.worldSees_read, Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap,
      Filter.Eventually.worldSees_read (f := fun i z => f i _)
          <| hg.mono fun i hi => hi.post.infer1,
      hx.typed hg, hx.zero.map]
def _root_.Nat.Primes.LocalModel.BoseImpl.eq_of_realizes {R S : L.Read A} {b c}
    (hr : R.Realizes b) (hs : S.Realizes c) (h : ∀ᶠ i in U, _ = c i) :=
  le_antisymm (hr.le hs (h.mono fun _ hi => hi.le)) <| hs.le hr (h.mono fun _ hi => hi.ge)
variable [Field ι] [CharZero ι] [Cone.Costs] {L₁ : Nat.Primes.LocalModel ι p} {c₁}
theorem _root_.LE.le.realizes_test_leg (hs : 0 ≤ k) : (Cone.Sector.Probe.boseImplTest
    ((L₁.query I S) 0 c₁ k)).Realizes fun i =>
        L₁.queryLeg S k i |>.atSite c₁ :=
            Ultrafilter.Series.Read.realizes_add_tap_zero_iff.infer1.mp
  ((hs.realizes_query_body Beal.etype).congr
    (.of_forall fun _ => Cone.PriceModel.Body.comap_id.infer1))
theorem _root_.LE.le.tap_zero_le : 0 ≤ k → Plane.probeTap 0 ≤ L₁.query I S 0 c₁ k := fun hs => by
  have :
    (L₁.query I S 0 c₁ k).len = (Cone.Sector.Probe.boseImplTest <| L₁.query I S ..).cost
  rw [hs.realizes_test_leg.cost, Nat.Primes.LocalModel.query_def, hs.valid_query.len_ofBody]
  rfl
  rw [Cone.Sector.Probe.cost_read_id, Cone.Sector.Probe.defect, Cone.Sector.Probe.len_tap_zero,
    sub_zero] at this
  exact sup_eq_left.mp (le_sup_left.eq_of_len this)
theorem _root_.LE.le.boseImplTap_le_query : 0 ≤ k → a.probeTap ≤ L₁.query I S a c₁ k :=
    fun hs => by
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm, Cone.Sector.Probe.shift_tap,
    hs.boseImplShift_query, add_neg_cancel]
  exact hs.tap_zero_le
theorem _root_.LE.le.boseImplQuery_le_taps :
    0 ≤ k → L₁.query I S a c₁ k ≤ a.probeTap ⊔ c₁.probeTap := fun hs => by
      rw [Cone.Sector.Probe.shift_le_shift_iff.symm, hs.boseImplShift_query,
        Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.shift_tap, Cone.Sector.Probe.shift_tap,
        add_neg_cancel]
      apply le_sup_left.le_of_test
      simp only [Cone.Sector.Probe.boseImplTest, Beal.etype.read_sup, Beal.etype.probeRead_tap]
      exact
        (hs.realizes_query_body Beal.etype).congr
            (.of_forall fun _ => Cone.PriceModel.Body.comap_id.infer1) |>.le
          (Plane.realizes_tap.infer2.sup Plane.realizes_tap.infer2)
          (.of_forall fun _ => Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps)
theorem _root_.LE.le.boseImplQuery_floor (hs : 0 ≤ k) (h : (∀ r ∈ I, r.temp a ≤ r.temp c)) :
    L₁.query I S a c₁ k ⊔ c.probeTap = L₁.query I S c c₁ k := by
  apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
  rw [Cone.Sector.Probe.shift_sup, hs.boseImplShift_query, Cone.Sector.Probe.shift_tap,
    hs.boseImplShift_query, add_neg_cancel]
  have hb r hr : r.temp 0 ≤ Real.temp r (c - a)
  simpa using h r hr
  apply fun h =>
    le_antisymm
        ((LE.le.le_of_test
            ((Trans.trans (Cone.Sector.Probe.tap_mono hb)) hs.boseImplTap_le_query))
          h.le)
      (LE.le.le_of_test (hs.tap_zero_le.trans le_sup_left) (Eq.ge h))
  rw [sup_comm, Cone.Sector.Probe.boseImplTest, Beal.etype.read_sup,
      Beal.etype.probeRead_tap]
  exact
    Nat.Primes.LocalModel.BoseImpl.eq_of_realizes
        (Plane.realizes_tap.infer2.sup hs.realizes_test_leg)
        ((hs.realizes_query_body Beal.etype).congr
          (.of_forall fun _ => Cone.PriceModel.Body.comap_id.infer1)) <|
      .of_forall fun _ => rfl
theorem _root_.LE.le.boseImplQuery_mono {s'} :
    0 ≤ s' →
      s' ≤ k →
        (∀ r ∈ I, r.temp c₁ ≤ r.temp c) → L₁.query I S a c₁ k ≤ L₁.query I S a c s' :=
            fun hs' hs h => by
          have hh := L₁.query I S (a - c) 0 s' |>.shift_mono h
          simp [hs'.boseImplShift_query, sub_add_eq_add_sub, add_sub_assoc] at hh
          have : L₁.query I S a c₁ k ≤ L₁.query I S a c₁ s'
          have := hs'.trans hs
          rw [Cone.Sector.Probe.shift_le_shift_iff.symm, this.boseImplShift_query,
            hs'.boseImplShift_query, add_neg_cancel]
          exact hs'.boseImplTap_le_query.le_of_test (this.realizes_test_leg.le hs'.realizes_test_leg
              (.of_forall fun _ => Cone.PriceModel.Leg.atSite_mono (by
            simp_all [Nat.Primes.LocalModel.BoseImpl.queryLeg_eq,
                Nat.Primes.LocalModel.BoseImpl.av_scl,
            Profile.Shape.weighted_mono]) _))
          apply this.trans
          rw [← hs'.boseImplQuery_floor (a := a + (c₁ - c)) (by simp_all)]
          exact hh.sup_le hs'.boseImplTap_le_query
end
variable {B} [Field B] [CharZero B] {L : Nat.Primes.LocalModel B p}
section
variable {X} [Finite.Each X] [Nonempty.Each X] {A : Cone.Env.Each X}
section
variable {u}
theorem _root_.Nat.boseImplScore_pow (hu : L.av u = Real.exp (-k)) (m : ℕ) :
    L.av (u ^ m) = Real.exp (-(m * k)) := by
  rw [map_pow, hu, mul_neg.infer2.symm, Real.exp_nat_mul]
variable [Cone.Costs] {f}
theorem _root_.LE.le.realizes_select : 0 ≤ k → L.av u = Real.exp (-k) →
    (∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I <| f i) → (L.query I S 0 c k |>.read f :
    L.series.Read A).Realizes fun i =>
      (S.weighted u (S.select <| f i ·)).atSite c :=
  fun hs hu hf => hf.realizes_weighted hs hu (by simp)
theorem _root_.LE.le.read_coord [Fintype S.D] (hs : 0 ≤ k)
    (hf : ∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I <| f i) :
    (L.query I S 0 c k |>.read f : L.series.Read A) =
      Finset.univ.sup fun d =>
        L.ask I 0 c (S.w d * k) |>.read fun i z => S.coord (f i z) d := by
  refine
    Nat.Primes.LocalModel.BoseImpl.eq_of_realizes
      (hs.realizes_select Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 hf)
      (Ultrafilter.Series.Read.realizes_finset_sup fun d _ =>
        Filter.Eventually.realizes_weighted (S := Profile.Shape.id) (by positivity)
          (Nat.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 _) ?_ (x := fun i z =>
          S.coord (S.select (f i z)) d) ?_)
      ?_
  exact hf.mono fun _ hi => hi.post fun xc => S.coord xc d
  exact .of_forall fun _ _ => by erw
      [S.coord_map.infer3.symm, Nat.Primes.LocalModel.BoseImpl.π_select]
  exact
    .of_forall fun _ => by
      simp [Nat.Primes.LocalModel.BoseImpl.weighted_id]
      rw [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.place_sum]; rfl
theorem _root_.LE.le.tap_le_ask : 0 ≤ k → a.probeTap ≤ L.ask I a c k :=
  LE.le.boseImplTap_le_query (S := Profile.Shape.id)
theorem _root_.LE.le.cap_eq_len_query :
    0 ≤ k → (L.query I S a c k).cap a = (L.query I S 0 (c - a) k).len := by
  have auxLemma hs d : (L.query I S (a + d) ..).cap .. = (L.query.infer2 a ..).cap a
  rw [Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, ← LE.le.boseImplShift_query hs, ←
    Cone.Sector.Probe.shift_tap, Cone.Sector.Probe.len_shift, Cone.Sector.Probe.len_shift,
    add_sub_add_right_eq_sub]
  exact fun hs => by rw [← auxLemma hs, add_neg_cancel, Cone.Sector.Probe.cap_zero, sub_eq_add_neg]
end
variable [Cone.Costs] {T V} {s s' t : ℝ} {m n f}
theorem _root_.LE.le.boseImplPull_query_scale (hs : 0 ≤ s) (hu : T ∈ L.O) (hk : L.av T = Real.exp
    (-k)) : (L.query I S a c s).pull a (S.scale <| L.red · T) =
            L.query I S a c (s + k) := by
              have := hs.add_nonneg <| Nat.Primes.LocalModel.Score.nonneg <| .mk hu hk
              apply Nat.Primes.LocalModel.BoseImpl.eq_of_shift
              rw [Cone.Sector.Probe.shift_pull, hs.boseImplShift_query, this.boseImplShift_query,
                add_neg_cancel]
              apply
                fun h =>
                  le_antisymm (this.boseImplTap_le_query.le_of_test h.le)
                    (LE.le.le_of_test (Plane.tap_le_pull.infer2 _) (Eq.ge h))
              simp [Nat.Primes.LocalModel.BoseImpl.read_pull.infer2 Beal.etype]
              refine
                Nat.Primes.LocalModel.BoseImpl.eq_of_realizes
                  (Beal.etype.realizes_weighted hs Nat.Primes.LocalModel.BoseImpl.av_scl.infer2
                      (x :=
                      fun i x =>
                    S.scale (L.approxStage i T) (S.select x)) ?_)
                  (this.realizes_select
                    (by simp [Nat.Primes.LocalModel.BoseImpl.av_scl, hk, Real.exp_add, mul_comm] :
                      L.av (L.lab.scl s * T) = _)
                    Beal.etype)
                  ?_
              all_goals filter_upwards [L.eventually_mem_S hu] with i hi
              exact fun _ => S.ext (by simp [← S.coord_map, hi.π_approxStage])
              simp [Profile.Shape.weighted, Nat.Primes.LocalModel.powerLeg, mul_pow, mul_assoc,
                hi.approxStage_val]
section
variable (g : Profile.Shape.Unary m n ..) (hs : 0 ≤ s)
include hs
theorem _root_.Profile.Shape.Unary.realizes_unary :
    (Cone.Sector.Probe.boseImplTest ((L.query I T 0 c <| n * s).pull 0 fun _ => g.f)).Realizes
      fun _ => (T.weighted (L.lab.scl s ^ n) (g.f <| Profile.Shape.select S ·)).atSite c := by
  simp [Nat.Primes.LocalModel.BoseImpl.read_pull.infer2 Beal.etype]
  apply
    Beal.etype.realizes_weighted (by positivity)
      (n.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2)
  exact .of_forall fun i x => by simp [g.map_f]
theorem _root_.Profile.Shape.Unary.boseImplPull_query_unary_le :
    ((L.query I T a c (n * s)).pull a fun _ => g.f) ≤ L.query I S a c (m * s) := by
  have : 0 ≤ m * s := by positivity
  rw [Cone.Sector.Probe.shift_le_shift_iff.symm, Cone.Sector.Probe.shift_pull,
    LE.le.boseImplShift_query (by positivity), this.boseImplShift_query, add_neg_cancel]
  refine
    this.boseImplTap_le_query.le_of_test
      ((g.realizes_unary hs).le
        (this.realizes_select (m.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2)
          Beal.etype)
        ?_)
  refine .of_forall fun i => Cone.PriceModel.Leg.atSite_mono ?_ _
  let ⟨x', hx⟩ :=
    S.presents_of_le (S.closed_weighted _ fun z => S.select (i := i) z)
      (L.int.pow_mem (L.int_scl hs) m) le_rfl
  apply T.le_of_presents
  intro
  rw [g.map_f, hx, g.f_scale, g.map_f]
end
theorem _root_.Profile.Shape.Bilin.boseImplHas_query_bilin
    {W : Ultrafilter.Series.World L.series} {x y} (g : Profile.Shape.Bilin ..) :
    0 ≤ s →
      0 ≤ t →
        W.Has ((L.query I S a) c s) x →
          W.Has ((L.query I T a) c t) y →
            W.Has ((L.query I V a) c (s + t)) fun i z => g.f (x i z) (y i z) := by
  intro hs ht hx hy
  have hst := hs.add_nonneg ht
  rw [← Ultrafilter.Series.World.has_shift (a := -a)] at hx hy ⊢
  simp [hs.boseImplShift_query, ht.boseImplShift_query, hst.boseImplShift_query] at hx hy ⊢
  have :=
    Ultrafilter.Series.World.assigns_atom.mpr
      ⟨hx.typed.pair hy.typed,
        Ultrafilter.Series.World.has_tap.mp (hx.mono (LE.le.boseImplTap_le_query hs)) |>.2.pair
          (Ultrafilter.Series.World.has_tap.mp (hy.mono (LE.le.boseImplTap_le_query ht))).2⟩
  let := c + -a
  have :=
    Ultrafilter.Series.Read.le_iff.mp
      (by
        refine
          Filter.Eventually.realizes_weighted hst
              (by
                simp only [map_mul, Nat.Primes.LocalModel.BoseImpl.av_scl, neg_add,
                  Real.exp_add] :
                L.av (L.lab.scl s * L.lab.scl t) = _)
              Beal.etype (x := fun _ z =>
              g.f (Profile.Shape.select S z.1) <| Profile.Shape.select T z.2) ?_ |>.le
            ((LE.le.realizes_select hs Nat.Primes.LocalModel.BoseImpl.av_scl.infer2
                  Beal.etype).sup
              (LE.le.realizes_select ht Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype))
            ?_
        exact
          .of_forall fun i z => by
            rw [g.map_f, Nat.Primes.LocalModel.BoseImpl.π_select,
              Nat.Primes.LocalModel.BoseImpl.π_select]
        refine .of_forall fun i => Cone.PriceModel.Leg.atSite_add.infer3.symm ▸ ?_
        apply Cone.PriceModel.Leg.atSite_mono
        refine
          have h :=
            Cone.PriceModel.Leg.Closed.add Profile.Shape.closed_weighted.infer3
              Profile.Shape.closed_weighted.infer3
          let ⟨x', hx⟩ :=
            S.presents_of_le h (L.int_scl hs) Cone.PriceModel.Leg.le_add_left.infer2
          let ⟨y', hy⟩ := T.presents_of_le h (L.int_scl ht) Membership.mem.le_add_right.infer2
          V.le_of_presents h (g.f x' y') ?_
        exact fun e => by rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f,
            V.scale_mul_apply] :
        ((L.query I V 0 this <| s + t).read fun _ z => g.f z.1 z.2) ≤
          ((L.query I S 0 this s).read fun _ => Prod.fst) ⊔
            (L.query I T 0 this t).read fun _ => Prod.snd)
      (W.shift <| -a) fun i z => (x i z, y i z)
  simp [Filter.Eventually.worldSees_read Beal.etype] at this
  tauto
section
variable (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc 0 1)
include hs hs' ht
def _root_.LE.le.mix_nonneg :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs) (ht.1.mul_nonneg hs')
theorem _root_.Filter.Eventually.interp_ask
    (hf : ∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I <| f i) :
    Ultrafilter.Series.Read.Interp t (L.ask I 0 c s |>.read f : L.series.Read A)
        ((L.ask I 0 a s').read f) <|
      L.ask I 0 ((1 - t) • c + t • a) ((1 - t) * s + t * s') |>.read f := by
  have := hs.mix_nonneg hs' ht
  simp [Nat.Primes.LocalModel.query_def, hs.valid_query.mk_ofBody.symm,
    hs'.valid_query.mk_ofBody.symm, ← this.valid_query.mk_ofBody, hf.read_mk]
  refine
    Ultrafilter.Series.Read.Blend.interp
      <| .mk _ _ _ _ _ rfl rfl rfl (.of_forall fun i => ?_) ?_
  swap
  change this.valid_query.rawOfBody.seed.price = _ + t • hs'.valid_query.rawOfBody.seed.price
  simp [Ultrafilter.Series.Raw.seed_price_ofBody]
  apply Cone.PriceModel.Body.Slide.comap
  simp [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq,
    Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply Cone.PriceModel.Body.Slide.refl.infer1.add
  have int {r} (hr : 0 ≤ r) x : L.lab.av (L.lab.scl r * L.lift i x) ≤ 1 :=
    hr.int_mul (L.lab.av_scl r) L.lift_av.infer1
  let c r (j : Fin (Nat.card (L.R i))) := L.lab.scl r ^ j.val
  have ne r j : c r j ≠ 0 := pow_ne_zero.infer1 <| L.lab.scl_ne_zero r
  have gen {r} hr : L.lab.legPower.infer1.Gen fun j => c r j • L.lift i ^ j.val
  simpa [smul_pow] using
    Cone.PriceModel.Leg.gen_power_card (L := L.lab) (f := L.lab.scl r • L.lift i) (int hr)
  apply
    (Cone.PriceModel.Body.Slide.leg.infer2 _ _) _ _ ne.infer1 ne.infer1 ne.infer1 (gen hs) (gen hs')
      (gen this)
  intro
  simp [c, L.lab.av_scl]
  ring
end
theorem _root_.Filter.Eventually.boseImplUb_tap_read_ask [Finite S]
    (hf : ∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I <| f i) {x : ∀ i, S → _}
    (hx :
      ∀ᶠ i in Nat.Primes.LocalModel.U B,
        Pairwise fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1)
    (hs : 0 ≤ s) :
    (c.readTap f : L.series.Read A).UB (L.ask I a c s |>.read fun i z => x i (f i z))
      ((Ultrafilter.asymptoticConst _) ((Nat.card S - 1) * s)) := by
  apply
    Plane.realizes_tap.infer2 |>.ub (hs.realizes_query_body (hf.mono fun i hi => hi.post.infer1))
  filter_upwards [hx] with i hi
  rw [← Function.id_comp (f i), ← Cone.PriceModel.Body.comap_tap,
      Cone.PriceModel.Body.comap_comap.infer3.symm]
  apply Cone.PriceModel.Body.FrameLE.comap
  rw [hs.comap_queryBody, Nat.Primes.LocalModel.BoseImpl.weighted_id]
  apply
    Cone.PriceModel.Body.FrameLE.sandwich.infer1 le_rfl
      (le_add_of_nonneg_left Cone.PriceModel.Body.nonneg.infer1)
  let x y := L.lift i (x i y)
  let hu := L.lab.av_scl s
  have hx y : L.lab.av (x y) ≤ 1 := L.lift_av.infer1
  exact BoseSlice.rescue_of_spikes _ fun w => by
    classical
    let := Fintype.ofFinite S
    let := Nonempty.intro w
    exact
      (by simp [Fintype.card_pos] : (Nat.card S : ℝ) - 1 = Fintype.card { v // v ≠ w }) ▸
        hu.boseSliceSpike Cone.PriceModel.closed_power.infer2 w _
          (fun i =>
            BoseSlice.factor_mem (Cone.PriceModel.Leg.mem_power (hs.int_mul hu <| hx ·))
              (hs.int_mul hu (hx i.val)))
          (hi ·.property.symm) fun v hv => ⟨.mk v hv, sub_self.infer1⟩
variable (L)
theorem _root_.Nat.Primes.LocalModel.queryLaws : L.QueryLaws := by
  refine
    .mk LE.le.boseImplShift_query LE.le.boseImplRes_query LE.le.boseImplTap_le_query
      LE.le.boseImplQuery_le_taps LE.le.boseImplQuery_floor LE.le.boseImplQuery_mono ?_
      LE.le.boseImplPull_query_scale Profile.Shape.Unary.boseImplPull_query_unary_le ?_
      Profile.Shape.Bilin.boseImplHas_query_bilin ?_ ?_ Filter.Eventually.boseImplUb_tap_read_ask
  · intro I S a c d s s' t hs hs' ht
    let := 1 - t
    rw [Cone.Sector.Probe.shift_le_shift_iff.symm,
      LE.le.boseImplShift_query (hs.mix_nonneg hs' ht), Cone.Sector.Probe.shift_sup,
      hs.boseImplShift_query, hs'.boseImplShift_query, add_neg_cancel,
      (by module : this • c + t • d + -a = this • (c + -a) + t • (d + -a))]
    apply LE.le.le_of_test (hs.boseImplTap_le_query.trans le_sup_left)
    unfold Cone.Sector.Probe.boseImplTest
    rw [Beal.etype.read_sup]
    apply ht.interpLe_sup.infer1
    · cases nonempty_fintype S.D
      rw [hs.read_coord Beal.etype, hs'.read_coord Beal.etype,
        LE.le.read_coord (hs.mix_nonneg hs' ht) Beal.etype]
      exact Ultrafilter.Series.Read.interp_finset_sup fun j _ => by
        simp only [mul_add, mul_left_comm.infer1]
        apply Beal.etype.interp_ask _ _ ht
        positivity
        positivity
  · intro I S T a c s m n g hg hs
    apply le_antisymm (g.boseImplPull_query_unary_le hs)
    have : 0 ≤ m * s := by positivity
    rw [Cone.Sector.Probe.shift_le_shift_iff.symm, Cone.Sector.Probe.shift_pull,
      LE.le.boseImplShift_query (by positivity : 0 ≤ n * s), this.boseImplShift_query,
      add_neg_cancel]
    refine
      LE.le.le_of_test (Plane.tap_le_pull.infer2 _)
        ((this.realizes_select (m.boseImplScore_pow Nat.Primes.LocalModel.BoseImpl.av_scl.infer2)
              Beal.etype).le
          (g.realizes_unary hs) ?_)
    refine .of_forall fun i => Cone.PriceModel.Leg.atSite_mono
        (Profile.Shape.closed_weighted.infer3 |>.sum_le fun d _ => ?_) _
    let ⟨j, hw, hj⟩ := hg d
    simpa [Profile.Shape.obs, ← pow_mul, hj, hw] using
      T.component_le (L.lab.scl s ^ n) (fun e => g.f _) j
  · intro I a c s S _ hs
    have cost {T r} (h : 0 ≤ r) : (L.query I T a c r).cap a = _ :=
      h.cap_eq_len_query.trans h.tap_zero_le.cost_test.symm
    simp (disch := positivity) only [cost]
    let A i := Function.Each.envPi fun _ : S.D => Cone.Sector.atom I <| L.R i
    let e i : (S.D → L.R i) ≃ S.X _ := S.coord.symm
    have : ∀ᶠ i in Nat.Primes.LocalModel.U B, A.infer1.IsIso (Cone.Sector.atom ..) _ :=
      .of_forall fun i J x y =>
        ⟨fun h hJ => congrArg.infer1 (funext (by solve_by_elim)),
          fun h d hJ => (e i).injective (h hJ) d⟩
    rw [this.cost_comap.infer1.symm, Ultrafilter.Series.Read.cost_pi.infer1.symm]
    congr
    rw [Ultrafilter.Series.Read.comap_read (this.mono fun _ hi => hi.local) Beal.etype]
    apply (hs.read_coord (this.mono fun _ hi => Cone.Env.local_atom.mp hi.local)).trans
    congr with d
    simp [e]
    exact
      Ultrafilter.Series.Read.comap_read (.of_forall fun _ => by solve_by_elim) (g :=
          fun _ => id) Beal.etype _ |>.symm
  · intro _ _ _ _ _ _ _ x hx hu hs
    refine
      Filter.Eventually.realizes_weighted hs hu ?_ (x := fun i z => L.approxStage i (x i z))
          ?_ |>.congr
        ?_
    exact hx.mono fun i hi => hi.1.post <| L.red i
    exact hx.mono fun _ hi z => Membership.mem.π_approxStage <| hi.2 z
    filter_upwards [hx] with i hi
    rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
    simp_rw [Membership.mem.approxStage_val (hi.2 _)]
end
variable {X} [Finite.Each X] [Nonempty.Each X] (L)
abbrev _root_.Nat.Primes.LocalModel.boseImplRadial I h s :=
  L.ask I 0 (Real.coneUp h) s
abbrev _root_.Nat.Primes.LocalModel.boseImplRequest I (f : ∀ i, X i → L.R i) (h s : ℝ) :
    L.series.boseImplTest I X :=
  L.boseImplRadial I h s |>.read f
def _root_.Nat.Primes.LocalModel.boseImplTestPrice I (f : ∀ i, X i → _) h s :=
  Ultrafilter.Asymptotic.st (L.boseImplRequest I f h s).cost
variable [Cone.Costs] {h s} (I₁) (f : ∀ i, X i → L.R i) {t}
theorem _root_.Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos :
    h ≤ 0 → 0 ≤ s → L.boseImplRadial I₁ h s = Plane.probeTap 0 := fun hh hs => by
      apply le_antisymm.infer1 hs.tap_le_ask
      exact hs.boseImplQuery_le_taps.trans (le_rfl.sup_le (Cone.Sector.Probe.tap_mono
          (by simp_all)))
theorem _root_.Nat.Primes.LocalModel.boseImplLen_le h :
    0 < s → (L.boseImplRadial I₁ h s).len ≤ Ultrafilter.asymptoticConst.infer1 (h.boseCost s) :=
        fun hs => by
      rcases le_total h 0 with hh | hh
      simp [Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos _ _ hh hs.le, hh.boseCost_of_nonpos]
      rw [Nat.Primes.LocalModel.boseImplRadial, Nat.Primes.LocalModel.ask,
          Nat.Primes.LocalModel.query, hs.le.valid_query.len_ofBody]
      refine Ultrafilter.Asymptotic.mk_mono (.of_forall fun i => ?_)
      simp [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq,
        Nat.Primes.LocalModel.BoseImpl.weighted_id]
      refine
        (hs.wire_power (by simp) ?_ 0 h.coneUp |>.cost _ Plane.sep_tap.infer1.add_right.infer1
              Plane.sep_tap.infer1).trans_eq
          ?_
      · intro z
        rw [map_mul, Cone.PriceModel.av_scl]
        exact mul_le_of_le_one_right Real.exp_pos.infer1.le <| L.lift_av z
      simp [Cone.Costs.cost_tap_zero, Real.coneUp, hh.abs_of_nonneg]
theorem _root_.Nat.Primes.LocalModel.BoseImpl.len_radial h (hs : 0 < s) :
    (L.boseImplRadial I₁ h s).len = Ultrafilter.asymptoticConst.infer1 (L.pot I₁ h s) := by
  simp [Nat.Primes.LocalModel.pot]
  refine (LE.le.const_st_of_nonneg ?_ <| L.boseImplLen_le.infer2 hs).symm
  rw [Cone.Sector.Probe.cap_zero.infer1.symm]
  exact sub_nonneg.mpr (LE.le.tap_le_ask (LT.lt.le hs)).len_mono
theorem _root_.LT.lt.pot_le h : 0 < s → L.pot I₁ h s ≤ h.boseCost s := fun hs => by
  grind [L.boseImplLen_le I₁ h hs, Nat.Primes.LocalModel.BoseImpl.len_radial,
  Ultrafilter.Asymptotic.const_le]
theorem _root_.Nat.Primes.LocalModel.cost_request_le h :
    0 < s →
      (L.boseImplRequest I₁ f h s).cost ≤ Ultrafilter.asymptoticConst.infer1 (L.pot I₁ h s) := by
  exact fun hs => by
    simpa [← Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ hs,
    Cone.Sector.Probe.cap_zero.infer1.symm, ← hs.le.tap_le_ask.defect_tap_right] using
    Beal.etype.probeRead_ub_bot _ (f := f).cost
theorem _root_.Nat.Primes.LocalModel.BoseImpl.cost_request h :
    0 < s →
      (L.boseImplRequest I₁ f h s).cost =
        Ultrafilter.asymptoticConst.infer1 (L.boseImplTestPrice I₁ f h s) :=
  fun hs =>
  (LE.le.const_st_of_nonneg Ultrafilter.Series.Read.cost_nonneg.infer1
      (L.cost_request_le.infer3 hs)).symm
theorem _root_.Nat.Primes.LocalModel.boseImplTestPrice_le h :
    0 < s → L.boseImplTestPrice I₁ f h s ≤ L.pot I₁ h s := fun hs => by
      grind [L.cost_request_le I₁ f h hs, Nat.Primes.LocalModel.BoseImpl.cost_request,
      Ultrafilter.Asymptotic.const_le]
theorem _root_.Nat.Primes.LocalModel.testPrice_nonneg h :
    0 < s → 0 ≤ L.boseImplTestPrice I₁ f h s := fun hs => by
      rw [Ultrafilter.Asymptotic.const_nonneg.symm, ←
        (Nat.Primes.LocalModel.BoseImpl.cost_request _ _) _ _ hs]
      exact Ultrafilter.Series.Read.cost_nonneg.infer1
theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_id h :
    0 ≤ s → L.boseImplTestPrice I₁ (fun _ => id) h s = L.pot I₁ h s := fun hs =>
  congrArg Ultrafilter.Asymptotic.st <|
    Trans.trans hs.tap_le_ask.cost_test Cone.Sector.Probe.cap_zero.infer1.symm
theorem _root_.Nat.Primes.LocalModel.pot_of_nonpos : h ≤ 0 → 0 < s → L.pot I₁ h s = 0 :=
  fun hh hs =>
  le_antisymm ((hs.pot_le.infer2 _).trans_eq hh.boseCost_of_nonpos.infer1) <|
    by
    simpa [← Nat.Primes.LocalModel.BoseImpl.testPrice_id _ _ _ hs.le] using
        (Nat.Primes.LocalModel.testPrice_nonneg _ _) _ _ hs
theorem _root_.Nat.Primes.LocalModel.pot_anti h {t} :
    0 < s → s ≤ t → L.pot I₁ h t ≤ L.pot I₁ h s := by
  intro hs ht
  rw [Ultrafilter.Asymptotic.const_le.symm, ← Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ hs,
    ← Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ (hs.trans_le ht)]
  exact LE.le.len_mono (hs.le.boseImplQuery_mono ht fun _ _ => le_rfl)
theorem _root_.Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le h (hs : 0 < s) (ht : 0 < t) (ht1 :
    t ≤ 1) : L.boseImplTestPrice I₁ f (t * h) (t * s) ≤ t * L.boseImplTestPrice I₁ f h s := by
  have :=
    (by
        simpa [Nat.Primes.LocalModel.boseImplRequest, Nat.Primes.LocalModel.boseImplRadial,
          Cone.up_mul] using Beal.etype.interp_ask (c := 0) (le_refl 0) hs.le ⟨ht.le, ht1⟩ :
        Ultrafilter.Series.Read.Interp t (Nat.Primes.LocalModel.boseImplRequest L I₁ f 0 0) _ <|
          Nat.Primes.LocalModel.boseImplRequest L I₁ f (t * h) _) |>.cost
      ⟨ht.le, ht1⟩
  simp_all [(by
        simp [Nat.Primes.LocalModel.boseImplRequest,
          Nat.Primes.LocalModel.BoseImpl.radial_of_nonpos _ _ le_rfl le_rfl,
          Beal.etype.probeRead_tap] :
        Nat.Primes.LocalModel.boseImplRequest L I₁ f 0 0 = ⊥),
    (Nat.Primes.LocalModel.BoseImpl.cost_request _ _) _ _ (ht.mul_pos hs),
    (Nat.Primes.LocalModel.BoseImpl.cost_request _ _) _ _ hs,
    Ultrafilter.Asymptotic.const_mul.infer2.symm]
theorem _root_.Nat.Primes.LocalModel.pot_convex h k (hs : 0 < s) (ht : t ∈ Set.Icc 0 1) : L.pot I₁
    ((1 - t) * h + t * k) s ≤ (1 - t) * L.pot I₁ h s + t * L.pot I₁ k s := by
  have :=
    Beal.etype.interp_ask (L := L) (I := I₁) (c := h.coneUp) (a := k.coneUp) (f := fun _ =>
        id) hs.le hs.le ht |>.cost
      ht
  simp [← Cone.up_mul, Cone.up_add.infer2.symm, show (1 - t) * s + t * s
      = s by ring] at this
  have eq x : _ = Ultrafilter.asymptoticConst.infer1 (L.pot I₁ x s) :=
    Trans.trans hs.le.tap_le_ask.cost_test
      (Nat.Primes.LocalModel.BoseImpl.len_radial.infer1 _ _ hs)
  simpa only [eq, Ultrafilter.Asymptotic.const_mul.infer2.symm, map_add.infer3.symm,
    Ultrafilter.Asymptotic.const_le]
theorem _root_.Nat.Primes.LocalModel.angular_pot : 0 < s → Function.Angular (L.pot · I₁ s) :=
    fun hs I J K hI => by
  have := L.boseImplRadial.infer1 I₁ s |>.len_split hI
  apply Ultrafilter.Asymptotic.const_inj.mp
  simpa [hs.le.boseImplRes_query hI.left_le, hs.le.boseImplRes_query hI.right_le,
    Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ hs]
end
section
variable {B} [Field B] [CharZero B] {p} {L : Nat.Primes.LocalModel B p}
section
variable {I : Cone.Sector} {h s t} {X Y : Nat.Primes.LocalModel.ι B → Type} [Finite.Each X]
  [Nonempty.Each X] [Finite.Each Y] [Nonempty.Each Y] {f r} [Cone.Costs]
  {q : ∀ i, X i × Y i → L.R i}
theorem _root_.LE.le.request_mul (f : ∀ i, X i → _) g (hs : 0 ≤ s) (ht : 0 ≤ t) :
    L.boseImplRequest I (fun i z => f i z * g i z) h (s + t) ≤
          L.boseImplRequest I f h s ⊔ L.boseImplRequest I g h t := fun W x => by
            simpa only [Ultrafilter.Series.World.sees_sup, Beal.etype.worldSees_read] using fun hx
                => .intro hx.1.1 <| Profile.Shape.mul.boseImplHas_query_bilin hs ht
                hx.1.2 hx.2.2
def _root_.Nat.Primes.LocalModel.BoseImpl.atom_prod :
    (fun i => I.atom _) = fun i => (I.atom (X i)).prod (I.atom (Y i)) := by
  ext
  simp [Prod.ext_iff, imp_and]
theorem _root_.LT.lt.testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : L.boseImplRequest I (fun i z => r i z.2) h t ≤ L.boseImplRequest I q h s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in Nat.Primes.LocalModel.U B, ∀ z, q i z * d i z.2 = f i z.1) :
    L.boseImplTestPrice I f h s + L.boseImplTestPrice I r h t ≤
      L.boseImplTestPrice I q h s := by
  rw [Ultrafilter.Asymptotic.const_le.symm, map_add, ←
    Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs, ←
    Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| ht, ←
    Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs]
  rw [Nat.Primes.LocalModel.boseImplRequest, ←
    Ultrafilter.Series.Read.comap_read (by simp) Beal.etype] at hr
  have :
    (L.boseImplRequest I f h s).comap _ ≤
      L.boseImplRequest I q .. ⊔ (L.boseImplRequest I d ..).comap ..
  rw [Ultrafilter.Series.Read.comap_read (by simp) Beal.etype,
    Ultrafilter.Series.Read.comap_read (by simp) Beal.etype, ←
    Beal.etype.read_congr (hd.mono fun _ => funext)]
  simpa using hs.le.request_mul.infer2 (le_refl 0)
  generalize L.boseImplRequest I q = R at hr this
  revert R
  unfold Ultrafilter.Series.boseImplTest
  exact Nat.Primes.LocalModel.BoseImpl.atom_prod ▸ fun _ h₁ => h₁.cost_decouple.infer1
theorem _root_.LT.lt.testPrice_noise (hs : 0 < s) (ht : 0 < t) (g : ∀ i, _ → _) {u} :
    u ∈ L.O →
      L.av u = Real.exp (-t) →
        (∀ᶠ i in Nat.Primes.LocalModel.U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) →
          L.boseImplTestPrice I q h s ≤ L.boseImplTestPrice I f h s + h.boseCost t :=
              fun hu hk hq => by
            have ht' := hs.add_pos ht
            have := Beal.etype.probeRead_ub_bot (L.boseImplRadial I h (s + t)) (f := g)
            rw [ht'.le.tap_le_ask.defect_tap_right, Cone.Sector.Probe.cap_zero,
              Nat.Primes.LocalModel.BoseImpl.len_radial.infer1.infer2 ht'] at this
            have :=
              (this.sup_left.infer1.mono
                  (by
                    simp [Nat.Primes.LocalModel.boseImplRequest,
                      Beal.etype.read_congr (hq.mono fun _ => funext),
                      ← hs.le.boseImplPull_query_scale hu hk,
                          Nat.Primes.LocalModel.BoseImpl.read_pull]
                    intro W x
                    simpa only [Ultrafilter.Series.World.sees_sup] using fun hx => ⟨hx.1.1,
                        hx.1.2.add hx.2.2⟩ :
                    L.boseImplRequest I q h s ≤
                      L.boseImplRequest I (fun i z => f i z.1) h s ⊔ L.boseImplRequest I g h (s
                          + t))
                  le_rfl).cost
            rw [sup_bot_eq, Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs,
              Nat.Primes.LocalModel.boseImplRequest, ←
              Ultrafilter.Series.Read.comap_read (by simp) Beal.etype,
              Nat.Primes.LocalModel.BoseImpl.atom_prod] at this
            rw [Ultrafilter.Series.Read.cost_left,
              Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs, map_add.infer3.symm,
              Ultrafilter.Asymptotic.const_le] at this
            exact
              this.trans
                (le_rfl.add_le_add
                  (Trans.trans (L.pot_anti I h ht hs.le.le_add_of_nonneg_left) ht.pot_le.infer3))
end
variable {m : ℕ}
section
variable [Cone.Costs] {h s : ℝ} {G : Nat.Primes.LocalModel.ι B → Type} [Finite.Each G]
  [AddCommGroup.Each G]
section
variable (I L) (f : ∀ i, G i →+ L.R i) {x : ∀ i, m.Fin → L.R i}
  (hx : ∀ᶠ i in Nat.Primes.LocalModel.U B, ∀ j, x i j ∈ Set.range (f i))
  (hsep :
    ∀ᶠ i in Nat.Primes.LocalModel.U B,
      Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
include hx hsep
theorem _root_.Nat.Primes.LocalModel.testPrice_lower (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    Real.boseCost (I.mass * h) s - Real.boseCost (I.mass * h) (m * s) ≤
            L.boseImplTestPrice I (f ·) h s := by
  have val {n D} (w : m.boseSliceSlice n D) : ∑ i, (w.val i).val = D.val :=
    congrArg Fin.val w.property
  let d := I.mass * h
  let t := L.boseImplTestPrice I (f ·) h s
  have hd := I.mass_pos.mul_pos hh
  have h n D [Nonempty (m.boseSliceSlice n D)] :
    d * Real.log (Nat.card (m.boseSliceSlice n D)) ≤ n * t + D.val * s := by
    let lab j i (w : m.boseSliceSlice n D) := x i <| w.val j
    have hu j : L.boseImplRequest I (lab j) h s |>.UB ⊥ <| Ultrafilter.asymptoticConst.infer1 t
    let x i z := Classical.epsilon (f i · = lab j i z)
    rw [Nat.Primes.LocalModel.boseImplRequest,
      Beal.etype.read_congr
        (hx.mono fun i hi => funext fun z => (Classical.epsilon_spec (hi (z.val j))).symm :
          ∀ᶠ i in Nat.Primes.LocalModel.U B, lab j i = fun z => f i (x ..)),
      ← Nat.Primes.LocalModel.BoseImpl.read_pull _ _ Beal.etype, ←
      Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs,
      Nat.Primes.LocalModel.boseImplRequest, ←
      Nat.Primes.LocalModel.BoseImpl.read_pull _ _ Beal.etype]
    erw [Cone.Sector.Probe.cost_read_id]
    exact Beal.etype.probeRead_ub_bot.infer1
    have :=
      ((by  apply
              Plane.realizes_tap.infer2 |>.ub
                (Ultrafilter.Series.Read.realizes_finset_sup fun j _ =>
                  hs.le.realizes_select Nat.Primes.LocalModel.BoseImpl.av_scl.infer2 Beal.etype)
            filter_upwards [hsep] with i hi
            let x j := L.lift i (x i j)
            have hu := L.lab.av_scl s
            let y i (v : m.boseSliceSlice n D) := x <| v.val i
            simp_rw [Nat.Primes.LocalModel.BoseImpl.weighted_id]
            rw [Cone.PriceModel.Leg.place_sum.infer3.symm]
            apply BoseSlice.rescue_of_spikes
            intro w
            have mem i := by
              apply
                Finset.single_le_sum (f := (L.lab.legPower <| L.lab.scl s • y ·)) _
                  (Finset.mem_univ i)
                  (Cone.PriceModel.Leg.mem_power fun v => hs.le.int_mul hu (L.lift_av _))
              simp
            let := Σ i, Fin (w.val i)
            let lab (j : this) : m.Fin
            exact ⟨j.2.val, by omega⟩
            rw [← (by simp [this, val] : Fintype.card this = D.val)]
            apply
              Eq.boseSliceSpike (Cone.PriceModel.Leg.Closed.sum (by simp)) w hu
                (fun j v => y .. - x (lab j))
                (fun j =>
                  BoseSlice.factor_mem (mem j.1) <|
                    LE.le.int_mul hs.le hu <| by exact L.lift_av.infer1)
                fun j => hi <| Fin.ne_of_gt j.2.isLt
            intro v hv
            obtain ⟨i, hi⟩ : ∃ i, v.val i < w.val i
            by_contra!
            have := Finset.sum_eq_sum_iff_of_le (by grind) <| Trans.trans (val w) (val v).symm
            exact hv.symm (Subtype.ext (by grind))
            use .mk i ⟨_, hi⟩, sub_self.infer1 :
            Plane.readTap .. |>.UB _ <| Ultrafilter.asymptoticConst.infer1 <| D.val * s) |>.trans
          (Ultrafilter.Series.Read.ub_finset_sup fun j _ => hu j)).cost
    rw [hh.le.cost_tap_id_atom_up, Finset.sum_const, map_nsmul.infer3.symm] at this
    rw [Ultrafilter.Asymptotic.const_le.symm]
    simpa [add_comm] using this
  have := NeZero.mk hm.ne'
  rw [hd.le.boseCost_sub_nat hs hm, Fin.sum_univ_eq_sum_range.infer2.symm, mul_comm d,
      hd.le_div_iff₀.symm,
    Real.log_le_iff_le_exp (Finset.univ_nonempty.sum_pos fun _ _ => Real.exp_pos.infer1), ←
    div_le_one Real.exp_pos.infer1]
  have aux a (h : ∀ n : ℕ, a ^ n ≤ n * m + (1 : ℝ)) : a ≤ 1
  by_contra! ha
  exact
    zero_lt_one.not_le_of_gt
      (ge_of_tendsto'
        (by
          simpa [add_div, div_mul_eq_mul_div] using
            ((ha.tendsto_pow_const_div_const_pow_of_one_lt 1).mul_const _).add
              (ha.tendsto_pow_const_div_const_pow_of_one_lt 0))
        fun n => (one_le_div (by positivity)).mpr <| h n)
  exact aux _ fun n => by
    rw [div_pow, div_le_iff₀ <| by positivity, Real.exp_nat_mul.infer2.symm,
        Fin.prod_const.infer2.symm,
      Fintype.prod_sum, ← Fintype.sum_fiberwise Function.boseSliceDegree]
    calc
      _ ≤ ∑ _, Real.exp (n * (t / d)) := by
        apply Finset.sum_le_sum
        intro D _
        simp [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, val,
          ← Nat.card_eq_fintype_card]
        rcases isEmpty_or_nonempty (m.boseSliceSlice n D)
        simp
        positivity
        rw [← le_div_iff₀ Real.exp_pos.infer1, Real.exp_sub.infer2.symm,
            mul_div_assoc.infer3.symm, sub_div.infer3.symm,
          sub_neg_eq_add]
        apply Real.le_exp_of_log_le
        rw [hd.le_div_iff₀, mul_comm]
        exact h n D
      _ = _ := by simp [t, d]
end
variable (L)
def _root_.Nat.Primes.LocalModel.eventually_sep {x : m.Fin → B} (hx : ∀ j, _)
    (hsep : Pairwise fun j k => L.av (x j - _) = 1) :=
  (Filter.eventually_all.mpr fun xc => L.eventually_mem_S (hx xc)).mono fun i hi j k h =>
    show L.av (_ - _) = 1 by
      let a := L.lift i <| L.red i (x j)
      let := L.lift i <| L.red i (x k)
      rw [show a - this = x j - x k + (a - x j - (this - x k)) by ring,
        L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) <|
          by
          rw [hsep h, sub_eq_add_neg]
          apply L.ultra.infer2 |>.trans_lt
          rw [L.av.map_neg]
          exact
            lt_of_le_of_lt (max_le (L.lift_red_sub (hi _)) (L.lift_red_sub (hi _))) <|
              L.threshold_lt i,
        hsep h]
def _root_.Nat.Primes.tends_tail p d (hs : 0 < s) :=
  (Real.boseCost_tendsto_atTop d).comp
    ((tendsto_natCast_atTop_atTop.comp (Nat.Primes.tends_q p)).atTop_mul_const' hs)
def _root_.LT.lt.tends_lower (hh : 0 < h) (hs : 0 < s) :
  Filter.atTop.Tendsto (fun I => Real.boseCost (Cone.Sector.mass I * h) s) (𝓝 (h.boseCost s)) := by
  have := by
    simpa [hh.le] using
      (Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h).max (tendsto_const_nhds (x := 0))
  rw [hh.le.boseCost_of_nonneg]
  exact
    this.neg.mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.neg.div this hh.ne').rexp).log
        (sub_pos.mpr (hh.bealAux hs)).ne')
theorem _root_.Nat.Primes.LocalModel.tends_pot h :
    0 < s → Filter.atTop.Tendsto (L.pot · h s) (𝓝 (h.boseCost s)) := fun hs => by
      rcases le_or_gt h 0 with hh | hh
      rw [hh.boseCost_of_nonpos]
      exact tendsto_const_nhds.congr (Nat.Primes.LocalModel.pot_of_nonpos L · hh hs)
      exact
        tendsto_of_tendsto_of_tendsto_of_le_of_le (hh.tends_lower hs) tendsto_const_nhds
          fun I => by
            obtain ⟨emb⟩ := L.hasQbar
            rw [← Nat.Primes.LocalModel.BoseImpl.testPrice_id _ _ _ hs.le]
            exact
              sub_zero Real.boseCost ▸
                le_of_tendsto' (tendsto_const_nhds.sub (p.tends_tail.infer1 hs)) fun n =>
                  L.testPrice_lower I (fun _ => AddMonoidHom.id.infer1) (by simp)
                    (L.eventually_sep (L.teich_mem emb n) L.teich_sep.infer2) NeZero.pos.infer1 hh
                    hs
          (LT.lt.pot_le L · h hs)
theorem _root_.Cone.Sector.pot_scale I h (hs : 0 < s) {t} (ht : 0 < t) : L.pot I (t * h) (t * s)
    = t * L.pot I h s := by
  have aux h {s t} (hs : 0 < s) (ht : 0 < t) ht1
  have le I : L.pot I _ (t * s) ≤ t * L.pot I h s
  rw [← Nat.Primes.LocalModel.BoseImpl.testPrice_id _ _ _ hs.le, ←
    Nat.Primes.LocalModel.BoseImpl.testPrice_id _ _ _ (ht.mul_pos hs)]
  exact ((Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le _ _) _ _) hs ht ht1
  apply le_antisymm (le I)
  have hs' := ht.mul_pos hs
  have := ((L.tends_pot h hs).const_mul t).sub (L.tends_pot (t * h) hs')
  simp [ht.le.boseCost_scale] at this
  refine
    sub_nonpos.mp <|
      Function.Angular.le_of_tendsto ?_ (sub_nonneg.mpr <| le ·) (fun _ => le_rfl) this I
  exact fun _ _ _ e => by simp [L.angular_pot h hs e, L.angular_pot.infer1 hs' e, mul_add,
      add_sub_add_comm]
  rcases le_total t 1 with ht1 | ht1
  tauto
  have := aux (t * h) (ht.mul_pos hs) (inv_pos.mpr ht) ht1.inv_le_one_of_one_le₀
  grind
theorem _root_.Nat.Primes.LocalModel.testPrice_gap I (f : ∀ i, G i →+ L.R i)
    {x : ∀ i, m.Fin → L.R i} :
    (∀ᶠ i in Nat.Primes.LocalModel.U B, ∀ j, x i j ∈ Set.range (f i)) →
      (∀ᶠ i in Nat.Primes.LocalModel.U B,
          Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1) →
        0 < m →
          0 < h →
            0 < s → L.pot I h s - L.boseImplTestPrice I (f ·) h s ≤ h.boseCost (m * s) := by
  intro hx hsep hm hh hs
  have :=
    (L.tends_pot h hs).sub
      ((hh.tends_lower hs).sub (hh.tends_lower (by positivity : 0 < m * s)))
  simpa using
    ((L.angular_pot h hs).sub
          (fun I J K hI => by
            have := L.boseImplRadial I h s |>.pull 0 f |>.len_split hI
            simp [hI.left_le, hI.right_le, Cone.Sector.Probe.res_pull, hs.le.boseImplRes_query,
              ← LE.le.cost_test (Plane.tap_le_pull.infer1 _ _),
              (Nat.Primes.LocalModel.BoseImpl.read_pull _ _) Beal.etype,
              Nat.Primes.LocalModel.boseImplRequest.eq_def,
              (Nat.Primes.LocalModel.BoseImpl.cost_request _ _) _ _ <| hs] at this
            exact Ultrafilter.Asymptotic.const_inj.mp this : Function.Angular.infer1)).le_of_tendsto
      (sub_nonneg.mpr <| Nat.Primes.LocalModel.boseImplTestPrice_le L · _ _ hs)
      (le_rfl.sub_le_sub <| Nat.Primes.LocalModel.testPrice_lower L · f hx hsep hm hh hs) this I
end
open Real
variable (I : Cone.Sector) {h s : ℝ} {A} [Field A] [CharZero A] [IsAlgClosed A] (emb : A →+* B)
section
variable [Cone.Costs] (n i L) (z : Fin (p.seedQ n))
abbrev _root_.Nat.Primes.LocalModel.teichLabel :=
  L.red i (emb (z.seedTeich A))
abbrev _root_.Nat.Primes.LocalModel.slotLabel :=
  L.red i (emb (z.seedSlot A))
section
variable [NeZero m]
def _root_.Fin.boseImplBit (z : m.Fin) :=
  Decidable.decide <| z = 0
def _root_.Nat.Primes.LocalModel.BoseImpl.feeB (b : Bool) :=
  -Real.log (if b then n⁻¹ else 1 - (n : ℝ)⁻¹)
omit [Cone.Costs]
theorem _root_.Nat.Primes.LocalModel.boseImplFee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (h.coneUp.readTap fun _ => Fin.boseImplBit : L.series.boseImplTest I m.Fin).Bound ⊥
          (Ultrafilter.asymptoticConst _ (h * m.bitFee)) := by
  have h0 : 0 < (m : ℝ)⁻¹ := by positivity
  have h1 : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hm)
  have :=
    Beal.etype.tap_bound (L := L.series) (I := I) (f := fun _ => Fin.boseImplBit (m := m))
      h.coneUp 0 _
      (.of_forall fun _ a _ =>
        (by
          apply
            (a.subset_univ.sum_le_sum_of_subset_of_nonneg fun _ _ _ =>
                exp_pos.infer1.le).trans
          simp [Nat.Primes.LocalModel.BoseImpl.feeB, -Real.log_inv, exp_log
              (sub_pos.mpr h1),
            exp_log h0] :
          ∑ b ∈ a, exp (-Nat.Primes.LocalModel.BoseImpl.feeB m b) ≤ 1))
  simp only [Ultrafilter.Series.Read.tap_zero, Cone.temp_up, map_zero, sub_zero,
    hh.max_eq_left, Cone.Sector.width_const, Nat.card_fin,
    (by cases m
        omega
        simp [Fin.sum_univ_succ, Nat.Primes.LocalModel.BoseImpl.feeB, Fin.boseImplBit,
            Nat.bitFee,
          negMulLog]
        grind :
        (∑' z : Fin m, Nat.Primes.LocalModel.BoseImpl.feeB m (Fin.boseImplBit z)) / m =
          Nat.bitFee m)] at this
  exact
    this.weaken
      (Ultrafilter.Asymptotic.const_le.mpr
        (mul_le_mul_of_nonneg_right (hh.mul_le_of_le_one_left I.mass_le_one) (by
          simpa [Nat.bitFee, binEntropy_eq_negMulLog_add_negMulLog_one_sub.infer1.symm] using
              (binEntropy_pos h0 h1).le : 0 ≤ m.bitFee)))
end
theorem _root_.Nat.Primes.LocalModel.slot_bound (hh : 0 < h) (hs : 0 < s) : L.pot I h s ≤
          L.boseImplTestPrice I (L.slotLabel emb n) h s +
            (h.boseCost (p.seedQ n * s) + h * Nat.bitFee (p.seedQ n)) := by
  let D := Fin (p.seedQ n)
  let mask i (b : Bool) : L.R i := if b then 0 else 1
  let f i (z : D) := mask i z.boseImplBit
  have hr := hs.le.request_mul (I := I) (h := h) (L.slotLabel emb n) f (le_refl 0)
  have eq i z : L.slotLabel emb n i z * f i z = L.teichLabel emb n i z
  simp +contextual [Nat.Primes.LocalModel.teichLabel, Fin.seedTeich, f, mask, Fin.boseImplBit,
    apply_ite]
  simp [eq] at hr
  have :=
    hr.trans <|
      le_rfl.sup_le_sup (d := h.coneUp.readTap fun _ => Fin.boseImplBit) <|
        fun W z => by
          rw [Ultrafilter.Series.World.sees_tap, Beal.etype.worldSees_read]
          intro ⟨hz, ha⟩
          have ht := hz.typed Beal.etype (f := f)
          use hz, Ultrafilter.Series.World.Has.mono ?_ le_rfl.boseImplQuery_le_taps
          rw [Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_tap,
            Ultrafilter.Series.World.has_tap]
          exact ⟨.intro ht <| hz.zero.map f, ht, ha.map mask⟩
  have :=
    L.boseImplFee_bound I Nat.Primes.seedOne_lt_q.infer2 hh.le |>.sup_left _ |>.mono this le_rfl
      ⊥
  simp [Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs, ← map_add] at this
  rw [add_comm (Real.boseCost ..), add_assoc.infer3.symm, sub_le_iff_le_add.symm]
  apply le_trans.infer1 this
  let := -Real.log <| L.av p.val
  have hk := neg_pos.mpr (L.av_p_pos.log_neg L.av_p_lt)
  rw [← add_zero (Nat.Primes.LocalModel.boseImplTestPrice ..)]
  refine ge_of_tendsto (tendsto_const_nhds.add h.boseCost_tendsto_atTop) <|
      (Filter.eventually_ge_atTop this).mono fun r hr => ?_
  have hr₀ := hk.trans_le hr
  have ht : 0 < this / r := hk.div_pos hr₀
  let good := L.teich_good emb n
  let c (i : D) := emb (i.seedTeich A)
  have auxLemma i j : ∃ this, ∃ y ∈ L.O, c i + c j = c this + p.val * y
  have he :
    L.av (Polynomial.eval (c i + c j) (Polynomial.X ^ p.seedQ n - Polynomial.X)) ≤
      L.av p.val := by
    let x (i) : L.O := .mk _ <| good.mem i
    have hx i : x i ^ p.val ^ (n + 1) = x i :=
      Subtype.ext Nat.Primes.LocalModel.teich_pow'.infer3
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property (x i) ..
    simp
    let := x i + x j
    change L.av (this ^ p.val ^ (n + 1) - this :) ≤ _
    rw [hr, hx, hx, add_sub_cancel_left, mul_assoc, mul_assoc, Subring.coe_mul, map_mul]
    exact mul_le_of_le_one_right L.av.nonneg.infer1 (L.av_le_one Subtype.property.infer1)
  let ⟨this, hk⟩ := good.close (he.trans_lt L.av_p_lt)
  have ha i : IsAlgebraic ℚ <| c i :=
    Nat.Primes.LocalModel.teich_integral'.infer3 |>.tower_top.isAlgebraic
  refine ⟨this, (c i + c j - c this) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  simpa using L.av_p_pos.div_le_one.mpr (hk.trans_le he)
  rw [div_eq_mul_inv]
  exact ((ha.infer1.add (ha j)).sub (ha this)).mul isIntegral_natCast.infer1.isAlgebraic.inv
  have := L.av.pos_iff.mp L.av_p_pos
  grind
  let P i (e : Nat.Primes.LocalModel.Extn _ <| D × L.Noise i) :=
    ∀ j y, e.f (j, y) = L.red i (c j) + y.val
  let e i := Classical.epsilon (P i)
  have he : ∀ᶠ i in Nat.Primes.LocalModel.U B, P i (e i)
  choose this z hzo hz using auxLemma
  filter_upwards [Filter.eventually_all.mpr fun j => L.eventually_mem_S <| good.mem j,
    Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun l => L.eventually_mem_S <| hzo j l] with
    i hc he
  refine Classical.epsilon_spec <| L.extn_aux ⟨0, by simp [c]⟩ ?_ ?_
  refine fun j l => ⟨this j l, L.red i <| z j l, ?_⟩
  rw [← L.red_add hc.infer1 hc.infer1, hz.infer1,
    L.red_add hc.infer1 ((L.S i).mul_mem (natCast_mem ..) he.infer2), add_sub_cancel_left,
    L.red_mul (natCast_mem ..) he.infer2, Nat.Primes.LocalModel.red_natCast]
  rfl
  · intro j l h ⟨z, hz⟩
    have eq :=
      L.red_eq_iff (sub_mem (hc j) (hc l)) (mul_mem (natCast_mem ..) (L.lift_mem z)) <| by
        simpa [L.red_sub (hc j) (hc l), L.red_mul (natCast_mem ..) (L.lift_mem z)] using
          hz.symm
    have :=
      L.ultra.infer2.trans_lt <|
        max_lt (eq.trans_lt <| L.threshold_lt i) <|
          by
          rw [map_mul]
          exact Trans.trans (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)) L.av_p_lt
    simp [good.sep h] at this
  let _ := (e · |>.group)
  let hs₁ := ht.mul_pos hs
  have ha :=
    Trans.trans
      (sub_le_comm.mp
        (L.testPrice_gap I (e · |>.f)
          (he.mono fun _ hi j => ⟨(j, 0), by simpa using hi j 0⟩)
          (L.eventually_sep good.mem good.sep) NeZero.pos.infer1 (ht.mul_pos hh) hs₁))
      (by
        apply hs₁.testPrice_noise (f := L.teichLabel emb n) hk _ (natCast_mem ..)
        rw [neg_neg, L.av_p_pos.exp_log]
        filter_upwards [he] with i hi z
        rw [hi, Nat.Primes.LocalModel.red_natCast]
        exact congrArg _ z.2.property.choose_spec.symm)
  have : _ = -Real.log _ := hr₀.ne'.div_mul_cancel₀ this
  rw [Cone.Sector.pot_scale _ _ _ hs ht, mul_left_comm.infer3, this.symm, ht.le.boseCost_scale,
    ht.le.boseCost_scale] at ha
  rw [ht.mul_le_mul_iff_of_pos_left.symm, mul_sub, mul_add]
  exact
    ha.trans
      (add_le_add
        ((Nat.Primes.LocalModel.BoseImpl.testPrice_scale_le _ _) _ _ hs ht
          (hr₀.div_le_one.mpr hr))
        le_rfl)
def _root_.Nat.Primes.LocalModel.BoseImpl.tends_bitFee : Filter.atTop.Tendsto Nat.bitFee (𝓝 0) := by
  unfold Nat.bitFee
  simpa using
    (Real.continuous_negMulLog.tendsto.infer1.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add
      (Real.continuous_negMulLog.tendsto.infer1.comp
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub 1))
end
variable (L)
def _root_.Nat.Primes.LocalModel.eventually_root {x} (hx : IsOfFinOrder x) :
    ∀ᶠ i in Nat.Primes.LocalModel.U B, emb x ∈ L.S i := by
  let ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact
    L.eventually_mem_S
      (L.mem_O_of_isIntegral
        (IsIntegral.of_pow hn <| by simpa [map_pow.infer3.symm, h, map_one] using isIntegral_one))
def _root_.Nat.Primes.LocalModel.BoseImpl.inv_finOrder {x : A} :
    IsOfFinOrder x → IsOfFinOrder x⁻¹ := fun hx => hx.exists_pow_eq_one.elim fun n ⟨hn, he⟩ =>
        isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simp_all⟩
abbrev _root_.Nat.Primes.LocalModel.seedLabel b i (x : Real.Seed b) :=
  L.red i (emb (x.value A))
theorem _root_.Nat.Primes.LocalModel.boseImplAsk_seed [Cone.Costs] h b (hs : 0 < s) :
    (L.ask I 0 h.coneUp s).cap 0 ≤
        (L.boseImplRequest I (L.seedLabel emb b) h s).cost +
          Ultrafilter.asymptoticConst.infer1 (p.seedLoss h b s) := by
  simp [Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ hs,
    Nat.Primes.LocalModel.BoseImpl.cost_request _ _ _ _ <| hs, ← map_add]
  have auxLemma hp :
    L.boseImplTestPrice I (L.slotLabel emb b.cutoff) h s ≤
      L.boseImplTestPrice I (L.seedLabel emb b) ..
  let := Fintype.ofFinite b.seedIndex
  let X (k : b.seedIndex) := Fin (k.val.seedQ b.cutoff)
  let Y := (k : { k // k ≠ .mk p hp }) → X k.val
  let : X (.mk p hp) × Y ≃ b.Seed := Equiv.piSplitAt.infer2 |>.symm
  let r (y : Y) := ∏ k, Fin.seedSlot A (y k)
  have hr y : IsOfFinOrder <| r y :=
    Finset.prod_induction.infer1 IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
        (by simp) fun _ _ =>
      Fin.slot_finOrder ..
  rw [Nat.Primes.LocalModel.boseImplTestPrice, Nat.Primes.LocalModel.boseImplTestPrice, ←
    Filter.Eventually.cost_comap (f := fun _ => this) (B := fun _ => I.atom.infer1)
      (.of_forall fun i J => (by simp)),
    Ultrafilter.Series.Read.comap_read (by simp) Beal.etype]
  refine
    Trans.trans (le_add_of_nonneg_right (L.testPrice_nonneg I (0) h hs))
      (hs.testPrice_joint hs ?_ (fun i y => L.red i <| emb (r y)⁻¹) ?_)
  exact fun W x => by
    simpa only [Beal.etype.worldSees_read, Beal.etype.worldSees_read] using fun h => .intro h.1
    <| W.has_const.infer2
  exact Filter.eventually_all.mpr <| this.symm.surjective.forall.mpr fun z => by
    rw [this.apply_symm_apply]
    filter_upwards [L.eventually_root emb (Real.Seed.value_finOrder ..),
      L.eventually_root emb
        (Nat.Primes.LocalModel.BoseImpl.inv_finOrder (hr (this.symm z).2))] with
      i hv hu
    erw [← L.red_mul hv hu, map_mul.infer3.symm, Real.Seed.value,
      Fintype.prod_eq_mul_prod_subtype_ne.infer1 <| .mk p hp,
      mul_inv_cancel_right₀ (hr (this.symm z).2).isUnit.ne_zero]
    rfl
  unfold Nat.Primes.seedLoss
  split
  next hp =>
    rcases le_or_gt h 0 with hh | hh
    simpa [Nat.Primes.LocalModel.pot_of_nonpos _ _ hh hs, hh.boseCost_of_nonpos,
        hh.max_eq_right] using (Nat.Primes.LocalModel.testPrice_nonneg _ _) _ _ hs
    simpa [hh.le.max_eq_left] using Trans.trans (L.slot_bound I emb _ hh hs) (add_le_add
        (auxLemma hp) le_rfl)
  exact
    Trans.trans (hs.pot_le.infer2 _)
      (le_add_of_nonneg_left (Nat.Primes.LocalModel.testPrice_nonneg _ _ _ _ hs))
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_seed_loss {Z : Type} {z} p h
    {b s : FnR Z} (hb : z.Tendsto b Filter.atTop) {c} :
    0 < c →
      (∀ᶠ i in z, c ≤ b i * s i) →
        z.Tendsto (fun i => Nat.Primes.seedLoss p h (b i) <| s i) (𝓝 0) := by
  intro hc hs
  let m i := p.seedQ (Real.cutoff (b i))
  have hcut := Real.Seed.tends_cutoff.comp hb
  have :=
    (h.boseCost_tendsto_atTop.comp
          (by
            have := hb.eventually <| Filter.eventually_gt_atTop 0
            apply
              z.tendsto_atTop_mono' _
                ((tendsto_inv_nhdsGT_zero.comp
                      (tendsto_nhdsWithin_iff.mpr
                        ⟨(by  apply
                                tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le'
                                  ((tendsto_pow_const_div_const_pow_of_one_lt 4
                                        (mod_cast p.property.one_lt :
                                          1 < (p.val : ℝ))).comp
                                    (Real.Seed.tends_cutoff.tendsto_atTop_mono fun _ =>
                                      Nat.le_succ.infer1))
                              all_goals
                                filter_upwards [Filter.eventually_ge_atTop.infer1] with b hb
                              exact hb.div_nonneg Nat.cast_nonneg.infer1
                              simp [Nat.Primes.seedQ]
                              apply
                                div_le_div_of_nonneg_right
                                  (hb.sqrt_sqrt_pow.symm.le.trans
                                    (pow_le_pow_left₀ (Real.sqrt_nonneg _)
                                      Nat.lt_floor_add_one.infer1.le _))
                              positivity :
                              Filter.Tendsto (fun b => b / Nat.Primes.seedQ p (Real.cutoff b))
                                  Filter.atTop <|
                                𝓝 0) |>.comp
                            hb,
                          this.mono fun i hi =>
                            hi.div_pos (Nat.cast_pos.mpr NeZero.pos.infer1)⟩)).atTop_mul_const
                  hc)
            filter_upwards [this, hs] with i hi hsi
            simp
            field_simp
            nlinarith : Filter.Tendsto (fun i => m i * s i) ..)).add
      ((Nat.Primes.LocalModel.BoseImpl.tends_bitFee.comp (p.tends_q.comp hcut)).const_mul
        (Max.max h 0))
  simp at this
  exact this.congr' <| (hcut.eventually <| Filter.eventually_gt_atTop p.val).mono fun i hi => by
    simp_all [Nat.Primes.seedLoss]
    rfl
end
section
variable {p A} [Field A] [CharZero A] [IsAlgClosed A] [Cone.Costs]
variable (A) in
def _root_.Cone.Sector.sensor (I : Cone.Sector) (b h : ℝ) :
    Function.Rig A b.Seed fun _ : Unit => Unit :=
  ⟨I.atom.infer1, ExtendedRiemannHypothesis.View.copy .., h, fun _ _ => Real.Seed.value A,
    fun _ _ h => h rfl, fun _ _ x => Real.Seed.value_integral ..⟩
section
variable {K} [Field K] [NumberField K] {i : K →+* A} {S : i.System} (Q : S.Zoom) (v : FinPlace K)
  (hv : S.Valid) {v' t} (ht : 0 < t) (z : S.Ω v' t) (L : Nat.Primes.LocalModel S.B p)
  (e : L.toPriceAt = S.lab z)
def _root_.RingHom.System.Zoom.colder : Q.I → v.resPrime.LocalModel S.B :=
  Q.coldLab v |>.lab
include hv ht e
theorem _root_.RingHom.System.Zoom.cold_bounds I h :
    ∃ a, Filter.Tendsto a Q.U (𝓝 (L.pot I h 1)) ∧ ∀ j, a j ≤ (Q.colder v j).pot I h 1 := by
  let T (n : ℕ) := I.sensor A n h |>.trial
  let w (n : ℕ) := Function.Var.powerPriceExtend (Real.Seed n) (1 : Unit → FnR Unit) 0
  have :=
    tendsto_const_nhds (x := L.pot I h 1).sub <|
      (Nat.Primes.LocalModel.BoseImpl.tends_seed_loss p h (s := Function.const.infer1 1)
              Q.tendsto_b_real one_pos <|
            by simpa using Q.tendsto_b_real.eventually <| Filter.eventually_ge_atTop 1).add <|
        Q.loss_cold hv v T w
  simp at this
  refine ⟨_, this, fun j => ?_⟩
  rw [sub_sub.infer3.symm]
  let b : ℝ := Q.b j
  have aux {p} (L : Nat.Primes.LocalModel S.B p) {P} (e : L.toPriceAt = P)
    (ha : S.arena.Generic P) :
    L.pot I h 1 - p.seedLoss h b 1 ≤ (I.sensor A b h).bid S.arena P 1 ∧
      (I.sensor A b h).bid S.arena P 1 ≤ L.pot I h 1 := by
    subst P

    let c (x : b.Seed) := S.arena.emb (x.value A)
    have hu : L.av (S.arena.vars b.Seed (1 : Unit → FnR Unit) () ()) = Real.exp (-1) := ha.infer2
    have hc x : c x ∈ L.O :=
      L.mem_O_of_isIntegral <| Real.Seed.value_integral .. |>.map S.arena.emb.toIntAlgHom
    let := L.seedLabel S.arena.emb b
    have eq :
      (L.boseImplRequest I this h 1).cost =
        Ultrafilter.asymptoticConst.infer1 ((I.sensor A b h).bid S.arena L.toPriceAt 1)
    rw [ha.bid_eq.infer1, Function.Rig.cost_eq_power]
    unfold Function.Rig.signal
    simp
    exact
      L.queryLaws.realizes_read_ask
          (Beal.etype.and (Filter.eventually_all.mpr fun xc => L.eventually_mem_S (hc xc))) hu
          zero_le_one |>.cost
    exact fun s x =>
      (Function.Rig.av_signal_lt _ L.toPriceAt _ _ s one_pos (fun _ => hu.trans_lt (by simp))
          x).le
    have lo := L.boseImplAsk_seed I S.arena.emb h b one_pos
    rw [eq, map_add.infer3.symm, Cone.Sector.Probe.cap_zero,
      Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ one_pos,
      Ultrafilter.Asymptotic.const_le] at lo
    have := L.cost_request_le I this h one_pos
    simp_all
  apply le_trans _ (aux (Q.colder v j) rfl (S.generic_lab (Q.cold v j))).2
  erw [sub_le_iff_le_add, add_sub_cancel]
  exact aux L e (S.generic_lab z) |>.1.trans (sub_nonneg.mp (hv.nonneg _ _ ht z))
def _root_.RingHom.System.Zoom.boseImplCompare {v'' t'} (ht' : 0 < t') (z' : S.Ω v'' t') {p'}
    (L' : Nat.Primes.LocalModel S.B p') (e' : L'.toPriceAt = S.lab z') I h :
    L.pot I h 1 ≤ L'.pot I h 1 := by
  have := tendsto_const_nhds (x := h.boseCost 1).sub (L'.tends_pot h one_pos)
  simp at this
  refine sub_nonpos.mp (this.ge_of_tendsto
      (I.eventually_split.mono fun D ⟨J, K, ⟨E, h₁, h₂⟩⟩ => ?_))
  let ⟨a, ta, ha⟩ := Q.cold_bounds v hv ht z L e I h
  let ⟨b, tb, hb⟩ := Q.cold_bounds v hv ht' z' L' e' J h
  let ⟨c, tc, hc⟩ := Q.cold_bounds v hv ht' z' L' e' K h
  have :=
    le_of_tendsto' (tb.add (ta.add tc)) fun j =>
      by
      apply ((add_le_add (hb j)) ((add_le_add (ha j)) (hc j))).trans
      simpa [← (Nat.Primes.LocalModel.angular_pot _ _) one_pos h₂,
        ← (Nat.Primes.LocalModel.angular_pot _ _) one_pos h₁] using one_pos.pot_le.infer1 _ _
  linarith [L'.angular_pot h one_pos h₁, L'.angular_pot h one_pos h₂]
end
theorem _root_.Nat.Primes.LocalModel.BoseImpl.universality : UnivBose where
  μ_eq := by
    intro _ _ _ _ _ _ _ _ S hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨Q⟩ := S.exists_zoom
    funext I
    exact
      congrArg Function.boseDistZoom
        (funext fun h =>
          le_antisymm (Q.boseImplCompare v hv ht z L e ht' z' L' e' ..) <|
            Q.boseImplCompare v hv ht' z' L' e' ht z L e ..)
end
open Real
variable {F₁ : ℝ → ℝ} {x₁ : ℝ}
theorem _root_.Filter.Tendsto.deriv_limit {Z l} {f : Z → FnR ℝ} {d y a} :
    (∀ᶠ i in l, ConvexOn ℝ Set.univ (f i) ∧ HasDerivAt (f i) (d i) (y i)) → HasDerivAt F₁ a x₁ →
      (∀ᶠ t in 𝓝 x₁, Filter.Tendsto (fun xc => f xc t) l (𝓝 (F₁ t))) →
        Filter.Tendsto y l (𝓝 x₁) →
          Filter.Tendsto (fun i => f i <| y i) l (𝓝 (F₁ x₁)) → Filter.Tendsto d l (𝓝 a) :=
              fun hf hF h hy hv => by
            have aux {q : FnP ℝ} (hq : ∀ᶠ z in 𝓝 a, q z) :
              ∀ᶠ t in 𝓝 x₁, t ≠ x₁ → ∀ᶠ i in l, q (slope (f i) (y i) t)
            filter_upwards [h,
              eventually_nhdsWithin_iff.1 (hF.tendsto_slope.eventually hq.eventually_nhds)] with t
                  ht hs ne
            exact Filter.Tendsto.eventually (tendsto_const_nhds.sub hy |>.inv₀
                (sub_ne_zero.mpr ne) |>.mul
                (ht.sub hv)) <| hs ne
            refine tendsto_order.2 <| .intro ?_ ?_
            intro b hb
            let ⟨t, tx, st⟩ := (aux (eventually_gt_nhds hb)).exists_lt
            filter_upwards [hf, hy.eventually_const_lt tx, st tx.ne] with i hi yi si
            apply si.trans_le
            simpa [slope_comm] using hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
            intro b hb
            let ⟨t, xt, st⟩ := (aux (eventually_lt_nhds hb)).exists_gt
            filter_upwards [hf, hy.eventually_lt_const xt, st xt.ne'] with i hi yi si
            exact hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2 |>.trans_lt si
structure _root_.Function.Radial (F : ℝ → ℝ) where
  nonpos {x : ℝ} : x ≤ 0 → F x = 0
  convex : Set.univ.ConvexOn ℝ F
  diff : Differentiable ℝ F
  bound {x y} : x ≤ y → deriv F y.exp - deriv F x.exp ≤ y - x
section
variable (h : F₁.Radial)
include h
theorem _root_.Function.Radial.mono_deriv : Monotone <| deriv F₁ := fun _ _ =>
  h.convex.monotoneOn_deriv (fun x _ => h.diff x) trivial trivial
def _root_.Function.Radial.cont_deriv :=
  continuous_iff_continuousAt.mpr fun x =>
    Filter.tendsto_id.deriv_limit
        (Filter.Eventually.of_forall fun y => .intro h.convex <| h.diff y |>.hasDerivAt)
        (h.diff x).hasDerivAt (Filter.Eventually.of_forall fun _ => tendsto_const_nhds) <|
      h.diff x |>.continuousAt
def _root_.Function.Radial.deriv_zero (hx : x₁ ≤ 0) :=
  uniqueDiffWithinAt_Iio x₁ |>.eq_deriv _ (h.diff x₁).hasDerivAt.hasDerivWithinAt <|
    (hasDerivWithinAt_const ..).congr (fun _ hy => h.nonpos <| le_trans (Set.mem_Iio.mp hy).le hx)
      (h.nonpos hx)
end
def _root_.Nat.Primes.LocalModel.BoseImpl.cost x :=
  Real.boseCost x 1
def _root_.Real.qE x :=
  Real.exp (-x⁻¹)
def _root_.Real.boseImplD x :=
  -Real.log (1 - x.qE) + x.qE / (x * (1 - x.qE))
section
variable (hx : 0 < x₁)
include hx
theorem _root_.LT.lt.boseImplGap : 0 < 1 - x₁.qE :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx)))
theorem _root_.LT.lt.dc : HasDerivAt Nat.Primes.LocalModel.BoseImpl.cost x₁.boseImplD x₁ := by
  refine
    hasDerivAt_id' x₁ |>.neg.mul
          (hx.ne'.hasDerivAt_inv.neg.exp.const_sub.infer1.log hx.boseImplGap.ne') |>.congr_deriv
        ?_ |>.congr_of_eventuallyEq
      ?_
  simp [Real.boseImplD, Real.qE]
  field_simp
  exact hx.lt_mem_nhds.mono fun t ht => by simp
      [Nat.Primes.LocalModel.BoseImpl.cost, LE.le.boseCost_of_nonneg ht.le, neg_div]
end
variable {F : ℝ → ℝ} {b s : ℝ} (h : Function.Radial F)
def _root_.Function.Radial.cdf_eq x : F.cdf x = deriv F x := by
  rw [Function.cdf, dite_eq_left h.mono_deriv]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq
def _root_.Function.Radial.Iic_eq x :
    F.cdf.measure (Set.Iic x) = ENNReal.ofReal (deriv F x) := by
  rw [StieltjesFunction.measure_Iic, sub_zero, h.cdf_eq]
  exact tendsto_const_nhds.congr' <| Filter.eventually_le_atBot.infer1.mono fun t ht => by rw
      [h.cdf_eq, h.deriv_zero ht]
def _root_.Function.Radial.pos : ∀ᵐ x ∂F.cdf.measure, 0 < x := by
  simp [MeasureTheory.ae_iff]
  exact (by rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero] :
      F.cdf.measure Set.Iic.infer1 = 0)
def _root_.Function.Radial.hinge_int a : F.cdf.measure.Integrable fun x => Max.max (a - x) 0 := by
  apply MeasureTheory.IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Set.Icc 0 a)
  apply ContinuousOn.integrableOn_Icc
  fun_prop
  filter_upwards [h.pos]
  grind
def _root_.Function.Radial.integral_hinge a :
    0 < b →
      0 < s →
        ∫ r, Max.max (a - s / r) 0 ∂Function.boseDistZoom F b = s / b * F (a / (s / b)) := by
  have auxLemma _ a : ∫ x, Max.max .. ∂(Function.cdf F).measure = F a
  rw [(h.hinge_int a).integral_eq_integral_Ioc_meas_le (.of_forall fun _ => le_max_right ..) <|
      h.pos.mono fun x hx => max_le_max (sub_le_self a hx.le) le_rfl]
  have hd t := by
    simpa using! (h.diff.infer1 |>.hasDerivAt.comp t <| hasDerivAt_id' t |>.const_sub a).neg
  calc
    _ = ∫ t in Set.Ioc 0 _, deriv F (a - t) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        have n x : 0 ≤ deriv F x := h.deriv_zero min_le_right.infer2 ▸ h.mono_deriv
            min_le_left.infer2
        rw [show {x | t ≤ Max.max.infer2} = Set.Iic (a - t) by grind, MeasureTheory.Measure.real,
          h.Iic_eq, ENNReal.toReal_ofReal n.infer1]
    _ = F a := by
      rw [← intervalIntegral.integral_of_le le_max_right.infer2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) <|
          (h.cont_deriv.comp <| continuous_const.sub continuous_id').intervalIntegrable ..]
      simp [h.nonpos]
  intro hb hs
  rw [Function.boseDistZoom, ite_eq_left hb,
    MeasureTheory.integral_map (by fun_prop) <| by fun_prop]
  have := hs.div_pos hb
  rw [← auxLemma h, MeasureTheory.integral_const_mul.infer2.symm]
  simp [mul_max_of_nonneg _ _ this.le, mul_sub, this.ne'.mul_div_cancel₀.infer1,
    div_div_eq_mul_div s, mul_div_right_comm]
def _root_.Function.radial_ν F b :=
  Function.cdf F |>.measure.map fun ξ₁ => Real.log (ξ₁ / b)
section
variable (h₃ : F.Radial) (hb : 0 < b)
include h₃ hb
theorem _root_.Function.Radial.zoom_eq :
    Function.boseDistZoom F b = (Function.radial_ν F b).map fun ξ₁ => Real.exp (-ξ₁) := by
  rw [Function.boseDistZoom, ite_eq_left hb, Function.radial_ν,
    MeasureTheory.Measure.map_map (by fun_prop) <| by fun_prop]
  exact MeasureTheory.Measure.map_congr <| h₃.pos.mono fun x hx => by grind
      [Real.exp_neg, Real.exp_log <| div_pos.infer2]
theorem _root_.Function.Radial.ν_Ioc x y :
    F.radial_ν b (Set.Ioc x y) =
      ENNReal.ofReal (deriv F (b * y.exp) - deriv F (b * x.exp)) := by
  rw [Function.radial_ν, MeasureTheory.Measure.map_apply
      (by fun_prop) measurableSet_Ioc, ← h₃.cdf_eq, ← h₃.cdf_eq,
    ← StieltjesFunction.measure_Ioc]
  exact MeasureTheory.measure_congr <| h₃.pos.mono fun z hz => by
    simp [Real.lt_log_iff_exp_lt (hz.div_pos hb), Real.log_le_iff_le_exp (hz.div_pos hb),
    lt_div_iff₀' hb, hb.div_le_iff₀']
theorem _root_.Function.Radial.ν_le : F.radial_ν b ≤ MeasureTheory.MeasureSpace.volume := by
  let g x := x - (deriv F) (b * x.exp)
  have : Monotone g := fun x y hxy => by
    have := h₃.bound (hxy.add_le_add_right b.log)
    grind [Real.exp_add, hb.exp_log]
  let G : StieltjesFunction ℝ :=
    .mk g this fun _ =>
      continuous_id'.sub
          (h₃.cont_deriv.comp
            (continuous_const.mul Real.continuous_exp)) |>.continuousAt.continuousWithinAt
  rw [(by
      apply MeasureTheory.Measure.ext_of_Ioc
      intro x y hxy
      rw [Real.volume_Ioc, MeasureTheory.Measure.add_apply, h₃.ν_Ioc hb, G.measure_Ioc, ←
        ENNReal.ofReal_add
          (sub_nonneg.mpr
            (h₃.mono_deriv (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hb.le)))
          (sub_nonneg.mpr (G.mono hxy.le))]
      exact congrArg ENNReal.ofReal ((by ring) : y - x = _ + (g y - g x)) : MeasureTheory.volume
          = Function.radial_ν .. + G.measure)]
  exact fun _ => by simp
end
theorem _root_.Function.Radial.negExp_me : MeasurableEmbedding fun ξ₁ => Real.exp (-ξ₁) :=
  (Real.continuous_exp.comp ContinuousNeg.continuous_neg).measurableEmbedding
    (Real.exp_injective.comp neg_injective)
theorem _root_.Function.Radial.negExp_eq :
    Profile.logHaar = MeasureTheory.MeasureSpace.volume.map fun ξ₁ => Real.exp (-ξ₁) := by
  change
    MeasureTheory.MeasureSpace.volume.map.infer1 =
      MeasureTheory.MeasureSpace.volume.map (Real.exp ∘ Neg.neg)
  simp [← MeasureTheory.Measure.map_map Real.measurable_exp MeasurableNeg.measurable_neg]
variable {p B} [Field B] [CharZero B]
section
variable [Cone.Costs] (L : Nat.Primes.LocalModel B p) (I) {m : ℕ} {h₃ s₁}
def _root_.Nat.Primes.LocalModel.boseImplCorr h s :=
  L.pot I h s + I.mass * h * s.log
theorem _root_.Nat.Primes.LocalModel.boseImplRatio_bound {t} (hh : 0 < h₃) (hs : 0 < s₁) (ht : 0
    < t) : L.pot I h₃ t + I.mass * h₃ * t.log ≤
            L.pot I h₃ s₁ + I.mass * h₃ * s₁.log + 2 * s₁ + t := by
  let n i := p.val * i + 1
  let a i := s₁ / n i
  let m i := n ⌊(t - a i) / (p.val * a i)⌋₊
  let r i := m i * a i
  have hn i : 0 < n i := Nat.succ_pos.infer1
  have ha i : 0 < a i := by positivity
  have : Filter.Tendsto a .. :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_id.tendsto_atTop_mono fun i =>
          by
          dsimp [n]
          nlinarith [p.property.pos]))
  have he : ∀ᶠ i in Filter.atTop, t - p.val * a i ≤ r i ∧ r i ≤ t :=
    (this.eventually ht.ge_mem_nhds).mono fun i hat =>
      by
      have hp := mul_pos (Nat.cast_pos.mpr p.property.pos) (ha i)
      have h := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hat) hp.le)).mp rfl
      rw [hp.le_div_iff₀, hp.div_lt_iff₀] at h
      grind
  have := tendsto_const_nhds (x := t).sub <| this.const_mul (p.val : ℝ)
  simp at this
  apply
    le_of_tendsto
      (tendsto_const_nhds.add
        (((this.tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
                    (he.mono fun _ hi => hi.1) <|
                  he.mono fun _ hi => hi.2).log
              ht.ne').const_mul
          _))
  filter_upwards [he] with i hi
  let s₁ := a i
  have hs := ha i
  have aux {m : ℕ} :
    0 < m →
      L.av m = 1 →
        L.boseImplCorr I h₃ s₁ - 2 * (m * s₁) ≤ L.boseImplCorr I h₃ (m * s₁) ∧
          L.boseImplCorr I h₃ (m * s₁) ≤ L.boseImplCorr I h₃ s₁ + m * s₁
  intro hm ha
  unfold Nat.Primes.LocalModel.boseImplCorr
  rw [Real.log_mul (by positivity) hs.ne']
  let := m * s₁
  have hms : 0 < this := by positivity
  have hlo (I : Cone.Sector) :
    I.mass * h₃ * Real.log m - (m - 1) * s₁ ≤ L.pot I h₃ s₁ - L.pot I h₃ (m * s₁) := by
    obtain ⟨emb⟩ := L.hasQbar
    rw [le_sub_iff_add_le]
    have :=
      tendsto_const_nhds (x := L.pot I h₃ this).sub
        ((p.tends_tail h₃ hms).add
          ((Nat.Primes.LocalModel.BoseImpl.tends_bitFee.comp p.tends_q).const_mul h₃))
    simp at this
    exact
      le_of_tendsto' (tendsto_const_nhds.add this) fun n =>
        by
        apply
          le_trans
            (le_rfl.add_le_add
              (sub_le_iff_le_add.mpr (Nat.Primes.LocalModel.slot_bound _ _ emb n hh hms)))
        have := NeZero.mk hm.ne'
        let ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
        let x (i : m.Fin) := emb <| ζ ^ i.val
        have hx i : x i ^ m = 1 := by simp [x, ← map_pow, pow_right_comm ζ _ m, hζ.pow_eq_one]
        have hx' i : L.av (x i) = 1
        apply (hm.ne'.pow_left_inj₀ L.av.nonneg.infer1 zero_le_one).mp
        simp [← map_pow, hx]
        have : L.Good (Polynomial.X ^ m - Polynomial.C 1) x
        constructor
        exact Polynomial.monic_X_pow_sub_C _ hm.ne'
        rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_fin]
        exact fun i j e => Fin.ext <| hζ.pow_inj i.isLt j.isLt <| emb.injective e
        simp_all
        exact fun i =>
          L.mem_O_of_isIntegral <| IsIntegral.of_pow hm <| by rw [hx]; exact isIntegral_one
        simp [Polynomial.derivative_X_pow, ha, hx']
        choose y hy using fun k =>
          IsAlgClosed.exists_pow_nat_eq (Fin.seedSlot (AlgebraicClosure ℚ) k) hm
        have hyo k :=
          (isOfFinOrder_pow.mp <|
                hy k ▸ Fin.slot_finOrder (AlgebraicClosure ℚ) k).resolve_right
            hm.ne'
        let g i (z : m.Fin × Fin _) := L.red i (x z.1) * L.red i (emb (y z.2))
        have hsep := L.eventually_sep this.mem this.sep
        let f i (j : m.Fin) := L.red i (x j)
        have hv :=
          (Beal.etype.boseImplUb_tap_read_ask (x := f) hsep hs.le :
              (Plane.readTap _ fun _ => id).UB (L.boseImplRequest I f h₃ s₁) _).cost
        rw [hh.le.cost_tap_id_atom_up, (Nat.Primes.LocalModel.BoseImpl.cost_request _ _) _ _ hs,
          map_add.infer3.symm, Ultrafilter.Asymptotic.const_le, Nat.card_fin,
          sub_le_iff_le_add.symm] at hv
        simp only [id_eq, f] at hv
        refine le_trans (add_le_add hv le_rfl) <| le_trans ?_ <| L.boseImplTestPrice_le I g h₃ hs
        refine hs.testPrice_joint hms ?_ (fun i k => L.red i <| emb (y k)⁻¹) ?_
        have hp {n : ℕ} (hn : 1 ≤ n) :
          L.boseImplRequest I (fun i z => g i z ^ n) h₃ (n * s₁) ≤
            L.boseImplRequest I g h₃ s₁ := by
          induction n, hn using Nat.le_induction
          simp
          rename_i ih
          simp [pow_succ, add_mul]
          exact Trans.trans (LE.le.request_mul _ g (by positivity) hs.le) (ih.sup_le le_rfl)
        simpa [Beal.etype.read_congr
              ((by  apply Filter.eventually_all.mpr
                    intro z
                    filter_upwards [L.eventually_mem_S <| this.mem z.1,
                      L.eventually_root emb (hyo z.2)] with i hx' hy'
                    rw [mul_pow, ← L.red_pow hx', hx, Nat.Primes.LocalModel.red_one, one_mul, ←
                      L.red_pow hy', map_pow.infer3.symm, hy] :
                    ∀ᶠ i in Nat.Primes.LocalModel.U B,
                      ∀ z, Nat.Primes.LocalModel.slotLabel .. = g i z ^ m).mono
                fun _ hi => funext hi)] using
          hp hm
        exact Filter.eventually_all.mpr fun z => by
          filter_upwards [L.eventually_root emb (hyo z.2),
            L.eventually_root emb (Nat.Primes.LocalModel.BoseImpl.inv_finOrder (hyo z.2))] with i
            h₁ h₂
          rw [mul_assoc, ← L.red_mul h₁ h₂, map_mul.infer3.symm,
            mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero, map_one, Nat.Primes.LocalModel.red_one,
            mul_one]
  let d J := L.pot J h₃ s₁ - L.pot J h₃ this
  have hd : d.Angular := (L.angular_pot h₃ hs).sub (L.angular_pot h₃ hms)
  let g D := d D - D.mass * h₃ * Real.log m
  have : Filter.Tendsto g .. :=
    ((L.tends_pot h₃ hs).sub (L.tends_pot h₃ hms)).sub
      ((Nat.Primes.LocalModel.BoseImpl.tends_mass.mul_const h₃).mul_const _)
  suffices g I - 2 * (m - 1) * s₁ ≤ 0 by grind
  refine
    le_trans (this.ge_of_tendsto ?_)
      (sub_nonpos.mpr
        (by
          rw [one_mul, hh.le.boseCost_sub_nat hs hm]
          refine
            mul_le_mul_of_nonneg_left
              (Real.log_le_log
                  ((Finset.sum_pos fun _ _ => Real.exp_pos.infer1) <|
                    ⟨0, Finset.mem_range.mpr hm⟩)
                ?_)
              hh.le
          simpa using
            Finset.sum_le_sum (s := m.range) fun i _ =>
              Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (i.cast_nonneg.mul_nonneg hs.le))
                  hh.le)))
  filter_upwards [I.eventually_split] with D ⟨J, K, ⟨E, h₁, h₂⟩⟩
  unfold g
  rw [hd h₁, hd h₂, Nat.Primes.LocalModel.BoseImpl.angular_mass h₁,
    Nat.Primes.LocalModel.BoseImpl.angular_mass h₂]
  linarith [hlo J, hlo K]
  have good k :=
    aux (hn k) <|
      by
      rw [Nat.cast_add, Nat.cast_one, L.ultra.add_eq_right_of_lt AbsoluteValue.map_neg.infer1,
        map_one]
      simp
      exact
        L.av_p_lt.lt_of_le_of_lt
          (mul_le_of_le_one_right L.av.nonneg.infer1 (L.av_le_one (natCast_mem ..)))
  have := good i |>.1
  rw [mul_div_cancel₀ _ (by positivity)] at this
  exact
    Trans.trans (add_le_add (L.pot_anti I h₃ (by positivity) hi.2) le_rfl)
      (Trans.trans (good _).2 (add_le_add (sub_le_iff_le_add.mp this) hi.2))
end
section
open ENNReal
variable {Z l} {ν : Z → MeasureTheory.Measure ℝ} {ρ : MeasureTheory.Measure ℝ}
  (hν : ∀ᶠ i in l, ν i ≤ MeasureTheory.MeasureSpace.volume)
  (hρ : ρ ≤ MeasureTheory.MeasureSpace.volume)
  (h₃ :
    ∀ a b : ℝ, a < b → l.Tendsto (fun i => (ν i).real (Set.Ioc a b)) (𝓝 (ρ.real (Set.Ioc a b))))
  (hf : MeasureTheory.Integrable F)
include hν hρ h₃
include hf
theorem _root_.MeasureTheory.Integrable.weak_of_Ioc :
    l.Tendsto (∫ x, F x ∂ν ·) (𝓝 (∫ x, F x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have : 0 < ε / 3 := by positivity
  let ⟨g, hk, ⟨herr, hc, hg⟩⟩ := hf.exists_hasCompactSupport_integral_sub_le this
  have err μ hμ : Dist.dist (∫ x, F x ∂μ) _ ≤ ε / 3
  rw [dist_eq_norm, ← MeasureTheory.integral_sub (hf.mono_measure hμ) <| hg.mono_measure hμ]
  exact
    Trans.trans MeasureTheory.norm_integral_le_integral_norm.infer1
      (Trans.trans
        (MeasureTheory.integral_mono_measure hμ (.of_forall fun _ => norm_nonneg.infer1)
          (hf.sub hg).norm)
        herr)
  filter_upwards [hν,
    (by
      have thisPos := this
      let ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
      have := hr.neg_lt_self
      rw [Real.ball_zero_eq_Ioo] at hs
      have e μ : ∫ x in -r..r, g x ∂μ = ∫ x, g x ∂μ :=
        intervalIntegral.integral_eq_integral_of_support_subset
          (Trans.trans subset_tsupport.infer1 (hs.trans Set.Ioo_subset_Ioc_self))
      have aux {a b ε} :
        a < b →
          0 < ε →
            ∀ᶠ i in l, Dist.dist (∫ x in a..b, g x ∂ν i) (∫ x in a..b, g x ∂ρ) < ε * (b - a) :=
                fun hab he => by
              have : 0 < ε / 3 := by positivity
              let ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
                  (hk.uniformContinuous_of_continuous hc) _ this
              let ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / δ) <| show 1 < 2 by norm_num
              rw [hδ.div_lt_iff₀] at hn
              induction n generalizing a b
              · have hm x (hx : x ∈ Set.Ioc a b) : Dist.dist (g x) (g a) ≤ ε / 3 :=
                  (hcont <| by rw [Real.dist_eq]; grind).le
                filter_upwards [hν,
                  Metric.tendsto_nhds.mp ((h₃ a b hab).mul_const (g a)) _
                    (this.mul_pos (sub_pos.mpr hab))] with
                  i hi hsmall
                apply (dist_triangle4.infer1 (ν.infer1.real _ * g a) (ρ.real _ * g a) _).trans_lt
                rw [dist_comm.infer1 <| ∫ x in a..b, g x ∂ρ]
                have cell {ρ} (hρ : ρ ≤ MeasureTheory.MeasureSpace.volume) :
                  Dist.dist (∫ x in a..b, g x ∂ρ) (ρ.real (Set.Ioc a b) * g a) ≤ ε / 3 * (b - a)
                have hvol : MeasureTheory.MeasureSpace.volume (Set.Ioc a b) < ∞ := by simp
                have hh := hvol.lt_of_le_of_lt hρ.infer1
                rw [hab.le.integral_of_le, dist_eq_norm, smul_eq_mul.infer2.symm,
                  MeasureTheory.setIntegral_const.infer1.symm, ←
                  MeasureTheory.integral_sub (hg.mono_measure hρ).integrableOn
                    (hh.ne.integrableOn_const eNorm_ne_top)]
                refine
                  Trans.trans (MeasureTheory.norm_setIntegral_le_of_norm_le_const hh hm)
                    (mul_le_mul_of_nonneg_left ?_ this.le)
                simpa [MeasureTheory.Measure.real, hab.le] using ENNReal.toReal_mono hvol.ne
                    hρ.infer1
                linarith [cell hi, cell hρ]
              · rename_i n ih
                let := (a + b) / 2
                rw [pow_succ] at hn
                filter_upwards [hν, @ih a this (by grind) (by grind),
                  @ih this b (by grind) (by grind)] with i hi hi₁ hi₂
                have add {μ} (hμ : μ ≤ MeasureTheory.MeasureSpace.volume) :=
                  intervalIntegral.integral_add_adjacent_intervals (a := a) (b := this) (c := b)
                    (hg.mono_measure hμ).intervalIntegrable (hg.mono_measure hμ).intervalIntegrable
                rw [← add hi, ← add hρ]
                apply dist_add_add_le .. |>.trans_lt
                grind
      simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr this).ne'] using
        aux this (thisPos.div_pos (sub_pos.mpr this)) :
      ∀ᶠ i in l, Dist.dist (∫ x, g x ∂ν i) (∫ x, g x ∂ρ) < ε / 3)] with
    i hi hsmall
  apply dist_triangle4.infer1 (∫ x, g x ∂ν i) (∫ x, g x ∂ρ) _ |>.trans_lt
  grind [dist_comm]
end
variable [Cone.Costs] (L : Nat.Primes.LocalModel B p) (I : Cone.Sector)
def _root_.Cone.Sector.boseImplF x :=
  L.pot I x 1
theorem _root_.Cone.Sector.convex_pot {s} : 0 < s → Set.univ.ConvexOn ℝ (L.pot I · s) :=
    fun hs => .intro convex_univ fun x _ y _ a b ha hb hab => hab.eq_sub_of_add_eq ▸ L.pot_convex
    I x y hs ⟨hb, by grind⟩
theorem _root_.Nat.Primes.LocalModel.regular : Function.Radial (I.boseImplF L) := by
  let F := I.boseImplF L
  have hF : Set.univ.ConvexOn ℝ F := I.convex_pot L one_pos
  have hG : Set.univ.ConvexOn ℝ (Nat.Primes.LocalModel.BoseImpl.cost - F) := by
    refine .intro convex_univ fun x _ y _ a b ha hb hab => ?_
    simp [F, Cone.Sector.boseImplF, eq_sub_of_add_eq hab, Nat.Primes.LocalModel.BoseImpl.cost]
    have : Function.Angular fun I => (1 - b) * L.pot I x 1 + b * L.pot I y 1
    intro _ _ _ e
    simp [L.angular_pot x one_pos e, L.angular_pot y one_pos e]
    ring
    have :=
      (this.sub (L.angular_pot _ one_pos)).le_of_tendsto
        (sub_nonneg.mpr <| Nat.Primes.LocalModel.pot_convex L · x y one_pos (⟨hb, by linarith⟩))
        (fun _ => le_rfl)
        ((((L.tends_pot x one_pos).const_mul _).add ((L.tends_pot y one_pos).const_mul _)).sub
          (L.tends_pot _ one_pos))
        I
    linarith
  have : Differentiable ℝ Nat.Primes.LocalModel.BoseImpl.cost := by
    have hg x :
      Nat.Primes.LocalModel.BoseImpl.cost x = -x * log (1 - expNegInvGlue x) ∧
        1 - expNegInvGlue x ≠ 0 := by
      unfold Nat.Primes.LocalModel.BoseImpl.cost
      rcases le_or_gt x 0 with hx | hx
      · simp [hx.boseCost_of_nonpos, expNegInvGlue.zero_of_nonpos hx]
      ·
        simpa [hx.le.boseCost_of_nonneg, expNegInvGlue, hx.not_ge, neg_div, Real.qE] using
          hx.boseImplGap.ne'
    refine (funext fun x => (hg x).1) ▸ differentiable_id.neg.mul ?_
    apply Differentiable.log _ fun x => (hg x).2
    fun_prop
  have h : Differentiable ℝ (F + (Nat.Primes.LocalModel.BoseImpl.cost - F)) := by simp_all
  have : Differentiable ℝ F := fun x => by
    have hx : x ∈ interior Set.univ := by simp
    have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    have :=
      uniqueDiffWithinAt_Iio.infer1.eq_deriv _ (h x).hasDerivAt.hasDerivWithinAt
        (l.add (hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx))
    have :=
      uniqueDiffWithinAt_Ioi x |>.eq_deriv _ (h x).hasDerivAt.hasDerivWithinAt
        (r.add (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx))
    refine
      HasDerivAt.differentiableAt <| (l.Iic_of_Iio.union (t := Set.Ici x) ?_).hasDerivAt (by simp)
    convert r.Ici_of_Ioi using 1
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
      hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  use fun hx => L.pot_of_nonpos I hx one_pos
  intro a b hab
  have r x := (LT.lt.dc (Real.exp_pos x)).sub this.infer1.hasDerivAt |>.deriv
  have := hG.monotoneOn_deriv (by fun_prop) trivial trivial <| Real.exp_le_exp.mpr hab
  rw [r, r] at this
  have hd {x} (hx : 0 < x) : HasDerivAt Real.boseImplD (x.qE / (x ^ 3 * (1 - x.qE) ^ 2)) <| x
  have dq := (hasDerivAt_inv hx.ne').neg.exp
  have qE' := dq.const_sub 1
  have := hx.boseImplGap
  apply
    qE'.log this.ne' |>.neg.add
        (dq.div ((hasDerivAt_id' x).mul qE') (hx.mul_pos this).ne') |>.congr_deriv
  simp [Real.qE]
  field_simp
  ring
  have : Monotone fun x => x - Real.boseImplD (Real.exp x) :=
    monotone_of_hasDerivAt_nonneg
      (fun x => (hasDerivAt_id' x).sub ((hd <| Real.exp_pos x).comp x <| Real.hasDerivAt_exp x))
      fun x =>
      sub_nonneg.mpr <| by
        let t := (rexp x)⁻¹ / 2
        have := Real.self_le_sinh_iff.mpr <| show 0 ≤ t by positivity
        have id : Real.exp (-t) ^ 2 = Real.qE ..
        rw [sq, Real.exp_add.infer2.symm]
        congr
        ring
        have :=
          pow_le_pow_left₀ Real.exp_pos.infer1.le
            (by
              rw [Real.sinh_eq] at this
              rw [id.symm]
              rw [Real.exp_neg] at this ⊢
              unfold t at *
              field_simp at this ⊢
              linarith : exp (-t) ≤ rexp x * (1 - Real.qE (rexp x)))
            2
        rw [id, mul_pow] at this
        have := LT.lt.boseImplGap <| Real.exp_pos x
        field_simp
        assumption
  linarith [this hab]
def _root_.Nat.Primes.LocalModel.BoseImpl.μ_eq :
    L.μ I = Function.boseDistZoom (I.boseImplF L) :=
  rfl
theorem _root_.Nat.Primes.LocalModel.BoseImpl.boseLaws : L.BoseLaws
    where
  toQueryLaws := L.queryLaws
  μ_le_logHaar I
    b := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    by_cases hb : 0 < b
    rw [Nat.Primes.LocalModel.regular.infer2 |>.zoom_eq hb, Function.Radial.negExp_eq]
    exact
      MeasureTheory.Measure.map_mono (Nat.Primes.LocalModel.regular.infer2 |>.ν_le hb)
        Function.Radial.negExp_me.measurable
    rw [Function.boseDistZoom, hb.ite_eq_right]
    exact bot_le
  μ_Ici_lt_top I b r
    hr := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq, Function.boseDistZoom]
    split
    rw [MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Ici]
    apply lt_of_le_of_lt <| MeasureTheory.measure_mono_ae (t := Set.Iic <| b / r) ..
    simp [Nat.Primes.LocalModel.regular.infer2 |>.Iic_eq]
    exact (Nat.Primes.LocalModel.regular.infer2 |>.pos).mono fun x => by simp_all
        [mul_comm, le_div_iff₀]
    simp
  μ_mul I b _
    ht := by
    simp [Nat.Primes.LocalModel.BoseImpl.μ_eq, Function.boseDistZoom, mul_pos_iff_of_pos_right ht]
    split
    rw [MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, ← mul_div_assoc, mul_comm.infer2]
    simp
  μ_split {I J K} e
    b := by

    have hg := L.regular J
    have hh := L.regular K
    simp only [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    have : I.boseImplF L = fun x => J.boseImplF L x + K.boseImplF L x :=
      funext fun x => L.angular_pot x one_pos e
    have hcdf : (I.boseImplF L).cdf = (J.boseImplF L).cdf + (K.boseImplF L).cdf :=
        StieltjesFunction.ext fun x => by
      rw [StieltjesFunction.add_apply, (L.regular I).cdf_eq, hg.cdf_eq, hh.cdf_eq]
      simpa only [this] using (hg.diff x |>.hasDerivAt.fun_add (hh.diff x).hasDerivAt).deriv
    unfold Function.boseDistZoom
    rw [hcdf, StieltjesFunction.measure_add, MeasureTheory.Measure.map_add _ _ (by fun_prop),
      ite_add_ite, add_zero]
  integrable_hinge I b a s
    hs := by
    rw [Nat.Primes.LocalModel.BoseImpl.μ_eq]
    unfold Function.boseDistZoom
    split
    next
      hb =>
      rw [MeasureTheory.integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
      have := hs.div_pos hb
      simpa [mul_max_of_nonneg _ _ this.le, mul_sub, this.ne'.mul_div_cancel₀.infer1,
        div_div_eq_mul_div s, mul_div_right_comm] using
        (Nat.Primes.LocalModel.regular.infer2 |>.hinge_int (a / (s / b))).const_mul (s / b)
    simp
  cap_ask I a h {s b} hb
    hs := by
    have := hs.div_pos hb
    rw [this.le.cap_eq_len_query, add_sub_cancel_left,
      Nat.Primes.LocalModel.BoseImpl.len_radial _ _ _ this, Nat.Primes.LocalModel.BoseImpl.μ_eq,
      Nat.Primes.LocalModel.regular.infer2 |>.integral_hinge h hb hs, Cone.Sector.boseImplF, ←
      I.pot_scale L _ one_pos this, mul_one, this.ne'.mul_div_cancel₀.infer1]
  ask_seed I h b _ _ _ _ _ emb := L.boseImplAsk_seed I emb h b
def _root_.Cone.Sector.boseImplShape b x :=
  L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹
end
theorem _root_.bose [Cone.Costs] : Bose
    where
  laws := Nat.Primes.LocalModel.BoseImpl.boseLaws
  tends_μ M I hb f
    hf := by
    rename_i l b
    open Topology
      Real in
      rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integrable_map_iff] at hf
      rw [Function.Radial.negExp_eq, Function.Radial.negExp_me.integral_map]
      have pos := hb.eventually <| Filter.eventually_gt_atTop 0
      let g := f ∘ fun x => rexp (-x)
      have :
        l.Tendsto (fun i => ∫ x, g x ∂Function.radial_ν (I.boseImplF (M i)) ..)
          (𝓝 (I.mass * ∫ x, g x))
      rw [← ENNReal.toReal_ofReal I.mass_pos.le, smul_eq_mul.infer2.symm,
        MeasureTheory.integral_smul_measure.infer2.symm]
      apply hf.weak_of_Ioc (pos.mono fun i => Nat.Primes.LocalModel.regular .. |>.ν_le) _ _
      refine fun _ => bot_le.mul_le_of_le_one_left ?_
      simpa using ENNReal.ofReal_le_ofReal I.mass_le_one
      intro x y hxy
      rw [MeasureTheory.Measure.real, MeasureTheory.Measure.smul_apply, smul_eq_mul,
        Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal I.mass_pos.le,
        ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
      have d y :
        l.Tendsto (fun i => deriv (I.boseImplF (M i)) (b i * y.exp) - (M i).pot I 1 (b i)⁻¹)
          (𝓝 (I.mass * (y + 1))) := by
        have shape {x} (hx : 0 < x) :
          l.Tendsto (fun i => ((I.boseImplShape (M i)) (b i)) x) (𝓝 (I.mass * (x * x.log))) := by
          have := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1 + x))
          simp at this
          refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero_norm'
              (pos.mono fun i hi => ?_) this
          have hs := inv_pos.mpr hi
          have ht := hx.mul_pos hs
          let := M i
          have up := this.boseImplRatio_bound I hx ht hs
          have lo := this.boseImplRatio_bound I hx hs ht
          have := I.pot_scale this 1 hs hx
          simp at this
          rw [hx.ne'.log_mul hs.ne'] at up lo
          simp [Cone.Sector.boseImplShape]
          apply abs_le.mpr
          constructor <;> linarith
        apply
          tendsto_const_nhds.deriv_limit _
            (by
              simpa using!
                (hasDerivAt_id'.infer1.mul y.exp_pos.ne'.hasDerivAt_log).const_mul I.mass :)
            _ (shape y.exp_pos)
        filter_upwards [pos] with i hi using by
          refine ⟨(I.convex_pot (M i) (inv_pos.mpr hi)).sub ⟨convex_univ, by grind
              [smul_eq_mul, le_of_eq]⟩, HasDerivAt.fun_sub ?_ ?_⟩
          have e y : M.infer1.pot I y .. = I.boseImplF (M i) .. / b i
          have := I.pot_scale (M i) y (inv_pos.mpr hi) hi
          rw [hi.ne'.mul_inv_cancel₀] at this
          rw [Cone.Sector.boseImplF, this, hi.ne'.mul_div_cancel_left₀ _]
          simp_rw [e]
          simpa [hi.ne'] using!
            Nat.Primes.LocalModel.regular .. |>.diff _ |>.hasDerivAt.comp (rexp y)
                (hasDerivAt_id'.infer1.const_mul (b i)) |>.div_const
              (b i)
          simpa using! hasDerivAt_id' (rexp y) |>.mul_const _
        filter_upwards [y.exp_pos.lt_mem_nhds] with x hx using shape hx
      have := d y |>.sub (d x)
      rw [mul_sub.infer3.symm, add_sub_add_right_eq_sub] at this
      apply this.congr'
      filter_upwards [pos] with i hi
      rw [sub_sub_sub_cancel_right, MeasureTheory.Measure.real,
        Nat.Primes.LocalModel.regular.infer2 |>.ν_Ioc hi, ENNReal.toReal_ofReal]
      refine sub_nonneg.mpr <| Nat.Primes.LocalModel.regular.infer2 |>.mono_deriv ?_
      gcongr
      exact this.congr' <| pos.mono fun i hi => by
        simp [g, Nat.Primes.LocalModel.BoseImpl.μ_eq,
        Nat.Primes.LocalModel.regular.infer2 |>.zoom_eq hi, Function.Radial.negExp_me.integral_map]
  tends_seed_loss := Nat.Primes.LocalModel.BoseImpl.tends_seed_loss
