-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M178
noncomputable section
open Topology Matrix
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (B) [Field B] [CharZero B]
structure _root_.Nat.Primes.Trial p (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → Nat.Primes.LocalModel B p
  b : Ω → ℝ
  rate : u.degreeRate L b
  S : I → Cone.Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, u.Exposed L b (S i) d h (s i) (a i)
abbrev _root_.Nat.Primes.Trial.Sample (Ω : Type) :=
  (Ω × Nat.Primes.LocalModel.ι B) × ℝ
abbrev _root_.Nat.Primes.Trial.rear : Ultrafilter ℝ :=
  Ultrafilter.of Filter.atTop
variable {p Ω I J B} [Fintype I] [Fintype J] [DecidableEq J]
  (T : Nat.Primes.Trial B p Ω I J) (z : Nat.Primes.Trial.Sample B Ω)
abbrev _root_.Nat.Primes.Trial.full : Ultrafilter <| Nat.Primes.Trial.Sample B Ω :=
  Ultrafilter.bealTensor (T.u.degreeFlat B) Nat.Primes.Trial.rear
abbrev _root_.Nat.Primes.Trial.zoom :=
  T.b z.1.1
omit [Fintype I] in
theorem _root_.Nat.Primes.Trial.large : Filter.Tendsto T.zoom T.full Filter.atTop :=
  T.rate.1.comp
    ((Filter.tendsto_fst.mono_left Filter.curry_le_prod).comp
      (Filter.tendsto_fst.mono_left Filter.curry_le_prod))
def _root_.Nat.Primes.Trial.pos :=
  T.large.eventually (Filter.eventually_gt_atTop 0)
abbrev _root_.Nat.Primes.Trial.scores := fun ω i j => T.s i j / T.b ω
abbrev _root_.Nat.Primes.Trial.scene :=
  z.1.2.rearScene (T.L z.1.1) T.S T.d T.h z.2
abbrev _root_.Nat.Primes.Trial.raw :=
  T.L.degreePlain T.b T.s
abbrev _root_.Nat.Primes.Trial.cost M :=
  T.u.multiCost T.L T.S T.d T.h M
def _root_.Nat.Primes.Trial.diff (M : T.L.Legs J I) z :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord
abbrev _root_.Nat.Primes.Trial.logp :=
  Real.log <| T.L z.1.1 |>.av p.val
theorem _root_.Nat.Primes.Trial.gain [DecidableEq I] M g (G : J → ℝ × _ → ℝ) :
    (∀ j, ContinuousAt (G j) (0, fun i => T.a i j)) →
      T.u.Bonus T.L T.b T.s M g →
        (∀ᶠ ω in T.u,
            ∀ j,
              Monotone (Function.degreeNet (T.scores ω) (g ω) j) ∧
                ∀ d (n : ℕ) [NeZero n],
                  G j (1 / T.b ω, fun i => d i / n / T.b ω) ≤ n.degreeMean d (g ω j)) →
          Ultrafilter.asymptoticConst _ (∑ j, G j (0, fun i => T.a i j)) ≤
            T.cost M - T.cost T.raw := by
  intro ct bonus ok
  have o M :
    Ultrafilter.asymptoticOuter _ Nat.Primes.Trial.rear (T.cost M - T.cost T.raw) =
      T.full.asymptoticMk (T.diff M)
  unfold Nat.Primes.Trial.cost Ultrafilter.multiCost
  rw [Ultrafilter.Asymptotic.mk_sub.infer2.symm, Ultrafilter.Asymptotic.pack_const.infer3.symm]
  apply Eq.trans.infer1 (Ultrafilter.pack_mk.infer2 fun i r => T.diff M (i, r))
  congr
  refine funext fun i => .symm ?_
  rw [Ultrafilter.Asymptotic.mk_eq_const]
  let L := T.L i.1
  have this N :
    Filter.atTop.Tendsto
        (fun r =>
          ((i.2.rearScene L T.S T.d T.h r).body N).ord -
            r * (L.rearRows i.2 T.S).base) <|
      𝓝 <|
        L.rearFront i.2 T.d T.h N |>.cost
          (Function.Each.envPi fun i => (Cone.Sector.atom (T.S i)) _)
  apply
    (Cone.Rows.costsTendsto_cost (Nat.Primes.LocalModel.rearRows ..)
        (Plane.sep_tap.infer1.add_right _)).congr
  simp [Cone.PriceModel.Scene.body, Cone.PriceModel.Scene.base, Nat.Primes.LocalModel.ι.rearScene,
    Cone.PriceModel.Body.backed, add_assoc, add_comm, add_left_comm]
  apply ((this.infer1.sub this.infer1).mono_left Ultrafilter.of_le.infer1).congr
  exact fun r => sub_sub_sub_cancel_right.infer3
  have sqz : Filter.Tendsto (fun z => √(T.zoom z) * T.logp z) T.full <| 𝓝 0
  let ⟨C, hC⟩ := T.rate.2
  apply
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((Real.tendsto_sqrt_atTop.comp T.large).const_div_atTop _) tendsto_const_nhds
  filter_upwards [T.pos,
    ((Filter.tendsto_fst.mono_left Filter.curry_le_prod).comp
          (Filter.tendsto_fst.mono_left Filter.curry_le_prod)).eventually
      hC] with
    z hz h
  simpa [Function.comp_apply, div_le_iff₀' <| Real.sqrt_pos.mpr hz, mul_assoc.infer3.symm,
    Real.mul_self_sqrt hz.le, neg_le] using h
  exact
    Filter.Eventually.of_forall fun z =>
      mul_nonpos_of_nonneg_of_nonpos Real.sqrt_nonneg.infer1 <|
        Real.log_nonpos (by simp) T.L.infer1.av_p_lt.le
  let good z (r : PNat × (J → FnN I)) :=
    (T.scene z).Good (T.scores z.1.1) (1 / T.zoom z) r.1.val r.2
  let r z := Classical.epsilon (good z)
  have hr : ∀ᶠ z in T.full, good z (r z)
  refine T.pos.mono fun z hz => Classical.epsilon_spec ?_
  let ⟨n, ⟨hn, D, hd⟩⟩ :=
    T.scene z |>.good (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
  exact .intro ⟨.mk n hn, D⟩ hd
  let frac j i z := (r z).2 j i / (r z).1.val / T.zoom z
  have scale i j : Filter.Tendsto (frac j i) T.full <| 𝓝 <| T.a i j
  have auxLemma s (hs : 0 ≤ s) :
    T.cost (T.L.degreePlain T.b s) =
      ∑ i, T.u.oneCost T.L T.b (T.S i) T.d T.h (s i)
  unfold Ultrafilter.oneCost
  refine Ultrafilter.Asymptotic.mk_sum.infer2.symm ▸ Ultrafilter.Asymptotic.mk_congr
      ((Beal.eventually_tensor |>.mpr) ?_)
  filter_upwards [T.rate.1.eventually <| Filter.eventually_ge_atTop 0] with ω hb
  refine Filter.Eventually.of_forall fun k => ?_
  let L := T.L ω
  exact
    by
    have hb1 i : (L.oneBody k T.d T.h fun j => s i j / T.b ω).Sep :=
      Plane.sep_tap.infer1 |>.add_right _
    erw [← Cone.Costs.cost_pi.infer1 hb1]
    congr
    simp only [Function.degreePlain, Cone.PriceModel.Leg.place_sum, Nat.Primes.LocalModel.oneBody,
      Cone.PriceModel.Body.comap_add, Cone.PriceModel.Body.comap_sum,
      Cone.PriceModel.Body.comap_tap, Function.id_comp, Cone.PriceModel.Leg.comap_atSite,
      Finset.sum_add_distrib, ProbeCalculus.tap_pi, id_eq]
    rw [Finset.sum_comm]
    congr 1
    congr with i
    congr with j
    rw [Cone.PriceModel.Leg.comap_power]
    rfl
    exact (L.int.mul_mem (L.lab.scl_mem_int.mpr (div_nonneg hs.infer2 hb)) <| L.lift_av ·)
  classical
  let ⟨f, hf, h⟩ := T.ex i j
  have h0 : f 0 = 0 := by simpa using h.self_of_nhds.symm
  have h :
    ∀ᶠ t in 𝓝 0,
      ∃ v, Filter.Tendsto v T.full (𝓝 (f t)) ∧ ∀ᶠ z in T.full, -frac j i z * t ≤ v z
  filter_upwards [h, le_mem_nhds <| neg_lt_zero.mpr <| T.hs i j] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have : 0 ≤ s := fun u v => by
    have := T.hs
    simp [s, Pi.single_apply, ite_apply]
    grind
  refine
    ⟨_,
      add_zero (f t) ▸
          (by
              rw [Ultrafilter.Asymptotic.mk_eq_const.symm, ← o,
                (by
                  rw [auxLemma _ this, auxLemma _ fun u v => T.hs .. |>.le,
                    Finset.sum_sub_distrib.infer2.symm,
                    Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
                  simpa [s]
                  exact fun u _ hu => by simp [s, hu] :
                  T.cost (Function.degreePlain T.L T.b s) - T.cost T.raw =
                    Ultrafilter.asymptoticConst _ _),
                Ultrafilter.Asymptotic.outer_const] :
              Filter.Tendsto ..).add <|
        T.large.const_div_atTop 1,
      ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  rw [Nat.Primes.Trial.diff, sub_add, le_sub_iff_add_le']
  refine le_trans (le_rfl.add_le_add ?_) (hz.perturb fun i j => div_nonneg this.infer2 hp.le)
  simp [s, Pi.single_apply, ite_apply, add_div, ite_div]
  grind
  rw [tendsto_order]
  constructor
  intro b hb
  let ⟨t, ht, ⟨hp, ⟨r, hr, he⟩⟩⟩ :=
    tendsto_order.mp hf.tendsto_slope_zero_right |>.2 _ hb.neg_lt_neg |>.and
        (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds)) |>.exists
  filter_upwards [he,
    tendsto_order.mp hr |>.2 _ <| by
      apply hp.div_lt_iff₀.mp
      simpa [h0, div_eq_inv_mul] using ht] with
    x hx hxe
  exact neg_lt_neg_iff.mp (mul_lt_mul_iff_left₀ hp (hx.trans_lt hxe))
  intro b hb
  let ⟨t, ht, ⟨hp, ⟨r, hr, he⟩⟩⟩ :=
    tendsto_order.mp hf.tendsto_slope_zero_left |>.1 _ hb.neg_lt_neg |>.and
        (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds)) |>.exists
  filter_upwards [he,
    tendsto_order.mp hr |>.2 _ <|
      lt_div_iff_of_neg hp <| by simpa [h0, div_eq_inv_mul] using ht] with
    x hx hxe
  exact neg_lt_neg_iff.mp (mul_lt_mul_right_of_neg hp (hx.trans_lt hxe))
  let loss j z :=
    Nat.sceneLoss (r z).1.val ((r z).2 j) (1 / T.zoom z ^ 2) √(T.zoom z) <| T.logp z
  have lim j :=
    (ct j |>.tendsto.comp
          ((T.large.const_div_atTop 1).prodMk_nhds (tendsto_pi_nhds.mpr fun i => scale.infer2))).sub
      (by
        have one i := by
          simpa using
            ((T.large.const_div_atTop 3).mul (scale i j)).sub
              (sqz.mul ((scale i j).const_add 1))
        have := Finset.univ.tendsto_finsetSum fun i _ => one i
        rw [Finset.sum_const_zero] at this
        exact this.congr' <| T.pos.mono fun z hz => by
          have := (r z).1.2
          unfold loss
          rw [Nat.sceneLoss, Finset.sum_div]
          apply rfl.sum_congr
          unfold frac
          field_simp
          grind : Filter.Tendsto (loss j) T.full <| 𝓝 0)
  have :=
    ((Finset.univ.tendsto_finsetSum fun j _ => lim j).sub (T.large.const_div_atTop 1)).sub
      (by
        simpa [Plane.sceneBudget] using
          Finset.univ.tendsto_finsetSum fun j _ =>
            Finset.univ.tendsto_finsetSum fun _ _ =>
              (Real.boseCost_tendsto_atTop (Dist.dist T.d (T.h j))).comp T.large :
        Filter.Tendsto (fun z => Plane.sceneBudget I T.d T.h <| T.zoom z) T.full <| 𝓝 0)
  simp only [sub_zero] at this
  rw [Ultrafilter.Asymptotic.outer_le.symm, Ultrafilter.Asymptotic.outer_const, o, ←
    Ultrafilter.Asymptotic.mk_eq_const.mpr this]
  refine Ultrafilter.Asymptotic.mk_mono <| Beal.eventually_tensor.mpr <|
      Beal.eventually_tensor.mpr ?_
  filter_upwards [T.rate.1.eventually <| Filter.eventually_gt_atTop 0, ok,
    Beal.eventually_tensor.mp bonus, by assumption] with ω hp ok bonus hr
  let L := T.L ω
  let ⟨x, hx⟩ := L.onto.infer1 <| Real.exp_pos <| -(1 / T.b ω ^ 2)
  filter_upwards [L.eventually_mem_S <|
      L.mem_O_of_lt <| by
        rw [hx, Real.exp_lt_one_iff, neg_lt_zero]
        positivity,
    L.tendsto_threshold.eventually <| ge_mem_nhds (Real.exp_pos (-T.b ω)), bonus, hr] with k
    hi he bonus hr
  filter_upwards [hr] with y hz
  rw [Nat.Primes.Trial.diff, sub_le_iff_le_add,
    sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub, add_comm.infer1,
    sub_add_eq_add_sub.infer3.symm]
  refine
    le_trans (le_rfl.add_le_add (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..) le_rfl)) <|
      hz.gain hp ((L.S_le_O k).trans L.O_le_int) ?_ (by positivity) (by solve_by_elim) p.property
        L.av_p_lt (Real.sqrt_pos.mpr hp) _ _ (fun j => Degree.load_net .. |>.mpr (bonus j))
        fun j => ok j
  exact (fun n G => by
    let z i x := (G.val i).val *ᵥ L.lift k ∘ x
    have hz i x r : z i x r ∈ L.S k
    unfold z Matrix.mulVec
    exact L.S k |>.sum_mem fun s _ => L.S k |>.mul_mem ((G.2 i).2 ..) <| L.lift_mem.infer1
    let g i :=
      Equiv.ofBijective (fun x => L.red k ∘ z i x)
        (Finite.injective_iff_bijective.mp
          (by
            refine fun x y he => funext fun r => ?_
            rw [← L.red_lift <| x r, ← L.red_lift <| y r,
              L.red_eq_iff L.lift_mem.infer1 <| L.lift_mem.infer1]
            have b s := L.red_eq_iff (by solve_by_elim) (by solve_by_elim) (he.congrFun s)
            have : L.av (((G.val i)⁻¹.val *ᵥ (z i x - z i y)) r) ≤ L.threshold k
            unfold Matrix.mulVec
            exact L.ultra.av_sum_le (L.threshold_pos k) fun j _ => by
              rw [map_mul]
              exact Trans.trans (mul_le_of_le_one_left L.av.nonneg.infer1 ((G.2 i).1.2 ..)) (b j)
            simpa [Matrix.mulVec_sub, z] using this))
    let := Equiv.piComm fun (_ : Fin n) (_ : I) => L.R k
    refine
      ⟨this.trans ((Equiv.piCongrRight g).trans this.symm), ?_, fun x i s =>
        Trans.trans (L.red_eq_iff (hz i _ s) L.lift_mem.infer1 L.red_lift.infer1.symm) he⟩
    simp [Cone.PriceModel.Scene.copies_base]
    apply add_le_add.infer1 <| Cone.PriceModel.Body.tap_mono _ _ (by simp)
    simp [Cone.PriceModel.Body.degreeCopies, Nat.Primes.LocalModel.ι.rearScene,
      ← Cone.PriceModel.Body.view_join]
    exact Cone.PriceModel.bodyView_mono _ fun a x y he s a' ha i hi => by
      exact
      (g i).injective (funext (he · a' ha i hi))
        s)
          -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Degree.penaltyTheory [Bose] : Degree.PenaltyTheory := ⟨fun B _ _
    {p Ω} u L b rate _ _ A c S Z d h s hd hs pen G ct
    ok => by
    let T : p.Trial B Ω Unit Unit :=
      .mk u L b rate S d.coneUp h.coneUp s hs (fun _ _ => (h - d) * S.mass / s)
        fun _ =>
        by
        have auxLemma s :
          0 < s () →
            u.oneCost L b S d.coneUp h.coneUp s =
              u.asymptoticPack.infer1 fun ω =>
                (L ω |>.ask S d.coneUp h.coneUp <| s .. / b ω).len
        intro
        refine
          Eq.trans
            (Eq.trans ?_
              (u.pack_mk _ fun ω i =>
                  (L ω).queryBody .id d.coneUp h.coneUp (s () / b ω) i |>.cost
                    (S.atom _)).symm)
            ?_
        simp [Ultrafilter.oneCost, Nat.Primes.LocalModel.queryBody,
          Nat.Primes.LocalModel.queryLeg, Nat.Primes.LocalModel.powerLeg]
        rfl
        apply Ultrafilter.Asymptotic.pack_congr
        filter_upwards [rate.1.eventually <| Filter.eventually_ge_atTop 0] with ω hω
        rw [Nat.Primes.LocalModel.ask, Nat.Primes.LocalModel.query_def,
          Ultrafilter.Series.probeCalculusValid.len_ofBody.infer1
            (LE.le.valid_query (by positivity))]
        rintro ⟨⟩
        let s : FnR Unit := s
        have hh := sub_pos.mpr hd
        let H : FnR Unit := fun _ => h - d
        have := (Function.segreExposure H s (by solve_by_elim) () hh hs).2.const_mul S.mass
        rw [(by
            rw [inv_div.infer2.symm, ← LT.lt.logHaar_integral_Ioi_inv <| by positivity, ←
              MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici.symm,
                  measurableSet_Ici.integral_indicator.symm]
            exact MeasureTheory.integral_congr_ae <| Profile.logHaar_ae_pos.mono fun r hr => by
              simp [Function.segreLoad, Function.roof, hr.div_le_iff₀, hh.div_le_iff₀',
              Set.indicator] :
            ∫ r, Function.segreLoad (fun _ => h - d) s .. ∂Profile.logHaar = (h - d) / s ()),
          mul_neg, mul_div_assoc.infer3.symm, mul_comm S.mass] at this
        refine ⟨_, this, (lt_mem_nhds <| neg_lt_zero.mpr hs).mono fun t ht => ?_⟩
        let t' := s + Pi.single () t
        have : 0 < t' ()
        simpa [t'] using by linarith
        refine congrArg₂ _ (auxLemma t' this) (auxLemma s hs) |>.trans <|
            map_sub.infer3 |>.symm.trans ?_
        apply Eq.trans _ Ultrafilter.Asymptotic.outer_const.infer3
        rw [←
          Ultrafilter.Asymptotic.mk_eq_const.mpr <|
            Bose.tends_μ L S rate.1
              ((H.radial_roof t' (by grind)).logIntegrable_sub (H.radial_roof s (by grind)) _
                fun _ hr => by simpa using H.roof_lip s _ t 0 hr),
          Ultrafilter.Asymptotic.pack_const.infer3.symm]
        exact Ultrafilter.Asymptotic.pack_congr <| (rate.1.eventually
            <| Filter.eventually_gt_atTop 0).mono fun ω hω => by
          have «cap» := L ω |>.bose
          simp [Function.roof, max_comm (0 : ℝ)]
          rw [MeasureTheory.integral_sub («cap».integrable_hinge _ _ _ this)
              («cap».integrable_hinge _ _ _ hs),
            map_sub, ← «cap».cap_ask _ _ _ hω this, ← «cap».cap_ask _ _ _ hω hs,
            Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, sub_sub_sub_cancel_right, Cone.up_sub,
            add_sub_cancel]
    have := rate.1.eventually <| Filter.eventually_gt_atTop 0
    let g ω (_ : Unit) (k : FnN Unit) := -pen ω (k ())
    have model :=
      T.gain
        (fun q _ =>
          Cone.PriceModel.legSeries _
            (fun v => (L q.1).lab.scl (s / b q.1) * (L q.1).lift q.2 (v ())) (pen q.1))
        g (fun _ q => -G (q.1, q.2 ())) (by fun_prop)
        (by
          apply Beal.eventually_tensor |>.mpr
          filter_upwards [ok, this] with ω hw hb
          refine .of_forall fun i _ k => ?_
          simp [g]
          exact
            (hw.2.2.2.1.gen_series
                  (fun x =>
                    L ω |>.lab.int.mul_mem ((L ω).lab.scl_mem_int.mpr (by positivity))
                      ((L ω).lift_av _))
                  hw.2.2.2.2.1).mem
              _)
        (by
          filter_upwards [ok, this] with ω hw hb
          intro j
          constructor
          intro k k' h
          simp only [Function.degreeNet, Fintype.sum_unique]
          exact
            sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.infer1) (by positivity))
              (neg_le_neg (hw.2.2.2.2.1 (h ())))
          refine fun d n _ => le_trans (neg_le_neg (hw.2.2.2.2.2 ..)) ?_
          rw [Finset.expect_neg_distrib.infer2.symm]
          exact
            (Fintype.expect_equiv Equiv.piUnique.infer1 (g ω j <| Nat.degreeKeys.degreeParts · 0)
                _ (by solve_by_elim)).ge)
    rw [Fintype.sum_unique, map_neg, neg_le, neg_sub] at model
    rw [Ultrafilter.Asymptotic.outer_le.symm, map_add, Ultrafilter.Asymptotic.outer_const]
    apply le_trans _ (le_rfl.add_le_add model)
    erw [add_sub_assoc.infer3.symm, le_sub_iff_add_le]
    apply le_of_le_of_eq _ add_zero.infer1
    rw [←
      Ultrafilter.Asymptotic.mk_eq_zero.mpr <|
        ((Real.boseCost_tendsto_atTop (Dist.dist d.coneUp h.coneUp)).comp rate.1).comp
          (Filter.tendsto_fst.mono_left Filter.curry_le_prod)]
    simp [Ultrafilter.Asymptotic.outer_mk, Ultrafilter.multiCost]
    refine Ultrafilter.Asymptotic.mk_mono <| Beal.eventually_tensor |>.mpr ?_
    filter_upwards [ok, this] with ω hw hb
    have := hs.le.div_nonneg hb.le
    let M' := L ω
    let u := M'.lab.scl <| s / b ω
    have hzO x : Z ω x / u ∈ M'.O
    apply M'.mem_O_of_lt
    rw [map_div₀, M'.lab.av_scl, div_lt_one Real.exp_pos.infer1]
    grind
    filter_upwards [Filter.eventually_all.mpr fun xc => M'.eventually_mem_S (hzO xc),
      M'.tendsto_threshold.eventually (ge_mem_nhds (Real.exp_pos (-b ω)))] with i hi hb'
    have eY Y : Function.Each.envPi (S.atom Y) = S.atom (Unit → Y) :=
      Cone.Env.ext fun _ _ _ => ⟨fun h e => funext (by solve_by_elim), by tauto⟩
    simp [Function.degreePlain, T, eY]
    apply
      S.penaltyTransfer _ hw.1 _ hw.2.1
        (fun x => M'.lab.int.mul_mem (M'.lab.scl_mem_int.mpr this) <| M'.lift_av _) hw.2.2.2.1
        hw.2.2.2.2.1 hb
        (fun t => Equiv.subRight fun _ => M'.red i <| t / u : B → Equiv.Perm (Unit → M'.R i))
        ?_ ..
    refine fun x => hw.2.2.1 x |>.le.trans ?_
    simpa
    intro x v
    nth_rw 1 [← mul_div_cancel₀ (Z ω x) (M'.lab.scl_ne_zero _)]
    rw [mul_sub.infer3.symm, mul_sub.infer3.symm, map_mul]
    refine
      Trans.trans (mul_le_of_le_one_left (by positivity) (M'.lab.scl_mem_int.mpr this))
        (le_trans ?_ hb')
    rw [← M'.red_eq_iff ((M'.S i).sub_mem (M'.lift_mem _) (by solve_by_elim)) (M'.lift_mem _),
      M'.red_sub (M'.lift_mem _) (by solve_by_elim), M'.red_lift, M'.red_lift]
    rfl⟩
