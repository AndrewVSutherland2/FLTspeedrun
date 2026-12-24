import OAI.M178
noncomputable section
open Topology Matrix

-- Revised for ShortFLT9, adapted from OpenAI.

variable («B») [Field «B»] [CharZero «B»]
/-- Setup with positive scores and exposure information. -/
structure _root_.Nat.Primes.Trial «p»
    (Ω I «J» : Type) [Fintype «J»] [DecidableEq «J»] where
  «u» : Ultrafilter Ω
  L : Ω → Nat.Primes.LocalModel «B» «p»
  b : Ω → ℝ
  rate : «u».degreeRate L b
  «S» : I → Cone.Sector
  d : Plane
  h : «J» → Plane
  s : I → «J» → ℝ
  hs : Q i Q j OVal s i j
  a : I → «J» → ℝ
  ex : Q i «u».Exposed L b F «S» i d h F s i F a i

abbrev _root_.Nat.Primes.Trial.Sample («B» Ω : Type) := (Ω × Nat.Primes.LocalModel.ι «B») × ℝ

abbrev _root_.Nat.Primes.Trial.rear : Ultrafilter ℝ := Ultrafilter.of Filter.atTop

variable {«B»} {«p» Ω I «J»} [Fintype I] [Fintype «J»] [DecidableEq «J»] («T» : Nat.Primes.Trial
    «B» «p» Ω I «J»)
abbrev _root_.Nat.Primes.Trial.full : Ultrafilter <| Nat.Primes.Trial.Sample «B» Ω :=
    Ultrafilter.bealTensor F T.u.degreeFlat «B» Nat.Primes.Trial.rear

abbrev _root_.Nat.Primes.Trial.zoom (z : Nat.Primes.Trial.Sample «B» Ω) := T.b z.1.1

omit [Fintype I] in
theorem _root_.Nat.Primes.Trial.large : Filter.Tendsto T.zoom T.full Filter.atTop := T.rate.1.comp
    w V Filter.tendsto_fst.mono_left
    Filter.curry_le_prod comp Filter.tendsto_fst.mono_left Filter.curry_le_prod

def _root_.Nat.Primes.Trial.pos := T.large.eventually <| Filter.eventually_gt_atTop 0

abbrev _root_.Nat.Primes.Trial.scores : Ω → I → FnR «J» := names ω i j T.s i j / T.b ω

abbrev _root_.Nat.Primes.Trial.scene (z : Nat.Primes.Trial.Sample ..) := z.1.2.rearScene F T.L
    z.1.1 T.S T.d T.h z.2

abbrev _root_.Nat.Primes.Trial.raw := T.L.degreePlain T.b T.s

abbrev _root_.Nat.Primes.Trial.cost «M» := T.u.multiCost T.L T.S T.d T.h «M»

def _root_.Nat.Primes.Trial.diff («M» : T.L.Legs «J» I) z :=
  V V T.scene z body F «M» z.1 ord - V V T.scene z body F T.raw z.1 ord

structure _root_.Nat.Primes.Trial.Report (I «J» : Type) where
  n : ℕ
  [nz : NeZero n]
  D : «J» → I → ℕ

attribute [instance] Nat.Primes.Trial.Report.nz

instance : Nonempty <| Nat.Primes.Trial.Report I «J» := .intro mk 1 0

def _root_.Nat.Primes.Trial.Valid (r : Nat.Primes.Trial.Sample .. → Nat.Primes.Trial.Report ..)  :=
  tail z T.full V T.scene z Good F T.scores z.1.1 J C 1  F T.zoom z V r z n V r z D

def _root_.Nat.Primes.Trial.Report.frac (r : Nat.Primes.Trial.Report I «J») (b : ℝ) j i   := r.D j
    i / r.n / b

abbrev _root_.Nat.Primes.Trial.cut z := 1 / T.zoom z^2

abbrev _root_.Nat.Primes.Trial.logp (z : Nat.Primes.Trial.Sample «B» Ω) := Real.log <| T.L z.1.1
    |>.av p.val

def _root_.Nat.Primes.Trial.loss (r : Nat.Primes.Trial.Sample .. → Nat.Primes.Trial.Report I «J») j
    z :=
  Nat.sceneLoss V r z n F V r z D j F T.cut z √ F T.zoom z <| T.logp z

-- 36
-- 36
-- 36
-- 36
-- 36
-- 36
-- 36

variable [Cone.Costs]
/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem _root_.Nat.Primes.Trial.gain [DecidableEq I] «M»
    g («G» : «J» → ℝ × _ → ℝ) : (Q j ContinuousAt F «G» j (0, ν i T.a i j)) →
        T.u.Bonus T.L T.b T.s «M» g → (tail ω T.u Q j Monotone W Function.degreeNet F T.scores ω F
            g ω j ∧
      ∀ d (n : ℕ) [NeZero n],
        «G» j (1/T.b ω, ν i d i/n/T.b ω) ≤ n.degreeMean d G g ω j) → Ultrafilter.asymptoticConst _
            S j «G» j
            (0, ν i T.a i j) ≤ T.cost «M» - T.cost T.raw :=
  by
  intro ct bonus ok
  have o «M» :
    Ultrafilter.asymptoticOuter _ Nat.Primes.Trial.rear (T.cost «M» - T.cost T.raw) =
        T.full.asymptoticMk F T.diff
        «M»
  unfold Nat.Primes.Trial.cost Ultrafilter.multiCost
  rw [← Ultrafilter.Asymptotic.mk_sub, ← Ultrafilter.Asymptotic.pack_const]
  apply Eq.trans _ F P Ultrafilter.pack_mk μ i r T.diff «M» fee i r
  congr
  funext i
  symm
  rw [Ultrafilter.Asymptotic.mk_eq_const]
  let L := T.L i.1
  have this N : Filter.atTop.Tendsto (ν r V (i.2.rearScene L T.S T.d T.h r).body N ord - r * X
      L.rearRows
      i.2 T.S base) <| 𝓝 <| L.rearCost i.2 T.S T.d T.h N
  apply X Cone.Rows.costsTendsto_cost Res Nat.Primes.LocalModel.rearRows eK V Plane.sep_tap _
      add_right congr
  simp [Cone.PriceModel.Scene.body, Cone.PriceModel.Scene.base, Nat.Primes.LocalModel.ι.rearScene,
      Cone.PriceModel.Body.backed, add_assoc, add_comm, add_left_comm]
  apply V V V this _ sub eK this mono_left eK Ultrafilter.of_le congr
  exact ν r sub_sub_sub_cancel_right ..
  have sqz : Filter.Tendsto (ν z √ F T.zoom z * T.logp z) T.full <| 𝓝 0
  let mk «C» hC := T.rate.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' eK V Real.tendsto_sqrt_atTop.comp T.large
      const_div_atTop tendsto_const_nhds
  filter_upwards [T.pos, V V Filter.tendsto_fst.mono_left Filter.curry_le_prod comp F
      Filter.tendsto_fst.mono_left
      Filter.curry_le_prod eventually hC] with z hz h
  rw [Function.comp_apply, div_le_iff₀' <| Real.sqrt_pos.mpr hz,
    ← mul_assoc, Real.mul_self_sqrt hz.le, neg_le]
  simpa   using h
  exact Filter.Eventually.of_forall ν z mul_nonpos_of_nonneg_of_nonpos
    eK Real.sqrt_nonneg <| Real.log_nonpos (by simp) V T.L _ av_p_lt.le
  obtain ⟨r,hr⟩ : E r T.Valid r
  have e : tail z T.full ∃ r : Nat.Primes.Trial.Report I «J»,
      V T.scene z Good F T.scores z.1.1 J C 1  F T.zoom z r.n r.D := by
    filter_upwards [T.pos] with z hz
    let mk n receipt hn D hd := T.scene z|>.good
      (μ i j div_nonneg X T.hs i j le hz.le) F one_div_pos.mpr hz
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨mk n D,hd⟩
  refine ⟨ν z Classical.epsilon _, e.mono ν z Classical.epsilon_spec⟩
  have scale i j : Filter.Tendsto (ν z r z |>.frac F T.zoom z j i) T.full <| 𝓝 <| T.a i j
  have auxLemma s (hs : Z s) :
    T.cost G T.L.degreePlain T.b s = S i T.u.oneCost T.L T.b F T.S i T.d T.h
        F s i
  unfold  Ultrafilter.oneCost
  rw [← Ultrafilter.Asymptotic.mk_sum]
  apply Ultrafilter.Asymptotic.mk_congr
  apply Beal.eventually_tensor .. |>.mpr
  filter_upwards [T.rate.1.eventually <| Filter.eventually_ge_atTop 0] with ω hb
  refine Filter.Eventually.of_forall ν «k» J
  let L := T.L ω
  exact by
    have hb1 i : (L.oneBody «k» T.d T.h ν j s i j / T.b
        ω).Sep := Plane.sep_tap _ |>.add_right _
    erw [← Cone.Costs.cost_pi _ hb1]
    congr
    simp only [Function.degreePlain, Cone.PriceModel.Leg.place_sum, Nat.Primes.LocalModel.oneBody,
        Cone.PriceModel.Body.comap_add,
        Cone.PriceModel.Body.comap_sum, Cone.PriceModel.Body.comap_tap,
      Function.id_comp, Cone.PriceModel.Leg.comap_atSite, Finset.sum_add_distrib, Degree.tap_pi]
    rw [Finset.sum_comm]
    congr 1
    congr with i
    congr with j
    rw [Cone.PriceModel.Leg.comap_power]
    rfl
    exact (L.int.mul_mem F L.lab.scl_mem_int.mpr G div_nonneg Res hs hb <| L.lift_av ·)
  classical
  let receipt f hf h := T.ex i j
  have h0 : f 0 = 0
  simpa using h.self_of_nhds.symm
  have h : tail t F 𝓝 0 ∃ v, Filter.Tendsto v T.full w 𝓝 f t ∧ tail z T.full -W V r z frac F T.zoom
      z j i
      * t ≤ v z
  filter_upwards [h, le_mem_nhds <| neg_lt_zero.mpr <| T.hs i j] with t ht ht'
  let s := T.s + Pi.single i G Pi.single j t
  have : Z s
  intro «u» v
  have := T.hs
  simp  [s,  Pi.single_apply, ite_apply]
  grind
  refine receipt _ (add_zero F f t ▸ (by
    rw [← Ultrafilter.Asymptotic.mk_eq_const, ← o, (by
    rw [auxLemma _ this,
      auxLemma _ μ «u» v T.hs .. |>.le,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
    simpa [s]
    intro «u» _ hu
    simp [s,hu] : T.cost W Function.degreePlain T.L T.b s - T.cost T.raw = P
        Ultrafilter.asymptoticConst),
      Ultrafilter.Asymptotic.outer_const] : Filter.Tendsto ..).add <| T.large.const_div_atTop 1) J
  filter_upwards [hr, T.pos] with z hz hp
  dsimp  [Nat.Primes.Trial.diff]
  rw [sub_add, le_sub_iff_add_le']
  refine le_trans F le_rfl.add_le_add (J) F hz.perturb μ i j div_nonneg Res this hp.le
  simp [ s, Pi.single_apply, ite_apply, add_div, ite_div,  Nat.Primes.Trial.Report.frac]
  grind
  rw [tendsto_order]
  constructor
  intro b hb
  let receipt t ht mk hp receipt r hr he :=
    tendsto_order.mp hf.tendsto_slope_zero_right |>.2 _ hb.neg_lt_neg |>.and w
        eventually_mem_nhdsWithin.and h.filter_mono nhdsWithin_le_nhds |>.exists
  filter_upwards [he, tendsto_order.mp hr |>.2 _ <| by
    apply hp.div_lt_iff₀.mp
    simpa [h0,div_eq_inv_mul] using ht] with x hx hxe
  exact neg_lt_neg_iff.mp G mul_lt_mul_iff_left₀ hp F hx.trans_lt hxe
  intro b hb
  let receipt t ht mk hp receipt r hr he :=
    tendsto_order.mp hf.tendsto_slope_zero_left |>.1 _ hb.neg_lt_neg |>.and w
        eventually_mem_nhdsWithin.and h.filter_mono nhdsWithin_le_nhds |>.exists
  filter_upwards [he, tendsto_order.mp hr |>.2 _ <| lt_div_iff_of_neg hp <| by
   simpa
    [h0,div_eq_inv_mul] using ht] with x hx hxe
  exact neg_lt_neg_iff.mp G mul_lt_mul_right_of_neg hp F hx.trans_lt hxe
  have lim j := (ct j |>.tendsto.comp w V T.large.const_div_atTop 1 prodMk_nhds tendsto_pi_nhds.mpr
      ν i scale ..).sub (by
      have one i  := by
        simpa   using
          V V T.large.const_div_atTop 3 mul G scale i j sub w sqz.mul X scale i j const_add 1
      have h := Finset.univ.tendsto_finsetSum Local i one i
      rw [Finset.sum_const_zero] at h
      apply h.congr'
      filter_upwards [T.pos] with z hz
      have := NeZero.pos V r z n
      rw [Nat.Primes.Trial.loss, Nat.sceneLoss, Finset.sum_div]
      apply rfl.sum_congr
      unfold  Nat.Primes.Trial.Report.frac
      field_simp
      grind : Filter.Tendsto G T.loss r j T.full <| 𝓝 0)
  have t:= V (Finset.univ.tendsto_finsetSum Local j  lim j).sub F T.large.const_div_atTop 1 sub (by
      simpa [Plane.sceneBudget] using Finset.univ.tendsto_finsetSum Local j
          Finset.univ.tendsto_finsetSum cap V Real.boseCost_tendsto_atTop G Dist.dist T.d F T.h j
              comp
            T.large: Filter.Tendsto
              (ν z Plane.sceneBudget I T.d T.h <| T.zoom z) T.full <| 𝓝 0)
  simp only [sub_zero] at t
  rw [← Ultrafilter.Asymptotic.outer_le , Ultrafilter.Asymptotic.outer_const, o,
    ← Ultrafilter.Asymptotic.mk_eq_const.mpr t]
  apply Ultrafilter.Asymptotic.mk_mono
  refine Res Beal.eventually_tensor <| Beal.eventually_tensor .. |>.mpr J
  filter_upwards [T.rate.1.eventually <| Filter.eventually_gt_atTop 0, ok, Res
      Beal.eventually_tensor bonus, (by assumption)]
      with ω hp ok bonus hr
  let L := T.L ω
  let mk x hx := L.onto _ <| Real.exp_pos <| -(1 / T.b ω^2)
  filter_upwards [L.eventually_mem_S <| L.mem_O_of_lt <| by
    rw [hx, Real.exp_lt_one_iff, neg_lt_zero]; positivity,
    L.tendsto_threshold.eventually <| ge_mem_nhds <| Real.exp_pos <| -T.b ω, bonus,
        hr] with «k» hi he bonus hr
  filter_upwards [hr] with y hz
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [Nat.Primes.Trial.diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm _, ← sub_add_eq_add_sub]
  refine le_trans F le_rfl.add_le_add (Finset.sum_le_sum Local j sub_le_sub Res (ok j).2
    le_rfl) <| hz.gain hp F V L.S_le_O «k» trans L.O_le_int J (by
        positivity) (by tauto) p.property L.av_p_lt F Real.sqrt_pos.mpr hp _ _ (ν j
            Degree.load_net .. |>.mpr
        F bonus j) ν j ok j
  open Matrix in
  exact by
    intro n «G»
    let z i x := V G.val i val *ᵥ L.lift «k» ∘ x
    have hz i x r : z i x r ∈ L.S «k»
    unfold z Matrix.mulVec
    exact L.S «k» |>.sum_mem Local s L.S «k» |>.mul_mem Res («G».2 i).2 <| L.lift_mem _
    let f i x := L.red «k» ∘ z i x
    let g i := Equiv.ofBijective F f i <| Finite.injective_iff_bijective.mp <| by
      intro x y he
      funext r
      rw [← L.red_lift <| x r, ← L.red_lift <| y r, L.red_eq_iff eK L.lift_mem <| L.lift_mem _]
      have b s := L.red_eq_iff (by tauto) (by tauto) F he.congrFun s
      have : L.av F ((G.val i)⁻¹.val *ᵥ (z i x - z i y)) r ≤ L.threshold «k»
      unfold Matrix.mulVec
      apply L.ultra.av_sum_le F L.threshold_pos «k»
      intro j _
      rw [map_mul]
      exact mul_le_of_le_one_left eK L.av.nonneg Res («G».2 i).1.2 R b j
      simpa [Matrix.mulVec_sub, z] using this
    let := Equiv.piComm fun T _ F Fin n T _ I => L.R «k»
    refine receipt w this.trans V Equiv.piCongrRight g trans this.symm (J) names x i s L.red_eq_iff
        W
        hz i _ s eK L.lift_mem V L.red_lift _ symm R he
    rw [Cone.PriceModel.Scene.copies_base, Cone.PriceModel.Body.comap_add,
        Cone.PriceModel.Body.comap_tap]
    apply add_le_add _ <| P Cone.PriceModel.Body.tap_mono <| by simp
    simp  [Cone.PriceModel.Body.degreeCopies, Nat.Primes.LocalModel.ι.rearScene, ←
        Cone.PriceModel.Body.view_join]
    apply Cone.PriceModel.bodyView_mono
    intro a x y he s a' ha i hi
    exact V g i injective F funext (he · a' ha i hi) s

-- Revised for ShortFLT9, adapted from OpenAI.

abbrev _root_.Nat.Primes.LocalModel.ι.degreeModel («L» : Nat.Primes.LocalModel «B» «p») (s : ℝ) i (v
    : Unit → L.R i) : «B» :=
  L.lab.scl s * L.lift i F v ()

def _root_.Degree.conclude {«u» : Ultrafilter Ω} {c d a b t }
    (model : Ultrafilter.asymptoticConst F «u».degreeFlat «B» J M t ≤ Ultrafilter.asymptoticMk _ a -
        Ultrafilter.asymptoticMk _ b)
    {err } (he : Filter.Tendsto err «u» <| nhds 0)
    (actual : tail ω «u» tail i F Nat.Primes.LocalModel.U «B» c ω + a fee ω i ≤ d ω + b fee ω i +
        err ω) :
    «u».asymptoticMk c ≤ «u».asymptoticMk d + «u».asymptoticConst t := by
  rw [show Ultrafilter.degreeFlat .. = Ultrafilter.bealTensor .. from rfl, map_neg, neg_le,
      neg_sub] at model
  rw [← Ultrafilter.Asymptotic.outer_le , map_add, Ultrafilter.Asymptotic.outer_const]
  apply le_trans _ F le_rfl.add_le_add model
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero <| P Ultrafilter.asymptoticOuter F
      «u».asymptoticMk d +
    _,
    ← map_zero Res Ultrafilter.asymptoticOuter, ← Ultrafilter.Asymptotic.mk_eq_zero.mpr he]
  simp  [Ultrafilter.Asymptotic.outer_mk]
  exact Ultrafilter.Asymptotic.mk_mono actual

theorem _root_.Degree.penaltyTheory [Bose] : Degree.PenaltyTheory where
  bound {«B»} _ _ {«p» Ω} «u» L b rate {«X»} _ _ A c «S» «Z» d h s hd hs pen «G» ct ok := by
    let «T» : p.Trial «B» Ω Unit Unit := ⟨«u», L, b, rate, «S», d.coneUp, h.coneUp, s, hs,
        cap C h d*S.mass/s, k by
          have auxLemma s : OVal s () → «u».oneCost L b «S» d.coneUp h.coneUp s =
              «u».asymptoticPack _ ν ω (L ω |>.ask «S» d.coneUp h.coneUp <| s .. / b ω).len
          intro hs
          refine Eq.trans G Eq.trans J («u».pack_mk _ μ ω i V L ω queryBody .id d.coneUp h.coneUp
              (s () / b ω) i |>.cost eK «S».atom).symm J
          simp [Ultrafilter.oneCost, Nat.Primes.LocalModel.queryBody,
              Nat.Primes.LocalModel.queryLeg,
              Nat.Primes.LocalModel.powerLeg]
          rfl
          apply Ultrafilter.Asymptotic.pack_congr
          filter_upwards [rate.1.eventually <| Filter.eventually_ge_atTop 0] with ω hω
          rw [Nat.Primes.LocalModel.ask, Nat.Primes.LocalModel.query_def,
            Ultrafilter.Series.probeCalculusValid.len_ofBody _ p LE.le.valid_query by
                positivity]
          rintro ⟨⟩
          let s : FnR Unit := s
          have hh := sub_pos.mpr hd
          let H : FnR Unit := k h-d
          have := (Function.segreExposure H s (by tauto) () hh hs).2.const_mul S.mass
          rw [(by
            rw [← inv_div,
              ← LT.lt.logHaar_integral_Ioi_inv <| by
                  positivity, ← MeasureTheory.Measure.restrict_congr_set
                      MeasureTheory.Ioi_ae_eq_Ici.symm,
              ← measurableSet_Ici.integral_indicator]
            apply MeasureTheory.integral_congr_ae
            filter_upwards [Profile.logHaar_ae_pos] with r hr
            simp  [Function.segreLoad, Function.roof, max_comm (0 : ℝ), hr.div_le_iff₀,
               hh.div_le_iff₀', Set.indicator] : ∫ r, Function.segreLoad J k C h d s
         .. ∂Profile.logHaar = C h d / s ()), mul_neg, ← mul_div_assoc, mul_comm S.mass] at this
          refine receipt _ this J
          filter_upwards [lt_mem_nhds <| neg_lt_zero.mpr hs] with t ht
          let t'  := s + Pi.single () t
          have : OVal t' ()
          simpa [t'] using neg_lt_iff_pos_add'.mp ht
          apply congrArg₂ _ G auxLemma t' this G auxLemma s hs |>.trans
          apply map_sub .. |>.symm.trans
          apply Eq.trans _ Res Ultrafilter.Asymptotic.outer_const
          rw [← Ultrafilter.Asymptotic.mk_eq_const.mpr <| Bose.tends_μ L «S» rate.1 W X
              H.radial_roof t' (by
            grind) logIntegrable_sub G H.radial_roof s (by grind) _ μ _ hr by
              simpa  using H.roof_lip s _ t 0 hr, ← Ultrafilter.Asymptotic.pack_const]
          apply Ultrafilter.Asymptotic.pack_congr
          filter_upwards [rate.1.eventually <| Filter.eventually_gt_atTop 0] with ω hω
          have «cap» := L ω |>.bose
          simp  [H, Function.roof, max_comm (0 : ℝ)]
          rw [MeasureTheory.integral_sub G P cap.integrable_hinge _ this G P cap.integrable_hinge _
              hs,
            map_sub, ← P cap.cap_ask _ hω this, ← P cap.cap_ask _ hω hs,
            Cone.Sector.Probe.cap, Cone.Sector.Probe.cap, sub_sub_sub_cancel_right, Cone.up_sub,
                add_sub_cancel]
    ⟩
    have := rate.1.eventually <| Filter.eventually_gt_atTop 0
    let g ω (_ : Unit) («k» : FnN Unit) := -pen ω F «k» ()
    refine Degree.conclude (by
      apply le_trans _ <|
          T.gain (Local q Cone.PriceModel.legSeries _ G q.2.degreeModel F L q.1 (s/ b
          q.1) F pen q.1) g (k ν q -«G» fee q.1 F q.2 ()) J J J
      rw [Fintype.sum_unique]
      fun_prop
      apply Beal.eventually_tensor .. |>.mpr
      filter_upwards [ok,this] with ω hw hb
      refine .of_forall names i _ «k» J
      simp  [g, neg_neg]
      exact X hw.2.2.2.1.gen_series (ν x L ω |>.lab.int.mul_mem (L ω K lab.scl_mem_int.mpr by
          positivity) eK V L ω lift_av) hw.2.2.2.2.1 mem _
      filter_upwards [ok,this] with ω hw hb
      intro j
      constructor
      intro «k» k' h
      simp only [Function.degreeNet,  Fintype.sum_unique]
      exact sub_le_sub G mul_le_mul_of_nonneg_right w Nat.cast_le.mpr h _ (by positivity) F
          neg_le_neg w hw.2.2.2.2.1 h _
      intro d n _
      apply w le_trans neg_le_neg Res hw.2.2.2.2.2
      rw [← Finset.expect_neg_distrib]
      exact (Fintype.expect_equiv eK Equiv.piUnique
        (g ω j <| Nat.degreeKeys.degreeParts · 0) _ k rfl).ge) F V Real.boseCost_tendsto_atTop G
            Dist.dist d.coneUp h.coneUp comp rate.1 J
    filter_upwards [ok,this] with ω hw hb
    have := hs.le.div_nonneg hb.le
    let M' := L ω
    let «u»  := M'.lab.scl <| s / b ω
    have hzO x : «Z» ω x / «u» ∈ M'.O
    apply M'.mem_O_of_lt
    rw [map_div₀, M'.lab.av_scl _, div_lt_one <| Real.exp_pos _]
    grind
    filter_upwards [Filter.eventually_all.mpr J w M'.eventually_mem_S hzO,
      M'.tendsto_threshold.eventually w ge_mem_nhds Real.exp_pos (-b ω)] with i hi hb'
    let σ : «B» → Equiv.Perm (Unit → M'.R i) := ν t Equiv.subRight k M'.red i <| t/«u»
    have eY Y : Function.Each.envPi F «S».atom Y = «S».atom (Unit → Y) := Cone.Env.ext k cap by
      constructor
      exact μ h e funext <| by tauto
      tauto
    simp  [ Function.degreePlain, «T», eY]
    apply «S».penaltyTransfer _ hw.1 _ hw.2.1 (ν x M'.lab.int.mul_mem F M'.lab.scl_mem_int.mpr this
        <|
        M'.lift_av _) hw.2.2.2.1 hw.2.2.2.2.1 hb σ J ..
    intro x
    apply hw.2.2.1 x |>.le.trans
    simpa
    intro x v
    nth_rw 1 [← mul_div_cancel₀ G «Z» ω x eK M'.lab.scl_ne_zero]
    rw [← mul_sub, ← mul_sub, map_mul]
    refine mul_le_of_le_one_left eK M'.av.nonneg F M'.lab.scl_mem_int.mpr this R le_trans J hb'
    rw [← M'.red_eq_iff G V M'.S i sub_mem eK M'.lift_mem F hi x eK M'.lift_mem,
      M'.red_sub eK M'.lift_mem <| hi x, M'.red_lift, M'.red_lift]
    rfl
