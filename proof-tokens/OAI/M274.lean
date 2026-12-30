import OAI.M147
noncomputable section
open NumberField Matrix BigOperators
-- From OAI/NumberTheory/Beal/Calibration/SweepTag.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepNoise.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepDither.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/SweepBookkeeping.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/Sweep.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«K»} [NFld «K»] {q A «J»} [Fintype A] [DecidableEq A] [Fintype «J»] {s : Nat.SweepData «K»
    q A «J»} {g} {v : FinPlace «K»} {κ} {L₁ : v.ScaledModel κ} (r : L₁.SweepPack s.P.angle.cut F
    OAI.NumberTheory.Beal.Rate.sweepDataSpan g F g.r 12000) (hs : s.Valid g) {ι} {«u» : Ultrafilter
        ι} [Fact ¬CountableInterFilter «u».toFilter] («L» : «u».Series)
def _root_.FinPlace.ScaledModel.SweepPack.sweepDataTags : s.Tags L₁.series := receipt (s.P.markers
    s.slots s.top |>.read L₁) r.N ν j r.jet V s.reb j slot
def _root_.Nat.SweepData.Valid.slotEmb : «J» ↪ Slot «K» := .«mk» _ hs.slot_injective
theorem _root_.FinPlace.ScaledModel.SweepPack.tags_valid [L₁.WindowLaws] (hs : s.Valid
    g) : r.sweepDataTags.Valid v.sweepDataTile F g.r 12000 :=
  have slots a : s.slots a = s.labels.infer1.val.map hs.slotEmb := by
    rw [hs.slots, Finset.sum_filter.infer3.symm]
    exact Multiset.bind_singleton.infer2
  {
  markers := (by
    have he t : s.P.markers s.slots t = S a ∑ j ∈ s.labels a, s.P.marker a s.reb.infer1.slot t
    simp [Nat.Packet.markers, slots, Multiset.map_map]
    rfl
    refine Ultrafilter.Series.Read.UB.bound <| Ultrafilter.Series.Read.UB.mono («S» := X
        s.P.markers s.slots s.base read L₁) J le_rfl J
    simp [he, Cone.Env.Test.read_sum, Nat.SweepData.markerCost, Finset.mul_sum, map_sum, ←
        mul_assoc]
    refine Ultrafilter.Series.Read.ub_finset_sup Local a Ultrafilter.Series.Read.ub_finset_sup
        Local j J
    let := s.top - s.base
    rw [s.P.read_marker, s.P.read_marker, (by
      simp [ mul_assoc] : 2 * q * s.P.angle.ω * V s.P.angle.leaf F s.band j len *
          this = S b ∑ _i : Fin q, V s.P.angle.side b mass * V s.P.angle.leaf F s.band j len *
          this), map_sum]
    apply Ultrafilter.Series.Read.ub_finset_sup
    intro b _
    rw [map_sum]
    exact Ultrafilter.Series.Read.ub_finset_sup Local i s.P.markerWin .. |>.read_ub_top L₁ F
        sub_nonneg.mpr hs.base_le_top k By.grind
    refine Ultrafilter.Series.Read.le_iff.mpr J P hx s.P.sees_markers_iff.mpr mk hx.assigns k
        cap hx.mono <| by
        rw [s.P.read_marker]
        refine Finset.sup_le Local b Finset.sup_le μ i
        refine (s.P.markerWin ..).read_le_tap_top L₁ (μ _ _
            By.simp : Q t _ → s.base + 0 / t ≤ s.base) R Ultrafilter.Series.Read.le_iff.mpr names
                «W» x hx J
        unfold Nat.SweepData.basal at hx
        rw [Ultrafilter.Series.World.sees_tap] at hx ⊢
        use hx.1
        exact hx.2.map.infer1 : s.P.markers .. |>.read L₁ |>.Bound F s.basal L₁.series
      <| Ultrafilter.asymptoticConst L₁.U s.markerCost)
  supply {«W» x} hx {a j} ha _ hd i := r.supply.infer1 (s.P.feeds_out x a G le_trans By.simp_all (by
        rw [hs.top]
        exact (V g.rc 4 rm le_rfl).rf : 4 * g.r 12000 ≤ s.top)
      (s.P.sees_markers.mp hx |>.2 a _ <| by
      rw [slots]
      exact Multiset.mem_map.mpr ⟨j, ha, rfl⟩) i) F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  joint := ν a by
    let b := V s.labels a map hs.slotEmb
    have := r.joint (s := b) v.sweepDataTile.play Nat.ModO.modO_rep.infer1
        (Finset.forall_mem_map.mpr Local j hs.slot_le j) (by
      simp [b, Finset.coe_map]
      apply Set.Pairwise.image
      intro i _ j _ hne hσ
      have := hs.apart i j hne
      simp [Nat.SweepData.Valid.slotEmb, Function.Embedding.coeFn_mk, Band.coe_eq,
          Set.Ico_disjoint_Ico, min_le_iff, le_max_iff] at hσ ⊢
      tauto : (b : Set <| Slot «K»).Pairwise _) hs.base_nonneg hs.base.2
    simp [b, Finset.sup_map, Finset.sum_map, Angle.cut_J, Angle.mass_mid, mul_assoc] at this
    simp [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    assumption
  ceil j _ hd := r.ceil.infer1 F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  stable j _ hd a := r.stable.infer1 a F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  defect j d hd := by
    apply r.defect.infer1 F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2 le_rfl |>.le.trans
    simp [Nat.SweepData.band, mul_assoc] }
theorem _root_.Ultrafilter.Series.noiseBound {v} (hs : s.Valid g) (hp :
    OAI.NumberTheory.Beal.Rate.PrimeOK g v) d «R» (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ «R») (hr : 2 *
    g.r 510000 ≤ «R») (hEnt : d.SweepEntropy «K») : s.NoiseBound v.sweepDataTile «L» μ d <| d * g.r
        12000 * «R» * Real.exp X J M d 4 where
  taps h i a := by
    rw [Nat.SweepData.noisy, Ultrafilter.Series.World.sees_finset_sup] at h
    let V ha := Ultrafilter.Series.World.sees_finset_sup.mp G h.2 i Finset.mem_univ.infer1
    exact Cone.Env.Typed.sees_tapMod Res s.context_typed G ha a Finset.mem_univ.infer1 |>.2
  bound := by
    rw [Nat.SweepData.entropy, mul_assoc (q : ℝ) (Fintype.card A : ℝ), mul_add.infer3.symm,
      nsmul_eq_mul.infer2.symm, Fin.sum_const.infer2.symm, map_sum]
    let «B» i: s.OnBoth.infer1 «L»:= Finset.univ.sup ν a Beal.Cut.tapMod s.P.angle.cut s.base 0
        (s.mix F FinPlace.sweepDataTile v i · a)
    refine Ultrafilter.Series.Read.bound_finset_sup («S» := «B») J
        |>.mono le_rfl F Finset.sup_le cap Finset.sup_le cap J
    swap
    refine Cone.Env.Typed.tapMod_le_tap Res s.context_typed R Ultrafilter.Series.Read.le_iff.mpr
        names «W» y hy J
    rw [Nat.SweepData.jointBasal, Ultrafilter.Series.World.sees_tap] at hy
    exact Ultrafilter.Series.World.sees_tap.mpr mk hy.1 hy.2.map μ _ x s.mix v.sweepDataTile _ x _
    intros
    refine s.P.angle.mass_mid ▸ hEnt «L» (.«mk» s.rank s.lo hs.diag (fun σ a b h => hs.tri σ a b h
        |>.imp_right fun mk hr
        hd =>
        mk hr max_le_max_left _ hd) (μ σ a hs.len .. |>.1) hs.norm_sq) J hs.base_nonneg hs.base.2 (ν
            a mk le_max_left.infer2
        hs.depth_le a) hdr J _ (k s.context_typed ..) J
    change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
    linarith [s.P.angle.all_hi, s.P.angle.all_lo]
    intro a
    let  := hs.width a
    grind [OAI.NumberTheory.Beal.Rate.r_pos]
    intro σ a x
    refine le_trans ?_ w Real.exp_le_exp.mpr le_rfl.add_le_add hd
    set «M» := 2 * s.P.leaf.infer1.width + g.r 10
    unfold Nat.SweepData.mix
    erw [map_add σ, add_assoc.infer3.symm]
    refine norm_add_le.infer2 K trans (add_le_add (hs.tame a |>.output ..)
      <| hp.small .. K trans Real.exp_le_exp.mpr (by
      linarith [w hs.width a, g.r_pos 490000, g.r_pos 10] : g.r.infer1 ≤ «M»)).trans J
    rw [Real.exp_add «M» 1]
    nlinarith [Real.add_one_le_exp 1,Real.exp_pos «M»]
variable {s₁ : Nat.SweepData «K» q A «J»} (n) (t : s₁.Tags «L») {«L»}
def _root_.Nat.SweepData.Tags.initial :=
  s₁.noisy .. ⊔ (t.markers ⊔ s₁.basal «L»).prod W s₁.noiseTap n «L» s₁.base
def _root_.Nat.SweepData.Tags.encoded (d : A → FnR «J») : s₁.OnNoise n «L» :=
  Finset.univ.sup ν i Finset.univ.sup ν a V s₁.labels a sup ν j X t.probe j G d a j read W z p
      t.N.modO V s₁.reb j «C» *ᵥ n.vec i z <| a
def _root_.Nat.SweepData.Tags.winnings : ℝ → s₁.OnNoise n «L» :=
    ν H Ultrafilter.Series.Read.pi ν «p» s₁.atomTap .. ⊔ t.single n H «p».2
def _root_.Nat.SweepData.Tags.padded H := t.initial n ⊔ (t.encoded n cap H).right _
variable (s₁)
def _root_.Nat.SweepData.leafTerm := s₁.base * s₁.vol n
def _root_.Nat.SweepData.bandTerm :=
  ∑ j ∈ s₁.labels n, ν V s₁.band j len * C s₁.top F V s₁.reb j f n
def _root_.Nat.SweepData.markerTerm :=
  ν L j F s₁.labels n M V s₁.P.angle.leaf F s₁.band j len C s₁.top s₁.base
def _root_.Nat.SweepData.padTerm a := ∑ j ∈ s₁.labels a, ν V s₁.band j len * C n G s₁.level a j
def _root_.Nat.SweepData.rewardTerm a := ∑ j ∈ s₁.labels a, ν V s₁.band j len * C n s₁.base
variable («K»)
set_option maxHeartbeats 400000 in
theorem _root_.Calibration.sweepUpper [IsGalois ℚ «K»] [Profiles] [JetAPI «K»] («S» :
    WindowPrice.System «K») : tail g Filter.atTop
    OAI.NumberTheory.Beal.Rate.SweepUpper «K» g S.C.cost := by
  let mk N hN:= (Filter.eventually_cofinite.mp
    (w Place.eventually_iff_fin.mp Not.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero «K»:
    ∀ᶠ v: FinPlace «K» in Filter.cofinite,G eK v.abv) |>.image ν v v.resPrime.val).bddAbove
  let «C» := Module.Basis.repConstant <| RingOfIntegers.basis «K»
  have ht : Filter.Tendsto J S g OAI.NumberTheory.Beal.Rate F Real.exp M 2 F g.r 70000 .. :=
    Real.tendsto_exp_atTop.comp <| (OAI.NumberTheory.Beal.Rate.tendsto_atTop <| by
        norm_num).const_mul_atTop <| by norm_num
  filter_upwards [ht.eventually F Filter.eventually_ge_atTop T N ℝ,
    w ht.eventually Filter.eventually_ge_atTop M 4 «C», OAI.NumberTheory.Beal.Rate.big_r G
        Module.finrank ℚ «K»,
    V OAI.NumberTheory.Beal.Rate.tendsto_atTop (by decide : T 0 ℤ < 11) eventually (by
      classical
      let b := RingOfIntegers.basis «K» |>.reindex V equivReindex «K» symm
      have := house.basis_repr_norm_le_const_mul_house «K»
      simp at this
      filter_upwards [Real.tendsto_exp_atTop.eventually Filter.eventually_ge_atTop.infer1,
        Real.tendsto_exp_atTop.eventually Filter.eventually_ge_atTop.infer1,
            Filter.eventually_ge_atTop 50,
        Filter.eventually_ge_atTop M 8 T G Module.finrank ℚ «K» ℝ] with d h₁ h₂ hd hm
      have hd0 : Z d := by positivity
      intro ι «u» _ «L» A _ «B» h «w» len r c t H «R» hc ht htH hh hR hw «X» _ «E» f hf hn
      have hH := ht.trans htH
      have hR0 := hd0.trans hR
      -- Cast shadows: two expansions of log-radius by d.
      let rad a := «w» a + d + d
      have hr a : Z rad a := by grind
      have hr' a : rad a ≤ 3 * «R»
      grind
      let receipt Y _ receipt _ «G» mk e receipt proj «k» hs := «L».exists_cast b hc hH
          By.positivity hd0 (J P hx
          funext
        J F hf hx) hr hr' <| by
          intro x a i
          unfold rad
          rw [add_comm, Real.exp_add]
          exact this .. R h₁.mul_le_mul (V pi_norm_le_iff_of_nonneg Real.exp_pos.infer1.le mpr ν σ
              hn
              ..) house_nonneg.infer1 Real.exp_pos.infer1.le
      let «Z» := Function.Box («K» →+* ℂ) (rad · + d + d)
      let y (x : Y × «Z») := x.2.val b
      have hy : G.prod.infer1.Typed c.J y :=
        Cone.Env.local_atom.mp Cone.Env.local_snd |>.post <| Function.Box.val b
      -- Symmetry and size of shadows.
      -- Literal bound and transfer.
      let q := 5*d
      let := Fintype.ofFinite <| Y × «Z»
      let rr d a σ : Ultrafilter.Series.Read «L» p G.prod Cone.Sector.atom c.J «Z» :=
        Plane.readTap F Real.coneUp d μ _ x r.code a σ <| y x
      have :
          V Finset.univ.sup (Finset.univ.sup <| rr _ ·) Bound F Finset.univ.sup (Finset.univ.sup <|
              rr t ·) _ :=
        Ultrafilter.Series.Read.bound_finset_sup Local a Ultrafilter.Series.Read.bound_finset_sup
            Local σ «L».tap_floor_bound (hh
            a).1 G add_nonneg
            Res r.nonneg (by positivity : Z q) _ F hy.post G r.value a σ <| by
              simp_rw [Matrix.Residual.value_eq_sum]
              trans (∑ j, 𝔼 x : Y × «Z», ‖(r.lo σ * «B».map (σ ·)) a j * σ (y x j)‖^2)
              swap
              rw [Real.exp_nat_mul.infer2.symm, Nat.cast_ofNat, mul_add,
                  Real.exp_add]
              grw [← r.norm_sq ..]
              rw [Finset.sum_mul]
              gcongr
              rw [mul_assoc, Real.exp_add.infer2.symm, mul_add.infer3.symm, two_mul, Real.exp_add,
                  pow_two.infer1.symm]
              apply Finset.univ_nonempty.expect_le
              intro x _
              rw [norm_mul, mul_pow]
              gcongr
              rw [show «w» j + q = rad j + d + d + d by
                  unfold rad q; ring, add_comm.infer1 d, Real.exp_add]
              exact b.modONorm_le.infer1 σ Real.exp_pos.infer1.le G x.2.val_bound b j R
                  h₂.mul_le_mul_of_nonneg_right Real.exp_pos.infer1.le
              apply le_of_eq
              simp_rw [real_inner_self_eq_norm_sq.infer1.symm, sum_inner, inner_sum,
                  Finset.expect_sum_comm]
              refine Finset.sum_congr rfl μ j hj Finset.sum_eq_single_of_mem j hj names i _ hi J
              obtain ⟨g,hg,hg'⟩ := b.exists_flip j
              apply eq_zero_of_neg_eq
              rw [Finset.expect_neg_distrib.infer2.symm]
              apply Fintype.expect_equiv (Equiv.refl Y |>.prodCongr g)
              intro x
              simp [y, hg, hg'.infer1 i hi, inner_neg_left]
      simp [← map_sum] at this
      refine (k.bound F (V (this.mono (show Finset.univ.sup (ν a Plane.readTap
          w Real.coneUp h a μ _ x «B» *ᵥ y x <| a) ≤ _ from μ «W» x J) <| show _ ≤
          t.coneUp.readTap k y from J).sup_right e mono μ «W» z J) μ «W» z J).weaken ?_
      simp only [rr, Ultrafilter.Series.World.sees_finset_sup, Finset.mem_univ, forall_true_left,
          Ultrafilter.Series.World.sees_tap]
      exact ν h₁ mk h₁.1 ν a mk h₁.1 (Ultrafilter.Series.World.known_pi.mpr ν b
          Ultrafilter.Series.World.known_pi.mpr ν σ
              by
          apply (J receipt h₁.2 b σ).2.cool
          simpa using b.property : W.At _ fun i v (b : {b // h a ≤ h
              b}) σ => r.code b.val σ _).of_factors
            <| .of_forall fun i iu v he =>
          by
            generalize ha : h a = d at he ⊢
            replace ha := ha.ge
            induction a using measure r.rank |>.wf.induction
            rename_i a ih
            apply sub_eq_zero.mp
            generalize hz : T _ F 𝓞 «K» - _ = z
            by_contra hn
            let mk σ hσ := exists_conjugate_one_le_norm hn
            suffices hx : ∀ σ : «K» →+* ℂ, |V σ z re + V σ z im| < 1 by
              have := abs_lt.mp w hx V starRingEnd ℂ comp σ
              simp at this
              apply V hσ.trans Complex.norm_le_abs_re_add_abs_im.infer1 not_gt
              grind
            subst z
            intro σ
            rw [← (by
              rw [Matrix.Residual.value, Matrix.Residual.value, Finset.sum_sub_distrib.infer2.symm,
                  Finset.sum_eq_single_of_mem a <| Finset.mem_univ
                a]
              simp [r.diag]
              intro b _ hba
              by_cases hn : r.lo σ a b = 0
              simp [hn]
              let mk hlt hle := r.tri σ a b hn |>.resolve_left hba.symm
              rw [ih b hlt <| ha.trans hle, sub_self] : r.value a σ (y (x i iu)) - r.value a σ (y
                  (x i v)) = σ _),
                Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
            exact Int.abs_sub_lt_one_of_floor_eq_floor <| (he mk a ha) σ
      refine Finset.sup_le Local a Finset.sup_le Local σ μ «W» x J
      simpa only [rr, Ultrafilter.Series.World.sees_tap] using ν h₁ mk h₁.1 h₁.2.map _
      rw [Ultrafilter.Series.World.sees_sup, k.loc_ev.sees_comap,
          Ultrafilter.Series.World.sees_finset_sup, Ultrafilter.Series.World.sees_finset_sup]
      rintro ⟨⟨hz, hr⟩, he⟩
      have := hz.map k.loc_ev
      use hz, this
      intro a ha
      apply this.sees_tapMod_of J P hx rfl.sum_congr By.tauto
      refine ((Ultrafilter.Series.World.hasTapMod_pointwise_sum (s:= Finset.univ) Local b hs «W» z
          he b |>.mono J receipt hh a |>.mul_left G «B» a b).add p G w
              Ultrafilter.Series.World.At.hasTapMod_of_at (hz.typed F .of_forall k hy.post ν v «B»
                  *ᵥ v <| a).mono c.le eK hz.zero.map J receipt Ultrafilter.Series.World.sees_tap.mp
                      G
                  hr a ha by simp).congr (.of_forall k funext J)
      simp [y, Matrix.mulVec, dotProduct, mul_sub]
      rw [k.sees_sup, Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
          Ultrafilter.Series.World.sees_finset_sup]
      rintro ⟨⟨_,hr⟩, he⟩
      use mk he.assigns Ultrafilter.Series.World.known_pi.mpr ν a J
      exact (Cone.Env.Typed.sees_tapMod F hf a G hr a F Finset.mem_univ a |>.2 |>.sub F (hs «W» z he
          a).mono
          htH |>.congr F .of_forall k funext k
          by simp [y]).at_exact w he.assigns.typed .of_forall k hy.post (· a)
      rw [map_add.infer3.symm]
      refine Ultrafilter.Asymptotic.const_le.mpr G add_le_add J J
      simp only [Finset.mul_sum.infer3.symm, mul_assoc, add_assoc, Finset.sum_add_distrib,
          Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Embeddings.card, mul_add.infer3.symm]
      have := c.J.mass_pos
      gcongr
      exact sub_nonneg.mpr J mk hh _
      nlinarith
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
      unfold Real.sectorTapFee
      grw [(by linarith : 3*«R» + 14 + 4*2 ≤ 4*«R»)]
      linear_combination T F Fintype.card A ℝ * H * «R» * Real.exp.infer1 * hm : tail d Filter.atTop
          Real.SweepEntropy «K» d)]
    with g hg hc hK hent
  have hx : 1 ≤ Real.exp M 2 F g.r 70000 := Real.one_le_exp_iff.mpr <| by positivity
  let mk «p» receipt hp p₁ p₂ := Nat.exists_prime_lt_and_le_two_mul.infer1 V Nat.floor_pos.mpr hx
      ne'
  have : Fact p.Prime := .«mk» hp
  let mk v hv : Nat.PPlace «K» «p» := Classical.ofNonempty
  have := zero_le_one.trans hx
  have hh := Nat.floor_lt this p₁
  rw [hv.symm] at hh
  have hu : v.abv F discr «K» = 1
  exact of_not_not (V Nat.cast_lt.mp F hg.trans_lt hh not_ge F hN ⟨v, ·, rfl⟩)
  have hp : OAI.NumberTheory.Beal.Rate.PrimeOK g v
  refine mk hh.le J
  intro σ z
  calc
    _ ≤ «C» * T T J G v.resPrime.val 2 ℕ ℝ := by
      apply Module.Basis.modONorm_le.infer2 _ Nat.cast_nonneg.infer1
      intro i
      let mk h₁ h₂ := V RingOfIntegers.basis «K» rep_bound z i
      rw [abs_of_nonneg <| Int.cast_nonneg h₁]
      exact_mod_cast h₂.le
    _ ≤ «C» * μ ν Real.exp.infer1 := by
      have hC : Z «C» := Nat.ModO.repConstant_nonneg.infer1
      rw [hv, Nat.cast_pow]
      gcongr
      exact le_trans (by exact_mod_cast p₂) <| this.floor_le.mul_le_mul_of_nonneg_left <| by
          norm_num
    _ ≤ Real.exp M 2 g.r.infer1 ^ 3 := by linear_combination Real.exp _ ^ 2 * hc
    _ ≤ Real.exp.infer1 := by
      rw [Real.exp_nat_mul.infer2.symm, Real.exp_le_exp]
      norm_num
      exact ((g.rc 3).rm ((g.rc 2).rm le_rfl)).rf
  intro q A «J» _ _ _ _ s hs
  have localDepth a : s.depth a = s.h a + Max.max C s.base F s.h a 0 := by
      simp [Nat.SweepData.depth, add_max]
  have := hs.q_pos
  have := s.P.angle.omega_pos
  have hd : OVal q * s.P.angle.ω * Fintype.card A := by positivity
  refine hd.div_le_iff₀.mpr F sub_nonpos.mp G ge_of_tendsto (by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi 0)
      <| Filter.tendsto_id (α := ℝ).mul_const <| s.test.fee / v.place.weight) J
  filter_upwards [self_mem_nhdsWithin] with κ hk
  refine sub_le_sub_left F hd.div_le_iff₀.mp J _ R S.pf_single v hk <| Cone.Env.Test.all_add ..
      |>.mpr mk P
      s.P.markers_pure V s.P.taps_taps.infer2 _ pure
  apply S.W_transfer v hk |>.le G .div_const F .cost s.test _ <| .const _
  intro «L»
  obtain ⟨r⟩ := JetAPI.sweep «L» hk hu s.P.angle.cut g.sweepDataSpan (by
    unfold OAI.NumberTheory.Beal.Rate.sweepDataSpan
    simp only [Real.exp_neg, le_mul_inv_iff₀ Real.exp_pos.infer1, Real.exp_add.infer2.symm,
        two_mul.infer1.symm]
    linarith) _ g.r_pos.infer1
  let localVal := -g.r 11 / 4
  let c := g.r 11 ^ 2
  let H := g.r 12000
  let e := g.r 11 * g.r 12000 * g.r 510001 * localVal.exp
  have : Z c := sq_nonneg.infer1
  have ht := hs.base_le_top
  refine le_trans (b := (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        M M q s.P.angle.ω F Fintype.card A) (div_le_div_of_nonneg_right F le_sub_iff_add_le.mpr J
            hd.le) J
  let t := r.sweepDataTags
  let n := v.sweepDataTile
  have ht : t.Valid n H := r.tags_valid hs
  have hb := «L».series.noiseBound hs hp _ F g.r 510001
      ((le_rfl.ra (g.rc 1)).rf) (g.r_strictMono.monotone By.decide)
      (((g.rc 2).rm le_rfl).rf) hent
  rw [Ultrafilter.Asymptotic.const_le.symm , map_add, «L».const_testPrice, Nat.SweepData.test,
      Cone.Env.Test.read_add, (by
    simp  [Nat.Packet.taps, Nat.Packet.tap, Cone.Env.Test.read_sum]
    rfl : (s.P.taps ..).read «L» = s.raw «L».series)]
  let := t.markers ⊔ s.raw «L».series
  change this.cost + _ ≤ _
  have :
    this.cost + X t.winnings n H cost ≤ X t.padded n H cost
  have : this.left _ ≤
    t.initial n ⊔ (s.noiseTap n «L».series H).right _
  refine names «W» y hy Ultrafilter.Series.World.sees_left.mpr mk hy.assigns J
  rw [Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_prod,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_right] at hy
  refine Ultrafilter.Series.World.sees_sup.mpr mk hy.1.2.1.1
      Ultrafilter.Series.World.sees_finset_sup.mpr mk hy.1.2.1.1.assigns Local a
      Ultrafilter.Series.World.sees_finset_sup.mpr mk hy.1.2.1.1.assigns Local i
          hy.1.2.1.1.assigns.sees_tapMod_of s.P.typed.infer1 J
  have := hb.taps hy.1.1 i a |>.mono le_max_right.infer2
  simp  [Nat.SweepData.mix, Matrix.mulVec_add] at this
  let f z := s.B *ᵥ n.vec i z <| a
  let mk hz hz' := Ultrafilter.Series.World.sees_tap.mp hy.2.2
  exact add_sub_cancel_right.infer1 (μ «k» «w» f _) ▸ this.sub <|
      Ultrafilter.Series.World.At.hasTapMod_of_at
    (hz.typed <| .of_forall k s.noise_typed .. |>.mono s.P.angle.mid_le)
    hz.zero.map.infer1 hz'.map.infer1 cap by simpa using hs.depth a
  refine LE.le.cost_decouple J _ w this.trans le_sup_left.sup_le_sup le_rfl
  refine names «W» y hy Ultrafilter.Series.World.sees_right.mpr mk hy.assigns J
  rw [Nat.SweepData.Tags.padded, Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_prod,
      Ultrafilter.Series.World.sees_right] at hy
  exact V Ultrafilter.Series.World.sees_sup.mpr ⟨hy.1.2.2, hy.2.2⟩ mono <| by
    intro «W» z hz
    have := hz.assigns
    rw [Ultrafilter.Series.World.sees_sup, Nat.SweepData.noiseTap,
        Ultrafilter.Series.World.sees_tap] at hz
    have hz2 := hz.2
    simp [Nat.SweepData.Tags.encoded, Ultrafilter.Series.World.sees_finset_sup, this,
        Filter.Eventually.worldSees_read F .of_forall k s.noise_typed ..] at hz2
    rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.World.sees_pi]
    rintro ⟨i,a⟩
    have := Ultrafilter.Series.World.assigns_pi.mp this fee i a
    refine Ultrafilter.Series.World.sees_sup.mpr ⟨Ultrafilter.Series.World.sees_tap.mpr mk this
        hz.1.2.map μ _ z z _,
      Ultrafilter.Series.World.sees_finset_sup.mpr mk this μ j hj J⟩
    refine (Filter.Eventually.worldSees_read <| by simp).mpr mk this J
    have := Ultrafilter.Series.World.hasResidue_mulVec (ht.stable j mk hs.base.2 le_rfl) _
      _ a μ b hb hz2 i b j <| Finset.mem_filter.mpr <| And.intro Finset.mem_univ.infer1
          <| hs.rebate j |>.active_D a (Finset.mem_filter.mp hj).2 b hb
    simp [hs.rebate j |>.inv] at this
    assumption
  have hup : X t.padded n H cost ≤ V t.initial n cost + «L».U.asymptoticConst F s.padding H
  have hl a j (ha : j ∈ s.labels a) : s.level a j ∈ Set.Icc s.base H
  refine mk le_max_left.infer2 J
  have := hs.rebate j |>.inv
  rw [mul_eq_one_comm, ← hs.rebate j |>.factor] at this
  let mk b hb := (by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr this a a : E b V s.reb j «F» a b ≠ 0)
  exact max_le_max_left.infer1 F W V hs.rebate j tri a J receipt Finset.mem_filter.mp ha b hb R
      hs.depth_le b
  let := t.encoded n s.level
  have hub : t.encoded n .. |>.UB this w «L».U.asymptoticConst s.padding H
  rw [(by
    simp [Finset.mul_sum, Nat.SweepData.padding, mul_assoc] : s.padding H =
      ∑ _i : Fin q, S a ∑ j ∈ F s.labels a,
        s.P.angle.ω * M M 2 V s.band j len C H G s.level a j), map_sum]
  iterate 3
    apply Ultrafilter.Series.Read.ub_finset_sup
    intro _ _
    try rw [map_sum]
  rename_i j ha
  exact Filter.Eventually.probeRead_ub (.of_forall k s.noise_typed
      ..) .. |>.weaken G ht.defect j W hl _ j ha
  apply (hub.comap <| .of_forall k Cone.Env.local_snd).sup_left
    _ |>.cost.trans
  refine add_le_add w LE.le.cost_mono le_rfl.sup_le J le_rfl
  intro «W» y hy
  refine Ultrafilter.Series.World.sees_right.mpr mk hy.assigns J
  rw [Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_prod, Ultrafilter.Series.World.sees_sup] at hy
  simp [this, Nat.SweepData.Tags.encoded, Ultrafilter.Series.World.sees_finset_sup, hy.2.2.assigns,
      Filter.Eventually.worldSees_read F .of_forall k s.noise_typed ..]
  intro i a j ha
  have hd := hl a j ha
  have := (by
    rw [← hs.rebate j |>.factor]
    simp [← Matrix.mulVec_mulVec]
    apply Ultrafilter.Series.World.hasTapMod_pointwise_sum
    intro b _
    by_cases h : (s.reb j).F a b = 0
    simp [h]
    exact Ultrafilter.Series.World.hasTapMod_zero
    exact (hb.taps hy.1 .. |>.mono p max_le_max_left.infer1 V hs.rebate j tri a J receipt
        Finset.mem_filter.mp ha b h).mul_left _ : W.HasTapMod
        s.P.angle.cut G s.level a j 0       μ «k» «w» (V s.reb j «C» *ᵥ s.mix n i G y «k» «w»)
            a).hasResidue_exact G ht.ceil j hd
  simp  [Nat.SweepData.mix, Matrix.mulVec_add] at this
  have hle := s.P.angle.mid_le
  rw [← hle.res_focus G t.probe j G s.level a j 0, hle.has_res]
  refine ⟨(hy.2.2.assigns.typed F .of_forall k s.noise_typed n ν z V s.reb j «C» *ᵥ n.vec i z <|
      a).map _, J⟩
  exact add_sub_cancel_left.infer1
    (μ «k» «w» V s.reb j «C» *ᵥ n.vec i _ <| a) ▸ this.sub <| by
      apply Ultrafilter.Series.World.hasResidue_mulVec F X ht.stable j hd focus s.P.angle.mid_le ..
      intro b h
      exact ht.supply hy.2.1.1 (Finset.mem_filter.mpr <| And.intro Res Finset.mem_univ <| hs.rebate
          j |>.active_C a
          J receipt Finset.mem_filter.mp ha b h) hd i
  have := this R hup R add_le_add (by
      refine hb.bound.infer1 R add_le_add J le_rfl
      rw [sup_eq_right.mpr <| by
        refine le_trans (b := V s.basal «L».series prod W s.noiseTap n «L».series s.base) J
            (sup_le_sup
            F
            le_sup_right.readComap_mono By.simp le_rfl)
        refine names «W» z hz J
        rw [Ultrafilter.Series.World.sees_prod, Nat.SweepData.basal, Nat.SweepData.noiseTap,
            Ultrafilter.Series.World.sees_tap, Ultrafilter.Series.World.sees_tap] at hz
        exact Ultrafilter.Series.World.sees_tap.mpr mk (Ultrafilter.Series.World.assigns_prod.mpr
            mk hz.1.1 hz.2.1) hz.1.2.pair hz.2.2,
          Ultrafilter.Series.Read.prod_cost]
      refine add_le_add F ht.markers.infer1.trans J le_rfl
      rw [sup_idem, map_add, Nat.SweepData.basal, Nat.SweepData.leafCost]
      apply le_of_eq
      simp only [Nat.Packet.env, Ultrafilter.Series.Read.cost_tap_id_pi,
        hs.base_nonneg.cost_tap_id_atom_up, Angle.mass_side, Nat.card_eq_fintype_card,
            map_sum.infer3.symm,
          Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Finset.mul_sum]
      ring :
          V t.initial n cost ≤
        «L».U.asymptoticConst B s.leafCost s.markerCost + (s.noiseTap n «L».series s.base).cost
        + «L».U.asymptoticConst G s.entropy c e) le_rfl
  rw [(by
    rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.Read.pi_cost, Nat.SweepData.noiseTap,
        Ultrafilter.Series.Read.cost_tap_id_pi]
    simp only [ht.joint]
    rw [Finset.sum_add_distrib, Nat.SweepData.atomTap, add_right_inj, map_sum.infer3.symm,
        Fintype.sum_prod_type]
    simp  [nsmul_eq_mul,
       Finset.mul_sum,  mul_assoc, Nat.SweepData.reward] : X t.winnings n H cost =
      (s.noiseTap n «L».series s.base).cost + «L».U.asymptoticConst F s.reward H)] at this
  grind
  refine le_trans (b :=
      𝔼 a, B F s.leafTerm a M C F s.depth a s.base B F s.vol a c +
        𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a) +
      e / s.P.angle.ω) F le_of_eq J J
  rw [(by
    unfold Nat.SweepData.leafCost Nat.SweepData.leafTerm Nat.SweepData.vol
    rw [Finset.mul_sum.infer3.symm, Finset.sum_comm]
    simp [hs.total, nsmul_eq_mul, Embeddings.card]
    have : OVal Module.finrank ℚ «K» := Nat.cast_pos.mpr Module.finrank_pos
    simp only [ Finset.mul_sum, Nat.Leaf.width]
    field_simp : s.leafCost = q * s.P.angle.ω * S a s.leafTerm a)]
  unfold Nat.SweepData.markerCost Nat.SweepData.markerTerm  Nat.SweepData.padding
      Nat.SweepData.padTerm Nat.SweepData.reward Nat.SweepData.rewardTerm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum.infer3.symm]
  unfold Nat.SweepData.entropy
  field_simp
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring
  refine le_trans (b := 𝔼 a, B (s.h a * s.vol a + Max.max C s.base F s.h a 0 * M G Module.finrank ℚ
      «K» F g.r 600000) M C F s.depth a s.base c + 𝔼 a, B F s.bandTerm a M F Fintype.card «J» M M 6
          s.P.angle.η C s.top s.base + _) F (add_le_add names add_le_add w Finset.expect_le_expect)
              le_rfl ?_
  intro a _
  rw [Nat.SweepData.leafTerm, localDepth]
  linear_combination mul_le_mul_of_nonneg_left (by
    apply (Finset.sum_le_sum Local σ hs.len .. |>.2).trans
    simp [Embeddings.card, nsmul_eq_mul] : s.vol a ≤ Module.finrank ℚ «K» * g.r 600000) Res
        le_max_right
  intro a _
  unfold Nat.SweepData.markerTerm Nat.SweepData.padTerm Nat.SweepData.rewardTerm
      Nat.SweepData.bandTerm
  rw [Finset.mul_sum, Finset.sum_add_distrib.symm, Finset.sum_sub_distrib.infer2.symm]
  have := s.P.angle.pos
  have := sub_nonneg.mpr ht
  apply le_trans.infer1 w le_rfl.add_le_add w mul_le_mul_of_nonneg_right Nat.cast_le.mpr V s.labels
      a
      card_le_univ By.positivity
  rw [nsmul_eq_mul.infer2.symm, Finset.sum_const.infer1.symm, Finset.sum_add_distrib.symm]
  apply Finset.sum_le_sum
  intro j _
  linear_combination 2 * mul_le_mul_of_nonneg_right w s.P.angle.leaf_len_le s.band j F
      sub_nonneg.mpr ht + 2 *
    mul_le_mul_of_nonneg_left
    (show V s.reb j f a ≤ s.level .. from le_max_right.infer2) V s.band j len_pos.le
  simp only [Finset.expect_add_distrib, Finset.expect_mul.infer3.symm,
      Finset.univ_nonempty.expect_const]
  grw [hs.tail, (by
    simp  [localDepth, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Finset.univ_nonempty.expect_const]
    linear_combination hs.mean + hs.tail : 𝔼 a,
        C F s.depth a s.base ≤ g.r 6000 + g.r J M 9_000_000)]
  rw [add_assoc.infer2 M _ c, add_add_add_comm, add_assoc, Nat.SweepData.pred,
      Finset.expect_add_distrib]
  simp only [Nat.SweepData.bandTerm, Nat.SweepData.band, Nat.SweepData.vol, Nat.SweepData.labels,
      Finset.sum_filter]
  apply le_rfl.add_le_add
  unfold e c
  rw [s.P.angle.omega_eq]
  have : localVal.exp ≤ g.r _ := g.exp_le_r <| by
    unfold localVal
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact (le_rfl.rm (g.rc 4)).rf
  rw [hs.angle, hs.top, g.r_pow, g.r_pow, div_div_eq_mul_div, div_eq_mul_inv]
  have h₁ := (le_refl (g.r (-9000000))).rm (hK.rm (le_refl (g.r 600000)))
  have h₂ := ((le_refl (g.r 6000)).ra (le_refl (g.r (-9000000)))).rm (le_refl (g.r (11 * (2:ℕ))))
  have h₃ := hs.count.rn.rm (((g.rc 6).rm (le_refl (g.r (-1000000000)))).rm
    (sub_le_self (g.r 200000) hs.base_nonneg))
  exact (((h₁.ra h₂).ra h₃).ra (((((le_rfl.rm le_rfl).rm le_rfl).rm this).rm
    (g.rc 100)).rm le_rfl.ri)).rf
