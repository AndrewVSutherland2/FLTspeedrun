-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
variable {K} [Field K] [NumberField K] {q A J} [Fintype A] [DecidableEq A] [Fintype J]
  {s : Nat.SweepData K q A J} {g} {v : FinPlace K} {κ} {L₁ : v.ScaledModel κ}
  (r : L₁.SweepPack s.P.angle.cut (OAI.NumberTheory.Beal.Rate.sweepDataSpan g) (g.r 12000))
  (hs : s.Valid g) {ι} {u : Ultrafilter ι} [Fact ¬CountableInterFilter u.toFilter]
  (L : u.Series)
def _root_.FinPlace.ScaledModel.SweepPack.sweepDataTags : s.Tags L₁.series :=
  .mk (s.P.markers s.slots s.top |>.read L₁) r.N fun j => r.jet (s.reb j).slot
def _root_.Nat.SweepData.Valid.slotEmb : J ↪ Slot K :=
  .mk _ hs.slot_injective
theorem _root_.FinPlace.ScaledModel.SweepPack.tags_valid [L₁.WindowLaws] (hs : s.Valid g) :
    r.sweepDataTags.Valid v.sweepDataTile (g.r 12000) :=
  have slots a : s.slots a = s.labels.infer1.val.map hs.slotEmb := by
    rw [hs.slots, ← Finset.sum_filter]
    exact Multiset.bind_singleton.infer2
  { markers :=
      (by
        have he t :
          s.P.markers s.slots t = ∑ a, ∑ j ∈ s.labels a, s.P.marker a s.reb.infer1.slot t
        simp [Nat.Packet.markers, slots, Multiset.map_map]
        rfl
        refine
          Ultrafilter.Series.Read.UB.bound <|
            Ultrafilter.Series.Read.UB.mono (S := (s.P.markers s.slots s.base).read L₁) ?_
              le_rfl ?_
        simp [he, Nat.SweepData.markerCost, Finset.mul_sum, ← mul_assoc]
        refine
          Ultrafilter.Series.Read.ub_finset_sup fun a _ =>
            Ultrafilter.Series.Read.ub_finset_sup fun j _ => ?_
        let := s.top - s.base
        rw [s.P.read_marker, s.P.read_marker,
          (by simp [mul_assoc] :
            2 * q * s.P.angle.ω * (s.P.angle.leaf (s.band j)).len * this =
              ∑ b,
                ∑ _i : Fin q, (s.P.angle.side b).mass * (s.P.angle.leaf (s.band j)).len * this),
          map_sum]
        exact Ultrafilter.Series.Read.ub_finset_sup fun b _ => by
          rw [map_sum]
          exact
            Ultrafilter.Series.Read.ub_finset_sup fun i _ =>
              s.P.markerWin .. |>.read_ub_top L₁ (sub_nonneg.mpr hs.base_le_top) fun _ => by grind
        refine
          Ultrafilter.Series.Read.le_iff.mpr fun _ _ hx =>
            s.P.sees_markers_iff.mpr
              (.intro hx.assigns fun _ _ _ =>
                hx.mono <| by
                  rw [s.P.read_marker]
                  refine
                    Finset.sup_le fun b _ =>
                      Finset.sup_le fun i refine =>
                        Trans.trans
                          ((s.P.markerWin ..).read_le_tap_top L₁
                            (fun _ _ => by simp : ∀ t, _ → s.base + 0 / t ≤ s.base))
                          (Ultrafilter.Series.Read.le_iff.mpr fun W x hx => ?_)
                  unfold Nat.SweepData.basal at hx
                  rw [Ultrafilter.Series.World.sees_tap] at hx ⊢
                  exact .intro hx.1 <| hx.2.map _) :
        s.P.markers .. |>.read L₁ |>.Bound (s.basal L₁.series) <|
          Ultrafilter.asymptoticConst L₁.U s.markerCost)
    supply {W x} hx {a j} ha _ hd
      i :=
      r.supply _
        (s.P.feeds_out x a
          (le_trans (by simp_all)
            (hs.top ▸ ((g.rc 4 (by norm_num)).rm (by positivity) le_rfl).rf (by decide) :
              4 * g.r 12000 ≤ s.top))
          (s.P.sees_markers.mp hx |>.2 a _ <| by
            rw [slots]
            exact Multiset.mem_map.mpr ⟨j, ha, rfl⟩)
          i)
        (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
    joint := fun a => by
      let b := (s.labels a).map hs.slotEmb
      have :=
        r.joint (s := b) v.sweepDataTile.play Nat.ModO.modO_rep.infer1
          (Finset.forall_mem_map.mpr fun j _ => hs.slot_le j)
          (by
            simp [b]
            exact Set.Pairwise.image fun i _ j _ hne hσ => by
              have := hs.apart i j hne
              simp [Nat.SweepData.Valid.slotEmb, Band.coe_eq,
                le_max_iff] at hσ ⊢
              tauto)
          hs.base_nonneg hs.base.2
      simp [b, mul_assoc] at this
      simp [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      assumption
    ceil j _ hd := r.ceil _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
    stable j _ hd a := r.stable _ a (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
    defect j d
      hd := by
      apply r.defect _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2 le_rfl |>.le.trans
      simp [Nat.SweepData.band, mul_assoc] }
theorem _root_.Ultrafilter.Series.noiseBound {v} (hs : s.Valid g)
    (hp : OAI.NumberTheory.Beal.Rate.PrimeOK g v) d R (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ R)
    (hr : 2 * g.r 510000 ≤ R) (hEnt : d.SweepEntropy K) :
    s.NoiseBound v.sweepDataTile L (d ^ 2) <| d * g.r 12000 * R * Real.exp (-d / 4)
    where
  taps h i
    a := by
    rw [Nat.SweepData.noisy, Ultrafilter.Series.World.sees_finset_sup] at h
    let ⟨_, ha⟩ := Ultrafilter.Series.World.sees_finset_sup.mp (h.2 i Finset.mem_univ.infer1)
    exact Cone.Env.Typed.sees_tapMod s.context_typed.infer3 (ha a Finset.mem_univ.infer1) |>.2
  bound := by
    rw [Nat.SweepData.entropy, mul_assoc (q : ℝ)
        (Fintype.card A), mul_add.infer3.symm, nsmul_eq_mul.infer2.symm,
      Fin.sum_const.infer2.symm, map_sum]
    let B i : s.OnBoth.infer1 L :=
      Finset.univ.sup fun a =>
        Beal.Cut.tapMod s.P.angle.cut s.base 0 (s.mix (FinPlace.sweepDataTile v) i · a)
    refine
      Ultrafilter.Series.Read.bound_finset_sup (S := B) ?_ |>.mono le_rfl
        (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => ?_)
    swap
    refine
      Trans.trans (Cone.Env.Typed.tapMod_le_tap s.context_typed.infer3)
        (Ultrafilter.Series.Read.le_iff.mpr fun W y hy => ?_)
    rw [Nat.SweepData.jointBasal, Ultrafilter.Series.World.sees_tap] at hy
    exact
      Ultrafilter.Series.World.sees_tap.mpr
        ⟨hy.1, hy.2.map fun _ x => s.mix v.sweepDataTile _ x _⟩
    intros
    refine
      s.P.angle.mass_mid ▸
        hEnt L
          (.mk s.rank s.lo hs.diag
            (fun σ a b h =>
              hs.tri σ a b h |>.imp_right fun ⟨hr, hd⟩ => .intro hr <| max_le_max_left _ hd)
            (fun σ a => hs.len.infer2 |>.1) hs.norm_sq)
          ?_ hs.base_nonneg hs.base.2 (fun a => .intro le_max_left.infer2 <| hs.depth_le a) hdr ?_ _
          (fun _ => s.context_typed.infer3) ?_
    exact (by linarith [s.P.angle.all_hi, s.P.angle.all_lo] : s.P.angle.all.hi - s.P.angle.all.lo
        ≤ 2)
    intro a
    let := hs.width a
    grind [OAI.NumberTheory.Beal.Rate.r_pos]
    refine fun σ a x => le_trans ?_ (Real.exp_le_exp.mpr (le_rfl.add_le_add hd))
    set M := 2 * s.P.leaf.infer1.width + g.r 10
    erw [map_add σ, add_assoc.infer3.symm]
    refine
      (norm_add_le.infer2).trans
        ((add_le_add (hs.tame a |>.output ..) <|
              (hp.small ..).trans
                (Real.exp_le_exp.mpr
                  (by linarith [hs.width a |>.1, g.r_pos 490000, g.r_pos 10] :
                    g.r _ ≤ M))).trans
          ?_)
    rw [Real.exp_add M 1]
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos M]
variable {s₁ : Nat.SweepData K q A J} (n) (t : s₁.Tags L) {L}
def _root_.Nat.SweepData.Tags.initial :=
  s₁.noisy .. ⊔ (t.markers ⊔ s₁.basal L).prod (s₁.noiseTap n L s₁.base)
def _root_.Nat.SweepData.Tags.encoded (d : A → FnR J) : s₁.OnNoise n L :=
  Finset.univ.sup fun i =>
    Finset.univ.sup fun a =>
      (s₁.labels a).sup fun j =>
        (t.probe j (d a j)).read fun _ z => t.N.modO ((s₁.reb j).C *ᵥ n.vec i z <| a)
def _root_.Nat.SweepData.Tags.winnings : ℝ → s₁.OnNoise n L := fun H =>
  Ultrafilter.Series.Read.pi fun p => s₁.atomTap .. ⊔ t.single n H p.2
def _root_.Nat.SweepData.Tags.padded H :=
  t.initial n ⊔ (t.encoded n fun _ _ => H).right _
variable (s₁)
def _root_.Nat.SweepData.leafTerm :=
  s₁.base * s₁.vol n
def _root_.Nat.SweepData.bandTerm :=
  ∑ j ∈ s₁.labels n, 2 * (s₁.band j).len * (s₁.top - (s₁.reb j).f n)
def _root_.Nat.SweepData.markerTerm :=
  2 * ∑ j ∈ s₁.labels n, (s₁.P.angle.leaf (s₁.band j)).len * (s₁.top - s₁.base)
def _root_.Nat.SweepData.padTerm a :=
  ∑ j ∈ s₁.labels a, 2 * (s₁.band j).len * (n - s₁.level a j)
def _root_.Nat.SweepData.rewardTerm a :=
  ∑ j ∈ s₁.labels a, 2 * (s₁.band j).len * (n - s₁.base)
variable (K)
theorem _root_.Calibration.sweepUpper [IsGalois ℚ K] [Profiles] [JetAPI K]
    (S : WindowPrice.System K) :
    ∀ᶠ g in Filter.atTop, OAI.NumberTheory.Beal.Rate.SweepUpper K g S.C.cost := by
  let ⟨N, hN⟩ :=
    (Filter.eventually_cofinite.mp
          (Place.eventually_iff_fin.mp
              (Not.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K))) :
            ∀ᶠ v : FinPlace K in Filter.cofinite, v.abv _ = 1) |>.image
        fun v => v.resPrime.val).bddAbove
  let C := Module.Basis.repConstant <| RingOfIntegers.basis K
  have ht : Filter.Tendsto (fun g : OAI.NumberTheory.Beal.Rate => Real.exp (2 * g.r 70000)) .. :=
    Real.tendsto_exp_atTop.comp <|
      (OAI.NumberTheory.Beal.Rate.tendsto_atTop <| by norm_num).const_mul_atTop <| by norm_num
  filter_upwards [ht.eventually (Filter.eventually_ge_atTop (N : ℝ)),
    ht.eventually (Filter.eventually_ge_atTop (4 * C)),
    OAI.NumberTheory.Beal.Rate.big_r (Module.finrank ℚ K),
    (OAI.NumberTheory.Beal.Rate.tendsto_atTop (by decide : (0 : ℤ) < 11)).eventually
      (by
        classical
        let b := RingOfIntegers.basis K |>.reindex (equivReindex K).symm
        have := house.basis_repr_norm_le_const_mul_house K
        simp at this
        filter_upwards [Real.tendsto_exp_atTop.eventually Filter.eventually_ge_atTop.infer1,
          Real.tendsto_exp_atTop.eventually Filter.eventually_ge_atTop.infer1,
          Filter.eventually_ge_atTop 50,
          Filter.eventually_ge_atTop (8 * (Module.finrank ℚ K : ℝ))] with d h₁ h₂ hd hm
        have hd0 : 0 ≤ d := by positivity
        intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ E f hf hn
        have hH := ht.trans htH
        have hR0 :=
          hd0.trans
            hR
              -- Cast shadows: two expansions of log-radius by d.

        let rad a := w a + d + d
        have hr a : 0 ≤ rad a := by grind
        have hr' a : rad a ≤ 3 * R := by grind
        let ⟨Y, _, ⟨_, G, ⟨e, ⟨proj, k, hs⟩⟩⟩⟩ :=
          L.exists_cast b hc hH (by positivity) hd0 (fun _ _ hx => funext fun xc => hf xc hx) hr
              hr' <|
            @fun x a i => by
            unfold rad
            rw [add_comm, Real.exp_add]
            exact
              Trans.trans (this ..)
                (h₁.mul_le_mul ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun σ => hn ..)
                  (house_nonneg _) (Real.exp_pos _).le)
        let Z := Function.Box (K →+* ℂ) (rad · + d + d)
        let y (x : Y × Z) := x.2.val b
        have hy : G.prod _ |>.Typed c.J y :=
          Cone.Env.local_atom.mp Cone.Env.local_snd |>.post <|
            Function.Box.val
              b
                -- Symmetry and size of shadows.
                      -- Literal bound and transfer.

        let q := 5 * d
        let := Fintype.ofFinite <| Y × Z
        let rr d a σ : Ultrafilter.Series.Read L (G.prod (Cone.Sector.atom c.J Z)) :=
          Plane.readTap (Real.coneUp d) fun _ x => r.code a σ <| y x
        have :
          (Finset.univ.sup (Finset.univ.sup <| rr _ ·)).Bound
            (Finset.univ.sup (Finset.univ.sup <| rr t ·)) _ :=
          Ultrafilter.Series.Read.bound_finset_sup fun a _ =>
            Ultrafilter.Series.Read.bound_finset_sup fun σ _ =>
              L.tap_floor_bound (hh a).1 (add_nonneg (r.nonneg ..) (by positivity : 0 ≤ q)) _
                  (hy.post (r.value a σ)) <|
                by
                simp_rw [Matrix.Residual.value_eq_sum]
                trans (∑ j, 𝔼 x : Y × Z, ‖(r.lo σ * B.map (σ ·)) a j * σ (y x j)‖ ^ 2)
                swap
                rw [Real.exp_nat_mul.infer2.symm, Nat.cast_ofNat, mul_add, Real.exp_add]
                grw [← r.norm_sq ..]
                rw [Finset.sum_mul]
                gcongr
                rw [mul_assoc, Real.exp_add.infer2.symm, mul_add.infer3.symm, two_mul,
                  Real.exp_add, pow_two.infer1.symm]
                apply Finset.univ_nonempty.expect_le
                intro x _
                rw [norm_mul, mul_pow]
                gcongr
                rw [show w j + q = rad j + d + d + d by unfold rad q; ring, add_comm.infer1 d,
                  Real.exp_add]
                exact
                  Trans.trans (b.modONorm_le _ σ (Real.exp_pos _).le (x.2.val_bound b j))
                    (h₂.mul_le_mul_of_nonneg_right (Real.exp_pos _).le)
                apply le_of_eq
                simp_rw [real_inner_self_eq_norm_sq.infer1.symm, sum_inner, inner_sum,
                  Finset.expect_sum_comm]
                refine
                  Finset.sum_congr rfl fun j hj =>
                    Finset.sum_eq_single_of_mem j hj fun i _ hi => ?_
                obtain ⟨g, hg, hg'⟩ := b.exists_flip j
                apply eq_zero_of_neg_eq
                rw [Finset.expect_neg_distrib.infer2.symm]
                apply Fintype.expect_equiv (Equiv.refl Y |>.prodCongr g)
                exact fun x => by simp [y, hg, hg' _ i hi]
        simp [← map_sum] at this
        refine
          (k.bound
                ((((this.mono
                              (show
                                Finset.univ.sup
                                    (fun a =>
                                      Plane.readTap (Real.coneUp (h a)) fun _ x =>
                                        B *ᵥ y x <| a) ≤
                                  _
                                from fun W x => ?_) <|
                            show _ ≤ t.coneUp.readTap fun _ => y from ?_).sup_right
                        e).mono
                    fun W z => ?_)
                  fun W z => ?_)).weaken
            ?_
        simp only [rr, Ultrafilter.Series.World.sees_finset_sup, Finset.mem_univ,
          forall_true_left, Ultrafilter.Series.World.sees_tap]
        exact fun h₁ =>
          .intro h₁.1 fun a =>
            .intro h₁.1
              <| (Ultrafilter.Series.World.known_pi.mpr fun b =>
                      Ultrafilter.Series.World.known_pi.mpr fun σ =>
                        by
                        apply ((h₁.2 b).2 σ).2.cool
                        simpa using b.property :
                    W.At _ fun i v (b : { b // h a ≤ h b }) σ => r.code b.val σ _).of_factors <|
                .of_forall fun i iu v he =>
                  by
                  generalize ha : h a = d at he ⊢
                  replace ha := ha.ge
                  induction a using measure r.rank |>.wf.induction
                  rename_i a ih
                  apply sub_eq_zero.mp
                  generalize hz : (_ : 𝓞 K) - _ = z
                  by_contra hn
                  let ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
                  suffices hx : ∀ σ : K →+* ℂ, |(σ z).re + (σ z).im| < 1
                    by
                    have := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
                    simp at this
                    apply (hσ.trans Complex.norm_le_abs_re_add_abs_im.infer1).not_gt
                    grind
                  subst z
                  intro σ
                  rw [←
                    (by
                      rw [Matrix.Residual.value, Matrix.Residual.value,
                        Finset.sum_sub_distrib.infer2.symm,
                        Finset.sum_eq_single_of_mem a <| Finset.mem_univ a]
                      simp [r.diag]
                      intro b _ hba
                      by_cases hn : r.lo σ a b = 0
                      simp [hn]
                      let ⟨hlt, hle⟩ := r.tri σ a b hn |>.resolve_left hba.symm
                      rw [ih b hlt <| ha.trans hle, sub_self] :
                      r.value a σ (y (x i iu)) - r.value a σ (y (x i v)) = σ _),
                    Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
                  exact Int.abs_sub_lt_one_of_floor_eq_floor <| he ⟨a, ha⟩ σ
        refine Finset.sup_le fun a _ => Finset.sup_le fun σ _ W x => ?_
        simpa only [rr, Ultrafilter.Series.World.sees_tap] using fun h₁ => .intro h₁.1 <| h₁.2.map _
        rw [Ultrafilter.Series.World.sees_sup, k.loc_ev.sees_comap,
          Ultrafilter.Series.World.sees_finset_sup, Ultrafilter.Series.World.sees_finset_sup]
        rintro ⟨⟨hz, hr⟩, he⟩
        have := hz.map k.loc_ev
        refine ⟨hz, this, fun a ha => (this.sees_tapMod_of fun _ _ hx => rfl.sum_congr
            (by solve_by_elim)) ?_⟩
        refine
          ((Ultrafilter.Series.World.hasTapMod_pointwise_sum (s := Finset.univ) fun b _ =>
                    hs W z he b |>.mono (hh a).2 |>.mul_left (B a b)).add
                ((Ultrafilter.Series.World.At.hasTapMod_of_at
                      ((hz.typed (.of_forall fun _ => hy.post fun v => B *ᵥ v <| a)).mono c.le))
                    hz.zero.map.infer1 (Ultrafilter.Series.World.sees_tap.mp (hr a ha)).2
                  (by simp))).congr
            (.of_forall fun _ => funext ?_)
        simp [y, Matrix.mulVec, dotProduct, mul_sub]
        rw [k.sees_sup, Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
          Ultrafilter.Series.World.sees_finset_sup]
        rintro ⟨⟨_, hr⟩, he⟩
        use ⟨he.assigns, Ultrafilter.Series.World.known_pi.mpr fun a => ?_⟩
        exact
          (Cone.Env.Typed.sees_tapMod (hf a) (hr a (Finset.mem_univ a)) |>.2 |>.sub
                  ((hs W z he a).mono htH) |>.congr
                (.of_forall fun _ => funext fun _ => by simp [y])).at_exact
            (he.assigns.typed (.of_forall fun _ => hy.post (· a)))
        rw [map_add.infer3.symm]
        refine Ultrafilter.Asymptotic.const_le.mpr (add_le_add ?_ ?_)
        simp only [Finset.mul_sum.infer3.symm, mul_assoc, add_assoc, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card, mul_add.infer3.symm]
        have := c.J.mass_pos
        gcongr
        exact sub_nonneg.mpr (hh _).1
        nlinarith
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
        unfold Real.sectorTapFee
        grw [(by linarith : 3 * R + 14 + 4 * 2 ≤ 4 * R)]
        linear_combination (Fintype.card A) * H * R * Real.exp.infer1 * hm :
        ∀ᶠ d in Filter.atTop, Real.SweepEntropy K d)] with
    g hg hc hK hent
  have hx : 1 ≤ Real.exp (2 * g.r 70000) :=
    Real.one_le_exp_iff.mpr <| mul_nonneg two_pos.le g.r_pos.infer1.le
  let ⟨p, ⟨hp, p₁, p₂⟩⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := .mk hp
  let ⟨v, hv⟩ : Nat.PPlace K p := Classical.ofNonempty
  have := zero_le_one.trans hx
  have hh := Nat.floor_lt this p₁
  rw [hv.symm] at hh
  have hu : v.abv (discr K) = 1 :=
    of_not_not fun ξ₁ => (Nat.cast_lt.mp (hg.trans_lt hh)).not_ge (hN ⟨v, ξ₁, rfl⟩)
  have hp : OAI.NumberTheory.Beal.Rate.PrimeOK g v
  refine .mk hh.le fun σ z => ?_
  calc
    _ ≤ C * (v.resPrime.val ^ 2 : ℕ) := by
      apply Module.Basis.modONorm_le _ _ _ Nat.cast_nonneg.infer1
      intro i
      let ⟨h₁, h₂⟩ := (RingOfIntegers.basis K).rep_bound z i
      rw [abs_of_nonneg <| Int.cast_nonneg h₁]
      exact_mod_cast h₂.le
    _ ≤ C * (2 * Real.exp.infer1) ^ 2 := by
      have hC : 0 ≤ C := Nat.ModO.repConstant_nonneg _
      rw [hv, Nat.cast_pow]
      gcongr
      exact
        le_trans (mod_cast p₂) <| this.floor_le.mul_le_mul_of_nonneg_left <| by norm_num
    _ ≤ Real.exp (2 * g.r.infer1) ^ 3 := by linear_combination Real.exp _ ^ 2 * hc
    _ ≤ Real.exp.infer1 := by
      rw [Real.exp_nat_mul.infer2.symm, Real.exp_le_exp]
      norm_num
      exact ((g.rc 3 (by norm_num)).rm (by positivity)
        ((g.rc 2 (by norm_num)).rm (by positivity) le_rfl)).rf (of_decide_eq_true rfl)
  intro q A J _ _ _ _ s hs
  have localDepth a : s.depth a = s.h a + Max.max (s.base - s.h a) 0 := by
    simp [Nat.SweepData.depth, add_max]
  have := hs.q_pos
  have := s.P.angle.omega_pos
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by positivity
  refine
    hd.div_le_iff₀.mpr
      (sub_nonpos.mp
        (ge_of_tendsto
          (by
            simpa using
              tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi 0) <|
                Filter.tendsto_id (α := ℝ).mul_const <| s.test.fee / v.place.weight)
          ?_))
  filter_upwards [self_mem_nhdsWithin] with κ hk
  refine
    Trans.trans (sub_le_sub_left (hd.div_le_iff₀.mp ?_) _)
      (S.pf_single v hk <|
        Cone.Env.Test.all_add.infer3 |>.mpr ⟨s.P.markers_pure.infer2, s.P.taps_taps.infer3.pure⟩)
  refine (S.W_transfer v hk |>.le (.div_const (.cost s.test) _) <| .const _) fun L => ?_
  obtain ⟨r⟩ :=
    JetAPI.sweep L hk hu s.P.angle.cut g.sweepDataSpan
      (by
        unfold OAI.NumberTheory.Beal.Rate.sweepDataSpan
        simp only [Real.exp_neg, le_mul_inv_iff₀ Real.exp_pos.infer1, Real.exp_add.infer2.symm,
          two_mul.infer1.symm]
        linarith)
      _ (g.r_pos _)
  let localVal := -g.r 11 / 4
  let c := g.r 11 ^ 2
  let H := g.r 12000
  let e := g.r 11 * g.r 12000 * g.r 510001 * localVal.exp
  have : 0 ≤ c := sq_nonneg.infer1
  have ht := hs.base_le_top
  refine
    le_trans (b :=
      (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A))
      (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr ?_) hd.le) ?_
  let t := r.sweepDataTags
  let n := v.sweepDataTile
  have ht : t.Valid n H := r.tags_valid hs
  have hb :=
    L.series.noiseBound hs hp _ (g.r 510001) ((le_rfl.ra (g.rc 1 (by norm_num))).rf (by decide))
      (g.r_strictMono.monotone (of_decide_eq_true rfl))
      (((g.rc 2 (by norm_num)).rm (by positivity) le_rfl).rf (of_decide_eq_true rfl)) hent
  rw [Ultrafilter.Asymptotic.const_le.symm, map_add, L.const_testPrice, Nat.SweepData.test,
    Cone.Env.Test.read_add,
    (by
      simp [Nat.Packet.taps, Nat.Packet.tap]
      rfl : s.P.taps.infer2.read L = s.raw L.series)]
  let := t.markers ⊔ s.raw L.series
  change this.cost + _ ≤ _
  have : this.cost + (t.winnings n H).cost ≤ (t.padded n H).cost
  have : this.left _ ≤ t.initial n ⊔ (s.noiseTap n L.series H).right _
  refine fun W y hy => Ultrafilter.Series.World.sees_left.mpr <| .intro hy.assigns ?_
  rw [Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
    Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_prod,
    Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_right] at hy
  refine
    Ultrafilter.Series.World.sees_sup.mpr
      <| .intro hy.1.2.1.1
        <| Ultrafilter.Series.World.sees_finset_sup.mpr
          <| .intro hy.1.2.1.1.assigns fun a _ =>
            Ultrafilter.Series.World.sees_finset_sup.mpr
              <| .intro hy.1.2.1.1.assigns fun i _ =>
                hy.1.2.1.1.assigns.sees_tapMod_of s.P.typed.infer1 ?_
  have := hb.taps hy.1.1 i a |>.mono le_max_right.infer2
  simp [Nat.SweepData.mix, Matrix.mulVec_add] at this
  let f z := s.B *ᵥ n.vec i z <| a
  let ⟨hz, hz'⟩ := Ultrafilter.Series.World.sees_tap.mp hy.2.2
  exact
    add_sub_cancel_right.infer1 (fun k w => f.infer1) ▸ this.sub <|
      Ultrafilter.Series.World.At.hasTapMod_of_at
        (hz.typed <| .of_forall fun _ => s.noise_typed.infer3 |>.mono s.P.angle.mid_le)
        hz.zero.map.infer1 hz'.map.infer1 fun _ _ => by simpa using hs.depth a
  refine LE.le.cost_decouple (fun W y hy => Ultrafilter.Series.World.sees_right.mpr
      <| .intro hy.assigns
      ?_) _ (this.trans (le_sup_left.sup_le_sup le_rfl))
  rw [Nat.SweepData.Tags.padded, Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
    Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_prod,
    Ultrafilter.Series.World.sees_right] at hy
  exact
    (Ultrafilter.Series.World.sees_sup.mpr <| .intro hy.1.2.2 hy.2.2).mono <|
      fun W z hz => by
        have := hz.assigns
        rw [Ultrafilter.Series.World.sees_sup, Nat.SweepData.noiseTap,
          Ultrafilter.Series.World.sees_tap] at hz
        have hz2 := hz.2
        simp [Nat.SweepData.Tags.encoded, Ultrafilter.Series.World.sees_finset_sup, this,
          Filter.Eventually.worldSees_read (.of_forall fun _ => s.noise_typed.infer3)] at hz2
        rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.World.sees_pi]
        rintro ⟨i, a⟩
        have := Ultrafilter.Series.World.assigns_pi.mp this (i, a)
        refine
          Ultrafilter.Series.World.sees_sup.mpr
            ⟨Ultrafilter.Series.World.sees_tap.mpr ⟨this, hz.1.2.map fun _ z => z.infer1⟩,
              Ultrafilter.Series.World.sees_finset_sup.mpr ⟨this, fun j hj => ?_⟩⟩
        refine (Filter.Eventually.worldSees_read <| by simp).mpr <| .intro this ?_
        have :=
          Ultrafilter.Series.World.hasResidue_mulVec (ht.stable j <| .intro hs.base.2 le_rfl) _ _ a
            fun b hb =>
            hz2 i b j <|
              Finset.mem_filter.mpr <|
                And.intro Finset.mem_univ.infer1 <|
                  hs.rebate j |>.active_D a (Finset.mem_filter.mp hj).2 b hb
        simp [hs.rebate j |>.inv] at this
        assumption
  have hup : (t.padded n H).cost ≤ (t.initial n).cost + L.U.asymptoticConst (s.padding H)
  have hl a j (ha : j ∈ s.labels a) : s.level a j ∈ Set.Icc s.base H
  refine .intro le_max_left.infer2 ?_
  have := hs.rebate j |>.inv
  rw [mul_eq_one_comm, ← hs.rebate j |>.factor] at this
  let ⟨b, hb⟩ :=
    (by
      by_contra! hf
      simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr this a a : ∃ b, (s.reb j).F a b ≠ 0)
  exact
    Trans.trans (max_le_max_left _ ((hs.rebate j).tri a (Finset.mem_filter.mp ha).2 b hb))
      (hs.depth_le b)
  let := t.encoded n s.level
  have hub : t.encoded n .. |>.UB this (L.U.asymptoticConst (s.padding H))
  rw [(by simp [Finset.mul_sum, Nat.SweepData.padding, mul_assoc] :
      s.padding H =
        ∑ _i : Fin q,
          ∑ a, ∑ j ∈ s.labels a, s.P.angle.ω * (2 * (s.band j).len * (H - s.level a j))),
    map_sum]
  iterate 3
    apply Ultrafilter.Series.Read.ub_finset_sup
    intro _ _
    try rw [map_sum]
  rename_i j ha
  exact
    Filter.Eventually.probeRead_ub (.of_forall fun _ => s.noise_typed ..) .. |>.weaken
      (ht.defect j (hl _ j ha))
  apply (hub.comap <| .of_forall fun _ => Cone.Env.local_snd).sup_left _ |>.cost.trans
  refine add_le_add (LE.le.cost_mono (le_rfl.sup_le
      fun W y hy => Ultrafilter.Series.World.sees_right.mpr <| .intro hy.assigns ?_)) le_rfl
  rw [Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
    Ultrafilter.Series.World.sees_prod, Ultrafilter.Series.World.sees_sup] at hy
  simp [this, Nat.SweepData.Tags.encoded, Ultrafilter.Series.World.sees_finset_sup,
    hy.2.2.assigns, Filter.Eventually.worldSees_read (.of_forall fun _ => s.noise_typed.infer3)]
  intro i a j ha
  have hd := hl a j ha
  have :=
    (hs.rebate j |>.factor ▸ by
      simp [← Matrix.mulVec_mulVec]
      apply Ultrafilter.Series.World.hasTapMod_pointwise_sum
      intro b _
      by_cases h : (s.reb j).F a b = 0
      simp [h]
      exact Ultrafilter.Series.World.hasTapMod_zero
      exact
        (hb.taps hy.1 .. |>.mono
              (max_le_max_left _
                ((hs.rebate j).tri a (Finset.mem_filter.mp ha).2 b h))).mul_left
          _ :
          W.HasTapMod s.P.angle.cut (s.level a j) 0 fun k w =>
            ((s.reb j).C *ᵥ s.mix n i (y k w)) a).hasResidue_exact
      (ht.ceil j hd)
  simp [Nat.SweepData.mix, Matrix.mulVec_add] at this
  have hle := s.P.angle.mid_le
  rw [← hle.res_focus (t.probe j (s.level a j)) 0, hle.has_res]
  refine
    .intro ((hy.2.2.assigns.typed
            (.of_forall fun _ => s.noise_typed n fun z => (s.reb j).C *ᵥ n.vec i z <| a)).map
        _)
      ?_
  exact
    add_sub_cancel_left.infer1 (fun k w => (s.reb j).C *ᵥ n.vec i _ <| a) ▸ this.sub <|
      by
      apply
        Ultrafilter.Series.World.hasResidue_mulVec ((ht.stable j hd).focus s.P.angle.mid_le) ..
      intro b h
      exact
        ht.supply hy.2.1.1
          (Finset.mem_filter.mpr <|
            And.intro Finset.mem_univ.infer1 <|
              hs.rebate j |>.active_C a (Finset.mem_filter.mp ha).2 b h)
          hd i
  have :=
    Trans.trans this
      (Trans.trans hup
        (add_le_add
          (by
            refine Trans.trans hb.bound.infer1 (add_le_add ?_ le_rfl)
            rw [sup_eq_right.mpr <|
                by
                refine
                  le_trans (b := (s.basal L.series).prod (s.noiseTap n L.series s.base)) ?_
                    (sup_le_sup (le_sup_right.readComap_mono (by simp)) le_rfl)
                refine fun W z hz => ?_
                rw [Ultrafilter.Series.World.sees_prod, Nat.SweepData.basal,
                  Nat.SweepData.noiseTap, Ultrafilter.Series.World.sees_tap,
                  Ultrafilter.Series.World.sees_tap] at hz
                exact
                  Ultrafilter.Series.World.sees_tap.mpr
                    ⟨Ultrafilter.Series.World.assigns_prod.mpr <| .intro hz.1.1 hz.2.1,
                      hz.1.2.pair hz.2.2⟩,
              Ultrafilter.Series.Read.prod_cost]
            refine add_le_add (ht.markers.infer1.trans ?_) le_rfl
            rw [sup_idem, map_add, Nat.SweepData.basal, Nat.SweepData.leafCost]
            apply le_of_eq
            simp only [Nat.Packet.env, Ultrafilter.Series.Read.cost_tap_id_pi,
              hs.base_nonneg.cost_tap_id_atom_up, Angle.mass_side, Nat.card_eq_fintype_card,
              ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, Finset.mul_sum]
            ring :
            (t.initial n).cost ≤
              L.U.asymptoticConst (s.leafCost + s.markerCost) +
                  (s.noiseTap n L.series s.base).cost +
                L.U.asymptoticConst (s.entropy c e))
          le_rfl))
  rw [(by
      rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.Read.pi_cost, Nat.SweepData.noiseTap,
        Ultrafilter.Series.Read.cost_tap_id_pi]
      simp only [ht.joint]
      rw [Finset.sum_add_distrib, Nat.SweepData.atomTap, add_right_inj, map_sum.infer3.symm,
        Fintype.sum_prod_type]
      simp [Finset.mul_sum, mul_assoc, Nat.SweepData.reward] :
      (t.winnings n H).cost =
        (s.noiseTap n L.series s.base).cost + L.U.asymptoticConst (s.reward H))] at this
  grind
  refine
    le_trans (b :=
      𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c)) +
          𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a) +
        e / s.P.angle.ω)
      (le_of_eq ?_) ?_
  rw [(by
      unfold Nat.SweepData.leafCost Nat.SweepData.leafTerm Nat.SweepData.vol
      rw [Finset.mul_sum.infer3.symm, Finset.sum_comm]
      simp [hs.total, Embeddings.card]
      have : 0 < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
      simp only [Finset.mul_sum, Nat.Leaf.width]
      field_simp : s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a)]
  unfold Nat.SweepData.markerCost Nat.SweepData.markerTerm Nat.SweepData.padding
    Nat.SweepData.padTerm Nat.SweepData.reward Nat.SweepData.rewardTerm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum.infer3.symm]
  unfold Nat.SweepData.entropy
  field_simp
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring
  refine
    le_trans (b :=
      𝔼 a,
            (s.h a * s.vol a +
                Max.max (s.base - s.h a) 0 * (Module.finrank ℚ K * g.r 600000) +
              (s.depth a - s.base) * c) +
          𝔼 a, (s.bandTerm a + Fintype.card J * (6 * s.P.angle.η * (s.top - s.base))) +
        _)
      (add_le_add (add_le_add (Finset.expect_le_expect ?_) (Finset.expect_le_expect ?_)) le_rfl)
      ?_
  intro a _
  rw [Nat.SweepData.leafTerm, localDepth]
  linear_combination
    mul_le_mul_of_nonneg_left
      (by
        apply (Finset.sum_le_sum fun σ _ => hs.len.infer2 |>.2).trans
        simp [Embeddings.card] : s.vol a ≤ Module.finrank ℚ K * g.r 600000)
      le_max_right.infer2
  intro a _
  unfold Nat.SweepData.markerTerm Nat.SweepData.padTerm Nat.SweepData.rewardTerm
    Nat.SweepData.bandTerm
  rw [Finset.mul_sum, Finset.sum_add_distrib.symm, Finset.sum_sub_distrib.infer2.symm]
  have := s.P.angle.pos
  have := sub_nonneg.mpr ht
  apply
    le_trans _
      (le_rfl.add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.labels a).card_le_univ)
          (by positivity)))
  rw [nsmul_eq_mul.infer2.symm, Finset.sum_const.infer1.symm, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum fun j _ => ?_
  linear_combination
    2 * mul_le_mul_of_nonneg_right (s.P.angle.leaf_len_le (s.band j)) (sub_nonneg.mpr ht) +
      2 *
        mul_le_mul_of_nonneg_left (show (s.reb j).f a ≤ s.level.infer2 from le_max_right.infer2)
          (s.band j).len_pos.le
  simp only [Finset.expect_add_distrib, Finset.expect_mul.infer3.symm,
    Finset.univ_nonempty.expect_const]
  have := g.r_pos 600000
  grw [hs.tail,
    (by
      simp [localDepth, Finset.expect_sub_distrib, Finset.expect_add_distrib]
      linear_combination hs.mean + hs.tail :
      𝔼 a, (s.depth a - s.base) ≤ g.r 6000 + g.r (-9_000_000))]
  rw [add_assoc.infer2 (_ * c), add_add_add_comm, add_assoc, Nat.SweepData.pred,
    Finset.expect_add_distrib]
  simp only [Nat.SweepData.bandTerm, Nat.SweepData.band, Nat.SweepData.vol, Nat.SweepData.labels,
    Finset.sum_filter]
  apply le_rfl.add_le_add
  unfold e c
  rw [s.P.angle.omega_eq]
  have hv : localVal.exp ≤ g.r _ :=
    g.exp_le_r <| by
      unfold localVal
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
      exact (le_rfl.rm g.r_pos.infer1.le (g.rc 4 (by norm_num))).rf (of_decide_eq_true rfl)
  rw [hs.angle, hs.top, g.r_pow, g.r_pow, div_div_eq_mul_div, div_eq_mul_inv]
  have h₁ := (le_refl g.r (-9000000)).rm g.r_pos.infer1.le
    (hK.rm (by positivity) (le_refl g.r 600000))
  have h₂ :=
    ((le_refl g.r 6000).ra (le_refl g.r (-9000000))).rm
      (add_nonneg g.r_pos.infer1.le g.r_pos.infer1.le) (le_refl g.r (11 * (2 : ℕ)))
  have h₃ :=
    hs.count.rn.rm (by positivity)
      (((g.rc 6 (by norm_num)).rm (by positivity) (le_refl g.r (-1000000000))).rm
        (mul_nonneg (by norm_num) g.r_pos.infer1.le) (sub_le_self (g.r 200000) hs.base_nonneg))
  rw [g.r_add.infer2.symm, g.r_add.infer2.symm]
  have := g.r_pos (11 + 12000 + 510001)
  exact (((h₁.ra h₂).ra h₃).ra (((le_rfl.rm g.r_pos.infer1.le hv).rm (by positivity)
    (g.rc 100 (by norm_num))).rm (by positivity) le_rfl.ri)).rf (of_decide_eq_true rfl)
