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

variable {«K»} [NFld «K»] {q A «J»} [Fintype A] [DecidableEq A] [Fintype «J»]
    {s :
    Nat.SweepData «K» q A «J»} {g} {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} (r : L.SweepPack
    s.P.angle.cut F OAI.NumberTheory.Beal.Rate.sweepDataSpan g F g.r 12000)
def _root_.FinPlace.ScaledModel.SweepPack.sweepDataTags : s.Tags L.series := receipt (s.P.markers
    s.slots s.top |>.read L) r.N ν j r.jet V s.reb j slot

variable (hs : s.Valid g)
def _root_.Nat.SweepData.Valid.slotEmb : «J» ↪ Slot «K» := .«mk» _ hs.slot_injective

theorem _root_.FinPlace.ScaledModel.SweepPack.tags_valid [L.WindowLaws] (hs : s.Valid
    g) : r.sweepDataTags.Valid v.sweepDataTile F g.r 12000 where
  markers := (by
    have he t : s.P.markers s.slots t = S a ∑ j ∈ s.labels a, s.P.marker a V s.reb j slot t
    apply rfl.sum_congr
    intro a _
    rw [show s.slots a = ∑ j ∈ s.labels a, {s.reb j |>.slot} by rw [hs.slots, Nat.SweepData.labels,
        Finset.sum_filter]]
    classical
    induction s.labels a using Finset.induction_on
    simp
    simp_all
    refine Ultrafilter.Series.Read.UB.bound <| Ultrafilter.Series.Read.UB.mono («S» := X
        s.P.markers s.slots s.base read L) J le_rfl J
    simp only [he, Cone.Env.Test.read_sum, Nat.SweepData.markerCost, Finset.mul_sum, map_sum, ←
        mul_assoc]
    refine Ultrafilter.Series.Read.ub_finset_sup Local a Ultrafilter.Series.Read.ub_finset_sup
        Local j J
    let := s.top - s.base
    rw [s.P.read_marker, s.P.read_marker, (by
      simp [Angle.mass_side, mul_assoc] : 2 * q * s.P.angle.ω * V s.P.angle.leaf F s.band j len *
          this =
        S b ∑ _i : Fin q, V s.P.angle.side b mass *
          V s.P.angle.leaf F s.band j len * this), map_sum]
    apply Ultrafilter.Series.Read.ub_finset_sup
    intro b _
    rw [map_sum]
    exact Ultrafilter.Series.Read.ub_finset_sup Local i s.P.markerWin .. |>.read_ub_top L F
        sub_nonneg.mpr
        hs.base_le_top k by grind
    refine Ultrafilter.Series.Read.le_iff.mpr J P hx s.P.sees_markers_iff.mpr mk hx.assigns k
        cap hx.mono <| by
        rw [s.P.read_marker]
        refine Finset.sup_le Local b Finset.sup_le μ i
        refine (s.P.markerWin ..).read_le_tap_top L (μ _ _
            by simp : Q t _ → s.base + 0 / t ≤ s.base) R Ultrafilter.Series.Read.le_iff.mpr names
                «W» x hx J
        unfold Nat.SweepData.basal at hx
        rw [Ultrafilter.Series.World.sees_tap] at hx ⊢
        use hx.1
        exact hx.2.map _ :
          s.P.markers .. |>.read L |>.Bound F s.basal L.series
      <| Ultrafilter.asymptoticConst L.U s.markerCost)
  supply {«W» x} hx {a j} ha {d} hd i :=
    r.supply _ (s.P.feeds_out x a G le_trans (by simp_all) (by
        rates [hs.top] : 4 * g.r 12000 ≤ s.top) (s.P.sees_markers.mp hx |>.2 a _ <| by
      rw [hs.slots, ← Finset.sum_filter]
      exact Multiset.mem_sum.mpr <| by tauto) i) F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  joint := ν a by
    let b := V s.labels a map hs.slotEmb
    have := r.joint v.sweepDataTile.play eK Nat.ModO.modO_rep (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hs.slot_le j) (by
      intro i hi j hj hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
      intro hσ
      rw [Set.disjoint_left]
      intro x hj hk
      have := hs.apart i j <| by tauto
      simp [Nat.SweepData.Valid.slotEmb] at *
      cases hj
      cases hk
      grind : (b : Set <| Slot «K»).Pairwise _) hs.base_nonneg hs.base.2
    simp only [b, Finset.sup_map, Finset.sum_map, Angle.cut_J, Angle.mass_mid, mul_assoc] at this
    simp  [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    assumption
  ceil j _ hd := r.ceil _ F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  stable j _ hd a := r.stable _ a F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2
  defect j d hd := by
    apply r.defect _ F hs.slot_le j F hs.base_nonneg.trans hd.1 hd.2 le_rfl |>.le.trans
    simp [Nat.SweepData.band, mul_assoc]

def _root_.Nat.SweepData.Valid.sweepDataResidual :
    s.B.Residual s.depth (ν a 2 * V s.P.leaf a width) s.len := .«mk» s.rank s.lo hs.diag (fun σ a
      b h => hs.tri σ a b h |>.imp_right fun mk hr hd => mk hr max_le_max_left _ hd)
          (μ σ a hs.len .. |>.1) hs.norm_sq

section
variable {ι} {«u» : Ultrafilter ι} [Fact (¬ u.toFilter.CountableInterFilter)] («L» : «u».Series)
theorem _root_.Ultrafilter.Series.noiseBound {v} (hs : s.Valid g) (hp :
    OAI.NumberTheory.Beal.Rate.PrimeOK
    g v)
    d «R» (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ «R») (hr : 2 * g.r 510000 ≤ «R»)
    (hEnt : d.SweepEntropy «K») :
    s.NoiseBound v.sweepDataTile L J G d 2 <| d * g.r 12000 * «R» * Real.exp (-d/4) where
  taps h i a := by
    rw [Nat.SweepData.noisy, Ultrafilter.Series.World.sees_finset_sup] at h
    let mk _ ha := Ultrafilter.Series.World.sees_finset_sup.mp <| h.2 i <| Finset.mem_univ _
    exact Cone.Env.Typed.sees_tapMod Res s.context_typed G ha a eK Finset.mem_univ |>.2
  bound := by
    let := d * g.r 12000 * «R» * Real.exp (-d/4)
    rw [(by
      simp [Nat.SweepData.entropy, mul_assoc] : s.entropy _ this =
        ∑ _i : Fin q, (s.P.angle.ω *
          S a C F s.depth a s.base * (s.vol a + d^2) + Fintype.card A * this)), map_sum]
    let «B» i: s.OnBoth _ L:= Finset.univ.sup ν a Beal.Cut.tapMod s.P.angle.cut s.base 0
        (s.mix F FinPlace.sweepDataTile v i · a)
    refine Ultrafilter.Series.Read.bound_finset_sup («S» := «B») J
        |>.mono le_rfl F Finset.sup_le cap Finset.sup_le cap J
    swap
    refine Cone.Env.Typed.tapMod_le_tap Res s.context_typed R Ultrafilter.Series.Read.le_iff.mpr
        names «W» y hy J
    rw [Nat.SweepData.jointBasal, Ultrafilter.Series.World.sees_tap] at hy
    exact Ultrafilter.Series.World.sees_tap.mpr mk hy.1 hy.2.map μ _ x s.mix v.sweepDataTile _ x _
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L hs.sweepDataResidual J hs.base_nonneg hs.base.2 (ν a mk F s.base_le_depth a
        hs.depth_le a) hdr J _ (k s.context_typed ..) J
    change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
    linarith  [s.P.angle.all_hi, s.P.angle.all_lo]
    intro a
    let mk ha hb := hs.width a
    grind [OAI.NumberTheory.Beal.Rate.r_pos]
    intro σ a x
    refine le_trans J (Real.exp_le_exp.mpr F le_rfl.add_le_add hd)
    set «M» := 2 * V s.P.leaf a width + g.r 10
    unfold Nat.SweepData.mix
    erw [map_add σ, ← add_assoc]
    refine norm_add_le .. K trans (add_le_add (hs.tame a |>.output ..)
      <| hp.small .. K trans Real.exp_le_exp.mpr (by
      linarith [hs.width a |>.1, g.r_pos 490000, g.r_pos 10] : g.r _ ≤ «M»)).trans J
    rw [Real.exp_add «M» 1]
    nlinarith [Real.add_one_le_exp 1,Real.exp_pos «M»]

variable {«L»} {s : Nat.SweepData «K» q A «J»} (n) (t : s.Tags L)
def _root_.Nat.SweepData.Tags.initial  :=
  s.noisy .. ⊔ (t.markers ⊔ s.basal L).prod W s.noiseTap n L s.base

/-- Read tags on `C`-rows of noise, for some array of depths. -/
def _root_.Nat.SweepData.Tags.encoded (d : A → FnR «J») : s.OnNoise n L :=
  Finset.univ.sup ν i Finset.univ.sup ν a V s.labels a sup ν j X t.probe j G d a j read μ _ z
      t.N.modO F (V s.reb j «C» *ᵥ n.vec i z) a

/-- On individual noise letters, base taps and full tags. -/
def _root_.Nat.SweepData.Tags.winnings : ℝ → s.OnNoise n L :=
    ν H Ultrafilter.Series.Read.pi ν «p» s.atomTap .. ⊔ t.single n H «p».2

def _root_.Nat.SweepData.Tags.padded H   :=
  t.initial n ⊔ (t.encoded n cap H).right _

variable (s)
def _root_.Nat.SweepData.leafTerm a   := s.base * s.vol a

def _root_.Nat.SweepData.bandTerm a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C s.top F V s.reb j f a

def _root_.Nat.SweepData.markerTerm a   :=
  2 * ∑ j ∈ s.labels a, V s.P.angle.leaf F s.band j len * C s.top s.base

def _root_.Nat.SweepData.padTerm H a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C H G s.level a j

def _root_.Nat.SweepData.rewardTerm H a   :=
  ∑ j ∈ s.labels a, 2 * V s.band j len * C H s.base

end
variable («K»)
set_option maxHeartbeats 400000 in
/-- Price the noisy test in a warm lab at an auxiliary prime. This bound
is uniform in the temperature, so the single-place fee vanishes at zero. -/
theorem _root_.Calibration.sweepUpper [IsGalois ℚ «K»]
    [Profiles] [JetAPI «K»] («S» : WindowPrice.System «K») : tail g Filter.atTop
        OAI.NumberTheory.Beal.Rate.SweepUpper «K» g S.C.cost
        := by
  let mk N hN:= (Filter.eventually_cofinite.mp
    (w Place.eventually_iff_fin.mp Not.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero «K»:
    ∀ᶠ v: FinPlace «K» in Filter.cofinite,v.abv _ =
      1) |>.image ν v v.resPrime.val).bddAbove
  let «C» := Module.Basis.repConstant <| RingOfIntegers.basis «K»
  have ht : Filter.Tendsto (fun g : OAI.NumberTheory.Beal.Rate => Real.exp <| 2 * g.r 70000) .. :=
    Real.tendsto_exp_atTop.comp <| (OAI.NumberTheory.Beal.Rate.tendsto_atTop <| by
        norm_num).const_mul_atTop <| by norm_num
  filter_upwards [ht.eventually <| Filter.eventually_ge_atTop (N : ℝ),
    w ht.eventually Filter.eventually_ge_atTop M 4 «C», OAI.NumberTheory.Beal.Rate.big_r G
        Module.finrank ℚ «K»,
    V OAI.NumberTheory.Beal.Rate.tendsto_atTop (by decide : T 0 ℤ < 11) eventually (by
      classical
      let b := RingOfIntegers.basis «K» |>.reindex V equivReindex «K» symm
      have := house.basis_repr_norm_le_const_mul_house «K»
      simp at this
      filter_upwards [Real.tendsto_exp_atTop.eventually <| Filter.eventually_ge_atTop _,
        Real.tendsto_exp_atTop.eventually <| Filter.eventually_ge_atTop _,
            Filter.eventually_ge_atTop 50,
        Filter.eventually_ge_atTop M 8 T G Module.finrank ℚ «K» ℝ] with d h₁ h₂ hd hm
      have hd0 : Z d := by positivity
      intro ι «u» _ L A _ «B» h «w» len r c t H «R» hc ht htH hh hR hw «X» _ _ «E» f hf hn
      have hH := ht.trans htH
      have hR0 := hd0.trans hR
      -- Cast shadows: two expansions of log-radius by d.
      let rad a := «w» a + d + d
      have hr a : Z rad a := by grind
      have hr' a : rad a ≤ 3 * «R»
      grind
      let receipt Y _ receipt _ «G» mk e receipt proj «k» hs := L.exists_cast b hc hH
          (by positivity) hd0 (J P hx
          funext
        J F hf hx) hr hr' <| by
          intro x a i
          unfold rad
          rw [add_comm, Real.exp_add]
          exact this .. R h₁.mul_le_mul F V pi_norm_le_iff_of_nonneg V Real.exp_pos _ le mpr (ν σ hn
              ..) F house_nonneg _ V Real.exp_pos _ le
      let «Z» := Function.Box («K» →+* ℂ) (rad · + d + d)
      let y (x : Y × «Z») := x.2.val b
      have hy : G.prod _ |>.Typed c.J y :=
        Cone.Env.local_atom.mp Cone.Env.local_snd |>.post <| Function.Box.val b
      -- Symmetry and size of shadows.
      -- Literal bound and transfer.
      let q := 5*d
      let := Fintype.ofFinite (Y × «Z»)
      let rr d a σ : Ultrafilter.Series.Read L (G.prod <| Cone.Sector.atom c.J «Z») :=
        Plane.readTap F Real.coneUp d μ _ x r.code a σ <| y x
      have :
          V Finset.univ.sup (Finset.univ.sup <| rr _ ·) Bound F Finset.univ.sup (Finset.univ.sup <|
              rr t ·) _ :=
        Ultrafilter.Series.Read.bound_finset_sup Local a Ultrafilter.Series.Read.bound_finset_sup
            Local σ L.tap_floor_bound (hh
            a).1 G add_nonneg
            Res r.nonneg (by positivity : Z q) _ F hy.post G r.value a σ <| by
              simp_rw [Matrix.Residual.value_eq_sum]
              rw [Matrix.Residual.flip_sum, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_add,
                  Real.exp_add]
              grw [← r.norm_sq ..]
              rw [Finset.sum_mul]
              gcongr
              rw [mul_assoc, ← Real.exp_add, ← mul_add, two_mul, Real.exp_add, ← pow_two]
              apply Finset.univ_nonempty.expect_le
              intro x _
              rw [norm_mul, mul_pow]
              gcongr
              rw [show «w» a + q = rad a + d + d + d by
                  unfold rad q; ring, add_comm _ d, Real.exp_add]
              exact b.modONorm_le _ σ V Real.exp_pos _ le G x.2.val_bound b a R
                  h₂.mul_le_mul_of_nonneg_right V Real.exp_pos _ le
              intro j
              obtain ⟨g,hg,hg'⟩ := b.exists_flip j
              use Equiv.refl Y |>.prodCongr g
              simp [y,hg,hg']
              intros
              simp_all
      simp [← map_sum] at this
      refine (k.bound <| ((this.mono (show (Finset.univ.sup ν a Plane.readTap
          w Real.coneUp h a μ _ x («B» *ᵥ y x) a) ≤ _ from μ «W» x J) (show _ ≤
          t.coneUp.readTap J k y from J)).sup_right e).mono (μ «W» z J)
        <| μ «W» z J).weaken J
      simp only [rr, Ultrafilter.Series.World.sees_finset_sup, Finset.mem_univ, forall_true_left,
          Ultrafilter.Series.World.sees_tap]
      exact ν h₁ mk h₁.1 ν a mk h₁.1 (Ultrafilter.Series.World.known_pi.mpr ν b
          Ultrafilter.Series.World.known_pi.mpr ν σ
              by
          apply (h₁.2 b |>.2 σ).2 |>.cool
          simpa using b.property : W.At _ fun i v (b : {b // h a ≤ h
              b}) σ => r.code b.val σ _).of_factors
            <| .of_forall fun i iu v he =>
          by
            generalize ha : h a = d at he ⊢
            replace ha := ha.ge
            induction a using measure r.rank |>.wf.induction
            rename_i a ih
            apply sub_eq_zero.mp
            generalize hz : (T _ F 𝓞 «K») - _ = z
            by_contra hn
            let mk σ hσ := exists_conjugate_one_le_norm hn
            suffices hx : ∀ σ : «K» →+* ℂ, |V σ z re + V σ z im| < 1 by
              have := abs_lt.mp w hx V starRingEnd ℂ comp σ
              simp at this
              apply V hσ.trans F Complex.norm_le_abs_re_add_abs_im _ not_gt
              grind
            subst z
            intro σ
            rw [← (by
              rw [Matrix.Residual.value, Matrix.Residual.value, ← Finset.sum_sub_distrib,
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
      apply this.sees_tapMod_of J P hx rfl.sum_congr (by tauto)
      refine V (Ultrafilter.Series.World.hasTapMod_pointwise_sum (s:= Finset.univ) Local b hs «W» z
          he b |>.mono (hh a).2
          |>.mul_left G «B» a b).add (Ultrafilter.Series.World.At.hasTapMod_of_at (hz.typed
              (.of_forall k hy.post ν v
              («B» *ᵥ v) a) |>.mono c.le) F hz.zero.map _ (Ultrafilter.Series.World.sees_tap.mp G
                  hr a ha).2
              (by simp)) congr F .of_forall k funext J
      simp [y, Matrix.mulVec, dotProduct, mul_sub]
      rw [k.sees_sup, Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_tap,
          Ultrafilter.Series.World.sees_finset_sup]
      rintro ⟨⟨_,hr⟩, he⟩
      use mk he.assigns Ultrafilter.Series.World.known_pi.mpr ν a J
      exact (Cone.Env.Typed.sees_tapMod F hf a G hr a F Finset.mem_univ a |>.2 |>.sub F (hs «W» z he
          a).mono
          htH |>.congr F .of_forall k funext k
          by simp [y]).at_exact w he.assigns.typed .of_forall k hy.post (· a)
      rw [← map_add]
      refine Ultrafilter.Asymptotic.const_le.mpr G add_le_add J J
      simp only [← Finset.mul_sum, mul_assoc, add_assoc, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Embeddings.card, ← mul_add]
      have := c.J.mass_pos
      gcongr
      exact sub_nonneg.mpr (hh _).1
      nlinarith
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
      unfold Real.sectorTapFee
      grw [(by linarith : 3*«R» + 14 + 4*2 ≤ 4*«R»)]
      linear_combination (Fintype.card A :
          ℝ) * H * «R» * Real.exp _ * hm : tail d Filter.atTop Real.SweepEntropy «K» d)]
    with g hg hc hK hent
  have hx : 1 ≤ Real.exp M 2 F g.r 70000 := Real.one_le_exp_iff.mpr <| by positivity
  let mk «p» receipt hp p₁ p₂ := Nat.exists_prime_lt_and_le_two_mul _ V Nat.floor_pos.mpr hx ne'
  have : Fact p.Prime := .«mk» hp
  let mk v hv : Nat.PPlace «K» «p» := Classical.ofNonempty
  have := zero_le_one.trans hx
  have hh := Nat.floor_lt this p₁
  rw [← hv] at hh
  have hu : v.abv F discr «K» = 1
  exact of_not_not ((Nat.cast_lt.mp <| hg.trans_lt hh).not_ge <| hN ⟨v, ·, rfl⟩)
  have hp : OAI.NumberTheory.Beal.Rate.PrimeOK g v
  refine mk hh.le J
  intro σ z
  calc
    _ ≤ «C» * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := by
      apply P Module.Basis.modONorm_le _ <| Nat.cast_nonneg _
      intro i
      let mk h₁ h₂ := (RingOfIntegers.basis «K»).rep_bound z i
      rw [abs_of_nonneg <| Int.cast_nonneg h₁]
      exact_mod_cast h₂.le
    _ ≤ «C» * M 2 F Real.exp _ ^ 2 := by
      have hC : Z «C» := Nat.ModO.repConstant_nonneg _
      rw [hv, Nat.cast_pow]
      gcongr
      exact le_trans (by exact_mod_cast p₂) <| this.floor_le.mul_le_mul_of_nonneg_left <| by
          norm_num
    _ ≤ Real.exp M 2 F g.r _ ^ 3 := by linear_combination Real.exp _ ^ 2 * hc
    _ ≤ Real.exp _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      norm_num
      rates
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
      s.P.markers_pure V P s.P.taps_taps _ pure
  apply S.W_transfer v hk |>.le G .div_const F .cost s.test _ <| .const _
  intro L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut g.sweepDataSpan (by
    unfold OAI.NumberTheory.Beal.Rate.sweepDataSpan
    simp only [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_add, ← two_mul]
    linarith) _ F g.r_pos _
  let localVal := -g.r 11 / 4
  let c := g.r 11 ^ 2
  let H := g.r 12000
  let e := g.r 11 * g.r 12000 * g.r 510001 * localVal.exp
  have hc : Z c := sq_nonneg _
  have ht := hs.base_le_top
  refine le_trans (b := (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        M M q s.P.angle.ω F Fintype.card A) (div_le_div_of_nonneg_right F le_sub_iff_add_le.mpr J
            hd.le) J
  let t := r.sweepDataTags
  let n := v.sweepDataTile
  have ht : t.Valid n H := r.tags_valid hs
  have hb := L.series.noiseBound hs hp _ F g.r 510001 (by rates) (by
      rates) (by rates) hent
  rw [← Ultrafilter.Asymptotic.const_le , map_add, L.const_testPrice, Nat.SweepData.test,
      Cone.Env.Test.read_add, (by
    simp  [Nat.Packet.taps, Nat.Packet.tap, Cone.Env.Test.read_sum]
    rfl : (s.P.taps ..).read L = s.raw L.series)]
  let := t.markers ⊔ s.raw L.series
  change this.cost + _ ≤ _
  have :
    this.cost + X t.winnings n H cost ≤ X t.padded n H cost
  have : this.left _ ≤
    t.initial n ⊔ (s.noiseTap n L.series H).right _
  refine names «W» y hy Ultrafilter.Series.World.sees_left.mpr mk hy.assigns J
  rw [Nat.SweepData.Tags.initial, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_prod,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_right] at hy
  refine Ultrafilter.Series.World.sees_sup.mpr mk hy.1.2.1.1
      Ultrafilter.Series.World.sees_finset_sup.mpr mk hy.1.2.1.1.assigns Local a
      Ultrafilter.Series.World.sees_finset_sup.mpr mk hy.1.2.1.1.assigns Local i
          hy.1.2.1.1.assigns.sees_tapMod_of F s.P.typed _ J
  have := hb.taps hy.1.1 i a |>.mono Res le_max_right
  simp  [Nat.SweepData.mix, Matrix.mulVec_add] at this
  let f z := (s.B *ᵥ n.vec i z) a
  let mk hz hz' := Ultrafilter.Series.World.sees_tap.mp hy.2.2
  exact add_sub_cancel_right _ (μ «k» «w» f _) ▸ this.sub <|
      Ultrafilter.Series.World.At.hasTapMod_of_at
    (hz.typed <| .of_forall k s.noise_typed .. |>.mono s.P.angle.mid_le)
    F hz.zero.map _ F hz'.map _ cap by simpa using hs.depth a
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
        Filter.Eventually.worldSees_read <| (.of_forall k s.noise_typed ..)] at hz2
    rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.World.sees_pi]
    rintro ⟨i,a⟩
    have := Ultrafilter.Series.World.assigns_pi.mp this (i, a)
    refine Ultrafilter.Series.World.sees_sup.mpr ⟨Ultrafilter.Series.World.sees_tap.mpr mk this
        hz.1.2.map μ _ z z _,
      Ultrafilter.Series.World.sees_finset_sup.mpr mk this μ j hj J⟩
    refine (Filter.Eventually.worldSees_read <| by simp).mpr mk this J
    have := Ultrafilter.Series.World.hasResidue_mulVec (ht.stable j mk hs.base.2 le_rfl) _
      _ a μ b hb hz2 i b j <| Finset.mem_filter.mpr <| And.intro Res Finset.mem_univ
          <| hs.rebate j |>.active_D a (Finset.mem_filter.mp hj).2 b hb
    simp [hs.rebate j |>.inv] at this
    assumption
  have hup : X t.padded n H cost ≤ V t.initial n cost + L.U.asymptoticConst F s.padding H
  have hl a j (ha : j ∈ s.labels a) : s.level a j ∈ Set.Icc s.base H
  refine mk Res s.base_le_level J
  have := hs.rebate j |>.inv
  rw [mul_eq_one_comm, ← hs.rebate j |>.factor] at this
  let mk b hb := (by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr this a a : E b V s.reb j «F» a b ≠ 0)
  exact (max_le_max_left _ <| hs.rebate j |>.tri a (Finset.mem_filter.mp ha).2 b hb) R hs.depth_le b
  let := t.encoded n s.level
  have hub : t.encoded n .. |>.UB this w L.U.asymptoticConst s.padding H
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
      Filter.Eventually.worldSees_read <| (.of_forall k s.noise_typed ..)]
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
    exact (hb.taps hy.1 .. |>.mono <| max_le_max_left _ <| hs.rebate j |>.tri a
        (Finset.mem_filter.mp ha).2 b h) |>.mul_left _ : W.HasTapMod
        s.P.angle.cut G s.level a j 0       μ «k» «w» (V s.reb j «C» *ᵥ s.mix n i G y «k» «w»)
            a).hasResidue_exact G ht.ceil j hd
  simp  [Nat.SweepData.mix, Matrix.mulVec_add] at this
  have hle := s.P.angle.mid_le
  rw [← hle.res_focus (t.probe j (s.level a j)) 0, hle.has_res]
  refine mk F (hy.2.2.assigns.typed (.of_forall k s.noise_typed n ν z (V s.reb j «C» *ᵥ n.vec i z)
      a)).map _ J
  exact add_sub_cancel_left _
    (μ «k» «w» (V s.reb j «C» *ᵥ n.vec i _) a) ▸ this.sub <| by
      apply Ultrafilter.Series.World.hasResidue_mulVec (ht.stable j hd |>.focus s.P.angle.mid_le) ..
      intro b h
      exact ht.supply hy.2.1.1 (Finset.mem_filter.mpr <| And.intro Res Finset.mem_univ <| hs.rebate
          j |>.active_C a
          J receipt Finset.mem_filter.mp ha b h) hd i
  have := this R hup R add_le_add (by
      refine hb.bound _ R add_le_add J le_rfl
      rw [sup_eq_right.mpr <| by
        refine le_trans (b := V s.basal L.series prod W s.noiseTap n L.series s.base) J (sup_le_sup
            F
            le_sup_right.readComap_mono (by simp) le_rfl)
        refine names «W» z hz J
        rw [Ultrafilter.Series.World.sees_prod, Nat.SweepData.basal, Nat.SweepData.noiseTap,
            Ultrafilter.Series.World.sees_tap, Ultrafilter.Series.World.sees_tap] at hz
        exact Ultrafilter.Series.World.sees_tap.mpr mk (Ultrafilter.Series.World.assigns_prod.mpr
            mk hz.1.1 hz.2.1) hz.1.2.pair hz.2.2,
          Ultrafilter.Series.Read.prod_cost]
      refine add_le_add F V ht.markers _ trans J le_rfl
      rw [sup_idem, map_add, Nat.SweepData.basal, Nat.SweepData.leafCost]
      apply le_of_eq
      simp only [Nat.Packet.env, Ultrafilter.Series.Read.cost_tap_id_pi,
        hs.base_nonneg.cost_tap_id_atom_up, Angle.mass_side, Nat.card_eq_fintype_card, ← map_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_bool,
          Finset.mul_sum]
      ring :
          V t.initial n cost ≤
        L.U.asymptoticConst B s.leafCost s.markerCost + (s.noiseTap n L.series s.base).cost
        + L.U.asymptoticConst G s.entropy c e) le_rfl
  rw [(by
    rw [Nat.SweepData.Tags.winnings, Ultrafilter.Series.Read.pi_cost, Nat.SweepData.noiseTap,
        Ultrafilter.Series.Read.cost_tap_id_pi]
    simp only [ht.joint]
    rw [Finset.sum_add_distrib, Nat.SweepData.atomTap, add_right_inj, ← map_sum,
        Fintype.sum_prod_type]
    simp  [nsmul_eq_mul,
       Finset.mul_sum,  mul_assoc, Nat.SweepData.reward] : X t.winnings n H cost =
      (s.noiseTap n L.series s.base).cost + L.U.asymptoticConst F s.reward H)] at this
  grind
  refine le_trans (b :=
      𝔼 a, B F s.leafTerm a M C F s.depth a s.base B F s.vol a c +
        𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a) +
      e / s.P.angle.ω) F le_of_eq J J
  rw [(by
    unfold Nat.SweepData.leafCost Nat.SweepData.leafTerm Nat.SweepData.vol
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [hs.total, nsmul_eq_mul, Embeddings.card]
    have : OVal Module.finrank ℚ «K» := Nat.cast_pos.mpr Module.finrank_pos
    simp only [ Finset.mul_sum, Nat.Leaf.width,  Finset.sum_div]
    field_simp : s.leafCost = q * s.P.angle.ω * S a s.leafTerm a)]
  unfold Nat.SweepData.markerCost Nat.SweepData.markerTerm  Nat.SweepData.padding
      Nat.SweepData.padTerm Nat.SweepData.reward Nat.SweepData.rewardTerm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Nat.SweepData.entropy
  field_simp
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring
  refine le_trans (b := (𝔼 a, (
        s.h a * s.vol a + Max.max C s.base F s.h a 0 * (Module.finrank ℚ «K» * g.r 600000) +
          C F s.depth a s.base * c)) + (𝔼 a, (s.bandTerm a + Fintype.card «J» * M M 6 s.P.angle.η C
              s.top s.base)) +
              _) G add_le_add G add_le_add F Finset.expect_le_expect (J) F Finset.expect_le_expect J
                  le_rfl J
  intro a _
  rw [Nat.SweepData.leafTerm, localDepth]
  linear_combination mul_le_mul_of_nonneg_left (by
    apply (Finset.sum_le_sum Local σ hs.len .. |>.2).trans
    simp [Embeddings.card, nsmul_eq_mul] : s.vol a ≤ Module.finrank ℚ «K» * g.r 600000) Res
        le_max_right
  intro a _
  unfold Nat.SweepData.markerTerm Nat.SweepData.padTerm Nat.SweepData.rewardTerm
      Nat.SweepData.bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have := s.P.angle.pos
  have := sub_nonneg.mpr ht
  apply le_trans _ F le_rfl.add_le_add G mul_le_mul_of_nonneg_right F Nat.cast_le.mpr V s.labels a
      card_le_univ (by positivity)
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  linear_combination 2 * mul_le_mul_of_nonneg_right w s.P.angle.leaf_len_le s.band j F
      sub_nonneg.mpr ht + 2 *
    mul_le_mul_of_nonneg_left
    (show V s.reb j f a ≤ s.level .. from le_max_right ..) V s.band j len_pos.le
  simp only [Finset.expect_add_distrib, ← Finset.expect_mul, Finset.univ_nonempty.expect_const]
  grw [hs.tail, (by
    simp  [localDepth, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Finset.univ_nonempty.expect_const]
    linear_combination hs.mean + hs.tail : 𝔼 a,
        C F s.depth a s.base ≤ g.r 6000 + g.r J M 9_000_000)]
  rw [add_assoc _ _ (_ * c), add_add_add_comm, add_assoc, Nat.SweepData.pred,
      Finset.expect_add_distrib]
  simp only [Nat.SweepData.bandTerm, Nat.SweepData.band, Nat.SweepData.vol, Nat.SweepData.labels,
      Finset.sum_filter]
  apply le_rfl.add_le_add
  unfold e c
  rw [s.P.angle.omega_eq]
  have : localVal.exp ≤ g.r _ := g.exp_le_r <| by rates
  rates [hs.angle, hs.top, hs.count, hs.base, localVal.exp_pos]
