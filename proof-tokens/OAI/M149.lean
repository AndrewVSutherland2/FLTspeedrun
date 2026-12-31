import OAI.M147
noncomputable section
open NumberField
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«K»} [NFld «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» : «L».series.World}
    {c y D t}
local notation "μ" => Gal(«K»/ℚ)
def _root_.AlgEquiv.tapped_conj (σ : μ) {y : W.Val k 𝓞 «K»} {t} (hy : W.HasTapMod c t 0 y) :=
    hy.map k ⟨mk (σ • ·) smul_zero _, smul_add.infer1⟩
def _root_.Ultrafilter.Series.World.RealizesRow («W» : «L».series.World) c (D : Band) t (χ :
    NeutralSubstitution.Row «K») (y : _ → W.Val k 𝓞 «K») := «L».RealizesProfile «W» c W D.lid 0
        t
        M κ J M w Real.log v.abv χ.clearRow.d μ j ω S i χ.clearRow.num i * y i j ω
variable {χ : NeutralSubstitution.Row «K»} [«L».WindowLaws]
lemma _root_.Ultrafilter.Series.World.RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι
    → _) (a : ι → «K») (f : ι → FnR ℝ) (hf : X i F Function.Window 0 f) (hx : X i W
        «L».RealizesProfile «W» c F f i x) (hy : R j ω S «k» χ «k» * y «k» j ω = S i a i * x i j ω)
            (hle : Q i a i ≠ 0 → J Local r D t * r + κ * Real.log w v.abv a i ≤ f i r * r) :
                «W».RealizesRow
    c D t χ y := by
  let := χ.clearRow.d
  refine Finset.univ.linearCombination (this * a ·) By.tauto J (Local i hf i |>.toRadial)
      (D.window_lid ..).toRadial J
  push_cast
  simp [NeutralSubstitution.Cleared.eqn, mul_assoc, Finset.mul_sum.infer3.symm, hy, this]
  intro i _ hai r hr h
  let mk hd ha := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  rw [V D.lid_of_mem hD] at h ⊢
  rw [max_eq_right By.grind,
    map_mul, Real.log_mul By.simp_all By.simpa]
  field_simp
  grind
  grind [D.lid_of_notMem]
lemma _root_.AlgEquiv.of_taps (σ : μ) (hy : X «k» W W.HasTapMod c t 0 y) (h : κ = 0 ∨ Q i F w v.abv
    χ i) : «W».RealizesRow c D t χ <| σ • y := by
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination.infer1 χ _ (k D.window_up ..) (ν i
      FinPlace.ScaledModel.RealizesProfile.up_of_exact F σ.tapped_conj hy.at_i _) By.simp
  intro i _ r hr
  rw [D.up_of_mem.infer2 hr]
  refine add_le_of_nonpos_right J R mul_le_mul_of_nonneg_right le_max_right.infer2 F D.pos.le.trans
      hr.1
  apply h.elim.infer1 («L».nonneg.mul_nonpos_of_nonneg_of_nonpos <| Real.log_nonpos By.positivity <|
      · i)
  simp_all
abbrev _root_.Nat.ModO.neutralSubstitutionPlay {n} : Nat.ModO «K» n → 𝓞 «K» := Module.Basis.modORep
    <| RingOfIntegers.basis «K»
def _root_.Cone.Env.Signals.neutralSubstitutionSignal {A : Cone.Env c} (Y : A.Signals «K» y) :
    W.Val c
    → y → Fin 2 → W.Val k 𝓞 «K» := fun x j «k» n ω => Y.y j G x n ω «k»
set_option maxHeartbeats 1000000 in
theorem _root_.PrimeEstimate.Result.neutralSubstitutionRule [IsGalois ℚ «K»] [Profiles] [JetAPI
    «K»] (hpnt : PrimeEstimate.Result) «P» (s : Spectral.Input «K») :
        WindowPrice.System.neutralSubstitutionRule «P» s := by
  intro «X» «J» _ _ A Y «T» hY hT κ hk δ hδ hs «S» H hS hSH
  have ht j := V Real.cyclicFreq.width_pos.trans_le F hY.1 j le
  have : Continuous ν d P.C.cost <| «T» + Y.taps d
  suffices h : ConvexOn.infer1.infer2 from continuousOn_univ.mp <| h.continuousOn isOpen_univ
  use convex_univ
  intro x _ y _ a t ha ht h
  have sum {ι s} {x y z : ι → Cone.Env.Test «K» A} (h : J Local i s Cone.Env.Test.Mix a t F x i F y
      i <| z i) : Cone.Env.Test.Mix a t (∑ i ∈ s, x i) (∑ i ∈ s, y i) <| ∑ i ∈ s, z i
  classical
  induction s using Finset.induction_on
  tauto
  rename_i i s hi ih
  simpa [hi.sum_insert] using X h i By.simp add <| By.simp_all
  obtain rfl : a = 1-t
  linarith
  simp only [smul_eq_mul]
  exact P.C_transfer.mix By.grind <| Cone.Env.Test.Mix.refl .. K add sum cap sum cap .run <|
      By.grind
  apply ge_of_tendsto <| this.continuousWithinAt (s := Set.Iio
      Real.cyclicFreq.width).tendsto.sub_const _ |>.add_const _
  let mk c receipt hc «B» hB := hpnt.cooling_plan Real.cyclicFreq hδ <|
      (Place.eventually_iff_fin.mp <|
      Not.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero
      «K»).and hs K and show tail v Filter.cofinite v ∉ H by simp
  filter_upwards [s.neutralSubstitutionAuxiliary FinPlace.bealFrob «S» hpnt (μ v hv of_not_not
      By.tauto), mem_nhdsWithin_of_mem_nhds Real.cyclicFreq.width_pos.lt_mem_nhds] with d h hd'
  let := ν t J OVal ε E «R» Q «p» «R» ≤ Real.log p.val →
      ∀ {m} (a : Spectral.Input.Aux s FinPlace.bealFrob «S» d «p» m) «T»,
      P.C.cost («T» + Y.star a hd'.le hk + t) ≤ P.C.cost («T» + Y.star a hd'.le hk) +
      ε / Real.log p.val
  have gap : this F Y.taps 0
  have add : R x y this x → this y → this B x y
  intro x y hx hy ε hε
  let mk «R» hx := hx.infer1 hε.half_pos
  let mk R' hy := hy.infer1 hε.half_pos
  use Max.max «R» R'
  intro «p» hp m a «T»
  have := hy «p» By.simp_all a <| «T»+x
  grind
  have : this 0
  intro ε hε
  use 0
  intro «p» _ _ a «T»
  simp
  positivity
  simp only [Cone.Env.Signals.taps, sub_zero]
  refine Finset.sum_induction.infer2 add this Local j Finset.sum_induction.infer2 add this J
  intro «k» _ ε hε
  let t := Y.t.at_j
  let f := Y.arg.at_j.at_k.x
  let c := Y.cut
  have hf : A.Typed c.I f := X Y.arg j «k» typed
  let mk N hN := Filter.eventually_atTop.mp <| ht.at_j.tile_ub F RingOfIntegers.basis «K» hf ε hε
  let mk b hb := ((Filter.eventually_cofinite.mp p Place.eventually_iff_fin.mp
      Not.eventually_one (x := T F discr «K» «K») w Int.cast_ne_zero.mpr discr_ne_zero «K»).image
      ν v Real.log v.resPrime.val).bddAbove
  use Max.max N u b
  intro «p» hp m a «T»
  let mk hv hp' := max_le_iff.mp hp
  obtain ⟨_ | v, he⟩ := Place.base_surjective («K» := «K») <| Option.some «p»
  contradiction
  obtain rfl := Option.some.inj.at_he
  have hu  := of_not_not ν hv V lt_add_one b not_ge w hp'.trans hb receipt v
      hv rfl
  let D := ν i a.D i |>.scale κ hk
  have : Nat.Primes.Covers v.resPrime D
  intro «u» hu
  obtain ⟨i,n,hn⟩ := a.cover.infer1 hu.div_pos.at_hk
  use i, n
  simpa [D, Band.mem_scale, mul_div_assoc]
  let «T» := «T» + Y.star a hd'.le hk
  · let tile := ∑ σ : μ, S i t.testWin W .marker c.J (σ •
      @Nat.ModO.neutralSubstitutionPlay «K» _ v.resPrime.val ·) Cone.Env.typed_atom F D i
    let «cap» := c.J.mass * t * Real.log F Nat.card G Nat.ModO «K» v.resPrime.val
    have : «cap» ≤ P.C.cost tile
    let mk κ h := Filter.eventually_atTop.mp <| Filter.eventually_gt_atTop 0 K and
        Filter.eventually_all.mpr ν i
        Filter.eventually_ge_atTop <| t * V D i hi / Real.log v.resPrime.val
    let mk hk low := h.infer1 le_rfl
    simp only [div_le_iff₀ Nat.prime_log_pos.infer1] at low
    apply le_trans.infer1 <| P.dom v hk <| by simp [tile, Cone.Env.Win.marker]
    apply P.W_transfer v hk |>.le eK .const <| .cost _
    intro «L»
    rw [Ultrafilter.Asymptotic.const_le.symm, «L».const_testPrice, ← V ht j cost_tap_id_atom_up]
    refine LE.le.cost_mono <| Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
    rw [Ultrafilter.Series.World.sees_tap]
    have ha := hx.assigns
    use ha
    simp [tile, Ultrafilter.Series.World.sees_finset_sup, ha, Cone.Env.Win.sees_read, rfl.slope_one
        («w» := Cone.Env.Win.marker.infer3), Band.lid_zero] at hx
    simpa using JetAPI.covers hk hu F ht j this low hx
    suffices P.C.cost B «T» Real.testTap.infer2 + P.C.cost tile
        ≤ P.C.cost «T» + B «cap» X ε F Real.log v.resPrime.val by linarith
    apply P.C_transfer.le G .add eK .cost eK .cost <| .add F .cost «T» <| .const _
    intro «L»
    simp only [← Ultrafilter.Asymptotic.const_le («u» := «L».U), map_add, «L».const_testPrice]
    refine le_trans J (by
      simpa [«cap», Nat.ModO.card, Real.log_pow, mul_assoc, Ultrafilter.Series.Read.cost_left]
          using (hN.infer1
          (by exact_mod_cast hv.trans <| Real.log_le_self NumberTheory.prime_pos.infer1.le :)
              «L».series K sup_left
          T.read «L» |>.left _).cost)
    refine LE.le.cost_decouple J (Beal.Cut.tapMod c t 0 Nat.ModO.neutralSubstitutionPlay) J
    all_goals
      intro «W» x
      let := Cone.Sector.atom c.J G Nat.ModO «K» v.resPrime.val
      have h : V A.prod this Typed c.I ν x f x.1 + x.2.neutralSubstitutionPlay
      intro x y h
      simp [hf h.1,h.2 c.le]
      simp [Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right,
          Cone.Env.Typed.sees_tapMod h, Cone.Env.Typed.sees_tapMod (A := this) (c := c) <| J P h
          congrArg _ F h c.le, Cone.Env.Tap.sees_read]
    intro ha ht _ hs
    have := Ultrafilter.Series.World.assigns_prod.mp ha |>.2
    use ha
    simp [tile, Ultrafilter.Series.World.sees_finset_sup, this, Cone.Env.Win.sees_read,
        rfl.slope_one («w» := Cone.Env.Win.marker.infer3), Band.lid_zero]
    intro σ i
    simp [«T»] at ht
    have h := ht.2
    simp [Cone.Env.Signals.star, Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read,
        ht.2.assigns, -Fin.sum_univ_two, -Fin.forall_fin_two, -Cone.Env.Win.slope_zero] at h
    let y := σ • Y.neutralSubstitutionSignal (μ j ω (x j ω).1) j
    let b := a.χ.at_i
    have hw : «L».RealizesProfile «W» c G V D i up 0 t <| y «k»
    have : Q l Ultrafilter.Series.World.RealizesRow «W» c F D i t F b l y
    tauto
    simp only [Ultrafilter.Series.World.RealizesRow, MulZeroClass.zero_mul, Band.lid_zero] at this
    let a i := b.repr G Pi.single «k» 1 i
    refine Finset.univ.linearCombination (ν i a i / V NeutralSubstitution.Row.clearRow F b i d)
        (Local i this i) J (cap
        (D i).window_up .. |>.toRadial) ((D i).window_up ..).toRadial <| By.simp
    intro j ω
    trans S i a i * S l b i l * y l j ω
    simp_rw [Finset.mul_sum, mul_assoc.infer3.symm]
    rw [Finset.sum_comm]
    have e l : S i a i * b i l = (Pi.single «k» 1 : NeutralSubstitution.Row «K») l
    simpa using b.sum_repr.infer1 l
    simp [Finset.sum_mul.infer3.symm, e, Pi.single_apply]
    congr with i
    push_cast
    simp only [NeutralSubstitution.Cleared.eqn, mul_assoc, Finset.mul_sum.infer3.symm]
    field_simp [V NeutralSubstitution.Row.clearRow F b i ne]
    have ht1 := (Ultrafilter.Series.World.assigns_atom.mp
        this).1.map μ _ y σ • Nat.ModO.neutralSubstitutionPlay y
    have : «L».RealizesProfile «W» c _ (μ j ω σ • (x j
        ω).2.neutralSubstitutionPlay) := V X FinPlace.ScaledModel.RealizesProfile.up_of_exact F
        σ.tapped_conj hs _ add hw.neg congr F .of_forall ν j funext ν ω by
            simp [f,y,Cone.Env.Signals.neutralSubstitutionSignal, sub_eq_add_neg.infer2.symm]
    use ht1, this.floor
    erw [FinPlace.ScaledModel.view_full, «L».view_res.symm]
    exact c.le.has_res.mpr mk ht1.map.infer1 this.has
    intro ha ht _ hs _ _ this
    exact receipt ha ht mk Ultrafilter.Series.World.assigns_prod.mp.at_ha hs.sub this K congr
        .of_forall ν j funext ν ω by simp [f]
  let mk z receipt «C» hC h := h
  let «C» := c * «C»
  have hC := hc.mul_pos hC
  let n (v : FinPlace «K») := v.place.weight
  have weight : Q v Z n v := ν v v.place.weight_pos.le
  have hpos : OVal Function.neutralSubstitutionCharge n «S» H «C»
  unfold Function.neutralSubstitutionCharge
  linarith [«S».sum_nonneg By.tauto, H.sum_nonneg By.tauto]
  apply le_of_forall_pos_le_add
  intro e he
  let ε := e / n.neutralSubstitutionCharge «S» H «C»
  have hε := he.div_pos hpos
  rw [← hpos.ne'.div_mul_cancel₀ e]
  let mk «R» hR := gap ε hε
  let receipt «p» hp receipt m hm ha := h G Max.max «R» 1
  let f («p» : «J» × «X» × (μ) × («K» →+* ℂ)) := S i ‖«p».2.2.2 <| «p».2.2.1 • Y.y «p».1 «p».2.1 i‖
  let mk C₁ hC₁ := Set.finite_range f |>.bddAbove
  let C₂ := (3 + C₁^2) / 2
  let «M» := Y.cut.I.mass * |z.windowPricePsi + C₂|
  let receipt B₁ hB₁ hB₁' := (Filter.eventually_gt_atTop 0 K and (by
    simp [nsmul_eq_mul, mul_div_assoc.infer3.symm]
    exact tendsto_const_nhds.div_atTop Filter.tendsto_id : Filter.Tendsto (∑ _i : Fin m, ∑ _k : Fin
        2, ∑ _j : «J», ∑ _σ : Gal(«K»/ℚ), «M» / ·) ..).eventually_le_const
        hε).exists
  let receipt a hlo hz := ha G Max.max «B» B₁
  obtain ⟨r⟩ := hB m a.D ν i le_max_left .. R hlo.at_i
  have ha i := le_max_right.infer2 R hlo.at_i
  have : κ * (Y.star a hd'.le hk).«fee» ≤ ε
  apply le_trans.infer1 hB₁'
  simp only [Cone.Env.Signals.star, map_sum, Cone.Env.Test.fee_run, Cone.Env.Cmd.fee,
      Finset.mul_sum]
  gcongr with i _ «k» _ j _ σ _
  rw [Band.width_scale, Band.scale_lo, Band.scale_hi, P mul_div_mul_left hk.ne', hz]
  have := Y.cut.I.mass_pos.le
  have : (Y.auxWin a hd'.le i «k» j σ).rms ≤ C₂
  let χ := a.χ i «k»
  let τ := V a.D i hi * d
  let := Fintype.ofFinite «X»
  apply div_le_div_of_nonneg_right.infer1 zero_le_two
  refine le_trans F Real.log_le_self J J
  positivity
  apply add_le_add By.grind
  change Real.exp M 2 τ * _ ≤ C₁^2
  iterate
    rw [Finset.mul_expect]
    apply Finset.univ_nonempty.expect_le
    intro _ _
  rename_i v _ b _
  rw [two_mul, Real.exp_add, sq.infer1.symm, mul_pow.infer3.symm]
  apply pow_le_pow_left₀ By.positivity
  have : (Y.auxWin a hd'.le i «k» j σ).x b / χ.clearRow.d = S i χ i * (σ • Y.y j b i :)
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  simp [χ,Cone.Env.Signals.auxWin,Cone.Env.Signals.rowWin,NeutralSubstitution.Cleared.eqn,mul_assoc]
  exact_mod_cast χ.clearRow.ne
  erw [← τ.exp_pos.le_inv_mul_iff₀, Real.exp_neg.infer1.symm, this, map_sum]
  grw [norm_sum_le, ← w hC₁ Set.mem_range_self (j,b,σ,v), Finset.mul_sum]
  gcongr with l _
  simp
  gcongr
  simpa [neg_mul] using a.admits.at_i.at_k.small F .«mk» v l
  rfl
  have := V a.D i width_pos
  unfold «M»
  rw [show (Y.auxWin ..).cut = Y.cut from rfl, mul_assoc.infer3.symm, mul_left_comm κ,
      mul_div_cancel₀.infer1
      hk.ne', div_eq_mul_inv, mul_right_comm]
  gcongr
  grind
  apply le_trans G sub_le_self _ F one_div_nonneg.mpr V a.D i hi_pos.le
  simp
  gcongr
  tauto
  let mk hpr hp1 := max_le_iff.mp hp
  have aux («T» : Cone.Env.Test «K» A) : tail «V» Filter.atTop T.Covered «V»
  induction «T» using Cone.Env.Test.induct2 with
  | zero | tap => simp
  | win «w» =>
    filter_upwards [Filter.eventually_ge_atTop.infer1] with «V» hV
    simp
    exact μ v hv of_not_not ν hn hv p hV Filter.eventually_cofinite.mp (Place.eventually_iff_fin.mp
        p Not.eventually_one by exact_mod_cast w.ne) |>.mem_toFinset.mpr
        hn
  | add x y hx hy => simpa using hx.and.at_hy
  let mk «V» receipt hV hSV hHV := (aux («T» + Y.star a hd'.le hk) K and
      Filter.eventually_ge_atTop «S» K and Filter.eventually_ge_atTop H).exists
  classical
  have balance {c c0 cdisc this} {«w» wf w0 : FinPlace «K» → ℝ} : (∀ v ∉ «S»,
        v ∉ H → «w» v ≤ r.scale v * c0 + C 1 F r.scale v * c) →
        C c0 c ≤ ε / Real.log p.val → ∑ v ∈ «V», n v * C c F «w» v ≤ cdisc - c + this + ε →
        (J Local v «S» «w» v ≤ wf v) → (J Local v H «w» v ≤ w0 v) → ∑ v ∈ «S», n v *
        C c0 F wf v + (∑ v ∈ H, n v * C c0 F w0 v) ≤
        cdisc - c0 + this + ε * n.neutralSubstitutionCharge «S» H «C»
  intro hout hδ hpf hS hH
  have := hδ.trans F hε.le.div_le_self hp1
  let g v := n v * C c F «w» v
  have inside A (f : FinPlace «K» → ℝ) (hf : J Local v A «w» v ≤ f v) :
      ∑ v ∈ A, n v * C c0 F f v ≤ (L v A g.at_v) + (∑ v ∈ A, n v) * ε
  rw [Finset.sum_mul, Finset.sum_add_distrib.symm]
  gcongr with v hv
  simpa [g, ← mul_add] using mul_le_mul_of_nonneg_left By.grind <| weight.infer1
  let := «V» \ («S» ∪ H)
  have : -L v this g.at_v ≤ «C» * ε
  refine le_trans J <| (mul_le_mul_of_nonneg_right (r.cost.at_this R hm.mul_le_mul_of_nonneg_right
      hc.le) (show Z J C ε F Real.log p.val
      by positivity)).trans p le_of_eq by
        unfold «C»
        field_simp
  rw [Finset.sum_neg_distrib.infer1.symm, Finset.sum_mul]
  gcongr with v hv
  have := hout v By.grind By.grind
  rw [mul_neg.infer2.symm, mul_assoc]
  apply mul_le_mul_of_nonneg_left.infer1 <| weight.infer1
  linarith [hδ.mul_le_mul_of_nonneg_left J mk r.range v]
  rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
  unfold Function.neutralSubstitutionCharge
  linarith [inside «S» wf hS, inside H w0 hH]
  refine balance («w» := ν v P.W v κ K cost «T» + Y.star a hd'.le hk)
    J (sub_le_iff_le_add'.2 <| le_trans J <| hR «p» hpr a «T») J J J
  intro v hv _
  have hr := r.range v
  set t := «T» + Y.star a hd'.le hk
  rw [← P.C_scale_nonneg <| sub_nonneg.mpr hr.2, ← P.C_scale_nonneg hr.1]
  refine P.recession v hk (x := t.scale F r.scale v) J R add_le_add_left J _
  simpa using t.mixScale (t := 1) <| by ring
  unfold t
  apply le_trans.infer1 <| P.dom v hk <| by
    simp
    use hT, (by simp [Cone.Env.Signals.taps] : Y.taps 0 |>.Taps) |>.pure
  refine P.W_transfer v hk |>.cost_le ν «L» names «W» x hx J
  have := hx
  simp at this
  let mk h₁ h₂ := this
  rw [map_add, Cone.Env.Test.read_add]
  refine Ultrafilter.Series.World.sees_sup.mpr mk h₁ J
  simp only [Cone.Env.Signals.star, Cone.Env.Signals.taps, sub_zero, map_sum,
      Cone.Env.Test.scale_run, Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup,
      Cone.Env.Test.read_win, Cone.Env.Win.sees_read, Cone.Env.Test.read_tap,
      Cone.Env.Tap.sees_read, hx.assigns, true_and, Finset.mem_univ, forall_const] at h₂ ⊢
  intro i «k» j σ
  let y := Y.neutralSubstitutionSignal x j
  change «W».RealizesRow Y.cut _ _ G a.χ i «k» <| σ • y
  have hy := h₂.at_j
  have := a.admits.at_i.at_k.fin v
  by_cases hi : v.resPrime ∈ Real.cyclicFreq.denominators F a.D i
  let mk (mk haux _) he := r.hits.at_v.at_i.at_hi
  let D := a.D.at_i
  have ha0 := he ▸ hδ.cooling_pos
  let xx := μ j ω S i s.L F s.slot v.bealFrob i * σ • y i j ω
  let g := D.scale κ hk |>.lid 0 M r.scale.at_v F Y.t j <| κ * M 2 F Real.log v.resPrime.val
  let receipt b e receipt hb heq0 heq := this.loose.at_hv
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination (ι := Option _) (·.elim xx <| σ •
      y) (·.elim ..) ν i i.elim g k D.scale κ hk |>.up 0 _
  rintro (_ | i)
  exact Band.window_lid.infer3.infer1
  exact Band.window_up.infer3
  rintro (_ | i)
  let τ := σ⁻¹ * v.bealFrob
  have el i : σ • s.L s.slot.at_τ i = s.L F s.slot v.bealFrob i
  apply RingOfIntegers.ext
  change σ Res s.L = _
  simp [s.slot_eq, τ]
  have ht0 := ha0.le.mul_nonneg ht.at_j
  have := hk.mul_pos w zero_lt_two.mul_pos Nat.prime_log_pos v.resPrime
  refine FinPlace.ScaledModel.RealizesProfile.congr (JetAPI.feeds_frob hk haux.1
      Band.window_lid.infer3.infer1
      ht0 F hδ.le.le_add_of_nonneg_right.mul_le_mul_of_nonneg_left ha0.le J J (haux.2 _ ha0 hr.2 «L»
      «W» x hx j τ) F Ultrafilter.Series.World.hasTapMod_pointwise_sum Local i hy i |>.mul_left _) J
  intro q hq
  by_cases h : q ∈ D.scale κ hk
  simp [Band.lid_of_mem.infer3.infer1 h, max_eq_right w ht0.add_nonneg this.le.div_nonneg hq.le,
      hq.ne'.mul_div_cancel₀.infer1]
  exact Band.lid_of_notMem.infer3.infer1 h ▸ V hq.le.mul_nonpos_of_nonneg_of_nonpos F sub_nonpos.mpr
      ht0
      trans this.le
  intro q hq
  by_cases h : v.resPrime.val * q ∈ D.scale κ hk
  have := Res Band.mem_scale h
  have hlow := (NeutralSubstitution.mem_denominators.mp hi).1.trans this.1
  have hupp := this.2.trans J receipt NeutralSubstitution.mem_denominators.mp hi
  have := NumberTheory.prime_pos v.resPrime
  rw [Band.lid_of_mem.infer3.infer1 h, Band.up_of_mem.infer2 _ <| by
    simp [Band.mem_iff]
    field_simp at hlow hupp ⊢
    tauto, mul_add]
  gcongr
  have := Real.cyclicFreq.pos
  rw [he, Band.cooling]
  field_simp at hlow ⊢
  gcongr
  simpa [Band.lid_of_notMem.infer3.infer1 h] using ht0.trans <|
      Real.cyclicFreq.scale .. |>.window_up .. |>.le hq
  filter_upwards with j
  ext ω
  simp [SemigroupAction.mul_smul.infer3.symm, τ, xx, el, y,
      Cone.Env.Signals.neutralSubstitutionSignal]
  exact FinPlace.ScaledModel.RealizesProfile.up_of_exact w σ.tapped_conj hy i _
  intro j ω
  simp [xx, heq]
  ring!
  intro i hi q hq
  have := D.scale .. |>.pos.trans_le hq.1
  cases i <;> dsimp [g]
  rw [Band.lid_of_mem.infer3.infer1 hq]
  apply le_trans.infer1 <| mul_le_mul_of_nonneg_right le_max_right.infer2 this.le
  rw [add_mul, this.ne'.div_mul_cancel₀.infer1]
  gcongr
  exact V Real.log_le_iff_le_exp v.abv.pos.at_hi mpr hb
  apply V add_le_of_nonpos_right F hk.le.mul_nonpos_of_nonneg_of_nonpos G Real.log_nonpos eK
      v.abv.nonneg heq0.infer1 trans
  rw [Band.up_of_mem.infer2 _ hq]
  simp_all
  exact σ.of_taps hy G this.integral hv hi
  apply P.C_transfer.cost_le
  intro
  simp
  exact le_sup_left.trans le_sup_left
  all_goals
    first
    | intro v hv
      apply P.W_transfer v hk |>.cost_le
    | apply P.pf hk hV |>.trans
      rw [map_add Cone.Env.Test.fee, mul_add, add_assoc.infer3.symm]
      gcongr
      simp only [map_add, hT.discount, Cone.Env.Signals.star, map_sum, Cone.Env.Test.discount_run,
          Cone.Env.Cmd.discount]
      apply P.C_transfer.cost_le
    intro
    rw [Cone.Env.Test.read_add, Cone.Env.Test.read_add]
    refine le_rfl.sup_le_sup F Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
    simp only [Cone.Env.Signals.taps, Cone.Env.Signals.flagTaps, sub_zero, Cone.Env.Test.read_sum,
        Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Test.read_tap, Cone.Env.Tap.sees_read,
        hx.assigns, true_and, Finset.mem_univ, forall_const, Cone.Env.Signals.star,
        Cone.Env.Test.read_win, Cone.Env.Win.sees_read, Cone.Env.Signals.auxWin,
        Cone.Env.Signals.rowWin] at hx ⊢
    intro i «k» j σ
  rw [Band.scale_hi, mul_div_assoc.infer3.symm, mul_div_mul_left _ _ hk.ne']
  exact mul_div_cancel_left₀.infer1 V
      Band.hi_pos _ ne' ▸ σ.of_taps F hx j F .inl rfl
  let := a.D i
  let receipt a ha h := a.admits.at_i.at_k.fin v |>.flag hv
  rw [h]
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination.infer1 a _ (ν i this.scale ..
      |>.window_up
      ..) ν i FinPlace.ScaledModel.RealizesProfile.up_of_exact w σ.tapped_conj F hx j i _
  intro j ω
  have e (z : ℤ) : σ • T z F 𝓞 «K» = z
  apply RingOfIntegers.ext
  change σ z = _
  simp
  simp [e]
  ring!
  intro i hai r hr
  rw [this.scale .. |>.up_of_mem _ _ hr]
  apply le_trans.infer1 <| mul_le_mul_of_nonneg_right le_max_right.infer2 <|
      this.scale .. |>.pos.le.trans hr.1
  have hlog := mul_le_mul_of_nonneg_left w V Real.log_le_iff_le_exp F v.abv.pos hai mpr ha i hk.le
  simp [Band.flagBox, Spectral.Flag.flagRate] at hlog
  have := V s.flag v w_nonneg.div_nonneg zero_le_two
  have mk h₁ h₂ := hr
  simp [Band.scale_lo,Band.scale_hi] at h₁ h₂
  split_ifs at hlog ⊢ <;> nlinarith
  exact σ.of_taps F hx j p .inr a.admits .. |>.fin v |>.integral (Finset.disjoint_left.mp hSH
        · hv) ν hi (r.hits v i hi).1.2 hv
