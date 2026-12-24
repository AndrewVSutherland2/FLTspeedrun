import OAI.M147
noncomputable section
open NumberField

-- From OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» :
    L.series.World} {c}
def _root_.AlgEquiv.tapped_conj (σ : Gal(«K»/ℚ)) {y : W.Val k 𝓞 «K»} {t }
    (hy : W.HasTapMod c t 0 y) := hy.map k ⟨mk (σ • ·) smul_zero _, smul_add _⟩

/-- The row `χ` applied to `y` realizes the specified profile after clearing denominators. -/
def _root_.Ultrafilter.Series.World.RealizesRow («W» : L.series.World) c  (D : Band) t  (χ :
    NeutralSubstitution.Row «K»)
    (y : Fin 2 → W.Val k 𝓞 «K»)  :=
  L.RealizesProfile «W» c W D.lid 0 t (κ * -Real.log F v.abv χ.clearRow.d) μ j ω S i χ.clearRow.num
      i *
      y i j ω

variable {y D t} {χ : NeutralSubstitution.Row «K»} [L.WindowLaws]
lemma _root_.Ultrafilter.Series.World.RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x :
    ι → W.Val _)
    (a : ι → «K») (f : ι → FnR ℝ) (hf : Q i Function.Window 0 <| f i)
    (hx : Q i L.RealizesProfile «W» c F f i <| x i)
    (hy : Q j Q ω S «k» χ «k» * y «k» j ω = S i a i * x i j ω)
    (hle : Q i a i ≠ 0 → J Local r D t * r + κ * Real.log w v.abv a i ≤ f i r * r) :
    «W».RealizesRow c D t χ y := by
  let := χ.clearRow.d
  refine Finset.univ.linearCombination (this * a ·) (by tauto) J (Local i hf i |>.toRadial)
      (D.window_lid ..).toRadial J
  intro j ω
  push_cast
  simp only [NeutralSubstitution.Cleared.eqn, mul_assoc, ← Finset.mul_sum, hy, this]
  intro i _ hai r hr h
  let mk hd ha := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  rw [P D.lid_of_mem _ hD] at h ⊢
  rw [max_eq_right w V lt_max_iff.mp h resolve_left lt_irrefl _,
    map_mul, Real.log_mul F v.abv.pos hd F v.abv.pos ha]
  field_simp
  linarith [hle i ha r hD]
  simp [P D.lid_of_notMem _ hD] at h

lemma _root_.AlgEquiv.of_taps (σ : Gal(«K»/ℚ)) (hy : Q «k» W.HasTapMod c t 0 <| y «k»)
    (h : κ = 0 ∨ Q i v.abv F χ i ≤ 1) : «W».RealizesRow c D t χ <| σ • y := by
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination _ χ _ (k D.window_up ..) (ν i
      FinPlace.ScaledModel.RealizesProfile.up_of_exact w σ.tapped_conj hy i _) cap rfl
  intro i _ r hr
  rw [P D.up_of_mem hr]
  refine add_le_of_nonpos_right (J) R mul_le_mul_of_nonneg_right Res le_max_right F D.pos.le.trans
      hr.1
  apply h.elim _ (L.nonneg.mul_nonpos_of_nonneg_of_nonpos <| Real.log_nonpos eK v.abv.nonneg <|
      · i)
  simp_all

/-! ### The cost of denominator places -/

abbrev _root_.Nat.ModO.neutralSubstitutionPlay {n } : Nat.ModO «K» n → 𝓞 «K» :=
    Module.Basis.modORep <|
    RingOfIntegers.basis «K»

/-! ### Transmission through the auxiliary rows -/

section
variable {«X»}
def _root_.Cone.Env.Signals.neutralSubstitutionSignal {A : Cone.Env «X»} {«J»} (Y : A.Signals «K»
    «J») {v : FinPlace «K»} {κ₀} {«L» : v.ScaledModel κ₀} {«W» : L.series.World} : W.Val «X»
    → «J» → Fin 2 → W.Val k 𝓞 «K» := fun x j «k» n ω => Y.y j G x n ω «k»

section

attribute [local simp] Cone.Env.Test.read_sum Ultrafilter.Series.World.sees_finset_sup
    Cone.Env.Tap.sees_read Cone.Env.Win.sees_read

end

variable [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {«J»} [Fintype «J»] (Y : A.Signals «K» «J»)
    {s : Spectral.Input «K»} {«S» d «p» m} (a : s.Aux FinPlace.bealFrob «S» d «p» m) (hd) {κ : ℝ}
        (hk :
    OVal κ) {v : FinPlace «K»} [Profiles] («P» : WindowPrice.System «K») («T») [IsGalois ℚ «K»]
        [JetAPI «K»]
lemma _root_.Cone.Env.Signals.neutralSubstitutionCooled (hv : v ∉ «S») (ht : Q j Z Y.t j) (hT :
    T.Pure)
    {δ r } : OVal δ → r ∈ Set.Icc 0 1 → (Q i v.resPrime ∈ s.band.denominators F a.D i →
      (v.abv F discr «K» = 1 ∧ s.Supply Y «T» hk δ v) ∧ r = s.band.cooling δ v.resPrime) →
          X P.W v κ cost B «T» W Y.star a hd hk ≤ r * P.C.cost B «T» F Y.taps 0 +
      C 1 r * P.C.cost B «T» W Y.star a hd hk := by
  intro hδ hr hs
  set t := «T» + Y.star a hd hk
  rw [← P.C_scale_nonneg <| sub_nonneg.mpr hr.2, ← P.C_scale_nonneg hr.1]
  refine P.recession v hk (x := t.scale r) (J) R add_le_add_left J _
  simpa using t.mixScale (t := 1) <| by ring
  unfold t
  apply le_trans _ <| P.dom v hk <| by
    simp
    use hT, (by simp [ Cone.Env.Signals.taps] : Y.taps 0 |>.Taps) |>.pure
  refine P.W_transfer v hk |>.cost_le ν L names «W» x hx J
  have := hx
  simp at this
  let mk h₁ h₂ := this
  rw [map_add, Cone.Env.Test.read_add]
  refine Ultrafilter.Series.World.sees_sup.mpr mk h₁ J
  simp only [Cone.Env.Signals.star, Cone.Env.Signals.taps, sub_zero, map_sum,
      Cone.Env.Test.scale_run, Cone.Env.Test.read_sum,
      Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Test.read_win, Cone.Env.Win.sees_read,
          Cone.Env.Test.read_tap, Cone.Env.Tap.sees_read,
      hx.assigns, true_and, Finset.mem_univ, forall_const] at h₂ ⊢
  intro i «k» j σ
  let y := Y.neutralSubstitutionSignal x j
  change «W».RealizesRow Y.cut _ _ G a.χ i «k» <| σ • y
  have hy := h₂ j
  have := X a.admits i «k» fin v
  by_cases hi : v.resPrime ∈ s.band.denominators F a.D i
  let mk haux he := hs i hi
  let D := a.D i
  have ha0 := he ▸ hδ.cooling_pos
  let xx  := μ j ω S i s.L F s.slot v.bealFrob i * σ • y i j ω
  let g := D.scale κ hk |>.lid 0 M r F Y.t j <| κ * M 2 F Real.log v.resPrime.val
  let receipt b e receipt hb heq0 heq := this.loose hv
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination (ι := Option _) (·.elim xx <| σ •
      y)
      (·.elim ..) ν i i.elim g k D.scale κ hk |>.up 0 _
  rintro (_ | i)
  exact Band.window_lid ..
  exact Band.window_up ..
  rintro (_ | i)
  let τ := σ⁻¹ * v.bealFrob
  have el i : σ • s.L F s.slot τ i = s.L F s.slot v.bealFrob i
  apply RingOfIntegers.ext
  change σ Res s.L = _
  simp [s.slot_eq, τ]
  have ht0 := ha0.le.mul_nonneg F ht j
  have := hk.mul_pos w zero_lt_two.mul_pos Nat.prime_log_pos v.resPrime
  refine FinPlace.ScaledModel.RealizesProfile.congr (JetAPI.feeds_frob hk haux.1 Res Band.window_lid
      ht0 F hδ.le.le_add_of_nonneg_right.mul_le_mul_of_nonneg_left ha0.le J J (haux.2
          r ha0 hr.2 L «W» x hx j τ) F Ultrafilter.Series.World.hasTapMod_pointwise_sum Local i hy i
              |>.mul_left _) J
  intro q hq
  by_cases h : q ∈ D.scale κ hk
  rw [P P Band.lid_of_mem h, max_eq_right w ht0.add_nonneg this.le.div_nonneg hq.le,
    add_sub_cancel_left, hq.ne'.mul_div_cancel₀ _]
  exact P P Band.lid_of_notMem h ▸ V hq.le.mul_nonpos_of_nonneg_of_nonpos F sub_nonpos.mpr ht0
      trans this.le
  intro q hq
  by_cases h : v.resPrime.val * q ∈ D.scale κ hk
  have := Res Band.mem_scale h
  have hlow := (NeutralSubstitution.mem_denominators.mp hi).1.trans this.1
  have hupp := this.2.trans J receipt NeutralSubstitution.mem_denominators.mp hi
  have := NumberTheory.prime_pos v.resPrime
  rw [P P Band.lid_of_mem h, P Band.up_of_mem _ <| by
    rw [Band.mem_scale, Band.mem_iff]
    field_simp at hlow hupp ⊢
    tauto, mul_add]
  gcongr
  have := s.band.pos
  rw [he, Band.cooling]
  field_simp at hlow ⊢
  nlinarith [Nat.prime_log_pos v.resPrime]
  simpa [P P Band.lid_of_notMem h] using ht0.trans <| s.band.scale .. |>.window_up .. |>.le hq
  apply Filter.Eventually.of_forall
  intro j
  ext ω
  simp [← SemigroupAction.mul_smul, τ, xx, el, y, Cone.Env.Signals.neutralSubstitutionSignal]
  exact FinPlace.ScaledModel.RealizesProfile.up_of_exact w σ.tapped_conj hy i _
  intro j ω
  simp [xx, heq]
  ring!
  intro i hi q hq
  have := D.scale .. |>.pos.trans_le hq.1
  cases i <;> dsimp [g]
  rw [P P Band.lid_of_mem hq]
  apply le_trans _ <| mul_le_mul_of_nonneg_right Res le_max_right this.le
  rw [add_mul, this.ne'.div_mul_cancel₀ _]
  gcongr
  exact V Real.log_le_iff_le_exp F v.abv.pos hi mpr hb
  apply V add_le_of_nonpos_right F hk.le.mul_nonpos_of_nonneg_of_nonpos G Real.log_nonpos eK
      v.abv.nonneg eK heq0 trans
  rw [P Band.up_of_mem _ hq]
  simp_all
  exact σ.of_taps hy G this.integral hv hi

/-! ### Cost of the neutral taps -/

variable (s «S») («P» : WindowPrice.System «K»)
lemma _root_.Cone.Env.Signals.neutralSubstitutionGap «T» (ht : Q j
    Z Y.t j) {ε } : OVal ε → E «R» Q «p» «R» ≤ Real.log p.val → ∀ {m} (a :
    Spectral.Input.Aux s FinPlace.bealFrob «S» d «p» m),
      (P.C.cost B «T» F Y.taps 0 - P.C.cost B «T» W Y.star a hd hk) * Real.log p.val ≤ ε := by
  let good := ν t J OVal ε E «R» Q «p» «R» ≤ Real.log p.val →
      ∀ {m} (a : Spectral.Input.Aux s FinPlace.bealFrob «S» d «p» m) «T»,
      P.C.cost («T» + Y.star a hd hk + t) ≤
        P.C.cost («T» + Y.star a hd hk) + ε / Real.log p.val
  have auxLemma : good F Y.taps 0
  have add : Q x Q y good x → good y → good B x y
  intro x y hx hy ε hε
  let mk «R» hx := hx _ hε.half_pos
  let mk R' hy := hy _ hε.half_pos
  use Max.max «R» R'
  intro «p» hp m a «T»
  have := hy «p» (by simp_all) a <| «T»+x
  grind
  have z : good 0
  intro ε hε
  use 0
  intro «p» _ _ a «T»
  simp
  positivity
  simp only [Cone.Env.Signals.taps, sub_zero]
  refine P Finset.sum_induction add z Local j P Finset.sum_induction add z J
  intro «k» _ ε hε
  let t := Y.t j
  let f := (Y.arg j «k»).x
  let c := Y.cut
  have hf : A.Typed c.I f := (Y.arg j «k»).typed
  let mk N hN := Filter.eventually_atTop.mp <| V ht j tile_ub F RingOfIntegers.basis «K» hf ε hε
  let mk b hb := ((Filter.eventually_cofinite.mp p Place.eventually_iff_fin.mp
      Not.eventually_one (x
      := T F discr «K» «K») w Int.cast_ne_zero.mpr discr_ne_zero «K»).image
    ν v Real.log v.resPrime.val).bddAbove
  use Max.max N u b
  intro «p» hp m a «T»
  let mk hv hp' := max_le_iff.mp hp
  obtain ⟨_ | v, he⟩ := Place.base_surjective («K» := «K») <| Option.some «p»
  contradiction
  obtain rfl  := Option.some.inj he
  have hu : v.abv F discr «K» = 1 := of_not_not ν hv V lt_add_one b not_ge w hp'.trans hb receipt v
      hv rfl
  let D := ν i a.D i |>.scale κ hk
  have hc : Nat.Primes.Covers v.resPrime D
  intro «u» hu
  obtain ⟨i,n,hn⟩ := a.cover _ F hu.div_pos hk
  use i, n
  simpa [D, Band.mem_scale, mul_div_assoc]
  let «T» := «T» + Y.star a hd hk
  · let tile := ∑ σ : Gal(«K» / ℚ), S i t.testWin W .marker c.J (σ •
      @Nat.ModO.neutralSubstitutionPlay «K» _
      _ v.resPrime.val ·) Cone.Env.typed_atom F D i
    let «cap» := c.J.mass * t * Real.log F Nat.card G Nat.ModO «K» v.resPrime.val
    have : «cap» ≤ P.C.cost tile
    let mk κ h := Filter.eventually_atTop.mp <| Filter.eventually_gt_atTop 0 K and
        Filter.eventually_all.mpr ν i
        Filter.eventually_ge_atTop <| t * V D i hi / Real.log v.resPrime.val
    let mk hk low := h _ le_rfl
    simp only [div_le_iff₀ eK Nat.prime_log_pos] at low
    apply le_trans _ <| P.dom v hk <| by simp [tile,  Cone.Env.Win.marker]
    apply P.W_transfer v hk |>.le eK .const <| .cost _
    intro L
    rw [← Ultrafilter.Asymptotic.const_le, L.const_testPrice, ← V ht j cost_tap_id_atom_up]
    refine LE.le.cost_mono <| Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
    rw [Ultrafilter.Series.World.sees_tap]
    have ha := hx.assigns
    use ha
    simp [tile, Ultrafilter.Series.World.sees_finset_sup, ha, Cone.Env.Win.sees_read, rfl.slope_one
        («w» := Cone.Env.Win.marker ..), Band.lid_zero] at hx
    simpa using JetAPI.covers hk hu F ht j hc low hx
    suffices P.C.cost B «T» Res Real.testTap + P.C.cost tile
        ≤ P.C.cost «T» + B «cap» J C ε F Real.log v.resPrime.val by linarith
    apply P.C_transfer.le G .add eK .cost eK .cost <| .add F .cost «T» <| .const _
    intro L
    simp only [← Ultrafilter.Asymptotic.const_le («u» := L.U), map_add, L.const_testPrice]
    refine le_trans J (by
      simpa [«cap», Nat.ModO.card, Real.log_pow, mul_assoc, Ultrafilter.Series.Read.cost_left]
          using (hN _
          (by exact_mod_cast hv.trans <| Real.log_le_self V NumberTheory.prime_pos _ le : )
              L.series K sup_left
          T.read L |>.left _).cost)
    refine LE.le.cost_decouple J (Beal.Cut.tapMod c t 0 Nat.ModO.neutralSubstitutionPlay) J
    all_goals
      intro «W» x
      let := Cone.Sector.atom c.J G Nat.ModO «K» v.resPrime.val
      have h : V A.prod this Typed c.I ν x f x.1 + x.2.neutralSubstitutionPlay
      intro x y h
      simp [hf h.1,h.2 c.le]
      simp [Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right,
          Cone.Env.Typed.sees_tapMod h,
          Cone.Env.Typed.sees_tapMod (A := this) (c := c) <| J P h
              congrArg _ F h c.le, Cone.Env.Tap.sees_read]
    intro ha ht _ hs
    have := Ultrafilter.Series.World.assigns_prod.mp ha |>.2
    use ha
    simp [tile, Ultrafilter.Series.World.sees_finset_sup, this, Cone.Env.Win.sees_read,
        rfl.slope_one
        («w» := Cone.Env.Win.marker ..), Band.lid_zero]
    intro σ i
    simp [«T»] at ht
    have h := ht.2
    simp [Cone.Env.Signals.star, Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read,
        ht.2.assigns, -Fin.sum_univ_two,
        -Fin.forall_fin_two, -Cone.Env.Win.slope_zero] at h
    let y := σ • Y.neutralSubstitutionSignal (μ j ω (x j ω).1) j
    let b := a.χ i
    have hw : L.RealizesProfile «W» c G V D i up 0 t <| y «k»
    have : Q l Ultrafilter.Series.World.RealizesRow «W» c F D i t F b l y := by tauto
    simp only [Ultrafilter.Series.World.RealizesRow, MulZeroClass.zero_mul, Band.lid_zero] at this
    let a i := b.repr G Pi.single «k» 1 i
    refine Finset.univ.linearCombination (ν i a i / V NeutralSubstitution.Row.clearRow F b i d)
        (Local i this i) J (cap
        (D i).window_up .. |>.toRadial) ((D i).window_up ..).toRadial <| by simp
    intro j ω
    trans S i a i * S l b i l * y l j ω
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have e l : S i a i * b i l = (Pi.single «k» 1 : NeutralSubstitution.Row «K») l
    simpa using b.sum_repr _ l
    simp [← Finset.sum_mul, e, Pi.single_apply]
    congr with i
    push_cast
    simp only [NeutralSubstitution.Cleared.eqn, mul_assoc, ← Finset.mul_sum]
    field_simp [V NeutralSubstitution.Row.clearRow F b i ne]
    have ht1 := (Ultrafilter.Series.World.assigns_atom.mp
        this).1.map μ _ y σ • Nat.ModO.neutralSubstitutionPlay y
    have : L.RealizesProfile «W» c _ (μ j ω σ • (x j
        ω).2.neutralSubstitutionPlay) := V X FinPlace.ScaledModel.RealizesProfile.up_of_exact F
            σ.tapped_conj hs _ add hw.neg
        congr F .of_forall ν j funext ν ω by
            simp [f,y,Cone.Env.Signals.neutralSubstitutionSignal, ← sub_eq_add_neg]
    use ht1, this.floor
    erw [FinPlace.ScaledModel.view_full, ← L.view_res]
    exact c.le.has_res.mpr mk eK ht1.map this.has
    intro ha ht _ hs _ _ this
    exact receipt ha ht mk (Ultrafilter.Series.World.assigns_prod.mp ha) hs.sub this K congr
        .of_forall ν j funext ν ω by simp [f]
  intro hε
  let mk «R» hR := auxLemma ε hε
  use «R», names «p» hp m ν a le_div_iff₀ F Nat.prime_log_pos «p» J
  rw [sub_le_iff_le_add']
  apply le_trans _ <| hR «p» hp ..
  apply P.C_transfer.cost_le
  intro
  simp
  exact le_sup_left.trans le_sup_left

end
theorem _root_.PrimeEstimate.Result.neutralSubstitutionRule [IsGalois ℚ «K»]
    [Profiles] [JetAPI «K»]
    (hpnt : PrimeEstimate.Result) «P» (s : Spectral.Input «K») :
        WindowPrice.System.neutralSubstitutionRule «P» s := by
  intro «X» «J» _ _ _ A Y «T» hY hT κ hk δ hδ hs «S» H hS hSH
  have ht j := V s.band.width_pos.trans_le F hY.1 j le
  -- It suffices to take the discount slightly smaller.
  have : Continuous ν d P.C.cost <| «T» + Y.taps d
  suffices h : ConvexOn .. from continuousOn_univ.mp <| h.continuousOn isOpen_univ
  use convex_univ
  intro x _ y _ a t ha ht h
  have sum {ι s} {x y z : ι → Cone.Env.Test «K» A} (h : J Local i s Cone.Env.Test.Mix a t F x i F y
      i
      <| z
      i) : Cone.Env.Test.Mix a t (∑ i ∈ s, x i) (∑ i ∈ s, y i) <| ∑ i ∈ s, z i
  classical
  induction s using Finset.induction_on
  tauto
  rename_i i s hi ih
  simpa [hi.sum_insert] using (h i <| by simp).add <| by simp_all
  obtain rfl : a = 1-t
  linarith
  simp only [smul_eq_mul]
  exact P.C_transfer.mix (by grind) <| Cone.Env.Test.Mix.refl .. |>.add <| sum cap sum cap .run <|
      by grind
  apply ge_of_tendsto <| this.continuousWithinAt  (s := Set.Iio
      s.band.width).tendsto.sub_const _ |>.add_const _
  let mk c receipt hc «B» hB := hpnt.cooling_plan s.band hδ <| (Place.eventually_iff_fin.mp <|
      Not.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero
      «K»).and hs |>.and <| show tail v Filter.cofinite v ∉ H by simp
  filter_upwards [s.neutralSubstitutionAuxiliary FinPlace.bealFrob «S» hpnt (μ v hv of_not_not
      (by tauto)),
    mem_nhdsWithin_of_mem_nhds s.band.width_pos.lt_mem_nhds] with d h hd'
  let mk z receipt «C» hC h := h
  let «C» := c * «C»
  have hC := hc.mul_pos hC
  let n (v : FinPlace «K») := v.place.weight
  have weight : Q v Z n v := ν v v.place.weight_pos.le
  have hpos : OVal Function.neutralSubstitutionCharge n «S» H «C»
  unfold Function.neutralSubstitutionCharge
  linarith [«S».sum_nonneg (by tauto), H.sum_nonneg (by tauto)]
  apply le_of_forall_pos_le_add
  intro e he
  let ε := e / n.neutralSubstitutionCharge «S» H «C»
  have hε := he.div_pos hpos
  rw [← hpos.ne'.div_mul_cancel₀ e]
  -- Choose a covering family with period large enough for the gap estimate.
  let mk «R» hR := Cone.Env.Signals.neutralSubstitutionGap Y s «S» hd'.le hk «P» «T» ht hε
  let receipt «p» hp receipt m hm ha := h G Max.max «R» 1
  let f («p» : «J» × «X» × Gal(«K»/ℚ) × («K» →+* ℂ))  :=
    S i ‖«p».2.2.2 <| «p».2.2.1 • Y.y «p».1 «p».2.1 i‖
  let mk C₁ hC₁ := Set.finite_range f |>.bddAbove
  let C₂ := (3 + C₁^2) / 2
  let «M» := Y.cut.I.mass * |z.windowPricePsi + C₂|
  let receipt B₁ hB₁ hB₁' := (Filter.eventually_gt_atTop 0 |>.and <| (by
    simp  [nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop Filter.tendsto_id : Filter.Tendsto (∑ _i : Fin m, ∑ _k : Fin
        2, ∑ _j :
        «J», ∑ _σ : Gal(«K»/ℚ), «M» / ·) ..).eventually_le_const
        hε).exists
  let receipt a hlo hz := ha G Max.max «B» B₁
  obtain ⟨r⟩ := hB m a.D ν i le_max_left .. R hlo i
  have ha i := le_max_right .. R hlo i
  have «fee» : κ * (Y.star a hd'.le hk).«fee» ≤ ε
  apply le_trans _ hB₁'
  simp only [Cone.Env.Signals.star, map_sum, Cone.Env.Test.fee_run, Cone.Env.Cmd.fee,
      Finset.mul_sum]
  gcongr with i _ «k» _ j _ σ _
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, P mul_div_mul_left hk.ne', hz]
  have hmass := Y.cut.I.mass_pos.le
  have : (Y.auxWin a hd'.le i «k» j σ).rms ≤ C₂
  let χ := a.χ i «k»
  let τ := V a.D i hi * d
  let := Fintype.ofFinite «X»
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans F Real.log_le_self J J
  positivity
  apply add_le_add <| by grind
  change Real.exp M 2 τ * _ ≤ C₁^2
  iterate
    rw [Finset.mul_expect]
    apply Finset.univ_nonempty.expect_le
    intro _ _
  rename_i v _ b _
  rw [two_mul, Real.exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ <| by positivity
  have : (Y.auxWin a hd'.le i «k» j σ).x b / χ.clearRow.d =
      S i χ i * (σ • Y.y j b i : )
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  simp [χ,Cone.Env.Signals.auxWin,Cone.Env.Signals.rowWin,NeutralSubstitution.Cleared.eqn,mul_assoc]
  exact_mod_cast χ.clearRow.ne
  erw [← τ.exp_pos.le_inv_mul_iff₀, ← Real.exp_neg, this, map_sum]
  refine norm_sum_le .. R le_trans J <| mul_le_mul_of_nonneg_left w hC₁ Set.mem_range_self (j, b,
      σ,
      v) <| by positivity
  rw [Finset.mul_sum]
  gcongr with l _
  simp
  gcongr
  simpa [neg_mul] using a.admits i «k» |>.small F .«mk» v l
  rfl
  have := V a.D i width_pos
  unfold «M»
  rw [show (Y.auxWin ..).cut = Y.cut from rfl, ← mul_assoc, mul_left_comm κ, mul_div_cancel₀ _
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
    have : ∀ᶠ v : FinPlace «K» in Filter.cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp <| Not.eventually_one <| by exact_mod_cast w.ne
    filter_upwards [Filter.eventually_ge_atTop _] with «V» hV
    simp
    exact μ v hv of_not_not ν hn hv <| hV <| Filter.eventually_cofinite.mp this |>.mem_toFinset.mpr
        hn
  | add x y hx hy => simpa using hx.and hy
  let mk «V» receipt hV hSV hHV := (aux («T» + Y.star a hd'.le hk) |>.and <|
      Filter.eventually_ge_atTop
      «S» |>.and <|
      Filter.eventually_ge_atTop H).exists
  -- Product formula and local comparisons.
  classical
  have balance {c c0 cdisc «fee»}
        {«w» wf w0 : FinPlace «K» → ℝ} :
        C c0 c * F Real.log p.val ≤ ε → ∑ v ∈ «V», n v * C c F «w» v ≤ cdisc - c + «fee» + ε →
        (J Local v «S» «w» v ≤ wf v) → (J Local v H «w» v ≤ w0 v) → (∀ v ∉ «S»,
            v ∉ H → «w» v ≤ r.scale
            v * c0 + C 1 F r.scale v * c) → ∑ v ∈ «S», n v *
        C c0 F wf v + (∑ v ∈  H, n v * C c0 F w0 v) ≤
      cdisc - c0 + «fee» + ε * n.neutralSubstitutionCharge «S» H «C»
  intro hgap hpf hS hH hout
  have hδ := V le_div_iff₀ F zero_lt_one.trans_le hp1 mpr hgap
  have := hδ.trans F hε.le.div_le_self hp1
  let g v := n v * C c F «w» v
  have inside A (f : FinPlace «K» → ℝ) (hf : J Local v A «w» v ≤ f v) :
      ∑ v ∈  A, n v * C c0 F f v ≤ (∑ v ∈  A, g v) + (∑ v ∈  A, n v) * ε
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  gcongr with v hv
  simpa  [g, ← mul_add] using mul_le_mul_of_nonneg_left (by grind) <| weight _
  let := «V» \ («S» ∪ H)
  have : -∑ v ∈ this, g v ≤ «C» * ε
  refine le_trans J <| (mul_le_mul_of_nonneg_right (r.cost this R hm.mul_le_mul_of_nonneg_right
      hc.le) (show Z J C ε F Real.log p.val
      by positivity)).trans <| le_of_eq <| by unfold «C»; field_simp
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  gcongr with v hv
  have := hout v (by grind) <| by grind
  rw [← mul_neg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ <| weight _
  linarith [hδ.mul_le_mul_of_nonneg_left J mk r.range v]
  rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
  unfold Function.neutralSubstitutionCharge
  linarith [inside «S» wf hS, inside H w0 hH]
  refine balance («w» := ν v P.W v κ |>.cost <| «T»
      + Y.star a hd'.le hk)
    (by tauto) J J J <| names v hv _ Cone.Env.Signals.neutralSubstitutionCooled Y a hd'.le hk «P»
        «T» hv ht hT hδ F r.range v
    μ i hi mk (r.hits v i hi).1.1 r.hits v i hi |>.2
  all_goals
    first
    | intro v hv
      apply P.W_transfer v hk |>.cost_le
    | apply P.pf hk hV |>.trans
      rw [map_add Cone.Env.Test.fee, mul_add, ← add_assoc]
      gcongr
      rw [map_add, hT.discount]
      simp only [Cone.Env.Signals.star, map_sum, Cone.Env.Test.discount_run, Cone.Env.Cmd.discount]
      apply P.C_transfer.cost_le
    intro
    rw [Cone.Env.Test.read_add, Cone.Env.Test.read_add]
    refine le_rfl.sup_le_sup F Ultrafilter.Series.Read.le_iff.mpr names «W» x hx J
    simp only [Cone.Env.Signals.taps, Cone.Env.Signals.flagTaps, sub_zero, Cone.Env.Test.read_sum,
        Ultrafilter.Series.World.sees_finset_sup,
        Cone.Env.Test.read_tap, Cone.Env.Tap.sees_read, hx.assigns, true_and, Finset.mem_univ,
            forall_const,
            Cone.Env.Signals.star,
            Cone.Env.Test.read_win, Cone.Env.Win.sees_read, Cone.Env.Signals.auxWin,
                Cone.Env.Signals.rowWin] at hx ⊢
    intro i «k» j σ
  simp only [Band.hi_scale,← mul_div_assoc, mul_div_mul_left _ _
      hk.ne',
      mul_div_cancel_left₀ _ V Band.hi_pos _ ne']
  exact
    σ.of_taps F hx j F .inl rfl
  let D := a.D i
  let receipt a ha h := a.admits i «k» |>.fin v |>.flag hv
  rw [h]
  apply Ultrafilter.Series.World.RealizesRow.of_linearCombination _ a _ (ν i D.scale .. |>.window_up
      ..) ν i FinPlace.ScaledModel.RealizesProfile.up_of_exact w σ.tapped_conj F hx j i _
  intro j ω
  have e (z : ℤ) : σ • T z F 𝓞 «K» = z
  apply RingOfIntegers.ext
  change σ z = _
  simp
  simp [e,Cone.Env.Signals.neutralSubstitutionSignal]
  ring!
  intro i hai r hr
  rw [D.scale .. |>.up_of_mem _ _ hr]
  apply le_trans _ <| mul_le_mul_of_nonneg_right Res le_max_right
      <| D.scale .. |>.pos.le.trans hr.1
  have hlog := mul_le_mul_of_nonneg_left w V Real.log_le_iff_le_exp F v.abv.pos hai mpr ha i hk.le
  simp  [Band.flagBox, Spectral.Flag.flagRate] at hlog
  have := V s.flag v w_nonneg.div_nonneg zero_le_two
  have mk h₁ h₂ := hr
  simp [Band.lo_scale,Band.hi_scale] at h₁ h₂
  split_ifs at hlog ⊢ <;> nlinarith
  exact
    σ.of_taps F hx j <| .inr <| a.admits .. |>.fin v |>.integral (Finset.disjoint_left.mp hSH
        · hv) ν hi (r.hits v i hi).1.2 hv
