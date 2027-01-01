-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M147
noncomputable section
open NumberField
  -- From OAI/NumberTheory/Beal/NeutralSubstitution/Gap.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/NeutralSubstitution.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ} {L : v.ScaledModel κ}
  {W : L.series.World} {c}
theorem _root_.AlgEquiv.tapped_conj (σ : Gal(K/ℚ)) {y : W.Val fun _ => 𝓞 K} {t}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map fun _ => (MulSemiringAction.toRingHom _ (𝓞 K) σ).toAddMonoidHom
def _root_.Ultrafilter.Series.World.RealizesRow (W : L.series.World) c (D : Band) t
    (χ : NeutralSubstitution.Row K) (y : _ → W.Val fun _ => 𝓞 K) :=
  L.RealizesProfile W c (D.lid 0 t (κ * -Real.log (v.abv χ.clearRow.d))) fun j ω =>
    ∑ i, χ.clearRow.num i * y i j ω
variable {y D t} {χ : NeutralSubstitution.Row K} [L.WindowLaws]
lemma _root_.Ultrafilter.Series.World.RealizesRow.of_linearCombination {ι : Type} [Fintype ι]
    (x : ι → _) (a : ι → K) (f : ι → FnR ℝ) : (∀ i, Function.Window 0 <| f i) →
        (∀ i, L.RealizesProfile W c (f i) <| x i) → (∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i
        * x i j ω) → (∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * Real.log (v.abv (a i)) ≤ f i r * r) →
        W.RealizesRow c D t χ y :=
  fun hf hx hy hle => by
    let := χ.clearRow.d
    refine
      Finset.univ.linearCombination (this * a ·) (by solve_by_elim) ?_ (fun i _ => hf i |>.toRadial)
        D.window_lid.infer3.toRadial ?_
    push_cast
    simp [NeutralSubstitution.Cleared.eqn, mul_assoc, ← Finset.mul_sum, hy, this]
    intro i _ hai r hr h
    let ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
    by_cases hD : r ∈ D
    rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right (by grind), map_mul, Real.log_mul (by simp_all) (by simpa)]
    field_simp
    grind
    grind [D.lid_of_notMem]
lemma _root_.AlgEquiv.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 <| y k)
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) : W.RealizesRow c D t χ <| σ • y := by
  apply
    Ultrafilter.Series.World.RealizesRow.of_linearCombination.infer1 χ _
        (fun _ => D.window_up.infer2)
      (fun i => FinPlace.ScaledModel.RealizesProfile.up_of_exact (σ.tapped_conj (hy i)) _)
      (by simp)
  refine fun i _ r hr => D.up_of_mem _ _ hr ▸ ?_
  refine
    Trans.trans (add_le_of_nonpos_right ?_)
      (mul_le_mul_of_nonneg_right le_max_right.infer2 (D.pos.le.trans hr.1))
  apply
    h.elim.infer1
      (L.nonneg.mul_nonpos_of_nonneg_of_nonpos <| Real.log_nonpos (by positivity) <| · i)
  simp_all
abbrev _root_.Nat.ModO.neutralSubstitutionPlay {n} : Nat.ModO K n → 𝓞 K :=
  Module.Basis.modORep <| RingOfIntegers.basis K
def _root_.Cone.Env.Signals.neutralSubstitutionSignal {A : Cone.Env c} : A.Signals K y → W.Val c →
    y → Fin 2 → W.Val fun _ => 𝓞 K :=
  fun Y x j k n ω => Y.y j (x n ω) k
set_option maxHeartbeats 1000000 in
theorem _root_.PrimeEstimate.Result.neutralSubstitutionRule [IsGalois ℚ K] [Profiles]
    [JetAPI K] (hpnt : PrimeEstimate.Result) P (s : Spectral.Input K) :
    WindowPrice.System.neutralSubstitutionRule P s := by
  intro X J _ _ A Y T hY hT κ hk δ hδ hs S H hS hSH
  have ht j := (Real.cyclicFreq.width_pos.trans_le (hY.1 j)).le
  have : Continuous fun d => P.C.cost <| T + Y.taps d
  suffices h : ConvexOn .. from continuousOn_univ.mp <| h.continuousOn isOpen_univ
  use convex_univ
  intro x _ y _ a t ha ht h
  have sum {ι s} {x y z : ι → Cone.Env.Test K A}
    (h : ∀ i ∈ s, Cone.Env.Test.Mix a t (x i) (y i) <| z i) :
    Cone.Env.Test.Mix a t (∑ i ∈ s, x i) (∑ i ∈ s, y i) <| ∑ i ∈ s, z i
  classical
  induction s using Finset.induction_on
  tauto
  rename_i i s hi ih
  simpa [hi.sum_insert] using (h i (by simp)).add <| by simp_all
  obtain rfl : a = 1 - t := eq_sub_of_add_eq h
  simp only [smul_eq_mul]
  exact
    P.C_transfer.mix (by grind) <|
      (Cone.Env.Test.Mix.refl ..).add (sum fun _ _ => sum fun _ _ => .run <| (by grind))
  apply
    ge_of_tendsto <|
      this.continuousWithinAt (s := Set.Iio Real.cyclicFreq.width).tendsto.sub_const
          _ |>.add_const
        _
  let ⟨c, ⟨hc, B, hB⟩⟩ :=
    hpnt.cooling_plan Real.cyclicFreq hδ <|
      ((Place.eventually_iff_fin.mp <|
                Not.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K))).and
            hs).and
        (show ∀ᶠ v in Filter.cofinite, v ∉ H by simp)
  filter_upwards [s.neutralSubstitutionAuxiliary FinPlace.bealFrob S hpnt
      fun v hv => of_not_not (by solve_by_elim),
    mem_nhdsWithin_of_mem_nhds Real.cyclicFreq.width_pos.lt_mem_nhds] with d h hd'
  let := fun t =>
    ∀ ε,
      0 < ε →
        ∃ R,
          ∀ p,
            R ≤ Real.log p.val →
              ∀ {m} (a : Spectral.Input.Aux s FinPlace.bealFrob S d p m) T,
                P.C.cost (T + Y.star a hd'.le hk + t) ≤
                  P.C.cost (T + Y.star a hd'.le hk) + ε / Real.log p.val
  have gap : this (Y.taps 0)
  have add : ∀ x y, this x → this y → this (x + y)
  intro x y hx hy ε hε
  let ⟨R, hx⟩ := hx _ hε.half_pos
  let ⟨R', hy⟩ := hy _ hε.half_pos
  use Max.max R R'
  intro p hp m a T
  have := hy p (by simp_all) a <| T + x
  grind
  have : this 0
  refine fun ε hε => ⟨0, fun p _ _ a T => ?_⟩
  simp
  positivity
  simp only [Cone.Env.Signals.taps, sub_zero]
  refine Finset.sum_induction _ _ add this fun j _ =>
      Finset.sum_induction _ _ add this fun k _ ε hε => ?_
  let t := Y.t j
  let f := (Y.arg j k).x
  let c := Y.cut
  have hf : A.Typed c.I f := (Y.arg j k).typed
  let ⟨N, hN⟩ := Filter.eventually_atTop.mp <| (ht j).tile_ub (RingOfIntegers.basis K) hf ε hε
  let ⟨b, hb⟩ :=
    ((Filter.eventually_cofinite.mp
            (Place.eventually_iff_fin.mp
              (Not.eventually_one (x := (discr K : K))
                (Int.cast_ne_zero.mpr (discr_ne_zero K))))).image
        fun v => Real.log v.resPrime.val).bddAbove
  use Max.max N (b + 1)
  intro p hp m a T
  let ⟨hv, hp'⟩ := max_le_iff.mp hp
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) <| Option.some p
  contradiction
  obtain rfl := Option.some.inj he
  have hu := of_not_not fun hv => (lt_add_one b).not_ge (hp'.trans (hb ⟨v, hv, rfl⟩))
  let D := fun i => a.D i |>.scale κ hk
  have : Nat.Primes.Covers v.resPrime D
  intro u hu
  obtain ⟨i, n, hn⟩ := a.cover _ (hu.div_pos hk)
  use i, n
  simpa [D, Band.mem_scale, mul_div_assoc]
  let T := T + Y.star a hd'.le hk
  · let tile :=
      ∑ σ : Gal(K/ℚ),
        ∑ i,
          t.testWin
            (.marker c.J (σ • @Nat.ModO.neutralSubstitutionPlay K _ _ v.resPrime.val ·)
              Cone.Env.typed_atom)
            (D i)
    let «cap» := c.J.mass * t * Real.log (Nat.card (Nat.ModO K v.resPrime.val))
    have hcap : «cap» ≤ P.C.cost tile
    let ⟨κ, h⟩ :=
      Filter.eventually_atTop.mp <|
        (Filter.eventually_gt_atTop 0).and
          (Filter.eventually_all.mpr fun i =>
            Filter.eventually_ge_atTop <| t * (D i).hi / Real.log v.resPrime.val)
    let ⟨hk, low⟩ := h _ le_rfl
    simp only [div_le_iff₀ Nat.prime_log_pos.infer1] at low
    apply le_trans.infer1 <| P.dom v hk <| by simp [tile, Cone.Env.Win.marker]
    exact (P.W_transfer v hk |>.le (.const _) <| .cost _) fun L => by
      rw [Ultrafilter.Asymptotic.const_le.symm, L.const_testPrice, ← (ht j).cost_tap_id_atom_up]
      refine LE.le.cost_mono <| Ultrafilter.Series.Read.le_iff.mpr fun W x hx => ?_
      rw [Ultrafilter.Series.World.sees_tap]
      have ha := hx.assigns
      use ha
      simp [tile, Ultrafilter.Series.World.sees_finset_sup, ha, Cone.Env.Win.sees_read,
        rfl.slope_one (w := Cone.Env.Win.marker.infer3), Band.lid_zero] at hx
      simpa using JetAPI.covers hk hu (ht j) this low hx
    suffices
      P.C.cost (T + Real.testTap ..) + P.C.cost tile ≤
        P.C.cost T + («cap» + ε / Real.log v.resPrime.val)
      by linear_combination this + hcap
    refine (P.C_transfer.le (.add (.cost _) (.cost _)) <| .add (.cost T) <| .const _) fun L => ?_
    simp only [← Ultrafilter.Asymptotic.const_le (u := L.U), map_add, L.const_testPrice]
    refine
      le_trans ?_
        (by
          simpa [«cap», Nat.ModO.card, Real.log_pow, mul_assoc,
            Ultrafilter.Series.Read.cost_left] using
            ((hN _
                    (by
                      exact_mod_cast hv.trans <| Real.log_le_self (NumberTheory.prime_pos _).le :)
                    L.series).sup_left
                (T.read L |>.left _)).cost)
    refine LE.le.cost_decouple ?_ (Beal.Cut.tapMod c t 0 Nat.ModO.neutralSubstitutionPlay) ?_
    all_goals
      intro W x
      let := Cone.Sector.atom c.J (Nat.ModO K v.resPrime.val)
      have h : (A.prod this).Typed c.I fun x => f x.1 + x.2.neutralSubstitutionPlay
      exact fun x y h => by simp [hf h.1, h.2 c.le]
      simp [Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right,
        Cone.Env.Typed.sees_tapMod h,
        Cone.Env.Typed.sees_tapMod (A := this) (c := c) <| fun _ _ h => congrArg _ (h c.le),
        Cone.Env.Tap.sees_read]
    intro ha ht _ hs
    have := Ultrafilter.Series.World.assigns_prod.mp ha |>.2
    use ha
    simp [tile, Ultrafilter.Series.World.sees_finset_sup, this, Cone.Env.Win.sees_read,
      Band.lid_zero]
    intro σ i
    simp [T] at ht
    have h := ht.2
    simp [Cone.Env.Signals.star, Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read,
      ht.2.assigns, -Fin.sum_univ_two, -Fin.forall_fin_two, -Cone.Env.Win.slope_zero] at h
    let y := σ • Y.neutralSubstitutionSignal (fun j ω => (x j ω).1) j
    let b := a.χ i
    have hw : L.RealizesProfile W c ((D i).up 0 t) <| y k
    have : ∀ l, Ultrafilter.Series.World.RealizesRow W c (D i) t (b l) y := by tauto
    simp only [Ultrafilter.Series.World.RealizesRow, MulZeroClass.zero_mul, Band.lid_zero] at this
    let a i := b.repr (Pi.single k 1) i
    refine
      Finset.univ.linearCombination (fun i => a i / (NeutralSubstitution.Row.clearRow (b i)).d)
          (fun i _ => this i) ?_ (fun _ _ => (D i).window_up .. |>.toRadial)
          ((D i).window_up ..).toRadial <|
        by simp
    intro j ω
    trans ∑ i, a i * ∑ l, b i l * y l j ω
    simp_rw [Finset.mul_sum, mul_assoc.infer3.symm]
    rw [Finset.sum_comm]
    have e l : ∑ i, a i * b i l = (Pi.single k 1 : NeutralSubstitution.Row K) l
    simpa using b.sum_repr _ l
    simp [← Finset.sum_mul, e, Pi.single_apply]
    congr with i
    push_cast
    simp only [NeutralSubstitution.Cleared.eqn, mul_assoc, Finset.mul_sum.infer3.symm]
    field_simp [(NeutralSubstitution.Row.clearRow (b i)).ne]
    have ht1 :=
      (Ultrafilter.Series.World.assigns_atom.mp this).1.map fun _ y =>
        σ • Nat.ModO.neutralSubstitutionPlay y
    have : L.RealizesProfile W c _ fun j ω => σ • (x j ω).2.neutralSubstitutionPlay :=
      ((FinPlace.ScaledModel.RealizesProfile.up_of_exact (σ.tapped_conj hs) _).add hw.neg).congr
        (.of_forall fun j =>
          funext fun ω => by
            simp [f, y, Cone.Env.Signals.neutralSubstitutionSignal, ← sub_eq_add_neg]
            exact sub_eq_iff_eq_add'.mpr (map_add (MulSemiringAction.toRingHom _ (𝓞 K) σ) _ _))
    use ht1, this.floor
    erw [FinPlace.ScaledModel.view_full, L.view_res.symm]
    exact c.le.has_res.mpr ⟨ht1.map.infer1, this.has⟩
    intro ha ht _ hs _ _ this
    exact
      ⟨ha, ht,
        ⟨Ultrafilter.Series.World.assigns_prod.mp ha,
          (hs.sub this).congr (.of_forall fun j => funext fun ω => by simp [f])⟩⟩
  let ⟨z, ⟨C, hC, h⟩⟩ := h
  let C := c * C
  have hC := hc.mul_pos hC
  let n (v : FinPlace K) := v.place.weight
  have weight : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  have hpos : 0 < Function.neutralSubstitutionCharge n S H C
  unfold Function.neutralSubstitutionCharge
  linarith only [hC, S.sum_nonneg fun v _ => weight v, H.sum_nonneg fun v _ => weight v]
  refine le_of_forall_pos_le_add fun e he => ?_
  let ε := e / n.neutralSubstitutionCharge S H C
  have hε := he.div_pos hpos
  rw [← hpos.ne'.div_mul_cancel₀ e]
  let ⟨R, hR⟩ := gap ε hε
  let ⟨p, hp, ⟨m, hm, ha⟩⟩ := h (Max.max R 1)
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) :=
    ∑ i, ‖p.2.2.2 <| p.2.2.1 • Y.y p.1 p.2.1 i‖
  let ⟨C₁, hC₁⟩ := Set.finite_range f |>.bddAbove
  let C₂ := (3 + C₁ ^ 2) / 2
  let M := Y.cut.I.mass * |z.windowPricePsi + C₂|
  let ⟨B₁, hB₁, hB₁'⟩ :=
    ((Filter.eventually_gt_atTop 0).and
        ((by  simp [← mul_div_assoc]
              exact tendsto_const_nhds.div_atTop Filter.tendsto_id :
              Filter.Tendsto (∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / ·)
                ..).eventually_le_const
          hε)).exists
  let ⟨a, hlo, hz⟩ := ha (Max.max B B₁)
  obtain ⟨r⟩ := hB m a.D fun i => Trans.trans le_max_left.infer2 (hlo i)
  have ha i := Trans.trans le_max_right.infer2 (hlo i)
  have : κ * (Y.star a hd'.le hk).fee ≤ ε
  apply le_trans _ hB₁'
  simp only [Cone.Env.Signals.star, map_sum, Cone.Env.Test.fee_run, Cone.Env.Cmd.fee,
    Finset.mul_sum]
  gcongr with i _ k _ j _ σ _
  rw [Band.width_scale, Band.scale_lo, Band.scale_hi, mul_div_mul_left _ _ hk.ne', hz]
  have := Y.cut.I.mass_pos.le
  have : (Y.auxWin a hd'.le i k j σ).rms ≤ C₂
  let χ := a.χ i k
  let τ := (a.D i).hi * d
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (Real.log_le_self (by positivity)) <| add_le_add (by grind) (?_ : Real.exp (2
      * τ) * _ ≤ C₁ ^ 2)
  iterate
    rw [Finset.mul_expect]
    apply Finset.univ_nonempty.expect_le
    intro _ _
  rename_i v _ b _
  rw [two_mul, Real.exp_add, sq.infer1.symm, mul_pow.infer3.symm]
  apply pow_le_pow_left₀ (by positivity)
  have : (Y.auxWin a hd'.le i k j σ).x b / χ.clearRow.d = ∑ i, χ i * (σ • Y.y j b i :) := by
    rw [div_eq_iff, mul_comm, Finset.mul_sum]
    simp [χ, Cone.Env.Signals.auxWin, Cone.Env.Signals.rowWin, NeutralSubstitution.Cleared.eqn,
      mul_assoc]
    exact_mod_cast χ.clearRow.ne
  erw [τ.exp_pos.le_inv_mul_iff₀.symm, Real.exp_neg.infer1.symm, this, map_sum]
  refine
    Trans.trans norm_sum_le.infer2
      (le_trans ?_ <|
        mul_le_mul_of_nonneg_left (hC₁ (Set.mem_range_self (j, b, σ, v))) <| by positivity)
  rw [Finset.mul_sum]
  gcongr with l _
  simp
  gcongr
  simpa [neg_mul] using a.admits i k |>.small (.mk v) l
  have := (a.D i).width_pos
  unfold M
  rw [show (Y.auxWin ..).cut = Y.cut from rfl, mul_assoc.infer3.symm, mul_left_comm κ,
    mul_div_cancel₀ _ hk.ne', div_eq_mul_inv, mul_right_comm]
  gcongr
  grind
  apply le_trans (sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le))
  simp
  gcongr
  exact ha i
  let ⟨hpr, hp1⟩ := max_le_iff.mp hp
  have aux (T : Cone.Env.Test K A) : ∀ᶠ V in Filter.atTop, T.Covered V
  induction T using Cone.Env.Test.induct2 with
  | zero | tap => simp
  | win w =>
    filter_upwards [Filter.eventually_ge_atTop.infer1] with V hV
    simp
    exact fun v hv =>
      of_not_not fun hn =>
        hv
          (hV
            (Filter.eventually_cofinite.mp
                (Place.eventually_iff_fin.mp
                  (Not.eventually_one (by exact_mod_cast w.ne))) |>.mem_toFinset.mpr
              hn))
  | add x y hx hy => simpa using hx.and hy
  let ⟨V, ⟨hV, hSV, hHV⟩⟩ :=
    ((aux (T + Y.star a hd'.le hk)).and
        ((Filter.eventually_ge_atTop S).and (Filter.eventually_ge_atTop H))).exists
  classical
  have balance {c c0 cdisc this} {w wf w0 : FinPlace K → ℝ} :
    (∀ v ∉ S, v ∉ H → w v ≤ r.scale v * c0 + (1 - r.scale v) * c) →
      c0 - c ≤ ε / Real.log p.val →
        ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + this + ε →
          (∀ v ∈ S, w v ≤ wf v) →
            (∀ v ∈ H, w v ≤ w0 v) →
              ∑ v ∈ S, n v * (c0 - wf v) + ∑ v ∈ H, n v * (c0 - w0 v) ≤
                cdisc - c0 + this + ε * n.neutralSubstitutionCharge S H C :=
                    fun hout hδ hpf hS hH => by
    have hsmall := hδ.trans (hε.le.div_le_self hp1)
    let g v := n v * (c - w v)
    have inside A (f : FinPlace K → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε
    rw [Finset.sum_mul, Finset.sum_add_distrib.symm]
    gcongr with v hv
    simpa [g, ← mul_add] using mul_le_mul_of_nonneg_left (by grind) <| weight.infer1
    let := V \ (S ∪ H)
    have : -∑ v ∈ this, g v ≤ C * ε
    refine
      le_trans ?_ <|
        (mul_le_mul_of_nonneg_right
              (Trans.trans (r.cost this) (hm.mul_le_mul_of_nonneg_right hc.le))
              (show 0 ≤ ε / Real.log p.val by positivity)).trans
          (le_of_eq
            (by
              unfold C
              field_simp))
    rw [Finset.sum_neg_distrib.infer1.symm, Finset.sum_mul]
    gcongr with v hv
    have := hout v (by grind) (by grind)
    rw [mul_neg.infer2.symm, mul_assoc]
    apply mul_le_mul_of_nonneg_left.infer1 <| weight.infer1
    linarith only [this, hδ.mul_le_mul_of_nonneg_left (r.range v).1]
    rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
    unfold Function.neutralSubstitutionCharge
    linarith only [this, hpf, hsmall, inside S wf hS, inside H w0 hH]
  refine
    balance (w := fun v => (P.W v κ).cost (T + Y.star a hd'.le hk)) ?_
      (sub_le_iff_le_add'.2 <| le_trans ?_ <| hR p hpr a T) ?_ ?_ ?_
  intro v hv _
  have hr := r.range v
  set t := T + Y.star a hd'.le hk
  rw [← P.C_scale_nonneg <| sub_nonneg.mpr hr.2, ← P.C_scale_nonneg hr.1]
  refine Trans.trans (P.recession v hk (x := t.scale (r.scale v)) ?_) (add_le_add_left ?_ _)
  simpa using t.mixScale (t := 1) <| by ring
  unfold t
  apply
    le_trans.infer1 <|
      P.dom v hk <| by
        simp
        use hT, (by simp [Cone.Env.Signals.taps] : Y.taps 0 |>.Taps) |>.pure
  refine P.W_transfer v hk |>.cost_le fun L W x hx => ?_
  have := hx
  simp at this
  let ⟨h₁, h₂⟩ := this
  rw [map_add, Cone.Env.Test.read_add]
  refine Ultrafilter.Series.World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [Cone.Env.Signals.star, Cone.Env.Signals.taps, sub_zero, map_sum,
    Cone.Env.Test.scale_run, Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup,
    Cone.Env.Test.read_win, Cone.Env.Win.sees_read, Cone.Env.Test.read_tap,
    Cone.Env.Tap.sees_read, hx.assigns, true_and, Finset.mem_univ, forall_const] at h₂ ⊢
  intro i k j σ
  let y := Y.neutralSubstitutionSignal x j
  change W.RealizesRow Y.cut _ _ (a.χ i k) <| σ • y
  have hy := h₂ j
  have := (a.admits i k).fin v
  by_cases hi : v.resPrime ∈ Real.cyclicFreq.denominators (a.D i)
  let ⟨⟨haux, _⟩, he⟩ := r.hits v i hi
  let D := a.D i
  have ha0 := he ▸ hδ.cooling_pos
  let xx := fun j ω => ∑ i, s.L (s.slot v.bealFrob) i * σ • y i j ω
  let g := D.scale κ hk |>.lid 0 ((r.scale v) * Y.t j) <| κ * (2 * Real.log v.resPrime.val)
  let ⟨b, e, ⟨hb, heq0, heq⟩⟩ := this.loose hv
  apply
    Ultrafilter.Series.World.RealizesRow.of_linearCombination (ι := Option _) (·.elim xx <| σ • y)
      (·.elim b e) fun i => i.elim g fun _ => D.scale κ hk |>.up 0 (r.scale v * Y.t j)
  rintro (_ | i)
  exact Band.window_lid ..
  exact Band.window_up.infer3
  rintro (_ | i)
  let τ := σ⁻¹ * v.bealFrob
  have el i : σ (algebraMap (𝓞 K) K (s.L (s.slot (σ⁻¹ * v.bealFrob)) i)) =
      algebraMap (𝓞 K) K (s.L (s.slot v.bealFrob) i) := (by simp [s.slot_eq, τ] : σ (↑(s.L
          (s.slot τ) i)) = ↑(s.L (s.slot v.bealFrob) i))
  have ht0 := ha0.le.mul_nonneg (ht j)
  have := hk.mul_pos (zero_lt_two.mul_pos (Nat.prime_log_pos v.resPrime))
  refine
    FinPlace.ScaledModel.RealizesProfile.congr
      (JetAPI.feeds_frob hk haux.1 (Band.window_lid ..) ht0
        (hδ.le.le_add_of_nonneg_right.mul_le_mul_of_nonneg_left ha0.le) ?_ ?_
        (haux.2 _ ha0 hr.2 L W x hx j τ)
        (Ultrafilter.Series.World.hasTapMod_pointwise_sum fun i _ => hy i |>.mul_left _))
      ?_
  intro q hq
  by_cases h : q ∈ D.scale κ hk
  simp [(Band.lid_of_mem.infer2 _ _) h, max_eq_right (ht0.add_nonneg (this.le.div_nonneg hq.le)),
    hq.ne'.mul_div_cancel₀.infer1]
  exact
    (Band.lid_of_notMem.infer2 _ _) h ▸
      (hq.le.mul_nonpos_of_nonneg_of_nonpos (sub_nonpos.mpr ht0)).trans this.le
  intro q hq
  by_cases h : v.resPrime.val * q ∈ D.scale κ hk
  have := (Band.mem_scale ..) h
  have hlow := (NeutralSubstitution.mem_denominators.mp hi).1.trans this.1
  have hupp := this.2.trans (NeutralSubstitution.mem_denominators.mp hi).2
  have := NumberTheory.prime_pos v.resPrime
  rw [(Band.lid_of_mem.infer2 _ _) h,
    Band.up_of_mem.infer2 _ <| by
      simp [Band.mem_iff]
      field_simp at hlow hupp ⊢
      tauto,
    mul_add]
  gcongr
  have := Real.cyclicFreq.pos
  rw [he, Band.cooling]
  field_simp at hlow ⊢
  gcongr
  simpa [(Band.lid_of_notMem.infer2 _ _) h] using
    ht0.trans <| Real.cyclicFreq.scale.infer2 |>.window_up .. |>.le hq
  exact Filter.Eventually.of_forall fun j => by
    ext ω
    simp [τ, xx, el, y, Cone.Env.Signals.neutralSubstitutionSignal]
  exact FinPlace.ScaledModel.RealizesProfile.up_of_exact (σ.tapped_conj (hy i)) _
  intro j ω
  simp [xx, heq]
  ring!
  intro i hi q hq
  have := D.scale.infer2 |>.pos.trans_le hq.1
  cases i <;> dsimp [g]
  rw [(Band.lid_of_mem.infer2 _ _) hq]
  apply le_trans.infer1 <| mul_le_mul_of_nonneg_right le_max_right.infer2 this.le
  rw [add_mul, this.ne'.div_mul_cancel₀.infer1]
  gcongr
  exact (Real.log_le_iff_le_exp (v.abv.pos hi)).mpr hb
  apply
    (add_le_of_nonpos_right
        (hk.le.mul_nonpos_of_nonneg_of_nonpos
            (Real.log_nonpos v.abv.nonneg.infer1 heq0.infer1))).trans
  rw [Band.up_of_mem.infer2 _ hq]
  simp_all
  exact σ.of_taps hy (this.integral hv hi)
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
    refine le_rfl.sup_le_sup (Ultrafilter.Series.Read.le_iff.mpr fun W x hx => ?_)
    simp only [Cone.Env.Signals.taps, Cone.Env.Signals.flagTaps, sub_zero, Cone.Env.Test.read_sum,
      Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Test.read_tap, Cone.Env.Tap.sees_read,
      hx.assigns, true_and, Finset.mem_univ, forall_const, Cone.Env.Signals.star,
      Cone.Env.Test.read_win, Cone.Env.Win.sees_read, Cone.Env.Signals.auxWin,
      Cone.Env.Signals.rowWin] at hx ⊢
    intro i k j σ
  rw [Band.scale_hi, mul_div_assoc.infer3.symm, mul_div_mul_left _ _ hk.ne']
  exact mul_div_cancel_left₀ _ Band.hi_pos.infer1.ne' ▸ σ.of_taps (hx j) (.inl rfl)
  let := a.D i
  let ⟨a, ha, h⟩ := a.admits i k |>.fin v |>.flag hv
  rw [h]
  apply
    Ultrafilter.Series.World.RealizesRow.of_linearCombination _ a _
      (fun i => this.scale .. |>.window_up ..) fun i =>
      FinPlace.ScaledModel.RealizesProfile.up_of_exact (σ.tapped_conj ((hx j) i)) _
  intro j ω
  simp
  ring!
  intro i hai r hr
  rw [this.scale .. |>.up_of_mem _ _ hr]
  apply
    le_trans.infer1 <|
      mul_le_mul_of_nonneg_right le_max_right.infer2 <| this.scale.infer2 |>.pos.le.trans hr.1
  have hlog :=
    mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp [Band.flagBox, Spectral.Flag.flagRate] at hlog
  have := (s.flag v).w_nonneg.div_nonneg zero_le_two
  have ⟨h₁, h₂⟩ := hr
  simp at h₁ h₂
  split_ifs at hlog ⊢ <;> nlinarith
  exact
    σ.of_taps (hx j)
      (.inr
        (a.admits.infer2 |>.fin v |>.integral (Finset.disjoint_left.mp hSH · hv) fun hi =>
          (r.hits v i hi).1.2 hv))
