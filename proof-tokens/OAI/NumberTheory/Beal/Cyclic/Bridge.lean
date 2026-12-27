import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
local notation "μ" => 4 = 2*2
set_option maxHeartbeats 400000 in
open Real BigOperators Classical in
theorem _root_.Cyclic.LocalBridge.global_of_spectral : Spectral.SpectralInequality →
    Cyclic.LocalBridge → Nat.Primes.shapeLocal.Global := by
  intro hsi hlb «X» Y q A g hy hne hq htop hg hA hl hbig
  have aux {«K» : Type} [NFld «K»] [IsGalois ℚ «K»] [IsTotallyComplex «K»]
      {«w» z : «K»} (hw : Cyclic.Shape.Root «w») (hz : z^4 * Y = T «X» «K») {d : FinPlace «K» → ℝ}
      (hd : ∀ v : FinPlace «K», Nat.Primes.shapeLocal v.resPrime q F v.embedding J G z 2 F d v) :
      E D Real.Total (ν v d v * v.bridgeLp) D ∧
      D ≤ A + Real.log 2 + Max.max 0 (Real.log 4.001 + q.cyclicBudget) := by
    have bound {y : Fin 2 → «K»} {«F» g}
        (h : Real.Admissible q hq y «F» g) {H «L» «G»} : Function.Framed y «L» → 8 ≤ H →
        Function.bridgeHt y ≤ H → Real.Total g
        «G» → «G» ≤ H + Max.max 0 (Real.log «L» + Real.cyclicBudget q) := by
      intro hy hH hh hg
      have ew : X Real.cyclicFreq q hq width = q-1
      simp [Real.cyclicFreq, Band.width]
      have hq' := sub_pos.mpr hq
      have := Weighted.total_wsum' <| (show tail v Filter.cofinite V «F» v «w» = 0
          by filter_upwards [h.finite] with v hv
             exact hv.1)
      rcases le_or_gt F Function.wsum («F» · |>.«w») B M F Real.sqrt q H ν fee q with hW | hW
      apply le_trans _ <| le_add_of_nonneg_right <| le_max_left.infer2
      refine le_of_mul_le_mul_left (hg.mul _ |>.le F this.mul _ (h.credible · |>.bound_g) |>.trans
        <| J) hq'
      let mk r receipt hr hr' hrq : E r r = q.sqrt ∧ 1 < r ∧ q = r^2 :=
        receipt _ rfl mk (Real.lt_sqrt zero_le_one |>.mpr <| By.linarith) By.grind
      have := zero_lt_one.trans hr'
      rw [← hr, hrq] at hW ⊢
      rw [one_sub_div this.ne', mul_div_assoc.infer3.symm, div_mul_eq_mul_div, this.div_le_iff₀]
      let := r - 1
      linear_combination 2 * this * hW + this^2 * r * hH + 4 * this^2 * hr'.le
      open nonZeroDivisors in
      exact by
        let band := q.cyclicFreq hq
        have narrow : band.hi ≤ 2 * band.lo
        change 1 ≤ 2 * q⁻¹
        rwa [div_eq_mul_inv.infer2.symm, one_le_div <| zero_lt_one.trans hq]
        have hstable : Function.spectralStable band «F» := by
          refine receipt C J C F Function.wsum («F» · |>.«w») 2 M F Real.sqrt q J C H 2 J μ z hz J
          linarith
          let f v := if V «F» v cross z = 0 then «F» v |>.«w» else 0
          have ht : Real.Total f _ := Weighted.total_wsum' <| by
            filter_upwards [h.finite] with v hv
            simp [f, hv.1]
          refine sub_le_sub_left (a := Function.wsum f) J _ |>.trans J
          swap
          apply le_of_eq
          exact (this.div 2 |>.sub ht).eq ▸ finsum_congr By.grind
          let «S» := {v | V «F» v cross z = 0 ∧ OVal V «F» v «w»}
          have ho v (hv : v ∉ «S») : f v ≤ 0
          grind
          by_cases hem : ¬S.Nonempty
          apply (ht.le Weighted.total_zero ν v ho v By.tauto).trans
          positivity
          obtain ⟨«w», ⟨hw, hp⟩, hw'⟩ := Set.exists_min_image «S» (ν v Spectral.Flag.shapePenalty _)
              (Filter.eventually_cofinite.mp
            h.finite |>.subset names v hv hn hv.2.ne' hn.1) <| Classical.not_not.mp hem
          have localVal : («F» «w»).cross y ≠ 0 := h.cross «w» hp
          let A := «F» «w»
          have hD : Real.Total F A.bridgeDepth y _ := (Weighted.total_log.infer1).neg.sub
              y.finite_delta.total_wsum
          have he σ : Real.log ‖σ <| A.cross y‖ ≤ Real.log G RingHom.bridgeSize σ y / 2 +
              A.shapePenalty
          have := Real.log_le_log G pow_pos w norm_pos_iff.mpr V map_ne_zero σ mpr localVal 2 (by
            simp only [Spectral.Flag.cross, map_sub, map_mul, map_intCast]
            apply pow_le_pow_left₀ norm_nonneg.infer1 norm_sub_le.infer2 2 |>.trans
            simp only [norm_mul,Function.shapeQ,RingHom.bridgeSize]
            linear_combination sq_nonneg <| ‖T (A.α 0) ℂ‖ * ‖σ (y 0)‖ - ‖T (A.α 1) ℂ‖ * ‖σ (y 1)‖ :
                ‖σ _‖^2 ≤ Function.shapeQ (A.α ·) * RingHom.bridgeSize σ y)
          rw [Real.log_pow, A.α_ne_zero.Q_pos.ne'.log_mul G RingHom.size_pos σ hy.ne_zero] at this
          grind [Cyclic.Shape.penalty_eq]
          have := Finset.expect_le_expect (s := Finset.univ) Local σ he σ
          rw [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const,
            Finset.expect_div.infer3.symm] at this
          refine ht.le (hD.mul <| Real.sqrt q * Real.exp (-A.shapePenalty / 2)) J |>.trans J
          intro v
          have := sub_nonneg.mpr <| neg_le_neg
            <| Real.log_le_log F v.abv.pos localVal <| «F» «w» |>.abv_cross_le ..
          by_cases hv : v ∈ «S»
          simp [f, ite_eq_left hv.1]
          apply h.credible v |>.bound_w.trans
          have := «F» v |>.c_nonneg
          gcongr
          exact hw' v hv
          let «B» := «F» v
          have hf := h.fits v
          have hb : B.cross z = 0 := hv.1
          let a : Fin 2 → «K» := (A.α ·)
          have : z = A.pivot z • a := funext ν i by
            simpa [A,hw] using A.coords z i
          rw [this, B.cross_smul] at hb
          have hu i : A.α i = B.pivot a * B.α i
          simpa [mul_eq_zero.mp hb |>.resolve_left ν he by
            apply hz
            rw [this, he, zero_smul]] using B.coords a i
          have := Real.log_le_log F v.abv.pos localVal <| (by
            have hc i : v.abv F a i ≤ 1 :=
              v.isNonarchimedean.apply_intCast_le_one Res map_zero_le F map_one v.abv v.abv.map_neg
            rw [(by
            simp only [Spectral.Flag.cross, hu]
            ring : A.cross y = B.pivot a * B.cross y), map_mul]
            exact mul_le_of_le_one_left F v.abv.nonneg _ <| B.abv_pivot_le .. R max_le F hc _ F hc
                _ :
                v.abv _ ≤ v.abv _) R hf.abv_cross
          rw [Real.log_mul By.positivity F v.abv.pos hf.1, Real.log_exp] at this
          grind [Spectral.Flag.bridgeDepth, hf.delta_eq]
          apply ho v hv |>.trans
          positivity
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ <| Real.sqrt_nonneg.infer1
          let σ := A.shapePenalty
          have := (h.credible «w»).nonneg hp
          refine le_trans (b := Real.exp (-σ/2) * (H/2 + σ)) J J
          unfold Function.bridgeHt at hh
          exact mul_le_mul_of_nonneg_left By.linarith V Real.exp_pos _ le
          rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ <| Real.exp_pos.infer1]
          linear_combination σ / 4 * (by linarith : 4 ≤ H) + H / 2 * Real.add_one_le_exp.infer1
        have : Function.wsum (ν v V «F» v psi band - V «F» v «w» *
                  Spectral.Flag.shapePenalty F «F» v) ≤
            band.width * (y.bridgeHt + «L».log + 2 * band.len + 4 * band.spectralTheta)
        rcases hy with ⟨hne,rfl,«w»,z,hw,rfl,hz⟩
        have hs (σ : «K» →+* ℂ) (a : «K») (y : Fin 2 → «K») : σ.bridgeSize (a • y) = ‖σ a‖^2 *
            RingHom.bridgeSize σ y
        simp [RingHom.bridgeSize,Function.shapeQ,mul_pow,mul_add]
        let mk ⟨b, d, hd, hb⟩ hi := IsLocalization.exist_integer_multiples_of_finite G
            Algebra.algebraMapSubmonoid F 𝓞 «K» (ℤ⁰) <| fun i : Cyclic.Bridge.J × Fin 2 ↦
                i.1.bridgeRows «w» z i.2
        subst b
        choose v hv using hi
        have hd := hd.ne_zero
        let a := 32 * T d «K»
        let «u» j «k» := 32 * v (j,«k»)
        have hu j «k» : «u» j «k» = a * j.bridgeRows «w» z «k»
        simp [«u», hv, a, mul_assoc, map_ofNat, Algebra.smul_def, mul_left_comm]
        have hb : Function.bridgeLift _ = a • Fin.shapeRow «w» z := funext <| hu Cyclic.Bridge.base
        have ha : a ≠ 0 := by simp [a,hd]
        have ho : «u».bridgeOrbit Cyclic.Bridge.base
        intro τ
        have sign (x t : «K») (h : x^2 = t^2) : E b (bif b then -x else x) = t :=
          Bool.exists_bool.mpr <| sq_eq_sq_iff_eq_or_eq_neg.mp h |>.imp_right neg_eq_iff_eq_neg.mpr
        have hw' : «w»^2 = -1 := hw
        let mk b hb := sign «w» F τ «w» <| by rw [map_pow.infer3.symm, hw', map_neg, map_one]
        have := hz τ
        rw [show (μ) by decide, pow_mul, pow_mul, sq_eq_sq_iff_eq_or_eq_neg] at this
        let mk c hc : E c (bif c then «w»*z else z)^2 = τ z^2 :=
          Bool.exists_bool.mpr <| this.imp Eq.symm ν he by simp [mul_pow, hw', he]
        let mk d hd := P sign hc
        use (b,d,c)
        intro
        rw [hu, hu]
        simp only [Cyclic.Bridge.J.bridgeRows, hb, hd]
        erw [← τ.toRingHom.map_row]
        simp [a, Cyclic.Bridge.base, map_ofNat]
        have hg (σ : «K» →+*
            ℂ) : let H := σ.bridgeSize w Function.bridgeLift «u» Cyclic.Bridge.base; 1000 ≤ H ∧
                σ.bridgeGram «u» = T (1 + 4 * H :) ℂ • 1
        dsimp only
        rw [hb, hs]
        constructor
        simp [a, RingHom.bridgeSize, RingHom.map_row, Cyclic.Shape.Q_row <| hw.map σ, map_mul,
            map_intCast, map_ofNat, norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
        have : 1 ≤ |(d:ℝ)|
        exact_mod_cast Int.one_le_abs hd
        nlinarith
        ext r t
        have this j : σ.bridgeOuter w Function.bridgeLift «u» j r t = ‖σ a‖^2 * σ.bridgeOuter G
            j.bridgeRows «w» z r t
        simp [← Complex.conj_mul', RingHom.bridgeOuter, Function.bridgeLift, hu]
        ring
        simp [RingHom.bridgeGram, this, ← Finset.mul_sum, Matrix.smul_apply,
            RingHom.bridgeSize,
            RingHom.map_row, Cyclic.Shape.Q_row <| hw.map σ, ← Complex.conj_mul',
                Fintype.sum_prod_type]
        have hw2 : σ «w» ^ 2 = -1 := hw.map σ
        fin_cases r <;> fin_cases t <;> simp [RingHom.bridgeOuter, Cyclic.Bridge.J.bridgeRows,
            Fin.shapeRow, hw.map σ |>.conj] <;> ring_nf <;> simp
            [hw2, show σ «w» ^ 4 = 1 by grind] <;> ring
        have hu := hb
        choose j hj using ho
        let := Fintype.equivFin Cyclic.Bridge.J
        let «L» := Matrix.of <| Sum.elim («u» ∘ ⇑this.symm) fun _ : Fin 2 ↦ 0
        let b : Spectral.Input «K» := ⟨band, «u» Cyclic.Bridge.base, ν h (hu ▸ ha.smul_ne_zero hne :
            Function.bridgeLift («u» Cyclic.Bridge.base) ≠ 0) <|
              by rw [h]
                 rfl, «F», (hu ▸ ν v by
              simpa [Spectral.Flag.Fits, Spectral.Flag.slope, Spectral.Flag.cross_smul,
                  Spectral.Flag.pivot, mul_assoc, ← mul_sub, ha,
                  P mul_div_mul_left (v.embedding.injective.ne ha |>.trans_eq (map_zero _))] using
                  h.fits v : Q v V «F» v Fits v w Function.bridgeLift «u» Cyclic.Bridge.base),
                      hstable, Filter.eventually_cofinite.mp h.finite, Fintype.card
                      Cyclic.Bridge.J, «L», ν τ .inl <| this _, μ τ «k» by
                        simpa [«L»] using hj .., k k rfl, narrow⟩
        have hXi σ : b.Xi σ = σ.bridgeGram «u»
        unfold Spectral.Input.Xi
        dsimp
        congr
        ext
        rw [Matrix.mul_apply]
        simpa [b, «L», RingHom.bridgeOuter, Function.bridgeLift] using this.symm.sum_comp ν i
            σ.bridgeOuter F Function.bridgeLift _ ..
        have hp := (by
          have hb := hsi b
          have he v : b.band.bridgeCharge F b.flag v F b.S v + 2 * b.band.width * b.δ v =
              V b.flag v psi b.band + 2 * b.band.width * b.δ v - V b.flag v «w» * b.S v
          unfold Band.bridgeCharge
          ring
          have := Function.HasFiniteSupport.total_wsum (f := ν v Band.bridgeCharge ..) w
              b.finite_psi.sub
              b.finite_w.mul_left b.S |>.add F b.finite_δ.total_wsum.mul _ |>.congr he |>.eq
          rw [Function.wsum] at this
          rw [Spectral.Input.Bound, this] at hb
          unfold RingHom.bridgeRebate Function.bridgeHt
          rw [Finset.expect_sub_distrib]
          change _ + 2 * b.band.width * Function.wsum (Function.spectralDelta · <|
              Function.bridgeLift b.x) ≤ _ at hb
          grind [Spectral.Input.j] : Function.wsum (ν v Band.bridgeCharge b.band F b.flag v <| b.S
              v) ≤ b.band.width * (Function.bridgeHt F Function.bridgeLift b.x + 𝔼 σ,
              RingHom.bridgeRebate F Function.bridgeLift b.x σ F b.Xi σ + 2 * b.band.len + 4 *
              Band.spectralTheta b.band))
        have «fee» v σ : V «F» v «fee» G RingHom.bridgeGram σ «u» = Spectral.Flag.shapePenalty F
            «F» v
        rw [hg σ |>.2]
        let r := 1 + 4 * σ.bridgeSize w Function.bridgeLift «u» Cyclic.Bridge.base
        have hr : OVal r
        grind
        let a : Fin 2 → ℂ := ((«F» v).α ·)
        have hp := («F» v).α_ne_zero.Q_pos
        rw [Cyclic.Shape.penalty_eq]
        let := invertibleOfNonzero <| show T r ℂ ≠ 0 by exact_mod_cast hr.ne'
        change Real.log _ / 4 + Real.log _ / 2 = _
        rw [P Matrix.inv_smul <| by
            simp, invOf_eq_inv, inv_one, Matrix.vecMul_smul, Matrix.vecMul_one,
          smul_dotProduct, smul_eq_mul, (by
          simp [Function.shapeQ,a]
          ring : a ⬝ᵥ a = Function.shapeQ a), norm_mul, norm_inv, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hp.abs_of_pos,
          Real.log_mul By.positivity hp.ne', Real.log_inv, Matrix.det_smul, Matrix.det_one,
              mul_one,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.log_pow, Fintype.card_fin]
        ring
        let y := Fin.shapeRow «w» z
        have ht : Function.bridgeHt (a • y) = y.bridgeHt
        have hy : y ≠ 0 := hne
        have he σ : Real.log F σ.bridgeSize (a • y) =
            2 * Real.log ‖σ a‖ + Real.log G RingHom.bridgeSize σ y
        rw [hs, Real.log_mul (by simp [ha]) G RingHom.size_pos σ hy]
        norm_num
        unfold Function.bridgeHt
        rw [(Weighted.total_log a |>.neg.add y.finite_delta.total_wsum |>.congr ν v by
            simp only [Function.spectralDelta, Pi.smul_apply, smul_eq_mul, map_mul]
            have : OVal Max.max w v.abv y 0 w v.abv y 1
            let mk i hi := Function.ne_iff.mp hy
            fin_cases i <;> simp at hi <;> simp [hi]
            rw [← P mul_max_of_nonneg <| v.abv.nonneg _, Real.log_mul F v.abv.pos ha this.ne']
            ring).eq]
        simp [he, Finset.expect_add_distrib, ← Finset.mul_expect]
        ring
        unfold y at ht
        simp [Spectral.Input.S, hXi, b,hu,«fee»,ht] at hp
        apply hp.trans
        have := band.width_pos
        have : 𝔼 σ, RingHom.bridgeRebate (a • Fin.shapeRow «w» z) σ F σ.bridgeGram «u» ≤ Real.log
            4.001
        apply Finset.univ_nonempty.expect_le
        intro σ _
        let H := σ.bridgeSize w Function.bridgeLift «u» Cyclic.Bridge.base
        have := (hg σ).1
        have hp : OVal H
        linarith
        have : OVal 1 + 4*H
        positivity
        rw [RingHom.bridgeRebate, ← hu, hg σ |>.2, Matrix.det_smul, Matrix.det_one, mul_one,
            norm_pow, Real.log_pow, Complex.norm_real, Real.norm_eq_abs, this.abs_of_pos]
        change ↑(2:) * Real.log _ / 2 - H.log ≤ _
        rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, ← this.ne'.log_div hp.ne']
        apply Real.log_le_log _ <| hp.div_le_iff₀.mpr By.linarith
        positivity
        gcongr
        unfold band at this
        rw [ew] at this
        apply le_of_mul_le_mul_left _ hq'
        refine hg.mul _ |>.le F Weighted.total_wsum' J J V h.credible gain |>.trans this |>.trans J
        filter_upwards [h.finite] with v hv
        simp [hv.1, hv.psi_eq_zero]
        apply mul_le_mul_of_nonneg_left _ hq'.le
        linear_combination hh + (by
          simp [Real.cyclicFreq, Band.len, Band.spectralTheta, Real.cyclicBudget]
          rw [Real.log_mul By.positivity By.positivity, Real.log_exp]
          linarith [(by
            let localVal := M 2 π^2
            have := Real.log_le_sub_one_of_pos <| show OVal J B 5 / localVal by positivity
            rw [Real.log_div By.positivity By.positivity, Real.log_pow, Real.log_pow] at this
            linarith [ (by
              rw [div_le_iff₀ By.positivity]
              nlinarith [Real.pi_gt_d2]: J B 5 / localVal ≤ 0.812),Real.log_two_gt_d9]: 3.653 ≤ 2
                  * Real.log M 2 π), Real.one_half_lt_eulerMascheroniConstant, (by
                    rw [Real.exp_neg, inv_le_comm₀ By.positivity By.positivity]
                    norm_num
                    linarith [Real.add_one_le_exp 800] : Real.exp (-(2 * 400)) ≤ 0.0015)] : 2 * X
                      Real.cyclicFreq q hq
                      len + 4
                      * Band.spectralTheta G
                      Real.cyclicFreq q hq ≤ Real.cyclicBudget q) + le_max_right 0 (Real.log «L» +
                          Real.cyclicBudget q)
    have auxLemma x (hx : x ≠ 0) : ∀ᶠ v : FinPlace «K» in Filter.cofinite, ‖v.embedding x‖ = 1
    simpa using Place.eventually_iff_fin.mp hx.eventually_one
    let localVal := T «X» «K» / Y
    have hz4 : J G z 2^2 = localVal := by
      rw [pow_mul.infer3.symm]
      exact eq_div_iff By.positivity |>.mpr hz
    have h₁ : z^2 ≠ 1 ∧ z^2 ≠ -1 := by
      have h : localVal ≠ 1 := mt F div_eq_one_iff_eq By.positivity <| By.simp_all
      grind
    have hh (v) := hlb v.resPrime q hq F v.embedding «w» F v.embedding z F v.embedding J G z 2 F d v
        F hw.map _ By.simp
        (by simpa using v.embedding.injective.ne h₁.1)
        (by simpa using v.embedding.injective.ne h₁.2) F hd v
    choose «F» hfits hc hn he using J X hh
    have hf : tail v Filter.cofinite d v = 0 ∧ V «F» v Null := by
      have ht : ∀ᶠ v : FinPlace «K» in Filter.cofinite, v.resPrime.val ≠ 2 := by
        simpa using Nat.finite_resPrime «K» 2
      filter_upwards [ht, auxLemma (z^2 - 1) F sub_ne_zero.mpr h₁.1, auxLemma u J G z 2 (by
         simpa [← sub_neg_eq_add, ne_eq, sub_eq_zero] using h₁.2)] with v hv ha hb
      exact he v hv (by simpa using ha) <| by simpa using hb
    have hF : Real.Admissible q hq G Fin.shapeRow «w» z «F» ν v d v * v.bridgeLp - 2 * v.bridgeCorr
        «w» z := by
      refine ⟨J, J, hc, by
        filter_upwards [hf] with v hv
        tauto⟩
      intro v
      rw [Spectral.Flag.Fits, ← map_ne_zero_iff _ v.embedding.injective]
      simpa [Spectral.Flag.FitsLocal, Spectral.Flag.slope, Spectral.Flag.pivot,
          Spectral.Flag.cross, v.embedding.map_row] using hfits v
      intro v hv h
      apply hn v hv
      simpa [Spectral.Flag.cross, v.embedding.map_row, map_zero] using congrArg v.embedding h
    obtain ⟨«C», hC, hht⟩ : E «C» Real.Total (2 * FinPlace.bridgeCorr «w» z ·) «C» ∧
      Function.bridgeHt G Fin.shapeRow «w» z ≤ A + Real.log 2 - «C»
    refine receipt _ (V V V Function.HasFiniteSupport.total_wsum F Function.finite_delta _ mul 2 sub
        F V Weighted.total_log _ div 2 congr ν v by
          have hp : Max.max ‖v.embedding «X»‖ ‖v.embedding Y‖ = 1 := by
              simpa using (hl v.resPrime).1
          rw [v.norm_embedding, v.norm_embedding, ← hz, map_mul, map_pow] at hp
          have hl := congrArg Real.log (by
            have hmono : MonotoneOn (fun x : ℝ ↦ x^4) <| Set.Ici 0 :=
              fun _ hx _ _ h ↦ hx.pow_le_pow_left₀ h _
            rwa [hmono.map_max By.simp <| v.abv.nonneg _, one_pow, max_comm,
              P max_mul_of_nonneg F v.abv.nonneg _, one_mul] : max 1 _^4 * v.abv Y = 1)
          rw [Real.log_mul By.positivity (v.abv.pos By.positivity).ne', Real.log_pow,
            Real.log_one] at hl
          simp [FinPlace.bridgeCorr, PadicAlgCl.shapeCorr, ← RingHom.map_row, ← RingHom.map_row,
              Function.spectralDelta]
          linear_combination -hl / 2) J
    have he σ : Real.log G RingHom.bridgeSize σ G Fin.shapeRow «w» z + Real.log ‖σ Y‖ / 2 ≤
        Real.log 2 + A
    have h : ‖ T «X» ℂ‖ = ‖σ z‖^4 * ‖ T Y ℂ‖
    simpa using congrArg (‖σ ·‖) hz.symm
    apply le_trans _ F le_rfl.add_le_add hA
    have hp' : OVal ‖ T Y ℂ‖
    apply norm_pos_iff.mpr
    positivity
    simp only [RingHom.bridgeSize, RingHom.map_row]
    rw [h, Real.sqrt_mul <| by
        positivity, show (μ) by decide, pow_mul, Real.sqrt_sq By.positivity,
      add_one_mul.infer2.symm, Cyclic.Shape.Q_row <| hw.map σ,
      map_intCast, Real.log_mul two_ne_zero <| by
          positivity, Real.log_mul By.positivity By.positivity,
      Real.log_sqrt hp'.le, add_comm <| ‖σ z‖^2, add_assoc]
    have h := Finset.univ_nonempty.expect_le Local σ he σ
    rw [Finset.expect_add_distrib, Finset.expect_div.infer3.symm] at h
    unfold Function.bridgeHt
    linarith
    have hcle:= hC.le F V Cyclic.HasPrimeSum.two.fin.total_primes «K» mul 2 ν v
        mul_le_mul_of_nonneg_left (hh v).1 <| By.norm_num
    rw [Cyclic.HasPrimeSum.two.eq] at hcle
    have hG := Weighted.total_wsum' (f := ν v d v * v.bridgeLp) (by
      filter_upwards [hf]
      grind)
    refine receipt _ hG J
    linear_combination bound hF (by
      refine ⟨J, rfl, «w», z, hw, rfl, J⟩
      · exact Function.ne_iff.mpr mk 0 sub_ne_zero.mpr ν h h₁.1 <| by rw [← h, one_pow]
      · rw [pow_mul.infer3.symm] at hz4
        intro τ
        rw [map_pow.infer3.symm, show z^4 = localVal from hz4, map_div₀, map_intCast,
            map_intCast]) (by linarith [hcle,hbig,Real.log_two_lt_d9]) hht F hG.sub hC
  let mk «w» hw := IsAlgClosed.exists_pow_nat_eq (-1 : Cyclic.Qbar) (by decide : OVal 2)
  let mk z hz := IsAlgClosed.exists_pow_nat_eq J C T «X» Cyclic.Qbar Y (by decide : OVal 4)
  let «K» := FiniteGaloisIntermediateField.adjoin ℚ ({«w»,z} : Set Cyclic.Qbar)
  have := NumberField.of_module_finite ℚ «K»
  let f := K.toIntermediateField.val.toRingHom
  let w' : «K» := mk «w» FiniteGaloisIntermediateField.subset_adjoin ℚ _ Set.mem_insert.infer2
  let z' : «K» := mk z FiniteGaloisIntermediateField.subset_adjoin ℚ _ <| By.simp
  have hw' : Cyclic.Shape.Root w'
  apply f.injective
  simpa [Cyclic.Shape.Root, f, w'] using hw
  have : IsTotallyComplex «K»
  constructor
  intro v
  refine ⟨v.embedding, ν hv J, v.mk_embedding⟩
  exact hw'.map v.embedding |>.conj_ne <| RingHom.congr_fun hv w'
  have hz' : z'^4 * Y = «X»
  apply f.injective
  rw [map_mul,map_pow,map_intCast,map_intCast]
  exact (eq_div_iff By.positivity).mp hz
  exact by
    have hr (v : FinPlace «K») : v.embedding J G z' 2^2 = «X» / Y
    rw [map_pow.infer3.symm, pow_mul.infer3.symm, (eq_div_iff By.positivity).mpr hz', map_div₀,
        map_intCast,
      map_intCast]
    choose a b ha hb hs using fun v : FinPlace «K» ↦ hl v.resPrime |>.2 _ <| hr v
    let receipt _ h₁ ha := aux hw' hz' ha
    obtain ⟨_, h₂, hb⟩ := aux hw' (by
      rw [mul_pow,show w'^4 = 1 by rw [show (μ) by decide,pow_mul,hw'];simp, one_mul, hz'] :
        M w' z'^4 * Y = «X») ν v by
          rw [mul_pow, hw', neg_one_mul, map_neg]
          exact hb v
    linarith [V V hg.total_primes «K» mul 2 le F h₁.add h₂ ν v by
       rw [add_mul.infer3.symm, mul_assoc.infer3.symm]
       exact mul_le_mul_of_nonneg_right F hs v (by
        apply Real.log_pos
        exact_mod_cast v.resPrime.property.one_lt : OVal FinPlace.bridgeLp v)]
