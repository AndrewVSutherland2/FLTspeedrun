-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
open Real BigOperators Classical
section
variable {K : Type} [Field K] [NumberField K]
theorem RingHom.bridgeRow_sum (σ : K →+* ℂ) {w} (hw : Cyclic.Shape.Root w) z r t :
    ∑ j, σ.bridgeOuter (Cyclic.Bridge.J.bridgeRows w z j) r t =
      4 * σ.bridgeSize (Fin.shapeRow w z) * (1 : Matrix ..) r t := by
  have hw2 : σ w ^ 2 = -1 := hw.map σ
  have hw4 : σ w ^ 4 = 1 := by linear_combination (σ w ^ 2 - 1) * hw2
  simp [RingHom.bridgeSize, RingHom.map_row, Cyclic.Shape.Q_row <| hw.map σ,
    ← Complex.conj_mul', Fintype.sum_prod_type]
  fin_cases r <;> fin_cases t <;>
    simp [RingHom.bridgeOuter, Cyclic.Bridge.J.bridgeRows, Fin.shapeRow, (hw.map σ).conj] <;>
      ring_nf <;> simp [hw2, hw4] <;> ring
omit [NumberField K] in
theorem RingHom.bridgeSize_smul (σ : K →+* ℂ) a y :
    σ.bridgeSize (a • y) = ‖σ a‖ ^ 2 * σ.bridgeSize y := by
  simp [RingHom.bridgeSize, Function.shapeQ, mul_pow, mul_add]
variable [IsGalois ℚ K] [IsTotallyComplex K]
open nonZeroDivisors in
theorem Real.Admissible.bridge_estimate {y : Fin 2 → K} {F g L} (h : Real.Admissible y F g)
    (hsi : Spectral.SpectralInequality) (hy : Function.Framed y L)
    (hstable : Function.spectralStable Real.cyclicFreq F) :
    let band := Real.cyclicFreq;
    Function.wsum (fun v => (F v).psi band - (F v).w * (F v).shapePenalty) ≤
      band.width * (y.bridgeHt + L.log + 2 * band.len + 4 * band.spectralTheta) := by
  intro band
  rcases hy with ⟨hne, rfl, w, z, hw, rfl, hz⟩
  let ⟨⟨b₀, d, hd, hb₀⟩, hi⟩ :=
    IsLocalization.exist_integer_multiples_of_finite
        (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) <|
      fun i : Cyclic.Bridge.J × Fin 2 ↦ i.1.bridgeRows w z i.2
  subst b₀
  choose v hv using hi
  have hd := hd.ne_zero
  let a : K := 32 * (d : K)
  let u j k := 32 * v (j, k)
  have hu j k : u j k = a * j.bridgeRows w z k := by
    simp [u, hv, a, mul_assoc, map_ofNat, Algebra.smul_def]
  have hu0 : Function.bridgeLift (u Cyclic.Bridge.base) = a • Fin.shapeRow w z :=
    funext <| hu Cyclic.Bridge.base
  have ha : a ≠ 0 := by simp [a, hd]
  have ho (τ : Gal(K/ℚ)) : ∃ j, ∀ k, u j k = τ (u Cyclic.Bridge.base k)
  have sign (x t : K) (h : x ^ 2 = t ^ 2) : ∃ b, (bif b then -x else x) = t :=
    Bool.exists_bool.mpr <| (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp_right neg_eq_iff_eq_neg.mpr
  have hw' : w ^ 2 = -1 := hw
  let ⟨b₁, hb₁⟩ := sign w (τ w) <| by simp [map_pow.infer3.symm, hw']
  have := hz τ
  rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, sq_eq_sq_iff_eq_or_eq_neg] at this
  let ⟨c, hc⟩ : ∃ c, (bif c then w * z else z) ^ 2 = τ z ^ 2 :=
    Bool.exists_bool.mpr <| this.imp Eq.symm fun he => by simp [mul_pow, hw', he]
  let ⟨d₁, hd₁⟩ := sign.infer2 hc
  use (b₁, d₁, c)
  intro
  simp only [hu, Cyclic.Bridge.J.bridgeRows, hb₁, hd₁]
  erw [τ.toRingHom.map_row.infer3.symm]
  simp [a, Cyclic.Bridge.base, map_ofNat]
  have hg (σ : K →+* ℂ) :
    let := σ.bridgeSize (Function.bridgeLift (u Cyclic.Bridge.base));
    1000 ≤ this ∧ σ.bridgeGram u = ((1 + 4 * this :) : ℂ) • 1
  dsimp only
  rw [hu0, RingHom.bridgeSize_smul]
  constructor
  simp [a, RingHom.bridgeSize, RingHom.map_row, Cyclic.Shape.Q_row <| hw.map σ, map_ofNat]
  have : 1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  nlinarith [mul_nonneg (sq_nonneg |(d : ℝ)|) (sq_nonneg ‖σ z‖)]
  ext r t
  have this j :
    σ.bridgeOuter (Function.bridgeLift (u j)) r t =
      ‖σ a‖ ^ 2 * σ.bridgeOuter (j.bridgeRows w z) r t := by
    simp [← Complex.conj_mul', RingHom.bridgeOuter, Function.bridgeLift, hu]
    ring
  simp only [RingHom.bridgeGram, Matrix.add_apply, Matrix.of_apply, this, ← Finset.mul_sum,
    σ.bridgeRow_sum hw, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring
  choose j hj using ho
  let := Fintype.equivFin Cyclic.Bridge.J
  let L := Matrix.of <| Sum.elim (u ∘ ⇑this.symm) fun _ : Fin 2 ↦ 0
  let b : Spectral.Input K :=
    .mk (u Cyclic.Bridge.base) (fun h =>
      (hu0 ▸ ha.smul_ne_zero hne) <|
        h ▸ rfl) F
      (hu0 ▸ fun v => by
          simpa [Spectral.Flag.Fits, Spectral.Flag.slope, Spectral.Flag.cross_smul,
            Spectral.Flag.pivot, mul_assoc, ← mul_sub, ha,
            mul_div_mul_left _ _ (by simpa)] using h.fits v :
        ∀ v, (F v).Fits v (Function.bridgeLift (u Cyclic.Bridge.base)))
      hstable (Filter.eventually_cofinite.mp h.finite) (Fintype.card Cyclic.Bridge.J) L
      (fun τ => .inl <| this (j τ)) (fun τ k => by simpa [L] using hj τ k) fun _ _ => rfl
  have hXi σ : b.Xi σ = σ.bridgeGram u
  unfold Spectral.Input.Xi RingHom.bridgeGram
  dsimp only
  congr 1
  ext r t
  simpa [Matrix.mul_apply, b, L, RingHom.bridgeOuter, Function.bridgeLift] using
    this.symm.sum_comp fun i => σ.bridgeOuter (Function.bridgeLift (u i)) r t
  have hp :
    Function.wsum (fun v => band.bridgeCharge (b.flag v) <| b.S v) ≤
      band.width * (Function.bridgeHt (Function.bridgeLift b.x) +
        (𝔼 σ, RingHom.bridgeRebate (Function.bridgeLift b.x) σ (b.Xi σ)) +
        2 * band.len + 4 * band.spectralTheta)
  have hb := hsi b
  have he v :
    band.bridgeCharge (b.flag v) (b.S v) + 2 * band.width * b.δ v =
      (b.flag v).psi band + 2 * band.width * b.δ v - (b.flag v).w * b.S v := by
    unfold Band.bridgeCharge; ring
  have := (Function.HasFiniteSupport.total_wsum
    (f := fun v => band.bridgeCharge (b.flag v) (b.S v))
    (b.finite_psi.sub (b.finite_w.mul_left b.S)) |>.add b.finite_δ.total_wsum.mul.infer1 |>.congr
      he).eq
  rw [Function.wsum] at this
  rw [Spectral.Input.Bound, this] at hb
  simp only [RingHom.bridgeRebate, Function.bridgeHt, Finset.expect_sub_distrib]
  change _ + 2 * band.width *
    Function.wsum (Function.spectralDelta · <| Function.bridgeLift b.x) ≤ _ at hb
  grind [Spectral.Input.j]
  have «fee» v σ :
    (F v).fee (RingHom.bridgeGram σ u) = Spectral.Flag.shapePenalty (F v)
  rw [hg σ |>.2]
  let := 1 + 4 * σ.bridgeSize (Function.bridgeLift (u Cyclic.Bridge.base))
  have hr : 0 < this := by linarith only [(hg σ).1]
  let a : Fin 2 → ℂ := ((F v).α ·)
  have hp := (F v).α_ne_zero.Q_pos
  rw [Cyclic.Shape.penalty_eq]
  let := invertibleOfNonzero <| show (this : ℂ) ≠ 0 by exact_mod_cast hr.ne'
  change Real.log _ / 4 + Real.log _ / 2 = _
  rw [Matrix.inv_smul.infer2 <| by simp, invOf_eq_inv, inv_one, Matrix.vecMul_smul,
    Matrix.vecMul_one, smul_dotProduct, smul_eq_mul,
    (by
      simp [Function.shapeQ, a]
      ring : a ⬝ᵥ a = Function.shapeQ a),
    norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, hp.abs_of_pos, Real.log_mul (by positivity) hp.ne', Real.log_inv,
    Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Real.log_pow, Fintype.card_fin]
  ring
  let y := Fin.shapeRow w z
  have ht : Function.bridgeHt (a • y) = y.bridgeHt
  have : y ≠ 0 := hne
  have he σ :
    Real.log (σ.bridgeSize (a • y)) =
      2 * Real.log ‖σ a‖ + Real.log (RingHom.bridgeSize σ y)
  rw [RingHom.bridgeSize_smul, Real.log_mul (by simp [ha]) (RingHom.size_pos σ this)]
  norm_num
  unfold Function.bridgeHt
  rw [(Weighted.total_log a |>.neg.add y.finite_delta.total_wsum |>.congr fun v =>
        by
        simp only [Function.spectralDelta, Pi.smul_apply, smul_eq_mul, map_mul]
        have : 0 < Max.max (v.abv (y 0)) (v.abv (y 1))
        let ⟨i, hi⟩ := Function.ne_iff.mp this
        fin_cases i <;> simp at hi <;> simp [hi]
        rw [← mul_max_of_nonneg.infer2 <| v.abv.nonneg.infer1,
          Real.log_mul (v.abv.pos ha) this.ne']
        ring).eq]
  simp [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
  unfold y at ht
  simp only [Spectral.Input.S, hXi, b, hu0, «fee», ht,
    Finset.univ_nonempty.expect_const, Band.bridgeCharge] at hp
  apply hp.trans
  have := band.width_pos
  have :
    𝔼 σ, RingHom.bridgeRebate (a • Fin.shapeRow w z) σ (σ.bridgeGram u) ≤
      Real.log 4.001
  exact Finset.univ_nonempty.expect_le fun σ _ => by
    let H := σ.bridgeSize (Function.bridgeLift (u Cyclic.Bridge.base))
    have := (hg σ).1
    have hp : 0 < H := by linarith
    have : 0 < 1 + 4 * H := by positivity
    rw [RingHom.bridgeRebate, hu0.symm, hg σ |>.2, Matrix.det_smul, Matrix.det_one, mul_one,
      norm_pow, Real.log_pow, Complex.norm_real, Real.norm_eq_abs, this.abs_of_pos]
    change ↑(2 :) * Real.log _ / 2 - H.log ≤ _
    simp [← this.ne'.log_div hp.ne']
    apply Real.log_le_log.infer1 <| hp.div_le_iff₀.mpr (by linarith)
    positivity
  gcongr
theorem Real.Admissible.bridge_bound (hsi : Spectral.SpectralInequality)
    {y : Fin 2 → K} {F g} (h : Real.Admissible y F g) {H L G} :
    Function.Framed y L → 8 ≤ H → Function.bridgeHt y ≤ H →
      Real.Total g G → G ≤ H + Max.max 0 (Real.log L + Real.cyclicBudget) := by
  intro hy hH hh hg
  have ew : Real.cyclicFreq.width = 1 := by norm_num [Real.cyclicFreq, Band.width, q]
  have hq' := sub_pos.mpr hq
  have := Weighted.total_wsum' (h.finite.mono fun v hv => hv.1)
  rcases le_or_gt (Function.wsum (F · |>.w)) (Real.sqrt q * H + 2 * (q - 1)) with hW | hW
  apply le_trans.infer1 <| le_add_of_nonneg_right <| le_max_left.infer2
  refine
    le_of_mul_le_mul_left
      (hg.mul.infer1 |>.le this.mul.infer1 (h.credible · |>.bound_g) |>.trans <| ?_) hq'
  let ⟨r, ⟨hr, hr', hrq⟩⟩ : ∃ r, r = q.sqrt ∧ 1 < r ∧ q = r ^ 2 :=
    .intro _ <| .intro rfl ⟨Real.lt_sqrt zero_le_one |>.mpr (by linarith), by grind⟩
  have := zero_lt_one.trans hr'
  rw [hr.symm, hrq] at hW ⊢
  rw [one_sub_div this.ne', mul_div_assoc.infer3.symm, div_mul_eq_mul_div, this.div_le_iff₀]
  let := r - 1
  linear_combination 2 * this * hW + this ^ 2 * r * hH + 4 * this ^ 2 * hr'.le
  let band := Real.cyclicFreq
  have hstable : Function.spectralStable band F := by
    refine ⟨Function.wsum (F · |>.w) / 2 - Real.sqrt q * (H / 2), ?_, fun z hz => ?_⟩
    linarith [q.eq_def]
    let f v := if (F v).cross z = 0 then F v |>.w else 0
    have ht : Real.Total f _ := Weighted.total_wsum' <| h.finite.mono fun v hv => by simp [f, hv.1]
    refine sub_le_sub_left (a := Function.wsum f) ?_ _ |>.trans ?_
    swap
    exact le_of_eq <| (this.div 2 |>.sub ht).eq ▸ finsum_congr (by grind)
    let S := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
    have ho v (hv : v ∉ S) : f v ≤ 0 := by grind
    by_cases hem : ¬S.Nonempty
    apply (ht.le Weighted.total_zero fun v => ho v (by solve_by_elim)).trans
    positivity
    obtain ⟨w, ⟨hw, hp⟩, hw'⟩ :=
      Set.exists_min_image S (fun v => (F v).shapePenalty)
          (Filter.eventually_cofinite.mp h.finite |>.subset fun v hv hn =>
            hv.2.ne' hn.1) <|
        Classical.not_not.mp hem
    have localVal := h.cross w hp
    let A := F w
    have hD : Real.Total (A.bridgeDepth y) _ :=
      Weighted.total_log.infer1.neg.sub y.finite_delta.total_wsum
    have he σ :
      Real.log ‖σ <| A.cross y‖ ≤ Real.log (RingHom.bridgeSize σ y) / 2 + A.shapePenalty
    have :=
      Real.log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr localVal)) 2)
        (by
          simp only [Spectral.Flag.cross, map_sub, map_mul, map_intCast]
          apply pow_le_pow_left₀ norm_nonneg.infer1 norm_sub_le.infer2 2 |>.trans
          simp only [norm_mul, Function.shapeQ, RingHom.bridgeSize]
          linear_combination
            sq_nonneg <| ‖(A.α 0 : ℂ)‖ * ‖σ (y 0)‖ - ‖(A.α 1 : ℂ)‖ * ‖σ (y 1)‖ :
          ‖σ _‖ ^ 2 ≤ Function.shapeQ (A.α ·) * RingHom.bridgeSize σ y)
    rw [Real.log_pow,
      A.α_ne_zero.Q_pos.ne'.log_mul (RingHom.size_pos σ hy.ne_zero)] at this
    grind [Cyclic.Shape.penalty_eq]
    have hmean := Finset.expect_le_expect (s := Finset.univ) fun σ _ => he σ
    rw [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const,
      Finset.expect_div.infer3.symm] at hmean
    refine ht.le (hD.mul <| Real.sqrt q * Real.exp (-A.shapePenalty / 2)) ?_ |>.trans ?_
    intro v
    have :=
      sub_nonneg.mpr <|
        neg_le_neg <| Real.log_le_log (v.abv.pos localVal) <| F w |>.abv_cross_le ..
    by_cases hv : v ∈ S
    simp [f, ite_eq_left hv.1]
    apply h.credible v |>.bound_w.trans
    have := F v |>.c_nonneg
    gcongr
    exact hw' v hv
    let B := F v
    have hf := h.fits v
    have hb : B.cross z = 0 := hv.1
    let a : Fin 2 → K := (A.α ·)
    have : z = A.pivot z • a := funext fun i => by simpa [A, hw] using A.coords z i
    rw [this, B.cross_smul] at hb
    have hu i : A.α i = B.pivot a * B.α i
    simpa [mul_eq_zero.mp hb |>.resolve_left fun he => by grind [zero_smul]] using
      B.coords a i
    have :=
      Real.log_le_log (v.abv.pos localVal) <|
        Trans.trans
          (by
            have hc i : v.abv (a i) ≤ 1 :=
              v.isNonarchimedean.apply_intCast_le_one (map_zero_le ..) (map_one v.abv)
                v.abv.map_neg
            rw [(by
                simp only [Spectral.Flag.cross, hu]
                ring : A.cross y = B.pivot a * B.cross y),
              map_mul]
            exact
              mul_le_of_le_one_left (v.abv.nonneg _) <|
                Trans.trans (B.abv_pivot_le ..) (max_le (hc _) (hc _)))
          hf.abv_cross
    rw [Real.log_mul (by positivity) (v.abv.pos hf.1), Real.log_exp] at this
    grind [Spectral.Flag.bridgeDepth, hf.delta_eq]
    exact ho v hv |>.trans <| mul_nonneg (by positivity) this
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left.infer1 <| Real.sqrt_nonneg.infer1
    let σ := A.shapePenalty
    have := (h.credible w).nonneg hp
    refine le_trans (b := Real.exp (-σ / 2) * (H / 2 + σ)) ?_ ?_
    unfold Function.bridgeHt at hh
    apply mul_le_mul_of_nonneg_left _ Real.exp_pos.infer1.le
    linarith only [hmean, hh]
    rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ <| Real.exp_pos.infer1]
    linear_combination
      σ / 4 * (by linarith : 4 ≤ H) + H / 2 * Real.add_one_le_exp.infer1
  have := h.bridge_estimate hsi hy hstable
  dsimp only at this
  rw [ew, one_mul] at this
  refine hg.le (Weighted.total_wsum' ?_) (h.credible · |>.gain) |>.trans this |>.trans ?_
  exact h.finite.mono fun v hv => by simp [hv.1, hv.psi_eq_zero]
  linear_combination
    hh +
        (by
          norm_num [Real.cyclicFreq, Band.len, Band.spectralTheta, Real.cyclicBudget,
            Real.windowPricePsi, q, Real.log_div]
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          linarith [(by
              let localVal := (2 * π) ^ 2
              have :=
                Real.log_le_sub_one_of_pos <| show 0 < 2 ^ 5 / localVal by positivity
              rw [Real.log_div (pow_ne_zero _ two_ne_zero) (by positivity), Real.log_pow,
                Real.log_pow] at this
              linarith [(by
                  rw [div_le_iff₀ (by positivity)]
                  nlinarith [Real.pi_gt_d2] : 2 ^ 5 / localVal ≤ 0.812),
                Real.log_two_gt_d9] :
              3.653 ≤ 2 * Real.log (2 * π)),
            Real.one_half_lt_eulerMascheroniConstant,
            (by
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
              grind [Real.add_one_le_exp 800] : Real.exp (-(2 * 400)) ≤ 0.0015)] :
          2 * Real.cyclicFreq.len + 4 * Real.cyclicFreq.spectralTheta ≤
            Real.cyclicBudget) +
      le_max_right 0 (Real.log L + Real.cyclicBudget)
end
theorem _root_.Cyclic.LocalBridge.global_of_spectral :
    Spectral.SpectralInequality → Cyclic.LocalBridge → Nat.Primes.shapeLocal.Global := by
  intro hsi hlb X Y A g hy hne hg hA hl hbig
  have aux {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {w z : K}
    (hw : Cyclic.Shape.Root w) (hz : z ^ 4 * Y = X) {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, Nat.Primes.shapeLocal v.resPrime (v.embedding (z ^ 2)) (d v)) :
    ∃ D,
      Real.Total (fun v => d v * v.bridgeLp) D ∧
        D ≤ A + Real.log 2 + Max.max 0 (Real.log 4.001 + Real.cyclicBudget) := by
    have auxLemma x (hx : x ≠ 0) : ∀ᶠ v : FinPlace K in Filter.cofinite, ‖v.embedding x‖ = 1
    simpa using Place.eventually_iff_fin.mp hx.eventually_one
    let := (X : K) / Y
    have hz4 : (z ^ 2) ^ 2 = this := by
      rw [pow_mul.infer3.symm]
      exact eq_div_iff (by positivity) |>.mpr hz
    have h₁ : z ^ 2 ≠ 1 ∧ z ^ 2 ≠ -1 := by
      have : this ≠ 1 := mt (div_eq_one_iff_eq (by positivity)) (by simp_all)
      grind
    have hh (v) :=
      hlb v.resPrime (v.embedding w) (v.embedding z) (v.embedding (z ^ 2)) (d v) hw.map.infer1
        (by simp) (by simpa using v.embedding.injective.ne h₁.1)
        (by simpa using v.embedding.injective.ne h₁.2) (hd v)
    choose F hfits hc hn he using (hh · |>.2)
    have hf : ∀ᶠ v in Filter.cofinite, d v = 0 ∧ (F v).Null := by
      have ht : ∀ᶠ v : FinPlace K in Filter.cofinite, v.resPrime.val ≠ 2 := by
        simpa using Nat.finite_resPrime K 2
      filter_upwards [ht, auxLemma (z ^ 2 - 1) (sub_ne_zero.mpr h₁.1),
        auxLemma (z ^ 2 + 1) (by simpa [← sub_neg_eq_add, sub_eq_zero] using h₁.2)] with v
        hv ha hb
      grind
    have hF :
      Real.Admissible (Fin.shapeRow w z) F fun v =>
        d v * v.bridgeLp - 2 * v.bridgeCorr w z := by
      refine .mk ?_ ?_ hc <| hf.mono fun _ hv => hv.2
      exact fun v => by
        simpa [Spectral.Flag.Fits, ← map_ne_zero_iff _ v.embedding.injective,
        Spectral.Flag.FitsLocal, Spectral.Flag.slope, Spectral.Flag.pivot, Spectral.Flag.cross,
        v.embedding.map_row] using hfits v
      refine fun v hv h => hn v hv ?_
      simpa [Spectral.Flag.cross, v.embedding.map_row] using congrArg v.embedding h
    obtain ⟨C, hC, hht⟩ :
      ∃ C,
        Real.Total (2 * FinPlace.bridgeCorr w z ·) C ∧
          Function.bridgeHt (Fin.shapeRow w z) ≤ A + Real.log 2 - C
    refine
      ⟨_,
        (((Function.HasFiniteSupport.total_wsum Function.finite_delta.infer1).mul 2).sub
              (Weighted.total_log.infer1.div 2)).congr
          fun v =>
          by
          have hp : Max.max ‖v.embedding X‖ ‖v.embedding Y‖ = 1 := by simp_all
          rw [v.norm_embedding, v.norm_embedding, hz.symm, map_mul, map_pow] at hp
          have hl :=
            congrArg Real.log
              (by
                have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 4) <| Set.Ici 0 := fun _ hx _ _ h ↦
                  hx.pow_le_pow_left₀ h _
                rwa [hmono.map_max (by simp) <| v.abv.nonneg _, one_pow, max_comm,
                  (max_mul_of_nonneg _ _) (v.abv.nonneg _), one_mul] :
                max 1 _ ^ 4 * v.abv Y = 1)
          rw [Real.log_mul (by positivity) (v.abv.pos (by positivity)).ne', Real.log_pow,
            Real.log_one] at hl
          simp [FinPlace.bridgeCorr, PadicAlgCl.shapeCorr, ← RingHom.map_row, ← RingHom.map_row,
            Function.spectralDelta]
          linear_combination -hl / 2,
        ?_⟩
    have he σ :
      Real.log (RingHom.bridgeSize σ (Fin.shapeRow w z)) + Real.log ‖σ Y‖ / 2 ≤ Real.log 2 + A
    have h : ‖(X : ℂ)‖ = ‖σ z‖ ^ 4 * ‖(Y : ℂ)‖ := by simpa using congrArg (‖σ ·‖) hz.symm
    apply le_trans _ (le_rfl.add_le_add hA)
    have hp' : 0 < ‖(Y : ℂ)‖ := by simp_all
    simp only [RingHom.bridgeSize, RingHom.map_row]
    rw [h, Real.sqrt_mul <| by positivity, show 4 = 2 * 2 from rfl, pow_mul,
      Real.sqrt_sq (sq_nonneg _), add_one_mul.infer2.symm, Cyclic.Shape.Q_row <| hw.map σ,
      map_intCast, Real.log_mul two_ne_zero (by positivity),
      Real.log_mul (by positivity) (Real.sqrt_ne_zero'.mpr hp'), Real.log_sqrt hp'.le,
      add_comm <| ‖σ z‖ ^ 2, add_assoc]
    have h := Finset.univ_nonempty.expect_le fun σ _ => he σ
    rw [Finset.expect_add_distrib, Finset.expect_div.infer3.symm] at h
    unfold Function.bridgeHt
    linarith
    have hcle :=
      hC.le ((Cyclic.HasPrimeSum.two.fin.total_primes K).mul 2) fun v =>
        mul_le_mul_of_nonneg_left (hh v).1 zero_le_two
    rw [Cyclic.HasPrimeSum.two.eq] at hcle
    have hG :=
      Weighted.total_wsum' (f := fun v => d v * v.bridgeLp)
        (by
          filter_upwards [hf]
          grind)
    refine ⟨_, hG, ?_⟩
    linear_combination
      Real.Admissible.bridge_bound hsi hF
        (by
          refine .mk ?_ rfl ⟨w, z, ⟨hw, rfl, ?_⟩⟩
          · exact Function.ne_iff.mpr ⟨0, sub_ne_zero.mpr fun h => h₁.1 <| by simp [h.symm]⟩
          · rw [pow_mul.infer3.symm] at hz4
            exact fun τ => by rw [map_pow.infer3.symm, hz4, map_div₀, map_intCast, map_intCast])
        (by linarith [hcle, hbig, Real.log_two_lt_d9]) hht (hG.sub hC)
  let ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Cyclic.Qbar) Nat.zero_lt_two
  let ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((X : Cyclic.Qbar) / Y) four_pos
  let K := FiniteGaloisIntermediateField.adjoin ℚ { w, z }
  have := NumberField.of_module_finite ℚ K
  let f := K.toIntermediateField.val.toRingHom
  let w' : K := .mk w <| FiniteGaloisIntermediateField.subset_adjoin ℚ _ Set.mem_insert.infer2
  let z' : K := .mk z <| FiniteGaloisIntermediateField.subset_adjoin ℚ _ (by simp)
  have hw' : Cyclic.Shape.Root w'
  apply f.injective
  tauto
  have : IsTotallyComplex K := ⟨fun v => ⟨v.embedding, fun hv => hw'.map v.embedding |>.conj_ne
    <| RingHom.congr_fun hv w', v.mk_embedding⟩⟩
  have hz' : z' ^ 4 * Y = X
  apply f.injective
  simp
  exact (eq_div_iff (by positivity)).mp hz
  exact by
    have hr (v : FinPlace K) : v.embedding (z' ^ 2) ^ 2 = X / Y
    rw [map_pow.infer3.symm, pow_mul.infer3.symm, (eq_div_iff (by positivity)).mpr hz', map_div₀,
      map_intCast, map_intCast]
    choose a b ha hb hs using fun v : FinPlace K ↦ hl v.resPrime |>.2 _ <| hr v
    let ⟨_, h₁, ha⟩ := aux hw' hz' ha
    obtain ⟨_, h₂, hb⟩ :=
      aux hw'
        (by
          simp [mul_pow, show w' ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, hw']; simp,
            hz'] :
          (w' * z') ^ 4 * Y = X)
        fun v => by
        rw [mul_pow, hw', neg_one_mul, map_neg]
        tauto
    linarith [((hg.total_primes K).mul 2).le (h₁.add h₂) fun v =>
        by
        rw [add_mul.infer3.symm, mul_assoc.infer3.symm]
        exact
          mul_le_mul_of_nonneg_right (hs v)
            (by
              apply Real.log_pos
              exact_mod_cast v.resPrime.property.one_lt : 0 < FinPlace.bridgeLp v)]
