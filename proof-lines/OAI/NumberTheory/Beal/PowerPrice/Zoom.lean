-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M93
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
variable {A X S B} [Field A] [Field B] {ι : TyOn S} (R : ι.Rig A X) [Fintype.Each ι]
lemma _root_.Function.Rig.av_signal_lt (p : Cone.PriceAt B) (e : A →+* B) z s {c}
    (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) x : p.av (R.signal e z s x) < c := by
  apply
    Finset.sum_induction.infer1 (p.av · < c) fun _ _ h k =>
      Trans.trans p.ultra.infer2 (h.max_lt k)
  simp_all
  intro
  simp
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (p.ultra.abv_le_one_of_isIntegral
      <| R.integral.infer3 |>.map e.toIntAlgHom)) (by solve_by_elim)
variable [Finite X]
def _root_.Function.Rig.leg (p : Cone.PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) s f :=
  p.lab.legSeries (R.signal e z s) f
variable [Fintype S] (p : Cone.PriceAt B) (α z) (f : S → FnR ℕ) {K X₁ S₁} {ι₁ : TyOn S₁}
def _root_.Function.Rig.body :=
  p.lab.bodyView R.tap + ∑ s, (R.leg p α z s <| f s).atSite (Real.coneUp (R.top s))
def _root_.Function.Rig.charge :=
  R.body p α z f |>.cost R.env
def _root_.Function.Rig.cost :=
  R.charge p α z 0
lemma _root_.Function.Rig.cost_eq_power (h : ∀ s x, p.av (R.signal α z s x) ≤ 1) :
    R.cost p α z =
      (p.lab.bodyView R.tap +
            ∑ s, (p.lab.legPower (R.signal α z s)).atSite (Real.coneUp (R.top s))).cost
        R.env := by
  simp_all [Function.Rig.cost, Function.Rig.charge, Function.Rig.body, Function.Rig.leg,
    Cone.PriceModel.Leg.series_zero_pen]
lemma _root_.Function.charges_mono m α {b ε} (hb : 0 < b) (hε : 0 ≤ ε) (s : S₁) :
    Monotone <| Function.powerPriceCharges m α b ε s := fun k l h => by
      unfold Function.powerPriceCharges Real.pen
      by_cases hk : k = 0
      simp_all
      positivity
      gcongr
variable [Fintype S₁] [Fintype.Each ι₁] (R₁ : ι₁.Rig A X₁) [FiniteNE X₁]
section
variable (a : Gauss.Arena A B) {p₁} (ha : a.Generic p₁) (w₁)
def _root_.Function.Rig.bid w :=
  R₁.trial.price a w₁ <| Function.Var.powerPriceExtend X₁ w 0
include ha
variable {a}
lemma _root_.Function.Rig.price_eq {f} (hf : ∀ s, f s 0 = 0) :
    R₁.trial.price a p₁ (Function.Var.powerPriceExtend X₁ w₁ f) =
      R₁.charge p₁ a.emb (a.vars X₁ w₁) f := by
  change Cone.PriceModel.Body.cost .. = _
  congr 1
  change _ + _ = _
  congr with s
  refine (congrArg fun xc => Cone.PriceModel.Leg.atSite xc _) <| R₁.trial.gen_leg .. |>.unique ?_
  simp [Function.Rig.trial, Gauss.Arena.eval, Function.Rig.signal, PowerPrice.sig,
    Fin.powerPriceMark, apply_ite, -ite_mul, -Fin.val_eq_zero_iff]
  have := p₁.lab.gen_series_card (R₁.signal a.emb (a.vars X₁ w₁) s) (by solve_by_elim)
  have he (k : Fin.infer1) :
    p₁.lab.av (k.powerPriceMark (a.x (Function.Var.powerPriceExtend X₁ w₁ f)) s) =
      p₁.lab.av (p₁.lab.scl (f s k.val))
  apply Eq.trans.infer1 p₁.lab.av_scl.infer1.symm
  have := hf s
  unfold Fin.powerPriceMark
  split
  simp_all
  tauto
  refine le_antisymm (by
    exact
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => p₁.lab.shrink (he i).le
        (this.mem i))) ?_
  exact
    this ▸ Submodule.span_le.mpr <|
      Set.range_subset_iff.mpr fun i =>
        p₁.lab.shrink (he i).ge <| Submodule.subset_span (by solve_by_elim)
lemma _root_.Gauss.Arena.Generic.bid_eq : R₁.bid a p₁ w₁ = R₁.cost p₁ a.emb (a.vars X₁ w₁) :=
  R₁.price_eq ha w₁ (by simp)
end
variable [Field K] [NumberField K] {e : K →+* A} (P₁ : e.System) {P : e.System} (Z : P.Zoom)
  {ι₂ : S → Type} [Fintype.Each ι₂] {X₂ : TyOn ℕ} (R₂ : ∀ n, ι₂.Rig A (X₂ n)) [Nonempty.Each X₂]
  (Q)
def _root_.Function.Rig.cold (P : e.System) w :=
  R₁.bid P.arena P.cold w
def _root_.Function.Rig.drop w f :=
  R₁.cold P₁ w - P₁.coldPrice R₁.trial (Function.Var.powerPriceExtend X₁ w f)
def _root_.Function.Rig.debit V t w f :=
  ∑ v ∈ V,
    v.place.weight * P₁.mean v t (P₁.loss R₁.trial (Function.Var.powerPriceExtend X₁ w f))
open Topology BigOperators
section
variable [Finite.Each X₂]
def _root_.RingHom.System.Zoom.powerPriceFrozen :=
  Z.U.asymptoticMk fun j => (R₂ (Z.b j)).cold P <| Real.powerPriceWt Q <| Z.b j
def _root_.RingHom.System.Zoom.powerPriceWarm {v κ} (z : Z.Z v κ) :=
  Z.U.asymptoticMk fun j =>
    (R₂ (Z.b j)).bid P.arena (P.lab (Z.pr z j)) <| Real.powerPriceWt Q <| Z.b j
def _root_.Real.powerPriceRate :=
  α + (1 - Real.eulerMascheroniConstant) / 2 + Real.exp (-2 * α) / 2
def _root_.Real.lossRate :=
  α - Real.eulerMascheroniConstant / 2 + Real.exp (-2 * α) / 2
def _root_.RingHom.System.Zoom.Payable m :=
  ∀ α ε,
      0 < ε →
        Z.U.asymptoticMk
            (fun j =>
              (R₂ (Z.b j)).drop P (Real.powerPriceWt Q (Z.b j)) <|
                Function.powerPriceCharges m α (Z.b j) ε) ≤
          Z.U.asymptoticConst (ε * ∑ s, m s * α.lossRate)
end
variable [Fintype.Each X₂]
theorem _root_.RingHom.System.Zoom.powerPricePf [Cone.Costs] (h : P.Valid) {m}
    (hm : ∀ s, 0 < m s) (hp : Z.Payable R₂ Q m)
    (hX : Filter.atTop.Tendsto (fun n => Real.log (Nat.card (X₂ n)) / n) (𝓝 0)) {ρ}
    (hR : ∀ n, R₂ n |>.RMS e ρ) V {κ} (hk : 0 < κ) α (g : ∀ v, Z.Z .. → ℝ)
    (hb : ∀ v ∈ V, Function.Bdd <| g v)
    (hg :
      ∀ v ∈ V,
        ∀ z,
          Z.U.asymptoticConst (g v z) ≤
            Z.powerPriceFrozen R₂ Q - Z.powerPriceWarm R₂ Q z)
    (H : FnR <| K →+* ℂ)
    (hH :
      ∀ σ,
        Z.powerPriceFrozen R₂ (κ.powerPriceShift Q α (ρ σ)) - Z.powerPriceFrozen R₂ Q ≤
          Z.U.asymptoticConst (H σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ 𝔼 σ, H σ + κ * ∑ s, m s * α.powerPriceRate := by
  have : Z.U.asymptoticMk (fun j => κ / Z.b j * (R₂ <| Z.b j).trial.dim) = 0
  rw [Ultrafilter.Asymptotic.mk_eq_zero]
  have h := (hX.comp Z.tendsto_b).const_mul (κ * (1 + Fintype.card S))
  rw [MulZeroClass.mul_zero] at h
  refine h.congr fun _ => (?_ : _ = _ * (Real.log _ + ∑ _s : S, Real.log (Nat.card (Fin _))))
  simp []
  grind
  have auxLemma {a c W x y}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ * x + (1 + q + W) * (κ / (1 + q) * y)) : a ≤ c + κ * (x + y)
  apply
    ge_of_tendsto
      (by
        simpa using
          (((tendsto_const_nhds.div_atTop
                        (Filter.atTop.tendsto_atTop_add_const_left _ Filter.tendsto_id)).mul_const
                    y).const_mul
                W).const_add
            _ :
        Filter.Tendsto (fun q => _ + W * (κ / (1 + q) * y)) ..)
  refine (Filter.eventually_ge_atTop 0).mono fun q hq => (h q hq |>.trans_eq) ?_
  grind
  simp_rw [show α.powerPriceRate = 1 / 2 + α.lossRate
      by
      unfold Real.powerPriceRate Real.lossRate
      ring,
    mul_add, div_eq_mul_one_div.infer2.symm, Finset.sum_add_distrib]
  apply auxLemma
  intro q hq
  apply Ultrafilter.Asymptotic.const_le (u := Z.U).mp
  classical
  suffices emp :
    ∀ j,
      let b : ℝ := Z.b j
      let R₂ := R₂ <| Z.b j
      (R₂.debit P V (κ / b) (b.powerPriceWt Q) 0 ≤
        𝔼 σ, (R₂.cold P _ - R₂.cold P _) + κ / b * R₂.trial.dim + κ * ∑ s, m s / 2 +
          (1 + q + ∑ v ∈ V, v.place.weight) * R₂.drop P _ _)
    by
    refine le_trans (?_) ((Ultrafilter.Asymptotic.monotone_mk emp).trans ?_)
    simp [Function.Rig.debit, Ultrafilter.Asymptotic.mk_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Ultrafilter.Asymptotic.const_mul, Ultrafilter.Asymptotic.mk_const_mul]
    apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
    rw [Ultrafilter.Asymptotic.mk_const.infer2.symm, Ultrafilter.Asymptotic.mk_le]
    have ht j := hk.div_pos (Nat.cast_pos.mpr (Z.b_pos j))
    apply (Z.fatou _ (h.bdd.infer2 _ <| ht ·) fun xc => h.nonneg.infer2 (ht xc)) <| by solve_by_elim
    exact fun z => Ultrafilter.Asymptotic.mk_le.mp (by solve_by_elim)
    simp [Ultrafilter.Asymptotic.mk_add, this, add_zero, map_add]
    apply add_le_add
    apply add_le_add
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [Ultrafilter.Asymptotic.mk_const_mul, Ultrafilter.Asymptotic.const_mul]
    refine smul_le_smul_of_nonneg_left ?_ <| (by positivity)
    rw [Ultrafilter.Asymptotic.mk_sum, map_sum]
    exact Finset.sum_le_sum fun σ _ => hH σ
    rfl
    rw [Ultrafilter.Asymptotic.mk_const_mul]
    exact
      smul_le_smul_of_nonneg_left (hp α (κ / (1 + q)) (by positivity)) <|
        add_nonneg (by positivity) <| Finset.sum_nonneg fun v _ => v.place.weight_pos.le
  intro j b R₂
  have hb : 0 < b := Nat.cast_pos.mpr (Z.b_pos j)
  let ⟨B, hB, hmean⟩ := hR (Z.b j)
  let M σ := ∑ s, b * (m s / 2 * B σ s)
  have hM : 𝔼 σ, M σ ≤ b * ∑ s, m s / 2
  simp only [M, Finset.expect_sum_comm, Finset.mul_sum, Finset.mul_expect.infer3.symm]
  gcongr with s
  simp_all
  have := hk.div_pos hb
  let W₀ := Function.Var.powerPriceExtend (ι := ι₂) (X₂ (Z.b j))
  have hpf :=
    h.pf R₂.trial (W₀ (b.powerPriceWt Q) (m.powerPriceCharges α b (κ / (1 + q)))) V this M
        (fun σ => W₀ (b.powerPriceWt (κ.powerPriceShift Q α (ρ σ))) 0)
        (W₀ (b.powerPriceWt Q) 0) q hq id <|
      fun σ z hz' => by
        have hz j : ‖z j‖ = Real.exp (α.powerPriceRadius (ρ (σ.comp e)) m b j)
        rw [hz']
        cases j <;>
              simp [W₀, Real.powerPriceRadius, Function.Var.powerPriceExtend, Real.powerPriceWt,
                Real.powerPriceShift, Function.powerPriceCharges, ] <;>
            field_simp <;>
          ring
        use fun d x =>
          ∑ s,
            b * (m s * Real.exp (-2 * α)) / 2 *
              ‖R₂.signal σ (PowerPrice.sig (PowerPrice.signed z d)) s x‖ ^ 2
        constructor
        intro d x k
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (by simp) fun s _ => ?_
        have := hm s
        simp only [Function.Rig.trial, Function.Rig.signal, PowerPrice.sig, Fin.powerPriceMark,
          apply_ite MvPolynomial.eval₂Hom.infer2, map_one, map_mul, map_pow, map_sum,
          MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, id_eq, PowerPrice.signed]
        erw [norm_mul, norm_pow,
          (by
            split
            simp_all
            split
            rw [norm_neg]
            tauto
            tauto : ‖_‖ = Real.exp (-b * Real.pen (m s * Real.exp (-2 * α)) b (k s).val))]
        · generalize hr : m s * Real.exp (-2 * α) = r
          generalize hz : ‖(_ : ℂ)‖ = z
          generalize (k s).val = k
          have : 0 < r := hr ▸ mul_pos (hm s) Real.exp_pos.infer1
          have hz : 0 ≤ z := hz ▸ by positivity
          by_cases hk : k = 0
          simp_all
          rcases hz.eq_or_lt with h | h
          simp [← h, hk.zero_pow]
          rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul, Real.log_exp,
              Real.log_pow] <;>
            try positivity
          have := k.cast_nonneg.tangent <| show 0 < b * r * z ^ 2 by positivity
          rw [Real.log_mul, Real.log_pow] at this <;> try positivity
          unfold Real.pen
          linear_combination (norm := (field_simp; ring; simp))
            this / 2 + k / 2 * le_max_right 0 (Real.log k - Real.log (b * r) - 1)
        simp only [Finset.expect_sum_comm]
        refine Finset.sum_le_sum fun s _ => ?_
        have := hm s
        have auxLemma x :
          (𝔼 d, ‖R₂.signal σ (PowerPrice.sig (PowerPrice.signed z d)) s x‖ ^ 2 =
            Real.exp (2 * α) * ∑ i, Real.exp (2 * (ρ (σ.comp e)) s i) * ‖σ (R₂.coeff ..)‖ ^ 2)
        simp_rw [Function.Rig.signal, PowerPrice.sig, PowerPrice.signed, ite_mul, Finset.mul_sum, ←
          @real_inner_self_eq_norm_sq ℂ, sum_inner, inner_sum, Finset.expect_sum_comm]
        congr with i
        rw [Finset.sum_eq_single i]
        simp [apply_ite Norm.norm, hz, Real.powerPriceRadius, Function.Var.powerPriceExtend, sq,
          two_mul, Real.exp_add]
        ac_rfl
        intro l _ h
        rw [neg_eq_self.symm, Finset.expect_neg_distrib.infer2.symm]
        let :=
          Equiv.piCongrRight
            (fun ξ₁ =>
              if ((.inl <| .mk s i) : ι₂.Var (X₂ (Z.b j))) = ξ₁ then
                .mk Bool.not Bool.not Bool.not_not Bool.not_not
              else Equiv.refl.infer1)
        exact this.expect_equiv _ _ fun d => by
          rw [inner_neg_left.infer2.symm]
          congr
          cases hd : d _ <;> simp [this, hd]
          simp [this, h.symm]
        simp
        rw [Finset.expect_comm]
        simp only [← @Finset.mul_expect _ ℝ, auxLemma, Finset.expect_sum_comm, neg_mul,
          Real.exp_neg]
        field_simp
        exact hB σ s
  refine
    le_trans ?_
      ((hpf.add_le_add
            (le_refl
              ((∑ v ∈ V, v.place.weight) *
                R₂.drop P (b.powerPriceWt Q) (m.powerPriceCharges α b (κ / (1 + q)))))).trans
        ?_)
  rw [Function.Rig.debit, Finset.sum_mul, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_add.infer3.symm]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, sub_le_iff_le_add.symm, map_sub.infer3.symm]
  refine P.mean.infer2.le_const ((h.bdd.infer2 _ this).sub (h.bdd.infer2 _ this)) fun s => ?_
  rw [Pi.sub_apply, RingHom.System.loss, RingHom.System.loss, sub_sub_sub_comm]
  refine sub_le_self.infer1 <| sub_nonneg.mpr ?_
  have ha := P.generic_lab s
  have := m.charges_mono α hb <| show 0 ≤ κ / (1 + q) by positivity
  rw [R₂.price_eq ha _ (m.charges_zero α b <| κ / (1 + q)), R₂.price_eq ha _ (by simp)]
  refine
    Cone.Costs.cost_mono R₂.env R₂.separates.sep_view.add_right.infer1
      R₂.separates.sep_view.add_right.infer1
      (le_rfl.add_le_add (Finset.sum_le_sum fun t _ => Cone.PriceModel.Leg.atSite_mono ?_ _))
  exact
    P.lab s |>.lab.gen_series_card _ (by simp) |>.le fun k =>
      P.lab s |>.lab.shrink (by simpa [P.lab s |>.lab.av_scl] using this t k.val.zero_le)
        ((Cone.PriceModel.gen_series_card.infer2 rfl).mem k)
  simp [W₀, Function.Rig.drop, Function.Rig.cold, Function.Rig.bid, RingHom.System.coldPrice,
    Finset.expect_add_distrib, Finset.mul_expect.infer3.symm, Finset.expect_sub_distrib]
  have := hM.mul_le_mul_of_nonneg_left this.le
  rw [mul_assoc.infer3.symm, hb.ne'.div_mul_cancel₀] at this
  linarith
