import OAI.M93
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
section

variable {A «X» «S» «B»} [Field A] [Field «B»] {ι : «S» → Type}
  («R» : ι.Rig A «X»)

variable [Fintype.Each ι]
lemma _root_.Function.Rig.av_signal_lt («p» : Cone.PriceAt «B») (e : A →+* «B») z s
    {c } (hc : OVal c) (hz : Q i p.av G z s i < c) x : p.av (R.signal e z s x) < c := by
  apply Finset.sum_induction _ (p.av · < c) cap μ h «k» p.ultra .. R h.max_lt «k»
  simp_all
  intro i _
  simp
  refine lt_of_le_of_lt G mul_le_of_le_one_right eK p.av.nonneg J <| hz i
  exact p.ultra.abv_le_one_of_isIntegral <| R.integral .. |>.map e.toIntAlgHom

variable [Finite «X»]
def _root_.Function.Rig.leg («p» : Cone.PriceAt «B») (e : A →+* «B») (z : J Q s ι «B») s f   :=
  p.lab.legSeries W R.signal e z s f

variable [Fintype «S»]
  («p» : Cone.PriceAt «B») (e z) (f : «S» → ℕ → ℝ)
def _root_.Function.Rig.body  := p.lab.bodyView R.tap + S s (R.leg «p» e z s <| f s).atSite w
    Real.coneUp R.top s

def _root_.Function.Rig.charge  := R.body «p» e z f |>.cost R.env

/-- The price without penalties. -/
def _root_.Function.Rig.cost  := R.charge «p» e z 0
lemma _root_.Function.Rig.cost_eq_power (h : Q s Q x p.av (R.signal e z s x) ≤ 1) :
    R.cost «p» e z =
      (p.lab.bodyView R.tap +
        S s V p.lab.legPower W R.signal e z s atSite w Real.coneUp R.top s).cost R.env := by
  simp  [Function.Rig.cost, Function.Rig.charge, Function.Rig.body, Function.Rig.leg,
      Cone.PriceModel.Leg.series_zero_pen (L := p.lab) <| h _]
end

section
open BigOperators
variable {«K» A «X» «S» «B»} {ι : «S» → Type} [Field A] [Field «B»]
lemma _root_.Function.charges_mono m α {b ε } (hb : OVal b) (hε : Z ε) (s : «S») :
    Monotone <| Function.powerPriceCharges m α b ε s := by
  intro «k» l h
  unfold Function.powerPriceCharges Real.pen
  by_cases hk : «k» = 0
  simp [hk]
  positivity
  gcongr

section
variable [Fintype «S»] [Fintype.Each ι] («R» : ι.Rig A «X»)
section Finite
variable [Finite «X»] [Nonempty «X»]
  {a : Gauss.Arena A «B»} {«p»} (ha : a.Generic «p»)
  («w»)
def _root_.Function.Rig.bid (a: Gauss.Arena A «B») «p»«w»:= R.trial.price a «p» <|
    Function.Var.powerPriceExtend «X» «w» 0

include ha

lemma _root_.Function.Rig.price_eq {f } (hf : Q s f s 0 = 0) :
    R.trial.price a «p» W Function.Var.powerPriceExtend «X» «w» f =
        R.charge «p» a.emb G a.vars «X» «w»
        f := by
  change Cone.PriceModel.Body.cost .. = Cone.PriceModel.Body.cost ..
  congr 1
  change Cone.PriceModel.bodyView .. + S s _ = _
  congr 1
  congr with s
  apply congrArg J F Cone.PriceModel.Leg.atSite _
  apply R.trial.gen_leg .. |>.unique
  simp [Function.Rig.trial, Gauss.Arena.eval, Function.Rig.signal, PowerPrice.sig,
      Fin.powerPriceMark, apply_ite, -ite_mul,
      -Fin.val_eq_zero_iff]
  have := p.lab.gen_series_card W R.signal a.emb G a.vars «X» «w» s F hf s
  have he («k» : Fin F Nat.card «X») : p.lab.av G «k».powerPriceMark F a.x W
      Function.Var.powerPriceExtend «X» «w» f s = p.lab.av F p.lab.scl G f s k.val
  apply Eq.trans _ V p.lab.av_scl _ symm
  have := hf s
  unfold Fin.powerPriceMark
  split
  simp_all
  tauto
  apply le_antisymm
  exact Submodule.span_le.mpr F Set.range_subset_iff.mpr ν i p.lab.shrink V he i le F this.mem i
  exact this ▸ Submodule.span_le.mpr <| Set.range_subset_iff.mpr ν i p.lab.shrink V he i ge
      <| Submodule.subset_span mk i rfl

lemma _root_.Gauss.Arena.Generic.bid_eq : R.bid a «p» «w» = R.cost «p» a.emb G a.vars «X» «w» :=
    R.price_eq ha «w» k rfl
end Finite

variable [Field «K»] [NumberField «K»] {e : «K» →+* A} {«P» : e.System}
section Finite
variable [Finite «X»] [Nonempty «X»]
def _root_.Function.Rig.cold («P» : e.System) «w» := R.bid P.arena P.cold «w»

variable («P» : e.System)
def _root_.Function.Rig.drop «w» f :=
  R.cold «P» «w» - P.coldPrice R.trial W Function.Var.powerPriceExtend «X» «w» f

/-- Left side with possible penalties. -/
def _root_.Function.Rig.debit «V» t «w» f :=
  ∑ v ∈ «V», v.place.weight * P.mean v t G P.loss R.trial W Function.Var.powerPriceExtend «X» «w» f

end Finite

end
end

open Topology BigOperators
variable {«K» A «S»} [Field «K»] [NumberField «K»] [Field A]
  {e : «K» →+* A} {«P» : e.System} («Z» : «P».Zoom)
  {ι : «S» → Type} [Fintype «S»] [Fintype.Each ι]
  {«X» : ℕ → Type} («R» : Q n ι.Rig A F «X» n) [Nonempty.Each «X»]
  («Q»)
section
variable [Finite.Each «X»]
def _root_.RingHom.System.Zoom.powerPriceFrozen  := Z.U.asymptoticMk ν j V «R» F Z.b j
    cold «P» <| Real.powerPriceWt «Q» <| Z.b j

def _root_.RingHom.System.Zoom.powerPriceWarm {v κ } (z : Z.Z v κ)  :=
  Z.U.asymptoticMk ν j V «R» F Z.b j bid P.arena F P.lab G Z.pr z j <| Real.powerPriceWt «Q» <| Z.b
      j

/-- The fee per unit. -/
def _root_.Real.powerPriceRate α := α + C 1 Real.eulerMascheroniConstant/2 + Real.exp (-2*α)/2

/-- Penalty loss per unit. -/
def _root_.Real.lossRate α := α - Real.eulerMascheroniConstant/2 + Real.exp (-2*α)/2
def _root_.RingHom.System.Zoom.Payable m   :=
  Q α J OVal ε
    Z.U.asymptoticMk (ν j V «R» F Z.b j drop «P» G Real.powerPriceWt «Q» F Z.b j <|
        Function.powerPriceCharges m α F Z.b j ε) ≤
        Z.U.asymptoticConst (ε * S s m s * α.lossRate)
end

variable [Fintype.Each «X»]

-- 58
-- 58
-- 58
-- 58
-- 58
-- 58
set_option maxHeartbeats 400000 in
theorem _root_.RingHom.System.Zoom.powerPricePf [Cone.Costs] (h : P.Valid) {m } (hm : Q s
    OVal m s) (hp : «Z».Payable «R» «Q» m)
    (hX : Filter.atTop.Tendsto (ν n Real.log w Nat.card «X» n / n) F 𝓝 0)
    {ρ } (hR : Q n «R» n |>.RMS e ρ)
    «V» {κ } (hk : OVal κ) α
    (g : Q v Z.Z .. → ℝ) (hb : J Local v «V» Function.Bdd <| g v)
    (hg: J Local v «V» Q z Z.U.asymptoticConst G g v z ≤ «Z».powerPriceFrozen «R» «Q» -
        «Z».powerPriceWarm «R» «Q» z) (H:
        FnR («K» →+* ℂ))
    (hH : Q σ «Z».powerPriceFrozen «R» W κ.powerPriceShift «Q» α F ρ σ - «Z».powerPriceFrozen «R»
        «Q» ≤ Z.U.asymptoticConst F H σ) :
    ∑ v ∈ «V», v.place.weight * Z.mean v κ F g v ≤
      𝔼 σ, H σ + κ * S s m s * α.powerPriceRate := by
  have auxLemma' :
    Z.U.asymptoticMk (ν j κ/Z.b j * («R» <| Z.b j).trial.dim) = 0
  rw [Ultrafilter.Asymptotic.mk_eq_zero]
  have h := hX.comp Z.tendsto_b |>.const_mul <| κ * B 1 F Fintype.card «S»
  rw [MulZeroClass.mul_zero] at h
  apply h.congr
  intro
  change _ = κ/_ * (Real.log _ + ∑ _s : «S», Real.log w Nat.card Fin _)
  simp [add_mul]
  grind
  have auxLemma {a c «W» x y } (h : ∀ q : ℝ, Z q → a ≤ c + κ*x + B B 1 q  «W» * M J C κ B 1 q y) :
    a ≤ c + κ*B x y
  apply ge_of_tendsto (by
    simpa using V V V tendsto_const_nhds.div_atTop G Filter.atTop.tendsto_atTop_add_const_left _
        Filter.tendsto_id mul_const y const_mul «W» const_add _: Filter.Tendsto (ν q c + κ * B x y
            + «W» *
        M J C κ B 1 q y) ..)
  filter_upwards [Filter.eventually_ge_atTop 0] with q hq
  apply h q hq |>.trans_eq
  field_simp
  ring
  rw [show α.powerPriceRate = 1/2 + α.lossRate
      by unfold Real.powerPriceRate Real.lossRate; ring]
  simp_rw [mul_add, ← div_eq_mul_one_div,Finset.sum_add_distrib]
  apply auxLemma
  intro q hq
  apply Ultrafilter.Asymptotic.const_le («u» := Z.U).mp
  classical
  suffices emp : Q j let b : ℝ := Z.b j
               let «R» := «R» <| Z.b j
               R.debit «P» «V» J C κ b F
                       b.powerPriceWt «Q» 0 ≤
                     𝔼 σ, (R.cold «P» _ - R.cold «P» _)
                     + κ/b * R.trial.dim + κ * S s m s / 2
                     + (1 + q + ∑ v ∈ «V», v.place.weight) *
                       R.drop «P» _ _ by
    refine le_trans (J) F V Ultrafilter.Asymptotic.monotone_mk emp trans J
    unfold Function.Rig.debit
    rw [map_sum, Ultrafilter.Asymptotic.mk_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [Ultrafilter.Asymptotic.const_mul, Ultrafilter.Asymptotic.mk_const_mul]
    apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
    rw [← Ultrafilter.Asymptotic.mk_const, Ultrafilter.Asymptotic.mk_le]
    have ht j := hk.div_pos w Nat.cast_pos.mpr Z.b_pos j
    apply Z.fatou _ (P h.bdd _ <| ht ·) J w P h.nonneg ht <| hb v hv
    exact ν z Ultrafilter.Asymptotic.mk_le.mp (by tauto)
    simp only [Ultrafilter.Asymptotic.mk_add,auxLemma',add_zero,map_add]
    apply add_le_add
    apply add_le_add
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    rw [Ultrafilter.Asymptotic.mk_const_mul, Ultrafilter.Asymptotic.const_mul]
    refine smul_le_smul_of_nonneg_left J <| by positivity
    rw [Ultrafilter.Asymptotic.mk_sum,map_sum]
    exact Finset.sum_le_sum Local σ hH σ
    rfl
    rw [Ultrafilter.Asymptotic.mk_const_mul]
    exact smul_le_smul_of_nonneg_left (hp α _ <| by positivity)
      <| add_nonneg (by positivity) <| Finset.sum_nonneg Local v v.place.weight_pos.le
  intro j b «R»
  have hb : OVal b := w Nat.cast_pos.mpr Z.b_pos j
  let receipt «B» hB hmean := hR F Z.b j
  let «M» σ := S s b * (m s / 2 * «B» σ s)
  have hM : 𝔼 σ, «M» σ ≤ b * S s m s / 2
  simp only [«M»,Finset.expect_sum_comm,Finset.mul_sum,← Finset.mul_expect]
  gcongr with s
  have := hm s
  exact mul_le_of_le_one_right (by positivity) F hmean s
  have := hk.div_pos hb
  let W₀ := Function.Var.powerPriceExtend (ι := ι) w «X» Z.b j
  have hpf := h.pf R.trial G W₀ F b.powerPriceWt «Q» W m.powerPriceCharges α b (κ/ B 1 q) «V» this
      «M» (ν σ W₀ F b.powerPriceWt W κ.powerPriceShift «Q» α F ρ σ 0) G W₀ F b.powerPriceWt «Q» 0 q
      hq id <| by
      intro σ z hz'
      have hz j : ‖z j‖ = Real.exp (α.powerPriceRadius w ρ σ.comp e m b j)
      rw [hz']
      cases j <;>
        simp [W₀, Real.powerPriceRadius, Function.Var.powerPriceExtend, Real.powerPriceWt,
            Real.powerPriceShift, Function.powerPriceCharges,
          ] <;>
        field_simp <;> ring
      use μ d x S s b * (m s * Real.exp (-2*α)) / 2 *
        ‖R.signal σ F PowerPrice.sig G PowerPrice.signed z d s x‖ ^ 2
      constructor
      intro d x «k»
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (by simp) Local s J
      have := hm s
      simp only [Function.Rig.trial, Function.Rig.signal, PowerPrice.sig, Fin.powerPriceMark,
          apply_ite P MvPolynomial.eval₂Hom, map_one, map_mul, map_pow, map_sum,
          MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, id_eq, PowerPrice.signed]
      erw [norm_mul, norm_pow, (by
        split
        simp_all
        split
        rw [norm_neg]; tauto
        tauto : ‖_‖ = Real.exp (-b * Real.pen (m s * Real.exp (-2*α)) b V «k» s val))]
      · generalize hr : m s * Real.exp (-2*α) = r
        generalize hz : ‖T _ ℂ‖ = z
        generalize V «k» s val = «k»
        have : OVal r
        subst r
        positivity
        have hz : Z z := hz ▸ norm_nonneg _
        by_cases hk : «k» = 0
        simp_all
        rcases hz.eq_or_lt with h | h
        simp [← h, hk.zero_pow]
        rw [← Real.log_le_iff_le_exp <| by positivity, Real.log_mul, Real.log_exp, Real.log_pow]
            <;> try positivity
        have := «k».cast_nonneg.tangent <| show OVal b*r*z^2 by positivity
        rw [Real.log_mul,Real.log_pow] at this <;> try positivity
        unfold Real.pen
        linear_combination (norm := (field_simp; ring; simp)) this / 2 + T «k» ℝ * le_max_right 0
            (Real.log «k» - Real.log (b * r) - 1) / 2
      simp only [Finset.expect_sum_comm]
      apply Finset.sum_le_sum
      intro s _
      have := hm s
      have auxLemma x :
        𝔼 d, ‖R.signal σ F PowerPrice.sig G PowerPrice.signed z d s x‖ ^ 2 =
          Real.exp M 2 α * S i Real.exp M 2 W ρ F σ.comp e s i * ‖σ Res R.coeff‖ ^ 2
      simp [Function.Rig.signal,PowerPrice.sig,PowerPrice.signed,ite_mul,Finset.mul_sum]
      simp_rw [← @real_inner_self_eq_norm_sq ℂ, sum_inner, inner_sum, Finset.expect_sum_comm]
      congr with i
      rw [Finset.sum_eq_single i]
      simp [real_inner_self_eq_norm_sq, apply_ite Norm.norm, hz, Real.powerPriceRadius,
          Function.Var.powerPriceExtend, sq, two_mul, Real.exp_add]
      ac_rfl
      intro l _ h
      rw [← neg_eq_self, ← Finset.expect_neg_distrib]
      let  := Equiv.piCongrRight (if T (.inl mk s i) F ι.Var w «X» Z.b j
          = · then .«mk» Bool.not Bool.not Bool.not_not Bool.not_not else Equiv.refl _)
      apply this.expect_equiv
      intro d
      rw [← inner_neg_left]
      congr
      cases hd : d _ <;> simp [this,hd]
      simp [this,h.symm]
      simp
      rw [Finset.expect_comm]
      simp only [← @Finset.mul_expect _ ℝ, auxLemma, Finset.expect_sum_comm]
      rw [neg_mul, Real.exp_neg]
      field_simp
      tauto
  refine le_trans (J) F V hpf.add_le_add F le_refl ((∑ v ∈ «V», v.place.weight) * R.drop «P» F
      b.powerPriceWt «Q» W m.powerPriceCharges α b (κ/ B 1 q)) trans J
  rw [Function.Rig.debit, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply P.mean .. |>.le_const <| P h.bdd _ this |>.sub <| P h.bdd _ this
  intro s
  rw [Pi.sub_apply, RingHom.System.loss, RingHom.System.loss, sub_sub_sub_comm]
  apply sub_le_self
  apply sub_nonneg.mpr
  have ha := P.generic_lab s
  have hf := m.charges_zero α b <| κ/ B 1 q
  have hm := m.charges_mono α hb <| show Z κ/B 1 q by positivity
  rw [R.price_eq ha _ hf, R.price_eq ha _ k rfl]
  refine Cone.Costs.cost_mono R.env eK R.separates.sep_view.add_right eK
      R.separates.sep_view.add_right w le_rfl.add_le_add Finset.sum_le_sum Local t
      Cone.PriceModel.Leg.atSite_mono J _
  exact P.lab s |>.lab.gen_series_card _ F hf t |>.le ν «k» P.lab s
      |>.lab.shrink (by simpa [P.lab s |>.lab.av_scl] using hm t «k».val.zero_le) F V P
      Cone.PriceModel.gen_series_card rfl mem «k»
  simp only [Function.Rig.drop, Function.Rig.cold, Function.Rig.bid, RingHom.System.coldPrice,
      Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Finset.expect_sub_distrib]
  have hh := hM.mul_le_mul_of_nonneg_left this.le
  rw [← mul_assoc, hb.ne'.div_mul_cancel₀ _] at hh
  linarith
