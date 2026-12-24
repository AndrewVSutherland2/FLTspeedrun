import OAI.M178
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.M176
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## ZLabs for Gauss zooms

Links empirical product formula prices to zoom laboratories.
-/

variable {«K»} [Field «K»] [NumberField «K»] {A} [Field A] {i : «K» →+* A} {«S» : i.System} («Q» :
    «S».Zoom)
theorem _root_.RingHom.System.Zoom.tendsto_b_real : Filter.Tendsto (ν j T F Q.b j ℝ) Q.U
    Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b

theorem _root_.RingHom.System.Zoom.b_pos_real j : T 0 ℝ < Q.b j := Nat.cast_pos.mpr <| Q.b_pos j

theorem _root_.RingHom.System.Zoom.thermal_bt (κ : ℝ) j : Q.b j * J C κ F Q.b j = κ :=
  mul_div_cancel₀ _ F Q.b_pos_real j

variable [CharZero A] [IsAlgClosed A] («S» : i.System)
theorem _root_.RingHom.System.hasQbar : Nonempty <| AlgebraicClosure ℚ →+* S.B :=
  ⟨S.arena.emb.comp (IsAlgClosed.lift («R» := ℚ)).toRingHom⟩

variable {«S»} («Q» : «S».Zoom)
/-- Cold zoom laboratory, built on the cold-simulating samples
(so at positive temperatures). -/
def _root_.RingHom.System.Zoom.coldLab v   :=
  FinPlace.ofPrices v 0 F S.arena.emb.comp i S.hasQbar Q.U _ _ Q.t Q.b_pos_real Q.t_pos
      Q.tendsto_b_real Q.tendsto_t (by simp) ν j S.av_base F Q.t_pos j Res Q.cold

/-- Thermal zoom laboratory attached to a thermal zoom sample. -/
def _root_.RingHom.System.Zoom.thermalLab {v κ } (hκ : OVal κ) (z : Q.Z v κ)  :=
  v.ofPrices κ F S.arena.emb.comp i S.hasQbar Q.U (ν j S.lab _) _ (κ / Q.b ·) Q.b_pos_real
      J w hκ.div_pos Q.b_pos_real Q.tendsto_b_real
      (by simp only [Q.thermal_bt]; simp) F Q.thermal_bt κ ν j S.av_base w
      hκ.div_pos Q.b_pos_real j G Q.pr z j

/-- Change units. Preserves the arena field, outer index, and prices up to
rescaling. Rebuilds inner laboratory data. -/
def _root_.FinPlace.ScaledModel.scale {v : FinPlace «K»} {κ} (L : v.ScaledModel κ) g hg   :=
  by
  apply v.ofPrices κ L.emb F L.u.toFilter.nonempty_of_neBot.elim J V L.lab hasQbar L.u (ν i
      L.lab i |>.toPriceAt.scale hg) (g * L.b ·) (L.t · / g) J w hg.mul_pos L.b_pos (ν i div_pos
      F L.t_pos i hg) F L.tendsto_b.const_mul_atTop hg F L.tendsto_bt.congr (by
      intro; field_simp) μ hκ i Eq.trans (by field_simp) <| L.bt_eq
          hκ i
  intro i x
  change V L.lab i av _ ^ g⁻¹ = _
  rw [L.av_emb,
    ← Real.rpow_mul <| v.abv.nonneg _, div_eq_mul_inv]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

theorem _root_.FinPlace.ScaledModel.rate {«K» } [Field «K»] [NumberField «K»]
    {v : FinPlace «K»} {κ } (L : v.ScaledModel κ) : L.u.degreeRate L.lab L.b := by
  obtain ⟨«C»,hC⟩ := NoMaxOrder.exists_gt <| κ * -Real.log _
  use L.tendsto_b, «C»
  filter_upwards [V L.tendsto_bt.mul_const _ eventually hC.ge_mem_nhds] with i hi
  rwa [← map_natCast L.emb, L.av_emb, Real.log_rpow w v.abv.pos Nat.cast_ne_zero.mpr
      v.resPrime.prop.ne_zero, ← mul_neg, ← mul_assoc]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

def _root_.Function.Rig.rest {«S»} [Fintype «S»] {A «B»} [Field A] [Field «B»] {ι : TyOn «S»}
    [Fintype.Each ι] {«X»} [Finite «X»] («R» : ι.Rig A «X») («p» : Cone.PriceAt «B») e z s (a : «S»
    → FnR ℕ) [DecidableEq «S»]  :=
  Cone.PriceModel.bodyView _ R.tap + ∑ t ∈ Finset.univ.erase s, (R.leg «p» e z t <| a t).atSite w
      Real.coneUp R.top t
end

section
-- From OAI/NumberTheory/Beal/WindowProtocol/Balance.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/WindowProtocol/Transmit.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

open Finset BigOperators
section

variable {«K» «X» «J» D } [Field «K»] [NumberField «K»]
  {A : Cone.Env «X»} {N} («P» : A.Mux «K» «J» D N)
/-! ## Bounding the root mean square of the slot noise -/
section
open  Classical
variable [Finite «X»]
variable (σ : «K» →+* ℂ)

/-- Log radius of all noises in a slot. -/
def _root_.Cone.Env.Mux.rad i  (j : Fin u N)  :=
  Real.log w j.prob P.base i/2 - V P.win i rms - Real.log ‖σ V P.win i d‖

def _root_.Cone.Env.Mux.radius i (t : P.Term i)  :=
  P.rad σ i t.1 + if t.2.isSome then 0 else P.win i |>.tau
def _root_.Beal.Cut.partsBound : Beal.Cut → ℝ := ν c if c.J = c.I then 1 else 3
local instance : Fintype «X» := Fintype.ofFinite «X»
variable («w» : A.Win «K»)
def _root_.RingHom.muxMoment (σ : «K» →+* ℂ) := 𝔼 x, ‖σ <| w.x x / w.d‖ ^ 2

def _root_.RingHom.muxMass σ :=
  (w.cut.partsBound + Real.exp M 2 w.tau * RingHom.muxMoment «w» σ) / Real.exp M 2 w.rms

variable [Nonempty «X»] [Fintype «J»] [Fintype D] {b} [idx : Fintype F P.Assign b]
  {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
  (e : «K» →+* «F»)

lemma _root_.Cone.Env.Mux.rms_rig h «T» : P.rig e h «T» Bool.true b |>.RMS e P.radius := by
  refine receipt (μ σ i σ.muxMass F P.win i) J ν i J
  intro σ i
  rw [Fintype.sum_prod_type]
  refine le_trans (b :=
      S j j.prob F P.base i * RingHom.muxMass F P.win i F σ.comp e) (sum_le_sum Local j J) J
  have auxLemma' σ :
    Real.exp M 2  W P.rad σ i j * ‖σ V P.win i d‖^2 =
      j.prob F P.base i / Real.exp M 2  V P.win i rms
  have : OVal ‖σ V P.win i d‖
  simp [P.win i |>.ne]
  rw [Cone.Env.Mux.rad, mul_sub, mul_sub, mul_div_cancel₀ _ <| by norm_num,
    Real.exp_sub, Real.exp_sub, Real.exp_log Res Sensor.prob_pos, two_mul <| Real.log _,
        Real.exp_add,  sq, this.exp_log,
    div_mul_cancel₀ _ <| by positivity]
  have auxLemma σ  :
    𝔼 x : P.Assign b, ‖σ <| P.carrier Bool.true i j x.1‖^2 ≤
      ‖σ V P.win i d‖^2 * RingHom.muxMoment F P.win i σ
  cases j using Fin.lastCases
  simp [Cone.Env.Mux.carrier]
  apply mul_nonneg <| by positivity
  exact expect_nonneg cap sq_nonneg _
  simp  [Cone.Env.Mux.carrier]
  rw [Subsingleton.elim idx _, ← univ_product_univ, expect_product, RingHom.muxMoment, mul_expect]
  simp [div_pow, mul_div_cancel₀, P.win i |>.ne]
  exact le_of_eq <| Beal.expect_pi_eval («X» := «X») _ ν x ‖σ <| P.win i |>.x x‖^2
  let τ := σ.comp e
  let «w» := P.win i
  let d := ‖τ w.d‖
  let r := Real.exp <| 2*P.rad τ i j
  let := Real.exp <| 2*B W P.rad τ i j w.tau
  rw [Fintype.sum_option]
  refine le_trans (b := this * _ + w.cut.partsBound * (r * d^2)) G add_le_add G
      mul_le_mul_of_nonneg_left (auxLemma τ ..) (by positivity) J J
  refine le_trans (b := S _o r * d^2) F sum_le_sum J J
  have norm (x : b.Seed) : ‖σ F x.value «F»‖ = 1 := V σ.toMonoidHom.isOfFinOrder Res
      Real.Seed.value_finOrder norm_eq_one
  simp [norm, Cone.Env.Mux.rig, Cone.Env.Mux.coefficient, Cone.Env.Mux.radius, r, d, «w», τ]
  simp
  apply mul_le_mul_of_nonneg_right _ <| by positivity
  unfold Beal.Cut.partsBound
  split
  rename_i h
  simp [Beal.Cut.parts, «w», Real.cutCell] at h ⊢
  simp_all
  exact_mod_cast w.cut.card_parts_le_three
  apply le_of_eq
  rw [(by grind [Real.exp_add, mul_add] : this = r * Real.exp M 2 w.tau), RingHom.muxMass, ←
      mul_div_assoc,
    mul_div_right_comm, ← auxLemma']
  ring
  rw [← sum_mul, Sensor.sum_prob, one_mul]
  let «w» := P.win i
  apply le_of_eq
  unfold RingHom.muxMass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let «E» := w.cut.partsBound + Real.exp M 2 w.tau * 𝔼 σ, RingHom.muxMoment «w» σ
  have : OVal «E» := add_pos_of_pos_of_nonneg
    (by grind [Beal.Cut.partsBound])
    <| mul_nonneg (by positivity)
      <| expect_nonneg cap expect_nonneg cap sq_nonneg _
  change «E» * (Real.exp <| 2 * J C F Real.log «E» 2)⁻¹ = 1
  rw [mul_div_cancel₀ _ <| by norm_num, this.exp_log, this.ne'.mul_inv_cancel₀]
end
/-! ## Entropy and the fee bound -/
section
variable [Finite «X»]
def _root_.Cone.Env.Mux.beta κ α σ i j := κ * B α W P.rad σ i j

end
variable [Fintype D]

def _root_.Cone.Env.Mux.dues κ (v : FinPlace «K») :=
  S i P.weight i * (κ * -Real.log F v.abv V P.win i d)
def _root_.Cone.Env.Mux.duesInf κ (σ : «K» →+* ℂ) := S i P.weight i * (κ * Real.log ‖σ V P.win i d‖)

variable [Finite «X»]

def _root_.Cone.Env.Mux.offset κ α σ :=
  S i P.weight i * S j j.prob F P.base i * P.beta κ α σ i j

end

variable {«K» «X» «J» D} [Field «K»] [NumberField «K»] [Finite «X»] [Nonempty «X»]
  [Fintype «J»] [Fintype D] {A : Cone.Env «X»} {N} («P» : A.Mux «K» «J» D N)
  {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]

/-! ## Scaling the cold and thermal quotes -/

variable {v : FinPlace «K»} {κ}
  (h δ β live)
variable (e) (L : v.ScaledModel κ) (a : Gauss.Arena «F» L.B)

variable {e : «K» →+* «F»} {«S» : e.System} («Z» : «S».Zoom)

def _root_.Cone.Env.Mux.frozen «T»   :=
  «Z».powerPriceFrozen (P.rig e h «T» live ·) <| P.score h «T» δ β

def _root_.Cone.Env.Mux.warm (z : Z.Z v κ) «T»   :=
  «Z».powerPriceWarm (P.rig e h «T» live ·) (P.score h «T» δ β) z

lemma _root_.Cone.Env.Mux.frozen_eq (hs : S.Valid) v :
    P.frozen h δ β live «Z» =
      P.bid h δ β live e F Z.coldLab v S.arena (Z.b ·) :=
  funext ν «T» Ultrafilter.Asymptotic.mk_eq.mpr <| Z.loss_cold hs v (P.rig e h «T» live · |>.trial)
      ν n
      Function.Var.powerPriceExtend _ G Real.powerPriceWt (P.score h «T» δ β) n 0

/-! ## Passing to the limiting prices in the product formula -/

variable [Degree.PenaltyTheory]

-- 49
-- 49
-- 49
-- 49
lemma _root_.Cone.Env.Mux.eventually_payable: FinPlace «K» → S.Valid → tail «T» Filter.atTop
    «Z».Payable (P.rig e 1 «T» Bool.true ·)
    (P.score 1 «T» 0 0) P.weight:= by
  intro v hs
  filter_upwards [Filter.eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos ..] with «T» hT
      he
  let «R» (n : ℕ) := P.rig e 1 «T» Bool.true n
  have ht : OVal Real.muxHeight 1 «T» := one_pos.mul_pos F hT.pow_pos 2
  let «Q» := P.score 1 «T» 0 0
  have hme s : Real.muxHeight 1 «T» * V P.sector s mass / P.floorScore 1 «T» s = P.weight s := P
      mul_div_mul_left ht
  have auxLemma («P» : (Z.I → D → FnR ℕ) → Z.U.Asymptotic) f (g : D → Z.U.Asymptotic)
    (h : ∀ s a b, (Q j a j s = 0) → (Q j b j s = f j s) →
      (Q j Q t t ≠ s → b j t = a j t) → «P» a ≤ «P» b + g s) :
    «P» 0 - «P» f ≤ S s g s
  classical
  suffices ∀ «T» : Finset D, «P» 0 ≤ «P» ((«T» : Set D).indicator <| f ·) + ∑ s ∈ «T», g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro «T»
  induction «T» using Finset.induction_on
  simp
  rfl
  rename_i hs ih
  rw [hs.sum_insert, ← add_assoc]
  refine ih.trans <| add_le_add (P h _ J J J) le_rfl
  simp [hs]
  simp
  intro j t ht
  simp [Set.indicator, ht]
  intro α ε hε
  have h (f : ℕ → D → FnR ℕ) := Ultrafilter.Asymptotic.mk_eq.mpr <|
      Z.loss_cold hs v J V «R» trial ν n Function.Var.powerPriceExtend _ G Real.powerPriceWt «Q» n
      F f n
  refine Eq.trans_le (Ultrafilter.Asymptotic.mk_sub .. R congrArg₂ (· - ·) (h k 0) F h
      (Function.powerPriceCharges P.weight α · ε)) J
  simp_rw [Function.Rig.price_eq (f := 0) _ eK S.generic_lab _ k rfl,
      Function.Rig.price_eq _ eK S.generic_lab _ k Function.charges_zero ..]
  let : Z.I → v.resPrime.LocalModel S.B := Z.coldLab v |>.lab
  let z j := S.arena.vars w P.Assign Z.b j G Real.powerPriceWt «Q» F Z.b j
  have hz j s i : V this j av W z j s i < Real.exp J M _
  refine Eq.trans_lt (S.generic_lab _ ..) J
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right Res he <| Z.b_pos_real j
  rw [mul_sum, map_sum]
  apply auxLemma (ν f Z.U.asymptoticMk ν j V «R» F Z.b j charge V this j toPriceAt S.arena.emb F z
      j <|
    f j) _
  intro s f g hf hg hgf
  have := Degree.PenaltyTheory.bound Z.U this _ V Z.coldLab v rate _ (ν j «R» _ |>.rest _
      S.arena.emb F z j s <| f j) _ _ 0 _ _ ht (show OVal P.floorScore 1 «T» s from ht.mul_pos V
      P.base s pos) _ (ε * Real.powerPriceG (P.weight s * Real.exp (-2 * α)) ·) (by
      rw [sub_zero, hme]
      have := P.weight_pos s
      unfold Real.powerPriceG
      fun_prop (disch := positivity)) F Filter.Eventually.of_forall ν j
          ⟨ExtendedRiemannHypothesis.View.Separates.sep_view V «R» F Z.b j
        separates |>.add_right _,
       «R» _ |>.signal_typed eK P P P.rig_typed ..,
       V «R» F Z.b j av_signal_lt _ S.arena.emb _ s eK Real.exp_pos <| hz j s,
       Function.charges_zero .., P Function.charges_mono F Z.b_pos_real j hε.le _,
       by
         intro n _ «k»
         unfold Function.powerPriceCharges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (PowerPrice.expect_pen_le G mul_pos F P.weight_pos s eK Real.exp_pos F Z.b_pos_real j
               ..) hε.le⟩
  rw [sub_zero, hme, (by
    simp [Real.powerPriceG, Real.lossRate]
    rw [P.weight_pos s K ne'.log_mul by positivity, Real.log_exp]
    ring : Real.powerPriceG (P.weight s * Real.exp (-2 * α)) fee 0 F P.weight s = P.weight s *
        α.lossRate)] at this
  apply Eq.trans_le _ p this.trans_eq congrArg (· + _) ..
  all_goals
    congr with j
    unfold Function.Rig.charge Function.Rig.body Function.Rig.rest
    congr 1
    erw [← P sum_erase_add <| mem_univ s, ← add_assoc]
  tauto
  dsimp at hg
  erw [← hg j,add_right_comm]
  congr 1
  erw [add_right_comm, Cone.up_zero, Cone.PriceModel.bodyTap, ← Cone.PriceModel.Body.view_sup,
      sup_eq_left.mpr]
  congr 1
  grind [sum_congr]
  exact (show «R» _ |>.tap.Has .. from J P h congrArg _ F V «R» _ tap_zero h).copy_le
end

-- Revised for ShortFLT9, adapted from OpenAI.

open BigOperators
variable {«K»} [Field «K»] [NumberField «K»]
  {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
  {e : «K» →+* «F»} {«S» : e.System} («Z» : «S».Zoom)
  {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
  {«J» D} [Fintype «J»] [Fintype D] {N} («P» : A.Mux «K» «J» D N)
  {v κ h} [Cone.Costs] [Bose] [Profiles]
lemma _root_.RingHom.zoomNet e (L : FinPlace.ScaledModel v κ) (a : Gauss.Arena «F» L.B)
    (he : a.emb.comp e = L.emb) (ha : Q «k» a.Generic V L.lab «k» toPriceAt)
    b (hb : ∃ g > 0, Q «k» L.b «k» = g * b «k») (hh : OVal h) δ :
    Function.Tracks (ν «T» P.bid h δ 0 Bool.true e L a b «T» - P.bid h δ 0 Bool.false e L a b «T»)
      <| P.cost L δ := by
  intro ε hε
  filter_upwards [P.near_bid e v κ hh δ 0 hε.half_pos] with «T» ht
  simpa
    using ht Bool.true L b hb a he ha K diff ht Bool.false L b hb a he ha

-- 5
lemma _root_.Cone.Env.Mux.covary e (L : FinPlace.ScaledModel v κ) (a : Gauss.Arena «F»
    L.B)
    (he : a.emb.comp e = L.emb) (ha : Q «k» a.Generic V L.lab «k» toPriceAt)
    δ {g } hg :
    P.cost G L.scale g hg δ = g⁻¹ * (P.scale g g⁻¹ <| inv_pos.mpr hg).cost L δ := by
  apply e.zoomNet «P» Res L.scale F a.scale g he (ν «k» ha «k» |>.scale hg) L.b (by tauto) one_pos
      δ |>.eq w (e.zoomNet _ L a he ha L.b receipt 1 one_pos by simp F hg.mul_pos one_pos δ).smul
      inv_pos.mpr hg
  intro «T»
  rw [smul_sub]
  suffices aux : Q live P.bid 1 δ 0 live e G L.scale g hg F a.scale g L.b «T» = g⁻¹ • (P.scale g
      g⁻¹ <| inv_pos.mpr hg).bid M g 1 δ 0 live e L a L.b «T» by simp only [aux]; rfl
  intro live
  unfold Cone.Env.Mux.bid Function.Rig.bid
  rw [← Ultrafilter.Asymptotic.mk_const_mul]
  apply congrArg
  funext i
  change P Gauss.Trial.price F V L.lab i toPriceAt.scale hg
    W Function.Var.powerPriceExtend _ G Real.powerPriceWt _ M g F L.b i 0 = _
  rw [Gauss.Trial.price_scale, Cone.Env.Mux.rig_scale, Function.Rig.trial_scale]
  congr 2
  ext («p»|«p»)
  let mk s t := «p»
  simp [Function.Var.powerPriceExtend, Real.powerPriceWt, Cone.Env.Mux.score,
      Cone.Env.Mux.coeffScore, Cone.Env.Mux.floorScore,
      Real.muxHeight, Cone.Env.Mux.base, Cone.Env.Mux.scale, Nat.bandAt, Band.lo_scale]
  grind
  simp [Function.Var.powerPriceExtend]

variable (hs : S.Valid)
include hs

-- 9
lemma _root_.RingHom.System.Zoom.homogeneous v {g } : OVal g → (P.scale g 1 one_pos).cost F
    Z.coldLab v 0 = g * P.cost
    F Z.coldLab v 0 :=
  by
  intro hg
  have aux («P» : A.Mux «K» «J» D N) {h} (hh : OVal h) : Function.Tracks (ν «T» P.frozen h 0 0
      Bool.true «Z» «T» -
      P.frozen h 0 0 Bool.false «Z» «T») _
  simp only [P P P.frozen_eq _ hs v]
  exact e.zoomNet «P» F Z.coldLab v S.arena rfl (ν «k» S.generic_lab _) _ ⟨1, one_pos, k one_mul _
      |>.symm⟩ hh 0
  apply aux _ F hg.mul_pos one_pos K eq aux «P» one_pos |>.smul hg
  intro «T»
  rw [smul_sub]
  suffices Q live (P.scale g 1
      one_pos).frozen M g 1 0 0 live «Z» «T» = g • P.frozen 1 0 0 live «Z» «T» by simp_all
  intro live
  simp only [Cone.Env.Mux.frozen, Cone.Env.Mux.rig_scale, (by
    funext
    simp [Cone.Env.Mux.score, Cone.Env.Mux.coeffScore, Cone.Env.Mux.floorScore, Real.muxHeight,
        Cone.Env.Mux.base, Cone.Env.Mux.scale, Nat.bandAt, Band.lo_scale];
        ring: (P.scale g 1 one_pos).score M g 1 «T» 0 0
        = g • P.score 1 «T» 0 0)]
  rw [RingHom.System.Zoom.powerPriceFrozen, RingHom.System.Zoom.powerPriceFrozen, ←
      Ultrafilter.Asymptotic.mk_const_mul]
  apply congrArg
  funext j
  erw [Function.Rig.cold, Function.Rig.bid, Function.Rig.trial_scale, ← P hs.hom hg]
  congr 1
  ext («p»|«p»)
  simp [Function.Var.powerPriceExtend, Real.powerPriceWt, mul_div_assoc]
  simp [Function.Var.powerPriceExtend]

/-- Baseline in a particular cold laboratory. -/
def _root_.RingHom.System.Zoom.bench : FinPlace «K» → ℝ → Z.U.Asymptotic :=
  μ v «T» P.baseline 1 «T» F Z.coldLab v (Z.b ·)
lemma _root_.RingHom.System.Zoom.ice v δ β :
    Function.Tracks (ν «T» P.frozen 1 δ β Bool.true «Z» «T» - «Z».bench «P» v «T») <| P.cost F
        Z.coldLab v δ -
        P.correction v 0 β := by
  intro ε hε
  rw [P P P.frozen_eq _ hs v]
  filter_upwards [P.near_bid e v 0 one_pos δ β hε] with «T» ht
  exact ht Bool.true F Z.coldLab v _
    (receipt 1 one_pos k V one_mul _ symm) S.arena rfl ν «k» S.generic_lab _

variable [UnivBose]
lemma _root_.RingHom.System.Zoom.melt v₀ v hk δ {ε } : OVal ε → tail «T» Filter.atTop ∀ z : Z.Z v κ,
      Ultrafilter.Asymptotic.Near (P.warm 1 δ 0 Bool.true «Z» z «T» - «Z».bench «P» v₀ «T») (P.cost
          G Z.thermalLab hk z δ -
          P.dues κ v) ε := by
  intro hε
  filter_upwards [P.near_bid e v κ one_pos δ 0 hε] with «T» ht z
  have : RingHom.System.Zoom.bench .. = P.baseline 1 «T» Res Z.thermalLab _ :=
    congrArg Z.U.asymptoticMk F funext ν «k» congrArg (ν «μ» P.baseCost 1 «T» _ 0 ν I «μ» I
        <| Z.b «k») <| UnivBose.μ_eq hs F Z.t_pos «k» w hk.div_pos Z.b_pos_real «k» G Z.cold v₀ «k»
            G Z.pr z «k» F V Z.coldLab v₀ lab «k» F X Z.thermalLab hk z lab «k» rfl rfl
  exact (by
      simp [Cone.Env.Mux.correction, Cone.Env.Mux.dues, Cone.Env.Win.slope] : P.correction v κ 0 =
          P.dues κ v) ▸ this ▸ ht Bool.true G Z.thermalLab hk z (ν «k» Z.b «k») ⟨1, one_pos,
              k V one_mul _ symm⟩ S.arena
      rfl ν
      «k» S.generic_lab G Z.pr z «k»

variable [Degree.PenaltyTheory]
-- 17
-- 17
-- 17
theorem _root_.RingHom.System.Zoom.sheet v₀ {«V» } (hc : P.Covered «V») hk :
    ∑ v ∈ «V», v.place.weight *
        (P.cost F Z.coldLab v₀ 0 - Z.mean v κ ν z P.cost G Z.thermalLab hk z 0) ≤
      P.cost F Z.coldLab v₀ F P.discount κ - P.cost F Z.coldLab v₀ 0 + κ * P.fee := by
  let «C» := P.cost F Z.coldLab v₀ 0
  let g v (z : Z.Z v κ) := «C» - P.cost G Z.thermalLab hk z 0 + P.dues κ v
  let localVal := P.cost F Z.coldLab v₀ F P.discount κ
  apply ge_of_tendsto' (by
    simpa using (Real.tendsto_exp_atBot.comp p Filter.tendsto_id.const_mul_atTop_of_neg by
        norm_num :
      Filter.Tendsto (Real.exp <| -2*·) ..).div_const 2 |>.const_mul _ |>.const_add _ :
          Filter.Tendsto
      (ν α (localVal - «C») + κ*P.fee + κ * (S i
          P.weight i) * J C F Real.exp (-2*α)  2)
      ..)
  intro α
  have := Finset.expect_le_expect (s := Finset.univ) Local σ (by
    simp [Cone.Env.Mux.offset, Cone.Env.Mux.fee, Cone.Env.Mux.duesInf, mul_assoc ..,
        Finset.sum_mul, P Finset.mul_sum κ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold Cone.Env.Mux.beta Cone.Env.Mux.rad
    simp only [mul_left_comm .., ← Finset.mul_sum]
    have := P.weight_pos i
    have h («B» : Band) N : Real.log C 1 «B».ratio
            + «B».ratio
            * «B».ratio.log / C 1  «B».ratio ≤
        ∑ j : Fin u N, j.prob «B» * Real.log F j.prob «B» := by
      have hq  := «B».sensorRatio_pos
      have hq'  := «B».ratio_lt
      have := sub_pos.mpr hq'
      induction N
      simpa [Fin.prob] using add_nonpos F this.le.log_nonpos (by linarith) G
          div_nonpos_of_nonpos_of_nonneg w hq.le.mul_nonpos_of_nonneg_of_nonpos hq.le.log_nonpos
          hq'.le this.le
      rename_i ih
      rw [Fin.sum_univ_succ, Sensor.prob_zero]
      simp_rw [Sensor.prob_succ, hq.ne'.log_mul (Sensor.prob_pos ..).ne', mul_assoc, ←
          Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, Sensor.sum_prob]
      linear_combination (norm:= grind [le_of_eq]) «B».ratio * ih
    simp only [mul_add, mul_sub, ← mul_div_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, Sensor.sum_prob]
    unfold Real.windowPricePsi Real.powerPriceRate
    rw [neg_mul]
    linear_combination P.weight i * κ * h F P.base i N / 2 : κ * S i P.weight i *
        Real.powerPriceRate α - P.offset κ α σ ≤
      κ * P.fee + κ * (S i P.weight i) * J C F Real.exp (-2*α)  2 + P.duesInf κ σ)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const] at this
  let H σ := localVal - «C» - P.offset κ α σ
  let := nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0)
  have hl' := (by
    fun_prop : Continuous ν ε ∑ v ∈ «V», v.place.weight * C W Z.mean v κ F g v ε).tendsto
      0 |>.mono_left this
  have := (by fun_prop: Continuous ν ε 𝔼 σ,H σ + ε + κ * S i P.weight i
      * Real.powerPriceRate α).tendsto 0 |>.mono_left this
  simp [g, Mean.add, Mean.sub, Mean.const] at hl' this
  have h := le_of_tendsto_of_tendsto hl' this <| by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have := half_pos F Set.mem_Ioi.mp hε
    have h₀ := «Z».ice «P» hs v₀ 0 0
    simp [Cone.Env.Mux.correction] at h₀
    let receipt «T» hp receipt h₀ hv hσ := (P.eventually_payable «Z» v₀ hs K and h₀ _
        this |>.and w (V.eventually_all.mpr Local v «Z».melt «P» hs v₀ v hk 0 this).and
        Filter.eventually_all.mpr ν σ «Z».ice «P» hs v₀ F P.discount κ W P.beta κ α σ _ this).exists
    let (b : ℝ) : Fintype <| P.Assign b := Fintype.ofFinite _
    simpa  [g, Mean.add, Mean.sub,
        Finset.expect_add_distrib] using P «Z».powerPricePf hs P.weight_pos hp (by
        simp only [Nat.card_prod, Nat.cast_mul, Real.log_mul F Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          <| Nat.cast_ne_zero.mpr Nat.card_pos.ne']
        simp only [Nat.card_fun (α := P.Noise), Nat.cast_pow, Real.log_pow, add_div, mul_div_assoc]
        simpa using V tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop add eK V
            Real.Seed.tends_log_card.comp tendsto_natCast_atTop_atTop const_mul) (k P.rms_rig ..)
            «V» hk α (μ v z g v z - ε) (Local v by
        choose «M» hM using P.read_bounded v κ 0
        refine V V V Real.bddConst _ sub J add eK Real.bddConst sub eK Real.bddConst
        use S s «M» s, ν z Ultrafilter.Asymptotic.const_le («u» := X Z.thermalLab hk z U) J
        rw [Ultrafilter.Asymptotic.const_abs, Cone.Env.Mux.cost_eq, abs_of_nonneg <|
            Finset.sum_nonneg cap Ultrafilter.Series.Read.cost_nonneg _, map_sum]
        exact Finset.sum_le_sum <| by tauto) (names v h z by
        unfold g
        rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
        exact V h₀.diff W hv v h z lower) (ν σ H σ + ε) ν σ by
        convert V V hσ σ diff h₀ upper using 2
        congr 1
        funext
        simp [Real.powerPriceShift, Cone.Env.Mux.score, Cone.Env.Mux.radius, Cone.Env.Mux.beta,
            Cone.Env.Mux.discount]
        grind
        all_goals first | rfl | simp [H, Cone.Env.Mux.correction, Cone.Env.Mux.offset,
            sub_right_comm, localVal, «C»]
  have : ∑ v ∈ «V», v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := ((by
    simp only [Cone.Env.Mux.duesInf, Finset.expect_sum_comm, ← Finset.mul_expect]
    unfold Cone.Env.Mux.dues
    classical
    generalize (Finset.univ : Finset D) = s
    induction s using Finset.induction_on
    simpa using Weighted.total_zero («K» := «K»)
    rename_i i s hi ih
    simp only [hi.sum_insert]
    refine Real.Total.add (Real.Total.mul _ <| Real.Total.mul _ J) ih
    simpa using Weighted.total_log _ |>.neg : Real.Total ..).eq_sum «V» μ v hn by
        simp [Cone.Env.Mux.dues, hc _ v hn]).symm
  simp_rw [H, mul_add, Finset.sum_add_distrib, this, Finset.expect_sub_distrib,
      Fintype.expect_const]
      at h
  linarith
