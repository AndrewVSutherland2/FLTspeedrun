-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M178
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.M176
noncomputable section
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁} [Field K₁] [NumberField K₁] {A₁} [Field A₁]
  {i : K₁ →+* A₁} {S : i.System} (Q : S.Zoom)
theorem _root_.RingHom.System.Zoom.tendsto_b_real :
    Filter.Tendsto (fun j => (Q.b j : ℝ)) Q.U Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b
theorem _root_.RingHom.System.Zoom.b_pos_real j : (0 : ℝ) < Q.b j :=
  Nat.cast_pos.mpr <| Q.b_pos j
theorem _root_.RingHom.System.Zoom.thermal_bt (κ : ℝ) j : Q.b j * (κ / Q.b j) = κ :=
  mul_div_cancel₀.infer1 (Q.b_pos_real j)
variable [CharZero A₁] [IsAlgClosed A₁] (S)
theorem _root_.RingHom.System.hasQbar : Nonempty <| AlgebraicClosure ℚ →+* S.B :=
  ⟨S.arena.emb.comp <| IsAlgClosed.lift (R := ℚ).toRingHom⟩
variable {S}
def _root_.RingHom.System.Zoom.coldLab v :=
  FinPlace.ofPrices v 0 (S.arena.emb.comp i) S.hasQbar Q.U _ _ Q.t Q.b_pos_real
    Q.t_pos Q.tendsto_b_real Q.tendsto_t (by simp) fun j =>
    S.av_base (Q.t_pos j) (Q.cold ..)
def _root_.RingHom.System.Zoom.thermalLab {v κ} (hκ : 0 < κ) (z : Q.Z v κ) :=
  v.ofPrices κ (S.arena.emb.comp i) S.hasQbar Q.U (fun j => S.lab.infer1) _ (κ / Q.b ·)
    Q.b_pos_real (fun xc => hκ.div_pos (Q.b_pos_real xc)) Q.tendsto_b_real
    (by norm_num [Q.thermal_bt]) (Q.thermal_bt κ) fun j =>
    S.av_base (hκ.div_pos (Q.b_pos_real j)) (Q.pr z j)
def _root_.FinPlace.ScaledModel.scale {v : FinPlace K₁} {κ} (L : v.ScaledModel κ) g hg := by
  apply
    v.ofPrices κ L.emb (L.u.toFilter.nonempty_of_neBot.elim (L.lab · |>.hasQbar)) L.u
      (fun i => L.lab i |>.toPriceAt.scale hg) (g * L.b ·) (L.t · / g)
      (fun xc => hg.mul_pos (L.b_pos xc)) (fun i => div_pos L.t_pos.infer1 hg)
      (L.tendsto_b.const_mul_atTop hg) (L.tendsto_bt.congr (fun _ => by field_simp)) fun hκ i =>
      Eq.trans (by field_simp) <| L.bt_eq hκ i
  refine fun i x => (?_ : (L.lab i).av _ ^ g⁻¹ = _)
  rw [L.av_emb, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
    -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.FinPlace.ScaledModel.rate {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
    (L : v.ScaledModel κ) : L.u.degreeRate L.lab L.b := by
  obtain ⟨C, hC⟩ := NoMaxOrder.exists_gt (κ * _)
  refine ⟨L.tendsto_b, C, (L.tendsto_bt.mul_const.infer1.eventually hC.ge_mem_nhds).mono fun i hi
      => ?_⟩
  rwa [← map_natCast L.emb, L.av_emb,
    Real.log_rpow (v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)), mul_neg.infer2.symm,
    mul_assoc.infer3.symm]
    -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Function.Rig.rest {S} [Fintype S] {A B} [Field A] [Field B] {ι : TyOn S}
    [Fintype.Each ι] {X} [Finite X] (R : ι.Rig A X) (p : Cone.PriceAt B) e z s
    (a : S → _) [DecidableEq S] :=
  Cone.PriceModel.bodyView.infer1 R.tap +
    ∑ t ∈ Finset.univ.erase s, (R.leg p e z t <| a t).atSite (Real.coneUp (R.top t))
section
  -- From OAI/NumberTheory/Beal/WindowProtocol/Balance.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/WindowProtocol/Transmit.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
open BigOperators
variable {K X J D} [Field K] [NumberField K] {A : Cone.Env X} {N} (P : A.Mux K J D N) [Finite X]
section
variable (σ : K →+* ℂ) (w : A.Win K)
def _root_.Cone.Env.Mux.rad i (j : Fin (N + 1)) :=
  Real.log (j.prob (P.base i)) / 2 - (P.win i).rms - Real.log ‖σ (P.win i).d‖
def _root_.Cone.Env.Mux.radius i (t : P.Term i) :=
  P.rad σ i t.1 + if t.2.isSome then 0 else P.win i |>.tau
def _root_.Beal.Cut.partsBound : Beal.Cut → ℝ := fun c => if c.J = c.I then 1 else 3
local instance : Fintype X :=
  Fintype.ofFinite X
def _root_.RingHom.muxMoment (σ : K →+* ℂ) :=
  𝔼 x, ‖σ (w.x x / w.d)‖ ^ 2
def _root_.RingHom.muxMass σ :=
  (w.cut.partsBound + (Real.exp (2 * w.tau) * RingHom.muxMoment w σ)) /
    Real.exp (2 * w.rms)
variable [Nonempty X] [Fintype J] [Fintype D] {b} [idx : Fintype (P.Assign b)] {F}
  [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
lemma _root_.Cone.Env.Mux.rms_rig h T : P.rig e h T Bool.true b |>.RMS e P.radius := by
  refine ⟨fun σ i => σ.muxMass <| P.win i, ?_, fun i => ?_⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  refine
    le_trans (b := ∑ j, j.prob (P.base i) * RingHom.muxMass (P.win i) (σ.comp e))
      (Finset.sum_le_sum fun j _ => ?_) ?_
  have auxLemma' σ : Real.exp (2 * P.rad σ i j) * _ ^ 2 = _
  have : 0 < ‖σ (P.win i).d‖
  simp [P.win.infer1.ne]
  rw [Cone.Env.Mux.rad, mul_sub, mul_sub, mul_div_cancel₀.infer1 (by norm_num), Real.exp_sub,
    Real.exp_sub, Real.exp_log Sensor.prob_pos.infer2, two_mul (Real.log _), Real.exp_add, sq,
    this.exp_log, div_mul_cancel₀.infer1 (by positivity)]
  have auxLemma σ :
    𝔼 x : P.Assign b, ‖σ <| P.carrier Bool.true i j x.1‖ ^ 2 ≤
      ‖σ (P.win i).d‖ ^ 2 * RingHom.muxMoment (P.win i) σ
  cases j using Fin.lastCases
  simp [Cone.Env.Mux.carrier]
  exact mul_nonneg (by positivity) <| Finset.expect_nonneg fun _ _ => sq_nonneg.infer1
  simp [Cone.Env.Mux.carrier]
  rw [Subsingleton.elim idx, Finset.univ_product_univ.symm, Finset.expect_product,
    RingHom.muxMoment, Finset.mul_expect]
  simp [div_pow, mul_div_cancel₀, P.win i |>.ne]
  exact le_of_eq <| Beal.expect_pi_eval (X := X) _ fun x => ‖σ <| P.win i |>.x x‖ ^ 2
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := Real.exp <| 2 * P.rad τ i j

  rw [Fintype.sum_option]
  refine
    le_trans (b := (Real.exp <| 2 * (P.rad τ i j + w.tau)) * _ + w.cut.partsBound * (r * d ^ 2))
      (add_le_add (mul_le_mul_of_nonneg_left (auxLemma τ) (by positivity)) ?_) ?_
  refine le_trans (b := ∑ _o, r * d ^ 2) (Finset.sum_le_sum ?_) ?_
  have (x : b.Seed) : ‖σ (x.value F)‖ = 1 :=
    (σ.toMonoidHom.isOfFinOrder (Real.Seed.value_finOrder ..)).norm_eq_one
  simp [this, Cone.Env.Mux.rig, Cone.Env.Mux.coefficient, Cone.Env.Mux.radius, r, d, w, τ]
  simp
  apply mul_le_mul_of_nonneg_right.infer1 (by positivity)
  unfold Beal.Cut.partsBound
  split
  simp_all [Beal.Cut.parts, w, Real.cutCell]
  exact_mod_cast w.cut.card_parts_le_three
  apply le_of_eq
  grind [Real.exp_add, mul_add, RingHom.muxMass]
  simp [Finset.sum_mul.infer3.symm, Sensor.sum_prob]
  let w := P.win i
  apply le_of_eq
  unfold RingHom.muxMass
  simp_rw [div_eq_mul_inv, Finset.expect_mul.infer3.symm, Finset.expect_add_distrib,
    Fintype.expect_const, Finset.mul_expect.infer3.symm]
  let E := w.cut.partsBound + Real.exp (2 * w.tau) * 𝔼 σ, RingHom.muxMoment w σ
  have : 0 < E :=
    add_pos_of_pos_of_nonneg (by grind [Beal.Cut.partsBound]) <|
      mul_nonneg (by positivity) <|
        Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg.infer1
  exact (by grind [this.exp_log] : E * (Real.exp (2 * (Real.log E / 2)))⁻¹ = 1)
end
variable [Finite X] in
def _root_.Cone.Env.Mux.beta κ α σ i j :=
  κ * (α + P.rad σ i j)
variable [Fintype D]
def _root_.Cone.Env.Mux.dues κ (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -Real.log (v.abv (P.win i).d))
def _root_.Cone.Env.Mux.duesInf κ (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * Real.log ‖σ (P.win i).d‖)
def _root_.Cone.Env.Mux.offset κ α σ :=
  ∑ i, P.weight i * ∑ j, j.prob (P.base i) * P.beta κ α σ i j
variable {J₁ D₁} [FiniteNE J] [Fintype J₁] [Fintype D₁] {A₂ : Cone.Env J}
  (P₁ : A₂.Mux K J₁ D₁ N) {F} [Field F] [CharZero F] [IsAlgClosed F] {v κ} (h δ β live)
  {e : K →+* F} {S₁ : e.System} (Z : S₁.Zoom)
def _root_.Cone.Env.Mux.frozen T :=
  Z.powerPriceFrozen (P₁.rig e h T live ·) <| P₁.score h T δ β
def _root_.Cone.Env.Mux.warm (z : Z.Z v κ) T :=
  Z.powerPriceWarm (P₁.rig e h T live ·) (P₁.score h T δ β) z
lemma _root_.Cone.Env.Mux.frozen_eq (hs : S₁.Valid) v :
    P₁.frozen h δ β live Z = P₁.bid h δ β live e (Z.coldLab v) S₁.arena (Z.b ·) :=
  funext fun T =>
    Ultrafilter.Asymptotic.mk_eq.mpr <|
      Z.loss_cold hs v (P₁.rig e h T live · |>.trial) fun n =>
        Function.Var.powerPriceExtend _ (Real.powerPriceWt _ n) 0
variable [Degree.PenaltyTheory]
lemma _root_.Cone.Env.Mux.eventually_payable (v : FinPlace K) (hs : S₁.Valid) :
    ∀ᶠ T in Filter.atTop,
          Z.Payable (P₁.rig e 1 T Bool.true ·) (P₁.score 1 T 0 0) P₁.weight := by
  filter_upwards [Filter.eventually_gt_atTop 0, P₁.eventually_floorScore_lt one_pos ..] with T
    hT he
  let R (n) := P₁.rig e 1 T Bool.true n
  have ht : 0 < Real.muxHeight 1 T := one_pos.mul_pos (by positivity)
  let Q := P₁.score 1 T 0 0
  have hme s : Real.muxHeight 1 T * (P₁.sector s).mass / P₁.floorScore 1 T s = P₁.weight s :=
    mul_div_mul_left _ _ ht
  have auxLemma (P₁ : (Z.I → D₁ → FnR ℕ) → Z.U.Asymptotic) f (g : D₁ → Z.U.Asymptotic)
    (h :
      ∀ s a b,
        (∀ j, a j s = 0) →
          (∀ j, b j s = f j s) → (∀ j t, t ≠ s → b j t = a j t) → P₁ a ≤ P₁ b + g s) :
    P₁ 0 - P₁ f ≤ ∑ s, g s
  suffices ∀ T : Finset D₁, P₁ 0 ≤ P₁ ((T : Set D₁).indicator <| f ·) + ∑ s ∈ T, g s
    by
    rw [sub_le_iff_le_add']
    simpa using this Finset.univ
  intro T
  induction T using Finset.induction_on
  simp
  rfl
  rename_i hs ih
  rw [hs.sum_insert, add_assoc.infer3.symm]
  refine ih.trans (add_le_add (h _ _ _ (by simp_all) (by simp) ?_) le_rfl)
  simp_all [Set.indicator]
  intro α ε hε
  have h (f : ℕ → D₁ → FnR ℕ) :=
    Ultrafilter.Asymptotic.mk_eq.mpr <|
      Z.loss_cold hs v (R · |>.trial) fun n =>
        Function.Var.powerPriceExtend _ (Real.powerPriceWt Q n) (f n)
  refine
    Eq.trans_le
      (Trans.trans Ultrafilter.Asymptotic.mk_sub.infer2
        (congrArg₂.infer1 (h fun _ => 0) <| h (Function.powerPriceCharges P₁.weight α · ε)))
      ?_
  simp_rw [Function.Rig.price_eq (f := 0) _ S₁.generic_lab.infer1 _ fun _ => rfl,
    Function.Rig.price_eq.infer1 S₁.generic_lab.infer1 _ fun _ => Function.charges_zero ..]
  let : Z.I → v.resPrime.LocalModel S₁.B := Z.coldLab v |>.lab
  let z j := S₁.arena.vars (P₁.Assign (Z.b j)) (Real.powerPriceWt Q (Z.b j))
  have hz j s i : (this j).av (z j s i) < Real.exp (-_)
  refine Eq.trans_lt (S₁.generic_lab _ ..) ?_
  simp [neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (by solve_by_elim) <| Z.b_pos_real j
  rw [Finset.mul_sum, map_sum]
  apply
    auxLemma
      (fun f =>
        Z.U.asymptoticMk fun j =>
          (R (Z.b j)).charge (this j).toPriceAt S₁.arena.emb (z j) <| f j)
      _
  intro s f g hf hg hgf
  have :=
    Degree.PenaltyTheory.bound Z.U this _ (Z.coldLab v).rate _
      (fun j => R _ |>.rest _ S₁.arena.emb (z j) s <| f j) _ _ 0 _ _ ht
      (show 0 < P₁.floorScore 1 T s from ht.mul_pos (P₁.base s).pos) _
      (ε * Real.powerPriceG (P₁.weight s * Real.exp (-2 * α)) ·)
      (by
        simp [hme]
        have := P₁.weight_pos s
        unfold Real.powerPriceG
        fun_prop (disch := positivity))
      (Filter.Eventually.of_forall fun j =>
        ⟨ExtendedRiemannHypothesis.View.Separates.sep_view (R (Z.b j)).separates |>.add_right
            _,
          R _ |>.signal_typed ((P₁.rig_typed _ _) _ _ _) ..,
          (R (Z.b j)).av_signal_lt _ S₁.arena.emb _ s Real.exp_pos.infer1 <| by solve_by_elim,
          by simp, Function.charges_mono _ _ (Z.b_pos_real j) hε.le _,
          by
          intros
          unfold Function.powerPriceCharges
          rw [Finset.mul_expect.infer3.symm]
          exact
            mul_le_mul_of_nonneg_left
              (PowerPrice.expect_pen_le (mul_pos (P₁.weight_pos s) (by positivity))
                (Z.b_pos_real j) ..)
              hε.le⟩)
  rw [sub_zero, hme,
    (by
      rw [Real.powerPriceG, Real.lossRate, (P₁.weight_pos s).ne'.log_mul (by positivity),
        Real.log_exp]
      ring : Real.powerPriceG _ (0, P₁.weight s) = P₁.weight s * α.lossRate)] at this
  apply Eq.trans_le _ this.trans_eq.infer1
  all_goals
    congr with j
    unfold Function.Rig.charge Function.Rig.body
    congr 1
    erw [← Finset.sum_erase_add _ _ <| Finset.mem_univ s, add_assoc.infer3.symm]
  tauto
  dsimp at hg
  erw [hg j, add_right_comm]
  congr 1
  erw [add_right_comm, Cone.up_zero, ← Cone.PriceModel.Body.view_sup, sup_eq_left.mpr]
  congr 1
  grind [Finset.sum_congr]
  exact
    (show R.infer1 |>.tap.Has .. from fun _ _ h => congrArg.infer1 <| R.infer1.tap_zero h).copy_le
end
  -- Revised for ShortFLT9, adapted from OpenAI.
open BigOperators
variable {K} [Field K] [NumberField K] {F} [Field F] [CharZero F] [IsAlgClosed F] {e : K →+* F}
  {S₁ : e.System} (Z : S₁.Zoom) {X} [FiniteNE X] {A : Cone.Env X} {J D} [Fintype J]
  [Fintype D] {N} (P : A.Mux K J D N) {v κ h} [Cone.Costs] [Bose] [Profiles] (hs : S₁.Valid)
lemma _root_.RingHom.zoomNet e (L : FinPlace.ScaledModel v κ) (a : Gauss.Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt) b
    (hb : ∃ g > 0, ∀ k, L.b k = g * b k) (hh : 0 < h) δ :
    Function.Tracks
        (fun T =>
          P.bid h δ 0 Bool.true e L a b T - P.bid h δ 0 Bool.false e L a b T) <|
      P.cost L δ := fun ε hε => by
        filter_upwards [P.near_bid e v κ hh δ 0 hε.half_pos] with T ht
        simpa using (ht Bool.true L b hb a he ha).diff (ht Bool.false L b hb a he ha)
lemma _root_.Cone.Env.Mux.covary e (L : FinPlace.ScaledModel v κ) (a : Gauss.Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt) δ {g} hg :
    P.cost (L.scale g hg) δ = g⁻¹ * (P.scale g g⁻¹ <| inv_pos.mpr hg).cost L δ := by
  apply
    e.zoomNet P (L.scale ..) (a.scale g) he (fun k => ha.infer1.scale hg) L.b ⟨g, hg, fun _ => rfl⟩
        one_pos δ |>.eq
      ((e.zoomNet.infer1 L a he ha L.b ⟨1, one_pos, by simp⟩ (by positivity) δ).smul
        (inv_pos.mpr hg))
  intro T
  rw [smul_sub]
  suffices aux :
    ∀ live,
      P.bid 1 δ 0 live e (L.scale g hg) (a.scale g) L.b T =
        g⁻¹ • (P.scale g g⁻¹ <| by positivity).bid (g * 1) δ 0 live e L a L.b T
    by simp [aux]; rfl
  intro
  unfold Cone.Env.Mux.bid Function.Rig.bid
  refine Ultrafilter.Asymptotic.mk_const_mul.infer2.symm ▸ congrArg _ (funext fun i => ?_)
  change
    Gauss.Trial.price _ _ (L.lab.infer1.toPriceAt.scale hg)
        (Function.Var.powerPriceExtend _ (Real.powerPriceWt _ (g * _)) 0) =
      _
  rw [Gauss.Trial.price_scale, Cone.Env.Mux.rig_scale, Function.Rig.trial_scale]
  congr
  ext (p | p)
  simp [Function.Var.powerPriceExtend, Real.powerPriceWt, Cone.Env.Mux.score,
    Cone.Env.Mux.coeffScore, Cone.Env.Mux.floorScore, Real.muxHeight, Cone.Env.Mux.scale,
    Nat.bandAt]
  grind
  simp [Function.Var.powerPriceExtend]
include hs
lemma _root_.RingHom.System.Zoom.homogeneous v {g} :
    0 < g → (P.scale g 1 one_pos).cost (Z.coldLab v) 0 = g * P.cost (Z.coldLab v) 0 := fun hg => by
      have aux (P : A.Mux K J D N) {h} hh :
        Function.Tracks
          (fun T => P.frozen h 0 0 Bool.true Z T - P.frozen h 0 0 Bool.false Z T) _
      simp [((P.frozen_eq _ _) _ _) _ hs v]
      exact
        e.zoomNet P (Z.coldLab v) S₁.arena rfl (fun k => S₁.generic_lab _) _
          (⟨1, one_pos, fun _ => one_mul.infer1 |>.symm⟩) hh 0
      refine (aux.infer1 (hg.mul_pos one_pos)).eq (aux P one_pos |>.smul hg) fun T => ?_
      rw [smul_sub]
      suffices
        ∀ live,
          (P.scale g 1 one_pos).frozen (g * 1) 0 0 live Z T = g • P.frozen 1 0 0 live Z T
        by simp_all
      intro
      simp only [Cone.Env.Mux.frozen, Cone.Env.Mux.rig_scale,
        (by funext
            simp [Cone.Env.Mux.score, Cone.Env.Mux.coeffScore, Cone.Env.Mux.floorScore,
              Real.muxHeight];
            ring : (P.scale g 1 one_pos).score (g * 1) T 0 0 = g • P.score 1 T 0 0),
        RingHom.System.Zoom.powerPriceFrozen, ← Ultrafilter.Asymptotic.mk_const_mul]
      exact congrArg.infer1 <| funext fun _ => by
        erw [Function.Rig.cold, Function.Rig.bid, Function.Rig.trial_scale, ← hs.hom.infer2 hg]
        congr
        ext (p | p)
        simp [Function.Var.powerPriceExtend, Real.powerPriceWt, mul_div_assoc]
        simp [Function.Var.powerPriceExtend]
def _root_.RingHom.System.Zoom.bench : FinPlace K → ℝ → Z.U.Asymptotic := fun v T =>
  P.baseline 1 T (Z.coldLab v) (Z.b ·)
lemma _root_.RingHom.System.Zoom.ice v δ β :
    Function.Tracks (fun T => P.frozen 1 δ β Bool.true Z T - Z.bench P v T) <|
      P.cost (Z.coldLab v) δ - P.correction v 0 β := fun ε hε => by
        rw [P.frozen_eq.infer2 _ _ _ hs]
        filter_upwards [P.near_bid e v 0 one_pos δ β hε] with T ht
        exact
          ht Bool.true Z.coldLab.infer1 _ (⟨1, one_pos, fun _ => one_mul _ |>.symm⟩) S₁.arena rfl
            fun k => S₁.generic_lab _
variable [UnivBose]
lemma _root_.RingHom.System.Zoom.bench_thermal v₀ {v} hk T (z : Z.Z v κ) :
    Z.bench P v₀ T = P.baseline 1 T (Z.thermalLab hk z) fun k => Z.b k :=
        congrArg Z.U.asymptoticMk <| funext fun k => by
        have e :=
                UnivBose.μ_eq hs (Z.t_pos k) (hk.div_pos (Z.b_pos_real k)) (Z.cold v₀ k)
                  (Z.pr z k) ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
        exact congrArg (P.baseCost 1 T (Z.b k) 0) <| funext fun I => congrFun (congrFun e I) (Z.b k)
lemma _root_.RingHom.System.Zoom.melt v₀ v hk δ {ε} (hε : 0 < ε) : ∀ᶠ T in Filter.atTop,
        ∀ z : Z.Z v κ,
          Ultrafilter.Asymptotic.Near (P.warm 1 δ 0 Bool.true Z z T - Z.bench P v₀ T)
            (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε :=
                (P.near_bid e v κ one_pos δ 0 hε).mono fun T ht z => by
  rw [← (by
  simp [Cone.Env.Mux.correction, Cone.Env.Mux.dues, Cone.Env.Win.slope] :
      P.correction v κ 0 = P.dues κ v), Z.bench_thermal P hs v₀ hk T z]
  exact ht Bool.true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => one_mul.infer1.symm⟩ S₁.arena
    rfl fun k => S₁.generic_lab (Z.pr z k)
variable [Degree.PenaltyTheory]
theorem _root_.RingHom.System.Zoom.sheet v₀ {V} (hc : P.Covered V) hk :
    ∑ v ∈ V,
        v.place.weight *
          (P.cost (Z.coldLab v₀) 0 - Z.mean v κ fun z => P.cost (Z.thermalLab hk z) 0) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee := by
  let C := P.cost (Z.coldLab v₀) 0
  let g v (z : Z.Z v κ) := C - P.cost (Z.thermalLab hk z) 0 + P.dues κ v
  let localVal := P.cost (Z.coldLab v₀) (P.discount κ)
  have :=
    Finset.expect_le_expect (s := Finset.univ) fun σ _ =>
      (by
        simp [Cone.Env.Mux.offset, Cone.Env.Mux.fee, Cone.Env.Mux.duesInf, Finset.mul_sum _ _ κ,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by
          unfold Cone.Env.Mux.beta Cone.Env.Mux.rad
          simp only [mul_left_comm.infer3, Finset.mul_sum.infer3.symm]
          have := P.weight_pos i
          have h (B) N :
            Real.log (1 - B.ratio) + B.ratio * B.ratio.log / (1 - B.ratio) ≤
              ∑ j : Fin (N + 1), j.prob B * Real.log (j.prob B) := by
            have hq := B.sensorRatio_pos
            have := sub_pos.mpr B.ratio_lt
            induction N
            simpa [Fin.prob] using
              add_nonpos (this.le.log_nonpos (by linarith))
                (div_nonpos_of_nonpos_of_nonneg
                  (hq.le.mul_nonpos_of_nonneg_of_nonpos (hq.le.log_nonpos B.ratio_lt.le)) this.le)
            rename_i ih
            rw [Fin.sum_univ_succ, Sensor.prob_zero]
            simp_rw [Sensor.prob_succ, hq.ne'.log_mul Sensor.prob_pos.infer2.ne', mul_assoc,
                Finset.mul_sum.infer3.symm, mul_add, Finset.sum_add_distrib,
                Finset.sum_mul.infer3.symm,
              Sensor.sum_prob]
            linear_combination (norm := grind [le_of_eq]) B.ratio * ih
          simp only [mul_add, mul_sub, mul_div_assoc.infer3.symm, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.sum_mul.infer3.symm, Finset.sum_div.infer3.symm,
            Sensor.sum_prob]
          unfold Real.windowPricePsi Real.powerPriceRate
          rw [neg_mul]
          linear_combination P.weight i * κ * h.infer1 N / 2 :
        κ * ∑ i, P.weight i * Real.powerPriceRate 400 - P.offset κ 400 σ ≤
          κ * P.fee + P.duesInf κ σ)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const] at this
  let H σ := localVal - C - P.offset κ 400 σ
  let := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)
  have hl' :=
    (by fun_prop :
            Continuous fun ε => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)).tendsto
        0 |>.mono_left
      this
  have :=
    (by fun_prop :
            Continuous fun ε =>
              𝔼 σ, H σ + ε + κ * ∑ i, P.weight i * Real.powerPriceRate 400).tendsto
        0 |>.mono_left
      this
  simp [g, Mean.add, Mean.sub] at hl' this
  have h :=
    le_of_tendsto_of_tendsto hl' this <|
      by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := half_pos (Set.mem_Ioi.mp hε)
      have h₀ := Z.ice P hs v₀ 0 0
      simp [Cone.Env.Mux.correction] at h₀
      let ⟨T, hp, ⟨h₀, hv, hσ⟩⟩ :=
        ((P.eventually_payable Z v₀ hs).and
            (h₀.infer1 this |>.and
              ((V.eventually_all.mpr fun v _ => Z.melt P hs v₀ v hk 0 this).and
                (Filter.eventually_all.mpr fun σ =>
                  Z.ice P hs v₀ (P.discount κ) (P.beta κ 400 σ) _ this)))).exists
      let (b : ℝ) : Fintype <| P.Assign b := Fintype.ofFinite.infer1
      simpa [g, Mean.add, Mean.sub, Finset.expect_add_distrib] using
        Z.powerPricePf _ _ hs P.weight_pos hp
          (by
            simp only [Nat.card_prod, Nat.cast_mul,
              Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
                  (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
            simpa [Nat.card_fun (α := P.Noise), add_div,
              mul_div_assoc] using
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
                ((Real.Seed.tends_log_card.comp tendsto_natCast_atTop_atTop).const_mul _))
          (fun _ => P.rms_rig.infer3) V hk 400 (fun v z => g v z - ε)
          fun v _ => by
            choose M hM using P.read_bounded v κ 0
            refine ((Real.bddConst.infer1.sub ?_).add Real.bddConst.infer1).sub Real.bddConst.infer1
            use ∑ s, M s, fun z =>
              Ultrafilter.Asymptotic.const_le (u := (Z.thermalLab hk z).U) ?_
            simp [Ultrafilter.Asymptotic.const_abs, Cone.Env.Mux.cost_eq,
              abs_of_nonneg
                  (Finset.sum_nonneg fun _ _ => Ultrafilter.Series.Read.cost_nonneg.infer1)]
            exact Finset.sum_le_sum fun i _ => hM i _
          fun v h z => by
            unfold g
            rw [sub_add_eq_add_sub, sub_sub_eq_add_sub.infer3.symm]
            exact (h₀.diff (hv v h z)).lower
          (fun σ => H σ + ε) fun σ =>
          by
          convert ((hσ σ).diff h₀).upper using 2
          congr
          funext
          simp [Real.powerPriceShift, Cone.Env.Mux.score, Cone.Env.Mux.radius, Cone.Env.Mux.beta,
            Cone.Env.Mux.discount]
          grind
          all_goals
            first
            | rfl
            |
              simp [H, Cone.Env.Mux.correction, Cone.Env.Mux.offset, sub_right_comm, localVal,
                C]
  simp_rw [H, mul_add, Finset.sum_add_distrib,
    (((by     simp only [Cone.Env.Mux.duesInf, Finset.expect_sum_comm,
                Finset.mul_expect.infer3.symm]
              unfold Cone.Env.Mux.dues
              generalize (Finset.univ : Finset D) = s
              induction s using Finset.induction_on
              simpa using Weighted.total_zero
              rename_i i s hi ih
              simp only [hi.sum_insert]
              exact Real.Total.add (Real.Total.mul.infer1 (Real.Total.mul.infer1
                  (by simpa using Weighted.total_log.infer1.neg))) ih :
                  Real.Total.infer2).eq_sum V fun v hn =>
          by simp [Cone.Env.Mux.dues, hc _ v hn]).symm :
      ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ), Finset.expect_sub_distrib,
    Fintype.expect_const] at h
  linarith
