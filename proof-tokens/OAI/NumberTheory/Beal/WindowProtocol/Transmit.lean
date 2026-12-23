-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowProtocol.Balance
import OAI.NumberTheory.Beal.Sensor.Bracket
import OAI.NumberTheory.Beal.PowerPrice.Loss
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter  
variable {«K» «X» «J» D} [Field «K»] [NumberField «K»] [Finite «X»] [Nonempty «X»]
  [Fintype «J»] [Fintype D] {A : Env «X»} {N} («P» : Mux «K» A «J» D N)
  {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
/-! ## Scaling the cold and thermal quotes -/

variable {v : FinPlace «K»} {κ}
  (h δ β live)
variable (e) (L : ScaledModel v κ) (a : Arena «F» L.B)
lemma bid_scale [Costs] {g } hg (b : L.I → ℝ) «T» :
    P.bid h δ β live e G L.scale g hg F a.scale g b «T» =
      g⁻¹ • (P.scale g g⁻¹ <| inv_pos.mpr hg).bid M g h δ β live e L a b «T» := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  apply congrArg
  funext i
  change P Trial.price (L.lab i |>.toPriceAt.scale hg)
    W PowerPrice.extend _ G PowerPrice.wt _ M g F L.b i 0 = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, PowerPrice.Rig.trial_scale, (by
    funext s t
    have := P.score_scale g _ F inv_pos.mpr hg h «T» δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul] at this
    simp  [ PowerPrice.wt, this]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne'] : g • P PowerPrice.wt =
      PowerPrice.wt (P.scale .. |>.score M g h «T» δ β) F L.b i)]
  rfl

variable {e : «K» →+* «F»} {«S» : Gauss.System e} («Z» : Zoom «S»)
def frozen «T»   :=
  PowerPrice.frozen «Z» (P.rig e h «T» live ·) <| P.score h «T» δ β
def warm (z : Z.Z v κ) «T»   :=
  PowerPrice.warm «Z» (P.rig e h «T» live ·) (P.score h «T» δ β) z
lemma frozen_eq (hs : S.Valid) v :
    P.frozen h δ β live «Z» =
      P.bid h δ β live e F Z.coldLab v S.arena (Z.b ·) :=
  funext k P PowerPrice.frozen_eq _ hs v

lemma frozen_scale (hs : S.Valid) {g } (hg : OVal g) «T» :
    (P.scale g 1 one_pos).frozen M g h (g • δ) (g • β) live «Z» «T» =
      g • P.frozen h δ β live «Z» «T» := by
  simpa  [frozen, rig_scale, (by
    funext 
    simpa using P.score_scale g 1 ..: (P.scale g 1 one_pos).score _ «T» _ _
        = g • P.score h «T» δ β)]
      using PowerPrice.frozen_scale _ _ _ hs hg

/-! ## Passing to the limiting prices in the product formula -/

variable [Degree.PenaltyTheory]
lemma eventually_payable: FinPlace «K» → S.Valid → tail «T» atTop PowerPrice.Payable «Z»
    (P.rig e 1 «T» true ·) (P.score 1 «T» 0 0) P.weight:= by
  intro v hs
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos ..] with «T» hT he
  apply PowerPrice.payable «Z» _ _ v hs P.sector (k P P P.rig_typed _) (k height_pos
    one_pos hT) (k rfl) G P.floorScore_pos one_pos hT P.weight_pos _ he
  intro
  exact P mul_div_mul_left X height_pos one_pos hT ne'
