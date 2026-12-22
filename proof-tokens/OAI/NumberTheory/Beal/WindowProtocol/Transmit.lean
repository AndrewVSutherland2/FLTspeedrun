-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowProtocol.Balance
import OAI.NumberTheory.Beal.Sensor.Bracket
import OAI.NumberTheory.Beal.PowerPrice.Loss
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Topology Asymptotic
open scoped BigOperators
variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
/-! ## Scaling the cold and thermal quotes -/

variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)
section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
lemma bid_scale [Costs] {g } hg (b : L.I → ℝ) T :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ <| inv_pos.mpr hg).bid (g*h) δ β live e L a b T := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  apply congrArg
  funext i
  change Trial.price _ _ ((L.lab i).toPriceAt.scale hg)
    (PowerPrice.extend _ (PowerPrice.wt _ <| g * L.b i) 0) = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, PowerPrice.Rig.trial_scale, (by
    funext s t
    have he := P.score_scale g _ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp  [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne'] : g • PowerPrice.wt _ _ =
      PowerPrice.wt ((P.scale ..).score (g*h) T δ β) (L.b i))]
  rfl
end

variable {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
def frozen (T : ℝ)  :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) <| P.score h T δ β
def warm (z : Z.Z v κ) (T : ℝ)  :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z
lemma frozen_eq (hs : S.Valid) v :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena fun i => Z.b i :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v

lemma frozen_scale (hs : S.Valid) {g } (hg : 0 < g) T :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  simpa  [frozen, rig_scale, (by
    funext s t
    simpa   using P.score_scale g 1 .. : (P.scale g 1 one_pos).score _ T _ _ = g • P.score h T δ β)]
      using PowerPrice.frozen_scale _ _ _ hs hg

/-! ## Passing to the limiting prices in the product formula -/

variable [Degree.PenaltyTheory]
lemma eventually_payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop,
      PowerPrice.Payable Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos ..] with T hT he
  apply PowerPrice.payable Z _ _ v hs P.sector (fun _ => P.rig_typed _ _ _ _ _) (fun _ => height_pos
    one_pos hT) (fun _ => rfl) (P.floorScore_pos one_pos hT) P.weight_pos _ he
  intro 
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'
end OAI.NumberTheory.Beal.WindowPrice.Mux
