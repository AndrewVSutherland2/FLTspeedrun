-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowProtocol.Fee
import OAI.NumberTheory.Beal.Sensor.PowerSensors
import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.WeightedSum
import OAI.NumberTheory.Beal.Packet.Laws
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)
/-! ## Bounding the root mean square of the slot noise -/

section
open scoped Classical
variable [Finite X]
/-- Log radius of all noises in a slot. -/
def rad (σ : K →+* ℂ) (i : D) (j : Fin <| N+1)  :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

def radius (σ : K →+* ℂ) i (t : P.Term i)  :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3
lemma parts_le c : c.parts.card ≤ partsBound c := by
  unfold partsBound
  split
  simp [c.parts_self ‹_›]
  exact_mod_cast c.card_parts_le_three

local instance : Fintype X := Fintype.ofFinite X
def moment (w : Win K A) (σ : K →+* ℂ) := 𝔼 x, ‖σ <| w.x x / w.d‖ ^ 2
def mass (w : Win K A) σ :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)
lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * 𝔼 σ, moment w σ
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by grind [partsBound])
    <| mul_nonneg (by positivity)
      <| expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  change E * (exp <| 2 * (log E / 2))⁻¹ = 1
  rw [mul_div_cancel₀ _ <| by norm_num, exp_log h, mul_inv_cancel₀ h.ne']

lemma rad_norm σ i j :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd : 0 < ‖σ (P.win i).d‖
  simp [(P.win i).ne]
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ <| by norm_num,
    exp_sub, exp_sub, exp_log <| prob_pos .., two_mul <| log _, exp_add,  sq, exp_log hd,
    div_mul_cancel₀ _ <| by positivity]

variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [idx : Fintype (P.Assign b)]
omit [NumberField K] in
lemma marginal s (f : X → ℝ) : 𝔼 x : P.Assign b, f (x.1 s) = 𝔼 x, f x := by
  rw [Subsingleton.elim idx _,
    ← univ_product_univ, expect_product]
  simp [expect_pi_eval]

omit [NumberField K] in
lemma carrier_second σ i j :
    𝔼 x : P.Assign b, ‖σ <| P.carrier true i j x.1‖^2 ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    apply le_trans  _ <| mul_nonneg (sq_nonneg _) ..
    simp [carrier]
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast  =>
    simp  [carrier, reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ fun x => ‖σ <| (P.win i).x x‖^2, moment, mul_expect]
    simp [div_pow, mul_div_cancel₀ _ <| pow_ne_zero 2 (by simp [(P.win i).ne] : 0 < ‖σ (P.win
      i).d‖).ne']

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)
lemma slotNoise (σ : F →+* ℂ) i j :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      𝔼 x, ‖σ <| P.coefficient e true b i (j,o) x‖^2 ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp <| 2*P.rad τ i j
  let s := exp <| 2*(P.rad τ i j + w.tau)
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment ..) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ ..) <| by positivity) ?_) ?_
  refine le_trans (b := ∑ _o , r * d^2) (sum_le_sum ?_) ?_
  intro o _
  simp [coefficient, radius, r, d, w, τ]
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right <| parts_le _
  positivity
  apply le_of_eq
  rw [(by grind [exp_add, mul_add] : s = r * exp (2*w.tau)), mass, ← mul_div_assoc,
    mul_div_right_comm, ← rad_norm ..]
  ring

lemma rms_rig h T : (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun j _ => slotNoise ..).trans_eq
  rw [← sum_mul, sum_prob, one_mul]
end

/-! ## Entropy and the fee bound -/

lemma entropy_trunc B N :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin <| N+1, prob B j * log (prob B j) := by
  have hq  := ratio_pos B
  have hq'  := ratio_lt B
  have hp := sub_pos.mpr hq'
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le <| by linarith)
      <| div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le <| log_nonpos hq.le hq'.le) hp.le
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos ..).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    linear_combination (norm := (grind [le_of_eq])) ratio B * ih

section
variable [Finite X]
def beta κ α σ i j := κ * (α + P.rad σ i j)
lemma shift h T κ α σ :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext 
  simp  [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  grind

lemma sensor_balance B N c d {κ } (hk : 0 < κ) α :
    κ * PowerPrice.rate α -
      ∑ j : Fin <| N+1, prob B j * (κ * (α + (log (prob B j)/2 - c - d))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm .., ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination entropy_trunc .. / 2
end
variable [Fintype D]
def dues κ (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

def duesInf κ (σ : K →+* ℂ) := ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Weighted in
lemma dues_eq {V } (hc : P.Covered V) κ :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := ((by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum fun i _ => Total.mul _ <| Total.mul _ ?_
    simpa using (total_log _).neg : Total ..).eq_sum V fun v hn => by simp [dues, hc _ v hn]).symm

variable [Finite X]
def offset κ α σ :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

lemma balance σ {κ } (hk : 0 < κ) α :
    κ * ∑ i, P.weight i * PowerPrice.rate α - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc .., sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm κ, ← mul_sub]
  apply (mul_le_mul_of_nonneg_left
    (sensor_balance _ N _ _ hk α)
    (P.weight_pos i).le).trans_eq
  ring

open Filter Topology
lemma payable {V } (hc : P.Covered V)
    {κ } (hk : 0 < κ) {g : FinPlace K → ℝ} {a }
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        𝔼 σ, (a - P.offset κ α σ) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  apply ge_of_tendsto' (by
    simpa using (((tendsto_exp_atBot.comp <| tendsto_id.const_mul_atTop_of_neg <| by norm_num :
      Tendsto (fun α => exp <| -2*α) ..).div_const 2).const_mul _).const_add _ : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      ..)
  intro α
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linarith
end OAI.NumberTheory.Beal.WindowPrice.Mux
