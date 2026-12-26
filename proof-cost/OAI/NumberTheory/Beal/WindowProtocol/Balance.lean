module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.WindowProtocol.Fee
public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.WeightedSum
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.Arithmetic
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
@[expose] public def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

@[expose] public def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

private def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3

private lemma parts_le (c : Cut) : (c.parts.card : ℝ) ≤ partsBound c := by
  unfold partsBound
  split
  · simp [c.parts_self ‹_›]
  · exact_mod_cast c.card_parts_le_three

local instance : Fintype X := Fintype.ofFinite X

private def moment (w : Win K A) (σ : K →+* ℂ) := 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2

private def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)

private lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * (𝔼 σ, moment w σ)
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by unfold partsBound; split <;> norm_num)
    (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  change E * (exp (2 * (log E / 2)))⁻¹ = 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log h, mul_inv_cancel₀ h.ne']

private lemma rad_norm (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd : 0 < ‖σ (P.win i).d‖ := by simp [(P.win i).ne]
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub, exp_sub, exp_log (prob_pos _ _), two_mul (log _), exp_add, ← sq, exp_log hd,
    div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [idx : Fintype (P.Assign b)]

omit [NumberField K] in
private lemma marginal (s : J) (f : X → ℝ) : (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x := by
  let := Fintype.ofFinite (P.Noise → Seed b)
  rw [Subsingleton.elim idx (instFintypeProd (J → X) (P.Noise → Seed b)),
    ← univ_product_univ, expect_product]
  simpa using expect_pi_eval (X := fun _ : J => X) s f

omit [NumberField K] in
private lemma carrier_second (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    (𝔼 x : P.Assign b, ‖σ (P.carrier true i j x.1)‖^2) ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    refine le_trans (b := 0) (by simp [carrier]) (mul_nonneg (sq_nonneg _) ?_)
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast k =>
    simp only [carrier, ↓reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ (fun x => ‖σ ((P.win i).x x)‖^2), moment, mul_expect]
    have hd : 0 < ‖σ (P.win i).d‖ := by simp [(P.win i).ne]
    simp [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hd.ne')]

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)

private lemma slotNoise (σ : F →+* ℂ) (i : D) (j : Fin (N+1)) :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      (𝔼 x, ‖σ (P.coefficient e true b i (j,o) x)‖^2) ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp (2*P.rad τ i j)
  let s := exp (2*(P.rad τ i j + w.tau))
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment w τ) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ i j) (exp_pos _).le) ?_) ?_
  · refine le_trans (b := ∑ _o : P.Piece i, r * d^2) (sum_le_sum ?_) ?_
    · intro o _
      simp [coefficient, radius, r, d, w, τ]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (parts_le _) (by unfold r; positivity)
  · have hs : s = r * exp (2*w.tau) := by rw [← exp_add, ← mul_add]
    have hr : r * d^2 = prob (P.base i) j / exp (2*w.rms) := rad_norm P τ i j
    change _ ≤ prob (P.base i) j * mass w τ
    apply le_of_eq
    rw [hs, mass, ← mul_div_assoc, mul_div_right_comm, ← hr]
    grind only

public lemma rms_rig (h T : ℝ) : (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun j _ => slotNoise P e σ i j).trans_eq (by rw [← sum_mul, sum_prob, one_mul])

end

/-! ## Entropy and the fee bound -/

private lemma entropy_trunc (B : Band) (N : ℕ) :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin (N+1), prob B j * log (prob B j) := by
  let q := ratio B
  have hq : 0 < q := ratio_pos B
  have hq' : q < 1 := ratio_lt B
  have hp := sub_pos.mpr hq'
  change log (1-q) + q * log q / (1-q) ≤ _
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le (sub_le_self _ hq.le))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hq'.le)) hp.le)
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos _ _).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    simp only [← show q = ratio B from rfl]
    -- The tail contributes a fraction q of its previous entropy. This
    -- identity accounts for the remaining fraction without clearing fractions.
    have tail : (1-q) * (q * log q / (1-q)) = q * log q := mul_div_cancel₀ _ hp.ne'
    linear_combination (norm := grind only) q * ih + tail

section
variable [Finite X]

@[expose] public def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) := κ * (α + P.rad σ i j)

public lemma shift (h T κ α : ℝ) (σ : K →+* ℂ) :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext i t
  simp only [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  split <;> grind only

private lemma sensor_balance (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm _ κ, ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination (norm := grind only) (entropy_trunc B N) / 2

end
variable [Fintype D]

@[expose] public def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

private def duesInf (κ : ℝ) (σ : K →+* ℂ) := ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Weighted in
private lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, P.duesInf κ σ) := by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  exact (ht.eq_sum V fun v hn => by simp [dues, hc _ v hn]).symm

variable [Finite X]

@[expose] public def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

private lemma balance (σ : K →+* ℂ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * (∑ i, P.weight i * PowerPrice.rate α) - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc _ _ (_ / 2), sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm κ, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (sensor_balance (P.base i) N (P.win i).rms (log ‖σ (P.win i).d‖) hk α)
    (P.weight_pos i).le).trans_eq ?_
  grind only

open Filter Topology

public lemma payable {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) {g : FinPlace K → ℝ} {a : ℝ}
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        (𝔼 σ, (a - P.offset κ α σ)) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  have ht : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      atTop (𝓝 (a + κ*P.fee)) := by
    have ht' : Tendsto (fun α => exp (-2*α)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using ((ht'.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add (a + κ*P.fee)
  refine ge_of_tendsto' ht fun α => ?_
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linear_combination (norm := grind only) hb + h

end OAI.NumberTheory.Beal.WindowPrice.Mux
