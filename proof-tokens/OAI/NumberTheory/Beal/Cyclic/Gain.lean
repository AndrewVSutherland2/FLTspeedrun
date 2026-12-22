-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Spectral
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Shape
open Real
/-- Valuation of the row determinant, equal to the loss in extracting square roots. -/
def wild (p : ℕ) : ℝ := if p = 2 then 1 else 0

/-- Value of content of a flag row (cyclic matrix at flag root). -/
def vf (p : ℕ) (short : Bool)  :=
  if short then wild p else wild p / 2

/-- Depth in flag coordinates. -/
def depth (p : ℕ) (short : Bool) (m : ℝ)  := m - 2 * vf p short

/-- Active sign: short flags near +1. -/
def ε {R } [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def score (q σ c d : ℝ)  := 2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

/-- Local estimates available in cyclic height inequality. -/
inductive Local (p : Nat.Primes) q (x : PadicAlgCl p.val) gain : Prop 
  | inactive {m D } (h : JExact x m <| m - D) (hg : gain = -wild p.val)
      (hd : gain ≤ |m|/2 - D)
  | active short {m } c d
      (h : JExact (x - ε short) m <| m - 1) (hm : wild p.val < m - wild p.val)
      (hc : c ≤ depth p.val short m) (hd : d ≤ depth p.val short m - 1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
      (hg : gain ≤ 2 * vf p.val short + score q (weightLog short) c d)

theorem score_scale q σ c d {t } (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul <| sq_nonneg t, Real.sqrt_sq ht]
  ring

theorem score_scale_one q σ d {t } (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by simpa using score_scale q σ 1 d ht
end OAI.NumberTheory.Beal.Cyclic.Shape

namespace OAI.NumberTheory.Beal.Cyclic
section
open Real Spectral Shape
def freq (q : ℝ) (hq : 1 < q) : Band := ⟨q⁻¹,
    1,
    by positivity,
    inv_lt_one_of_one_lt₀ hq⟩

/-- A guaranteed contribution at a flag. The other inequalities on
`F.w` and `g` are to handle instability. -/
structure Credible (F : Flag) (σ q : ℝ) hq g  where
  gain : (q - 1) * g ≤ F.psi (freq q hq) - F.w * σ
  nonneg (h : 0 < F.w) : 0 ≤ σ
  bound_w : F.w ≤ sqrt q * exp (-σ / 2) * F.c
  bound_g : (q - 1) * g ≤ 2 * (1 - 1 / sqrt q) * F.w

def Shape.penalty (F : Flag)  := log (F.α 0^2 + F.α 1^2) / 2

/-- Height correction at a finite place. -/
def Shape.corr {p } [Fact p.Prime] (w z : PadicAlgCl p)  :=
  log (max 1 ‖z‖) - log (max ‖row w z 0‖ ‖row w z 1‖)
def Shape.Witness {p } [Fact p.Prime] {q : ℝ} (hq : 1 < q) (w z : PadicAlgCl p) (g : ℝ)  :=
  corr w z ≤ wild p * log p ∧
    ∃ F ,
      F.FitsLocal (row w z) ∧
      Credible F (penalty F) q hq (g * log p - 2 * corr w z) ∧
      (0 < F.w → F.cross (row w z) ≠ 0) ∧
      (p ≠ 2 → ‖z ^ 2 - 1‖ = 1 → ‖z ^ 2 + 1‖ = 1 →
        g = 0 ∧ F.Null)

def LocalBridge  :=
  ∀ (p : Nat.Primes) q (hq : 1 < q) w z t d,
    Root w → z ^ 2 = t → t ≠ 1 → t ≠ -1 → Local p q t d → Witness hq w z d
end

open Real Spectral MeasureTheory Set
variable {q : ℝ}
/-- Use logarithmic frequency `t = log u`. -/
theorem psi_freq (F : Flag) hq :
    F.psi (freq q hq) = ∫ t in -log q..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) <| F.d * exp (-t)) := by
  rw [Flag.psi, setIntegral_map (by exact measurableSet_Ico)
    (by fun_prop) <| by fun_prop, (by
    ext t
    change q⁻¹ ≤ exp t ∧ exp t < 1 ↔ -log q ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log q), ← exp_lt_exp (x := t),
      exp_neg, exp_log <| zero_lt_one.trans hq, exp_zero] : exp ⁻¹' freq .. = Set.Ico _ 0),
        integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le <| by linarith [log_pos hq]]
  simp only [div_eq_mul_inv, exp_neg]

theorem integral_exp_neg x a b :
    ∫ t in a..b, x * exp (-t) = x * (exp (-a) - exp (-b)) := by
  simp

/-- Oriented integral comparison: `g` minorizes `f` up to the crossing,
majorizes it afterwards. -/
theorem up_to_crossing a b (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    ∫ t in a..b, g t ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  apply intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..) <| hf.intervalIntegrable ..
  grind
  rw [intervalIntegral.integral_symm .., intervalIntegral.integral_symm b a, neg_le_neg_iff]
  apply intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..) <| hg.intervalIntegrable ..
  grind

theorem integral_min a {x w } (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w
  grind [neg_sub, exp_sub, exp_log, mul_div_cancel₀]
  let f := fun t ↦ min w <| x * exp (-t)
  have hf : Continuous f
  fun_prop
  have h₁ := up_to_crossing a b f _ hf continuous_const
    (fun _ ht ↦ le_min le_rfl <| hcross.ge.trans <| by gcongr) <| by grind
  have h₂ := up_to_crossing 0 b _ f (by fun_prop) hf
    (by grind)
    fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp _).trans hcross.le) le_rfl
  simp at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero] at h₂
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable ..) (hf.intervalIntegrable 0 b)

theorem Credible.zero {F } hq σ (hw : F.w = 0) (hd : F.d ≤ 0)
    {g } (hg : g ≤ F.d) : Credible F σ q hq g := by
  have hc := F.c_nonneg
  constructor
  rw [psi_freq, hw, zero_mul, sub_zero]
  have h t : min 0 (min (2 * F.c * exp (-t) - 0) <| F.d * exp (-t)) = F.d * exp (-t)
  have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos <| -t).le
  rw [sub_zero, min_eq_right <| hn.trans <| by positivity, min_eq_right hn]
  simp_rw [h]
  rw [integral_exp_neg, neg_neg, exp_log <| zero_lt_one.trans hq, neg_zero, exp_zero, mul_comm F.d]
  apply mul_le_mul_of_nonneg_left hg
  linarith
  grind
  rw [hw]
  positivity
  simpa [hw] using mul_nonpos_of_nonneg_of_nonpos (by linarith) <| hg.trans hd

theorem psi_split (F : Flag) hq :
    F.psi (freq q hq) = ((∫ t in -log q..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log q..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log q * F.w := by
  have hi x : IntervalIntegrable (fun t ↦ min F.w <| x * exp (-t)) volume (-log q) 0
  apply Continuous.intervalIntegrable
  fun_prop
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) <| hi _,
    show log q * F.w = ∫ _t in -log q..0, F.w by simp,
    ← intervalIntegral.integral_sub (by simp_all) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  have h := mul_le_mul_of_nonneg_right F.d_le (exp_pos <| -t).le
  grind

def chosenW (q σ c d : ℝ)  := exp (-σ / 2) * sqrt q * sqrt (d * (2*c-d))
theorem chosenW_nonneg q σ c d : 0 ≤ chosenW q σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F } hq {σ } (hσ : 0 ≤ σ)
    (hw : F.w = chosenW q σ F.c F.d) (hd : 0 ≤ F.d) {g } (hg : g ≤ Shape.score q σ F.c F.d) :
    Credible F σ q hq g := by
  change g ≤ 2 * (chosenW .. - F.c) / (q - 1) at hg
  rw [← hw, le_div_iff₀' <| sub_pos.mpr hq] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  have hw' : F.w = 0
  simp [hw, chosenW, ← hd]
  apply Credible.zero hq σ hw' hd.ge
  nlinarith
  have hd' : 0 < 2 * F.c - F.d
  linarith [F.d_le]
  have hw' : 0 < F.w
  rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt q * exp (-σ / 2) * F.c
  rw [hw, chosenW, mul_comm <| sqrt q]
  gcongr
  rw [Real.sqrt_le_left hc]
  nlinarith [sq_nonneg <| F.c - F.d]
  constructor
  apply hg.trans
  rw [psi_split]
  linear_combination integral_min _ hd hw' + integral_min _ hd' hw' + 2 * F.w * (by
    rw [hw, chosenW, log_mul (by positivity) <| by positivity,
      log_mul (by positivity) <| by positivity, log_exp, log_sqrt (zero_lt_one.trans hq).le,
      log_sqrt <| by positivity, log_mul hd.ne' hd'.ne'] : log F.w = -σ / 2 + log q / 2 + (log F.d +
        log (2 * F.c - F.d)) / 2)
  grind
  assumption
  have hlow : 1 / sqrt q * F.w ≤ F.c
  rw [one_div, inv_mul_le_iff₀ <| by positivity]
  exact hupper.trans <| mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    <| exp_le_one_iff.mpr <| by linarith) hc
  grind
end OAI.NumberTheory.Beal.Cyclic
