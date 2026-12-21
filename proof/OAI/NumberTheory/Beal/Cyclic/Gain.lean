module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Spectral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

/-- Valuation of the row determinant, equal to the loss in extracting square roots. -/
def wild (p : ℕ) : ℝ := if p = 2 then 1 else 0

/-- Value of content of a flag row (cyclic matrix at flag root). -/
def vf (p : ℕ) (short : Bool) : ℝ :=
  if short then wild p else wild p / 2

/-- Depth in flag coordinates. -/
def depth (p : ℕ) (short : Bool) (m : ℝ) : ℝ := m - 2 * vf p short

/-- Active sign: short flags near +1. -/
def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def score (σ c d : ℝ) : ℝ := 2 * (exp (-σ / 2) * sqrt 2 * sqrt (d * (2*c - d)) - c)

/-- Local estimates available in cyclic height inequality. -/
inductive Local (p : Nat.Primes) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hg : gain = -wild p.val)
      (hd : gain ≤ |m|/2 - D)
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JExact (x - ε short) m (m - 1)) (hm : wild p.val < m - wild p.val)
      (hc : c ≤ depth p.val short m) (hd : d ≤ depth p.val short m - 1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
      (hg : gain ≤ 2 * vf p.val short + score (weightLog short) c d)

theorem score_scale (σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score σ (t*c) (t*d) = t * score σ c d := by
  unfold score
  rw [mul_left_comm 2 t, ← mul_sub, mul_mul_mul_comm t d, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, mul_left_comm _ t,
    ← mul_sub, mul_left_comm 2 t]

theorem score_scale_one (σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score σ t (t*d) = t * score σ 1 d := by simpa using score_scale σ 1 d ht

end OAI.NumberTheory.Beal.Cyclic.Shape

namespace OAI.NumberTheory.Beal.Cyclic

section

open Real Spectral Shape

def freq : Band where
  lo := 2⁻¹
  hi := 1
  pos := by norm_num
  lt := by norm_num

/-- A guaranteed contribution at a flag. The other inequalities on
`F.w` and `g` are to handle instability. -/
structure Credible (F : Flag) (σ g : ℝ) : Prop where
  gain : g ≤ F.psi freq - F.w * σ
  nonneg (h : 0 < F.w) : 0 ≤ σ
  bound_w : F.w ≤ sqrt 2 * exp (-σ / 2) * F.c
  bound_g : g ≤ 2 * (1 - 1 / sqrt 2) * F.w

def Shape.penalty (F : Flag) : ℝ := log ((F.α 0 : ℝ)^2 + (F.α 1 : ℝ)^2) / 2

/-- Height correction at a finite place. -/
def Shape.corr {p : ℕ} [Fact p.Prime] (w z : PadicAlgCl p) : ℝ :=
  log (max 1 ‖z‖) - log (max ‖row w z 0‖ ‖row w z 1‖)

def Shape.Witness {p : ℕ} [Fact p.Prime] (w z : PadicAlgCl p) (g : ℝ) : Prop :=
  corr w z ≤ wild p * log p ∧
    ∃ F : Flag,
      F.FitsLocal (row w z) ∧
      Credible F (penalty F) (g * log p - 2 * corr w z) ∧
      (0 < F.w → F.cross (row w z) ≠ 0) ∧
      (p ≠ 2 → ‖z ^ 2 - 1‖ = 1 → ‖z ^ 2 + 1‖ = 1 →
        g = 0 ∧ F.Null)

def LocalBridge : Prop :=
  ∀ (p : Nat.Primes) (w z t : PadicAlgCl p.val) (d : ℝ),
    Root w → z ^ 2 = t → t ≠ 1 → t ≠ -1 → Local p t d → Witness w z d

end

open Real Spectral MeasureTheory Set

/-- Use logarithmic frequency `t = log u`. -/
theorem psi_freq (F : Flag) :
    F.psi freq = ∫ t in -log 2..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' freq = Set.Ico (-log 2) 0 := by
    ext t
    change (2⁻¹ ≤ exp t ∧ exp t < 1) ↔ -log 2 ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log 2), ← exp_lt_exp (x := t),
      exp_neg, exp_log (by norm_num), exp_zero]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (neg_nonpos.mpr (log_pos one_lt_two).le)]
  simp only [div_eq_mul_inv, exp_neg]

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

/-- Oriented integral comparison: `g` minorizes `f` up to the crossing,
majorizes it afterwards. -/
private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  -- Moving the second integral to the other side gives the missing interval.
  rw [add_sub_assoc, ← sub_neg_eq_add, neg_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)] at h₁
  exact (sub_le_sub h₁ h₂).trans_eq (add_sub_cancel_right _ _)

theorem Credible.zero {F : Flag} (σ : ℝ) (hw : F.w = 0) (hd : F.d ≤ 0)
    {g : ℝ} (hg : g ≤ F.d) : Credible F σ g := by
  have hc := F.c_nonneg
  constructor
  · rw [psi_freq, hw, zero_mul, sub_zero]
    have h (t : ℝ) : min 0 (min (2 * F.c * exp (-t) - 0) (F.d * exp (-t))) = F.d * exp (-t) := by
      have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos (-t)).le
      rw [sub_zero, min_eq_right (hn.trans (by positivity)), min_eq_right hn]
    simp_rw [h]
    rw [integral_exp_neg, neg_neg, exp_log zero_lt_two, neg_zero, exp_zero]
    linarith_grobner only [hg]
  · exact fun h ↦ False.elim (h.ne hw.symm)
  · rw [hw]
    positivity
  · rw [hw, mul_zero]
    exact hg.trans hd

-- The two cutoffs are ordered, so the minimum is a sum of two one-sided terms.
private lemma min_split (w x y : ℝ) (h : x ≤ y - x) :
    min w (min (y - w) x) = min w x + min w (y - x) - w := by
  rcases le_total w x with hw | hw
  · have hy := h.trans (sub_le_sub_left hw y)
    rw [min_eq_left (le_min (hw.trans hy) hw), min_eq_left hw,
      min_eq_left (hw.trans h), add_sub_cancel_right]
  · rw [min_left_comm, min_eq_right hw, ← min_add_add_left,
      ← min_sub_sub_right, add_sub_cancel_right, add_sub_cancel, min_comm]

private theorem psi_split (F : Flag) :
    F.psi freq = ((∫ t in -log 2..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log 2..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log 2 * F.w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t ↦ min F.w (x * exp (-t))) volume (-log 2) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) (hi _),
    show log 2 * F.w = ∫ _t in -log 2..0, F.w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [sub_mul]
  apply min_split
  rw [le_sub_iff_add_le, ← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right F.d_le (exp_pos _).le) zero_le_two

def chosenW (σ c d : ℝ) : ℝ := exp (-σ / 2) * sqrt 2 * sqrt (d * (2*c-d))

theorem chosenW_nonneg (σ c d : ℝ) : 0 ≤ chosenW σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F : Flag} {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : F.w = chosenW σ F.c F.d) (hd : 0 ≤ F.d) {g : ℝ} (hg : g ≤ Shape.score σ F.c F.d) :
    Credible F σ g := by
  change g ≤ 2 * (chosenW σ F.c F.d - F.c) at hg
  rw [← hw] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hw' : F.w = 0 := by simp [hw, chosenW, ← hd]
    refine Credible.zero σ hw' hd.ge ?_
    rw [← hd]
    rw [hw'] at hg
    exact hg.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr hc))
  have hd' : 0 < 2 * F.c - F.d := by
    rw [two_mul, add_sub_assoc]
    exact add_pos_of_pos_of_nonneg (hd.trans_le F.d_le) (sub_nonneg.mpr F.d_le)
  have hw' : 0 < F.w := by rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt 2 * exp (-σ / 2) * F.c := by
    rw [hw, chosenW, mul_comm (sqrt 2)]
    gcongr
    rw [Real.sqrt_le_left hc]
    linear_combination (norm := grind only) sq_nonneg (F.c - F.d)
  constructor
  · apply hg.trans
    have hlog : log F.w = -σ / 2 + log 2 / 2 + (log F.d + log (2 * F.c - F.d)) / 2 := by
      rw [hw, chosenW, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp, log_sqrt zero_le_two,
        log_sqrt (by positivity), log_mul hd.ne' hd'.ne']
    rw [psi_split]
    linear_combination (norm := grind only)
      integral_min (-log 2) hd hw' + integral_min (-log 2) hd' hw' + 2 * F.w * hlog
  · exact fun _ ↦ hσ
  · exact hupper
  · apply hg.trans
    have hlow : (1 / sqrt 2) * F.w ≤ F.c := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have hs := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) zero_le_two)
      exact hupper.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hs) hc)
    rw [mul_assoc, sub_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hlow _) zero_le_two

end OAI.NumberTheory.Beal.Cyclic
