module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic
import OAI.Arithmetic

/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Asymptotics

namespace OAI.NumberTheory.Beal.PrimeEstimate

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ x : ℝ in Ioi 0, (f x : ℂ) * exp (-s*x)

structure Growth (f : ℝ → ℝ) (a C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a*x)

variable {f g : ℝ → ℝ} {a C D : ℝ} {s : ℂ}

lemma Growth.nonneg (h : Growth f a C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h.bound 0 le_rfl)

lemma Growth.bound_mul (h : Growth f a C) (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖(f x : ℂ) * exp (-s*x)‖ ≤ C * Real.exp ((a-s.re)*x) := by
  rw [norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,norm_real,
    Real.norm_eq_abs,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (by positivity)

lemma Growth.integrable (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x : ℝ => (f x : ℂ) * exp (-s*x)) (volume.restrict (Ioi 0)) := by
  have hm := h.meas
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)

lemma Growth.norm_lap (h : Growth f a C) (hs : a < s.re) : ‖lap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr hs), mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]

lemma Growth.hasDeriv (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x : ℝ => (f x : ℂ) * exp (-s*x) * (-(x : ℂ))) (volume.restrict (Ioi 0)) ∧
      HasDerivAt (lap f) (∫ x : ℝ in Ioi 0, (f x : ℂ) * exp (-s*x) * (-(x : ℂ))) s := by
  have hm := h.meas
  obtain ⟨b,hab,hb⟩ := exists_between hs
  have hn : {z : ℂ | b < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hb
  -- Differentiating inserts x, which is absorbed by half of the exponential decay.
  have hc : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  have hi : IntegrableOn (fun x : ℝ => x * Real.exp ((a-b)*x)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).integrable.const_mul
      ((b-a)/2)⁻¹).mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)
    change 0 < x at hx
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, le_div_iff₀ hc, mul_right_comm,
      show (a-b)*x = -((b-a)/2)*x - x*((b-a)/2) by ring, Real.exp_sub, mul_div_left_comm]
    refine mul_le_of_le_one_right (Real.exp_pos _).le
      (div_le_one_of_le₀ ?_ (Real.exp_pos _).le)
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => (f x : ℂ) * exp (-z*x)) hn
    (Eventually.of_forall fun _ => ?_) (h.integrable hs)
    (F' := fun z x => (f x : ℂ) * exp (-z*x) * (-(x : ℂ))) ?_ ?_
    (hi.integrable.const_mul C) ?_)
  · fun_prop
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    change 0 < x at hx
    change b < z.re at hz
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le, mul_comm _ x, mul_left_comm C]
    refine mul_le_mul_of_nonneg_left ((h.bound_mul z x hx.le).trans ?_) hx.le
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_left hz.le _) hx.le)) h.nonneg
  · refine Eventually.of_forall fun x z _ => ?_
    simpa [← mul_assoc] using (((hasDerivAt_id' z).neg.mul_const (x : ℂ)).cexp.const_mul (f x : ℂ))

lemma Growth.differentiable (h : Growth f a C) (hs : a < s.re) : DifferentiableAt ℂ (lap f) s :=
  (h.hasDeriv hs).2.differentiableAt

lemma Growth.sub (hf : Growth f a C) (hg : Growth g a D) : Growth (fun x => f x - g x) a (C+D) :=
  ⟨hf.meas.sub hg.meas, fun x hx => by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))⟩

lemma growth_exp (ha : 1 ≤ a) : Growth Real.exp a 1 :=
  ⟨Real.measurable_exp, fun x hx => by
    rw [abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.2 (le_mul_of_one_le_left hx ha)⟩

lemma lap_sub_exp (hf : Growth f a C) (ha : a < s.re) (hs : 1 < s.re) :
    lap (fun x => f x - Real.exp x) s = lap f s - 1/(s-1) := by
  have he : lap Real.exp s = 1/(s-1) := by
    have he (x : ℝ) : (Real.exp x : ℂ) * exp (-s * x) = exp ((1-s)*x) := by
      rw [ofReal_exp, ← exp_add]
      congr 1
      grobner
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs), ← neg_sub s 1]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  rw [← he]
  simpa [lap, ofReal_sub, sub_mul] using integral_sub (hf.integrable ha)
    ((growth_exp le_rfl).integrable hs)

/-- Sum over the jumps of a counting function `f` under the integral. -/
lemma hasSum_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) {k : ℝ → ℂ}
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hk : Measurable k)
    (hi : IntegrableOn (fun x => (f x : ℂ) * k x) (Ioi 0)) :
    HasSum (fun n : ℕ => if n = 0 then 0 else (c n : ℂ) * ∫ x in Ioi (Real.log n), k x)
      (∫ x in Ioi 0, (f x : ℂ) * k x) := by
  let d (n : ℕ) (x : ℝ) : ℝ := if n = 0 then 0 else (Ici (Real.log n)).indicator (fun _ => c n) x
  have hd (n x) : 0 ≤ d n x := by
    unfold d; split
    · rfl
    · exact indicator_nonneg (fun _ _ => hc n) x
  have hm (n) : Measurable (d n) := by
    unfold d; split
    · fun_prop
    · exact measurable_const.indicator measurableSet_Ici
  have hs (x) : HasSum (d · x) (f x) := by
    have (n : ℕ) (h : 1 ≤ n) : n ≤ ⌊Real.exp x⌋₊ ↔ Real.log n ≤ x := by
      rw [Nat.le_floor_iff (Real.exp_pos x).le, Real.log_le_iff_le_exp (by exact_mod_cast h)]
    rw [he, Finset.sum_congr rfl fun n hn => ?_]
    · refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      unfold d; split
      · rfl
      · rename_i h0
        have h1 := Nat.one_le_iff_ne_zero.2 h0
        exact indicator_of_notMem (fun h => hn (Finset.mem_Icc.2 ⟨h1, (this n h1).2 h⟩)) _
    · have hn := Finset.mem_Icc.1 hn
      unfold d
      rw [ite_eq_right (Nat.one_le_iff_ne_zero.1 hn.1),
        indicator_of_mem (mem_Ici.2 ((this n hn.1).1 hn.2))]
  rw [← integral_Ici_eq_integral_Ioi]
  have hn (n x) : ‖(d n x : ℂ) * k x‖ = d n x * ‖k x‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hd n x)]
  have hf (x) : 0 ≤ f x := (hs x).nonneg fun n => hd n x
  refine (hasSum_integral_of_dominated_convergence (F := fun n x => (d n x : ℂ) * k x)
    (fun n x => d n x * ‖k x‖) (fun n => ((hm n).complex_ofReal.mul hk).aestronglyMeasurable)
    (fun n => .of_forall fun x => (hn n x).le)
    (.of_forall fun x => ((hs x).mul_right _).summable) ?_
    (.of_forall fun x => ((hasSum_ofReal.2 (hs x)).mul_right _))).congr_fun ?_
  · refine (((integrableOn_Ici_iff_integrableOn_Ioi).2 hi).norm).congr (.of_forall fun x => ?_)
    change ‖(f x : ℂ) * k x‖ = ∑' n, d n x * ‖k x‖
    rw [((hs x).mul_right _).tsum_eq, norm_mul, norm_real, Real.norm_of_nonneg (hf x)]
  · intro n
    unfold d
    split
    · simp
    · rename_i h0
      have h : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have h' : ∫ x in Ici 0, (Ici (Real.log n)).indicator (fun x => (c n : ℂ) * k x) x =
          ∫ x in Ici (Real.log n), (c n : ℂ) * k x := by
        rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ici.2 h)]
      rw [← integral_const_mul, ← integral_Ici_eq_integral_Ioi, ← h']
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ Ici (Real.log n)
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, ofReal_zero, zero_mul]

lemma term_exp (c : ℂ) {n : ℕ} (hn : n ≠ 0) : c / (n : ℂ) ^ s = c * exp (-s * Real.log n) := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), div_eq_mul_inv, ← exp_neg, natCast_log,
    mul_comm (Complex.log _), neg_mul]

/-- Partial sums of nonnegative coefficients give a Dirichlet series as a transform. -/
lemma lseries_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f a C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (ha : a < s.re) (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (c n : ℂ)) s (s * lap f s) := by
  have h0 : s ≠ 0 := by rintro rfl; exact absurd hs (by norm_num)
  refine ((hasSum_lap c hc he (by fun_prop) (hf.integrable ha)).mul_left s).congr_fun fun n => ?_
  rw [LSeries.term_def]
  split
  · rw [mul_zero]
  · rename_i hn
    rw [integral_exp_mul_complex_Ioi (by rw [neg_re]; linarith_grobner), term_exp _ hn]
    field_simp

/-- The derivative of the transform has the logarithms as additional factors. -/
lemma lseries_log (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f a C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (ha : a < s.re) (hs : 1 < s.re) :
    ∃ L, HasDerivAt (fun z => z * lap f z) (-L) s ∧
      LSeriesHasSum (fun n => (c n : ℂ) * Real.log n) s L := by
  obtain ⟨hi, hd⟩ := hf.hasDeriv ha
  have hx : Growth (fun x => x) 1 1 := ⟨measurable_id, fun x hx => by
    rw [abs_of_nonneg hx, one_mul, one_mul]; 
    exact (lt_add_one x).le.trans (Real.add_one_le_exp x)⟩
  let k (x : ℝ) : ℂ := s * (x * exp (-s*x)) - exp (-s*x)
  have e (x : ℝ) : (f x : ℂ) * k x =
      -s * ((f x : ℂ) * exp (-s*x) * (-(x : ℂ))) - (f x : ℂ) * exp (-s*x) := by grind only
  have hk := (hi.const_mul (-s)).sub (hf.integrable ha)
  have h := hasSum_lap c hc he (k := k) (by fun_prop) (by
    simp only [IntegrableOn, e]; exact hk)
  refine ⟨_, ?_, h.congr_fun fun n => ?_⟩
  · refine ((hasDerivAt_id' s).mul hd).congr_deriv ?_
    simp only [e]
    rw [integral_sub (hi.const_mul (-s)) (hf.integrable ha), integral_const_mul, lap]
    grind only
  rw [LSeries.term_def]
  split
  · rfl
  rename_i hn
  rw [term_exp _ hn, mul_assoc]
  congr 1
  have ht : Tendsto (fun x : ℝ => -((x : ℂ) * exp (-s*x))) atTop (nhds 0) := by
    rw [← neg_zero]
    refine (squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun x h => hx.bound_mul s x h) ?_).neg
    rw [← mul_zero (1 : ℝ)]
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by
      linarith_grobner))).const_mul 1
  have h0 : Ioi (Real.log n) ⊆ Ioi 0 := Ioi_subset_Ioi (Real.log_natCast_nonneg n)
  have h1 : Growth (fun _ => 1) 1 1 := ⟨measurable_const, fun x hx => by
    rw [abs_one, one_mul, one_mul]; exact Real.one_le_exp hx⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x : ℝ => -((x : ℂ) * exp (-s*x)))
    ?_ ?_ ht, zero_sub, neg_neg]
  · intro x _
    have := ((hasDerivAt_id' (x : ℂ)).const_mul (-s)).cexp
    refine ((hasDerivAt_id' (x : ℂ)).mul this).neg.comp_ofReal.congr_deriv ?_
    unfold k; grind only
  · refine IntegrableOn.mono_set (Integrable.sub ((hx.integrable hs).const_mul s) ?_) h0
    simpa only [ofReal_one, one_mul] using h1.integrable hs

end OAI.NumberTheory.Beal.PrimeEstimate
