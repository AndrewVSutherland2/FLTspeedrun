-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Desmooth

/-! # Prime number theorem estimates for Beal (partial summation and completion)

`OAI.NumberTheory.Beal.PrimeEstimate.result` supplies the estimates of
    `OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm`. We prove PNT for
rational primes, with classical de la Vallée Poussin error, by a variant of
the classical method.

Roadmap (`OAI/NumberTheory/Beal/PrimeEstimate`):
* `Laplace`, `Right`: zeta function machinery/bounds, especially the transform
  of `error x` (ψ error at exp x).
* `Disk`, `Strip`: local log derivative bounds by induction, and the zero-free
  strip.
* `Inversion`, `Contour`: bound `smooth` (primitive of error) via Fourier
  inversion and contour shift applied directly to the error. The transform is
  regular in particular at 1 as the error subtracts the expected main term.
  Choose the strip with log-height on the scale of √x, controlling both the
  tail and the shifted contour contributions.
* `Desmooth`: deduce bounds for ψ, then for θ (sum of log p).
* This file: deduce estimates on sums of (log p)/p over intervals (simplifying
  later approximations), and existence of primes in short intervals.
-/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace OAI.NumberTheory.Beal.PrimeEstimate
abbrev P := Nat.Primes
def lp (p : P) := log p.val
def wt p := lp p / p.val
lemma pp (p : P) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
lemma lp_pos p : 0 < lp p := by
  apply log_pos
  exact_mod_cast p.property.one_lt
lemma wt_nonneg p : 0 ≤ wt p := div_nonneg (lp_pos p).le (pp p).le
def e t := th t * exp (-t) - 1
lemma e_ii a b : IntervalIntegrable e volume a b :=
  (th_mono.intervalIntegrable.mul_continuousOn
    continuous_id'.neg.rexp.continuousOn).sub intervalIntegrable_const

/-- Integrate the finite step function directly. Each prime contributes
the integral of exp(-t) from its logarithm to x. -/
lemma cum {x } (hx : 0 ≤ x) : ∑ p ∈ primes x, wt p = x + 1 + e x + ∫ t in 0..x, e t := by
  let f p := (Ici <| lp p).indicator fun t => lp p * exp (-t)
  have eq t (ht : t ∈ Ioc 0 x) : th t * exp (-t) = ∑ p ∈ primes x, f p t
  have he : primes t = (primes x).filter fun p => lp p ≤ t
  ext 
  rw [Finset.mem_filter, mem_primes, mem_primes]
  use fun h => ⟨h.trans ht.2, h⟩, And.right
  rw [th, he, Finset.sum_mul, Finset.sum_filter]
  rfl
  have int p (_ : p ∈ primes x) : IntegrableOn (f p) _ :=
    ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
      measurableSet_Ici
  unfold e
  rw [intervalIntegral.integral_sub (f := fun t => th t * exp (-t))
    (th_mono.intervalIntegrable.mul_continuousOn continuous_id'.neg.rexp.continuousOn)
    intervalIntegrable_const, (by
    rw [intervalIntegral.integral_of_le hx, setIntegral_congr_fun measurableSet_Ioc eq,
      integral_finsetSum _ int, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hl : lp p ≤ x := mem_primes.mp hp
    rw [setIntegral_indicator measurableSet_Ici, (by
      grind [lp_pos] : Ioc 0 x ∩ Ici _ = Icc (lp p) x), integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_comp_neg, integral_exp, exp_neg _, lp, exp_log <| pp p]
    unfold wt lp
    ring : ∫ t in 0..x, th t * exp _ = ∑ p ∈ primes x, wt p - th x * exp _),
      intervalIntegral.integral_const]
  ring

def δ d t := exp <| -d * √t
def major d t := δ d t * (d / (4 * √t))
lemma delta_cont d : Continuous <| δ d := by unfold δ; fun_prop
lemma majorant :
    ∃ d, 0 < d ∧ ∀ᶠ t in atTop,
      0 < t ∧ |e t| ≤ major d t ∧ |e t| ≤ δ d t / 2 := by
  obtain ⟨c,hc,h⟩ := pnt
  let d := c/2
  have hd : 0 < d
  positivity
  use d, hd
  filter_upwards [h, tendsto_sqrt_atTop.eventually <| eventually_ge_atTop d,
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      <| (tendsto_exp_mul_div_rpow_atTop 1 d hd).eventually <| eventually_ge_atTop <| 4/d]
    with t he ht ht₀ hb
  simp at hb
  have hm : |e t| ≤ major .. := (by
    rw [← mul_le_mul_iff_left₀ <| exp_pos t, δ, ← exp_sub, ← exp_add,
      show -d * √t - d * √t + t = t - c * √t by ring, ← abs_of_pos <| exp_pos t, ← abs_mul, e,
        sub_mul, one_mul, mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, mul_one]
    assumption : |e t| ≤ δ .. / exp _).trans <| by
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    field_simp at hb ⊢
    linarith
  use ht₀, hm, hm.trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ <| by positivity]
  linarith

def interval x y := primes y \ primes x
lemma interval_mem {x y } {p : P} : p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl

lemma mertens_interval :
    ∃ d, 0 < d ∧ ∃ a, ∀ x y , a ≤ x → x ≤ y →
      |(∑ p ∈ interval x y, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,h⟩ := majorant
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  use d, hd, a
  intro x y hx hy
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y <| hx.trans hy).2.2
  have hi' : IntervalIntegrable (major d) volume x y
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  unfold major δ
  fun_prop (disch := grind)
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e)
    (Eventually.of_forall fun t ht => (ha t <| hx.trans ht.1.le).2.1) hi'
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi'
    (f := fun t => -(δ d t / 2))] at hi
  rw [interval, Finset.sum_sdiff_eq_sub fun _ hp => mem_primes.mpr <| (mem_primes.mp hp).trans hy,
    cum hx₀.le, cum <| hx₀.le.trans hy, abs_le]
  have := intervalIntegral.integral_add_adjacent_intervals (e_ii 0 x) <| e_ii x y
  rw [abs_le] at hx' hy' hi
  constructor <;> linarith
  rw [uIcc_of_le hy]
  intro t ht
  convert! (((hasDerivAt_sqrt (hx₀.trans_le ht.1).ne').const_mul _).exp.div_const 2).neg using 1
  unfold major δ
  ring

lemma wt_mono {s t } (h : s ⊆ t) : ∑ p ∈ s, wt p ≤ ∑ p ∈ t, wt p :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => wt_nonneg p
lemma mertens :
    ∃ d, 0 < d ∧ ∀ᶠ x  in atTop, ∀ y , x ≤ y → ∀ s ,
      (∀ p, x < lp p → lp p < y → p ∈ s) →
      (∀ p ∈ s, x ≤ lp p ∧ lp p ≤ y) →
      |(∑ p ∈ s, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,a,h⟩ := mertens_interval
  use d, hd
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  refine abs_le.mpr ⟨?_, ?_⟩
  rcases hy.eq_or_lt with rfl|hy
  simp
  exact (neg_nonpos.mpr (exp_pos _).le).trans <| Finset.sum_nonneg fun p _ => wt_nonneg p
  have hc : Continuous fun t => ∑ p ∈ s, wt p - (t-x)
  fun_prop
  apply ge_of_tendsto <| hc.continuousWithinAt (s := Iio y) 
  filter_upwards [Ioo_mem_nhdsLT hy] with t ht
  refine (abs_le.mp <| h x t hx.le ht.1.le).1.trans <| sub_le_sub (wt_mono fun p hp =>
    h₁ p (interval_mem.mp hp).2 <| (interval_mem.mp hp).1.trans_lt ht.2) le_rfl
  apply le_of_tendsto_of_tendsto ((by fun_prop : Continuous _).continuousWithinAt (s := Iio x) (x :=
    x))
    (delta_cont d).continuousWithinAt
  filter_upwards [Ioo_mem_nhdsLT hx] with t ht
  exact (sub_le_sub (wt_mono fun p hp =>
    interval_mem.mpr ⟨(h₂ p hp).2,ht.2.trans_le (h₂ p hp).1⟩) le_rfl).trans
      (abs_le.mp <| h t y ht.1.le <| ht.2.le.trans hy).2

/-- Prime number theorem estimates used for Beal. -/
theorem result : Result := by
  use pnt, mertens
  obtain ⟨d,hd,h⟩ := mertens
  use d/2
  constructor
  positivity
  filter_upwards [h,eventually_gt_atTop 0] with x h hx
  let y := x + δ (d/2) x
  by_contra! hn
  have he := (abs_le.mp <| h y (le_add_of_nonneg_right (exp_pos _).le) ∅
  (fun p hp hq => (hq.not_ge <| hn p hp).elim) <| by simp).1
  simp [y, δ] at he
  nlinarith [sqrt_pos.2 hx]
end OAI.NumberTheory.Beal.PrimeEstimate
