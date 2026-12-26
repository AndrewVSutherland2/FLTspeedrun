module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.Polar
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

open Real MeasureTheory Profile OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

theorem Angle.mem_leaf_of_double (a : Angle) {D : Band} {r : ℝ} (h : 2*r ∈ D) : r ∈ a.leaf D := by
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' zero_lt_two, lt_div_iff₀' zero_lt_two,
    sub_mul, add_mul, one_mul, one_mul]
  exact ⟨(sub_le_self _ (mul_pos a.pos D.pos).le).trans h.1,
    h.2.trans_le (le_add_of_nonneg_right (mul_pos a.pos D.hi_pos).le)⟩

namespace Echo

/-- Common marker depth required for resonance. -/
def depth (D : Band) (p : Nat.Primes) : ℝ := 2 / D.lo * (log p.val / p.val)

/-- Profile saved for a matched old marker on band E, from a
current marker on band κ D. -/
def profile (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 2*r ∈ E ∧ 2*r/(κ*p.val) ∈ D then κ * log p.val / r else 0

/-- Amount saved. -/
def amount (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) : ℝ := ∫ r, profile D κ E p r ∂logHaar

theorem p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
theorem logp_pos (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)

section
variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)

theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (logp_pos p) (p_pos p))

theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right (div_pos zero_lt_two D.pos).le ((div_le_one (p_pos p)).mpr
    ((log_le_sub_one_of_pos (p_pos p)).trans (sub_le_self _ zero_le_one)))

include hk

theorem profile_nonneg (r : ℝ) : 0 ≤ profile D κ E p r := by
  unfold profile
  split <;> [rename_i h; exact le_rfl]
  exact (div_pos (mul_pos hk (logp_pos p)) (pos_of_mul_pos_right (E.mem_pos h.1) zero_lt_two.le)).le

theorem le_depth (r : ℝ) : profile D κ E p r ≤ depth D p := by
  unfold profile
  split <;> [rename_i h; exact (depth_pos D p).le]
  have hp := p_pos p
  have hr : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) zero_lt_two.le
  rw [depth, div_mul_div_comm, div_le_div_iff₀ hr (mul_pos D.pos hp)]
  have he := (le_div_iff₀ (mul_pos hk hp)).mp h.2.1
  rw [mul_comm κ, mul_assoc, ← mul_assoc κ, mul_comm κ D.lo, mul_assoc D.lo,
    mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (logp_pos p).le

theorem le_old (a : Angle) (r : ℝ) : profile D κ E p r ≤ (a.leaf E).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf E
  · simpa [Band.up_of_mem _ _ _ h] using le_max_of_le_right (le_depth D hk E p r)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right (fun he => h (a.mem_leaf_of_double he.1))]

theorem le_new (a : Angle) (r : ℝ) :
    profile D κ E p (p.val * r) ≤ (a.leaf (D.scale κ hk)).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf (D.scale κ hk)
  · simpa [Band.up_of_mem _ _ _ h] using le_max_of_le_right (le_depth D hk E p _)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
    intro he
    have := p_pos p
    apply h ∘ a.mem_leaf_of_double
    rw [Band.mem_scale, ← mul_div_mul_right _ _ this.ne', mul_assoc, mul_comm r]
    exact he.2

theorem low {r : ℝ} (hr : 0 < r) : r * profile D κ E p r ≤ κ * log p.val := by
  rw [profile, mul_ite, mul_div_cancel₀ _ hr.ne', mul_zero]
  split <;> [exact le_rfl; exact (mul_pos hk (logp_pos p)).le]

theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

private theorem rescale (u : ℝ) :
    profile D κ E p (κ*p.val/2*u) =
      if p.val*(κ*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  -- Double the rescaled argument before testing band membership.
  rw [profile, ← mul_assoc 2, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel_left₀ _ (mul_pos hk (p_pos p)).ne',
    mul_assoc κ (p.val : ℝ) u, mul_left_comm κ]
  congr 1
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_assoc κ, mul_assoc κ,
    mul_div_mul_left _ _ hk.ne', div_mul_eq_div_div, div_eq_mul_inv _ u, div_eq_mul_inv,
    div_eq_mul_inv]
  grobner

/-- Collect echoes over rational primes by testing each frequency. -/
theorem sum_amount (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ p ∈ s.filter (fun p => p.val*(κ*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ p ∈ s, amount D κ E p := by
  let f (p : Nat.Primes) (u : ℝ) := profile D κ E p (κ*p.val/2*u)
  have hc (p : Nat.Primes) : 0 < κ*p.val/2 := div_pos (mul_pos hk (p_pos p)) zero_lt_two
  have hi (p : Nat.Primes) (_ : p ∈ s) : Integrable (f p) logHaar :=
    (logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (window D hk E p).logIntegrable)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ s, f p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _)) (integrable_finsetSum s hi) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, f,
          rescale D hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun p _ => profile_nonneg D hk E p _
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun p _ => logHaar_integral_mul (hc p) (profile D κ E p)

end

/-- Primes in a half-open range, logarithmic units. -/
def primes (u w : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes w).filter (fun p => u ≤ log p.val ∧ log p.val < w)

theorem mem_primes {u w : ℝ} {p : Nat.Primes} : p ∈ primes u w ↔ u ≤ log p.val ∧ log p.val < w := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  exact ⟨And.right, fun h => ⟨h.2.le,h⟩⟩

/-- Uniform availability of a PNT estimate above u. -/
def Clear (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - (y-x)| ≤ ε

theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he

variable {u w ε : ℝ} (D : Band)

theorem Clear.sum_depth (h : Clear u ε) (hle : u ≤ w) :
    ∑ p ∈ primes u w, depth D p ≤ (2 / D.lo) * (w-u+ε) := by
  simp only [depth, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two D.pos).le
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h u w le_rfl hle))

private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem Clear.sum_amount (h : Clear u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi) (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len - ε) * (2 * D.width) ≤ ∑ p ∈ primes u w, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; exact sub_sub_sub_cancel_right ..
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by
    unfold x
    rw [← sub_sub]
    exact hlo.trans (sub_le_sub_left (log_le_log ht0 ht.2.le) _)
  have hy : y ≤ w := by
    rw [add_comm, ← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at hhi
    unfold y
    rw [← sub_sub]
    exact (sub_le_sub_left (log_le_log D.pos ht.1) _).trans hhi
  rw [show ((primes u w).filter (fun p => p.val * (κ*t) ∈ E)) = primes x y by
    ext p
    rw [Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨And.right, fun H => ⟨⟨hx.trans H.1, H.2.trans_le hy⟩,H⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  exact sub_le_comm.mp (le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy))

end Echo

namespace Calibration.State

open Spectral
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Echo savings target at a prime, system normalization.
Each old slot saves its resonance amount on exactly one chosen packet
letter, on each of its two leaves. -/
def rebate (p : Nat.Primes) : ℝ := 2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : Echo.Clear u ε) (hlo : u ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ w) :
    4 * s.band.width * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.band.len - ε) * (2 * s.band.width)
  rw [show 4 * s.band.width * (s.band.len - ε) * S.h = 2 * (S.h * m) by dsimp [m]; grobner]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  rw [show m = (z.1.band.len - ε) * (2 * s.band.width) by rw [hl]]
  refine hc.sum_amount _ S.κ_pos _ (hlo.trans (sub_le_sub_right ha _)) ?_
  rw [hl]
  exact (add_le_add (sub_le_sub hb le_rfl) le_rfl).trans hhi

end Calibration.State

end OAI.NumberTheory.Beal
