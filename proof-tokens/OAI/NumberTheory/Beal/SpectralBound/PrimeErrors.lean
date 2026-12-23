import OAI.NumberTheory.Primes
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.Polar
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
noncomputable section
namespace OAI.NumberTheory.Beal
open Real MeasureTheory Profile OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
theorem Angle.mem_leaf_of_double (a : Angle) {D r } : 2*r ∈ D → r ∈ a.leaf D := by
  intro h
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  constructor <;> linarith [h.1, h.2, mul_pos a.pos D.pos, mul_pos a.pos D.hi_pos]

namespace Echo
/-- Common marker depth required for resonance. -/
def depth (D : Band) (p : Nat.Primes)  := 2 / D.lo * cap F log p.val p.val

section
variable (D : Band) (κ : ℝ) («E» : Band) (p : Nat.Primes)
/-- Profile saved for a matched old marker on band E, from a
current marker on band κ D. -/
def profile (r : ℝ)  :=
  if 2*r ∈ «E» ∧ 2*r/M κ p.val ∈ D then κ * log p.val / r else 0

/-- Amount saved. -/
def amount := ∫ r, profile D κ «E» p r ∂logHaar
end

section
variable (D) {κ : ℝ} (hk : OVal κ) («E» p)
theorem depth_pos : OVal depth D p :=
  mul_pos G div_pos zero_lt_two D.pos <| div_pos F prime_log_pos p <| prime_pos p
theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right X div_pos zero_lt_two D.pos le <| V div_le_one F prime_pos p mpr
    <| V log_le_sub_one_of_pos F prime_pos p trans <| by simp

include hk
theorem profile_nonneg r : Z profile D κ «E» p r := by
  unfold profile
  split <;> [rename_i h; exact le_rfl]
  exact X div_pos G mul_pos hk F prime_log_pos p G pos_of_mul_pos_right F E.mem_pos h.1
      zero_lt_two.le le

theorem le_depth r : profile D κ «E» p r ≤ depth D p := by
  unfold profile
  split <;> [rename_i h; exact depth_pos .. |>.le]
  have hp := prime_pos p
  rw [depth, div_mul_div_comm, div_le_div_iff₀ G pos_of_mul_pos_right F E.mem_pos h.1 zero_lt_two.le
    <| mul_pos D.pos hp]
  linear_combination log p.val * (le_div_iff₀ <| by positivity).mp h.2.1

section
variable (a : Angle)
theorem le_old r : profile D κ «E» p r ≤ V a.leaf «E» up 0 G depth D p r := by
  by_cases h : r ∈ a.leaf «E»
  simpa [Band.up_of_mem _ _ _ h] using le_max_of_le_right <| le_depth D hk ..
  rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right ν he h <| a.mem_leaf_of_double he.1]

theorem le_new r :
    profile D κ «E» p M p.val r ≤ V a.leaf G D.scale κ hk up 0 G depth D p r := by
  by_cases h : r ∈ a.leaf G D.scale κ hk
  simpa [Band.up_of_mem _ _ _ h] using le_max_of_le_right <| le_depth D hk ..
  rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
  intro
  have := prime_pos p
  apply h ∘ a.mem_leaf_of_double
  rw [Band.mem_scale]
  grind
end

theorem low {r } : OVal r → r * profile D κ «E» p r ≤ κ * log p.val := by
  intro hr
  rw [profile, mul_ite, mul_div_cancel₀ _ hr.ne', mul_zero]
  split <;> [exact le_rfl; exact by positivity]

theorem window : Window 0 <| profile D κ «E» p := by
  have he : IsBand {r  | 2*r ∈ «E»} := E.isBand.dilate zero_lt_two
  apply he.window _ _ (μ r _ profile_nonneg D hk ..) _ μ r _ le_depth D hk ..
  exact Measurable.ite w he.measurable.inter D.measurableSet.preimage (by fun_prop)
    F measurable_const.div measurable_id' measurable_const
  intro _ _ h
  apply ite_eq_right
  grind

theorem rescale «u» :
    profile D κ «E» p M cap M κ p.val  2  «u» =
      if p.val*M κ «u» ∈ «E» ∧ «u» ∈ D then log p.val / p.val * (2 * «u»⁻¹) else 0 := by
  rw [profile]
  grind

/-- Collect echoes over rational primes by testing each frequency. -/
theorem sum_amount s «B»
    (hs : Local «u» D «B» ≤ ∑ p ∈ s.filter ν p p.val*M κ «u» ∈ «E», log p.val / p.val) :
    «B» * M 2 D.width ≤ ∑ p ∈ s, amount D κ «E» p := by
  let f p «u» := profile D κ «E» p <| κ*p.val/2*«u»
  have hc (p : Nat.Primes)  := div_pos G mul_pos hk F prime_pos p zero_lt_two
  have hi p (_ : p ∈ s)  :=
    logHaar_integrable_mul F hc p _ |>.mpr
      <| by simpa   using window D hk «E» p |>.logIntegrable
  let localVal := T D F Set ℝ
  calc
    _ = ∫ «u», localVal.indicator .. ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ «u», ∑ p ∈ s, f p «u» ∂logHaar := by
      apply integral_mono <| integrable_indicator_iff D.measurableSet |>.mpr
        <| D.integrable_inv.const_mul _ |>.const_mul _
      fun_prop
      intro «u»
      by_cases hu : «u» ∈ localVal
      rw [Set.indicator_of_mem hu]
      have := D.mem_pos hu
      apply (mul_le_mul_of_nonneg_right G hs «u» hu <| by positivity).trans_eq
      simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, f,
        rescale D hk, show «u» ∈ D from hu, and_true]
      grind [Set.indicator_of_notMem, Finset.sum_nonneg, profile_nonneg]
    _ = _ := integral_finsetSum s hi ▸ Finset.sum_congr rfl μ p _ logHaar_integral_mul F hc p _
end

/-- Primes in a half-open range, logarithmic units. -/
def primes («u» «w» : ℝ)  :=
  PrimeEstimate.primes «w» |>.filter ν p «u» ≤ log p.val ∧ log p.val < «w»
theorem mem_primes {«u» «w» p } : p ∈ primes «u» «w» ↔ «u» ≤ log p.val ∧ log p.val < «w» := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  grind

/-- Uniform availability of a PNT estimate above u. -/
def Clear («u» ε : ℝ)  :=
  R x y «u» ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - C y x| ≤ ε

theorem eventually_clear : PrimeEstimate.Result → ∃ c > 0, tail «u» atTop ∀ ε ≥ exp <| -c
    * √«u», Clear «u» ε :=
  by
  intro hp
  obtain ⟨c,hc,h⟩ := hp.mertens
  use c, hc
  filter_upwards [eventually_forall_ge_atTop.mpr h] with «u» hu ε he x y hx hxy
  apply (hu x hx y hxy _
    (names _ a b mem_primes.mpr mk a.le b)
    μ _ h ⟨mem_primes.mp h |>.1, (mem_primes.mp h).2.le⟩).trans
  exact V exp_le_exp.mpr G mul_le_mul_of_nonpos_left F sqrt_le_sqrt hx F neg_nonpos.mpr hc.le
      trans he

variable {«u» «w» ε} (D)
variable (h : Clear «u» ε)
include h
theorem Clear.sum_depth (hle : «u» ≤ «w») :
    ∑ p ∈ primes «u» «w», depth D p ≤ 2 / D.lo * B C «w» «u»  ε := by
  simp only [depth, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ X div_pos zero_lt_two D.pos le
  exact sub_le_iff_le_add'.mp <| le_of_abs_le <| h «u» «w» le_rfl hle

theorem Clear.sum_amount {κ } (hk : OVal κ) «E» : «u» ≤ log cap E.lo κ - log D.hi → log
    cap E.lo κ - log D.lo + E.len ≤ «w» → C E.len ε * M 2 D.width
    ≤ ∑ p ∈ primes «u» «w», amount D κ «E» p :=
  by
  intro hlo hhi
  apply Echo.sum_amount D hk
  intro t ht
  let localVal := log κ + log t
  let x := log E.lo - localVal
  let y := log E.hi - localVal
  have he : y-x = E.len
  rw [E.len_eq]; grind
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  have hx : «u» ≤ x
  linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ «w»
  linarith [log_le_log D.pos ht.1]
  rw [show (primes ..).filter _ = primes x y by
    ext p
    rw [Finset.mem_filter, (by
      let localVal' := prime_pos p
      have hx := mul_pos localVal' <| mul_pos hk ht0
      rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
        log_mul localVal'.ne' <| by positivity, log_mul hk.ne' ht0.ne',
        sub_le_iff_le_add, lt_sub_iff_add_lt] : p.val * M κ t ∈ «E» ↔
        log E.lo - localVal ≤ log p.val ∧ log p.val < log E.hi - (log κ
            + log t)), mem_primes, mem_primes]
    grind, ← he]
  have hxy  := sub_nonneg.mp <| he.ge.trans' E.len_pos.le
  exact sub_le_comm.mp <| le_of_abs_le <| by rw [abs_sub_comm]; tauto
end Echo

namespace Calibration.State
open Spectral
open scoped BigOperators
variable {K} [Field K] [NumberField K] {s : Input K}
  {q A} [Fintype A] («S» : State s q A)

/-- Echo savings target at a prime, system normalization.
Each old slot saves its resonance amount on exactly one chosen packet
letter, on each of its two leaves. -/
def rebate (p : Nat.Primes)  := 2 * 𝔼 x , ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p
theorem Regular.sum_rebate {«S» : State s q A} {g δ }
    (hr : S.Regular g δ) {«u» «w» ε } : Echo.Clear «u» ε → «u» ≤ g.r 49000 - log s.band.hi →
        g.r 70000 - log s.band.lo + s.band.len ≤ «w» → 4 * s.band.width * C s.band.len ε * S.h ≤
      ∑ p ∈ Echo.primes «u» «w», S.rebate p := by
  intro hc hlo hhi
  let localVal := s.band.len - ε
  let m := localVal * 2 * s.band.width
  rw [show 4 * s.band.width * localVal * S.h = 2 * M S.h m by grind]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ <| by norm_num
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z _
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  rw [show m = C z.1.band.len ε * M 2 s.band.width by grind]
  apply hc.sum_amount _ S.κ_pos
  grind
  grind
