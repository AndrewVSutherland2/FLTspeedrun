-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.Polar
import OAI.NumberTheory.Beal.Rate.Tactic

noncomputable section

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral Real NumberField
open scoped Classical BigOperators
theorem WindowPrice.psi_mono_Ioo : MonotoneOn psi <| Set.Ioo 0 1 := by
  have h x (hx : x ∈ Set.Ioo 0 1) : HasDerivAt psi (-log x / C 1 x^2 / 2) x
  have h1  := sub_pos.mpr hx.2
  have «X» := hasDerivAt_id' x
  have Y := X.const_sub 1
  convert! (Y.log h1.ne' |>.const_sub _ |>.sub
    <| V X.mul F X.log hx.1.ne' div Y h1.ne').div_const 2 using 1
  grind [Pi.mul_apply]
  apply monotoneOn_of_hasDerivWithinAt_nonneg <| convex_Ioo ..
  exact μ x hx h x hx |>.continuousAt.continuousWithinAt
  exact μ x hx X h x F interior_subset hx hasDerivWithinAt
  intro x hx
  obtain ⟨a,b⟩ := interior_subset hx
  apply div_nonneg <| div_nonneg F neg_nonneg.mpr G log_nonpos a.le b.le
    <| sq_nonneg _
  norm_num

namespace Angle
variable (a : Angle) (D)
theorem leaf_width_crude : V a.leaf D width ≤ 3 / D.lo := by
  let localVal := a.leaf D
  calc
    _ ≤ 1 / localVal.lo := sub_le_self _ <| one_div_nonneg.mpr localVal.hi_pos.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ localVal.pos D.pos, leaf_lo, ← mul_assoc]
      gcongr
      exact D.pos.le
      linarith [a.small]

theorem leaf_width_sub : V a.leaf D width - 2 * D.width ∈ Set.Icc 0 cap M 6 a.η D.lo := by
  have d := D.pos
  have e := D.hi_pos
  have ha := a.pos
  have hm : OVal 1-a.η
  linarith [a.small]
  rw [show V a.leaf D width - 2 * D.width =
      2/C 1 a.η * a.η / D.lo + 2/B 1 a.η * a.η / D.hi by
        rw [Band.width, Band.width, leaf_lo, leaf_hi]; field_simp; ring]
  constructor
  positivity
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      rw [div_le_iff₀ hm]; linarith [a.small]
      rw [div_le_iff₀ <| by positivity]; linarith
      exact D.lt.le
    _ = _ := by ring
end Angle

namespace Calibration.State.Regular
variable {K} [Field K] [NumberField K] {s : Input K} {q A}
  [Fintype A] {«S» : State s q A} {g ε} (hr : S.Regular g ε)
include hr
theorem fee_marker i z : z.band.len = s.band.len → S.κ * (S.P.marker i z S.top).«fee» ≤
      S.P.angle.ω * q *
        M M 2 M S.κ V S.P.angle.leaf z.band width B V S.P.leaf i width
            (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε):= by
  have auxLemma D :
    theta D = psi cap D.lo D.hi - log M M 2 π F exp 1 / 2
  unfold theta psi
  set q := D.hi / D.lo
  have h : 1 < q := one_lt_div D.pos |>.mpr D.lt
  have p' := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div .., show 1-q⁻¹ = C q 1/q by field_simp, log_div p'.ne'
    V zero_lt_one.trans h ne', log_inv]
  field_simp
  ring
  intro hlen
  let D := S.P.angle.leaf z.band
  rw [auxLemma]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  apply mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top <| hr.shaped i) hk.le |>.trans
  linear_combination S.κ * 2 * S.P.angle.ω * q * D.width * (by
    have m (I : Band) : I.lo / I.hi ∈ Set.Ioo _ 1 :=
      mk G div_pos I.pos I.hi_pos div_lt_one I.hi_pos |>.mpr I.lt
    apply psi_mono_Ioo w m S.P.angle.leaf z.band <| m s.band
    simpa   using
      one_div_le_one_div_of_le F exp_pos _ <| exp_le_exp.mpr <| hlen.ge.trans <|
      S.P.angle.leaf_len_ge z.band: psi cap V S.P.angle.leaf z.band lo V S.P.angle.leaf z.band hi
          ≤ psi cap s.band.lo s.band.hi)

variable [Nonempty A]
theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * M w Fintype.card Letter s.m M M 2 cap 3 w exp g.r 49000 G max 0 B F g.r 510000
          (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε):= by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ S _ S _ S.P.angle.ω * q * M M 2 cap 3 w exp g.r 49000 G max 0 B F g.r 510000
        (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε):= by
      refine Finset.sum_le_sum μ z _ Finset.sum_le_sum μ i _ (hr.fee_marker _ z
          <| hr.len x z Multiset.coe_mem).trans J
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      have hk := S.κ_pos
      have hd := S.P.angle.leaf z.1.band |>.width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) <| le_max_left ..
      apply mul_le_mul_of_nonneg_left _ <| by norm_num
      apply mul_le_mul_of_nonneg_left F S.P.angle.leaf_width_crude _ hk.le |>.trans
      rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
      apply div_le_div_of_nonneg_left _ F exp_pos _ (hr.freq x z Multiset.coe_mem).1
      norm_num
      exact le_max_of_le_right <| add_le_add F hr.width_le _ le_rfl
    _ = _ := by
      simp
      rw [mul_left_comm _ <| S.P.angle.ω * _, mul_left_comm ..]

end Calibration.State.Regular
end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral Real NumberField Filter
variable {K} [Field K] [NumberField K] (s : Input K)
theorem eventually_old_fee :
    tail g atTop ∀ {q A } [Fintype A] [Nonempty A]
      («S» : State s q A) {ε }, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n <| Fintype.card <| Letter s.m,
    Rate.big_r <| OAI.NumberTheory.ABC.logRootDiscriminant K, Rate.big_r <| theta s.band] with
    g hcard hdisc htheta q A _ _ «S» ε hr hε
  apply hr.fee_old_le.trans
  have : g.r _ ≤ exp F g.r 49000 := g.r_le_exp <| by rates
  rates [S.h_nonneg, hr.h_le]

theorem eventually_fee [IsGalois ℚ K] :
    tail g atTop ∀ {q A } [Fintype A] [Nonempty A]
      («S» : State s q A) {ε }, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank ℚ K * s.band.width *
            B S.width (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n <| Module.finrank ℚ K,
    Rate.small s.band.pos, Rate.big_r <| OAI.NumberTheory.ABC.logRootDiscriminant K,
      Rate.big_r <| theta s.band] with
    g hold hrank hlo hdisc htheta q A _ _ «S» ε hr hε
  rw [marks, map_add, mul_add, add_div]
  let localVal := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  apply add_le_add W hold «S» hr hε (by
    set «C» := localVal
    rw [div_le_iff₀' hr.denom_pos, width,
      ← Finset.expect_const (s := T Finset.univ F Finset A) Finset.univ_nonempty «C»,
      ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
      ← S.sum_eq_denom, S.newMarks_eq_sum]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm _, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum μ τ _ (hr.fee_marker _ _ <| s.band.len_scale _ S.κ_pos).trans J
    rw [hr.width_flat .., band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _
        S.κ_pos.ne'] : S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank ℚ K *
        M M 2 V S.P.angle.leaf s.band width B S.width localVal) |>.trans
  linear_combination (by rates [S.P.angle.leaf_width_sub s.band, hr.eta, hr.avg_width_le] : g.r
    (-10000000) +
      Module.finrank ℚ K *
        2 * C V S.P.angle.leaf s.band width M 2 s.band.width *
          (S.width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε) ≤
      g.r (-9000000))
