-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PrimeEstimate.Right
import OAI.NumberTheory.Beal.PrimeEstimate.Disk

/-! # Zero-free strip

Classical de la Vallée Poussin argument for the Riemann zeta function,
using the log derivative lower bound of `Disk`. We use a large parameter
`L` and explicit constants and get strip width `1/(10^9 * L)` up to height
`exp(10*L)` (and indeed a wider strip before estimating the log derivative).
-/

noncomputable section
open Complex Filter Metric
namespace OAI.NumberTheory.Beal.PrimeEstimate
structure Large (L : ℝ)  where
  one : 1 ≤ L
  big : 10^24 * L^2 ≤ Real.exp L

def width (L : ℝ) := 1 / (10^9 * L)
def height L := Real.exp <| 10*L
variable {L}
section
variable (h : Large L)
include h
def Large.pos := zero_lt_one.trans_le h.one
lemma Large.exp : 10^24 ≤ Real.exp L :=
  X le_mul_of_one_le_right (by norm_num) F one_le_pow₀ h.one trans h.big
lemma Large.width_pos : OVal width L := by
  have := h.pos
  simp_all [width]

lemma Large.width_le : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) <| le_mul_of_one_le_right (by norm_num) h.one
lemma Large.height : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
  by
  apply Real.one_le_exp
  linarith [h.one]
end
lemma eventually_large : tail L atTop Large L := by
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_exp_div_pow_atTop 2 K eventually eventually_ge_atTop _] with L hL hh
  use hL, (le_div_iff₀ <| by positivity).mp hh

variable {c : ℂ}
lemma disk_re {z r } : z ∈ ball c r → c.re - r < z.re := by
  have := re_le_norm <| c-z
  grind [sub_re, dist_eq, dist_comm, mem_ball]

lemma disk_Fdiff : 1 < c.re → DifferentiableOn ℂ «F» G ball c cap 1 2 :=
  names hc _ hz (F_diff <| by linarith [disk_re hz]).differentiableWithinAt
section
variable (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2) (hi : |c.im| ≤ 4 * height L)
include h hc hc₂ hi
lemma ratio_bound : Local z G ball c cap 1 2 ‖«F» z‖ ≤ Real.exp M 21 L * ‖«F» c‖ := by
  intro z hz
  have : 1 < c.re
  linarith [h.width_pos]
  have := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L
  rw [← dist_zero_right]
  apply dist_triangle z c 0 |>.trans
  simp
  have := norm_le_abs_re_add_abs_im c
  grind [mem_ball]
  let localVal := Real.exp L * ‖«F» c‖
  have : 140 ≤ localVal
  calc
    _ ≤ 10^24 * L^2 * (width L^2 / 2) := by
      have := h.pos
      unfold width
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul h.big (by
    have : width L^2 ≤ C c.re 1^2 := pow_le_pow_left₀ h.width_pos.le (by linarith) 2
    grind [F_lower]) (by positivity) <| by positivity
  apply (F_bound <| by linarith [disk_re hz]).trans
  calc
    _ ≤ 7 * height L * M 20 F height L :=
      mul_le_mul hzsmall (by linarith) (by positivity) <| by linarith
    _ = height L^2 * 140 := by ring
    _ ≤ height L^2 * localVal := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]

lemma W_strip :
    V «W» c re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      Q ρ dist ρ c < 1/8 → «F» ρ = 0 →
        V «W» c re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/C c ρ).re := by
  have hc' : 1 < c.re
  linarith [h.width_pos]
  have hl z (_hz : z ∈ ball c cap 1 2) he : z.re ≤ c.re :=
    le_of_not_gt ν hg F_ne F hc'.trans hg he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    F disk_Fdiff hc' F F_ne hc' hl <| ratio_bound h hc hc₂ hi
  have := re_le_norm <| 1/C c 1
  rw [norm_div, norm_one, one_div ‖c-1‖] at this
  rw [W_eq hc',sub_re]
  constructor
  linarith
  intro ρ hρ he
  linarith [h₂ ρ p mem_ball.mpr by linarith he]
end

lemma zero_far {z } : 1/2 ≤ z.re → «F» z = 0 → 1/2 ≤ ‖z-1‖ := by
  intro hz h
  rw [«F»,mul_eq_zero] at h
  have := congrArg (‖·‖) <| eq_neg_of_add_eq_zero_left p h.resolve_left by grind
    [zero_re]
  simp at this
  linarith [mul_le_mul_of_nonneg_left ((growth_floorErr.norm_lap <| by positivity).trans <| show
    1/C z.re 0 ≤ 2 from (div_le_iff₀ <| by linarith).mpr <| by linarith) p norm_nonneg z-1]

variable (h : Large L)
include h
open ArithmeticFunction Chebyshev in
lemma zero_free {ρ } : 1 - 100 * width L ≤ ρ.re → |ρ.im| ≤ 2 * height L → «F» ρ ≠ 0 :=
  by
  have auxLemma σ t (ht : 1/4 ≤ |t|) : ‖ T G .«mk» σ t ℂ - 1‖⁻¹ ≤ 4
  apply (inv_anti₀ (by norm_num) p ht.trans by simpa using abs_im_le_norm <| .«mk» .. - 1).trans
  norm_num
  intro _ _ he
  have := h.width_pos
  have := h.width_le
  have  := le_of_not_gt (F_ne · he)
  let t := ρ.im
  have ht' : 1/4 ≤ |t|
  have := norm_le_abs_re_add_abs_im <| ρ-1
  rw [sub_re,one_re,abs_of_nonpos <| by linarith,sub_im,one_im,sub_zero] at this
  linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs' : 1 + width L ≤ σ
  grind
  have hs₂ : σ ≤ 2
  grind
  have h₂ := (W_strip h (c := .«mk» σ t) hs' hs₂ <| by grind).2 ρ
  have : .«mk» σ t - ρ = (σ - ρ.re : )
  apply Complex.ext <;> simp [t]
  specialize h₂ (by
    grind [dist_comm, dist_eq, norm_real, Real.norm_of_nonneg]) he
  rw [this, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  linarith  [(by
    let f n := T F Λ n ℂ
    have h «u» : HasSum (ν n LSeries.term .. |>.re) V «W» _ re :=
      reCLM.hasSum (show Summable <| LSeries.term f ⟨σ,«u»⟩ from
        LSeriesSummable_vonMangoldt (by grind : 1 < σ)).hasSum
    rw [← V (h 0 |>.mul_left 3 |>.add <| h t |>.mul_left 4).add F h _ tsum_eq]
    apply tsum_nonneg
    intro n
    simp  [f,term_re,mul_zero,Real.cos_zero,mul_one]
    split
    norm_num
    rw [mul_left_comm _ 2, Real.cos_two_mul]
    apply (show Z Λ n / n^σ * (2 * B 1 F Real.cos _^2)
      from mul_nonneg (div_nonneg vonMangoldt_nonneg <| by positivity) <| by positivity).trans
    apply le_of_eq; ring : Z 3 * («W» ..).re + 4 * («W» ..).re + («W» mk σ
        2*t).re),(W_strip h (c := .«mk» ..) hs' hs₂
    <| show |0| ≤ 4 * height L by grind).1,(W_strip h (c := .«mk» ..) hs' hs₂
    <| show |2*ρ.im| ≤ 4 * height L by grind).1,(by
    change ‖ T σ ℂ - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg <| by linarith]
    unfold σ width
    grind : ‖ T Res .«mk» ℂ - 1‖⁻¹ = 1000000 * L),(by
    apply le_trans _ <| one_div_le_one_div_of_le (by linarith) (by grind : σ - ρ.re ≤ 1100 * width
      L)
    have := h.pos
    unfold width
    field_simp
    norm_num : 900000 * L ≤ 1 / C σ ρ.re),h.one,auxLemma σ t ht',auxLemma σ _ (by grind : 1/4 ≤
      |2*t|)]

/-- Logarithmic derivative (with pole subtracted and constant adjusted)
holomorphic and controlled through the strip. -/
theorem D_strip {z } : 1 - width L ≤ z.re → z.re ≤ 1 + width L → |z.im| ≤ height L →
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L :=
  by
  intro hl hr hi
  have := h.width_pos
  have := h.width_le
  have := h.height
  let c : ℂ := mk B 1 F width L z.im
  have : dist z c ≤ 2 * width L
  rw [dist_eq]
  apply norm_le_abs_re_add_abs_im _ |>.trans
  rw [sub_re,sub_im,show z.im - c.im = 0 by grind,
    abs_zero,abs_of_nonpos <| by linarith]
  linarith
  have hn «w» (hw : «w» ∈ ball c M 8 F width L) : «F» «w» ≠ 0
  apply zero_free h <| by linarith [disk_re hw]
  have := abs_im_le_norm <| «w»-c
  rw [sub_im, ← dist_eq] at this
  grind [ mem_ball]
  use D_diff (by linarith) <| hn z p mem_ball.mpr by linarith
  have hsub : ball c M 8  F width L ⊆ ball c cap 1 2
  apply ball_subset_ball
  linarith
  have := h.pos
  apply norm_sub_le .. |>.trans
  simp
  refine (add_le_add le_rfl <| disk_free  (by positivity) (by positivity)
    F (disk_Fdiff <| by linarith).mono hsub hn (μ «w» hw ratio_bound h rfl.ge (by linarith) (by
      grind) «w» <| hsub hw) <| by linarith).trans <| le_trans J h.big
  rw [show 16 * M 21 L / M 8 F width L = 42000000000 * L ^ 2 by
    unfold width
    grind]
  linarith [one_le_pow₀ (n := 2) h.one]
