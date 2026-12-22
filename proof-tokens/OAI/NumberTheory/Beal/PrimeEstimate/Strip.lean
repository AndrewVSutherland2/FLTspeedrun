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
variable {L : ℝ}
lemma Large.pos (h : Large L) : 0 < L := zero_lt_one.trans_le h.one
lemma Large.exp (h : Large L) : 10^24 ≤ Real.exp L :=
  (le_mul_of_one_le_right (by norm_num) <| one_le_pow₀ h.one).trans h.big
lemma Large.width_pos (h : Large L) : 0 < width L := by
  have := h.pos
  simp_all [width]

lemma Large.width_le (h : Large L) : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) <| le_mul_of_one_le_right (by norm_num) h.one
lemma Large.height (h : Large L) : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
  by
  apply Real.one_le_exp
  linarith [h.one]
lemma eventually_large : ∀ᶠ L in atTop, Large L := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_exp_div_pow_atTop 2).eventually <| eventually_ge_atTop _] with L hL hh
  use hL, (le_div_iff₀ <| by positivity).mp hh

variable {c : ℂ}
lemma disk_re {z } {r } (hz : z ∈ ball c r) : c.re - r < z.re := by
  have := re_le_norm <| c-z
  grind [sub_re, dist_eq, dist_comm, mem_ball]

lemma disk_Fdiff (hc : 1 < c.re) : DifferentiableOn ℂ F <| ball c <| 1/2 :=
  fun _ hz => (F_diff <| by linarith [disk_re hz]).differentiableWithinAt
lemma ratio_bound (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) : ∀ z ∈ ball c <| 1/2, ‖F z‖ ≤ Real.exp (21*L) * ‖F c‖ := by
  intro z hz
  have hc' : 1 < c.re
  linarith [h.width_pos]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L
  rw [← dist_zero_right]
  apply (dist_triangle z c 0).trans
  simp
  have hn := norm_le_abs_re_add_abs_im c
  grind [mem_ball, dist_comm]
  have hcenter : 140 ≤ Real.exp L * ‖F c‖
  calc
    _ ≤ 10^24 * L^2 * (width L^2 / 2) := by
      have := h.pos
      unfold width
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul h.big (by
    have hh : width L^2 ≤ (c.re-1)^2 := pow_le_pow_left₀ h.width_pos.le (by linarith) 2
    grind [F_lower]) (by positivity) <| by positivity
  apply (F_bound <| by linarith [disk_re hz]).trans
  calc
    _ ≤ 7 * height L * (20 * height L) :=
      mul_le_mul hzsmall (by linarith) (by positivity) <| by linarith
    _ = height L^2 * 140 := by ring
    _ ≤ height L^2 * (Real.exp L * ‖F c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]

lemma W_strip (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      ∀ ρ , dist ρ c < 1/8 → F ρ = 0 →
        (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/(c-ρ)).re := by
  have hc' : 1 < c.re
  linarith [h.width_pos]
  have hl z (_hz : z ∈ ball c (1/2)) he : z.re ≤ c.re :=
    le_of_not_gt fun hg => F_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Fdiff hc') (F_ne hc') hl <| ratio_bound h hc hc₂ hi
  have hp := re_le_norm <| 1/(c-1)
  rw [norm_div, norm_one, one_div ‖c-1‖] at hp
  rw [W_eq hc',sub_re]
  constructor
  linarith
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr <| by linarith) he]

lemma zero_far {z } (hz : 1/2 ≤ z.re) (h : F z = 0) : 1/2 ≤ ‖z-1‖ := by
  rw [F,mul_eq_zero] at h
  have hh := congrArg (fun x => ‖x‖) <| eq_neg_of_add_eq_zero_left <| h.resolve_left <| by grind
    [zero_re]
  simp at hh
  linarith [mul_le_mul_of_nonneg_left ((growth_floorErr.norm_lap <| by positivity).trans <| show
    1/(z.re-0) ≤ 2 from (div_le_iff₀ <| by linarith).mpr <| by linarith) <| norm_nonneg <| z-1]

lemma pole_high σ t (ht : 1/4 ≤ |t|) : ‖(.mk σ t : ℂ) - 1‖⁻¹ ≤ 4 := by
  apply (inv_anti₀ (by norm_num) <| ht.trans <| by simpa using abs_im_le_norm <| .mk .. - 1).trans
  norm_num

lemma zero_free (h : Large L) {ρ } (hr : 1 - 100 * width L ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height L) : F ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr'  := le_of_not_gt fun hh => F_ne hh he
  let t := ρ.im
  have ht' : 1/4 ≤ |t|
  have hn := norm_le_abs_re_add_abs_im <| ρ-1
  rw [sub_re,one_re,abs_of_nonpos <| by linarith,sub_im,one_im,sub_zero] at hn
  linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs' : 1 + width L ≤ σ
  grind
  have hs₂ : σ ≤ 2
  grind
  have h₂ := (W_strip h (c := .mk σ t) hs' hs₂ <| by grind).2 ρ
  have e : .mk σ t - ρ = (σ - ρ.re : )
  apply Complex.ext <;> simp [t]
  specialize h₂ (by
    grind [dist_comm, dist_eq, norm_real, Real.norm_of_nonneg]) he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  linarith  [three_four_one (by grind : 1 < σ) t,(W_strip h (c := .mk ..) hs' hs₂
    <| show |0| ≤ 4 * height L by grind).1,h₂,(W_strip h (c := .mk ..) hs' hs₂
    <| show |2*ρ.im| ≤ 4 * height L by grind).1,(by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg <| by linarith]
    unfold σ width
    grind : ‖(.mk .. : ℂ) - 1‖⁻¹ = 1000000 * L),(by
    apply le_trans _ <| one_div_le_one_div_of_le (by linarith) (by grind : σ - ρ.re ≤ 1100 * width
      L)
    have := h.pos
    unfold width
    field_simp
    norm_num : 900000 * L ≤ 1 / (σ - ρ.re)),h.one,pole_high σ t ht',pole_high σ _ (by grind : 1/4 ≤
      |2*t|)]

/-- Logarithmic derivative (with pole subtracted and constant adjusted)
holomorphic and controlled through the strip. -/
theorem D_strip (h : Large L) {z } (hl : 1 - width L ≤ z.re)
    (hr : z.re ≤ 1 + width L) (hi : |z.im| ≤ height L) :
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width L, z.im⟩
  have hz : dist z c ≤ 2 * width L
  rw [dist_eq]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im,show z.im - c.im = 0 by grind,
    abs_zero,abs_of_nonpos <| by linarith]
  linarith
  have hn w (hw : w ∈ ball c (8 * width L)) : F w ≠ 0
  apply zero_free h <| by linarith [disk_re hw]
  have hi' := abs_im_le_norm <| w-c
  rw [sub_im, ← dist_eq] at hi'
  grind [abs_sub_abs_le_abs_sub, mem_ball]
  use D_diff (by linarith) <| hn z <| mem_ball.mpr <| by linarith
  have hsub : ball c (8*width L) ⊆ ball c (1/2)
  apply ball_subset_ball
  linarith
  have hL := h.pos
  apply (norm_sub_le ..).trans
  simp
  refine (add_le_add le_rfl <| disk_free  (by positivity) (by positivity)
    ((disk_Fdiff <| by linarith).mono hsub) hn (fun w hw => ratio_bound h rfl.ge (by linarith) (by
      grind) w <| hsub hw) <| by linarith).trans <| le_trans ?_ h.big
  rw [show 16 * (21 * L) / (8 * width L) = 42000000000 * L ^ 2 by
    unfold width
    grind]
  linarith [one_le_pow₀ (n := 2) h.one]
end OAI.NumberTheory.Beal.PrimeEstimate
