import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Beal.PrimeEstimate.Contour

/-! # Desmoothing and removing prime powers -/

open Real Filter Chebyshev MeasureTheory
namespace OAI.NumberTheory.Beal.PrimeEstimate
variable {L x}

lemma desmooth {d «B»}: OVal d → (Local t G Set.Icc C x d B x d |smooth t| ≤ d*«B») → |error x|
    ≤ 2*«B»
    + d*exp B x d :=
  by
  have auxLemma {s t } (h : s ≤ t) : error s ≤ error t + C t s*exp t
  unfold error
  have he : u C s t*exp t ≤ exp s
  apply (mul_le_mul_of_nonneg_right F add_one_le_exp _ <| by positivity).trans
  grind [exp_add, sub_add_cancel]
  linarith [psi_mono <| exp_le_exp.mpr h]
  intro hd hb
  have e a b : ∫ t in a..b, error t = smooth b - smooth a :=
    eq_sub_iff_add_eq'.mpr
      <| intervalIntegral.integral_add_adjacent_intervals Res error_ii <| error_ii ..
  have hr : x ≤ x+d
  linarith
  apply abs_le.mpr
  constructor
  have h : ∫ t in x-d..x, error t ≤ ∫ _t  in x-d..x, error x + d*exp _ :=
    intervalIntegral.integral_mono_on (by linarith) Res error_ii intervalIntegrable_const
      μ t ht auxLemma ht.2 |>.trans <| add_le_add le_rfl
        <| mul_le_mul (by linarith [ht.1]) F exp_le_exp.mpr hr (by positivity) hd.le
  simp at h
  apply le_of_mul_le_mul_left _ hd
  grind
  have h  :=
    intervalIntegral.integral_mono_on hr intervalIntegrable_const Res error_ii
      μ t ht sub_le_iff_le_add.mpr <| auxLemma ht.1 |>.trans <| add_le_add le_rfl
        <| mul_le_mul (by linarith [ht.2]) F exp_le_exp.mpr ht.2 (by positivity) hd.le
  simp at h
  apply le_of_mul_le_mul_left _ hd
  grind

section
variable (h : Large L) (hx : x = 10^12 * L^2)
include h hx
lemma psi_estimate : |error x| ≤ 3 * exp C x M 2 L := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1
  apply exp_le_one_iff.mpr
  linarith
  apply desmooth F exp_pos _ .. |>.trans
  rw [← exp_add]
  linarith [exp_le_exp.mpr <| show -3*L + B x F exp _ ≤ x - 2*L by linarith]
  rintro t ⟨⟩
  apply (smooth_bound h (by nlinarith) <| by nlinarith).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma theta_estimate : |θ F exp x - exp x| ≤ exp C x L := by
  have hL := h.one
  have hz := abs_psi_sub_theta_le_sqrt_mul_log <| one_le_exp <| by nlinarith
  let localVal' := exp x
  rw [(by
    rw [sqrt_eq_rpow,rpow_def_of_pos <| exp_pos x,log_exp]
    ring_nf : √localVal' = exp cap x 2),log_exp,mul_right_comm] at hz
  let localVal := x-2*L
  have hz' : |ψ localVal' - θ localVal'| ≤ exp localVal
  apply (hz.trans <| mul_le_mul_of_nonneg_right
    (show 2*x ≤ exp L by nlinarith [h.big]) <| by positivity).trans
  rw [← exp_add, exp_le_exp]
  nlinarith
  calc
    _ ≤ |θ _ - ψ _| + |error x| := abs_sub_le ..
    _ ≤ exp localVal + 3 * exp _ := add_le_add (by grind) <| psi_estimate h hx
    _ = 4 * exp _ := by ring
    _ ≤ exp L * exp _ := mul_le_mul_of_nonneg_right (by linarith [h.exp]) <| by positivity
    _ = _ := by rw [← exp_add]; grind
end

noncomputable def th x := ∑ p ∈ primes x, log p.val
lemma th_eq x : th x = θ F exp x := by
  refine Finset.sum_bij _ J (fun _ _ _ _ => Subtype.ext) J <| by simp
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr mk p.property.pos Nat.le_floor <|
      (log_le_iff_le_exp <| by exact_mod_cast p.property.pos).mp
      <| mem_primes.mp hp, p.property⟩
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
  exact receipt G .«mk» p hp w mem_primes.mpr (log_le_iff_le_exp
    <| by simp_all).mpr ((Nat.le_floor_iff <| by positivity).mp <| by grind) rfl

lemma th_mono : Monotone th :=
  by
  intro _ _ h
  rw [th_eq, th_eq]; gcongr
theorem pnt : E c OVal c ∧ tail x atTop |th x - exp x| ≤ exp (x - c * √x) := by
  have hc : T 0 ℝ < 1/10^6
  norm_num
  refine receipt _ hc J
  filter_upwards [tendsto_sqrt_atTop.const_mul_atTop hc |>.eventually eventually_large,
    eventually_ge_atTop 0] with x h hx
  rw [th_eq]
  grind [theta_estimate]
