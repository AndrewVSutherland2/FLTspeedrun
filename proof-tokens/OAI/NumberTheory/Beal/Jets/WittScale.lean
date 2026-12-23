-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Jets.LateGhost
import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
section
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
open OAI.NumberTheory.ABC.Witt
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
variable {«Z» : ScaledModel v κ} [WindowLaws «Z»] {Ω : World Z.series}
variable {c a f}
variable {p : ℕ} [Fact p.Prime] {m n}
lemma view_cap_of_integrable {«S»} : Radial a f → Integrable (f · - a) logHaar →
    (Z.view c «S» a f).«cap» F up a =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  intro hf hi
  simpa only [Probe.cap,  view_const] using view_len_sub hf F .const _ hi

variable (hf : Radial a f)
include hf
lemma view_pull_final :
    (Z.view c G W.shape p u n a f).pull F up a (k W.final) =
      Z.view c .id a (f <| (T p ℝ ^n)⁻¹ * ·) := by
  have hp  := Fact.out (p := p.Prime).pos
  simpa   using
    Z.view_pull_unary  hf _ (by positivity) one_pos
      <| W.reflects_final p n

lemma view_pull_trunc_le h :
    (Z.view c G W.shape p m a f).pull F up a (k W.trunc h |>.toAddMonoidHom) ≤
      Z.view c G W.shape p n a f := by
  simpa   using
    Z.view_pull_unary_le  hf Res W.trunc_op one_pos one_pos

lemma view_push_trunc_succ (hi : Integrable (f · - a) logHaar) :
    (Z.view c G W.shape p u n a f).push (k W.trunc n.le_succ |>.toAddMonoidHom) =
      Z.view c Res W.shape a f := by
  apply Probe.push_eq_of_exact (k W.final)
    (k W.trunc_surjective _) (k W.exact_final)
    F tap_le_view hf <| view_pull_trunc_le hf _
  have hp  := Fact.out (p := p.Prime).pos
  have ht : OVal (T p ℝ ^n)⁻¹
  positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable F hf.dilate ht <| logHaar_integrable_mul ht _ |>.mpr hi,
    logHaar_integral_mul ht (f · - a)]
  simp [add_mul]

lemma has_trunc_lift (hi : Integrable (f · - a) logHaar)
    {x} (hx : Ω.Has (Z.view c Res W.shape a f) x) (h : m ≤ n) :
    E y Ω.Has (Z.view c G W.shape p n a f) y ∧ (μ j ω W.trunc h <| y j ω) = x := by
  induction n, h using Nat.le_induction with
  | base => use x
            constructor
            assumption
            rfl
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi, World.has_push k W.trunc_surjective _] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    use y
    constructor
    assumption
    rfl

lemma has_view_ghost {x} (hx : Ω.Has (Z.view c G W.shape p u n a (f <| (p^n : ) * ·)) x) :
    Ω.Has (Z.view c .id a f) μ j ω W.ghost <| x j ω := by
  have hp  := Fact.out (p := p.Prime).pos
  have h := Z.view_pull_unary_le (c := c) hf G W.ghost_op p n one_pos <| by positivity
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp <| hx.mono h).2
end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
variable (L : ScaledModel v κ)
local notation "p" => v.resPrime.val
variable {x}
/-- A fixed-precision section lifts its valuation from a single lab element. -/
lemma cp_ne (h : x ≠ 0) i n : L.cp i n x ≠ 0 := by
  intro h0
  have hp : OVal ‖x‖ ^ L.t i
  positivity
  rwa [← L.av_cp .., h0, map_zero, lt_self_iff_false] at hp

lemma val_sec m : ‖x‖ ≤ 1 → x ≠ 0 → L.Val G L.sec m x (κ * -Real.log ‖x‖) := by
  intro hx h
  use (L.cp · m x), Eventually.of_forall k mk W L.cp_mem_O _ _ hx cp_ne L h _ _,
    Eventually.of_forall k rfl
  apply L.tendsto_bt.mul_const _ |>.congr
  intro
  rw [L.av_cp, Real.log_rpow <| norm_pos_iff.mpr h, mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c a f}
variable {n : ℕ} {Ω : World L.series}

variable (hf : Radial a f)
include hf
lemma has_view_witt_kernel (he : Q r OVal r → r * C F f r a ≤ κ * (Real.log p / p^n))
    {z} (hz : Ω.Has T w Probe.tap up a W Probe L.series c.I _ z)
    (hk : R j ω W.map F Red.mk p G z j ω = 0) : Ω.Has (L.view c G W.shape p n a f) z := by
  obtain ⟨_,hv,hd⟩ : E y L.Val y M κ (Real.log p / p^n) ∧
    tail j L.U y j ^ p ^ n ∣ p
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp
  have hx₀ : x ≠ 0
  intro h
  rw [h, zero_pow hp.ne'] at hx
  exact Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero hx.symm
  have hx₁ : ‖x‖ ≤ 1
  rw [← pow_le_one_iff_of_nonneg F norm_nonneg x hp.ne', ← norm_pow, hx]
  exact Local.norm_p_lt_one .. |>.le
  use L.sec 0 x
  constructor
  have he := congrArg (Real.log ‖·‖) hx
  rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
  rw [div_eq_iff (by exact_mod_cast hp : OVal T p ℝ ^n).ne' |>.mpr <| by rw [neg_mul, mul_comm, he,
    neg_neg]]
  exact L.val_sec _ hx₁ hx₀
  refine eventually_tensor.mpr <| Eventually.of_forall ν i J
  have ha := L.cp_mem_O i 0 hx₁
  have hd := L.dvd_red i (pow_mem ha <| p^n) (pow_ne_zero _ <| cp_ne L hx₀ _ _)
    (b := p) (by
      rw [div_eq_mul_inv]
      exact isAlgebraic_natCast .. |>.mul (L.cp_alg .. |>.pow _).inv) <| by
        rw [map_pow, L.av_cp, ← Real.rpow_mul_natCast <| norm_nonneg _, mul_comm,
          Real.rpow_natCast_mul <| norm_nonneg _, ← norm_pow, hx]
        simpa only [map_natCast, v.abv_resPrime, Local.norm_p] using L.av_emb i p |>.le
  filter_upwards [hd, L.lab i |>.eventually_mem_S ha] with j hd hj
  rwa [LocalModel.red_pow _ hj, LocalModel.red_natCast] at hd
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha <| hd.mono names j hd ω J
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ <| hk ..
  use y, hy.symm

lemma has_view_scalar_kernel (he : Q r OVal r → r * C F f r a ≤ κ * M n F Real.log p)
    {z} (hz : Ω.Has T w Probe.tap up a W Probe L.series c.I L.R z)
    (hk : R j ω Red.mk (p^n) G z j ω = 0) : Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  apply has_view_of_dvd hf F L.val_p.pow n _ ht ha <| Eventually.of_forall μ j ω J
  rwa [mul_left_comm]
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp <| hk ..
