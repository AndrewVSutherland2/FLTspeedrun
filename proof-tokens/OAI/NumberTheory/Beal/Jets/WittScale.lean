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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {Ω : World Z.series}
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
lemma view_cap_of_integrable {S} (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  simpa only [Probe.cap,  view_const] using view_len_sub hf (.const _) hi

lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p <| n+1) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a fun r => f <| ((p : ℝ)^n)⁻¹ * r := by
  have hp  := Fact.out (p := p.Prime).pos
  simpa   using
    Z.view_pull_unary  hf _ (by positivity) one_pos
      <| W.reflects_final p n

lemma view_pull_trunc_le (hf : Radial a f) h :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa   using
    Z.view_pull_unary_le  hf (W.trunc_op ..) one_pos one_pos

lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p <| n+1) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape ..) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) <| view_pull_trunc_le hf _
  have hp  := Fact.out (p := p.Prime).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹
  positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) <| (logHaar_integrable_mul ht _).mpr hi,
    logHaar_integral_mul ht fun r => f r - a]
  simp [add_mul]

lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape ..) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h <| y j ω) = x := by
  induction n, h using Nat.le_induction with
  | base => use x
            constructor
            assumption
            rfl
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi, World.has_push fun _ => W.trunc_surjective _] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    use y
    constructor
    assumption
    rfl

lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p <| n+1) a fun r => f <| (p^n : ) * r) x) :
    Ω.Has (Z.view c .id a f) fun j ω => W.ghost <| x j ω := by
  have hp  := Fact.out (p := p.Prime).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos <| by positivity
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp <| hx.mono h).2
end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
local notation "p" => v.resPrime.val
variable {x : ℂ_[v.resPrime.val]}
/-- A fixed-precision section lifts its valuation from a single lab element. -/
lemma cp_ne (h : x ≠ 0) i n : L.cp i n x ≠ 0 := by
  intro h0
  have hp : 0 < ‖x‖ ^ L.t i
  positivity
  rwa [← L.av_cp .., h0, map_zero, lt_self_iff_false] at hp

lemma val_sec m (hx : ‖x‖ ≤ 1) (h : x ≠ 0) : L.Val (L.sec m x) <| κ * -Real.log ‖x‖ := by
  use fun i => L.cp i m x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl
  apply (L.tendsto_bt.mul_const _).congr
  intro 
  rw [L.av_cp, Real.log_rpow <| norm_pos_iff.mpr h, mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}
omit [WindowLaws L] in
lemma pow_root (L : ScaledModel v κ) n :
    ∃ y, L.Val y (κ * (Real.log p / p^n)) ∧
      ∀ᶠ j in L.U, y j ^ p ^ n ∣ p := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp
  have hx₀ : x ≠ 0
  intro h
  rw [h, zero_pow hp.ne'] at hx
  exact Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero hx.symm
  have hx₁ : ‖x‖ ≤ 1
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
  exact (Local.norm_p_lt_one ..).le
  use L.sec 0 x
  constructor
  have he := congrArg (fun x => Real.log ‖x‖) hx
  rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
  rw [(div_eq_iff (by exact_mod_cast hp : 0 < (p : ℝ)^n).ne').mpr <| by rw [neg_mul, mul_comm, he,
    neg_neg]]
  exact L.val_sec _ hx₁ hx₀
  refine L.eventually_iff.mpr <| Eventually.of_forall fun i => ?_
  have ha := L.cp_mem_O i 0 hx₁
  have hd := L.dvd_red i (pow_mem ha <| p^n) (pow_ne_zero _ <| cp_ne L hx₀ _ _)
    (b := p) (by
      rw [div_eq_mul_inv]
      exact (isAlgebraic_natCast ..).mul ((L.cp_alg ..).pow _).inv) <| by
        rw [map_pow, L.av_cp, ← Real.rpow_mul_natCast <| norm_nonneg _, mul_comm,
          Real.rpow_natCast_mul <| norm_nonneg _, ← norm_pow, hx]
        simpa only [map_natCast, v.abv_resPrime, Local.norm_p] using (L.av_emb i p).le
  filter_upwards [hd, (L.lab i).eventually_mem_S ha] with j hd hj
  rwa [LocalModel.red_pow _ hj, LocalModel.red_natCast] at hd

lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log p / p^n))
    {z} (hz : Ω.Has (Probe.tap <| up a :
      Probe L.series c.I _) z)
    (hk : ∀ j ω, W.map (Red.mk p) (z j ω) = 0) : Ω.Has (L.view c (W.shape p n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha <| hd.mono fun j hd ω => ?_
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ <| hk ..
  use y, hy.symm

lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log p))
    {z} (hz : Ω.Has (Probe.tap <| up a : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk (p^n) (z j ω) = 0) : Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  apply has_view_of_dvd hf (L.val_p.pow n) _ ht ha <| Eventually.of_forall fun j ω => ?_
  rwa [mul_left_comm]
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp <| hk ..
end OAI.NumberTheory.Beal.ScaledModel
