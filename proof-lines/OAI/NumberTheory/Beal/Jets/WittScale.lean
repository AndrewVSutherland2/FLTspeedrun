module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Profile.Existence
public import OAI.NumberTheory.Beal.Jets.LateGhost
public import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

public noncomputable section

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
  simpa only [Probe.cap, ← view_const] using view_len_sub hf (.const _) hi

lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p (n+1)) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a (fun r => f (((p : ℝ)^n)⁻¹ * r)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (Z.view_pull_unary (c := c) hf (W.final_op p n) (by positivity) one_pos
      (W.reflects_final p n))

lemma view_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (Z.view_pull_unary_le (c := c) hf (W.trunc_op p h) one_pos one_pos)

lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p (n+1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) (view_pull_trunc_le hf _)
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹ := by positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) ((logHaar_integrable_mul ht _).mpr hi),
    logHaar_integral_mul ht (fun r => f r - a), ← map_add]
  simp [add_mul]

lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x,hx,rfl⟩
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi, World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,rfl⟩

lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p (n+1)) a (fun r => f (((p^n : ℕ) : ℝ) * r))) x) :
    Ω.Has (Z.view c .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos (by positivity)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2
end

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
variable {x : ℂ_[v.resPrime.val]}
/-- A fixed-precision section lifts its valuation from a single lab element. -/
private lemma cp_ne (h : x ≠ 0) (i n) : L.cp i n x ≠ 0 := by
  intro h0
  have hp : (0:ℝ) < ‖x‖ ^ L.t i := by positivity
  rwa [← L.av_cp i n, h0, map_zero, lt_self_iff_false] at hp

lemma val_sec (m : ℕ) (hx : ‖x‖ ≤ 1) (h : x ≠ 0) : L.Val (L.sec m x) (κ * (-Real.log ‖x‖)) := by
  refine ⟨fun i => L.cp i m x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl, ?_⟩
  refine (L.tendsto_bt.mul_const _).congr fun i => ?_
  rw [L.av_cp, Real.log_rpow (norm_pos_iff.mpr h), mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}
omit [WindowLaws L] in
private lemma pow_root (L : ScaledModel v κ) (n : ℕ) :
    ∃ y, L.Val y (κ * (Real.log v.resPrime.val / (v.resPrime.val : ℝ)^n)) ∧
      ∀ᶠ j in L.U, y j ^ (v.resPrime.val ^ n) ∣ (v.resPrime.val : L.R j) := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (v.resPrime.val : ℂ_[v.resPrime.val]) hp
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hx
    exact (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero) hx.symm
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
    exact (Local.norm_p_lt_one ..).le
  refine ⟨L.sec 0 x, ?_, ?_⟩
  · have he := congrArg (fun x => Real.log ‖x‖) hx
    rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
    have hp' : 0 < (v.resPrime.val : ℝ)^n := by exact_mod_cast hp
    rw [show Real.log v.resPrime.val / (v.resPrime.val : ℝ)^n = -Real.log ‖x‖ from
      (div_eq_iff hp'.ne').mpr (by rw [neg_mul, mul_comm, he, neg_neg])]
    exact L.val_sec _ hx₁ hx₀
  · refine L.eventually_iff.mpr (Eventually.of_forall fun i => ?_)
    have ha := L.cp_mem_O i 0 hx₁
    have hd := L.dvd_red i (pow_mem ha (v.resPrime.val^n)) (pow_ne_zero _ (cp_ne L hx₀ _ _))
      (b := v.resPrime.val) (by
        rw [div_eq_mul_inv]
        exact (isAlgebraic_natCast ..).mul ((L.cp_alg ..).pow _).inv) (by
          rw [map_pow, L.av_cp, ← Real.rpow_mul_natCast (norm_nonneg _), mul_comm,
            Real.rpow_natCast_mul (norm_nonneg _), ← norm_pow, hx]
          simpa only [map_natCast, v.abv_resPrime, Local.norm_p] using
            (L.av_emb i (v.resPrime.val : K)).le)
    filter_upwards [hd, (L.lab i).eventually_mem_S ha] with j hd hj
    rw [LocalModel.red_pow _ hj, LocalModel.red_natCast] at hd
    exact hd

lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log v.resPrime.val / (v.resPrime.val : ℝ)^n))
    {z} (hz : Ω.Has (Probe.tap (up a) :
      Probe L.series c.I (fun j => W v.resPrime.val n (L.R j))) z)
    (hk : ∀ j ω, W.map (Red.mk v.resPrime.val) (z j ω) = 0) :
      Ω.Has (L.view c (W.shape v.resPrime.val n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha (hd.mono fun j hd ω => ?_)
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ (hk j ω)
  exact ⟨y,hy.symm⟩

lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log v.resPrime.val))
    {z} (hz : Ω.Has (Probe.tap (up a) : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk (v.resPrime.val^n) (z j ω) = 0) : Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_dvd hf (L.val_p.pow n) (by rwa [mul_left_comm]) ht ha
    (Eventually.of_forall fun j ω => ?_)
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp (hk j ω)
end OAI.NumberTheory.Beal.ScaledModel
