module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.Directions
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

namespace Cyclic
namespace Shape

open Spectral

variable {w z : PadicAlgCl p}

/-- At an inactive place X − Y is a unit. Thus the factor 1 − z of 1 − z⁴
already has maximal norm, so the first coordinate always works as pivot. -/
private lemma pivot_exact {t : ℝ} (hz : VExact p z t)
    (hd : VExact p ((z^2)^2 - 1) (4 * min 0 t)) :
    VExact p (1-z) (min 0 t) := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (fun e => hd.ne (by rw [← e, one_pow, one_pow, sub_self]))
  obtain ⟨a,ha⟩ := VExact.exists (p := p) hn
  have hb := ha.bound_iff.mp (VExact.one.bound.sub_min hz.bound)
  have h := VExact.one.bound.add_min hz.bound
  have hs : VBound p (1+z^2) (min 0 t + min 0 t) := by
    rw [sq]
    exact (VExact.one.bound.mono (add_nonpos (min_le_left ..) (min_le_left ..))).add
      ((hz.bound.mono (min_le_right ..)).mul (hz.bound.mono (min_le_right ..)))
  have he := (hs.mul (h.mul ha.bound)).neg
  rw [← sq_sub_sq, one_pow, ← sq_sub_sq, one_pow, neg_sub] at he
  have := hd.bound_iff.mp he
  rwa [← show a = min 0 t by linarith_grobner only [this,hb]]

-- Write the slope as 2w/(1-z) − w. The factor 2 absorbs one of the two
-- losses from taking successive square roots, even at the prime 2.
private theorem witness_inactive {u v : ℝ} (hw : Root w) (cop : min u v = 0)
    (hz : JExact ((z^2)^2) (u-v) (u-v - (u+v)/4))
    (hd : VExact p ((z^2)^2-1) (0-v)) : Witness w z (-wild p) := by
  let t := (u-v)/2/2
  let b := min 0 t
  have hb : 4*b = 0-v := by
    unfold b t
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4), mul_zero,
      show 4*((u-v)/2/2) = u-v by grind only, min_comm,
      show 0-v = min u v - v by rw [cop], ← min_sub_sub_right, sub_self]
  have h := hz.of_sq (b := wild p) VExact.two
  rw [sub_sub] at h
  have hz' := h.of_sq (b := wild p) VExact.two
  rw [← hb] at hd
  have hp := pivot_exact hz'.val hd
  have hb₀ : b ≤ 0 := min_le_left ..
  have hw₀ := wild_nonneg p
  have hx : JExact (1-z) b (2*b - 2*wild p) :=
    ((JExact.one.bound.mono hb₀ (by linarith_grobner only [hb₀,hw₀])).sub
      (hz'.bound.mono (min_le_right ..) (by linarith_grobner only [hb]))).exact hp
  have hi := hx.inv
  rw [sub_right_comm, sub_self] at hi
  have hdet : JExact (det w) (wild p) (-wild p) :=
    (hw.jet.bound.add hw.jet.bound).exact hw.val_det
  have hu : JBound (det w * (1-z)⁻¹) 0 (-wild p) := by
    apply (hdet.mul hi).bound.mono (by linarith_grobner only [hw₀,hb₀])
    exact le_min (by grind only) (by linarith_grobner only [hb₀])
  let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  have h₀ : F.pivot (row w z) = 1-z := by simp [F, bare, Flag.pivot, Flag.β, row]
  have h₁ : F.cross (row w z) = w + w*z := by simp [F, bare, Flag.cross, Flag.α, row]
  have hv : VExact p (F.pivot (row w z)) b := by rwa [h₀]
  have hcross : VBound p (F.cross (row w z)) b := by
    rw [h₁]
    simpa only [zero_add] using hw.jet.val.bound.add_min (hw.jet.val.bound.mul hz'.val.bound)
  have hc := corr_eq hz'.val hv hcross
  change corr w z = (b-b)*_ at hc
  rw [sub_self, zero_mul] at hc
  apply Witness.zero hc F hv.ne
  rw [Flag.slope, h₀, h₁, show (w + w*z)/(1-z) = det w * (1-z)⁻¹ - w by
    rw [← div_eq_mul_inv, div_sub' hp.ne, det]; congr 1; grind only]
  exact hu.sub hw.jet.bound

open Real
variable {b : Bool} {x M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (row w z) = det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M, ← h.left, ← h.right]
  grind only

theorem pivot_err (h : TargetRow w x b F M) (hw : Root w) {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (row w z) - M) t (t - 1) := by
  have he : F.pivot (row w z) - M = (z - x) * (-(F.β 1 : PadicAlgCl p) - w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (norm := grind only)
      (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hr := hw.loss.bound.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by rw [sq, mul_sub, add_sub_cancel]]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith_grobner)).mono
    (le_min le_rfl (le_min (by linarith_grobner) (by linarith_grobner)))

theorem slope (h : TargetRow w x b F M) (hw : Root w)
    {m : ℝ} (hz : JBound (z - x) (m - wild p) (m - wild p - 1)) (ht : wild p < m - wild p) :
    JBound (F.slope (row w z)) (depth p b m) (depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (det w)]
  simpa only [depth, sub_add_cancel] using (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : Root w) {m : ℝ} (hz : JExact (z ^ 2 - ε b) m (m - 1))
    (ht : wild p < m - wild p) (hne : z ^ 2 ≠ ε b) {P : Prop}
    (use : corr w z = vf p b * log p → ‖z ^ 2 - ε b‖ < 1 →
      ∀ F : Flag, penalty F = weightLog b →
      F.pivot (row w z) ≠ 0 → F.cross (row w z) ≠ 0 →
      JBound (F.slope (row w z)) (depth p b m) (depth p b m - 1) → P) : P := by
  have ht' := (wild_nonneg p).trans_lt ht
  refine (exists_near_target hw hz ht).elim fun x' targets => ?_
  refine targets.elim fun F' scales => scales.elim fun M' info => ?_
  have h := info.1
  have hx := info.2
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((vf_le p b).trans_lt ht)
  have hu := h.unit.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine use ?_ ?_ F' h.penalty hp.ne ?_ hs
  · have hc := (hs.val.mono (depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val.bound (
      (wild_nonneg p).trans_lt (sub_pos.mp ht'))
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro p w z t g hw he h₁ h₂ h
  subst t
  have hn (b : Bool) : z ^ 2 ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive cop hz hd hg => rw [hg]; exact witness_inactive hw cop hz hd
  | active b c hz ht hc hd hc₀ hg =>
    refine active_slope hw hz ht (hn b) fun hcorr hcl F hσ hp hne hs => ?_
    exact Witness.mark hcorr (vf_le p.val b) F hp hne b hσ hc₀ (hs.mono hc hd) hg hcl

end Cyclic
end OAI.NumberTheory.Beal
