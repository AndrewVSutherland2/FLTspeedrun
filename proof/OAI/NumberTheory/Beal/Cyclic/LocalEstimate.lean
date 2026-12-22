module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.Gain

import OAI.Arithmetic
import OAI.NumberTheory.Beal.Cyclic.Directions
import OAI.NumberTheory.Beal.Jets.Peel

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
theorem witness_inactive {u v : ℝ} (hw : Root w) (cop : min u v = 0)
    (hz : JExact ((z^2)^2) (u-v) (u-v - (u+v)/4))
    (hd : VExact p ((z^2)^2-1) (0-v)) : Witness w z 0 (-wild p) := by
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
open scoped Matrix

/-- For the axes use z itself. For the diagonals use the slope s of the row,
which satisfies s² − 1 = −2(z² + 1)/(1 − z)². In both cases peeling a square
chooses the flag and gives an exact order for its slope. -/
private theorem active_flag {b : Bool} (hw : Root w) {m : ℝ}
    (hz : JExact (z ^ 2 - ε b) m (m - 1)) (hu : JExact z 0 (0-1))
    (ht : wild p < m - wild p) :
    ∃ F : Flag, F.penalty = weightLog b ∧
      VExact p (F.pivot (row w z)) (vf p b) ∧
      JExact (F.slope (row w z)) (depth p b m) (depth p b m - 1) := by
  have H : wild p < m := sub_pos.mp ((wild_nonneg p).trans_lt ht)
  have h₂ : JExact (2:PadicAlgCl p) (wild p) (wild p - 1) := JExact.two_of VExact.two
  cases b
  · change JExact (z^2 - -1) _ _ at hz
    rw [sub_neg_eq_add] at hz
    have ha : JExact ((1-z)^2) (wild p) (wild p - 1) := by
      rw [show (1-z)^2 = -(2*z) + (z^2+1) by grind only]
      have h := (h₂.mul_loss hu).neg
      rw [add_zero] at h
      exact (h.add_of_lt hz.bound H).mono (le_min le_rfl (sub_le_sub_right H.le _))
    have hp : VExact p (1-z) (wild p/2) := by simpa using ha.val.of_pow (by decide)
    have hs : JExact (((w + w*z)/(1-z))^2 - 1) m (m-1) := by
      rw [div_pow, div_sub_one ha.val.ne, ← mul_one_add, mul_pow, hw.sq,
        show -1*(1+z)^2 - (1-z)^2 = -2*(z^2+1) by grind only]
      simpa only [add_sub_cancel_left] using (h₂.neg.mul_loss hz).div_loss ha
    rcases hs.peel_sq_one h₂.val H ht.le with h | h
    · rw [div_sub_one hp.ne] at h
      refine ⟨bare !![1,1;0,1] (by simp [Matrix.det_fin_two]), ?_, ?_⟩
      · norm_num [Flag.penalty, Flag.α, bare, weightLog]
      · simpa [Flag.slope, Flag.pivot, Flag.cross, Flag.α, Flag.β, bare, row, depth, vf,
          mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
          using And.intro hp h
    · rw [div_add_one hp.ne, ← sub_neg_eq_add, neg_sub] at h
      refine ⟨bare !![1,-1;0,1] (by simp [Matrix.det_fin_two]), ?_, ?_⟩
      · norm_num [Flag.penalty, Flag.α, bare, weightLog]
      · simpa [Flag.slope, Flag.pivot, Flag.cross, Flag.α, Flag.β, bare, row, depth, vf,
          mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
          using And.intro hp h
  · have far {a : PadicAlgCl p} (h : JExact a (m-wild p) (m-wild p-1)) :
        JExact (2+a) (wild p) (wild p-1) :=
      (h₂.add_of_lt h.bound ht).mono (le_min le_rfl (sub_le_sub_right ht.le _))
    rcases hz.peel_sq_one h₂.val H ht.le with h | h
    · have hp := hw.loss.mul_loss (far h)
      rw [zero_add, show w*(2+(z-1)) = w+w*z by grind only] at hp
      refine ⟨bare !![0,1;-1,0] (by simp [Matrix.det_fin_two]), ?_, ?_⟩
      · norm_num [Flag.penalty, Flag.α, bare, weightLog]
      · simpa [Flag.slope, Flag.pivot, Flag.cross, Flag.α, Flag.β, bare, row, depth, vf,
          two_mul, ← sub_sub, add_comm (w*z)] using And.intro hp.val (h.div_loss hp)
    · have hp := far h.neg
      rw [show 2 + -(z+1) = 1-z by grind only] at hp
      have hs := hw.loss.mul_loss h
      rw [zero_add, mul_add, mul_one, add_comm (w*z)] at hs
      refine ⟨bare !![1,0;0,1] (by simp [Matrix.det_fin_two]), ?_, ?_⟩
      · norm_num [Flag.penalty, Flag.α, bare, weightLog]
      · simpa [Flag.slope, Flag.pivot, Flag.cross, Flag.α, Flag.β, bare, row, depth, vf,
          two_mul, ← sub_sub, add_comm (w*z)] using And.intro hp.val (hs.div_loss hp)

theorem witness_active {b : Bool} (hw : Root w) {t c : ℝ} (ht : 5 ≤ t)
    (hz : JExact (z ^ 2 - ε b) (t-wild p) (t-wild p-1))
    (hc : c ≤ depth p b (t-wild p)) (hd : c * (4/5) ≤ depth p b (t-wild p)-1)
    (hc₀ : 0 < c) : Witness w z t (2*vf p b + c*unitGain b) := by
  have hm : wild p < t-wild p-wild p := by linarith_grobner only [ht, wild_le p]
  have hu : JExact z 0 (0-1) := by
    have h : JExact (ε b : PadicAlgCl p) 0 0 := by cases b; exact JExact.one.neg; exact .one
    have hsq : JExact (z^2) 0 (0-0) := by
      have h' := h.add_of_lt hz.bound (by linarith_grobner only [ht, wild_le p])
      rw [add_sub_cancel] at h'
      exact h'.mono (le_min (sub_self _).le (by linarith_grobner only [ht, wild_le p]))
    have h' := hsq.of_sq (b := wild p) VExact.two
    rw [zero_div, sub_zero] at h'
    exact h'.mono (sub_le_sub_left (wild_le p) _)
  obtain ⟨F, hσ, hp, hs⟩ := active_flag hw hz hu hm
  have hx := (hs.val.bound.mono (hc₀.le.trans hc)).mul hp.bound
  rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hx
  refine Witness.mark (by linarith_grobner only [ht]) ?_ (vf_le p b) F hp.ne ?_
    b hσ hc₀ (hs.bound.mono hc hd) rfl
  · simpa using corr_eq hu.val hp hx
  · exact fun h ↦ hs.val.ne (by rw [Flag.slope, h, zero_div])

end Shape
end Cyclic
end OAI.NumberTheory.Beal
