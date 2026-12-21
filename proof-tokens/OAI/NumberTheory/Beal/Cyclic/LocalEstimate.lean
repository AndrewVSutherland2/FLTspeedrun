module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Cyclic.Directions
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime]
/-- Slope estimate from the jet Wronskian. -/
theorem JBound.of_wronskian {x y : PadicAlgCl p} {b d : ℝ} (hx : VExact p x b) (hy : VBound p y b)
    (hd : d ≤ 0) (h : ∀ j : Jet p, VBound p (x * j.D y - y * j.D x) (2*b+d)) :
    JBound (y / x) 0 d := by
  rw [div_eq_mul_inv]
  refine ⟨by simpa using hy.mul hx.inv.bound, fun j ↦ ?_⟩
  have hh := (j.proxy hy).mul ((j.proxy hx.bound).inv hx)
  rw [add_neg_cancel] at hh
  rw [hh.der_iff hd]
  have hf := (hx.coe.inv.pow 2).bound.mul (h j)
  rw [Nat.cast_ofNat, mul_neg, neg_add_cancel_left] at hf
  apply hf.congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  grind

namespace Cyclic
namespace Shape
open Spectral
variable {w z : PadicAlgCl p} {t D g : ℝ}
private theorem wronskian (hw : Root w) (hz : JExact z t (t - D))
    (hg : g ≤ -wild p) (hg' : g ≤ wild p - D + |t|) (j : Jet p) :
    VBound p (row w z 0 * j.D (row w z 1) -
      row w z 1 * j.D (row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := wild_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-wild p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -wild p + min 0 t ≤ _ by linarith)).add
    (hwlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · grind

private theorem row_depth (hw : Root w) (hz : VExact p z t) (hne : z ^ 2 ≠ 1) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ wild p ∧
      VBound p (row w z 0) b ∧ VBound p (row w z 1) b ∧
      (VExact p (row w z 0) b ∨ VExact p (row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hw'.mul hz.bound)
  rw [zero_add] at h₁
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hne)
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + w * z) b) := by
    rcases le_total ‖w + w * z‖ ‖1-z‖ with h | h
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h))
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  have h := hw'.mul hb₀
  rw [zero_add] at h
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff, ← hw.val_det.bound_iff,
    ← (hw.val_det.mul hz).bound_iff]
  exact ⟨(hb₁.add h).congr (by unfold det; ring), (hb₁.sub h).congr (by unfold det; ring)⟩

private theorem inactive_aux {q : ℝ} (hq : 1 < q) (hw : Root w)
    (hz : JExact z t (t - D)) (hne : z ^ 2 ≠ 1) (hg : g = -wild p) (hg' : g ≤ wild p - D + |t|) :
    Witness hq w z g := by
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth hw hz.val hne
  have hd : g - 2*(b - min 0 t) ≤ 0 := by linarith [wild_nonneg p]
  have h (j : Jet p) := (wronskian hw hz hg.le hg' j).mono
    (show 2*b + (g - 2*(b - min 0 t)) ≤ _ by linarith)
  rcases he with he | he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (row w z) = row w z 0 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (row w z) = row w z 1 := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (row w z)) b := by rwa [hp]
    apply Witness.zero hq hg (corr_eq hz.val he' (by rwa [hc])) bhi F he'.ne hd
    simpa only [Flag.slope, hc, hp] using JBound.of_wronskian he hy hd h
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (row w z) = row w z 1 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (row w z) = -(row w z 0) := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (row w z)) b := by rwa [hp]
    apply Witness.zero hq hg (corr_eq hz.val he' (by rw [hc]; exact hx.neg)) bhi F he'.ne hd
    rw [Flag.slope, hc, hp, neg_div]
    exact (JBound.of_wronskian he hx hd (fun j ↦ by simpa using (h j).neg)).neg

theorem witness_inactive {q m : ℝ} (hq : 1 < q) (hw : Root w) (hne : z ^ 2 ≠ 1)
    (hz : JExact (z ^ 2) m (m - D)) (hg : g = -wild p)
    (hg' : g ≤ |m| / 2 - D) : Witness hq w z g := by
  have h := hz.of_sq (b := wild p) VExact.two
  rw [sub_sub] at h
  apply inactive_aux hq hw h hne hg
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

open Real
variable {b : Bool} {x M : PadicAlgCl p} {F : Flag}
namespace TargetRow
theorem cross_eq (h : TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (row w z) = det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M, ← h.left, ← h.right]
  ring

theorem pivot_err (h : TargetRow w x b F M) (hw : Root w) {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (row w z) - M) t (t - 1) := by
  have he : F.pivot (row w z) - M = (z - x) * (-(F.β 1 : PadicAlgCl p) - w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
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
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : TargetRow w x b F M) (hw : Root w)
    {m : ℝ} (hz : JBound (z - x) (m - wild p) (m - wild p - 1)) (ht : wild p < m - wild p) :
    JBound (F.slope (row w z)) (depth p b m) (depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (det w)]
  simpa only [depth, sub_add_cancel] using (hz.mul_loss hw.jet_det.bound).div_loss hd
end TargetRow

private theorem active_slope (hw : Root w) {m : ℝ} (hz : JExact (z ^ 2 - ε b) m (m - 1))
    (ht : wild p < m - wild p) (hne : z ^ 2 ≠ ε b) :
    corr w z = vf p b * log p ∧ ‖z ^ 2 - ε b‖ < 1 ∧
    ∃ F : Flag, penalty F = weightLog b ∧
      F.pivot (row w z) ≠ 0 ∧ F.cross (row w z) ≠ 0 ∧
      JBound (F.slope (row w z)) (depth p b m) (depth p b m - 1) := by
  have ht' := (wild_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz ht
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((vf_le p b).trans_lt ht)
  have hu := h.unit.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val.bound (by linarith [wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm
end Shape

open Shape
theorem localBridge : LocalBridge := by
  intro p q hq w z t g hw he h₁ h₂ h
  subst t
  have hn (b : Bool) : z ^ 2 ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz hg hd => exact witness_inactive hq hw h₁ hz hg hd
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (vf_le p.val b) F hp hne
      (hσ.ge.trans' (weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
end Cyclic
end OAI.NumberTheory.Beal
