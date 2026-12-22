module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Cone.Convexity

import OAI.Arithmetic

public noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

/-- Rear sites at scale r. -/
@[expose] def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)

theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩

private theorem rear_ne (I : Sector) : I.rear.Nonempty := Finset.insert_nonempty ..

theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩

private theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]

private theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp

private theorem neg_smul (S : Finset Plane) (r : ℝ) :
    (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
  simp only [Finset.image_image, Function.comp_def, smul_neg]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using Flat.width_scale (insert 0 I.rear) hr

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))

/-! ### Rear support values -/

private def x (u : ℝ) := (1 + max u 0)⁻¹

private theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity

private def high (s u : ℝ) := (s-u) * x u
private def low (s u : ℝ) := -(s+1) * x u + 1

/-- Moving a boundary inwards raises the upper support and lowers the lower one.
Compute both at once, relative to the fixed vertex at height −1. -/
private theorem top_both (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) ∧
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) :
      topTemp (Sector.rearSide d u) s = high (d*s) u ∧
      topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    have h : x u - 1 ≤ -u * x u := by
      have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
      linarith_grobner [mul_le_mul_of_nonneg_right (le_max_left u 0) (xpos u).le]
    simp [Sector.rearSide, temp, show (1 + max u 0)⁻¹ = x u from rfl, high, low]
    rw [max_eq_right (by linarith_grobner), max_eq_left (by linarith_grobner)]
    constructor <;> grobner
  have h (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  simp only [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((h ..).mono Finset.subset_union_left),
    topTemp_insert (((h ..).image _).mono Finset.subset_union_left),
    top_union (h ..) (h ..), top_union ((h ..).image _) ((h ..).image _),
    (e _ _).1, (e _ _).2, temp_neg, temp_up, neg_neg, one_mul, neg_one_mul, and_self]

/-- The nonnegative excess above the fixed vertex is a product of two
nonnegative, nonincreasing factors. -/
private theorem nested {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) ∧ low s v ≤ max 1 (low s u) := by
  have hx : x v ≤ x u := inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))
  have e (u) : high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
    rw [show max 0 (-u) = max u 0 - u by rw [← max_sub_sub_right]; simp]
    have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
    rw [show s + 1 + (max u 0 - u) = (s - u) + (1 + max u 0) by
      rw [← add_sub_assoc, ← add_assoc, add_sub_right_comm, add_sub_right_comm, add_assoc],
      add_mul, k, add_assoc, add_neg_cancel, add_zero, high]
  have aux {a b c : ℝ} (hab : a ≤ b) : a * x v + c ≤ max c (b * x u + c) := by
    rcases le_total a 0 with t|t
    · exact le_max_of_le_left (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg t (xpos v).le))
    · exact le_max_of_le_right (add_le_add (mul_le_mul hab hx (xpos v).le (t.trans hab)) le_rfl)
  rw [e,e]
  exact ⟨aux (by gcongr), aux le_rfl⟩

-- The support maximum includes the common fixed vertex. A bound on each
-- moving vertex relative to that vertex is enough to compare the maxima.
private theorem compare_support {v a b x y : ℝ} (ha : a ≤ max v x) (hb : b ≤ max v y) :
    max v (max a b) ≤ max v (max x y) :=
  max_le (le_max_left ..) (max_le
    (ha.trans (max_le_max le_rfl (le_max_left ..)))
    (hb.trans (max_le_max le_rfl (le_max_right ..))))

theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  rw [width_eq_integral_add,width_eq_integral_add]
  congr 1 <;> refine integral_congr_ae (.of_forall fun s => ?_)
  · rw [top_union (tail_ne ..) (tail_ne ..), tail, tail, top_smul hr (rear_ne J),
      top_smul hr (rear_ne I), (top_both _ _).1, (top_both _ _).1]
    exact max_eq_left (mul_le_mul_of_nonneg_left
      (compare_support (nested u s).1 (nested (neg_le_neg l) (-s)).1) hr)
  · rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _),
      tail, tail, neg_smul, neg_smul, top_smul hr ((rear_ne J).image _),
        top_smul hr ((rear_ne I).image _),
      (top_both _ _).2, (top_both _ _).2]
    exact max_eq_left (mul_le_mul_of_nonneg_left
      (compare_support (nested u s).2 (nested (neg_le_neg l) (-s)).2) hr)

/-! ### Width increment -/

private theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := Measure.ae_ne slopeVol _
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [(top_both _ _).1]
  exact ⟨fun ⟨a,b⟩ => max_lt neg_one_lt_zero (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (b.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (a.lt_of_ne l.symm))) (xpos _))),
    fun n => lt_max_of_lt_right ((lt_or_ge s I.lo).elim
      (fun h => lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg h)) (xpos _)))
      fun h => lt_max_of_lt_left (mul_pos
        (sub_pos.mpr (not_le.mp fun k => n ⟨h,k⟩)) (xpos _)))⟩

private theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by simp [(top_both _ _).2]
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    tail, neg_smul, add_sub_add_comm]

end OAI.NumberTheory.Beal.Cone.Proof
