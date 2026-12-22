-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Convexity

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}
/-- Rear sites at scale r. -/
def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)
theorem mem_tail I r : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩
theorem rear_ne (I : Sector) : I.rear.Nonempty := Finset.insert_nonempty ..
theorem tail_ne I r : (tail I r).Nonempty := ⟨_,mem_tail ..⟩
theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) s :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left <| hs.mono <|
    Finset.subset_union_left
    ,Finset.sup'_union hs ht]

theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) s :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left <| hs.image _,Finset.mul₀_sup' hr]
  simp

theorem neg_smul (S : Finset Plane) (r : ℝ) :
    (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
  simp  [Finset.image_image, Function.comp_def, smul_neg]

theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  rw [width_eq_integral_add,width_eq_integral_add,neg_smul,
    funext <| top_smul hr hs,funext <| top_smul hr <| hs.image _,
    integral_const_mul,integral_const_mul,mul_add]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 <| tail I r) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr <| Finset.insert_nonempty 0 I.rear

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) <| topTemp_mono hs h)
    <| integral_mono (integrable_topTemp _) (integrable_topTemp _)
      <| topTemp_mono (hs.image _) <| Finset.image_subset_image h

/-! ### Rear support values -/

def x (u : ℝ) := (1 + max u 0)⁻¹
theorem xpos u : 0 < x u := by unfold x; positivity
def high s u := (s-u) * x u
def low s u := -(s+1) * x u + 1

/-- Moving a boundary inwards raises the upper support and lowers the lower one.
Compute both at once, relative to the fixed vertex at height −1. -/
theorem top_both (I : Sector) s :
    topTemp I.rear s = max (-1) (max (high s I.hi) <| high (-s) <| -I.lo) ∧
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) <| low (-s) <| -I.lo) := by
  have e d u :
      topTemp (Sector.rearSide d u) s = high (d*s) u ∧
      topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u
  have h : x u - 1 ≤ -u * x u
  have k : (1 + max ..) * x u = 1 := mul_inv_cancel₀ <| by positivity
  linarith [mul_le_mul_of_nonneg_right (le_max_left u 0) (xpos u).le]
  simp [Sector.rearSide, temp, show (1 + max ..)⁻¹ = x u from rfl, high, low]
  rw [max_eq_right <| by linarith, max_eq_left <| by linarith]
  constructor <;> ring
  have h d u : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  simp only [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert <| (h ..).mono Finset.subset_union_left,
    topTemp_insert <| ((h ..).image _).mono Finset.subset_union_left,
    top_union (h ..) <| h .., top_union ((h ..).image _) <| (h ..).image _,
    (e ..).1, (e ..).2, temp_neg, temp_up, neg_neg, one_mul, neg_one_mul, and_self]

/-- The nonnegative excess above the fixed vertex is a product of two
nonnegative, nonincreasing factors. -/
theorem nested {u v } (h : u ≤ v) s :
    high s v ≤ max (-1) (high s u) ∧ low s v ≤ max 1 (low s u) := by
  have e u : high s u = (s+1 + max 0 (-u)) * x u + -1
  rw [show max .. = max u 0 - u by rw [← max_sub_sub_right]; simp]
  have k : (1 + max ..) * x u = 1 := mul_inv_cancel₀ <| by positivity
  unfold high; linear_combination -k
  have aux {a b c } (hab : a ≤ b) : a * x v + c ≤ max c (b * x u + c)
  rcases le_total a 0 with t|t
  exact le_max_of_le_left <| add_le_of_nonpos_left <| mul_nonpos_of_nonpos_of_nonneg t (xpos v).le
  exact le_max_of_le_right <| add_le_add (mul_le_mul hab (inv_anti₀ (by positivity) <| add_le_add
    le_rfl <| max_le_max h le_rfl) (xpos v).le <| t.trans hab) le_rfl
  rw [e,e]
  use aux <| by gcongr, aux le_rfl

theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have aux s := And.intro (nested u s) <| nested (neg_le_neg l) <| -s
  rw [width_eq_integral_add,width_eq_integral_add]
  congr 1 <;> refine integral_congr_ae <| .of_forall fun s => ?_
  rw [top_union (tail_ne ..) <| tail_ne .., tail, tail, top_smul hr <| rear_ne J,
    top_smul hr <| rear_ne I, (top_both ..).1, (top_both ..).1]
  exact max_eq_left <| mul_le_mul_of_nonneg_left (by grind ) hr
  rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _),
    tail, tail, neg_smul, neg_smul, top_smul hr ((rear_ne J).image _),
      top_smul hr ((rear_ne I).image _),
    (top_both _ _).2, (top_both _ _).2]
  exact max_eq_left (mul_le_mul_of_nonneg_left (by grind [aux s]) hr)

/-! ### Width increment -/

theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k u : ∀ᵐ s ∂slopeVol, s ≠ u
  simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] 
  simp only [(top_both ..).1, Sector.mem_iff, high, max_lt_iff, lt_max_iff,
    mul_pos_iff_of_pos_right <| xpos _, mul_neg_iff]
  grind [xpos]

theorem top_limit {B } (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W } (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        ∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol -
        ∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol)
      atTop <| 𝓝 <| ∫ s in W, topTemp S s ∂slopeVol - ∫ s in W, topTemp T s ∂slopeVol := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) <| integrable_topTemp _]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun r => ((integrable_topTemp _).sub <| integrable_topTemp _).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub <| integrable_topTemp T).abs ?_
  refine .of_forall fun r => .of_forall fun s => ?_
  rw [top_union hs <| hb.image _, top_union ht <| hb.image _]
  exact abs_max_sub_max_le_abs ..
  filter_upwards [h] with s k
  simp  [top_union hs <| hb.image _, top_union ht <| hb.image _]
  apply tendsto_const_nhds.congr'
  have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  by_cases hmem : s ∈ W
  rw [Set.indicator_of_mem hmem]
  have hr := hr.atTop_mul_const_of_neg <| k.1 hmem
  filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot _,
    hr.eventually_le_atBot _] with r hr h₁ h₂
  rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
  rw [Set.indicator_of_notMem hmem]
  have hr := hr.atTop_mul_const <| k.2 hmem
  filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop _,
    hr.eventually_ge_atTop _] with r hr h₁ h₂
  rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub I (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop <| 𝓝 <| I.w S - I.w T := by
  have h := (top_limit hs ht (rear_ne I) I.measurableSet <| sign_up I).add
    <| top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty (by simp
      [(top_both ..).2] : ∀ᵐ s ∂slopeVol, (s ∈ ∅ → topTemp .. < 0) ∧
      (s ∉ ∅ → 0 < topTemp (I.rear.image (-·)) s))
  simp at h
  apply h.congr
  intro 
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    tail, neg_smul, add_sub_add_comm]
end OAI.NumberTheory.Beal.Cone.Proof
