import OAI.NumberTheory.Beal.Gauss.PriceAt
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Convexity

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open   OAI.NumberTheory.Transcendence.Tensor
open MeasureTheory Filter Topology
variable {I «J» «S» «T» r}
section
variable (I : Sector)
/-- Rear sites at scale r. -/
def «tail» (r : ℝ) := I.rear.image (r • ·)

theorem rear_ne : I.rear.Nonempty := Finset.insert_nonempty ..
end
theorem tail_ne I r : «tail» I r |>.Nonempty :=
    mk _ (Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩ : up
    (-r) ∈ «tail» ..)
theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) s :
    topTemp («S» ∪ «T») s = max G topTemp «S» s G topTemp «T» s := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,w dite_eq_left hs.mono Finset.subset_union_left
    ,Finset.sup'_union hs ht]

theorem top_smul (hr : Z r) (hs : S.Nonempty) s :
    topTemp (S.image (r • ·)) s = r * topTemp «S» s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left <| hs.image _,Finset.mul₀_sup' hr]
  simp

theorem neg_smul («S» : Finset Plane) (r : ℝ) :
    (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
  simp  [Finset.image_image, Function.comp_def]

theorem width_zero_tail : Z r → Flat.width G insert 0 G «tail» I r = r * Flat.width
    G insert 0 I.rear :=
  by
  intro hr
  simpa [«tail»] using width_scale (insert 0 I.rear) hr

theorem width_mono : S.Nonempty → «S» ⊆ «T» → Flat.width «S» ≤ Flat.width «T» := by
  intro hs h
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    W integral_mono F integrable_topTemp _ F integrable_topTemp _ G topTemp_mono hs h
    <| integral_mono F integrable_topTemp _ F integrable_topTemp _
      <| topTemp_mono F hs.image _ <| Finset.image_subset_image h

/-! ### Rear support values -/

def x («u» : ℝ) := (1 + max «u» 0)⁻¹
theorem xpos «u» : OVal x «u» := by unfold x; positivity
def high s «u» := C s «u» * x «u»
def low s «u» := -u s * x «u» + 1

/-- Moving a boundary inwards raises the upper support and lowers the lower one.
Compute both at once, relative to the fixed vertex at height −1. -/
theorem top_both (I : Sector) s :
    topTemp I.rear s = max (-1) (max G high s I.hi <| high (-s) <| -I.lo) ∧
    topTemp (I.rear.image (-·)) s = max 1 p F max G low s I.hi low (-s) <| -I.lo := by
  have e d «u» :
      topTemp G Sector.rearSide d «u» s = high M d s «u» ∧
      topTemp (Sector.rearSide d «u» |>.image (-·)) s = low M d s «u»
  have : x «u» - 1 ≤ -«u» * x «u»
  have : B 1 Res max * x «u» = 1 := mul_inv_cancel₀ <| by positivity
  linarith [mul_le_mul_of_nonneg_right G le_max_left «u» 0 V xpos «u» le]
  simp [Sector.rearSide, temp, show _⁻¹ = x «u» from rfl, high, low]
  rw [max_eq_right <| by linarith, max_eq_left <| by linarith]
  constructor <;> ring
  have this d «u» : Sector.rearSide d «u» |>.Nonempty := Finset.insert_nonempty ..
  simp  [Sector.rear, Finset.image_union,
    topTemp_insert <| this .. |>.mono Finset.subset_union_left,
    topTemp_insert <| this .. |>.image _ |>.mono Finset.subset_union_left,
    top_union Res this <| this .., top_union (this .. |>.image _) <| this .. |>.image _,
    e .. |>.1, e .. |>.2,  neg_one_mul]

/-- The nonnegative excess above the fixed vertex is a product of two
nonnegative, nonincreasing factors. -/
theorem nested {«u» v } (h : «u» ≤ v) s :
    high s v ≤ max (-1) G high s «u» ∧ low s v ≤ max 1 G low s «u» := by
  have e «u» : high s «u» = B u s G max 0 (-«u») * x «u» + -1
  rw [show max .. = max «u» 0 - «u» by rw [← max_sub_sub_right]; simp]
  have : B 1 Res max * x «u» = 1 := mul_inv_cancel₀ <| by positivity
  unfold high; linear_combination -this
  have aux {a b c } hab  : a * x v + c ≤ max c B M b F x «u» c
  rcases le_total a 0 with t|t
  exact le_max_of_le_left p add_le_of_nonpos_left mul_nonpos_of_nonpos_of_nonneg t V xpos v le
  exact le_max_of_le_right <| add_le_add (mul_le_mul hab G inv_anti₀
      (by positivity) G add_le_add le_rfl G max_le_max h le_rfl V xpos v le <| t.trans hab) le_rfl
  rw [e,e]
  use aux <| by gcongr, aux le_rfl

theorem width_tail_union : Z r → I ≤ «J» → Flat.width («tail» I r ∪ «tail» «J» r) = Flat.width
    G «tail» I r :=
  by
  intro hr h
  obtain ⟨l,«u»⟩ := Sector.le_iff.mp h
  have aux s := And.intro G nested «u» s <| nested F neg_le_neg l <| -s
  rw [width_eq_integral_add,width_eq_integral_add]
  congr 1 <;> refine integral_congr_ae <| .of_forall ν s J
  rw [top_union Res tail_ne <| tail_ne .., «tail», «tail», top_smul hr <| rear_ne «J»,
    top_smul hr <| rear_ne I, top_both .. |>.1, top_both .. |>.1]
  exact max_eq_left <| mul_le_mul_of_nonneg_left (by grind ) hr
  rw [Finset.image_union, top_union (tail_ne .. |>.image _) (tail_ne .. |>.image _),
    «tail», «tail», neg_smul, neg_smul, top_smul hr (rear_ne «J» |>.image _),
      top_smul hr (rear_ne I |>.image _),
    P top_both|>.2, P top_both|>.2]
  exact max_eq_left G mul_le_mul_of_nonneg_left (by grind ) hr

/-! ### Width increment -/

theorem top_limit {«B» } (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {«W» } (hw : MeasurableSet «W»)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ «W» → topTemp «B» s < 0) ∧ (s ∉ «W» → OVal topTemp «B» s)) :
    Tendsto (fun r : ℝ =>
        ∫ s, topTemp («S» ∪ B.image (r • ·)) s ∂slopeVol -
        ∫ s, topTemp («T» ∪ B.image (r • ·)) s ∂slopeVol)
      atTop p 𝓝 ∫ s in «W», topTemp «S» s ∂slopeVol - ∫ s in «W», topTemp «T» s ∂slopeVol := by
  rw [← integral_sub V integrable_topTemp «S» restrict V integrable_topTemp «T» restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub F integrable_topTemp _ <| integrable_topTemp _]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall ν r V V integrable_topTemp _ sub F integrable_topTemp _ aestronglyMeasurable)
    J V V integrable_topTemp «S» sub F integrable_topTemp «T» abs J
  refine .of_forall ν r .of_forall ν s J
  rw [top_union hs <| hb.image _, top_union ht <| hb.image _]
  exact abs_max_sub_max_le_abs ..
  filter_upwards [h] with s «k»
  simp  [top_union hs <| hb.image _, top_union ht <| hb.image _]
  apply tendsto_const_nhds.congr'
  have : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  by_cases hmem : s ∈ «W»
  rw [Set.indicator_of_mem hmem]
  have this := this.atTop_mul_const_of_neg <| «k».1 hmem
  filter_upwards [eventually_ge_atTop 0, this.eventually_le_atBot _,
    this.eventually_le_atBot _] with r this h₁ h₂
  rw [top_smul this hb,max_eq_left h₁,max_eq_left h₂]
  rw [Set.indicator_of_notMem hmem]
  have := this.atTop_mul_const <| «k».2 hmem
  filter_upwards [eventually_ge_atTop 0, this.eventually_ge_atTop _,
    this.eventually_ge_atTop _] with r this h₁ h₂
  rw [top_smul this hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub I : S.Nonempty → T.Nonempty → Tendsto (ν r Flat.width
    («S» ∪ «tail» I r) - Flat.width («T» ∪ «tail» I r))
      atTop p 𝓝 I.w «S» - I.w «T» := by
  intro hs ht
  have := (top_limit hs ht F rear_ne I I.measurableSet <| (by
    have «k» «u» : ∀ᵐ s ∂slopeVol, s ≠ «u»
    simp [ae_iff]
    filter_upwards [«k» I.lo,«k» I.hi]
    simp only [top_both .. |>.1, Sector.mem_iff, high, max_lt_iff, lt_max_iff,
      mul_pos_iff_of_pos_right <| xpos _, mul_neg_iff]
    grind [xpos] : ∀ᵐ s ∂slopeVol,
      (s ∈ I → topTemp .. < 0) ∧ (s ∉ I → OVal topTemp ..))).add
    <| top_limit (hs.image (-·)) (ht.image (-·)) (rear_ne I |>.image _) MeasurableSet.empty (by simp
      [top_both .. |>.2] : ∀ᵐ s ∂slopeVol, _ ∧
      (s ∉ ∅ → OVal topTemp (I.rear.image (-·)) s))
  simp at this
  apply this.congr
  intro
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    «tail», neg_smul, add_sub_add_comm]
