import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
-- From OAI/NumberTheory/Beal/Cone/Rear.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/Back.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/Entropy.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Proof
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter Topology
section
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
    topTemp (I.rear.image (-·)) s = max 1 (max G low s I.hi <| low (-s) <| -I.lo) := by
  have e d «u» :
      topTemp G Sector.rearSide d «u» s = high M d s «u» ∧
      topTemp (Sector.rearSide d «u» |>.image (-·)) s = low M d s «u»
  have h : x «u» - 1 ≤ -«u» * x «u»
  have «k» : B 1 Res max * x «u» = 1 := mul_inv_cancel₀ <| by positivity
  linarith [mul_le_mul_of_nonneg_right G le_max_left «u» 0 V xpos «u» le]
  simp [Sector.rearSide, temp, show _⁻¹ = x «u» from rfl, high, low]
  rw [max_eq_right <| by linarith, max_eq_left <| by linarith]
  constructor <;> ring
  have h d «u» : Sector.rearSide d «u» |>.Nonempty := Finset.insert_nonempty ..
  simp  [Sector.rear, Finset.image_union,
    topTemp_insert <| h .. |>.mono Finset.subset_union_left,
    topTemp_insert <| h .. |>.image _ |>.mono Finset.subset_union_left,
    top_union Res h <| h .., top_union (h .. |>.image _) <| h .. |>.image _,
    e .. |>.1, e .. |>.2,  neg_one_mul]

/-- The nonnegative excess above the fixed vertex is a product of two
nonnegative, nonincreasing factors. -/
theorem nested {«u» v } (h : «u» ≤ v) s :
    high s v ≤ max (-1) G high s «u» ∧ low s v ≤ max 1 G low s «u» := by
  have e «u» : high s «u» = B u s G max 0 (-«u») * x «u» + -1
  rw [show max .. = max «u» 0 - «u» by rw [← max_sub_sub_right]; simp]
  have «k» : B 1 Res max * x «u» = 1 := mul_inv_cancel₀ <| by positivity
  unfold high; linear_combination -«k»
  have aux {a b c } hab  : a * x v + c ≤ max c B M b F x «u» c
  rcases le_total a 0 with t|t
  exact le_max_of_le_left <| add_le_of_nonpos_left <| mul_nonpos_of_nonpos_of_nonneg t V xpos v le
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
    top_both _ _|>.2, top_both _ _|>.2]
  exact max_eq_left G mul_le_mul_of_nonneg_left (by grind ) hr

/-! ### Width increment -/

theorem top_limit {«B» } (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {«W» } (hw : MeasurableSet «W»)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ «W» → topTemp «B» s < 0) ∧ (s ∉ «W» → OVal topTemp «B» s)) :
    Tendsto (fun r : ℝ =>
        ∫ s, topTemp («S» ∪ B.image (r • ·)) s ∂slopeVol -
        ∫ s, topTemp («T» ∪ B.image (r • ·)) s ∂slopeVol)
      atTop <| 𝓝 <| ∫ s in «W», topTemp «S» s ∂slopeVol - ∫ s in «W», topTemp «T» s ∂slopeVol := by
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
  have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  by_cases hmem : s ∈ «W»
  rw [Set.indicator_of_mem hmem]
  have hr := hr.atTop_mul_const_of_neg <| «k».1 hmem
  filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot _,
    hr.eventually_le_atBot _] with r hr h₁ h₂
  rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
  rw [Set.indicator_of_notMem hmem]
  have hr := hr.atTop_mul_const <| «k».2 hmem
  filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop _,
    hr.eventually_ge_atTop _] with r hr h₁ h₂
  rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub I : S.Nonempty → T.Nonempty → Tendsto (ν r Flat.width
    («S» ∪ «tail» I r) - Flat.width («T» ∪ «tail» I r))
      atTop (𝓝 <| I.w «S» - I.w «T») := by
  intro hs ht
  have h := (top_limit hs ht F rear_ne I I.measurableSet <| (by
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
  simp at h
  apply h.congr
  intro
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    «tail», neg_smul, add_sub_add_comm]
end
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Classical
section
section
variable {L «X» t} {b₀ b₁ bm : Body L «X»}
abbrev mix (t : ℝ) (a : Plane × Plane) := C 1 t • a.1 + t • a.2

theorem slide_ord [Finite «X»] : Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ C 1 t * b₀.ord + t
    * b₁.ord :=
  by
  intro hs ht
  let localVal := 1-t
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ : ∃ (I : Type) (_ : Finite I) (D :
      Layout ..)
    (u₀ u₁ um : «X» → I → L.K) (d₀ d₁ : I → L.K),
    b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
    bm.Gen ⟨I, D.map <| mix t, um⟩ ∧
    (R x i u₀ x i = um x i * d₀ i) ∧ (R x i u₁ x i = um x i * d₁ i) ∧
    D.Pure d₀ ∧ D.Pure d₁ ∧ (Q i d₀ i ≠ 0) ∧ (Q i d₁ i ≠ 0) ∧
    Q i localVal * Real.log w L.av d₀ i + t * Real.log w L.av d₁ i = 0
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,Function.const _ 1,Function.const _ 1,J,J,J,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    simpa [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl] using b.out_gen
    simpa [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl] using b.out_gen
    simpa  [← Layout.map_comp, (by funext ; simp [diag, ← add_smul] : mix t ∘ diag = id)] using
      b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨«J»,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨_,inferInstance,_,ν x tmul F u₀ x <| u₀' x,
      ν x tmul F u₁ x <| u₁' x, ν x tmul F um x <| um' x,
      _,_,J,J,J,J,J,h₀.tmul h₀',h₁.tmul h₁',
      ν i mul_ne_zero F n₀ _ <| n₀' _,ν i mul_ne_zero F n₁ _ <| n₁' _,J⟩
    simp; exact g₀.add g₀'
    simp; exact g₁.add g₁'
    simp; exact gm.add gm'
    intro x i; simp  [e₀,e₀']; exact mul_mul_mul_comm ..
    intro x i; simp  [e₁,e₁']; exact mul_mul_mul_comm ..
    intro i
    simp
    rw [Real.log_mul w L.av.ne_zero n₀ _ <| L.av.ne_zero <| n₀' _,
        Real.log_mul w L.av.ne_zero n₁ _ <| L.av.ne_zero <| n₁' _]
    linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,_,_,_,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      ν x e₀ _, ν x e₁ _, h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,_,u₀,u₁,um,d₀,d₁,J,J,J,e₀,e₁,h₀.map f,h₁.map f,h⟩
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₀.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def] using g₁.map _
    simpa  [Body.shift, Fam.map, ← Layout.map_comp, Function.comp_def, f,
      mix, add_add_add_comm] using gm.map _
  | @leg «X» I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let «u» (c : I → L.K) x i := c i * f i x
    have e c x i : «u» c x i = «u» cm x i * (c i / cm i)
    grind
    refine ⟨I,inferInstance,.atom (a,p) _,_,_,_,_,_,J,J,J,e c₀,e c₁,
      Layout.at_atom _ _ |>.pure,Layout.at_atom _ _ |>.pure,
      ν i div_ne_zero F n₀ _ <| nm _,ν i div_ne_zero F n₁ _ <| nm _,J⟩
    simp; exact g₀.atSite a
    simp; exact g₁.atSite p
    simp; exact gm.atSite _
    intro i
    simp
    rw [Real.log_div w L.av.ne_zero n₀ i <| L.av.ne_zero <| nm i,
        Real.log_div w L.av.ne_zero n₁ i <| L.av.ne_zero <| nm i]
    linear_combination -h i
  let := Fintype.ofFinite «X»
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let «T» («u» : «X» → I → L.K) i := ∑ᶠ x, «u» x i
  have et {«u» d } (e : R x i «u» x i = um x i * d i) : «T» «u» = «T» um * d
  funext ; simp  [«T»,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real .. ≤ localVal * L.price.real _ F «T» u₀ + t * L.price.real _ F «T» u₁
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h
end
variable {L «X» Y «Z»}
section
variable {b c : Body L «X»}
  {t «u»}

/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int «u») A
    (e : R x j t.coeff x j = S i u.coeff x i * A (i,j))
    {d : ℝ} : L.price.val F u.lay.prod t.lay A ≤ ↑d → b.FrameLE c d := by
  intro hd Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord w s.out_gen.add ht.comap f <| hs.add_right _,
    ← val_ord w s.out_gen.add c.out_gen.comap f <| hs.add_right _]
  apply le_trans _ <| add_le_add w val_le_of_sim V Fam.sim_refl s.out tmul F hu.comap f hd
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (ν p ((p.1.1,p.2),(p.2,p.1.2))) _ J Res Layout.pure_const
    (k map_one _ |>.le) J
  exact fun _ _ _ h => receipt ⟨h.1.1,h.2⟩ h.2 h.1.2
  intro
  let := Fintype.ofFinite Y
  simp only [mul_one,tmul_apply,Fam.total_apply,  e,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite «X»] (hc : c.Sep) (b : Body ..) : E d b.FrameLE c d := by
  obtain ⟨«V»,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine mk _ frame_contract b.out_gen hs (Fam.view .. |>.tmul b.out).total J
    <| L.price.val_le_real ..
  simp [ Fam.total_view_tmul_encode b.out hV ..]

theorem frame_shift {d } (h : b.FrameLE c d) a :
    b.shift a |>.FrameLE F c.shift a d := by
  intro Y _ _ f s hs
  have «k» := h f _ <| hs.shift <| -a
  rw [← ord_shift _ a, ← ord_shift B _ F c.comap f a] at «k»
  simpa using «k»

theorem frame_sum {I } s {b c : I → Body L «X»} {d : I → ℝ}
    (h : Local i s V b i FrameLE F c i <| d i) :
    fee i  s b i |>.FrameLE fee i  s c i <| fee i  s d i := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i <| by simp).add <| ih μ j hj by
      apply h j
      simp [hj]
section
variable {I}
  {«M» N : Leg L «X»} {f g : I → «X» → L.K} {a p}

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : Q i g i ∈ N.space) (e : R i x f i x = g i x * d i)
    {r : ℝ} (hr : soft G dist a p (logBot <| L.av <| d ·) ≤ ↑r) :
    M.atSite p |>.FrameLE F N.atSite a r := by
  have hLocal : L.price.val W Layout.wire a p I (ν v if v.1 = v.2 then d v.1 else 0) =
    soft G dist a p (logBot <| L.av <| d ·)
  rw [(by
    funext mk x y
    simp [ite_and, eq_comm] : (ν v if v.1 = v.2 then d v.1 else 0) =
      S i d i • (if · = (i,i) then 1 else 0)), L.price.direct (s := {a,p}) <| by simp]
  simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  exact Layout.supp_prod .. |>.trans <| Set.union_subset
    (Layout.supp_atom .. |>.trans <| by simp)
    <| Layout.supp_atom .. |>.trans <| by simp
  intro c hc i j v «w» h hv hw
  have ev : v = (i,i) := Classical.byContradiction ν h by
    apply hv
    simp [h]
  have ew : «w» = (j,j) := Classical.byContradiction ν h by
    apply hw
    simp [h]
  subst v «w»
  simp at hc
  exact hc.elim h.1 h.2
  apply frame_contract F hf.atSite p (by
    obtain ⟨_,_,h⟩ := N.exists_gen
    exact N.atSite a |>.out_gen.sim V h.atSite a mem |>.trans <| h.sim a hg) _ _
        <| hLocal.trans_le hr
  simp [e]

theorem leg_discount a «u» (hu : «u» ≠ 0) (h : Local f M.space «u» • f ∈ N.space) :
    M.atSite a |>.FrameLE F N.atSite a <| -Real.log F L.av «u» := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply send hf _ (h _ <| hf.mem ·)
  intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  rw [dist_self,soft_zero,map_inv₀,
    logBot_of_ne_zero <| inv_ne_zero <| L.av.ne_zero hu, Real.log_inv]
  exact Finset.sup_le μ _ _ le_rfl
variable [Finite «X»]

theorem wire [Fintype I] (hg : M.Gen f) (v : «X» → Y)
    (hv : R x x' v x = v x' → Q i f i x = f i x')
    (s : I → ℝ) (hs : R i x L.av G f i x ≤ Real.exp (-s i)) (hne : a ≠ p) :
    tap L a v + M.atSite p |>.FrameLE W tap L a v
      <| dist a p * Real.log S i Real.exp (-s i / dist a p) := by
  suffices h : V M.atSite p FrameLE (Leg.tap L v |>.atSite a)
      _ by
    simpa using h.add_left <| tap L a v
  choose d hd using ν i L.core.onto _ <| Real.exp_pos _
  apply send hg d (g := μ i x f i x / d i)
  refine ν i ⟨ν x L.core.mem_int.mpr J, by
    intro x y h
    simp  [hv x y h]⟩
  simpa [hd] using V div_le_one F Real.exp_pos _ mpr <| hs ..
  intro i x; rw [div_mul_cancel₀]
  apply L.av.ne_zero_iff.mp
  rw [hd]; positivity
  simp  [hd]
  cases isEmpty_or_nonempty I
  rw [soft_empty]; exact bot_le
  exact (by
    simp only [soft, ite_eq_right <| dist_ne_zero.mpr hne, scaleBot_coe,expBot_coe,div_eq_inv_mul]
    rw [logBot_of_ne_zero <| by positivity,scaleBot_coe] : soft ..
        = ↑(_ * Real.log ..)).le

theorem frame_tap [Finite Y] [Nonempty Y] (v : «X» → Y) a p :
    tap L p v |>.FrameLE W tap L a v <| dist a p * Real.log F Nat.card Y := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  apply send Leg.gen_tap G Function.const _ 1 Leg.gen_tap.mem
  simp
  simp [soft_const]
end
section
variable {b c d : Body L «X»}

/-- `b` holds `c`, i.e., absorbs a copy. -/
def Holds (b c : Body L «X»)  := b+c ≤ b
section
variable (h : Holds b c)
include h
theorem Holds.eq : b+c = b := le_antisymm h <| b.le_add c
theorem Holds.mono (hd : d ≤ c) : Holds b d := add_le_add le_rfl hd |>.trans h
theorem Holds.left d : Holds B d b c := by rw [Holds,add_assoc,h.eq]

theorem Holds.right d : Holds B b d c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (f : Y → «X») : Holds F b.comap f <| c.comap f := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift p : Holds F b.shift p <| c.shift p := by
  rw [Holds,← add_shift,h.eq]
end
variable [Finite «X»] {p «S»} {f : «X» → Y}
theorem holds_view {«V»: View Plane «X»}: Holds G view L «V» <| view L «V» := view_add_self .. |>.le
theorem holds_taps : Holds W taps L «S» f <| taps L «S» f := holds_view
theorem Holds.sep : Holds b c → c.Sep → b.Sep := μ h hc h.eq ▸ hc.add_left _

theorem Holds.union {«T» } (h : Holds b <| taps L «S» f) («k» : Holds b <| taps L «T» f) :
    Holds b <| taps L («S» ∪ «T») f := by
  rw [taps_union]; rwa [Holds,← add_assoc,h.eq]
variable {g g' : «X» → «Z»}

/-- On-site interchange under side information. -/
theorem Holds.swap (h : Holds b <| taps L «S» f)
    (he : R x y f x = f y → (g x = g y ↔ g' x = g' y)) : b + taps L «S» g = b + taps L «S» g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (b + view L ·)
  ext p x y
  simp  [ ← imp_and]
  exact imp_congr_right k and_congr_right <| he x y

theorem Holds.swap_tap (h : Holds b <| tap L p f)
    (he : R x y f x = f y → (g x = g y ↔ g' x = g' y)) : b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

theorem taps_congr  (he: R x y f x = f y ↔ g x = g y) : taps L «S» f = taps L «S» g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl μ x y he .. |>.mpr)
    <| taps_mono _ Finset.Subset.rfl μ x y he .. |>.mp

theorem taps_split {I : Type} [Fintype I] {«Z» : I → Type} (g : Q i «X» → «Z» i)
    (h : R x y f x = f y ↔ Q i g i x = g i y) : taps L «S» f = S i taps L «S» F g i := by
  simp  [taps, ← view_join]
  apply congrArg
  ext
  simpa only [View.rel_copies,h,View.rel_join] using forall_comm

theorem taps_insert p «S» (f : «X» → Y) :
    taps L G insert p «S» f = tap L p f + taps L «S» f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]
end

variable [Finite «X»] [Nonempty «X»] {b : Body L «X»}
  {a}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}

abbrev mixed (b : Body ..) (c : Body ..) (f : «X» → Y) p   :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p ν x x.2 - f x.1
section
variable (hb : b.Sep) (hc : Holds c <| tap L a id) (f)
include hb hc

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
theorem anchor
    {p z } : a + z = p → (mixed b F c.shift z f p).ord = (b + tap L p f).ord + c.ord := by
  intro e
  have h := hc.shift z
  rw [shift_tap,e] at h
  have «k» := h.comap Prod.snd |>.left <| b.comap Prod.fst
  rw [comap_tap,Function.id_comp] at «k»
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod F hb.add_right _ <| h.sep <| sep_tap _, ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
theorem two_anchors
    {p } {r : ℝ} : 1 < r → G Holds c W tap L (p - r • C p a) id → (b + tap L p f).ord + c.ord ≤
        (mixed b c f p).ord :=
  by
  intro hr hc'
  let t := r⁻¹
  have hr0  := one_pos.trans hr
  have ht  := inv_lt_one_of_one_lt₀ hr
  have h := slide_ord (by
    have «k» := Slide.refl c (t := t).shift 0 <| r • C p a
    rw [shift_zero,smul_zero, inv_smul_smul₀ hr0.ne'] at «k»
    exact V V Slide.refl _ add F k.comap Prod.snd add <| .refl _ : Slide t _ _ <| mixed b _ f p)
      mk V inv_pos.mpr hr0 le ht.le
  rw [anchor hb hc f <| by abel, anchor hb hc' f <| sub_add_cancel ..] at h
  nlinarith

/-- Supply a nearby second anchor at arbitrarily low cost. -/
theorem one_anchor p :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep <| sep_tap _
  let q (r : ℝ) := p - r • C p a
  let localVal := mixed b c f p
  have ht' := (tendsto_const_nhds (x := a).dist <| by
    simpa [q] using (by fun_prop : Continuous q).continuousWithinAt (x := 1) (s := Set.Ioi 1)
      |>.tendsto).mul_const w Real.log Nat.card Y
    |>.const_add localVal.ord
  rw [dist_self,zero_mul,add_zero] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L F q r (id : Y → Y)
  apply X add_le_add le_rfl G ord_mono kc F c.le_add d trans
  apply (two_anchors hb F hc.right d f hr <| (holds_view).left _).trans
  have e v :
      localVal + v.comap Prod.snd = mixed b B c v ..
  unfold mixed
  rw [comap_add, add_right_comm _, add_assoc <| b.comap Prod.fst]
  have «k» := frame_tap id a F q r Prod.snd _ (hb.prod kc |>.add_right _ : localVal |>.Sep)
  rwa [e,e,hc.eq] at «k»

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing p :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : «X» × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e  := Equiv.prodCongrRight (Equiv.addLeft <| f ·)
  have h := one_anchor hb hc f p
  rw [← ord_equiv _ e] at h
  simpa [ e, Function.comp_def] using h
end

theorem ord_tap_group {f : «X» → Y} {«S» } (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) p :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width G insert p «S» - Flat.width «S») * Real.log F Nat.card Y := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb F holds_taps.mono W (fun L f ha => view_mono L X View.has_copies ha f
      copy_le) _ _ ha f p
  have «k» := h.comap (Prod.fst : «X» × Y → «X»)
  simp at «k»
  have hi := Finset.insert_nonempty p «S»
  rw [ord_taps L Y mk a ha, comap_taps, k.swap (g' := Prod.snd) <| by grind, add_assoc, add_comm <|
    taps .., ← taps_insert,
    ← Function.id_comp <| @Prod.snd «X» Y, ← comap_taps, ord_prod hb <| sep_taps hi,
    ord_taps L Y hi] at h'
  linear_combination h'
end
variable {f : «X» → Y} {«S»}

/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) «T» :
    (b + taps L «T» f).ord ≤
      b.ord + (Flat.width («S» ∪ «T») - Flat.width «S») * Real.log F Nat.card Y := by
  have : Nonempty Y := ⟨f <| Classical.arbitrary «X»⟩
  let := Fintype.ofFinite Y
  let := Fintype.equivFin Y |>.addCommGroup
  induction «T» using Finset.induction_on with
  | empty => simp
  | insert p «T» _ ih =>
    rw [taps_insert,add_comm <| tap ..,← add_assoc,Finset.union_insert]
    linear_combination ord_tap_group F hb.add_right _ F hs.mono Finset.subset_union_left w V
        h.right _ union holds_taps.left _ p + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b <| taps L «S» f) «T» :
    (b + taps L «T» f).ord ≤
      b.ord + (Flat.width («S» ∪ «T») - Flat.width «S») * Real.log w Nat.card Set.range f := by
  have e «T» : taps L «T» f = taps L «T» F Set.rangeFactorization f
  apply taps_congr
  intro _ _
  rw [Subtype.ext_iff]; rfl
  rw [e] at h ⊢
  exact ord_taps_le hb hs h «T»
end
variable {«M» } [AddCommMonoid «M»] (price : «M» → ℝ) (b) {ι } [Fintype ι] {v : ι → «M»}

/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {d : ι → ℝ}
    (h : R i c price B B b c F v i ≤ price B b c + d i) :
    price (b + S i v i) ≤ price b + S i d i := by
  generalize T Finset.univ F Finset ι = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm <| v i,← add_assoc,
      add_comm <| d i,← add_assoc]
    exact h .. |>.trans <| add_le_add ih le_rfl

theorem price_free_sum (h : R i c price B B b c F v i ≤ price B b c) :
    price (b + S i v i) ≤ price b := by
  simpa using price_add_sum price b  (d := Function.const _ 0) μ i c by simpa using h ..

theorem taps_le_sum [Finite «X»] {ι : Type} [Fintype ι] {«Z» : ι → Type} {f : «X» → Y}
    (g : Q i «X» → «Z» i) (h : R x y (Q i g i x = g i y) → f x = f y) «S» :
    taps L «S» f ≤ S i taps L «S» F g i := by
  simp  [taps, ← view_join]
  exact view_mono L fun _ _ _ «k» ha => h _ _ («k» · ha)
abbrev coord («R» : Rows «X») i x := R.equiv x i
variable [Finite «X»]

theorem back_sum L («R» : Rows «X») r :
    view L F R.backs r = S i taps L G «tail» F R.tag i r G coord «R» i := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl μ _ _ map_taps ..

theorem holds_back L («R» : Rows «X») r i :
    Holds G view L F R.backs r <| taps L G «tail» F R.tag i r <| coord «R» i := by
  rw [back_sum,
    ← Finset.add_sum_erase _ _ <| Finset.mem_univ i]; exact holds_taps.right _
variable [Nonempty «X»]

/-- Exact price of full taps with backs. -/
theorem ord_backed_taps L («R» : Rows «X») «S» r :
    (taps L «S» id |>.backed «R» r).ord =
      S i Flat.width («S» ∪ «tail» F R.tag i r) * Real.log w Nat.card R.α i := by
  let «T» i := «S» ∪ «tail» F R.tag i r
  let c i := taps L F «T» i (id : R.α i → _)
  have ht i : «T» i |>.Nonempty := tail_ne .. |>.mono Finset.subset_union_right
  rw [(by
    rw [backed,taps_split F coord «R» (f:= id) μ x y R.equiv.injective.eq_iff.symm.trans funext_iff,
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    apply Finset.sum_congr rfl
    intro 
    rw [← taps_union]
    simp  [c]; rfl : .backed .. =
      (S i V c i comap (· i)).comap R.equiv),ord_equiv,ord_pi  (sep_taps <| ht ·)]
  exact Finset.sum_congr rfl μ i _ ord_taps _ _ <| ht i

theorem ord_std L («R» : Rows «X») {r } : Z r → (tap L 0 id |>.backed «R» r).ord = r * R.base := by
  intro hr
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]
section
variable {b : Body L «X»} [Finite Y] {«R» : Rows Y} {r}

/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f } (hr : Z r) (hb : b.Sep) (h : Holds b <| X view L F R.backs r comap f)
    {I } {g : Y → «Z»} : R.env.Typed I g → (b + taps L G «tail» I r (g ∘ f)).ord ≤ b.ord := by
  intro hg
  let v (i : {i // R.tag i ≤ I}) := coord «R» i ∘ f
  apply X ord_mono F hb.add_right _ G add_le_add le_rfl W taps_le_sum v
      (names _ _ «k» hg μ i hi «k» mk i hi) _ trans
  apply price_free_sum ..
  intro i c
  have «k» := (h.mono <| le_add_of_nonneg_left (view L .. |>.comap f).nonneg |>.trans
      <| holds_back L «R» r i |>.comap f).right c
  simp at «k»
  simpa [width_tail_union hr i.2] using ord_taps_image F hb.add_right c Res tail_ne «k»
      <| «tail» I r
end

variable [Finite Y] [Nonempty Y] {«R» : Rows «X»} {R' : Rows Y}
  {e } {r : ℝ}
  (he : R.env.IsIso R'.env e) (b : Body L Y)

include he in
omit [Nonempty Y] in
theorem le_iso : Z r → X b.backed R' r ord ≤
    (b.comap e |>.backed «R» r).ord :=
  by
  intro hr
  let d := X view L F R'.backs r comap e
  rw [← ord_equiv _ e]
  apply ord_mono (sep_backed .. |>.comap e.injective) (by
    rw [backed,comap_add]; exact add_le_add Res le_add le_rfl: (b.backed ..).comap e
        ≤ V b.comap e backed «R» r + d) |>.trans
  simp only [d,back_sum,comap_sum]
  apply price_free_sum ..
  intro i s
  have hg : R.env.Typed _ <| coord R' i ∘ e := names _ _ «k» he.local «k» i le_rfl
  simpa   using free_rear hr (sep_backed .. |>.add_right s) (by
    simp
    exact holds_view.left _ |>.right s : Holds _ <| view .. |>.comap id) hg

/-- The stage at scale r. -/
def stage (b : Body L «X») «R» r := X b.backed «R» r ord - r * R.base

include he in
theorem stage_iso : Z r → stage F b.comap e «R» r
    = stage b R' r :=
  by
  have auxLemma he  (b : Body L Y) hr  :
    (b.comap e |>.backed «R» r).ord = X b.backed R' r ord
  apply le_antisymm _ <| le_iso he b hr
  simpa using le_iso he.symm F b.comap e hr
  intro hr
  rw [stage,stage, auxLemma he b hr, ← ord_std L «R» hr, ← (by
    rw [comap_tap,← taps_singleton,← taps_singleton]
    exact taps_congr μ _ _ e.injective.eq_iff : (tap L 0 id).comap e
        = tap ..), auxLemma he _ hr, ord_std _ _ hr]
end
section
variable [Costs]
  {L «X» Y} [Finite «X»] [Nonempty «X»]
  {b c : Body L «X»}

/-- Rear formula with actual limit in every presentation. -/
theorem tendsto_cost «R» (hb : b.Sep) : Tendsto G stage b «R» atTop <| 𝓝 <| b.cost R.env := by
  obtain ⟨d,hd⟩ := exists_frame hb _
  have ha : Antitone <| stage b «R»
  obtain ⟨d,hd⟩ := exists_frame F sep_tap 0 b
  refine antitone_of_convex_bdd F b.stage_convex «R» mk d J
  change tail r atTop stage .. ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  simpa only [stage,  ord_std L «R» hr, sub_le_iff_le_add'] using hd.stage «R» r
  have h := tendsto_atTop_ciInf ha <| by
    use -d
    rintro _ ⟨r,rfl⟩
    apply le_trans _ <| ha <| le_max_left r 0
    simpa [stage, ← ord_std L ..] using hd.stage ..
  have eq : b.cost R.env = ⨅ r, stage .. := h.congr' (by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso (by
    simp; exact names _ _ _ Iff.rfl : R.env.IsIso R.env.rows.env <| .refl «X») b hr : stage b «R»
      =ᶠ[atTop] stage b R.env.rows) |>.limUnder_eq
  rwa [eq]

theorem cost_iso [Finite Y] [Nonempty Y]
    {A «B»} {e: «X» ≃ Y} {b: Body L Y}: A.IsIso «B» e → b.Sep → V b.comap e cost A = b.cost «B»:= by
  intro he hb
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  apply tendsto_nhds_unique_of_eventuallyEq G tendsto_cost «R» F hb.comap e.injective
      <| tendsto_cost
    R' hb
  exact eventually_ge_atTop 0 |>.mono k stage_iso he b

theorem tendsto_delta «R»: b.Sep → c.Sep → Tendsto (ν r X b.backed «R» r ord - X c.backed «R» r ord)
      atTop (𝓝 <| b.cost R.env - c.cost R.env) := by
  intro hb hc
  simpa  [stage] using tendsto_cost «R» hb |>.sub <| tendsto_cost «R» hc

theorem cost_mono A : b.Sep → c.Sep → b ≤ c → b.cost A ≤ c.cost A := by
  intro hb hc h
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' G tendsto_cost «R» hb G tendsto_cost «R» hc ν r sub_le_sub_right
      G ord_mono Res sep_backed G add_le_add h le_rfl _

theorem cost_slide {t } {b₀ b₁ bm : Body L «X»}
    A : Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 → b₀.Sep → b₁.Sep → bm.Sep → bm.cost A ≤ C 1 t
        * b₀.cost A + t * b₁.cost A :=
  by
  intro h ht h₀ h₁ hm
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  apply le_of_tendsto_of_tendsto' G tendsto_cost «R» hm
      <| tendsto_cost «R» h₀ |>.const_mul _ |>.add <|
    tendsto_cost «R» h₁ |>.const_mul _
  intro r
  simp  [stage, backed]
  linear_combination Costs.ord_slide w h.add .refl _ ht

theorem cost_taps L («R»: Rows «X») {«S»}: S.Nonempty → (taps L «S» id).cost R.env
    = S i V R.tag i «w» «S» * Real.log w Nat.card R.α i :=
  by
  intro hs
  apply tendsto_nhds_unique <| tendsto_cost «R» <| sep_taps hs
  have h:= tendsto_finsetSum Finset.univ μ i _ w (width_tail_sub F R.tag i hs
      <| Finset.singleton_nonempty 0).mul_const Real.log w Nat.card R.α i
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L «R» hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom L «X» [Finite «X»] [Nonempty «X»] I
    {«S»}: S.Nonempty → (taps L «S» id).cost G .atom I «X» = I.w «S» * Real.log F Nat.card «X» := by
  intro hs
  simp [← Rows.env_atom,cost_taps L _ hs, Rows.atom]

theorem cost_tap L («R» : Rows «X») a :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L «R» <| Finset.singleton_nonempty a

theorem cost_tap_zero L (A : Env «X») : (tap L 0 id).cost A = 0 := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) («R» : Rows «X») a : R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

omit [Costs] [Finite «X»] [Nonempty «X»] in
theorem drift_mix (A : Env «X») s t a p :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

theorem cost_shift_le («R» : Rows «X») (hb : b.Sep) a :
    V b.shift a cost R.env ≤ b.cost R.env + R.drift a := by
  let «F» (x : ℝ) := (b.shift <| x • a).cost R.env
  obtain ⟨d,hd⟩ := exists_frame F sep_tap 0 b
  have hbound x : «F» x - x * R.drift a ≤ d
  have h := frame_shift hd <| x • a
  simp at h
  have e : (tap L (x • a) id).cost R.env = x * R.drift a
  simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
  exact e ▸ le_of_tendsto W tendsto_delta «R» F hb.shift _ F sep_tap _
    (.of_forall ν r sub_le_iff_le_add'.mpr <| h.stage ..)
  simpa [«F»] using antitone_of_convex_bdd (by
    use convex_univ
    intro x _ y _ s t hs ht e
    have : s = 1-t
    linarith
    subst s
    simp  [«F»,add_smul,mul_smul]
    linear_combination cost_slide R.env (Slide.refl b |>.shift (x • a) <| y • a)
      ⟨ht,by linarith⟩ F hb.shift _ F hb.shift _ <| hb.shift _) ⟨d,show tail x atTop «F» x - x *
        R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one

theorem cost_shift A (hb : b.Sep) a :
    V b.shift a cost A = b.cost A + A.drift a := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  rw [drift L]
  apply le_antisymm <| cost_shift_le «R» hb a
  have hn : R.drift (-a) = -R.drift a
  simp [Rows.drift,Sector.dot_neg]
  simpa [hn] using cost_shift_le «R» F hb.shift a <| -a

/-! ### Products -/

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body ..}
    A («B» : Env Y) : b.Sep → c.Sep → (b.comap Prod.fst + c.comap Prod.snd).cost F A.prod «B»
        = b.cost A + c.cost «B» :=
  by
  intro hb hc
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  obtain ⟨«S»,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique G tendsto_cost _ F hb.prod hc
    <| V X tendsto_cost «R» hb add G tendsto_cost «S» hc congr J
  intro r
  let localVal := R.prod «S»
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed localVal r =
      X b.backed «R» r comap Prod.fst + X c.backed «S» r comap Prod.snd
  rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm _,
    back_sum,back_sum,back_sum]
  simp 
  apply congrArg
  exact Fintype.sum_sum_type ..
  rw [stage,stage,stage,he,ord_prod Res sep_backed <| sep_backed ..,
    (by
    exact Fintype.sum_sum_type .. : localVal.base = R.base + S.base),mul_add,add_sub_add_comm]
variable {ι } [Fintype ι] {«X» : ι → Type} [Q i Finite <| «X» i]

omit [Costs] in
theorem backed_pi «R» (b : Q i Body L _) r :
    (S i V b i comap fun x : Q i «X» i => x i).backed F Rows.pi «R» r =
      S i (b i |>.backed F «R» i r).comap (· i) := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma ..

theorem cost_pi [Q i Nonempty <| «X» i] {b : Q i Body L _}
    A (hb : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i «X» i => x i).cost F .pi A
      = S i V b i cost F A i := by
  let «R» i := A i |>.rows
  rw [show A = («R» · |>.env) from funext (A · |>.rows_env.symm), ← Rows.env_pi]
  refine tendsto_nhds_unique G tendsto_cost _ F sep_pi hb
    <| (tendsto_finsetSum Finset.univ μ i _ tendsto_cost _ <| hb i).congr J
  intro r
  have hbase : V Rows.pi «R» base = S i V «R» i base := Fintype.sum_sigma ..
  simp only [stage,backed_pi,ord_pi ν i b i |>.sep_backed ..,Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]
end
variable {L } {«X» Y «Z» : Type}
section
variable {b c : Body L «X»}
section
variable (b )

/-- Body on words. -/
def power n : Body L <| Fin n → «X» := S i b.comap (· i)

theorem power_add (b c : Body L «X») n : power B b c n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem batch_power {n } s :
    b.batch s = X power b n comap Subtype.val := by
  simp only [power,batch,comap_sum,Body.comap_comap,Function.comp_def]
end

theorem frame_power {d } (h : b.FrameLE c d) n :
    power b n |>.FrameLE G power c n <| n*d := by
  simpa [power] using frame_sum Finset.univ
    μ i _ h.comap fun x : Fin n → «X» => x i
abbrev word (f : «X» → Y) n (x : Fin n → «X») := f ∘ x
abbrev words («R» : Rows «X») n := Rows.pi fun _ : Fin n => «R»
variable [Finite «X»]

theorem power_taps L «S» (f : «X» → Y) n :
    power W taps L «S» f n = taps L «S» G word f n := by
  simp only [power,comap_taps]
  exact (taps_split _ μ _ _ funext_iff).symm

theorem power_backed (b : Body L «X») «R» r n :
    power G b.backed «R» r n = X power b n backed G words «R» n r := backed_pi .. |>.symm

theorem holds_common L («R» : Rows «X») r :
    Holds G view L F R.backs r <| tap L (up <| -r) id :=
  holds_view.mono <| view_mono _ V R.backs_has r copy_le

theorem full_gen a : tap L a id |>.Gen <| Fam.basis G .atom a «X» id :=
  by
  apply view_gen_basis
  ext; simp

theorem full_total a (t : Fam L.K «X») (x : «X») j :
    (Fam.basis G .atom a «X» id |>.tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite «X»
  simp [Fam.total_apply]
variable [Nonempty «X»]

theorem ord_power (hb : b.Sep) n : X power b n ord = n * b.ord := by
  rw [power, ord_pi k hb]; simp

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem ord_injection [Finite Y] [Nonempty Y] {a } (h : Holds b <| tap L a id)
    {e : Y → «X»} : Function.Injective e → V b.comap e ord ≤ b.ord := by
  intro he
  rw [← h.eq,add_comm b,comap_add,(by
    rw [comap_tap,← taps_singleton,← taps_singleton]
    exact taps_congr μ _ _ he.eq_iff : (tap ..).comap e = tap L a id),← WithBot.coe_le_coe,
    ← val_ord (full_gen a |>.add b.out_gen) <| sep_tap _ |>.add_right _,
    ← val_ord w V full_gen a add b.out_gen.comap e <| sep_tap _ |>.add_right _]
  apply L.price.val_le_of_pull (f := ν p (e p.1,p.2))
  exact fun _ _ _ h => ⟨(congrArg e <| h.1 ·),h.2⟩
  rintro ⟨⟩
  rw [full_total,full_total]

theorem ord_batch_le (b : Body L «X») «R» r {n }
    {s : Finset <| Fin n → «X»} : s.Nonempty → (b.backed «R» r |>.batch s).ord ≤ n *
        X b.backed «R» r ord :=
  by
  intro hs
  have := hs.to_subtype
  rw [batch_power,← ord_power <| sep_backed .., power_backed]
  exact ord_injection (holds_common .. |>.left _) Subtype.val_injective

theorem partition {t } (hb : b.Sep) (ht : b.Gen t)
    {U: Finset Plane} (hu: U.Nonempty) (hl: t.lay.supp ⊆ U) {«J»: Type} [Fintype «J»] (c: «X» →
        «J») :
    ∃ (j : «J») (s : Finset «X»), s.Nonempty ∧ (Local x s c x = j) ∧
      b.ord ≤ V b.comap (Subtype.val: s → «X») ord + Flat.width U * Real.log F Fintype.card «J»:= by
  let := Fintype.ofFinite «X»
  let s j := Finset.univ.filter (c · = j)
  let «T» j  := t.comap (Subtype.val : s j → «X») |>.total
  have es : S j «T» j = t.total
  funext i
  rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
  apply Finset.sum_congr rfl
  intro j _
  exact Fam.total_apply .. |>.trans <| s j |>.sum_attach (t.coeff · i)
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl  <| es ▸ total_ne_zero ht hb
  refine ⟨j,s j,J,μ x hx Finset.mem_filter.mp hx |>.2,J⟩
  by_contra «k»
  have : IsEmpty <| s j := ⟨ν x «k» mk x x.2⟩
  exact hn <| funext ν i Fam.total_apply .. |>.trans <| Fintype.sum_empty ..
  rw [ord_eq ht,ord_eq <| ht.comap _]
  rwa [es] at h

/-- With boundedly many colors on words of each length, some nonempty
monochromatic projection retains essentially full price. -/
theorem monochromatic {«J» : Type} [Fintype «J»] (hb : b.Sep)
    (c : Q n (Fin n → «X») → «J») {ε } : OVal ε → ∃ (n : ℕ) (s : Finset _) (j : «J»), OVal n
        ∧ s.Nonempty ∧ (Local «w» s c n «w» = j) ∧
      n * C b.ord ε ≤ V b.batch s ord := by
  intro hε
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt <| max 0 <| Flat.width U * Real.log _ / ε
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power ..) (sep_pi k hb) (gen_sum ν i b.out_gen.comap _)
    (U := U) Res Finset.insert_nonempty (b.out.lay.supp_pow n |>.trans <| by simp [U]) <| c n
  rw [ord_power hb,← batch_power] at h
  use n, s, j, Nat.cast_pos.mp hn, hs, hj
  linear_combination h + (div_lt_iff₀ hε |>.mp hcost).le
variable [Finite Y] [Nonempty Y]

/-- Conversion to and from the standard body. -/
theorem deficit_frame «R» {b «u» v }
    (h : b.FrameLE W tap L 0 id «u») («k» : tap L 0 id |>.FrameLE b v)
    {r} (hr: Z r) {e: Y → «X»}: Function.Injective e → r
        * C w Real.log Nat.card «X» w Real.log Nat.card Y ≤
      X b.backed «R» r ord - (b.backed «R» r |>.comap e).ord + B «u» v := by
  have auxLemma L «R»  (hr : Z r)
  : Function.Injective e → r * C w Real.log Nat.card «X» w Real.log Nat.card Y ≤
      (tap L 0 id |>.backed «R» r).ord - (tap L 0 id |>.backed «R» r |>.comap e).ord
  have auxLemma L «R»
    {«S»} hs r : Function.Injective e → Flat.width «S»
        * C w Real.log Nat.card «X» w Real.log Nat.card Y ≤
      (taps L «S» id |>.backed «R» r).ord - (taps L «S» id |>.backed «R» r |>.comap e).ord
  intro he
  let f i := coord «R» i ∘ e
  let «T» i := «tail» F R.tag i r
  have h i c :
      (taps .. + c + taps L _ F f i).ord ≤ (taps .. + c).ord +
        (Flat.width («S» ∪ «T» i) - Flat.width «S») * Real.log _ :=
    ord_taps_le (sep_taps hs |>.add_right _) hs
      (holds_taps.right c |>.mono <| taps_mono L Finset.Subset.rfl
        μ _ _ congrArg _) _
  have «k» := price_add_sum ord _ h
  rw [ord_taps L Y hs] at «k»
  simp  [sub_mul,← Finset.mul_sum,← (by
    rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
    exact Real.log_prod μ _ _ Nat.cast_pos.mpr Nat.card_pos |>.ne' : Real.log F Nat.card «X»
        = S i Real.log w Nat.card R.α i)] at «k»
  rw [(by
    simp  [backed,back_sum,(taps_congr μ _ _
        he.eq_iff: taps L «S» e = taps L «S» id),«T»,f]: (taps .. |>.backed ..).comap e
        = taps L «S» id +
        S i taps L F «T» i F f i),ord_backed_taps]
  linear_combination «k»
  intro he
  have «w» : Flat.width {0,up <| -r} = r
  simp_all [Flat.Cap.width_pair, up]
  have h := auxLemma L «R» (Finset.insert_nonempty 0 {up <| -r}) r he
  rwa [«w»,(by
    simpa [taps_insert,backed,add_right_comm] using holds_common .. |>.left _ |>.eq :
        (taps ..).backed
      .. = .backed ..)] at h
  intro he
  linear_combination auxLemma L «R» hr he + (by
    rw [backed,backed,comap_add,comap_add,add_comm _,add_comm <| tap .. |>.comap e]
    exact h _ _ <| V sep_view F R.backs_separates r comap he : (b.backed .. |>.comap e).ord ≤ (tap
      .. |>.backed .. |>.comap e).ord + «u») + k.stage ..
end
section
variable {n} [Fintype «X»]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {«Z»: Type} [Finite «Z»] [Nonempty «Z»] {e: «Z» → Fin n → «X»}
    (he: Function.Injective e)
    (c : «X» → ℝ) {d «B» } : S x Real.exp (-c x) ≤ Real.exp d → (Q z S i c G e z i ≤ «B») → Real.log
        F Nat.card «Z» ≤ «B» + n * d :=
  by
  intro hc h
  let := Fintype.ofFinite «Z»
  rw [Real.log_le_iff_le_exp <| Nat.cast_pos.mpr Nat.card_pos,Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' <| Real.exp_pos «B»,div_eq_mul_inv,← Real.exp_neg,show Nat.card «Z»
        * Real.exp _ =
      ∑ _z : «Z», Real.exp (-«B») by
    simp ]
  apply le_trans <| Finset.sum_le_sum_of_injOn e he.injOn F Finset.subset_univ _ J
    names _ _ _ Finset.prod_nonneg μ _ _ Real.exp_pos _ |>.le
  refine le_trans J <| pow_le_pow_left₀ (by positivity) hc n
  apply le_of_eq
  simpa  using
    (Fintype.prod_sum μ (_ : Fin n) x  Real.exp <| -c x).symm
  intro z _
  simpa [← Real.exp_sum] using h z

/-! ### A large color class must have good payoff control -/

def ind (x y : «X») : ℝ := if y = x then 1 else 0

def Bad ε  («w» : Fin n → «X») x   :=
  n * cap B 1 ε F Nat.card «X» < S i ind x F «w» i

/-! ### Concentration -/

variable [Nonempty «X»]

theorem concentration {b : Body L «X»} «R» (hb : b.Sep) ε : OVal ε → tail r atTop ∃ (n : ℕ) (s :
    Finset <| Fin n → «X»),
      OVal n ∧ s.Nonempty ∧
      n * C X b.backed «R» r ord ε ≤ (b.backed «R» r |>.batch s).ord ∧
      Local «w» s ∀ f : «X» → ℝ, (Q x Z f x) →
        S i f F «w» i ≤ n * B 1 ε * cap (S x f x) F Nat.card «X» := by
  have auxLemma  «R» : b.Sep → E K ∀ {r }, Z r → ∀ {n } {s : Finset <| Fin n →
    «X»}, s.Nonempty →
      r * C M n w Real.log Nat.card «X» w Real.log Nat.card s ≤
      n * X b.backed «R» r ord - (b.backed «R» r |>.batch s).ord + n * K
  have auxLemma L «X» [Finite «X»] p n :
    power W tap L p (id : «X» → «X») n = tap L p id
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl
  intro hb
  obtain ⟨«u»,h⟩ := exists_frame F sep_tap 0 b
  obtain ⟨v,«k»⟩ := exists_frame hb <| tap ..
  use «u»+v
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power «k» n
  rw [auxLemma] at hn kn
  have p := deficit_frame G words «R» n hn kn hr <| Subtype.val_injective (p := (· ∈ s))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power <| sep_backed ..] at p
  rwa [batch_power,mul_add ..]
  intro hε
  obtain ⟨K,hK⟩ := auxLemma «R» hb
  obtain ⟨δ,hδ,hbad⟩: E δ OVal δ ∧ ∀ {n} (s: Finset <| Fin n → «X»),s.Nonempty → Q x
      (Local «w» s Bad ε «w» x) →
    n * δ ≤ n * Real.log F Nat.card «X» - Real.log F Nat.card s
  let N : ℝ := Nat.card «X»
  have hN : OVal N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log <| 1+ε
  have et : Real.exp t = 1+ε
  apply Real.exp_log
  positivity
  refine receipt cap C M t B 1 ε ε N G div_pos J hN J
  simpa [mul_comm] using
    Real.self_sub_one_lt_mul_log (x := 1+ε) (by positivity) <| by linarith
  intro n s hs x hx
  have := hs.to_subtype
  let c y := -t * ind x y
  have hc' («w» : s) : S i c F w.val i ≤ -t * M n cap B 1 ε N
  simp only [c, ← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left F le_of_lt G hx «w» «w».2 <| neg_nonpos.mpr (Real.log_pos <| by
    linarith).le
  linear_combination kraft Subtype.val_injective c (by
    have e y : Real.exp (-c y) = 1 + if y = x then ε else 0
    by_cases he : y = x <;> simp [c,ind,he,et]
    rw [(by
      simp [e,N,Finset.sum_add_distrib] : S y Real.exp _ = N +
        ε),Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left F Real.add_one_le_exp cap ε N hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h : S y Real.exp _ ≤ Real.exp
      B F Real.log N cap ε N) hc'
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop <| B K ε/δ] with r hr hlarge
  -- Color words by one violation, if any.
  let color n («w» : Fin n → «X») := if h : E x Bad ε «w» x then some h.choose else none
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic Res b.sep_backed color hε
  have hgood «w» (hw : «w» ∈ s) x : ¬ Bad ..
  intro hx
  have h : E x Bad ε «w» x := .intro x hx
  have hb v hv  : Bad ε v h.choose
  have e := hc v hv |>.trans X hc «w» hw symm
  simp  [color] at e
  split at e <;> grind
  apply lt_irrefl T 0 ℝ
  linear_combination mul_lt_mul_of_pos_left (div_lt_iff₀ hδ |>.mp hlarge)
    F Nat.cast_pos.mpr hn + mul_le_mul_of_nonneg_left (hbad s hs _ hb) hr + hK hr hs + hnear
  use n, s, hn, hs, hnear
  intro «w» hw f hf
  calc
    _ = S i S x ind x F «w» i * f x := by simp [ind]
    _ ≤ S x n * cap B 1 ε  F Nat.card «X» * f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right F le_of_not_gt W hgood «w» hw x <| hf x
    _ = _ := by rw [← Finset.mul_sum]; ring
end

variable {I : Sector} {«S» : Finset Plane} {f : «X» → Y}
  {r : ℝ} {«R» : Rows «X»} {b : Body L «X»} {n : ℕ}

def diff I «S» «T» r :=
  Flat.width («S» ∪ «T» ∪ «tail» I r) - Flat.width («S» ∪ «tail» I r)

theorem diff_nonneg I «S» «T» r : Z diff I «S» «T» r :=
  sub_nonneg.mpr <| width_mono (tail_ne .. |>.mono Finset.subset_union_right)
    <| Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl

theorem diff_limit I (hs : S.Nonempty) «T» :
    Tendsto W diff I «S» «T» atTop <| 𝓝 <| I.w («S» ∪ «T») - I.w «S» :=
  width_tail_sub I F hs.mono Finset.subset_union_left hs

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
theorem ord_diff [Finite «X»] [Finite «Z»] [Nonempty «Z»] {e : «Z» → «X»}
    (hf : R.env.Typed I f) (htap : Holds b <| taps L «S» f) «T» : Z r → Function.Injective e → (b
        + taps L «T» f |>.backed «R» r |>.comap e).ord ≤
      (b.backed «R» r |>.comap e).ord + diff I «S» «T» r * Real.log w Nat.card Set.range
          (f ∘ e):= by
  intro hr he
  let d := b.backed «R» r |>.comap e
  have hd : d.Sep := sep_backed .. |>.comap he
  have «k»:= ord_taps_image F hd.add_right _ (tail_ne .. |>.mono Finset.subset_union_right) T w V
      (by
    rw [← comap_taps]
    exact htap.right _ |>.comap e: Holds ..).right _ union holds_taps.left _ G Holds B d W taps L
        G «tail» I r (f ∘ e) _ «T»
  rw [Finset.union_right_comm] at «k»
  rw [backed,add_right_comm,comap_add,comap_taps]
  exact X ord_mono F hd.add_right _ G add_le_add F d.le_add _ le_rfl trans
    <| k.trans <| add_le_add (free_rear hr hd (holds_view.left b |>.comap e) hf) le_rfl
variable [Costs]
section
variable [Finite «X»]

theorem cost_taps_eq [Nonempty «X»] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L «S» f ≤ b) «T»
    (ht: Local s I Local a «T» temp s a ≤ topTemp «S» s): (b + taps L «T» f).cost A = b.cost A := by
  apply le_antisymm _ <| cost_mono A hb F hb.add_right _ <| b.le_add _
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  have hl := diff_limit I hs «T» |>.mul_const <| Real.log <| Nat.card <| Set.range f
  rw [(by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le F hs.mono Finset.subset_union_left μ a ha Finset.mem_union.mp ha
        |>.elim (le_topTemp · s) <| ht s hs' a)
      <| topTemp_mono hs Finset.subset_union_left s : I.w _ = I.w «S»),sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  apply le_of_tendsto_of_tendsto W tendsto_delta «R» F hb.add_right _ hb hl
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa  using ord_diff hf htap «T» hr Function.injective_id

omit [Costs] in
theorem batch_diff (hf : R.env.Typed I f) (htap : Holds b <| taps L «S» f) «T»
    (hr : Z r) {s } : s.Nonempty → (b + taps L «T» f |>.backed «R» r |>.batch s).ord ≤
      (b.backed «R» r |>.batch s).ord + diff I «S» «T» r *
        Real.log w Nat.card Set.range (word f n ∘ Subtype.val : s → _) := by
  intro hs
  have := hs.to_subtype
  have «k» : Holds G power b n <| power ..
  rw [Holds, ← power_add, htap.eq]
  rw [power_taps] at «k»
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  apply ord_diff _ «k» «T» hr Subtype.val_injective
  rw [Rows.env_pi]
  exact names _ _ «k» funext (hf <| «k» ·)
end

theorem cost_entropy [Fintype «X»] [Nonempty «X»] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b <| taps L «S» f)
    «T» (c : Y → ℝ) : S y Real.exp (-c y) ≤ 1 → (b + taps L «T» f).cost R.env ≤ b.cost R.env +
      (I.w («S» ∪ «T») - I.w «S») * cap (S x c F f x) F Nat.card «X» := by
  intro hc
  have hc0 y  :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := (Real.exp <| -c ·))
        (μ _ _ Real.exp_pos _ |>.le) <| Finset.mem_univ y) hc
  let «C» := (S x c F f x) / Nat.card «X»
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto (by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := nhdsWithin_le_nhds
    simpa using t.const_add 1 |>.mul_const «C» |>.const_mul _ |>.add t : Tendsto _
      _ <| 𝓝 <|  _  * «C»)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto_of_tendsto W tendsto_delta «R» F hb.add_right _ hb <| diff_limit I hs
    «T» |>.mul_const _ |>.add_const ε
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration «R» F hb.add_right _ ε hε,
    eventually_ge_atTop 0] with r «k» hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := «k»
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
  linear_combination hnear + batch_diff hf htap «T» hr hs' + ord_batch_le b «R» r hs' +
    mul_le_mul_of_nonneg_left (by
    apply kraft Subtype.val_injective c  (by rwa [Real.exp_zero])
      .. |>.trans
    rw [mul_zero,add_zero]
    exact fun receipt _ «w» rfl => hpay w.val «w».2 _ k hc0 _ : Real.log w Nat.card Set.range (word
      f n ∘ Subtype.val : s → _) ≤ n * B 1 ε*«C») Res diff_nonneg
variable [Finite «X»]

theorem cost_taps_le [Nonempty «X»] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L «S» f ≤ b) «T» (c : Y → ℝ)
    (hc : ∀ y : Finset Y, T y F Set Y ⊆ Set.range f → fee z  y Real.exp (-c z) ≤ 1) :
    (b + taps L «T» f).cost A ≤ b.cost A +
      (I.w («S» ∪ «T») - I.w «S») * cap (∑' x, c F f x) F Nat.card «X» := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite «X»
  have he «S» : taps L «S» f = taps L «S» F Set.rangeFactorization f
  apply taps_congr
  intro _ _
  rw [Subtype.ext_iff]; rfl
  rw [he] at htap ⊢
  rw [tsum_fintype]
  apply cost_entropy hb (names _ _ «k» Subtype.ext <| hf «k») hs htap «T» ν y c y.val
  simpa  using
    hc F Finset.univ.image Subtype.val <| by grind

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low (hb : b.Sep) I :
    E h ∀ {Y } [Finite Y] [Nonempty Y] {A f },
      A.Typed I f → ∀ c: Body L Y,(c + b.comap f).Sep → Q «T» (Local a «T» Local s I temp s a ≤ h) →
      (c + b.comap f + taps L «T» f).cost A = (c + b.comap f).cost A := by
  obtain ⟨«V»,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) x := V.encode x p.val
  have hg p : Holds b <| taps L {p.val} <| g p
  simp
  refine Holds.mono hb <| view_mono _ J
  rintro _ x y «k» rfl
  exact V.rel_layout_encode .. |>.mpr «k»
  choose t ht using fun p : V.supp =>
    I.isCompact.bddBelow_image V continuous_temp p.val continuousOn
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc «T» hT
  apply le_antisymm _ <| cost_mono A hc F hc.add_right _ <| le_add ..
  have e x y : f x = f y ↔ Q p (g p ∘ f) x = (g p ∘ f) y
  use μ «k» p congrArg F g p «k», ν «k» hV _ _ ν a J
  by_cases ha : a ∈ V.supp
  exact V.rel_layout_encode .. |>.mp <| «k» mk a ha
  exact V.rel_of_notMem ha ..
  rw [taps_split _ e]
  apply price_free_sum (cost · A)
  intro p d
  have hhold := hg p |>.comap f |>.left c |>.right d
  rw [comap_taps] at hhold
  refine cost_taps_eq F hc.add_right d F hf.post _ F Finset.singleton_nonempty _ hhold «T» J |>.le
  exact fun s hs a ha => hT a ha s hs |>.trans <| hh p |>.trans <| ht p receipt s hs rfl
