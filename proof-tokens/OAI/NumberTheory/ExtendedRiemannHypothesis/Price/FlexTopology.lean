-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
open scoped PointwiseFamily
noncomputable section
/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {«S» K «X» Y I : Type} [Field K] {«W» : Finset «S» → ℝ} {v : AbsoluteValue K ℝ}
    [Finite «X»] [Finite Y] [Fintype I] («P» : Price «W» v) {L : Layout «S» «X»} {s : Finset «S»}

/-- Tag each summand with an explicit basis vector, distinguishable
at every site in s. -/
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {«M» : Layout ..} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : Local a s R i j M.rel a F f i F f j → i = j) («T» : I → «X» → K) :
    P.val F L.prod «M» (S i tmul F «T» i (if · = f i then 1 else 0)) =
      soft F «W» s (P.val L <| «T» ·) := by
  rw [P.direct hs <| L.supp_prod «M» |>.trans <| Set.union_subset hL hM]
  simp [P.val_tmul, P.val_delta]
  intro a ha i j x y h hx hy
  simp at hx hy
  apply hf a ha
  simpa  [ hx.1,  hy.1] using h.2

variable (hs : s.Nonempty) (hL : L.supp ⊆ s)
include hs hL in
/-- Folding: the sum bound in soft-max form. -/
lemma val_sum_le_soft («T» : I → «X» → K) :
    P.val L (S i «T» i) ≤ soft F «W» s (P.val L <| «T» ·) := by
  let f i : s → I := Function.const _ i
  rw [← P.direct_tags hs hL (Layout.supp_pi _ |>.trans
      <| Set.iUnion_subset ν a Layout.supp_atom .. |>.trans
      <| Set.singleton_subset_iff.mpr a.property) (f:= f)
          (fun a ha i j
        h => h ⟨a,ha⟩ rfl) «T»]
  apply P.val_contract_le .. |>.trans_eq'
  congr
  funext
  simp [Finset.sum_apply, tmul_apply, Finset.sum_comm]

/-- Price of distinguishable basis vectors summed together. -/
lemma val_label_soft [DecidableEq «X»] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → «X»} (hf : Local a s R i j L.rel a F f i F f j → i = j) :
    P.val L (S i (if · = f i then 1 else 0)) =
      soft F «W» s fun _ : I => 0 := by
  rw [P.direct hs hL]
  simp [P.val_delta]
  intro
  grind

/-- Price of a shared label. -/
lemma val_shared [DecidableEq «S»] [Nonempty I] f «X» [Finite «X»] [Nonempty «X»] :
    P.val G Layout.shared f «X» W shared I «X» K =
      ↑ M w «W» Finset.univ.image f w Real.log Nat.card «X» := by
  have auxLemma [DecidableEq «S»] [Nonempty I] f «X» [Fintype «X»] :
    P.val G Layout.shared f «X» W shared I «X» K =
      soft w «W» Finset.univ.image f fun _ : «X» => 0
  let g x : I → «X» := k x
  rw [(by
    funext y
    rw [Finset.sum_apply]
    let i  := Classical.arbitrary I
    rw [Finset.sum_eq_single <| y i]
    unfold shared
    grind
    exact names x _ hx ite_eq_right ν h hx X congrFun h i symm
    simp : shared I «X» K = S x (if · = g x then 1 else 0))]
  apply P.val_label_soft <| Finset.univ_nonempty.image f
  exact Layout.supp_pi _ |>.trans <| Set.iUnion_subset ν i Layout.supp_atom .. |>.trans
      <| Set.singleton_subset_iff.mpr <| by simp
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact names _ _ h h i rfl
  let := Fintype.ofFinite «X»
  rw [auxLemma, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq «S»] a b «X» [Finite «X»] [Nonempty «X»] :
    P.val W Layout.wire a b «X» G wire «X» K =
      ↑(«W» {a,b} * Real.log F Nat.card «X») := by
  have auxLemma [DecidableEq «S»] a b «X» [Fintype «X»] :
    P.val W Layout.wire a b «X» G wire «X» K =
      soft («W» {a,b}) fun _ : «X» => 0
  rw [(by
    funext mk y z
    simp [wire, ite_and, eq_comm] : wire «X» K = S x (if · = (x,x) then 1 else 0))]
  apply P.val_label_soft <| by simp
  exact Layout.supp_prod .. |>.trans <| Set.union_subset
    (Layout.supp_atom .. |>.trans <| by simp)
    <| Layout.supp_atom .. |>.trans <| by simp
  simp
  let := Fintype.ofFinite «X»
  rw [auxLemma, soft_const, zero_add, Nat.card_eq_fintype_card]

include hs hL in
lemma val_sum_le {«T» : I → «X» → K}
    {b } (h : Q i P.val L F «T» i ≤ b) :
    P.val L (S i «T» i) ≤ b + ↑ M F «W» s w Real.log Fintype.card I :=
  P.val_sum_le_soft hs hL «T» |>.trans <| soft_le_add_log_card G P.width_nonneg _ hs h

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s) («T» : I → «X» → K) :
    E i P.val L (S j «T» j) ≤ P.val L F «T» i + ↑ M F «W» s w Real.log Fintype.card I := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (P.val L <| «T» ·) Finset.univ_nonempty
  use i, P.val_sum_le hs hL (hi · <| Finset.mem_univ _)

include hs hL in
lemma exists_term_real {«T» : I → «X» → K} : S i «T» i ≠ 0 →
    E i «T» i ≠ 0 ∧ P.real L (S j «T» j) ≤ P.real L F «T» i + «W» s * Real.log F Fintype.card I :=
  by
  intro hT
  have : Nonempty I := not_isEmpty_iff.mp k by
    apply hT
    simp
  obtain ⟨i, hi⟩ := P.exists_term hs hL «T»
  rw [P.val_eq_real _ hT] at hi
  have hn : «T» i ≠ 0
  intro h
  simp [h] at hi
  use i, hn
  rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi

include hs hL in
lemma val_add_le «T» U :
    P.val L B «T» U ≤ max G P.val L «T» G P.val L U + ↑(«W» s * Real.log 2) := by
  simpa  using
    P.val_sum_le hs hL («T» := ![«T»,U])
      <| by intro i; fin_cases i <;> simp

include hs hL in
/-- Entry upper bound extends to price with overhead width × log-dimension. -/
lemma val_le_of_entry_le {«T» b } (h : Q x logBot w v «T» x ≤ b) :
    P.val L «T» ≤ b + ↑ M F «W» s w Real.log Nat.card «X» := by
  let := Fintype.ofFinite «X»
  let «E» x := «T» x • (if · = x then 1 else 0)
  rw [(funext ν y by simp [«E»] : «T» = S x «E» x), Nat.card_eq_fintype_card]
  apply P.val_sum_le hs hL
  intro x
  simpa [«E», P.val_smul, P.val_delta] using h x
end

open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {«F» : I → Type} [ΣK i Field «F»]
/-- The ring laws hold eventually for each pair of elements. -/
structure Model l (φ : Q i A → «F» i)  where
  zero : tail i l φ i 0 = 0
  one : tail i l φ i 1 = 1
  add x y : tail i l φ i B x y = φ i x + φ i y
  mul x y : tail i l φ i M x y = φ i x * φ i y

variable {l : Filter I} {φ : Q i A → «F» i}
  {«S» «X» Y : Type} {«W» : Finset «S» → ℝ}
namespace Model
variable (m : Model l φ)
include m
lemma sum {«J» } s (f : «J» → A) :
    tail i l φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i F f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add ..] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma eq_zero x : tail i l φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one]
  grind

lemma comp_zero : tail i l φ i ∘ (0 : «X» → A) = 0 := m.zero.mono μ _ h funext k h
lemma pure [Finite «X»] {L: Layout «S» «X»} {«T» } : L.Pure «T» → tail i l L.Pure <| φ i ∘ «T» := by
  have auxLemma {«J» } s (f : «J» → A) :
    tail i l φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i F f j
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul ..] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]
  rintro ⟨s, c, f, hf, h⟩
  have eqn x : tail i l φ i F «T» x = φ i c * ∏ a ∈ s, φ i G f a x
  filter_upwards [m.mul .., auxLemma ..] with i h₁ h₂
  rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  use s, φ i c, μ a x φ i <| f a x, fun a x y e => congrArg _ <| hf a x y e, hi

end Model

/-- The limiting absolute value is correct eventually, on each element. -/
def Tracks (l : Filter I) (φ : Q i A → «F» i)
    («w» : Q i AbsoluteValue F «F» i ℝ) (v : AbsoluteValue A ℝ)  :=
  Q x tail i l «w» i G φ i x = v x

variable {v : AbsoluteValue A ℝ} {«w» : Q i AbsoluteValue F «F» i ℝ}
lemma Tracks.all (h : Tracks l φ «w» v) [Finite «X»] («T» : «X» → A) :
    tail i l Q x «w» i G φ i F «T» x = v F «T» x := eventually_all.mpr ν x h _

namespace Model

section
variable [l.NeBot] (m : Model l φ)
include m
/-- Pointwise convergence of the absolute values suffices to pass all
absolute value laws to the limit. Nonvanishing uses the inverse in the model. -/
lemma av_of_tendsto {f : A → ℝ}
    (hf : Q x Tendsto (ν i «w» i <| φ i x) l <| 𝓝 <| f x) :
    ∃ v : AbsoluteValue .., Q x v x = f x := by
  have fm x y : f M x y = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq F hf _ w V hf x mul hf y
      <| m.mul x y |>.mono μ i hi by simp  [hi,map_mul]
  have f1 : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq F hf _ tendsto_const_nhds
      <| m.one.mono μ i hi by simp  [hi,map_one]
  use ⟨.«mk» f fm,ν x ge_of_tendsto' F hf x ν i «w» i |>.nonneg _,J,J⟩, k rfl
  intro x
  change f x = 0 ↔ _
  constructor
  intro hz
  by_contra h
  rw [← mul_inv_cancel₀ h, fm, hz, zero_mul] at f1
  exact zero_ne_one f1
  rintro rfl
  exact tendsto_nhds_unique_of_eventuallyEq F hf _ tendsto_const_nhds
    <| m.zero.mono μ i hi by simp  [hi,map_zero]
  intro x y
  refine le_of_tendsto_of_tendsto F hf _ w V hf x add hf y <| m.add x y |>.mono μ i hi J
  simpa only [hi] using «w» i |>.add_le ..

lemma track_of_stable (h : Q x E a tail i l «w» i G φ i x = a) :
    E v Tracks l φ «w» v := by
  choose f hf using h
  obtain ⟨v, hv⟩ := m.av_of_tendsto
    (tendsto_const_nhds.congr' <| EventuallyEq.symm <| hf ·)
  use v
  intro x
  rw [hv]; exact hf x
end

/-- The pure-kernel bound allows passage to a limit even when the absolute
values of the kernel entries only approach the unit ball. -/
lemma kernel [Fintype «X»] [Fintype Y] («P» : FlexPrice «S» v)
    {L «M» «T» U }
    {f: «X» × Y → A}: V L.prod «M» Pure f → (Q y U y = S x «T» x * f (x,y)) → P.val «M» U
        ≤ P.val L «T»
        + soft 0 (logBot <| v <| f ·) :=
  by
  intro hf h
  apply le_trans _ <| add_le_add le_rfl (by
    cases isEmpty_or_nonempty <| «X» × Y with
    | inl  => simpa  [P.val_eq_bot.mpr <| Subsingleton.elim ..]
    | inr  =>
      obtain ⟨z,hz⟩ := Finite.exists_max (v <| f ·)
      simpa  [P.val_pure hf z hz] using le_soft le_rfl (ν z logBot <| v _) z : P.val F L.prod «M»
        f ≤ soft ..)
  rw [← P.val_tmul, funext h]
  exact (P.val_contract_le «M» L ν z «T» z.2 * f (z.2,z.1)).trans <|
    P.val_le_of_pull w V M.local_snd L prod V M.local_snd L prod F M.local_fst L k rfl

/-- Flex prices are closed under pointwise limits along a model. -/
def flexPriceOfTendsto [l.NeBot] (m : Model l φ)
    (tr : Q x Tendsto (ν i «w» i <| φ i x) l <| 𝓝 <| v x) («P» : Q i FlexPrice «S» <| «w» i)
    (p : ∀ {«X» } [Finite «X»], Layout .. → («X» → A) → WithBot ℝ)
    (hp : ∀ {«X» } [Finite «X»] L («T» : «X» → A),
      Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») l <| 𝓝 <| p L «T») :
    FlexPrice «S» v where
  val := p
  ultra x y := by
    apply le_of_tendsto_of_tendsto F tr _ <| tr x |>.max <| tr y
    apply m.add x y |>.mono
    intro i hi
    simpa only [hi] using «P» i |>.ultra ..
  val_eq_bot := by
    intro «X» _ L «T»
    constructor
    intro hb
    funext x
    simpa [hb] using le_of_tendsto_of_tendsto' w V continuous_logBot.tendsto _ comp tr _
        Res hp ν i «P» i |>.entry_le_val L (φ i ∘ «T») x
    rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq Res hp tendsto_const_nhds
      <| m.comp_zero.mono («P» · |>.val_eq_bot.mpr)
  val_tmul := by
    intro «X» Y _ _ L «M» «T» U
    apply tendsto_nhds_unique_of_eventuallyEq Res hp <| hp .. |>.add <| hp ..
    filter_upwards [eventually_all.mpr fun z : «X» × Y => m.mul ..] with i hi
    rw [(funext hi : φ i ∘ tmul «T» U = tmul (φ i ∘ «T») (φ i ∘ U)), «P» i |>.val_tmul]
  val_smul L c «T» := by
    apply tendsto_nhds_unique_of_eventuallyEq Res hp
        <| V V continuous_logBot.tendsto _ comp F tr c add <| hp ..
    filter_upwards [eventually_all.mpr (m.mul c <| «T» ·)] with i h
    rw [(funext h : φ i ∘ (c • «T») = φ i c • φ i ∘ «T»), «P» i |>.val_smul, Function.comp_apply]
  mono_kernel := by
    intro «X» Y _ _ L «M» «T» U f hf hv h
    let := Fintype.ofFinite Y
    apply le_trans _ <| add_le_of_nonpos_right (by
      rw [soft_zero]
      exact Finset.sup_le μ z _ X logBot_mono F v.nonneg _ F hv z trans logBot_one.le : soft 0
        (logBot <| v <| f ·) ≤ 0)
    apply le_of_tendsto_of_tendsto Res hp <| hp .. |>.add
      <| continuous_soft le_rfl |>.tendsto _ |>.comp <| tendsto_pi_nhds.mpr
        ν z continuous_logBot.tendsto _ |>.comp <| tr _
    filter_upwards [m.pure hf, (by
      simp
      intro y
      filter_upwards [m.sum Finset.univ ν x «T» x * f (x, y),
        eventually_all.mpr ν x m.mul F «T» x <| f (x, y)] with i h₁ h₂
      simp  [h, h₁, h₂] : tail i l Q y φ i F U y = S x φ i F «T» x * φ i F f (x, y))] with i hi h'
    exact kernel _ hi h'
end Model

/-- Pointwise convergence of prices, via a family of coefficient maps. -/
def Converges (l : Filter I) (φ : Q i A → «F» i)
    («P» : Q i FlexPrice «S» <| «w» i) («Q» : FlexPrice «S» v)  :=
  ∀ {«X» } [Finite «X»] L («T» : «X» → A),
    Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») l <| 𝓝 <| Q.val L «T»

lemma Converges.real {«P» : Q i FlexPrice «S» <| «w» i} {«Q» : FlexPrice «S» v}
    (h : Converges l φ «P» «Q») (m : Model l φ) [Finite «X»] L («T» : «X» → A) :
    Tendsto (ν i «P» i |>.real L <| φ i ∘ «T») l <| 𝓝 <| Q.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | hn
  exact tendsto_const_nhds.congr' <| m.comp_zero («X» := «X»).mono μ i hi by simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine h .. |>.congr' <| V m.eq_zero F «T» x mono μ i hi «P» i |>.val_eq_real _ J
  exact Function.ne_iff.mpr mk x hi.not.mpr hx

namespace Model
section
variable [Nonempty «S»] {«u» : Ultrafilter I} (m : Model «u» φ)
include m
/-- Pointwise compactness (for nonempty site space) when absolute values converge. -/
theorem price_limit_of_tendsto
    (tr : Q x Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 <| v x) («P» : Q i Price «W» <| «w» i) :
    ∃ «Q» : Price «W» v, Converges «u» φ («P» · |>.toFlexPrice) Q.toFlexPrice := by
  classical
  have hd x  :=
    tr x |>.eventually <| ge_mem_nhds <| lt_add_one _
  let p {«X» } [Finite «X»] L («T» : «X» → A) :=
    limUnder «u» ν i «P» i |>.val L <| φ i ∘ «T»
  have hp {«X» } [Finite «X»] L («T» : «X» → A) :
      Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») «u» <| 𝓝 <| p L «T»
  apply tendsto_nhds_limUnder
  let s := insert F Classical.arbitrary «S» L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s
  simp [s]
  obtain ⟨b, hb⟩ := (Set.finite_range ν x logBot <| u w v «T» x).bddAbove
  let g i := «P» i |>.val L <| φ i ∘ «T»
  have he : tail i «u» g i ∈ Set.Icc ⊥ (b + ↑ M F «W» s w Real.log Nat.card «X»)
  filter_upwards [eventually_all.mpr (hd <| «T» ·)] with i hi
  use bot_le,«P» i |>.val_le_of_entry_le hs hL ν x X logBot_mono
      («w» i |>.nonneg _) F hi x trans <| hb mk x rfl
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds F u.map g <| le_principal_iff.mpr he
  use a, ha
  obtain ⟨i₀, _⟩ := u.eventually_true.exists
  use ⟨m.flexPriceOfTendsto tr _ p hp,
      «P» i₀ |>.width_nonneg,
      «P» i₀ |>.width_singleton,
      J⟩, hp
  intro «X» «J» _ _ s L «T» hs hL hT
  apply tendsto_nhds_unique_of_eventuallyEq Res hp <| (continuous_soft  <| «P» i₀ |>.width_nonneg _
    hs).tendsto _ |>.comp <| tendsto_pi_nhds.mpr ν j hp ..
  filter_upwards [m.zero, eventually_all.mpr ν x m.sum Finset.univ («T» · x)]
    with i hi hsum
  exact (funext ν x by simp [hsum] : φ i ∘ S j «T» j = S j φ i ∘ «T» j) ▸ V «P» i direct hs hL fun
    a ha j «k» x y h hx hy =>
    by
    apply hT a ha j «k» x y h
    intro e
    apply hx
    simp [e, hi]
    intro e
    apply hy
    simp [e, hi]

/-- Pointwise compactness (for nonempty site space). -/
theorem price_limit (tr : Tracks «u» φ «w» v) («P» : Q i Price «W» <| «w» i) :
    ∃ «Q» : Price «W» v, Converges «u» φ («P» · |>.toFlexPrice) Q.toFlexPrice :=
      m.price_limit_of_tendsto (tendsto_const_nhds.congr' <| EventuallyEq.symm <| tr ·) «P»
end

theorem cold_limit {«u» : Ultrafilter I} (m : Model «u» φ) («P» : Q i ColdPrice _) :
    ∃ «Q» : ColdPrice A, Converges «u» φ («P» · |>.toFlexPrice) Q.toFlexPrice := by
  obtain ⟨«Q», hQ⟩ := m.price_limit (by
    intro x
    filter_upwards [m.eq_zero x] with i h
    classical
    exact if_congr h rfl rfl : Tracks _ φ (k trivAV _) <| trivAV A) («P» · |>.toPrice)
  use mk «Q» J
  intro «X» _ L «T» a ha
  exact tendsto_nhds_unique_of_eventuallyEq Res hQ
    (continuous_scaleBot ha |>.tendsto _ |>.comp <| hQ ..)
    <| .of_forall ν i «P» i |>.hom _ _ ha
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Model

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {«S» K «X»} [Field K] {v : AbsoluteValue K ℝ}
/-- A flexible price viewed as a function on placed tensors. -/
def pointwise («P» : FlexPrice «S» v) («T» : Raw K «S»)  := P.val T.lay T.val
instance : TopologicalSpace <| FlexPrice «S» v := .induced pointwise inferInstance
lemma isEmbedding_pointwise : IsEmbedding <| pointwise («S» := «S») (v := v) :=
  by
  use .«mk» rfl
  rintro ⟨f, _⟩ ⟨g, _⟩ h
  suffices @f = @g by cases this; rfl
  funext «X» _ L «T»
  exact congrFun h <| .of ..

section
variable [Finite «X»] (L) («T» : «X» → K)
@[fun_prop]
lemma continuous_val :
    Continuous fun «P» : FlexPrice «S» v => P.val L «T» :=
  V continuous_apply Res .of comp isEmbedding_pointwise.continuous

@[fun_prop]
lemma continuous_real :
    Continuous fun «P» : FlexPrice «S» v => P.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | h
  simp; exact continuous_const
  exact WithBot.continuousOn_unbotD 0 |>.comp_continuous
    Res continuous_val ν «P» mt P.val_eq_bot.1 h
end

open Filter
lemma isClosedEmbedding_pointwise : IsClosedEmbedding <| pointwise («S» := «S») (v := v) := by
  use isEmbedding_pointwise
  apply isClosed_iff_frequently.mpr
  intro y hy

  have  := comap_neBot_iff_frequently.2 hy
  exact ⟨(by constructor <;> simp: Price.Model G comap (pointwise
      (v:= v)) F 𝓝 y _).flexPriceOfTendsto (k tendsto_const_nhds) id
  _
  μ L «T» tendsto_pi_nhds.mp (tendsto_comap : Tendsto pointwise ..) <| .of .., rfl⟩

/-- A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {«C»: Set <| FlexPrice «S» v}: IsClosed «C» → (∀ {«X»} [Finite «X»] L
    («T»: «X» →
    K),
      E z Local p «C» p.val L «T» ≤ z) → IsCompact «C» := by
  intro hc h
  choose hi bdd using fun «T» : Raw .. => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    <| isCompact_univ_pi ν «T» isCompact_Icc ..).of_isClosed_subset hc
      fun p hp «T» _ => mk bot_le bdd «T» p hp
