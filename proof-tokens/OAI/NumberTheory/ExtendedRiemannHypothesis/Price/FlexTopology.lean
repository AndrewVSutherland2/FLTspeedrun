-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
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
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v) {L : Layout S X} {s : Finset S}

/-- Tag each summand with an explicit basis vector, distinguishable
at every site in s. -/
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout ..} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j) (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) fun y => if y = f i then 1 else 0) =
      soft (W s) fun i => P.val L <| T i := by
  rw [P.direct hs <| (L.supp_prod M).trans <| Set.union_subset hL hM]
  simp [P.val_tmul, P.val_delta]
  intro a ha i j x y h hx hy
  simp at hx hy
  apply hf a ha
  simpa  [ hx.1,  hy.1] using h.2

/-- Folding: the sum bound in soft-max form. -/
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) fun i => P.val L <| T i := by
  let f i : s → I := fun _ => i
  rw [← P.direct_tags hs hL ((Layout.supp_pi _).trans <| Set.iUnion_subset fun a =>
      (Layout.supp_atom ..).trans <| Set.singleton_subset_iff.mpr a.property) (f := f) (fun a ha i j
        h => h ⟨a,ha⟩ rfl) T]
  apply (P.val_contract_le ..).trans_eq'
  congr 
  funext 
  simp [Finset.sum_apply, tmul_apply, Finset.sum_comm]

/-- Price of distinguishable basis vectors summed together. -/
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) fun _ : I => 0 := by
  rw [P.direct hs hL]
  simp [P.val_delta]
  intro 
  grind

lemma val_shared_soft [DecidableEq S] [Nonempty I] f X [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W <| Finset.univ.image f) fun _ : X => 0 := by
  let g x : I → X := fun _ => x
  rw [(by
    funext y
    rw [Finset.sum_apply]
    let i  := Classical.arbitrary I
    rw [Finset.sum_eq_single <| y i]
    unfold shared
    grind
    exact fun x _ hx => ite_eq_right fun h => hx (congrFun h i).symm
    simp : shared I X K = ∑ x, fun y => if y = g x then 1 else 0)]
  apply P.val_label_soft <| Finset.univ_nonempty.image f
  exact (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
    (Layout.supp_atom ..).trans <| Set.singleton_subset_iff.mpr <| by simp
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] a b X [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) fun _ : X => 0 := by
  rw [(by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm] : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0)]
  apply P.val_label_soft <| by simp
  exact (Layout.supp_prod ..).trans <| Set.union_subset
    ((Layout.supp_atom ..).trans <| by simp)
    <| (Layout.supp_atom ..).trans <| by simp
  simp

/-- Price of a shared label. -/
lemma val_shared [DecidableEq S] [Nonempty I] f X [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] a b X [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b } (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans <| soft_le_add_log_card (P.width_nonneg _ hs) h

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L <| T j) Finset.univ_nonempty
  use i, P.val_sum_le hs hL fun j => hi j <| Finset.mem_univ _

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => by
    apply hT
    simp
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0
  intro h
  simp [h] at hi
  use i, hn
  rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) T U :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa  using
    P.val_sum_le hs hL (T := ![T,U]) 
      <| by intro i; fin_cases i <;> simp

/-- Entry upper bound extends to price with overhead width × log-dimension. -/
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T } {b } (h : ∀ x, logBot (v <| T x) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E x := T x • fun y => if y = x then 1 else 0
  rw [(funext fun y => by simp [E] : T = ∑ x, E x), Nat.card_eq_fintype_card]
  apply P.val_sum_le hs hL
  intro x
  simpa [E, P.val_smul, P.val_delta] using h x
end

open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
/-- The ring laws hold eventually for each pair of elements. -/
structure Model l (φ : ∀ i, A → F i)  where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add x y : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul x y : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
namespace Model
variable (m : Model l φ)
include m
lemma sum {J } s (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add ..] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J } s (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul ..] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma eq_zero x : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] 
  grind

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 := m.zero.mono fun _ h => funext fun _ => h
lemma pure [Finite X] {L : Layout S X} {T } (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure <| φ i ∘ T := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn x : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x)
  filter_upwards [m.mul .., m.prod ..] with i h₁ h₂
  rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  use s, φ i c, fun a x => φ i <| f a x, fun a x y e => congrArg _ <| hf a x y e, hi

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  simp
  intro y
  filter_upwards [m.sum Finset.univ fun x => T x * f (x, y),
    eventually_all.mpr fun x => m.mul (T x) <| f (x, y)] with i h₁ h₂
  simp  [h, h₁, h₂]
end Model

/-- The limiting absolute value is correct eventually, on each element. -/
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ)  :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i <| T x) = v (T x) := eventually_all.mpr fun x => h _

namespace Model
lemma tracks_triv (m : Model l φ) : Tracks l φ (fun _ => trivAV _) <| trivAV A := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  classical
  exact if_congr h rfl rfl

/-- Pointwise convergence of the absolute values suffices to pass all
absolute value laws to the limit. Nonvanishing uses the inverse in the model. -/
lemma av_of_tendsto [l.NeBot] (m : Model l φ) {f : A → ℝ}
    (hf : ∀ x, Tendsto (fun i => w i <| φ i x) l <| 𝓝 <| f x) :
    ∃ v : AbsoluteValue .., ∀ x, v x = f x := by
  have fm x y : f (x*y) = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf x).mul <| hf y)
      <| (m.mul x y).mono fun i hi => by simp  [hi,map_mul]
  have f1 : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
      <| m.one.mono fun i hi => by simp  [hi,map_one]
  use ⟨.mk f fm,fun x => ge_of_tendsto' (hf x) fun i => (w i).nonneg _,?_,?_⟩, fun _ => rfl
  intro x
  change f x = 0 ↔ _
  constructor
  intro hz
  by_contra h
  rw [← mul_inv_cancel₀ h, fm, hz, zero_mul] at f1
  exact zero_ne_one f1
  rintro rfl
  exact tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
    <| m.zero.mono fun i hi => by simp  [hi,map_zero]
  intro x y
  refine le_of_tendsto_of_tendsto (hf _) ((hf x).add <| hf y) <| (m.add x y).mono fun i hi => ?_
  simpa only [hi] using (w i).add_le ..

lemma track_of_stable [l.NeBot] (m : Model l φ) (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  obtain ⟨v, hv⟩ := m.av_of_tendsto  
    fun x => tendsto_const_nhds.congr' <| EventuallyEq.symm <| hf x
  use v
  intro x
  rw [hv]; exact hf x

/-- The pure-kernel bound allows passage to a limit even when the absolute
values of the kernel entries only approach the unit ball. -/
lemma kernel [Fintype X] [Fintype Y] (P : FlexPrice S v)
    {L } {M } {T } {U }
    {f : X × Y → A} (hf : (L.prod M).Pure f) (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    P.val M U ≤ P.val L T + soft 0 fun z => logBot <| v <| f z := by
  apply le_trans _ <| add_le_add le_rfl (by
    cases isEmpty_or_nonempty <| X × Y with
    | inl  => simpa  [P.val_eq_bot.mpr <| Subsingleton.elim ..] 
    | inr  =>
      obtain ⟨z,hz⟩ := Finite.exists_max fun z => v <| f z
      simpa  [P.val_pure hf z hz] using le_soft le_rfl (fun z => logBot <| v _) z : P.val (L.prod M)
        f ≤ soft ..)
  rw [← P.val_tmul, funext h]
  exact (P.val_contract_le M L fun z => T z.2 * f (z.2,z.1)).trans <|
    P.val_le_of_pull ((M.local_snd L).prod <| (M.local_snd L).prod <| M.local_fst L) fun _ => rfl

/-- Flex prices are closed under pointwise limits along a model. -/
def flexPriceOfTendsto [l.NeBot] (m : Model l φ)
    (tr : ∀ x, Tendsto (fun i => w i <| φ i x) l <| 𝓝 <| v x) (P : ∀ i, FlexPrice S <| w i)
    (p : ∀ {X } [Finite X], Layout .. → (X → A) → WithBot ℝ)
    (hp : ∀ {X } [Finite X] L (T : X → A),
      Tendsto (fun i => (P i).val L <| φ i ∘ T) l <| 𝓝 <| p L T) :
    FlexPrice S v where
  val := p
  ultra x y := by
    apply le_of_tendsto_of_tendsto (tr _) <| (tr x).max <| tr y
    apply (m.add x y).mono
    intro i hi
    simpa only [hi] using (P i).ultra ..
  val_eq_bot := by
    intro X _ L T
    constructor
    intro hb
    funext x
    simpa [hb] using le_of_tendsto_of_tendsto' ((continuous_logBot.tendsto _).comp <| tr _)
        (hp ..) fun i => (P i).entry_le_val L (φ i ∘ T) x
    rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq (hp ..) tendsto_const_nhds
      <| m.comp_zero.mono fun i => (P i).val_eq_bot.mpr
  val_tmul := by
    intro X Y _ _ L M T U
    apply tendsto_nhds_unique_of_eventuallyEq (hp ..) <| (hp ..).add <| hp ..
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul ..] with i hi
    rw [(funext hi : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U)), (P i).val_tmul]
  val_smul L c T := by
    apply tendsto_nhds_unique_of_eventuallyEq (hp ..) <| ((continuous_logBot.tendsto _).comp <| tr
      c).add <| hp ..
    filter_upwards [eventually_all.mpr fun x => m.mul c <| T x] with i h
    rw [(funext h : φ i ∘ (c • T) = φ i c • φ i ∘ T), (P i).val_smul, Function.comp_apply]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    let := Fintype.ofFinite Y
    apply le_trans _ <| add_le_of_nonpos_right (by
      rw [soft_zero]
      exact Finset.sup_le fun z _ => (logBot_mono (v.nonneg _) <| hv z).trans logBot_one.le : soft 0
        (fun z => logBot <| v <| f z) ≤ 0)
    apply le_of_tendsto_of_tendsto (hp ..) <| (hp ..).add
      <| ((continuous_soft le_rfl).tendsto _).comp <| tendsto_pi_nhds.mpr
        fun z => (continuous_logBot.tendsto _).comp <| tr _
    filter_upwards [m.pure hf, m.transfer h] with i hi h'
    exact kernel _ hi h'
end Model

/-- Pointwise convergence of prices, via a family of coefficient maps. -/
def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S <| w i) (Q : FlexPrice S v)  :=
  ∀ {X } [Finite X] L (T : X → A),
    Tendsto (fun i => (P i).val L <| φ i ∘ T) l <| 𝓝 <| Q.val L T

lemma Converges.real {P : ∀ i, FlexPrice S <| w i} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ) [Finite X] L (T : X → A) :
    Tendsto (fun i => (P i).real L <| φ i ∘ T) l <| 𝓝 <| Q.real L T := by
  rcases eq_or_ne T 0 with rfl | hn
  exact tendsto_const_nhds.congr' <| m.comp_zero (X := X).mono fun i hi => by simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h ..).congr' <| (m.eq_zero <| T x).mono fun i hi => (P i).val_eq_real _ ?_
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩

namespace Model
/-- Pointwise compactness (for nonempty site space) when absolute values converge. -/
theorem price_limit_of_tendsto [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : ∀ x, Tendsto (fun i => w i <| φ i x) u <| 𝓝 <| v x) (P : ∀ i, Price W <| w i) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  have hd x  :=
    (tr x).eventually <| ge_mem_nhds <| lt_add_one _
  let p {X } [Finite X] L (T : X → A) :=
    limUnder u fun i => (P i).val L <| φ i ∘ T
  have hp {X } [Finite X] L (T : X → A) :
      Tendsto (fun i => (P i).val L <| φ i ∘ T) u <| 𝓝 <| p L T
  apply tendsto_nhds_limUnder
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s
  simp [s]
  obtain ⟨b, hb⟩ := (Set.finite_range fun x => logBot <| v (T x) + 1).bddAbove
  let g i := (P i).val L <| φ i ∘ T
  have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ (b + ↑(W s * Real.log (Nat.card X)))
  filter_upwards [eventually_all.mpr fun x => hd <| T x] with i hi
  use bot_le, (P i).val_le_of_entry_le hs hL fun x =>
    (logBot_mono ((w i).nonneg _) <| hi x).trans <| hb ⟨x,rfl⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g) <| le_principal_iff.mpr he
  use a, ha
  obtain ⟨i₀, _⟩ := u.eventually_true.exists
  use ⟨m.flexPriceOfTendsto tr _ p hp,
      (P i₀).width_nonneg,
      (P i₀).width_singleton,
      ?_⟩, hp
  intro X J _ _ s L T hs hL hT
  apply tendsto_nhds_unique_of_eventuallyEq (hp ..) <| ((continuous_soft  <| (P i₀).width_nonneg _
    hs).tendsto _).comp <| tendsto_pi_nhds.mpr fun j => hp ..
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ fun j => T j x]
    with i hi hsum
  exact (funext fun x => by simp [hsum] : φ i ∘ ∑ j, T j = ∑ j, φ i ∘ T j) ▸ (P i).direct hs hL fun
    a ha j k x y h hx hy =>
    by
    apply hT a ha j k x y h
    intro e
    apply hx
    simp [e, hi]
    intro e
    apply hy
    simp [e, hi]

/-- Pointwise compactness (for nonempty site space). -/
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W <| w i) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice :=
      m.price_limit_of_tendsto (fun x => tendsto_const_nhds.congr' <| EventuallyEq.symm <| tr x) P

theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice _) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  use ⟨Q, ?_⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ ..)
    (((continuous_scaleBot ha).tendsto _).comp <| hQ ..)
    <| .of_forall fun i => (P i).hom _ _ ha
end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
/-- A flexible price viewed as a function on placed tensors. -/
def pointwise (P : FlexPrice S v) (T : Raw K S)  := P.val T.lay T.val
instance : TopologicalSpace <| FlexPrice S v := .induced pointwise inferInstance
lemma isEmbedding_pointwise : IsEmbedding <| pointwise (S := S) (v := v) :=
  by
  use .mk rfl
  rintro ⟨f, _⟩ ⟨g, _⟩ h
  suffices @f = @g by cases this; rfl
  funext X _ L T
  exact congrFun h <| .of ..

instance : T2Space <| FlexPrice S v := isEmbedding_pointwise.t2Space

@[fun_prop]
lemma continuous_val [Finite X] L (T : X → K) :
    Continuous fun P : FlexPrice S v => P.val L T :=
  (continuous_apply <| .of ..).comp isEmbedding_pointwise.continuous

@[fun_prop]
lemma continuous_real [Finite X] L (T : X → K) :
    Continuous fun P : FlexPrice S v => P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  simp; exact continuous_const
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val ..) fun P => mt P.val_eq_bot.1 h

open Filter
lemma isClosedEmbedding_pointwise : IsClosedEmbedding <| pointwise (S := S) (v := v) := by
  use isEmbedding_pointwise
  apply isClosed_iff_frequently.mpr
  intro y hy
  let l := comap (pointwise (v := v)) <| 𝓝 y
  have  := comap_neBot_iff_frequently.2 hy
  exact ⟨(by constructor <;> simp : Price.Model l _).flexPriceOfTendsto  (fun _ =>
    tendsto_const_nhds) id
  _
  fun L T => tendsto_pi_nhds.mp (tendsto_comap : Tendsto pointwise ..) <| .of .., rfl⟩

/-- A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {C : Set <| FlexPrice S v} (hc : IsClosed C)
    (h : ∀ {X } [Finite X] L (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw .. => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    <| isCompact_univ_pi fun T => isCompact_Icc ..).of_isClosed_subset hc
      fun p hp T _ => ⟨bot_le, bdd T p hp⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
