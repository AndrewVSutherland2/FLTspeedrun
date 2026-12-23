import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Multiplexing local reindexings

Each word of a fixed type is a local pullback of every other. A shared label
selects one map per site. In the reverse direction each site tests whether
its chosen word agrees with the input block. This uses only zero-one masks.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor Classical
section

variable {«X» I «J» «S» «K» : Type} [Field «K»] {v : AbsoluteValue «K» ℝ} («p» : FlexPrice «S» v)
  [Finite «X»] [Fintype I] [Fintype «J»] {s : Finset «S»} {L : Layout «S» «X»}

omit [Finite «X»] [Fintype «J»] in
/-- Glue local maps at independently chosen labels. On constant labels the
selector is exactly the selected map, by separation of the layout. -/
lemma selector (hL : L.supp ⊆ s) (g : «J» → «X» → «X») (hg : Q j L.Local L <| g j) :
    ∃ f : «X» × (s → «J») → «X», V L.prod G Layout.shared Subtype.val «J» «Local» L f ∧
      R x j f (x,k j) = g j x := by
  choose f hf using fun z : «X» × (s → «J») => L.glue z.1
    (if h : · ∈ s then g F z.2 _ z.1 else z.1)
  refine receipt f (fun a x y h => J) μ x j L.separate ν a J
  refine L.trans Res hf <| L.trans J p L.symm hf ..
  split
  rename_i ha
  rw [h.2 ⟨a,ha⟩ rfl]
  exact hg _ a h.1
  exact h.1
  by_cases  a ∈ s
  grind
  grind [L.rel_of_notMem]
variable (hs : s.Nonempty) (hL : L.supp ⊆ s)
include hs hL

lemma sum_pull {«T» } {U : «J» → «X» → «K»}
    (h : Q j E g L.Local L g ∧ Q x U j x = «T» F g x) :
    p.val L S j U j ≤ p.val F L.prod G Layout.shared Subtype.val «J»
      G tmul «T» W shared s «J» «K» := by
  have  := hs.to_subtype
  choose g hg hU using h
  obtain ⟨f,hf,e⟩ := selector hL g hg
  refine (p.val_contract_le L G Layout.shared Subtype.val «J»
    ν z shared s «J» «K» z.2 * «T» F f z).trans_eq' J |>.trans J
  congr
  funext x
  simpa [e, hU] using Layout.sum_shared_mul ν y «T» <| f (x,y)
  exact p.val_le_of_pull w hf.prod L.local_snd _ k mul_comm ..

lemma extract_pull {«T» U }
    (ht : IsBlock s L «T») (e : «J» → I) : Function.Injective e → (Q j E g L.Local L g ∧ Q x U x
        = «T» F e j F g x) → p.val F L.prod G Layout.shared Subtype.val «J» G tmul U W shared s
            «J» «K» ≤
      p.val L (S i «T» i) := by
  intro he h
  choose g hg hU using h
  obtain ⟨f,hf,eq⟩ := selector hL g hg
  let «P» (a : s) q := E z L.rel a F f q z ∧ «T» w e q.2 a z ≠ 0
  let «M» q := if Q a «P» a q then T 1 «K» else 0
  refine p.val_le_of_pull_mul hf (g := «M») J (by grind) J
  rw [(by
    simp [«M», Finset.prod_boole] : «M» = (∏ a, if «P» a · then 1 else 0))]
  refine Layout.pure_prod μ a _ Layout.At.pure (s := a.val) J
  intro x y r
  have : «P» a x ↔ «P» a y
  unfold «P»
  exact r.2 a rfl ▸ exists_congr ν z and_congr_left k mk w L.trans L.symm G hf a r L.trans <| hf a r
  simp_all
  rintro ⟨x,b⟩
  let := (x,b)
  have uniq i (hi : «T» i F f this ≠ 0) (hp : Q c «P» c this) c : i = e F b c
  obtain ⟨z,hz,hne⟩ := hp c
  exact P P G ht _ c.property hz hi hne
  rw [tmul_apply, Finset.sum_apply]
  unfold «M» shared
  split
  rw [mul_one, hU .., ← (by
    convert eq .. using 3
    grind : f this = g F b G .«mk» hs.choose hs.choose_spec x)]
  split
  rw [mul_one, Finset.sum_eq_single _ names i _ hi by
    by_contra ; tauto (by simp)]
  rename_i hp
  exact Classical.byContradiction ν hn hp ν c receipt _ Res L.refl by grind
  rename_i hb
  rw [mul_zero]
  split
  rename_i hp
  rw [mul_one, Finset.sum_eq_zero]
  intro i _
  by_contra hn
  exact hb μ c d he <| uniq i hn hp c K symm.trans uniq i hn hp d
  simp
end
variable {«S» «K»} [Field «K»] {v : AbsoluteValue «K» ℝ} («p» : FlexPrice «S» v)
variable (s : Finset «S»)

/-- A crude sum bound (on tensors placed on sites in `s`):
there exists `c` such that a sum costs at most the maximum price plus
`c` times log of the number of terms. -/
def Crude :=
  E c Z c ∧
    ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
      L.supp ⊆ s →
      ∀ («T» : I → «X» → «K») {b }, (Q i p.val L F «T» i ≤ b) →
        p.val L S i «T» i ≤ b + ↑ M c w Real.log Fintype.card I

/-- Soft sum inequality, on a finite set of sites, at a given width. -/
def Fold «w»   :=
  ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
    L.supp ⊆ s →
    ∀ «T» : I → «X» → «K», p.val L S i «T» i ≤ soft «w» (p.val L <| «T» ·)

lemma Fold.crude {«p» : FlexPrice «S» v} {s «w» } : p.Fold s «w» → Z «w» → p.Crude s :=
  μ h hw receipt «w» hw fun hL «T» _ hub => h hL «T» K trans soft_le_add_log_card hw hub

variable {s : Finset «S»} {«w»} {«X» I : Type} [Finite «X»] [Fintype I]
  {n : ℕ}
open Filter Topology

open scoped Classical in
lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c } : Z c → (Q n n • x
    ≤ n • y + ↑ M c w Real.log Fintype.card (I → Fin u n)) → x ≤ y :=
  by
  intro hc h
  cases x with
  | bot => exact bot_le
  | coe  =>
    cases y with
    | bot => simpa using h 1
    | coe y =>
      apply WithBot.coe_le_coe.mpr
      apply ge_of_tendsto <| by
        have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) _ := nhdsWithin_le_nhds
        simpa using V this.mul_const F Real.log 2 const_mul c |>.const_add y
      filter_upwards [self_mem_nhdsWithin] with ε this
      obtain ⟨n, hn, he⟩ := (eventually_gt_atTop 0 K and eventually_bits_types I <| this).exists
      specialize h n
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
        nsmul_eq_mul, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Flat.bits_log] at h
      apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
      apply h.trans
      rw [mul_add, mul_left_comm _ c, ← mul_assoc T n ℝ, mul_comm _ ε]
      gcongr
variable («T» : I → «X» → «K»)
abbrev word (f : Fin n → I) := tpi («T» <| f ·)

omit [Finite «X»] in
lemma pow_expand n : tpow (S i «T» i) n = S f word «T» f := by
  funext
  simp [ Fintype.prod_sum]

omit [Finite «X»] [Fintype I] in
lemma word_pull (L : Layout «S» «X») («T» : I → «X» → «K»)
    {f g } : wordType f = wordType g → E «u» V L.pow n «Local» F L.pow n «u» ∧ Q x word «T» g x
        = word «T» f F «u» x :=
  by
  intro h
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  use μ x j x <| e j, k k k μ h j h _, ν x (Fintype.prod_equiv e _ _ ν j by simp  [he]).symm
abbrev Fiber (a : I → Fin u n) := {f // wordType f = a}

-- Total soft budget for words of type a.
def pot «w» (L : Layout ..) («T» : I → «X» → «K») a :=
  soft «w» fun f : Fiber a => p.val F L.pow n <| word «T» f.val

open scoped Classical in
lemma soft_expand «w» L («T» : I → «X» → «K») n :
    n • soft «w» (p.val L <| «T» ·) =
      soft «w» fun a : I → Fin u n => pot «p» «w» L «T» a := by
  simpa only [nsmul_soft, pot, p.val_tpi] using soft_fiberwise ..

lemma pot_eq «w» L («T» : I → «X» → «K») {a } (f : Fiber a) :
    pot «p» «w» L «T» a = p.val F L.pow n G word «T» f.val +
      ↑ M «w» w Real.log Fintype.card F Fiber a := by
  have : Nonempty _ := .intro f
  rw [pot, ← soft_const]
  refine congrArg _ <| funext ν g J
  obtain ⟨e, he⟩ := perm_of_wordType_eq <| g.property.trans f.property.symm
  simp only [ p.val_tpi]
  apply Fintype.sum_equiv e
  simp  [he]

/-- Sharp sum inequality at width `w` from crude inequality and
shared-label upper bound. -/
lemma Crude.fold_of_shared {«p»: FlexPrice «S» v}: p.Crude s → s.Nonempty → Z «w» → (∀ «J»
    [Fintype «J»]
    [Nonempty «J»],
      p.val G Layout.shared Subtype.val «J» W shared s «J» «K» ≤
        ↑ M «w» w Real.log Fintype.card «J») → p.Fold s «w» := by
  intro h hs hw hsh
  classical
  obtain ⟨c, hc, h⟩ := h
  intro «X» I _ _ L hL «T»
  apply le_of_log_types I hc
  intro n
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have := L.supp_pow n |>.trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h this _ ν a le_trans J <| le_soft hw _ a
  rcases isEmpty_or_nonempty <| Fiber a with he | hn
  simp
  rw [pot_eq ..]
  refine le_trans J <| add_le_add le_rfl <| hsh _
  rw [← p.val_tmul]
  exact p.sum_pull hs this ν g word_pull L «T» <| Classical.choice hn |>.property.trans
    g.property.symm

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
lemma le_block_of_shared (hs : s.Nonempty) (hw : Z «w»)
    (hsh : ∀ «J» [Fintype «J»] [Nonempty «J»],
      ↑ M «w» w Real.log Fintype.card «J» ≤
        p.val G Layout.shared Subtype.val «J» W shared s «J» «K»)
    {L : Layout ..} (hL : L.supp ⊆ s) {«T» : I → «X» → «K»} : IsBlock s L «T» → soft «w» (ν i p.val
        L
        <| «T» i) ≤ p.val L S i «T» i :=
  by
  intro hb
  classical
  apply le_of_log_types I hw
  intro n
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  apply soft_le_add_log_card hw
  intro a
  rcases isEmpty_or_nonempty <| Fiber a with he | hn
  simp [pot]
  rw [pot_eq ..]
  apply le_trans <| add_le_add le_rfl <| hsh _
  rw [← p.val_tmul]
  exact p.extract_pull hs (L.supp_pow n |>.trans hL) (by
    intro a ha i j x y r hx hy
    simp  [ Finset.prod_eq_zero_iff,  Finset.mem_univ] at hx hy
    exact funext ν «k» hb a ha _ _ _ _ F r «k» F hx «k» <| hy «k») Subtype.val
    Subtype.val_injective
    ν g word_pull L «T» <| g.property.trans (Classical.choice hn).property.symm
