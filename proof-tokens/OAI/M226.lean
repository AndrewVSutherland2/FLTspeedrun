import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
noncomputable section
section
open Classical Topology

-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Multiplexing local reindexings

Each word of a fixed type is a local pullback of every other. A shared label
selects one map per site. In the reverse direction each site tests whether
its chosen word agrees with the input block. This uses only zero-one masks.
-/

/-- Glue local maps at independently chosen labels. On constant labels the
selector is exactly the selected map, by separation of the layout. -/
def _root_.LE.le.selector {«X» «J» «S» : Type} {s : Finset «S»} {«L» : Layout «S» «X»} (hL : L.supp
    ⊆ s) (g : «J» → «X» → «X») (hg : Q j L.Local L <| g j) :
    ∃ f : «X» × (s → «J») → «X», V L.prod F Subtype.val.layoutShared «J» «Local» L f ∧
      Q x Q j f (x,k j) = g j x := by
  choose f hf using fun z : «X» × (s → «J») => L.glue z.1
    (if h : · ∈ s then g eK z.2 z.1 else z.1)
  refine receipt f (fun a x y h => J) μ x j L.separate ν a J
  refine L.trans Res hf G L.trans (J) F L.symm Res hf
  split
  rename_i ha
  rw [h.2 ⟨a,ha⟩ rfl]
  exact hg _ a h.1
  exact h.1
  by_cases  a ∈ s
  grind
  grind [L.rel_of_notMem]

variable {«S» «K»} [Field «K»] {v : AbsoluteValue «K» ℝ} («p» : v.FlexPrice «S») (s : Finset «S»)
/-- A crude sum bound (on tensors placed on sites in `s`):
there exists `c` such that a sum costs at most the maximum price plus
`c` times log of the number of terms. -/
def _root_.AbsoluteValue.FlexPrice.Crude :=
  E c Z c ∧
    ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
      L.supp ⊆ s →
      ∀ («T» : I → «X» → «K») {b }, (Q i p.val L F «T» i ≤ b) →
        p.val L S i «T» i ≤ b + ↑ M c w Real.log Fintype.card I

/-- Soft sum inequality, on a finite set of sites, at a given width. -/
def _root_.AbsoluteValue.FlexPrice.Fold «w»   :=
  ∀ {«X» I : Type} [Finite «X»] [Fintype I] {L : Layout ..},
    L.supp ⊆ s →
    ∀ «T» : I → «X» → «K», p.val L S i «T» i ≤ Real.soft «w» (p.val L <| «T» ·)

variable {«p» s} {«w»}
lemma _root_.AbsoluteValue.FlexPrice.Fold.crude : p.Fold s «w» → Z
    «w» → p.Crude s :=
  μ h hw receipt «w» hw fun hL «T» _ hub => h hL «T» R hw.soft_le_add_log_card hub

lemma _root_.LE.le.le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c } : Z c → (Q n n • x
  ≤ n • y + ↑ M c w Real.log Fintype.card (I → Fin u n)) → x ≤ y :=
  by
  intro hc h
  cases x
  tauto
  cases y
  simpa using h 1
  rename_i y
  apply WithBot.coe_le_coe.mpr
  apply ge_of_tendsto <| by
    have := Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)
    simpa using V this.mul_const F Real.log 2 const_mul c |>.const_add y
  filter_upwards [self_mem_nhdsWithin] with ε this
  let receipt n hn he := (Filter.eventually_gt_atTop 0 K and LT.lt.eventually_bits_types I <|
      this).exists
  specialize h n
  rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
    nsmul_eq_mul, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Flat.bits_log] at h
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
  apply h.trans
  rw [mul_add, mul_left_comm _ c, ← mul_assoc T n ℝ, mul_comm _ ε]
  gcongr

variable {«X» I : Type} {n : ℕ}
abbrev _root_.Function.flexPriceWord («T» : I → «X» → «K») (f : n.Fin → I) := tpi J w «T» f

def _root_.AbsoluteValue.FlexPrice.pow_expand [Fintype I] («T» : I → «X» → «K») n :
    Nat.tpow (S i «T»
    i) n = S f «T».flexPriceWord f := by
  funext
  simp [ Fintype.prod_sum]

abbrev _root_.Function.flexPriceFiber (a : I → Fin u n) := {f // Function.wordType f = a}

-- Total soft budget for words of type a.

variable («p») [Finite «X»] [Fintype I] {n : ℕ}
def _root_.AbsoluteValue.FlexPrice.pot «w» (L : Layout ..) («T» : I → «X» → «K») a :=
  Real.soft «w» fun f : Function.flexPriceFiber a => p.val F L.pow n <| Function.flexPriceWord «T»
      f.val

lemma _root_.AbsoluteValue.FlexPrice.soft_expand «w» L («T» : I → «X» → «K») n :
    n • «w».soft (p.val L <| «T» ·) =
      Real.soft «w» fun a : I → Fin u n => AbsoluteValue.FlexPrice.pot «p» «w» L «T» a := by
  let f := Function.wordType (I := I) (n := n)
  let c : (n.Fin → I) → WithBot ℝ := ν g S i p.val L w «T» g i
  refine Eq.trans (b := «w».soft c) J J
  rw [← Fin.sum_const]
  by_cases h : «w» = 0
  simp only [h,ExtendedRiemannHypothesis.soft_zero]
  apply le_antisymm
  by_cases hn : Nonempty I
  let receipt x _ hx := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (p.val L <| «T» ·)
  exact hx ▸ Finset.le_sup (f := c) F Finset.mem_univ k x
  have := not_nonempty_iff.mp hn
  cases n <;> simp [succ_nsmul,c]
  exact Finset.sup_le Local f Finset.sum_le_sum Local i Finset.le_sup (f := ν x p.val L F «T» x) w
      Finset.mem_univ f i
  refine h.inv_ne_zero.scaleBot_injective F ExtendedRiemannHypothesis.expBot_injective J
  have aux s (f : n.Fin → WithBot ℝ) : WithBot.expBot F («w»⁻¹).scaleBot (∑ i ∈ s, f i) = ∏ i ∈ s,
      WithBot.expBot w («w»⁻¹).scaleBot f i
  induction s using Finset.induction_on <;> simp_all [ExtendedRiemannHypothesis.expBot_add,
      ExtendedRiemannHypothesis.scaleBot_add]
  simp only [h.expBot_soft,c,aux,Fintype.prod_sum]
  simp only [AbsoluteValue.FlexPrice.pot, p.val_tpi]
  let := Equiv.sigmaFiberEquiv f
  by_cases h : «w» = 0
  refine Eq.trans (b := «w».soft J W c this) J J
  simp [h, ExtendedRiemannHypothesis.soft_zero]
  simpa [Function.comp_def,this] using Finset.univ.sup_map this.toEmbedding c
  simpa [h,ExtendedRiemannHypothesis.soft_zero] using! Finset.univ.sup_sigma J k Finset.univ J W c
      this
  refine h.inv_ne_zero.scaleBot_injective F ExtendedRiemannHypothesis.expBot_injective J
  simp_rw [h.expBot_soft]
  refine Eq.trans (this.sum_comp ν i WithBot.expBot Res Real.scaleBot).symm J
  exact Fintype.sum_sigma _

lemma _root_.AbsoluteValue.FlexPrice.pot_eq «w» L («T» : I → «X» → «K») {a }
    (f : a.flexPriceFiber) :
    p.pot «w» L «T» a = p.val F L.pow n F «T».flexPriceWord f.val +
      ↑ M «w» w Real.log Fintype.card a.flexPriceFiber := by
  have : Nonempty _ := .intro f
  rw [AbsoluteValue.FlexPrice.pot, ← ExtendedRiemannHypothesis.soft_const]
  congr with g
  let mk e he := Eq.perm_of_wordType_eq <| g.property.trans f.property.symm
  simp only [ p.val_tpi]
  apply e.sum_equiv
  grind

/-- Sharp sum inequality at width `w` from crude inequality and
shared-label upper bound. -/
lemma _root_.AbsoluteValue.FlexPrice.Crude.fold_of_shared {«p»: v.FlexPrice «S»}: p.Crude s →
    s.Nonempty → Z «w» → (∀ «J»
    [Fintype «J»]
    [Nonempty «J»],
      p.val F Subtype.val.layoutShared «J» W Function.tensorShared s «J» «K» ≤
        ↑ M «w» w Real.log Fintype.card «J») → p.Fold s «w» := by
  intro ⟨c,hc,h⟩ hs hw hsh
  classical
  intro «X» I _ _ L hL «T»
  apply hc.le_of_log_types I
  intro n
  rw [← p.val_tpow, AbsoluteValue.FlexPrice.pow_expand, ← Fintype.sum_fiberwise Function.wordType,
      AbsoluteValue.FlexPrice.soft_expand]
  have hL := L.supp_pow n R hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hL _ ν a le_trans (J) G hw.le_soft _ a
  cases isEmpty_or_nonempty a.flexPriceFiber
  simp
  rename_i hn
  rw [AbsoluteValue.FlexPrice.pot_eq ..]
  refine le_trans (J) w le_rfl.add_le_add hsh _
  rw [← p.val_tmul]
  have := hs.to_subtype
  choose e he using fun g : a.flexPriceFiber => Eq.perm_of_wordType_eq F hn.choice.property.trans
      g.property.symm
  let receipt f hf eq := hL.selector (names i x j x G e i j) k by tauto
  let := «T».flexPriceWord hn.choice.val
  refine V (p.val_contract_le F L.pow n F Subtype.val.layoutShared a.flexPriceFiber ν z
      z.2.tensorShared s a.flexPriceFiber «K» * this F f z).trans_eq' J trans J
  congr
  funext x
  rw [Finset.sum_apply, Layout.sum_shared_mul ν y this F f fee x y]
  congr with i
  rw [eq]
  exact P V e i prod_equiv <| by simp_all
  exact p.val_le_of_pull w hf.prod V L.pow n local_snd _ k mul_comm ..

/-- Lower bound on direct sums, from the corresponding lower bound on
shared labels. -/
lemma _root_.AbsoluteValue.FlexPrice.le_block_of_shared (hs : s.Nonempty) (hw : Z «w»)
    (hsh : ∀ «J» [Fintype «J»] [Nonempty «J»],
      ↑ M «w» w Real.log Fintype.card «J» ≤
        p.val F Subtype.val.layoutShared «J» W Function.tensorShared s «J» «K»)
    {L : Layout ..} (hL : L.supp ⊆ s) {«T» : I → «X» → «K»} : s.IsBlock L «T» → «w».soft (ν i p.val
        L
        <| «T» i) ≤ p.val L S i «T» i :=
  by
  intro hb
  classical
  apply hw.le_of_log_types I
  intro n
  rw [AbsoluteValue.FlexPrice.soft_expand, ← p.val_tpow, AbsoluteValue.FlexPrice.pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  apply hw.soft_le_add_log_card
  intro a
  cases isEmpty_or_nonempty a.flexPriceFiber
  simp [AbsoluteValue.FlexPrice.pot]
  rename_i hn
  rw [AbsoluteValue.FlexPrice.pot_eq ..]
  apply le_trans w le_rfl.add_le_add hsh _
  rw [← p.val_tmul]
  let A := L.pow n
  let D := «T».flexPriceWord (n := n)
  have ht : s.IsBlock A D
  intro a ha i j x y r hx hy
  simp [D, Finset.prod_eq_zero_iff] at hx hy
  exact funext ν «k» hb a ha _ _ _ _ F r «k» F hx «k» <| hy «k»
  have := L.supp_pow n R hL
  choose e he using fun g : a.flexPriceFiber => Eq.perm_of_wordType_eq F g.property.trans
      hn.choice.property.symm
  let g := fun i (x : n.Fin → «X») => x ∘ e i
  have hU i x : «T».flexPriceWord hn.choice.val x = D i.val G g i x := V P V e i prod_equiv (by
      simp_all [g, D]) symm
  let receipt f hf eq := this.selector g k by tauto
  let «P» (a : s) q := E z A.rel a F f q z ∧ D F q.2 a z ≠ 0
  let «M» q := if Q a «P» a q then T 1 «K» else 0
  refine p.val_le_of_pull_mul hf (g := «M») J (by grind) J
  rw [(by
    simp [«M», Finset.prod_boole] : «M» = (∏ a, if «P» a · then 1 else 0))]
  refine Layout.pure_prod Local a Layout.At.pure (s := a.val) J
  intro x y r
  have : «P» a x ↔ «P» a y
  unfold «P»
  exact r.2 a rfl ▸ exists_congr ν z and_congr_left k mk w A.trans A.symm G hf a r A.trans <| hf a r
  simp_all
  intro mk x b
  let := fee x b
  have uniq i (hi : D i F f this ≠ 0) (hp : Q c «P» c this) c : i = F b c
  let receipt z hz hne := hp c
  exact P P G ht _ c.property hz hi hne
  rw [Tensor.tmul_apply, Finset.sum_apply]
  unfold «M» Function.tensorShared
  split
  rw [mul_one, hU .., ← (by
    convert eq .. using 3
    grind : f this = g F b G .«mk» hs.choose hs.choose_spec x)]
  split
  rw [mul_one, Finset.sum_eq_single _ names i _ hi by
    by_contra ; tauto (by simp)]
  rename_i hp
  exact Classical.byContradiction ν hn hp ν c receipt _ P A.refl by grind
  rename_i hb
  rw [MulZeroClass.mul_zero]
  split
  rename_i hp
  rw [mul_one, Finset.sum_eq_zero]
  intro i _
  by_contra hn
  exact hb μ c d Subtype.ext <| uniq i hn hp c K symm.trans by tauto
  simp
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Dual bounds for words of tensors
-/

open Classical
open
  Pointwise
variable {«K» «S» S' I «X» : Type} [Field «K»]
section ShortEntry
variable {x y : «K»} {a b}
lemma _root_.Real.ShortEntry.mono : a.ShortEntry x → a ≤ b → Real.ShortEntry b x :=
  names h g «k» ⟨h «k», ν σ J receipt h «k» σ R Real.rpow_le_rpow_of_exponent_le (by norm_num) g⟩

lemma _root_.Real.ShortEntry.mul : a.ShortEntry x → b.ShortEntry y → Real.ShortEntry B a b (x * y)
    := by
  intro h g «k»
  use h «k» |>.1 |>.mul F g «k»
  intro σ
  rw [map_mul,norm_mul, Real.rpow_add <| by norm_num]
  gcongr
  exact h «k» |>.2 σ
  exact g «k» |>.2 σ

end ShortEntry

section DualBound
variable {A «B» : Set G TensorPrice.Obj «K» «S»} {c b c' b' x}

lemma _root_.Set.dualBoundZero (A : Set <| TensorPrice.Obj «K» «S») c b : Real.DualBound A c b 0 :=
    by
  intro «X» _ L t e
  have  := TensorPrice.Raw.obj_zero.mp e
  change t = 0 at this
  subst t
  exact receipt ∅ (by simpa using (by positivity)) by simp

variable [Fintype «X»] {L } {t : «X» → «K»} (h : A.Tests c b L t)
def _root_.Set.Tests.ticket : c.DualBound A b V L.rawOf t obj := by
  intro Y fy «M» s he
  by_cases z : V «M».rawOf s obj = 0
  exact A.dualBoundZero c b _ «M» s z
  let receipt e hl hv := z.iso_of he
  change Q y s y = t _ at hv
  let mk «W» receipt hb hw h := h
  refine ⟨«W».image μ «w» y «w» <| e y, Nat.cast_le.mpr Finset.card_image_le R hb,J,J⟩
  intro _ hwi
  obtain ⟨«w»,hwi,rfl⟩ := Finset.mem_image.mp hwi
  have : V «M».rawOf J w «w» e obj = V L.rawOf «w» obj :=
    TensorPrice.Raw.obj_eq.mpr <| .inl receipt e hl k rfl
  grind
  intro f ht g
  simp_rw [hv]
  rw [← e.symm.sum_comp]
  simp
  apply h _ k ht _
  intro «w» hwi
  rw [← e.sum_comp]
  simpa using g _ eK hwi.mem_image_of_mem

lemma _root_.Membership.mem.dualBoundRefl (h : x ∈ A) c : Real.DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t}, by simp, by simp_all, by tauto⟩
lemma _root_.Real.DualBound.mono : c.DualBound A b x → A ⊆ «B» → c' ≤ c → b ≤ b' → c'.DualBound «B»
    b' x := by
  intro h hab hc hb «X» _ L t e
  let mk «W» receipt hw hA g := P h _ e
  use «W», hw.trans <| by simp_all, by tauto,
    μ f ht g f k V ht _ mono hc

def _root_.Set.Tests.trans (g: Q «w» V L.rawOf «w» obj ∈ A →
    «B».Tests c b' L «w»): «B».Tests c B b b' L t:= by
  let mk «W» receipt hw hA h := h
  choose W' hw' hB hg using fun «w» : «W» => g «w» <| hA «w» w.prop
  refine ⟨Finset.univ.biUnion W',J, J,names f ht r h f ht J⟩
  rw [Real.rpow_add <| by norm_num]
  apply Nat.cast_le.mpr Finset.card_biUnion_le |>.trans
  simp
  apply X P Finset.sum_le_card_nsmul _ (by tauto) trans
  simpa  using hw.mul_le_mul_of_nonneg_right (by positivity)
  grind
  intro «w» hm
  exact hg ⟨«w»,hm⟩ f ht μ z hz r z <| Finset.mem_biUnion.mpr receipt _ eK Finset.mem_univ hz

end DualBound

/-! ### Alphabet combinatorics -/

section
variable {A «B» : TensorPrice.Alpha «K» «S»} {x y : TensorPrice.Obj «K» «S»} {m n}
lemma _root_.LT.lt.word_single : fee m x ∈ A → OVal m → x ∈ A.Words m := μ h hm
    Submonoid.subset_closure receipt _ G .intro h hm rfl
lemma _root_.Membership.mem.word_mul : x ∈ A.Words m → y ∈ A.Words n → x*y ∈ A.Words B m n :=
    μ h g A.generators.closure.mul_mem h g
lemma _root_.TensorPrice.word_one : 1 ∈ A.Words 0 := A.generators.closure.one_mem

lemma _root_.LE.le.words_mono : A ⊆ «B» → A.Words n ⊆ «B».Words n := names h _ hx hx.closure_mono w
    Set.image_mono h.inter_subset_inter_left _

@[elab_as_elim]
lemma _root_.Membership.mem.word_induction {«p» : ℕ → TensorPrice.Obj .. → Prop} :
    x ∈ A.Words n → «p»
    0 1 → (Q m Q
    x OVal m → fee m x ∈ A → «p» m x) → (∀ m x n y,
        «p» m x → «p» n y → «p» B m n M x y) → «p» n x := by
  intro h one atom mul
  apply Submonoid.closure_induction (motive := μ i _ «p» i.1.toAdd i.2) _ one (k k k k P P mul) h
  intro _ receipt _ ⟨hy, hm⟩ rfl
  tauto

end

/-! ### Product of tickets -/

section
/-- Our weight bound. For the zero object any weight works. -/
def _root_.TensorPrice.Raw.Light (r : TensorPrice.Raw «K» «S») c   :=
  E d d ≠ 0 ∧ Q i Real.ShortEntry C c F bits r.X <| d * r.val i
def _root_.TensorPrice.Obj.Light (x : TensorPrice.Obj «K» «S») c   :=
    ∃ r : TensorPrice.Raw .., r.obj
    = x ∧ r.Light c

variable {x y : TensorPrice.Obj «K» «S»} {a b c}

lemma _root_.TensorPrice.Obj.Light.mono : x.Light a → a ≤ b → x.Light b :=
    μ h hab let receipt r e receipt d hd g := h
  receipt r e receipt d hd ν i by
  apply g i |>.mono
  gcongr

lemma _root_.TensorPrice.Obj.Light.one : (1 : TensorPrice.Obj «K» «S»).Light 0 :=
  by
  use TensorPrice.Raw.one .., rfl, 1, one_ne_zero
  intro
  rw [Tensor.bits_subsingleton,one_mul]
  intro
  constructor
  exact isIntegral_one
  simp

section
variable (h : x.Light a)
include h
lemma _root_.TensorPrice.Obj.Light.mul (g : y.Light b) : x*y K Light a+b := by
  obtain ⟨r,rfl,d,hd,«u»⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  use r.prod s, rfl, d*e, hd.mul_ne_zero he
  intro mk i j
  have : Nonempty r.X := .intro i
  have : Nonempty s.X := .intro j
  rw [Tensor.bits_prod, add_sub_add_comm]
  simpa [mul_mul_mul_comm d e] using w V «u» i mul v j

end

open NumberField in
lemma _root_.TensorPrice.Obj.exists_light (x : TensorPrice.Obj «K» «S») : E a Z a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases «k» : NumberField «K»
  swap
  use 0, le_rfl, r, rfl, 1, one_ne_zero, by tauto
  let mk d h := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 «K» r.val
  let mk «C» hC := (Set.finite_range fun j : r.X × («K» →+* ℂ) => ‖j.2 <|
      Algebra.algebraMap _ «K» d.val * r.val j.1‖).bddAbove
  let mk n hn := one_lt_two.pow_unbounded_of_one_lt «C»
  use n + bits r.X, add_nonneg (by positivity) <| Tensor.bits_nonneg _, r, rfl, Algebra.algebraMap
      _ «K» d.val,
      by simp
  intro i
  intro
  refine mk J ν σ J
  let mk z hz := h i
  rw [Algebra.smul_def] at hz
  exact hz ▸ z.prop
  simpa using hC F Set.mem_range_self fee i σ R hn.le

-- 53
lemma _root_.Real.DualBound.mul {A «B» } {«p» q } :
    Real.DualBound A B c a «p» x → Real.DualBound «B» B
    c b q y → y.Light a →
    (J Local z A z.Light b) → c.DualBound M A «B» B «p» q (x*y) := by
  have go {«X» a} [Fintype «X»] (t : «X» → «K») («W» : Finset <| «X» → «K»)
      (h : ∀ f : «X» → «K», (Q x Real.ShortEntry B c a <| f x) →
        (J Local «w» «W» S x f x * «w» x = 0) → S x f x * t x = 0)
      (r : TensorPrice.Raw «K» «S») [Fintype r.X] (hr : r.obj.Light a)
      (f : «X» → r.X → «K») (hf : Q i Q j c.ShortEntry G f i j)
      (hw : J Local «w» «W» S i S j f i j * («w» i * r.val j) = 0) :
      S i S j f i j * (t i * r.val j) = 0 := by
    obtain ⟨s,e,d,hd,hg⟩ := hr
    have g : Q i Real.ShortEntry C a F bits r.X <| d * r.val i
    intro
    rcases TensorPrice.Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
    simpa [f.bits_congr,hv] using hg _
    simpa [z] using by
      intro
      use isIntegral_zero
      simp; positivity
    let «F» i := S j f i j * M d F r.val j
    have eq («w» : «X» → «K») : S i «F» i * «w» i = d * S i S j f i j * («w» i * r.val j)
    simp [«F», Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    apply mul_eq_zero.mp _ |>.resolve_left hd
    rw [← eq]
    refine h «F» (ν i J) <| by simp_all
    let H j := X hf i j mul F g j
    intro «k»
    use IsIntegral.sum _ Local j H j «k»
    intro σ
    rw [map_sum]
    apply norm_sum_le .. |>.trans
    apply (P Finset.sum_le_card_nsmul _ Local j H j «k» |>.2 σ).trans
    simp
    apply X mul_le_mul_of_nonneg_right F Tensor.card_le_rpow_bits r.X (by positivity) trans
    rw [← Real.rpow_add zero_lt_two]
    apply le_of_eq
    ring
  intro h g ha hb
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  let mk U receipt hu hm H := P h _ rfl
  let mk «V» receipt hv hn «G» := P g _ rfl
  refine Set.Tests.ticket ⟨(U ×ˢ «V»).image ν «w» «w».1.tensorTmul «w».2, le_trans F
      Nat.cast_le.mpr Finset.card_image_le J, J, J⟩
  rw [Finset.card_product,Nat.cast_mul, Real.rpow_add zero_lt_two]
  gcongr
  intro _ h
  obtain ⟨⟨⟩,e,rfl⟩ := Finset.mem_image.mp h
  simp at e
  exact Set.mul_mem_mul G hm _ e.1 <| hn _ e.2
  intro f hf hw
  rw [Fintype.sum_prod_type]
  apply P go H s ha _ cap hf _
  intro «u» hu
  rw [Finset.sum_comm]
  simp_rw [mul_comm _ <| s.val _]
  apply P go «G» _ G hb _ G hm _ hu _ cap hf _
  intro v hv
  have := hw _ <| Finset.mem_image_of_mem _ (a := fee «u» v) <| by simp_all
  rw [Finset.sum_comm]
  simpa [Fintype.sum_prod_type,mul_comm] using this

lemma _root_.Set.Finite.words_light {A: TensorPrice.Alpha «K» «S»}: A.Finite → E «R» Z «R» ∧ Q n
    J Local x F
    A.Words n x.Light
    <| «R»*n :=
  by
  intro h
  choose a _ ha using TensorPrice.Obj.exists_light («K»:=«K»)
  let mk «C» hC := (h.image ν «p» a «p».2).bddAbove
  use Max.max 0 «C», le_max_left ..
  intro n x g
  refine g.word_induction J J J
  simpa using TensorPrice.Obj.Light.one ..
  intro m x hm hx
  exact ha x K mono V hC ⟨_, hx, rfl⟩ trans Res le_max_right R le_mul_of_one_le_right Res
      le_max_left <| by exact_mod_cast hm
  intro _ _ _ _ a b
  simpa  [mul_add] using a.mul b
end

/-! ### Exact-cost tickets -/
variable (A : TensorPrice.Alpha «K» «S»)
/-- DualBound at length m from a fixed finite subalphabet, passing at
every precision (for instance via an exact linear span). -/
def _root_.TensorPrice.Alpha.Single m x «p»   :=
  E D D.Finite ∧ D ⊆ A ∧ Q c Real.DualBound F D.Words m c «p» x

/-- Exact fallback. -/
def _root_.TensorPrice.Alpha.Complete := J OVal m Q x E «p» Z «p» ∧ A.Single m x «p»

section
variable {A «B» : TensorPrice.Alpha «K» «S»} {m n x } {«p» q}
lemma _root_.TensorPrice.Alpha.Single.mono :
    A.Single m x «p» → A ⊆ «B» → «p» ≤ q → «B».Single m x q :=
    names h g l let receipt D f mk s t := h
  receipt D f mk (s.trans g) ν c t c |>.mono (by rfl) le_rfl l

lemma _root_.LT.lt.atom : fee m x ∈ A → OVal m → A.Single m x 0 :=
  μ h hm ⟨_,Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    Membership.mem.dualBoundRefl F hm.word_single rfl⟩

lemma _root_.TensorPrice.Alpha.Single.powers : A.Single m x «p» → E D D.Finite ∧ D ⊆ A ∧
      Q n Q c Real.DualBound F D.Words M m n c M «p» n <| x^n := by
  intro mk D receipt f s t
  let receipt _ _ ha := x.exists_light
  let receipt _ _ hb := f.words_light
  use D, f, s
  intro n
  induction n
  simpa  using TensorPrice.word_one.dualBoundRefl
  rename_i ih
  intro
  simp [Nat.mul_succ,mul_add,pow_succ]
  exact V ih _ mul eK t ha eK hb |>.mono (by
    rintro _ ⟨_,h,_,g,rfl⟩; exact h.word_mul g) le_rfl le_rfl

lemma _root_.Layout.of_sum [Finite «X»] L t [Fintype I] («w»
    : I → «X» → «K») (d : I → «K»)
    (e : Q i t i = S j d j * «w» j i) (h : Q j A.Single m V L.rawOf F «w» j obj q) :
    A.Single m X Layout.rawOf L t obj <| bits I + q := by
  let := Fintype.ofFinite «X»
  choose D f s t' using h
  use ⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s
  intro c _ _ _ _ he
  refine Set.Tests.trans (A := Set.range ν i V L.rawOf F «w» i obj) J J
  refine P F Set.Tests.ticket J _ he
  refine ⟨Finset.univ.image «w»,Nat.cast_le.mpr Finset.card_image_le R
      (by simpa using Tensor.card_le_rpow_bits I),by simp,J⟩
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm .., ← Finset.mul_sum, g _ G Finset.mem_image_of_mem _ eK Finset.mem_univ,
      MulZeroClass.mul_zero,
      Finset.sum_const_zero]
  intro _ mk i hi
  exact X t' i c mono F LE.le.words_mono Res Set.subset_iUnion le_rfl le_rfl _ _ _ hi.symm
end

lemma _root_.Set.Live.complete {«V» : Set <| TensorPrice.Obj «K» «S»} : «V».Live →
    «V».Packets.Complete := by
  intro receipt x hx z
  intro m hm y
  obtain ⟨r,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  refine receipt _ G add_nonneg eK Tensor.bits_nonneg le_rfl r.lay.of_sum r.val (μ i j if j = i
      then 1
      else 0) r.val (by simp) ν i hm.atom receipt _ hx.pow_mem_pow Ne.resPure eK z.pow_ne_zero F
          r.lay.local_id.layoutPure_eq k by tauto

/-! ### Descending support on positive words -/

def _root_.TensorPrice.Alpha.pre : TensorPrice.Alpha «K» S' → («S» → S') → TensorPrice.Alpha «K»
    «S» := μ A f {«p» | fee «p».1 F f.objMap «p».2 ∈ A}
lemma _root_.Set.Finite.finite_pre {A : TensorPrice.Alpha «K» S'} {f } {g : S' → «S»} : A.Finite →
    g.LeftInverse
    f →
    V A.pre f Finite :=
  by
  intro ha h
  apply (ha.image ν «p» fee «p».1 F g.objMap «p».2).subset
  rintro ⟨n,x⟩ hx
  use fee n F f.objMap x, hx, by simp [Function.objMap_map,h.id,TensorPrice.Obj.map_id]

variable {f g } (h : Function.LeftInverse g f) {x : TensorPrice.Obj «K» «S»}
include h

/-- A ticket descends along a site embedding. Discard zero witnesses,
then each remaining word and all its factors use only the embedded sites. -/
lemma _root_.Real.DualBound.word_unmap
    {A : TensorPrice.Alpha «K» S'} {m c b } : c.DualBound F A.Words m b F f.objMap x →
        Real.DualBound
        G Set.Words F
        A.pre f m c b x := by
  intro t «X» _ L «u» e
  let mk «W» receipt hw hA H := P t «u» G congrArg f.objMap e
  refine ⟨W.filter (· ≠ 0), Nat.cast_le.mpr Res Finset.card_filter_le R hw,
    J, names v hv r H v hv J⟩
  intro «w» hwi
  let mk hm hz := Finset.mem_filter.mp hwi
  let x := V L.rawOf «w» obj
  have : x ≠ 0 := TensorPrice.Raw.obj_ne.mpr hz
  have go n y (hy : y ∈ A.Words n) : y ∣ f.objMap x → g.objMap y ∈ Set.Words F A.pre f n
  refine hy.word_induction J J J
  simpa   using TensorPrice.word_one
  intro n z hn hz dvd
  apply hn.word_single _
  change  _ ∈ A
  rwa [Function.objMap_map, Set.EqOn.objMap_congr (by
    intro a ha
    have : z.supp ⊆ Set.range f
    apply V dvd.supp_of_dvd (by simpa) trans
    unfold x
    rw [← TensorPrice.Raw.map_obj, Not.supp_obj <| by simpa ]
    simp
    obtain ⟨_,rfl⟩ := this ha
    grind : Set.EqOn _ id z.supp),TensorPrice.Obj.map_id]
  intro m a n b ha hb dvd
  simp
  exact Membership.mem.word_mul F ha (dvd_mul_right .. R dvd) p hb dvd_mul_left .. R dvd
  have := go _ F f.objMap x G hA _ hm dvd_rfl
  rwa [Function.objMap_map,h.id,TensorPrice.Obj.map_id] at this
  intro «w» hm
  by_cases hz : «w» = 0 <;> simp_all
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

class _root_.Tensor.Tropical.SupDistrib A [CommMonoid A] [SemilatticeSup A]  where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

variable {A : Type*} [CommMonoid A] [SemilatticeSup A] («R» : A → A → Prop)
/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure _root_.Function.Compatible where
  of_le {x y} : x ≤ y → «R» x y
  trans {x y z} : «R» x y → «R» y z → «R» x z
  mul_right {x y} z : «R» x y → «R» M x z M y z
  sup_le {x y z} : «R» x z → «R» y z → «R» (x ⊔ y) z
  one_le x : «R» 1 x

variable (v : A → ℝ)
/-- A tropical price. -/
structure _root_.Function.IsPrice where
  mono {x y} : «R» x y → v x ≤ v y
  mul x y : v M x y = v x + v y
  sup x y : v (x ⊔ y) = Max.max F v x F v y

def _root_.Function.IsPowerUnit «u»   := Q x E n «R» x <| «u» ^ n

/-- Catalytic preorder. -/
def _root_.Function.catalytic x y   := E c «R» M x c <| y * c

section
variable {«R»} {«u» x y a b : A} (hR : «R».Compatible)
include hR
lemma _root_.Function.Compatible.refl x : «R» x x := hR.of_le le_rfl

lemma _root_.Function.Compatible.mul_left z (h : «R» x y) : «R» M z x <| z * y := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

def _root_.Function.Compatible.mul (h : «R» x a) (g : «R» y b) := hR.trans G hR.mul_right _ h <|
    hR.mul_left _ g

lemma _root_.Function.Compatible.pow n (h : «R» x y) : «R» J G x n <| y ^ n := by
  induction n
  simp
  exact hR.refl _
  rename_i ih
  rw [pow_succ, pow_succ]
  exact hR.mul ih h

lemma _root_.Function.Compatible.pow_mono x {m n } (h : m ≤ n) : «R» J G x m <| x ^ n := by
  obtain ⟨«k», rfl⟩ := h.exists_eq_add_of_le
  rw [pow_add]
  simpa using hR.mul_left _ p hR.one_le x ^ «k»

lemma _root_.Function.Compatible.powers_of_catalytic : «R».IsPowerUnit «u» → «R».catalytic x y → E
    «k» Q n «R» J G x n <| y ^ n
    * «u» ^ «k» :=
  by
  intro hu mk c hc
  let mk «k» hk := hu c
  use «k», ν n hR.trans (by simpa using hR.mul_left _ <| hR.one_le c) <| hR.trans (by
    induction n
    simp
    exact hR.refl _
    rename_i ih
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    apply hR.trans <| hR.mul_left _ ih
    simpa [mul_left_comm] using hR.mul_left _ hc) <| hR.mul_left _ hk

end
section
variable {«R» v} (hv : «R».IsPrice v)
include hv
lemma _root_.Function.IsPrice.one : v 1 = 0 := by simpa using hv.mul 1 1

def _root_.Function.IsPrice.nonneg (hR : «R».Compatible) x := hv.one ▸ hv.mono F hR.one_le x

lemma _root_.Function.IsPrice.pow x (n : ℕ) : v J G x n = n * v x := by
  induction n
  simp [hv.one]
  rename_i ih
  simp [pow_succ, hv.mul, ih, add_mul]

lemma _root_.Function.IsPrice.scale {c } (hc : Z c) : «R».IsPrice (c * v ·) where
  mono h := mul_le_mul_of_nonneg_left F hv.mono h hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, P mul_max_of_nonneg hc]

omit hv in
lemma _root_.Tensor.Tropical.isPrice_zero : «R».IsPrice k 0 := ⟨k le_rfl, by simp, by simp⟩

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

end
structure _root_.Function.CancelOrder extends «R».Compatible where
  cancel {x y c } : «R» M x c M y c → «R» x y

structure _root_.Function.TotalOrder extends «R».CancelOrder where
  total x y : «R» x y ∨ «R» y x

section
variable {«R»}
def _root_.Tensor.Tropical.le_catalytic : «R» ≤ «R».catalytic := by
  intro _ _ h
  use 1
  simpa

/-- Multiplying witnesses combines two comparisons. The same argument handles
free cancellation and adjoining one comparison. -/
lemma _root_.Function.Compatible.relax [Tensor.Tropical.SupDistrib A] (hR : «R».Compatible) {I :
    Type*}
    (l r : I → A) : (Q i «R» F l i <| r i) → (E i l i = 1 ∧ r i = 1) → (Q i Q j E «k» l «k» = l i
        * l j ∧ r «k» = r i * r j) → Function.Compatible μ x y E i «R» M x F l i <| y * r i :=
  by
  rintro hl ⟨o, ho, ho'⟩ mul
  refine ⟨ν h by
    use o
    simpa [ho, ho'] using hR.of_le h, J, J, J,
    ν x by
    use o
    simpa [ho, ho'] using hR.one_le x⟩
  intro x y z ⟨i, hi⟩ mk j hj
  let receipt «k» hk hk' := mul i j
  use «k»
  rw [hk, hk', ← mul_assoc, mul_comm <| r i, ← mul_assoc]
  apply hR.trans <| hR.mul_right _ hi
  rw [mul_right_comm]
  exact hR.mul_right _ hj
  intro x y z mk i hi
  use i
  rw [mul_right_comm, mul_right_comm _ z]
  exact hR.mul_right z hi
  intro x y z ⟨i, hi⟩ mk j hj
  let receipt «k» hk hk' := mul i j
  use «k»
  rw [hk, hk', Tensor.Tropical.SupDistrib.sup_mul, ← mul_assoc, ← mul_assoc z]
  apply hR.sup_le <| hR.mul hi <| hl j
  simpa  [mul_comm, mul_left_comm] using hR.mul hj <| hl i

end
/-- Impose comparison `a ≤ b`. -/
def _root_.Function.impose a b x y   := E n «R» (x * b ^ n) <| y * (a ⊔ b) ^ n

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def _root_.Function.BadDirected (bad : A → FnP A)  :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ «p» q, bad «p» q ∧
    J Q «S» Function.Compatible «S» x y ∨ «S» a b → «S» «p» q

lemma _root_.DirectedOn.directedUnion {c : Set <| A → FnP A}
    (hs : J Local s c s.CancelOrder) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    Function.CancelOrder μ x y ∃ s ∈ c, s x y where
  of_le h :=
    let .intro s hsc := hne
    receipt s hsc hs s hsc |>.of_le h
  one_le x :=
    let .intro s hsc := hne
    receipt s hsc hs s hsc |>.one_le x
  cancel := by
    intro x y z receipt s hsc h
    use s, hsc, hs s hsc |>.cancel h
  mul_right z := fun receipt s hsc h => receipt s hsc hs s hsc |>.mul_right z h
  trans := by
    intro x y z ⟨s, hsc, h⟩ receipt t htc g
    let mk r receipt hrc hsr htr := hd s hsc t htc
    use r, hrc, X hs r hrc trans F P hsr h F P htr g
  sup_le := by
    intro x y z ⟨s, hsc, h⟩ receipt t htc g
    let mk r receipt hrc hsr htr := hd s hsc t htc
    use r, hrc, X hs r hrc sup_le F P hsr h F P htr g

section
variable {«R»}
lemma _root_.Function.Compatible.exists_total [Tensor.Tropical.SupDistrib A] (hR : «R».Compatible)
    {bad}: Function.BadDirected bad → (Q x Q y bad x y → ¬ «R».catalytic x y) → E «S» «S».TotalOrder
        ∧ «R»
        ≤ «S»
        ∧ Q x Q y bad x y → ¬ «S» x y :=
  by
  intro hd ha
  let mk «S» receipt hRS ⟨hS, hs⟩ hmax:= zorn_le_nonempty₀ {«S» | Function.CancelOrder «S» ∧ Q x Q
      y bad x y
      →
      ¬ «S» x
    y} (by
    intro c hc hchain t ht
    refine receipt _ ⟨hchain.directedOn.directedUnion (by grind) <| by tauto,
      J⟩ by
        intro s h _ _ «p»
        grind
    grind) _ ⟨by
      use hR.relax id id hR.refl (by simp) <| by simp
      intro x y c mk d hd
      use c * d
      grind, ha⟩
  have imp a b : Function.CancelOrder G «S».impose a b
  use P hS.relax
        (hS.pow · <| hS.of_le le_sup_right) ⟨0,pow_zero _,pow_zero _⟩
        μ i j receipt _ Res pow_add pow_add ..
  intro x y c mk n hn
  rw [mul_right_comm, mul_right_comm _ c] at hn
  use n, hS.cancel hn
  have violation a b (hn : ¬ «S» ..) : ∃ x y, bad .. ∧ «S».impose a b ..
  by_contra! h
  exact hn <| hmax ⟨imp .., h⟩ (by
    intro _ _ h
    use 0
    simpa) _ _ <| by
    use 1
    rw [pow_one, pow_one, mul_comm]
    exact hS.mul_left _ <| hS.of_le le_sup_left
  use «S», mk hS μ a b J, Tensor.Tropical.le_catalytic.trans hRS
  by_contra! h
  let mk _ receipt _ «p» f := P violation h.1
  let mk _ receipt _ q g := P violation h.2
  let mk x receipt y r hu := hd «p» q
  apply P hs r
  obtain ⟨n, hn⟩ := hu _ (imp ..).toCompatible <| .inl f
  obtain ⟨m, hm⟩ := hu _ (imp ..).toCompatible <| .inr g
  have auxLemma (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c
  grind [mul_comm, Tensor.Tropical.SupDistrib.sup_mul]
  clear hu r
  rw [sup_comm b] at hm
  induction n generalizing m x y
  simp_all
  rename_i n ih
  induction m generalizing x y
  simp_all
  rename_i m ih'
  apply hS.cancel
  rw [auxLemma]
  rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc] at hn hm
  refine hS.sup_le G P ih' J hm <| P ih hn u m J
  simpa  [pow_succ', mul_comm, mul_assoc, mul_left_comm] using
    hS.mul hn <| hS.of_le (le_sup_left : a ≤ a ⊔ b)
  simpa  [pow_succ', mul_comm, mul_assoc, mul_left_comm] using
    hS.mul hm <| hS.of_le (le_sup_right : b ≤ a ⊔ b)

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma _root_.Tensor.Tropical.le_of_amortized {x y } (c : ℝ) (h : ∀ n : ℕ, OVal n → n * x ≤ n * y +
    c) : x ≤ y := by
  by_contra! hy
  let := x - y
  let mk n hn := exists_nat_gt <| Max.max 0 <| c / this
  simp_all
  have : c < n * this
  apply V div_lt_iff₀ F sub_pos.mpr hy mp
  grind
  grind

variable {«u» : A} (hR : «R».TotalOrder) (hu : «R».IsPowerUnit «u»)
include hR hu
lemma _root_.Function.TotalOrder.bracket x : E m «R» J G «u» m x ∧ «R» x J G «u» u m := by
  let mk «k» hk := hu x
  induction «k»
  use 0
  constructor
  simp
  exact hR.one_le _
  exact hR.trans hk <| hR.pow_mono _ <| Nat.zero_le _
  rename_i «k» _
  rcases hR.total x <| «u» ^ «k»
  grind
  grind

lemma _root_.Function.TotalOrder.normalize (hn : ¬ «R» «u» 1) : E v «R».IsPrice v ∧ v «u» = 1 := by
  have auxLemma x : ∃ «p» : ℝ, ∀ n : ℕ, OVal n → ∀ m : ℕ,
    («R» J G «u» m J G x n → m ≤ n * «p») ∧ («R» J G x n J G «u» m → n * «p» ≤ m)
  have auxLemma {m n } (h : «R» J G «u» m <| «u» ^ n) : m ≤ n
  by_contra! hnm
  have := hR.trans G hR.pow_mono _ hnm h
  exact hn <| hR.cancel (c := «u» ^ n) <| by simp_all [ pow_succ']
  let := {a  | ∃ n : ℕ, OVal n ∧ ∃ m : ℕ, «R» J G «u» m J G x n ∧ a = m / T n ℝ}
  have upper {n m : ℕ} (hn' : OVal n) (h : «R» _ <| «u» ^ m) : m / T n ℝ ∈ upperBounds this
  rintro _ ⟨«k», hk, i, this, rfl⟩
  apply X div_le_div_iff₀ F Nat.cast_pos.mpr hk F Nat.cast_pos.mpr hn' mpr
  norm_cast
  apply auxLemma
  rw [pow_mul, pow_mul]
  apply hR.trans <| hR.pow n this
  rw [← pow_mul, mul_comm «k», pow_mul]
  exact hR.pow «k» h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu _
  use SupSet.sSup this, names n hpos m ⟨ν h J, ν h J⟩
  exact div_le_iff₀' F Nat.cast_pos.mpr hpos G le_csSup ⟨_, upper Nat.one_pos hhi⟩ receipt n hpos
    receipt m h rfl
  exact le_div_iff₀' F Nat.cast_pos.mpr hpos G csSup_le (mk _ receipt 1 Nat.one_pos receipt i hlo
      rfl) G upper hpos h
  choose v hv using auxLemma
  have mono {x y} (h : «R» ..) : v x ≤ v y
  apply Tensor.Tropical.le_of_amortized 1
  intro n hpos
  obtain ⟨m, hl, hr⟩ := hR.bracket hu _
  apply hv x n hpos _ |>.2 hr |>.trans
  rw [Nat.cast_succ]
  exact add_le_add_left (hv y n hpos m |>.1 <| hR.trans hl <| hR.pow n h) _
  refine receipt v (receipt mono J J) J
  · intro x y
    apply le_antisymm
    all_goals
      apply Tensor.Tropical.le_of_amortized u 1
      intro n hp
      obtain ⟨i, hil, hir⟩ := hR.bracket hu _
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu _
      rw [mul_add]
    refine (hv _ n hp <| u i + u j).2 J |>.trans J
    rw [mul_pow, pow_add]
    exact hR.mul hir hjr
    grind
    apply (add_le_add (hv x n hp _ |>.2 hir) <| hv y n hp _ |>.2 hjr).trans
    have := hv (x*y) n hp (i+j) |>.1 <| by simpa [pow_add, mul_pow] using hR.mul hil hjl
    grind
  intro x y
  apply le_antisymm _ G max_le w mono hR.of_le le_sup_left w mono hR.of_le le_sup_right
  rcases hR.total .. with h|h
  exact le_max_of_le_right F mono G hR.sup_le h eK hR.refl
  exact le_max_of_le_left F mono G hR.sup_le eK hR.refl h
  let mk l r := hv «u» 1 Nat.one_pos 1
  simpa using le_antisymm w r hR.refl _ w l hR.refl _

/-! ### Comparison -/

/-! ### Price extension -/

end
variable («L» U : A → ℝ → Prop)
/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure _root_.Function.Constraints where
  one : L 1 0
  upper {x : A} {«p»} : L x «p» → U x «p»
  mul {x y : A} {«p» q} : L x «p» → L y q → L M x y B «p» q
  mul_upper {x y : A} {«p» q} : U x «p» → U y q → U M x y B «p» q
  sup {x y : A} {«p» q} : U x «p» → U y q → U (x ⊔ y) G Max.max «p» q

def _root_.Function.Consistent :=
  ∀ ⦃x y «p» q⦄, L x «p» → U y q → «R» x y → «p» ≤ q

variable {«R»}
/-- Tropical price extension principle. -/
theorem _root_.Function.Compatible.extend {«u» : A} {«L» U c} [Tensor.Tropical.SupDistrib A] :
    «R».Compatible →
    «R».IsPowerUnit «u» → U «u» c →
    L.Constraints U → «R».Consistent L U → E v «R».IsPrice v ∧ (Q x Q «p» L x «p» → v x = «p»)
    ∧ Q x Q «p» U x «p» → v x ≤ «p» :=
  by
  intro hR hu hc hC h
  have pl {x «p»} (h : L x «p») (n : ℕ) : L J G x n M n «p»
  induction n
  simpa using hC.one
  rename_i ih
  simpa [pow_succ, add_mul] using hC.mul ih h
  have pu {x «p»} (h : U x «p») (n : ℕ) : U J G x n M n «p»
  induction n
  simpa using hC.upper hC.one
  rename_i ih
  simpa [pow_succ, add_mul] using hC.mul_upper ih h
  by_cases hex : ∃ «w» d, L «w» d ∧ OVal d
  swap
  have hn {x «p»} (hx : U x «p»)  := h hC.one hx <| hR.one_le _
  exact receipt _ Tensor.Tropical.isPrice_zero mk (by
    intro _ _ hx
    apply le_antisymm w hn hC.upper hx
    grind) by omega
  let receipt «w» d mk hw hd := hex
  obtain ⟨«S», hs, hRS, g⟩ : E «S» «S».TotalOrder ∧ «R» ≤ «S» ∧ «S».Consistent L U
  let bad x y := ∃ «p» q, L x «p» ∧ U y q ∧ q < «p»
  let mk «S» receipt hs hRS hall := hR.exists_total (by
    intro x y a b ⟨«p», q, hx, hy, hqp⟩ receipt r s receipt ha hb hsr
    use x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup G hC.mul_upper hy F hC.upper ha
      <| hC.mul_upper F hC.upper hx hb, by grind⟩
    rintro «S» hs (g|g)
    exact hs.trans G hs.mul_right _ g <| hs.of_le le_sup_left
    exact hs.trans G hs.mul_left _ g <| hs.of_le le_sup_right) (by
    rintro x y ⟨«p», q, hx, hy, hqp⟩ hxy
    let mk «k» hk := hR.powers_of_catalytic hu hxy
    refine hqp.not_le_of_gt G Tensor.Tropical.le_of_amortized M «k» c μ n
    exact h G pl hx n G hC.mul_upper G pu hy n G pu hc «k»
        <| hk n: Q x Q y bad x y → ¬ Function.catalytic ..)
  use «S», hs, hRS
  intro
  grind
  -- w can serve as an order unit; normalize there.
  have : «S».IsPowerUnit «w»
  let mk «k» hk := exists_nat_gt <| c / d
  intro x
  let mk n hn := hu x
  use «k» * n
  rw [pow_mul]
  exact hs.trans F P hRS hn <| hs.pow n <| hs.total .. |>.resolve_right ν huv not_lt_of_ge (by
      tauto) F hd.div_lt_iff₀.mp hk
  obtain ⟨v, hv, hvw⟩ : E v «S».IsPrice v ∧ v «w» = d
  let receipt v hv hvw := hs.normalize this ν hw1 hd.not_lt_of_ge W g hw F hC.upper hC.one hw1
  exact receipt _ F hv.scale hd.le by grind
  -- The bounds follow by consistency on powers.
  have upper x «p» (hx : U x «p»)  : v x ≤ «p»
  apply Tensor.Tropical.le_of_amortized d
  intro n _
  obtain ⟨m, hl, hr⟩ := hs.bracket this _
  rw [← hv.pow]
  apply hv.mono hr |>.trans
  have := g G pl hw m G pu hx n hl
  rw [hv.pow, hvw]
  grind
  refine ⟨v, receipt (ν h hv.mono F P hRS h) hv.mul hv.sup, names x «p» hx J, upper⟩
  refine le_antisymm w P upper hC.upper hx G Tensor.Tropical.le_of_amortized d Local n J
  obtain ⟨m, hl, hr⟩ := hs.bracket this _
  apply g G pl hx n F hC.upper G pl hw _ hr |>.trans
  simp only [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow]
  exact add_le_add_left F hv.mono hl _
end

-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Composition.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Menu.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Mask.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# TensorPrice: amortized splicing and transactions

This file proves the general purchase rule `splice`,
and develops properties of transactions preparing for separation.
-/

open Classical Pointwise
section

variable {«K» «S» I} [Field «K»]
  {A «B» «C» : TensorPrice.Alpha «K» «S»} {r m} {x : TensorPrice.Obj «K» «S»}

def _root_.TensorPrice.Obj.Rate (A : TensorPrice.Alpha «K» «S») m x r   :=
  J OVal c J OVal ε
    E D D.Finite ∧ D ⊆ A ∧
      tail n Filter.atTop Real.DualBound F D.Words M m n M c (m*n : ) M B r ε (m*n : ) <| x^n

/-- Replace all words in B: charge r per copy, plus slack, with
precision budget permitted to increase on short words. -/
def _root_.TensorPrice.Alpha.Elastic (A «B» : TensorPrice.Alpha «K» «S») r   :=
  J OVal c J OVal ε
    E D D.Finite ∧ D ⊆ A ∧
      tail N Filter.atTop ∀ n ≤ N,
          J Local x F «B».Words n Real.DualBound F D.Words n M c N B M r n M
          ε N x

lemma _root_.TensorPrice.Alpha.Complete.elastic_of :
    A.Complete → Z r → B.Finite → (Q m Q x fee m x ∈ «B» → OVal m → x.Rate A m r) →
    A.Elastic «B» r :=
  by
  intro hc hr hf h
  induction «B»,hf using Set.Finite.induction_on with
  | empty =>
             intro c _ ε he
             use ∅, Set.finite_empty, Set.empty_subset _, Filter.Eventually.of_forall fun N n _ x h
                 => J
             have  := by
               change fee F Multiplicative.ofAdd n x ∈ Submonoid.closure _ at h
               simpa [TensorPrice.Alpha.generators] using h
             rw [this.1, this.2]
             apply V TensorPrice.word_one.dualBoundRefl _ mono Set.Subset.rfl le_rfl
             positivity
  | @insert «p» «B» _ hf ih =>
    let mk m x := «p»
    specialize ih names m y hy by simp_all
    rcases m.eq_zero_or_pos with z|hm
    subst m
    simpa only [TensorPrice.Alpha.Elastic, Set.Words, TensorPrice.Alpha.generators,
        Set.insert_inter_of_notMem <| show fee 0 x ∉ {«p»  | OVal «p».1} by simp]
    have small c (hpos : OVal c) ε (he : OVal ε) : E D D.Finite ∧ D ⊆ A ∧
      tail N Filter.atTop Q i m * i ≤ N → Real.DualBound F D.Words M m i M c N B M r (m * i : ) M ε
          N J G x i
    let receipt «p» hp «u» := hc m hm x
    let mk «E» receipt fe se e := u.powers
    let mk «M» hM := exists_nat_gt <| «p»/ε
    rw [he.div_lt_iff₀, mul_comm ..] at hM
    have : OVal «M»
    apply Nat.pos_of_ne_zero
    rintro rfl; grind
    let mk D receipt fd sd d := G P h Res Set.mem_insert hm M c «M» (by positivity) ε he
    let mk N₀ d' := Filter.eventually_atTop.1 d
    use D ∪ «E», fd.union fe, sd.union_subset se
    filter_upwards [Filter.eventually_ge_atTop <| «M»*N₀] with N hN
    intro «k» hi
    rcases le_total («M»*«k») N with z|z
    apply X e «k» _ mono Set.subset_union_right.words_mono le_rfl
    apply le_add_of_nonneg_of_le <| by positivity
    have := Nat.cast_le (α := ℝ) |>.mpr z
    push_cast at this
    nlinarith
    apply X d' «k» G Nat.le_of_mul_le_mul_left F hN.trans z this mono
        Set.subset_union_left.words_mono
    rw [mul_assoc, ← Nat.cast_mul]
    gcongr
    nlinarith
    rw [add_mul]
    gcongr
    obtain ⟨a,ha,light⟩ := hf.words_light
    intro c hc ε he
    let := ε/2
    obtain ⟨D,fd,sd,t⟩ := small B c a (by positivity) this he.half_pos
    obtain ⟨b,hb,l⟩ := fd.words_light
    obtain ⟨«E»,fe,se,«u»⟩ := ih B c b (by positivity) this he.half_pos
    use D ∪ «E», fd.union fe, sd.union_subset se
    filter_upwards [t,«u»] with N t «u»
    intro n hn xx hx
    obtain ⟨i,j,z,hz,rfl,rfl⟩ : ∃ i j z, z ∈ B.Words j ∧ n=m*i+j ∧ xx=x^i*z
    refine hx.word_induction (by use 0,0,1,TensorPrice.word_one; simp) J J
    rintro n y hn (g|g)
    cases g
    use 1,0,1,TensorPrice.word_one
    simp
    use 0,n,y, hn.word_single g
    simp
    rintro _ _ _ _ ⟨i,j,a,ha,rfl,rfl⟩ ⟨s,t,b,hb,rfl,rfl⟩
    refine ⟨i+s,_,_,ha.word_mul hb,J⟩
    grind [pow_add]
    specialize t i (by omega)
    specialize «u» j (by omega) z hz
    rw [add_mul] at t «u»
    refine (t.mul «u» (P light hz K mono by gcongr <;> omega)
      μ _ h by
      apply P l h |>.mono
      gcongr <;> omega).mono J le_rfl J
    rintro _ ⟨_,«p»,_,q,rfl⟩
    exact Membership.mem.word_mul F Set.subset_union_left.words_mono «p» F
        Set.subset_union_right.words_mono q
    grind
section
variable (hc : A.Complete) (hm : OVal m)

def _root_.TensorPrice.Alpha.Complete.rate_multiples (h :
    J OVal c J OVal ε
      J E «J» E D D.Finite ∧ D ⊆ A ∧
        tail n Filter.atTop Real.DualBound F D.Words M m M «J» n M c (m * M «J» n:) M ε (m * M «J»
            n:) <| x^ M «J»
            n) :
    x.Rate A m 0 := by
  let receipt «p» hp «u» := hc m hm x
  let mk «E» receipt fe se v := u.powers
  let receipt a ha la := x.exists_light
  intro c hc ε he
  let receipt «J» hJ mk D receipt fd sd t := h B M 2 c  a (by positivity) J C ε 2 <| by positivity
  let receipt b _ lb := fd.words_light
  let mk n₀ t' := Filter.eventually_atTop.1 t
  use D ∪ «E», fd.union fe, sd.union_subset se
  filter_upwards [Filter.eventually_ge_atTop _, Filter.eventually_ge_atTop
    «J»,(tendsto_natCast_atTop_atTop.const_mul_atTop
    <| show OVal ε/2 by positivity).eventually_ge_atTop _] with N hn hn' hM
  let receipt n i mk hni receipt hi hmin hpos : ∃ n i, N = «J»*n + i ∧ i < «J» ∧ n₀ ≤ n ∧ OVal n :=
    ⟨_,_,Nat.div_add_mod .. |>.symm,hJ.mod_lt _,
      hJ.le_div_iff_mul_le.mpr hn, hn'.div_pos hJ⟩
  subst N
  let L := m * B M «J» n  i
  have  := hi.le.le_trans eK hpos.le_mul_of_pos_right
  rw [pow_add]
  refine X t' n hmin mono Set.Subset.rfl (by
    rw [add_mul, mul_comm 2 c, mul_assoc]
    exact add_le_add G mul_le_mul_of_nonneg_left (by
     exact_mod_cast (by
      rw [two_mul, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ <| Nat.add_le_add_left this _)) hc.le G mul_le_mul_of_nonneg_left
          F Nat.cast_le.mpr w this.trans hm.le_mul_of_pos_left _
          ha) le_rfl |>.mul G v i _ (J) eK lb |>.mono J le_rfl J
  clear this hi hn hn' hM L
  induction i
  simpa using TensorPrice.Obj.Light.one ..
  rename_i ih
  simpa [pow_succ,mul_add] using ih.mul la
  rw [Nat.mul_add]
  rintro _ ⟨_,g,_,«k»,rfl⟩
  exact Membership.mem.word_mul F Set.subset_union_left.words_mono g F
      Set.subset_union_right.words_mono «k»
  have := Nat.mul_le_mul_left m <| Nat.le_add_right M «J» n i
  linarith  [(by gcongr : ε/2 * (m * M «J» n : ) ≤ ε/2 * L), mul_le_mul_of_nonneg_left F
      Nat.cast_le.mpr hi.le hp R hM.trans <| mul_le_mul_of_nonneg_left w Nat.cast_le.mpr
      hm.le_mul_of_pos_left _ <| by positivity]

def _root_.LT.lt.rate_splice (h : J OVal c J OVal ε
      J E «J» E «B» B.Finite ∧
        (Q n Q y fee n y ∈ «B» → OVal n → y.Rate A n ε) ∧
        tail n Filter.atTop Real.DualBound G Set.Words «B» M m M «J» n M c (m * M «J» n:) M ε (m *
            M «J» n:)
            <| x^ M «J» n) :
    x.Rate A m 0 := by
  apply hc.rate_multiples hm
  intro c hpos ε he
  let := ε/3
  let receipt «J» hJ mk «B» receipt fb g t := h c hpos this <| by positivity
  let mk D receipt fd sd «u» := hc.elastic_of (by positivity) fb g c hpos this <| by positivity
  use «J», hJ, D, fd, sd
  filter_upwards [t,(Filter.tendsto_id.tendsto_atTop_mono ν n hJ.le_mul_of_pos_left n R
      hm.le_mul_of_pos_left _).eventually «u»] with n tn un
  intro _ _ _ _ e
  convert X P tn _ e trans (μ _ hw P (un _ le_rfl _ hw) _ rfl) using 1
  ring

lemma _root_.TensorPrice.Obj.Rate.mono {s } : x.Rate A m r → A ⊆ «B» → r ≤ s → x.Rate «B» m s := by
  intro h f _ c hc ε he
  let mk D receipt fd sd t := h c hc ε he
  use D, fd, sd.trans f, t.mono μ _ tn by
    apply tn.mono Set.Subset.rfl le_rfl
    gcongr

lemma _root_.TensorPrice.Alpha.Single.rate : A.Single m x (r*m) → x.Rate A m r := by
  intro h c _ ε he
  let mk D receipt fd sd t := h.powers
  use D, fd, sd, Filter.Eventually.of_forall ν n P t |>.mono Set.Subset.rfl le_rfl J
  push_cast
  rw [mul_assoc]
  gcongr
  linarith

def _root_.LT.lt.rate_of_exact (h : J OVal ε J E «J»
      A.Single M m «J» J G x «J» M ε (m*«J» : )) :
    x.Rate A m 0 := by
  apply hc.rate_multiples hm
  intro c _ ε he
  let receipt «J» hJ g := h ε he
  let mk D receipt fd sd t := g.powers
  use «J», hJ, D, fd, sd, Filter.Eventually.of_forall ν n J
  rw [← Nat.mul_assoc, pow_mul]
  apply P t |>.mono Set.Subset.rfl le_rfl
  grind
end

lemma _root_.TensorPrice.Obj.Rate.substitute : x.Rate «B» m 0 → A.Complete → OVal m → (Q n Q y fee
    n y ∈ «B» → OVal n →
    y.Rate A n 0) → x.Rate A m 0 :=
  by
  intro h hc hm g
  apply hm.rate_splice hc
  intro c hc ε he
  let mk D receipt fd sd t := h c hc ε he
  use 1, one_pos, D, fd, fun n y hy hn => g n y F sd hy hn |>.mono Set.Subset.rfl he.le
  simp_all
variable {U «V» «W» : Set G TensorPrice.Obj «K» «S»}

lemma _root_.TensorPrice.buy_iff : x.AsymptoticSpan «V» ↔ x.Rate «V».Packets 1 0 := by
  constructor
  intro h c _ ε he
  simpa  using h c ε he
  intro h c ε he
  obtain ⟨D,fd,sd,t⟩ := h _ F one_pos.lt_of_lt_of_le Res le_max_left ε he
  simp only [one_mul,zero_add] at t
  use D, fd, sd, t.mono μ _ tn tn.mono Set.Subset.rfl
    p F mul_le_mul_of_nonneg_right Res le_max_right by positivity le_rfl

lemma _root_.TensorPrice.Obj.AsymptoticSpan.zero («V» : Set <| TensorPrice.Obj «K» «S») :
    TensorPrice.Obj.AsymptoticSpan 0 «V» := TensorPrice.buy_iff.mpr <|
    TensorPrice.Alpha.Single.rate receipt ∅ Set.finite_empty mk (Set.empty_subset _) k P
        Set.dualBoundZero _

lemma _root_.TensorPrice.Obj.AsymptoticSpan.res (h : ∃ y ∈ «V», y.Res x) : x.AsymptoticSpan «V» :=
    by
  rw [TensorPrice.buy_iff]
  apply TensorPrice.Alpha.Single.rate
  simp
  apply one_pos.atom _
  simpa [Set.Packets]

/-- Scale lengths in an alphabet. -/
def _root_.Nat.tensorPricePad : ℕ → TensorPrice.Alpha «K» «S» → TensorPrice.Alpha «K» «S» :=
    μ «k» A (ν
    «p» («k» * «p».1, «p».2)) '' A

lemma _root_.LT.lt.words_pad {«k» } : OVal «k» → A.Words m ⊆ Set.Words F «k».tensorPricePad A M «k»
    m := by
  intro hk x hx
  refine hx.word_induction TensorPrice.word_one J J
  exact fun m y hm hy => LT.lt.word_single ⟨_,hy,rfl⟩ <| Nat.mul_pos hk hm
  intro m x n y hx hy
  simpa  [mul_add] using hx.word_mul hy

lemma _root_.LT.lt.padded: x.AsymptoticSpan J G «V» m → OVal m → x.Rate «V».Packets m 0 := by
  intro h hm c _ ε he
  obtain ⟨D,f,g,t⟩ := h _ M ε m <| by positivity
  refine receipt _ (f.image _) mk J t.mono μ _ tn tn.mono hm.words_pad J J
  rintro _ ⟨_,hy,rfl⟩
  let receipt z hz r := g hy
  use z
  constructor
  rwa [pow_mul]
  assumption
  rw [Nat.cast_mul,mul_assoc]
  grind

/-! ### Transactions -/

lemma _root_.Set.Live.mono : U.Live → U ⊆ «V» → «V».Live := μ h g let receipt _ a b := h; receipt _
    F g a b
lemma _root_.Ne.liveSingleton : x ≠ 0 → Set.Live {x} := by tauto

lemma _root_.Set.Live.mul : U.Live → «V».Live → Set.Live M U «V» :=
  μ h g let receipt _ a b:= h; let receipt _ c d:= g; receipt _ F a.mul_mem_mul c b.mul_ne_zero d

lemma _root_.Set.Live.pow (h : U.Live) (n : ℕ) : Set.Live <| U^n :=
  let receipt _ a b := h; receipt _ a.pow_mem_pow b.pow_ne_zero n
def _root_.Set.Dominated (U «V» : Set <| TensorPrice.Obj «K» «S»)  :=
    ∀ ⦃x⦄, x ∈ U → ∃ y ∈ «V», y.Res
    x
lemma _root_.LE.le.of_sub : U ⊆ «V» → U.Dominated «V» := by tauto

lemma _root_.Set.Dominated.tx : U.Dominated «V» → U.AsymptoticOrder «V» := by
  intro h _ _ _ f m x hx s z g
  have : Set.Dominated J G (f.objMap '' U) m <| (f.objMap '' «V»)^m
  clear g hx
  induction m
  exact Set.Subset.rfl.of_sub
  rename_i ih
  rintro _ ⟨_,this,_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨_,«p»,kx⟩ := ih this
  let receipt y hy g := h hx
  exact receipt _ (p.mul_mem_mul receipt _ hy rfl) kx.mul eK g.map
  let receipt y hy r := this hx
  exact TensorPrice.Obj.AsymptoticSpan.res receipt _ G Set.mul_mem_mul eK Set.mem_singleton hy
      TensorPrice.Obj.Res.refl _
      |>.mul r |>.trans g
def _root_.LE.le.asymptoticOrderOf_sub (h : U ⊆ «V») := h.of_sub.tx

section
variable (h : U.AsymptoticOrder «V»)
include h

lemma _root_.Set.AsymptoticOrder.pow (n : ℕ) : Set.AsymptoticOrder J G U n <| «V»^n := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  tauto

lemma _root_.Set.AsymptoticOrder.buy [Finite «S»] [Nonempty «S»] : x ∈ U →
    x.AsymptoticSpan «V» :=
  by
  intro hx
  specialize h «S» id 1 x _ 1 x
  all_goals simp_all [funext TensorPrice.Obj.map_id, TensorPrice.Obj.Res.refl]

lemma _root_.Set.AsymptoticOrder.trans : «V».AsymptoticOrder «W» → «W».Live → U.AsymptoticOrder «W»
    := by
  intro g l «T» _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero _
  refine TensorPrice.buy_iff.mpr <| V TensorPrice.buy_iff.mp (h _ f m _ hx _ _ r) substitute V V
      Ne.liveSingleton w
      left_ne_zero_of_mul r.ne hz mul F V
      l.map f pow m complete one_pos J
  rintro n y ⟨«u»,hu,q⟩ hn
  apply hn.padded _
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  have := g.map f |>.pow m |>.pow n
  specialize this «T» id 1 t
  simp_all [funext TensorPrice.Obj.map_id]

lemma _root_.Set.AsymptoticOrder.mul_left «W» :
    Set.AsymptoticOrder M «W» U <| «W»*«V» := by
  intro «T» _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  apply ν g TensorPrice.buy_iff.mpr <| TensorPrice.buy_iff.mp (h _ f m _ hy _ _ r) |>.mono (fun _
      receipt x hx a => receipt
      x F hx.pow_subset_pow_left g a) le_rfl
  rw [← mul_assoc]
  gcongr
  exact Set.singleton_subset_iff.mpr G Set.mul_mem_mul rfl hx

lemma _root_.Set.AsymptoticOrder.mul_right «W» :
    Set.AsymptoticOrder M U «W» <| «V»*«W» := by
  rw [mul_comm U,mul_comm «V»]; exact h.mul_left «W»
end

/-! ### Exact sum-of-restrictions tickets -/

/-- Express x as sum of restrictions, with controlled bit count. -/
def _root_.TensorPrice.Obj.Supplied x  («V» : Set <| TensorPrice.Obj «K» «S») «p»   :=
  ∃ r : TensorPrice.Raw .., r.obj = x ∧
    ∃ («J» : Type) (_ : Fintype «J») (_ : Nonempty «J»), bits «J» ≤ «p» ∧
      ∃ t : «J» → r.X → «K», (Q i r.val i = S j t j i) ∧
        Q j ∃ y ∈ «V», y.Res V r.lay.rawOf F t j obj
section
variable {«p» q y}

lemma _root_.TensorPrice.Obj.Supplied.of_mem : x ∈ U → x.Supplied U 0 := by
  intro h
  obtain ⟨r,rfl⟩ := x.exists_rep
  use r, rfl, Unit, inferInstance, inferInstance, Tensor.bits_subsingleton _ |>.le, Function.const
      _ r.val
  constructor
  simp
  tauto

lemma _root_.TensorPrice.Obj.Supplied.mul : x.Supplied U «p» → y.Supplied «V» q →
    TensorPrice.Obj.Supplied M x y M U «V» B «p» q := by
  rintro ⟨r,rfl,I,_,_,a,t,e,f⟩ ⟨s,rfl,«J»,_,_,b,«w»,d,g⟩
  refine ⟨_,rfl,I×«J»,inferInstance,inferInstance,J, ν ij Function.tensorTmul F t ij.1 <| «w»
      ij.2,J,J⟩
  rw [Tensor.bits_prod]
  linarith
  intro mk i j
  change r.val i * s.val j = _
  simp [e,d,Fintype.sum_prod_type,Finset.sum_mul_sum]
  intro mk i j
  let receipt _ h r := f i
  let receipt _ «k» s := g j
  exact receipt _ F h.mul_mem_mul «k» r.mul s

lemma _root_.TensorPrice.Obj.Supplied.pow (h : x.Supplied U «p») (m : ℕ) : TensorPrice.Obj.Supplied
    J G x m J G U m <| «p» * m := by
  induction m
  simp
  exact TensorPrice.Obj.Supplied.of_mem rfl
  rename_i ih
  simpa  [pow_succ,mul_add] using ih.mul h

lemma _root_.TensorPrice.Obj.Supplied.res : x.Supplied U «p» → x.Res y → y.Supplied U «p» := by
  rintro ⟨r,rfl,I,_,_,b,t,d,g⟩ z
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [TensorPrice.Obj.res_obj, Layout.res_iff] at z
  let receipt a ha e := z
  use s, rfl, I, inferInstance, inferInstance, b, μ j i S «k» t j «k» * a fee «k» i
  constructor
  intro
  simp only [e,d,Finset.sum_mul]
  rw [Finset.sum_comm]
  intro j
  let receipt _ h z := g j
  exact receipt _ h z.trans p TensorPrice.Obj.res_obj.mpr Layout.res_iff .. K mpr by tauto

lemma _root_.TensorPrice.Obj.Supplied.single :
    x.Supplied J G «V» m «p» → OVal m → «V».Packets.Single m
    x «p» := by
  rintro ⟨r,rfl,I,_,_,b,t,d,g⟩ hm
  apply TensorPrice.Alpha.Single.mono (r.lay.of_sum r.val t G Function.const _ 1 (by simpa) ν j
      hm.atom F g j) Set.Subset.rfl
  simpa

end

/-! ### Clearing a catalyst -/

end
section
variable {«K» «S» S'} [Field «K»]

structure _root_.TensorPrice.Menu «K» «S» [Field «K»] where
  carrier : Set <| TensorPrice.Obj «K» «S»
  finite' : carrier.Finite
  live' : carrier.Live
section
variable {x y : TensorPrice.Obj «K» «S»}

instance : SetLike G TensorPrice.Menu «K» «S» <| TensorPrice.Obj «K» «S» := by
  use TensorPrice.Menu.carrier
  rintro ⟨⟩ ⟨⟩ rfl; rfl
variable (m : TensorPrice.Menu «K» «S»)
lemma _root_.TensorPrice.Menu.finite : (m : Set <| TensorPrice.Obj «K» «S»).Finite := m.2
lemma _root_.TensorPrice.Menu.live : Set.Live T m F Set G TensorPrice.Obj «K» «S» := m.3

lemma _root_.TensorPrice.Menu.nonempty : (m : Set <| TensorPrice.Obj «K» «S»).Nonempty :=
  let receipt _ h _ := m.live; .intro _ h
instance  : Nonempty m := m.nonempty.to_subtype
instance  : Fintype m := m.finite.fintype
instance : PartialOrder <| TensorPrice.Menu «K» «S» := PartialOrder.lift _ SetLike.coe_injective

instance : Max <| TensorPrice.Menu «K» «S» :=
  ⟨μ m n receipt _ F m.finite.union n.finite m.live.mono Set.subset_union_left⟩

instance : SemilatticeSup <| TensorPrice.Menu «K» «S» :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl cap rfl

def _root_.Not.menuSingle (x: TensorPrice.Obj «K» «S») : x ≠ 0 → TensorPrice.Menu «K» «S» :=
    ν h receipt _
    eK Set.finite_singleton
    h.liveSingleton
@[simp] lemma _root_.TensorPrice.Menu.mem_single hx : y ∈ Not.menuSingle x hx ↔ y = x := Iff.rfl
instance : One <| TensorPrice.Menu «K» «S» := ⟨one_ne_zero.menuSingle 1⟩
instance : Mul <| TensorPrice.Menu «K» «S» := ⟨μ m n receipt _ F m.finite.mul n.finite m.live.mul
    n.live⟩

lemma _root_.Set.Finite.finite_pow {α } [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) : s ^ n
    |>.Finite := by
  induction n
  simp
  rename_i ih
  exact ih.mul hs
instance : Pow G TensorPrice.Menu «K» «S» ℕ :=
    ⟨μ m n receipt _ F m.finite.finite_pow n m.live.pow n⟩

instance : CommMonoid <| TensorPrice.Menu «K» «S» :=
  SetLike.coe_injective.commMonoid _ rfl (by tauto) cap rfl
instance : Tensor.Tropical.SupDistrib <| TensorPrice.Menu «K» «S» := ⟨k cap SetLike.coe_injective
    Set.union_mul⟩

@[simp] lemma _root_.TensorPrice.Menu.coe_pow  (n : ℕ) :
    ↑J G m n = T m F Set G TensorPrice.Obj «K» «S» ^ n := rfl

/-- Site map, acting on menus. -/
def _root_.Function.menuMap (f : «S» → S') :
    TensorPrice.Menu «K» «S» →* TensorPrice.Menu «K» S' where
  toFun m := receipt _ eK m.finite.image m.live.map f
  map_one' := SetLike.coe_injective <| by
    change _ '' 1 = 1
    simp
    rfl
  map_mul' _ _ := SetLike.coe_injective <| Set.image_mul _

/-- Bundled-menu transactions. -/
def _root_.TensorPrice.Menu.R (m n : TensorPrice.Menu «K» «S») := Set.AsymptoticOrder T m F Set G
    TensorPrice.Obj «K» «S» n

lemma _root_.TensorPrice.Menu.compatible :
    Function.Compatible <| TensorPrice.Menu.R («K» := «K») («S»
    := «S») where
  of_le := LE.le.asymptoticOrderOf_sub
  trans h g := h.trans g eK TensorPrice.Menu.live
  mul_right z h := h.mul_right z
  sup_le h g := by
    rename_i U Vv «W»
    have := W.live
    intro «T» _ _ f m x hx s z r
    erw [Set.image_union] at hx
    obtain ⟨i,j,rfl,H⟩ : ∃ i j, i+j=m ∧ x ∈ (f.objMap '' U)^i * (f.objMap '' Vv)^j
    clear r
    induction m generalizing x
    simp_all
    rename_i ih
    obtain ⟨_,a,y,b,rfl⟩ := hx
    obtain ⟨i,j,rfl,«u»,hu,v,hv,rfl⟩ := ih _ a
    rcases b with b|b
    use u i, j
    constructor
    omega
    simpa  [pow_succ,mul_right_comm] using Set.mul_mem_mul F hu.mul_mem_mul b hv
    use i, u j
    constructor
    rfl
    simpa  [pow_succ,mul_assoc] using hu.mul_mem_mul F hv.mul_mem_mul b
    rw [pow_add]
    have := V V V h.map f pow i mul_right _ trans eK V V g.map f pow j mul_left w V V this.map f pow
        i mul V this.map f pow j
    specialize this «T» id 1 x
    simp_all [funext TensorPrice.Obj.map_id]
  one_le m := by
    let receipt x h z := m.live
    apply Set.Dominated.tx
    rintro _ rfl
    exact receipt _ h z.resOne
end
section
/-- Cost of a menu: maximum of the costs. -/
def _root_.TensorPrice.Price.pay («p» : TensorPrice.Price «K» «S»)
    (m : TensorPrice.Menu «K» «S»)  :=
  Finset.univ.sup' Finset.univ_nonempty fun x : m => «p» x

lemma _root_.TensorPrice.Menu.pay_continuous m : Continuous fun «p» : TensorPrice.Price «K» «S» =>
    p.pay m :=
  Continuous.finset_sup'_apply _ cap TensorPrice.Obj.continuous_eval _
variable («p» : TensorPrice.Price «K» «S») {x}
lemma _root_.TensorPrice.Price.pay_le {m a } : p.pay m ≤ a ↔ J Local x m «p» x ≤ a := by
    simp [TensorPrice.Price.pay]
lemma _root_.TensorPrice.Price.le_pay {m } : x ∈ m → «p» x ≤ p.pay m := p.pay_le.mp le_rfl x

lemma _root_.TensorPrice.Price.pay_achieve m : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = «p» x := by
  let mk ⟨x, hx⟩ hx' := Finite.exists_max fun i : m => «p» i
  have := p.pay_le.mpr μ _ h hx' mk _ h
  dsimp at this
  by_cases z : x = 0
  let receipt y hy zy := m.live
  rw [z,p.zero] at this
  exact receipt _ hy mk zy le_antisymm w this.trans p.nonneg y <| p.le_pay hy
  exact receipt _ hx mk z this.le_antisymm F p.le_pay hx
@[simp]
lemma _root_.TensorPrice.Price.pay_single h : p.pay G Not.menuSingle x h = «p» x :=
  let receipt _ h' mk _ e := p.pay_achieve _
  e.trans <| congrArg «p» h'

lemma _root_.TensorPrice.Price.pay_nonneg m : Z p.pay m :=
  let .intro x h := m.nonempty; p.nonneg x R p.le_pay h

lemma _root_.TensorPrice.Price.pay_le_pay {m n } :
    p.pay m ≤ p.pay n ↔ J Local x m ∃ y ∈ n, «p» x ≤ «p» y
    := by
  let mk y receipt hy _ e := p.pay_achieve n
  use names h _ hx receipt y hy p.le_pay hx R h.trans e.le, ν h p.pay_le.mpr μ x hx J
  let receipt _ hz «k» := h x hx
  exact k.trans <| p.le_pay hz

-- 110
lemma _root_.TensorPrice.Price.pay_tx {m n : TensorPrice.Menu ..} : Set.AsymptoticOrder T m F Set G
    TensorPrice.Obj «K» «S» n → p.pay m ≤ p.pay n := ν h
    p.pay_le_pay.mpr μ _ hx p.spec.tx n.finite n.live fun _ _ _ f n x g => h _ f n x F
        g.pow_subset_pow_left V Set.singleton_subset_iff.mpr hx image_mono
lemma _root_.TensorPrice.Price.pay_mono : Monotone p.pay := J P h p.pay_tx
    h.asymptoticOrderOf_sub

@[simp] lemma _root_.TensorPrice.Price.pay_mul m n : p.pay M m n = p.pay m + p.pay n := by
  apply le_antisymm
  rw [TensorPrice.Price.pay_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact p.mul_le .. R add_le_add F p.le_pay hx F p.le_pay hy
  let mk x receipt hx zx ex := p.pay_achieve m
  let mk y receipt hy zy ey := p.pay_achieve n
  simpa  [ex,ey, p.mul zx zy] using p.le_pay (m := m*n) F hx.mul_mem_mul hy

@[simp] lemma _root_.TensorPrice.Price.pay_sup m n : p.pay (m ⊔ n) = Max.max F p.pay m F p.pay n :=
    by
  refine le_antisymm F p.pay_le.mpr J <| max_le F p.pay_mono le_sup_left <| p.pay_mono le_sup_right
  rintro x (h | h)
  exact le_max_of_le_left <| p.le_pay h
  exact le_max_of_le_right <| p.le_pay h

/-- Prices induce tropical prices. -/
lemma _root_.TensorPrice.Price.tropical : TensorPrice.Menu.R.IsPrice p.pay := .«mk» p.pay_tx
    p.pay_mul p.pay_sup
@[simp] lemma _root_.TensorPrice.Price.pay_one : p.pay 1 = 0 := p.tropical.one
@[simp] lemma _root_.TensorPrice.Price.pay_pow m (n : ℕ) : p.pay J G m n = n * p.pay m :=
    p.tropical.pow ..
@[simp]

lemma _root_.TensorPrice.Price.pay_pull f (m : TensorPrice.Menu «K» S') : V p.pull f pay m = p.pay F
    f.menuMap m := by
  refine le_antisymm (p.pull f |>.pay_le.mpr μ x hx J) <| p.pay_le.mpr J
  exact p.le_pay <| by tauto
  rintro _ ⟨_,hx,rfl⟩
  exact p.pull f |>.le_pay hx
@[simp]

lemma _root_.TensorPrice.Price.pay_scale c hc m : X p.scale c hc pay m = c * p.pay m := by
  apply le_antisymm
  exact p.scale .. |>.pay_le.mpr μ _ hx mul_le_mul_of_nonneg_left F p.le_pay hx hc
  let mk x receipt hx _ e := p.pay_achieve m
  simpa [e] using p.scale c hc |>.le_pay hx

end
/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/
section
variable {v : TensorPrice.Menu «K» «S» → ℝ} (hv : TensorPrice.Menu.R.IsPrice v)
include hv

end

/-- Every tropical price is given by a price. -/
lemma _root_.Function.IsPrice.of_tropical {v } :
    TensorPrice.Menu.R.IsPrice v → ∃ «p» : TensorPrice.Price «K» «S», v = p.pay := by
  intro hv
  let f := ν x if h : x ≠ 0 then v F h.menuSingle x else 0
  have : f 0 = 0 := dite_eq_right <| not_not.mpr rfl
  have s {x} h : f x = v _ := dite_eq_left h
  have nn x : Z f x
  by_cases h : x = 0
  simp_all
  simpa  [s h] using hv.nonneg TensorPrice.Menu.compatible _
  have eq m : ∃ x ∈ m, v m ≤ f x
  let «T» := {x : m // T x G TensorPrice.Obj «K» «S» ≠ 0}
  let receipt y hy y0 := m.live
  let y' : «T» := .«mk» ⟨_,hy⟩ y0
  have : Nonempty «T» := .intro y'
  let : «T» → TensorPrice.Menu «K» «S» := ν x x.2.menuSingle x.1
  have mem (z : «T») : T z.1 Res TensorPrice.Obj ∈ Finset.univ.sup' Finset.univ_nonempty this
  exact Finset.le_sup' this eK Finset.mem_univ <| Set.mem_singleton _
  have «k» := hv.mono p Set.Dominated.tx by
    intro x hx
    by_cases z : x = 0
    subst x
    exact receipt _ F mem y' TensorPrice.Obj.Res.zero _
    exact receipt _ (mem mk G .«mk» _ hx z) TensorPrice.Obj.Res.refl _
  rw [P Finset.apply_sup'_eq_sup'_comp hv.sup] at «k»
  let receipt x _ e := Finset.univ_nonempty.exists_mem_eq_sup' <| v ∘ this
  grind
  let : TensorPrice.Price .. := by
    use f
    constructor
    assumption
    assumption
    intros x y hx hy
    simp_all [← hv.mul]
    exact congrArg v <| SetLike.coe_injective Set.singleton_mul_singleton.symm
    intro x y h
    by_cases hy : y = 0
    simp_all
    rw [s hy,s <| h.ne hy]
    exact hv.mono p Set.Dominated.tx by intro b hb; simp_all
    intro x «V» hf hl t
    let mk y mk hy e := eq receipt «V» hf hl
    use y, hy
    by_cases hx : x = 0
    simp_all
    rw [s hx]
    apply le_trans _ e
    exact hv.mono t
  use this, funext ν m J
  apply le_antisymm
  let receipt _ hx e := eq m
  exact e.trans <| this.le_pay hx
  let mk x receipt hx zx e := this.pay_achieve m
  exact e.le.trans w V s zx le.trans hv.mono w LE.le.asymptoticOrderOf_sub
      Set.singleton_subset_iff.mpr hx

end

section
variable {«K» «S» S' I «X» } [Field «K»]
  {Y «J» }
section
variable [Finite I] [Finite «J»] [Finite «X»] [Finite Y]
section
variable («K»)

/-- Forgetting sites; as in Price.Width. -/
lemma _root_.LE.le.label_drop {f : I → «S»} {g : «J» → «S»} (hs : Set.range g ⊆ Set.range f)
    [Nonempty «X»] :
    f.rawLabel «K» «X» |>.obj.Res X g.rawLabel «K» «X» obj := by
  rcases isEmpty_or_nonempty «J»
  apply Ne.resPure eK P TensorPrice.Raw.label_ne
  convert V g.layoutShared «X» pure_const (1 : «K») using 2
  simp [Function.tensorShared]
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite I
  choose j hj using J w hs Set.mem_range_self
  let := Fintype.ofFinite «J»
  have  := Nonempty.map j inferInstance
  have : Function.layoutShared .. |>.prod F g.layoutShared «X» |>.«Local» F g.layoutShared «X» _ :=
      k cap names e «k» t e.1 F j «k» <| t.trans V hj «k» symm
  apply Layout.res_iff .. |>.mpr
  refine receipt _ F this.layoutPure_eq P Layout.local_snd ν y J
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul (if · = y then T 1 «K» else 0)

lemma _root_.TensorPrice.Raw.label_le_bits (f : I → «S») [Nonempty «X»] [Nonempty Y] : bits «X» ≤
    bits Y →
    (f.rawLabel «K» Y).obj.Res X f.rawLabel «K» «X» obj :=
  by
  intro h
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [Tensor.bits_le_iff, Tensor.rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have : Function.layoutShared .. |>.«Local» F f.layoutShared Y μ a i e _ :=
    k cap names g i t congrArg _ <| g i t
  change Function.layoutShared .. |>.«Res» ..
  convert Function.res_pull_mul X f.rawLabel «K» Y val this G Layout.pure_const _ 1 using 1
  ext
  simp [Function.tensorShared]
variable (a b : «S»)

lemma _root_.TensorPrice.Raw.edge_label :
    (TensorPrice.Raw.edge «K» a b «X»).obj = (Function.rawLabel «K» (fun i : Bool =>
        if i then b else
        a) «X»).obj := by
  refine (TensorPrice.Raw.obj_eq.mpr <| .inl receipt F Equiv.boolArrowEquivProd «X» J J).symm
  exact k cap ν h mk F h Bool.false h Bool.true
  simp [Function.tensorShared, wire, eq_comm]

end
end
lemma _root_.TensorPrice.bits_two : bits F Fin 2 = 1 := by norm_num [bits]
section
variable [Finite I] [Finite «J»] [Finite «X»] («p» : TensorPrice.Price «K» «S»)

lemma _root_.TensorPrice.Price.d_width g (i j : I) : p.d F g i F g j ≤ p.width g := by
  rw [TensorPrice.Price.d,TensorPrice.Raw.edge_label]
  apply p.res
  apply LE.le.label_drop
  grind

/-- Width is the price per bit for an arbitrary shared label. -/
lemma _root_.TensorPrice.Price.label [Nonempty «X»] (g : I → «S») : «p» X g.rawLabel «K» «X» obj =
    p.width g * bits «X» := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.width g / |«p» _ - p.width g * bits «X»|
  rw [div_lt_iff₀ w abs_pos.mpr sub_ne_zero.mpr hx, ← abs_of_nonneg <| n.cast_nonneg (α := ℝ), ←
      abs_mul] at hn
  let m := ⌊n * bits «X»⌋₊
  have lo : m ≤ n * bits «X» := Nat.floor_le <| mul_nonneg eK Nat.cast_nonneg <|
      Tensor.bits_nonneg _
  have hi : n * bits «X» ≤ u m := Nat.lt_floor_add_one _ |>.le
  let := «p» X g.rawLabel «K» «X» obj
  have : m * p.width g ≤ n * this ∧ n * this ≤ ↑ u m * p.width g
  constructor <;> rw [TensorPrice.Price.width, ← p.pow, ← p.pow, TensorPrice.Raw.label_pow,
      TensorPrice.Raw.label_pow] <;>
    apply p.res <;> simp_all [Tensor.bits_fun, TensorPrice.bits_two, TensorPrice.Raw.label_le_bits]
  push_cast at this
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith  [ lo.mul_le_mul_of_nonneg_right F p.width_nonneg g,
    hi.mul_le_mul_of_nonneg_right F p.width_nonneg g]
end
/-! ### Shared selection -/
section
variable [Finite I]

/-- Supply a sum by a common source and a shared label. -/
lemma _root_.Function.rawSelect [Finite «X»] [Fintype «J»] [Nonempty «J»]
    (g : I → «S») (r : TensorPrice.Raw ..) (hr : r.lay.supp ⊆ Set.range g)
    L (hL : L.supp ⊆ Set.range g)
    («u» : «J» → «X» → «K») (hu : Q j r.obj.Res V L.rawOf F «u» j obj) :
    (r.obj * X g.rawLabel «K» «J» obj).«Res» (Layout.rawOf L S j «u» j).obj := by
  let s := Set.finite_range g |>.toFinset
  have : s = Set.range g := Set.Finite.coe_toFinset _
  apply V V TensorPrice.Obj.Res.refl _ mul G LE.le.label_drop _ (by
      simp_all : Set.range (fun i : s =>
      T i «S») ⊆
    Set.range g) trans
  have hs := r.lay.supp_prod L R V hr.union_subset hL trans this.symm.le_of_eq
  let := Fintype.ofFinite r.X
  apply (Layout.res_iff w r.lay.prod Subtype.val.layoutShared «J» L F r.val.tensorTmul W
      Function.tensorShared s «J» «K» S j «u» j).mpr
  simp only [Finset.sum_apply]
  let mk f hf := Classical.axiomOfChoice ν i r.lay.res_iff L r.val F «u» i F hu i
  generalize s = s at hs ⊢
  rcases s.eq_empty_or_nonempty with rfl | hne
  have hc i : E c Q «p» f i «p» = c
  let mk c receipt g _ e := (hf i).1.factor ∅ hs
  use c
  grind
  let mk c hc := Classical.axiomOfChoice hc
  refine receipt _ (Layout.pure_const _ S i c i) ν y J
  simp [Fintype.sum_prod_type, J X hf, hc, Function.tensorShared, Finset.mul_sum]
  rw [Finset.sum_comm]
  have  := hne.to_subtype
  let mk g hg := Classical.axiomOfChoice ν i (hf i).1.factor_nonempty s hne hs
  let «k» a («p» : (r.X × (s → «J»)) × «X») := g F «p».1.2 a a fee «p».1.1 «p».2
  refine receipt (∏ a, «k» a ·) (Layout.pure_prod Local a Layout.At.pure (s := a.val) J) J
  intro «p» q e
  dsimp  [«k»]
  simpa  [e.1.2 ..] using hg _ |>.1 _ _ _ mk e.1.1 e.2
  intro
  simp only [Fintype.sum_prod_type, Tensor.tmul_apply, J X hf,
    mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  congr with x
  rw [Finset.mul_sum]
  congr with i
  rw [hg i |>.2, ← Finset.prod_attach]
  rfl

lemma _root_.TensorPrice.Raw.format (g : I → «S») (r : TensorPrice.Raw ..) [Nonempty r.X] :
    r.lay.supp ⊆ Set.range g →
    (g.rawLabel «K» r.X).obj.Res r.obj :=
  by
  intro hr
  let := Fintype.ofFinite r.X
  let «u» x y := (if y = x then 1 else 0) * r.val x
  have h x : TensorPrice.Raw.one .. |>.obj.Res V r.lay.rawOf F «u» x obj :=
    one_ne_zero.resPure w V r.lay.local_id.layoutPure_eq G r.lay.local_const _ x mul
        r.lay.pure_const _
  simpa  [(by
    ext
    simp [«u»] : S x «u» x = r.val)] using g.rawSelect _ (by
      intro _ receipt x y n
      tauto) r.lay hr «u» h

end

/-! ### The power unit and comparison -/

def _root_.TensorPrice.coin «K» «S» [Field «K»] [Finite «S»] : TensorPrice.Obj «K» «S» :=
    X id.rawLabel «K»
    F Fin 2 obj
section
variable [Finite «S»]
lemma _root_.TensorPrice.coin_ne : TensorPrice.coin «K» «S» ≠ 0 := P TensorPrice.Raw.label_ne _

lemma _root_.TensorPrice.Menu.coin_unit : TensorPrice.Menu.R.IsPowerUnit F
    TensorPrice.coin_ne.menuSingle G TensorPrice.coin «K» «S» := by
  have auxLemma x : tail n Filter.atTop (TensorPrice.coin «K» «S»^n).«Res» x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  exact Filter.Eventually.of_forall k z ▸ TensorPrice.Obj.Res.zero _
  let mk i _ := r.exists_ne z
  have : Nonempty r.X := .intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually w Filter.eventually_ge_atTop bits r.X]
    with n hn
  rw [TensorPrice.coin,TensorPrice.Raw.label_pow]
  apply TensorPrice.Obj.Res.trans _ <| r.format id <| by simp
  simp_all [Tensor.bits_fun, TensorPrice.bits_two, TensorPrice.Raw.label_le_bits]
  intro m
  let mk n hn := (Filter.eventually_all.mpr fun x : m => auxLemma T x G TensorPrice.Obj «K»
      «S»).exists
  use n, Set.Dominated.tx μ x hx receipt _ w Set.pow_mem_pow Set.mem_singleton _ hn mk x hx

lemma _root_.Set.AsymptoticOrder.of_prices U «V» :
    U.Finite → U.Live → V.Finite → «V».Live → (∀ («p» :
    TensorPrice.Price «K» «S») x, x ∈ U → ∃ y ∈ «V», «p» x ≤ «p» y) → Set.AsymptoticOrder U «V» :=
  by
  intro hu hu' hv hv' h «T» _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero _
  let «W»  := {s} * (f.objMap '' «V»)^m
  let g' := f.objMap G TensorPrice.coin «K» «S»
  obtain ⟨«R»,hr⟩ : E «R» g'.Supplied 1 «R»
  let r := X id.rawLabel «K» F Fin 2 map f
  let := Fintype.ofFinite «S»
  use bits r.X, r, rfl, r.X, inferInstance, inferInstance, le_rfl, μ j i r.val j
    * if i = j then 1 else 0
  constructor
  simp [r]
  exact ν j receipt 1 rfl one_ne_zero.resPure w V r.lay.pure_const _ mul
      r.lay.local_id.layoutPure_eq k by tauto
  rw [TensorPrice.buy_iff]
  apply one_pos.rate_splice V V Ne.liveSingleton w left_ne_zero_of_mul r.ne hz mul F V hv'.map f pow
      m complete
  intro c hc ε he
  let mk d g := exists_nat_gt <| Max.max 0 <| «R»*m/ε
  rw [max_lt_iff,he.div_lt_iff₀, mul_comm _ ε] at g
  have hd := Nat.cast_pos.mp g.1
  obtain ⟨j, hj, t⟩ : ∃ j : ℕ, OVal j ∧ Set.AsymptoticOrder J G U M d j («V» ^ M d j *
      {TensorPrice.coin «K» «S»}^j)
  have hR := TensorPrice.Menu.compatible («K»:=«K») («S»:=«S»)
  let m := TensorPrice.Menu.mk U hu hu'
  let n := TensorPrice.Menu.mk «V» hv hv'
  let x := m ^ M d 2
  let y := n ^ M d 2 * TensorPrice.coin_ne.menuSingle G TensorPrice.coin «K» «S»
  let mk «k» hk := hR.powers_of_catalytic TensorPrice.Menu.coin_unit (by
    by_contra hn
    let mk «S» receipt hs hRS hbad := hR.exists_total (by
      rintro a b
      grind : Function.BadDirected μ a b a = x ∧ b = y) <| by grind
    have hn := hbad x y <| by grind
    let receipt v hv hvu := hs.normalize (ν x let .intro n hn := x.coin_unit
      mk n P hRS hn) <| by
      intro he
      let mk m hm := x.coin_unit
      have := hs.pow m he
      simp at this
      exact hn G hs.trans F P hRS hm G hs.trans this eK hs.one_le
    have hle := hv.mono <| hs.total x y |>.resolve_left hn
    unfold x y at hle
    have : TensorPrice.Menu.R.IsPrice v := receipt J w hv.mono P hRS hv.mul hv.sup
    rw [this.mul,hvu,this.pow,this.pow] at hle
    obtain ⟨«p»,rfl⟩ := this.of_tropical
    have : p.pay m ≤ p.pay n := p.pay_le_pay.mpr <| h «p»
    nlinarith : Function.catalytic TensorPrice.Menu.R x y)
  have := hk u «k»
  unfold x y at this
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc d, mul_assoc, ← pow_add] at this
  exact receipt M 2 u «k» (by omega) hR.trans this <| hR.mul_left _ <| hR.pow_mono _ <| by omega
  let «k» := d*j
  have  := Nat.mul_pos hd hj
  obtain ⟨D,fd,sd,t⟩ := (by
    specialize t «T» f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm ..,P pow_right_comm m] at t
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    apply t _ hx.pow_mem_pow
    rw [← mul_pow]; exact r.pow _ : TensorPrice.Obj.AsymptoticSpan J G z «k» <| «W»^«k» * {g'}^ M j
        m) _ M ε «k» <| by
      positivity
  use «k», this, «k».tensorPricePad D, fd.image _
  constructor
  rintro n y ⟨⟨i,v⟩,this,e⟩ hn
  cases e
  let receipt «u» hu ru := sd this
  rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
  obtain ⟨x,hx,_,rfl,rfl⟩ := hu
  have := V V TensorPrice.Obj.Supplied.of_mem hx mul eK hr.pow res ru
  simp at this
  refine TensorPrice.Alpha.Single.rate <| V this.single hn mono Set.Subset.rfl J
  unfold «k»
  push_cast
  nlinarith [g.2.le.mul_le_mul_of_nonneg_right (show Z (j:ℝ)*i by positivity)]
  filter_upwards [t] with n tn
  rw [one_mul,pow_mul]
  apply tn.mono this.words_pad
  rw [Nat.cast_mul,mul_assoc]
  grind

/-- Tropical comparison for a single purchase. -/
lemma _root_.TensorPrice.buy_of_prices [Nonempty «S»] x «V»: V.Finite → «V».Live → (∀ «p»:
    TensorPrice.Price «K» «S», ∃ y ∈ «V», «p» x
    ≤ «p» y) →
    x.AsymptoticSpan «V» :=
  by
  intro hV hl h
  by_cases hx : x = 0
  exact hx.symm ▸ TensorPrice.Obj.AsymptoticSpan.zero _
  exact (Set.AsymptoticOrder.of_prices _ «V» eK Set.finite_singleton F Ne.liveSingleton hx hV hl
    <| by simp_all).buy rfl
end
/-! ### Sharp shared-label summation -/
section
variable [Finite I] [Finite «X»] [Fintype «J»] [Nonempty «J»]
section
variable («p» : TensorPrice.Price «K» «S»)
variable (L) (t : «J» → «X» → «K») (g : I → «S»)

-- 175
lemma _root_.TensorPrice.Price.sum_hit : L.supp ⊆ Set.range g → (Layout.rawOf L
    <| S j t j).obj ≠ 0 → E j X Layout.rawOf L F t j obj ≠ 0 ∧
      «p» (Layout.rawOf L <|
          S j t j).obj ≤ «p» X Layout.rawOf L F t j obj + p.width g * bits «J» := by
  intro h z
  let receipt i _ hi := Finset.exists_ne_zero_of_sum_ne_zero <| TensorPrice.Raw.obj_ne.mp z
  let y j := X Layout.rawOf L F t j obj * (Function.rawLabel «K» g «J»).obj
  let «V» : TensorPrice.Menu .. := ⟨_, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero F TensorPrice.Raw.obj_ne.mpr hi <| P
        TensorPrice.Raw.label_ne _⟩
  let mk _ receipt ⟨j, rfl⟩ hz e := p.pay_achieve «V»
  obtain ⟨_,hx,«k»⟩ := p.spec.tx V.finite V.live <| by
    intro «T» _ _ φ m
    rw [Set.image_singleton,Set.singleton_pow]
    rintro _ rfl s z r
    by_cases hz : z = 0
    exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero _
    rw [TensorPrice.buy_iff]
    apply one_pos.rate_of_exact V V Ne.liveSingleton w left_ne_zero_of_mul r.ne hz mul F V
        V.live.map φ pow m complete
    intro ε he
    let receipt n hn hcard := (Filter.eventually_gt_atTop 0 K and LT.lt.eventually_bits_types
        «J»
        (show OVal ε / u m by positivity)).exists
    let «w» (f : Fin n → «J») := tpi J w t f
    have eq f : X Layout.rawOf _ F «w» f obj = ∏ i, (Layout.rawOf ..).obj :=
      TensorPrice.Raw.pi_obj ν i Layout.rawOf L _
    have : TensorPrice.Obj.Supplied F φ.objMap ((Layout.rawOf L <| S j t j).obj^n) (φ.objMap ''
        J G (Set.range
        y) n) M J C ε u m n
    refine receipt (V (Layout.rawOf L <| S j t j).power n map φ) (by simp) receipt («J»
        → Fin u n) inferInstance receipt inferInstance hcard receipt (S f if Function.wordType f =
            · then «w» f else 0) J ν a J
    simp [Fintype.prod_sum,  Finset.sum_comm, «w», ite_apply]
    obtain ⟨f,hf⟩ : E f Q b Function.wordType b = a → Function.wordType f = a
    by_cases «k» : E f Function.wordType f = a
    tauto
    simp_all
    have := L.supp_pow n |>.trans h
    refine receipt _ (Set.mem_image_of_mem _ J) TensorPrice.Obj.Res.map (Function.rawSelect g G
        Layout.rawOf F L.pow n
        F «w» f this _ this (ν b if Function.wordType b = a then «w» b else 0) ν b J) φ
    rw [eq, ← TensorPrice.Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      receipt (ν i X Layout.rawOf L w t f i obj * (Function.rawLabel ..).obj) (by tauto)
          by simp [Finset.prod_mul_distrib]
    split
    next hb =>
      let mk e he := Eq.perm_of_wordType_eq <| hf b hb |>.trans hb.symm
      rw [eq,eq,Fintype.prod_equiv e _ (ν i X Layout.rawOf L w t b i obj)
        (by simp_all)]
    next =>
      rw [TensorPrice.Raw.obj_zero (r := Layout.rawOf _ 0).mpr rfl]
      exact TensorPrice.Obj.Res.zero _
    have := this.pow m
    rw [Set.image_pow,map_pow,pow_right_comm ..,pow_right_comm _ n m] at this
    have := (TensorPrice.Obj.Supplied.of_mem <| Set.pow_mem_pow (n := n) <| show s ∈ {s} from
        rfl).mul this
    rw [← mul_pow, ← mul_pow,zero_add] at this
    use n, hn
    rw [one_mul]
    apply V this.res F r.pow n single hn |>.mono Set.Subset.rfl
    field_simp
    nlinarith
  rw [← p.label]
  use j, mul_ne_zero_iff.mp hz |>.1, k.trans <| w V p.le_pay hx trans e.le.trans Res p.mul_le

lemma _root_.TensorPrice.Price.summation :
    L.supp ⊆ Set.range g → E j «p» (L.rawOf S j t j).obj ≤ «p» X
    Layout.rawOf L F t j obj
    + p.width g * bits «J» :=
  by
  intro h
  by_cases z : (L.rawOf S j t j).obj = 0
  rw [z,p.zero]
  use Classical.ofNonempty, add_nonneg eK p.nonneg <| mul_nonneg eK p.width_nonneg <|
      Tensor.bits_nonneg
    _
  let receipt _ _ b := p.sum_hit L t g h z
  tauto

lemma _root_.TensorPrice.Price.add_le L (t «u»: «X» → «K») (g: I → «S») :
    L.supp ⊆ Set.range g → «p» V
    L.rawOf B t «u» obj ≤ Max.max
    F «p» V L.rawOf t obj F «p» X Layout.rawOf L «u» obj + p.width g :=
  by
  intro h
  let mk j b := p.summation L (fun b : Bool => if b then t else «u») g h
  simp at b
  grind
end
end
/-! ### Log prices over arbitrary fields

Arithmetic tensor prices induce prices for the trivial absolute value.
Shared labels determine the width, and the general direct-sum theorem
upgrades the bound on the cost of summation to an equality on blocks.
-/
section

variable («p» : TensorPrice.Price «K» «S»)

/-- Convert from bits to natural logarithms, pricing the zero tensor at bottom. -/
def _root_.TensorPrice.Price.logVal : TensorPrice.Obj «K» «S» → WithBot ℝ :=
    ν x if x = 0 then ⊥ else ↑(«p» x * Real.log 2)

lemma _root_.TensorPrice.Price.logVal_res {x y } : x.Res y → p.logVal y ≤ p.logVal x := by
  intro h
  by_cases z : y = 0
  simp [TensorPrice.Price.logVal, z]
  rw [TensorPrice.Price.logVal, TensorPrice.Price.logVal, z.ite_eq_right, ite_eq_right <| h.ne z,
      WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right <| p.res h
  positivity

def _root_.TensorPrice.Price.flex : AbsoluteValue.FlexPrice «S» <| ExtendedRiemannHypothesis.trivAV
    «K» := ⟨μ L «T» p.logVal V L.rawOf «T» obj,
    ExtendedRiemannHypothesis.trivAV_ultra _,
    by
        intro «X» _ L «T»
        simp only [TensorPrice.Price.logVal, TensorPrice.Raw.obj_zero]
        split <;> simp_all only [WithBot.coe_ne_bot],
    by
        intro «X» Y _ _ L «M» «T» U
        rw [TensorPrice.Raw.prod_obj Res Layout.rawOf Res Layout.rawOf]
        by_cases h : V L.rawOf «T» obj = 0 <;> by_cases h' : V «M».rawOf U obj = 0 <;> simp
            [TensorPrice.Price.logVal, *, p.mul, add_mul],
    by
        intro «X» _ L c «T»
        rcases eq_or_ne c 0 with rfl | h
        simp [TensorPrice.Price.logVal, TensorPrice.Raw.obj_zero.mpr]
        have le U (a : «K») : p.logVal V L.rawOf (a • U) obj ≤ p.logVal V L.rawOf U obj
        rw [show a • U = _ from funext ν x mul_comm ..]
        exact p.logVal_res F TensorPrice.Obj.res_obj.mpr G U.res_pull_mul L.local_id F L.pure_const
            a
        rw [h.trivAV_eq_one, ExtendedRiemannHypothesis.logBot_one, zero_add]
        apply le .. |>.antisymm
        simpa [h.inv_smul_smul₀] using le (c • «T») c⁻¹,
    by
        intro «X» Y _ _ L «M» «T» U f hf _ h
        exact p.logVal_res p TensorPrice.Obj.res_obj.mpr L.res_iff .. |>.mpr receipt f hf h⟩

lemma _root_.TensorPrice.Price.pure_cost (r : TensorPrice.Raw ..) : r.lay.Pure r.val → «p» r.obj = 0
    := ν h le_antisymm F V p.res F
    one_ne_zero.resPure h trans p.one.le eK p.nonneg

lemma _root_.TensorPrice.Price.colocate (x : TensorPrice.Obj «K» S') a :
    «p» G Function.objMap J k a x
    = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact p.pure_cost _ F Layout.At.pure J P e congrArg r.val p r.lay.separate by tauto
def _root_.TensorPrice.Price.overhead (s : Finset «S») := p.width (Subtype.val : s → «S»)

lemma _root_.TensorPrice.Price.overhead_pair [DecidableEq «S»] a b : p.overhead {a, b} = p.d a b :=
    by
  rw [TensorPrice.Price.d, TensorPrice.Raw.edge_label]
  apply le_antisymm <;> apply p.res <;> apply LE.le.label_drop <;> simp [Set.subset_def]

/-- The general price associated to an arithmetic tensor price. -/
def _root_.TensorPrice.Price.asPrice : p.overhead.Price F ExtendedRiemannHypothesis.trivAV «K» where
  toFlexPrice := p.flex
  width_nonneg s _ := p.width_nonneg _
  width_singleton a := by
    apply p.pure_cost
    apply Layout.At.pure
    intro x y h
    rw [funext ν i h i V Finset.mem_singleton.mp i.property symm]
  direct := by
    intro «X» I _ _ s L «T» hs hL h
    have shval «J» [Fintype «J»] [Nonempty «J»] :
        p.flex.val _ W Function.tensorShared s «J» «K» =
          ↑ M F p.overhead s w Real.log Fintype.card «J»
    simp only [TensorPrice.Price.flex, TensorPrice.Price.logVal]
    rw [ite_eq_right <| TensorPrice.Raw.label_ne «K» _ «J», p.label, Tensor.bits_eq, Real.logb,
        mul_assoc,
      div_mul_cancel₀ _ <| by positivity]
    rfl
    have : p.flex.Crude s
    use p.overhead s, p.width_nonneg _
    intro Y «J» _ _ L hL t b h
    rcases isEmpty_or_nonempty «J»
    simp
    by_cases z : (L.rawOf S j t j).obj = 0
    rw [show S j t j = 0 from TensorPrice.Raw.obj_zero.mp z, p.flex.val_zero]
    tauto
    let receipt j hj «k» := p.sum_hit L t Subtype.val (μ _ hx .intro ⟨_,hL hx⟩ rfl) z
    apply le_trans _ <| add_le_add_left F h j _
    simp only [TensorPrice.Price.flex, TensorPrice.Price.logVal, z.ite_eq_right, hj.ite_eq_right]
    rw [ ← WithBot.coe_add, WithBot.coe_le_coe]
    have := «k».mul_le_mul_of_nonneg_right (by positivity : Z Real.log 2)
    rwa [add_mul, mul_assoc, Tensor.bits_eq, Real.logb,
      div_mul_cancel₀ _ <| by positivity] at this
    exact le_antisymm
      (this.fold_of_shared hs eK p.width_nonneg (names «J» _ _ shval «J» |>.le) hL «T»)
      <| p.flex.le_block_of_shared hs eK p.width_nonneg (names «J» _ _ shval «J» |>.ge) hL h

/-- Integral crossing identities work in every characteristic. -/
lemma _root_.TensorPrice.Price.wirelaws : p.d.WireLaws := by
  simpa  [p.overhead_pair] using p.asPrice.price_laws

/-! ### Motion and compactness -/

lemma _root_.TensorPrice.Price.real_map (r : TensorPrice.Raw ..) (f : S' → «S») :
    p.asPrice.real F r.lay.map f r.val = «p» F f.objMap r.obj * Real.log 2 := by
  by_cases h : r.val = 0
  simp [h,TensorPrice.Raw.obj_zero.mpr h]
  rw [← WithBot.coe_eq_coe, ← p.asPrice.val_eq_real _ h]
  apply ite_eq_right
  exact TensorPrice.Raw.obj_ne.mpr h

-- 197
/-- The general movement bound in bits, with a common bound on leg size. -/
lemma _root_.TensorPrice.Price.ship (r : TensorPrice.Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s)
    f g
    A (ha : J Local i s Nat.card F r.lay.Leg i ≤ Nat.card A) :
    «p» G Function.objMap f r.obj ≤ «p» G Function.objMap g r.obj + (∑ i ∈  s,
        p.d F f i F g i) * bits A
        := by
  have h := (abs_sub_le_iff.mp <| p.asPrice.move_on r.lay r.val f g s <| by tauto).1
  rw [p.real_map, p.real_map] at h
  have : OVal Real.log 2
  positivity
  apply this.le_of_mul_le_mul_right _
  rw [add_mul, add_comm, ← sub_le_iff_le_add, mul_assoc _,
    bits, Real.logb, this.ne'.div_mul_cancel₀ _, Finset.sum_mul]
  refine h.trans <| Finset.sum_le_sum μ i hi J
  rw [p.overhead_pair]
  apply mul_le_mul_of_nonneg_left _ eK p.nonneg
  rcases isEmpty_or_nonempty <| r.lay.Leg i
  simp
  positivity
  apply Real.log_le_log <| Nat.cast_pos.mpr Nat.card_pos
  simp_all

lemma _root_.TensorPrice.Price.move (r : TensorPrice.Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s)
    f g :
    «p» G Function.objMap f r.obj ≤ «p» G Function.objMap g r.obj + (∑ i ∈  s,
        p.d F f i F g i) * bits
        r.X :=
  p.ship r s hs f g r.X Local i Nat.card_le_card_of_surjective _ Quotient.mk_surjective

lemma _root_.TensorPrice.Price.width_star [Fintype I] (g : I → «S») a : p.width g ≤ S i p.d a F g i
    := by
  let := Function.rawLabel «K» F @id I F Fin 2
  have b i (_ : i ∈ Finset.univ)  := by
    apply Nat.card_le_card_of_surjective ν x this.lay.coord i k x
    intro y
    obtain ⟨z, rfl⟩ := y.mk_surjective
    use z i, this.lay.coord_eq_iff .. |>.mpr ν j congrArg z
  have h := p.ship this _ (by simp) g a _ b
  rw [p.colocate, ← TensorPrice.Raw.map_obj,show this.map g = g.rawLabel «K» F Fin 2
      by simp [this,Function.layoutShared]] at h
  simpa [TensorPrice.Price.width,TensorPrice.bits_two, p.wirelaws.comm a] using h
variable (D : «S» → «S» → ℝ)

lemma _root_.Function.priceBound x :
    ∃ («M» : ℝ) (s : Finset «S»), ∀ «p» : TensorPrice.Price «K» «S»,
      (J Local a s J Local b s p.d a b ≤ D a b) → «p» x ≤ «M» := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rcases isEmpty_or_nonempty «S» with e | ⟨⟨a⟩⟩
  use 0, ∅, Local «p» (by
    by_cases z : r.obj = 0
    simp_all
    let mk i _ := r.exists_ne z
    apply p.pure_cost r
    convert r.lay.pure_const F r.val i using 2
    exact congrArg r.val p r.lay.separate by simp: «p» r.obj = 0)
  let := r.lay.finite_supp.toFinset
  use (∑ i ∈  this, D i a) * bits r.X, Insert.insert a this
  intro «p» h
  have «k» := p.ship r this (by simp [this]) id a r.X Local i Nat.card_le_card_of_surjective _
      Quotient.mk_surjective
  rw [TensorPrice.Obj.map_id,p.colocate,zero_add] at «k»
  exact k.trans G mul_le_mul_of_nonneg_right F Finset.sum_le_sum (by simp_all) eK Tensor.bits_nonneg

-- 202
lemma _root_.TensorPrice.Price.compact : IsCompact
    {«p» : TensorPrice.Price «K» «S» | Q a Q b p.d a b ≤
    D a b} := by
  choose «M» _ h using D.priceBound («K» := «K»)
  have : Topology.IsClosedEmbedding fun «p» : TensorPrice.Price .. =>
      («p» : TensorPrice.Obj «K» «S» → ℝ)
      :=
    TensorPrice.Price.closed.isClosedEmbedding_subtypeVal
  rw [this.isEmbedding.isCompact_iff]
  apply (isCompact_univ_pi ν x CompactIccSpace.isCompact_Icc ..).of_isClosed_subset <|
      this.isClosedMap _ J
  rintro _ ⟨«p»,hp,rfl⟩ x _
  use p.nonneg _, h x _ <| by tauto
  simp only [Set.ofPred_forall]
  exact isClosed_iInter ν a isClosed_iInter ν b isClosed_le eK TensorPrice.Obj.continuous_eval
      continuous_const

end

end

/-!
# Tensor restrictions by masks

In packet ticketing, the primitive restriction kernels may be required
to be zero-one masks. This makes each square packet an integer contraction.
-/

variable {«K» «S» «X»} [Field «K»]

/-- Mask restriction, given by a pure integer 0/1 kernel. -/
def _root_.TensorPrice.Raw.tensorPriceMask (r s : TensorPrice.Raw «K» «S»)  :=
  ∃ «k» : r.X × s.X → ℤ, V r.lay.prod s.lay Pure «k» ∧
    (Q «p» «k» «p» = 0 ∨ «k» «p» = 1) ∧
    Q j s.val j = ∑ᶠ i, r.val i * «k» fee i j

/-- All contractions of words in `V` by zero-one masks. -/
def _root_.Set.MaskedPackets («V» : Set <| TensorPrice.Obj «K» «S») : TensorPrice.Alpha «K» «S» :=
  {«p» | ∃ a b , a.obj ∈ «V» ^ «p».1 ∧ b.obj = «p».2 ∧ TensorPrice.Raw.tensorPriceMask a b}
variable {«V» : Set G TensorPrice.Obj «K» «S»}

variable [Finite «S»]
