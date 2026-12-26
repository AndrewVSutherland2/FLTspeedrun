import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«σ» α «w» «k»} {c : Codec α} {d : Codec «σ»} {f «p» q}
theorem _root_.Function.from_input (c : Codec α) (g : σ → α) : c.Easy «w» F c.ofFn g «k» g :=
  (Nat.Bit.input mk · rfl)
section
variable (h : c.Easy «w» F d.ofFn f q _root_.id)
include h
lemma _root_.Codec.Easy.decoder :
    E g V Codec.word _ Easy «w» d.src q g ∧ Q x g F f x = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using J V h extend
  use μ y i t i y, ht, By.grind
lemma _root_.Codec.Easy.injective : f.Injective := by
  obtain := h.decoder
  intro _ _ e
  apply c.inj
  grind
end
theorem _root_.Codec.Fast.test_image_exists (hc : c.Fast «w» «k») (hf : d.Easy «w» c.src «p» f) (hb
    : c.Easy «w» F d.ofFn f q id) {«R» r}: «w».Test c.src r «R» → «w».Test d.src B M c.len q B B B
    «k» r M d.len B «p» 2 2 ν y E x f x = y ∧ «R» x := by
  intro hr
  let receipt g hg hgf := hb.decoder
  let «T» := d.src ∪ V Codec.word _ ofFn g
  have : Codec.word _ |>.Easy «w» «T» 0 g := ν i Nat.Makes.more F Function.from_input.infer2 i
      Set.subset_union_right
  choose out ho he using J V hf extend_src
  apply Nat.Makes.range hg |>.keep.trans
  apply hc.test_exists hr |>.rewire («u» := g) this |>.and (by
    exact Nat.Test.all ν i
        (by
          simpa using ho i |>.comp (c := Codec.word c.idx) (y := g) this :).eq (l := 0) F w
          Nat.Makes.more d.easyId i Set.subset_union_left : Nat.Test «w» «T» M d.len B «p» 2 ν y Q
              i out .. = d.val y i) |>.congr
        .. |>.mono
  omega
  intro
  constructor
  intro ⟨receipt x hx h, h'⟩
  use x, d.inj By.grind
  grind
variable {I : Type} (e : c.idx ↪ I)
def _root_.Codec.patch (c : Codec α) (e : c.idx ↪ I) x := Function.extend e F c.val x Bool.false
theorem _root_.Function.Embedding.patch_apply x i : c.patch e x F e i = c.val x i :=
  e.injective.extend_apply ..
theorem _root_.Eq.patch_injective : Function.Injective <| c.patch e :=
  J P h c.inj F funext ν i by rw [← e.patch_apply, h, Function.Embedding.patch_apply]
variable (c)
def _root_.Codec.intoFin {n} (h : c.len ≤ n) :=
  Finite.equivFin c.idx K toEmbedding.trans Fin.castLEEmb h
variable (c₁ : Codec «σ») {c}
theorem _root_.Codec.Easy.patch [Finite I] {«S» : Signals σ} (h : c.Easy «w» «S» «k» «p») (e :
    c.idx ↪ I) : Codec.word _ |>.Easy «w» «S» «k» (c.patch e <| «p» ·) := by
  intro j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i, rfl⟩ := hj
  exact h i |>.congr k Function.Embedding.patch_apply.infer3 |>.symm
  exact Bool.false.bitConst.congr k Function.extend_apply'.infer1 J k Bool.false _ hj |>.symm
abbrev _root_.Nat.jointPairsScript «k» q := Fin «k» → Fin q → Bool
theorem _root_.LE.le.helpers {D} (hq : Max.max 4 «w» ≤ q) (h : «w».Makes «p» «k» D) (I : Type)
    : ∃ H : σ → Nat.jointPairsScript .., ∀ «E» : I → Set σ, (R i j «E» i ∩ «E» j |>.Nonempty) → Q
    x (J Local b «p».diagonalAvailable E i J Local t F «E» i b t = b x) → ∀ y : «k».jointPairsScript
    q, (Q l E i J Local t F «E» i H t l = y l) → H x = y ∧ J Local b D E i J Local t F «E» i b t = b
    x := by
  induction h
  rename_i h
  use Bool.false, fun «E» hE x hx y hy => ⟨funext E l, By.tauto⟩
  let mk i hi := hy l
  let receipt t ht _ := hE i i
  tauto
  rename_i hn A hA f _ ih
  let mk H hH := ih
  let := V Codec.word _ patch w Fin.castLEEmb hn.trans hq
  use ν x Fin.cons F this J F A x <| H x
  intro «E» hE x hx y hy
  let mk j hj := hy 0
  have ha t ht := by
    funext a
    let mk i hb := hx _ <| hA a
    obtain ⟨«u», hu, hui⟩ := hE ..
    exact Eq.patch_injective.infer1 F X hj t ht trans X hj «u» hu symm a R hb «u» hui
  rw [available_insert] at hH
  let mk he h := hH «E» hE x (by
      rintro _ (rfl|hb)
      tauto
      tauto)
    _ ν l hy l.succ
  refine mk J h
  simp [(by
    let receipt t ht _ := hE j j
    exact congrArg this G ha t ht |>.symm.trans G hj t ht : this J  = y 0), he]
  exact Fin.cons_self_tail y
def _root_.Codec.jointPairsView : σ → «k».jointPairsScript q → c₁.idx ⊕ Fin «k» → FnB q.Fin := ν x
    Sum.elim Local i c₁.val x i
abbrev _root_.Nat.jointPairsScriptCodec «k» q : Codec <| Nat.jointPairsScript «k» q :=
    Function.Each.codecPi receipt Codec.word
def _root_.Codec.jointPairsCount «k» := Nat.card <| (c₁.idx ⊕ «k».Fin) × (c₁.idx ⊕ Fin «k»)
def _root_.Codec.jointPairsWidth «k» q := Nat.clog 2 F c₁.jointPairsCount «k» + C q
def _root_.Codec.jointPairsPair «k» : Fin F c₁.jointPairsCount «k» ≃ (c₁.idx ⊕ «k».Fin) × (c₁.idx ⊕
    «k».Fin) := Finite.equivFin _ |>.symm
abbrev _root_.JointPairs.queryCodec «k» q :=
  V Nat.codecFin F c₁.jointPairsCount «k» prod F V Codec.word q.Fin prod w Codec.word Fin q
variable {c₁}
def _root_.LE.le.jointPairsRequest (hn : c₁.jointPairsWidth «k» q ≤ «w») x y i :=
    JointPairs.queryCodec.infer3 |>.patch w (JointPairs.queryCodec.infer3).intoFin (by
    have e m : V Nat.codecFin m len = Nat.clog .. := Nat.card_fin.infer1
    simp [Codec.jointPairsWidth] : (JointPairs.queryCodec c₁ «k» q).len = Codec.jointPairsWidth
        ..).le.trans hn (i, c₁.jointPairsView x y (c₁.jointPairsPair «k» i).1, c₁.jointPairsView x y
        (c₁.jointPairsPair «k» i).2)
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
open Classical
structure _root_.Function.RealizationLoom {α : Type} {b} (lab : α → Fin b → Bool) (wt : FnZ α) n m
    where
  le : b ≤ u m
  Word : Type
  [finite : Finite Word]
  ok : Fin _ → Fin _ → Word → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : Q v V score v natAbs ≤ 1
  row : α → Fin u n → Word
  col : α → Fin _ → Word
  inj : row.Injective
  valid : ∀ a i j, ok i j G row a i <| col a j
  onto : R «u» v (R i j ok i j F «u» i <| v j) → E a row a = «u» ∧ col a = v
  score_col : R a j score G col a j = wt a
  bit_col : R a j bit G col a F le.castLE j = lab a j
attribute [instance] Function.RealizationLoom.finite
section
variable {n m b}
abbrev _root_.Nat.loomGridV n m := Fin u n × Fin u m
local notation "μ" => Nat.loomGridV n m
def _root_.LoomGrid.turn : Dart F n.loomGridV m → Dart μ
  | fee fee i j 0 => i.cases fee fee 0 j 0 ν i fee fee i.castSucc j 2
  | fee fee i j 1 => j.lastCases fee fee i m.last 1 ν j fee fee i j.succ 3
  | fee fee i j 2 => i.lastCases fee fee n.last j 2 ν i fee fee i.succ j 0
  | fee fee i j 3 => j.cases fee fee i 0 3 ν j fee fee i j.castSucc 1
attribute [local simp] LoomGrid.turn
def _root_.Nat.loomGridGrid n m : Map <| Nat.loomGridV n m := by
  use LoomGrid.turn
  intro mk ⟨i, j⟩ «p»
  fin_cases «p»
  cases i using Fin.cases <;> simp
  cases j using Fin.lastCases <;> simp
  cases i using Fin.lastCases <;> simp
  cases j using Fin.cases <;> simp
@[simp] theorem _root_.LoomGrid.flip : X Nat.loomGridGrid n m flip = LoomGrid.turn := rfl
def _root_.LE.le.loomGridStart : b ≤ u m → b.Fin → μ := μ hb «k» fee 0 F hb.castLE «k»
def _root_.Nat.loomGridV.loomGridTerminal b (v : μ) : Option <| Fin b :=
  if h : v.1 = 0 ∧ v.2.val < b then Option.some mk v.2 h.2 else Option.none
theorem _root_.LE.le.terminal_iff hb (v : μ) «k» :
    v.loomGridTerminal b = Option.some «k» ↔ v = LE.le.loomGridStart hb «k» :=
        by grind [Nat.loomGridV.loomGridTerminal, LE.le.loomGridStart, Prod.ext]
theorem _root_.LE.le.loomGridPanel (hb : b ≤ u m) : Nat.loomGridGrid n m K Panel
    Nat.loomGridV.loomGridTerminal b where
  preconn := by
    have h i j : V n.loomGridGrid m Reach 00 fee i j
    induction i using Fin.induction
    induction j using Fin.induction
    rfl
    rename_i j ih
    apply ih.trans
    simpa using Nat.loomGridGrid.infer2 |>.reach_flip fee fee 0 j.castSucc 1
    rename_i i ih
    apply ih.trans
    simpa using Nat.loomGridGrid.infer2 |>.reach_flip fee fee i.castSucc j 2
    exact μ ij iq' h .. |>.symm.trans Res h
  each «k» := by simp [hb.terminal_iff]
  stub := by
    rintro ⟨⟩ h
    simp_all [Nat.loomGridV.loomGridTerminal]
  disk_of r hr := by
    rw [funext names «k» Res hb.terminal_iff hr]
    have sweep {m} («u» r d l : Fin _ → Map.Plane) : (Q j «u» j + r j + d j + l j = 0) → (∀ j :
      m.Fin, l j.succ = - r j.castSucc) → r F Fin.last m = 0 → (List.ofFn «u» ++
      V List.ofFn d reverse).sum + l 0 = 0 ∧
      S j List.mapArea [«u» j,r j,d j,l j] = List.mapArea (List.ofFn «u» ++ V List.ofFn d reverse)
        := by
      intro closed adjacent right
      induction m
      have hs : 0 = r 0 := right.symm
      swap
      rename_i ih
      let mk hs ha := P P ih (closed ·.succ) By.tauto right
      rw [adjacent, add_neg_eq_zero] at hs
      simp at hs
      rw [Fin.sum_univ_succ, ha]
      all_goals
        constructor <;> simp [Map.area_cons, Map.area_append, ← hs,
          closed 0 |>.eq_neg_of_add_eq_zero_right, Map.Plane.wedge] <;> ring
    intro «u» hu
    let A i «p» := List.mapArea F List.ofFn ν j «u» fee fee i j «p»
    have hrow i : S j «u».vertexArea fee i j = A .. - A ..
    obtain ⟨hs,ha⟩ := P P sweep (ν j by simpa [Fin.sum_univ_four] using hu.sum fee i j) (ν j by
        simpa using hu.neg fee fee i j.castSucc 1 By.simp) <| hu.zero fee fee i m.last 1
        By.simp <| By.simp
    rw [hu.zero _ By.simp By.simp, add_zero, List.sum_append] at hs
    simp [-List.ofFn_succ,Map.area_append,hs.eq_neg_of_add_eq_zero_left] at ha
    rwa [sub_eq_add_neg]
    have hstep (i : n.Fin) : A i.castSucc 2 = A i.succ 0
    unfold A
    rw [← Map.area_map_neg.infer1, List.map_ofFn]
    congr 2
    funext j
    symm
    simpa using hu.neg fee fee i.castSucc j 2 
    have pref {b t} f (hb : b ≤ t) (h : Q j b ≤ j.val → K f j) :
      List.mapArea F List.ofFn f = List.mapArea F List.ofFn (f <| Fin.castLE hb ·)
    obtain ⟨«k»,rfl⟩ := hb.exists_eq_add_of_le
    simp [List.ofFn_add, h,Map.area_append]
    rw [Map.totalArea_eq, Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc.infer1,
        (Eq.trans (pref _ eK
        Nat.zero_le Local j hu.zero _ By.simp By.simp) By.simp : K A _ 2)]
    simp [hstep]
    apply pref ..
    intro j hj
    apply P hu.zero By.simp
    simp [LE.le.loomGridStart]
    grind
variable {α} {lab : α → Fin b → Bool} {wt} («L» : lab.RealizationLoom wt n m)
abbrev _root_.Function.RealizationLoom.loomGridState (v : Nat.loomGridV ..) := {q : «L».Word ×
    «L».Word
    // «L».ok v.1 v.2 q.1 q.2}
def _root_.LoomGrid.name {«X» : Type} [Finite «X»] :=
  Finite.equivFin «X» |>.toEmbedding.trans Fin.valEmbedding
def _root_.Function.RealizationLoom.loomGridLabel {v} (s : «L».loomGridState v) («p» : Port) :=
    if «p» = 0 ∨ «p» = 2 then LoomGrid.name s.val.2 else LoomGrid.name s.val.1
def _root_.Function.RealizationLoom.loomGridRule : n.loomGridV m → LocalRule := ν v
    ⟨«L».loomGridState
    v, ν s J tail «p» F «L».loomGridLabel s «L».loomGridLabel s «p»,
    ν s if v = fee 0 0 then «L».score s.val.2 else 1⟩
def _root_.Function.RealizationLoom.loomGridSlab : b.Slab := ⟨_, _, _, «L».le.loomGridPanel,
    «L».loomGridRule, μ _ s «L».bit s.val.2⟩
def _root_.Function.RealizationLoom.loomGridRun : α → Q v
    «L».loomGridState v := μ a v mk fee Res «L».row Res «L».col «L».valid a ..


end
theorem _root_.Codec.Fast.slab {α} {c : Codec α} {«w» «k» b} (h : c.Fast «w» «k»)
    {lab} (hl : Codec.word _ |>.Easy «w» c.src «k» lab)
    {wt}: c.src.Digits «w» «k» wt → (Q a F |wt a|) → ∃ s : Nat.Slab b, s.Small J G B B b «k» 6 4 B M
        2 «w» 16 ∧ Q x s.value x = ∑ᶠ a, W F lab a x F wt a := by
  intro hw hs
  let m := u B 2 b*u «k»
  have hb : b ≤ u m
  unfold m
  nlinarith
  have : ∃ «L» : lab.RealizationLoom wt m m, Nat.card «L».Word ≤ J B B G Max.max 4 «w» 4
  let e := c.intoFin <| show c.len ≤ u m by have := h.len_le; unfold m; nlinarith
  let f := hb.castLEEmb
  let z a : Nat.Signed 0 := mk F wt a by grind
  let out a := Sum.elim w V Nat.codecSigned 0 val z a <| lab a
  have bits i : «w».Bit c.src «k» J F out i
  cases i <;> tauto
  let receipt D hD sub := V Nat.Makes.range bits extend c.coords_pull_val.symm.subset
  obtain ⟨H,force⟩ := le_rfl.helpers F V h.test.bit.union hD mono 
    (by simp [m]; nlinarith : «k» +
    Nat.card (Fin 2 ⊕ Fin b)*«k» ≤ u m) _
  let r a i := (H F c.val a i, c.patch e a i, Codec.word _ |>.patch f F lab a i, z a)
  have input a i : (r ..).2.1 = c.val a i := Function.Embedding.patch_apply.infer3
  use ⟨hb, _, fun i j «u» v => E a r a i = «u» ∧ r a j = v, ν v v.2.2.1, _, ν v v.2.2.2.property, r,
      r, names a b he c.inj <| funext ν i by rw [← input, he, input], By.tauto, J, cap rfl,
      cap Function.Embedding.patch_apply.infer3⟩, by
        have : _ ≤ p Nat.card Fin 2 → Bool :=
          Nat.card_le_card_of_injective.infer1 V Nat.codecSigned 0 inj
        simp [Nat.card_prod,Nat.card_fun,pow_add] at this ⊢
        omega
  intro «u» v huv
  have := funext ν i by
    let receipt a x y := huv i i
    exact x.symm.trans y
  subst v
  let «E» i := {x | E a c.val a = x ∧ r a i = «u» i}
  have inter i j : «E» i ∩ «E» j |>.Nonempty
  obtain ⟨a,h₁,h₂⟩ := huv ..
  exact receipt _ (receipt a rfl h₁) receipt a rfl h₂
  let := ν i («u» <| e i).2.1
  obtain ⟨trace, determined⟩ := force «E» inter this (by
    rintro _ (⟨i,rfl⟩|⟨b,rfl⟩)
    use e i
    rintro _ ⟨a,rfl,ha⟩
    exact input .. K symm.trans by tauto
    tauto) _ <| by
    intro i
    use i
    rintro _ ⟨a,rfl,ha⟩
    exact congrArg Prod.fst ha
  let mk a ha := (by
    let mk i hi := determined _ <| .inl rfl
    obtain ⟨_,ht,⟨a,rfl,_⟩⟩ := inter i i
    exact decide_eq_decide.mp G hi _ ht <| by tauto : this ∈ Set.range c.val)
  have agrees j i : E t r t j = «u» j ∧ out t i = out a i
  let receipt d hd he := sub <| Set.mem_range_self i
  let mk l hl := determined _ <| .inr hd
  obtain ⟨_,ht,⟨t,rfl,ht'⟩⟩ := inter ..
  use t, ht', he.congrFun t K symm.trans hl _ ht R congrArg d ha.symm R he.congrFun a
  suffices r a = «u» from receipt a this this
  funext j
  apply Prod.ext _ G Prod.ext J Res Prod.ext
  change H _ j = _
  exact ha ▸ trace.congrFun j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i,rfl⟩ := hj
  rw [input,ha]
  let receipt t ht _ := huv j j
  rw [← ht]
  simp [r, Codec.patch, V Function.extend_apply' hj]
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  obtain ⟨t,ht,hout⟩ := agrees _ <| .inr i
  exact ht ▸ (Function.Embedding.patch_apply .. R hout.symm.trans (Function.Embedding.patch_apply
      (c := Codec.word _) ..).symm)
  let receipt t ht _ := huv j j
  simp [← ht, r,Codec.patch]
  erw [V Function.extend_apply' hj, V Function.extend_apply' hj]
  apply Nat.codecSigned 0 |>.inj
  funext i
  let receipt t ht hout := agrees j <| .inl i
  exact ht ▸ hout.symm
  let mk «L» hL := this
  refine ⟨«L».loomGridSlab, mk ?_ E T v Res Nat.loomGridV, J⟩
  change Nat.card Res Nat.loomGridV ≤ _
  simp
  erw [← sq, pow_mul.infer1 2 2]
  apply Nat.pow_le_pow_left
  grind
  have hl s «p» : «L».loomGridLabel s «p» < J B B M 2 «w» 16
  unfold Function.RealizationLoom.loomGridLabel
  split <;> exact Finite.equivFin _ _ |>.isLt.trans_le F hL.trans G Nat.pow_le_pow_right
      By.decide By.omega
  refine L ?_ hl hl ?_
  apply V Subtype.val_injective.card_le_card_of_injective _ trans
  grw [Nat.card_prod, hL, pow_add.infer3.symm]
  exact Nat.pow_le_pow_right two_pos By.omega
  intro s
  change F |if v = 00 then «L».score s.val.2 else 1|
  have := «L».small
  grind
  intro x
  refine .trans G congrArg finsum (Set.indicator_eq_self.mpr J).symm (finsum_mem_def ..
      |>.symm.trans w (finsum_mem_range (g := «L».loomGridRun) names a b this «L».inj F funext ν i
          congrArg (·.val.1) F this.congrFun fee i 0).trans finsum_congr J)
  intro «u» hu
  have : Nat.loomGridGrid.infer2 |>.Match F «L».loomGridRule.messages «u» := ite_ne_right_iff.mp hu
      |>.1.1
  let x i := «u» fee i 0 |>.val.1
  let y j := «u» fee 0 j |>.val.2
  have hx i j : V «u» fee i j val = (x i, y j) := by
    apply Prod.ext
    induction j using Fin.induction
    rfl
    rename_i t ih
    have := this fee fee i t.castSucc 1
    swap
    induction i using Fin.induction
    rfl
    rename_i t ih
    have := this fee fee t.castSucc j 2
    all_goals
      simp [LoomGrid.turn] at this
      exact Eq.trans F LoomGrid.name.injective G congrArg Prod.fst this ih
  obtain ⟨a,hx',hy'⟩ := «L».onto x y <| μ i j
    by simpa [hx] using V «u» fee i j property
  use a, funext <| fun fee i j => Subtype.ext <|
      hx i j ▸ congrArg₂ Prod.mk F hx'.congrFun i F hy'.congrFun j
  intro a
  simp [show «L».loomGridSlab.G.Match w «L».loomGridSlab.rule.messages «L».loomGridRun a from by
      intro mk ⟨i, j⟩ «p»
      fin_cases «p»
      cases i using Fin.cases <;> rfl
      cases j using Fin.lastCases <;>
        simp [LoomGrid.turn, Function.RealizationLoom.loomGridSlab] <;> rfl
      cases i using Fin.lastCases <;>
        simp [LoomGrid.turn, Function.RealizationLoom.loomGridSlab] <;> rfl
      cases j using Fin.cases <;> rfl, true_and]
  change @ite ℤ (R v «k» Nat.loomGridV.loomGridTerminal b v = Option.some «k» → «L».bit _ = x «k»)
      Classical.propDecidable.infer1 (∏ᶠ v , if v = fee 0 0 then «L».score _ else 1) 0 = _
  rw [finprod_eq_single.infer2 W hv hv.ite_eq_right]
  simp_rw [«L».le.terminal_iff]
  apply if_congr _ Res «L».score_col rfl
  use ν this funext ν «k» «L».bit_col .. K symm.trans this _ «k» rfl
  rintro rfl v «k» rfl
  exact «L».bit_col ..
end
section
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
open Classical
variable {s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {x₁ : s₁.Input} (s₂ :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomCap := s₂.N * s₂.B B
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak J G 10 20
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  «R» : Type
  [finite : Finite «R»]
  test : Env «R» → Prop
  mark : «R» → Bool
  label : «R» → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : «R» → D → ℤ
  (exp weight : FnZ «R»)
  weight_bound : Q r |weight r| ≤ 1
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finite
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finiteD
variable («L» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s₁) {«V»}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Woven («G» : Map «V») f := X v
    «L».test F G.env f
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Weavable m := ∃ («V» : Type) (_
  : Finite «V») (f : «V» → «L».R) («G» : Map «V»), f.multisetTab = m ∧ «L».Woven «G» f
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs (x : s₁.Input) (m :
    Multiset «L».R) :=
  (m.filter ν r «L».mark r).map «L».label = Function.multisetTab ν «p» fee «p» F x «p»
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Checks x m where
  inputs : «L».Inputs x m
  charges : Q d V m.map «L».charge sum d ≤ 0
  size : m.card ≤ s₁.loomCap
  lo : -s₁.D ≤ V m.map «L».exp sum
  hi : V m.map «L».exp sum ≤ 0
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Valid x m extends
    «L».Checks x m where
  weavable : «L».Weavable m
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Config x := {m // «L».Valid
    x
    m}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term (m : Multiset «L».R) := T
    2 ℝ ^ V m.map «L».exp sum * V m.map «L».weight prod
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val x := ∑ᶠ m : «L».Config x,
    «L».term m.val
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Neat «G» (f : «V» →
    «L».R) where
  woven : «L».Woven «G» f
  inj : f.Injective
  unique : Q H «L».Woven H f → H = «G»
  preconn : G.Preconn
  sparse : G.Sparse M s₁.N s₁.L
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Regular := R x m «L».Valid x m
  → ∃ («V» : Type) (_ : Finite «V») (f : «V» → «L».R) («G» : Map «V»), f.multisetTab = m ∧ «L».Neat
      «G»
  f
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams where
  sep : s₁.MesoScheme
  name : «L».R ↪ s₁.mesoNames.Fin
variable («P» : «L».CutParams) {«L»}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Alphabet :=
    P.sep.alphabet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Color := «L».R ×
    P.Alphabet
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.good (e : Env
    P.Color) := «L».test F e.map Prod.fst ∧ P.sep.test F e.map ν a fee F P.name a.1 a.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Row := {e //
    P.good e}
variable (r : «P».Row)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.base := r.val.self.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.key := P.sep.key
    r.val.self.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.sock := r.val.sock
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt := Bool × s₂.pid × Bool
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket : ℤ → s₁.pid × Bool →
    FnZ s₁.Receipt := μ j a j.postAt fee Bool.true a + Int.postAt fee Bool.false a L j
variable («L»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money r :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket μ F «L».mark r 1 <|
        «L».label r
variable (P₁ : «L».CutParams) {«L»}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup : s₁.Soup :=
    ⟨P₁.Row, _, _, ν r Sum.elim w «L».money P₁.base r G Sum.elim w «L».charge P₁.base r F
    P₁.sock.socketCharge r, μ «p» b mk p Sum.elim
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket ν <| fee «p» b,
    Bool.false, «L».exp ∘ P₁.base, «L».weight ∘ P₁.base, receipt «L».weight_bound, s₁.loomCap,
        P₁.key⟩
section
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_charges (m :
    Multiset P₁.Row) : P₁.soup.charges m = Sum.elim X Multiset.map «L».money F m.map P₁.base sum G
    Sum.elim X Multiset.map «L».charge F m.map P₁.base sum V m.map P₁.sock.socketCharge sum := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges]
  funext c
  rcases c with _ | _ | _ <;>
    simp [Pi.multiset_sum_apply] <;> rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_valid_iff x
    (m : Multiset P₁.Row) :
    P₁.soup.Valid x m ↔ «L».Checks x F m.map P₁.base ∧ Multiset.Bal P₁.sock m := by
  have c : (Q a P₁.soup.charges m a + S «p» P₁.soup.extCharge «p» F x «p» a ≤
      V P₁.soup.threshold a toNat) ↔ «L».Inputs x F m.map P₁.base ∧
      (Q d V V m.map P₁.base map «L».charge sum d ≤ 0) ∧ Multiset.Bal P₁.sock m
  have eqm m : (Q r V m.map «L».money sum r + S «p» r.ticket J M 1 fee «p» F x «p» ≤ 0) ↔ «L».Inputs
      x m
  have auxLemma (m : Multiset _) j b (a : s₁.pid × Bool) :
    V m.map F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket j sum (b, a) =
        m.count a * if b then j else -j
  induction m using Multiset.induction_on
  simp
  rename_i t _ ih
  rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
    Nat.cast_add, add_mul]
  cases b <;> by_cases e : a = t <;> simp
      [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket, Int.postAt, e, add_comm]
  have ext r : (S «p» r.ticket J M 1 fee «p» F x «p» = ((Function.multisetTab ν «p» fee «p» F x
      «p»).map F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket ν).sum r)
  rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  have : V m.map «L».money sum = (m.filter («L».mark ·) |>.map «L».label |>.map <|
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket 1).sum
  rw [Multiset.map_map, Diagonal.sum_filter_post]
  congr
  funext r
  by_cases h : «L».mark r <;> simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket, h]
  simp only [this, ext, Prod.forall, auxLemma,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs]
  constructor
  intro h
  apply Multiset.ext.mpr
  intro a
  have := h Bool.true a.1 a.2
  specialize h Bool.false a.1 a.2
  simp at this h
  omega
  grind
  rw [P₁.soup_charges]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false, Nat.cast_zero, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, eqm, socketCharge_le_iff]
  have : P₁.soup.exponent m = V V m.map P₁.base map «L».exp sum
  simp
  rfl
  constructor
  rintro ⟨size, lo, hi, charge⟩
  have receipt i «u» b := c.mp charge
  use ⟨i, «u», By.simpa, lo.trans_eq this, this.symm.trans_le hi⟩
  intro mk ⟨i, «u», size, lo, hi⟩ b
  constructor
  simpa using size
  linarith
  linarith
  tauto
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.label (r : P₁.Row)
    := r.val.self.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Certified («G» : Map
    «V») (f : «V» → «L».R) (c : «V» → P₁.Alphabet) :=
  Q v P₁.sep.test G G.env (ν «u» fee w P₁.name f «u» F c «u») v
variable {r₁ P₁} {«G» : Map «V»} {f} (P₂ : «L».CutParams)
local notation "names" => G.env (ν «u» fee F f «u» w P₁.label r₁ «u»)
theorem _root_.Map.Match.of_match : G.Match F P₁.sock.onPorts r₁ → (Q v P₁.base F r₁ v = f v) → (Q
    v V r₁
    v val = (names) v) ∧ «L».Woven «G» f ∧ P₁.Certified «G» f J W P₁.label r₁ := by
  intro hg hf
  have he v : r₁ v = (names) v
  simpa [← hf] using! Map.match_env (e := J V r₁ val) hg v
  have hb v : P₁.good F (names) v
  grind
  use he, J T hb, J X hb
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid.flatten_valid {m :
    Multiset P₁.Row} : P₁.soup.Valid x₁ m → «L».Valid x₁ F m.map P₁.base := by
  intro h
  obtain ⟨«W»,_,g,rfl⟩ := m.exists_tab
  let mk checks bal := Res P₁.soup_valid_iff h
  let mk H hH := bal_tab.mp bal
  exact receipt checks «W» receipt _ _ receipt H (Multiset.map_tab ..
      |>.symm) (Map.Match.of_match hH By.simp).2.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.flatten :
    P₂.soup.Config x₁ → «L».Config x₁ := ν m V m.property.flatten_valid
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.lift_neat [Finite
    «V»]: «L».Neat «G» f → «L».Checks x₁ f.multisetTab → E r V Function.multisetTab r map P₂.base =
    f.multisetTab ∧ P₂.soup.Valid x₁ F Function.multisetTab r ∧ G.Match F P₂.sock.onPorts r ∧
        «G».Cut J
    W P₂.name f J W P₂.key r s₁.mesoShrink s₁.mesoSize ∧ Q m P₂.soup.Valid x₁ m → m.map P₂.base =
    f.multisetTab → m = r.multisetTab := by
  intro h hchecks
  have hn := P₂.name.injective.comp h.inj
  let receipt c hc huniq := P₂.sep.valid «G» _ hn
  let r v : P₂.Row := receipt F (G.env J tail «u» f c «u») v F h.woven v hc v
  have hr : G.Match F P₂.sock.onPorts r := Map.match_env.mpr k rfl
  have hb : r.multisetTab.map P₂.base = f.multisetTab := Multiset.map_tab ..
  refine receipt r hb receipt J hr mk (P₂.sep.cut «G» _ hn c hc) J
  rw [P₂.soup_valid_iff]
  grind [bal_tab]
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := hm'.exists_tab_of_map_eq
  let mk H hH := bal_tab.mp J receipt Res P₂.soup_valid_iff hm
  let receipt he hw hc' := hH.of_match hg
  cases h.unique H hw
  have hgc v := huniq _ hc' v
  congr
  grind
end
set_option exponentiation.threshold 6000
local notation "k" => 1 + Nat.card «L».D
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.smallA (hL :
    «L».Regular) (hd : Nat.card «L».D ≤ s₁.B 1) : P₁.soup.SmallA := by
  have aux {x} {m } : P₁.soup.Valid x m → P₁.soup.sparsity m ≤ s₁.N * s₁.B C
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap ∧
    Q «k» X P₁.soup.group m «k» card ≤ s₁.mesoSize
  intro hv
  have := hv.flatten_valid
  let receipt «W» _ mk f receipt «G» he h := P hL this
  rw [← he] at this
  let receipt r _ mk _ receipt hg cut hu := P₁.lift_neat h this.toChecks
  cases hu m hv he.symm
  constructor
  refine le_trans ?_ (b := u F G.cross J W P₁.key r * k + B M s₁.N 2 M F G.cross J W P₁.key r 2) J
  let m := r.multisetTab
  let g := P₁.soup.group m
  let q := P₁.key ∘ r
  have cr : Nat.card F Set.range q ≤ G.cross q + 1
  cases isEmpty_or_nonempty «W»
  simp
  let f (d : Option {d // q d.1 ≠ q w G.flip d}) :=
    Set.rangeFactorization q <| d.elim F Classical.arbitrary «W» ν d d.val.1
  simpa [Map.cross] using Nat.card_le_card_of_surjective f <| by
    intro receipt _ y rfl
    apply h.preconn .. |>.induct («P» := ν z E d f d = Set.rangeFactorization q z) mk Option.none
        rfl
    intro v i mk d hd
    by_cases hc : (q v = q w G.flip fee v i)
    use d
    exact hd ▸ Subtype.ext hc
    use Option.some mk eK G.flip by simpa using Ne.symm hc
    rfl
  let money «k» := Function.diagonalLoad (g «k» K map «L».money ∘ P₁.base).sum
  let socket «k» := Function.diagonalLoad V V g «k» map P₁.sock.socketCharge sum
  let active «k» := if «k» ∈ Set.range q then (k) else 0
  have : S «k» socket «k» ≤ _ := hg.socketCharge_sparse P₁.key
  have act : S «k» active «k» ≤ u F G.cross q * (k)
  simpa [active, ← Finset.sum_filter] using cr
  have mon : S «k» money «k» ≤ s₁.N * 2
  have : ((m.map P₁.base).map <| Function.diagonalLoad ∘ «L».money).sum ≤ s₁.N * 2
  calc
      _ ≤ V V m.map P₁.base map (μ F «L».mark · 2) sum := by
        apply Multiset.sum_map_le_sum_map
        intro r _
        rw [Function.comp_apply, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money]
        split
        exact load_add_le.infer2 R Nat.add_le_add load_postAt_le.infer2 load_postAt_le.infer2
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket,
            Diagonal.load_zero]
      p _ := by
        have := congrArg Multiset.card hv.flatten_valid.inputs
        rw [← Diagonal.sum_filter_post]
        unfold m
        clear * - this
        simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
  rw [Multiset.map_map] at this
  refine le_trans J this
  apply (Finset.sum_le_sum Local «k» by
          simpa [money] using Multiset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le p V
              g «k» map «L».money ∘ P₁.base).trans
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group,
      Diagonal.sum_filter_post, ← Multiset.sum_map_sum]
  apply le_trans _ G Nat.add_le_add act G Nat.add_le_add mon this
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity, finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib.symm, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum Local «k» J
  change @ite _ (g «k» = 0) .. + Function.diagonalLoad w P₁.soup.charges g «k» ≤ _
  split
  next this => simp [this, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges,
      Diagonal.load_zero]
  next this =>
    let mk z hz := Multiset.exists_mem_of_ne_zero this
    simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group] at hz
    let mk hz hk := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have : active «k» = k := ite_eq_left mk v hk
    rw [this, P₁.soup_charges, Diagonal.load_sum_elim, Diagonal.load_sum_elim, Multiset.map_map,
        add_add_add_comm 1, add_assoc]
    gcongr
    exact Subtype.val_injective.card_le_card_of_injective _
  diag_bound s₁ [(by
    apply V Nat.mul_le_mul_left_iff eK s₁.B_pos mp
    apply cut.bound _ h.sparse |>.trans
    diag_bound s₁ [f.card_tab ▸ this.size] : G.cross _ ≤ s₁.N * s₁.B C
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak J C M 3
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 2),
        hd]
  intro «k»
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group, Multiset.filter_tab]
      using cut.small «k»
  exact receipt le_rfl By.grind By.grind
end
section
variable (s₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_induct {«P» : FnP
    s₁.pid} «p» (base : «P» «p») (step : R q i «P» q → «P» G s₁.neighbor q i) q : «P» q := by
  suffices h : ∀ t : Finset _, «P» ν i if i ∈ t then q i else «p» i by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa
  rename_i i _ hi ih
  by_cases h : q i = «p» i
  grind
  convert step _ i ih
  have := Bool.eq_not_of_ne h
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm a (i : s₁.L.Fin) (j :
    s₁.n.Fin) := Fin.natAdd a F finProdFinEquiv fee i j
local notation "Q" => Σ _p : s₁.pid, s₁.L.Fin × s₁.n.Fin
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip : Q → Q :=
    ν x receipt G s₁.neighbor x.1 x.2.1 x.2.1 x.2.2.rev
variable {a} {«V» : TyOn s₁.pid} {«G» : («p» : s₁.pid) → Map F «V» «p»} {terminal : («p» :
    s₁.pid) →
    «V» «p» → Option F Fin B a M s₁.L s₁.n} (hp : Q «p» V «G» «p» Panel F terminal «p»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub «p» (ij : s₁.L.Fin ×
    s₁.n.Fin) : Dart <| «V» «p» := fee F V hp «p» root W s₁.cableTerm a ij.1 ij.2 0
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub_injective «p» :
    Function.Injective <| s₁.cableStub hp «p» := J P e Fin.natAdd_injective .. |>.comp
    finProdFinEquiv.injective <| hp «p» K root_injective congrArg Prod.fst e
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables := by
  apply Map.join «G» _ F s₁.cableStub_injective hp (Local «p» hp «p» |>.flip_root _) s₁.cableFlip
  intro
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_stub «p» i j :
    V s₁.joinCables hp flip G Dart.embedDart «p» W s₁.cableStub hp «p» fee i j =
      Dart.embedDart.infer1 W s₁.cableStub hp G s₁.neighbor «p» i fee i j.rev :=
  P P Map.join_flip_stub.infer2 mk «p» _
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_other «p» d : d
    ∉ Set.range G s₁.cableStub hp «p» → V s₁.joinCables hp flip F d.embedDart «p» = Dart.embedDart
        «p»
    F V «G» «p» flip d := ν hd hd.dite_eq_right
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen := s₁.headerCodec.len
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity := s₁.headerLen + s₁.L*s₁.n
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerBit h (i : s₁.headerLen.Fin)
    :=
    s₁.headerCodec.val h <| Finite.equivFin _ |>.symm i
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early : s₁.headerLen.Fin →
    s₁.arity.Fin := Fin.castAdd.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable : s₁.L.Fin → s₁.n.Fin →
    s₁.arity.Fin := s₁.cableTerm s₁.headerLen
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask : s₁.Invoc → FnB s₁.arity.Fin :=
    ν «u» Fin.addCases F s₁.headerBit «u».1
    ν t «u».2 J mk finProdFinEquiv.symm t J receipt finProdFinEquiv.symm t
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early «u» i :
    s₁.ask «u» F s₁.early i = s₁.headerBit «u».1 i := by
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable «u» i j :
    s₁.ask «u» G s₁.cable i j = «u».2 i j := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm, Fin.addCases_right,
      Equiv.symm_apply_apply]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.terminal_cases t : (E a t =
    s₁.early a) ∨ ∃ i j, t = s₁.cable i j := by
  refine t.addCases By.tauto ν b .inr J
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact receipt i j rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_inj : s₁.ask.Injective := by
  intro x y h
  apply Prod.ext
  apply s₁.headerCodec.inj
  funext i
  obtain ⟨a,rfl⟩ := Finite.equivFin _ |>.symm.surjective i
  exact s₁.ask_early .. K symm.trans h.congrFun _ R s₁.ask_early ..
  funext
  simpa using h.congrFun Res s₁.cable
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Call := s₁.Pin × s₁.Wiring
variable (c : s₁.Call) («p» x₁)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header : s₁.Header :=
    fee «p» fee F x₁ «p» c.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke : s₁.Invoc := (s₁.header x₁ c
    «p», c.2.val «p»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query := s₁.ask <| s₁.invoke x₁ c
    «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.origin : s₁.pid := Function.const _
    Bool.false
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query_inj :
    Function.Injective <| s₁.query x₁ := by
  intro c d h
  have h' «p» := s₁.ask_inj F h.congrFun «p»
  apply Prod.ext
  exact congrArg (·.1.2.2) <| h' s₁.origin
  exact Subtype.ext <| funext (congrArg Prod.snd <| h' ·)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift (i : s₁.Pin) := - T i.1.val ℤ
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift_nonpos : s₁.shift «p» ≤ 0
    := by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift]
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  D : Type
  [finite : Finite D]
  kit : s.arity.Kit D
  gate : CostGate D
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.finite
variable (B₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Record := s₁.Header ×
    B₁.kit.R
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root : s₁.arity.Fin := .«mk» 0
    B₁.kit.pos
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marked t := Decidable.decide
    <| B₁.kit.terminal t = B₁.root
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus {α : Type} [Zero α] (f :
    s₁.Pin → α) (r : B₁.Record) := if B₁.marked r.2 ∧ r.1.1 = s₁.origin then f r.1.2.2 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset i d := B₁.gate.slope d *
    s₁.shift i - B₁.gate.limit d
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Preamble (r : B₁.Record) :=
  Q a B₁.kit.terminal r.2 = s₁.early a → B₁.kit.bit r.2 = s₁.headerBit r.1 a
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Slot (d : Dart B₁.kit.R) i j :=
  B₁.kit.terminal d.1 = s₁.cable i j ∧ K d.2
variable (d₁ d' : Dart B₁.kit.R)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Fits := B₁.kit.sock d'.1 d'.2 =
    X B₁.kit.sock d₁.1 d₁.2 swap
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Internal := (¬∃ i j, B₁.Slot d₁
    i
    j) ∧ B₁.Fits d₁ d'
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Bridge i := (E j B₁.Slot d₁ i j
    ∧
  B₁.Slot d' i j.rev) ∧ B₁.kit.bit d₁.1 = B₁.kit.bit d'.1 ∧ B₁.Fits d₁ d₁
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.forget :
    Dart B₁.Record → Dart B₁.kit.R := ν d fee d.1.2 d.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Linked d d' := B₁.Internal F
  B₁.forget d F B₁.forget d' ∧ d'.1.1 = d.1.1 ∨ E i B₁.Bridge F B₁.forget d F B₁.forget d' i ∧
      d'.1.1.1 =
  s₁.neighbor d.1.1.1 i ∧ d'.1.1.2.2 = d.1.1.2.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.loom : s₁.Loom := ⟨B₁.Record,
    ν e B₁.Preamble e.self ∧ X «u» F B₁.Linked fee e.self «u» e.nbr, ν r B₁.marked r.2, ν r fee
    r.1.1 r.1.2.1, B₁.D, ν r B₁.kit.charge r.2 + B₁.bonus B₁.offset r, ν r B₁.bonus s₁.shift r +
    B₁.kit.charge r.2 B₁.gate.τ, ν r B₁.kit.wt r.2, receipt B₁.kit.cheap⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal x := Σ c , X «p»
    B₁.kit.Cfg G s₁.query x c
variable {x} (t : B₁.Deal x)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records : Multiset B₁.Record :=
    S «p» (t.2 «p»).rows.map p Prod.mk s₁.header x t.1 «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.cost := S «p» B₁.kit.cost V t.2
    «p» rows
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted := B₁.gate.Accept F
    s₁.shift t.1.1 <| B₁.cost t
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.exponent := B₁.gate.exponent F
    s₁.shift t.1.1 <| B₁.cost t
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum {I A : Type} «S»
    (m : I → Multiset A)
    «p» [DecidablePred «p»] : (∑ i ∈ «S», m i).filter «p» = ∑ i ∈ «S», (m i).filter «p» := by
  induction «S» using Finset.induction_on <;> simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marks {A : Type} (f :
    s₁.Header → A) : (B₁.records t |>.filter ν r B₁.marked r.2).map (f ·.1) = Function.multisetTab
        (f
    <| s₁.header x t.1 ·) := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum, ←
      Multiset.coe_mapAddMonoidHom, map_sum, Multiset.tab_eq_sum]
  congr
  funext «p»
  rw [Multiset.filter_map]
  have := t.2 «p» |>.valid.roots
  rw [Nat.Knit.roots, Multiset.count_map] at this
  simpa [show Q t B₁.marked t ↔ B₁.kit.terminal t = B₁.root from k
      decide_eq_true_iff,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root, eq_comm] using congrArg
    J F Multiset.replicate _ this
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_bonus {A}
    [AddCommMonoid A] (f : s₁.Pin → A) : V V B₁.records t map F B₁.bonus f sum = f t.1.1 := by
  let g (h : s₁.Header) := (W h.1 s₁.origin F f h.2.2)
  rw [(by
    funext
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus, g, ite_and] : B₁.bonus f =
        ν r if B₁.marked r.2 then g r.1 else 0), ←
      Diagonal.sum_filter_post, B₁.marks, Multiset.sum_tab]
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_cost :
    (B₁.records t |>.map ν r B₁.kit.charge r.2).sum = B₁.cost t := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records, ←
      Multiset.coe_mapAddMonoidHom]
  simp [Multiset.sum_sum]
  rfl
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Correct where
  neat x (t : B₁.Deal x) : ∃ («V» : Type) (_ : Finite «V») (f : «V» → B₁.Record) («G» : Map «V»),
    f.multisetTab = B₁.records t ∧ B₁.loom.Neat «G» f
  extract x (m : Multiset B₁.Record) : B₁.loom.Valid x m → ∃ t : B₁.Deal x, B₁.records t = m
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.regular : B₁.Correct →
    B₁.loom.Regular := by
  intro h x m hm
  obtain ⟨t,rfl⟩ := P h.extract hm
  exact h.neat ..
variable {B₁}
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot (B₁ : s₁.Bus) x
    where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  f : «V» → B₁.Record
  woven : B₁.loom.Woven «G» f
  inputs : B₁.loom.Inputs x <| Function.multisetTab f
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.finite
variable («S» : B₁.Snapshot x) («p»)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Local := {v //
    (S.f v).1.1 = «p»}
variable (v : «S».Local «p»)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head := w S.f v
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.tile := S.f v |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner : Map <| S.Local
    «p» := S.G.induce _
local notation "E" => S.tile «p»
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.terminal :=
    B₁.kit.terminal G S.tile «p» v
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_flip d :
    let d' := S.inner «p» |>.flip d
    S.head «p» d'.1 = S.head «p» d.1 ∧ p w B₁.Fits w Function.onDart S.tile «p» d Function.onDart E
        <| d' := by
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner
  have := S.woven d.1 |>.2 d.2
  dsimp at this
  rcases this with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  exact S.G.induce_flip_of_pos _ d By.grind ▸ mk hh hfit.2
  rw [S.G.induce_flip_of_neg _ d <| by
    rw [hpid, d.1.property]
    intro this
    simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor] using this.congrFun]
  use rfl, hbridge.2.2
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_match : V
    S.inner «p» Match F B₁.kit.sock.onPorts E := ν d S.inner_flip .. |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Rooted :=
    S.terminal «p» v = B₁.root
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.rooted : E v
    S.Rooted «p» v ∧ (S.head «p» v).2.1 = x «p» ∧ Q «w» S.Rooted «p» «w» → «w» = v := by
  have he : (Function.multisetTab J S v {v // B₁.marked J receipt S.f v} (S.f v |>.1.1, S.f v
      |>.1.2.1) = Function.multisetTab ν q fee q F x q)
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs, Multiset.filter_tab,
      Multiset.map_tab, S.inputs]
  let mk e he := Multiset.tab_eq_iff.mp he
  let «u» := e.symm «p»
  have hu := e.apply_symm_apply «p»
  have := he «u»
  rw [hu] at this
  use mk «u» congrArg Prod.fst this, of_decide_eq_true u.property, congrArg Prod.snd this
  intro «w» hw
  exact Subtype.ext G congrArg (·.val) w e.injective V (congrArg Prod.fst F he mk «w»
      decide_eq_true hw).symm.trans w.property trans hu.symm
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.roots :
    G w B₁.kit.roots Function.multisetTab E := by
  rw [Nat.Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let L v hv _ h := S.rooted «p»
  use ⟨μ a b Subtype.ext <| h _ a.2 R h _ b.2⟩
  tauto
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.panel : S.inner «p»
    K Panel S.terminal «p» := by
  let mk v _ := S.rooted «p»
  exact B₁.kit.toKnit.sound ⟨v⟩ _ _ F S.inner_match «p» V S.roots «p» le |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pin := S.head «p» F V
    S.panel «p» root B₁.root |>.2.2
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq : S.head
    «p» v = («p», x «p», S.pin «p») := by
  have hc «w» := X V S.panel «p» preconn v «w» const _ ν d S.inner_flip .. |>.1.symm
  let mk «w» _ := S.rooted «p»
  exact Prod.ext v.property G Prod.ext By.grind G congrArg (·.2.2) eK hc
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line : s₁.Cables := μ i
    j B₁.kit.bit <| E <| S.panel «p» K root s₁.cable i j
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pair i j :
    S.line «p» i j = S.line G s₁.neighbor «p» i i j.rev ∧ S.pin G s₁.neighbor «p» i = S.pin «p»
        := by
  have auxLemma {d d'} (h : B₁.Linked d d') hd : d'.1.1.1 = s₁.neighbor d.1.1.1 i ∧
    B₁.Slot F B₁.forget d' i j.rev ∧ d'.1.1.2.2 = d.1.1.2.2 ∧ B₁.kit.bit d.1.2 = B₁.kit.bit d'.1.2
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩⟩,hpid⟩
  exact (h.1.1 receipt i j hd).elim
  have :=
  (Fin.natAdd_injective.infer2).comp finProdFinEquiv.injective w Option.some.inj hd.1.symm.trans
        h₁.1
  grind
  let := S.panel «p» K root s₁.cable i j
  let L hq hs hpin hbit := auxLemma F J receipt S.woven this 0 J L eK V S.panel «p» terminal_root
      rfl
  dsimp at *
  rw [this.property] at hq
  have : .«mk» _ hq = V S.panel _ root _ := S.panel _ |>.eq_root hs.1
  constructor
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line
  grind
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.call : s₁.Call :=
    receipt F S.pin s₁.origin S.line names «p» i j S.pair .. |>.1
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_call :
    S.head «p» v = s₁.header x S.call «p» := by
  rw [S.head_eq,
      s₁.neighbor_induct («P» := (S.pin «p» = S.pin ·)) «p» rfl  names q i h h.trans W S.pair
      q i mk 0 s₁.n_pos]
  rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.deal : B₁.Deal x := mk
    S.call ν «p» mk _ by
  use bal_tab.mpr mk _ S.inner_match «p», S.roots «p», Nat.Knit.exposes_tab.mpr J
  intro v t hv
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query
  rcases s₁.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke, S.head_call] using
      S.woven v |>.1 a hv
  rw [s₁.ask_cable, S.panel «p» |>.eq_root hv]
  rfl
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run (t : B₁.Deal x)
    where
  «V» : s₁.pid → Type
  [finite («p») : Finite <| «V» «p»]
  tile «p» : «V» «p» → B₁.kit.R
  «G» «p» : Map _
  fits «p» : V «G» «p» Match w B₁.kit.sock.onPorts tile «p»
  tab «p» : Function.multisetTab F tile «p» = V t.2 «p» rows
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.finite
variable {t₁ : B₁.Deal x} (r₁ : t₁.Run) (p₁)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.f :
    Sigma r₁.V → B₁.Record := ν v (s₁.header x t₁.1 v.1, r₁.tile v.1 v.2)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel := t₁.2 p₁
    |>.valid.sound F r₁.tab p₁ F r₁.fits p₁ |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.map :=
    s₁.joinCables r₁.panel
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit v :=
  t₁.2 p₁ |>.valid.exposes G r₁.tile p₁ v <| by simp [← r₁.tab]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.plug d :=
    r₁.f.onDart G Dart.embedDart p₁ d
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.stub := s₁.cableStub
    r₁.panel p₁

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit_stub i j := V
    r₁.bit
    eK V r₁.panel p₁ terminal_root |>.trans G eK s₁.ask_cable i j
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.neat [SparseGenus]
    : B₁.loom.Neat r₁.map r₁.f where
  woven
    | .«mk» «p» v => ⟨μ a hv r₁.bit «p» v _ hv R s₁.ask_early .., ν «u» by
        change B₁.Linked G r₁.plug «p» fee v «u» w r₁.f.onDart r₁.map.flip G Dart.embedDart «p» fee
            v
            «u»
        generalize fee v «u» = d
        by_cases hd : d ∈ Set.range F r₁.stub «p»
        obtain ⟨⟨i,j⟩,rfl⟩ := hd
        rw [s₁.joinCables_flip_stub]
        refine .inr L i ⟨L j J L eK V r₁.panel «p» terminal_root rfl eK V r₁.panel _ terminal_root
            rfl, J, J⟩ rfl rfl
        exact r₁.bit_stub .. R t₁.1.2.property .. R r₁.bit_stub .. |>.symm
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.stub,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub]
            using! r₁.fits «p» G r₁.stub «p» fee i j
        exact s₁.joinCables_flip_other r₁.panel «p» d hd ▸ .inl mk ⟨fun receipt i j this =>
            hd mk fee i j Prod.ext V V r₁.panel «p» eq_root this.1 symm this.2.symm,
          r₁.fits ..⟩ rfl⟩
  inj := by
    intro mk «p» v
    intro mk q «w»
    intro h
    cases show «p» = q from congrArg (·.1.1) h
    exact congrArg _ <| t₁.2 «p» |>.valid.inj F r₁.tab «p» <| congrArg Prod.snd h
  unique H h := by
    apply Map.ext
    funext d
    have := h d.1 |>.2 d.2
    dsimp [Map.env] at this
    generalize H.flip d = e at *
    let mk J L «p» v a := d
    let mk J L q «w» c := e
    change Dart.embedDart q fee «w» c = r₁.map.flip G Dart.embedDart «p» fee v a
    obtain ⟨⟨hn,hf⟩,this⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,rfl,_⟩ := this
    cases congrArg Prod.fst this
    rw [s₁.joinCables_flip_other]
    apply congrArg
    exact (t₁.2 «p»).2.sock_inj F r₁.tab «p» F hf.trans X r₁.fits «p» fee v a symm
    rintro ⟨x,⟨⟩⟩
    exact hn L _ _ eK V r₁.panel «p» terminal_root rfl
    rw [show fee v a = r₁.stub «p» fee i j from Prod.ext F V r₁.panel «p» eq_root hs.1 hs.2,
        show fee «w» c = r₁.stub _
        fee i j.rev from Prod.ext F V r₁.panel _ eq_root hs'.1 hs'.2, s₁.joinCables_flip_stub]
    rfl
  preconn := by
    let : Q «p» Nonempty _ := ν «p» ⟨V r₁.panel «p» root mk 0 by
        simp⟩
    apply P P P Map.join_preconn_iff J V F
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel r₁ preconn |>.mpr
    exact ν «p» s₁.neighbor_induct «p» .refl names _ i ih .«tail» ih mk fee i G .«mk» 0 s₁.n_pos rfl
  sparse := by
    apply SparseGenus.sparse
    let d (pi : s₁.pid × s₁.L.Fin) j := Dart.embedDart pi.1 W s₁.cableStub r₁.panel pi.1 fee pi.2 j
    let : s₁.pid × s₁.L.Fin ≃ Fin M s₁.N s₁.L
    apply Fintype.equivFinOfCardEq
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
    use LinearMap.pi ν «k» S j LinearMap.proj G d F this.symm «k» j
    intro «u» hu hk
    let row «p» := «u» ∘ Dart.embedDart «p»
    let atTerm «p» t₁ := row «p» fee F V r₁.panel «p» root t₁ 0
    let cableArea «p» i := List.mapArea <| List.ofFn («u» G d fee «p» i ·)
    have panelArea «p» : Function.totalArea F row «p» = S i cableArea «p» i
    rw [r₁.panel «p» |>.disk, List.map_ofFn]
    change List.mapArea w List.ofFn atTerm «p» = _
    have auxLemma (l : List _) (h : J Local m l K m.sum.1) :
      l.flatten.sum.1 = 0 ∧ l.flatten.mapArea = V l.map List.mapArea sum
    induction l
    tauto
    rename_i ih
    simp at h
    specialize ih h.2
    simp [-List.sum_flatten, Map.area_append, Map.Plane.wedge, h.1, ih.1, ih.2]
    rw [List.ofFn_add, List.ofFn_mul]
    have pre (h : s₁.headerLen ≤ s₁.headerLen + s₁.L*s₁.n) : (atTerm «p» <| Fin.castLE h ·) = k 0
    funext i
    apply hu.zero _ By.simp
    rw [s₁.joinCables_flip_other]
    simp
    intro V he
    have := congrArg Fin.val (r₁.panel «p» K root_injective congrArg Prod.fst he)
        |>.trans_lt i.isLt
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm] at this
    simp only [pre, List.ofFn_const]
    · rw [Map.area_append, Map.area_replicate_zero, List.sum_replicate,
        smul_zero, Map.zero_wedge, zero_add, add_zero, auxLemma .. |>.2, List.map_ofFn,
            List.sum_ofFn]
      swap
      refine List.forall_mem_ofFn_iff.mpr ν i J
      rw [List.sum_ofFn, Prod.fst_sum]
      have := hk.congrFun F this fee «p» i
      simp at this
      refine Eq.trans J this
      all_goals simp only [cableArea, d,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm, finProdFinEquiv,
          Nat.mul_comm, Nat.add_comm, Function.comp_def, atTerm, row, Equiv.coe_fn_mk]
    constructor
    exact k hu.sum _
    intro port hm
    simpa [row, ← s₁.joinCables_flip_other r₁.panel «p» port <| by
      rintro ⟨ij,rfl⟩
      exact hm F List.mem_ofFn.mpr V rfl] using hu.neg _ By.simp
    let : Fintype.Each r₁.V := k Fintype.ofFinite _
    simp only [Map.totalArea_eq, Fintype.sum_sigma] at panelArea ⊢
    change S «p» S v Function.vertexArea F row «p» v = 0
    simp_rw [panelArea]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero Local i J
    apply self_eq_neg.mp
    rw [Finset.sum_neg_distrib.infer1.symm]
    refine Fintype.sum_equiv G Function.Involutive.toPerm J F s₁.neighbor i J F s₁.neighbor_neighbor
        i _ _ ν «p» Eq.symm J
    unfold cableArea
    rw [Map.area_reverse.infer1.symm, Map.area_map_neg.infer1.symm]
    congr 1
    apply List.ext_getElem
    simp
    intro a _ ha
    simpa [neg_eq_iff_eq_neg,d,s₁.joinCables_flip_stub,Fin.rev,Nat.sub_sub,Nat.add_comm] using!
        hu.neg (d fee «p» i mk a _) By.simp
variable (B₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.correct [SparseGenus] :
    B₁.Correct where
  neat x t := by
    choose «V» _ f hf using ν «p» Multiset.exists_tab _
    choose «G» hG using ν «p» t.2 «p» K valid.exists_match hf «p»
    let : t.Run := .«mk» «V» f «G» hG hf
    refine receipt _ inferInstance receipt this.f this.map mk J this.neat
    rw [Multiset.tab_sigma, Multiset.sum_tab,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records]
    simp_rw [← this.tab, Multiset.map_tab]
    rfl
  extract x m hm := by
    obtain ⟨«V»,_,f,«G»,rfl,h⟩ := hm.weavable
    let «S» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot .. := .«mk» «V» «G»
        f h hm.inputs
    use S.deal, by
      rw [← Function.tab_reindex (Equiv.sigmaFiberEquiv.infer1 : Sigma S.Local ≃ S.V),
        Multiset.tab_sigma, Multiset.sum_tab]
      apply rfl.sum_congr
      intro «p» _
      change V Function.multisetTab _ map F Prod.mk W s₁.header x S.call «p» =
        Function.multisetTab fun v : S.Local «p» => S.f v
      simp
      apply congrArg
      funext
      rw [← S.head_call]
set_option exponentiation.threshold 6000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget := s₂.B <| 10^20
section
variable {s}
local notation "ΣK" "cap" => s.B (10^200)
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Fast («L» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s) (row : Codec «L».R) where
  dim : Nat.card «L».D ≤ s.B 1
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Nat.Test s.mesoWidth row.env.src s.loomBudget «L».test
  mark : Nat.Bit s.mesoWidth row.src s.loomBudget «L».mark
  label : s.inputCodec.Easy s.mesoWidth row.src s.loomBudget «L».label
  weight : row.src.Digits s.mesoWidth s.loomBudget «L».weight
  exp : row.src.Digits s.mesoWidth s.loomBudget «L».exp
  exp_small r : V «L».exp r natAbs ≤ J B s.loomBudget
  charge d : row.src.Digits s.mesoWidth s.loomBudget («L».charge · d)
  charge_small r d : X «L».charge r d natAbs ≤ Q s.loomBudget
local notation "ΣK" "receipt" => Codec.bool.prod F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s
local notation "ΣK" "names" => Nat.codecFin s.mesoNames
theorem _root_.Nat.Bit.ticket_easy {σ «S» b} {a : σ → s.pid × Bool} (hb : Nat.Bit s.mesoWidth «S»
    s.loomBudget b) (ha : s.inputCodec.Easy s.mesoWidth «S» s.loomBudget a) (v : FnZ Bool) (hv : Q i
        F V v i natAbs) : ΣK receipt |>.Emits s.mesoWidth «S» C u s.loomBudget <| names x F
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket w v b x a := by
  have key «p» : ΣK receipt |>.Easy s.mesoWidth «S» _ ν x fee «p» F a x :=
    Codec.Easy.prod Codec.idx.const.infer1 w ha.mono Nat.le_succ _
  have bound i : V v i natAbs ≤ Q u s.loomBudget := By.grind
  exact Codec.Emits.add (Codec.Easy.single F key Bool.true (ν i hb.map ν j v j |>.testBit i)
      By.tauto <| Nat.zero_lt_succ.infer1)
    <| Codec.Easy.single F key Bool.false (ν i hb.map ν j -v j |>.testBit i)
      (by
        grind) <| Nat.zero_lt_succ.infer1
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small («B» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁) where
  dim : Nat.card B.D ≤ s₁.B 1
  rows : Nat.card B.kit.R ≤ 2^ s₁.B 200
  charge r d : |B.kit.charge r d| ≤ 2^ s₁.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s₁.D
variable {«B» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.recordCodec :
    Codec B₁.Record := s₁.headerCodec.prod eK Codec.tiny
local notation "ΣK" "Q" => s₁.B (10^9)
local notation "ΣK" "R" => s₁.B (10^10)
local notation "ΣK" "Z" => s₁.B (10^12)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound (i : s₁.Pin) :=
    i.1.isLt.le_of_lt_succ
local notation "tail" => ΣK Q
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small.fast : B.Small →
    B.loom.Fast B.recordCodec := by
  intro h
  have tn : V Codec.tiny B.kit.R len ≤ s₁.B 200
  rw [Codec.len_tiny, Nat.clog_le_iff_le_pow By.decide]
  exact h.rows
  have st i d : (B.gate.slope d * s₁.shift i).natAbs ≤ s₁.D
  rw [Int.natAbs_mul, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift, Int.natAbs_neg]
  exact Nat.mul_le_mul (by
    apply Int.ofNat_le.mp
    simpa using h.slope d) i.pin_bound R Nat.one_mul.infer1
  have off i d : X B.offset i d natAbs ≤ C s₁.D := Int.natAbs_sub_le.infer2 R
    Nat.add_le_add Res st <| by
    apply Int.ofNat_le.mp
    simpa using h.limit d
  have ch t d : X B.kit.charge t d natAbs ≤ 2^ s₁.B 1
  apply Int.ofNat_le.mp
  simpa using h.charge ..
  have nar : V Codec.tiny B.kit.R len ≤ Max.max 4 s₁.mesoWidth := le_trans (by diag_bound s₁ [tn])
      Res
      le_max_right
  let := B.recordCodec.src
  have r : B.recordCodec.Easy s₁.mesoWidth this 0 id := Codec.easyId.infer1
  have mark := r.snd.gate nar B.marked K mono by rw [Nat.mul_zero]
  have anchor := mark.test.and F r.fst.fst.eq_const s₁.origin
  have shift := V Codec.easy_fin_iff.mp r.fst.snd.snd.fst cast.neg (tail) k by
    apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound.infer1 |>.trans
    diag_bound s₁
  have c z : Signals.Digits s₁.mesoWidth this 0 k z := Int.digitsConst.infer1
  have offset d : Signals.Digits s₁.mesoWidth this ΣK Z ν t B.offset t.1.2.2 d
  apply ((V c _ mul shift (tail) k by
    apply st .. |>.trans
    diag_bound s₁).sub eK c (tail) k by
    apply off .. |>.trans
    diag_bound s₁).mono
  diag_bound s₁
  have tile d := r.snd.gate_digits nar ν v B.kit.charge v d
  have : (Q tail ≤ Q s₁.loomBudget)
  diag_bound s₁
  have he r : V B.loom.exp r natAbs ≤ Q tail := Int.natAbs_add_le.infer2 R Nat.add_le_add (by
    grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift] : X B.bonus s₁.shift r natAbs ≤
        s₁.D) Res ch K trans by
      diag_bound s₁
  have hc r d : X B.loom.charge r d natAbs ≤ Q tail :=
  Int.natAbs_add_le.infer2 R Nat.add_le_add Res ch (by
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
    split
    tauto
    simp : (B.bonus B.offset ..).natAbs ≤ s₁.D+s₁.D) K trans by diag_bound s₁
  refine ⟨h.dim, s₁.fast_headerCodec.prod nar.fast_short K mono by diag_bound s₁ [tn], by
        have := B.recordCodec.env.easyId («w» := s₁.mesoWidth) («k» := 0)
        have ll i : Nat.Test s₁.mesoWidth B.recordCodec.env.src ΣK R ν x B.Linked _ F x.nbr
            i
        let hd := this.self.prod (d := Codec.port) <| Codec.idx.const i
        let := this.nbr i
        have gate «p» : Nat.Test s₁.mesoWidth B.recordCodec.env.src 1 _ :=
            V V hd.fst.snd.prod hd.snd prod F this.fst.snd.prod this.snd gate_test (by
            apply le_trans _ le_max_right.infer2
            simp only [Codec.len_prod,Codec.len_port,Codec.len_tiny] at tn ⊢
            diag_bound s₁ [tn]) «p» K mono by simp
        have outer i := (gate ν a B.Bridge a.1 a.2 i).and w V this.fst.fst.fst.eq (by
                intro j
                change s₁.L.Fin at j
                exact hd.fst.fst.fst j |>.map ν b if j =
                    i then !b else b ) and this.fst.fst.snd.snd.eq hd.fst.fst.snd.snd
        apply V V (gate ν a B.Internal a.1
            a.2).and F this.fst.fst.eq hd.fst.fst or F Nat.Test.ex outer mono
        rw [Nat.card_fin]
        diag_bound s₁ [s₁.header_len, s₁.pin_len, s₁.pid_len.le]
        let check a := X this.self.snd.gate_test nar (B.kit.terminal · = Option.some F s₁.early
            a) imp F X this.self.snd.gate nar B.kit.bit eq w this.self.fst V Finite.equivFin _ symm
                a
        apply V V Nat.Test.all check and F Nat.Test.all ll mono
        simp only [Nat.card_fin, Nat.mul_zero]
        diag_bound s₁ [s₁.header_len],
      mark.mono <| s₁.B_pos _,
      r.fst.fst.prod r.fst.snd.fst K mono Nat.zero_le _,
      r.snd.gate_digits nar B.kit.wt K mono by
        simp
        diag_bound s₁,
      Nat.Test.digitsIte anchor shift F c 0 |>.add F tile B.gate.τ (tail) he |>.mono
          <| by simp; diag_bound s₁,
      By.grind,
      ν d J,
      μ t d hc .. R this⟩
  apply (V tile d add (Nat.Test.digitsIte anchor F offset d F c 0 K congr by
   intro
   simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
   split <;> rfl) (tail) By.tauto).mono
  simp
  diag_bound s₁
abbrev _root_.PhaseA.p := 10^1300
abbrev _root_.PhaseA.z := OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^10
variable (s₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity_bound : s₁.arity ≤ s₁.B
    PhaseA.z := by diag_bound s₁ [s₁.header_len]
variable {s₁}
abbrev _root_.Nat.Slab.Comp (slab : s₁.arity.Slab) :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s₁ PhaseA.z 100 J S _ Unit slab
variable {slab : s₁.arity.Slab} (c : slab.Comp)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.bus : s₁.Bus := .«mk»
    c.D F c.kit () c.costGate
theorem _root_.CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  let mk «T» h := compress PhaseA.p PhaseA.z 100 le_rfl
  use «T»
  intro s hs «F» hf
  let receipt a hs₁ hv := (s.fast_invocCodec.mono (by diag_bound s)).slab (lab := s.ask) (by
    intro t
    change P Nat.Bit _ ν «u» s.ask ..
    rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
    simp_rw [s.ask_early]
    exact V Codec.easyId s.invocCodec fst _
    simp_rw [s.ask_cable]
    exact Codec.easyId s.invocCodec |>.snd.apply ..
    ) hf.digits k hf.bound ..
  obtain ⟨c⟩ := h s hs _ (k Nat.mul_pos s.L_pos s.n_pos R Nat.le_add_left.infer2) k hs₁.mono
      (by diag_bound s [s.arity_bound]) <| by diag_bound s
  have h := (.«mk» c.dim V c.tiny _ records V c.tiny _ charge c.slope c.limit : c.bus.Small).fast
  have hr := c.bus.regular c.bus.correct
  obtain ⟨sep⟩ := HasMeso.scheme s
  let «P» : c.bus.loom.CutParams :=
      mk sep c.bus.recordCodec.embedFin p h.row_fast.len_le.pow_le_pow_right by decide
  use P.soup, P.smallA hr h.dim, by
    let row := c.bus.recordCodec.prod P.sep.codec
    let dart := row.prod Codec.port
    let rowC := row.env.subtype P.good
    have : s.loomBudget ≤ s.B J G 10 200
    diag_bound s
    have self := (@Codec.easyId _ s.mesoWidth 0 rowC).val
    refine ⟨rowC, Nat.codecFin s.mesoNames,
        Codec.bool.prod F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s K sum
            Codec.tiny c.bus.loom.D K sum dart.prod dart, by
          have self := @Codec.easyId _ s.mesoWidth 0 row.env
          have emb {x} (h : c.bus.recordCodec.Easy s.mesoWidth row.env.src 0
              x) : Nat.codecFin s.mesoNames |>.Easy s.mesoWidth row.env.src 0 J w P.name x
          rw [Codec.easy_fin_iff]
          have := Codec.easy_fin_iff.mp F Codec.easy_encNat_iff.mpr h
          assumption
          let h' := h.row_fast.prod P.sep.fast
          apply V V (h'.prod F .pi k h'.prod Codec.fast_port).equiv Env.equiv subtype w (h.test.comp
              F Codec.easy_env_iff.mpr mk self.self.fst ν i self.nbr i |>.fst.fst.prod V self.nbr i
              snd).and P.sep.test_easy.comp (Codec.easy_env_iff.mpr mk F V emb
                  self.self.fst
                      prod self.self.snd ν i V V emb (self.nbr i).fst.fst prod (self.nbr i).fst.snd
                          prod
                  V self.nbr i snd : V Nat.codecFin s.mesoNames prod P.sep.codec |>.env.Easy
                      s.mesoWidth row.env.src 0
              ν e e.map ν «p» fee F P.name «p».1 «p».2) mono
          simp
          diag_bound s,
        J,
        J,
        P.sep.key_easy.comp self.self.snd K mono by
          simp
          diag_bound s,
        Bool.false.bitConst,
        h.weight.comp self.self.fst K mono by simpa,
        ν r h.exp_small _ R this.pow_le_pow_right By.decide,
        h.exp.comp self.self.fst K mono by simpa,
        J,
        J⟩
    apply Codec.fast_fin.infer1 |>.mono
    diag_bound s [show Nat.clog 2 s.mesoNames ≤ s.loomBudget by
            simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames,
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget]]
    have d := h.row_fast.prod P.sep.fast |>.prod Codec.fast_port
    have : V Codec.tiny c.bus.loom.D len ≤ s.B 1
    rw [Codec.len_tiny, Nat.clog_le_iff_le_pow By.decide]
    exact h.dim.trans Nat.lt_two_pow_self.le
    apply V V Codec.fast_bool.prod F V Codec.fast_word _ prod Codec.fast_bool sum w V
        LE.le.fast_short w this.trans
        (show s.B 1 ≤ s.mesoWidth by diag_bound s).trans le_max_right.infer2 sum d.prod d mono
    rw [Nat.card_fin]
    diag_bound s [this]
    let := Fintype.ofFinite c.bus.loom.D
    apply V (Nat.Bit.ticket_easy F V h.mark.comp self.self.fst mono By.simp F V h.label.comp
        self.self.fst mono By.simp (μ · 1) <| By.decide).sumElim w (Codec.Emits.dense (ν d h.charge
            d |>.comp
        self.self.fst |>.mono By.simp) (μ r d h.charge_small ..) <| by
         rw [Nat.card_eq_fintype_card.symm]
         diag_bound s
          [h.dim]).sumElim le_rfl.emits_socketCharge (ν i V self.self.prod F Codec.idx.const i
              prod F
              self.nbr i K mono by decide) mono
    diag_bound s
    apply V (Nat.Bit.ticket_easy Bool.true.bitConst Codec.easyId.infer1 ν <| By.decide).inl _ mono
    diag_bound s
  intro x
  have v : P.soup.val x = c.bus.loom.val x
  apply Eq.trans _ F finsum_comp_equiv G Equiv.ofBijective _ (by
    rw [Function.bijective_iff_existsUnique]
    intro mk m hm
    obtain ⟨«W»,_,g,H,rfl,h⟩ := P hr hm
    let receipt r hb mk hv receipt _ _ hu := P.lift_neat h hm.toChecks
    use .«mk» _ hv,Subtype.ext hb,μ m' hm' Subtype.ext <| hu _ m'.property <| congrArg Subtype.val
        hm': Function.Bijective P.flatten)
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.flatten,
      Equiv.ofBijective_apply, Multiset.map_map]
  rfl
  have tot : ∑ _ : s.pid, s.arity ≤ s.N * s.B PhaseA.z
  simp
  exact s.arity_bound.mul_le_mul_left _
  let «B» := c.bus
  have ex (t : B.Deal x) : (B.records t |>.map B.loom.exp).sum = B.exponent t
  simp [Multiset.sum_map_add, B.sum_bonus,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.exponent, CostGate.exponent, ←
      B.sum_cost, Pi.multiset_sum_apply, Multiset.map_map]
  have ev : B.loom.val x = S c B.gate.bundleValue B.kit G s.query x c F s.shift c.1
  have auxLemma (t : B.Deal x) : B.loom.Valid x F B.records t ↔ B.Accepted t
  have auxLemma : B.Accepted t ↔ Q d V V B.records t map B.loom.charge sum d ≤ 0
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted, CostGate.Accept,
      Multiset.sum_map_add, B.sum_bonus, B.sum_cost,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset, ← add_sub_assoc, sub_nonpos]
  use ν hv auxLemma.mpr hv.charges
  intro ha
  let receipt size lo hi := c.bounds _ tot _ _ F s.shift_nonpos t.1.1 t.2 ha
  obtain ⟨«V»,_,f,«G»,hf,hg⟩ := B.correct.neat ..
  exact receipt ⟨B.marks t ν r (r.1,r.2.1), auxLemma ha,
    by simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records] using size.trans (by
        diag_bound s : _ ≤ s.loomCap), lo.trans_eq V ex t symm,
            ex t R hi⟩ «V» receipt _ f receipt «G» hf hg.woven
  let g (t : {t // B.Accepted t}) : B.loom.Config x := mk _ auxLemma _ |>.mpr t.2
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val, ← finsum_comp_equiv G
      Equiv.ofBijective _ (by
    constructor
    rintro ⟨t,ht⟩ ⟨t',ht'⟩ e
    apply Subtype.ext
    have : B.records t = B.records t' := congrArg Subtype.val e
    have read «u» «p» : (B.records «u» |>.filter ν r r.1.1 = «p»).map Prod.snd = V «u».2 «p» rows
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum,
        Finset.sum_eq_single_of_mem «p» Finset.mem_univ.infer1] <;> simp
        +contextual [Multiset.filter_map, Function.comp_def,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]
    have he «p» : V t.2 «p» rows = V t'.2 «p» rows
    rw [← read, ← read, this]
    have : t.1 = t'.1
    apply s.query_inj x
    funext «p»
    have h₁ := t.2 «p» |>.valid
    have := t'.2 «p» |>.valid
    rw [← he] at this
    exact X h₁.bal.existsUnique_valid h₁.roots.le (by
      intro h0
      simpa [h0, Nat.Knit.roots] using h₁.roots) unique h₁ this
    cases t
    cases t'
    cases this
    exact congrArg Sigma.mk.infer1 <| funext J w Nat.Knit.Cfg.ext he
    intro mk m hm
    obtain ⟨t,rfl⟩ := P B.correct.extract hm
    exact .intro ⟨t, auxLemma _ hm⟩ rfl : Function.Bijective g),
      finsum_eq_sum_of_fintype]
  refine Eq.trans X w Finset.sum_subtype Finset.univ.filter B.Accepted By.simp J w B.loom.term
      B.records symm ?_
  rw [Finset.sum_filter,Fintype.sum_sigma]
  congr with c
  apply Finset.sum_congr
  ext
  simp
  intro t _
  simp_rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term, ex,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records, ←
      Multiset.coe_mapAddMonoidHom, map_sum, Multiset.coe_mapAddMonoidHom]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl
  rw [(by
    rw [Fintype.sum_prod_type]
    simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts,
        finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query, hv, s.ask_inj.eq_iff,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl : F.val x = S b 2 ^ s.shift b.1 * T (∏ «p», a.value W s.query x b «p» :) ℝ), v, ev,
    show 1/4 = Nat.diagonalErr 2 by norm_num [Nat.diagonalErr]]
  apply Real.Near.sum_budget («k» :=
      s.N * s.B PhaseA.z) Local a c.near _ tot _ _ F s.shift_nonpos a.1
  have := Fintype.card_le_of_injective.infer1 F s.query_inj Bool.false
  simp only [Fintype.card_fun, Fintype.card_fin, pow_mul.infer3.symm, mul_comm s.arity] at this
  exact this.trans G Nat.pow_le_pow_right By.decide eK s.arity_bound.mul_le_mul_left
  diag_bound s
end
section
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
variable {Key Row Job : Type*}
def _root_.Function.jobsFiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s «k» := s.filter (tag · = «k»)
  map_zero' := by ext
                  simp
  map_add' := by intros
                 ext
                 simp
variable {A}
section
def _root_.Function.jobsTotal [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := s.map f |>.sum
  map_zero' := By.simp
  map_add' := By.simp
theorem _root_.Jobs.total_apply [AddCommMonoid A] (f : Row → A) s :
    f.jobsTotal s = V s.map f sum := rfl
def _root_.Function.Distinct (key : Job → Key) («p» : Finset Job) :=
  Function.Injective fun i : «p» => key i.val
variable (State : Job → Type*)
abbrev _root_.Function.jobsChoices («p» : Finset Job) := (j : «p») → State j.val
variable {State}
def _root_.Finset.jobsAggregate (emit : (j : Job) → State j → Multiset Row)
    «p» (c : Function.jobsChoices State «p») := S j emit j.val F c j
variable (key : Job → Key) (tag : Row → Key) (emit : Q j State j → Multiset Row)
structure _root_.Jobs.Faithful where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : R j s emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : X j Function.Injective emit
variable (h : Jobs.Faithful key tag emit) {key tag emit}
include h
theorem _root_.Jobs.Faithful.grouped «p» c «k» :
    tag.jobsFiber W Finset.jobsAggregate emit «p» c «k» = S j W F key j.val «k» w eK emit c j := by
  rw [Finset.jobsAggregate, map_sum, Finset.sum_apply]
  apply rfl.sum_congr
  intro j _
  split
  next e => exact Multiset.filter_eq_self.mpr μ r hr P h.tagged _ hr R e
  next e => exact Multiset.filter_eq_nil.mpr μ r hr P h.tagged _ hr ▸ e
theorem _root_.Jobs.Faithful.read {«p»} (hp : key.Distinct «p») c j :
    tag.jobsFiber G p.jobsAggregate emit c F key j.val = emit j.val F c j := by
  rw [h.grouped, Finset.sum_eq_single_of_mem j Finset.mem_univ.infer1, ite_eq_left rfl]
  exact cap ν hi ite_eq_right By.tauto
theorem _root_.Jobs.Faithful.tally [Finite Job] [Finite.Each State] {«R»} [AddCommMonoid «R»] (f :
    Multiset Row → «R») (valid : Multiset Row → Prop) (outer : Finset Job → Prop) (inner : («p» :
    Finset Job) → Function.jobsChoices .. → Prop) (localize : J Q m valid Q «k» tag.jobsFiber m «k»
    ≠ 0 → E j key j = «k» ∧ E s emit j s = tag.jobsFiber m «k») (distinct : J Q «p» outer
    key.Distinct «p») (test : J Q «p» key.Distinct Q c valid G p.jobsAggregate emit c ↔ outer «p» ∧
    inner «p» c) : ∑ᶠ m : {m // valid m}, f m.val = ∑ᶠ «p» : {«p» // outer «p»}, ∑ᶠ c : {c // inner
    p.val c}, f G p.val.jobsAggregate emit c.val := by
  have auxLemma' {«p»} hp c j :
    j ∈ «p» ↔ E s tag.jobsFiber W Finset.jobsAggregate emit «p» c F key j = emit j s
  use (mk _ h.read hp c mk j ·)
  intro mk s hs
  by_cases hk : ∃ i : «p», key i.val = key j
  let mk i hi := hk
  rw [← hi, h.read hp] at hs
  exact P P h.separates hs ▸ i.property
  simp [h.grouped, not_exists.mp hk] at hs
  exact absurd hs.symm <| h.ne j s
  let «C» («p» : {«p» // outer «p»}) := {c // inner p.val c}
  let pack (x : Σ «p», «C» «p») : {m // valid m} :=
    mk _ test _ G distinct _ x.1.property _ |>.mpr mk x.1.property x.2.property
  apply finsum_comp_equiv G Equiv.ofBijective pack (by
    constructor
    rintro ⟨«p»,c⟩ ⟨q,d⟩ e
    have e' := Subtype.mk.inj e
    have := distinct _ p.property
    have : «p» = q
    ext
    rw [auxLemma' this c.val, auxLemma' G distinct _ q.property d.val, e']
    subst q
    apply congrArg _
    refine Subtype.ext <| funext ν j h.inj j.val J
    rw [← h.read this, ← h.read this, e']
    intro mk m hm
    obtain ⟨«p»,this,c,rfl⟩ : E «p» key.Distinct «p» ∧ E c p.jobsAggregate emit c = m
    have auxLemma : Function.Injective tag.jobsFiber
    intro x y h
    ext r
    simpa [Function.jobsFiber] using congrArg F Multiset.count r w h.congrFun tag r
    let := Fintype.ofFinite Job
    let «p» := Finset.univ.filter ν j E s emit j s = tag.jobsFiber m F key j
    have hj (j : «p») := Finset.mem_filter.mp j.property |>.2
    choose c hc using hj
    have this:= names i j he Subtype.ext <| P h.separates F c i F c j <| by
       rw [hc,hc,show key i.val = _ from he]
    use «p», this, c, auxLemma J
    funext «k»
    by_cases hk : ∃ i : «p», key i.val = «k»
    obtain ⟨i,rfl⟩ := hk
    exact h.read this .. R hc i
    simp [h.grouped, not_exists.mp hk]
    symm
    by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := localize m hm «k» hm'
    apply hk
    use mk j by simp [«p»,hj']
    let mk o i := test «p» this c hm
    exact .intro ⟨.«mk» «p» o,c,i⟩ rfl) |>.symm.trans
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite <| State j
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
end
@[ext] structure _root_.Nat.Capsule (Key Packet : Type*) bound where
  key : Key
  index : Fin bound
  packets : Fin u index.val → Packet
variable {b} {I α : Type*} [Fintype I]
abbrev _root_.Nat.Capsule.length («C» : Nat.Capsule Key A b) := u C.index.val
abbrev _root_.Finset.capsuleVolume («p» : Finset <| Nat.Capsule Key A b) :=
    ∑ j : «p», j.val.length
instance [Finite Key] [Finite A] : Finite <| Nat.Capsule Key A b := by
  apply Finite.of_injective (β := Key × Σ i , Fin u i.val → A) ν «C» fee C.key G .«mk» C.index
      C.packets
  rintro ⟨⟩ ⟨⟩
  simp_all
local notation "S" => I → Option α
theorem _root_.Recut.total_contents [AddCommMonoid A] (f : α → A) (v : S) :
    f.jobsTotal v.contents = S i V v i elim 0 f := by
  rw [Function.contents, map_sum]
  congr with i
  cases v i <;> simp [Jobs.total_apply]
theorem _root_.Recut.prod_contents [CommMonoid A] (f : α → A) (v : S) :
    V v.contents.map f prod = ∏ i, V v i elim 1 f := Recut.total_contents (A := Additive A) ..
variable [LinearOrder I] [LinearOrder F Option α] {v «w» : I → Option α} (hv : Monotone v) (hw :
    Monotone «w») (he : v.contents = «w».contents)
include hv hw he
theorem _root_.Monotone.contents_inj_aux i : «w» i ≤ v i := by
  have auxLemma {A} [AddCommGroup A] (f : Option α → A) : S i f F v i = S i f F «w» i
  let g x := f F Option.some x - f Option.none
  have («u» : S) : S i f F «u» i - ∑ _ : I, f Option.none = g.jobsTotal «u».contents
  rw [Recut.total_contents, Finset.sum_sub_distrib.infer2.symm]
  congr with i
  cases «u» i <;> simp [g]
  grind
  by_contra!
  let f x : ℤ := if v i < x then 1 else 0
  suffices S j f _ < S j f F «w» j by
    rw [auxLemma] at this
    omega
  apply Finset.sum_lt_sum _ receipt i Finset.mem_univ.infer1 by grind
  intro j
  have := le_total j i
  grind [Monotone]
def _root_.Monotone.contents_inj :=
  funext ν i le_antisymm W hw.contents_inj_aux hv he.symm i W hv.contents_inj_aux hw he i
omit hv hw he in
theorem _root_.Multiset.exists_contents_eq m : m.card ≤ Fintype.card I → ∃ v : S, Monotone v ∧
    Function.contents v = m := by
  intro h
  let mk v hv := m.exists_contents _ h
  let := Fintype.orderIsoFinOfCardEq I rfl |>.symm
  use v ∘ Tuple.sort v ∘ this.toEquiv, Tuple.monotone_sort v |>.comp this.monotone
  exact this.toEquiv.sum_comp _ R Trans.trans Equiv.sum_comp.infer2 hv
end
open Classical
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/
variable {«C» : Type} {n b}
def _root_.Function.sparseSummary (f : Fin n → «C» × Nat.Signed b) := S i Int.postAt J mk f i (f
    i).2.val
section
variable [LinearOrder «C»] (f : Fin n → «C» × Nat.Signed b)
def _root_.Function.Sorted := (Q i (f i).2.val ≠ 0) ∧ StrictMono J T f
variable (hf : f.Sorted) {f}
include hf
theorem _root_.Function.Sorted.read i : f.sparseSummary w f i = (f i).2.val := by
  simp [Function.sparseSummary, Diagonal.postAt_apply, hf.2.injective.eq_iff]
def _root_.Function.Sorted.index q (hq : f.sparseSummary = q) : n.Fin ≃o {a // q a ≠ 0} := by
  let g i : {a // q a ≠ 0}
  use f i |>.1
  rw [← hq, hf.read]
  exact hf.1 i
  have : StrictMono g := J P h hf.2 h
  apply this.orderIsoOfSurjective
  intro a
  by_contra hn
  apply a.property
  rw [← hq.congrFun]
  simp only [Function.sparseSummary, Finset.sum_apply]
  exact Finset.sum_eq_zero Local i ite_eq_right ν e hn mk i Subtype.ext e.symm
end
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutWidth := s.B 1000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutFuel := s.B <| 10^200
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter extends s.Soup where
  small : toSoup.SmallA
  data : toSoup.FastData s.recutWidth s.recutFuel
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutBlock := s.B <| 10^950
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.packetLimit := s.B <| 10^960
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.amountFuel := s.B <| 10^220
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutQuota := 3 * M s.N F s.B C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' := s.packetLimit.Fin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index'.recutSlots {s} (n :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' s) := Fin u n.val
abbrev _root_.Recut.Extra := Option Bool
def _root_.Int.recutExtra (c e ne : ℤ) : FnZ Recut.Extra
  | Option.none => c
  | Bool.true => e
  | Bool.false => ne
theorem _root_.LE.le.emits_extra {D} {f : FnZ «C»} «u»: u.natAbs ≤ Q b → D.Digits n
    b f → (Q a V f a natAbs ≤ Q b) → Codec.bool.option.Emits n D M B b 2 B b 3 ν a
    Int.recutExtra «u» F f a L F f a := by
  intro hu hf hb
  refine .dense J J J
  rintro (_|_|_)
  exact Int.digitsConst.infer1
  exact hf.neg _ hb
  exact hf.mono By.grind
  rintro a (_|_|_) <;> apply le_trans _ <| Nat.pow_le_pow_right (by
      decide) <| Nat.le_add_right.infer2 R Nat.le_mul_of_pos_right _ By.omega
  assumption
  rw [Int.recutExtra, Int.natAbs_neg]
  tauto
  tauto
  exact Nat.le_add_left.infer2 R Nat.le_mul_of_pos_left _ By.omega
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once {«C» : Type} (v : FnZ «C») («p»
    : s.pid) := W «p» F eK Function.const Bool.false v
variable (A₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s) {s}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public := A₁.Coord ⊕
    Recut.Extra
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow :
    A₁.Row → FnZ A₁.Public := ν r Sum.elim F A₁.charge r <| Int.recutExtra 1 F A₁.exp r <| - A₁.exp
        r
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold :
    FnB A₁.Public := Sum.elim A₁.threshold Bool.false
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum :=
    A₁.publicRow.jobsTotal
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq m :
    A₁.publicSum m =
    Sum.elim F A₁.charges m p G Int.recutExtra m.card F A₁.exponent m - A₁.exponent m := by
  change V m.map _ sum = _
  funext a
  rcases a with _ | _ | _ | _ <;>
    simp [Pi.multiset_sum_apply, Function.comp_def,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges, Int.recutExtra,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent]
set_option exponentiation.threshold 6000
variable (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets := Int.recutExtra
    J M A.cap 0 L s.D
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt : s.pid → Bool →
    FnZ A.Public := μ «p» b Sum.elim G A.extCharge «p» b G s.once A.offsets «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.hot : A.Public :=
    .inr Bool.true
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Admits (x : s.Input) (q :
    FnZ A.Public) := Q a q a + S «p» A.publicExt «p» F x «p» a ≤ V A.publicThreshold a toNat
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Packet := A.Public ×
    s.amountFuel.Signed
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Job :=
    s.packetLimit.Capsule A.Key A.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Profile := Finset A.Job
variable (j : A.Job)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary :=
    j.packets.sparseSummary
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.net («p» : A.Profile) := ∑ j
    : «p», A.summary j.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature «p» := A.net «p»
    A.hot
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Allowed x («p» :
    A.Profile) where
  distinct : Nat.Capsule.key.Distinct «p»
  volume : p.capsuleVolume ≤ s.recutQuota
  admits : A.Admits x <| A.net «p»
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicCodec : Codec
    A.Public := A.data.coord.sum Codec.bool.option
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packetCodec : Codec
    A.Packet := A.publicCodec.prod Nat.codecSigned.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Vec := s.recutBlock.Fin
    → Option A.Row
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Sorted :=
  letI := A.publicCodec.order
  j.packets.Sorted
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Ordered (v : A.Vec) :=
  letI := A.data.row.option.order
  Monotone v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pure «k» (v : A.Vec) :=
    J Local r v.contents A.key r = «k»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pass v := A.Sorted j ∧
  A.Ordered v ∧ A.Pure j.key v ∧ A.publicSum v.contents = A.summary j
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.State := {v // A.Pass
    j v}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit (v : A.State j) :=
    v.val.contents
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sorted_load {j} :
    A.Sorted j → Function.diagonalLoad F A.summary j = j.length := ν h letI := A.publicCodec.order
  V Nat.card_congr (h.index _ rfl).symm.toEquiv trans Nat.card_fin.infer1
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit_ne v : A.emit j v
    = 0 → False := by
  intro e
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit at e
  have := A.sorted_load v.property.1
  rw [← v.property.2.2.2,e, map_zero, Diagonal.load_zero] at this
  tauto
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.faithful :
    Jobs.Faithful Nat.Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v «w» e := by
    let mk r hr := Multiset.exists_mem_of_ne_zero <| A.emit_ne i v
    have hi := v.property.1
    have hj := w.property.1
    have := v.property.2.2.1 _ hr K symm.trans w.property.2.2.1 _ <| by rwa [e] at hr
    have he : A.summary i = A.summary j
    rw [← v.property.2.2.2, ← w.property.2.2.2]
    tauto
    have := Fin.ext <| Nat.succ.inj (by rw [← A.sorted_load hi, he, A.sorted_load hj] :
        i.length =
      j.length)
    rcases i
    cases this
    cases this
    let := A.publicCodec.order
    apply congrArg
    funext l
    unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary at he
    have := congrArg (· l |>.val) (Subsingleton.elim.infer2 : hi.index _ he = hj.index _ rfl)
    refine Prod.ext this <| Subtype.ext J
    rw [← hi.read, ← hj.read, he]
    tauto
  inj j v «w» e :=
    letI := A.data.row.option.order
    Subtype.ext G v.property.2.1.contents_inj w.property.2.1 e
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.factor := ∑ᶠ v ,
    A.weights G A.emit j v
variable (s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape := s.B <| 10^230
def _root_.Recut.recutIndex := OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak - names
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutVolume := s.N * s.B
    Recut.recutIndex
variable (n₁ : s.Index') {s}
def _root_.Fin.recutTerminals := u n₁.val * s.recutTape
theorem _root_.Recut.terminals_pos : OVal n₁.recutTerminals := Nat.mul_pos Nat.succ_pos.infer1 eK
    s.B_pos
abbrev _root_.Fin.Terminals := n₁.recutTerminals.Fin
def _root_.Fin.recutTerminal : n₁.recutSlots × s.recutTape.Fin ≃ n₁.Terminals := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_terminals {x «p»} :
    A.Allowed x «p» → ∑ j : «p», j.val.index.recutTerminals ≤ s.recutVolume := by
  intro h
  simp only [Fin.recutTerminals, Finset.sum_mul.infer3.symm]
  change p.capsuleVolume * s.recutTape ≤ _
  diag_bound s [h.volume]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.public_fast :
    A.publicCodec.Fast s.recutWidth p s.B 10^210 := by
  apply A.data.coord_fast.sum Codec.fast_bool.option |>.mono
  diag_bound s
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packet_fast :
    A.packetCodec.Fast s.recutWidth p s.B 10^225 := by
  apply V A.public_fast.prod Codec.fast_signed.infer1 mono
  diag_bound s
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.word «k» «p» :=
  let := A.data.key.prod A.packetCodec
  this.patch F this.intoFin (by
    apply A.data.key_fast.prod A.packet_fast |>.mono
    diag_bound s : A.data.key.prod A.packetCodec |>.Fast F
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutWidth s <|
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape s).len_le («k», «p»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits t :=
  let := Fin.recutTerminal.infer1 |>.symm t
  A.word j.key F j.packets this.1 this.2
