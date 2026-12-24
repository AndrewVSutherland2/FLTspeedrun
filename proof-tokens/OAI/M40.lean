import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

/-! ## Testing images -/

variable {σ α β «w» «k»} {c : Codec α} {d : Codec β} {f «p» q}
theorem _root_.Function.from_input (c : Codec α) (g : σ → α) : c.Easy «w» F c.ofFn g «k» g :=
  (Nat.Bit.input mk · rfl)

section
variable (h : c.Easy «w» F d.ofFn f q _root_.id)
include h
/-- Decoding only needs to be correct on image points. -/
lemma _root_.Codec.Easy.decoder :
    E g V Codec.word _ Easy «w» d.src q g ∧ Q x g F f x = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using J V h extend
  use μ y i t i y, ht, by grind

lemma _root_.Codec.Easy.injective : f.Injective := by
  obtain ⟨g, -, hg⟩ := h.decoder
  intro _ _ e
  apply c.inj
  grind

end
/-- The forward map need not land in a fast codec (the input promised a valid target
point). The backward task asks to recover the source given the signals `d.ofFn f`. -/
theorem _root_.Codec.Fast.test_image_exists (hc : c.Fast «w» «k») (hf : d.Easy «w» c.src «p» f)
    (hb :
    c.Easy «w» F d.ofFn f q id) {«R» r}: «w».Test c.src r «R» →
    «w».Test d.src B M c.len q B B B «k» r M d.len B «p» 2 2 ν y E x f x = y ∧ «R» x :=
  by
  intro hr
  let receipt g hg hgf := hb.decoder
  let «T» := d.src ∪ V Codec.word _ ofFn g
  have : Codec.word _ |>.Easy «w» «T» 0 g := ν i Nat.Makes.more F P Function.from_input i
      Set.subset_union_right
  choose out ho he using J V hf extend_src
  apply Nat.Makes.range hg |>.keep.trans
  apply hc.test_exists hr |>.rewire («u» := g) this |>.and (by
    exact Nat.Test.all ν i
        (by simpa using ho i |>.comp (c := Codec.word c.idx) (y := g) this : ).eq (l := 0) <|
        Nat.Makes.more (d.easyId i)
      Set.subset_union_left : Nat.Test «w» «T» M d.len B «p» 2 ν y Q i out .. = d.val y i) |>.congr
        .. |>.mono
  omega
  intro
  constructor
  intro mk ⟨x, hx, h⟩ h'
  use x, d.inj <| by grind
  grind

/-! ### Wiring into a larger word -/

variable {I : Type}
/-- Zero-padded wiring. -/
def _root_.Codec.patch (c : Codec α) (e : c.idx ↪ I) x   :=
  Function.extend e F c.val x Bool.false

variable (e : c.idx ↪ I)
theorem _root_.Function.Embedding.patch_apply x i : c.patch e x F e i = c.val x i :=
  e.injective.extend_apply ..

theorem _root_.Eq.patch_injective : Function.Injective <| c.patch e :=
  J P h c.inj F funext ν i by rw [← e.patch_apply, h, Function.Embedding.patch_apply]

section
variable (c)
def _root_.Codec.intoFin {n } (h : c.len ≤ n)  :=
  Finite.equivFin c.idx K toEmbedding.trans Fin.castLEEmb h

-- 30

end
theorem _root_.Codec.Easy.patch [Finite I] {«S» : Signals σ} {x} (h : c.Easy «w» «S» «k» x) (e :
    c.idx ↪ I) :
    Codec.word _ |>.Easy «w» «S» «k» (c.patch e <| x ·) := by
  intro j
  by_cases hj : j ∈ Set.range e
  obtain ⟨i, rfl⟩ := hj
  exact h i |>.congr k Function.Embedding.patch_apply .. |>.symm
  exact Bool.false.bitConst.congr k Function.extend_apply' _ J k Bool.false _ hj |>.symm

/-! ## Pairwise projections -/

/-!
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/

/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

abbrev _root_.Nat.jointPairsScript «k» q := Fin «k» → Fin q → Bool

theorem _root_.LE.le.helpers {«S» D q} (hq : Max.max 4 «w» ≤ q) (h : «w».Makes «S» «k» D) (I :
    Type) :
    ∃ H : σ → Nat.jointPairsScript ..,
      ∀ «E» : I → Set σ, (Q i Q j «E» i ∩ «E» j |>.Nonempty) →
      Q x (J Local b «S».diagonalAvailable E i J Local t F «E» i b t = b x) →
      ∀ y : «k».jointPairsScript q, (Q l E i J Local t F «E» i H t l = y l) →
        H x = y ∧ J Local b D E i J Local t F «E» i b t = b x := by
  induction h
  rename_i h
  use Bool.false, fun «E» hE x hx y hy => ⟨funext ν l J, by tauto⟩
  let mk i hi := hy l
  let receipt t ht _ := hE i i
  tauto
  rename_i hn A hA f _ ih
  let mk H hH := ih
  let := V Codec.word _ patch w Fin.castLEEmb hn.trans hq
  use ν x Fin.cons F this J F A x <| H x
  intro «E» hE x hx y hy
  let mk j hj := hy 0
  have ha t ht   := by
    funext a
    let mk i hb := hx _ <| hA a
    obtain ⟨«u», hu, hui⟩ := hE ..
    exact Eq.patch_injective _ F X hj t ht trans X hj «u» hu symm a R hb «u» hui
  rw [available_insert] at hH
  let mk he h := hH «E» hE x
    (by
      rintro _ (rfl|hb)
      tauto
      tauto)
    _ ν l hy l.succ
  refine mk J h
  simp  [(by
    let receipt t ht _ := hE j j
    exact congrArg this G ha t ht |>.symm.trans G hj t ht : this J F A x = y 0), he]
  exact Fin.cons_self_tail y

variable (c : Codec σ)
/-- Augment the input columns (bits, viewed as repeated words) with helper columns. -/
def _root_.Codec.jointPairsView : σ →
    «k».jointPairsScript q → c.idx ⊕ Fin «k» → FnB q.Fin :=
  ν x Sum.elim Local i c.val x i

/-! ### Short-address challenges -/

abbrev _root_.Nat.jointPairsScriptCodec «k» q : Codec <| Nat.jointPairsScript «k» q :=
    Function.Each.codecPi k Codec.word _

def _root_.Codec.jointPairsCount «k» := Nat.card <|
    (c.idx ⊕ «k».Fin) × (c.idx ⊕ Fin «k»)

def _root_.Codec.jointPairsWidth «k» q := Nat.clog 2
    F c.jointPairsCount «k» + B q q

def _root_.Codec.jointPairsPair «k» : Fin F
    c.jointPairsCount «k» ≃ (c.idx ⊕ «k».Fin) × (c.idx ⊕ «k».Fin) :=
  Finite.equivFin _ |>.symm

abbrev _root_.JointPairs.queryCodec «k» q :=
  V Nat.codecFin F c.jointPairsCount «k» prod F V Codec.word q.Fin prod w Codec.word Fin q

variable {c}
/-- The tests: one short-address request per pair of columns. -/
def _root_.LE.le.jointPairsRequest {n} (hn : c.jointPairsWidth «k» q ≤ n) x y
    i  :=
  JointPairs.queryCodec .. |>.patch w (JointPairs.queryCodec ..).intoFin ((by
    have e m : V Nat.codecFin m len = Nat.clog .. := Nat.card_fin _
    simp [ e, Codec.jointPairsWidth] : (JointPairs.queryCodec c «k» q).len = Codec.jointPairsWidth
        ..)).le.trans hn (i, c.jointPairsView x y (c.jointPairsPair «k» i).1, c.jointPairsView x y
        (c.jointPairsPair «k» i).2)
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
A grid can use the very same helper columns as the short-address challenge.
Both directions carry copies of one transcript. The diagonal cells equate
the two copies, and each other cell tests a two-column projection.
-/

open  Classical
structure _root_.Function.RealizationLoom {α : Type} {b } (lab : α → Fin b → Bool) (wt : α → ℤ) n m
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
  onto : Q «u» Q v (Q i Q j ok i j F «u» i <| v j) → E a row a = «u» ∧ col a = v
  score_col : Q a Q j score G col a j = wt a
  bit_col : Q a Q j bit G col a F le.castLE j = lab a j
attribute [instance] Function.RealizationLoom.finite

/-! ## Realizing the pairwise checks on a rectangular grid  -/

section
variable {n m b}
abbrev _root_.Nat.loomGridV n m := Fin u n × Fin u m

/-- Horizontal and vertical edges. -/
def _root_.LoomGrid.turn : Dart F n.loomGridV m → Dart G Nat.loomGridV n m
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

/-! ### Disk calculation by sweeping rows  -/

def _root_.LE.le.loomGridStart : b ≤ u m → b.Fin → Nat.loomGridV n m := μ hb «k» fee 0 F hb.castLE
    «k»

def _root_.Nat.loomGridV.loomGridTerminal b (v : Nat.loomGridV n m) : Option <| Fin b :=
  if h : v.1 = 0 ∧ v.2.val < b then Option.some mk v.2 h.2 else Option.none
theorem _root_.LE.le.terminal_iff hb (v : Nat.loomGridV n m) «k» :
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
    simpa using Nat.loomGridGrid .. |>.reach_flip fee fee 0 j.castSucc 1
    rename_i i ih
    apply ih.trans
    simpa using Nat.loomGridGrid .. |>.reach_flip fee fee i.castSucc j 2
    exact μ ij iq' h .. |>.symm.trans Res h
  each «k» := by simp [hb.terminal_iff]
  stub := by
    rintro ⟨⟩ h
    simp_all [Nat.loomGridV.loomGridTerminal]
  disk_of r hr := by
    rw [funext ν «k» Res hb.terminal_iff F hr «k»]
    have sweep {m} («u» r d l : Fin _ → Map.Plane) : (Q j «u» j + r j + d j + l j = 0) → (∀ j :
      m.Fin, l j.succ = - r j.castSucc) → r F Fin.last m = 0 → (List.ofFn «u» ++
      V List.ofFn d reverse).sum + l 0 = 0 ∧
      S j List.mapArea [«u» j,r j,d j,l j] = List.mapArea (List.ofFn «u» ++ V List.ofFn d reverse)
    have aux «u» r d l closed  «X» (h : X.sum = r) :
      («u» :: «X» ++ [d]).sum + l = 0 ∧
      List.mapArea [«u»,r,d,l] + «X».mapArea = List.mapArea («u» :: «X» ++ [d])
    constructor
    simpa [h, ← add_assoc]
    simp [Map.area_cons, Map.area_append, h, closed.eq_neg_of_add_eq_zero_right, Map.Plane.wedge]
    ring
    intro closed adjacent right
    induction m
    simpa  using P P aux F closed 0 [] right.symm
    rename_i ih
    let mk hs ha := P P ih
      (closed ·.succ) (by tauto) right
    rw [adjacent, add_neg_eq_zero] at hs
    rw [Fin.sum_univ_succ, ha]
    simpa using P P aux F closed 0 _ hs
    intro «u» hu
    let A i «p» := List.mapArea F List.ofFn ν j «u» fee fee i j «p»
    have hrow i : S j «u».vertexArea fee i j = A .. - A ..
    obtain ⟨hs,ha⟩ := P P sweep (ν j by simpa [Fin.sum_univ_four] using hu.sum fee i j) (ν j by
        simpa using hu.neg fee fee i j.castSucc 1 <| by simp) <| hu.zero fee fee i m.last 1 (by
            simp) <| by simp
    rw [hu.zero _ (by simp) <| by simp, add_zero, List.sum_append] at hs
    simp [-List.ofFn_succ,Map.area_append,hs.eq_neg_of_add_eq_zero_left] at ha
    rwa [sub_eq_add_neg]
    have hstep (i : n.Fin) : A i.succ 0 = A i.castSucc 2
    unfold A
    symm
    rw [← Map.area_map_neg _, List.map_ofFn]
    congr 2
    funext j
    symm
    simpa using hu.neg fee fee i.castSucc j 2 <| by simp
    have pref {b t} f (hb : b ≤ t) (h : Q j b ≤ j.val → f j = 0) :
      List.mapArea F List.ofFn f = List.mapArea F List.ofFn (f <| Fin.castLE hb ·)
    obtain ⟨«k»,rfl⟩ := hb.exists_eq_add_of_le
    simp [List.ofFn_add, h,Map.area_append]
    rw [Map.totalArea_eq, Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc _, (by
      unfold A
      rw [pref _ eK Nat.zero_le Local j hu.zero _ (by simp) <| by simp]
      simp : A _ 2 = 0)]
    simp [hstep]
    apply pref ..
    intro j hj
    apply P hu.zero <| by simp
    simp [LE.le.loomGridStart]
    grind

/-! ### Installing a loom  -/

variable {α} {lab : α → Fin b → Bool} {wt}
  (L : lab.RealizationLoom wt n m)

abbrev _root_.Function.RealizationLoom.loomGridState (v : Nat.loomGridV ..) := {q : L.Word × L.Word
    // L.ok v.1 v.2 q.1 q.2}
def _root_.LoomGrid.name {«X» : Type} [Finite «X»]  :=
  Finite.equivFin «X» |>.toEmbedding.trans Fin.valEmbedding

/-- Carry column word on vertical edges, row word on horizontal edges. -/
def _root_.Function.RealizationLoom.loomGridLabel {v } (s :
    L.loomGridState v) («p» : Port)  :=
  if «p» = 0 ∨ «p» = 2 then LoomGrid.name s.val.2 else LoomGrid.name s.val.1
def _root_.Function.RealizationLoom.loomGridRule : n.loomGridV m → LocalRule :=
    ν v ⟨L.loomGridState v,
    μ s «p» (L.loomGridLabel s «p», L.loomGridLabel s «p»),
    ν s if v = fee 0 0 then L.score s.val.2 else 1⟩

def _root_.Function.RealizationLoom.loomGridSlab : b.Slab :=
    ⟨_,
    _,
    _,
    L.le.loomGridPanel,
    L.loomGridRule,
    μ _ s L.bit s.val.2⟩

def _root_.Function.RealizationLoom.loomGridRun : α → Q v
    L.loomGridState v := μ a v mk fee Res L.row Res L.col L.valid a ..
def _root_.Function.RealizationLoom.loomGridValid («u» : Q v Function.RealizationLoom.loomGridState
    ..)  := Nat.loomGridGrid .. |>.Match F
    L.loomGridRule.messages «u»

theorem _root_.Function.RealizationLoom.loomGridSmall {«w» }
    (h : Nat.card L.Word ≤ J B «w») : L.loomGridSlab.Small M u n u m <| «w»+«w» where
  size := by
    change Nat.card Res Nat.loomGridV ≤ _
    simp
  small (v : Nat.loomGridV ..) := by
    have hl (s : Function.RealizationLoom.loomGridState ..) «p» :
        Function.RealizationLoom.loomGridLabel .. < J B  B «w»
        «w»
    unfold Function.RealizationLoom.loomGridLabel
    have lt x := Finite.equivFin _ x |>.isLt.trans_le F h.trans G Nat.pow_le_pow_right (by decide)
        F «w».le_add_right «w»
    split <;> exact lt _
    refine ⟨J, hl, hl, J⟩
    apply V Subtype.val_injective.card_le_card_of_injective _ trans
    rw [Nat.card_prod, pow_add]
    nlinarith
    intro s
    change |if v = 00 then L.score s.val.2 else 1| ≤ 1
    have := L.small s.val.2
    grind
end

/-- The slab for a fast weighted enumeration. Width tracks bit locality,
not total derivation size. -/
theorem _root_.Codec.Fast.slab {α } {c : Codec α} {«w» «k» b } (h : c.Fast «w» «k»)
    {lab } (hl : Codec.word _ |>.Easy «w» c.src «k» lab)
    {wt}: c.src.Digits «w» «k» wt → (Q a |wt a| ≤ 1) → ∃ s: Nat.Slab b,s.Small
        J G B B b «k» 6 4 B M 2 «w» 16 ∧
      Q x s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  intro hw hs
  let m := u B 2 b*u «k»
  have hb : b ≤ u m
  unfold m
  nlinarith
  have hm : «k» + B 2 b*«k» ≤ u m
  unfold m
  nlinarith
  have auxLemma : ∃ L : lab.RealizationLoom wt m m, Nat.card L.Word ≤ J B B G Max.max 4 «w» 4
  let e := c.intoFin <| show c.len ≤ u m by have := h.len_le; omega
  let f := hb.castLEEmb
  let z a : Nat.Signed 0 := mk F wt a by grind
  let out a  := Sum.elim w V Nat.codecSigned 0 val z a <| lab a
  have bits i : «w».Bit c.src «k» J F out i
  rcases i with i|i
  tauto
  tauto
  let receipt D hD sub := V Nat.Makes.range bits extend c.coords_pull_val.symm.subset
  obtain ⟨H,force⟩ := le_rfl.helpers F V h.test.bit.union hD mono (by simpa   : «k» +
    Nat.card (Fin 2 ⊕ Fin b)*«k» ≤ u m) _
  let r a i  := (H F c.val a i, c.patch e a i, Codec.word _ |>.patch f F lab a i, z a)
  have input a i : (r ..).2.1 = c.val a i := Function.Embedding.patch_apply ..
  use ⟨hb,
      _,
      fun i j «u» v => E a r a i = «u» ∧ r a j = v,
      ν v v.2.2.1,
      _,
      ν v v.2.2.2.property,
      r,
      r,
      names a b he c.inj <| funext ν i by rw [← input, he, input],
      by tauto,
      J,
      cap rfl,
      cap Function.Embedding.patch_apply ..⟩, by
        have h : Nat.card F Nat.Signed 0 ≤ 4
        apply Nat.card_le_card_of_injective _ V Nat.codecSigned 0 inj |>.trans
        change Nat.card (Fin 2 → Bool) ≤ 4
        simp
        simp [Nat.card_prod,Nat.card_fun,pow_add]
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
    exact input .. |>.symm.trans <| by tauto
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
  use t, ht', he.congrFun t |>.symm.trans <| hl _ ht R congrArg d ha.symm R he.congrFun a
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
  simp [r, Codec.patch, P Function.extend_apply' _ hj]
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  obtain ⟨t,ht,hout⟩ := agrees _ <| .inr i
  exact ht ▸ (Function.Embedding.patch_apply .. R hout.symm.trans (Function.Embedding.patch_apply
      (c := Codec.word _) ..).symm)
  let receipt t ht _ := huv j j
  simp [← ht, r,Codec.patch]
  erw [P Function.extend_apply' _ hj, P Function.extend_apply' _ hj]
  apply Nat.codecSigned 0 |>.inj
  funext i
  let receipt t ht hout := agrees j <| .inl i
  exact ht ▸ hout.symm
  let mk L hL := auxLemma
  refine receipt _ G V L.loomGridSmall hL mono J (by omega) J
  rw [← sq, show 4 = 2*2 from rfl, pow_mul]
  apply Nat.pow_le_pow_left
  grind
  intro x
  have aux (f : FnZ _) (hz : ∀ x ∉ Set.range L.loomGridRun, f x =
      0) : ∑ᶠ x, f x = ∑ᶠ y, f F L.loomGridRun y
  rw [← finsum_mem_range (g := L.loomGridRun) names a b h L.inj F funext ν i congrArg (·.val.1) F
      h.congrFun fee i 0]
  congr with x
  by_cases h : x ∈ Set.range L.loomGridRun <;> simp [h,hz]
  unfold Nat.Slab.value
  refine aux _ (μ «u» hu ite_eq_right ν h hu J) R finsum_congr J
  have h : L.loomGridValid «u» := h.1
  let x i := V «u» fee i 0 val |>.1
  let y j := V «u» fee 0 j val |>.2
  have hx i j : («u» (i,j)).val.1 = x i
  induction j using Fin.induction
  rfl
  rename_i t ih
  have := h fee fee i t.castSucc 1
  simp [LoomGrid.turn] at this
  exact Eq.trans F LoomGrid.name.injective G congrArg Prod.fst this ih
  have hy i j : («u» (i,j)).val.2 = y j
  induction i using Fin.induction
  rfl
  rename_i t ih
  have := h fee fee t.castSucc j 2
  simp [LoomGrid.turn] at this
  exact Eq.trans F LoomGrid.name.injective G congrArg Prod.fst this ih
  obtain ⟨a,hx',hy'⟩ := L.onto x y <| by
    intro i j
    exact hx .. ▸ hy .. ▸ V «u» fee i j property
  use a, funext <| fun fee i j => Subtype.ext <| Prod.ext (hx'.congrFun i R hx .. |>.symm) <|
      hy'.congrFun j R hy .. |>.symm
  intro a
  simp  [show L.loomGridSlab.G.Match eK L.loomGridSlab.rule.messages from (by
      intro mk ⟨i, j⟩ «p»
      fin_cases «p»
      cases i using Fin.cases <;> rfl
      cases j using Fin.lastCases <;> simp [LoomGrid.turn] <;> rfl
      cases i using Fin.lastCases <;> simp [LoomGrid.turn] <;> rfl
      cases j using Fin.cases <;> rfl : Function.RealizationLoom.loomGridValid L <|
          Function.RealizationLoom.loomGridRun L a), true_and]
  change @ite ℤ (Q v Q «k» Nat.loomGridV.loomGridTerminal b v = Option.some «k» → L.bit _ = x «k»)
      eK Classical.propDecidable (∏ᶠ v , if v = fee 0 0 then L.score _ else 1) 0 = _
  rw [P finprod_eq_single μ _ hv hv.ite_eq_right]
  simp_rw [L.le.terminal_iff]
  apply if_congr _ Res L.score_col rfl
  use ν h funext ν «k» L.bit_col .. |>.symm.trans <| h _ «k» rfl
  rintro rfl v «k» rfl
  exact L.bit_col ..
end

section
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.
-/

open Classical
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomCap (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) := s.N * s.B
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^20)

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  /-- Vertex label alphabet. -/
  «R» : Type
  [finite : Finite «R»]
  test : Env «R» → Prop
  mark : «R» → Bool
  label : «R» → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : «R» → D → ℤ
  (exp weight : «R» → ℤ)
  weight_bound : Q r |weight r| ≤ 1
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finite
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finiteD
variable {s} (L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s) {«V»}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Woven («G» : Map «V») f   := Q
    v L.test <| G.env f v

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Weavable m   :=
  ∃ («V» : Type) (_ : Finite «V») (f : «V» → L.R) («G» : Map «V»),
    f.multisetTab = m ∧ L.Woven «G» f

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs (x : s.Input) (m :
    Multiset L.R)  :=
  (m.filter ν r L.mark r).map L.label = Function.multisetTab ν «p» fee «p» F x «p»

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Checks x m  where
  inputs : L.Inputs x m
  charges : Q d V m.map L.charge sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -s.D ≤ V m.map L.exp sum
  hi : V m.map L.exp sum ≤ 0

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Valid x m  extends
    L.Checks x m where
  weavable : L.Weavable m
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Config x := {m // L.Valid x
    m}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term (m : Multiset L.R)  := T
    2 ℝ ^ V m.map L.exp sum * V m.map L.weight prod
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val x   := ∑ᶠ m : L.Config x,
    L.term m.val

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Neat «G» (f : «V» →
    L.R)  where
  woven : L.Woven «G» f
  inj : f.Injective
  unique : Q H L.Woven H f → H = «G»
  preconn : G.Preconn
  sparse : G.Sparse <| s.N * s.L

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Regular  :=
  Q x Q m L.Valid x m →
    ∃ («V» : Type) (_ : Finite «V») (f : «V» → L.R) («G» : Map «V»),
      f.multisetTab = m ∧ L.Neat «G» f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams where
  sep : s.MesoScheme
  name : L.R ↪ s.mesoNames.Fin
section
variable {L} («P» : L.CutParams)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Alphabet :=
    P.sep.alphabet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Color := L.R ×
    P.Alphabet

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.good (e : Env
    P.Color)  :=
  L.test F e.map Prod.fst ∧
    P.sep.test (e.map ν a fee F P.name a.1 a.2)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Row := {e  //
    P.good e}
variable (r : P.Row)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.base := r.val.self.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.key := P.sep.key
    r.val.self.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.sock := r.val.sock
end
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) := Bool × s.pid × Bool

/-- One charge in each direction to enforce equality. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket : ℤ → s.pid × Bool →
    FnZ s.Receipt :=
  μ j a j.postAt fee Bool.true a + Int.postAt fee Bool.false a J M j
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money r   :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket (if L.mark r then 1 else 0)
    <| L.label r
section
variable {L} («P» : L.CutParams)

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup : s.Soup :=
    ⟨P.Row,
    _,
    _,
    ν r Sum.elim w L.money P.base r G Sum.elim w L.charge P.base r F P.sock.socketCharge r,
    μ «p» b Sum.elim G OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket J M 1
        fee «p»
        b 0,
    Bool.false,
    L.exp ∘ P.base,
    L.weight ∘ P.base,
    k L.weight_bound _,
    s.loomCap,
    P.key⟩
end

/-! ## Charges -/

section
variable {L} («P» : L.CutParams)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_charges (m
    : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim X Multiset.map L.money F m.map P.base sum G Sum.elim X Multiset.map L.charge F m.map
          P.base sum V m.map P.sock.socketCharge sum := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges]
  funext c
  rcases c with _ | _ | _ <;>
    simp  [ Pi.multiset_sum_apply] <;> rfl

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_valid_iff x
    (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x F m.map P.base ∧ Multiset.Bal P.sock m := by
  have c :
      (Q a P.soup.charges m a + S «p» P.soup.extCharge «p» F x «p» a ≤
        V P.soup.threshold a toNat) ↔
      L.Inputs x F m.map P.base ∧
        (Q d V V m.map P.base map L.charge sum d ≤ 0) ∧ Multiset.Bal P.sock m
  have eqm m :
    (Q r V m.map L.money sum r + S «p» r.ticket J M 1 («p»,x «p») ≤ 0) ↔ L.Inputs x m
  have auxLemma (m : Multiset _) j b (a : s.pid × Bool) :
    V m.map F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket j sum (b, a) =
        m.count a * if b then j else -j
  induction m using Multiset.induction_on
  simp
  rename_i t _ ih
  rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
    Nat.cast_add, add_mul]
  cases b <;> by_cases e : a = t <;> simp
      [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket, Int.postAt, e, add_comm]
  have ext r :
      S «p» r.ticket J M 1 («p»,x «p») =
        ((Function.multisetTab ν «p» («p»,
            x «p»)).map p OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket
            -1).sum r
  rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  have :
    V m.map L.money sum = (m.filter (L.mark ·) |>.map L.label |>.map <|
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket 1).sum
  rw [Multiset.map_map, Diagonal.sum_filter_post]
  congr
  funext r
  by_cases h : L.mark r <;> simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money,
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
  rw [P.soup_charges]
  simp only [ Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
    Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, eqm,
    socketCharge_le_iff]
  have : P.soup.exponent m = V V m.map P.base map L.exp sum
  simp
  rfl
  constructor
  rintro ⟨size, lo, hi, charge⟩
  have receipt i «u» b := c.mp charge
  use ⟨i, «u», by simpa, lo.trans_eq this, this.symm.trans_le hi⟩
  intro mk ⟨i, «u», size, lo, hi⟩ b
  constructor
  simpa using size
  linarith
  linarith
  tauto

/-! ## Correspondence of configurations -/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.label (r : P.Row)
    := r.val.self.2

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Certified («G» : Map
    «V») (f : «V» → L.R) (c : «V» → P.Alphabet)  :=
  Q v P.sep.test G G.env (ν «u» fee w P.name f «u» F c «u») v
variable {«P» r} {«G» : Map «V»} {f}

theorem _root_.Map.Match.of_match : G.Match F
    P.sock.onPorts r → (Q v P.base F r v = f v) → (Q v V r v val = G.env (ν «u» fee F f «u» w
        P.label r «u») v) ∧
      L.Woven «G» f ∧ P.Certified «G» f J W P.label r := by
  intro hg hf
  have he v : F r v = G.env (ν «u» fee F f «u» w P.label r «u») v
  simpa  [← hf] using! Map.match_env (e := J V r val) hg v
  have hb v : P.good G G.env (ν «u» fee F f «u» w P.label r «u») v
  grind
  use he, J T hb, J X hb
variable {x}

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid.flatten_valid {m :
    Multiset P.Row} : P.soup.Valid x m → L.Valid x F m.map P.base := by
  intro h
  obtain ⟨«W»,_,g,rfl⟩ := m.exists_tab
  let mk checks bal := Res P.soup_valid_iff h
  let mk H hH := bal_tab.mp bal
  exact receipt checks «W» receipt _ _ receipt H (Multiset.map_tab ..
      |>.symm) (Map.Match.of_match hH <| by simp).2.1
section
variable («P» : L.CutParams)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.flatten :
    P.soup.Config x → L.Config x := ν m mk _ m.property.flatten_valid

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.lift_neat
    [Finite «V»]: L.Neat «G» f → G L.Checks x f.multisetTab →
    E r V Function.multisetTab r map P.base = f.multisetTab ∧
      P.soup.Valid x F Function.multisetTab r ∧ G.Match F P.sock.onPorts r ∧
      «G».Cut J W P.name f J W P.key r s.mesoShrink s.mesoSize ∧
      Q m P.soup.Valid x m → m.map P.base = f.multisetTab → m = r.multisetTab := by
  intro h hchecks
  have hn  := P.name.injective.comp h.inj
  let receipt c hc huniq := P.sep.valid «G» _ hn
  let r v : P.Row := receipt G G.env (ν «u» (f «u», c «u»)) v F h.woven v hc v
  have hr : G.Match F P.sock.onPorts r := Map.match_env.mpr k rfl
  have hb : r.multisetTab.map P.base = f.multisetTab := Multiset.map_tab ..
  refine receipt r hb receipt J hr mk (P.sep.cut «G» _ hn c hc) J
  rw [P.soup_valid_iff]
  grind [bal_tab]
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := hm'.exists_tab_of_map_eq
  let mk H hH := bal_tab.mp J receipt Res P.soup_valid_iff hm
  let receipt he hw hc' := hH.of_match hg
  cases h.unique H hw
  have hgc v  := huniq _ hc' v
  congr
  funext
  grind
end

end

/-! ## Sparsity -/

section
variable {L} («P» : L.CutParams) [Finite «V»] {x}

set_option exponentiation.threshold 6000

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.smallA (hL :
    L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA := by
  have aux {x} {m : Multiset P.Row} : P.soup.Valid x m → P.soup.sparsity m ≤ s.N * s.B C
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap ∧
    Q «k» X P.soup.group m «k» card ≤ s.mesoSize
  intro hv
  have := hv.flatten_valid
  let receipt «W» _ mk f receipt «G» he h := P hL this
  rw [← he] at this
  let receipt r _ mk _ receipt hg cut hu := P.lift_neat h this.toChecks
  cases hu m hv he.symm
  constructor
  refine le_trans J (b := u F G.cross J W P.key r * B 1 F Nat.card L.D + B M s.N 2 M F G.cross
      J W P.key r 2) J
  let m := r.multisetTab
  let g := P.soup.group m
  let q := P.key ∘ r
  have cr : Nat.card F Set.range q ≤ G.cross q + 1
  cases isEmpty_or_nonempty «W»
  simp
  let f (d : Option {d  // q d.1 ≠ q J mk G.flip d})  :=
    Set.rangeFactorization q <| d.elim F Classical.arbitrary «W» ν d d.val.1
  simpa [Map.cross] using Nat.card_le_card_of_surjective f <| by
    intro receipt _ y rfl
    apply h.preconn .. |>.induct («P» := ν z E d f d = Set.rangeFactorization q z) mk Option.none
        rfl
    intro v i mk d hd
    by_cases hc : q v = q J mk G.flip (v, i)
    use d
    exact hd ▸ Subtype.ext hc
    use Option.some mk eK G.flip by simpa using Ne.symm hc
    rfl
  let money «k» := Function.diagonalLoad (g «k» K map L.money ∘ P.base).sum
  let socket «k» := Function.diagonalLoad V V g «k» map P.sock.socketCharge sum
  let active «k» := if «k» ∈ Set.range q then 1 + Nat.card L.D else 0
  have : S «k» socket «k» ≤ _ := hg.socketCharge_sparse P.key
  have act : S «k» active «k» ≤ u F G.cross q * B 1 F Nat.card L.D
  simpa [active, ← Finset.sum_filter] using cr
  have mon : S «k» money «k» ≤ s.N * 2
  have : ((m.map P.base).map <| Function.diagonalLoad ∘ L.money).sum ≤ s.N * 2
  calc
      _ ≤ V V m.map P.base map (if L.mark · then 2 else 0) sum := by
        apply Multiset.sum_map_le_sum_map
        intro r _
        rw [Function.comp_apply, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money]
        split
        exact load_add_le .. R Nat.add_le_add Res load_postAt_le Res load_postAt_le
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket,
            Diagonal.load_zero]
      _ = _ := by
        have := congrArg Multiset.card hv.flatten_valid.inputs
        rw [← Diagonal.sum_filter_post]
        unfold m
        clear * - this
        simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
  rw [Multiset.map_map] at this
  refine le_trans J this
  apply (Finset.sum_le_sum Local «k»
      by
          simpa [money] using Multiset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le <|
              V g «k» map J W L.money P.base).trans
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group,
      Diagonal.sum_filter_post, ← Multiset.sum_map_sum]
  apply le_trans _ G Nat.add_le_add act G Nat.add_le_add mon this
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity, finsum_eq_sum_of_fintype,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum Local «k» J
  change @ite _ (g «k» = 0) .. + Function.diagonalLoad w P.soup.charges g «k» ≤ _
  split
  next this => simp [this, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges,
      Diagonal.load_zero]
  next this =>
    let mk z hz := Multiset.exists_mem_of_ne_zero this
    simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group] at hz
    let mk hz hk := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have : active «k» = 1 + Nat.card L.D := ite_eq_left mk v hk
    rw [this, P.soup_charges, Diagonal.load_sum_elim, Diagonal.load_sum_elim, Multiset.map_map,
        add_add_add_comm 1,
        add_assoc]
    gcongr
    exact Subtype.val_injective.card_le_card_of_injective _
  diag_bound s [(by
    apply V Nat.mul_le_mul_left_iff eK s.B_pos mp
    apply cut.bound _ h.sparse |>.trans
    diag_bound s [f.card_tab ▸ this.size] : G.cross _ ≤ s.N * s.B C
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak J C M 3
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap 2),
        hd]
  intro «k»
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group, Multiset.filter_tab]
      using cut.small «k»
  exact receipt le_rfl (by grind) (by grind)
end
end
section

variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_induct
    {«P» : FnP s.pid} «p» (base : «P» «p»)
    (step : Q q Q i «P» q → «P» G s.neighbor q i) q : «P» q := by
  suffices h : ∀ t : Finset _, «P» ν i if i ∈ t then q i else «p» i by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa
  rename_i i _ hi ih
  by_cases h : q i = «p» i
  grind
  convert step _ i ih using 1
  funext j
  have := Bool.eq_not_of_ne h
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm a (i : s.L.Fin) (j :
    s.n.Fin)  :=
  Fin.natAdd a F finProdFinEquiv fee i j

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip (x : Σ _p : s.pid,
    s.L.Fin × s.n.Fin) : Σ _p : s.pid, s.L.Fin × s.n.Fin :=
  receipt G s.neighbor x.1 x.2.1 x.2.1 x.2.2.rev

variable {a} {«V» : s.pid → Type}
    {«G» : («p» : s.pid) → Map F «V» «p»} {terminal : («p» : s.pid) → «V» «p» → Option F Fin B a M
        s.L s.n}
    (hp : Q «p» V «G» «p» Panel F terminal «p»)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub «p» (ij : s.L.Fin ×
    s.n.Fin) : Dart <| «V» «p» :=
  fee F V hp «p» root W s.cableTerm a ij.1 ij.2 0

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub_injective «p» :
    Function.Injective <| s.cableStub hp «p» :=
  J P e (Fin.natAdd_injective .. |>.comp finProdFinEquiv.injective) <|
      hp «p» K root_injective congrArg Prod.fst e

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables  :=
  by
  apply Map.join «G» _ F s.cableStub_injective hp (Local «p» hp «p» |>.flip_root _) s.cableFlip
  intro ; simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_stub «p» i j :
    V s.joinCables hp flip G Dart.embedDart «p» W s.cableStub hp «p» fee i j =
      Dart.embedDart _ W s.cableStub hp G s.neighbor «p» i fee i j.rev :=
  P P G Map.join_flip_stub «G» F s.cableStub hp receipt «p» i j

-- 83
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_other «p» d :
    d ∉
    Set.range G s.cableStub hp «p» → V s.joinCables hp flip F d.embedDart «p» =
        Dart.embedDart «p» F V
    «G» «p» flip d :=
  ν hd hd.dite_eq_right

/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

/-!
## Kit on a hypercube as a loom

Take a single compiled slab (a kit) for the local tensors of a host.
Unpack configurations of this kit placed at each processor. The goal
is one single loom for this large assembly.

* Vertex records are kit records stamped with a header (processor, input
  bit at that processor, pin).
* Besides carrying kit charges/exponents (with affine corrections), they
  mark inputs. We input the pid and bit via the root (terminal 0).
* The map weaves each kit, also matching across cables at terminals.
  In particular **cable data never needs to be named all at once**
  anywhere in this loom description.
* A configuration should describe a full "deal": a joint call (pin and
  wiring) and a kit configuration at each processor, satisfying the
  global cost gate.

This file implements the loom and bookkeeping on deals; correctness of
weaving is established separately.
-/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen := s.headerCodec.len

/-- Number of terminals each processor. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity := s.headerLen + s.L*s.n

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerBit h  (i : s.headerLen.Fin)
    :=
  s.headerCodec.val h <| Finite.equivFin _ |>.symm i
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early : s.headerLen.Fin →
    s.arity.Fin := Fin.castAdd _
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable : s.L.Fin → s.n.Fin →
    s.arity.Fin := s.cableTerm s.headerLen

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask : s.Invoc → FnB s.arity.Fin :=
    ν «u» Fin.addCases F s.headerBit «u».1
    ν t «u».2 J mk finProdFinEquiv.symm t J receipt finProdFinEquiv.symm t

@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early «u» i :
    s.ask «u» F s.early i = s.headerBit «u».1 i := by
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early]

@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable «u» i j :
    s.ask «u» G s.cable i j = «u».2 i j := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm, Fin.addCases_right,
      Equiv.symm_apply_apply]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.terminal_cases t : (E a t =
    s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine t.addCases (by tauto) ν b .inr J
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact receipt i j rfl

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_inj : s.ask.Injective := by
  intro x y h
  apply Prod.ext
  apply s.headerCodec.inj
  funext i
  obtain ⟨a,rfl⟩ := Finite.equivFin _ |>.symm.surjective i
  exact s.ask_early .. K symm.trans h.congrFun _ R s.ask_early ..
  funext
  simpa using h.congrFun Res s.cable

/-- Joint pin, wiring. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Call := s.Pin × s.Wiring
variable (x : s.Input) (c : s.Call) («p» )
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header : s.Header :=
    («p», x «p», c.1)

/-- Invocation at one processor. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke : s.Invoc := (s.header x c
    «p», c.2.val «p»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query := s.ask <| s.invoke x c «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.origin : s.pid := Function.const _
    Bool.false

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query_inj x :
    Function.Injective <| s.query x := by
  intro c d h
  have h' «p»  := s.ask_inj F h.congrFun «p»
  apply Prod.ext
  exact congrArg (·.1.2.2) <| h' s.origin
  exact Subtype.ext <| funext (congrArg Prod.snd <| h' ·)

/-- Exponent from the pin. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift (i : s.Pin)  := - T i.1.val ℤ
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift_nonpos i : s.shift i ≤ 0
    := by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift]
end

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  D : Type
  [finite : Finite D]
  kit : s.arity.Kit D
  gate : CostGate D
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.finite
variable {s } («B» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s)

/-! ## Loom definition  -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Record := s.Header × B.kit.R
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root : s.arity.Fin := .«mk» 0
    B.kit.pos
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marked t   := Decidable.decide
    <| B.kit.terminal t = Option.some B.root

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus {α : Type} [Zero α] (f :
    s.Pin → α) (r : B.Record)  :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset i d := B.gate.slope d *
    s.shift i - B.gate.limit d

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Preamble (r : B.Record)  :=
  Q a B.kit.terminal r.2 = Option.some F s.early a → B.kit.bit r.2 = s.headerBit r.1 a

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Slot (d : Dart B.kit.R) i j   :=
  B.kit.terminal d.1 = Option.some G s.cable i j ∧ d.2 = 0
variable (d d' : Dart B.kit.R)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Fits := B.kit.sock d'.1 d'.2 =
    X B.kit.sock d.1 d.2 swap
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Internal := (¬∃ i j, B.Slot d i
    j) ∧ B.Fits d d'

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Bridge i   :=
  (E j B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.forget :
    Dart B.Record → Dart B.kit.R := ν d fee d.1.2 d.2

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Linked d d'   :=
  B.Internal F B.forget d F B.forget d' ∧ d'.1.1 = d.1.1 ∨
    E i B.Bridge F B.forget d F B.forget d' i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.loom : s.Loom := ⟨B.Record,
    ν e B.Preamble e.self ∧ Q «u» B.Linked fee e.self «u» F e.nbr «u», ν r B.marked r.2, ν r fee
    r.1.1 r.1.2.1, B.D, ν r B.kit.charge r.2 + B.bonus B.offset r, ν r B.bonus s.shift r +
    B.kit.charge r.2 B.gate.τ, ν r B.kit.wt r.2, k B.kit.cheap _⟩

/-! ## Deals  -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal x := Σ c , Q «p»
    B.kit.Cfg <| s.query x c «p»
variable {x }
variable (t : B.Deal x)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records : Multiset B.Record :=
    S «p» (t.2 «p»).rows.map F Prod.mk W s.header x t.1 «p»
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.cost :=
    S «p» B.kit.cost V t.2 «p»
    rows
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted := B.gate.Accept F
    s.shift t.1.1 <| B.cost t
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.exponent := B.gate.exponent F
    s.shift t.1.1 <| B.cost t

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum {I A : Type} «S»
    (m : I → Multiset A)
    «p» [DecidablePred «p»] : (∑ i ∈ «S», m i).filter «p» = ∑ i ∈ «S», (m i).filter «p» := by
  induction «S» using Finset.induction_on <;> simp_all

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marks {A : Type} (f :
    s.Header → A) :
    (B.records t |>.filter ν r B.marked r.2).map (f ·.1) =
      Function.multisetTab (f <| s.header x t.1 ·) := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum, ←
      Multiset.coe_mapAddMonoidHom, map_sum, Multiset.coe_mapAddMonoidHom,
      Multiset.tab_eq_sum]
  congr 1
  funext «p»
  rw [Multiset.filter_map]
  have := t.2 «p» |>.valid.roots
  rw [Nat.Knit.roots, Multiset.count_map] at this
  simpa [show Q t B.marked t = Bool.true ↔ B.kit.terminal t = Option.some B.root from k
      decide_eq_true_iff,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root, eq_comm] using congrArg
    J F Multiset.replicate _ this

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_bonus {A }
    [AddCommMonoid A] (f : s.Pin → A) :
    V V B.records t map F B.bonus f sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  rw [(by
    funext
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus, g, ite_and] : B.bonus f =
        ν r if B.marked r.2 then g r.1 else 0), ←
      Diagonal.sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_cost :
    (B.records t |>.map ν r B.kit.charge r.2).sum = B.cost t := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records, ←
      Multiset.coe_mapAddMonoidHom, map_sum]
  simp [Multiset.sum_sum]
  rfl

/-! ## Correctness condition

If deals always weave uniquely and conversely can be extracted from any
configuration, we get both regularity and correctness of evaluation. -/

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Correct  where
  neat x (t : B.Deal x) :
    ∃ («V» : Type) (_ : Finite «V») (f : «V» → B.Record) («G» : Map «V»),
      f.multisetTab = B.records t ∧ B.loom.Neat «G» f
  extract x (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.regular : B.Correct →
    B.loom.Regular := by
  intro h x m hm
  obtain ⟨t,rfl⟩ := P h.extract hm
  exact h.neat ..

/-!
## Correctness of weaving

From the local environment checks and the aggregate marking constraint
we recover a bundle of configurations, one per processor, consistent
with the input and with reverse matching across cables. Conversely,
every such bundle can be woven in this way; thanks to socket injectivity,
the weaving is unique and regular, with genus bound given by the cables.
-/

variable {«B»}

/-! ## Extraction  -/

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot («B» : s.Bus) x
    where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  f : «V» → B.Record
  woven : B.loom.Woven «G» f
  inputs : B.loom.Inputs x <| Function.multisetTab f
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.finite
variable  («S» : «B».Snapshot x) («p» )
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Local := {v  //
    (S.f v).1.1 = «p»}
variable (v : S.Local «p»)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head := S.f v |>.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.tile := S.f v |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner : Map <| S.Local
    «p» := S.G.induce _
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.terminal v :=
    B.kit.terminal <| S.tile «p» v

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_flip d :
    let d' := S.inner «p» |>.flip d
    S.head «p» d'.1 = S.head «p» d.1 ∧
        B.Fits G Function.onDart F S.tile «p» d G Function.onDart F S.tile
        «p» d' := by
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner
  have := S.woven d.1 |>.2 d.2
  dsimp [Map.env] at this
  rcases this with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  exact S.G.induce_flip_of_pos _ d (by grind) ▸ mk hh hfit.2
  rw [S.G.induce_flip_of_neg _ d <| by
    rw [hpid, d.1.property]
    intro this
    simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor] using this.congrFun i]
  use rfl, hbridge.2.2

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_match : V
    S.inner «p» Match w B.kit.sock.onPorts S.tile «p» :=
  ν d S.inner_flip .. |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Rooted v :=
    S.terminal «p» v = Option.some B.root

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.rooted :
    E v S.Rooted «p» v ∧ (S.head «p» v).2.1 = x «p» ∧
      Q «w» S.Rooted «p» «w» → «w» = v := by
  have he :
      Function.multisetTab (fun v : {v  // B.marked J receipt S.f v} => ((S.f v).1.1,
          (S.f v).1.2.1)) =
        Function.multisetTab ν q fee q F x q
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs, Multiset.filter_tab,
      Multiset.map_tab, S.inputs]
  let mk e he := Multiset.tab_eq_iff.mp he
  let «u» := e.symm «p»
  have hu  := e.apply_symm_apply «p»
  have := he «u»
  rw [hu] at this
  use mk «u» congrArg Prod.fst this, of_decide_eq_true u.property, congrArg Prod.snd this
  intro «w» hw
  exact Subtype.ext G congrArg (·.val) w e.injective V (congrArg Prod.fst F he mk «w»
      decide_eq_true hw).symm.trans w.property trans hu.symm

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.roots :
    B.kit.roots w Function.multisetTab S.tile «p» = 1 := by
  rw [Nat.Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let mk v receipt hv _ h := S.rooted «p»
  use ⟨μ a b Subtype.ext <| h _ a.2 R h _ b.2⟩
  tauto

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.panel : S.inner «p»
    K Panel S.terminal «p» := by
  let mk v _ := S.rooted «p»
  exact B.kit.toKnit.sound ⟨v⟩ _ _ F S.inner_match «p» V S.roots «p» le |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pin := (S.head «p» <|
    S.panel «p» |>.root B.root).2.2

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq v : S.head
    «p» v = («p», x «p», S.pin «p») := by
  have hc «w»  :=
    S.panel «p» |>.preconn v «w» |>.const _ ν d (S.inner_flip ..).1.symm
  let mk «w» receipt _ hb _ := S.rooted «p»
  exact Prod.ext v.property <| Prod.ext
    (by grind)
    <| congrArg (·.2.2) <| hc _
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line : s.Cables := μ i
    j B.kit.bit <| S.tile «p» <| S.panel «p» K root s.cable i j

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pair i j :
    S.line «p» i j = S.line G s.neighbor «p» i i j.rev ∧ S.pin G s.neighbor «p» i = S.pin «p» := by
  have auxLemma {d d' }
    (h : B.Linked d d')  (hd : B.Slot ..) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot F B.forget d' i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  exact h.1.1 ⟨i,j,hd⟩ |>.elim
  have : fee i j = fee i' j' :=
    F (Fin.natAdd_injective ..).comp finProdFinEquiv.injective w Option.some.inj hd.1.symm.trans
        h₁.1
  grind
  let := S.panel «p» K root s.cable i j
  let mk hq receipt hs hpin hbit := auxLemma F J receipt S.woven this 0 ⟨S.panel «p»
      |>.terminal_root _,
      rfl⟩
  dsimp [Map.env] at *
  rw [this.property] at hq
  have : .«mk» _ hq = V S.panel _ root _ := S.panel _ |>.eq_root hs.1
  constructor
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line
  grind
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.call : s.Call :=
    receipt F S.pin s.origin S.line names «p» i j S.pair .. |>.1

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_call v :
    S.head «p» v = s.header x S.call «p» := by
  rw [S.head_eq,
      s.neighbor_induct («P» := (S.pin «p» = S.pin ·)) «p» rfl (names q i h h.trans W S.pair
      q i mk 0 s.n_pos) s.origin]
  rfl

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.deal : B.Deal x := mk
    S.call ν «p» mk _ by
  use bal_tab.mpr mk _ S.inner_match «p», S.roots «p», Nat.Knit.exposes_tab.mpr J
  intro v t hv
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke,  S.head_call ..] using
      S.woven v |>.1 a hv
  rw [s.ask_cable, S.panel «p» |>.eq_root hv]
  rfl
end

/-! ## Building  -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run (t : B.Deal x)
    where
  «V» : s.pid → Type
  [finite («p» ) : Finite <| «V» «p»]
  tile «p» : «V» «p» → B.kit.R
  «G» «p» : Map _
  fits «p» : V «G» «p» Match w B.kit.sock.onPorts tile «p»
  tab «p» : Function.multisetTab F tile «p» = V t.2 «p» rows
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.finite

variable {t : B.Deal x} (r : t.Run) («p»)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.f :
    Sigma r.V → B.Record := ν v (s.header x t.1 v.1, r.tile v.1 v.2)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel := t.2 «p»
    |>.valid.sound F r.tab «p» F r.fits «p» |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.map  :=
    s.joinCables r.panel

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit {v a} :
    B.kit.terminal G r.tile «p» v = Option.some a → B.kit.bit G r.tile «p» v = s.ask
    W s.invoke x t.1 «p» a :=
  by
  intro hv
  apply t.2 «p» |>.valid.exposes _ _ a hv
  simp [← r.tab]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.plug d :=
    r.f.onDart G Dart.embedDart «p» d
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.stub := s.cableStub
    r.panel «p»

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.slot i j : B.Slot
    F B.forget G r.plug «p» G r.stub «p» fee i j i j :=
  by
  use r.panel «p» |>.terminal_root _
  rfl

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit_stub i j := X
    r.bit _ (r.slot «p» i j).1 trans Res s.ask_cable

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.neat [SparseGenus]
    : B.loom.Neat r.map r.f where
  woven
    | .«mk» «p» v => ⟨μ a hv r.bit «p» hv R s.ask_early .., ν «u» by
        change B.Linked G r.plug «p» fee v «u» w r.f.onDart r.map.flip G Dart.embedDart «p» fee v
            «u»
        generalize fee v «u» = d
        by_cases hd : d ∈ Set.range F r.stub «p»
        obtain ⟨⟨i,j⟩,rfl⟩ := hd
        rw [s.joinCables_flip_stub]
        refine .inr receipt i ⟨receipt j Res r.slot r.slot .., J, J⟩ mk rfl rfl
        exact r.bit_stub .. R t.1.2.property .. R r.bit_stub .. |>.symm
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.stub,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub, V r.panel «p» flip_root]
            using! r.fits «p» G r.stub «p» fee i j
        exact s.joinCables_flip_other r.panel «p» d hd ▸ .inl mk ⟨fun receipt i j this =>
            hd mk fee i j Prod.ext V V r.panel «p» eq_root this.1 symm this.2.symm,
          r.fits ..⟩ rfl⟩
  inj := by
    intro mk «p» v
    intro mk q «w»
    intro h
    cases show «p» = q from congrArg (·.1.1) h
    exact congrArg _ <| t.2 «p» |>.valid.inj F r.tab «p» <| congrArg Prod.snd h
  unique H h := by
    apply Map.ext
    funext d
    have := h d.1 |>.2 d.2
    dsimp [Map.env] at this
    generalize H.flip d = e at *
    let mk ⟨«p», v⟩ i := d
    let mk ⟨q, «w»⟩ j := e
    have aux d d' : B.Linked G r.plug «p» d G r.plug q d' → d'.embedDart q = r.map.flip F
        d.embedDart «p»
    rintro (⟨⟨hn,hf⟩,this⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩)
    cases show q = «p» from congrArg Prod.fst this
    rw [s.joinCables_flip_other r.panel «p» d <| by
      rintro ⟨x,rfl⟩
      exact hn receipt _ _ r.slot ..]
    apply congrArg
    exact t.2 «p» |>.2.sock_inj F r.tab «p» F hf.trans (r.fits ..).symm
    cases show q = s.neighbor «p» i from hq
    rw [show d = r.stub «p» fee i j from Prod.ext F V r.panel «p» eq_root hs.1 hs.2,
        show d' = r.stub _
        fee i j.rev from Prod.ext F V r.panel _ eq_root hs'.1 hs'.2, s.joinCables_flip_stub]
    exact aux fee v i  fee «w» j this
  preconn := by
    let : Q «p» Nonempty _ := ν «p» ⟨V r.panel «p» root mk 0 by
        simp⟩
    apply P P P Map.join_preconn_iff J V F
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel r preconn
        |>.mpr
    exact ν «p» s.neighbor_induct «p» .refl names _ i ih .«tail» ih mk fee i G .«mk» 0 s.n_pos rfl
  sparse := by
    apply SparseGenus.sparse
    let d (pi : s.pid × s.L.Fin) j :=
      Dart.embedDart pi.1 W s.cableStub r.panel pi.1 fee pi.2 j
    let : s.pid × s.L.Fin ≃ Fin M s.N s.L
    apply Fintype.equivFinOfCardEq
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
    use {
      toFun := μ x «k» S j x G d F this.symm «k» j
      map_add' := μ _ _ funext k Finset.sum_add_distrib
      map_smul' := μ _ _ funext k by simp [Finset.mul_sum]
    }
    intro «u» hu hk
    let row «p» := «u» ∘ Dart.embedDart «p»
    let atTerm «p» t := row «p» fee F V r.panel «p» root t 0
    let cableArea «p» i := List.mapArea <| List.ofFn («u» <| d («p»,i) ·)
    have panelArea «p» : Function.totalArea F row «p» = S i cableArea «p» i
    rw [r.panel «p» |>.disk, List.map_ofFn]
    change List.mapArea w List.ofFn atTerm «p» = _
    have auxLemma (l : List _) (h : J Local m l m.sum.1 = 0) :
      l.flatten.sum.1 = 0 ∧ l.flatten.mapArea = V l.map List.mapArea sum
    induction l
    tauto
    rename_i ih
    simp at h
    specialize ih h.2
    simp [-List.sum_flatten, Map.area_append, Map.Plane.wedge, h.1, ih.1, ih.2]
    rw [List.ofFn_add, List.ofFn_mul]
    have pre (h : s.headerLen ≤ s.headerLen + s.L*s.n) : (atTerm «p» <| Fin.castLE h ·) = k 0
    funext i
    let t := h.castLE i
    have : t.val < s.headerLen := i.isLt
    let port := fee F V r.panel «p» root t T 0 Port
    apply hu.zero _ <| by simp
    have : port ∉ Set.range F r.stub «p»
    intro mk _ he
    rw [← r.panel «p» K root_injective congrArg Prod.fst he] at this
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm] at this
    simp [s.joinCables_flip_other r.panel «p» port this, port,t]
    simp only [pre, List.ofFn_const]
    · rw [Map.area_append, Map.area_replicate_zero, List.sum_replicate,
        smul_zero, Map.zero_wedge, zero_add, add_zero, auxLemma .. |>.2, List.map_ofFn,
            List.sum_ofFn]
      swap
      intro m hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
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
    simpa [row, ← s.joinCables_flip_other r.panel «p» port <| by
      rintro ⟨ij,rfl⟩
      exact hm <| List.mem_ofFn.mpr mk _ rfl] using hu.neg _ <| by simp
    let : Fintype.Each r.V := k Fintype.ofFinite _
    simp only [Map.totalArea_eq, Fintype.sum_sigma] at panelArea ⊢
    change S «p» S v Function.vertexArea F row «p» v = 0
    simp_rw [panelArea]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero Local i J
    apply neg_eq_self.mp
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv G Function.Involutive.toPerm J F s.neighbor i J F s.neighbor_neighbor
        i _ _ ν «p» Eq.symm J
    unfold cableArea
    rw [← neg_neg <| List.mapArea _, ← Map.area_reverse, ← Map.area_map_neg]
    congr 2
    apply List.ext_getElem
    simp
    intro a _ ha
    simpa [neg_eq_iff_eq_neg,d,s.joinCables_flip_stub,Fin.rev,Nat.sub_sub,Nat.add_comm] using!
        hu.neg G d fee «p» i ⟨a,_⟩ (by simp)
end

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.correct [SparseGenus] («B»
    : s.Bus) : B.Correct where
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
      rw [← Function.tab_reindex (Equiv.sigmaFiberEquiv _ : Sigma S.Local ≃ S.V),
        Multiset.tab_sigma, Multiset.sum_tab]
      apply rfl.sum_congr
      intro «p» _
      change V Function.multisetTab _ map F Prod.mk W s.header x S.call «p» =
        Function.multisetTab fun v : S.Local «p» => S.f v
      simp
      apply congrArg
      funext v
      rw [← S.head_call ..]
end

set_option exponentiation.threshold 6000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget (s :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) := s.B <| 10^20
section
variable {s}
local notation "ΣK" "cap" => s.B (10^200)

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Fast («L» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s) (row : Codec L.R)  where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Nat.Test s.mesoWidth row.env.src s.loomBudget L.test
  mark : Nat.Bit s.mesoWidth row.src s.loomBudget L.mark
  label : s.inputCodec.Easy s.mesoWidth row.src s.loomBudget L.label
  weight : row.src.Digits s.mesoWidth s.loomBudget L.weight
  exp : row.src.Digits s.mesoWidth s.loomBudget L.exp
  exp_small r : V L.exp r natAbs ≤ J B s.loomBudget
  charge d : row.src.Digits s.mesoWidth s.loomBudget (L.charge · d)
  charge_small r d : X L.charge r d natAbs ≤ J B s.loomBudget
variable {«L» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s} {row}
local notation "ΣK" "receipt" => Codec.bool.prod F
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s
local notation "ΣK" "names" => Nat.codecFin s.mesoNames

theorem _root_.Nat.Bit.ticket_easy {σ «S» b } {a : σ → s.pid × Bool}
    (hb : Nat.Bit s.mesoWidth «S» s.loomBudget b) (ha : s.inputCodec.Easy s.mesoWidth «S»
        s.loomBudget a)
    (v : FnZ Bool) (hv : Q i V v i natAbs ≤ 1) :
    ΣK receipt |>.Emits s.mesoWidth «S» B u s.loomBudget  u s.loomBudget ν x
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket w v b x <| a x := by
  have key «p» : ΣK receipt |>.Easy s.mesoWidth «S» _ ν x («p»,a x) :=
    Codec.Easy.prod eK Codec.idx.const w ha.mono Nat.le_succ _
  have bound i : V v i natAbs ≤ J B  u s.loomBudget := by grind
  exact Codec.Emits.add
    (Codec.Easy.single F key Bool.true (ν i hb.map ν j v j |>.testBit i)
      (by tauto) <| Nat.zero_lt_succ _)
    <| Codec.Easy.single F key Bool.false (ν i hb.map ν j -v j |>.testBit i)
      (by
        grind) <| Nat.zero_lt_succ _

end
/-!
## Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.
-/
section
variable {s}

/-- The required Kit size bounds. -/
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small («B» :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s)  where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^ s.B 200
  charge r d : |B.kit.charge r d| ≤ 2^ s.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s.D
variable {«B» : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.recordCodec («B» : s.Bus) :
    Codec B.Record := s.headerCodec.prod <| Codec.tiny _
section
local notation "ΣK" "Q" => s.B (10^9)
local notation "ΣK" "R" => s.B (10^10)
local notation "ΣK" "Z" => s.B (10^12)

variable {σ} {«S» : Signals σ}

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound (i : s.Pin) :=
    i.1.isLt.le_of_lt_succ
section
variable (h : B.Small)
include h

end

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small.fast : B.Small →
    B.loom.Fast B.recordCodec := by
  intro h
  have tn : V Codec.tiny B.kit.R len ≤ s.B 200
  rw [Codec.len_tiny, Nat.clog_le_iff_le_pow <| by decide]
  exact h.rows
  have st i d :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D
  rw [Int.natAbs_mul, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift, Int.natAbs_neg]
  exact Nat.mul_le_mul (by
    apply Int.ofNat_le.mp
    simpa using h.slope d) i.pin_bound R Nat.one_mul _
  have off i d : X B.offset i d natAbs ≤ s.D + s.D := Int.natAbs_sub_le .. R
    Nat.add_le_add Res st <| by
    apply Int.ofNat_le.mp
    simpa using h.limit d
  have ch t d :
    X B.kit.charge t d natAbs ≤ 2^ s.B 1
  apply Int.ofNat_le.mp
  simpa using h.charge ..
  have nar : V Codec.tiny B.kit.R len ≤ Max.max 4 s.mesoWidth := le_trans (by diag_bound s [tn]) Res
      le_max_right
  let := B.recordCodec.src
  have r : B.recordCodec.Easy s.mesoWidth this 0 id := Codec.easyId _
  have mark  :=
    r.snd.gate nar B.marked K mono by rw [Nat.mul_zero]
  have anchor := mark.test.and F r.fst.fst.eq_const s.origin
  have shift := V Codec.easy_fin_iff.mp r.fst.snd.snd.fst cast.neg ΣK Q k by
    apply OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound _ |>.trans
    diag_bound s
  have c z : Signals.Digits s.mesoWidth this 0 k z := Int.digitsConst _
  have offset d : Signals.Digits s.mesoWidth this ΣK Z ν t B.offset t.1.2.2 d
  apply ((V c _ mul shift ΣK Q k by
    apply st .. |>.trans
    diag_bound s).sub eK c ΣK Q k by
    apply off .. |>.trans
    diag_bound s).mono
  diag_bound s
  have tile d  :=
    r.snd.gate_digits nar ν v B.kit.charge v d
  have : J B ΣK Q ≤ J B s.loomBudget
  diag_bound s
  have he r : V B.loom.exp r natAbs ≤ J B ΣK Q := Int.natAbs_add_le .. R Nat.add_le_add (by
    grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift] : X B.bonus s.shift r natAbs ≤
        s.D) Res ch K trans by
      diag_bound s
  have hc r d : X B.loom.charge r d natAbs ≤ J B ΣK Q :=
  Int.natAbs_add_le .. R Nat.add_le_add Res ch (by
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
    split
    tauto
    simp : (B.bonus B.offset ..).natAbs ≤ s.D+s.D) K trans by diag_bound s
  refine ⟨h.dim,
      s.fast_headerCodec.prod nar.fast_short K mono by diag_bound s [tn],
      by
        have := B.recordCodec.env.easyId («w» := s.mesoWidth) («k» := 0)
        have ll i : Nat.Test s.mesoWidth B.recordCodec.env.src ΣK R ν x B.Linked (x.self,i) F x.nbr
            i
        let hd := this.self.prod (d := Codec.port) <| Codec.idx.const i
        let := this.nbr i
        have gate «p»  :
            Nat.Test s.mesoWidth B.recordCodec.env.src 1 _ :=
          V V hd.fst.snd.prod hd.snd prod F this.fst.snd.prod this.snd gate_test (by
            apply le_trans _ Res le_max_right
            simp only [Codec.len_prod,Codec.len_port,Codec.len_tiny] at tn ⊢
            diag_bound s [tn]) «p» K mono by simp
        have outer i :=
          (gate ν a B.Bridge a.1 a.2
              i).and w V this.fst.fst.fst.eq (by
                intro j
                change s.L.Fin at j
                exact hd.fst.fst.fst j |>.map ν b if j =
                    i then !b else b : s.pidCodec.Easy s.mesoWidth
                    B.recordCodec.env.src 1 ν
                    x s.neighbor x.self.1.1 i) and this.fst.fst.snd.snd.eq hd.fst.fst.snd.snd
        apply V V (gate ν a B.Internal a.1
            a.2).and F this.fst.fst.eq hd.fst.fst or F Nat.Test.ex outer mono
        rw [Nat.card_fin]
        diag_bound s [s.header_len, s.pin_len, s.pid_len.le]
        let check a := X this.self.snd.gate_test nar (B.kit.terminal · = Option.some F s.early
            a) imp F X this.self.snd.gate nar B.kit.bit eq w this.self.fst V Finite.equivFin _ symm
                a
        apply V V Nat.Test.all check and F Nat.Test.all ll mono
        simp only [Nat.card_fin, Nat.mul_zero]
        diag_bound s [s.header_len],
      mark.mono <| s.B_pos _,
      r.fst.fst.prod r.fst.snd.fst K mono Nat.zero_le _,
      r.snd.gate_digits nar B.kit.wt K mono by
        simp
        diag_bound s,
      Nat.Test.digitsIte anchor shift F c 0 |>.add F tile B.gate.τ ΣK Q he |>.mono
          <| by simp; diag_bound s,
      (by grind),
      ν d J,
      μ t d hc .. R this⟩
  apply (V tile d add (Nat.Test.digitsIte anchor F offset d F c 0 K congr by
   intro
   simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
   split
    <;> rfl) ΣK Q (by tauto)).mono
  simp
  diag_bound s
end
end
/-!
## First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.
-/
section
variable {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale}
abbrev _root_.PhaseA.p := 10^1300
abbrev _root_.PhaseA.z := OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10^10
section
variable (s )
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity_bound : s.arity ≤ s.B
    PhaseA.z := by diag_bound s [s.header_len]

end
abbrev _root_.Nat.Slab.Comp (slab : s.arity.Slab) :=
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s PhaseA.z 100 fun _ : Unit =>
    slab
variable {slab : s.arity.Slab} (c : slab.Comp)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.bus : s.Bus := .«mk»
    c.D F c.kit () c.costGate

end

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
    exact (Codec.easyId s.invocCodec).snd.apply ..
    ) hf.digits k hf.bound ..
  obtain ⟨c⟩ := h s hs _ (k Nat.mul_pos s.L_pos s.n_pos R Nat.le_add_left ..) k hs₁.mono
      (by diag_bound s [s.arity_bound]) <| by diag_bound s
  have h := (.«mk» c.dim V c.tiny _ records
      V c.tiny _ charge c.slope c.limit : c.bus.Small).fast
  have hr := c.bus.regular c.bus.correct
  obtain ⟨sep⟩ := HasMeso.scheme s
  let «P» : c.bus.loom.CutParams := mk sep c.bus.recordCodec.embedFin <|
      h.row_fast.len_le.pow_le_pow_right <| by decide
  use P.soup, P.smallA hr h.dim, by
    let row := c.bus.recordCodec.prod P.sep.codec
    let dart := row.prod Codec.port
    let rowC := row.env.subtype P.good
    have : s.loomBudget ≤ s.B J G 10 200
    diag_bound s
    have self := (@Codec.easyId _ s.mesoWidth 0 rowC).val
    refine ⟨rowC,
        Nat.codecFin s.mesoNames,
        Codec.bool.prod F OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s |>.sum
            <| Codec.tiny c.bus.loom.D |>.sum <| dart.prod dart,
        by
          have self := @Codec.easyId _ s.mesoWidth 0 row.env
          have emb {x} (h : c.bus.recordCodec.Easy s.mesoWidth row.env.src 0
              x) : Nat.codecFin s.mesoNames |>.Easy s.mesoWidth row.env.src 0 J w P.name x
          rw [Codec.easy_fin_iff]
          have := Codec.easy_fin_iff.mp F Codec.easy_encNat_iff.mpr h
          assumption
          let h' := h.row_fast.prod P.sep.fast
          apply ((h'.prod <| .pi k h'.prod Codec.fast_port).equiv Env.equiv).subtype w (h.test.comp
              F
              Codec.easy_env_iff.mpr mk
              self.self.fst ν i self.nbr i |>.fst.fst.prod V self.nbr i
              snd).and P.sep.test_easy.comp (Codec.easy_env_iff.mpr ⟨emb
                  self.self.fst |>.prod self.self.snd,ν i emb
                      V self.nbr i fst.fst |>.prod
                  V self.nbr i fst.snd |>.prod
                  V self.nbr i snd⟩ :
                  Nat.codecFin s.mesoNames |>.prod
                P.sep.codec |>.env.Easy s.mesoWidth row.env.src 0
              ν e e.map ν «p» (P.name «p».1,«p».2)) |>.mono
          simp
          diag_bound s,
        J,
        J,
        P.sep.key_easy.comp self.self.snd |>.mono <| by
          simp
          diag_bound s,
        Bool.false.bitConst,
        h.weight.comp self.self.fst |>.mono <| by simpa,
        ν r h.exp_small _ R this.pow_le_pow_right <| by decide,
        h.exp.comp self.self.fst |>.mono <| by simpa,
        J,
        J⟩
    apply Codec.fast_fin _ |>.mono
    diag_bound s [show Nat.clog 2 s.mesoNames ≤ s.loomBudget
        by
            simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames,
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget]]
    have d := h.row_fast.prod P.sep.fast |>.prod Codec.fast_port
    have : V Codec.tiny c.bus.loom.D len ≤ s.B 1
    rw [Codec.len_tiny, Nat.clog_le_iff_le_pow <| by decide]
    exact h.dim.trans Nat.lt_two_pow_self.le
    apply V V Codec.fast_bool.prod F V Codec.fast_word _ prod Codec.fast_bool sum w
        (LE.le.fast_short w this.trans
        (show s.B 1 ≤ s.mesoWidth by diag_bound s).trans Res le_max_right).sum d.prod d mono
    rw [Nat.card_fin]
    diag_bound s [this]
    let := Fintype.ofFinite c.bus.loom.D
    apply V (Nat.Bit.ticket_easy F V h.mark.comp self.self.fst mono (by simp) F V h.label.comp
        self.self.fst mono (by simp) (if · then 1
        else 0) <| by decide).sumElim w (Codec.Emits.dense (ν d h.charge d |>.comp
        self.self.fst |>.mono (by simp)) (μ r d h.charge_small ..) <| by
         rw [← Nat.card_eq_fintype_card]; diag_bound s
          [h.dim]).sumElim le_rfl.emits_socketCharge (ν i V V self.self.prod F Codec.idx.const i
              prod F
              self.nbr i mono <| by decide) mono
    diag_bound s
    apply V (Nat.Bit.ticket_easy Bool.true.bitConst eK Codec.easyId J M 1 <| by decide).inl _ mono
    diag_bound s
  intro x
  have v : P.soup.val x = c.bus.loom.val x
  apply Eq.trans _ F finsum_comp_equiv G Equiv.ofBijective _ (by
    rw [Function.bijective_iff_existsUnique]
    intro mk m hm
    obtain ⟨«W»,_,g,H,rfl,h⟩ := P hr hm
    let receipt r hb mk hv receipt _ _ hu := P.lift_neat h hm.toChecks
    use .«mk» _ hv,Subtype.ext hb,μ m' hm' Subtype.ext <| hu _ m'.property
        <| congrArg Subtype.val hm': Function.Bijective P.flatten
        )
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
      B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  have ev : B.loom.val x = S c B.gate.bundleValue B.kit G s.query x c F s.shift c.1
  have auxLemma (t : B.Deal x) :
    B.loom.Valid x F B.records t ↔ B.Accepted t
  have auxLemma :
    B.Accepted t ↔ Q d V V B.records t map B.loom.charge sum d ≤ 0
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted, CostGate.Accept,
      Multiset.sum_map_add, B.sum_bonus, B.sum_cost,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset, ←
      add_sub_assoc, sub_nonpos]
  use ν hv auxLemma.mpr hv.charges
  intro ha
  let receipt size lo hi := c.bounds _ tot _ _ F s.shift_nonpos t.1.1 t.2 ha
  obtain ⟨«V»,_,f,«G»,hf,hg⟩ := B.correct.neat ..
  exact receipt ⟨B.marks t ν r (r.1,r.2.1), auxLemma ha,
    by simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records] using size.trans (by
        diag_bound s : _ ≤ s.loomCap), lo.trans_eq V ex t symm,
            ex t R hi⟩ «V» receipt _ f receipt «G» hf hg.woven
  let g (t : {t  // B.Accepted t}) : B.loom.Config x :=
    mk _ auxLemma _ |>.mpr t.2
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val, ← finsum_comp_equiv G
      Equiv.ofBijective _ (by
    constructor
    rintro ⟨t,ht⟩ ⟨t',ht'⟩ e
    apply Subtype.ext
    have h : B.records t = B.records t' := congrArg Subtype.val e
    have read «u»  «p» :
        (B.records «u» |>.filter ν r r.1.1 = «p»).map Prod.snd = V «u».2 «p» rows
    rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum,
        Finset.sum_eq_single_of_mem «p» <| Finset.mem_univ _] <;> simp
        +contextual [Multiset.filter_map, Function.comp_def,
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]
    have he «p» : V t.2 «p» rows = V t'.2 «p» rows
    rw [← read, ← read, h]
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
    exact congrArg eK Sigma.mk <| funext J w Nat.Knit.Cfg.ext he
    intro mk m hm
    obtain ⟨t,rfl⟩ := P B.correct.extract hm
    exact .intro ⟨t, auxLemma _ hm⟩ rfl : Function.Bijective g),
      finsum_eq_sum_of_fintype]
  refine Eq.trans (Finset.sum_subtype (Finset.univ.filter B.Accepted) (by simp) J w B.loom.term
      B.records).symm J
  rw [Finset.sum_filter,Fintype.sum_sigma]
  congr with c
  apply Finset.sum_congr
  ext
  simp
  intro t _
  simp_rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term, ex,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records, ←
      Multiset.coe_mapAddMonoidHom, map_sum,
      Multiset.coe_mapAddMonoidHom]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl
  rw [(by
    rw [Fintype.sum_prod_type]
    simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.val,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Host.pinCounts,
        finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query, hv, s.ask_inj.eq_iff,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl : F.val x = S b 2 ^ s.shift b.1 *
      T (∏ «p», a.value W s.query x b «p» : ) ℝ), v, ev,
    show 1/4 = Nat.diagonalErr 2 by norm_num [Nat.diagonalErr]]
  apply Real.Near.sum_budget («k» :=
      s.N * s.B PhaseA.z) Local a c.near _ tot _ _ F s.shift_nonpos a.1
  have := Fintype.card_le_of_injective _ F s.query_inj Bool.false
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm s.arity] at this
  exact this.trans G Nat.pow_le_pow_right (by decide) eK s.arity_bound.mul_le_mul_left
  diag_bound s
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

variable {Key Row Job : Type*}
/-- Multiset fiber at a tag. -/
def _root_.Function.jobsFiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s «k» := s.filter (tag · = «k»)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

section
variable {A}
/-- Map to additive total of row contributions. -/
def _root_.Function.jobsTotal [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := s.map f |>.sum
  map_zero' := by simp
  map_add' := by simp

theorem _root_.Jobs.total_apply [AddCommMonoid A] (f : Row → A) s :
    f.jobsTotal s = V s.map f sum := rfl

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def _root_.Function.Distinct (key : Job → Key) («p» : Finset Job)  :=
  Function.Injective fun i : «p» => key i.val

variable (State : Job → Type*)
abbrev _root_.Function.jobsChoices («p» : Finset Job) := (j : «p») → State j.val

variable {State}
def _root_.Finset.jobsAggregate (emit : (j : Job) → State j → Multiset Row)
    «p» (c : Function.jobsChoices State «p»)  := S j emit j.val F c j

variable (key : Job → Key) (tag : Row → Key) (emit : Q j State j → Multiset Row)
structure _root_.Jobs.Faithful where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : Q j Q s emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : Q j Function.Injective <| emit j

variable {key tag emit} (h : Jobs.Faithful key tag emit)
include h
/-- A fiber of the aggregate contains exactly the jobs of its key. -/
theorem _root_.Jobs.Faithful.grouped «p» c «k» :
    tag.jobsFiber W Finset.jobsAggregate emit «p» c «k» = S j if key j.val = «k» then emit _ <| c j
        else 0 := by
  rw [Finset.jobsAggregate, map_sum, Finset.sum_apply]
  apply rfl.sum_congr
  intro j _
  split
  next e => exact Multiset.filter_eq_self.mpr μ r hr P h.tagged _ hr R e
  next e => exact Multiset.filter_eq_nil.mpr μ r hr P h.tagged _ hr ▸ e

theorem _root_.Jobs.Faithful.read {«p» } (hp : key.Distinct «p») c j :
    tag.jobsFiber G p.jobsAggregate emit c F key j.val = emit j.val F c j := by
  rw [h.grouped, Finset.sum_eq_single_of_mem j <| Finset.mem_univ _, ite_eq_left rfl]
  exact J P hi ite_eq_right <| by tauto

/--
Re-index an aggregate sum.
For each profile passing the external `outer` test, sum over
executions passing the `inner` test. `test` must certify this split
of validity for each profile (with distinct keys) and execution.
-/
theorem _root_.Jobs.Faithful.tally [Finite Job] [Finite.Each State] {«R» } [AddCommMonoid «R»]
    (f : Multiset Row → «R») (valid : Multiset Row → Prop) (outer : Finset Job → Prop)
    (inner : («p» : Finset Job) → Function.jobsChoices .. → Prop)
    (localize : J Q m valid Q «k» tag.jobsFiber m «k» ≠ 0 →
      E j key j = «k» ∧ E s emit j s = tag.jobsFiber m «k»)
    (distinct : J Q «p» outer key.Distinct «p»)
    (test : J Q «p» key.Distinct Q c valid G p.jobsAggregate emit c ↔ outer «p» ∧ inner «p» c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ «p» : {«p» // outer «p»}, ∑ᶠ c : {c // inner p.val c},
          f G p.val.jobsAggregate emit c.val := by
  have auxLemma' {«p» } hp  c j :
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
    -- The aggregate determines the profile, then all job executions.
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
       rw
        [hc,hc,show key i.val = _ from he]
    use «p», this, c, auxLemma J
    funext «k»
    by_cases hk : ∃ i : «p», key i.val = «k»
    obtain ⟨i,rfl⟩ := hk
    exact h.read this .. R hc i
    simp [h.grouped, not_exists.mp hk]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := G localize m hm «k» hm'
    apply hk
    use mk j by simp [«p»,hj']
    let mk o i := test «p» this c hm
    exact .intro ⟨.«mk» «p» o,c,i⟩ rfl) |>.symm.trans
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite <| State j
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

/-! ## Profiles of capsules -/

end
/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
@[ext] structure _root_.Nat.Capsule (Key Packet : Type*) bound where
  key : Key
  index : Fin bound
  packets : Fin u index.val → Packet

variable {Packet b}
abbrev _root_.Nat.Capsule.length («C» : Nat.Capsule Key Packet b) := u C.index.val

abbrev _root_.Finset.capsuleVolume («p» : Finset <| Nat.Capsule Key Packet b) :=
    ∑ j : «p», j.val.length

instance [Finite Key] [Finite Packet] : Finite <| Nat.Capsule Key Packet b :=
  by
  apply Finite.of_injective (β := Key × Σ i , Fin u i.val → Packet) ν «C» fee C.key G .«mk» C.index
      C.packets
  rintro ⟨⟩ ⟨⟩ h; simp_all

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I] {A}
theorem _root_.Recut.total_contents [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    f.jobsTotal v.contents = S i V v i elim 0 f := by
  rw [Function.contents, map_sum]
  congr with i
  cases v i <;> simp [Jobs.total_apply]

theorem _root_.Recut.prod_contents [CommMonoid A] (f : α → A) (v : I → Option α) :
    V v.contents.map f prod = ∏ i, V v i elim 1 f := Recut.total_contents (A := Additive A) ..

variable [LinearOrder I] [LinearOrder F Option α] {v «w» : I → Option α} (hv : Monotone v) (hw :
    Monotone «w») (he : v.contents = «w».contents)
include hv hw he
theorem _root_.Monotone.contents_inj_aux i : «w» i ≤ v i := by
  have auxLemma {A } [AddCommGroup A] (f : Option α → A) : S i f F v i = S i f F «w» i
  let g x := f F Option.some x - f Option.none
  have h («u» : I → Option α) : S i f F «u» i - ∑ _ : I, f Option.none = g.jobsTotal «u».contents
  rw [Recut.total_contents, ← Finset.sum_sub_distrib]
  congr with i
  cases «u» i <;> simp [g]
  grind
  by_contra! hi
  let f x : ℤ := if v i < x then 1 else 0
  suffices S j f _ < S j f F «w» j by
    rw [auxLemma ] at this
    omega
  apply Finset.sum_lt_sum _ receipt i eK Finset.mem_univ by grind
  intro j _
  unfold f
  have := le_total j i
  split_ifs <;> grind [Monotone]

def _root_.Monotone.contents_inj :=
  funext ν i le_antisymm W hw.contents_inj_aux hv he.symm i W hv.contents_inj_aux hw he i

omit hv hw he in
theorem _root_.Multiset.exists_contents_eq m : m.card ≤ Fintype.card I → ∃ v : I → Option α,
    Monotone v
    ∧ Function.contents v = m :=
  by
  intro h
  let mk v hv := m.exists_contents _ h
  let := Fintype.orderIsoFinOfCardEq I rfl |>.symm
  use (v ∘ Tuple.sort v) ∘ this.toEquiv, Tuple.monotone_sort v |>.comp this.monotone
  exact this.toEquiv.sum_comp (ν i v (Tuple.sort v i) |>.elim ..) R Equiv.sum_comp (Tuple.sort
      v) (ν i v i |>.elim ..) R hv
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

/-! ## Canonical serialization of sparse vectors -/

variable {«C» : Type} {n b}
/-- Summary of a packet list. -/
def _root_.Function.sparseSummary (f : Fin n → «C» × Nat.Signed b)  := S i Int.postAt J mk f i (f
    i).2.val

section
variable [LinearOrder «C»] (f : Fin n → «C» × Nat.Signed b)
def _root_.Function.Sorted :=
  (Q i (f i).2.val ≠ 0) ∧ StrictMono J T f

variable {f} (hf : f.Sorted)
include hf
theorem _root_.Function.Sorted.read i : f.sparseSummary J mk f i = (f i).2.val := by
  simp [Function.sparseSummary,  Diagonal.postAt_apply, hf.2.injective.eq_iff]

/-- The coordinate sequence maps onto the nonzero support. -/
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
  rw [← hq.congrFun a.val]
  simp only [Function.sparseSummary, Finset.sum_apply]
  exact Finset.sum_eq_zero Local i ite_eq_right ν e hn mk i Subtype.ext e.symm

/-! ## Public summary coordinates -/

end
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
/-- Fan-in budget for local recognition before the recut. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutWidth := s.B 1000

/-- Cost budget for local recognition before the recut. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutFuel := s.B <| 10^200

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter extends s.Soup where
  small : toSoup.SmallA
  data : toSoup.FastData s.recutWidth s.recutFuel

/-- Group row-count bound. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutBlock := s.B <| 10^950

/-- Upper bound on packets per group. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.packetLimit := s.B <| 10^960

/-- Bit length budget for packet amounts. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.amountFuel := s.B <| 10^220

/-- Total volume (number of packets) budget. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutQuota := 3 * M s.N F s.B C
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' := s.packetLimit.Fin

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index'.recutSlots {s } (n :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' s) := Fin u n.val

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev _root_.Recut.Extra := Option Bool

def _root_.Int.recutExtra (c e ne : ℤ) : FnZ Recut.Extra
  | Option.none => c
  | Option.some Bool.true => e
  | Option.some Bool.false => ne

/-- Expose a constant and a signed pair in three public coordinates. -/
theorem _root_.LE.le.emits_extra {σ «w» «k» D } {f : FnZ σ}
    «u»: u.natAbs ≤ J B «k» → D.Digits «w» «k» f → (Q a V f a natAbs ≤ J B «k») →
        Codec.bool.option.Emits «w» D
        M B «k» 2 B «k» 3 ν a Int.recutExtra «u» F f a <| -f a :=
  by
  intro hu hf hb
  refine .dense J J J
  rintro (_|_|_)
  exact Int.digitsConst _
  exact hf.neg _ hb
  exact hf.mono <| by grind
  rintro a (_|_|_) <;> apply le_trans _ <| Nat.pow_le_pow_right (by
      decide) <| Nat.le_add_right .. R Nat.le_mul_of_pos_right _ <| by omega
  assumption
  rw [Int.recutExtra, Int.natAbs_neg]; tauto
  tauto
  exact Nat.le_add_left .. R Nat.le_mul_of_pos_left _ <| by omega

/-- Supply a fixed charge from one pid. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once {«C» : Type} (v : FnZ «C») («p»
    : s.pid)  :=
  if «p» = Function.const _ Bool.false then v else 0

variable {s} (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public := A.Coord ⊕
    Recut.Extra

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow :
    A.Row → FnZ A.Public := ν r Sum.elim F A.charge r <| Int.recutExtra 1 F A.exp r <| - A.exp r

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold :
    FnB A.Public := Sum.elim A.threshold Bool.false

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum :=
    A.publicRow.jobsTotal

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq m :
    A.publicSum m =
    Sum.elim F A.charges m (Int.recutExtra m.card F A.exponent m <| - A.exponent m) := by
  change V m.map _ sum = _
  funext a
  rcases a with _ | _ | (_ | _) <;>
    simp [Pi.multiset_sum_apply, Function.comp_def,
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges, Int.recutExtra,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent]

set_option exponentiation.threshold 6000

variable (A : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets  := Int.recutExtra
    J M A.cap 0 <| - s.D

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt : s.pid → Bool →
    FnZ A.Public :=
  μ «p» b Sum.elim G A.extCharge «p» b G s.once A.offsets «p»

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.hot : A.Public := .inr <|
    Option.some Bool.true

/-- Test a public summary against the exterior data. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Admits (x : s.Input) (q :
    FnZ A.Public)  :=
  Q a q a + S «p» A.publicExt «p» F x «p» a ≤ V A.publicThreshold a toNat

/-! ## Profiles -/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Packet := A.Public ×
    s.amountFuel.Signed

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Job :=
    s.packetLimit.Capsule A.Key A.Packet

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Profile := Finset A.Job

variable (j : A.Job)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary :=
    j.packets.sparseSummary

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.net («p» : A.Profile)  :=
    ∑ j
    : «p», A.summary j.val

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature «p» := A.net «p»
    A.hot

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Allowed x («p» :
    A.Profile)  where
  distinct : Nat.Capsule.key.Distinct «p»
  volume : p.capsuleVolume ≤ s.recutQuota
  admits : A.Admits x <| A.net «p»

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicCodec : Codec
    A.Public := A.data.coord.sum Codec.bool.option

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packetCodec : Codec
    A.Packet := A.publicCodec.prod <| Nat.codecSigned _

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Vec := s.recutBlock.Fin
    → Option A.Row

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Sorted :=
  letI := A.publicCodec.order
  j.packets.Sorted

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Ordered (v : A.Vec)  :=
  letI := A.data.row.option.order
  Monotone v

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pure «k»  (v : A.Vec)  :=
    J Local r v.contents A.key r = «k»

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pass v   :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum v.contents = A.summary j

abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.State j := {v // A.Pass
    j v}

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit (v : A.State j) :=
    v.val.contents

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sorted_load {j } :
    A.Sorted j → Function.diagonalLoad F A.summary j = j.length := ν h letI := A.publicCodec.order
  V Nat.card_congr (h.index _ rfl).symm.toEquiv trans eK Nat.card_fin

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
    have  := Fin.ext <| Nat.succ.inj (by rw [← A.sorted_load hi, he, A.sorted_load hj] :
        i.length =
      j.length)
    rcases i
    cases this
    cases this
    let := A.publicCodec.order
    apply congrArg
    funext l
    unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary at he
    have := congrArg (· l |>.val) (Subsingleton.elim .. : hi.index _ he = hj.index _ rfl)
    refine Prod.ext this <| Subtype.ext J
    rw [← hi.read, ← hj.read, he]
    tauto
  inj j v «w» e :=
    letI := A.data.row.option.order
    Subtype.ext G v.property.2.1.contents_inj w.property.2.1 e

/-! ## Factorization of the starting value -/

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.factor j   := ∑ᶠ v ,
    A.weights G A.emit j v

/-! ## Encoding budget and profile entropy -/

section
variable (s)
/-- Bits per packet slot. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape := s.B <| 10^230

/-- Compression budget exponent. -/
def _root_.Recut.recutIndex := OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 2

/-- Total bits budget. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutVolume := s.N * s.B
    Recut.recutIndex

end
variable (n : s.Index')
/-- Terminals for a job of this length. -/
def _root_.Fin.recutTerminals := u n.val * s.recutTape

theorem _root_.Recut.terminals_pos : OVal n.recutTerminals := Nat.mul_pos eK Nat.succ_pos <|
    s.B_pos _

abbrev _root_.Fin.Terminals := n.recutTerminals.Fin

def _root_.Fin.recutTerminal : n.recutSlots × s.recutTape.Fin ≃ n.Terminals :=
  by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_terminals {x «p» } :
    A.Allowed x «p» → ∑ j : «p», j.val.index.recutTerminals ≤ s.recutVolume
    := by
  intro h
  simp only [Fin.recutTerminals, ← Finset.sum_mul]
  change p.capsuleVolume * s.recutTape ≤ _
  diag_bound s [h.volume]

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.public_fast :
    A.publicCodec.Fast s.recutWidth p s.B 10^210 :=
  by
  apply A.data.coord_fast.sum Codec.fast_bool.option |>.mono
  diag_bound s

theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packet_fast :
    A.packetCodec.Fast s.recutWidth p s.B 10^225 :=
  by
  apply V A.public_fast.prod eK Codec.fast_signed mono
  diag_bound s

/-- Serialize the key again for each packet, padding with zeros. -/
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.word «k» «p»   :=
  let := A.data.key.prod A.packetCodec
  this.patch F this.intoFin (by
    apply A.data.key_fast.prod A.packet_fast |>.mono
    diag_bound s : A.data.key.prod A.packetCodec |>.Fast F
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutWidth s <|
        OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape s).len_le («k», «p»)

def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits t   :=
  let := Fin.recutTerminal _ |>.symm t
  A.word j.key F j.packets this.1 this.2
