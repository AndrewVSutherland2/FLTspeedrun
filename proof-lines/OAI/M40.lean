-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
set_option exponentiation.threshold 6000
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {σ α w k} {c : Codec α} {d : Codec σ} {f p q}
theorem _root_.Function.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun ξ₁ => Nat.Bit.input <| .intro ξ₁ rfl
section
variable (h : c.Easy w (d.ofFn f) q _root_.id)
include h
lemma _root_.Codec.Easy.decoder :
    ∃ g, (Codec.word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [d.pull_src.infer1.symm] at h
  choose t ht he using (h · |>.extend)
  use fun y i => t i y, ht, by grind
lemma _root_.Codec.Easy.injective : f.Injective := by
  obtain := h.decoder
  exact fun _ _ e => c.inj (by grind)
end
theorem _root_.Codec.Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R r} (hr : w.Test c.src r R) : w.Test d.src (c.len * q + (k
        + r + d.len * (p + 2) + 2)) fun y =>
        ∃ x, f x = y ∧ R x := by
  let ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ Codec.word.infer1.ofFn g
  have : Codec.word.infer1 |>.Easy w T 0 g := fun i =>
    Nat.Makes.more (Function.from_input.infer2 i) Set.subset_union_right
  choose out ho he using (hf · |>.extend_src)
  apply Nat.Makes.range hg |>.keep.trans
  apply
    hc.test_exists hr |>.rewire (u := g) this |>.and
          (by
            exact
              Nat.Test.all fun i =>
                (by simpa using ho i |>.comp (c := Codec.word c.idx) (y := g) this :).eq (l := 0)
                  ((Nat.Makes.more (d.easyId i)) Set.subset_union_left) :
            Nat.Test w T (d.len * (p + 2)) fun y => ∀ i, out .. = d.val y i) |>.congr
        .. |>.mono
  omega
  intro
  constructor
  intro ⟨⟨x, hx, h⟩, h'⟩
  use x, d.inj (by grind)
  grind
variable {I : Type} (e : c.idx ↪ I)
def _root_.Codec.patch (c : Codec α) (e : c.idx ↪ I) x :=
  Function.extend e (c.val x) Bool.false
theorem _root_.Function.Embedding.patch_apply x i : c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem _root_.Eq.patch_injective : Function.Injective <| c.patch e := fun _ _ h =>
  c.inj (funext fun i => by simp [← e.patch_apply, h])
variable (c)
def _root_.Codec.intoFin {n} (h : c.len ≤ n) :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable (c₁ : Codec σ) {c}
theorem _root_.Codec.Easy.patch [Finite I] {S : Signals σ} (h : c.Easy w S k p)
    (e : c.idx ↪ I) : Codec.word _ |>.Easy w S k (c.patch e <| p ·) := fun j => by
      by_cases hj : j ∈ Set.range e
      obtain ⟨i, rfl⟩ := hj
      exact h.infer1.congr fun _ => Function.Embedding.patch_apply.infer3.symm
      exact
        Bool.false.bitConst.congr fun _ =>
          Function.extend_apply'.infer1 (fun _ => Bool.false) _ hj |>.symm
abbrev _root_.Nat.jointPairsScript k q :=
  Fin k → Fin q → Bool
theorem _root_.LE.le.helpers {D} (hq : Max.max 4 w ≤ q) (h : w.Makes p k D) (I : Type) :
    ∃ H : σ → Nat.jointPairsScript ..,
      ∀ E : I → Set σ,
        (∀ i j, E i ∩ E j |>.Nonempty) →
          ∀ x,
            (∀ b ∈ p.diagonalAvailable, ∃ i, ∀ t ∈ E i, b t = b x) →
              ∀ y : k.jointPairsScript q,
                (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
                  H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h
  rename_i h
  use Bool.false, fun E hE x hx y hy => ⟨funext fun l => ?_, by solve_by_elim⟩
  let ⟨i, hi⟩ := hy l
  let ⟨t, ht, _⟩ := hE i i
  tauto
  rename_i hn A hA f _ ih
  let ⟨H, hH⟩ := ih
  let := Codec.word.infer1.patch (Fin.castLEEmb (hn.trans hq))
  use fun x => Fin.cons (this fun xc => A xc x) <| H x
  intro E hE x hx y hy
  let ⟨j, hj⟩ := hy 0
  have ha t ht := by
    funext a
    let ⟨i, hb⟩ := hx _ <| hA a
    obtain ⟨u, hu, hui⟩ := hE ..
    exact
      Trans.trans (Eq.patch_injective.infer1 ((hj t ht).trans (hj u hu).symm) a) (hb u hui)
  rw [available_insert] at hH
  let ⟨he, h⟩ :=
    hH E hE x
      (by
        rintro _ (rfl | hb)
        tauto
        tauto)
      _ fun l => hy l.succ
  refine .intro ?_ h
  simp [(by
        let ⟨t, ht, _⟩ := hE j j
        exact congrArg this (ha t ht) |>.symm.trans (hj t ht) : this ?_ = y 0),
    he]
  exact Fin.cons_self_tail y
def _root_.Codec.jointPairsView : σ → k.jointPairsScript q → c₁.idx ⊕ Fin k → FnB q.Fin :=
  fun x => Sum.elim fun i _ => c₁.val x i
def _root_.Codec.jointPairsCount k :=
  Nat.card <| (c₁.idx ⊕ k.Fin) × (c₁.idx ⊕ Fin k)
def _root_.Codec.jointPairsWidth k q :=
  Nat.clog 2 (c₁.jointPairsCount k) + (q + q)
def _root_.Codec.jointPairsPair k :
    Fin (c₁.jointPairsCount k) ≃ (c₁.idx ⊕ k.Fin) × (c₁.idx ⊕ k.Fin) :=
  Finite.equivFin.infer1.symm
abbrev _root_.JointPairs.queryCodec k q :=
  (Nat.codecFin (c₁.jointPairsCount k)).prod ((Codec.word q.Fin).prod (Codec.word (Fin q)))
variable {c₁}
def _root_.LE.le.jointPairsRequest (hn : c₁.jointPairsWidth k q ≤ w) x y i :=
  JointPairs.queryCodec.infer3 |>.patch
    (JointPairs.queryCodec.infer3.intoFin
      ((by norm_num [Codec.jointPairsWidth] : (JointPairs.queryCodec c₁ k q).len = _).le.trans
        hn))
    (i, c₁.jointPairsView x y (c₁.jointPairsPair k i).1,
      c₁.jointPairsView x y (c₁.jointPairsPair k i).2)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Function.RealizationLoom {α : Type} {b} (lab : α → Fin b → Bool) (wt : FnZ α) n
    m where
  le : b ≤ m + 1
  Word : Type
  [finite : Finite Word]
  ok : Fin _ → Fin _ → Word → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n + 1) → Word
  col : α → Fin _ → Word
  inj : row.Injective
  valid : ∀ a i j, ok i j (row a i) <| col a j
  onto : ∀ u v, (∀ i j, ok i j (u i) <| v j) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (le.castLE j)) = lab a j
attribute [instance] Function.RealizationLoom.finite
variable {n m b}
abbrev _root_.Nat.loomGridV n m :=
  Fin (n + 1) × Fin (m + 1)
def _root_.LoomGrid.turn : Dart (n.loomGridV m) → Dart (Nat.loomGridV n m)
  | ((i, j), 0) => i.cases ((0, j), 0) fun i => ((i.castSucc, j), 2)
  | ((i, j), 1) => j.lastCases ((i, m.last), 1) fun j => ((i, j.succ), 3)
  | ((i, j), 2) => i.lastCases ((n.last, j), 2) fun i => ((i.succ, j), 0)
  | ((i, j), 3) => j.cases ((i, 0), 3) fun j => ((i, j.castSucc), 1)
attribute [local simp] LoomGrid.turn
def _root_.Nat.loomGridGrid n m : Map <| Nat.loomGridV n m :=
    .mk LoomGrid.turn fun ⟨⟨i, j⟩, p⟩ => by
    fin_cases p
    cases i using Fin.cases <;> simp
    cases j using Fin.lastCases <;> simp
    cases i using Fin.lastCases <;> simp
    cases j using Fin.cases <;> simp
@[simp]
theorem _root_.LoomGrid.flip : (Nat.loomGridGrid n m).flip = LoomGrid.turn :=
  rfl
def _root_.LE.le.loomGridStart : b ≤ m + 1 → b.Fin → Nat.loomGridV n m := fun hb k =>
  (0, hb.castLE k)
def _root_.Nat.loomGridV.loomGridTerminal b (v : Nat.loomGridV n m) : Option <| Fin b :=
  if h : v.1 = 0 ∧ _ then Option.some ⟨v.2, h.2⟩ else Option.none
theorem _root_.LE.le.terminal_iff hb (v : Nat.loomGridV n m) k :
    v.loomGridTerminal b = Option.some k ↔ v = LE.le.loomGridStart hb k := by
  grind [Nat.loomGridV.loomGridTerminal, LE.le.loomGridStart]
theorem _root_.LE.le.loomGridPanel (hb : b ≤ m + 1) :
    (Nat.loomGridGrid n m).Panel (Nat.loomGridV.loomGridTerminal b)
    where
  preconn := by
    have h i j : (n.loomGridGrid m).Reach 00 (i, j)
    induction i using Fin.induction
    induction j using Fin.induction
    rfl
    rename_i j ih
    apply ih.trans
    simpa using Nat.loomGridGrid.infer2 |>.reach_flip ((0, j.castSucc), 1)
    rename_i i ih
    apply ih.trans
    simpa using Nat.loomGridGrid.infer2 |>.reach_flip ((i.castSucc, j), 2)
    exact fun ij iq' => h.infer2 |>.symm.trans h.infer2
  each k := by simp [hb.terminal_iff]
  stub := by
    simp_all [Nat.loomGridV.loomGridTerminal]
  disk_of r
    hr := by
    rw [funext fun k => hb.terminal_iff.infer2.mp (hr k)]
    have sweep {m} (u r d l : Fin _ → Map.Plane) :
      (∀ j, u j + r j + d j + l j = 0) →
        (∀ j : m.Fin, l j.succ = -r j.castSucc) →
          r (Fin.last m) = 0 →
            (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
              ∑ j, List.mapArea [u j, r j, d j, l j] =
                List.mapArea (List.ofFn u ++ (List.ofFn d).reverse) :=
                    fun closed adjacent right => by
                  induction m
                  have hs : 0 = r 0 := right.symm
                  swap
                  rename_i ih
                  let ⟨hs, ha⟩ := ih _ _ _ _ (closed ·.succ) (fun j => adjacent j.succ) right
                  rw [adjacent, add_neg_eq_zero] at hs
                  simp at hs
                  rw [Fin.sum_univ_succ, ha]
                  all_goals
                    constructor <;>
                        simp [Map.area_cons, Map.area_append, hs.symm,
                          closed 0 |>.eq_neg_of_add_eq_zero_right, Map.Plane.wedge] <;>
                      ring
    intro u hu
    let A i p := List.mapArea (List.ofFn fun j => u ((i, j), p))
    have hrow i : ∑ j, u.vertexArea (i, j) = A i 0 - A i 2
    obtain ⟨hs, ha⟩ :=
      sweep.infer2 _ _ fun j => by simpa [Fin.sum_univ_four] using hu.sum (i, j)
          (fun j => by simpa using hu.neg ((i, j.castSucc), 1) (by simp)) <|
        hu.zero ((i, m.last), 1) (by simp) (by simp)
    rw [hu.zero.infer1 (by simp) (by simp), add_zero, List.sum_append] at hs
    simp [-List.ofFn_succ, Map.area_append, hs.eq_neg_of_add_eq_zero_left] at ha
    rwa [sub_eq_add_neg]
    have hstep (i : n.Fin) : A i.castSucc 2 = A i.succ 0
    unfold A
    rw [Map.area_map_neg.infer1.symm, List.map_ofFn]
    congr 2
    refine funext fun j => .symm ?_
    simpa using hu.neg ((i.castSucc, j), 2) (by simp)
    have pref {b t} f (hb : b ≤ t) (h : ∀ j, b ≤ j.val → f j = 0) :
      List.mapArea (List.ofFn f) = List.mapArea (List.ofFn (f <| Fin.castLE hb ·))
    obtain ⟨k, rfl⟩ := hb.exists_eq_add_of_le
    simp [List.ofFn_add, h, Map.area_append]
    rw [Map.totalArea_eq, Fintype.sum_prod_type]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc.infer1,
      (Eq.trans (pref _ Nat.zero_le.infer1 fun j _ => hu.zero _ (by simp) (by simp)) (by simp) :
        A _ 2 = 0)]
    simp_all
    apply pref.infer1
    intros
    apply hu.zero _ _ (by simp)
    simp [LE.le.loomGridStart]
    grind
variable {α} {lab : α → Fin b → Bool} {wt} (L : lab.RealizationLoom wt n m)
abbrev _root_.Function.RealizationLoom.loomGridState (v : Nat.loomGridV ..) :=
  { q : L.Word × L.Word // L.ok v.1 v.2 q.1 q.2 }
def _root_.LoomGrid.name {X : Type} [Finite X] :=
  Finite.equivFin X |>.toEmbedding.trans Fin.valEmbedding
def _root_.Function.RealizationLoom.loomGridLabel {v} (s : L.loomGridState v) (p : Port) :=
  if p = 0 ∨ p = 2 then LoomGrid.name s.val.2 else LoomGrid.name s.val.1
def _root_.Function.RealizationLoom.loomGridRule : n.loomGridV m → LocalRule := fun v =>
  .mk (L.loomGridState v) (fun s p => (L.loomGridLabel s p, L.loomGridLabel s p))
    fun s => if v = (0, 0) then L.score s.val.2 else 1
def _root_.Function.RealizationLoom.loomGridSlab : b.Slab :=
  .mk _ _ _ L.le.loomGridPanel L.loomGridRule fun _ s => L.bit s.val.2
def _root_.Function.RealizationLoom.loomGridRun (a : α) v : L.loomGridState v := .mk
    (L.row .., L.col ..) <| L.valid a ..
theorem _root_.Codec.Fast.slab {α} {c : Codec α} {w k b} (h : c.Fast w k) {lab}
    (hl : Codec.word _ |>.Easy w c.src k lab) {wt} (hw : c.src.Digits w k wt) (hs : (∀ a, |wt a|
        ≤ 1)) : ∃ s : Nat.Slab b,
          s.Small ((b + k + 6) ^ 4) (2 * w + 16) ∧
            ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  let m := (2 + b + 1) * (k + 1)
  have hb : b ≤ m + 1 := by grind
  have : ∃ L : lab.RealizationLoom wt m m, Nat.card L.Word ≤ 2 ^ (Max.max 4 w + 4)
  let e := c.intoFin <| show c.len ≤ m + 1 by have := h.len_le; unfold m; nlinarith
  let f := hb.castLEEmb
  let z a : Nat.Signed 0 := ⟨wt a, by grind⟩
  let out a := Sum.elim ((Nat.codecSigned 0).val (z a)) <| lab a
  have bits i : w.Bit c.src k fun xc => out xc i := by cases i <;> tauto
  let ⟨D, hD, sub⟩ := (Nat.Makes.range bits).extend c.coords_pull_val.symm.subset
  obtain ⟨H, force⟩ :=
    le_rfl.helpers
      ((h.test.bit.union hD).mono
        (by simp [m]; nlinarith : k + Nat.card (Fin 2 ⊕ Fin b) * k ≤ m + 1))
      _
  let r a i := (H (c.val a) i, c.patch e a i, Codec.word.infer1 |>.patch f (lab a) i, z a)
  have input a i : (r ..).2.1 = c.val a i := Function.Embedding.patch_apply.infer3
  use
    .mk hb _ (fun i j u v => ∃ a, r a i = u ∧ r a j = v) (fun v => v.2.2.1) _ (fun v =>
      v.2.2.2.property) r r (fun a b he => c.inj <| funext fun i => by rw [← input, he, input])
      (fun a _ _ => ⟨a,rfl,rfl⟩) ?_ (fun _ _ => rfl) fun _ _ =>
        Function.Embedding.patch_apply.infer3,
    by
    have : _ ≤ Nat.card (Fin 2 → Bool) :=
      Nat.card_le_card_of_injective.infer1 (Nat.codecSigned 0).inj
    simp [Nat.card_prod, pow_add] at this ⊢
    omega
  intro u v huv
  have :=
    funext fun i => by
      exact (huv i i).elim fun a ⟨x, y⟩ =>
        x.symm.trans y
  subst v
  let E i := {x | ∃ a, c.val a = x ∧ r a i = u i}
  have inter i j : E i ∩ E j |>.Nonempty
  obtain ⟨a, h₁, h₂⟩ := huv ..
  exact .intro _ <| .intro (⟨a, rfl, h₁⟩) ⟨a, rfl, h₂⟩
  let := fun i => (u <| e i).2.1
  obtain ⟨trace, determined⟩ :=
    force E inter this
        (by
          rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
          use e i
          rintro _ ⟨a, rfl, ha⟩
          exact input.infer2.symm.trans (by solve_by_elim)
          tauto)
        _ <|
      @fun i => by
      use i
      rintro _ ⟨a, rfl, ha⟩
      exact congrArg Prod.fst ha
  let ⟨a, ha⟩ :=
    (by
      let ⟨i, hi⟩ := determined _ <| .inl rfl
      obtain ⟨_, ht, ⟨a, rfl, _⟩⟩ := inter i i
      exact decide_eq_decide.mp (hi _ ht) <| by tauto : this ∈ Set.range c.val)
  have agrees j i : ∃ t, r t j = u j ∧ out t i = out a i
  let ⟨d, hd, he⟩ := sub <| Set.mem_range_self i
  let ⟨l, hl⟩ := determined.infer1 <| .inr hd
  obtain ⟨_, ht, ⟨t, rfl, ht'⟩⟩ := inter ..
  use t, ht',
    (he.congrFun t).symm.trans
      (Trans.trans (hl _ ht) (Trans.trans (congrArg d ha.symm) (he.congrFun a)))
  suffices r a = u from ⟨a, this, this⟩
  funext j
  apply Prod.ext _ (Prod.ext ?_ Prod.ext.infer2)
  exact (ha ▸ trace.congrFun j : H _ j = _)
  by_cases hj : j ∈ Set.range e
  obtain ⟨i, rfl⟩ := hj
  rw [input, ha]
  let ⟨t, ht, _⟩ := huv j j
  rw [ht.symm]
  simp [r, Codec.patch, Function.extend_apply' _ _ _ hj]
  by_cases hj : j ∈ Set.range f
  obtain ⟨i, rfl⟩ := hj
  obtain ⟨t, ht, hout⟩ := agrees _ <| .inr i
  exact
    ht ▸
      (Trans.trans (Function.Embedding.patch_apply ..)
        (hout.symm.trans (Function.Embedding.patch_apply (c := Codec.word _) ..).symm))
  let ⟨t, ht, _⟩ := huv j j
  simp [ht.symm, r, Codec.patch]
  erw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
  apply Nat.codecSigned 0 |>.inj
  funext i
  let ⟨t, ht, hout⟩ := agrees j <| .inl i
  exact ht ▸ hout.symm
  refine this.elim fun L hL =>
    ⟨L.loomGridSlab, .mk ?_ fun (v : Nat.loomGridV ..) => ?_, ?_⟩
  change Nat.card (Nat.loomGridV ..) ≤ _
  simp
  erw [sq.infer1.symm, pow_mul.infer1 2 2]
  apply Nat.pow_le_pow_left
  grind
  have hl s p : L.loomGridLabel s p < 2 ^ (2 * w + 16)
  unfold Function.RealizationLoom.loomGridLabel
  split <;>
    exact
      Finite.equivFin _ _ |>.isLt.trans_le
        (hL.trans (Nat.pow_le_pow_right (of_decide_eq_true rfl) (by omega)))
  refine .mk ?_ hl hl ?_
  apply (Subtype.val_injective.card_le_card_of_injective _).trans
  grw [Nat.card_prod, hL, pow_add.infer3.symm]
  exact Nat.pow_le_pow_right two_pos (by omega)
  refine fun s => (?_ : |if v = 00 then L.score s.val.2 else 1| ≤ 1)
  have := L.small
  grind
  intro x
  refine
    .trans (congrArg finsum (Set.indicator_eq_self.mpr ?_).symm)
      (finsum_mem_def.infer2 |>.symm.trans
        ((finsum_mem_range (g := L.loomGridRun) fun a b this =>
              L.inj (funext fun i => congrArg (·.val.1) (this.congrFun (i, 0)))).trans
          (finsum_congr ?_)))
  intro u hu
  have : Nat.loomGridGrid.infer2 |>.Match (L.loomGridRule.messages u) :=
    ite_ne_right_iff.mp hu |>.1.1
  let x i := u (i, 0) |>.val.1
  let y j := u (0, j) |>.val.2
  have hx i j : (u (i, j)).val = (x i, y j) := by
    apply Prod.ext
    induction j using Fin.induction
    rfl
    rename_i t ih
    have := this ((i, t.castSucc), 1)
    swap
    induction i using Fin.induction
    rfl
    rename_i t ih
    have := this ((t.castSucc, j), 2)
    all_goals
      simp at this
      exact Eq.trans (LoomGrid.name.injective (congrArg Prod.fst this)) ih
  obtain ⟨a, hx', hy'⟩ := L.onto x y <| fun i j => by simpa [hx] using (u (i, j)).property
  use a,
    funext <| fun (i, j) =>
      Subtype.ext <| hx i j ▸ congrArg₂ Prod.mk (hx'.congrFun i) (hy'.congrFun j)
  intro a
  simp [show L.loomGridSlab.G.Match (L.loomGridSlab.rule.messages (L.loomGridRun a)) from
        fun ⟨⟨i, j⟩, p⟩ => by
          fin_cases p
          cases i using Fin.cases <;> rfl
          cases j using Fin.lastCases <;>
              simp [Function.RealizationLoom.loomGridSlab] <;>
            rfl
          cases i using Fin.lastCases <;>
              simp [Function.RealizationLoom.loomGridSlab] <;>
            rfl
          cases j using Fin.cases <;> rfl]
  change
    @ite ℤ (∀ v k, Nat.loomGridV.loomGridTerminal b v = Option.some k → L.bit _ = x k)
        Classical.propDecidable.infer1 (∏ᶠ v, if v = (0, 0) then L.score _ else 1) 0 =
      _
  rw [finprod_eq_single.infer2 fun _ hv => hv.ite_eq_right]
  simp_rw [L.le.terminal_iff]
  apply if_congr _ L.score_col.infer2 rfl
  use fun this => funext fun k => L.bit_col.infer2.symm.trans (this _ k rfl)
  rintro rfl v k rfl
  apply L.bit_col
end
section
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {s₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {x₁ : s₁.Input}
  (s₂ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomCap :=
  s₂.N * s₂.B (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10 ^ 20)
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom
    (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  (exp weight : FnZ R)
  weight_bound : ∀ r, |weight r| ≤ 1
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finite
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.finiteD
variable (L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s₁) {V}
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Woven (G : Map V) f :=
  ∀ v, L.test <| G.env f v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Weavable m :=
  ∃ (V : Type) (_ : Finite V) (f : _) (G : Map V), f.multisetTab = m ∧ L.Woven G f
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs (x : s₁.Input)
    (m : Multiset L.R) :=
  (m.filter fun r => L.mark r).map L.label = Function.multisetTab fun p => (p, x p)
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Checks x m where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s₁.loomCap
  lo : -s₁.D ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Valid x m extends
    L.Checks x m where
  weavable : L.Weavable m
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Config x :=
  { m // L.Valid x m }
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term (m : Multiset L.R) :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val x :=
  ∑ᶠ m : L.Config x, L.term m.val
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Neat G
    (f : V → L.R) where
  woven : L.Woven G f
  inj : f.Injective
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s₁.N * s₁.L)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Regular :=
  ∀ x m,
      L.Valid x m →
        ∃ (V : Type) (_ : Finite V) (f : _) (G : Map V),
          f.multisetTab = m ∧ L.Neat G f
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams where
  sep : s₁.MesoScheme
  name : L.R ↪ s₁.mesoNames.Fin
variable (P : L.CutParams) {L}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Alphabet :=
  P.sep.alphabet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Color :=
  L.R × P.Alphabet
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.good
    (e : Env P.Color) :=
  L.test (e.map Prod.fst) ∧ P.sep.test (e.map fun a => (P.name a.1, a.2))
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Row :=
  { e // P.good e }
variable (r : P.Row)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.base :=
  r.val.self.1
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.key :=
  P.sep.key r.val.self.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.sock :=
  r.val.sock
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt :=
  Bool × s₂.pid × Bool
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket :
    ℤ → s₁.pid × Bool → FnZ s₁.Receipt := fun j a =>
  j.postAt (Bool.true, a) + Int.postAt (Bool.false, a) (-j)
variable (L)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money r :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket
      (if L.mark r then 1 else 0) <|
    L.label r
variable (P₁ : L.CutParams) {L}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup :
    s₁.Soup :=
  .mk P₁.Row _ _ (fun r =>
    Sum.elim (L.money (P₁.base r)) (Sum.elim (L.charge (P₁.base r)) (P₁.sock.socketCharge r)))
    (fun p b =>
    Sum.elim
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket (-1) <| (p, b))
      0)
    Bool.false (L.exp ∘ P₁.base) (L.weight ∘ P₁.base) (fun _ => L.weight_bound.infer1) s₁.loomCap
    P₁.key
section
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_charges
    (m : Multiset P₁.Row) :
    P₁.soup.charges m =
      Sum.elim (Multiset.map L.money (m.map P₁.base)).sum
        (Sum.elim (Multiset.map L.charge (m.map P₁.base)).sum
          (m.map P₁.sock.socketCharge).sum) := by
  simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges] using funext fun c =>
      by rcases c with _ | _ | _ <;> simp [Pi.multiset_sum_apply] <;> rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.soup_valid_iff
    x (m : Multiset P₁.Row) :
    P₁.soup.Valid x m ↔ L.Checks x (m.map P₁.base) ∧ Multiset.Bal P₁.sock m := by
  have c :
    (∀ a,
        P₁.soup.charges m a + ∑ p, P₁.soup.extCharge p (x p) a ≤
          P₁.soup.threshold.infer1.toNat) ↔
      L.Inputs x (m.map P₁.base) ∧
        (∀ d, ((m.map P₁.base).map L.charge).sum d ≤ 0) ∧ Multiset.Bal P₁.sock m
  have eqm m :
    (∀ r, (m.map L.money).sum r + ∑ p, r.ticket (-1) (p, x p) ≤ 0) ↔ L.Inputs x m
  have auxLemma (m : Multiset.infer1) j b (a : s₁.pid × Bool) :
    (m.map (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket j)).sum (b, a) =
      m.count a * if b then j else -j
  induction m using Multiset.induction_on
  simp
  rename_i t _ ih
  simp [ih, Multiset.count_cons, add_mul]
  cases b <;> by_cases e : a = t <;>
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket, Int.postAt, e,
      add_comm]
  have ext r :
    ∑ p, r.ticket (-1) (p, x p) =
      ((Function.multisetTab fun p => (p, x p)).map
            (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket (-1))).sum
        r
  simp [Multiset.sum_tab]
  have :
    (m.map L.money).sum =
      (m.filter (L.mark ·) |>.map L.label |>.map <|
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket 1).sum
  simp [Diagonal.sum_filter_post]
  congr
  exact funext fun r => by
    by_cases h : L.mark r <;>
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket, h]
  simp only [this, ext, Prod.forall, auxLemma,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs]
  constructor
  refine fun h => Multiset.ext.mpr fun a => ?_
  have := h Bool.true a.1 a.2
  specialize h Bool.false a.1 a.2
  grind
  grind
  simp only [P₁.soup_charges, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
    Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, eqm, socketCharge_le_iff]
  have : P₁.soup.exponent m = ((m.map P₁.base).map L.exp).sum
  simp
  rfl
  constructor
  rintro ⟨size, lo, hi, charge⟩
  have ⟨i, u, b⟩ := c.mp charge
  use ⟨i, u, by simpa, lo.trans_eq this, this.symm.trans_le hi⟩
  intro ⟨.mk i u size lo hi, b⟩
  constructor
  simpa using size
  linarith
  linarith
  tauto
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.label
    (r : P₁.Row) :=
  r.val.self.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.Certified
    (G : Map V) (f : V → L.R) (c : V → P₁.Alphabet) :=
  ∀ v, P₁.sep.test (G.env (fun u => (P₁.name (f u), c u)) v)
variable {r₁ P₁} {G : Map V} {f} (P₂ : L.CutParams)
theorem _root_.Map.Match.of_match (hg : G.Match (P₁.sock.onPorts r₁)) (hf : (∀ v, P₁.base (r₁ v)
    = f v)) : (∀ v, (r₁ v).val = (G.env fun u => (f u, P₁.label (r₁ u))) v) ∧
          L.Woven G f ∧ P₁.Certified G f (P₁.label ∘ r₁) := by
  have he v : _ = (G.env (fun u => (f u, P₁.label (r₁ u)))) v
  simpa [← hf] using! Map.match_env hg v
  have hb v : P₁.good (G.env (fun u => (f u, P₁.label (r₁ u))) v) := by grind
  use he, (hb · |>.1), (hb · |>.2)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Valid.flatten_valid
    {m : Multiset P₁.Row} : P₁.soup.Valid x₁ m → L.Valid x₁ (m.map P₁.base) := fun h => by
      obtain ⟨W, _, g, rfl⟩ := m.exists_tab
      let ⟨checks, bal⟩ := P₁.soup_valid_iff.infer2 h
      let ⟨H, hH⟩ := bal_tab.mp bal
      exact
        ⟨checks, W,
          ⟨_, _, ⟨H, Multiset.map_tab.infer3 |>.symm, (Map.Match.of_match hH (by simp)).2.1⟩⟩⟩
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.flatten :
    P₂.soup.Config x₁ → L.Config x₁ := fun m => .mk _ m.property.flatten_valid
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.lift_neat
    [Finite V] (h : L.Neat G f) (hchecks : L.Checks x₁ f.multisetTab) : ∃ r,
          (Function.multisetTab r).map P₂.base = f.multisetTab ∧
            P₂.soup.Valid x₁ (Function.multisetTab r) ∧
              G.Match (P₂.sock.onPorts r) ∧
                G.Cut (P₂.name ∘ f) (P₂.key ∘ r) s₁.mesoShrink s₁.mesoSize ∧
                  ∀ m, P₂.soup.Valid x₁ m → m.map P₂.base = f.multisetTab → m = r.multisetTab := by
  have hn := P₂.name.injective.comp h.inj
  let ⟨c, hc, huniq⟩ := P₂.sep.valid G _ hn
  let r v : P₂.Row := ⟨(G.env fun u => (f u, _)) v, h.woven v, hc v⟩
  have hr : G.Match (P₂.sock.onPorts r) := Map.match_env.mpr fun _ => rfl
  have : r.multisetTab.map P₂.base = f.multisetTab := Multiset.map_tab.infer3
  refine .intro r <| .intro this ⟨by grind
      [P₂.soup_valid_iff, bal_tab], hr, ⟨P₂.sep.cut.infer2 hn c hc, ?_⟩⟩
  intro m hm hm'
  obtain ⟨g, rfl, hg⟩ := hm'.exists_tab_of_map_eq
  let ⟨H, hH⟩ := bal_tab.mp (P₂.soup_valid_iff.infer2 hm).2
  let ⟨he, hw, hc'⟩ := hH.of_match hg
  cases h.unique H hw
  have hgc v := huniq.infer1 hc' v
  congr
  grind
end
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.smallA
    (hL : L.Regular) (hd : Nat.card L.D ≤ s₁.B 1) : P₁.soup.SmallA := by
  have aux x m :
    P₁.soup.Valid x m →
      P₁.soup.sparsity m ≤
          s₁.N *
            s₁.B
              (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap) ∧
        ∀ k, (P₁.soup.group m k).card ≤ s₁.mesoSize
  intro hv
  have := hv.flatten_valid
  let ⟨W, _, ⟨f, ⟨G, he, h⟩⟩⟩ := hL _ _ this
  rw [he.symm] at this
  let ⟨r, _, ⟨_, ⟨hg, cut, hu⟩⟩⟩ := P₁.lift_neat h this.toChecks
  cases hu m hv he.symm
  constructor
  refine
    le_trans ?_ (b :=
      (G.cross (P₁.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s₁.N * 2 + G.cross (P₁.key ∘ r) * 2))
      ?_
  let m := r.multisetTab
  let g := P₁.soup.group m
  let q := P₁.key ∘ r
  have cr : Nat.card (Set.range q) ≤ G.cross q + 1
  cases isEmpty_or_nonempty W
  simp
  let f (d : Option { d // q d.1 ≠ q (G.flip d |>.1) }) :=
    Set.rangeFactorization q <| d.elim (Classical.arbitrary W) fun d => d.val.1
  simpa [Map.cross] using
    Nat.card_le_card_of_surjective f <| by
      intro ⟨_, y, rfl⟩
      apply
        h.preconn.infer2 |>.induct (P := fun z => ∃ d, f d = Set.rangeFactorization q z)
          ⟨Option.none, rfl⟩
      intro v i ⟨d, hd⟩
      by_cases hc : q v = q (G.flip (v, i) |>.1)
      exact .intro d <| hd ▸ Subtype.ext hc
      exact ⟨Option.some ⟨G.flip.infer1, by simpa using Ne.symm hc⟩, rfl⟩
  let money k := Function.diagonalLoad ((g k).map (L.money ∘ P₁.base)).sum
  let socket k := Function.diagonalLoad ((g k).map P₁.sock.socketCharge).sum
  let active k := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have : ∑ k, socket k ≤ _ := hg.socketCharge_sparse P₁.key
  have act : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D)
  simpa [active, Finset.sum_filter.infer3.symm] using cr
  have mon : ∑ k, money k ≤ s₁.N * 2
  have : ((m.map P₁.base).map <| Function.diagonalLoad ∘ L.money).sum ≤ s₁.N * 2
  calc
    _ ≤ ((m.map P₁.base).map fun ξ₁ => if L.mark ξ₁ then 2 else 0).sum := by
      apply Multiset.sum_map_le_sum_map
      intros
      unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.money
      split
      exact
        Trans.trans load_add_le.infer2
          (Nat.add_le_add load_postAt_le.infer2 load_postAt_le.infer2)
      simp [*, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket,
        Diagonal.load_zero]
    _ = _ := by
      have := congrArg Multiset.card hv.flatten_valid.inputs
      rw [← Diagonal.sum_filter_post]
      unfold m
      clear * - this
      simp_all [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
  rw [Multiset.map_map] at this
  refine le_trans ?_ this
  apply
    (Finset.sum_le_sum fun k _ => by
        simpa [money] using
          Multiset.le_sum_of_subadditive _ Diagonal.load_zero.le load_add_le
            ((g k).map (L.money ∘ P₁.base))).trans
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group,
    Diagonal.sum_filter_post, ← Multiset.sum_map_sum]
  apply le_trans _ (Nat.add_le_add act (Nat.add_le_add mon this))
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.sparsity,
    finsum_eq_sum_of_fintype, Finset.sum_add_distrib.symm, Finset.sum_add_distrib.symm]
  refine Finset.sum_le_sum fun k _ => (?_ : @ite _ (g k = 0) .. + Function.diagonalLoad
      (P₁.soup.charges (g k)) ≤ _)
  split
  next this =>
    simp [this, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges,
      Diagonal.load_zero]
  next this =>
    let ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero this
    simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group] at hz
    let ⟨hz, hk⟩ := hz
    obtain ⟨v, rfl⟩ := Multiset.mem_tab.mp hz
    have : active k = 1 + Nat.card L.D := ite_eq_left <| .intro v hk
    rw [this, P₁.soup_charges, Diagonal.load_sum_elim, Diagonal.load_sum_elim, Multiset.map_map,
      add_add_add_comm 1, add_assoc]
    gcongr
    exact Subtype.val_injective.card_le_card_of_injective _
  haveI := diag_hint s₁ (by
      apply (Nat.mul_le_mul_left_iff (s₁.B_pos _)).mp
      apply cut.bound _ h.sparse |>.trans
      haveI := diag_hint s₁ (f.card_tab ▸ this.size); exact diag_bound s₁ rfl :
      G.cross _ ≤
        s₁.N *
          s₁.B
            (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
              3 * OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 2))
  haveI := diag_hint s₁ hd; exact diag_bound s₁ rfl
  exact fun k => by
    simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.group,
    Multiset.filter_tab] using cut.small k
  exact ⟨le_rfl, by grind, by grind⟩
end
section
variable (s₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_induct
    {P : FnP s₁.pid} p (base : P p) (step : ∀ q i, P q → P (s₁.neighbor q i)) q :
    P q := by
  suffices h : ∀ t : Finset _, P fun i => if i ∈ t then q i else p i by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa
  rename_i i _ hi ih
  by_cases h : q i = p i
  grind
  convert step.infer1 i ih
  grind [Bool.eq_not_of_ne h, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm a (i : s₁.L.Fin)
    (j : s₁.n.Fin) :=
  Fin.natAdd a (finProdFinEquiv (i, j))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip :
    (Σ _p : s₁.pid, s₁.L.Fin × s₁.n.Fin) → Σ _p : s₁.pid, s₁.L.Fin × s₁.n.Fin := fun x =>
  ⟨s₁.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
variable {a} {V : TyOn s₁.pid} {G : (p : s₁.pid) → Map (V p)}
  {terminal : (p : s₁.pid) → V p → Option (Fin (a + s₁.L * s₁.n))}
  (hp : ∀ p, (G p).Panel (terminal p))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub p
    (ij : s₁.L.Fin × s₁.n.Fin) : Dart <| V p :=
  ((hp p).root (s₁.cableTerm a ij.1 ij.2), 0)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub_injective p :
    Function.Injective <| s₁.cableStub hp p := fun _ _ e =>
  Fin.natAdd_injective .. |>.comp finProdFinEquiv.injective <|
    (hp p).root_injective (congrArg Prod.fst e)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables := by
  apply
    Map.join G _ (s₁.cableStub_injective hp) (fun p _ => hp p |>.flip_root _) s₁.cableFlip
  exact fun _ => by
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableFlip,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor_neighbor]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_stub p i j :
    (s₁.joinCables hp).flip (Dart.embedDart p (s₁.cableStub hp p (i, j))) =
      Dart.embedDart.infer1 (s₁.cableStub hp (s₁.neighbor p i) (i, j.rev)) :=
  (Map.join_flip_stub.infer2 _ _) _ _ <| .mk p _
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.joinCables_flip_other p d :
    d ∉ Set.range (s₁.cableStub hp p) →
      (s₁.joinCables hp).flip d.embedDart = Dart.embedDart p ((G p).flip d) :=
  fun hd => hd.dite_eq_right
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen :=
  s₁.headerCodec.len
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity :=
  s₁.headerLen + s₁.L * s₁.n
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerBit h
    (i : s₁.headerLen.Fin) :=
  s₁.headerCodec.val h <| Finite.equivFin.infer1 |>.symm i
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early :
    s₁.headerLen.Fin → s₁.arity.Fin :=
  Fin.castAdd.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cable :
    s₁.L.Fin → s₁.n.Fin → s₁.arity.Fin :=
  s₁.cableTerm s₁.headerLen
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask :
    s₁.Invoc → FnB s₁.arity.Fin := fun u =>
  Fin.addCases (s₁.headerBit u.1) fun t =>
    u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
@[simp]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early u i :
    s₁.ask u (s₁.early i) = s₁.headerBit u.1 i := by
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.early]
@[simp]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable u i j :
    s₁.ask u (s₁.cable i j) = u.2 i j := by
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.terminal_cases t :
    (∃ a, t = s₁.early a) ∨ ∃ i j, t = s₁.cable i j := by
  refine t.addCases (by solve_by_elim) fun b => .inr ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i, j, rfl⟩
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_inj : s₁.ask.Injective := by
  refine fun x y h => Prod.ext ?_ ?_
  exact s₁.headerCodec.inj <| funext fun i => by
    obtain ⟨a, rfl⟩ := Finite.equivFin.infer1 |>.symm.surjective i
    exact s₁.ask_early.infer2.symm.trans (Trans.trans h.congrFun.infer1 s₁.ask_early.infer2)
  funext
  simpa using h.congrFun s₁.cable.infer2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Call :=
  s₁.Pin × s₁.Wiring
variable (c : s₁.Call) (p x₁)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header : s₁.Header :=
  (p, (x₁ p, c.1))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke : s₁.Invoc :=
  (s₁.header x₁ c p, c.2.val p)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query :=
  s₁.ask <| s₁.invoke x₁ c p
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.origin : s₁.pid :=
  Function.const _ Bool.false
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query_inj :
    Function.Injective <| s₁.query x₁ := fun c d h => by
      have h' p := s₁.ask_inj (h.congrFun p)
      exact Prod.ext (congrArg (·.1.2.2) <| h' s₁.origin) <| Subtype.ext <| funext
          (congrArg Prod.snd <| h' ·)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift (i : s₁.Pin) :=
  -(i.1.val : ℤ)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift_nonpos :
    s₁.shift p ≤ 0 := by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift]
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus
    (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) where
  D : Type
  [finite : Finite D]
  kit : s.arity.Kit D
  gate : CostGate D
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.finite
variable (B₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁) (d₁ d' : Dart B₁.kit.R)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Record :=
  s₁.Header × B₁.kit.R
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root : s₁.arity.Fin :=
  .mk 0 B₁.kit.pos
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marked t :=
  Decidable.decide <| B₁.kit.terminal t = B₁.root
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus {α : Type} [Zero α]
    (f : s₁.Pin → α) (r : B₁.Record) :=
  if B₁.marked r.2 ∧ r.1.1 = s₁.origin then f r.1.2.2 else 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset i d :=
  B₁.gate.slope d * s₁.shift i - B₁.gate.limit d
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Preamble (r : B₁.Record) :=
  ∀ a, B₁.kit.terminal r.2 = s₁.early a → B₁.kit.bit r.2 = s₁.headerBit r.1 a
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Slot (d : Dart B₁.kit.R) i
    j :=
  B₁.kit.terminal d.1 = s₁.cable i j ∧ d.2 = 0
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Fits :=
  B₁.kit.sock d'.1 d'.2 = (B₁.kit.sock d₁.1 d₁.2).swap
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Internal :=
  (¬∃ i j, B₁.Slot d₁ i j) ∧ B₁.Fits d₁ d'
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Bridge i :=
  (∃ j, B₁.Slot d₁ i j ∧ B₁.Slot d' i j.rev) ∧ B₁.kit.bit d₁.1 = B₁.kit.bit d'.1 ∧ B₁.Fits d₁ d₁
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.forget :
    Dart B₁.Record → Dart B₁.kit.R := fun d => (d.1.2, d.2)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Linked d d' :=
  B₁.Internal (B₁.forget d) (B₁.forget d') ∧ d'.1.1 = d.1.1 ∨
    ∃ i,
      B₁.Bridge (B₁.forget d) (B₁.forget d') i ∧
        d'.1.1.1 = s₁.neighbor d.1.1.1 i ∧ d'.1.1.2.2 = d.1.1.2.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.loom : s₁.Loom :=
  .mk B₁.Record (fun e => B₁.Preamble e.self ∧ ∀ u, B₁.Linked (e.self, u) <| e.nbr u) (fun r =>
    B₁.marked r.2) (fun r => (r.1.1, r.1.2.1)) B₁.D (fun r =>
    B₁.kit.charge r.2 + B₁.bonus B₁.offset r) (fun r =>
    B₁.bonus s₁.shift r + B₁.kit.charge r.2 B₁.gate.τ) (fun r => B₁.kit.wt r.2) fun _ =>
    B₁.kit.cheap.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal x :=
  Σ c, ∀ p, B₁.kit.Cfg <| s₁.query x c p
variable {x} (t : B₁.Deal x)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records :
    Multiset B₁.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s₁.header x t.1 p))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.cost :=
  ∑ p, B₁.kit.cost (t.2 p).rows
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted :=
  B₁.gate.Accept (s₁.shift t.1.1) <| B₁.cost t
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.exponent :=
  B₁.gate.exponent (s₁.shift t.1.1) <| B₁.cost t
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum {I A : Type}
    S (m : I → Multiset A) p [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on <;> simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.marks {A : Type}
    (f : s₁.Header → A) :
    (B₁.records t |>.filter fun r => B₁.marked r.2).map (f ·.1) =
      Function.multisetTab (f <| s₁.header x t.1 ·) := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum,
        Multiset.coe_mapAddMonoidHom.infer1.symm, map_sum, Multiset.tab_eq_sum]
  congr
  funext p
  rw [Multiset.filter_map]
  have := t.2 p |>.valid.roots
  rw [Nat.Knit.roots, Multiset.count_map] at this
  simpa [show ∀ t, B₁.marked t ↔ B₁.kit.terminal t = B₁.root from fun _ => decide_eq_true_iff,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.root, eq_comm] using
    congrArg (fun xc => Multiset.replicate xc _) this
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_bonus {A}
    [AddCommMonoid A] (f : s₁.Pin → A) : ((B₁.records t).map (B₁.bonus f)).sum = f t.1.1 := by
  let g (h : s₁.Header) := if h.1 = s₁.origin then f h.2.2 else 0
  rw [(funext fun _ => by simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus, g,
      ite_and] :
      B₁.bonus f = fun r => if B₁.marked r.2 then g r.1 else 0),
    ← Diagonal.sum_filter_post, B₁.marks, Multiset.sum_tab]
  simp [g, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.sum_cost :
    (B₁.records t |>.map fun r => B₁.kit.charge r.2).sum = B₁.cost t := by
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
      Multiset.coe_mapAddMonoidHom.infer1.symm]
  simp [Multiset.sum_sum]
  rfl
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Correct where
  neat x (t : B₁.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B₁.Record) (G : Map V),
      f.multisetTab = B₁.records t ∧ B₁.loom.Neat G f
  extract x (m : Multiset B₁.Record) : B₁.loom.Valid x m → ∃ t : B₁.Deal x, B₁.records t = m
variable {B₁}
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot (B₁ : s₁.Bus)
    x where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B₁.Record
  woven : B₁.loom.Woven G f
  inputs : B₁.loom.Inputs x <| Function.multisetTab f
section
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.finite
variable (S : B₁.Snapshot x) (p)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Local :=
  { v // (S.f v).1.1 = p }
variable (v : S.Local p)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head :=
  S.f v |>.1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.tile :=
  S.f v |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner :
    Map <| S.Local p :=
  S.G.induce.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.terminal :=
  B₁.kit.terminal (S.tile p v)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_flip d :
    let d' := S.inner p |>.flip d
    S.head p d'.1 = S.head p d.1 ∧
      B₁.Fits ((Function.onDart (S.tile p)) d) (Function.onDart (S.tile p) <| d') := by
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner
  have := S.woven d.1 |>.2 d.2
  dsimp [Map.env, Function.onDart] at this
  rcases this with ⟨hfit, hh⟩ | ⟨i, hbridge, hpid, _⟩
  exact S.G.induce_flip_of_pos.infer1 d (by grind) ▸ ⟨hh, hfit.2⟩
  rw [S.G.induce_flip_of_neg.infer1 d <|
      by
      rw [hpid, d.1.property]
      exact fun this => by simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.neighbor]
          using this.congrFun]
  use rfl, hbridge.2.2
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.inner_match :
    (S.inner p).Match (B₁.kit.sock.onPorts (S.tile p)) := fun d => S.inner_flip .. |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.Rooted :=
  S.terminal p v = B₁.root
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.rooted :
    ∃ v, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧ ∀ w, S.Rooted p w → w = v := by
  have he :
    (Function.multisetTab fun v : { v // B₁.marked (S.f v).2 } =>
        (S.f v |>.1.1, S.f v |>.1.2.1)) =
      Function.multisetTab fun q => (q, x q)
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Inputs, Multiset.filter_tab,
    Multiset.map_tab, S.inputs]
  let ⟨e, he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu := e.apply_symm_apply p
  have := he u
  rw [hu] at this
  refine ⟨.mk u <| congrArg Prod.fst this, of_decide_eq_true u.property, congrArg Prod.snd this,
      fun w
      hw => ?_⟩
  exact
    Subtype.ext
      (congrArg (·.val)
        (e.injective
          (((congrArg Prod.fst (he ⟨w, decide_eq_true hw⟩)).symm.trans w.property).trans
            hu.symm)))
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.roots :
    B₁.kit.roots (Function.multisetTab (S.tile p)) = 1 := by
  simp [Nat.Knit.roots, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  let ⟨v, hv, _, h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext <| Trans.trans (h.infer1 a.2) (h.infer1 b.2)⟩, by tauto⟩
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.panel :
    (S.inner p).Panel (S.terminal p) := by
  exact (S.rooted p).elim fun v _ =>
    B₁.kit.toKnit.sound ⟨v⟩ _ _ S.inner_match.infer1 S.roots.infer1.le |>.2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pin :=
  S.head p ((S.panel p).root B₁.root) |>.2.2
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq :
    S.head p v = (p, x p, S.pin p) := by
  have hc w :=
    (S.panel.infer1.preconn v w).const.infer1 fun d => S.inner_flip.infer2 |>.1.symm
  exact (S.rooted p).elim fun w _ => Prod.ext v.property (Prod.ext (by grind) (congrArg
      (·.2.2) hc.infer1))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line : s₁.Cables :=
  fun i j => B₁.kit.bit <| S.tile p <| (S.panel p).root (s₁.cable i j)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.pair i j :
    S.line p i j = S.line (s₁.neighbor p i) i j.rev ∧
      S.pin (s₁.neighbor p i) = S.pin p := by
  have auxLemma {d d'} (h : B₁.Linked d d') hd :
    d'.1.1.1 = s₁.neighbor d.1.1.1 i ∧
      B₁.Slot (B₁.forget d') i j.rev ∧
        d'.1.1.2.2 = d.1.1.2.2 ∧ B₁.kit.bit d.1.2 = B₁.kit.bit d'.1.2
  rcases h with h | ⟨i', ⟨⟨j', h₁, h₂⟩⟩, hpid⟩
  exact (h.1.1 ⟨i, j, hd⟩).elim
  have :=
    Fin.natAdd_injective.infer2.comp finProdFinEquiv.injective
      (Option.some.inj (hd.1.symm.trans h₁.1))
  grind
  let := (S.panel p).root (s₁.cable i j)
  let ⟨hq, hs, hpin, hbit⟩ :=
    auxLemma ((S.woven this).2 0) <| .intro S.panel.infer1.terminal_root.infer1 rfl
  dsimp [Map.env, Function.onDart] at *
  rw [this.property] at hq
  have : .mk _ hq = S.panel.infer1.root _ := S.panel.infer1 |>.eq_root hs.1
  constructor
  unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.line
  grind
  grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_eq]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.call : s₁.Call :=
  ⟨S.pin s₁.origin, S.line, fun p i j => S.pair .. |>.1⟩
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot.head_call :
    S.head p v = s₁.header x S.call p := by
  rw [S.head_eq,
    s₁.neighbor_induct (P := (S.pin p = S.pin ·)) p rfl fun q i h =>
      h.trans (S.pair q i <| .mk 0 s₁.n_pos)]
  rfl
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run
    (t : B₁.Deal x) where
  V : s₁.pid → Type
  [finite (p) : Finite <| V p]
  tile p : V p → B₁.kit.R
  G p : Map _
  fits p : (G p).Match (B₁.kit.sock.onPorts (tile p))
  tab p : Function.multisetTab (tile p) = (t.2 p).rows
attribute [instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.finite
variable {t₁ : B₁.Deal x} (r₁ : t₁.Run) (p₁)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.f :
    Sigma r₁.V → B₁.Record := fun v => (s₁.header x t₁.1 v.1, r₁.tile v.1 v.2)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel :=
  t₁.2 p₁ |>.valid.sound (r₁.tab p₁) (r₁.fits p₁) |>.2
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.map :=
  s₁.joinCables r₁.panel
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit v :=
  t₁.2 p₁ |>.valid.exposes (r₁.tile p₁ v) <| by simp [← r₁.tab]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.plug d :=
  r₁.f.onDart (Dart.embedDart p₁ d)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.stub :=
  s₁.cableStub r₁.panel p₁
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.bit_stub i j :=
  r₁.bit _ _ _ ((r₁.panel p₁).terminal_root _) |>.trans (s₁.ask_cable.infer1 i j)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.neat
    [SparseGenus] : B₁.loom.Neat r₁.map r₁.f
    where
  woven
    | .mk p v =>
      ⟨fun a hv => Trans.trans (r₁.bit p v _ hv) (s₁.ask_early ..), fun u =>
        by
        change
          B₁.Linked (r₁.plug p (v, u))
            (r₁.f.onDart (r₁.map.flip (Dart.embedDart p (v, u))))
        generalize (v, u) = d
        by_cases hd : d ∈ Set.range (r₁.stub p)
        obtain ⟨⟨i, j⟩, rfl⟩ := hd
        rw [s₁.joinCables_flip_stub]
        refine
          .inr
            ⟨i,
              ⟨⟨j, ⟨(r₁.panel p).terminal_root _, rfl⟩, r₁.panel.infer1.terminal_root _, rfl⟩, ?_,
                ?_⟩,
              rfl, rfl⟩
        exact
          Trans.trans r₁.bit_stub.infer3 (Trans.trans (t₁.1.2.property ..)
              (r₁.bit_stub.infer3 |>.symm))
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub] using!
          r₁.fits p (r₁.stub p (i, j))
        exact
          s₁.joinCables_flip_other r₁.panel p d hd ▸
            .inl
              ⟨.intro (fun ⟨i, j, this⟩ =>
                  hd ⟨(i, j), Prod.ext ((r₁.panel p).eq_root this.1).symm this.2.symm⟩)
                  <| r₁.fits.infer2,
                rfl⟩⟩
  inj := by
    intro ⟨p, v⟩
    intro ⟨q, w⟩
    intro h
    cases show p = q from congrArg (·.1.1) h
    exact congrArg.infer1 <| t₁.2 p |>.valid.inj (r₁.tab p) <| congrArg Prod.snd h
  unique H
    h := by
    refine Map.ext <| funext fun d => ?_
    have := h d.1 |>.2 d.2
    dsimp [Map.env] at this
    generalize H.flip d = e at *
    let ⟨⟨p, v⟩, a⟩ := d
    let ⟨⟨q, w⟩, c⟩ := e
    change Dart.embedDart q (w, c) = r₁.map.flip (Dart.embedDart p (v, a))
    obtain ⟨⟨hn, hf⟩, this⟩ | ⟨i, ⟨⟨j, hs, hs'⟩, _⟩, rfl, _⟩ := this
    cases congrArg Prod.fst this
    rw [s₁.joinCables_flip_other]
    exact congrArg.infer1 <| (t₁.2 p).2.sock_inj (r₁.tab p) (hf.trans (r₁.fits p (v, a)).symm)
    rintro ⟨x, ⟨⟩⟩
    exact hn ⟨_, _, (r₁.panel p).terminal_root _, rfl⟩
    rw [show (v, a) = r₁.stub p (i, j) from Prod.ext ((r₁.panel p).eq_root hs.1) hs.2,
      show (w, c) = r₁.stub _ (i, j.rev) from Prod.ext (r₁.panel.infer1.eq_root hs'.1) hs'.2,
      s₁.joinCables_flip_stub]
    rfl
  preconn := by
    let : ∀ p, Nonempty _ := fun p => ⟨(r₁.panel p).root ⟨0, by simp⟩⟩
    apply
      (Map.join_preconn_iff.infer2 _ _) _ _
          (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Deal.Run.panel r₁
              · |>.preconn) |>.mpr
    exact fun p =>
      s₁.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i, .mk 0 s₁.n_pos), rfl⟩
  sparse := by
    apply SparseGenus.sparse
    let d (pi : s₁.pid × s₁.L.Fin) j := Dart.embedDart pi.1 (s₁.cableStub r₁.panel pi.1 (pi.2, j))
    let : s₁.pid × s₁.L.Fin ≃ Fin (s₁.N * s₁.L)
    apply Fintype.equivFinOfCardEq
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N]
    refine ⟨LinearMap.pi fun k => ∑ j, LinearMap.proj (d (this.symm k) j), fun u hu hk => ?_⟩
    let row p := u ∘ Dart.embedDart p
    let atTerm p t₁ := row p ((r₁.panel p).root t₁, 0)
    let cableArea p i := List.mapArea <| List.ofFn fun ξ₁ => u (d (p, i) ξ₁)
    have panelArea p : Function.totalArea (row p) = ∑ i, cableArea p i
    rw [r₁.panel p |>.disk, List.map_ofFn]
    change List.mapArea (List.ofFn (atTerm p)) = _
    have auxLemma (l : List _) (h : ∀ m ∈ l, m.sum.1 = 0) :
      l.flatten.sum.1 = 0 ∧ l.flatten.mapArea = (l.map List.mapArea).sum
    induction l
    tauto
    rename_i ih
    simp at h
    specialize ih h.2
    simp [-List.sum_flatten, Map.area_append, Map.Plane.wedge, h.1, ih.1, ih.2]
    rw [List.ofFn_add, List.ofFn_mul]
    have pre (h : s₁.headerLen ≤ s₁.headerLen + s₁.L * s₁.n) :
      (atTerm p <| Fin.castLE h ·) = fun _ => 0
    refine funext fun i => hu.zero _ (by simp) ?_
    rw [s₁.joinCables_flip_other]
    simp
    intro ⟨_, he⟩
    have :=
      congrArg Fin.val ((r₁.panel p).root_injective (congrArg Prod.fst he)) |>.trans_lt i.isLt
    simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm] at this
    simp only [pre, List.ofFn_const]
    · rw [Map.area_append, Map.area_replicate_zero, List.sum_replicate, smul_zero, Map.zero_wedge,
        zero_add, add_zero, auxLemma.infer2 |>.2, List.map_ofFn, List.sum_ofFn]
      swap
      refine List.forall_mem_ofFn_iff.mpr fun i => ?_
      rw [List.sum_ofFn, Prod.fst_sum]
      have := hk.congrFun (this (p, i))
      simp at this
      refine Eq.trans ?_ this
      all_goals
        simp only [cableArea, d, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableStub,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.cableTerm, finProdFinEquiv,
          Nat.mul_comm, Nat.add_comm, Function.comp_def, atTerm, row, Equiv.coe_fn_mk]
    refine ⟨fun _ => hu.sum.infer1, fun port hm => ?_⟩
    simpa [row,
      ←
        s₁.joinCables_flip_other r₁.panel p port <|
          by
          rintro ⟨ij, rfl⟩
          exact hm (List.mem_ofFn.mpr <| .intro _ rfl)] using
      hu.neg _ (by simp)
    let : Fintype.Each r₁.V := fun _ => Fintype.ofFinite.infer1
    simp only [Map.totalArea_eq, Fintype.sum_sigma] at panelArea ⊢
    change ∑ p, ∑ v, Function.vertexArea (row p) v = 0
    simp_rw [panelArea]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => self_eq_neg.mp ?_
    rw [Finset.sum_neg_distrib.infer1.symm]
    refine
      Fintype.sum_equiv
        (Function.Involutive.toPerm (fun xc => s₁.neighbor xc i) fun xc =>
          s₁.neighbor_neighbor xc i)
        _ _ fun p => Eq.symm ?_
    unfold cableArea
    rw [Map.area_reverse.infer1.symm, Map.area_map_neg.infer1.symm]
    congr 1
    refine List.ext_getElem (by simp) fun a _ ha => ?_
    simpa [neg_eq_iff_eq_neg, d, s₁.joinCables_flip_stub, Nat.sub_sub,
      Nat.add_comm] using! hu.neg (d (p, i) <| .mk a _) (by simp)
variable (B₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.correct [SparseGenus] :
    B₁.Correct
    where
  neat x
    t := by
    choose V _ f hf using fun p => Multiset.exists_tab.infer1
    choose G hG using fun p => (t.2 p).valid.exists_match (hf p)
    let : t.Run := .mk V f G hG hf
    refine .intro _ <| .intro inferInstance ⟨this.f, this.map, .intro ?_ this.neat⟩
    simp only [Multiset.tab_sigma, Multiset.sum_tab,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records, this.tab.infer1.symm,
          Multiset.map_tab]
    rfl
  extract x m
    hm := by
    obtain ⟨V, _, f, G, rfl, h⟩ := hm.weavable
    let S : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Snapshot .. :=
      .mk V G f h hm.inputs
    use
      .mk S.call fun p =>
        ⟨_,
          by
          use bal_tab.mpr ⟨_, S.inner_match p⟩, S.roots p, Nat.Knit.exposes_tab.mpr ?_
          intro v t hv
          unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.query
          rcases s₁.terminal_cases t with ⟨a, rfl⟩ | ⟨i, j, rfl⟩
          simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.invoke, S.head_call] using
            S.woven.infer1.1 a hv
          simp [S.panel.infer1.eq_root hv]
          rfl⟩,
      by
      rw [← Function.tab_reindex (Equiv.sigmaFiberEquiv.infer1 : Sigma S.Local ≃ S.V),
        Multiset.tab_sigma, Multiset.sum_tab]
      exact rfl.sum_congr fun p _ => by
          change
            Function.multisetTab.infer1.map (Prod.mk (s₁.header x S.call p)) =
              Function.multisetTab fun v : S.Local p => S.f v
          simp
          exact congrArg.infer1 <| funext fun _ => by rw [S.head_call.infer2.symm]
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget :=
  s₂.B <| 10 ^ 20
section
variable {s}
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.Fast
    (L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom s) (row : Codec L.R) where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Nat.Test s.mesoWidth row.env.src s.loomBudget L.test
  mark : Nat.Bit s.mesoWidth row.src s.loomBudget L.mark
  label : s.inputCodec.Easy s.mesoWidth row.src s.loomBudget L.label
  weight : row.src.Digits s.mesoWidth s.loomBudget L.weight
  exp : row.src.Digits s.mesoWidth s.loomBudget L.exp
  exp_small r : (L.exp r).natAbs ≤ 2 ^ s.loomBudget
  charge d : row.src.Digits s.mesoWidth s.loomBudget (L.charge · d)
  charge_small r d : (L.charge r d).natAbs ≤ 2 ^ s.loomBudget
theorem _root_.Nat.Bit.ticket_easy {σ S b} {a : σ → _}
    (hb : Nat.Bit s.mesoWidth S s.loomBudget b)
    (ha : s.inputCodec.Easy s.mesoWidth S s.loomBudget a) (v : FnZ Bool)
    (hv : ∀ i, (v i).natAbs ≤ 1) :
    Codec.bool.prod (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s) |>.Emits
        s.mesoWidth S (s.loomBudget + 1 + (s.loomBudget + 1)) <|
      fun x =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Receipt.ticket (v (b x)) <| a x := by
  have key p :
    Codec.bool.prod (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s) |>.Easy
      s.mesoWidth S _ fun x => (p, _) :=
    Codec.Easy.prod Codec.idx.const.infer1 (ha.mono Nat.le_succ.infer1)
  have bound i : (v i).natAbs ≤ 2 ^ (s.loomBudget + 1) := by grind
  exact
    Codec.Emits.add
        (Codec.Easy.single key.infer1 (fun i => hb.map fun j => v j |>.testBit i) (by solve_by_elim)
          Nat.zero_lt_succ.infer1) <|
      Codec.Easy.single key.infer1 (fun i => hb.map fun j => -v j |>.testBit i) (by grind)
        Nat.zero_lt_succ.infer1
end
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small
    (B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁) where
  dim : Nat.card B.D ≤ s₁.B 1
  rows : Nat.card B.kit.R ≤ 2 ^ s₁.B 200
  charge r d : |B.kit.charge r d| ≤ 2 ^ s₁.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s₁.D
variable {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus s₁}
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.recordCodec :
    Codec B₁.Record :=
  s₁.headerCodec.prod (Codec.tiny _)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound (i : s₁.Pin) :=
  i.1.isLt.le_of_lt_succ
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Small.fast (h : B.Small) :
    B.loom.Fast B.recordCodec := by
  have tn : (Codec.tiny B.kit.R).len ≤ _
  rw [Codec.len_tiny, Nat.clog_le_iff_le_pow (of_decide_eq_true rfl)]
  exact h.rows
  have st i d : (B.gate.slope d * s₁.shift i).natAbs ≤ s₁.D
  simp [Int.natAbs_mul, OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift]
  exact Trans.trans (Nat.mul_le_mul (by grind [h.slope d]) i.pin_bound) Nat.one_mul.infer1
  have off i d : (B.offset i d).natAbs ≤ s₁.D + s₁.D :=
    Trans.trans Int.natAbs_sub_le.infer2
      (Nat.add_le_add st.infer2 <| Int.ofNat_le.mp <| by simpa using h.limit d)
  have ch t d : (B.kit.charge t d).natAbs ≤ 2 ^ s₁.B 1
  apply Int.ofNat_le.mp
  simpa using h.charge.infer2
  have nar : (Codec.tiny B.kit.R).len ≤ Max.max 4 s₁.mesoWidth :=
    le_trans (by haveI := diag_hint s₁ tn; exact diag_bound s₁ rfl) le_max_right.infer2
  let := B.recordCodec.src
  have r : B.recordCodec.Easy s₁.mesoWidth this 0 id := Codec.easyId.infer1
  have mark := (r.snd.gate nar B.marked).mono (by rw [Nat.mul_zero])
  have anchor := mark.test.and (r.fst.fst.eq_const s₁.origin)
  have shift :=
    (Codec.easy_fin_iff.mp r.fst.snd.snd.fst).cast.neg (s₁.B (10 ^ 9)) fun _ =>
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Pin.pin_bound.infer1.trans
          <| diag_bound s₁ rfl
  have c z : Signals.Digits s₁.mesoWidth this 0 fun _ => z := Int.digitsConst.infer1
  have offset d : Signals.Digits s₁.mesoWidth this (s₁.B (10 ^ 12)) fun t => B.offset t.1.2.2 d
  apply
    ((c.infer1.mul shift (s₁.B (10 ^ 9)) fun _ =>
            st .. |>.trans <| diag_bound s₁ rfl).sub
        c.infer1 (s₁.B (10 ^ 9)) fun _ => off .. |>.trans <| diag_bound s₁ rfl).mono
  exact diag_bound s₁ rfl
  have tile d := r.snd.gate_digits nar fun v => B.kit.charge v d
  have : 2 ^ s₁.B (10 ^ 9) ≤ 2 ^ s₁.loomBudget := diag_bound s₁ rfl
  have he r : (B.loom.exp r).natAbs ≤ 2 ^ s₁.B (10 ^ 9) :=
    Trans.trans Int.natAbs_add_le.infer2
      ((Nat.add_le_add
            (by
              grind [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus,
                OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.shift] :
              (B.bonus s₁.shift r).natAbs ≤ s₁.D)
            ch.infer2).trans
        (diag_bound s₁ rfl))
  have hc r d : (B.loom.charge r d).natAbs ≤ 2 ^ s₁.B (10 ^ 9) :=
    Trans.trans Int.natAbs_add_le.infer2
      ((Nat.add_le_add ch.infer2
            (by
              rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
              split
              tauto
              simp : (B.bonus B.offset ..).natAbs ≤ s₁.D + s₁.D)).trans
        (by exact diag_bound s₁ rfl))
  refine
    .mk h.dim ((s₁.fast_headerCodec.prod nar.fast_short).mono
      (by haveI := diag_hint s₁ tn; exact diag_bound s₁ rfl))
      (by
      have := B.recordCodec.env.easyId (w := s₁.mesoWidth) (k := 0)
      have ll i :
        Nat.Test s₁.mesoWidth B.recordCodec.env.src (s₁.B (10 ^ 10)) fun x =>
          B.Linked _ (x.nbr i)
      let hd := this.self.prod (d := Codec.port) <| Codec.idx.const i
      let := this.nbr i
      have gate p : Nat.Test s₁.mesoWidth B.recordCodec.env.src 1 _ :=
        (((hd.fst.snd.prod hd.snd).prod (this.fst.snd.prod this.snd)).gate_test
              (by
                apply le_trans _ le_max_right.infer2
                simp only [Codec.len_prod, Codec.len_port, Codec.len_tiny] at tn ⊢
                haveI := diag_hint s₁ tn; exact diag_bound s₁ rfl)
              p).mono
          (by simp)
      have outer i :=
        (gate fun a => B.Bridge a.1 a.2 i).and
          ((this.fst.fst.fst.eq
                (@fun j => by
                  change s₁.L.Fin at j
                  exact hd.fst.fst.fst j |>.map fun b => if j = i then !b else b)).and
            (this.fst.fst.snd.snd.eq hd.fst.fst.snd.snd))
      apply
        (((gate fun a => B.Internal a.1 a.2).and (this.fst.fst.eq hd.fst.fst)).or
            (Nat.Test.ex outer)).mono
      rw [Nat.card_fin]
      haveI := diag_hint s₁ s₁.header_len; haveI := diag_hint s₁ s₁.pin_len
      haveI := diag_hint s₁ s₁.pid_len.le; exact diag_bound s₁ rfl
      let check a :=
        (this.self.snd.gate_test nar (B.kit.terminal · = Option.some (s₁.early a))).imp
          ((this.self.snd.gate nar B.kit.bit).eq (this.self.fst ((Finite.equivFin _).symm a)))
      apply ((Nat.Test.all check).and (Nat.Test.all ll)).mono
      simp only [Nat.card_fin, Nat.mul_zero]
      haveI := diag_hint s₁ s₁.header_len; exact diag_bound s₁ rfl) (mark.mono <| s₁.B_pos.infer1)
      ((r.fst.fst.prod r.fst.snd.fst).mono Nat.zero_le.infer1)
      ((r.snd.gate_digits nar B.kit.wt).mono
        (by
          simp
          exact diag_bound s₁ rfl))
      (Nat.Test.digitsIte anchor shift (c 0) |>.add (tile B.gate.τ) (s₁.B (10 ^ 9)) he |>.mono <|
        by simp; exact diag_bound s₁ rfl)
      (by grind) (fun d => ?_) fun t d => Trans.trans hc.infer2 this
  apply
    ((tile d).add
        ((Nat.Test.digitsIte anchor (offset d) (c 0)).congr
          fun _ => by
            simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.bonus]
            split <;> rfl)
        (s₁.B (10 ^ 9)) (by solve_by_elim)).mono
  simp
  exact diag_bound s₁ rfl
abbrev _root_.PhaseA.p :=
  10 ^ 1300
abbrev _root_.PhaseA.z :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak + 10 ^ 10
variable (s₁)
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity_bound :
    s₁.arity ≤ s₁.B PhaseA.z := by haveI := diag_hint s₁ s₁.header_len; exact diag_bound s₁ rfl
variable {s₁}
abbrev _root_.Nat.Slab.Comp (slab : s₁.arity.Slab) :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression s₁ PhaseA.z 100 fun _ : Unit =>
    slab
variable {slab : s₁.arity.Slab} (c : slab.Comp)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Compression.bus : s₁.Bus :=
  .mk c.D (c.kit ()) c.costGate
theorem _root_.Nat.diagonalErr_two : 1 / 4 = Nat.diagonalErr 2 := by norm_num [Nat.diagonalErr]
theorem _root_.CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    Diagonal.HasCompression → PhaseA := by
  intro compress
  let ⟨T, h⟩ := compress PhaseA.p PhaseA.z 100 le_rfl
  use T
  intro s hs F hf
  let ⟨a, hs₁, hv⟩ :=
    (s.fast_invocCodec.mono (by exact diag_bound s rfl)).slab (lab := s.ask)
      (by
        refine fun t => (?_ : (Nat.Bit _ _) _ fun u => s.ask ..)
        rcases s.terminal_cases t with ⟨a, rfl⟩ | ⟨i, j, rfl⟩
        simp_rw [s.ask_early]
        exact Codec.easyId.infer1.fst _
        simp_rw [s.ask_cable]
        exact Codec.easyId s.invocCodec |>.snd.apply ..)
      hf.digits fun _ => hf.bound ..
  obtain ⟨c⟩ :=
    h s hs _ (fun _ => Trans.trans (Nat.mul_pos s.L_pos s.n_pos) Nat.le_add_left.infer2) fun _ =>
      hs₁.mono (by haveI := diag_hint s (s.arity_bound); exact diag_bound s rfl)
        (by exact diag_bound s rfl)
  have h := (.mk c.dim (c.tiny _).records (c.tiny _).charge c.slope c.limit : c.bus.Small).fast
  have hr :=
    (fun h x m hm => by
      obtain ⟨t, rfl⟩ := (h.extract _ _) hm
      exact h.neat .. : c.bus.Correct → c.bus.loom.Regular) c.bus.correct
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : c.bus.loom.CutParams :=
    .mk sep
      <| c.bus.recordCodec.encNat.trans (h.row_fast.len_le.pow_le_pow_right (by decide)).castLEEmb
  use P.soup, P.smallA hr h.dim,
    by
    let row := c.bus.recordCodec.prod P.sep.codec
    let dart := row.prod Codec.port
    let rowC := row.env.subtype P.good
    have : s.loomBudget ≤ s.B (10 ^ 200) := diag_bound s rfl
    have self := (@Codec.easyId _ s.mesoWidth 0 rowC).val
    refine
      ⟨rowC, Nat.codecFin s.mesoNames,
        (Codec.bool.prod (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.inputCodec s)).sum
          ((Codec.tiny c.bus.loom.D).sum (dart.prod dart)),
        by
        have self := @Codec.easyId _ s.mesoWidth 0 row.env
        have emb {x} (h : c.bus.recordCodec.Easy s.mesoWidth row.env.src 0 x) :
          Nat.codecFin s.mesoNames |>.Easy s.mesoWidth row.env.src 0 fun xc => P.name (x xc)
        rw [Codec.easy_fin_iff]
        exact Codec.easy_encNat_iff h
        let h' := h.row_fast.prod P.sep.fast
        apply
          (((h'.prod (.pi fun _ => h'.prod Codec.fast_port)).equiv Env.equiv).subtype
              ((h.test.comp
                    (Codec.easy_env_iff.mpr
                      <| .intro self.self.fst fun i => self.nbr i |>.fst.fst.prod
                          (self.nbr i).snd)).and
                (P.sep.test_easy.comp
                  (Codec.easy_env_iff.mpr
                      (.intro ((emb self.self.fst).prod self.self.snd) fun i =>
                        ((emb (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod
                          (self.nbr i).snd) :
                    (Nat.codecFin s.mesoNames).prod P.sep.codec |>.env.Easy s.mesoWidth
                      row.env.src 0 fun e => e.map fun p => (P.name p.1, p.2))))).mono
        simp
        exact diag_bound s rfl, ?_, ?_,
        (P.sep.key_easy.comp self.self.snd).mono
          (by
            simp
            exact diag_bound s rfl),
        Bool.false.bitConst, (h.weight.comp self.self.fst).mono (by simpa), fun r =>
        Trans.trans (h.exp_small _) (this.pow_le_pow_right (by decide)),
        (h.exp.comp self.self.fst).mono (by simpa), ?_, ?_⟩
    apply Codec.fast_fin.infer1 |>.mono
    haveI := diag_hint s (show Nat.clog 2 s.mesoNames ≤ s.loomBudget by
        simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames,
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.loomBudget]); exact diag_bound s rfl
    have d := h.row_fast.prod P.sep.fast |>.prod Codec.fast_port
    have : (Codec.tiny c.bus.loom.D).len ≤ s.B 1
    rw [Codec.len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
    apply
      ((Codec.fast_bool.prod ((Codec.fast_word _).prod Codec.fast_bool)).sum
          ((LE.le.fast_short
                (this.trans
                  ((show s.B 1 ≤ s.mesoWidth by exact diag_bound s rfl).trans
                    le_max_right.infer2))).sum
            (d.prod d))).mono
    rw [Nat.card_fin]
    haveI := diag_hint s (this); exact diag_bound s rfl
    cases nonempty_fintype c.bus.loom.D
    apply
      ((Nat.Bit.ticket_easy ((h.mark.comp self.self.fst).mono (by simp))
              ((h.label.comp self.self.fst).mono (by simp)) (fun ξ₁ => if ξ₁ then 1 else 0)
              (by decide)).sumElim
          ((Codec.Emits.dense (fun d => h.charge d |>.comp self.self.fst |>.mono (by simp))
                  (fun r d => h.charge_small ..) <|
                by
                rw [Nat.card_eq_fintype_card.symm]
                haveI := diag_hint s (h.dim); exact diag_bound s rfl).sumElim
            (le_rfl.emits_socketCharge
              (fun i =>
                ((self.self.prod (Codec.idx.const i)).prod (self.nbr i)).mono (by decide))))).mono
    exact diag_bound s rfl
    apply
      ((Nat.Bit.ticket_easy Bool.true.bitConst Codec.easyId.infer1 (-1) <| (by decide)).inl
          _).mono
    exact diag_bound s rfl
  intro x
  have v : P.soup.val x = c.bus.loom.val x
  apply
    Eq.trans _
      (finsum_comp_equiv
        (Equiv.ofBijective _
          (by
            rw [Function.bijective_iff_existsUnique]
            intro ⟨m, hm⟩
            obtain ⟨W, _, g, H, rfl, h⟩ := (hr _ _) hm
            let ⟨r, hb, ⟨hv, ⟨_, _, hu⟩⟩⟩ := P.lift_neat h hm.toChecks
            use .mk _ hv, Subtype.ext hb, fun m' hm' =>
              Subtype.ext <| hu _ m'.property <| congrArg Subtype.val hm' :
            Function.Bijective P.flatten)))
  simp only [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.term,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.CutParams.flatten,
    Equiv.ofBijective_apply, Multiset.map_map]
  rfl
  have tot : ∑ _ : s.pid, s.arity ≤ s.N * s.B PhaseA.z
  simp
  exact s.arity_bound.mul_le_mul_left _
  let B := c.bus
  have ex (t : B.Deal x) : (B.records t |>.map B.loom.exp).sum = B.exponent t
  simp [Multiset.sum_map_add, B.sum_bonus,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.exponent, CostGate.exponent,
    ← B.sum_cost, Pi.multiset_sum_apply, Multiset.map_map]
  have ev : B.loom.val x = ∑ c, B.gate.bundleValue B.kit (s.query x c) (s.shift c.1)
  have auxLemma (t : B.Deal x) : B.loom.Valid x (B.records t) ↔ B.Accepted t
  have auxLemma : B.Accepted t ↔ ∀ d, ((B.records t).map B.loom.charge).sum d ≤ 0
  simp [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.Accepted, CostGate.Accept,
    Multiset.sum_map_add, B.sum_bonus, B.sum_cost,
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.offset, ← add_sub_assoc]
  refine ⟨fun hv => auxLemma.mpr hv.charges, fun ha => ?_⟩
  let ⟨size, lo, hi⟩ := (c.near _ tot _ _ (s.shift_nonpos t.1.1)).2 t.2 ha
  obtain ⟨V, _, f, G, hf, hg⟩ := B.correct.neat ..
  exact
    ⟨.mk (B.marks t fun r => (r.1, r.2.1)) (auxLemma ha) (by
        simpa [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records] using
          size.trans (diag_bound s rfl : _ ≤ s.loomCap))
        (lo.trans_eq (ex t).symm) <| Trans.trans (ex t) hi,
      V, ⟨_, f, ⟨G, hf, hg.woven⟩⟩⟩
  let g (t : { t // B.Accepted t }) : B.loom.Config x := .mk _ <| auxLemma _ |>.mpr t.2
  rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Loom.val, ←
    finsum_comp_equiv
      (Equiv.ofBijective _
        (by
          constructor
          rintro ⟨t, ht⟩ ⟨t', ht'⟩ e
          apply Subtype.ext
          have : B.records t = B.records t' := congrArg Subtype.val e
          have read u p :
            (B.records u |>.filter fun r => r.1.1 = p).map Prod.snd = (u.2 p).rows
          rw [OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.records,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Bus.filter_sum,
              Finset.sum_eq_single_of_mem p Finset.mem_univ.infer1] <;>
            simp +contextual [Multiset.filter_map,
              OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header]
          have he p : (t.2 p).rows = (t'.2 p).rows
          rw [← read, ← read, this]
          have : t.1 = t'.1
          refine s.query_inj x <| funext fun p => ?_
          have h₁ := t.2 p |>.valid
          have := t'.2 p |>.valid
          rw [← he] at this
          exact
            (h₁.bal.existsUnique_valid h₁.roots.le
                  (fun h0 => by simpa [h0, Nat.Knit.roots] using h₁.roots)).unique
              h₁ this
          cases t
          cases t'
          cases this
          exact congrArg Sigma.mk.infer1 <| funext fun xc => Nat.Knit.Cfg.ext (he xc)
          intro ⟨m, hm⟩
          obtain ⟨t, rfl⟩ := (B.correct.extract _ _) hm
          exact .intro ⟨t, auxLemma _ hm⟩ rfl : Function.Bijective g)),
    finsum_eq_sum_of_fintype]
  refine
    Eq.trans
      ((Finset.sum_subtype (Finset.univ.filter B.Accepted)) (by simp) fun xc =>
          B.loom.term (B.records xc)).symm
      ?_
  rw [Finset.sum_filter, Fintype.sum_sigma]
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
  have val u : a.value (s.ask u) = F.run u := by
    simp [hv, finsum_eq_sum_of_fintype, s.ask_inj.eq_iff]
  have calls : Fintype.card s.Call ≤ 2 ^ (s.N * s.B PhaseA.z) := by
    have h := Fintype.card_le_of_injective _ (s.query_inj (fun _ => false))
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at h
    rw [mul_comm s.arity] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s.arity_bound))
  rw [(by
      rw [Fintype.sum_prod_type]
      simp only [Scale.Host.val, Scale.Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum,
        Finset.mul_sum, Scale.query, val, Scale.shift, Scale.invoke, Scale.header, Scale.Host.run] :
      F.val x = ∑ b, 2 ^ s.shift b.1 * ((∏ p, a.value (s.query x b p) : ℤ) : ℝ)),
    v, ev, Nat.diagonalErr_two]
  exact Real.Near.sum_budget
    (fun a _ => (c.near _ tot (s.query x a) _ (s.shift_nonpos a.1)).1)
    (by simpa only [Finset.card_univ] using calls) (diag_bound s rfl)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {Key Row Job : Type*}
def _root_.Function.jobsFiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row
    where
  toFun s k := s.filter (tag · = k)
  map_zero' := by
    ext
    simp
  map_add' := by
    intros
    ext
    simp
variable {A}
section
variable [AddCommMonoid A]
section
variable (f : Row → A)
def _root_.Function.jobsTotal : Multiset Row →+ A
    where
  toFun s := s.map f |>.sum
  map_zero' := by simp
  map_add' := by simp
theorem _root_.Jobs.total_apply s : f.jobsTotal s = (s.map f).sum :=
  rfl
end
def _root_.Function.Distinct (key : Job → Key) (p : Finset Job) :=
  Function.Injective fun i : p => key i.val
variable (State : Job → Type*)
abbrev _root_.Function.jobsChoices (p : Finset Job) :=
  (j : p) → State j.val
variable {State}
def _root_.Finset.jobsAggregate (emit : (j : Job) → _ → Multiset Row) p
    (c : Function.jobsChoices State p) :=
  ∑ j, emit j.val (c j)
variable (key : Job → Key) (tag : Row → Key) (emit : ∀ j, State j → Multiset Row)
structure _root_.Jobs.Faithful where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective <| emit j
variable (h : Jobs.Faithful key tag emit) {key tag emit}
include h
theorem _root_.Jobs.Faithful.grouped p c k :
    tag.jobsFiber (Finset.jobsAggregate emit p c) k =
      ∑ j, if key j.val = k then emit _ (c j) else 0 := by
  simp [Finset.jobsAggregate]
  apply rfl.sum_congr
  intros
  split
  next e => exact Multiset.filter_eq_self.mpr fun r hr => Trans.trans (h.tagged.infer3 hr) e
  next e => exact Multiset.filter_eq_nil.mpr fun r hr => h.tagged.infer3 hr ▸ e
theorem _root_.Jobs.Faithful.read {p} (hp : key.Distinct p) c j :
    tag.jobsFiber (p.jobsAggregate emit c) (key j.val) = emit j.val (c j) := by
  rw [h.grouped, Finset.sum_eq_single_of_mem j Finset.mem_univ.infer1, ite_eq_left rfl]
  exact fun _ _ hi => ite_eq_right (by solve_by_elim)
theorem _root_.Jobs.Faithful.tally [Finite Job] [Finite.Each State] {R} [AddCommMonoid R]
    (f : _ → R) (valid : _ → Prop) (outer : _ → Prop) (inner : (p : _) → _ → Prop)
    (localize :
      ∀ m,
        valid m →
          ∀ k, tag.jobsFiber m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = tag.jobsFiber m k)
    (distinct : ∀ p, outer p → key.Distinct p)
    (test :
      ∀ p, key.Distinct p → ∀ c, valid (p.jobsAggregate emit c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : { m // valid m }, f m.val =
      ∑ᶠ p : { p // outer p },
        ∑ᶠ c : { c // inner p.val c }, f (p.val.jobsAggregate emit c.val) := by
  have auxLemma' {p} hp c j :
    _ ↔ ∃ s, tag.jobsFiber (Finset.jobsAggregate emit p c) (key j) = _
  use (fun ξ₁ => .intro _ <| h.read hp c <| .mk j ξ₁)
  intro ⟨s, hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  let ⟨i, hi⟩ := hk
  rw [hi.symm, h.read hp] at hs
  exact h.separates.infer2 _ _ hs ▸ i.property
  simp [h.grouped, not_exists.mp hk] at hs
  exact absurd hs.symm <| h.ne j s
  let C (p : { p // outer p }) := { c // inner p.val c }
  let pack (x : Σ p, C p) : { m // valid m } :=
    .mk _ <| test.infer1 (distinct _ x.1.property) _ |>.mpr ⟨x.1.property, x.2.property⟩
  apply
    finsum_comp_equiv
        (Equiv.ofBijective pack
          (by
            constructor
            rintro ⟨p, c⟩ ⟨q, d⟩ e
            have e' := Subtype.mk.inj e
            have := distinct _ p.property
            have : p = q
            ext
            rw [auxLemma' this c.val, auxLemma' (distinct _ q.property) d.val, e']
            subst q
            refine congrArg.infer1 <| Subtype.ext <| funext fun j => h.inj j.val ?_
            rw [← h.read this, ← h.read this, e']
            intro ⟨m, hm⟩
            obtain ⟨p, this, c, rfl⟩ :
              ∃ p, key.Distinct p ∧ ∃ c, p.jobsAggregate emit c = m
            have auxLemma : Function.Injective tag.jobsFiber := fun x y h => by
              ext r
              simpa [Function.jobsFiber] using congrArg (Multiset.count r) (h.congrFun (tag r))
            cases nonempty_fintype Job
            let p := Finset.univ.filter fun j => ∃ s, emit j s = tag.jobsFiber m (key j)
            have hj (j : p) := Finset.mem_filter.mp j.property |>.2
            choose c hc using hj
            have this := fun i j he =>
              Subtype.ext <|
                h.separates _ _ (c i) (c j) <| by rw [hc, hc, show key i.val = _ from he]
            use p, this, c, auxLemma ?_
            funext k
            by_cases hk : ∃ i : p, key i.val = k
            obtain ⟨i, rfl⟩ := hk
            exact Trans.trans (h.read this ..) (hc i)
            simp [h.grouped, not_exists.mp hk]
            refine .symm <| by_contra fun hm' => ?_
            obtain ⟨j, rfl, hj'⟩ := localize m hm k hm'
            exact hk <| .intro ⟨j, by simp [p, hj']⟩ rfl
            let ⟨o, i⟩ := test p this c hm
            exact .intro ⟨.mk p o, c, i⟩ rfl)) |>.symm.trans
  cases nonempty_fintype Job
  let (j : Job) := Fintype.ofFinite <| State j
  simp [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
end
@[ext]
structure _root_.Nat.Capsule (Key Packet : Type*) bound where
  key : Key
  index : Fin bound
  packets : Fin (index.val + 1) → Packet
variable {b} {I α : Type*} [Fintype I]
abbrev _root_.Nat.Capsule.length (C : Nat.Capsule Key A b) :=
  C.index.val + 1
abbrev _root_.Finset.capsuleVolume (p : Finset <| Nat.Capsule Key A b) :=
  ∑ j : p, j.val.length
instance [Finite Key] [Finite A] : Finite <| Nat.Capsule Key A b := by
  apply
    Finite.of_injective (β := Key × Σ i, Fin (i.val + 1) → A) fun C =>
      (C.key, .mk C.index C.packets)
  rintro ⟨⟩ ⟨⟩
  simp_all
variable (f : α → A)
theorem _root_.Recut.total_contents [AddCommMonoid A] (v : I → Option α) :
    f.jobsTotal v.contents = ∑ i, (v i).elim 0 f := by
  simp [Function.contents]
  congr with i
  cases v i <;> simp [Jobs.total_apply]
theorem _root_.Recut.prod_contents [CommMonoid A] (v : I → Option α) :
    (v.contents.map f).prod = ∏ i, (v i).elim 1 f :=
  Recut.total_contents (A := Additive A) ..
variable [LinearOrder I] [LinearOrder (Option α)] {v w : I → Option α} (hv : Monotone v)
  (hw : Monotone w) (he : v.contents = w.contents)
include hv hw he
theorem _root_.Monotone.contents_inj_aux i : w i ≤ v i := by
  have auxLemma A [AddCommGroup A] (f : _ → A) : ∑ i, f (v i) = ∑ i, f (w i)
  let g x := f (Option.some x) - f Option.none
  have (u : I → Option α) : ∑ i, f (u i) - ∑ _ : I, f Option.none = g.jobsTotal u.contents
  rw [Recut.total_contents, Finset.sum_sub_distrib.infer2.symm]
  congr with i
  cases u i <;> simp [g]
  grind
  by_contra!
  let f x : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f _ < ∑ j, f (w j) by
    rw [auxLemma] at this
    omega
  apply Finset.sum_lt_sum.infer1 ⟨i, Finset.mem_univ.infer1, by grind⟩
  exact fun j => by grind [Monotone, le_total j i]
def _root_.Monotone.contents_inj :=
  funext fun i => le_antisymm (hw.contents_inj_aux hv he.symm i) (hv.contents_inj_aux hw he i)
omit hv hw he in
theorem _root_.Multiset.exists_contents_eq m :
    m.card ≤ Fintype.card I → ∃ v : I → Option α, Monotone v ∧ Function.contents v = m := by
  intro h
  let ⟨v, hv⟩ := m.exists_contents.infer1 h
  let := Fintype.orderIsoFinOfCardEq I rfl |>.symm
  exact ⟨v ∘ Tuple.sort v ∘ this.toEquiv, Tuple.monotone_sort.infer1.comp this.monotone,
      Trans.trans this.toEquiv.sum_comp.infer1 (Trans.trans Equiv.sum_comp.infer2 hv)⟩
end
  -- Revised for ShortFLT9, adapted from OpenAI.
/-!# Second cut of the tensor diagonal: factoring a soup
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
variable {C : Type} {n b}
def _root_.Function.sparseSummary (f : Fin n → C × Nat.Signed b) :=
  ∑ i, Int.postAt (f i).1 (f i).2.val
section
variable [LinearOrder C] (f : Fin n → C × Nat.Signed b)
def _root_.Function.Sorted :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (f · |>.1)
variable (hf : f.Sorted) {f}
include hf
theorem _root_.Function.Sorted.read i : f.sparseSummary (f i |>.1) = (f i).2.val := by
  simp [Function.sparseSummary, Diagonal.postAt_apply, hf.2.injective.eq_iff]
def _root_.Function.Sorted.index q (hq : f.sparseSummary = q) : n.Fin ≃o { a // q a ≠ 0 } := by
  let g i : { a // q a ≠ 0 }
  use f i |>.1
  simpa [hq.symm, hf.read] using hf.1 i
  have : StrictMono g := fun _ _ h => hf.2 h
  refine this.orderIsoOfSurjective _ fun a => by_contra fun hn => a.property ?_
  simp [← hq.congrFun, Function.sparseSummary]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩
end
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutWidth :=
  s.B 1000
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutFuel :=
  s.B <| 10 ^ 200
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter extends s.Soup where
  small : toSoup.SmallA
  data : toSoup.FastData s.recutWidth s.recutFuel
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutBlock :=
  s.B <| 10 ^ 950
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.packetLimit :=
  s.B <| 10 ^ 960
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.amountFuel :=
  s.B <| 10 ^ 220
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutQuota :=
  3 *
    (s.N *
      s.B
        (OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
          OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap))
instance (s : Scale) : BoundCore.Unfold s.recutQuota (3*(s.N*s.B (peak-gap))) := ⟨rfl⟩
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' :=
  s.packetLimit.Fin
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index'.recutSlots {s}
    (n : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Index' s) :=
  Fin (n.val + 1)
abbrev _root_.Recut.Extra :=
  Option Bool
def _root_.Int.recutExtra (c e ne : ℤ) : FnZ Recut.Extra
  | Option.none => c
  | Bool.true => e
  | Bool.false => ne
theorem _root_.LE.le.emits_extra {D} {f : FnZ C} u :
    u.natAbs ≤ 2 ^ b →
      D.Digits n b f →
        (∀ a, (f a).natAbs ≤ 2 ^ b) →
          Codec.bool.option.Emits n D ((b + 2) * (b + 3)) fun a =>
            Int.recutExtra u (f a) (-f a) := by
  refine fun hu hf hb => .dense ?_ ?_ ?_
  rintro (_ | _ | _)
  exact Int.digitsConst.infer1
  exact hf.neg.infer1 hb
  exact hf.mono (by grind)
  rintro a (_ | _ | _) <;>
    apply
      le_trans.infer1 <|
        Nat.pow_le_pow_right (of_decide_eq_true rfl) <|
          Trans.trans Nat.le_add_right.infer2 (Nat.le_mul_of_pos_right.infer1 (by omega))
  assumption
  simp [Int.recutExtra]
  tauto
  tauto
  exact Trans.trans Nat.le_add_left.infer2 (Nat.le_mul_of_pos_left.infer1 (by omega))
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.once {C : Type} (v : FnZ C)
    (p : s.pid) :=
  if p = Function.const _ Bool.false then v else 0
variable (A₁ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup s) {s} (A :
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.Public :=
  A₁.Coord ⊕ Recut.Extra
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow :
    A₁.Row → FnZ A₁.Public := fun r =>
  Sum.elim (A₁.charge r) <| Int.recutExtra 1 (A₁.exp r) <| -A₁.exp r
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicThreshold :
    FnB A₁.Public :=
  Sum.elim A₁.threshold Bool.false
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum :=
  A₁.publicRow.jobsTotal
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicSum_eq m :
    A₁.publicSum m =
      Sum.elim (A₁.charges m) ((Int.recutExtra m.card (A₁.exponent m)) (-A₁.exponent m)) := by
  change m.map.infer1.sum = _
  funext a
  rcases a with _ | _ | _ | _ <;>
    simp [Pi.multiset_sum_apply, Function.comp_def,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.publicRow,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.charges, Int.recutExtra,
      OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Soup.exponent]
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.offsets :=
  Int.recutExtra (-A.cap) 0 (-s.D)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicExt :
    s.pid → Bool → FnZ A.Public := fun p b =>
  Sum.elim (A.extCharge p b) (s.once A.offsets p)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.hot : A.Public :=
  .inr Bool.true
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Admits (x : s.Input)
    (q : FnZ A.Public) :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Packet :=
  A.Public × s.amountFuel.Signed
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Job :=
  s.packetLimit.Capsule A.Key A.Packet
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Profile :=
  Finset A.Job
variable (j : A.Job)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary :=
  j.packets.sparseSummary
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.net (p : A.Profile) :=
  ∑ j : p, A.summary j.val
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.temperature p :=
  A.net p A.hot
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Allowed x
    (p : A.Profile) where
  distinct : Nat.Capsule.key.Distinct p
  volume : p.capsuleVolume ≤ s.recutQuota
  admits : A.Admits x <| A.net p
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.publicCodec :
    Codec A.Public :=
  A.data.coord.sum Codec.bool.option
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packetCodec :
    Codec A.Packet :=
  A.publicCodec.prod Nat.codecSigned.infer1
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Vec :=
  s.recutBlock.Fin → Option A.Row
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Sorted :=
  letI := A.publicCodec.order
  j.packets.Sorted
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Ordered (v : A.Vec) :=
  letI := A.data.row.option.order
  Monotone v
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pure k (v : A.Vec) :=
  ∀ r ∈ v.contents, A.key r = k
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.Pass v :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧ A.publicSum v.contents = A.summary j
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.State :=
  { v // A.Pass j v }
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit (v : A.State j) :=
  v.val.contents
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sorted_load {j} :
    A.Sorted j → Function.diagonalLoad (A.summary j) = j.length := fun h =>
  letI := A.publicCodec.order
  (Nat.card_congr (h.index.infer1 rfl).symm.toEquiv).trans Nat.card_fin.infer1
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit_ne v :
    A.emit j v = 0 → False := fun e => by
      unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.emit at e
      grind [A.sorted_load v.property.1, v.property.2.2.2, Diagonal.load_zero]
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.faithful :
    Jobs.Faithful Nat.Capsule.key A.key A.emit
    where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w
    e := by
    let ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero <| A.emit_ne i v
    rcases v.property.1, w.property.1 with ⟨hi, hj⟩
    have :=
      (v.property.2.2.1.infer1 hr).symm.trans (w.property.2.2.1.infer1 <| by rwa [e] at hr)
    have he : A.summary i = A.summary j
    rw [v.property.2.2.2.symm, w.property.2.2.2.symm]
    tauto
    have :=
      Fin.ext <| Nat.succ.inj (by grind [A.sorted_load, A.sorted_load hj] : i.length = j.length)
    rcases i
    cases this
    cases this
    let := A.publicCodec.order
    exact congrArg.infer1 <| funext fun l => by
      unfold OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.summary at he
      have := congrArg (· l |>.val) (Subsingleton.elim.infer2 : hi.index.infer1 he = hj.index _ rfl)
      refine Prod.ext this <| Subtype.ext ?_
      rw [hi.read.infer1.symm, hj.read.infer1.symm, he]
      tauto
  inj j v w
    e :=
    letI := A.data.row.option.order
    Subtype.ext (v.property.2.1.contents_inj w.property.2.1 e)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.factor :=
  ∑ᶠ v, A.weights (A.emit j v)
variable (s)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape :=
  s.B <| 10 ^ 230
def _root_.Recut.recutIndex :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak -
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap / 2
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutVolume :=
  s.N * s.B Recut.recutIndex
instance (s : Scale) : BoundCore.Unfold s.recutVolume (s.N*s.B Recut.recutIndex) := ⟨rfl⟩
variable (n₁ : s.Index') {s}
def _root_.Fin.recutTerminals :=
  (n₁.val + 1) * s.recutTape
instance (s : Scale) (n : s.Index') : BoundCore.Unfold (Fin.recutTerminals n)
    ((n.val + 1) * s.recutTape) := ⟨rfl⟩
theorem _root_.Recut.terminals_pos : 0 < n₁.recutTerminals :=
  Nat.mul_pos Nat.succ_pos.infer1 s.B_pos.infer1
abbrev _root_.Fin.Terminals :=
  n₁.recutTerminals.Fin
def _root_.Fin.recutTerminal : n₁.recutSlots × s.recutTape.Fin ≃ n₁.Terminals := by
  apply Fintype.equivOfCardEq
  simp
  rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.sum_terminals
    {x p} : A.Allowed x p → ∑ j : p, j.val.index.recutTerminals ≤ s.recutVolume := fun h => by
      simp [Fin.recutTerminals, Finset.sum_mul.infer3.symm]
      change p.capsuleVolume * s.recutTape ≤ _
      haveI := diag_hint s h.volume; exact diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.public_fast :
    A.publicCodec.Fast s.recutWidth (s.B (10 ^ 210)) :=
        A.data.coord_fast.sum Codec.fast_bool.option |>.mono <| diag_bound s rfl
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.packet_fast :
    A.packetCodec.Fast s.recutWidth (s.B (10 ^ 225)) :=
        (A.public_fast.prod Codec.fast_signed.infer1).mono <| diag_bound s rfl
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.word k p :=
  let := A.data.key.prod A.packetCodec
  this.patch
    (this.intoFin
      (A.data.key_fast.prod A.packet_fast |>.mono <| diag_bound s rfl :
          A.data.key.prod A.packetCodec |>.Fast _ <|
            OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.recutTape s).len_le)
    (k, p)
def _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Starter.bits t :=
  let := Fin.recutTerminal.infer1 |>.symm t
  A.word j.key (j.packets this.1) this.2
