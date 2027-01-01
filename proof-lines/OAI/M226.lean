-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
noncomputable section
open Classical
section
open Topology
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.LE.le.selector {X J S} {s : Finset S} {L : Layout S X}
    (hL : L.supp ⊆ s) (g : J → _) (hg : ∀ j, L.Local L <| g j) :
    ∃ f : X × (s → J) → X,
      (L.prod (Subtype.val.layoutShared J)).Local L f ∧
        ∀ x j, f (x, fun _ => j) = g j x := by
  choose f hf using fun z : X × (s → J) =>
    L.glue z.1 (fun ξ₁ => if h : ξ₁ ∈ s then g (z.2 _) z.1 else z.1)
  refine ⟨f, fun a x y h => ?_, fun x j => L.separate fun a => ?_⟩
  refine L.trans hf.infer2 (L.trans ?_ (L.symm hf.infer2))
  split
  rename_i ha
  rw [h.2 ⟨a, ha⟩ rfl]
  exact hg.infer1 a h.1
  exact h.1
  by_cases a ∈ s
  grind
  grind [L.rel_of_notMem]
variable {S K} [Field K] {v : AbsoluteValue K ℝ} (p : v.FlexPrice S) (s : Finset S)
def _root_.AbsoluteValue.FlexPrice.Crude :=
  ∃ c,
    0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout ..},
        L.supp ⊆ s →
          ∀ (T : I → X → K) {b},
            (∀ i, p.val L (T i) ≤ b) →
              p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))
def _root_.AbsoluteValue.FlexPrice.Fold w :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout ..},
    L.supp ⊆ s →
      ∀ T : I → X → K, p.val L (∑ i, T i) ≤ Real.soft w (p.val L <| T ·)
variable {w p s} {X I : Type} {n : ℕ}
lemma _root_.AbsoluteValue.FlexPrice.Fold.crude : p.Fold s w → 0 ≤ w → p.Crude s :=
  fun h hw => ⟨w, hw, fun hL T _ hub => Trans.trans (h hL T) (hw.soft_le_add_log_card hub)⟩
lemma _root_.LE.le.le_of_log_types (I : Type) [Fintype I] {x : WithBot ℝ} {y c} :
    0 ≤ c → (∀ n, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) → x ≤ y :=
        fun hc h => by
      cases x
      tauto
      cases y
      simpa using h 1
      rename_i y
      apply WithBot.coe_le_coe.mpr
      apply
        ge_of_tendsto <|
          by
          have := Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)
          simpa using (this.mul_const (Real.log 2)).const_mul c |>.const_add y
      filter_upwards [self_mem_nhdsWithin] with ε this
      let ⟨n, hn, he⟩ :=
        ((Filter.eventually_gt_atTop 0).and (LT.lt.eventually_bits_types I this)).exists
      specialize h n
      rw [WithBot.coe_nsmul.infer2.symm, WithBot.coe_nsmul.infer2.symm, WithBot.coe_add.infer2.symm,
        WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul, Nat.card_eq_fintype_card.symm,
        Flat.bits_log.infer1.symm] at h
      apply le_of_mul_le_mul_left.infer1 <| Nat.cast_pos.mpr hn
      linarith [he.mul_le_mul_of_nonneg_left (mul_nonneg hc (Real.log_pos one_lt_two).le)]
abbrev _root_.Function.flexPriceWord (T : I → X → K) (f : n.Fin → I) :=
  tpi fun xc => T (f xc)
def _root_.AbsoluteValue.FlexPrice.pow_expand [Fintype I] (T : I → X → K) n :
    Nat.tpow (∑ i, T i) n = ∑ f, T.flexPriceWord f := funext fun _ => by simp [Fintype.prod_sum]
abbrev _root_.Function.flexPriceFiber (a : I → Fin (n + 1)) :=
  { f // Function.wordType f = a }
variable [Finite X] [Fintype I] (p)
def _root_.AbsoluteValue.FlexPrice.pot w (L : Layout ..) (T : I → X → K) a :=
  Real.soft w fun f : Function.flexPriceFiber a =>
    p.val (L.pow n) <| Function.flexPriceWord T f.val
lemma _root_.AbsoluteValue.FlexPrice.soft_expand w L (T : I → X → K) n :
    n • w.soft (p.val L <| T ·) =
      Real.soft w fun a : I → Fin (n + 1) => AbsoluteValue.FlexPrice.pot p w L T a := by
  simp [AbsoluteValue.FlexPrice.pot, p.val_tpi]
  rw [Fin.sum_const.infer2.symm]
  by_cases h : w = 0
  simp only [h, ExtendedRiemannHypothesis.soft_zero]
  apply le_antisymm
  by_cases hn : Nonempty I
  let ⟨x, _, hx⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (p.val L <| T ·)
  exact hx ▸ by
    exact
    Finset.le_sup_of_le (Finset.mem_univ <| Function.wordType fun _ => x) <|
      Finset.le_sup_of_le (Finset.mem_univ ⟨fun _ => x, rfl⟩) le_rfl
  have := not_nonempty_iff.mp hn
  cases n <;> simp [succ_nsmul, eq_iff_true_of_subsingleton]
  exact
    Finset.sup_le fun a _ =>
      Finset.sup_le fun g _ =>
        Finset.sum_le_sum fun i _ =>
          Finset.le_sup (f := fun x => p.val L (T x)) Finset.mem_univ.infer1
  refine h.inv_ne_zero.scaleBot_injective (ExtendedRiemannHypothesis.expBot_injective ?_)
  have aux s (f : n.Fin → WithBot ℝ) :
    WithBot.expBot (w⁻¹.scaleBot (∑ i ∈ s, f i)) =
      ∏ i ∈ s, WithBot.expBot (w⁻¹.scaleBot (f i))
  induction s using Finset.induction_on <;>
    simp_all [ExtendedRiemannHypothesis.expBot_add, ExtendedRiemannHypothesis.scaleBot_add]
  simpa only [h.expBot_soft, aux, Fintype.prod_sum] using Fintype.sum_fiberwise.infer2.symm
lemma _root_.AbsoluteValue.FlexPrice.pot_eq w L (T : I → X → K) {a}
    (f : a.flexPriceFiber) :
    p.pot w L T a =
      p.val (L.pow n) (T.flexPriceWord f.val) +
        ↑(w * Real.log (Fintype.card a.flexPriceFiber)) := by
  have : Nonempty.infer1 := .intro f
  rw [AbsoluteValue.FlexPrice.pot, ExtendedRiemannHypothesis.soft_const.infer2.symm]
  congr with g
  let ⟨e, he⟩ := Eq.perm_of_wordType_eq <| g.property.trans f.property.symm
  simp [p.val_tpi]
  apply e.sum_equiv
  grind
lemma _root_.AbsoluteValue.FlexPrice.Crude.fold_of_shared {p : v.FlexPrice S} :
    p.Crude s →
      s.Nonempty →
        0 ≤ w →
          (∀ J [Fintype J] [Nonempty J],
              p.val (Subtype.val.layoutShared J) (Function.tensorShared s J K) ≤
                ↑(w * Real.log (Fintype.card J))) →
            p.Fold s w := fun ⟨c, hc, h⟩ hs hw hsh X I _ _ L hL T => hc.le_of_log_types I fun n =>
                by
              rw [p.val_tpow.infer3.symm, AbsoluteValue.FlexPrice.pow_expand, ←
                Fintype.sum_fiberwise Function.wordType, AbsoluteValue.FlexPrice.soft_expand]
              have hL := Trans.trans (L.supp_pow n) hL
              refine h hL _ fun a => le_trans ?_ (hw.le_soft _ a)
              cases isEmpty_or_nonempty a.flexPriceFiber
              simp
              rename_i hn
              rw [AbsoluteValue.FlexPrice.pot_eq ..]
              refine le_trans ?_ (le_rfl.add_le_add (hsh _))
              rw [← p.val_tmul]
              have := hs.to_subtype
              choose e he using fun g : a.flexPriceFiber =>
                Eq.perm_of_wordType_eq (hn.choice.property.trans g.property.symm)
              let ⟨f, hf, eq⟩ := hL.selector (fun i x j => x (e i j)) fun i _ _ _ h j => h (e i j)
              refine
                ((p.val_contract_le (L.pow n) (Subtype.val.layoutShared a.flexPriceFiber) fun z =>
                          z.2.tensorShared s a.flexPriceFiber K *
                            T.flexPriceWord hn.choice.val (f z)).trans_eq'
                      ?_).trans
                  ?_
              congr
              funext x
              rw [Finset.sum_apply, Layout.sum_shared_mul fun y => T.flexPriceWord hn.choice.val
                  (f (x, y))]
              congr with i
              exact (e i).prod_equiv _ _ (by simp_all)
              exact p.val_le_of_pull (hf.prod (L.pow.infer1.local_snd _)) fun _ => mul_comm ..
lemma _root_.AbsoluteValue.FlexPrice.le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh :
      ∀ J [Fintype J] [Nonempty J],
        ↑(w * Real.log (Fintype.card J)) ≤
          p.val (Subtype.val.layoutShared J) (Function.tensorShared s J K))
    {L : Layout ..} (hL : L.supp ⊆ s) {T : I → X → K} :
    s.IsBlock L T → (w.soft fun i => p.val L <| T i) ≤ p.val L (∑ i, T i) := by
  refine fun hb => hw.le_of_log_types I fun n => ?_
  rw [AbsoluteValue.FlexPrice.soft_expand, p.val_tpow.infer3.symm,
      AbsoluteValue.FlexPrice.pow_expand]
  refine hw.soft_le_add_log_card fun a => ?_
  cases isEmpty_or_nonempty a.flexPriceFiber
  simp [AbsoluteValue.FlexPrice.pot]
  rename_i hn
  rw [AbsoluteValue.FlexPrice.pot_eq ..]
  apply le_trans (le_rfl.add_le_add (hsh _))
  rw [← p.val_tmul]
  let A := L.pow n
  let D := T.flexPriceWord (n := n)
  have ht : s.IsBlock A D
  intro a ha i j x y r hx hy
  simp [D, Finset.prod_eq_zero_iff] at hx hy
  exact funext fun k => ((hb a ha) _ _) _ _ (r k) (hx k) <| hy k
  have := Trans.trans (L.supp_pow n) hL
  choose e he using fun g : a.flexPriceFiber =>
    Eq.perm_of_wordType_eq (g.property.trans hn.choice.property.symm)
  let g := fun i (x : n.Fin → X) => x ∘ e i
  have hU i x : T.flexPriceWord hn.choice.val x = D i.val (g i x) :=
    (((e i).prod_equiv _ _) (by simp_all [g])).symm
  let ⟨f, hf, eq⟩ := this.selector g fun i _ _ _ h j => h (e i j)
  let P (a : s) q := ∃ z, A.rel a (f q) z ∧ D (q.2 a) z ≠ 0
  let M q := if ∀ a, P a q then (1 : K) else 0
  refine p.val_le_of_pull_mul hf (g := M) ?_ (by grind) ?_
  rw [(by simp [M, Finset.prod_boole] : M = fun ξ₁ => ∏ a, if P a ξ₁ then 1 else 0)]
  refine Layout.pure_prod fun a _ => Layout.At.pure (s := a.val) fun x y r => ?_
  have : P a x ↔ P a y
  unfold P
  exact
    r.2 a rfl ▸
      exists_congr fun z => and_congr_left fun _ => ⟨A.trans (A.symm (hf a r)), A.trans <| hf a r⟩
  simp_all
  intro ⟨x, b⟩
  let := (x, b)
  have uniq i (hi : D i (f this) ≠ 0) (hp : ∀ c, P c this) c : i = b c
  exact (hp c).elim fun z ⟨hz, hne⟩ =>
    ((ht _ c.property) _ _) _ _ hz hi hne
  rw [Tensor.tmul_apply, Finset.sum_apply]
  unfold M Function.tensorShared
  split
  rw [mul_one, hU .., ←
    (by
      convert eq.infer2 using 3
      grind : f this = g (b (.mk hs.choose hs.choose_spec)) x)]
  split
  rw [mul_one, Finset.sum_eq_single.infer1 fun i _ hi => by by_contra; tauto (by simp)]
  rename_i hp
  exact Classical.byContradiction fun hn => hp fun c => ⟨_, A.refl.infer2, by grind⟩
  rename_i hb
  rw [MulZeroClass.mul_zero]
  split
  rename_i hp
  rw [mul_one, Finset.sum_eq_zero]
  refine fun i _ => by_contra fun hn => ?_
  exact hb fun c d => Subtype.ext <| (uniq i hn hp c).symm.trans (by solve_by_elim)
  simp
end
section
attribute [local instance 1] Fintype.ofFinite
  -- Revised for ShortFLT9, adapted from OpenAI.
open Pointwise
variable {K S S' X : Type} [Field K]
section
variable {x y : K} {a b}
lemma _root_.Real.ShortEntry.mono : a.ShortEntry x → a ≤ b → Real.ShortEntry b x := fun h g k =>
  ⟨h k, fun σ => Trans.trans ((h k).2 σ) (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩
lemma _root_.Real.ShortEntry.mul :
    a.ShortEntry x → b.ShortEntry y → Real.ShortEntry (a + b) (x * y) := by
  refine fun h g k => ⟨(h k).1.mul (g k), fun σ => ?_⟩
  rw [map_mul, norm_mul, Real.rpow_add (by norm_num)]
  gcongr
  exact h k |>.2 σ
  exact g k |>.2 σ
end
section
variable {A B : Set (TensorPrice.Obj K S)} {c b c' b' x} [Fintype X] {L} {t : X → K}
  (h : A.Tests c b L t)
lemma _root_.Set.dualBoundZero (A : Set (TensorPrice.Obj K S)) c b : Real.DualBound A c b 0 := by
  intro X _ L t e
  have := TensorPrice.Raw.obj_zero.mp e
  exact ⟨∅, by simpa using by positivity, by simp_all⟩
def _root_.Set.Tests.ticket : c.DualBound A b (L.rawOf t).obj := fun Y fy M s he => by
  by_cases z : (M.rawOf s).obj = 0
  exact A.dualBoundZero.infer3 M s z
  let ⟨e, hl, hv⟩ := z.iso_of he
  change ∀ y, s y = t.infer1 at hv
  let ⟨W, hb, hw, h⟩ := h
  refine
    ⟨W.image fun w y => w <| e y,
      Trans.trans (Nat.cast_le.mpr Finset.card_image_le) hb, ?_, ?_⟩
  intro _ hwi
  obtain ⟨w, hwi, rfl⟩ := Finset.mem_image.mp hwi
  have : (M.rawOf fun xc => w (e xc)).obj = (L.rawOf w).obj :=
    TensorPrice.Raw.obj_eq.mpr <| .inl ⟨e, hl, fun _ => rfl⟩
  grind
  intro f ht g
  simp [hv, e.symm.sum_comp.infer1.symm]
  exact (h.infer1 fun _ => ht.infer1) fun w hwi => by
    rw [e.sum_comp.infer1.symm]
    simpa using g.infer1 hwi.mem_image_of_mem.infer1
lemma _root_.Membership.mem.dualBoundRefl (h : x ∈ A) c : Real.DualBound A c 0 x :=
    fun _ _ _ t e => ⟨{ t }, by simp_all⟩
lemma _root_.Real.DualBound.mono :
    c.DualBound A b x → A ⊆ B → c' ≤ c → b ≤ b' → c'.DualBound B b' x := by
  intro h hab hc hb X _ L t e
  let ⟨W, hw, hA, g⟩ := h.infer1 _ _ e
  use W, hw.trans (by simp_all), by solve_by_elim, fun f ht => g f fun _ => ht.infer1.mono hc
def _root_.Set.Tests.trans (g : ∀ w, (L.rawOf w).obj ∈ A → B.Tests c b' L w) :
    B.Tests c (b + b') L t := by
  let ⟨W, hw, hA, h⟩ := h
  choose W' hw' hB hg using fun w : W => g w <| hA w w.prop
  refine ⟨Finset.univ.biUnion W', ?_, ?_, fun f ht r => h f ht ?_⟩
  rw [Real.rpow_add (by norm_num)]
  apply Nat.cast_le.mpr Finset.card_biUnion_le |>.trans
  simp
  apply (Finset.sum_le_card_nsmul.infer2 _ (by solve_by_elim)).trans
  simpa using hw.mul_le_mul_of_nonneg_right (by positivity)
  grind
  intro w hm
  exact hg ⟨w, hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ.infer1, hz⟩)
end
variable {A : TensorPrice.Alpha K S} {B x m n₁}
lemma _root_.LT.lt.word_single : (m, x) ∈ A → 0 < m → x ∈ A.Words m := fun h hm =>
  Submonoid.subset_closure ⟨_, .intro h hm, rfl⟩
lemma _root_.Membership.mem.word_mul :
    x ∈ A.Words m → B ∈ A.Words n₁ → x * B ∈ A.Words (m + n₁) := fun h g =>
  A.generators.closure.mul_mem h g
lemma _root_.TensorPrice.word_one : 1 ∈ A.Words 0 :=
  A.generators.closure.one_mem
lemma _root_.LE.le.words_mono : A ⊆ B → A.Words n₁ ⊆ B.Words n₁ := fun h _ hx =>
  hx.closure_mono (Set.image_mono h.inter_subset_inter_left.infer1)
@[elab_as_elim]
lemma _root_.Membership.mem.word_induction {p : ℕ → _ → Prop} :
    x ∈ A.Words n₁ →
      p 0 1 →
        (∀ m x, 0 < m → (m, x) ∈ A → p m x) →
          (∀ m x n₁ y, p m x → p n₁ y → p (m + n₁) (x * y)) → p n₁ x := fun h one atom mul => by
            apply
              Submonoid.closure_induction (motive := fun i _ => p i.1.toAdd i.2) _ one
                (fun _ _ _ _ => mul _ _ _ _) h
            intro _ ⟨_, .intro hy hm, rfl⟩
            tauto
def _root_.TensorPrice.Raw.Light (r : TensorPrice.Raw K S) c :=
  ∃ d, d ≠ 0 ∧ ∀ i, Real.ShortEntry (c - bits r.X) (d * r.val i)
def _root_.TensorPrice.Obj.Light (x : TensorPrice.Obj K S) c :=
  ∃ r : TensorPrice.Raw .., r.obj = x ∧ r.Light c
variable {x₁ y : TensorPrice.Obj K S} {a b c}
lemma _root_.TensorPrice.Obj.Light.mono : x₁.Light a → a ≤ b → x₁.Light b := fun h hab =>
  let ⟨r, e, ⟨d, hd, g⟩⟩ := h
  (.intro r <| .intro e
    ⟨d, hd, fun i => g.infer1.mono <| by gcongr⟩)
lemma _root_.TensorPrice.Obj.Light.one : (1 : TensorPrice.Obj K S) |>.Light 0 := by
  use TensorPrice.Raw.one .., rfl, 1, one_ne_zero
  simp [Tensor.bits_subsingleton]
  exact fun _ => ⟨isIntegral_one, by simp⟩
lemma _root_.TensorPrice.Obj.Light.mul : x₁.Light a → y.Light b → (x₁ * y).Light (a + b) := by
  rintro ⟨r, rfl, d, hd, u⟩ ⟨s, rfl, e, he, v⟩
  refine ⟨r.prod s, rfl, d * e, hd.mul_ne_zero he, fun ⟨i, j⟩ => ?_⟩
  have := Nonempty.intro i
  have := Nonempty.intro j
  simpa [Tensor.bits_prod, add_sub_add_comm, mul_mul_mul_comm] using u.infer1.mul (v j)
open NumberField in
lemma _root_.TensorPrice.Obj.exists_light (x : TensorPrice.Obj K S) :
    ∃ a, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  by_cases hK : NumberField K
  swap
  use 0, le_rfl, r, rfl, 1, one_ne_zero, fun _ hn => (hK hn).elim
  let ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) r.val
  let ⟨C, hC⟩ :=
    (Set.finite_range fun j : r.X × (K →+* ℂ) => ‖j.2 (d.val * r.val j.1)‖).bddAbove
  let ⟨n, hn⟩ := one_lt_two.pow_unbounded_of_one_lt C
  use n + bits r.X, add_nonneg (by positivity) Tensor.bits_nonneg.infer1, r, rfl, d.val, by simp
  refine fun i _ => .intro ?_ fun σ => ?_
  let ⟨z, hz⟩ := h i
  rw [Algebra.smul_def] at hz
  exact hz ▸ z.prop
  simpa using Trans.trans (hC (Set.mem_range_self (i, σ))) hn.le
lemma _root_.Real.DualBound.mul {A B p q} :
    Real.DualBound A (c + a) p x₁ →
      Real.DualBound B (c + b) q y →
        y.Light a → (∀ z ∈ A, z.Light b) → c.DualBound (A * B) (p + q) (x₁ * y) := by
  have go {X a} [Fintype X] (t : X → K) (W : Finset <| X → K)
    (h :
      ∀ f : X → K,
        (∀ x₁, Real.ShortEntry (c + a) <| f x₁) →
          (∀ w ∈ W, ∑ x₁, f x₁ * w x₁ = 0) → ∑ x₁, f x₁ * t x₁ = 0)
    (r : TensorPrice.Raw K S) [Fintype r.X] (hr : r.obj.Light a) (f : X → r.X → K)
    (hf : ∀ i j, c.ShortEntry (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
    let ⟨s, e, ⟨d, hd, hg⟩⟩ := hr
    rcases TensorPrice.Raw.obj_eq.mp e.symm with ⟨e', _, hv⟩ | ⟨z, _⟩
    have g : ∀ i, Real.ShortEntry (a - bits r.X) <| d * r.val i
    exact fun _ => by simpa [e'.bits_congr, hv] using hg.infer1
    let F i := ∑ j, f i j * (d * r.val j)
    have eq (w : X → K) : ∑ i, F i * w i = d * ∑ i, ∑ j, f i j * (w i * r.val j)
    simp [F, Finset.mul_sum, mul_comm, mul_left_comm]
    apply mul_eq_zero.mp.infer1 |>.resolve_left hd
    rw [eq.infer1.symm]
    refine (h F fun i => ?_) <| by simp_all
    let H j := (hf i j).mul (g j)
    refine fun k => ⟨IsIntegral.sum _ fun j _ => H j k, fun σ => ?_⟩
    rw [map_sum]
    refine norm_sum_le.infer2.trans <|
        (Finset.sum_le_card_nsmul _ _ _ fun j _ => H j k |>.2 σ).trans ?_
    simp
    apply (mul_le_mul_of_nonneg_right (Tensor.card_le_rpow_bits r.X) (by positivity)).trans
    rw [← Real.rpow_add zero_lt_two]
    ring_nf
    rfl
    simp_all
  intro h g ha hb
  obtain ⟨r, rfl⟩ := x₁.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let ⟨U, hu, hm, H⟩ := h _ _ _ rfl
  let ⟨V, hv, hn, G⟩ := g _ _ _ rfl
  refine
    Set.Tests.ticket
      ⟨U ×ˢ V |>.image fun w => w.1.tensorTmul w.2,
        le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_, ?_, ?_⟩
  rw [Finset.card_product, Nat.cast_mul, Real.rpow_add zero_lt_two]
  gcongr
  intro _ h
  obtain ⟨⟨⟩, e, rfl⟩ := Finset.mem_image.mp h
  simp at e
  exact Set.mul_mem_mul (hm _ e.1) <| hn _ e.2
  intro f hf hw
  rw [Fintype.sum_prod_type]
  apply (go _ _) H s ha _ fun _ _ => hf _
  intro u hu
  rw [Finset.sum_comm]
  simp_rw [mul_comm.infer1 (s.val _)]
  exact (go _ _ G _ (hb _ (hm _ hu)) _ fun _ _ => hf.infer1) fun v hv => by
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type, mul_comm] using
      hw.infer1 <| Finset.mem_image_of_mem _ (a := (u, v)) (by simp_all)
lemma _root_.Set.Finite.words_light (h : A.Finite) : ∃ R, 0 ≤ R ∧ ∀ n, ∀ x ∈ A.Words n, x.Light
    (R * n) := by
  choose a _ ha using TensorPrice.Obj.exists_light (K := K)
  let ⟨C, hC⟩ := (h.image fun p => a p.2).bddAbove
  refine ⟨Max.max 0 C, le_max_left.infer2, fun n x g => g.word_induction ?_ ?_ ?_⟩
  simpa using TensorPrice.Obj.Light.one
  intro m x hm hx
  exact
    (ha x).mono
      (Trans.trans (hC ⟨_, hx, rfl⟩)
        (Trans.trans le_max_right.infer2 (le_mul_of_one_le_right le_max_left.infer2 (by simpa))))
  simp_all [mul_add, TensorPrice.Obj.Light.mul]
variable (A)
def _root_.TensorPrice.Alpha.Single m x p :=
  ∃ D, D.Finite ∧ D ⊆ A ∧ ∀ c, Real.DualBound (D.Words m) c p x
def _root_.TensorPrice.Alpha.Complete :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ A.Single m x p
variable {q f g A} (h : Function.LeftInverse g f) {x₁ : TensorPrice.Obj K S}
lemma _root_.TensorPrice.Alpha.Single.mono :
    A.Single m x n₁ → A ⊆ B → n₁ ≤ q → B.Single m x q := fun h g l =>
  let ⟨D, f, s, t⟩ := h
  ⟨D, f, s.trans g, fun c => t.infer1.mono (by simp_all) le_rfl l⟩
lemma _root_.LT.lt.atom : (m, x) ∈ A → 0 < m → A.Single m x 0 := fun h hm =>
  ⟨_, Set.finite_singleton.infer1, Set.singleton_subset_iff.mpr h,
    Membership.mem.dualBoundRefl (hm.word_single rfl)⟩
lemma _root_.TensorPrice.Alpha.Single.powers :
    A.Single m x n₁ →
      ∃ D, D.Finite ∧ D ⊆ A ∧ ∀ n c, Real.DualBound (D.Words (m * n)) c (n₁ * n) <| x ^ n := by
  intro ⟨D, f, s, t⟩
  let ⟨_, _, ha⟩ := x.exists_light
  let ⟨_, _, hb⟩ := f.words_light
  use D, f, s
  intro n
  induction n
  simpa using TensorPrice.word_one.dualBoundRefl
  rename_i ih
  intro
  simp [mul_add]
  exact
    ih.infer1.mul t.infer1 ha hb.infer1 |>.mono
      (by
        rintro _ ⟨_, h, _, g, rfl⟩
        exact h.word_mul g)
      le_rfl le_rfl
lemma _root_.Layout.of_sum [Finite X] L t [Fintype S'] (w : S' → X → K) (d : S' → K) : (∀ i, t i
    = ∑ j, d j * w j i) → (∀ j, A.Single m (L.rawOf (w j)).obj q) → A.Single m
    (Layout.rawOf L t).obj (bits S' + q) :=
  fun e h => by
    choose D f s t' using h
    refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s, fun c _ _ _ _ he => ?_⟩
    apply Set.Tests.trans (A := Set.range fun i => (L.rawOf (w i)).obj)
    refine (Set.Tests.ticket ?_) _ _ _ he
    refine
      ⟨Finset.univ.image w,
        Trans.trans (Nat.cast_le.mpr Finset.card_image_le) (Tensor.card_le_rpow_bits S'),
        by simp, ?_⟩
    exact fun f _ g => by
      simp [e, Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum.infer3.symm,
      g _ (Finset.mem_image_of_mem _ Finset.mem_univ.infer1)]
    exact fun _ ⟨i, hi⟩ => (t'.infer2.mono
        (LE.le.words_mono Set.subset_iUnion.infer2)) le_rfl le_rfl _ _ _ hi.symm
lemma _root_.Set.Live.complete {V : Set (TensorPrice.Obj K S)} :
    V.Live → V.Packets.Complete := fun ⟨x, hx, z⟩ => by
      intro m hm y
      obtain ⟨r, rfl⟩ := y.exists_rep
      refine
        ⟨_, add_nonneg Tensor.bits_nonneg.infer1 le_rfl,
          r.lay.of_sum r.val (fun i j => if j = i then 1 else 0) r.val (by simp) fun i =>
            hm.atom
              ⟨_, hx.pow_mem_pow,
                Ne.resPure z.pow_ne_zero.infer1 (r.lay.local_id.layoutPure_eq
                    (r.lay.local_const _ i))⟩⟩
def _root_.TensorPrice.Alpha.pre :
    TensorPrice.Alpha K S' → (S → S') → TensorPrice.Alpha K S := fun A f =>
  {p | (p.1, f.objMap p.2) ∈ A}
lemma _root_.Set.Finite.finite_pre {A : TensorPrice.Alpha K S'} {g : S' → S} :
    A.Finite → g.LeftInverse B → (A.pre B).Finite := fun ha h => (ha.image fun p =>
        (p.1, g.objMap p.2)).subset fun ⟨n, x⟩ hx => ⟨(n, B.objMap x), hx, by simp
        [Function.objMap_map, h.id, TensorPrice.Obj.map_id]⟩
include h
variable (A)
lemma _root_.Real.DualBound.word_unmap {A : TensorPrice.Alpha K S'} {m c b} :
    c.DualBound (A.Words m) b (f.objMap x₁) → Real.DualBound (Set.Words (A.pre f) m) c b x₁ := by
  intro t X _ L u e
  let ⟨W, hw, hA, H⟩ := t _ _ u (congrArg f.objMap e)
  refine
    ⟨W.filter fun ξ₁ => ξ₁ ≠ 0, Trans.trans (Nat.cast_le.mpr Finset.card_filter_le.infer2) hw,
      ?_, fun v hv r => H v hv ?_⟩
  intro w hwi
  let ⟨hm, hz⟩ := Finset.mem_filter.mp hwi
  let x₁ := (L.rawOf w).obj
  have : x₁ ≠ 0 := TensorPrice.Raw.obj_ne.mpr hz
  have go n y (hy : y ∈ A.Words n) : y ∣ f.objMap x₁ → g.objMap y ∈ Set.Words (A.pre f) n
  apply hy.word_induction ..
  simpa using TensorPrice.word_one
  intro n z hn hz dvd
  apply hn.word_single _
  change _ ∈ A
  rwa [Function.objMap_map,
    Set.EqOn.objMap_congr
      (fun a ha => by
        have : z.supp ⊆ Set.range f
        apply (dvd.supp_of_dvd (by simpa)).trans
        rw [TensorPrice.Raw.map_obj.infer2.symm, Not.supp_obj (by simpa)]
        simp
        grind : Set.EqOn _ id z.supp),
    TensorPrice.Obj.map_id]
  intro m a n b ha hb dvd
  simp
  exact
    Membership.mem.word_mul (ha (Trans.trans dvd_mul_right.infer2 dvd))
      (hb (Trans.trans dvd_mul_left.infer2 dvd))
  have := go _ (f.objMap x₁) (hA _ hm) dvd_rfl
  rwa [Function.objMap_map, h.id, TensorPrice.Obj.map_id] at this
  exact fun w hm => by by_cases w = 0 <;> simp_all
end
  -- Revised for ShortFLT9, adapted from OpenAI.
class _root_.Tensor.Tropical.SupDistrib A [CommMonoid A] [SemilatticeSup A] where
  mul_sup (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c
variable {A : Type*} [CommMonoid A] [SemilatticeSup A] (R₁ : A → A → Prop) (v : A → ℝ)
structure _root_.Function.Compatible where
  of_le {x y} : x ≤ y → R₁ x y
  trans {x y z} : R₁ x y → R₁ y z → R₁ x z
  mul_right {x y} z : R₁ x y → R₁ (x * z) (y * z)
  sup_le {x y z} : R₁ x z → R₁ y z → R₁ (x ⊔ y) z
  one_le x : R₁ 1 x
structure _root_.Function.IsPrice where
  mono {x y} : R₁ x y → v x ≤ v y
  mul x y : v (x * y) = v x + v y
  sup x y : v (x ⊔ y) = Max.max (v x) (v y)
def _root_.Function.IsPowerUnit u :=
  ∀ x, ∃ n, R₁ x <| u ^ n
def _root_.Function.catalytic x y :=
  ∃ c, R₁ (x * c) (y * c)
section
variable {u x y a b : A} (hR : R₁.Compatible) {R₁}
include hR
lemma _root_.Function.Compatible.refl x : R₁ x x :=
  hR.of_le le_rfl
lemma _root_.Function.Compatible.mul_left z (h : R₁ x y) : R₁ (z * x) (z * y) := by
  grind [hR.mul_right z h]
def _root_.Function.Compatible.mul (h : R₁ x a) (g : R₁ y b) :=
  hR.trans (hR.mul_right _ h) <| hR.mul_left.infer1 g
lemma _root_.Function.Compatible.pow n : R₁ x y → R₁ (x ^ n) (y ^ n) := by
  induction n <;> simp_all [pow_succ, hR.refl, hR.mul]
lemma _root_.Function.Compatible.pow_mono x {m n} (h : m ≤ n) : R₁ (x ^ m) <| x ^ n := by
  obtain ⟨k, rfl⟩ := h.exists_eq_add_of_le
  simpa [pow_add] using hR.mul_left.infer1 hR.one_le.infer1
lemma _root_.Function.Compatible.powers_of_catalytic (hu : R₁.IsPowerUnit u) : R₁.catalytic x y →
    ∃ k, ∀ n, R₁ (x ^ n) <| y ^ n * u ^ k := by
  intro ⟨c, hc⟩
  let ⟨k, hk⟩ := hu c
  use k, fun n =>
    hR.trans (by simpa using hR.mul_left.infer1 <| hR.one_le c) <|
      hR.trans
          (by
            induction n
            simp
            exact hR.refl.infer1
            rename_i n ih
            grind [pow_succ, hR.trans, hR.mul_left (x ^ n) hc, hR.mul_left y ih]) <|
        hR.mul_left.infer1 hk
end
section
variable (hv : R₁.IsPrice v) {R₁ v}
include hv
lemma _root_.Function.IsPrice.one : v 1 = 0 := by simpa using hv.mul 1
lemma _root_.Function.IsPrice.pow x (n : ℕ) : v (x ^ n) = n * v x := by
  induction n <;> simp_all [pow_succ, hv.one, hv.mul, add_mul]
lemma _root_.Function.IsPrice.scale {c} (hc : 0 ≤ c) : R₁.IsPrice (c * v ·)
    := ⟨fun h => mul_le_mul_of_nonneg_left (hv.mono h) hc,
      by grind [hv.mul],
      fun x y => by rw [hv.sup, mul_max_of_nonneg.infer2 hc]⟩
end
structure _root_.Function.CancelOrder extends R₁.Compatible where
  cancel {x y c} : R₁ (x * c) (y * c) → R₁ x y
structure _root_.Function.TotalOrder extends R₁.CancelOrder where
  total x y : R₁ x y ∨ R₁ y x
section
variable {u : A} (hR : R₁.TotalOrder) (hu : R₁.IsPowerUnit u) {R₁}
attribute [local simp] mul_assoc mul_comm mul_left_comm Tensor.Tropical.SupDistrib.mul_sup
    sup_comm in
lemma _root_.Function.Compatible.exists_total [Tensor.Tropical.SupDistrib A] (hR : R₁.Compatible)
    bad :
    bad ≤ R₁.catalyticᶜ →
      (∀ ⦃x y a b⦄,
          bad x y →
            bad a b →
              ∃ p q,
                bad p q ∧ ∀ S, Function.Compatible S → S x y ∨ S a b → S p q) →
        ∃ S, S.TotalOrder ∧ R₁ ≤ S ∧ ∀ x y, bad x y → ¬S x y := by
  intro ha hd
  let ⟨s, ⟨hr, ⟨hS, hs⟩, hm⟩⟩ :=
    zorn_le_nonempty₀ {s | Function.Compatible s ∧ ∀ x y, bad x y → ¬s.catalytic x y}
      (by
        clear ha
        intro c hc hn t ht
        have := (@hn.total _ _ _ · · _)
        refine ⟨_, .intro ?_ ?_, fun _ => le_sSup⟩
        constructor
        all_goals
          grind [Function.Compatible, Function.catalytic, binary_relation_sSup_iff, Pi.le_def])
      _ ⟨hR, ha⟩
  have m {x y z} : s (x ⊔ y) z ↔ s x z ∧ s y z
  grind [Function.Compatible, sup_le_iff]
  let t a b x y := ∃ c, ∀ d z, s (c * d * (y * a ⊔ x * b)) z → s (c * d * (x * a)) z
  have j {a b x y c} : s (x * c) (y * c) → t a b x y := fun g =>
    .intro c fun d z r => by
      have := hS.mul_right (a * d) g
      simp_all
      exact hS.trans this r.2
  have i {a b} : Function.Compatible <| t a b := by
    use fun g => j <| hS.mul_right 1 <| hS.of_le g, ?_, fun z ⟨c, f⟩ =>
      .intro c fun e => by simpa using f (z * e), ?_, fun x => j <| hS.mul_right 1 <| hS.one_le x
    all_goals intro x y z ⟨c, f⟩ ⟨d, g⟩
    refine ⟨c * d * (y ⊔ z), fun e => ?_⟩
    specialize f (d * z * e)
    specialize g (c * x * e)
    simp_all
    refine ⟨c * d, fun e => ?_⟩
    specialize f (d * e)
    specialize g (c * e)
    simp_all
  have v {a b x y} : t a b x y → ¬s x y → ∃ c d, bad c d ∧ t c d a b
  by_contra! e
  exact
    e.2.1
      ((hm (.intro i fun c d f ⟨z, c', r⟩ => e.2.2 c d f ⟨z
          * c', by simpa using r⟩) fun _ _ h => j (hS.mul_right 1 h))
          _ _
        e.1)
  have n {a b x y} : t a b x y → s x y ∨ s a b
  by_contra! g
  let ⟨c, d, ⟨f, j⟩⟩ := v g.1 g.2.1
  let ⟨c', d', ⟨f', j'⟩⟩ := v j g.2.2
  let ⟨x, y, ⟨e, r⟩⟩ := hd f f'
  let ⟨a', h⟩ := r.infer1 i <| .inl j'
  let ⟨z, q⟩ := r.infer1 (@i x y) <| .inr ⟨a', by simpa using h⟩
  exact hs.infer2 e ⟨x * z, by simpa [hS.refl] using q 1 (y * x * z)⟩
  use s, .mk ⟨hS, fun h => or_self_iff.1 (n (j h))⟩ fun a b => n ⟨a ⊔ b, by simp_all⟩, hr,
    fun x y f g => hs x y f ⟨1, hS.mul_right 1 g⟩
lemma _root_.Tensor.Tropical.le_of_amortized {x y} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  let ⟨n, hn⟩ := Archimedean.arch c <| sub_pos.2 hy
  grind [h.infer1 n.succ_pos]
include hR hu
lemma _root_.Function.TotalOrder.bracket x : ∃ m, R₁ (u ^ m) x ∧ R₁ x (u ^ (m + 1)) := by
  let ⟨k, hk⟩ := hu x
  induction k
  grind [hR.trans, hR.one_le, pow_zero]
  rename_i k _
  rcases hR.total x <| u ^ k
  grind
  grind
lemma _root_.Function.TotalOrder.normalize (hn : ¬R₁ u 1) : ∃ v, R₁.IsPrice v ∧ v u = 1 := by
  have auxLemma x :
    ∃ p : ℝ,
      ∀ n : ℕ,
        0 < n →
          ∀ m : ℕ, (R₁ (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R₁ (x ^ n) (u ^ m) → n * p ≤ m)
  have auxLemma {m n} (h : R₁ (u ^ m) <| u ^ n) : m ≤ n
  by_contra! hnm
  exact hn (hR.cancel (by simpa [pow_succ'] using hR.trans (hR.pow_mono _ hnm) h))
  let := {a | ∀ n : ℕ, 0 < n → ∀ m : ℕ, R₁ (x ^ n) (u ^ m) → a ≤ m / (n : ℝ)}
  have lower {n m : ℕ} (hn' : 0 < n) (h : R₁ (u ^ m) <| x ^ n) : m / (n : ℝ) ∈ this :=
      fun k hk i this => by
    field_simp
    norm_cast
    grind [hR.trans, hR.pow n this, hR.pow k h, pow_mul, pow_right_comm]
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu _
  use SupSet.sSup this, fun n hpos m =>
    ⟨fun h =>
      div_le_iff₀' (Nat.cast_pos.mpr hpos)
        (le_csSup ⟨_, fun a ha => ha 1 Nat.one_pos _ hhi⟩ (lower hpos h)),
      fun h =>
      le_div_iff₀' (Nat.cast_pos.mpr hpos)
        (csSup_le ⟨_, lower Nat.one_pos hlo⟩ fun a ha => ha n hpos m h)⟩
  choose v hv using auxLemma
  have mono {x y} (h : R₁ x y) : v x ≤ v y
  exact Tensor.Tropical.le_of_amortized 1 fun n => by
    obtain ⟨m, hl, hr⟩ := hR.bracket hu _
    have := hR.trans hl <| hR.pow n h
    grind
  refine ⟨v, .mk mono ?_ ?_, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine Tensor.Tropical.le_of_amortized 2 fun n => ?_
      let ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      let ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      have := hR.mul hil hjl
      have := hR.mul hir hjr
      simp [mul_pow.infer3.symm, pow_add.infer3.symm] at *
      grind
  intros
  apply le_antisymm <;> grind [hR.total, hR.sup_le, hR.of_le, le_sup_left, le_sup_right]
  grind [hR.refl, hv u 1 Nat.one_pos 1]
end
variable (L₁ U₁ : A → ℝ → Prop)
structure _root_.Function.Constraints where
  one : L₁ 1 0
  upper {x : A} {p} : L₁ x p → U₁ x p
  mul {x y : A} {p q} : L₁ x p → L₁ y q → L₁ (x * y) (p + q)
  mul_upper {x y : A} {p q} : U₁ x p → U₁ y q → U₁ (x * y) (p + q)
  sup {x y : A} {p q} : U₁ x p → U₁ y q → U₁ (x ⊔ y) (Max.max p q)
def _root_.Function.Consistent :=
  ∀ ⦃x y p q⦄, L₁ x p → U₁ y q → R₁ x y → p ≤ q
variable {R₁}
theorem _root_.Function.Compatible.extend {u L U c} [Tensor.Tropical.SupDistrib A] :
    R₁.Compatible →
      R₁.IsPowerUnit u →
        U u c →
          L.Constraints U →
            R₁.Consistent L U →
              ∃ v,
                R₁.IsPrice v ∧
                  (∀ x p, L x p → v x = p) ∧ ∀ x p, U x p → v x ≤ p := by
  intro hR hu hc hC h
  have pl {x p} (h : L x p) (n : ℕ) : L (x ^ n) (n * p)
  induction n <;> grind [Function.Constraints, pow_succ, pow_zero]
  have pu {x p} (h : U x p) (n : ℕ) : U (x ^ n) (n * p)
  induction n <;> grind [Function.Constraints, pow_succ, pow_zero]
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  have hn {x p} (hx : U x p) := h hC.one hx hR.one_le.infer1
  exact
    ⟨_, (⟨fun _ => le_rfl, by simp, by simp⟩ : R₁.IsPrice fun _ => 0),
      ⟨by grind [→ hC.upper], by omega⟩⟩
  let ⟨w, d, hw, hd⟩ := hex
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  let ⟨S, hs, hRS, hall⟩ :=
    hR.exists_total bad
        (by
          rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
          let ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
          refine
            hqp.not_le_of_gt
              (Tensor.Tropical.le_of_amortized (k * c) fun n exact =>
                h (pl hx n) (hC.mul_upper (pu hy n) (pu hc k)) <| hk n)) <|
      by
      intro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ⟨ha, hb, hsr⟩⟩
      use x * a, y * a ⊔ x * b,
        ⟨_, _, hC.mul hx ha,
          hC.sup (hC.mul_upper hy (hC.upper ha)) <| hC.mul_upper (hC.upper hx) hb, by grind⟩
      grind [Function.Compatible, Function.Compatible.mul_left, le_sup_left]
  have g : S.Consistent L U := fun _ => by grind
  have : S.IsPowerUnit w
  let ⟨k, hk⟩ := exists_nat_gt <| c / d
  intro x
  let ⟨n, hn⟩ := hu x
  use k * n
  rw [pow_mul]
  exact
    hs.trans (hRS _ _ hn) <|
      hs.pow n <|
        hs.total.infer2 |>.resolve_right fun huv =>
          not_lt_of_ge (by solve_by_elim) (hd.div_lt_iff₀.mp hk)
  let ⟨v, hv, hvw⟩ := hs.normalize this fun hw1 => hd.not_lt_of_ge (g hw (hC.upper hC.one) hw1)
  have hv := hv.scale hd.le
  have upper x p (hx : U x p) : d * v x ≤ p
  exact Tensor.Tropical.le_of_amortized d fun n _ => by
    obtain ⟨m, hl, hr⟩ := hs.bracket this _
    have := g (pl hw m) (pu hx n) hl
    grind [hv.pow, hv.mono hr]
  refine
    ⟨_, .mk (fun h => hv.mono <| hRS _ _ h) hv.mul hv.sup,
      fun x p hx =>
        le_antisymm (upper.infer2 (hC.upper hx))
          (Tensor.Tropical.le_of_amortized d fun n _ => ?_),
      upper⟩
  obtain ⟨m, hl, hr⟩ := hs.bracket this _
  have := g (pl hx n) (hC.upper (pl hw _)) hr
  grind [hv.pow, hv.mono hl]
    -- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Composition.lean:
    -- Revised for ShortFLT9, adapted from OpenAI.
    -- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Menu.lean:
    -- Revised for ShortFLT9, adapted from OpenAI.
    -- From OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Mask.lean:
    -- Revised for ShortFLT9, adapted from OpenAI.
    -- Revised for ShortFLT9, adapted from OpenAI.
open Pointwise
section
variable {K S} [Field K] {A₁ B C : TensorPrice.Alpha K S} {p₁ m}
  {x : TensorPrice.Obj K S}
def _root_.TensorPrice.Obj.Rate (A : TensorPrice.Alpha K S) m x r :=
  ∀ c,
    0 < c →
      ∀ ε,
        0 < ε →
          ∃ D,
            D.Finite ∧
              D ⊆ A ∧
                ∀ᶠ n in Filter.atTop,
                  Real.DualBound (D.Words (m * n)) (c * (m * n :)) ((r + ε) * (m * n :)) <| x ^ n
def _root_.TensorPrice.Alpha.Elastic (A B : TensorPrice.Alpha K S) r :=
  ∀ c,
    0 < c →
      ∀ ε,
        0 < ε →
          ∃ D,
            D.Finite ∧
              D ⊆ A ∧
                ∀ᶠ N in Filter.atTop,
                  ∀ n ≤ N, ∀ x ∈ B.Words n, Real.DualBound (D.Words n) (c * N) (r * n + ε * N) x
lemma _root_.TensorPrice.Alpha.Complete.elastic_of :
    A₁.Complete →
      0 ≤ p₁ →
        B.Finite → (∀ m x, (m, x) ∈ B → 0 < m → x.Rate A₁ m p₁) → A₁.Elastic B p₁ := by
  intro hc hr hf h
  induction B, hf using Set.Finite.induction_on with
  | empty =>
    intro c _ ε he
    use ∅, Set.finite_empty, by simp, Filter.Eventually.of_forall fun N n _ x h => ?_
    change _ ∈ Submonoid.closure _ at h
    simp [TensorPrice.Alpha.generators] at h
    apply h.1 ▸ h.2 ▸ TensorPrice.word_one.dualBoundRefl.infer1.mono Set.Subset.rfl le_rfl
    positivity
  | @insert p B _ hf ih =>
    let ⟨m, x⟩ := p
    specialize ih fun m y hy => by simp_all
    rcases m.eq_zero_or_pos with rfl | hm
    simpa only [TensorPrice.Alpha.Elastic, Set.Words, TensorPrice.Alpha.generators,
      Set.insert_inter_of_notMem <| show (0, x) ∉ {p | 0 < p.1} by simp]
    have small c (hpos : 0 < c) ε (he : 0 < ε) :
      ∃ D,
        D.Finite ∧
          D ⊆ A₁ ∧
            ∀ᶠ N in Filter.atTop,
              ∀ i,
                m * i ≤ N →
                  Real.DualBound (D.Words (m * i)) (c * N) (p₁ * (m * i :) + ε * N) (x ^ i)
    let ⟨p, hp, u⟩ := hc m hm x
    let ⟨E, fe, se, e⟩ := u.powers
    let ⟨M, hM⟩ := exists_nat_gt <| p / ε
    have := he.div_lt_iff₀.mp hM
    have : 0 < M
    apply Nat.pos_of_ne_zero
    rintro rfl
    grind
    let ⟨D, fd, sd, d⟩ := h _ _ Set.mem_insert.infer2 hm (c * M) (by positivity) ε he
    let ⟨N₀, d'⟩ := Filter.eventually_atTop.1 d
    use D ∪ E, fd.union fe, sd.union_subset se
    refine (Filter.eventually_ge_atTop (M * N₀)).mono fun N hN k hi => ?_
    rcases le_total (M * k) N with z | z
    refine e.infer2.mono Set.subset_union_right.words_mono le_rfl <| le_add_of_nonneg_of_le
        (by positivity) ?_
    have := Nat.cast_le (α := ℝ).mpr z
    push_cast at this
    nlinarith
    apply
      (d' k (Nat.le_of_mul_le_mul_left (hN.trans z) this)).mono Set.subset_union_left.words_mono
    rw [mul_assoc, Nat.cast_mul.infer2.symm]
    gcongr
    nlinarith
    ring_nf
    gcongr
    choose a _ light using hf.words_light
    intro c hc ε he
    let := ε / 2
    choose D fd sd t using small (c + a) (by positivity) this he.half_pos
    choose b _ l using fd.words_light
    choose E fe se u using ih (c + b) (by positivity) this he.half_pos
    use D ∪ E, fd.union fe, sd.union_subset se
    filter_upwards [t, u] with N t u
    intro n hn xx hx
    obtain ⟨i, j, z, hz, rfl, rfl⟩ : ∃ i j z, z ∈ B.Words j ∧ n = m * i + j ∧ xx = x ^ i * z
    refine
      hx.word_induction
        ⟨0, 0, 1, TensorPrice.word_one, by simp⟩
        ?_ ?_
    rintro n y hn (g | g)
    cases g
    exact ⟨1, 0, 1, TensorPrice.word_one, by simp⟩
    exact ⟨0, n, y, hn.word_single g, by simp⟩
    rintro _ _ _ _ ⟨i, j, a, ha, rfl, rfl⟩ ⟨s, t, b, hb, rfl, rfl⟩
    exact ⟨i + s, _, _, ha.word_mul hb, by grind [pow_add]⟩
    specialize t i (by omega)
    specialize u j (by omega) z hz
    rw [add_mul] at *
    refine
      (t.mul u ((light _ _ hz).mono (by gcongr <;> omega)) fun _ h =>
            by
            apply l _ _ h |>.mono
            gcongr <;> omega).mono
        ?_ le_rfl ?_
    rintro _ ⟨_, p, _, q, rfl⟩
    exact
      Membership.mem.word_mul (Set.subset_union_left.words_mono p)
        (Set.subset_union_right.words_mono q)
    grind
variable (hc : A₁.Complete) (hm : 0 < m)
def _root_.TensorPrice.Alpha.Complete.rate_multiples
    (h :
      ∀ c,
        0 < c →
          ∀ ε,
            0 < ε →
              ∃ J,
                0 < J ∧
                  ∃ D,
                    D.Finite ∧
                      D ⊆ A₁ ∧
                        ∀ᶠ n in Filter.atTop,
                          Real.DualBound (D.Words (m * (J * n))) (c * (m * (J * n) :))
                              (ε * (m * (J * n) :)) <|
                            x ^ (J * n)) :
    x.Rate A₁ m 0 := by
  let ⟨p, hp, u⟩ := hc m hm x
  let ⟨E, fe, se, v⟩ := u.powers
  let ⟨a, ha, la⟩ := x.exists_light
  intro c hc ε he
  let ⟨J, hJ, ⟨D, ⟨fd, sd, t⟩⟩⟩ := h (2 * c + a) (by positivity) (ε / 2) <| by positivity
  let ⟨b, _, lb⟩ := fd.words_light
  let ⟨n₀, t'⟩ := Filter.eventually_atTop.1 t
  use D ∪ E, fd.union fe, sd.union_subset se
  filter_upwards [Filter.eventually_ge_atTop.infer1, Filter.eventually_ge_atTop J,
    (tendsto_natCast_atTop_atTop.const_mul_atTop <|
          show 0 < ε / 2 by positivity).eventually_ge_atTop
      _] with
    N hn hn' hM
  let ⟨n, i, ⟨hni, ⟨hi, hmin, hpos⟩⟩⟩ : ∃ n i, N = J * n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨_, _, Nat.div_add_mod.infer2 |>.symm, hJ.mod_lt _, hJ.le_div_iff_mul_le.mpr hn,
      hn'.div_pos hJ⟩
  subst N
  let L := m * (J * n + i)
  have := hi.le.le_trans hpos.le_mul_of_pos_right.infer1
  rw [pow_add]
  refine
    (t' n hmin).mono Set.Subset.rfl
          (by
            rw [add_mul, mul_comm 2 c, mul_assoc]
            exact
              add_le_add
                (mul_le_mul_of_nonneg_left
                  (mod_cast by
                    rw [two_mul, Nat.mul_add.infer3.symm]
                    exact Nat.mul_le_mul_left.infer1 <| Nat.add_le_add_left this _)
                  hc.le)
                (mul_le_mul_of_nonneg_left
                  (Nat.cast_le.mpr (this.trans (hm.le_mul_of_pos_left _))) ha))
          le_rfl |>.mul
        v.infer2 ?_ lb.infer1 |>.mono
      ?_ le_rfl ?_
  clear this hi hn hn' hM L
  induction i
  simpa using TensorPrice.Obj.Light.one
  rename_i ih
  simpa [pow_succ, mul_add] using ih.mul la
  rw [Nat.mul_add]
  rintro _ ⟨_, g, _, k, rfl⟩
  exact
    Membership.mem.word_mul (Set.subset_union_left.words_mono g)
      (Set.subset_union_right.words_mono k)
  have := Nat.mul_le_mul_left m <| Nat.le_add_right (J * n) i
  linarith [(by gcongr : ε / 2 * (m * (J * n) :) ≤ ε / 2 * L),
    Trans.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) hp)
      (hM.trans <|
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm.le_mul_of_pos_left _)) (by positivity))]
def _root_.LT.lt.rate_splice
    (h :
      ∀ c,
        0 < c →
          ∀ ε,
            0 < ε →
              ∃ J,
                0 < J ∧
                  ∃ B,
                    B.Finite ∧
                      (∀ n y, (n, y) ∈ B → 0 < n → y.Rate A₁ n ε) ∧
                        ∀ᶠ n in Filter.atTop,
                          Real.DualBound (Set.Words B (m * (J * n))) (c * (m * (J * n) :))
                              (ε * (m * (J * n) :)) <|
                            x ^ (J * n)) := hc.rate_multiples hm fun c hpos ε he => by
      let := ε / 3
      let ⟨J, hJ, ⟨B, ⟨fb, g, t⟩⟩⟩ := h c hpos this (by positivity)
      let ⟨D, fd, sd, u⟩ := hc.elastic_of (by positivity) fb g c hpos this (by positivity)
      use J, hJ, D, fd, sd
      filter_upwards [t,
        (Filter.tendsto_id.tendsto_atTop_mono fun n =>
              Trans.trans (hJ.le_mul_of_pos_left n) hm.le_mul_of_pos_left.infer1).eventually
          u] with
        n tn un
      intro _ _ _ _ e
      convert tn _ _ _ e |>.trans fun _ hw => (un.infer1 le_rfl _ hw) _ _ _ rfl
      ring
lemma _root_.TensorPrice.Obj.Rate.mono {s} :
    x.Rate A₁ m p₁ → A₁ ⊆ B → p₁ ≤ s → x.Rate B m s := by
  intro h f _ c hc ε he
  let ⟨D, fd, sd, t⟩ := h c hc ε he
  use D, fd, sd.trans f,
    t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl <| by gcongr
lemma _root_.TensorPrice.Alpha.Single.rate : A₁.Single m x (p₁ * m) → x.Rate A₁ m p₁ :=
    fun h c _ ε he => by
  let ⟨D, fd, sd, t⟩ := h.powers
  use D, fd, sd, Filter.Eventually.of_forall fun n => t.infer2 |>.mono Set.Subset.rfl le_rfl ?_
  push_cast [mul_assoc]
  gcongr
  linarith
def _root_.LT.lt.rate_of_exact
    (h : ∀ ε, 0 < ε → ∃ J, 0 < J ∧ A₁.Single (m * J) (x ^ J) (ε * (m * J :))) :=
        hc.rate_multiples hm fun c _ ε he => by
      let ⟨J, hJ, g⟩ := h ε he
      let ⟨D, fd, sd, t⟩ := g.powers
      use J, hJ, D, fd, sd, Filter.Eventually.of_forall fun n => ?_
      simpa [Nat.mul_assoc.infer3.symm, pow_mul] using t.infer2 |>.mono Set.Subset.rfl le_rfl
          <| by grind
lemma _root_.TensorPrice.Obj.Rate.substitute :
    x.Rate B m 0 →
      A₁.Complete → 0 < m → (∀ n y, (n, y) ∈ B → 0 < n → y.Rate A₁ n 0) → x.Rate A₁ m 0 :=
          fun h hc hm g => hm.rate_splice hc fun c hc ε he => by
        let ⟨D, fd, sd, t⟩ := h c hc ε he
        use 1, one_pos, D, fd, fun n y hy hn => g n y (sd hy) hn |>.mono Set.Subset.rfl he.le
        simp_all
variable {U V W : Set (TensorPrice.Obj K S)}
lemma _root_.TensorPrice.buy_iff : x.AsymptoticSpan V ↔ x.Rate V.Packets 1 0 := by
  refine ⟨fun h c _ ε he => by simpa using h c ε he, ?_⟩
  intro h c ε he
  obtain ⟨D, fd, sd, t⟩ := h.infer1 (one_pos.lt_of_lt_of_le le_max_left.infer2) ε he
  simp only [one_mul, zero_add] at t
  use D, fd, sd,
    t.mono fun _ tn =>
      tn.mono Set.Subset.rfl ((mul_le_mul_of_nonneg_right le_max_right.infer2) (by positivity))
        le_rfl
lemma _root_.TensorPrice.Obj.AsymptoticSpan.zero (V : Set <| TensorPrice.Obj K S) :
    TensorPrice.Obj.AsymptoticSpan 0 V :=
  TensorPrice.buy_iff.mpr
    (TensorPrice.Alpha.Single.rate
      ⟨∅, Set.finite_empty, Set.empty_subset.infer1, fun _ => Set.dualBoundZero.infer2 _⟩)
lemma _root_.TensorPrice.Obj.AsymptoticSpan.res : (∃ y ∈ V, y.Res x) → x.AsymptoticSpan V :=
  by simp_all [TensorPrice.buy_iff, TensorPrice.Alpha.Single.rate, one_pos.atom _, Set.Packets]
def _root_.Nat.tensorPricePad : ℕ → TensorPrice.Alpha K S → TensorPrice.Alpha K S :=
  fun k A => (fun p => (k * p.1, p.2)) '' A
lemma _root_.LT.lt.words_pad : 0 < p₁ → A₁.Words m ⊆ Set.Words (p₁.tensorPricePad A₁) (p₁ * m) :=
    fun hk x hx => hx.word_induction TensorPrice.word_one
    (fun m y hm hy => LT.lt.word_single ⟨_, hy, rfl⟩
    <| Nat.mul_pos hk hm) fun m x n y hx hy => by simpa [mul_add] using hx.word_mul hy
lemma _root_.LT.lt.padded : x.AsymptoticSpan (V ^ m) → 0 < m → x.Rate V.Packets m 0 := by
  intro h hm c _ ε he
  obtain ⟨D, f, g, t⟩ := h.infer1 (ε * m) (by positivity)
  refine .intro _ <| .intro f.image.infer1 ⟨?_, t.mono fun _ tn => tn.mono hm.words_pad ?_ ?_⟩
  rintro _ ⟨_, hy, rfl⟩
  let ⟨z, hz, r⟩ := g hy
  use z
  grind [pow_mul]
  rw [Nat.cast_mul, mul_assoc]
  grind
lemma _root_.Ne.liveSingleton : x ≠ 0 → Set.Live { x } :=
  fun h => ⟨x, rfl, h⟩
lemma _root_.Set.Live.mul : U.Live → V.Live → Set.Live (U * V) := fun h g =>
  let ⟨_, a, b⟩ := h;
  let ⟨_, c, d⟩ := g;
  ⟨_, a.mul_mem_mul c, b.mul_ne_zero d⟩
lemma _root_.Set.Live.pow (h : U.Live) n : Set.Live <| U ^ n :=
  let ⟨_, a, b⟩ := h;
  ⟨_, a.pow_mem_pow, b.pow_ne_zero n⟩
def _root_.Set.Dominated (U V : Set <| TensorPrice.Obj K S) :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x
lemma _root_.LE.le.of_sub : U ⊆ V → U.Dominated V :=
  fun h x hx => ⟨x, h hx, TensorPrice.Obj.Res.refl x⟩
lemma _root_.Set.Dominated.tx : U.Dominated V → U.AsymptoticOrder V :=
    fun h _ _ _ f m x hx s z g => by
  have : Set.Dominated ((f.objMap '' U) ^ m) <| (f.objMap '' V) ^ m
  clear hx
  induction m
  exact Set.Subset.rfl.of_sub
  rename_i ih
  rintro _ ⟨_, this, _, ⟨x, hx, rfl⟩, rfl⟩
  let ⟨_, p, kx⟩ := ih this
  exact (h hx).elim fun y ⟨hy, g⟩ =>
    ⟨_, p.mul_mem_mul ⟨_, hy, rfl⟩, kx.mul g.map.infer1⟩
  let ⟨y, hy, r⟩ := this hx
  exact
    TensorPrice.Obj.AsymptoticSpan.res
      ⟨_, Set.mul_mem_mul Set.mem_singleton.infer1 hy,
        TensorPrice.Obj.Res.refl.infer1 |>.mul r |>.trans g⟩
def _root_.LE.le.asymptoticOrderOf_sub (h : U ⊆ V) :=
  h.of_sub.tx
section
variable (h : U.AsymptoticOrder V)
include h
lemma _root_.Set.AsymptoticOrder.pow n : Set.AsymptoticOrder (U ^ n) <| V ^ n := fun _ _ _ f m => by
  rw [Set.image_pow, Set.image_pow, pow_mul.infer3.symm, pow_mul.infer3.symm]
  tauto
lemma _root_.Set.AsymptoticOrder.buy [FiniteNE S] : x ∈ U → x.AsymptoticSpan V := fun _ => by
  specialize h S id 1 x _ 1
  all_goals simp_all [TensorPrice.Obj.map_id, TensorPrice.Obj.Res.refl]
lemma _root_.Set.AsymptoticOrder.trans :
    V.AsymptoticOrder W → W.Live → U.AsymptoticOrder W := by
  intro g l T _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero.infer1
  refine
    TensorPrice.buy_iff.mpr <|
      (TensorPrice.buy_iff.mp (h _ f m _ hx _ _ r)).substitute
        ((Ne.liveSingleton (left_ne_zero_of_mul (r.ne hz))).mul (l.map.infer1.pow m)).complete
        one_pos ?_
  rintro n y ⟨u, hu, q⟩ hn
  apply hn.padded _
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_, rfl, t, ht⟩ := hu
  have := g.map f |>.pow m |>.pow n
  specialize this T id 1 t
  simp_all [TensorPrice.Obj.map_id]
lemma _root_.Set.AsymptoticOrder.mul_left W : Set.AsymptoticOrder (W * U) (W * V) :=
    fun T _ _ f m => by
  simp only [Set.image_mul, mul_pow]
  rintro _ ⟨x, hx, y, hy, rfl⟩ s z r
  rw [mul_assoc.infer3.symm] at r
  apply fun g =>
    TensorPrice.buy_iff.mpr <|
      TensorPrice.buy_iff.mp (h _ f m _ hy _ _ r) |>.mono
        (fun _ ⟨x, hx, a⟩ => ⟨x, hx.pow_subset_pow_left g, a⟩) le_rfl
  rw [mul_assoc.infer3.symm]
  gcongr
  exact Set.singleton_subset_iff.mpr (Set.mul_mem_mul rfl hx)
lemma _root_.Set.AsymptoticOrder.mul_right W : Set.AsymptoticOrder (U * W) (V * W) := by
  grind [h.mul_left W]
end
def _root_.TensorPrice.Obj.Supplied x (V : Set <| TensorPrice.Obj K S) p :=
  ∃ r : TensorPrice.Raw ..,
    r.obj = x ∧
      ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J),
        bits J ≤ p ∧
          ∃ t : J → r.X → K,
            (∀ i, r.val i = ∑ j, t j i) ∧ ∀ j, ∃ y ∈ V, y.Res (r.lay.rawOf (t j)).obj
variable {q y}
lemma _root_.TensorPrice.Obj.Supplied.of_mem : x ∈ U → x.Supplied U 0 := fun _ => by
  obtain ⟨r, rfl⟩ := x.exists_rep
  use r, rfl, Unit, inferInstance, inferInstance, Tensor.bits_subsingleton.infer1.le, r.val
  simp
  tauto
lemma _root_.TensorPrice.Obj.Supplied.mul :
    x.Supplied U p₁ → y.Supplied V q → TensorPrice.Obj.Supplied (x * y) (U * V) (p₁ + q) := by
  rintro ⟨r, rfl, I, _, _, a, t, e, f⟩ ⟨s, rfl, J, _, _, b, w, d, g⟩
  refine
    ⟨_, rfl, I × J, inferInstance, inferInstance, ?_, fun ij =>
      Function.tensorTmul (t ij.1) <| w ij.2, ?_, ?_⟩
  rw [Tensor.bits_prod]
  grind
  simp [e, d, Fintype.sum_prod_type, Finset.sum_mul_sum]
  intro ⟨i, j⟩
  let ⟨_, h, r⟩ := f i
  exact (g j).elim fun _ ⟨k, s⟩ => ⟨_, h.mul_mem_mul k, r.mul s⟩
lemma _root_.TensorPrice.Obj.Supplied.pow (h : x.Supplied U p₁) (m : ℕ) :
    TensorPrice.Obj.Supplied (x ^ m) (U ^ m) (p₁ * m) := by
  induction m
  simp
  exact TensorPrice.Obj.Supplied.of_mem rfl
  rename_i ih
  simpa [pow_succ, mul_add] using ih.mul h
lemma _root_.TensorPrice.Obj.Supplied.res : x.Supplied U p₁ → x.Res y → y.Supplied U p₁ := by
  rintro ⟨r, rfl, I, _, _, b, t, d, g⟩ z
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite
  rw [TensorPrice.Obj.res_obj, Layout.res_iff] at z
  let ⟨a, ha, e⟩ := z
  use s, rfl, I, inferInstance, inferInstance, b, fun j i => ∑ k, t j k * a (k, i)
  constructor
  intro
  simp [e, d, Finset.sum_mul]
  apply Finset.sum_comm
  intro j
  exact (g j).elim fun _ ⟨h, z⟩ => ⟨_, h, z.trans (TensorPrice.Obj.res_obj.mpr
      ((Layout.res_iff ..).mpr (by grind)))⟩
lemma _root_.TensorPrice.Obj.Supplied.single :
    x.Supplied (V ^ m) p₁ → 0 < m → V.Packets.Single m x p₁ := by
  rintro ⟨r, rfl, I, _, _, b, t, d, g⟩ hm
  apply
    TensorPrice.Alpha.Single.mono (r.lay.of_sum r.val t 1 (by simpa) fun j => hm.atom <| g j)
      Set.Subset.rfl
  simpa
end
section
variable {K S S'} [Field K] {x y : TensorPrice.Obj K S}
structure _root_.TensorPrice.Menu K S [Field K] where
  carrier : Set <| TensorPrice.Obj K S
  finite' : carrier.Finite
  live' : carrier.Live
instance : SetLike (TensorPrice.Menu K S) <| TensorPrice.Obj K S := by
  use TensorPrice.Menu.carrier
  rintro ⟨⟩ _ rfl
  rfl
variable (m : TensorPrice.Menu K S)
lemma _root_.TensorPrice.Menu.finite : (m : Set (TensorPrice.Obj K S)).Finite :=
  m.2
lemma _root_.TensorPrice.Menu.live : Set.Live (m : Set (TensorPrice.Obj K S)) :=
  m.3
lemma _root_.TensorPrice.Menu.nonempty : (m : Set (TensorPrice.Obj K S)).Nonempty :=
  let ⟨_, h, _⟩ := m.live;
  .intro _ h
instance : Nonempty m :=
  m.nonempty.to_subtype
instance : Fintype m :=
  m.finite.fintype
instance : PartialOrder (TensorPrice.Menu K S) :=
  PartialOrder.lift.infer1 SetLike.coe_injective
instance : Max (TensorPrice.Menu K S) :=
  ⟨fun m n =>
    .mk _ (m.finite.union n.finite)
      <| (fun h g =>
          let ⟨_, a, b⟩ := h;
          ⟨_, g a, b⟩)
        (TensorPrice.Menu.live m) Set.subset_union_left⟩
instance : SemilatticeSup (TensorPrice.Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl fun _ _ => rfl
def _root_.Not.menuSingle (x : TensorPrice.Obj K S) : x ≠ 0 → TensorPrice.Menu K S :=
  fun h => .mk _ Set.finite_singleton.infer1 h.liveSingleton
lemma _root_.TensorPrice.Menu.mem_single hx : y ∈ Not.menuSingle x hx ↔ y = x :=
  Iff.rfl
instance : One (TensorPrice.Menu K S) :=
  ⟨one_ne_zero.menuSingle⟩
instance : Mul (TensorPrice.Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩
lemma _root_.Set.Finite.finite_pow [Monoid S'] {s : Set S'} (hs : s.Finite) (n : ℕ) :
    s ^ n |>.Finite := by
  induction n
  simp
  rename_i ih
  exact ih.mul hs
instance : Pow (TensorPrice.Menu K S) <| ℕ :=
  ⟨fun m n => ⟨_, m.finite.finite_pow n, m.live.pow n⟩⟩
instance : CommMonoid (TensorPrice.Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (by solve_by_elim) fun _ _ => rfl
instance : Tensor.Tropical.SupDistrib (TensorPrice.Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.mul_union⟩
def _root_.Function.menuMap (f : S → S') : TensorPrice.Menu K S →* TensorPrice.Menu K S'
    where
  toFun m := .mk _ m.finite.image.infer1 <| m.live.map f
  map_one' :=
    SetLike.coe_injective <| by
      change _ '' 1 = 1
      simp
      rfl
  map_mul' _ _ := SetLike.coe_injective Set.image_mul.infer1
def _root_.TensorPrice.Menu.R (n : TensorPrice.Menu K S) :=
  Set.AsymptoticOrder (m : Set (TensorPrice.Obj K S)) n
lemma _root_.TensorPrice.Menu.compatible :
    Function.Compatible <| TensorPrice.Menu.R (K := K) (S := S)
    where
  of_le := LE.le.asymptoticOrderOf_sub
  trans h g := h.trans g TensorPrice.Menu.live.infer1
  mul_right z h := h.mul_right z
  sup_le h
    g := by
    rename_i U Vv W
    intro T _ _ f m x hx
    have live := W.live.map f
    erw [Set.image_union] at hx
    have H : Set.AsymptoticOrder { x } ((f.objMap '' W) ^ m) := by
      induction m generalizing x
      · simp_all [LE.le.asymptoticOrderOf_sub]
      rename_i ih
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have hb : Set.AsymptoticOrder { b } (f.objMap '' W) := by
        rcases hb with hb | hb
        · exact .trans (LE.le.asymptoticOrderOf_sub (by simpa)) (h.map f) live
        · exact .trans (LE.le.asymptoticOrderOf_sub (by simpa)) (g.map f) live
      simpa only [pow_succ, Set.singleton_mul_singleton.symm] using
          ((ih a ha).mul_right _).trans hb.mul_left.infer1 <| live.pow.infer1.mul live
    simpa [TensorPrice.Obj.map_id] using H T id 1 x
  one_le
    m := by
    let ⟨x, h, z⟩ := m.live
    apply Set.Dominated.tx
    rintro _ rfl
    exact ⟨_, h, z.resPure Layout.pure_const.infer2⟩
variable (p : TensorPrice.Price K S)
def _root_.TensorPrice.Price.pay (m : TensorPrice.Menu K S) :=
  Finset.univ.sup' Finset.univ_nonempty fun x : m => p x
lemma _root_.TensorPrice.Menu.pay_continuous m :
    Continuous fun p : TensorPrice.Price K S => p.pay m :=
  Continuous.finset_sup'_apply.infer1 fun _ _ => TensorPrice.Obj.continuous_eval.infer1
variable {m₁ m}
lemma _root_.TensorPrice.Price.pay_le {a} : p.pay m₁ ≤ a ↔ ∀ x ∈ m₁, p x ≤ a := by
  simp [TensorPrice.Price.pay]
lemma _root_.TensorPrice.Price.le_pay : m₁ ∈ m → p m₁ ≤ p.pay m :=
  p.pay_le.mp le_rfl m₁
lemma _root_.TensorPrice.Price.pay_achieve m : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  let ⟨⟨x, hx⟩, hx'⟩ := Finite.exists_max fun i : m => p i
  have := p.pay_le.mpr fun _ h => hx' <| .mk _ h
  by_cases z : x = 0
  let ⟨y, hy, zy⟩ := m.live
  simp [z] at this
  exact .intro _ <| .intro hy ⟨zy, le_antisymm (this.trans (p.nonneg y)) <| p.le_pay hy⟩
  exact ⟨_, hx, z, this.le_antisymm (p.le_pay hx)⟩
lemma _root_.TensorPrice.Price.pay_single h : p.pay (Not.menuSingle m₁ h) = p m₁ :=
  let ⟨_, h', _, e⟩ := p.pay_achieve.infer1
  e.trans <| congrArg.infer1 h'
lemma _root_.TensorPrice.Price.pay_nonneg m : 0 ≤ p.pay m :=
  let .intro x h := m.nonempty;
  Trans.trans p.nonneg.infer1 (p.le_pay h)
lemma _root_.TensorPrice.Price.pay_le_pay :
    (∀ x ∈ m₁, ∃ y ∈ m, p x ≤ p y) → p.pay m₁ ≤ p.pay m := by
  refine fun h => p.pay_le.mpr fun x hx => ?_
  exact (h x hx).elim fun _ ⟨hz, k⟩ =>
    k.trans <| p.le_pay hz
lemma _root_.TensorPrice.Price.pay_tx {m n : TensorPrice.Menu ..} :
    Set.AsymptoticOrder (m : Set (TensorPrice.Obj K S)) n → p.pay m ≤ p.pay n := fun h =>
  p.pay_le_pay fun _ hx =>
    p.spec.tx n.finite n.live fun _ _ _ f n x g =>
      h.infer1.infer3 (g.pow_subset_pow_left (Set.singleton_subset_iff.mpr hx).image_mono)
lemma _root_.TensorPrice.Price.pay_mono : Monotone p.pay := fun _ _ h =>
  p.pay_tx h.asymptoticOrderOf_sub
lemma _root_.TensorPrice.Price.pay_mul m n : p.pay (m * n) = p.pay m + p.pay n := by
  apply le_antisymm
  rw [TensorPrice.Price.pay_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Trans.trans p.mul_le.infer2 (add_le_add (p.le_pay hx) (p.le_pay hy))
  let ⟨x, hx, zx, ex⟩ := p.pay_achieve m
  let ⟨y, hy, zy, ey⟩ := p.pay_achieve n
  simpa [ex, ey, p.mul zx zy] using p.le_pay (m := m * n) (hx.mul_mem_mul hy)
lemma _root_.TensorPrice.Price.pay_sup m n : p.pay (m ⊔ n) = Max.max (p.pay m) (p.pay n) := by
  refine
    le_antisymm (p.pay_le.mpr ?_) <|
      max_le (p.pay_mono le_sup_left) <| p.pay_mono le_sup_right
  rintro x (h | h)
  exact le_max_of_le_left <| p.le_pay h
  exact le_max_of_le_right <| p.le_pay h
lemma _root_.TensorPrice.Price.tropical : TensorPrice.Menu.R.IsPrice p.pay :=
  .mk p.pay_tx p.pay_mul p.pay_sup
lemma _root_.TensorPrice.Price.pay_one : p.pay 1 = 0 :=
  p.tropical.one
lemma _root_.TensorPrice.Price.pay_pow m (n : ℕ) : p.pay (m ^ n) = n * p.pay m :=
  p.tropical.pow ..
lemma _root_.TensorPrice.Price.pay_pull f (m : TensorPrice.Menu K S') :
    (p.pull f).pay m = p.pay (f.menuMap m) := by
  refine le_antisymm (p.pull.infer1 |>.pay_le.mpr fun x hx => p.le_pay (by solve_by_elim))
      <| p.pay_le.mpr ?_
  rintro _ ⟨_, hx, rfl⟩
  exact p.pull.infer1.le_pay hx
lemma _root_.TensorPrice.Price.pay_scale c hc m : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  exact p.scale.infer2 |>.pay_le.mpr fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc
  let ⟨x, hx, _, e⟩ := p.pay_achieve m
  simpa [e] using p.scale c hc |>.le_pay hx
attribute [simp] TensorPrice.Menu.mem_single TensorPrice.Price.pay_single
  TensorPrice.Price.pay_mul TensorPrice.Price.pay_one TensorPrice.Price.pay_pow
  TensorPrice.Price.pay_pull TensorPrice.Price.pay_scale
lemma _root_.Function.IsPrice.of_tropical (hv : TensorPrice.Menu.R.IsPrice m₁) : ∃ p :
    TensorPrice.Price K S, m₁ = p.pay := by
  let f := fun x => if h : x ≠ 0 then m₁ (h.menuSingle x) else 0
  have : f 0 = 0 := dite_eq_right <| not_not.mpr rfl
  have s {x} h : f x = _ := dite_eq_left h
  have nn x : 0 ≤ f x
  unfold f
  split
  simpa [hv.one] using hv.mono TensorPrice.Menu.compatible.one_le.infer1
  rfl
  have eq m : ∃ x ∈ m, m₁ m ≤ f x
  let T := { x : m // (x : TensorPrice.Obj K S) ≠ 0 }
  let ⟨y, hy, y0⟩ := m.live
  let y' : T := .mk ⟨_, hy⟩ <| y0
  have : Nonempty T := .intro y'
  let : T → TensorPrice.Menu K S := fun x => x.2.menuSingle x.1
  let mem (z : T) : (z.1 : TensorPrice.Obj.infer2) ∈ Finset.univ.sup' Finset.univ_nonempty this :=
    Finset.le_sup' this Finset.mem_univ.infer1 Set.mem_singleton.infer1
  have k :=
    hv.mono
      (Set.Dominated.tx
        (fun x hx => by
          by_cases z : x = 0
          simp_all
          exact ⟨_, mem y', TensorPrice.Obj.Res.zero.infer1⟩
          exact ⟨_, (mem ⟨Subtype.mk.infer1 hx, z⟩), TensorPrice.Obj.Res.refl.infer1⟩))
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  let ⟨x, _, e⟩ := Finset.univ_nonempty.exists_mem_eq_sup' <| m₁ ∘ this
  grind
  let : TensorPrice.Price .. := by
    use f
    constructor
    assumption
    assumption
    intros x y hx hy
    simp_all [← hv.mul]
    exact congrArg m₁ <| SetLike.coe_injective Set.singleton_mul_singleton.symm
    intro x y h
    by_cases hy : y = 0
    simp_all
    simpa [s hy, s <| h.ne hy] using
      hv.mono
        (Set.Dominated.tx
          fun b hb => by simp_all)
    intro x V hf hl t
    let ⟨y, hy, e⟩ := eq <| .mk V hf hl
    use y, hy
    by_cases hx : x = 0
    simp_all
    rw [s hx]
    apply le_trans _ e
    exact hv.mono t
  use this, funext fun m => ?_
  apply le_antisymm
  exact (eq m).elim fun _ ⟨hx, e⟩ =>
    e.trans <| this.le_pay hx
  let ⟨x, hx, zx, e⟩ := this.pay_achieve m
  exact
    e.le.trans
      ((s zx).le.trans (hv.mono (LE.le.asymptoticOrderOf_sub (Set.singleton_subset_iff.mpr hx))))
end
variable (K) {S S' I X} [Field K] {J} (p : TensorPrice.Price K S)
section
variable [Finite I] [Finite J] [Finite X] [Finite S']
lemma _root_.LE.le.label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f)
    [Nonempty X] : f.rawLabel K X |>.obj.Res (g.rawLabel K X).obj := by
  rcases isEmpty_or_nonempty J
  apply Ne.resPure (TensorPrice.Raw.label_ne _ _ _)
  convert g.layoutShared.infer1.pure_const (1 : K)
  simp [Function.tensorShared]
  choose j hj using fun xc => hs (Set.mem_range_self xc)
  let := Fintype.ofFinite
  have := Nonempty.map j inferInstance
  have : Function.layoutShared .. |>.prod (g.layoutShared X) |>.Local (g.layoutShared X) _ :=
    fun _ _ _ e k t => e.1 (j k) <| t.trans hj.infer1.symm
  apply Layout.res_iff .. |>.mpr
  refine ⟨_, this.layoutPure_eq Layout.local_snd.infer2, fun y => ?_⟩
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul fun ξ₁ => if ξ₁ = y then (1 : K) else 0
lemma _root_.TensorPrice.Raw.label_le_bits (f : I → S) [Nonempty X] [Nonempty S'] :
    bits X ≤ bits S' → (f.rawLabel K S').obj.Res (f.rawLabel K X).obj := fun h => by
      let := Fintype.ofFinite
      rw [Tensor.bits_le_iff, Tensor.rpow_bits, Nat.cast_le] at h
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
      have : Function.layoutShared .. |>.Local f.layoutShared.infer1 fun a i => e _ :=
          fun _ _ _ g i t => congrArg.infer1 <| g i t
      change Function.layoutShared .. |>.Res ..
      convert Function.res_pull_mul (f.rawLabel K S').val this (Layout.pure_const.infer1 1)
      simp [Function.tensorShared]
variable (a b : S)
lemma _root_.TensorPrice.Raw.edge_label :
    (TensorPrice.Raw.edge K a b X).obj =
      ((Function.rawLabel K fun i : Bool => if i then b else a) X).obj := by
  refine (TensorPrice.Raw.obj_eq.mpr <| .inl ⟨Equiv.boolArrowEquivProd.infer1, ?_, ?_⟩).symm
  exact fun _ _ _ h => ⟨h Bool.false, h Bool.true⟩
  simp [Function.tensorShared, wire, eq_comm]
end
lemma _root_.TensorPrice.bits_two : bits (Fin 2) = 1 := by norm_num [bits]
variable {K}
section
variable [Finite I] [Finite X]
lemma _root_.TensorPrice.Price.d_width g (i : I) j : p.d (g i) (g j) ≤ p.width g := by
  rw [TensorPrice.Price.d, TensorPrice.Raw.edge_label]
  exact p.res <| LE.le.label_drop _ (by grind)
lemma _root_.TensorPrice.Price.label [Nonempty X] (g : I → S) :
    p (g.rawLabel K X).obj = p.width g * bits X := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt <| p.width g / _
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx)), ← abs_of_nonneg n.cast_nonneg (α := ℝ), ←
    abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : m ≤ n * bits X :=
    Nat.floor_le (mul_nonneg Nat.cast_nonneg.infer1 Tensor.bits_nonneg.infer1)
  have hi : n * bits X ≤ m + 1 := Nat.lt_floor_add_one.infer1.le
  let := p (g.rawLabel K X).obj
  have : m * p.width g ≤ n * this ∧ n * this ≤ ↑(m + 1) * p.width g
  constructor <;>
        rw [TensorPrice.Price.width, p.pow.infer2.symm, p.pow.infer2.symm,
            TensorPrice.Raw.label_pow,
          TensorPrice.Raw.label_pow] <;>
      apply p.res <;>
    simp_all [Tensor.bits_fun, TensorPrice.bits_two, TensorPrice.Raw.label_le_bits]
  push_cast at this
  apply hn.not_ge
  rw [abs_le]
  constructor <;>
    linarith [lo.mul_le_mul_of_nonneg_right (p.width_nonneg g),
      hi.mul_le_mul_of_nonneg_right (p.width_nonneg g)]
lemma _root_.Function.rawSelect [Fintype J] [Nonempty J] (g : I → S)
    (r : TensorPrice.Raw ..) (hr : r.lay.supp ⊆ Set.range g) L (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (L.rawOf (u j)).obj) :
    r.obj * (g.rawLabel K J).obj |>.Res (Layout.rawOf L (∑ j, u j)).obj := by
  let s := Set.finite_range g |>.toFinset
  have : s = Set.range g := Set.Finite.coe_toFinset.infer1
  apply
    (TensorPrice.Obj.Res.refl.infer1.mul
        (LE.le.label_drop _
          (by simp_all : (Set.range fun i : s => (i : S)) ⊆ Set.range g))).trans
  have hs := Trans.trans (r.lay.supp_prod L) ((hr.union_subset hL).trans this.symm.le_of_eq)
  let := Fintype.ofFinite r.X
  apply
    (Layout.res_iff (r.lay.prod (Subtype.val.layoutShared J)) L
        (r.val.tensorTmul (Function.tensorShared s J K)) (∑ j, u j)).mpr
  simp
  let ⟨f, hf⟩ := Classical.axiomOfChoice fun i => r.lay.res_iff L r.val (u i) (hu i)
  generalize s = s at hs ⊢
  rcases s.eq_empty_or_nonempty with rfl | hne
  choose c g _ hc using fun i => (hf i).1.factor ∅ hs
  refine ⟨_, Layout.pure_const.infer1 (∑ i, c i), fun y => ?_⟩
  simp [Fintype.sum_prod_type, (hf · |>.2), hc, Function.tensorShared, Finset.mul_sum]
  apply Finset.sum_comm
  have := hne.to_subtype
  let ⟨g, hg⟩ := Classical.axiomOfChoice fun i => hf i |>.1.factor_nonempty s hne hs
  let k a (p : (r.X × (s → J)) × X) := g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨(∏ a, k a ·), Layout.pure_prod fun a _ => Layout.At.pure (s := a.val) ?_, ?_⟩
  exact fun p q e => by simpa [k, e.1.2 ..] using hg.infer1 |>.1 _ _ _ ⟨e.1.1, e.2⟩
  intro
  simp only [Fintype.sum_prod_type, (hf · |>.2), mul_assoc,
    Finset.mul_sum.infer3.symm, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  congr with x
  rw [Finset.mul_sum]
  congr with i
  rw [hg i |>.2, Finset.prod_attach.infer2.symm]
  rfl
lemma _root_.TensorPrice.Raw.format (g : I → S) (r : TensorPrice.Raw ..) [Nonempty r.X] (hr :
    r.lay.supp ⊆ Set.range g) : (g.rawLabel K r.X).obj.Res r.obj := by
  let := Fintype.ofFinite
  let u x y := (if y = x then 1 else 0) * r.val x
  simpa [(funext fun _ => by simp [u] : ∑ x, u x = r.val)] using
    g.rawSelect _
      (by
        exact fun _ ⟨x, y, n⟩ => by tauto)
      r.lay hr u
      (fun x =>
        one_ne_zero.resPure
          ((r.lay.local_id.layoutPure_eq (r.lay.local_const _ x)).mul (r.lay.pure_const _)))
end
def _root_.TensorPrice.coin K S [Field K] [Finite S] : TensorPrice.Obj K S :=
  (id.rawLabel K (Fin 2)).obj
section
variable [Finite S]
lemma _root_.TensorPrice.coin_ne : TensorPrice.coin K S ≠ 0 :=
  TensorPrice.Raw.label_ne.infer1 _ _
lemma _root_.TensorPrice.Menu.coin_unit :
    TensorPrice.Menu.R.IsPowerUnit (TensorPrice.coin_ne.menuSingle (TensorPrice.coin K S)) := by
  have auxLemma x : ∀ᶠ n in Filter.atTop, (TensorPrice.coin K S ^ n).Res x
  obtain ⟨r, rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  exact Filter.Eventually.of_forall fun _ => z ▸ TensorPrice.Obj.Res.zero.infer1
  have := (r.exists_ne z).nonempty
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Filter.eventually_ge_atTop (bits r.X))] with
    n hn
  rw [TensorPrice.coin, TensorPrice.Raw.label_pow]
  apply TensorPrice.Obj.Res.trans.infer1 <| r.format id (by simp)
  simp_all [Tensor.bits_fun, TensorPrice.bits_two, TensorPrice.Raw.label_le_bits]
  intro m
  let ⟨n, hn⟩ := (Filter.eventually_all.mpr fun x : m => auxLemma x).exists
  use n, Set.Dominated.tx fun x hx => ⟨_, Set.pow_mem_pow Set.mem_singleton.infer1, hn <| .mk x hx⟩
lemma _root_.Set.AsymptoticOrder.of_prices U V :
    U.Finite →
      U.Live →
        V.Finite →
          V.Live →
            (∀ (p : TensorPrice.Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) →
              Set.AsymptoticOrder U V := by
  intro hu hu' hv hv' h T _ _ f m x hx s z r
  by_cases hz : z = 0
  exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero.infer1
  let W := { s } * (f.objMap '' V) ^ m
  let g' := f.objMap (TensorPrice.coin K S)
  obtain ⟨R, hr⟩ : ∃ R, g'.Supplied 1 R
  let r := (id.rawLabel K (Fin 2)).map f
  let := Fintype.ofFinite S
  use bits r.X, r, rfl, r.X, inferInstance, inferInstance, le_rfl,
    fun j i => r.val j * if i = j then 1 else 0
  exact ⟨by simp, fun j =>
    ⟨1, rfl,
      one_ne_zero.resPure
        (r.lay.pure_const.infer1.mul (r.lay.local_id.layoutPure_eq (r.lay.local_const _ j)))⟩⟩
  rw [TensorPrice.buy_iff]
  apply
    one_pos.rate_splice
      ((Ne.liveSingleton (left_ne_zero_of_mul (r.ne hz))).mul ((hv'.map f).pow m)).complete
  intro c hc ε he
  let ⟨d, g⟩ := exists_nat_gt <| Max.max 0 <| R * m / ε
  rw [max_lt_iff, he.div_lt_iff₀, mul_comm.infer1 ε] at g
  have := Nat.cast_pos.mp g.1
  obtain ⟨j, hj, t⟩ :
    ∃ j : ℕ,
      0 < j ∧ Set.AsymptoticOrder (U ^ (d * j)) (V ^ (d * j) * {TensorPrice.coin K S} ^ j)
  have hR := TensorPrice.Menu.compatible (K := K) (S := S)
  let m := TensorPrice.Menu.mk U hu hu'
  let n := TensorPrice.Menu.mk V hv hv'
  let x := m ^ (d * 2)
  let y := n ^ (d * 2) * TensorPrice.coin_ne.menuSingle (TensorPrice.coin K S)
  let ⟨k, hk⟩ :=
    hR.powers_of_catalytic TensorPrice.Menu.coin_unit
      (by
        by_contra hn
        let ⟨S, hs, hRS, hbad⟩ :=
          hR.exists_total (fun a b => a = x ∧ b = y) (fun _ _ h => h.1 ▸ h.2 ▸ hn)
            (by grind)
        have hn := hbad x y (by grind)
        let ⟨v, hv, hvu⟩ :=
          hs.normalize
              (fun x =>
                let .intro n hn := x.coin_unit
                ⟨n, hRS _ _ hn⟩) <|
            by
            intro he
            let ⟨m, hm⟩ := x.coin_unit
            have := hs.pow m he
            simp at this
            exact hn (hs.trans (hRS.infer2 hm) (hs.trans this hs.one_le.infer1))
        have hle := hv.mono <| hs.total x y |>.resolve_left hn
        unfold x y at hle
        have : TensorPrice.Menu.R.IsPrice v := ⟨fun xc => hv.mono (hRS _ _ xc), hv.mul, hv.sup⟩
        rw [this.mul, hvu, this.pow, this.pow] at hle
        obtain ⟨p, rfl⟩ := this.of_tropical
        have : p.pay m ≤ p.pay n := p.pay_le_pay <| h p
        nlinarith : Function.catalytic TensorPrice.Menu.R x y)
  have := hk (k + 1)
  unfold x y at this
  rw [mul_pow, pow_mul.infer3.symm, pow_mul.infer3.symm, mul_assoc.infer1, mul_assoc,
    pow_add.infer3.symm] at this
  exact ⟨2 * (k + 1), by omega, hR.trans this (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩
  let k := d * j
  have := Nat.mul_pos this hj
  obtain ⟨D, fd, sd, t⟩ :=
    (by   specialize t T f m
          rw [Set.image_pow, Set.image_mul, Set.image_pow, Set.image_pow, Set.image_singleton,
            mul_pow, pow_right_comm.infer3, pow_right_comm.infer2 m] at t
          rw [mul_pow, Set.singleton_pow, pow_mul.infer1 j, mul_assoc]
          apply t _ hx.pow_mem_pow
          rw [mul_pow.infer3.symm]; exact r.pow.infer1 :
          TensorPrice.Obj.AsymptoticSpan (z ^ k) <| W ^ k * { g' } ^ (j * m)) _ (ε * k) <|
      (by positivity)
  use k, this, k.tensorPricePad D, fd.image.infer1
  constructor
  rintro n y ⟨⟨i, v⟩, this, e⟩ hn
  cases e
  let ⟨u, hu, ru⟩ := sd this
  rw [mul_pow, pow_mul.infer3.symm, pow_mul.infer3.symm, Set.singleton_pow] at hu
  obtain ⟨x, hx, _, rfl, rfl⟩ := hu
  have := ((TensorPrice.Obj.Supplied.of_mem hx).mul hr.pow.infer1).res ru
  simp at this
  refine TensorPrice.Alpha.Single.rate <| (this.single hn).mono Set.Subset.rfl ?_
  unfold k
  push_cast
  nlinarith [g.2.le.mul_le_mul_of_nonneg_right <| show 0 ≤ (j : ℝ) * i by positivity]
  filter_upwards [t] with n tn
  rw [one_mul, pow_mul]
  apply tn.mono this.words_pad
  rw [Nat.cast_mul, mul_assoc]
  grind
lemma _root_.TensorPrice.buy_of_prices [Nonempty S] x V :
    V.Finite →
      V.Live →
        (∀ p : TensorPrice.Price K S, ∃ y ∈ V, p x ≤ p y) → x.AsymptoticSpan V := fun hV hl h => by
          by_cases hx : x = 0
          exact hx.symm ▸ TensorPrice.Obj.AsymptoticSpan.zero.infer1
          exact
            Set.AsymptoticOrder.of_prices.infer2 Set.finite_singleton.infer1
                (Ne.liveSingleton hx) hV hl
                (by simp_all) |>.buy
              rfl
end
section
variable [Finite I] [Finite X] [Fintype J] [Nonempty J] (L) (t : J → X → K)
  (g : I → S)
lemma _root_.TensorPrice.Price.sum_hit (h : L.supp ⊆ Set.range g) (z : (Layout.rawOf L
    <| ∑ j, t j).obj ≠ 0) : ∃ j,
          (Layout.rawOf L (t j)).obj ≠ 0 ∧
            p (Layout.rawOf L <| ∑ j, t j).obj ≤
              p (Layout.rawOf L (t j)).obj + p.width g * bits J := by
  let ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      <| TensorPrice.Raw.obj_ne.mp z
  let y j := (Layout.rawOf L (t j)).obj * (Function.rawLabel K g J).obj
  let V : TensorPrice.Menu .. :=
    ⟨_, Set.finite_range _, y i, Set.mem_range_self _,
      mul_ne_zero (TensorPrice.Raw.obj_ne.mpr hi) (TensorPrice.Raw.label_ne _ _ _)⟩
  let ⟨_, ⟨j, rfl⟩, hz, e⟩ := p.pay_achieve V
  obtain ⟨_, hx, k⟩ :=
    p.spec.tx V.finite V.live <| @fun T _ _ φ m => by
      rw [Set.image_singleton, Set.singleton_pow]
      rintro _ rfl s z r
      by_cases hz : z = 0
      exact hz ▸ TensorPrice.Obj.AsymptoticSpan.zero.infer1
      apply TensorPrice.buy_iff.mpr
      apply
        one_pos.rate_of_exact
          ((Ne.liveSingleton (left_ne_zero_of_mul (r.ne hz))).mul
              ((V.live.map φ).pow m)).complete
      intro ε he
      let ⟨n, hn, hcard⟩ :=
        ((Filter.eventually_gt_atTop 0).and
            (LT.lt.eventually_bits_types J ((by positivity) : 0 < ε / (m
                + 1)))).exists
      let w (f : Fin n → J) := tpi fun xc => t (f xc)
      have eq f : (Layout.rawOf _ (w f)).obj = ∏ i, (Layout.rawOf ..).obj :=
        TensorPrice.Raw.pi_obj fun i => Layout.rawOf L _
      have :
        TensorPrice.Obj.Supplied (φ.objMap ((Layout.rawOf L <| ∑ j, t j).obj ^ n))
          (φ.objMap '' Set.range y ^ n) (ε / (m + 1) * n)
      refine
        ⟨Layout.rawOf L (∑ j, t j) |>.power n |>.map φ, by simp, _, inferInstance,
          inferInstance, hcard, fun ξ₁ => ∑ f, if Function.wordType f
              = ξ₁ then w f else 0,
          ?_, fun a => ?_⟩
      simp [Fintype.prod_sum, Finset.sum_comm, w, ite_apply]
      obtain ⟨f, hf⟩ : ∃ f, ∀ b, Function.wordType b = a → Function.wordType f = a
      by_cases k : ∃ f, Function.wordType f = a
      tauto
      simp_all
      have := L.supp_pow n |>.trans h
      refine
        ⟨_, Set.mem_image_of_mem _ ?_,
          TensorPrice.Obj.Res.map
            (Function.rawSelect g (Layout.rawOf (L.pow n)
                (w f)) this _ this _ fun b => ?_)
            φ⟩
      rw [eq, ← TensorPrice.Raw.label_pow]
      exact
        Set.mem_pow_iff_prod.mpr
          ⟨fun i => (L.rawOf (t (f i))).obj * (Function.rawLabel ..).obj,
              by solve_by_elim,
            by simp [Finset.prod_mul_distrib]⟩
      split
      next hb =>
        let ⟨e, he⟩ := Eq.perm_of_wordType_eq <| hf b hb |>.trans hb.symm
        rw [eq, eq,
          Fintype.prod_equiv e _ (fun ξ₁ => (Layout.rawOf L (t (b ξ₁))).obj)
              (by simp_all)]
      · rw [TensorPrice.Raw.obj_zero (r := Layout.rawOf _ 0).mpr rfl]
        exact TensorPrice.Obj.Res.zero.infer1
      have :=
        (TensorPrice.Obj.Supplied.of_mem <|
              Set.pow_mem_pow (n := n) <| show s ∈ { s } from rfl).mul <|
          this.pow m
      rw [Set.image_pow, map_pow, pow_right_comm.infer3, pow_right_comm.infer1 n m,
        mul_pow.infer3.symm, mul_pow.infer3.symm] at this
      use n, hn
      rw [one_mul]
      apply (this.res (r.pow n)).single hn |>.mono Set.Subset.rfl
      field_simp
      nlinarith
  rw [p.label.infer1.symm]
  use j, mul_ne_zero_iff.mp hz |>.1,
    k.trans ((p.le_pay hx).trans (e.le.trans p.mul_le.infer2))
lemma _root_.TensorPrice.Price.summation (_ : L.supp ⊆ Set.range g) : ∃ j,
        p (L.rawOf (∑ j, t j)).obj ≤
          p (Layout.rawOf L (t j)).obj + p.width g * bits J := by
  by_cases z : (L.rawOf (∑ j, t j) |>.obj) = 0
  simp_all
  use Classical.ofNonempty,
    add_nonneg p.nonneg.infer1 (mul_nonneg p.width_nonneg.infer1
        Tensor.bits_nonneg.infer1)
  let := p.sum_hit L t g
  tauto
lemma _root_.TensorPrice.Price.add_le (t : X → K) u (g : I → S) :
    L.supp ⊆ Set.range g →
      p (L.rawOf (t + u)).obj ≤
        Max.max (p (L.rawOf t).obj) (p (Layout.rawOf L u).obj) + p.width g := by
  let := p.summation L (fun b : Bool => if b then t else u) g
  simp at this
  grind
end
def _root_.TensorPrice.Price.logVal : TensorPrice.Obj K S → WithBot ℝ := fun x =>
  if x = 0 then ⊥ else ↑(p x * Real.log 2)
lemma _root_.TensorPrice.Price.logVal_res {x y} : x.Res y → p.logVal y ≤ p.logVal x := fun h => by
  by_cases z : y = 0
  simp [TensorPrice.Price.logVal, z]
  rw [TensorPrice.Price.logVal, TensorPrice.Price.logVal, z.ite_eq_right, ite_eq_right <| h.ne z,
    WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right <| p.res h
  positivity
def _root_.TensorPrice.Price.flex :
    AbsoluteValue.FlexPrice S <| ExtendedRiemannHypothesis.trivAV K :=
  ⟨fun L T => p.logVal (L.rawOf T).obj, ExtendedRiemannHypothesis.trivAV_ultra.infer1,
    @fun X _ L T => by
    simp only [TensorPrice.Price.logVal, TensorPrice.Raw.obj_zero]
    split <;> simp_all only [WithBot.coe_ne_bot],
    @fun X Y _ _ L M T U => by
    rw [TensorPrice.Raw.prod_obj (Layout.rawOf ..) (Layout.rawOf ..)]
    by_cases (L.rawOf T |>.obj) = 0 <;> by_cases (M.rawOf U |>.obj) = 0 <;>
      simp [TensorPrice.Price.logVal, *, p.mul, add_mul],
    @fun X _ L c T => by
    rcases eq_or_ne c 0 with rfl | h
    simp [TensorPrice.Price.logVal, TensorPrice.Raw.obj_zero.mpr]
    have le U (a : K) : p.logVal (L.rawOf (a • U)).obj ≤ p.logVal (L.rawOf U).obj :=
      (show a • U = _ from mul_comm.infer2) ▸ p.logVal_res (U.res_pull_mul L.local_id
        (L.pure_const a))
    simpa [h.trivAV_eq_one, ExtendedRiemannHypothesis.logBot_one, zero_add] using le.infer2
        |>.antisymm <| by simpa [h.inv_smul_smul₀] using le (c • T) c⁻¹,
    @fun X Y _ _ L M T U f hf _ h => by
    exact p.logVal_res (TensorPrice.Obj.res_obj.mpr (L.res_iff .. |>.mpr ⟨f, hf, h⟩))⟩
lemma _root_.TensorPrice.Price.pure_cost (r : TensorPrice.Raw ..) :
    r.lay.Pure r.val → p r.obj = 0 := fun h =>
  le_antisymm ((p.res (one_ne_zero.resPure h)).trans p.one.le) p.nonneg.infer1
lemma _root_.TensorPrice.Price.colocate (x : TensorPrice.Obj K S') a :
    p (Function.objMap (fun _ => a) x) = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact
    p.pure_cost.infer1 (Layout.At.pure fun _ _ e => congrArg _ (r.lay.separate fun i => e i rfl))
def _root_.TensorPrice.Price.overhead (s : Finset S) :=
  p.width (Subtype.val : s → S)
lemma _root_.TensorPrice.Price.overhead_pair [DecidableEq S] a b :
    p.overhead { a, b } = p.d a b := by
  rw [TensorPrice.Price.d, TensorPrice.Raw.edge_label]
  apply le_antisymm <;> apply p.res <;> apply LE.le.label_drop <;> simp [Set.subset_def]
def _root_.TensorPrice.Price.asPrice : p.overhead.Price (ExtendedRiemannHypothesis.trivAV K)
    where
  toFlexPrice := p.flex
  width_nonneg s _ := p.width_nonneg.infer1
  width_singleton
    a := p.pure_cost _ <| Layout.At.pure fun x y h => by rw [funext fun i => h i
      (Finset.mem_singleton.mp i.property).symm]
  direct := by
    intro X I _ _ s L T hs hL h
    have shval J [Fintype J] [Nonempty J] :
      p.flex.val _ (Function.tensorShared s J K) =
        p.overhead s * Real.log (Fintype.card J)
    simp only [TensorPrice.Price.flex, TensorPrice.Price.logVal]
    rw [ite_eq_right <| TensorPrice.Raw.label_ne K _ J, p.label, Tensor.bits_eq, Real.logb,
      mul_assoc, div_mul_cancel₀ _ (by positivity)]
    rfl
    have : p.flex.Crude s
    use p.overhead s, p.width_nonneg.infer1
    intro Y J _ _ L hL t b h
    rcases isEmpty_or_nonempty J
    simp
    by_cases z : (L.rawOf (∑ j, t j)).obj = 0
    rw [show ∑ j, t j = 0 from TensorPrice.Raw.obj_zero.mp z, p.flex.val_zero]
    tauto
    let ⟨j, hj, k⟩ := p.sum_hit L t Subtype.val (fun _ hx => .intro ⟨_, hL hx⟩ <| rfl) z
    apply le_trans _ (add_le_add_left (h j) _)
    simp only [TensorPrice.Price.flex, TensorPrice.Price.logVal, z.ite_eq_right, hj.ite_eq_right,
        WithBot.coe_add.infer2.symm, WithBot.coe_le_coe]
    have := k.mul_le_mul_of_nonneg_right (by positivity : 0 ≤ Real.log 2)
    rwa [add_mul, mul_assoc, Tensor.bits_eq, Real.logb, div_mul_cancel₀ _ (by positivity)] at this
    exact
      le_antisymm
          (this.fold_of_shared hs p.width_nonneg.infer1 (fun J _ _ => shval J |>.le) hL T) <|
        p.flex.le_block_of_shared hs p.width_nonneg.infer1 (fun J _ _ => shval J |>.ge) hL h
lemma _root_.TensorPrice.Price.wirelaws : p.d.WireLaws := by
  simpa [p.overhead_pair] using p.asPrice.price_laws
lemma _root_.TensorPrice.Price.real_map (r : TensorPrice.Raw ..) (f : S' → S) :
    p.asPrice.real (r.lay.map f) r.val = p (f.objMap r.obj) * Real.log 2 := by
  by_cases h : r.val = 0
  simp [h, TensorPrice.Raw.obj_zero.mpr]
  rw [WithBot.coe_eq_coe.symm, ← p.asPrice.val_eq_real.infer1 h]
  apply ite_eq_right
  exact TensorPrice.Raw.obj_ne.mpr h
lemma _root_.TensorPrice.Price.ship (r : TensorPrice.Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s)
    f g A (ha : ∀ i ∈ s, Nat.card (r.lay.Leg i) ≤ Nat.card A) :
    p (Function.objMap f r.obj) ≤
      p (Function.objMap g r.obj) + (∑ i ∈ s, (p.d (f i)) (g i)) * bits A := by
  have h := (abs_sub_le_iff.mp (p.asPrice.move_on r.lay r.val f g s fun _ i n => (n (hs i)).elim)).1
  rw [p.real_map, p.real_map] at h
  have : 0 < Real.log 2 := by positivity
  apply this.le_of_mul_le_mul_right
  rw [add_mul, add_comm, sub_le_iff_le_add.symm, mul_assoc, bits, Real.logb,
    this.ne'.div_mul_cancel₀, Finset.sum_mul]
  refine h.trans <| Finset.sum_le_sum fun i hi => ?_
  rw [p.overhead_pair]
  apply mul_le_mul_of_nonneg_left.infer1 p.nonneg.infer1
  rcases isEmpty_or_nonempty <| r.lay.Leg i <;> simp_all [Real.log_le_log]
  positivity
lemma _root_.TensorPrice.Price.move (r : TensorPrice.Raw ..) (s : Finset S') (hs : r.lay.supp ⊆ s)
    f g :
    p (Function.objMap f r.obj) ≤
      p (Function.objMap g r.obj) + (∑ i ∈ s, (p.d (f i)) (g i)) * bits r.X :=
  p.ship.infer2 hs f g r.X fun i _ =>
    Nat.card_le_card_of_surjective.infer1 Quotient.mk_surjective
lemma _root_.TensorPrice.Price.width_star [Fintype I] (g : I → S) a :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let := Function.rawLabel K (@id I) (Fin 2)
  have b i (_ : i ∈ Finset.univ) := by
    apply Nat.card_le_card_of_surjective fun x => this.lay.coord i fun _ => x
    rintro ⟨z⟩
    use z i, this.lay.coord_eq_iff.infer3 |>.mpr fun j => congrArg z
  have h := p.ship this _ (by simp) g a _ b
  rw [p.colocate, TensorPrice.Raw.map_obj.infer2.symm,
    show this.map g = g.rawLabel K (Fin 2) by simp [this]] at h
  simp_all [TensorPrice.Price.width, TensorPrice.bits_two, p.wirelaws.comm]
variable (D : S → FnR S)
lemma _root_.Function.priceBound x :
    ∃ (M : ℝ) (s : Finset S),
      ∀ p : TensorPrice.Price K S, (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  use 0, ∅, fun p _ =>
    (by
      by_cases z : r.obj = 0
      simp_all
      let ⟨i, _⟩ := r.exists_ne z
      apply p.pure_cost
      convert r.lay.pure_const (r.val i) using 2
      exact congrArg.infer1 (r.lay.separate (by norm_num)) : p r.obj = 0)
  let := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ this, D i a) * bits r.X, Insert.insert a this, fun p h => ?_⟩
  have k :=
    p.ship r this (by simp [this]) id a r.X fun i _ =>
      Nat.card_le_card_of_surjective.infer1 Quotient.mk_surjective
  rw [TensorPrice.Obj.map_id, p.colocate, zero_add] at k
  exact
    k.trans
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (by simp_all)) Tensor.bits_nonneg.infer1)
theorem _root_.Schanuel.Cube.Geodesic.proper :
    IsProperMap (TensorPrice.Price.d : TensorPrice.Price K S → _) := by
  refine
    isProperMap_iff_ultrafilter_of_t2.mpr
      ⟨continuous_pi fun _ => continuous_pi fun _ => TensorPrice.Obj.continuous_eval.infer1, ?_⟩
  intro l d hd
  let D a b := (d + 1) a b
  have h a b := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd a) b (ge_mem_nhds lt_add_one.infer1)
  let := @id (TensorPrice.Price K S)
  have lim x : ∃ v, Filter.Tendsto (fun xc => this xc x) l (nhds v) := by
    let ⟨M, s, hM⟩ := D.priceBound x
    have : ∀ᶠ i in l, ∀ a ∈ s, ∀ b ∈ s, (this i).d a b ≤ D .. :=
      Filter.eventually_all_finset.infer1.mpr fun a _ =>
        Filter.eventually_all_finset.infer1.mpr (by solve_by_elim)
    let :=
      CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc 0 M) l.map.infer1
        (Filter.le_principal_iff.mpr (this.mono fun i hi => .intro i.nonneg.infer1 <| hM.infer1 hi))
    tauto
  choose v hv using lim
  have := tendsto_pi_nhds.mpr hv
  use ⟨v, TensorPrice.Price.closed.mem_of_tendsto this (Filter.Eventually.of_forall (by grind))⟩,
    tendsto_subtype_rng.mpr this
lemma _root_.TensorPrice.Price.compact :
    IsCompact {p : TensorPrice.Price K S | ∀ a b, p.d a b ≤ D a b} := by
  convert
    Schanuel.Cube.Geodesic.proper.isCompact_preimage <|
      isCompact_univ_pi fun a =>
        isCompact_univ_pi fun b => CompactIccSpace.isCompact_Icc (a := 0) (b := D a b)

  simp [Pi.le_def, TensorPrice.Price.d, TensorPrice.Price.nonneg]
def _root_.TensorPrice.Raw.tensorPriceMask (r s : TensorPrice.Raw K S) :=
  ∃ k : _ → ℤ,
    (r.lay.prod s.lay).Pure k ∧
      (∀ p, k p = 0 ∨ k p = 1) ∧ ∀ j, s.val j = ∑ᶠ i, r.val i * k (i, j)
def _root_.Set.MaskedPackets (V : Set <| TensorPrice.Obj K S) : TensorPrice.Alpha K S :=
  {p | ∃ a b, a.obj ∈ V ^ p.1 ∧ b.obj = p.2 ∧ TensorPrice.Raw.tensorPriceMask a b}
