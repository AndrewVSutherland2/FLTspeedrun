-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
set_option maxHeartbeats 800000
noncomputable section
attribute [local simp] mul_assoc
section
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchDecoder.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchPolygon.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchStraighten.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
structure _root_.Patch.Network V where
  graph : Map V
  rule : V → LocalRule
abbrev _root_.Patch.Signal :=
  ℕ × ℕ
variable {V W} (A₁ : Patch.Network V)
abbrev _root_.Patch.Network.States :=
  ∀ v, A₁.rule v |>.state
abbrev _root_.Patch.Network.msg : A₁.States → Dart V → Patch.Signal :=
  A₁.rule.messages
def _root_.Patch.Network.weight (s : A₁.States) :=
  ∏ᶠ v, (A₁.rule v).wt (s v)
@[mk_iff Patch.Network.legal]
structure _root_.Patch.Network.Legal (A₁ : Patch.Network V) (l : List _) s x where
  flip d : d ∉ l → A₁.msg s (A₁.graph.flip d) = (A₁.msg s d).swap
  boundary : l.map (A₁.msg s) = x
open Classical in
def _root_.Patch.Network.eval l x :=
  ∑ᶠ s, if A₁.Legal l s x then A₁.weight s else 0
structure _root_.Patch.Network.Good (A₁ : Patch.Network V) (l : List _) where
  nodup : l.Nodup
  stub d : d ∈ l → A₁.graph.flip d = d
  disk : A₁.graph.Disk l
  preconn : A₁.graph.Preconn
abbrev _root_.Dart.left : Dart V → Dart (V ⊕ W) :=
  Sum.inl.onDart
abbrev _root_.Dart.right : Dart W → Dart (V ⊕ W) :=
  Sum.inr.onDart
structure _root_.Patch.Network.Joint (A₁ : Patch.Network V) (B : Patch.Network W) l p r q
    t where
  first : A₁.Good <| l ++ p :: r
  second : B.Good <| q :: t
open Classical
variable {A : Patch.Network V} {B : Patch.Network W} {l r p q t} (J : A.Joint B l p r q t)
def _root_.Patch.Network.Joint.legs (_ : A.Joint B l p r q t) :=
  l.map Dart.left ++ t.map Dart.right ++ r.map Dart.left
def _root_.Patch.Network.Joint.swap (_ : A.Joint B l p r q t) :
    Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v, i) = p then q.right else Dart.left (A.graph.flip (v, i))
  | (.inr w, i) => if (w, i) = q then p.left else Dart.right (B.graph.flip (w, i))
attribute [local simp] Patch.Network.Joint.swap
theorem _root_.Patch.Network.Joint.darts {P : Dart (V ⊕ W) → Prop} :
    (∀ d, P d) ↔ (∀ d, P <| Dart.left d) ∧ ∀ d, P <| Dart.right d :=
  by simp
def _root_.Patch.Network.Joint.graft : Patch.Network <| V ⊕ W :=
  .mk ⟨J.swap, by
      rw [Function.Involutive, Patch.Network.Joint.darts]
      refine ⟨fun d => by by_cases h : d = p <;> simp
          [h, A.graph.involutive.eq_iff, J.first.stub], ?_⟩
      exact fun d => by by_cases h : d = q <;> simp [h, B.graph.involutive.eq_iff, J.second.stub]⟩
    <| Sum.elim A.rule B.rule
theorem _root_.Patch.Network.Joint.left_mem d : d.left ∈ J.legs ↔ d ∈ l ++ p :: r ∧ d ≠ p :=
  by grind [J.first.nodup, Patch.Network.Joint.legs]
theorem _root_.Patch.Network.Joint.right_mem d : d.right ∈ J.legs ↔ d ∈ q :: t ∧ d ≠ q := by
  grind [J.second.nodup, Patch.Network.Joint.legs]
theorem _root_.Patch.Network.Joint.matches_iff {α} (m : _ → α) {op}
    (hi : Function.Involutive op) :
    (∀ d ∉ J.legs, m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d ∉ l ++ p :: r, m (Dart.left (A.graph.flip d)) = op (m d.left)) ∧
        (∀ d ∉ q :: t, m (Dart.right (B.graph.flip d)) = op (m d.right)) ∧
          m p.left = op (m q.right) := by
  simp only [Patch.Network.Joint.darts, J.left_mem, J.right_mem, Patch.Network.Joint.graft,
    Patch.Network.Joint.swap]
  grind [hi (m q.right)]
variable [Finite V]
theorem _root_.Patch.Network.Joint.good [Finite W] : J.graft.Good J.legs :=
  ⟨by
    rw [Patch.Network.Joint.legs, List.append_assoc, List.perm_append_comm_assoc.infer3
        |>.nodup_iff,
      List.map_append.symm]
    apply
      ((List.nodup_cons.mp J.second.nodup).2.map
            (Sum.inr_injective.prodMap Function.injective_id)).append
        ((List.nodup_cons.mp <| List.nodup_middle.mp J.first.nodup).2.map
          (Sum.inl_injective.prodMap Function.injective_id))
    simp [List.Disjoint], by
    rw [Patch.Network.Joint.darts]
    simp [J.left_mem, J.right_mem, Patch.Network.Joint.graft]
    have := J.first.stub
    have := J.second.stub
    grind, fun u hu => by
      let ⟨hL, hR, h⟩ := J.matches_iff u neg_neg hu.neg
      have : B.graph.Flow.infer1 <| u ∘ Dart.right := ⟨fun w => hu.sum.infer1, hR⟩
      rw [(by
          let := Fintype.ofFinite V
          let := Fintype.ofFinite W
          simp [Map.totalArea_eq]
          rfl :
          Function.totalArea u =
            Function.totalArea (u ∘ Dart.left) + Function.totalArea (u ∘ Dart.right)),
        J.first.disk.infer1 ⟨fun v => hu.sum.infer1, hL⟩, J.second.disk.infer1 this]
      simp only [List.map_append, List.map_cons, Patch.Network.Joint.legs]
      have := this.boundary_sum J.second.nodup J.second.stub
      rw [Map.area_cons, Map.area_append, Map.area_cons, List.append_assoc, Map.area_append,
        Map.area_append]
      have : (t.map (u ∘ Dart.right)).sum = _ := this.eq_neg_of_add_eq_zero_right.trans h.symm
      simp_all
      ac_rfl, by
    have h x : J.graft.graph.Reach (.inl p.1) x
    cases x
    exact (J.first.preconn.infer2 |>.map) _ fun d => by
      by_cases hd : d = p
      subst d
      rw [J.first.stub p (by simp)]
      simpa [Patch.Network.Joint.graft, hd] using J.graft.graph.reach_flip d.left
    have := J.graft.graph.reach_flip p.left
    simp [Patch.Network.Joint.graft] at this
    refine this.trans <| J.second.preconn.infer2 |>.map Sum.inr fun d => ?_
    by_cases hd : d = q
    subst d
    rw [J.second.stub q (by simp)]
    simpa [Patch.Network.Joint.graft, hd] using J.graft.graph.reach_flip d.right
    exact fun x y => (h x).symm.trans (h y)⟩
def _root_.Patch.Network.Joint.split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi.infer1
theorem _root_.Patch.Network.Joint.eval_graft [Finite W] {I} [Fintype I]
    (label : I → Patch.Signal) (inj : label.Injective) (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y} (hx : x.length = l.length) (hy : y.length = t.length) z :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p :: r) (x ++ (label i).swap :: z) * B.eval (q :: t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [Patch.Network.eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact J.split.sum_equiv _ _ fun s => by
    obtain ⟨i, hi⟩ := hb.infer1
    rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
    let := J.split s
    simp only [hi,
      (by simp only [Patch.Network.legal, J.matches_iff.infer1 Prod.swap_swap]
          simp [Patch.Network.Joint.legs]
          rw [List.append_eq_append_iff_of_size_eq_left (by grind),
            List.append_eq_append_iff_of_size_eq_left (by grind),
            List.append_eq_append_iff_of_size_eq_left (by grind)]
          simp
          tauto :
          J.graft.Legal J.legs s (x ++ y ++ z) ↔
            A.Legal (l ++ p :: r) this.1 (x ++ (B.msg this.2 q).swap :: z) ∧
              B.Legal (q :: t) this.2 (B.msg .. :: y)),
      Patch.Network.weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
    rw [ite_mul, MulZeroClass.zero_mul, mul_ite, MulZeroClass.mul_zero, ite_and]
    rfl
    intro j _ hj
    rw [ite_eq_right <| show ¬B.Legal .. from ?_, MulZeroClass.mul_zero]
    exact fun h => hj (inj ((List.cons.inj h.boundary).1.symm.trans hi.symm))
abbrev _root_.Nat.Msg w :=
  w.crossingLabel × Nat.crossingLabel w
abbrev _root_.Nat.Bdy w s :=
  Fin s → Nat.Msg w
variable {w s} (i : Nat.crossingLabel w) {α} [Finite α] (f : α → List Patch.Signal) (g) {d}
  (t : Nat.Piece s) (τ : w.Bdy s → ℤ) (d₁ : ℕ) (l : List s.Fin)
def _root_.Nat.Msg.patchSend : Nat.Msg w → Patch.Signal := fun a => (a.1, a.2)
def _root_.Nat.Bdy.patchEncode (x : Nat.Bdy w s) :=
  Nat.Msg.patchSend ∘ x
def _root_.Nat.crossingLabel.patchDiag : Patch.Signal :=
  (i, i)
theorem _root_.Patch.send_inj : Function.Injective <| @Nat.Msg.patchSend w := fun ⟨_, _⟩ ⟨_, _⟩ h =>
  by grind [Nat.Msg.patchSend]
theorem _root_.Patch.diag_inj : Function.Injective <| @Nat.crossingLabel.patchDiag w :=
  fun _ _ e => Fin.ext <| congrArg Prod.fst e
def _root_.Nat.Fits w (x : Patch.Signal) :=
  x.1 < 2 ^ w ∧ x.2 < 2 ^ w
theorem _root_.Nat.Fits.mono {x} : d.Fits x → d ≤ w → w.Fits x := fun h hd =>
  let := hd.pow_le_pow_right Nat.zero_lt_two
  ⟨h.1.trans_le this, h.2.trans_le this⟩
theorem _root_.Patch.fits_diag : w.Fits i.patchDiag :=
  .intro i.isLt i.isLt
theorem _root_.Patch.fits_send (a : w.Msg) : w.Fits a.patchSend :=
  .intro a.1.isLt a.2.isLt
def _root_.Port.nodePort : Port → Dart Unit := fun p => ((), p)
def _root_.Nat.nodeLegs k :=
  List.ofFn Port.nodePort |>.take k
@[simp]
theorem _root_.Patch.Node.mem_legs p : Port.nodePort p ∈ w.nodeLegs ↔ p.val < w := by
  simp only [Nat.nodeLegs, List.mem_take_iff_getElem, List.getElem_ofFn, Port.nodePort,
    Prod.mk.injEq, Fin.ext_iff]
  simp
def _root_.Function.nodeBox : Patch.Network Unit :=
  .mk ⟨id, fun _ => rfl⟩ <| .mk α (fun a p => (f a)[p.val]?.getD (0, 0)) g
theorem _root_.Patch.Node.good k : (Function.nodeBox f g).Good (Nat.nodeLegs k) :=
  ⟨(List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd).sublist <| List.take_sublist.infer2,
    fun _ _ => rfl, fun u hu => by
      rw [Function.totalArea, finsum_unique]
      change List.mapArea (List.ofFn Port.nodePort |>.map u) = _
      rw [← List.take_append_drop k <| List.ofFn Port.nodePort, List.map_append,
        (by
          refine List.eq_replicate_iff.mpr ⟨by simp, fun _ hx => ?_⟩
          obtain ⟨_, h, rfl⟩ := List.mem_map.mp hx
          obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp h
          rw [List.getElem_ofFn]
          apply hu.zero.infer2 rfl
          simp : (List.ofFn.infer1.drop k).map u = List.replicate (4 - k) 0),
        Map.area_append]
      simp [Nat.nodeLegs], by solve_by_elim⟩
theorem _root_.Patch.Node.small {b} (hc : Nat.card α ≤ 2 ^ b) (hf : ∀ a, ∀ x ∈ f a, Nat.Fits b x)
    (hg : ∀ a, |g a| ≤ 1) v : ((f.nodeBox g).rule v).Small b :=
  have fit a (p : Port) : Nat.Fits b <| (f a)[p.val]?.getD 0 :=
    if h : p.val < (f a).length then by grind
    else by rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; exact ⟨b.two_pow_pos, b.two_pow_pos⟩
  ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩
theorem _root_.Patch.Node.eval {k} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k)
    (hf : f.Injective) a : (f.nodeBox g).eval k.nodeLegs (f a) = g a := by
  let := f.nodeBox g
  have eq s : k.nodeLegs.map (this.msg s) = f (s ())
  refine List.ext_getElem (by grind [Nat.nodeLegs]) fun i h h' => ?_
  simp only [List.getElem_map, Nat.nodeLegs, List.getElem_take, List.getElem_ofFn]
  change _[i]?.getD _ = _
  grind
  let : this.States := fun _ => a
  rw [Patch.Network.eval, finsum_eq_single,
    ite_eq_left <| by
      refine .mk ?_ <| eq this
      rintro ⟨_, p⟩ hp
      change (f a)[p.val]?.getD _ = ((f a)[p.val]?.getD _).swap
      simp [(by simpa [hl] using show p.nodePort ∉ k.nodeLegs from hp :
            f.infer1.length ≤ p.val)],
    Patch.Network.weight, finprod_unique]
  rfl
  exact fun t ht => ite_eq_right fun h => ht <| funext fun _ => hf
      <| eq.infer1.symm.trans h.boundary
def _root_.Nat.Piece.supported w :=
  ∀ x, (¬∀ i, Nat.Fits w <| x i) → t.eval x = 0
def _root_.Nat.Piece.small w b :=
  ∀ v, t.rule v |>.Small b ∧ t.supported w
def _root_.List.patchSplice (x y : w.Bdy s) : w.Bdy s := fun i => if i ∈ l then x i else y i
def _root_.Function.Spanned :=
  ∃ rep : d₁.crossingLabel → _,
    ∀ x,
      ∃ c : FnZ d₁.crossingLabel,
        (∀ i, |c i| ≤ 1) ∧
          ∀ z, τ (l.patchSplice x z) = ∑ i, τ (List.patchSplice l (rep i) z) * c i
def _root_.Function.Thin :=
  ∃ (rep : d₁.crossingLabel → _) (M : _ → FnZ d₁.crossingLabel),
    (∃ (V : Type) (_ : Finite V) (A : Patch.Network V) (p : _) (t : _),
        A.Good (p :: t) ∧
          (∀ v, (A.rule v).Small (3 * d₁ + 2 * w)) ∧
            (∀ a, A.msg a p ∈ Set.range (@Nat.crossingLabel.patchDiag d₁)) ∧
              (∀ a, ∀ d ∈ t, w.Fits (A.msg a d)) ∧
                t.length = l.length ∧
                  Nat.card V + 1 ≤ 2 * l.length ∧
                    ∀ x i, A.eval (p :: t) (i.patchDiag :: l.map x.patchEncode) = M x i) ∧
      ∀ x z, τ (l.patchSplice x z) = ∑ i, τ (l.patchSplice (rep i) z) * M x i
def _root_.Nat.Piece.term (x : w.Bdy s) :=
  2 ^ t.e * (t.eval x.patchEncode : ℝ)
variable {τ}
theorem _root_.Function.Thin.expand (h : τ.Thin d (List.ofFn id)) e n (hb : ∀ x, |τ x| ≤ 2 ^ n) :
    ∃ t : Fin (n + 1) → s.Piece,
      (∀ k, t k |>.small w <| 3 * d + 2 * w) ∧
        (∀ k, (t k).e = e + k.val) ∧ ∀ x, 2 ^ e * τ x = ∑ k, (t k).term x := by
  let ⟨a, ⟨M, ⟨V, _, ⟨A, p, ⟨t, ha, ⟨sa, ma, ⟨ba, ⟨ht, hn, hL⟩⟩⟩⟩⟩⟩, eq⟩⟩ := h
  have dig x : |x| ≤ 2 ^ n → ∃ g : Fin (n + 1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2 ^ i.val * g i
  clear hb
  intro hx
  induction n generalizing x
  exact ⟨x, by simpa⟩
  rename_i ih
  let ⟨g, hg, eq⟩ := ih (x / 2) <| by grind
  exact ⟨Fin.cons (x % 2) g,
    by simp [Fin.forall_fin_succ, hg]; rw [abs_le]; omega,
    by rw [Fin.sum_univ_succ]; simp [pow_succ', ← Finset.mul_sum]; omega⟩
  choose g hg eg using fun i => dig (τ (a i)) hb.infer1
  have fin (k : Fin (n + 1)) :
    ∃ t : s.Piece,
      t.e = e + k.val ∧
        t.small w (3 * d + 2 * w) ∧ ∀ x, t.eval x.patchEncode = ∑ i, g i k * M x i
  let := e + k.val
  simp at hn hL
  let f (i : d.crossingLabel) := [i.patchDiag]
  let J : (f.nodeBox fun xc => g xc k).Joint A [] .. := ⟨(Patch.Node.good _ _) 1, ha⟩
  have toP {s w l} (h : J.graft.Good l) (hl : l.length = s)
    (hw : ∀ v, J.graft.rule v |>.Small w) (hn : Nat.card.infer1 ≤ 3 * s) :
    ∃ t : s.Piece,
      t.e = this ∧ (∀ v, t.rule v |>.Small w) ∧ ∀ x, t.eval x = J.graft.eval l (List.ofFn x)
  cases hl
  rw [← l.ofFn_get] at h
  use
    .mk _ hn J.graft.graph J.graft.rule _ (List.nodup_ofFn.mp h.nodup)
      (fun i => h.stub _ <| List.mem_ofFn.mpr ⟨i, rfl⟩) h.preconn h.disk this,
    rfl, hw
  intro
  classical
  exact finsum_congr fun u => by
    apply rfl.if_congr _ rfl
    simp only [Patch.Network.legal, List.ofFn_getElem_eq_map.infer2.symm, List.ofFn_inj, funext_iff,
      List.mem_iff_get]
    exact ⟨fun h => .intro h.flip h.leg, fun h => .mk h.1 h.2⟩
  let ⟨u, ⟨hu, su, he⟩⟩ :=
    toP J.good (by simp [Patch.Network.Joint.legs, ht])
      (Sum.rec
        (Patch.Node.small _ _ (by simpa using Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
          (fun _ _ hb => (List.mem_singleton.mp hb ▸ Patch.fits_diag _).mono (by omega))
          (by solve_by_elim))
        sa)
      (by simp; omega : Nat.card.infer1 ≤ 3 * s)
  refine .intro u <| .intro hu <| .intro ⟨su, ?_⟩ fun x => ?_
  intro x hx
  rw [he]
  refine finsum_eq_zero_of_forall_eq_zero fun a => ite_eq_right fun h => hx fun i => ?_
  have : x i ∈ List.ofFn x := List.mem_ofFn.mpr <| .intro i rfl
  rw [h.boundary.symm] at this
  simp [Patch.Network.Joint.legs] at this
  let ⟨p, ⟨q, hp, e⟩⟩ := this
  exact e ▸ ba (J.split a).2 _ hp
  rw [he, ← List.nil_append <| List.ofFn _, ← List.append_nil <| [] ++ _,
    J.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj ma rfl (by grind)]
  congr with i
  rw [hL]
  congr
  exact
    Patch.Node.eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl)
      (fun _ _ e => Patch.diag_inj (List.cons.inj e)) i
  choose t ht st et using fin
  refine ⟨t, st, ht, fun x => ?_⟩
  have := eq x x
  unfold List.patchSplice at this
  simp [eg, Finset.sum_mul] at this
  rw [this, Finset.sum_comm]
  simp [Finset.mul_sum, Nat.Piece.term, ht, zpow_add₀.infer1, et]
theorem _root_.LE.le.spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → _) :
    Fintype.card I ≤ 2 ^ d →
      (∀ x,
          ∃ c : FnZ I,
            (∀ i, |c i| ≤ 1) ∧
              ∀ z, τ (l.patchSplice x z) = ∑ i, τ (l.patchSplice (a i) z) * c i) →
        τ.Spanned d l := fun hI h => by
          obtain ⟨f⟩ : Nonempty <| I ↪ d.crossingLabel :=
            Function.Embedding.nonempty_of_card_le <| by simp_all
          use Function.extend f a Inhabited.default
          intro x
          let ⟨c, hc, ec⟩ := h x
          use Function.extend f c 0,
            fun j => by simp [Function.extend]; split <;> grind, fun z => by
            rw [ec]
            exact f.injective.sum_of_injective f _ _ (by simp_all)
              (by simp_all [f.injective.extend_apply])
theorem _root_.Patch.card_bdy : Fintype.card (w.Bdy s) = 2 ^ (2 * w * s) := by
  simp [two_mul, pow_mul, pow_add]
end
variable {N₁ w₁} (chord : ℕ → FnP ℕ)
/-!## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/
def _root_.Function.Noncrossing :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False
def _root_.Nat.patchAllowed a b :=
  ∀ i j, chord i j → ¬(a < i ∧ i < b ∧ b < j) ∧ ¬(i < a ∧ a < j ∧ j < b)
variable {s chord}
def _root_.Nat.patchInterval (s a b : ℕ) : List s.Fin :=
  List.ofFn id |>.take b |>.drop a
theorem _root_.Patch.mem_interval i : i ∈ Nat.patchInterval w₁ N₁ s ↔ N₁ ≤ i.val ∧ i.val < s := by
  simpa [Nat.patchInterval, List.mem_drop_iff_getElem, Fin.ext_iff] using ⟨by omega, fun _ =>
      ⟨i.val - N₁, by simp_all⟩⟩
theorem _root_.LT.lt.thin_noncrossing {τ : Nat.Bdy N₁ w₁ → ℤ} {N} :
    chord.Noncrossing →
      0 < w₁ →
        w₁ ≤ N →
          (∀ i j, chord i j → j < N) →
            (∀ a b, a.patchAllowed chord b → τ.Spanned s (w₁.patchInterval a b)) →
              τ.Thin s (List.ofFn id) := by
  have fork {l r} :
    τ.Thin s l → τ.Thin s r → l.Disjoint r → τ.Spanned s (l ++ r) → τ.Thin s (l ++ r)
  intro ⟨a, L, .intro V <| .intro _ ⟨A, p, ⟨t, ha, ⟨sa, ma, .intro ba ⟨ht, hn, hL⟩⟩⟩⟩, eL⟩
    ⟨b, R, .intro W <| .intro _ ⟨B, q, ⟨u, hb, ⟨sb, mb, .intro bb ⟨hu, hn', hR⟩⟩⟩⟩, eR⟩ hd ⟨rep, h⟩
  choose g hg eg using fun i j => h (l.patchSplice (a i) (b j))
  refine .intro rep <| .intro (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) ⟨?_, fun x z => ?_⟩
  let f (a : s.crossingLabel × s.crossingLabel × s.crossingLabel) :=
    [a.1.patchDiag, a.2.1.patchDiag, a.2.2.patchDiag]
  let J :
    (f.nodeBox fun a => g a.2.1 a.2.2 a.1).Joint B [Port.nodePort 0, Port.nodePort 1] .. :=
    ⟨Patch.Node.good _ _ 3, hb⟩
  let r' := u.map (Dart.right (V := Unit)) ++ []
  let : J.graft.Joint A [Dart.left _] _ r' .. := .mk J.good ha
  refine
    ⟨_, inferInstance, this.graft, Dart.left (Dart.left (Port.nodePort 0)),
      t.map Dart.right ++ r'.map Dart.left, by exact this.good,
      Sum.rec
        (Sum.rec
          (Patch.Node.small _ _
            (by simpa [← pow_add] using Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
            (fun _ _ hb => by
              rcases (by simpa [f] using hb) with rfl | rfl | rfl <;>
                exact Patch.fits_diag.infer1.mono (by omega))
            fun _ => hg.infer3)
          sb)
        sa,
      fun a => ⟨(a (.inl (.inl ()))).1, rfl⟩,
      fun a s hd => by
        rcases (by simpa [r'] using hd) with ⟨_, _, hi, rfl⟩ | ⟨_, _, hi, rfl⟩
        exact ba (this.split a).2 _ hi
        exact bb (J.split (this.split a).1).2 _ hi,
      by simp [r', ht, hu], by simp; omega, fun x k => ?_⟩
  simp
  change this.graft.eval this.legs ([k.patchDiag] ++ l.map _ ++ r.map _) = _
  rw [this.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj ma rfl (by grind)]
  congr with i
  rw [hL]
  congr
  change J.graft.eval J.legs ([k.patchDiag, i.patchDiag] ++ r.map _) = _
  rw [← List.append_nil <| [_, _] ++ _,
    J.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj mb rfl <| by simp [hu]]
  congr with j
  rw [hR]
  congr
  exact Patch.Node.eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl)
    (by simp [Function.Injective, f, Patch.diag_inj.eq_iff]) (k, i, j)
  simp [Finset.mul_sum]
  rw [show List.patchSplice _ x z = l.patchSplice x (r.patchSplice x z) by
      grind [List.patchSplice],
    eL]
  refine .trans ?_ Finset.sum_comm
  congr with i
  rw [show l.patchSplice _ _ = r.patchSplice x (l.patchSplice (a i) z) by
      grind [List.patchSplice, List.Disjoint],
    eR]
  simp [Finset.sum_mul, Finset.mul_sum]
  refine .trans ?_ Finset.sum_comm
  congr with j
  rw [show r.patchSplice _ _ = List.patchSplice (l ++ r) (l.patchSplice (a i) (b j)) z by
      grind [List.patchSplice, List.Disjoint],
    eg]
  simp [Finset.sum_mul]
  intro hplan hs hsN hc hspan
  suffices
    ∀ n a b, a < w₁ → a < b → b - a ≤ n → a.patchAllowed chord b → τ.Thin s (w₁.patchInterval a b)
    by
    simpa [Nat.patchInterval,
      List.take_of_length_le (by simpa : (List.ofFn (@id w₁.Fin)).length ≤ N)] using
      this N 0 N hs (hs.trans_le hsN) le_rfl fun i j hij => by grind
  intro n
  induction n
  omega
  rename_i n ih
  intro a b ha hab hlen h
  have span := hspan a b h
  by_cases hspl : a + 1 < b
  classical
  let P m := m = a + 1 ∨ chord a m
  let m := Nat.findGreatest P <| b - 1
  have ham : a < m := Nat.le_findGreatest (by omega) <| .inl rfl
  have hl : a.patchAllowed chord m := fun i j hij => by
    rcases (Nat.findGreatest_spec (by omega) <| .inl rfl : P m) with e | e
    omega
    exact
      .intro (fun h => (hplan.infer2 _ _) h.1 h.2.1 h.2.2 e hij) fun h =>
        hplan.infer2 _ _ h.1 h.2.1 h.2.2 hij e
  have hmb : m < b := Nat.lt_of_le_of_lt Nat.findGreatest_le.infer1 (by omega)
  have : m.patchAllowed chord b := fun i j hij => by
    have : i = a → j < b → j ≤ m := fun e hj => Nat.le_findGreatest (by omega) (.inr (e ▸ hij))
    grind [Nat.patchAllowed]
  have h₁ := ih a m ha ham (by omega) hl
  have := List.drop_take_append_drop ((List.ofFn (@id w₁.Fin)).take b) a <| m - a
  rw [List.take_drop, Nat.add_sub_of_le ham.le, List.take_take, hmb.le.min_eq_left] at this
  rw [show Nat.patchInterval .. = Nat.patchInterval .. ++ Nat.patchInterval .. from
      this.symm] at span ⊢
  by_cases hm : m < w₁
  apply fork h₁ (by grind) _ span
  exact fun _ => by grind [Patch.mem_interval]
  rwa [show w₁.patchInterval m b = [] by
      simp [Nat.patchInterval]
      omega,
    List.append_nil]
  let ⟨k, hk⟩ :=
    List.length_eq_one_iff.mp
      (by
        simp [Nat.patchInterval]
        omega : (Nat.patchInterval w₁ a b).length = 1)
  rw [hk] at span ⊢
  let ⟨rep, h⟩ := span
  choose g hg he using fun a => h fun _ => a
  refine ⟨rep, fun x i => g (x k) i, .intro ?_ fun x z => ?_⟩
  let f (p : N₁.Msg × s.crossingLabel) := [p.2.patchDiag, p.1.patchSend]
  refine
    ⟨Unit, inferInstance, f.nodeBox g.uncurry, _, _, Patch.Node.good _ _ 2,
      Patch.Node.small _ _
        (by simpa [← pow_add] using Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        (fun _ _ hb => by
          rcases (by simpa [f] using hb) with rfl | rfl
          exact Patch.fits_diag.infer1.mono (by omega)
          exact Patch.fits_send.infer1.mono (by omega))
        fun _ => hg.infer2,
      fun a => ⟨(a ()).2, rfl⟩, fun _ _ hd => List.mem_singleton.mp hd ▸ Patch.fits_send.infer1,
      rfl, by simp, fun x i => Patch.Node.eval _ _ (Nat.le_add_left 2 2) (fun _ => rfl)
        (by simp [Function.Injective, f, Patch.diag_inj.eq_iff, Patch.send_inj.eq_iff]) (x k, i)⟩
  exact Eq.trans (congrArg _ <| funext fun _ => by simp +contextual [List.patchSplice]) (he (x k) z)
abbrev _root_.Patch.Slice :=
  FnB ℕ
structure _root_.Patch.Space where
  el : Type
  [finite : Fintype el]
  mix : Patch.Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x
attribute [instance] Patch.Space.finite
def _root_.Patch.Space.prod (X Y : Patch.Space) : Patch.Space
    := ⟨_,
      fun S x y => (X.mix S x.1 y.1, Y.mix S x.2 y.2),
      by simp [Patch.Space.mix_mix]⟩
def _root_.Nat.atom α [Fintype α] (i : ℕ) : Patch.Space
    := ⟨α, fun S x y => if S i then x else y, by simp_all⟩
def _root_.Function.spaceFamily {V : Type} (pos : FnN V) (α : TyOn V) [Fintype (∀ v, α v)] :
    Patch.Space where
  el := ∀ v, α v
  mix S x y v := if S <| pos v then x v else y v
  mix_mix := by simp_all
variable {X₁ : Patch.Space} {α β : Type} {f₂ : X₁.el → α}
abbrev _root_.Nat.patchLocal i (f : X₁.el → α) :=
  ∀ S x y, f (X₁.mix S x y) = if S i then f x else f y
def _root_.Function.Separable (g : FnZ X₁.el) :=
  ∀ S x y, g (X₁.mix S x y) * g (X₁.mix S y x) = g x * g y
lemma _root_.Nat.patchLocal.post (hf : N₁.patchLocal f₂) (p : α → β) :
    Nat.patchLocal N₁ fun xc => p (f₂ xc) :=
  by grind
lemma _root_.Nat.patchLocal.pair {g : X₁.el → β} :
    N₁.patchLocal f₂ → N₁.patchLocal g → Nat.patchLocal N₁ fun x => (f₂ x, g x) :=
  by grind
@[ext]
structure _root_.Nat.Edge N where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N
def _root_.Nat.Edge.code : Nat.Edge N₁ → N₁.Fin × N₁.Fin := fun e =>
  (⟨_, e.le.trans_lt e.lt⟩, .mk _ e.lt)
theorem _root_.Nat.Edge.inj : Function.Injective <| @Nat.Edge.code N₁ := fun _ => by simpa
    [Nat.Edge.code, Nat.Edge.ext_iff]
instance : Fintype <| Nat.Edge N₁ :=
  Fintype.ofInjective.infer1 Nat.Edge.inj
theorem _root_.Patch.card_edge : Fintype.card N₁.Edge ≤ N₁ * N₁ := by
  simpa using Fintype.card_le_of_injective.infer1 <| @Nat.Edge.inj N₁
def _root_.Nat.Edge.cuts (S : Patch.Slice) (e : Nat.Edge N₁) :=
  S e.src != S e.tgt
structure _root_.Patch.Space.Strand (X : Patch.Space) (e : Nat.Edge N₁) where
  d : ℕ
  (a b : X.el → d.crossingLabel)
  la : e.src.patchLocal a
  lb : e.tgt.patchLocal b
variable {e : Nat.Edge N₁}
def _root_.Patch.Space.Strand.Ok (s : X₁.Strand e) x :=
  s.a x = s.b x
def _root_.Patch.pack a b : a.crossingLabel × b.crossingLabel ≃ Nat.crossingLabel (a + b) :=
    Fintype.equivOfCardEq <| by simp [pow_add]
structure _root_.Nat.Web N X where
  strand : (e : Nat.Edge N) → Patch.Space.Strand X e
variable (W : N₁.Web X₁)
def _root_.Nat.Web.d e :=
  W.strand e |>.d
def _root_.Nat.Web.Ok x :=
  ∀ e, W.strand e |>.Ok x
def _root_.Nat.Web.cost (f : FnN N₁.Edge) :=
  ∑ e, W.d e * f e
theorem _root_.Nat.Web.change_strand t :
    ∃ V : Nat.Web .., V.strand e = t ∧ ∀ p ≠ e, V.strand p = W.strand p := by
  classical
  exact ⟨⟨Function.update W.strand e t⟩, by simp_all⟩
theorem _root_.Nat.Web.change_effect {V : Nat.Web ..}
    (rest : ∀ p ≠ e, V.strand p = W.strand p) {k}
    (hd : (V.strand e).d = (W.strand e).d + k) {P : FnP X₁.el}
    (hok : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ ∀ f, V.cost f = W.cost f + k * f e := by
  classical
  refine ⟨fun x => ?_, fun f => ?_⟩
  have eq p : (V.strand p).Ok x ↔ (W.strand p).Ok x ∧ (p = e → P x) := by
    by_cases hpe : p = e
    · subst hpe; simpa using hok x
    · simp_all
  simp [Nat.Web.Ok, eq, forall_and]
  have eq p : V.d p = W.d p + if p = e then k else 0 := by grind [Nat.Web.d]
  simp [Nat.Web.cost, eq, add_mul, Finset.sum_add_distrib]
theorem _root_.Nat.Web.add (t : X₁.Strand e) :
    ∃ V : Nat.Web ..,
      (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧ ∀ f, V.cost f = W.cost f + t.d * f e := by
  let := W.strand e
  let ⟨V, h, rest⟩ :=
    W.change_strand
      ⟨_, _, _, (this.la.pair t.la).post (Patch.pack ..),
        (this.lb.pair t.lb).post (Patch.pack ..)⟩
  exact .intro V <| W.change_effect rest (by grind) <| h ▸ by simp [Patch.Space.Strand.Ok, this]
abbrev _root_.Nat.Web.Tag S :=
  (p : { e : N₁.Edge // e.cuts S }) → Nat.crossingLabel <| W.d p
variable (S e)
def _root_.Nat.Web.tag : X₁.el → W.Tag S := fun x p => W.strand p |>.a x
def _root_.Nat.Edge.inc (e : N₁.Edge) :=
  (if S = e.src then 1 else 0) + if S = e.tgt then 1 else 0
def _root_.Nat.Edge.potential :=
  (e.tgt - e.src) * (N₁ - (e.tgt - e.src))
def _root_.Nat.patchTerminal s :=
  Function.spaceFamily (@Fin.val s) fun _ => Nat.Msg S
abbrev _root_.Nat.patchJoint s X :=
  Nat.patchTerminal S s |>.prod X
structure _root_.Nat.Polygon N w s where
  Ω : Patch.Space
  web : Nat.Web N <| Nat.patchJoint w s Ω
  g : (w.patchJoint s Ω).el → ℤ
  sep : g.Separable
section
variable {w s₁ : ℕ} (P : N₁.Polygon w s₁) {e}
abbrev _root_.Nat.Polygon.All :=
  w.patchJoint s₁ P.Ω
open Classical in
def _root_.Nat.Polygon.part (q : FnP P.All.el) (x : Nat.Bdy ..) :=
  ∑ y, if q (x, y) then P.g (x, y) else 0
def _root_.Nat.Polygon.eval :=
  P.part P.web.Ok
structure _root_.Nat.Polygon.Small C where
  card : Fintype.card P.Ω.el ≤ 2 ^ (C * w)
  weight : ∀ z, |P.g z| ≤ 2 ^ (C * w)
  load : ∀ i, P.web.cost (Nat.Edge.inc i) ≤ 32 * w
def _root_.Nat.Polygon.energy :=
  P.web.cost Nat.Edge.potential
variable (h : P.Small w₁) {P}
include h
theorem _root_.Nat.Polygon.Small.sum_bound q x : |P.part q x| ≤ 2 ^ (2 * w₁ * w) := by
  refine
    Trans.trans Finset.abs_sum_le_sum_abs.infer2
      ((Finset.sum_le_sum (g := fun _ => 2 ^ (w₁ * w)) fun _ _ => ?_).trans ?_)
  split
  exact h.weight.infer1
  tauto
  rw [Finset.sum_const, two_mul, add_mul, pow_add]
  apply mul_le_mul_of_nonneg_right.infer1 (by solve_by_elim)
  exact_mod_cast h.card
end
structure _root_.Nat.Quad N where
  (a b c d : ℕ)
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N
variable {k₁} (q₁ : Nat.Quad N₁) (f₁ : FnN N₁.Edge) {P : Nat.Polygon N₁ w₁ s}
def _root_.Nat.Quad.e13 : N₁.Edge :=
  .mk q₁.a q₁.c (q₁.ab.trans q₁.bc) <| q₁.cd.trans q₁.bound
def _root_.Nat.Quad.e24 : N₁.Edge :=
  .mk q₁.b q₁.d (q₁.bc.trans q₁.cd) q₁.bound
def _root_.Nat.Quad.e12 : N₁.Edge :=
  .mk q₁.a q₁.b q₁.ab.le (q₁.bc.trans (q₁.cd.trans q₁.bound))
def _root_.Nat.Quad.e34 : N₁.Edge :=
  .mk q₁.c q₁.d q₁.cd.le q₁.bound
def _root_.Nat.Quad.e23 : N₁.Edge :=
  .mk q₁.b q₁.c q₁.bc.le <| q₁.cd.trans q₁.bound
def _root_.Nat.Quad.e14 : N₁.Edge :=
  .mk q₁.a q₁.d (q₁.ab.trans (q₁.bc.trans q₁.cd)) q₁.bound
def _root_.Nat.Quad.cross :=
  f₁ q₁.e13 + f₁ q₁.e24
def _root_.Nat.Quad.horiz :=
  f₁ q₁.e12 + f₁ q₁.e34
def _root_.Nat.Quad.vert :=
  f₁ q₁.e23 + f₁ q₁.e14
structure _root_.Nat.Polygon.Spot (P : N₁.Polygon w₁ s) k where
  q : N₁.Quad
  a : P.All.el → Nat.crossingLabel k
  (b c d : P.All.el → k.crossingLabel)
  la : q.a.patchLocal a
  lb : q.b.patchLocal b
  lc : q.c.patchLocal c
  ld : q.d.patchLocal d
  core : N₁.Web P.All
  ok z : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost f : P.web.cost f = core.cost f + k * q.cross f
variable (spt : P.Spot k₁) (z)
open Classical in
def _root_.Nat.Polygon.Spot.kernel :=
  if spt.core.Ok z then P.g z else 0
def _root_.Nat.Polygon.Spot.test : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0
variable (t : k₁.Term)
def _root_.Nat.Polygon.Spot.resolved z :=
  t.contract (spt.a z) (spt.b z) (spt.c z) <| spt.d z
abbrev _root_.Nat.Term.spotColor :=
  t.u.crossingLabel × t.v.crossingLabel
abbrev _root_.Nat.Term.Tuple :=
  t.spotColor × t.spotColor × t.spotColor × t.spotColor
def _root_.Nat.Polygon.Spot.aux :=
  (spt.q.a.atom t.spotColor).prod
    ((spt.q.b.atom t.spotColor).prod ((spt.q.c.atom t.spotColor).prod (spt.q.d.atom t.spotColor)))
abbrev _root_.Nat.Term.spotLinked (r : t.Tuple) :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧ r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2
def _root_.Nat.Polygon.Spot.weight z (r : t.Tuple) :=
  t.t₁ (spt.a z) r.1.1 r.1.2 * t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
      t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
    t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2
abbrev _root_.Nat.Polygon.Spot.AuxΩ :=
  P.Ω.prod <| spt.aux t
abbrev _root_.Nat.Polygon.Spot.New :=
  w₁.patchJoint s (spt.AuxΩ t)
variable (z₁ : (spt.New t).el)
def _root_.Nat.Polygon.Spot.fst : P.All.el :=
  (z₁.1, z₁.2.1)
def _root_.Nat.Polygon.Spot.snd : t.Tuple :=
  z₁.2.2
theorem _root_.Nat.Polygon.Spot.child {C} :
    k₁ ≤ w₁ →
      P.Small C →
        ∃ Q : N₁.Polygon ..,
          Q.Small (C + 4) ∧
            Q.energy + k₁ ≤ P.energy ∧
              ∀ x, Q.eval x = ∑ y, spt.kernel (x, y) * spt.resolved t (x, y) := by
  have auxLemma z : spt.resolved t z = ∑ r, if t.spotLinked r then spt.weight t z r else 0
  simp [Nat.Polygon.Spot.resolved, Nat.Term.contract, Fintype.sum_prod_type, ite_and,
      Nat.Polygon.Spot.weight]
  congr with i
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact rfl.sum_congr fun _ _ => Finset.sum_comm
  intro hk hP
  classical
  have up {i α} {f : P.All.el → α} : i.patchLocal f → Nat.patchLocal i (f <| spt.fst t ·) :=
    fun h S x y => h S spt.fst.infer2 spt.fst.infer2
  let := spt.snd t
  obtain ⟨ha, hb, hc, hd⟩ :
    spt.q.a.patchLocal (this · |>.1) ∧
      spt.q.b.patchLocal (fun z => (this z).2.1) ∧
        spt.q.c.patchLocal (fun z => (this z).2.2.1) ∧ spt.q.d.patchLocal fun z => (this z).2.2.2
  tauto
  let ⟨W₁, ok₁, c₁⟩ :=
    (⟨fun e =>
            let := spt.core.strand e
            .mk this.d _ _ (up this.la) <| up this.lb⟩ :
          Nat.Web.infer2).add
      (e := spt.q.e12) ⟨t.u, _, _, ha.post Prod.fst, hb.post Prod.fst⟩
  let ⟨W₂, ok₂, c₂⟩ := W₁.add (e := spt.q.e34) <| .mk t.u _ _ (hc.post Prod.fst) <| hd.post Prod.fst
  let ⟨W₃, ok₃, c₃⟩ := W₂.add (e := spt.q.e23) <| .mk t.v _ _ (hb.post Prod.snd) <| hc.post Prod.snd
  let ⟨W, ok₄, c₄⟩ := W₃.add (e := spt.q.e14) <| .mk t.v _ _ (ha.post Prod.snd) <| hd.post Prod.snd
  have ok z : W.Ok z ↔ spt.core.Ok (spt.fst t z) ∧ t.spotLinked (spt.snd t z) := by
    simp [ok₄, ok₃, ok₂, ok₁, and_assoc]; rfl
  have cost this :
    W.cost this = spt.core.cost this + (t.u * spt.q.horiz this + t.v * spt.q.vert this) := by
    simp [c₄, c₃, c₂, c₁, Nat.Quad.horiz, Nat.Quad.vert, mul_add, add_assoc]; rfl
  use
    .mk _ W (fun z => P.g (spt.fst t z) * spt.weight t (spt.fst t z) (this z)) fun S x y =>
      by
      rw [mul_mul_mul_comm]
      erw [P.sep S (spt.fst t x) (spt.fst t y)]
      simp only [Nat.Polygon.Spot.weight, up spt.la, up spt.lb, up spt.lc, up spt.ld, ha, hb, hc,
        hd]
      grind,
    .mk ?_ ?_ ?_, ?_, fun x => ?_
  change Fintype.card (P.Ω.el × t.Tuple) ≤ _
  rw [Fintype.card_prod]
  grw [hP.card]
  simp [← pow_add]
  gcongr
  linarith [t.width]
  intro z
  refine
    Trans.trans abs_mul.infer2
      (Trans.trans
        (mul_le_of_le_one_right abs_nonneg.infer1
          (by
            simp only [Nat.Polygon.Spot.weight, abs_mul]
            grw [t.bound₁, t.bound₂, t.bound₃, t.bound₄]
            rfl))
        (Trans.trans hP.weight.infer1 (pow_le_pow_right₀ one_le_two (by linarith))))
  intro i
  apply le_trans.infer1 <| hP.load i
  rw [cost, spt.cost]
  refine le_rfl.add_le_add <| le_trans ?_ t.width.mul_le_mul_right.infer1
  rw [add_mul]
  gcongr <;>
    grind [Nat.Quad.horiz, Nat.Quad.vert, Nat.Quad.cross, Nat.Edge.inc, Nat.Quad.e12,
      Nat.Quad.e34, Nat.Quad.e23, Nat.Quad.e14, Nat.Quad.e13, Nat.Quad.e24]
  change W.cost _ + k₁ ≤ P.web.cost _
  rw [cost, spt.cost, add_assoc]
  apply le_rfl.add_le_add
  have auxLemma e : Nat.Edge.potential e = (e.tgt - e.src) * (N₁ - (e.tgt - (e.src : ℤ)))
  rw [Nat.Edge.potential, Nat.cast_mul, Nat.cast_sub <| Trans.trans Nat.sub_le.infer2 e.lt.le,
    e.le.cast_sub]
  have := spt.q.bound
  have :
    spt.q.vert Nat.Edge.potential < spt.q.cross Nat.Edge.potential ∧
      spt.q.horiz Nat.Edge.potential < spt.q.cross Nat.Edge.potential
  simp [Int.ofNat_lt.symm, Nat.Quad.vert, Nat.Quad.horiz, Nat.Quad.cross, auxLemma, Nat.Quad.e23,
    Nat.Quad.e14, Nat.Quad.e13, Nat.Quad.e24, Nat.Quad.e12, Nat.Quad.e34]
  constructor <;>
    nlinarith [spt.q.ab, spt.q.cd,
      mul_pos (sub_pos.2 <| Int.ofNat_lt.2 spt.q.bc) <|
        show 0 < N₁ - (spt.q.d - (spt.q.a : ℤ)) by omega]
  nlinarith [t.width]
  change (∑ p : P.Ω.el × t.Tuple, if W.Ok _ then P.g _ * spt.weight .. else 0) = _
  rw [Fintype.sum_prod_type]
  congr with i
  erw [auxLemma, Finset.mul_sum]
  congr with i
  simp only [Nat.Polygon.Spot.kernel, ite_mul]
  simp [← ite_and]
  exact rfl.if_congr ok.infer1 rfl
def _root_.Nat.tendsto_div_const D (hD : 0 < D) :=
  Filter.tendsto_atTop.2 fun n =>
    Filter.eventually_ge_atTop.infer1.mono fun _ => hD.le_div_iff_mul_le.mpr
theorem _root_.LT.lt.eventually_exp b D :
    0 < D → ∀ᶠ w in Filter.atTop, S * w + b ≤ 2 ^ (w / D) := by
  intro
  let d := D * 2
  have hd : 0 < d := by omega
  filter_upwards [(d.tendsto_div_const hd).eventually Filter.eventually_ge_atTop.infer1] with w
    h
  let := w / d
  calc
    _ ≤ S * (d * (this + 1)) + b * (this + 1) :=
      add_le_add
        (Nat.mul_le_mul_left _
          (by
            rw [mul_comm, add_mul, one_mul]
            exact hd.lt_div_mul_add.le))
        (by grind)
    _ ≤ _ * 2 ^ this := by
      simpa only [mul_assoc.infer3.symm, add_mul.infer3.symm] using Nat.mul_le_mul
          (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [pow_add.infer3.symm]
      refine Nat.pow_le_pow_right Nat.zero_lt_two ?_
      have : this = w / D / 2 := Nat.div_div_eq_div_mul.infer3.symm
      omega
variable (cross : CrossingRule) (P)
def _root_.Nat.Polygon.Spans A d B :=
  ∃ (I : Type) (_ : Fintype I) (t : I → _),
    Fintype.card I ≤ 2 ^ d ∧
      (∀ i, Function.Thin (t i) (100 * w₁) <| List.ofFn id) ∧
        (∀ i x, |t i x| ≤ 2 ^ (B * w₁)) ∧
          ∀ f : _ → ℤ,
            (∀ x, |f x| ≤ 2 ^ (A * w₁)) → (∀ i, ∑ x, f x * t i x = 0) → ∑ x, f x * P.eval x = 0
include cross
theorem _root_.CrossingRule.straighten N C :
    ∃ B,
      ∀ A,
        ∀ᶠ w in Filter.atTop,
          ∀ s,
            0 < s →
              s ≤ N → ∀ P : Nat.Polygon N w s, P.Small C → P.Spans A (w / 2) B := by
  let J := N * N + 1
  have hJ : 0 < J := Nat.succ_pos.infer1
  have lo w (hw : J ≤ w) : w ≤ 2 * J * (w / J)
  rw [mul_assoc, mul_comm J]
  have : J ≤ w / J * J := Nat.le_mul_of_pos_left _ (hw.div_pos hJ)
  have := hJ.lt_div_mul_add (a := w)
  omega
  have dep depth :
    ∀ C A D,
      0 < D →
        ∀ᶠ w in Filter.atTop,
          ∀ s,
            0 < s →
              s ≤ N →
                ∀ P : Nat.Polygon N w s,
                  P.Small C →
                    P.energy < depth * (w / J) →
                      P.Spans A (w / D) (2 * (C + 4 * depth))
  induction depth
  simp
  rename_i ih
  intro C A D hD
  let localVal := 2 * N + C + A + C
  let R := localVal * (2 * J)
  filter_upwards [Nat.tendsto_div_const J hJ |>.eventually <| cross R (D * 2) (by omega),
    ih _ A (D * 2) (by omega), Filter.eventually_ge_atTop J, LT.lt.eventually_exp _ 2 D hD] with
    w hw child ge grows
  intro s hs hsN P hP hen
  let k := w / J
  by_cases plan : Function.Noncrossing fun a b => ∃ e, k ≤ P.web.d e ∧ e.src = a ∧ e.tgt = b
  rw [add_mul] at grows
  have := Nat.div_le_self w D
  refine
    ⟨Unit, inferInstance, fun _ => P.eval, by simpa using one_le_pow₀ one_le_two, fun _ => ?_,
      fun _ x => hP.sum_bound _ x |>.trans ?_, fun _ _ hz => hz ()⟩
  apply hs.thin_noncrossing plan hsN
  rintro _ _ ⟨e, _, rfl, rfl⟩
  exact e.lt
  intro a b hall
  have hk : N * N * k ≤ w :=
    Trans.trans (Nat.mul_le_mul_right k Nat.le_succ.infer1) Nat.mul_div_le.infer2
  classical
  let : Patch.Slice := fun i => a ≤ i ∧ i < b
  let good t z := P.web.Ok z ∧ P.web.tag this z = t
  let l := s.patchInterval a b
  have sp x y : l.patchSplice x y = (w.patchTerminal s).mix this x y
  funext i
  change (if _ then _ else _) = if this i.val then x i else y i
  simp [l, Patch.mem_interval, this]
  let piece := (P.part <| good ·)
  have sum : ∀ x, P.eval x = ∑ t, piece t x := fun x => by
    unfold piece Nat.Polygon.part
    rw [Finset.sum_comm]
    exact rfl.sum_congr fun y _ => by by_cases hy : P.web.Ok (x, y) <;> simp [good, hy]
  have rect :
    ∀ t x y, piece t (l.patchSplice x y) * piece t (l.patchSplice y x) = piece t x * piece t y
  intro t x y
  rw [sp, sp]
  let q := good t
  have h x y : q x → q y → q (P.All.mix this x y)
  intro hx hy
  constructor
  intro e
  rw [Patch.Space.Strand.Ok, P.web.strand e |>.la, P.web.strand e |>.lb, ← hx.1 e, ← hy.1 e]
  by_cases h : this e.src = this e.tgt
  simp_all
  have : (P.web.strand e).a x = (P.web.strand e).a y :=
    congrFun (hx.2.trans hy.2.symm) ⟨e, by simpa [Nat.Edge.cuts]⟩
  simp_all
  funext p
  rw [Nat.Web.tag, P.web.strand p |>.la]
  split <;>
    first
    | exact hx.2.congrFun p
    | exact hy.2.congrFun p
  have rect x y : q _ ∧ q _ ↔ q x ∧ q y :=
    ⟨fun ⟨a, b⟩ => by simpa [Patch.Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a),
      fun ⟨a, b⟩ => ⟨h _ _ a b, h _ _ b a⟩⟩
  let σ (p : P.Ω.el × P.Ω.el) := (P.Ω.mix this p.1 p.2, P.Ω.mix this p.2 p.1)
  unfold piece Nat.Polygon.part
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type'.infer1.symm,
    Fintype.sum_prod_type'.infer1.symm]
  apply
    Fintype.sum_equiv <|
      (by   rintro ⟨⟩
            simp [σ, Patch.Space.mix_mix] : Function.Involutive σ).toPerm σ
  intro p
  simp [← ite_and]
  exact if_congr rect.infer2.symm P.sep.infer3.symm rfl
  let p t := if h : ∃ x, piece t x ≠ 0 then h.choose else Inhabited.default
  let φ x t := piece t (l.patchSplice x (p t))
  let b' := 2 * C * w
  let d := 100 * w
  have hb x t : |φ x t| ≤ 2 ^ b' := hP.sum_bound (good t) _
  let m := 2 ^ (b' + d + 2)
  let f x t : m.ZMod := φ x t
  let ⟨ss, ⟨hs, hc, h⟩⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated (d := 2 ^ d) (s :=
      Finset.univ.image f) fun u _ hu =>
      by
      have h : 2 ^ u.card ≤ Fintype.card (P.web.Tag this → m.ZMod)
      rw [Finset.card_powerset.infer1.symm, Fintype.card_coe.infer1.symm]
      exact
        Fintype.card_le_of_injective _ fun t ss e =>
          Subtype.ext <|
            hu (Finset.mem_powerset.mp t.property) (Finset.mem_powerset.mp ss.property) e
      simp only [Fintype.card_fun, ZMod.card] at h
      rw [pow_mul.infer3.symm, pow_le_pow_iff_right₀ Nat.one_lt_two] at h
      apply h.trans
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      apply Nat.mul_le_mul_right _ grows |>.trans
      rw [pow_add.infer3.symm, ←
        Finset.sum_subtype (Finset.univ.filter (Nat.Edge.cuts this ·)) (by simp) P.web.d,
        Finset.sum_filter]
      apply Nat.pow_le_pow_right Nat.zero_lt_two
      refine
        (Nat.add_le_add_left
              (show
                _ ≤ P.web.cost (Nat.Edge.inc a) + P.web.cost (Nat.Edge.inc b) + N * N * k
                from ?_)
              _).trans
          ?_
      swap
      have := hP.load a
      have := hP.load b
      omega
      suffices ∀ e, _ ≤ P.web.d e * Nat.Edge.inc .. + P.web.d e * Nat.Edge.inc .. + k
        by
        apply (Finset.sum_le_sum fun e _ => this e).trans
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const]
        exact Nat.add_le_add_left (Patch.card_edge.mul_le_mul_right _) _
      intro e
      split
      rename_i hcut
      unfold this at hcut
      by_cases hd : k ≤ P.web.d e
      have := hall _ _ ⟨e, hd, rfl, rfl⟩
      have := e.le
      simp [Nat.Edge.cuts] at hcut
      grind [Nat.Edge.inc]
      omega
      exact Nat.zero_le.infer1
  choose rep _ e using fun i : ss => Finset.mem_image.mp <| hs i.property
  have hI : Fintype.card ss ≤ 2 ^ d := by simpa
  refine hI.spanned_of_small_family rep fun x => ?_
  let ⟨c, hsign, eq⟩ :=
    Finset.mem_addSpan.mp <| h <| Finset.mem_image_of_mem f <| Finset.mem_univ x
  have hsign' (i : ss) : |c i| ≤ 1 := by grind
  use (c ·), hsign'
  have ee : ∀ t, φ x t = ∑ i, φ (rep i) t * c i
  refine fun t => sub_eq_zero.mp ?_
  apply Int.eq_zero_of_abs_lt_dvd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd.infer2.symm]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
  change f .. = ∑ i, f (rep i) t * c i
  rw [eq.symm, ss.sum_attach.infer1.symm, Finset.sum_apply]
  apply rfl.sum_congr
  simp [e, mul_comm]
  refine
    Trans.trans abs_sub.infer2
      ((add_le_add hb.infer2
            (Trans.trans Finset.abs_sum_le_sum_abs.infer2
              (Finset.sum_le_card_nsmul _ _ (2 ^ b') fun i _ => ?_))).trans_lt
        ?_)
  simpa using (mul_le_of_le_one_right abs_nonneg.infer1 (hsign' i)).trans hb.infer2
  simp [m]
  norm_cast
  simp only [pow_add]
  nlinarith [Nat.two_pow_pos b', Nat.two_pow_pos d]
  intro z
  simp [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr with t
  by_cases hz : ∃ a, piece t a ≠ 0
  have factor y :
    piece t (l.patchSplice y z) * piece t (p t) = φ y t * piece t (l.patchSplice (p t) z)
  exact rect.infer3.symm ▸ by congr 2 <;> funext <;> simp +contextual [List.patchSplice]
  apply mul_right_cancel₀ (by grind : piece t (p t) ≠ 0)
  unfold l at factor
  simp only [factor, ee, Finset.sum_mul]
  congr with i
  rw [mul_right_comm, mul_right_comm.infer2 (piece t (p t)), factor]
  push Not at hz
  simp [hz]
  apply pow_le_pow_right₀.infer1 <| Nat.mul_le_mul_right w (by omega)
  decide
  obtain ⟨S⟩ : Nonempty <| P.Spot k
  unfold Function.Noncrossing at plan
  push Not at plan
  obtain ⟨_, _, _, _, ab, bc, cd, ⟨e, he, rfl, rfl⟩, ⟨p, hp, rfl, rfl⟩, _⟩ := plan
  have cut (W : Nat.Web N P.All) {e} :
    k ≤ W.d e →
      ∃ (a b : P.All.el → Nat.crossingLabel k) (V : Nat.Web ..),
        Nat.patchLocal e.src a ∧
          Nat.patchLocal e.tgt b ∧
            (∀ p ≠ e, V.d p = W.d p) ∧
              (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧ ∀ f, W.cost f = V.cost f + k * f e :=
                  fun hk => by
    let s := W.strand e
    change k ≤ s.d at hk
    let : Nat.crossingLabel s.d ≃ Nat.crossingLabel (s.d - k) × Nat.crossingLabel k
    apply Fintype.equivOfCardEq
    simp [← pow_add, hk]
    let ⟨V, he, rest⟩ :=
      W.change_strand <| .mk _ _ _ (s.la.post (this · |>.1)) <| s.lb.post (this · |>.1)
    refine
      ⟨_, _, V, s.la.post (this · |>.2), s.lb.post (this · |>.2), fun p hp =>
        congrArg Patch.Space.Strand.d <| rest p hp,
        V.change_effect (fun p hp => (rest p hp).symm) ?_ ?_⟩
    exact he ▸ (Nat.sub_add_cancel hk).symm
    exact he ▸ fun x => this.injective.eq_iff.symm.trans Prod.ext_iff
  let ⟨a, c, ⟨W, la, ⟨lc, ⟨dW, okW, costW⟩⟩⟩⟩ := cut P.web he
  let ⟨b, d, ⟨V, lb, ⟨ld, ⟨_, okV, costV⟩⟩⟩⟩ :=
    cut W (by rwa [dW p fun e => ab.ne <| congrArg _ e.symm] : k ≤ W.d p)
  refine
    .intro
      ⟨.mk _ _ _ _ ab bc cd p.lt, a, b, c, d, la, lb, lc, ld, V, fun z => ?_, fun f => ?_⟩
  rw [okW, okV, and_assoc, @and_comm <| b z = d z]
  change _ = _ + k * (f e + f p)
  grind
  let ⟨r, ⟨t, hr, test⟩⟩ := hw
  choose Q hQ drop eq using fun i => S.child (t i) Nat.div_le_self.infer2 hP
  rw [Nat.succ_mul] at hen
  choose I fin v hc ht hb htest using fun i =>
    child s hs hsN _ (hQ i) <| Nat.add_lt_add_iff_right.mp <| drop i |>.trans_lt hen
  refine ⟨Sigma I, inferInstance, _, ?_, fun p => ht p.1 p.2, ?_, ?_⟩
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum fun i _ => hc i).trans
  simp
  apply Nat.mul_le_mul_right _ hr |>.trans
  rw [pow_add.infer3.symm]
  have := Nat.div_le_div_right (Nat.div_le_self w J) (c := D * 2)
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  rw [← Nat.div_div_eq_div_mul w] at this ⊢
  omega
  grind
  intro f hf zero
  have ev x : P.eval x = ∑ y, S.kernel (x, y) * S.test (x, y)
  classical
  exact rfl.sum_congr fun _ => by
    simpa [Nat.Polygon.Spot.kernel, Nat.Polygon.Spot.test, ← ite_and] using
      rfl.if_congr (S.ok.infer1.trans and_comm) rfl
  simp_rw [ev]
  refine
    have h :=
      test (Nat.Bdy.infer2 × P.Ω.el) S.a S.b S.c S.d (fun z => f z.1 * S.kernel z) ?_
    ?_
  swap
  simp only [Fintype.sum_prod_type, mul_assoc, Finset.mul_sum.infer3.symm] at h
  exact h fun i => by simpa only [eq] using! htest i f hf (zero ⟨i, ·⟩)
  let := C * w
  refine (Finset.sum_le_sum (g := fun _ => 2 ^ (A * w) * 2 ^ this) fun z _ => ?_).trans ?_
  simp
  refine mul_le_mul hf.infer1 ?_ abs_nonneg.infer1 (by positivity)
  unfold Nat.Polygon.Spot.kernel
  split
  exact hP.weight.infer1
  simp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Patch.card_bdy, nsmul_eq_mul]
  norm_cast
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP.card))
  simp [← pow_add, this]
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  have := Nat.mul_le_mul_left localVal (lo _ ge)
  dsimp [R, localVal] at *
  nlinarith [hsN.mul_le_mul_right w]
  let «cap» := N * N * 32 * N * N
  refine ⟨2 * (C + 4 * («cap» * (2 * J) + 1)), fun A => ?_⟩
  filter_upwards [dep _ C A 2 Nat.zero_lt_two, Filter.eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  apply h s hs hsN P hP
  have := Nat.mul_le_mul_left «cap» (lo _ hw)
  have : P.web.cost Nat.Edge.potential ≤ N * N * (32 * w * (N * N))
  suffices ∀ e, P.web.d e * e.potential ≤ 32 * w * (N * N)
    by
    apply (Finset.sum_le_sum fun e _ => this e).trans
    simpa using Patch.card_edge.mul_le_mul_right.infer1
  intro e
  apply
    Nat.mul_le_mul _ (Nat.mul_le_mul (Trans.trans Nat.sub_le.infer2 e.lt.le) Nat.sub_le.infer2)
  apply le_trans _ (hP.load e.src)
  apply
    le_trans _
      (Finset.single_le_sum (by omega)
        (Finset.mem_univ e))
  simp [Nat.Edge.inc, mul_add]
  have : 0 < w / J := Nat.div_pos hw hJ
  dsimp [«cap», Nat.Polygon.energy] at *
  nlinarith
end
open Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Nat.patchHit (i : ℕ) p :=
  if i = p then 1 else 0
section
open ComplexConjugate Real Classical
def _root_.Real.patchPhase (t : ℝ) :=
  Complex.exp <| t * (2 * π * Complex.I)
def _root_.Nat.patchKer T t :=
  ‖∑ i ∈ range T, Real.patchPhase t ^ i‖ ^ 2
theorem _root_.CrossingImpliesPatch.assemblyStep : CrossingRule → Diagonal.PatchRule := by
  intro cross K
  obtain ⟨B, span⟩ := cross.straighten ..
  let := B + 2 * K + 1
  let M := this + 2
  refine .intro M ⟨by omega, fun L H _ _ => ?_⟩
  filter_upwards [span (8 * K + 2 * (L + H) + 3), Filter.eventually_ge_atTop 1,
    LT.lt.eventually_exp (L + H + M) 1 2 Nat.zero_lt_two,
    LT.lt.eventually_exp (2 * M) 2 1 Nat.zero_lt_one] with w straighten hw hsize grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK : s ≤ 4 * K
  have := hinj.card_le_card_of_injective _
  grind [Nat.card_prod, Nat.card_fin]
  obtain ⟨P, hp, pe⟩ :
    ∃ P : Nat.Polygon (4 * K) w s,
      P.Small K ∧ ∀ x, P.eval x = G.partition r leg x.patchEncode
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, r v |>.state)
  let pos v := Fintype.equivFin V v |>.val
  have posN v : pos v < 4 * K := Fintype.equivFin V v |>.isLt.trans_le
      <| Fintype.card_eq_nat_card ▸ by omega
  have place_inj : pos.onDart.Injective :=
    Fin.val_injective.comp (Fintype.equivFin V).injective |>.prodMap Function.injective_id
  let Ω := pos.spaceFamily (r · |>.state)
  let := w.patchJoint s Ω
  have local_state v : Nat.patchLocal _ fun z : this.el => z.2 v := fun _ _ _ => rfl
  let msg (d : Dart V) a : w.Msg := (⟨_, hr d.1 |>.fst a d.2⟩, ⟨_, hr d.1 |>.snd a d.2⟩)
  have hm d := (local_state d.1).post (msg d)
  have ht i : Nat.patchLocal i.val fun z : this.el => z.1 i := fun _ _ _ => rfl
  let W₀ : Nat.Web (4 * K) this :=
    ⟨fun _ => ⟨0, fun _ => Inhabited.default, fun _ => Inhabited.default,
      fun _ _ _ => (ite_self _).symm, fun _ _ _ => (ite_self _).symm⟩⟩
  have ok₀ x : W₀.Ok x := fun _ => rfl
  have cost₀ f : W₀.cost f = 0 := by simp [W₀, Nat.Web.cost, Nat.Web.d]
  let N := 4 * K
  have aux {I : Type} (W : Nat.Web N this) (s : Finset I) (f g : I → Dart ℕ) (hf : f.Injective)
    (hg : g.Injective) (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → this.el → w.Msg} (ha : ∀ i, Nat.patchLocal (f i).1 <| a i)
    (hb : ∀ i, Nat.patchLocal (g i).1 <| b i) :
    ∃ V : Nat.Web N this,
      (∀ z,
          V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, Nat.Msg.patchSend (a i z) = Nat.Msg.patchSend (b i z)) ∧
        ∀ p, V.cost (Nat.Edge.inc p) ≤ W.cost (Nat.Edge.inc p) + 16 * w
  have auxLemma {f : I → Dart ℕ} (hf : f.Injective) s p : ∑ i ∈ s, Nat.patchHit p (f i).1 ≤ 4
  unfold Nat.patchHit
  simpa using
    Fintype.card_le_of_injective.infer1
      (fun i j e =>
        Subtype.ext
          (hf
            (Prod.ext
              ((Finset.mem_filter.mp i.property).2.symm.trans (Finset.mem_filter.mp j.property).2)
              e)) :
        Function.Injective fun i : s.filter _ => f i |>.2)
  let := w + w
  suffices
    ∃ V : Nat.Web ..,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, Nat.Msg.patchSend _ = Nat.Msg.patchSend _) ∧
        ∀ p, V.cost _ = W.cost _ + this * ∑ i ∈ s, (Nat.patchHit .. + Nat.patchHit ..)
    by
    obtain ⟨V, ok, cost⟩ := this
    use V, ok
    intro p
    rw [cost, Finset.sum_add_distrib, show 16 * w = this * (4 + 4) by omega]
    gcongr
    exact auxLemma hf s p
    exact auxLemma hg s p
  induction s using Finset.induction_on
  exact ⟨W, by simp⟩
  simp
  rename_i i _ hi ih
  · let ⟨U, ok, cost⟩ := ih
    have aa := ha i |>.post (Patch.pack ..)
    have := hb i |>.post (Patch.pack ..)
    rcases le_total (f i).1 (g i).1 with h | h
    all_goals
      first
      | obtain ⟨D, q, c⟩ := U.add (e := .mk _ _ h (hgN i)) ⟨_, _, _, aa, this⟩
      | obtain ⟨D, q, c⟩ := U.add (e := .mk _ _ h (hfN i)) ⟨_, _, _, this, aa⟩
      refine ⟨D, fun z => by simp [q, ok, Patch.Space.Strand.Ok, Patch.send_inj.eq_iff, and_comm,
          and_left_comm, eq_comm], fun p => ?_⟩
      simp [c, cost, Finset.sum_insert hi, Nat.Edge.inc, Nat.patchHit]
      ring
  let ⟨W₁, ok₁, cost₁⟩ :=
    aux W₀ (Finset.univ.filter fun d => d ∉ Set.range leg) _ pos.onDart
      (place_inj.comp G.involutive.injective) place_inj (fun _ => posN.infer1)
          (fun _ => posN.infer1)
      (fun d => hm (G.flip d))
      fun d => hm d |>.post Prod.swap
  let ⟨W, ok, cost⟩ :=
    aux W₁ Finset.univ _ (·.val, 0) (place_inj.comp hinj)
      (fun _ _ e => Fin.ext <| congrArg Prod.fst e) (fun _ => posN.infer1) (·.isLt.trans_le <| hsK)
      (fun i => hm.infer1) ht
  have matched (x : Nat.Bdy ..) y : W.Ok (x, y) ↔ G.Matched leg x.patchEncode (r.messages y) := by
    simp [ok (x, y), ok₁ (x, y), ok₀ (x, y), -Prod.forall, -Set.mem_range]
    exact ⟨fun h => .mk h.1 h.2, fun h => .intro h.flip h.leg⟩
  let g (this : this.el) := ∏ v, (r v).wt (this.2 v)
  refine
    ⟨.mk Ω W g <| fun S this u => by
      rw [Finset.prod_mul_distrib.symm, Finset.prod_mul_distrib.symm]
      exact rfl.prod_congr fun v _ => by have := local_state v S; grind,
      .mk (Trans.trans (Fintype.card_eq_nat_card ▸ LocalRule.card_states hr)
          (Nat.pow_le_pow_right Nat.zero_lt_two
            (by simpa [mul_comm K] using hK.mul_le_mul_left.infer1)))
        (fun this => Trans.trans (LocalRule.abs_prod_wt hr this.2) (one_le_pow₀ one_le_two))
        (by grind),
      fun x => by
        change (∑ y, if W.Ok _ then g _ else 0) = _
        simp [matched]
        exact G.partition_eq.infer3.symm⟩
  obtain ⟨I, _, v, y, this, hc, ht, hv, hy, hz, dec⟩ :
    ∃ (I : Type) (_ : Fintype I) (v : I → Nat.Bdy .. → ℤ) (y z : w.Bdy s → ℤ),
      Fintype.card I ≤ 2 ^ (w / 2) ∧
        (∀ i, Function.Thin (v i) (100 * w) <| List.ofFn id) ∧
          (∀ i x, |v i x| ≤ 2 ^ ((L + H + M) * w)) ∧
            (∀ x, |y x| ≤ 2 ^ (M * w)) ∧
              (∀ x, |z x| ≤ 2 ^ (M * w)) ∧
                ∀ x, 2 ^ (L * w) * P.eval x = ∑ i, v i x + y x + 2 ^ ((L + H) * w) * z x
  obtain ⟨I, _, t, hc, ht, hb, test⟩ := straighten s hs hsK P hp
  have : (B + 2 * K + 1) * w + 2 ≤ M * w := by grind
  have pa x y : Real.patchPhase (x + y) = x.patchPhase * y.patchPhase := by simp
      [Real.patchPhase, add_mul, Complex.exp_add]
  have pn x (n : ℕ) : Real.patchPhase (n * x) = x.patchPhase ^ n := by simp
      [Real.patchPhase, Complex.exp_natCast_mul]
  have near (x : ℝ) : |x - round x| ≤ ‖x.patchPhase - 1‖
  rw [(by
      let := 2 * ↑π * Complex.I
      rw [show Complex.I * (2 * π * (x - round x) :) = x * this - round x * this
          by
          push_cast
          ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      rfl : Real.patchPhase x = Complex.exp (Complex.I * _)),
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  refine le_trans ?_ <| mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ?_) abs_nonneg.infer1
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  field_simp
  linarith [abs_nonneg <| x - round x]
  rw [abs_div, abs_mul, abs_of_pos (by positivity)]
  nlinarith [abs_sub_round x, Real.pi_pos]
  let localVal' := L + H
  let q := localVal' * w
  let m := (B + 2 * K + 1) * w
  let Q := 2 ^ q
  let T := 2 ^ ((8 * K + 2 * localVal' + 3) * w)
  have size x : ∑ i, |(t i x : ℝ)| ≤ 2 ^ m
  norm_cast
  apply (Finset.sum_le_sum fun i _ => hb.infer2).trans
  simp
  exact_mod_cast
    Trans.trans hc.mul_le_mul_right.infer1
      (by
        rw [pow_add.infer3.symm]
        apply Nat.pow_le_pow_right Nat.zero_lt_two
        grind)
  have target x : |(P.eval x : ℝ)| ≤ 2 ^ m := by
    exact_mod_cast Trans.trans (hp.sum_bound _ x) (pow_le_pow_right₀ one_le_two (by grind))
  have four : (4 : ℝ) = 2 ^ 2 := by norm_num
  let r := 2 ^ (L * w)
  have hr : r ≤ Q := Nat.pow_le_pow_right Nat.zero_lt_two (by grind)
  have : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have weight : 4 * Fintype.card (w.Bdy s) * (Q : ℝ) ^ 2 < T := by
    unfold T Q
    rw [Patch.card_bdy]
    push_cast
    rw [four, pow_mul.infer3.symm, pow_add.infer3.symm, pow_add.infer3.symm]
    exact pow_lt_pow_right₀ one_lt_two (by unfold q; nlinarith)
  have auxLemma (f : FnR I) : Real.patchPhase (∑ x, f x) = ∏ x, Real.patchPhase (f x)
  simp [Real.patchPhase, Complex.exp_sum, Finset.sum_mul]
  let F := w.Bdy s → Set.Icc (-(T : ℤ)) T
  let freq (p : I × F) := (∑ x, p.2 x * t p.1 x).natAbs
  obtain ⟨N, hN, hNp⟩ := Nat.exists_infinite_primes (univ.sup freq + 1)
  let L (c : I → N.Fin) x := r * P.eval x / Q - ∑ i, (c i : ℝ) / N * t i x
  have hp := hNp.pos
  have corr (f : w.Bdy s → ℤ) (hf : ∀ x, |f x| ≤ T) :
    0 ≤ ∑ c, (Real.patchPhase (∑ x, f x * L c x)).re := by
    let a i := ∑ x, f x * t i x
    let := ∑ x, f x * P.eval x
    have expand c : ∑ x, f x * L c x = r * this / Q + ∑ i, c i * (-(a i : ℝ) / N)
    simp [L, a, this, Finset.sum_div, mul_sum, neg_div, ← Finset.sum_neg_distrib, mul_sub,
      mul_div_assoc]
    rw [Finset.sum_comm ..]
    simp
    grind
    simp only [Complex.re_sum.infer2.symm, expand, pa, auxLemma, pn, ← mul_sum,
      ← Fintype.prod_sum fun i (j : Fin N) => Real.patchPhase (-a i / N) ^ j.val]
    by_cases h : ∀ i, a i = 0
    have : this = 0 := test f hf h
    simp [this, h, Real.patchPhase]
    norm_cast
    simp
    push Not at h
    let ⟨i, hi⟩ := h
    have ha : (a i).natAbs < N :=
      (Nat.lt_succ_of_le <|
            le_sup (f := freq) (mem_univ (i, (fun x => ⟨_, abs_le.mp <| hf x⟩ : F)))).trans_le
        hN
    rw [prod_eq_zero (mem_univ i) ?_]
    simp
    generalize a i = a at ha hi ⊢
    rw [Fin.sum_univ_eq_sum_range.infer1]
    convert
      (Complex.isPrimitiveRoot_exp_of_isCoprime (-a) N hp.ne' <|
            IsCoprime.neg_left <|
              Int.isCoprime_iff_gcd_eq_one.2 <|
                Nat.Coprime.symm <|
                  hNp.coprime_iff_not_dvd.2 <|
                    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 hi) ha).geom_sum_eq_zero
        hNp.one_lt using
      3
    simp [Real.patchPhase]
    ring_nf
  obtain ⟨c, hclose⟩ : ∃ c, ∀ x, ‖Real.patchPhase (L c x) - 1‖ ≤ (Q : ℝ)⁻¹ := by
    let X := w.Bdy s
    have auxLemma' T t : Nat.patchKer T t * ‖t.patchPhase - 1‖ ^ 2 ≤ 4
    rw [Nat.patchKer, mul_pow.infer3.symm, norm_mul.infer2.symm, geom_sum_mul]
    refine le_trans (pow_le_pow_left₀ norm_nonneg.infer1 norm_sub_le.infer2 _) ?_
    norm_num [norm_pow, Real.patchPhase, Complex.norm_exp]
    have auxLemma T t u :
      T.patchKer t * u.patchPhase.re =
        ∑ i ∈ T.range, ∑ j ∈ range T, (Real.patchPhase (u + (i - j) * t)).re
    have auxLemma x : Real.patchPhase (-x) = conj x.patchPhase := by simp
        [Real.patchPhase, ← Complex.exp_conj, map_ofNat]
    simp [Nat.patchKer, Complex.sq_norm, ← Complex.re_sum, sub_mul]
    simp only [sub_eq_add_neg, pa, auxLemma, pn, Finset.mul_sum.infer3.symm,
      Finset.sum_mul.infer3.symm, ← map_sum, Complex.mul_conj]
    simp [mul_comm]
    let p s c := ∏ x ∈ s, T.patchKer (L c x)
    let m s (f : FnZ X) := ∑ c, p s c * (Real.patchPhase (∑ x, f x * L c x)).re
    let ok s := ∀ f, (∀ x, |f x| ≤ (T : ℤ)) → (∀ x ∈ s, f x = 0) → 0 ≤ m s f
    have step s (hs : ok s) x (hx : x ∉ s) f (hf : ∀ x, |f x| ≤ (T : ℤ))
      (hz : ∀ y ∈ Insert.insert x s, f y = 0) : T * m s f ≤ m (Insert.insert x s) f
    let g (i j : ℕ) y := f y + if y = x then (i : ℤ) - j else 0
    rw [(by
        unfold m
        conv_rhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact rfl.sum_congr fun c _ => by
          unfold p
          rw [prod_insert hx, mul_comm (Nat.patchKer ..) _, mul_assoc, auxLemma]
          simp [X, mul_sum, g, add_mul, sum_add_distrib, ite_mul] :
        m (insert x s) f = ∑ i ∈ range T, ∑ j ∈ range T, m s (g i j)),
      ← nsmul_eq_mul, ← card_range T, ← sum_const, card_range]
    refine sum_le_sum fun i hi => ?_
    exact
      le_trans (by simp [g]) <|
        hi.single_le_sum <|
          fun j hj => hs _ (fun y => by grind) fun y hy => by grind
    have good s : ok s
    induction s using Finset.induction_on
    exact fun f hf _ => by simpa [m, p] using corr f hf
    rename_i x s hx ih
    intro f hf hz
    exact
      le_trans
          (mul_nonneg Nat.cast_nonneg.infer1 (ih f hf fun y hy => hz _ hy.mem_insert_of_mem)) <|
        step s ih x hx f hf hz
    have growth s x (hx : x ∉ s) : (T : ℝ) * (∑ c, p s c) ≤ ∑ c, p (insert x s) c := by
      simpa [m, Real.patchPhase] using
        step s (good s) x hx 0 (fun _ => abs_zero.trans_le (Int.natCast_nonneg T)) (by simp)
    have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) weight
    have pos s : 0 < ∑ c, p s c
    induction s using Finset.induction_on
    simp [p]; positivity
    rename_i x s hx ih
    exact Trans.trans (this.mul_pos ih) (growth s x hx)
    by_contra! bad
    have h c : p univ c ≤ 4 * (Q : ℝ) ^ 2 * ∑ x, p (univ.erase x) c
    let ⟨x, hx⟩ := bad c
    have pw x : 0 ≤ p (univ.erase x) c := prod_nonneg fun _ _ => sq_nonneg.infer1
    apply
      le_trans _ <|
        mul_le_mul_of_nonneg_left (single_le_sum (fun y _ => pw y) (mem_univ x)) <| (by positivity)
    exact
      (mul_prod_erase _ _) (mem_univ _) |>.symm.trans_le
        (mul_le_mul_of_nonneg_right
          (by
            have :=
              Trans.trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx.le 2)
                  (show 0 ≤ T.patchKer _ from sq_nonneg.infer1))
                (auxLemma' ..)
            rwa [inv_pow, mul_inv_le_iff₀ (by positivity)] at this)
          (pw x))
    have := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun c _ => h c) this.le
    rw [← mul_sum, sum_comm .., mul_left_comm, mul_sum (s := (univ : Finset X))] at this
    refine not_le.mpr (mul_lt_mul_of_pos_right weight (pos univ)) <| this.trans ?_
    apply
      (mul_le_mul_of_nonneg_left
          (sum_le_sum fun x _ => by simpa using growth _ x (Finset.notMem_erase x _)) <|
          (by positivity)).trans_eq
    simp [X]
    ring
  have hQ : 0 < (Q : ℝ) := by positivity
  let d i := (c i : ℝ) / N
  have sm x (f : FnR I) (h : ∀ i, 0 ≤ f i) (g : ∀ i, f i ≤ 1) : |∑ i, f i * t i x| ≤ 2 ^ m
  refine Trans.trans (abs_sum_le_sum_abs ..) (Trans.trans (sum_le_sum (fun i _ => ?_)) (size x))
  simpa only [abs_mul, abs_of_nonneg (h i)] using mul_le_of_le_one_left abs_nonneg.infer1 (g i)
  have hd i : 0 ≤ d i := by positivity
  have hu i : d i ≤ 1 := (div_le_one (Nat.cast_pos.mpr hp)).mpr (by simp)
  let b i := ⌊Q * d i⌋
  let z x := round (L c x)
  have hbi i : |b i| ≤ (Q : ℤ) := by
    rw [abs_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
    simpa [b] using Int.floor_le_floor (hQ.le.mul_le_of_le_one_right (hu i))
  have hz x : |(z x : ℝ)| ≤ 4 * 2 ^ m
  have : |L ..| ≤ 2 ^ m + 2 ^ m :=
    Trans.trans abs_sub.infer2
      (add_le_add
        (by
          rw [abs_div, hQ.abs_of_pos, hQ.div_le_iff₀, mul_comm (2 ^ m), abs_mul]
          gcongr
          all_goals simp_all)
        (sm x d hd hu))
  have := abs_sub_round (L c x)
  grind
  have hy x : |(r : ℝ) * P.eval x - ∑ i, (b i : ℝ) * t i x - Q * z x| ≤ 4 * 2 ^ m
  have h := mul_le_mul_of_nonneg_left ((near _).trans (hclose x)) hQ.le
  have := hQ.ne'
  rw [this.mul_inv_cancel₀] at h
  refine
    le_trans ?_ <|
      Trans.trans
        (h.add_le_add
          (sm x (fun i => Int.fract (Q * d i)) (by simp) fun _ => (Int.fract_lt_one _).le))
        (show 1 + 2 ^ m ≤ 4 * 2 ^ m by linarith)
  rw [← hQ.abs_of_pos, abs_mul.infer2.symm]
  refine le_trans (le_of_eq ?_) (abs_add_le ..)
  congr 1
  simp only [L, Int.fract, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, mul_sub,
    this.mul_div_cancel₀ _, hQ.abs_of_pos]
  ring
  let y x := r * P.eval x - ∑ i, b i * t i x - 2 ^ q * z x
  have : 4 * (2 : ℝ) ^ m ≤ 2 ^ (M * w) := by
    simpa only [four, ← pow_add] using pow_le_pow_right₀ one_le_two (by omega)
  refine
    ⟨I, inferInstance, fun i x => b i * t i x, y, z, hc,
      fun i => let ⟨a, D, hD, e⟩ := ht i; ⟨a, D, hD, fun x u => by
        simpa [Finset.mul_sum, mul_assoc] using congrArg (b i * ·) (e x u)⟩,
      fun i x => by
        rw [abs_mul, add_mul, pow_add]
        exact mul_le_mul (hbi i) (Trans.trans (hb ..) (pow_le_pow_right₀ one_le_two (by grind)))
          abs_nonneg.infer1 (by positivity),
      fun x => by exact_mod_cast Trans.trans (hy x) this,
      fun x => by exact_mod_cast Trans.trans (hz x) this, by grind⟩
  have thin (τ : Nat.Bdy w s → ℤ) : Function.Thin τ (2 * w * s) <| List.ofFn id := by
    refine
      hs.thin_noncrossing (chord := False) (fun _ _ _ _ _ _ _ => False.elim) le_rfl (by simp)
        fun _ => fun _ _ => ?_
    exact Patch.card_bdy.le.spanned_of_small_family id fun x => .intro (fun ξ₁ => if ξ₁
        = x then 1 else 0) ⟨by grind, by simp⟩
  let ⟨a, ⟨ha, ea, ey⟩⟩ := thin y |>.expand (-(L * w :)) _ hy
  let ⟨b, ⟨hb, eb, ez⟩⟩ := thin this |>.expand (H * w :) _ hz
  choose t tw te et using fun i => ht i |>.expand (-(L * w :)) _ <| hv i
  let J := I × Fin ((L + H + M) * w + 1) ⊕ Fin (M * w + 1) ⊕ Fin (M * w + 1)
  let u : J → Nat.Piece s := Sum.elim (fun i => t i.1 i.2) <| Sum.elim a b
  have hu j : (u j).Bounds K M L H w ∧ (u j).supported w
  · rcases j with ⟨i, d⟩ | j | l
    all_goals
      simp only [u, Sum.elim_inl, Sum.elim_inr]
      first
      | have := tw i d
      | have this := ha j
      | have this := hb l
      use (.mk ?_ ?_ (fun v => (this.1 v).mono (by nlinarith)) ?_), this.2
      all_goals
        first
        | grind
        | exact fun _ _ => fun v => (this.1 v).mono (by omega)
  let σ := Fintype.equivFin J |>.symm
  refine ⟨_, fun i => u <| σ i, ?_, fun i => hu _ |>.1, fun x => ?_⟩
  simp [J]
  rw [Nat.div_one, mul_assoc] at grow
  have := Nat.mul_le_mul hc hsize
  rw [pow_add.infer3.symm] at this
  calc
    _ ≤ 2 ^ w + 2 ^ w :=
      add_le_add (this.trans <| Nat.pow_le_pow_right Nat.zero_lt_two
        (two_mul (w / 2) ▸ Nat.mul_div_le w 2)) (by omega)
    _ = 2 ^ (w + 1) := by omega
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  by_cases hx : ∀ i, Nat.Fits w <| x i
  let : Nat.Bdy .. := fun i => (⟨_, hx i |>.1⟩, ⟨_, hx i |>.2⟩)
  change (G.partition r leg this.patchEncode : ℝ) = _
  rw [← pe]
  apply Eq.trans _ (σ.sum_comp fun i => u i |>.term this).symm
  simp only [J, u, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    ← et, ← ey, ← ez, Finset.mul_sum.infer3.symm, zpow_neg, zpow_natCast]
  have := congrArg (Int.cast : FnR ℤ) <| dec this
  rw [add_mul L, pow_add] at this
  push_cast at this
  field_simp
  linarith
  have : G.partition r leg x = 0
  refine finsum_eq_zero_of_forall_eq_zero fun a => ite_eq_right fun this => hx fun i => ?_
  rw [← this.leg]
  use hr _ |>.fst .., hr _ |>.snd ..
  simp [this, fun i => hu i |>.2 x hx]
