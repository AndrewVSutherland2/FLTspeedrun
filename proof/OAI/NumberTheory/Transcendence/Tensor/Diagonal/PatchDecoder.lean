module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

abbrev Signal := ℕ × ℕ

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

@[mk_iff legal] structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting  -/

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

theorem left_inj : Function.Injective (left (V := V) (W := W)) :=
  Sum.inl_injective.prodMap Function.injective_id

theorem right_inj : Function.Injective (right (V := V) (W := W)) :=
  Sum.inr_injective.prodMap Function.injective_id

structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) := l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))

theorem darts {P : Dart (V ⊕ W) → Prop} : (∀ d, P d) ↔ (∀ d, P (left d)) ∧ (∀ d, P (right d)) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h =>
    fun | (.inl v,i) => h.1 (v,i) | (.inr w,i) => h.2 (w,i)⟩

def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    rw [Function.Involutive, darts]
    constructor
    · intro d
      by_cases h : d = p <;> simp [h, swap, left, right, onDart,
        A.graph.involutive.eq_iff, J.first.stub p (by simp)]
    · intro d
      by_cases h : d = q <;> simp [h, swap, left, right, onDart,
        B.graph.involutive.eq_iff, J.second.stub q (by simp)]⟩

theorem flip_left (d : Dart V) :
    J.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
theorem flip_right (d : Dart W) :
    J.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem left_mem (d : Dart V) : left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart W) : right e ≠ left d := by simp [right,left,onDart]
  have hp := (List.nodup_cons.mp (List.nodup_middle.mp J.first.nodup)).1
  simp at hp
  simp [legs, left_inj.eq_iff, ne]
  constructor
  · intro h
    exact ⟨h.imp_right Or.inr, fun e => by subst d; exact h.elim hp.1 hp.2⟩
  · exact fun h => h.1.imp_right (fun e => e.resolve_left h.2)

theorem right_mem (d : Dart W) : right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart V) : left e ≠ right d := by simp [right,left,onDart]
  have hq := (List.nodup_cons.mp J.second.nodup).1
  simp [legs, right_inj.eq_iff, ne]
  exact ⟨fun h => ⟨Or.inr h, fun e => hq (e ▸ h)⟩, fun h => h.1.resolve_left h.2⟩

/-- Only the two grafted darts acquire a new matching condition.
The conditions in opposite directions coincide since `op` is involutive. -/
theorem matches_iff {α : Type} (m : Dart (V ⊕ W) → α) {op : α → α} (hi : Function.Involutive op) :
    (∀ d, d ∉ J.legs → m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d, d ∉ l ++ p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
      (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
      m (left p) = op (m (right q)) := by
  rw [darts]
  have hp : p ∈ l ++ p::r := by simp
  have hq : q ∈ q::t := by simp
  constructor
  · intro h
    refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
    · have e := h.1 d (fun hm => hd ((J.left_mem d).mp hm).1)
      rwa [J.flip_left, ite_eq_right (ne_of_mem_of_not_mem hp hd).symm] at e
    · have e := h.2 d (fun hm => hd ((J.right_mem d).mp hm).1)
      rwa [J.flip_right, ite_eq_right (ne_of_mem_of_not_mem hq hd).symm] at e
    · have e := h.2 q (by simp [J.right_mem])
      rwa [J.flip_right, ite_eq_left rfl] at e
  · intro h
    constructor
    · intro d hd
      rw [J.flip_left]
      split
      · subst d; rw [h.2.2, hi]
      · exact h.1 d (fun e => hd ((J.left_mem d).mpr ⟨e, by assumption⟩))
    · intro d hd
      rw [J.flip_right]
      split
      · subst d; exact h.2.2
      · exact h.2.1 d (fun e => hd ((J.right_mem d).mpr ⟨e, by assumption⟩))

theorem preconn : J.graft.graph.Preconn := by
  have h (x : V ⊕ W) : J.graft.graph.Reach (.inl p.1) x := by
    cases x with
    | inl v =>
      apply (J.first.preconn p.1 v).map
      intro d
      by_cases hd : d = p
      · subst d; rw [J.first.stub p (by simp)]
      simpa only [J.flip_left, ite_eq_right hd] using J.graft.graph.reach_flip (left d)
    | inr w =>
      have hp := J.graft.graph.reach_flip (left p)
      rw [J.flip_left, ite_eq_left rfl] at hp
      refine hp.trans ((J.second.preconn q.1 w).map Sum.inr fun d => ?_)
      by_cases hd : d = q
      · subst d; rw [J.second.stub q (by simp)]
      simpa only [J.flip_right, ite_eq_right hd] using J.graft.graph.reach_flip (right d)
  exact fun x y => (h x).symm.trans (h y)

private theorem area_subst (a b c : List Map.Plane) {x y : Map.Plane} (hx : x = -y)
    (hc : (y::c).sum = 0) : Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [List.sum_cons] at hc
  have e : c.sum = x := hx.symm ▸ eq_neg_of_add_eq_zero_right hc
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_cons, List.sum_append, e]
  rw [add_right_comm _ _ (Map.area c), add_assoc _ _ (Map.area c),
    add_comm _ (Map.area c), ← add_assoc (Map.area c)]

theorem disk [Finite V] [Finite W] : J.graft.graph.Disk J.legs := by
  intro u hu
  obtain ⟨hL,hR,h⟩ := (J.matches_iff u neg_neg).mp hu.neg
  have hL' : A.graph.Flow (l ++ p::r) (u ∘ left) := ⟨fun v => hu.sum (.inl v), hL⟩
  have hR' : B.graph.Flow (q::t) (u ∘ right) := ⟨fun w => hu.sum (.inr w), hR⟩
  have eq : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
    rfl
  rw [eq, J.first.disk _ hL', J.second.disk _ hR']
  simp only [List.map_append, List.map_cons, List.map_map, legs]
  exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub

theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    rw [darts]
    constructor
    · intro d hd
      have e := (J.left_mem d).mp hd
      rw [J.flip_left, ite_eq_right e.2, J.first.stub d e.1]
    · intro d hd
      have e := (J.right_mem d).mp hd
      rw [J.flip_right, ite_eq_right e.2, J.second.stub d e.1]
  disk := J.disk
  preconn := J.preconn
  nodup := by
    have h := (List.nodup_cons.mp (List.nodup_middle.mp J.first.nodup)).2
    rw [legs, List.append_assoc, (List.perm_append_comm_assoc ..).nodup_iff, ← List.map_append]
    refine ((List.nodup_cons.mp J.second.nodup).2.map right_inj).append (h.map left_inj) ?_
    intro d hr hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, _, e⟩ := List.mem_map.mp hl
    exact Sum.inl_ne_inr (congrArg Prod.fst e)

theorem small {w : ℕ} (ha : ∀ v, (A.rule v).Small w) (hb : ∀ v, (B.rule v).Small w) :
    ∀ v, (J.graft.rule v).Small w
  | .inl v => ha v
  | .inr v => hb v

def split : J.graft.States ≃ A.States × B.States := Equiv.sumPiEquivProdPi _

theorem msg_left (s) : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl

theorem msg_right (s) : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl

/-- Splitting a boundary consists of separating its three segments
and checking just the two signals at the graft. -/
private theorem legal_parts {x y a b : List Signal} (z c : List Signal)
    (u v : Signal) (P Q : Prop) (hx : a.length = x.length) (hy : b.length = y.length) :
    (P ∧ Q ∧ u = v.swap) ∧ a ++ b ++ c = x ++ y ++ z ↔
      (P ∧ a ++ u :: c = x ++ v.swap :: z) ∧ (Q ∧ v :: b = v :: y) := by
  rw [List.append_eq_append_iff_of_size_eq_left (by simp [hx,hy]),
    List.append_eq_append_iff_of_size_eq_left hx,
    List.append_eq_append_iff_of_size_eq_left hx]
  simp only [List.cons.injEq, true_and]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1.1, h.1.2.2, h.2.2⟩, h.1.2.1, h.2.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1, h.1.2.2.1⟩, ⟨h.1.2.1, h.2.2⟩, h.1.2.2.2⟩⟩

theorem legal_iff (s) {x y : List Signal} (hx : x.length = l.length)
    (hy : y.length = t.length) (z : List Signal) :
    J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) (J.split s).1
        (x ++ (B.msg (J.split s).2 q).swap :: z) ∧
      B.Legal (q::t) (J.split s).2 (B.msg (J.split s).2 q :: y) := by
  simp only [legal, J.matches_iff (J.graft.msg s) Prod.swap_swap]
  simp only [legs, List.map_append, List.map_cons, List.map_map, msg_left, msg_right]
  exact legal_parts _ _ _ _ _ _ (by simp [hx]) (by simp [hy])

theorem eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label) (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length) (z : List Signal) :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p::r) (x ++ (label i).swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum]
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb (J.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [hi, J.legal_iff s hx hy z, weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
    rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    rfl
  · intro j _ hj
    rw [ite_eq_right (show ¬ B.Legal (q::t) (J.split s).2 (label j :: y) from ?_), mul_zero]
    exact fun h => hj (inj ((List.cons.inj h.boundary).1.symm.trans hi.symm))

end Joint

/-! ## Becoming a piece  -/

variable (A : Network V)

theorem eval_ofFn {s : ℕ} (legs : Fin s → Dart V) (x) :
    A.eval (List.ofFn legs) (List.ofFn x) = A.graph.partition A.rule legs x := by
  classical
  refine finsum_congr fun u => ?_
  apply if_congr _ rfl rfl
  have eq : (List.ofFn legs).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (legs i) = x i := by
    simp_all [List.map_ofFn, List.ofFn_inj, funext_iff]
  exact ⟨fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mp h.boundary⟩,
    fun h => ⟨fun d hd => h.flip d (by simpa using hd), eq.mpr h.leg⟩⟩

theorem to_piece [Finite V] {s w : ℕ} {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  cases hl
  rw [← List.ofFn_get l] at h
  refine ⟨⟨V, hn, A.graph, A.rule, _, List.nodup_ofFn.mp h.nodup,
    fun i => h.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩), h.preconn, h.disk, z⟩,
    rfl, hw, fun x => ?_⟩
  exact (A.eval_ofFn _ _).symm.trans <| by rw [List.ofFn_get]

end Network

/-!
## Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

open Crossing

/-- Bounded signal. -/
abbrev Msg (w : ℕ) := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

theorem send_inj : Function.Injective (@send w) := by
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp [send, Fin.ext_iff]

theorem diag_inj : Function.Injective (@diag w) := fun _ _ e => Fin.ext (congrArg Prod.fst e)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

theorem Fits.mono {d} {x : Signal} (h : Fits d x) (hd : d ≤ w) : Fits w x :=
  let e := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  ⟨h.1.trans_le e, h.2.trans_le e⟩

theorem fits_diag (i : Label w) : Fits w (diag i) := ⟨i.isLt, i.isLt⟩
theorem fits_send (a : Msg w) : Fits w (send a) := ⟨a.1.isLt, a.2.isLt⟩

namespace Node

def port (p : Port) : Dart Unit := ((),p)

def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k

@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  simp only [legs, List.mem_take_iff_getElem, List.getElem_ofFn, port, Prod.mk.injEq,
    true_and, Fin.ext_iff, List.length_ofFn]
  simp

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

theorem good (k : ℕ) : (box f g).Good (legs k) where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl _ _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr (fun _ _ e => congrArg Prod.snd e :
    Function.Injective port)).sublist (List.take_sublist _ _)
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    have hz : ((List.ofFn port).drop k).map u = List.replicate (4-k) 0 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun _ hx => ?_⟩
      obtain ⟨_,h,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp h
      rw [List.getElem_ofFn]
      exact hu.zero _ (by simp) rfl
    change Map.area ((List.ofFn port).map u) = _
    rw [← List.take_append_drop k (List.ofFn port), List.map_append, hz, Map.area_append]
    simp [legs]

theorem small {b : ℕ} (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) (v) : ((box f g).rule v).Small b := by
  have fit (a : α) (p : Port) : Fits b ((f a)[p.val]?.getD (0,0)) := by
    by_cases h : p.val < (f a).length
    · rw [List.getElem?_eq_getElem h]; exact hf a _ (List.getElem_mem h)
    · rw [List.getElem?_eq_none (le_of_not_gt h)]
      exact ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩
  exact ⟨hc, fun a p => (fit a p).1, fun a p => (fit a p).2, hg⟩

theorem eval {k : ℕ} (hk : k ≤ 4) (hl : ∀ a, (f a).length = k) (hf : Function.Injective f) (a : α) :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map, hl (s ()), legs, List.length_take, List.length_ofFn, min_eq_left hk]
    · intro i h h'
      simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
      change (f (s ()))[i]?.getD _ = _
      rw [List.getElem?_eq_getElem h']
      rfl
  let s : A.States := fun _ => a
  have legally : A.Legal (legs k) s (f a) := by
    refine ⟨?_, eq s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have h : (f a).length ≤ p.val := by simpa [hl] using (show port p ∉ legs k from hp)
    change (f a)[p.val]?.getD (0,0) = ((f a)[p.val]?.getD (0,0)).swap
    simp [List.getElem?_eq_none h]
  change A.eval (legs k) (f a) = _
  rw [Network.eval, finsum_eq_single _ s]
  · rw [ite_eq_left legally, Network.weight, finprod_unique]
    rfl
  · intro t ht
    exact ite_eq_right (fun h => ht (funext fun | () => hf ((eq t).symm.trans h.boundary)))

end Node

variable {d : ℕ}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    (∀ a, ∀ d ∈ t, Fits w (A.msg a d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

namespace Decoder
open Node
open Network (left right)

private lemma diag_width : d ≤ 3*d + 2*w :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_right ..)

theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  have inj : Function.Injective f := by
    simp [Function.Injective, f, diag_inj.eq_iff, send_inj.eq_iff, Prod.ext_iff]
  refine ⟨Unit, inferInstance, box f (Function.uncurry g), port 0, [port 1],
    good _ _ 2, small _ _ ?_ ?_ (fun _ => hg _ _),
    (fun a => ⟨(a ()).2,rfl⟩), ?_, rfl, by simp, fun x i => ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [← two_mul, add_comm]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _
  · intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl
    · exact (fits_diag _).mono diag_width
    · exact (fits_send _).mono
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_left ..))
  · intro a d hd; rw [List.mem_singleton.mp hd]; exact fits_send (a ()).1
  · exact eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) inj (x k,i)

variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

/-- Open a decoder at its network, keeping the network bounds and evaluation separate. -/
private lemma with_network {P : Prop} (h : Decoder l L)
    (use : ∀ (V : Type) [Finite V] (A : Network V) (p : Dart V) (t : List (Dart V)),
      A.Good (p::t) →
      (∀ v, (A.rule v).Small (3*d + 2*w)) →
      (∀ a, A.msg a p ∈ Set.range (@diag d)) →
      (∀ a, ∀ i ∈ t, Fits w (A.msg a i)) →
      t.length = l.length →
      Nat.card V + 1 ≤ 2*l.length →
      (∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = L x i) → P) : P := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ba, ht, hn, he⟩ := h
  exact use V A p t ha sa ma ba ht hn he

theorem fork (hL : Decoder l L) (hR : Decoder r R) (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  refine with_network hL ?_
  intro V _ A p t ha sa ma ba lenL cardL evalL
  refine with_network hR ?_
  intro W _ B q u hb sb mb bb lenR cardR evalR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  have inj : Function.Injective f := by
    intro a b h
    have e := List.cons.inj h
    have e' := List.cons.inj e.2
    exact Prod.ext (diag_inj e.1)
      (Prod.ext (diag_inj e'.1) (diag_inj (List.cons.inj e'.2).1))
  -- Attach the right branch first so the second graft places the two
  -- input lists in left-to-right order.
  let C := box f (fun a => g a.2.1 a.2.2 a.1)
  let J : C.Joint B [port 0, port 1] (port 2) [] q u := ⟨good _ _ 3, hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left (port 0)] (left (port 1)) r' p t := ⟨J.good,ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ (fun _ => hg _ _ _)
    · rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [← two_mul, ← one_add_mul]
      exact Nat.le_add_right ..
    · intro a b hb
      have fits (i : Label d) := (fits_diag i).mono (diag_width (w := w))
      simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hb
      exact hb.elim (fun h => h.symm ▸ fits a.1)
        (fun h => h.elim (fun e => e.symm ▸ fits a.2.1) (fun e => e.symm ▸ fits a.2.2))
  have legsEq : I.legs = left (left (port 0)) :: (t.map right ++ r'.map left) := by
    simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, left (left (port 0)), t.map right ++ r'.map left,
    legsEq ▸ I.good, I.small (J.small sc sb) sa, ?_, ?_,
    by simp [r', lenL, lenR], ?_, ?_⟩
  · exact fun a => ⟨(a (.inl (.inl ()))).1,rfl⟩
  · intro a d hd
    simp only [r', List.append_nil, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · exact ba (I.split a).2 i hi
    · exact bb (J.split (I.split a).1).2 i hi
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_unique, List.length_append, mul_add,
      add_comm (1 + Nat.card W), ← add_assoc (Nat.card V), add_assoc (Nat.card V + 1)]
    exact Nat.add_le_add cardL cardR
  intro x k
  rw [← legsEq, List.map_append]
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl (by simp [lenL])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalL, diag_swap]
  congr 1
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil ([_,_] ++ _), J.eval_graft diag diag_inj mb rfl (by simp [lenR])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalR, diag_swap]
  congr 1
  exact eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) inj (k,i,j)

end Decoder

/-- All boundary values of a decoder are bounded, even when its internal width is larger. -/
def Piece.supported (t : Piece s) (w : ℕ) : Prop := ∀ x, (¬ ∀ i, Fits w (x i)) → t.eval x = 0

def Piece.small (t : Piece s) (w b : ℕ) : Prop := (∀ v, (t.rule v).Small b) ∧ t.supported w

theorem Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small w b) (hle : b ≤ c) :
    t.small w c := ⟨fun v => (h.1 v).mono hle,h.2⟩

namespace Decoder
open Node
variable {L : Bdy w s → Label d → ℤ}

theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ) (hg : ∀ i, |g i| ≤ 1) (z : ℤ) :
    ∃ t : Piece s, t.e = z ∧ t.small w (3*d + 2*w) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  refine with_network h ?_
  intro V _ A p t ha sa ma ba ht hn hL
  simp only [List.length_ofFn, List.map_ofFn, Function.comp_id] at ht hn hL
  let f (i : Label d) := [diag i]
  let C := box f g
  let J : C.Joint A [] (port 0) [] p t := ⟨good _ _ 1, ha⟩
  have sc : ∀ v, (C.rule v).Small (3*d + 2*w) := by
    refine small _ _ ?_ ?_ hg
    · simpa only [Nat.card_fin] using Nat.pow_le_pow_right (by decide) diag_width
    · intro i b hb
      simp [f] at hb; subst b
      exact (fits_diag _).mono diag_width
  have len : J.legs.length = s := by simp [Network.Joint.legs, ht]
  have size : Nat.card (Unit ⊕ V) ≤ 3*s := by
    rw [Nat.card_sum, Nat.card_unique, add_comm]
    exact hn.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good len (J.small sc sa) size z
  refine ⟨u,hu,⟨su, ?_⟩,fun x => ?_⟩
  · intro x hx
    rw [he, Network.eval]
    refine finsum_eq_zero_of_forall_eq_zero fun a => ite_eq_right fun h => hx fun i => ?_
    have hm : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [← h.boundary] at hm
    simp [Network.Joint.legs] at hm
    obtain ⟨p,q,hp,e⟩ := hm
    rw [← e]
    exact ba (J.split a).2 (p,q) hp
  rw [he, ← List.nil_append (List.ofFn _), ← List.append_nil ([] ++ _),
    J.eval_graft diag diag_inj ma rfl (by simp [ht])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL, diag_swap]
  congr 1
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl) (fun _ _ e => diag_inj (List.cons.inj e).1) i

end Decoder

/-! ## Cut compression  -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s := fun i => if i ∈ l then x i else y i

lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l ++ r) (splice l x y) z := by
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]

lemma splice_comm {l r : List (Fin s)} (h : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases hi : i ∈ l
  · simp [splice, hi, show i ∉ r from h hi]
  · simp [splice, hi]

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

theorem Thin.leaf (k : Fin s) (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h (fun _ => a)
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  simpa only [show splice [k] (fun _ => x k) z = splice [k] x z by
    funext i; by_cases hi : i = k <;> simp [splice, hi]] using he (x k) z

theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d (l ++ r)) : Thin τ d (l ++ r) := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h (splice l (a i) (b j))
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  have e : splice (l ++ r) x z = splice l x (splice r x z) := by
    rw [splice_append, show splice l x x = x by funext; simp [splice]]
  simp only [Finset.mul_sum]
  rw [e, eL]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [splice_comm hd, eR]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← splice_comm hd, splice_append, eg]
  simp only [Finset.sum_mul, mul_assoc]

/-- Signed binary digits. -/
theorem exists_digits (n : ℕ) (x : ℤ) (hx : |x| ≤ 2^n) :
    ∃ g : Fin (n+1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2^i.val * g i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x, fun _ => by simpa using hx, by simp⟩
  | succ n ih =>
    rw [pow_succ, abs_le] at hx
    have small : |x / 2| ≤ 2^n := by
      refine abs_le.mpr ⟨(Int.le_ediv_iff_mul_le (by decide)).mpr ?_, ?_⟩
      · rw [neg_mul]; exact hx.1
      · exact Int.ediv_le_of_le_mul (by decide) hx.2
    obtain ⟨g,hg,eq⟩ := ih (x/2) small
    refine ⟨Fin.cons (x % 2) g, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      refine ⟨?_, fun j => by simpa using hg j⟩
      rw [Fin.cons_zero, abs_of_nonneg (Int.emod_nonneg _ (by decide))]
      exact Int.le_of_lt_add_one (Int.emod_lt_of_pos _ (by decide))
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ,
        Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← eq]
      exact (Int.emod_add_mul_ediv x 2).symm

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

/-- A thin table of bit height n expands in n+1 small-width pieces. -/
theorem Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ) (n : ℕ) (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small w (3*d + 2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g digits using fun i => exists_digits n (τ (a i)) (hb _)
  choose t pieces using fun k =>
    hM.finish (fun i => g i k) (fun i => (digits i).1 k) (e + k.val)
  refine ⟨t, fun k => (pieces k).2.1, fun k => (pieces k).1, fun x => ?_⟩
  have eg (i) := (digits i).2
  have ht (k) := (pieces k).1
  have et (k) := (pieces k).2.2
  have decomp : τ x = ∑ k : Fin (n+1), 2^k.val * (t k).eval (encode x) := by
    have eq' := eq x x
    have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
      funext; simp [splice]
    simp only [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc]
  rw [decomp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]

theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy w s)
    (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ,
      (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    Spanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty (I ↪ Label d) := Function.Embedding.nonempty_of_card_le (by
    simpa [Label] using hI)
  refine ⟨Function.extend f a (fun _ => default), fun x => ?_⟩
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, fun j => ?_, fun z => ?_⟩
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.injective.extend_apply]; exact hc i
    · simp [Function.extend_apply' _ _ _ hj]
  · rw [ec]
    refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · simp [Function.extend_apply' c _ _ hj]
    · rw [f.injective.extend_apply, f.injective.extend_apply]

theorem card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
