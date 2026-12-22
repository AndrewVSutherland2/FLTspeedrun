-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
structure Network V where
  graph : Map V
  rule : V → LocalRule

abbrev Signal := ℕ × ℕ

namespace Network
variable {V W : Type}
abbrev States (A : Network V) := ∀ v, (A.rule v).state
abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule
def weight (A : Network V) (s : A.States)  := ∏ᶠ v, (A.rule v).wt (s v)
@[mk_iff legal] structure Legal (A : Network V) (l : List _) s
    x  where
  flip d (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) l x  :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0
structure Good (A : Network V) (l : List _)  where
  nodup : l.Nodup
  stub d (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting  -/

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr
theorem left_inj : Function.Injective <| left (V := V) (W := W) :=
  Sum.inl_injective.prodMap Function.injective_id
theorem right_inj : Function.Injective <| right (V := V) (W := W) :=
  Sum.inr_injective.prodMap Function.injective_id
structure Joint (A : Network V) (B : Network W) l
    p r q t  where
  first : A.Good <| l ++ p::r
  second : B.Good <| q::t

namespace Joint
open Classical
variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t)  := l.map left ++ t.map right ++ r.map left
def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left <| A.graph.flip (v,i)
  | (.inr w, i) => if (w,i) = q then left p else right <| B.graph.flip (w,i)

theorem darts {P : Dart (V ⊕ W) → Prop} : (∀ d, P d) ↔ (∀ d, P <| left d) ∧ ∀ d, P <| right d :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h =>
    fun | (.inl v,i) => h.1 (v,i) | (.inr w,i) => h.2 (w,i)⟩

def graft : Network <| V ⊕ W where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    rw [Function.Involutive, darts]
    constructor
    intro d
    by_cases h : d = p <;> simp [h, swap, left, right, onDart,
      A.graph.involutive.eq_iff, J.first.stub ..]
    intro d
    by_cases h : d = q <;> simp [h, swap, left, right, onDart,
      B.graph.involutive.eq_iff, J.second.stub ..]⟩

theorem flip_left d :
    J.graft.graph.flip (left d) = if d = p then right q else left <| A.graph.flip d := rfl
theorem flip_right d :
    J.graft.graph.flip (right d) = if d = q then left p else right <| B.graph.flip d := rfl
theorem left_mem d : left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart W) : right e ≠ left d
  simp 
  have hp := (List.nodup_cons.mp <| List.nodup_middle.mp J.first.nodup).1
  simp [legs, left_inj.eq_iff, ne]
  grind

theorem right_mem d : right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart V) : left e ≠ right d
  simp 
  have hq := (List.nodup_cons.mp J.second.nodup).1
  simp [legs, right_inj.eq_iff, ne]
  grind

/-- Only the two grafted darts acquire a new matching condition.
The conditions in opposite directions coincide since `op` is involutive. -/
theorem matches_iff {α : Type} (m : Dart _ → α) {op } (hi : Function.Involutive op) :
    (∀ d ∉ J.legs , m (J.graft.graph.flip d) = op (m d)) ↔
      (∀ d ∉ l ++ p::r , m (left <| A.graph.flip d) = op (m <| left d)) ∧
      (∀ d ∉ q::t , m (right <| B.graph.flip d) = op (m <| right d)) ∧
      m (left p) = op (m <| right q) := by
  rw [darts]
  simp only [J.left_mem, J.right_mem, J.flip_left, J.flip_right]
  have hop := hi <| m <| right q
  grind

theorem preconn : J.graft.graph.Preconn := by
  have h x : J.graft.graph.Reach (.inl p.1) x
  cases x with
  | inl v =>
    apply (J.first.preconn ..).map
    intro d
    by_cases hd : d = p
    subst d; rw [J.first.stub p <| by simp]
    simpa  [J.flip_left, ite_eq_right hd] using J.graft.graph.reach_flip <| left d
  | inr w =>
    have hp := J.graft.graph.reach_flip <| left p
    rw [J.flip_left, ite_eq_left rfl] at hp
    refine hp.trans <| (J.second.preconn ..).map Sum.inr fun d => ?_
    by_cases hd : d = q
    subst d; rw [J.second.stub q <| by simp]
    simpa  [J.flip_right, ite_eq_right hd] using J.graft.graph.reach_flip <| right d
  exact fun x y => (h x).symm.trans <| h y

theorem area_subst a b c {x y } (hx : x = -y)
    (hc : (y::c).sum = 0) : Map.area (a ++ x::b) + Map.area (y::c) = Map.area (a ++ c ++ b) := by
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_append, (hx.symm ▸ eq_neg_of_add_eq_zero_right hc :
      c.sum = x)]
  ac_rfl

theorem disk [Finite V] [Finite W] : J.graft.graph.Disk J.legs := by
  intro u hu
  obtain ⟨hL,hR,h⟩ := (J.matches_iff u neg_neg).mp hu.neg
  have hR' : B.graph.Flow _ <| u ∘ right := ⟨fun w => hu.sum _, hR⟩
  rw [(by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite W
    rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
    rfl : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right)), J.first.disk _
      ⟨fun v => hu.sum _, hL⟩, J.second.disk _ hR']
  simp only [List.map_append, List.map_cons, List.map_map, legs]
  exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub

theorem good [Finite V] [Finite W] : J.graft.Good J.legs where
  stub := by
    rw [darts]
    simp only [J.left_mem, J.right_mem, J.flip_left, J.flip_right]
    have hl := J.first.stub
    have hr := J.second.stub
    grind
  disk := J.disk
  preconn := J.preconn
  nodup := by
    rw [legs, List.append_assoc, (List.perm_append_comm_assoc ..).nodup_iff, ← List.map_append]
    apply ((List.nodup_cons.mp J.second.nodup).2.map right_inj).append <| (List.nodup_cons.mp <|
      List.nodup_middle.mp J.first.nodup).2.map left_inj
    simp [List.Disjoint, left, right, onDart]

theorem small {w } (ha : ∀ v, (A.rule v).Small w) (hb : ∀ v, (B.rule v).Small w) :
    ∀ v, (J.graft.rule v).Small w
  | .inl v => ha v
  | .inr v => hb v

def split : J.graft.States ≃ A.States × B.States := Equiv.sumPiEquivProdPi _
theorem msg_left s : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl
theorem msg_right s : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl
theorem legal_iff s {x y } (hx : x.length = l.length)
    (hy : y.length = t.length) z :
    J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) (J.split s).1
        (x ++ (B.msg (J.split s).2 q).swap :: z) ∧
      B.Legal (q::t) (J.split s).2 (B.msg (J.split s).2 q :: y) := by
  simp only [legal, J.matches_iff _ Prod.swap_swap]
  simp only [legs, List.map_append, List.map_cons, List.map_map, msg_left, msg_right]
  rw [List.append_eq_append_iff_of_size_eq_left <| by simp [hx,hy],
    List.append_eq_append_iff_of_size_eq_left <| by simp [hx],
    List.append_eq_append_iff_of_size_eq_left <| by simp [hx]]
  simp only [List.cons.injEq, true_and]
  tauto

theorem eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label) (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y } (hx : x.length = l.length) (hy : y.length = t.length) z :
    J.graft.eval J.legs (x ++ y ++ z) =
      ∑ i, A.eval (l ++ p::r) (x ++ (label i).swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb _
  rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  simp only [hi, J.legal_iff s hx hy z, weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rw [ite_mul, zero_mul, mul_ite, mul_zero,  ite_and]
  rfl
  intro j _ hj
  rw [ite_eq_right <| show ¬ B.Legal .. from ?_, mul_zero]
  exact fun h => hj <| inj <| (List.cons.inj h.boundary).1.symm.trans hi.symm
end Joint

/-! ## Becoming a piece  -/

variable (A : Network V)
theorem eval_ofFn {s } (legs : Fin s → Dart V) x :
    A.eval (List.ofFn legs) (List.ofFn x) = A.graph.partition A.rule legs x := by
  classical
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have eq : (List.ofFn legs).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (legs i) = x i
  simp_all [List.map_ofFn, List.ofFn_inj, funext_iff]
  use fun h => by
    constructor
    intro d hd
    apply h.flip d
    simpa using hd
    exact eq.mp h.boundary, fun h => by
    constructor
    intro d hd
    apply h.flip d
    simpa using hd
    exact eq.mpr h.leg

theorem to_piece [Finite V] {s w } {l} (h : A.Good l) (hl : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) z :
    ∃ t : Piece s, t.e = z ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  cases hl
  rw [← List.ofFn_get l] at h
  use .mk V hn A.graph A.rule _ (List.nodup_ofFn.mp h.nodup) (fun i => h.stub _ <| List.mem_ofFn.mpr
    ⟨i,rfl⟩) h.preconn h.disk z, rfl, hw
  intro 
  apply (A.eval_ofFn ..).symm.trans
  simp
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
abbrev Msg w := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy w s := Fin s → Msg w

variable {w s : ℕ}
def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s)  := send ∘ x
def diag (i : Label w) : Signal := (i,i)
theorem send_inj : Function.Injective <| @send w := by
  rintro ⟨⟩ ⟨⟩
  simp [send, Fin.ext_iff]

theorem diag_inj : Function.Injective <| @diag w := fun _ _ e => Fin.ext <| congrArg Prod.fst e
@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl
def Fits (w : ℕ) (x : Signal)  := x.1 < 2^w ∧ x.2 < 2^w
theorem Fits.mono {d} {x } (h : Fits d x) (hd : d ≤ w) : Fits w x :=
  let e := Nat.pow_le_pow_right (by decide) hd
  ⟨h.1.trans_le e, h.2.trans_le e⟩

theorem fits_diag (i : Label w) : Fits w <| diag i := .intro i.isLt i.isLt
theorem fits_send (a : Msg w) : Fits w <| send a := ⟨a.1.isLt, a.2.isLt⟩

namespace Node
def port (p : Port) : Dart Unit := ((),p)
def legs (k : ℕ)  := (List.ofFn port).take k
@[simp] theorem mem_legs {k } p : port p ∈ legs k ↔ p.val < k := by
  simp only [legs, List.mem_take_iff_getElem, List.getElem_ofFn, port, Prod.mk.injEq,
    true_and, Fin.ext_iff, List.length_ofFn]
  simp

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)
/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := .mk α (fun a p => (f a)[p.val]?.getD (0,0)) g

theorem good k : (box f g).Good <| legs k where
  preconn := by rintro ⟨⟩ ⟨⟩; exact Map.reach_refl ..
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd).sublist <| List.take_sublist ..
  disk := by
    intro u hu
    rw [Map.totalArea, finsum_unique]
    change Map.area ((List.ofFn port).map u) = _
    rw [← List.take_append_drop k <| List.ofFn port, List.map_append, (by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun _ hx => ?_⟩
      obtain ⟨_,h,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp h
      rw [List.getElem_ofFn]
      apply hu.zero _ _ rfl
      simp : ((List.ofFn port).drop k).map u = List.replicate (4-k) 0), Map.area_append]
    simp [legs]

theorem small {b } (hc : Nat.card α ≤ 2^b) (hf : ∀ a, ∀ x ∈ f a, Fits b x)
    (hg : ∀ a, |g a| ≤ 1) v : ((box f g).rule v).Small b := by
  have fit a (p : Port) : Fits b <| (f a)[p.val]?.getD (0,0)
  by_cases h : p.val < (f a).length
  exact List.getElem?_eq_getElem h ▸ hf a _ (List.getElem_mem h)
  rw [List.getElem?_eq_none <| by omega]
  use Nat.two_pow_pos b, Nat.two_pow_pos b
  use hc, fun a p => (fit ..).1, fun a p => (fit ..).2, hg

theorem eval {k } (hk : k ≤ 4) (hl : ∀ a, (f a).length = k) (hf : Function.Injective f) a :
    (box f g).eval (legs k) (f a) = g a := by
  let A := box f g
  have eq s : (legs k).map (A.msg s) = f (s ())
  apply List.ext_getElem
  rw [List.length_map, hl <| s _, legs, List.length_take, List.length_ofFn, min_eq_left hk]
  intro i h h'
  simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
  change (f _)[i]?.getD _ = _
  grind
  let s : A.States := fun _ => a
  rw [Network.eval, finsum_eq_single .., ite_eq_left <| by
  refine ⟨?_, eq s⟩
  rintro ⟨⟨⟩,p⟩ hp
  change (f a)[p.val]?.getD _ = ((f a)[p.val]?.getD _).swap
  simp [List.getElem?_eq_none (by simpa [hl] using show port p ∉ legs k from hp : (f a).length ≤
    p.val)], Network.weight, finprod_unique]
  rfl
  intro t ht
  exact ite_eq_right fun h => ht <| funext fun | () => hf <| (eq t).symm.trans h.boundary
end Node

variable {d : ℕ}
/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List <| Fin s) (M : Bdy w s → Label d → ℤ)  :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List _),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small <| 3*d + 2*w) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    (∀ a, ∀ d ∈ t, Fits w <| A.msg a d) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

namespace Decoder
open Node
open Network (left right)
theorem leaf (k : Fin s) (g : Msg w → Label d → ℤ) (hg : ∀ a i, |g a i| ≤ 1) :
    Decoder [k] fun x i => g (x k) i := by
  let f (p : Msg w × Label d) := [diag p.2, send p.1]
  refine ⟨Unit, inferInstance, box f <| Function.uncurry g, _, _,
    good _ _ 2, small _ _ ?_ ?_ fun _ => hg ..,
    fun a => by
    use (a ()).2
    rfl, ?_, rfl, by simp, fun x i => ?_⟩
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right
  decide
  omega
  intro a b hb
  simp [f] at hb
  rcases hb with rfl|rfl
  apply (fits_diag _).mono
  omega
  apply (fits_send _).mono
  omega
  intro a d hd; exact List.mem_singleton.mp hd ▸ fits_send _
  apply eval _ _ (by decide : 2 ≤ 4) (fun _ => rfl) _ (x k,i)
  simp [Function.Injective, f, diag_inj.eq_iff, send_inj.eq_iff, Prod.ext_iff]

variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}
theorem fork (hL : Decoder l L) (hR : Decoder r R) (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l ++ r) fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ba, ht, hn, hL⟩ := hL
  obtain ⟨W, _, B, q, u, hb, sb, mb, bb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]
  let C := box f fun a => g a.2.1 a.2.2 a.1
  let J : C.Joint B [port 0, port 1] .. := ⟨good _ _ 3, hb⟩
  let r' := u.map (right (V := Unit)) ++ []
  let I : J.graft.Joint A [left _] _ r' .. := .mk J.good ha
  have legsEq : I.legs = left (left <| port 0) :: (t.map right ++ r'.map left)
  simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, _, _,
    legsEq ▸ I.good, I.small (J.small (by
    apply small _ _ _ _ fun _ => hg ..
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right
    decide
    omega
    intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl|rfl <;> exact (fits_diag _).mono <| by omega) sb) sa, ?_, ?_, by simp
      [r',ht,hu], ?_, ?_⟩
  intro a
  use (a <| .inl <| .inl ()).1
  rfl
  intro a d hd
  simp only [r', List.append_nil, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ba (I.split a).2 i hi
  exact bb (J.split (I.split a).1).2 i hi
  simp 
  omega
  intro x k
  simp
  change I.graft.eval I.legs ([diag k] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl <| by simp [ht]]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL]
  congr 
  change J.graft.eval J.legs ([diag k, diag i] ++ r.map _) = _
  rw [← List.append_nil <| [_,_] ++ _, J.eval_graft diag diag_inj mb rfl <| by simp [hu]]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR]
  congr 
  apply eval _ _ (by decide : 3 ≤ 4) (fun _ => rfl) _ (k,i,j)
  simp [Function.Injective, f, diag_inj.eq_iff, Prod.ext_iff]
end Decoder

/-- All boundary values of a decoder are bounded, even when its internal width is larger. -/
def Piece.supported (t : Piece s) (w : ℕ)  := ∀ x, (¬ ∀ i, Fits w <| x i) → t.eval x = 0
def Piece.small (t : Piece s) (w b : ℕ)  := (∀ v, (t.rule v).Small b) ∧ t.supported w
theorem Piece.small.mono {t : Piece s} {b c } (h : t.small w b) (hle : b ≤ c) :
    t.small w c := ⟨fun v => (h.1 v).mono hle,h.2⟩

namespace Decoder
open Node
variable {L : Bdy w s → Label d → ℤ}
theorem finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ) (hg : ∀ i, |g i| ≤ 1) z :
    ∃ t : Piece s, t.e = z ∧ t.small w (3*d + 2*w) ∧
      ∀ x , t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V, _, A, p, t, ha, sa, ma, ba, ht, hn, hL⟩ := h
  simp at  hn hL
  let f (i : Label d) := [diag i]
  let J : (box f g).Joint A [] .. := ⟨good _ _ 1, ha⟩
  obtain ⟨u, hu, su, he⟩ := J.graft.to_piece J.good (by simp [Network.Joint.legs, ht]) (J.small (by
    apply small _ _ _ _ hg
    simpa   using Nat.pow_le_pow_right (by decide) <| by omega
    intro i b hb
    simp [f] at hb; subst b
    apply (fits_diag _).mono
    omega) sa) (by simp ; omega : Nat.card _ ≤ 3*s) z
  refine ⟨u,hu,⟨su, ?_⟩,fun x => ?_⟩
  intro x hx
  rw [he]
  refine finsum_eq_zero_of_forall_eq_zero fun a => ite_eq_right fun h => hx fun i => ?_
  have hm : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [← h.boundary] at hm
  simp [Network.Joint.legs] at hm
  obtain ⟨p,q,hp,e⟩ := hm
  exact e ▸ ba (J.split a).2 _ hp
  rw [he, ← List.nil_append <| List.ofFn _, ← List.append_nil <| [] ++ _,
    J.eval_graft diag diag_inj ma rfl <| by simp [ht]]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL]
  congr 
  exact eval _ _ (by decide : 1 ≤ 4) (fun _ => rfl) (fun _ _ e => diag_inj (List.cons.inj e).1) i
end Decoder

/-! ## Cut compression  -/

def splice (l : List <| Fin s) (x y : Bdy w s) : Bdy w s := fun i => if i ∈ l then x i else y i
lemma splice_append l r (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l ++ r) (splice l x y) z := by
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]

lemma splice_comm {l r } (h : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  grind [splice,List.Disjoint]

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) l  :=
  ∃ rep : Label d → Bdy .., ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) l  :=
  ∃ (rep : Label d → Bdy ..) (M : Bdy .. → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}
theorem Thin.leaf k (h : Spanned τ d [k]) : Thin τ d [k] := by
  obtain ⟨rep,h⟩ := h
  choose g hg he using fun a => h fun _ => a
  refine ⟨rep, _, Decoder.leaf k g hg, fun x z => ?_⟩
  simpa  [show splice [k] (fun _ => x k) z = splice [k] x z by
    grind [splice]] using he (x k) z

theorem Thin.fork {l r} (hL : Thin τ d l) (hR : Thin τ d r)
    (hd : l.Disjoint r) (h : Spanned τ d <| l ++ r) : Thin τ d <| l ++ r := by
  obtain ⟨a,L,dL,eL⟩ := hL
  obtain ⟨b,R,dR,eR⟩ := hR
  obtain ⟨rep,h⟩ := h
  choose g hg eg using fun i j => h <| splice l (a i) _
  refine ⟨rep, _, dL.fork dR g hg, fun x z => ?_⟩
  simp only [Finset.mul_sum]
  rw [(by
    rw [splice_append, show splice l x x = x by funext; simp [splice]] : splice _ x z = splice l x
      _), eL]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [splice_comm hd, eR]
  simp  [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← splice_comm hd, splice_append, eg]
  simp  [Finset.sum_mul, mul_assoc]

/-- Signed binary digits. -/
theorem exists_digits n x (hx : |x| ≤ 2^n) :
    ∃ g : Fin (n+1) → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, 2^i.val * g i := by
  induction n generalizing x with
  | zero => use fun _ => x
            constructor
            simpa 
            simp
  | succ n ih =>
    rw [abs_le] at hx
    obtain ⟨g,hg,eq⟩ := ih (x/2) <| by rw [abs_le]; omega
    use Fin.cons (x % 2) g
    constructor
    rw [Fin.forall_fin_succ]
    constructor
    rw [Fin.cons_zero, abs_le]; omega
    intro j
    simpa using hg j
    rw [Fin.sum_univ_succ]
    simp  [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ,
      Fin.cons_succ, pow_succ', mul_assoc, ← Finset.mul_sum,  eq]
    omega

def Piece.term (t : Piece s) (x : Bdy w s)  := 2^t.e * (t.eval <| encode x : ℝ)

/-- A thin table of bit height n expands in n+1 small-width pieces. -/
theorem Thin.expand (h : Thin τ d <| List.ofFn id) e n (hb : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small w <| 3*d + 2*w) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, 2^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => exists_digits n (τ <| a i) <| hb _
  choose t ht st et using fun k =>
    hM.finish _ (fun i => hg i k) _
  use t, st, ht
  intro x
  rw [(by
    have eq' := eq x x
    have sp y : splice (List.ofFn id) y x = y
    funext; simp [splice]
    simp  [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc] : τ x = ∑ k , 2^k.val * (t k).eval (encode x))]
  simp  [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ _, zpow_natCast, mul_assoc]

theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy ..)
    (hI : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ,
      (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (a i) z) * c i) :
    Spanned τ d l := by
  classical
  obtain ⟨f⟩ : Nonempty <| I ↪ Label d := Function.Embedding.nonempty_of_card_le <| by
    simpa  
  use Function.extend f a fun _ => default
  intro x
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, fun j => ?_, fun z => ?_⟩
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  rw [f.injective.extend_apply]; exact hc i
  simp [Function.extend_apply' _ _ _ hj]
  rw [ec]
  refine Fintype.sum_of_injective f f.injective _ _ (fun j hj => ?_) fun i => ?_
  simp [Function.extend_apply' c _ _ hj]
  rw [f.injective.extend_apply, f.injective.extend_apply]

theorem card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
