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
structure Network «V» where
  graph : Map «V»
  rule : «V» → LocalRule

abbrev Signal := ℕ × ℕ

namespace Network
variable {«V» «W»}
section
variable (A : Network «V»)
abbrev States := Q v A.rule v |>.state
abbrev msg : A.States → Dart «V» → Signal := LocalRule.messages A.rule
def weight (s : A.States)  := ∏ᶠ v, V A.rule v wt F s v
@[mk_iff legal] structure Legal (A : Network «V») (l : List _) s
    x  where
  flip d : d ∉ l → A.msg s F A.graph.flip d = X A.msg s d swap
  boundary : l.map F A.msg s = x

open Classical in
def eval l x  :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0
end
structure Good (A : Network «V») (l : List _)  where
  nodup : l.Nodup
  stub d : d ∈ l → A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting  -/

abbrev left : Dart «V» → Dart («V» ⊕ «W») := onDart Sum.inl
abbrev right : Dart «W» → Dart («V» ⊕ «W») := onDart Sum.inr
theorem left_inj : Function.Injective <| left («V» := «V») («W» := «W») :=
  Sum.inl_injective.prodMap Function.injective_id
theorem right_inj : Function.Injective <| right («V» := «V») («W» := «W») :=
  Sum.inr_injective.prodMap Function.injective_id
structure Joint (A : Network «V») («B» : Network «W») l
    p r q t  where
  first : A.Good <| l ++ p::r
  second : B.Good <| q::t

namespace Joint
open Classical
variable {A : Network «V»} {«B» : Network «W»} {l r p}
  {q t} («J» : Joint A «B» l p r q t)

def legs (_ : Joint A «B» l p r q t)  := l.map left ++ t.map right ++ r.map left
def swap (_ : Joint A «B» l p r q t) : Dart («V» ⊕ «W») → Dart («V» ⊕ «W»)
  | (.inl v, i) => if (v,i) = p then right q else left <| A.graph.flip (v,i)
  | (.inr «w», i) => if («w»,i) = q then left p else right <| B.graph.flip («w»,i)

theorem darts {«P»: Dart («V» ⊕ «W») → Prop}: (Q d «P» d) ↔ (Q d «P» <| left d) ∧ Q d «P»
    <| right d :=
  ⟨ν h ⟨k h _, k h _⟩, ν h fun | (.inl v,i) => h.1 (v,i) | (.inr «w»,i) => h.2 («w»,i)⟩

def graft : Network <| «V» ⊕ «W» where
  rule := Sum.elim A.rule B.rule
  graph := mk J.swap by
    rw [Function.Involutive, darts]
    constructor
    intro d
    by_cases h : d = p <;> simp [h, swap, left, right, onDart,
      A.graph.involutive.eq_iff, J.first.stub ..]
    intro d
    by_cases h : d = q <;> simp [h, swap, left, right, onDart,
      B.graph.involutive.eq_iff, J.second.stub ..]

theorem flip_left d :
    J.graft.graph.flip F left d = if d = p then right q else left <| A.graph.flip d := rfl
theorem flip_right d :
    J.graft.graph.flip F right d = if d = q then left p else right <| B.graph.flip d := rfl
theorem left_mem d : left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have ne (e : Dart «W») : right e ≠ left d
  simp
  have hp := (List.nodup_cons.mp <| List.nodup_middle.mp J.first.nodup).1
  simp [legs, left_inj.eq_iff, ne]
  grind

theorem right_mem d : right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have ne (e : Dart «V») : left e ≠ right d
  simp
  have hq := List.nodup_cons.mp J.second.nodup |>.1
  simp [legs, right_inj.eq_iff, ne]
  grind

/-- Only the two grafted darts acquire a new matching condition.
The conditions in opposite directions coincide since `op` is involutive. -/
theorem matches_iff {α : Type} (m : Dart _ → α) {op } (hi : Function.Involutive op) :
    (∀ d ∉ J.legs , m F J.graft.graph.flip d = op F m d) ↔
      (∀ d ∉ l ++ p::r , m w left A.graph.flip d = op w m left d) ∧
      (∀ d ∉ q::t , m w right B.graph.flip d = op w m right d) ∧
      m F left p = op w m right q := by
  rw [darts]
  simp only [J.left_mem, J.right_mem, J.flip_left, J.flip_right]
  have hop := hi <| m <| right q
  grind

theorem area_subst a b c {x y } : x = -y → (y::c).sum = 0 → Map.area (a ++ x::b) + Map.area
    (y::c) = Map.area (a ++ c ++ b) :=
  by
  intro hx hc
  rw [Map.area_cons_closed _ _ hc, Map.area_append, Map.area_cons, List.append_assoc,
    Map.area_append, Map.area_append, List.sum_append, (hx.symm ▸ eq_neg_of_add_eq_zero_right hc :
      c.sum = x)]
  ac_rfl

theorem good [Finite «V»] [Finite «W»] : J.graft.Good J.legs where
  stub := by
    rw [darts]
    simp only [J.left_mem, J.right_mem, J.flip_left, J.flip_right]
    have hl := J.first.stub
    have hr := J.second.stub
    grind
  disk := by
    intro «u» hu
    obtain ⟨hL,hR,h⟩ := J.matches_iff «u» neg_neg |>.mp hu.neg
    have hR' : B.graph.Flow _ <| «u» ∘ right := ⟨ν «w» hu.sum _, hR⟩
    rw [(by
      let := Fintype.ofFinite «V»
      let := Fintype.ofFinite «W»
      rw [Map.totalArea_eq, Map.totalArea_eq, Map.totalArea_eq, Fintype.sum_sum_type]
      rfl: Map.totalArea «u» = Map.totalArea («u» ∘ left) + Map.totalArea
          («u» ∘ right)),J.first.disk _
        ⟨ν v hu.sum _, hL⟩, J.second.disk _ hR']
    simp only [List.map_append, List.map_cons, List.map_map, legs]
    exact area_subst _ _ _ h <| hR'.boundary_sum J.second.nodup J.second.stub
  preconn := by
    have h x : J.graft.graph.Reach F .inl p.1 x
    cases x with
    | inl v =>
      apply J.first.preconn .. |>.map
      intro d
      by_cases hd : d = p
      subst d; rw [J.first.stub p <| by simp]
      simpa  [J.flip_left, ite_eq_right hd] using J.graft.graph.reach_flip <| left d
    | inr «w» =>
      have hp := J.graft.graph.reach_flip <| left p
      rw [J.flip_left, ite_eq_left rfl] at hp
      refine hp.trans <| J.second.preconn .. |>.map Sum.inr ν d J
      by_cases hd : d = q
      subst d; rw [J.second.stub q <| by simp]
      simpa  [J.flip_right, ite_eq_right hd] using J.graft.graph.reach_flip <| right d
    exact μ x y h x |>.symm.trans <| h y
  nodup := by
    rw [legs, List.append_assoc, List.perm_append_comm_assoc .. |>.nodup_iff, ← List.map_append]
    apply (List.nodup_cons.mp J.second.nodup).2.map right_inj |>.append <| (List.nodup_cons.mp <|
      List.nodup_middle.mp J.first.nodup).2.map left_inj
    simp [List.Disjoint, left, right, onDart]

theorem small {«w» } (ha : Q v A.rule v |>.Small «w») (hb : Q v B.rule v |>.Small «w») :
    Q v J.graft.rule v |>.Small «w»
  | .inl v => ha v
  | .inr v => hb v

def split : J.graft.States ≃ A.States × B.States := Equiv.sumPiEquivProdPi _
theorem msg_left s : J.graft.msg s ∘ left = A.msg (J.split s).1 := rfl
theorem msg_right s : J.graft.msg s ∘ right = B.msg (J.split s).2 := rfl

theorem eval_graft [Finite «V»] [Finite «W»] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label) (hb : Q s B.msg s q ∈ Set.range label)
    {x y } (hx : x.length = l.length) (hy : y.length = t.length) z :
    J.graft.eval J.legs (x ++ y ++ z) =
      S i A.eval (l ++ p::r) (x ++ V label i swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite «V»
  let := Fintype.ofFinite «W»
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_equiv J.split
  intro s
  obtain ⟨i,hi⟩ := hb _
  rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  let localVal := J.split s
  simp only [hi, (by
    simp only [legal, J.matches_iff _ Prod.swap_swap]
    simp only [legs, List.map_append, List.map_cons, List.map_map, msg_left, msg_right]
    rw [List.append_eq_append_iff_of_size_eq_left <| by simp [hx,hy],
      List.append_eq_append_iff_of_size_eq_left <| by simp [hx],
      List.append_eq_append_iff_of_size_eq_left <| by simp [hx]]
    simp only [List.cons.injEq, true_and]
    tauto : J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) localVal.1
        (x ++ X B.msg localVal.2 q swap :: z) ∧
      B.Legal (q::t) localVal.2 (B.msg
          localVal.2 q :: y)), weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rw [ite_mul, zero_mul, mul_ite, mul_zero,  ite_and]
  rfl
  intro j _ hj
  rw [ite_eq_right <| show ¬ B.Legal .. from J, mul_zero]
  exact ν h hj <| inj <| (List.cons.inj h.boundary).1.symm.trans hi.symm
end Joint

/-! ## Becoming a piece  -/

variable (A : Network «V»)

theorem to_piece [Finite «V»] {s «w» l} (h : A.Good l) (hl : l.length = s)
    (hw : Q v A.rule v |>.Small «w») (hn : Nat.card «V» ≤ 3*s) z :
    ∃ t : Piece s, t.e = z ∧ (Q v t.rule v |>.Small «w») ∧
      Q x t.eval x = A.eval l F List.ofFn x := by
  have auxLemma {s } (legs : Fin s → Dart «V») x :
    A.eval F List.ofFn legs F List.ofFn x = A.graph.partition A.rule legs x
  classical
  apply finsum_congr
  intro «u»
  apply if_congr _ rfl rfl
  have eq : V List.ofFn legs map F A.msg «u» = List.ofFn x ↔ Q i A.msg «u» F legs i = x i
  simp_all [List.map_ofFn, List.ofFn_inj, funext_iff]
  use by
    intro h
    constructor
    intro d hd
    apply h.flip d
    simpa using hd
    exact eq.mp h.boundary, ν h by
    constructor
    intro d hd
    apply h.flip d
    simpa using hd
    exact eq.mpr h.leg
  cases hl
  rw [← List.ofFn_get l] at h
  use .«mk» «V» hn A.graph A.rule _ F List.nodup_ofFn.mp h.nodup (ν i h.stub _ <| List.mem_ofFn.mpr
    mk i rfl) h.preconn h.disk z, rfl, hw
  intro
  apply auxLemma .. |>.symm.trans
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
abbrev Msg «w» := Label «w» × Label «w»

/-- Inputs on a list of boundary legs. -/
abbrev Bdy «w» s := Fin s → Msg «w»

variable {«w» s}
def send (a : Msg «w») : Signal := (a.1, a.2)
def encode (x : Bdy «w» s)  := send ∘ x
section
variable (i : Label «w»)
def diag : Signal := (i,i)
theorem send_inj : Function.Injective <| @send «w» := by
  rintro ⟨⟩ ⟨⟩
  simp [send, Fin.ext_iff]

theorem diag_inj : Function.Injective <| @diag «w» := names _ _ e Fin.ext <| congrArg Prod.fst e

def Fits («w» : ℕ) (x : Signal)  := x.1 < eK «w» ∧ x.2 < eK «w»
theorem Fits.mono {d x } : Fits d x → d ≤ «w» → Fits «w» x :=
  μ h hd let e := Nat.pow_le_pow_right (by decide) hd
  mk F h.1.trans_le e h.2.trans_le e

theorem fits_diag : Fits «w» <| diag i := .intro i.isLt i.isLt
end
theorem fits_send (a : Msg «w») : Fits «w» <| send a := mk a.1.isLt a.2.isLt

namespace Node
def port (p : Port) : Dart Unit := ((),p)
def legs («k» : ℕ)  := List.ofFn port |>.take «k»
@[simp] theorem mem_legs {«k» } p : port p ∈ legs «k» ↔ p.val < «k» := by
  simp only [legs, List.mem_take_iff_getElem, List.getElem_ofFn, port, Prod.mk.injEq,
    true_and, Fin.ext_iff, List.length_ofFn]
  simp

variable {α} [Finite α] (f : α → List Signal) (g)
/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := mk id k rfl
  rule _ := .«mk» α (μ a p (f a)[p.val]?.getD (0,0)) g

theorem good «k» : box f g |>.Good <| legs «k» where
  preconn := by rintro ⟨⟩ ⟨⟩; exact .refl _
  stub _ _ := rfl
  nodup := (List.nodup_ofFn.mpr μ _ _ congrArg Prod.snd).sublist <| List.take_sublist ..
  disk := by
    intro «u» hu
    rw [Map.totalArea, finsum_unique]
    change Map.area (List.ofFn port |>.map «u») = _
    rw [← List.take_append_drop «k» <| List.ofFn port, List.map_append, (by
      refine List.eq_replicate_iff.mpr ⟨by simp, μ _ hx J⟩
      obtain ⟨_,h,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp h
      rw [List.getElem_ofFn]
      apply hu.zero _ _ rfl
      simp : (List.ofFn port |>.drop «k»).map «u» = List.replicate C 4 «k» 0), Map.area_append]
    simp [legs]

theorem small {b } (hc : Nat.card α ≤ eK b) (hf : Q a Local x F f a Fits b x)
    (hg : Q a |g a| ≤ 1) v : box f g |>.rule v |>.Small b := by
  have fit a (p : Port) : Fits b <| (f a)[p.val]?.getD (0,0)
  by_cases h : p.val < V f a length
  exact List.getElem?_eq_getElem h ▸ hf a _ F List.getElem_mem h
  rw [List.getElem?_eq_none <| by omega]
  use Nat.two_pow_pos b, Nat.two_pow_pos b
  use hc, μ a p fit .. |>.1, μ a p fit .. |>.2, hg

theorem eval {«k» } (hk : «k» ≤ 4) (hl : Q a V f a length = «k») (hf : Function.Injective f) a :
    X box f g eval F legs «k» F f a = g a := by
  let A := box f g
  have eq s : V legs «k» map F A.msg s = f F s ()
  apply List.ext_getElem
  rw [List.length_map, hl <| s _, legs, List.length_take, List.length_ofFn, min_eq_left hk]
  intro i h h'
  simp only [List.getElem_map, legs, List.getElem_take, List.getElem_ofFn]
  change (f _)[i]?.getD _ = _
  grind
  let s : A.States := Function.const _ a
  rw [Network.eval, finsum_eq_single .., ite_eq_left <| by
  refine mk J eq s
  rintro ⟨⟨⟩,p⟩ hp
  change (f a)[p.val]?.getD _ = V (f a)[p.val]?.getD _ swap
  simp [List.getElem?_eq_none (by simpa [hl] using show port p ∉ legs «k» from hp : V f a length ≤
    p.val)], Network.weight, finprod_unique]
  rfl
  intro t ht
  exact ite_eq_right ν h ht <| funext fun | () => hf <| eq t |>.symm.trans h.boundary
end Node

variable {d}
/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List <| Fin s) («M» : Bdy «w» s → Label d → ℤ)  :=
  ∃ («V» : Type) (_ : Finite «V») (A : Network «V») (p : Dart «V») (t : List _),
    A.Good (p::t) ∧
    (Q v A.rule v |>.Small <| 3*d + 2*«w») ∧
    (Q a A.msg a p ∈ w Set.range @diag d) ∧
    (Q a Local d t Fits «w» <| A.msg a d) ∧
    t.length = l.length ∧
    Nat.card «V» + 1 ≤ 2*l.length ∧
    R x i A.eval (p::t) (diag i :: l.map F encode x) = «M» x i

namespace Decoder
open Node
open Network (left right)
theorem leaf («k» : Fin s) (g : Msg «w» → Label d → ℤ) (hg : R a i |g a i| ≤ 1) :
    Decoder [«k»] μ x i g F x «k» i := by
  let f (p : Msg «w» × Label d) := [diag p.2, send p.1]
  refine ⟨Unit, inferInstance, box f <| Function.uncurry g, _, _,
    good _ _ 2, small _ _ J J k hg ..,
    ν a by
    use a () |>.2
    rfl, J, rfl, by simp, μ x i J⟩
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right
  decide
  omega
  intro a b hb
  simp [f] at hb
  rcases hb with rfl|rfl
  apply fits_diag _ |>.mono
  omega
  apply fits_send _ |>.mono
  omega
  intro a d hd; exact List.mem_singleton.mp hd ▸ fits_send _
  apply eval _ _ (by decide : 2 ≤ 4) (k rfl) _ (x «k»,i)
  simp [Function.Injective, f, diag_inj.eq_iff, send_inj.eq_iff, Prod.ext_iff]

variable {l r} {L «R» : Bdy «w» s → Label d → ℤ}
theorem fork (hL : Decoder l L) (hR : Decoder r «R») (g : Label d → Label d → Label d → ℤ)
    (hg : ∀ i j «k», |g i j «k»| ≤ 1) :
    Decoder (l ++ r) μ x «k» S i (S j g i j «k» * «R» x j) * L x i := by
  obtain ⟨«V», _, A, p, t, ha, sa, ma, ba, ht, hn, hL⟩ := hL
  obtain ⟨«W», _, «B», q, «u», hb, sb, mb, bb, hu, hn', hR⟩ := hR
  let f (a : Label d × Label d × Label d) := [diag a.1, diag a.2.1, diag a.2.2]

  let «J» : (box f ν a g a.2.1 a.2.2 a.1).Joint «B» [port 0, port 1] .. := mk W good _ _ 3 hb
  let r' := u.map (right («V» := Unit)) ++ []
  let I : J.graft.Joint A [left _] _ r' .. := .«mk» J.good ha
  have legsEq : I.legs = left w left port 0 :: (t.map right ++ r'.map left)
  simp [Network.Joint.legs]
  refine ⟨_, inferInstance, I.graft, _, _,
    legsEq ▸ I.good, I.small G J.small (by
    apply small _ _ _ _ k hg ..
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right
    decide
    omega
    intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl|rfl <;> exact fits_diag _ |>.mono <| by omega) sb sa, J, J, by simp
      [r',ht,hu], J, J⟩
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
  intro x «k»
  simp
  change I.graft.eval I.legs ([diag «k»] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft diag diag_inj ma rfl <| by simp [ht]]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL]
  congr
  change J.graft.eval J.legs ([diag «k», diag i] ++ r.map _) = _
  rw [← List.append_nil <| [_,_] ++ _, J.eval_graft diag diag_inj mb rfl <| by simp [hu]]
  apply Finset.sum_congr rfl
  intro j _
  rw [hR]
  congr
  apply eval _ _ (by decide : 3 ≤ 4) (k rfl) _ («k»,i,j)
  simp [Function.Injective, f, diag_inj.eq_iff, Prod.ext_iff]
end Decoder

section
variable (t : Piece s)
/-- All boundary values of a decoder are bounded, even when its internal width is larger. -/
def Piece.supported («w» : ℕ)  := Q x (¬ Q i Fits «w» <| x i) → t.eval x = 0
def Piece.small («w» b : ℕ)  := (Q v t.rule v |>.Small b) ∧ t.supported «w»
end
theorem Piece.small.mono {t : Piece s} {b c } : t.small «w» b → b ≤ c → t.small «w» c :=
  μ h hle ⟨ν v h.1 v |>.mono hle,h.2⟩

namespace Decoder
open Node
variable {L : Bdy «w» s → Label d → ℤ}
theorem finish (h : Decoder F List.ofFn id L) (g : Label d → ℤ) (hg : Q i |g i| ≤ 1) z :
    ∃ t : Piece s, t.e = z ∧ t.small «w» B M 3 d M 2 «w» ∧
      Q x t.eval F encode x = S i g i * L x i := by
  obtain ⟨«V», _, A, p, t, ha, sa, ma, ba, ht, hn, hL⟩ := h
  simp at  hn hL
  let f (i : Label d) := [diag i]
  let «J» : box f g |>.Joint A [] .. := mk W good _ _ 1 ha
  obtain ⟨«u»,hu,su, he⟩ := J.graft.to_piece J.good (by simp [Network.Joint.legs, ht]) G J.small (by
    apply small _ _ _ _ hg
    simpa   using Nat.pow_le_pow_right (by decide) <| by omega
    intro i b hb
    simp [f] at hb; subst b
    apply fits_diag _ |>.mono
    omega) sa (by simp ; omega : Nat.card _ ≤ 3*s) z
  refine ⟨«u»,hu,mk su J,ν x J⟩
  intro x hx
  rw [he]
  refine finsum_eq_zero_of_forall_eq_zero ν a ite_eq_right ν h hx ν i J
  have hm : x i ∈ List.ofFn x := List.mem_ofFn.mpr mk i rfl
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
  exact eval _ _ (by decide : 1 ≤ 4) (k rfl) (names _ _ e diag_inj (List.cons.inj e).1) i
end Decoder

/-! ## Cut compression  -/

def splice (l : List <| Fin s) (x y : Bdy «w» s) : Bdy «w» s := ν i if i ∈ l then x i else y i

section
variable (τ : Bdy «w» s → ℤ) (d : ℕ)
/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned l  :=
  ∃ rep : Label d → Bdy .., Q x ∃ c : Label d → ℤ,
    (Q i |c i| ≤ 1) ∧ Q z τ W splice l x z = S i τ W splice l F rep i z * c i

def Thin l  :=
  ∃ (rep : Label d → Bdy ..) («M» : Bdy .. → Label d → ℤ),
    Decoder l «M» ∧ R x z τ W splice l x z = S i τ W splice l F rep i z * «M» x i
end

variable {τ : Bdy «w» s → ℤ}
theorem Thin.leaf «k» : Spanned τ d [«k»] → Thin τ d [«k»] := by
  rintro ⟨rep,h⟩
  choose g hg he using ν a h k a
  refine ⟨rep, _, Decoder.leaf «k» g hg, μ x z J⟩
  simpa  [show splice [«k»] (k x «k») z = splice [«k»] x z by
    grind [splice]] using he F x «k» z

theorem Thin.fork {l r} : Thin τ d l → Thin τ d r → l.Disjoint r → (Spanned τ d <| l ++ r) →
    Thin τ d (l ++ r) :=
  by
  have auxLemma' {l r } (h : l.Disjoint r) (x y z : Bdy «w» s) :
    splice l x W splice r y z = splice r y W splice l x z
  grind [splice,List.Disjoint]
  have auxLemma l r (x y z : Bdy «w» s) :
    splice l x W splice r y z = splice (l ++ r) W splice l x y z
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]
  rintro ⟨a,L,dL,eL⟩ ⟨b,«R»,dR,eR⟩ hd ⟨rep,h⟩
  choose g hg eg using μ i j h <| splice l F a i _
  refine ⟨rep, _, dL.fork dR g hg, μ x z J⟩
  simp only [Finset.mul_sum]
  rw [(by
    rw [auxLemma, show splice l x x = x by funext; simp [splice]] : splice _ x z = splice l x
      _), eL]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [auxLemma' hd, eR]
  simp  [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← auxLemma' hd, auxLemma, eg]
  simp  [Finset.sum_mul, mul_assoc]

/-- Signed binary digits. -/
theorem exists_digits n x : |x| ≤ eK n → ∃ g : Fin u n → ℤ, (Q i |g i| ≤ 1) ∧ x = S i eK i.val
    * g i :=
  by
  intro hx
  induction n generalizing x with
  | zero => use Function.const _ x
            constructor
            simpa
            simp
  | succ n ih =>
    rw [abs_le] at hx
    obtain ⟨g,hg,eq⟩ := ih cap x 2 <| by rw [abs_le]; omega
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

def Piece.term (t : Piece s) (x : Bdy «w» s)  := eK t.e * T w t.eval encode x ℝ

/-- A thin table of bit height n expands in n+1 small-width pieces. -/
theorem Thin.expand (h : Thin τ d <| List.ofFn id) e n (hb : Q x |τ x| ≤ eK n) :
    ∃ t : Fin u n → Piece s, (Q «k» t «k» |>.small «w» <| 3*d + 2*«w») ∧
      (Q «k» V t «k» e = e + k.val) ∧
      Q x eK e * τ x = S «k» V t «k» term x := by
  obtain ⟨a,«M»,hM,eq⟩ := h
  choose g hg eg using ν i exists_digits n w τ a i <| hb _
  choose t ht st et using ν «k» hM.finish _ (hg · «k») _
  use t, st, ht
  intro x
  rw [(by
    have eq' := eq x x
    have sp y : splice F List.ofFn id y x = y
    funext; simp [splice]
    simp  [sp, eg, Finset.sum_mul] at eq'
    rw [eq', Finset.sum_comm]
    simp only [et, Finset.mul_sum, mul_assoc] : τ x = S «k» eK k.val * V t «k» eval F encode x)]
  simp  [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    Piece.term, ht, zpow_add₀ _, zpow_natCast, mul_assoc]

theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy ..) : Fintype.card I
    ≤ eK d → (Q x ∃ c : I → ℤ,
      (Q i |c i| ≤ 1) ∧ Q z τ W splice l x z = S i τ W splice l F a i z * c i) → Spanned τ d l :=
  by
  intro hI h
  classical
  obtain ⟨f⟩ : Nonempty <| I ↪ Label d := Function.Embedding.nonempty_of_card_le <| by
    simpa
  use Function.extend f a k default
  intro x
  obtain ⟨c,hc,ec⟩ := h x
  refine ⟨Function.extend f c 0, ν j J, ν z J⟩
  by_cases hj : j ∈ Set.range f
  obtain ⟨i,rfl⟩ := hj
  rw [f.injective.extend_apply]; exact hc i
  simp [Function.extend_apply' _ _ _ hj]
  rw [ec]
  refine Fintype.sum_of_injective f f.injective _ _ (μ j hj J) ν i J
  simp [Function.extend_apply' c _ _ hj]
  rw [f.injective.extend_apply, f.injective.extend_apply]

theorem card_bdy : Fintype.card G Bdy «w» s = eK  M M 2 «w»  s := by
  simp only [Bdy, Msg, Label, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
