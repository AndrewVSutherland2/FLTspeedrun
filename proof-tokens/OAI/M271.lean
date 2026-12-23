import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchDecoder.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchPolygon.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchStraighten.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
section

structure Network «V» where
  graph : Map «V»
  rule : «V» → LocalRule
abbrev Signal := ℕ × ℕ
namespace Network
variable {«V» «W»}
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

structure Good (A : Network «V») (l : List _)  where
  nodup : l.Nodup
  stub d : d ∈ l → A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting  -/

abbrev left : Dart «V» → Dart («V» ⊕ «W») := onDart Sum.inl
abbrev right : Dart «W» → Dart («V» ⊕ «W») := onDart Sum.inr

structure Joint (A : Network «V») («B» : Network «W») l
    p r q t  where
  first : A.Good <| l ++ p::r
  second : B.Good <| q::t
namespace Joint
open Classical
variable {A : Network «V»} {«B» : Network «W»} {l r p q t} («J» : Joint A «B» l p r q t)
def legs (_ : Joint A «B» l p r q t)  := l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A «B» l p r q t) : Dart («V» ⊕ «W») → Dart («V» ⊕ «W»)
  | (.inl v, i) => if (v,i) = p then right q else left <| A.graph.flip (v,i)
  | (.inr «w», i) => if («w»,i) = q then left p else right <| B.graph.flip («w»,i)

theorem darts {«P»: Dart («V» ⊕ «W») → Prop}: (Q d «P» d) ↔ (Q d «P» <| left d) ∧ Q d «P»
    <| right d :=
 by simp

def graft : Network <| «V» ⊕ «W» where
  rule := Sum.elim A.rule B.rule
  graph := mk J.swap by
    rw [Function.Involutive, darts]
    constructor
    intro d
    by_cases h : d = p <;> simp [h, swap, 
      A.graph.involutive.eq_iff, J.first.stub ..]
    intro d
    by_cases h : d = q <;> simp [h, swap, 
      B.graph.involutive.eq_iff, J.second.stub ..]

theorem flip_left d :
    J.graft.graph.flip F left d = if d = p then right q else left <| A.graph.flip d := rfl

theorem flip_right d :
    J.graft.graph.flip F right d = if d = q then left p else right <| B.graph.flip d := rfl

theorem left_mem d : left d ∈ J.legs ↔ d ∈ l ++ p::r ∧ d ≠ p := by
  have hp := (List.nodup_cons.mp <| List.nodup_middle.mp J.first.nodup).1
  simp [legs]
  grind

theorem right_mem d : right d ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have hq := List.nodup_cons.mp J.second.nodup |>.1
  simp [legs]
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
    apply (List.nodup_cons.mp J.second.nodup).2.map (Sum.inr_injective.prodMap
        Function.injective_id) |>.append <| (List.nodup_cons.mp <|
      List.nodup_middle.mp J.first.nodup).2.map (Sum.inl_injective.prodMap Function.injective_id)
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
    simp only [legs, List.map_append, List.map_cons, List.map_map]
    rw [List.append_eq_append_iff_of_size_eq_left <| by simp [hx,hy],
      List.append_eq_append_iff_of_size_eq_left <| by simp [hx],
      List.append_eq_append_iff_of_size_eq_left <| by simp [hx]]
    simp only [List.cons.injEq]
    tauto : J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ p::r) localVal.1
        (x ++ X B.msg localVal.2 q swap :: z) ∧
      B.Legal (q::t) localVal.2 (B.msg
 .. :: y)), weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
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
    ∃ t : Piece s, t.e = z ∧ Q v t.rule v |>.Small «w» ∧
      Q x t.eval x = A.eval l F List.ofFn x := by
  have auxLemma  (legs : Fin s → Dart «V») x :
    A.eval F List.ofFn legs F List.ofFn x = A.graph.partition A.rule legs x
  classical
  apply finsum_congr
  intro «u»
  apply if_congr _ rfl rfl
  have eq : V List.ofFn legs map F A.msg «u» = List.ofFn x ↔ Q i A.msg «u» F legs i = x i
  simp_all [ funext_iff]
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
variable (i : Label «w»)
def diag : Signal := (i,i)

theorem send_inj : Function.Injective <| @send «w» := by
  rintro ⟨⟩ ⟨⟩
  simp [send, Fin.ext_iff]
theorem diag_inj : Function.Injective <| @diag «w» := names _ _ e Fin.ext <| congrArg Prod.fst e
def Fits «w»  (x : Signal)  := x.1 < eK «w» ∧ x.2 < eK «w»

theorem Fits.mono {d x } : Fits d x → d ≤ «w» → Fits «w» x :=
  μ h hd let e := Nat.pow_le_pow_right (by decide) hd
  mk F h.1.trans_le e h.2.trans_le e
theorem fits_diag : Fits «w» <| diag i := .intro i.isLt i.isLt
theorem fits_send (a : Msg «w») : Fits «w» <| send a := mk a.1.isLt a.2.isLt
namespace Node
def port (p : Port) : Dart Unit := P()p
def legs («k» : ℕ)  := List.ofFn port |>.take «k»

@[simp] theorem mem_legs {«k» } p : port p ∈ legs «k» ↔ p.val < «k» := by
  simp only [legs, List.mem_take_iff_getElem, List.getElem_ofFn, port, Prod.mk.injEq,
     Fin.ext_iff]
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
open Network ( left right )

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
  simp [Function.Injective, f, diag_inj.eq_iff, send_inj.eq_iff]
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
  simp [Function.Injective, f, diag_inj.eq_iff]
end Decoder
variable (t : Piece s)

/-- All boundary values of a decoder are bounded, even when its internal width is larger. -/
def Piece.supported «w»   := Q x (¬ Q i Fits «w» <| x i) → t.eval x = 0
def Piece.small «w» b   := Q v t.rule v |>.Small b ∧ t.supported «w»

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
  have auxLemma'  (h : l.Disjoint r) (x y z : Bdy «w» s) :
    splice l x W splice r y z = splice r y W splice l x z
  grind [splice,List.Disjoint]
  have auxLemma l r (x y z : Bdy «w» s) :
    splice l x W splice r y z = splice (l ++ r) W splice l x y z
  funext i
  by_cases h : i ∈ l <;> simp [splice,h]
  rintro ⟨a,L,dL,eL⟩ ⟨b,«R»,dR,eR⟩ hd ⟨rep,h⟩
  choose g hg eg using μ i j h <| splice l F a i _
  refine ⟨rep, _, dL.fork dR g hg, μ x z J⟩
  simp  [Finset.mul_sum]
  rw [(by
    rw [auxLemma, show splice l x x = x by funext; simp [splice]] : splice _ x z = splice l x
      _), eL]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro 
  rw [auxLemma' hd, eR]
  simp  [Finset.sum_mul, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro 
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
    simp  [ pow_succ', mul_assoc, ← Finset.mul_sum]
    omega
def Piece.term  (x : Bdy «w» s)  := eK t.e * T w t.eval encode x ℝ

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
    simp  [et, Finset.mul_sum, mul_assoc] : τ x = S «k» eK k.val * V t «k» eval F encode x)]
  simp  [ Finset.mul_sum,
    Piece.term, ht, zpow_add₀ _,  mul_assoc]

theorem spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Bdy ..) : Fintype.card I
    ≤ eK d → (Q x ∃ c : I → ℤ,
      (Q i |c i| ≤ 1) ∧ Q z τ W splice l x z = S i τ W splice l F a i z * c i) → Spanned τ d l :=
  by
  intro hI h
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
  simp only [ Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
end
section

theorem dissociated_size {A : Type} [AddCommGroup A] [Fintype A]
    («u» : Finset A) : AddDissociated T «u» F Set A → eK u.card ≤ Fintype.card A := by
  intro hu
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _
    names t s e Subtype.ext <| hu F Finset.mem_powerset.mp t.property
      F Finset.mem_powerset.mp s.property e

theorem signed_family {«X» «T» : Type} [Fintype «X»] [Fintype «T»] (φ : «X» → «T» → ℤ) {b d } :
    (R x t |φ x t| ≤ eK b) → B B b d 2 * Fintype.card «T» ≤ eK d → ∃ (I: Type) (_: Fintype I) (rep :
    I → «X»),
      Fintype.card I ≤ eK d ∧
      Q x ∃ c : I → ℤ, (Q i |c i| ≤ 1) ∧
        Q t φ x t = S i φ F rep i t * c i := by
  intro hb hT
  classical
  let m := eK  B B b d  2
  let f x t : ZMod m := φ x t
  obtain ⟨s,hs,hc,h⟩ :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated
      (s := Finset.univ.image f)  names «u» _ hu by
        have h := dissociated_size «u» hu
        simp at h
        rw [← pow_mul, pow_le_pow_iff_right₀ <| by decide] at h
        exact h.trans hT
  choose rep _ e using fun i : s => Finset.mem_image.mp <| hs i.property
  have hc' : Fintype.card s ≤ eK d
  simpa
  use s, inferInstance, rep, hc'
  intro x
  obtain ⟨c,hsign,eq⟩ := Finset.mem_addSpan.mp <| h <| Finset.mem_image_of_mem f <| Finset.mem_univ
    x
  have hsign' (i : s) : |c i| ≤ 1
  rcases hsign i with h|h|h <;> simp [h]
  use (c ·), hsign'
  intro t
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
  change f .. = S i f F rep i t * c i
  rw [← eq, ← s.sum_attach, Finset.sum_apply]
  apply Finset.sum_congr rfl
  simp [ e, mul_comm]
  refine abs_sub .. |>.trans_lt <| (add_le_add Res hb
    <| Finset.abs_sum_le_sum_abs .. |>.trans (by
    refine (Finset.sum_le_sum (g := k eK b) μ i _ J).trans J
    simpa   using X mul_le_of_le_one_right F abs_nonneg _ F hsign' i trans <| hb ..
    rw [Finset.sum_const]
    apply mul_le_mul_of_nonneg_right
    exact_mod_cast hc'
    positivity : S i |φ F rep i t * c i| ≤ eK d * eK b)).trans_lt J
  simp  [m,  pow_add]
  nlinarith  [show OVal eK b by positivity, one_le_pow₀ (n := d) <| show 1 ≤ 2 by decide]
variable {«w» s }

theorem spanned_of_decomp {τ b d l} {«T»: Type} [Fintype «T»] (piece: «T» → Bdy «w» s → ℤ): (Q x τ x
    = S t piece t x) → (R t x |piece t x| ≤ eK b) → (∀ t x y, piece t W splice l x y * piece t
    W splice l y x =
      piece t x * piece t y) → B B b d  2 * Fintype.card «T» ≤ eK d → Spanned τ d l := by
  intro sum bound rect hT
  let p t := if h : E x piece t x ≠ 0 then h.choose else default
  let φ x t := piece t <| splice l x <| p t
  obtain ⟨I,_,rep,hI,h⟩ := signed_family φ (μ _ _ bound ..) hT
  apply spanned_of_small_family rep hI
  intro x
  obtain ⟨c,hc,eq⟩ := h x
  use c, hc
  intro z
  simp  [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz : E a piece t a ≠ 0
  have factor y :
      piece t W splice l y z * piece t F p t =
        φ y t * piece t W splice l F p t z
  rw [← rect]
  congr 2 <;> funext <;> simp +contextual [splice]
  apply mul_right_cancel₀ (by simpa  [p, dite_eq_left hz] using hz.choose_spec : piece t F p t ≠ 0)
  rw [factor, eq, Finset.sum_mul, Finset.sum_mul]
  grind
  push Not at hz
  simp [hz]

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/
variable (chord : ℕ → ℕ → Prop)

def Noncrossing :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed a b   :=
  R i j chord i j → ¬ (a < i ∧ i < b ∧ b < j) ∧ ¬ (i < a ∧ a < j ∧ j < b)
variable {chord a b }

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List <| Fin s := List.ofFn id |>.take b |>.drop a

theorem mem_interval i : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  simp only [interval, List.mem_drop_iff_getElem, List.getElem_take, List.getElem_ofFn,
    id_eq, Fin.ext_iff, List.length_take, List.length_ofFn]
  constructor
  rintro ⟨j,h,e⟩; omega
  intro
  use i.val-a
  constructor
  omega
  omega

theorem thin_noncrossing {τ : Bdy «w» s → ℤ} {d N } : Noncrossing chord → OVal s → s ≤ N →
    (R i j chord i j → j < N) → (R a b Allowed chord a b → Spanned τ d W interval s a b) →
    Thin τ d F List.ofFn id :=
  by
  intro hplan hs hsN hc hspan
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → Allowed chord a b →
      Thin τ d W interval s a b by
    simpa  [ (by
      rw [interval, List.drop_zero, List.take_of_length_le <| by simpa] : interval .. = List.ofFn
        id)] using this N 0 N hs (by omega) (by omega) names i j hij by have := hc i j hij; omega
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro a b ha hab hlen h
    have span := hspan a b h
    by_cases hspl : u a < b
    obtain ⟨m,ham,hmb,hL,hR⟩ : E m a < m ∧ m < b ∧ Allowed chord a m ∧ Allowed chord m b
    classical
    let «P» m := m = u a ∨ chord a m
    let m := Nat.findGreatest «P» <| b-1
    have ham : a < m := Nat.le_findGreatest (by omega) <| .inl rfl
    have hl : Allowed chord a m
    intro i j hij
    rcases (Nat.findGreatest_spec (by omega) <| .inl rfl : «P» m) with e|e
    omega
    use fun receipt x y z => hplan _ _ _ _ x y z e hij,fun receipt x y z => hplan _ _ _ _ x y z
        hij e
    refine ⟨m,ham,by
      have : m ≤ b-1 := Nat.findGreatest_le _
      omega,hl,names i j hij J⟩
    have hab' := h i j hij
    have hl' := hl i j hij
    constructor
    omega
    intro hc
    have : i = a
    omega
    subst i
    exact Nat.not_le_of_gt hc.2.1 <| Nat.le_findGreatest (by omega) <| .inr hij
    have h₁ := ih a m ha ham (by omega) hL
    have he := List.drop_take_append_drop F (List.ofFn <| @id <| Fin s).take b a <| m-a
    rw [List.take_drop, Nat.add_sub_of_le ham.le, List.take_take, min_eq_left hmb.le] at he
    rw [show interval .. = interval .. ++ interval .. from he.symm] at span ⊢
    by_cases hm : m < s
    apply h₁.fork (ih m b hm hmb (by omega) hR) _ span
    intro
    grind [mem_interval]
    rwa [(List.eq_nil_iff_forall_not_mem.mpr <| by
      intro ; rw [mem_interval]; omega : interval s m b = []), List.append_nil]
    obtain ⟨«k»,hk⟩ := List.length_eq_one_iff.mp (by
      grind [interval] : (interval s a
        b).length = 1)
    rw [hk] at span ⊢
    exact Thin.leaf _ span

/-!
## Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

open Crossing
abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix «S» x y : mix «S» W mix «S» x y W mix «S» y x = x
attribute [instance] Space.finite

def Space.prod («X» Y : Space) : Space where
  el := X.el × Y.el
  mix «S» x y := (X.mix «S» x.1 y.1, Y.mix «S» x.2 y.2)
  mix_mix _  := by simp [Space.mix_mix]

def Space.atom α [Fintype α] (i : ℕ) : Space where
  el := α
  mix «S» x y := if «S» i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {«V» : Type} (pos : «V» → ℕ) (α : «V» → Type) [Fintype <| Q v α v] : Space where
  el := Q v α v
  mix «S» x y v := if «S» <| pos v then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl
variable {«X» : Space} {α β : Type}
def «Local» i  (f : X.el → α)  := ∀ «S» x y, f W X.mix «S» x y = if «S» i then f x else f y

def SeparableAt «S»  (g : X.el → ℤ)  :=
  R x y g W X.mix «S» x y * g W X.mix «S» y x = g x * g y
def Separable (g : X.el → ℤ)  := Q «S» SeparableAt «S» g
variable {i } {f : X.el → α}

lemma Local.post (hf : «Local» i f) (p : α → β) :
    «Local» i (p <| f ·) := by
  intro «S» x y
  beta_reduce; rw [hf]; split <;> rfl

lemma Local.pair {g : X.el → β} : «Local» i f → «Local» i g → «Local» i ν x (f x, g x) :=
  by
  intro hf hg «S» x y
  beta_reduce; rw [hf,hg]; split <;> rfl

lemma Local.separable  {g : X.el → ℤ} : «Local» i g → Separable g := by
  intro h «S» x y
  rw [h,h]; split; rfl; exact mul_comm ..

lemma Separable.mul {g t : X.el → ℤ} : Separable g → Separable t → Separable ν x g x * t x :=
  by
  intro h «k» «S» x y
  rw [mul_mul_mul_comm,h,«k»,mul_mul_mul_comm]

/-- Sorted edge. -/
@[ext] structure Edge N where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N
variable {N }
def Edge.code (e : Edge N) : Fin N × Fin N := (mk _ e.le.trans_lt e.lt, .«mk» _ e.lt)

theorem Edge.inj : Function.Injective <| @Edge.code N := by
  intro
  simpa [Edge.code, Edge.ext_iff]
instance : Fintype <| Edge N := Fintype.ofInjective _ Edge.inj

theorem card_edge : Fintype.card F Edge N ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ <| @Edge.inj N
def Edge.cuts («S» : Slice) (e : Edge N)  := «S» e.src != «S» e.tgt

structure Strand («X» : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : «Local» e.src a
  lb : «Local» e.tgt b
variable {e : Edge N}
def Strand.Ok (s : Strand «X» e) x   := s.a x = s.b x

def pack a b : Label a × Label b ≃ Label B a b :=
  by
  apply Fintype.equivOfCardEq
  simp [pow_add]

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web N «X» where
  strand : (e : Edge N) → Strand «X» e
namespace Web
variable («W» : Web N «X»)
def d e := W.strand e |>.d
def Ok x   := Q e W.strand e |>.Ok x
def cost (f : Edge N → ℕ)  := S e W.d e * f e

theorem zero : ∃ «W» : Web N «X», (Q x W.Ok x) ∧ Q f W.cost f = 0 := by
  let «W»: Web N «X»:= ⟨k ⟨0,Function.const _ default,Function.const _ default,names _ _ _
      ite_self .. |>.symm,
      names _ _ _ ite_self .. |>.symm⟩⟩
  use «W», μ _ _ rfl
  simp [«W»,cost,d]

theorem change_strand t :
    ∃ «V» : Web .., V.strand e = t ∧ ∀ p ≠ e , V.strand p = W.strand p := by
  classical
  use ⟨Function.update W.strand e t⟩, Function.update_self e .., μ _ hp Function.update_of_ne
    hp ..

theorem change_effect {«V» : Web ..} (rest : ∀ p ≠ e , V.strand p = W.strand p)
    {«k» } (hd : V V.strand e d = V W.strand e d + «k») {«P» : X.el → Prop}
    (hok : Q x V V.strand e Ok x ↔ V W.strand e Ok x ∧ «P» x) :
    (Q x V.Ok x ↔ W.Ok x ∧ «P» x) ∧ Q f V.cost f = W.cost f + «k» * f e := by
  classical
  constructor
  intro x
  have eq p : V V.strand p Ok x ↔ V W.strand p Ok x ∧ (p = e → «P» x)
  by_cases hp : p = e
  subst p; simpa using hok x
  simp [rest ..,hp]
  simp  [Ok, eq, forall_and]
  have eq p : V.d p = W.d p + if p = e then «k» else 0
  grind [d]
  simp [cost, eq, add_mul, Finset.sum_add_distrib]

theorem add (t : Strand «X» e) :
    ∃ «V» : Web .., (Q x V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      Q f V.cost f = W.cost f + t.d * f e := by
  let s := W.strand e
  obtain ⟨«V»,h,rest⟩ := W.change_strand
    ⟨_, _, _, s.la.pair t.la |>.post <| pack .., s.lb.pair t.lb |>.post <| pack ..⟩
  use «V»
  apply W.change_effect rest
  rw [h]
  rw [h]; simp [Strand.Ok, s]

theorem split {«k» } : «k» ≤ W.d e → ∃ (a b : X.el → Label «k») («V» : Web ..),
      «Local» e.src a ∧ «Local» e.tgt b ∧
      (∀ p ≠ e , V.d p = W.d p) ∧
      (Q x W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      Q f W.cost f = V.cost f + «k» * f e := by
  have auxLemma (s : Strand ..)  (hk : «k» ≤ s.d) :
    ∃ (a b : X.el → Label «k») (t : Strand ..),
      «Local» e.src a ∧ «Local» e.tgt b ∧ s.d = t.d + «k» ∧
      Q x s.Ok x ↔ t.Ok x ∧ a x = b x
  let f : Label s.d ≃ Label C s.d «k» × Label «k»
  apply Fintype.equivOfCardEq
  simp [ ← pow_add, hk]
  refine ⟨_, _, .«mk» _ _ _ (s.la.post (f · |>.1)) <| s.lb.post (f · |>.1),
    s.la.post (f · |>.2), s.lb.post (f · |>.2),
    Nat.sub_add_cancel hk |>.symm, ν x J⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff
  intro hd
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := auxLemma F W.strand e hd
  obtain ⟨«V»,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,«V»,ha,hb,μ p hp congrArg Strand.d <| rest p hp,
    V.change_effect (μ p hp rest p hp |>.symm) h hok⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag «S» := (p : {e : Edge N // e.cuts «S»}) → Label <| W.d p
variable («S»)

open Classical in
theorem card_tag :
    Fintype.card F W.Tag «S» =
    2 ^ S e if Edge.cuts «S» e then W.d e else 0 := by
  rw [Fintype.card_pi]
  simp only [ Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) W.d |>.symm
def tag : X.el → W.Tag «S» := μ x p W.strand p |>.a x
variable {«S»}

/-- Restricted to a fixed tag, admissibility is closed under mixing. -/
theorem rect {t x y} : W.Ok x ∧ W.tag «S» x = t → W.Ok y ∧ W.tag «S» y = t → W.Ok W X.mix «S» x y
    ∧ W.tag «S» W X.mix «S» x y = t :=
  by
  intro hx hy
  constructor
  intro e
  rw [Strand.Ok, W.strand e |>.la, W.strand e |>.lb, ← hx.1 e, ← hy.1 e]
  by_cases h : «S» e.src = «S» e.tgt
  rw [h]
  have eq : V W.strand e a x = V W.strand e a y := congrFun F hx.2.trans hy.2.symm mk e by simpa
    [Edge.cuts]
  simp [eq]
  funext p
  rw [tag, W.strand p |>.la]
  split <;> first | exact congrFun hx.2 p | exact congrFun hy.2 p

/-- Fat strand at width k. -/
def Fat «k» a b   := E e e.src = a ∧ e.tgt = b ∧ «k» ≤ W.d e
end Web

/-- Incidence weight for load (loops count twice). -/
def inc i  (e : Edge N)  := (if i = e.src then 1 else 0) + if i = e.tgt then 1 else 0
def band (a b : ℕ) : Slice := ν i decide <| a ≤ i ∧ i < b

/-- Energy per bit on a strand. -/
def potential (e : Edge N)  := C e.tgt e.src * C N C e.tgt e.src

lemma energy_le («W» : Web N «X») {d } (h : Q i W.cost F inc i ≤ d) :
    W.cost potential ≤ N*N*M d M N N := by
  suffices Q e W.d e * potential e ≤ d * M N N by
    apply (Finset.sum_le_sum μ e _ this e).trans
    simpa  using Nat.mul_le_mul_right _ card_edge
  intro e
  apply Nat.mul_le_mul _ <| Nat.mul_le_mul (Nat.sub_le .. |>.trans e.lt.le) <| Nat.sub_le ..
  calc
    W.d e ≤ W.d e * inc .. :=
      Nat.le_mul_of_pos_right _ <| by unfold inc; rw [ite_eq_left rfl]; omega
    _ ≤ W.cost _ :=
      Finset.single_le_sum (f := (W.d · * inc ..))
        (μ _ _ Nat.zero_le _) <| Finset.mem_univ _
    _ ≤ d := h _
def terminal «w» s   := Space.family (@Fin.val s) k Msg «w»
abbrev Joint «w» s «X» := terminal «w» s |>.prod «X»

/-- Polygon with N sites and s terminals. -/
structure Polygon N «w» s where
  Ω : Space
  web : Web N <| Joint «w» s Ω
  g : (Joint «w» s Ω).el → ℤ
  sep : Separable g
namespace Polygon
variable {«w» s : ℕ} («P» : Polygon N «w» s)
abbrev All := Joint «w» s P.Ω

open Classical in
def part (q : P.All.el → Prop) (x : Bdy ..)  := S y if q (x,y) then P.g (x,y) else 0
def eval := P.part P.web.Ok

structure Small «C»  where
  card : Fintype.card P.Ω.el ≤ eK  M «C» «w»
  weight : Q z |P.g z| ≤ eK  M «C» «w»
  load : Q i P.web.cost F inc i ≤ 32*«w»
def energy := P.web.cost potential

variable {«P» «C» }
  (h : P.Small «C»)
include h

theorem Small.sum_bound q x :
    |P.part q x| ≤ eK  M M 2 «C»  «w» := by
  refine Finset.abs_sum_le_sum_abs .. |>.trans <|
    (Finset.sum_le_sum (g := k eK  M «C» «w») μ _ _ J).trans J
  split
  exact h.weight _
  apply pow_nonneg
  decide
  rw [Finset.sum_const, two_mul, add_mul, pow_add]
  apply mul_le_mul_of_nonneg_right _ <| pow_nonneg (by decide) _
  exact_mod_cast h.card
theorem Small.eval_bound x : |P.eval x| ≤ eK  M M 2 «C»  «w» := h.sum_bound ..

/-- With no fat crossings a polygon has a narrow decoder. -/
theorem Small.thin {«k» } : N*N*«k» ≤ «w» → OVal s → s ≤ N → 2*«C»*«w» + 100*«w» + 2
    ≤ eK  M 35 «w» → w Noncrossing P.web.Fat «k» → Thin P.eval M 100 «w» F List.ofFn id :=
  by
  have auxLemma _
    {a b «k»}: N*N*«k» ≤ «w» → Allowed F P.web.Fat «k» a b → 2*«C»*«w» + 100*«w» + 2 ≤ eK M 35 «w» →
        Spanned P.eval M 100 «w» W interval s a b
  have auxLemma {«S» } q (h : R x y q x → q y → q W P.All.mix «S» x y) :
    SeparableAt («X» := terminal ..) «S» <| P.part q
  classical
  have rect x y : q _ ∧ q _ ↔ q x ∧ q y :=
    ⟨fun mk a b => by simpa [Space.mix_mix] using And.intro (h _ _ a b) <| h _ _ b a,
      fun mk a b => ⟨h _ _ a b, h _ _ b a⟩⟩
  intro x x'
  let σ (p : P.Ω.el × P.Ω.el) := (P.Ω.mix «S» p.1 p.2, P.Ω.mix «S» p.2 p.1)
  unfold part
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv <| (by
    rintro ⟨⟩
    simp [σ, Space.mix_mix] : Function.Involutive σ).toPerm σ
  intro p
  simp  [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  exact if_congr (rect ..).symm (P.sep ..).symm rfl
  intro hk hall hsave
  let «S» := band a b
  let good t z := P.web.Ok z ∧ P.web.tag «S» z = t
  have sp x y : splice W interval s a b x y = X terminal «w» s mix «S» x y
  funext i
  change (if _ then _ else _) = if «S» i.val then x i else y i
  simp [mem_interval, «S», band]
  refine spanned_of_decomp (P.part <| good ·) J (ν t h.sum_bound _) J J
  intro x
  unfold  part
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P.web.Ok (x,y) <;> simp [good,hy]
  intro t x y
  simpa [sp] using auxLemma _ (μ _ _ P.web.rect) ..
  apply Nat.mul_le_mul hsave (by
    rw [Web.card_tag]
    have hLocal : S e (if Edge.cuts G band a b e then P.web.d e else 0)
      ≤ P.web.cost F inc a + P.web.cost F inc b + N*N*«k»
    suffices Q e _
        ≤ P.web.d e * inc .. + P.web.d e * inc .. + «k» by
      apply (Finset.sum_le_sum μ e _ this e).trans
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const]
      exact Nat.add_le_add_left G Nat.mul_le_mul_right _ card_edge _
    intro e
    split
    rename_i hcut
    by_cases hd : «k» ≤ P.web.d e
    have hall := hall _ _ ⟨e,rfl,rfl,hd⟩
    have he := e.le
    simp [Edge.cuts, band] at hcut
    grind [inc]
    omega
    exact Nat.zero_le _
    apply Nat.pow_le_pow_right _ <| hLocal.trans ..
    decide
    have := h.load a
    have := h.load b
    omega : Fintype.card _ ≤ eK  M 65 «w») |>.trans
  rw [← pow_add, ← add_mul]
  intro hk hs hsN hsave hplan
  apply thin_noncrossing hplan hs hsN _ names _ _ ha auxLemma h hk ha hsave
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt
end Polygon
end
open Crossing

/-- Four sites in increasing order. -/
structure Quad N where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N
variable {N «w» s «k» }
namespace Quad
variable (q : Quad N)
def e13 : Edge N := ⟨q.a, q.c, q.ab.trans q.bc |>.le, q.cd.trans q.bound⟩
def e24 : Edge N := .«mk» q.b q.d V q.bc.trans q.cd le q.bound
def e12 : Edge N := .«mk» q.a q.b q.ab.le <| q.bc.trans <| q.cd.trans q.bound
def e34 : Edge N := .«mk» q.c q.d q.cd.le q.bound
def e23 : Edge N := .«mk» q.b q.c q.bc.le <| q.cd.trans q.bound
def e14 : Edge N := .«mk» q.a q.d V q.ab.trans F q.bc.trans q.cd le q.bound
variable (f : Edge N → ℕ)
def cross := f q.e13 + f q.e24
def horiz := f q.e12 + f q.e34
def vert := f q.e23 + f q.e14

/-- Strict uncrossing inequalities. -/
lemma drop {«u» v}: «u»+v ≤ «k» → «u»*q.horiz potential + v*q.vert potential + «k»
    ≤ «k»*q.cross potential :=
  by
  have auxLemma e  :
    potential e = C e.tgt e.src * C N C e.tgt T e.src ℤ
  rw [potential, Nat.cast_mul, Nat.cast_sub <| Nat.sub_le .. |>.trans e.lt.le, Nat.cast_sub e.le]
  intro h
  have hab := q.ab
  have hbc := q.bc
  have hcd := q.cd
  have hn := q.bound
  have vert : q.vert potential < q.cross potential
  rw [← Int.ofNat_lt]
  simp only [Quad.vert, cross, Nat.cast_add, auxLemma, e23, e14, e13, e24]
  linarith  [mul_pos (show OVal T q.b ℤ - q.a by omega) <| show OVal T q.d ℤ - q.c by omega]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith  [Nat.mul_le_mul_left «u» (by
    rw [← Int.ofNat_lt]
    simp  [Quad.horiz, cross, auxLemma, e12, e34, e13, e24]
    linarith  [mul_pos (show OVal T q.c ℤ - q.b by omega)
      <| show OVal N - C q.d T q.a ℤ by omega] : q.horiz potential < q.cross potential),
        Nat.mul_le_mul_left v vert,
    Nat.mul_le_mul_left r <| show 1 ≤ q.cross potential by omega]
end Quad
namespace Polygon
variable {«P» : Polygon N «w» s}

structure Spot («P» : Polygon N «w» s) «k» where
  q : Quad N
  a : P.All.el → Label «k»
  b : P.All.el → Label «k»
  c : P.All.el → Label «k»
  d : P.All.el → Label «k»
  la : «Local» q.a a
  lb : «Local» q.b b
  lc : «Local» q.c c
  ld : «Local» q.d d
  core : Web N P.All
  ok z : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost f : P.web.cost f = core.cost f + «k» * q.cross f
namespace Spot
variable (spt : P.Spot «k»)
variable (z )

open Classical in
def kernel := if spt.core.Ok z then P.g z else 0

def test : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

theorem eval_test x : P.eval x = S y spt.kernel (x,y) * spt.test (x,y) := by
  classical
  apply Finset.sum_congr rfl
  intro 
  simp  [kernel, test,  ← ite_and]
  exact if_congr (spt.ok _ |>.trans and_comm) rfl rfl
def resolved (t : Term «k») z   := t.contract F spt.a z F spt.b z F spt.c z <| spt.d z

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term «k»)
abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux  :=
  Space.atom F Color t spt.q.a |>.prod
    <| Space.atom F Color t spt.q.b |>.prod
      <| Space.atom F Color t spt.q.c |>.prod <| Space.atom F Color t spt.q.d

/-- Constraints on new strands. -/
abbrev linked (r : Tuple t)  :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight z  (r : Tuple t)  :=
  t.t₁ F spt.a z r.1.1 r.1.2 *
  t.t₂ F spt.b z r.2.1.1 r.2.1.2 *
  t.t₃ F spt.c z r.2.2.1.1 r.2.2.1.2 *
  t.t₄ F spt.d z r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon  -/

abbrev AuxΩ := P.Ω.prod <| spt.aux t
abbrev New := Joint «w» s <| spt.AuxΩ t
variable (z : V spt.New t el)
def fst : P.All.el := (z.1,z.2.1)
def snd : Tuple t := z.2.2

lemma lift {i } {α } {f : P.All.el → α} (h : «Local» i f) :
    «Local» i (f <| spt.fst t ·) := names «S» x y h «S» Res spt.fst <| spt.fst ..

theorem aux_local :
    «Local» spt.q.a (spt.snd t · |>.1) ∧
    «Local» spt.q.b (ν z (spt.snd t z).2.1) ∧
    «Local» spt.q.c (ν z (spt.snd t z).2.2.1) ∧
    «Local» spt.q.d ν z (spt.snd t z).2.2.2 :=
 by tauto

def newKernel :=
  P.g G spt.fst t z * spt.weight t G spt.fst t z G spt.snd t z

/-- Polygon after installing one term of the crossing resolution. -/
theorem child {«C» } : «k» ≤ «w» → P.Small «C» → ∃ «Q» : Polygon N ..,
      Q.Small B «C» 4 ∧ Q.energy + «k» ≤ P.energy ∧
      Q x Q.eval x =
        S y spt.kernel (x,y) * spt.resolved t (x,y) := by
  have auxLemma z :
    spt.resolved t z = S r if linked t r then spt.weight t z r else 0
  simp only [resolved, Term.contract, Tuple, Color, Fintype.sum_prod_type,
    linked, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq, weight]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl μ _ _ Finset.sum_comm
  intro hk hP
  classical
  obtain ⟨«W»,ok,cost⟩ : ∃ «W» : Web ..,
    (Q z W.Ok z ↔ spt.core.Ok G spt.fst t z ∧ linked t G spt.snd t z) ∧
    Q f W.cost f =
      spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  obtain ⟨W₁,ok₁,c₁⟩ := (⟨ν e let d := spt.core.strand e
    .«mk» d.d _ _ G spt.lift t d.la <| spt.lift t d.lb⟩ : Web ..).add (e := spt.q.e12) ⟨t.u, _, _,
      ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,ok₂,c₂⟩ := W₁.add (e := spt.q.e34) ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,ok₃,c₃⟩ := W₂.add (e := spt.q.e23) ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,ok₄,c₄⟩ := W₃.add (e := spt.q.e14) ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, ν z J, ν f J⟩
  simp  [ok₄,ok₃,ok₂,ok₁,and_assoc]
  rfl
  simp  [c₄,c₃,c₂,c₁,Quad.horiz,Quad.vert,mul_add,add_assoc]
  rfl
  refine ⟨.«mk» _ «W» _ <| by
    obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
    have hg : Separable ν z P.g <| spt.fst t z :=
      names «S» x y P.sep «S» Res spt.fst <| spt.fst ..
    exact hg.mul <| (spt.lift t spt.la |>.pair ha |>.post ν r t.t₁ r.1 r.2.1
        r.2.2).separable.mul
      (X spt.lift t spt.lb pair hb |>.post ν r t.t₂ r.1 r.2.1 r.2.2).separable |>.mul
          (V X spt.lift t spt.lc pair hc post ν r t.t₃ r.1 r.2.1 r.2.2).separable |>.mul
            (V X spt.lift t spt.ld pair hd post ν r t.t₄ r.1 r.2.1 r.2.2).separable,receipt J J
                J,J,ν x J⟩
  change Fintype.card (P.Ω.el × Tuple t) ≤ _
  rw [Fintype.card_prod]
  apply X Nat.mul_le_mul_right _ hP.card trans
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  apply Nat.pow_le_pow_right
  decide
  rw [add_mul]; have := t.width; omega
  intro z
  change |spt.newKernel ..| ≤ _
  rw [newKernel, abs_mul]
  refine (mul_le_of_le_one_right F abs_nonneg _ <| by
    have mul {a b : ℤ} (h : |a| ≤ 1) (g : |b| ≤ 1) : |a*b| ≤ 1
    grind
    exact mul G mul G mul Res t.bound₁ Res t.bound₂ Res t.bound₃ <| t.bound₄ ..).trans
    <| V hP.weight _ trans <| pow_le_pow_right₀ (by decide) <| Nat.mul_le_mul_right _ <| by omega
  intro i
  apply le_trans _ <| hP.load i
  rw [cost, spt.cost, (by
    grind [Quad.horiz, Quad.cross, inc, Quad.e12, Quad.e34, Quad.e13, Quad.e24] : spt.q.horiz _ =
      spt.q.cross F inc i), (by
    grind [Quad.vert, Quad.cross, inc, Quad.e23, Quad.e14, Quad.e13, Quad.e24] : spt.q.vert _ =
      spt.q.cross F inc i), ← add_mul]
  exact add_le_add le_rfl <| Nat.mul_le_mul_right _ t.width
  change W.cost _ + «k» ≤ P.web.cost _
  simpa only [cost, spt.cost, add_assoc] using add_le_add le_rfl <| spt.q.drop t.width
  change (∑ p : P.Ω.el × Tuple t,
    if W.Ok _ then P.g _ * spt.weight .. else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  erw [auxLemma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro 
  simp only [kernel, ite_mul]
  simp  [ ← ite_and]
  exact if_congr F ok _ rfl rfl
end Spot
end Polygon

/-! ## Propagating integer tests through a patch

Uncross one pair of wires at a time. The height of each polygon in
the resulting family is independent of the size of the tests. -/

open Filter

def tendsto_div_const D (hD: OVal D):= tendsto_atTop.2 ν n eventually_ge_atTop _ |>.mono k
    Nat.le_div_iff_mul_le hD |>.mpr

theorem eventually_exp a b D : OVal D → tail «w» atTop a*«w»+b ≤ eK  cap «w» D := by
  intro hD
  let d := D*2
  have hd : OVal d
  apply Nat.mul_pos hD
  decide
  filter_upwards [tendsto_div_const d hd |>.eventually
    <| eventually_ge_atTop _] with «w» h
  let n := «w»/d
  let localVal := u n
  calc
    a*«w»+b ≤ a*M d localVal+b*localVal :=
      add_le_add (Nat.mul_le_mul_left _ <| by
    rw [mul_comm,add_mul,one_mul]
    exact Nat.lt_div_mul_add hd |>.le) <| Nat.le_mul_of_pos_right _ <| by omega
    _ ≤ eK n * eK n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul F h.trans Nat.lt_two_pow_self.le Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right
      decide
      have : n = «w»/D/2 := Nat.div_div_eq_div_mul .. |>.symm
      omega

theorem div_lower «w» D : OVal D → D ≤ «w» → «w» ≤ 2*D*cap «w» D := by
  intro hD hw
  rw [mul_assoc,mul_comm D]
  have h : D ≤ «w»/D*D := Nat.le_mul_of_pos_left _ <| Nat.div_pos hw hD
  have := Nat.lt_div_mul_add (a := «w») hD
  omega
namespace Polygon
def Spans («P» : Polygon N «w» s) A d «B»   :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Bdy .. → ℤ),
    Fintype.card I ≤ eK d ∧
    (Q i Thin F t i M 100 «w» <| List.ofFn id) ∧
    (R i x |t i x| ≤ eK  M «B» «w») ∧
    ∀ f : Bdy .. → ℤ, (Q x |f x| ≤ eK  M A «w») →
      (Q i S x f x * t i x = 0) → S x f x * P.eval x = 0
variable (cross : CrossingRule)
include cross

theorem depth_lemma N «J»
    (hJ : OVal «J») (hN : N*N ≤ «J») depth :
    ∀ «C» A D, OVal D → tail «w» atTop Q s OVal s → s ≤ N →
      ∀ «P» : Polygon N «w» s, P.Small «C» → P.energy < depth * cap «w» «J» →
        P.Spans A cap «w» D M 2 B «C»  M 4 depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro «C» A D hD
    let localVal := 2*N+«C»+A+«C»
    let «R» := localVal * M 2 «J»
    filter_upwards [tendsto_div_const «J» hJ |>.eventually <| cross «R» M D 2 <| by omega,
      ih _ A M D 2 <| by omega,eventually_ge_atTop «J»,eventually_exp _ 2 D hD] with «w» hw child ge
        grows
    intro s hs hsN «P» hP hen
    let «k» := «w»/«J»
    have hk : «k» ≤ «w» := Nat.div_le_self ..
    by_cases plan : Noncrossing <| P.web.Fat «k»
    rw [add_mul] at grows
    have gd : «w»/D ≤ «w» := Nat.div_le_self ..
    refine ⟨Unit, inferInstance, _, by simpa using one_le_pow₀ <| by decide, k hP.thin
      F X Nat.mul_le_mul_right «k» hN trans Res Nat.mul_div_le hs hsN (grows.trans <|
        Nat.pow_le_pow_right (by decide) <| by omega) plan,
      μ _ x hP.eval_bound x |>.trans J, names _ _ hz hz ()⟩
    apply pow_le_pow_right₀ _ <| Nat.mul_le_mul_right «w» <| by omega
    decide
    obtain ⟨«S»⟩ : Nonempty <| P.Spot «k»
    unfold Noncrossing at plan
    push Not at plan
    obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨p,rfl,rfl,hp⟩,_⟩ := plan
    obtain ⟨a,c,«W»,la,lc,dW,okW,costW⟩ := P.web.split he
    obtain ⟨b,d,«V»,lb,ld,_,okV,costV⟩ := W.split (by rwa [dW p ν e ab.ne
        <| congrArg _ e.symm] : «k»
      ≤ W.d p)
    refine .intro ⟨.«mk» _ _ _ _ ab bc cd p.lt, a,b,c,d,la,lb,lc,ld,«V»,ν z J,ν f J⟩
    rw [okW,okV,and_assoc,@and_comm <| b z = d z]
    change _ = _ + «k» * (f e + f p)
    grind
    obtain ⟨r,t,hr,test⟩ := hw
    choose «Q» hQ drop eq using ν i S.child F t i hk hP
    rw [Nat.succ_mul] at hen
    choose I fin v hc ht hb htest using ν i child s hs hsN _ F hQ i
      <| Nat.add_lt_add_iff_right.mp <| drop i |>.trans_lt hen
    refine ⟨Sigma I, inferInstance, _, J, ν p ht p.1 p.2, J, J⟩
    rw [Fintype.card_sigma]
    apply (Finset.sum_le_sum μ i _ hc i).trans
    simp
    apply Nat.mul_le_mul_right _ hr |>.trans
    rw [← pow_add]
    let localVal'' := «k»/M D 2
    have kd : localVal'' ≤ «w»/M D 2 := Nat.div_le_div_right hk
    apply Nat.pow_le_pow_right <| by decide
    change localVal''+_ ≤ _
    rw [← Nat.div_div_eq_div_mul «w»] at kd ⊢
    omega
    grind
    intro f hf zero
    have pull («u» : P.All.el → ℤ) :
        ∑ z : Bdy .. × P.Ω.el, f z.1 * S.kernel z * «u» z =
          S x f x * S y S.kernel (x,y) * «u» (x,y)
    simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    rfl
    simp_rw [S.eval_test]
    rw [← pull]
    apply test ..
    let localVal' := «C»*«w»
    refine (Finset.sum_le_sum (g := k eK  M A «w» * eK localVal') μ z _ J).trans J
    simp
    refine mul_le_mul F hf _ J F abs_nonneg _ <| by positivity
    unfold Spot.kernel
    split
    exact hP.weight _
    simp
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,card_bdy]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast G Nat.mul_le_mul G Nat.pow_le_pow_right (by
      decide) G Nat.mul_le_mul_left _ hsN hP.card :
      T M eK M M 2 «w» s F Fintype.card P.Ω.el ℤ ≤ eK M M 2 «w» N * eK localVal')
          <| by positivity).trans
    simp  [← pow_add]
    apply pow_le_pow_right₀ <| by decide
    rw [show «R»*«k» = localVal*M M 2 «J»  «k» from mul_assoc ..]
    exact le_trans (le_of_eq <| by ring) <| Nat.mul_le_mul_left _ <| div_lower «w» «J» hJ ge
    intro i
    have h := htest i f hf (zero ⟨i,·⟩)
    simp_rw [eq] at h
    exact pull _ |>.trans h

theorem straighten N «C» :
    E «B» Q A tail «w» atTop Q s OVal s → s ≤ N →
      ∀ «P» : Polygon N «w» s, P.Small «C» → P.Spans A cap «w» 2 «B» := by
  let localVal := N*N
  let «J» := u localVal
  have hJ : OVal «J» := Nat.succ_pos _
  let «cap» := localVal * 32 * N*N
  let localVal' := 2*«J»
  use 2*B «C»  M 4 u M «cap» localVal'
  intro A
  filter_upwards [depth_lemma cross N «J» hJ F Nat.le_succ _ _
    «C» A 2 <| by decide, eventually_ge_atTop «J»] with «w» h hw
  intro s hs hsN «P» hP
  exact h s hs hsN «P» hP <| calc
    _ ≤ localVal * M M 32 «w»  localVal := energy_le P.web hP.load
    _ = «cap»*«w» := by ring
    _ ≤ «cap»*localVal' * cap «w» «J» := by
      simpa only [mul_assoc «cap»] using Nat.mul_le_mul_left _ <| div_lower «w» «J» hJ hw
    _ < _ := Nat.mul_lt_mul_of_pos_right F Nat.lt_succ_self _ <| Nat.div_pos hw hJ
