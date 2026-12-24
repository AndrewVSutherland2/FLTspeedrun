import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
noncomputable section
section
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

section

structure _root_.Patch.Network «V» where
  graph : Map «V»
  rule : «V» → LocalRule
abbrev _root_.Patch.Signal := ℕ × ℕ
section
variable {«V» «W»}
variable (A : Patch.Network «V»)
abbrev _root_.Patch.Network.States := Q v A.rule v |>.state
abbrev _root_.Patch.Network.msg : A.States → Dart «V» → Patch.Signal := A.rule.messages
def _root_.Patch.Network.weight (s : A.States)  := ∏ᶠ v, V A.rule v wt F s v

@[mk_iff Patch.Network.legal] structure _root_.Patch.Network.Legal (A : Patch.Network «V») (l :
    List _) s
    x  where
  flip d : d ∉ l → A.msg s F A.graph.flip d = X A.msg s d swap
  boundary : l.map F A.msg s = x

open Classical in
def _root_.Patch.Network.eval l x  :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure _root_.Patch.Network.Good (A : Patch.Network «V») (l : List _)  where
  nodup : l.Nodup
  stub d : d ∈ l → A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting  -/

abbrev _root_.Dart.left : Dart «V» → Dart («V» ⊕ «W») := Sum.inl.onDart
abbrev _root_.Dart.right : Dart «W» → Dart («V» ⊕ «W») := Sum.inr.onDart

structure _root_.Patch.Network.Joint (A : Patch.Network «V») («B» : Patch.Network «W») l
    «p» r q t  where
  first : A.Good <| l ++ «p»::r
  second : B.Good <| q::t
section
open Classical
variable {A : Patch.Network «V»} {«B» : Patch.Network «W»} {l r «p» q t}
    («J» : A.Joint «B» l «p» r q t)
def _root_.Patch.Network.Joint.legs (_ : A.Joint «B» l «p» r q t)  := l.map Dart.left ++ t.map
    Dart.right ++ r.map Dart.left

def _root_.Patch.Network.Joint.swap (_ : A.Joint «B» l «p» r q t) : Dart («V» ⊕ «W») → Dart («V» ⊕
    «W»)
  | fee F .inl v i => if fee v i = «p» then q.right else Dart.left F A.graph.flip fee v i
  | fee F .inr «w» i => if fee «w» i = q then p.left else Dart.right F B.graph.flip fee «w» i

theorem _root_.Patch.Network.Joint.darts {«P»: Dart («V» ⊕ «W») → Prop}: (Q d «P» d) ↔ (Q d «P» <|
    Dart.left d) ∧ Q d «P»
    <| Dart.right d :=
 by simp

def _root_.Patch.Network.Joint.graft : Patch.Network <| «V» ⊕ «W» := ⟨mk J.swap by
    rw [Function.Involutive, Patch.Network.Joint.darts]
    constructor
    intro d
    by_cases h : d = «p» <;> simp [h, Patch.Network.Joint.swap,
      A.graph.involutive.eq_iff, J.first.stub ..]
    intro d
    by_cases h : d = q <;> simp [h, Patch.Network.Joint.swap,
      B.graph.involutive.eq_iff, J.second.stub ..], Sum.elim A.rule B.rule⟩

theorem _root_.Patch.Network.Joint.left_mem d : d.left ∈ J.legs ↔ d ∈ l ++ «p»::r ∧ d ≠ «p» := by
  have := List.nodup_cons.mp F List.nodup_middle.mp J.first.nodup
  simp [Patch.Network.Joint.legs]
  grind

theorem _root_.Patch.Network.Joint.right_mem d : d.right ∈ J.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have := List.nodup_cons.mp J.second.nodup
  simp [Patch.Network.Joint.legs]
  grind

/-- Only the two grafted darts acquire a new matching condition.
The conditions in opposite directions coincide since `op` is involutive. -/
theorem _root_.Patch.Network.Joint.matches_iff {α : Type} (m : Dart _ → α) {op } (hi :
    Function.Involutive op) :
    (∀ d ∉ J.legs , m F J.graft.graph.flip d = op F m d) ↔
      (∀ d ∉ l ++ «p»::r , m w Dart.left A.graph.flip d = op F m d.left) ∧
      (∀ d ∉ q::t , m w Dart.right B.graph.flip d = op F m d.right) ∧
      m p.left = op F m q.right := by
  rw [Patch.Network.Joint.darts]
  simp only [J.left_mem, J.right_mem, Patch.Network.Joint.graft, Patch.Network.Joint.swap]
  have := hi F m q.right
  grind

theorem _root_.Patch.Network.Joint.good [Finite «V»] [Finite «W»] : J.graft.Good J.legs := ⟨by
    rw [Patch.Network.Joint.legs, List.append_assoc, List.perm_append_comm_assoc .. |>.nodup_iff, ←
        List.map_append]
    apply (List.nodup_cons.mp J.second.nodup).2.map (Sum.inr_injective.prodMap
        Function.injective_id) K append (List.nodup_cons.mp <|
      List.nodup_middle.mp J.first.nodup).2.map (Sum.inl_injective.prodMap Function.injective_id)
    simp [List.Disjoint, Dart.left, Dart.right, Function.onDart], by
    rw [Patch.Network.Joint.darts]
    simp only [J.left_mem, J.right_mem, Patch.Network.Joint.graft, Patch.Network.Joint.swap]
    have := J.first.stub
    have := J.second.stub
    grind, by
    intro «u» hu
    let receipt hL hR h := J.matches_iff «u» neg_neg hu.neg
    have : B.graph.Flow _ <| «u» ∘ Dart.right := ⟨ν «w» hu.sum _, hR⟩
    rw [(by
      let := Fintype.ofFinite «V»
      let := Fintype.ofFinite «W»
      simp only [Map.totalArea_eq,Fintype.sum_sum_type]
      rfl: Function.totalArea «u» = Function.totalArea J W «u» Dart.left + Function.totalArea
          J W «u» Dart.right), J.first.disk _
        ⟨ν v hu.sum _, hL⟩, J.second.disk _ this]
    simp only [List.map_append, List.map_cons, List.map_map, Patch.Network.Joint.legs]
    have := this.boundary_sum J.second.nodup J.second.stub
    rw [Map.area_cons, Map.area_append, Map.area_cons, List.append_assoc,
      Map.area_append, Map.area_append, List.sum_append]
    have : V t.map J W «u» Dart.right sum = _ := this.eq_neg_of_add_eq_zero_right.trans h.symm
    simp [this, Function.comp_apply, h]
    ac_rfl, by
    have h x : J.graft.graph.Reach F .inl «p».1 x
    cases x
    apply J.first.preconn .. |>.map
    intro d
    by_cases hd : d = «p»
    subst d
    rw [J.first.stub «p» <| by simp]
    simpa [Patch.Network.Joint.graft, Patch.Network.Joint.swap, hd] using J.graft.graph.reach_flip
        d.left
    have := J.graft.graph.reach_flip p.left
    simp [Patch.Network.Joint.graft,Patch.Network.Joint.swap] at this
    refine this.trans <| J.second.preconn .. |>.map Sum.inr ν d J
    by_cases hd : d = q
    subst d
    rw [J.second.stub q <| by simp]
    simpa [Patch.Network.Joint.graft, Patch.Network.Joint.swap, hd] using J.graft.graph.reach_flip
        d.right
    exact μ x y h x K symm.trans h y⟩

def _root_.Patch.Network.Joint.split : J.graft.States ≃ A.States × B.States :=
    Equiv.sumPiEquivProdPi _

theorem _root_.Patch.Network.Joint.eval_graft [Finite «V»] [Finite «W»] {I : Type} [Fintype I]
    (label : I → Patch.Signal) (inj : label.Injective) (hb : Q s B.msg s q ∈ Set.range label)
    {x y } (hx : x.length = l.length) (hy : y.length = t.length) z :
    J.graft.eval J.legs (x ++ y ++ z) =
      S i A.eval (l ++ «p»::r) (x ++ V label i swap :: z) *
        B.eval (q::t) (label i :: y) := by
  let := Fintype.ofFinite «V»
  let := Fintype.ofFinite «W»
  let := Fintype.ofFinite A.States
  let := Fintype.ofFinite B.States
  let := Fintype.ofFinite J.graft.States
  simp only [Patch.Network.eval, finsum_eq_sum_of_fintype, Fintype.sum_mul_sum, ←
      Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply J.split.sum_equiv
  intro s
  obtain ⟨i,hi⟩ := hb _
  rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  let := J.split s
  simp only [hi, (by
    simp only [Patch.Network.legal, J.matches_iff _ Prod.swap_swap]
    simp only [Patch.Network.Joint.legs, List.map_append, List.map_cons, List.map_map]
    rw [List.append_eq_append_iff_of_size_eq_left <| by grind,
      List.append_eq_append_iff_of_size_eq_left <| by grind,
      List.append_eq_append_iff_of_size_eq_left <| by grind]
    simp only [List.cons.injEq]
    tauto : J.graft.Legal J.legs s (x ++ y ++ z) ↔
      A.Legal (l ++ «p»::r) this.1
        (x ++ X B.msg this.2 q swap :: z) ∧
      B.Legal (q::t) this.2 (B.msg
 .. :: y)), Patch.Network.weight, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rw [ite_mul, MulZeroClass.zero_mul, mul_ite, MulZeroClass.mul_zero,  ite_and]
  rfl
  intro j _ hj
  rw [ite_eq_right <| show ¬ B.Legal .. from J, MulZeroClass.mul_zero]
  exact ν h hj p inj (List.cons.inj h.boundary).1.symm.trans hi.symm
end

/-! ## Becoming a piece  -/

variable (A : Patch.Network «V»)

end

/-!
## Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

/-- Bounded signal. -/
abbrev _root_.Nat.Msg «w» := «w».crossingLabel × Nat.crossingLabel «w»

/-- Inputs on a list of boundary legs. -/
abbrev _root_.Nat.Bdy «w» s := Fin s → Nat.Msg «w»
variable {«w» s}
def _root_.Nat.Msg.patchSend : Nat.Msg «w» → Patch.Signal := ν a fee a.1 a.2
def _root_.Nat.Bdy.patchEncode (x : Nat.Bdy «w» s)  := Nat.Msg.patchSend ∘ x
variable (i : Nat.crossingLabel «w»)
def _root_.Nat.crossingLabel.patchDiag : Patch.Signal := fee i i

theorem _root_.Patch.send_inj : Function.Injective <| @Nat.Msg.patchSend «w» := by
  rintro ⟨⟩ ⟨⟩
  simp [Nat.Msg.patchSend, Fin.ext_iff]
theorem _root_.Patch.diag_inj : Function.Injective <| @Nat.crossingLabel.patchDiag «w» := J P
    e Fin.ext <| congrArg Prod.fst e
def _root_.Nat.Fits «w»  (x : Patch.Signal)  := x.1 < J B «w» ∧ x.2 < J B «w»

theorem _root_.Nat.Fits.mono {d x } : d.Fits x → d ≤ «w» → «w».Fits x :=
  μ h hd let := hd.pow_le_pow_right <| by decide
  mk F h.1.trans_le this h.2.trans_le this
theorem _root_.Patch.fits_diag : «w».Fits i.patchDiag := .intro i.isLt i.isLt
theorem _root_.Patch.fits_send (a : «w».Msg) : «w».Fits a.patchSend := mk a.1.isLt a.2.isLt
section
def _root_.Port.nodePort : Port → Dart Unit := ν «p» fee () «p»
def _root_.Nat.nodeLegs («k» : ℕ)  := List.ofFn Port.nodePort |>.take «k»

@[simp] theorem _root_.Patch.Node.mem_legs {«k» } «p» :
    Port.nodePort «p» ∈ «k».nodeLegs ↔ p.val < «k»
    := by
  simp only [Nat.nodeLegs, List.mem_take_iff_getElem, List.getElem_ofFn, Port.nodePort,
      Prod.mk.injEq,
     Fin.ext_iff]
  simp
variable {α} [Finite α] (f : α → List Patch.Signal) (g)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def _root_.Function.nodeBox : Patch.Network Unit := ⟨mk id k rfl, k .«mk» α (μ a «p» (f
    a)[p.val]?.getD (0, 0)) g⟩

theorem _root_.Patch.Node.good «k» : Function.nodeBox f g K Good Nat.nodeLegs «k» :=
    ⟨(List.nodup_ofFn.mpr cap congrArg Prod.snd).sublist <| List.take_sublist .., cap rfl, by
    intro «u» hu
    rw [Function.totalArea, finsum_unique]
    change List.mapArea (List.ofFn Port.nodePort |>.map «u») = _
    rw [← List.take_append_drop «k» <| List.ofFn Port.nodePort, List.map_append, (by
      refine List.eq_replicate_iff.mpr ⟨by simp, μ _ hx J⟩
      obtain ⟨_,h,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp h
      rw [List.getElem_ofFn]
      apply P hu.zero rfl
      simp : (List.ofFn Port.nodePort |>.drop «k»).map «u» = List.replicate C 4 «k» 0),
          Map.area_append]
    simp [Nat.nodeLegs], by tauto⟩

theorem _root_.Patch.Node.small {b } (hc : Nat.card α ≤ J B b)
    (hf : Q a J Local x F f a Nat.Fits b x)
    (hg : Q a |g a| ≤ 1) v : V V f.nodeBox g rule v Small b := by
  have fit a («p» : Port) : Nat.Fits b <| (f a)[p.val]?.getD (0,0)
  by_cases h : p.val < V f a length
  grind
  rw [List.getElem?_eq_none <| by omega]
  use b.two_pow_pos, b.two_pow_pos
  use hc, μ a «p» fit .. |>.1, μ a «p» fit .. |>.2, hg

theorem _root_.Patch.Node.eval {«k» } (hk : «k» ≤ 4) (hl : Q a V f a length = «k») (hf :
    f.Injective) a :
    V f.nodeBox g eval «k».nodeLegs F f a = g a := by
  let := f.nodeBox g
  have eq s : «k».nodeLegs.map F this.msg s = f F s ()
  apply List.ext_getElem
  simp [Nat.nodeLegs,hk.min_eq_left]
  grind
  intro i h h'
  simp only [List.getElem_map, Nat.nodeLegs, List.getElem_take, List.getElem_ofFn]
  change (f _)[i]?.getD _ = _
  grind
  let : this.States := k a
  rw [Patch.Network.eval, finsum_eq_single .., ite_eq_left <| by
  refine mk J eq this
  rintro ⟨⟨⟩,«p»⟩ hp
  change (f a)[p.val]?.getD _ = V (f a)[p.val]?.getD _ swap
  simp [List.getElem?_eq_none (by
      simpa [hl] using show p.nodePort ∉ «k».nodeLegs from hp : V f a length ≤
    p.val)], Patch.Network.weight, finprod_unique]
  rfl
  intro t ht
  exact ite_eq_right ν h ht <| funext fun | () => hf <| eq t |>.symm.trans h.boundary
end
variable {d}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def _root_.List.Decoder (l : List s.Fin) («M» : «w».Bdy s → Nat.crossingLabel d → ℤ)  :=
  ∃ («V» : Type) (_ : Finite «V») (A : Patch.Network «V») («p» : Dart «V») (t : List _),
    A.Good («p»::t) ∧
    (Q v A.rule v K Small 3*d + 2*«w») ∧
    (Q a A.msg a «p» ∈ w Set.range @Nat.crossingLabel.patchDiag d) ∧
    (Q a J Local d t «w».Fits G A.msg a d) ∧
    t.length = l.length ∧
    Nat.card «V» + 1 ≤ 2*l.length ∧
    Q x Q i A.eval («p»::t) (i.patchDiag :: l.map x.patchEncode) = «M» x i
section

variable {l r} {L «R» : «w».Bdy s → Nat.crossingLabel d → ℤ}

end
variable (t : Nat.Piece s)

/-- All boundary values of a decoder are bounded, even when its internal width is larger. -/
def _root_.Nat.Piece.supported «w»   := Q x (¬ Q i Nat.Fits «w» <| x i) → t.eval x = 0
def _root_.Nat.Piece.small «w» b   := Q v t.rule v |>.Small b ∧ t.supported «w»

section

variable {L : «w».Bdy s → Nat.crossingLabel d → ℤ}

end

/-! ## Cut compression  -/

def _root_.List.patchSplice (l : List s.Fin) (x y : «w».Bdy s) : «w».Bdy s := ν i if i ∈ l then x i
    else y i
section
variable (τ : «w».Bdy s → ℤ) (d : ℕ)

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def _root_.Function.Spanned l  :=
  ∃ rep : d.crossingLabel → Nat.Bdy .., Q x ∃ c : FnZ d.crossingLabel,
    (Q i |c i| ≤ 1) ∧ Q z τ G l.patchSplice x z = S i τ W List.patchSplice l F rep i z * c i

def _root_.Function.Thin l  :=
  ∃ (rep : d.crossingLabel → Nat.Bdy ..) («M» : Nat.Bdy .. → FnZ d.crossingLabel),
    List.Decoder l «M» ∧ Q x Q z τ G l.patchSplice x z = S i τ G l.patchSplice F rep i z * «M» x i
end
variable {τ : «w».Bdy s → ℤ}

def _root_.Nat.Piece.term  (x : «w».Bdy s)  := J B t.e * T F t.eval x.patchEncode ℝ

theorem _root_.Function.Thin.expand (h : τ.Thin d F List.ofFn id) e n (hb : Q x |τ x| ≤ J B n) :
    ∃ t : Fin u n → s.Piece, (Q «k» t «k» |>.small «w» <| 3*d + 2*«w») ∧
      (Q «k» V t «k» e = e + k.val) ∧
      Q x J B e * τ x = S «k» V t «k» term x := by
  let mk a receipt «M» hM eq := h
  have dig x : |x| ≤ J B n → ∃ g : Fin u n → ℤ, (Q i |g i| ≤ 1) ∧ x = S i J B
    i.val
    * g i
  clear hb
  intro hx
  induction n generalizing x
  use x
  simpa
  rename_i ih
  let receipt g hg eq := ih J C x 2 <| by rw [abs_le] at *; omega
  use Fin.cons (x % 2) g
  constructor
  simp [Fin.forall_fin_succ, hg]
  rw [abs_le]
  omega
  rw [Fin.sum_univ_succ]
  simp  [ pow_succ', mul_assoc, ← Finset.mul_sum]
  omega
  choose g hg eg using ν i dig w τ a i eK hb
  have fin («k» : Fin u n) :
    ∃ t : s.Piece, t.e = e + k.val ∧ t.small «w» B M 3 d M 2 «w» ∧
      Q x t.eval x.patchEncode = S i g i «k» * «M» x i
  let g := J F g «k»
  let := e + k.val
  let receipt «V» _ receipt A «p» receipt t ha receipt sa ma mk ba receipt ht hn hL := hM
  simp at  hn hL
  let f (i : d.crossingLabel) := [i.patchDiag]
  let «J» : V f.nodeBox g Joint A [] .. := mk F P Patch.Node.good 1 ha
  have toP {s «w» l} (h : J.graft.Good l) (hl : l.length = s) (hw : Q v J.graft.rule v |>.Small
      «w») (hn : Nat.card _ ≤ 3*s) : ∃ t : s.Piece, t.e = this ∧ Q v t.rule v |>.Small «w» ∧
      Q x t.eval x = J.graft.eval l F List.ofFn x
  cases hl
  rw [← l.ofFn_get] at h
  use .«mk» _ hn J.graft.graph J.graft.rule _ F List.nodup_ofFn.mp h.nodup (ν i h.stub _ <|
      List.mem_ofFn.mpr mk i rfl) h.preconn h.disk this, rfl, hw
  intro
  classical
  apply finsum_congr
  intro «u»
  apply rfl.if_congr _ rfl
  simp only [Patch.Network.legal, ← List.ofFn_getElem_eq_map, List.ofFn_inj, funext_iff,
      List.mem_iff_get]
  exact ⟨ν h mk h.flip h.leg, (by tauto)⟩
  let mk «u» receipt hu su he := toP J.good (by simp [Patch.Network.Joint.legs, ht]) G
      Sum.rec (by
    apply P P Patch.Node.small (by tauto)
    simpa   using Nat.pow_le_pow_right (by decide) <| by omega
    intro i b hb
    obtain rfl := List.mem_singleton.mp hb
    apply Patch.fits_diag _ |>.mono
    omega) sa (by simp ; omega : Nat.card _ ≤ 3*s)
  refine receipt «u» hu mk (mk su J) ν x J
  intro x hx
  rw [he]
  refine finsum_eq_zero_of_forall_eq_zero ν a ite_eq_right ν h hx ν i J
  have : x i ∈ List.ofFn x := List.mem_ofFn.mpr mk i rfl
  rw [← h.boundary] at this
  simp [Patch.Network.Joint.legs] at this
  let mk «p» receipt q hp e := this
  exact e ▸ ba J receipt J.split a _ hp
  rw [he, ← List.nil_append <| List.ofFn _, ← List.append_nil <| [] ++ _,
    J.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj ma rfl <| by simp [ht]]
  congr with i
  rw [hL]
  congr
  exact P Patch.Node.eval (by decide : 1 ≤ 4) J k rfl (J P e Patch.diag_inj F List.cons.inj
      e) i
  choose t ht st et using fin
  use t, st, ht
  intro x
  have := eq x x
  unfold List.patchSplice at this
  simp [eg, Finset.sum_mul] at this
  rw [this, Finset.sum_comm]
  simp [Finset.mul_sum,Nat.Piece.term,ht, zpow_add₀ _,et,mul_assoc]

theorem _root_.LE.le.spanned_of_small_family {l} {I : Type} [Fintype I] (a : I → Nat.Bdy ..) :
    Fintype.card I
    ≤ J B d → (Q x ∃ c : FnZ I,
      (Q i |c i| ≤ 1) ∧ Q z τ G l.patchSplice x z = S i τ G l.patchSplice F a i z * c i) →
          τ.Spanned d l :=
  by
  intro hI h
  obtain ⟨f⟩ : Nonempty <| I ↪ d.crossingLabel := Function.Embedding.nonempty_of_card_le <| by
    simpa
  use Function.extend f a Inhabited.default
  intro x
  let receipt c hc ec := h x
  refine ⟨Function.extend f c 0, ν j J, ν z J⟩
  simp [Function.extend]
  split <;> grind
  rw [ec]
  refine f.injective.sum_of_injective f _ _ (by simp_all) ν i J
  simp_all
  rw [f.injective.extend_apply, f.injective.extend_apply]

theorem _root_.Patch.card_bdy : Fintype.card F «w».Bdy s = J B  M M 2 «w»  s := by
  simp only [ Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    two_mul, pow_mul, pow_add]
end
section

variable {«w» s }

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/
variable (chord : ℕ → ℕ → Prop)

def _root_.Function.Noncrossing :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def _root_.Nat.patchAllowed a b   :=
  Q i Q j chord i j → ¬ (a < i ∧ i < b ∧ b < j) ∧ ¬ (i < a ∧ a < j ∧ j < b)
variable {chord a b }

/-- Boundary list over [a,b). -/
def _root_.Nat.patchInterval (s a b : ℕ) : List s.Fin := List.ofFn id |>.take b |>.drop a

theorem _root_.Patch.mem_interval i : i ∈ Nat.patchInterval s a b ↔ a ≤ i.val ∧ i.val < b := by
  simp only [Nat.patchInterval, List.mem_drop_iff_getElem, List.getElem_take, List.getElem_ofFn,
    id_eq, Fin.ext_iff, List.length_take, List.length_ofFn]
  constructor
  intro receipt j h e; omega
  intro
  use i.val-a
  simp_all

theorem _root_.LT.lt.thin_noncrossing {τ : Nat.Bdy «w» s → ℤ} {d N } : chord.Noncrossing → OVal s →
    s ≤ N →
    (Q i Q j chord i j → j < N) → (Q a Q b a.patchAllowed chord b → τ.Spanned d G s.patchInterval a
        b) →
    τ.Thin d F List.ofFn id :=
  by
  have fork {l r} : τ.Thin d l → τ.Thin d r → l.Disjoint r → τ.Spanned d (l ++ r) →
    τ.Thin d (l ++ r)
  intro ⟨a,L,receipt «V» _ receipt A «p» receipt t ha receipt sa ma mk ba receipt ht hn hL,eL⟩
    ⟨b,«R»,receipt «W» _ receipt «B» q receipt «u» hb receipt sb mb mk bb receipt hu hn' hR,eR⟩ hd
        mk rep h
  choose g hg eg using μ i j h G l.patchSplice F a i F b j
  refine receipt rep (μ x «k» S i (S j g i j «k» * «R» x j) * L x i) mk J μ x z J
  let f (a : d.crossingLabel × d.crossingLabel × d.crossingLabel) := [a.1.patchDiag,
      a.2.1.patchDiag, a.2.2.patchDiag]
  let «J» : (f.nodeBox ν a g a.2.1 a.2.2 a.1).Joint «B» [Port.nodePort 0, Port.nodePort 1] .. := mk
      F P Patch.Node.good 3 hb
  let r' := u.map (Dart.right («V» := Unit)) ++ []
  let I : J.graft.Joint A [Dart.left _] _ r' .. := .«mk» J.good ha
  refine ⟨_, inferInstance, I.graft, Dart.left w Dart.left Port.nodePort 0, t.map Dart.right ++
      r'.map Dart.left,
    by exact I.good, Sum.rec G Sum.rec (by
    apply P P Patch.Node.small k hg ..
    simp [← pow_add]
    apply Nat.pow_le_pow_right
    decide
    omega
    intro a b hb
    simp [f] at hb
    rcases hb with rfl|rfl|rfl <;> exact Patch.fits_diag _ |>.mono <| by omega) sb sa, J, J, by
     simp
      [r',ht,hu], J, J⟩
  intro a
  use a w .inl .inl () |>.1
  rfl
  intro a d hd
  simp [r'] at hd
  rcases hd with ⟨_,_,hi,rfl⟩|⟨_,_,hi,rfl⟩
  exact ba J receipt I.split a _ hi
  exact bb J receipt J.split J mk I.split a _ hi
  simp
  omega
  intro x «k»
  simp
  change I.graft.eval I.legs ([«k».patchDiag] ++ l.map _ ++ r.map _) = _
  rw [I.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj ma rfl <| by simp [ht]]
  congr with i
  rw [hL]
  congr
  change J.graft.eval J.legs ([«k».patchDiag, i.patchDiag] ++ r.map _) = _
  rw [← List.append_nil <| [_, _] ++ _, J.eval_graft Nat.crossingLabel.patchDiag Patch.diag_inj mb
      rfl <|
      by simp [hu]]
  congr with j
  rw [hR]
  congr
  apply P Patch.Node.eval (by decide : 3 ≤ 4) J k rfl _ («k»,i,j)
  simp [Function.Injective, f, Patch.diag_inj.eq_iff]
  simp  [Finset.mul_sum]
  rw [show List.patchSplice _ x z = l.patchSplice x G r.patchSplice x z
      by grind [List.patchSplice], eL]
  conv_rhs => rw [Finset.sum_comm]
  congr with i
  rw [show P l.patchSplice = r.patchSplice x G l.patchSplice F a i z
      by grind [List.patchSplice,List.Disjoint], eR]
  simp  [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  congr with j
  rw [show P r.patchSplice = List.patchSplice (l ++ r) G l.patchSplice F a i F b j z
      by grind [List.patchSplice,List.Disjoint], eg]
  simp  [Finset.sum_mul, mul_assoc]
  intro hplan hs hsN hc hspan
  suffices ∀ n a b, a < s → a < b → b-a ≤ n → a.patchAllowed chord b →
      τ.Thin d G s.patchInterval a b by
    simpa [Nat.patchInterval, List.take_of_length_le (by
        simpa : V List.ofFn F @id s.Fin length ≤ N)] using this N 0 N hs F hs.trans_le hsN le_rfl
            names i j hij by grind
  intro n
  induction n
  omega
  rename_i n ih
  intro a b ha hab hlen h
  have span := hspan a b h
  by_cases hspl : u a < b
  classical
  let «P» m := m = u a ∨ chord a m
  let m := Nat.findGreatest «P» <| b-1
  have ham : a < m := Nat.le_findGreatest (by omega) <| .inl rfl
  have hl : a.patchAllowed chord m
  intro i j hij
  rcases (Nat.findGreatest_spec (by omega) <| .inl rfl : «P» m) with e|e
  omega
  exact mk (ν h P P hplan h.1 h.2.1 h.2.2 e hij) ν h P P hplan h.1 h.2.1 h.2.2 hij e
  have hmb : m < b
  have : m ≤ b-1 := Nat.findGreatest_le _
  omega
  have hR : m.patchAllowed chord b
  intro i j hij
  have : i = a → j < b → j ≤ m := by
    rintro rfl hj
    exact Nat.le_findGreatest (by omega) hij
  grind [Nat.patchAllowed]
  have h₁ := ih a m ha ham (by omega) hl
  have := List.drop_take_append_drop F V List.ofFn F @id s.Fin take b a <| m-a
  rw [List.take_drop, Nat.add_sub_of_le ham.le, List.take_take, hmb.le.min_eq_left] at this
  rw [show Nat.patchInterval .. = Nat.patchInterval .. ++ Nat.patchInterval .. from
      this.symm] at span ⊢
  by_cases hm : m < s
  apply fork h₁ (by grind) _ span
  intro
  grind [Patch.mem_interval]
  rwa [show s.patchInterval m b = [] by simp [Nat.patchInterval]; omega, List.append_nil]
  let mk «k» hk := List.length_eq_one_iff.mp (by
    simp [Nat.patchInterval]; omega : (Nat.patchInterval s a
      b).length = 1)
  rw [hk] at span ⊢
  let mk rep h := span
  choose g hg he using ν a h k a
  refine receipt rep (μ x i g F x «k» i) mk J μ x z J
  let f («p» : «w».Msg × d.crossingLabel) := [«p».2.patchDiag, «p».1.patchSend]
  refine ⟨Unit, inferInstance, f.nodeBox g.uncurry, _, _,
    P Patch.Node.good 2, P Patch.Node.small J (J) k hg ..,
    ν a by
    use a () |>.2
    rfl, J, rfl, by simp, μ x i J⟩
  simp [← pow_add]
  apply Nat.pow_le_pow_right
  decide
  omega
  intro a b hb
  simp [f] at hb
  rcases hb with rfl|rfl
  apply Patch.fits_diag _ |>.mono
  omega
  apply Patch.fits_send _ |>.mono
  omega
  intro a d hd; exact List.mem_singleton.mp hd ▸ Patch.fits_send _
  apply P Patch.Node.eval (by decide : 2 ≤ 4) J k rfl _ fee F x «k» i
  simp [Function.Injective, f, Patch.diag_inj.eq_iff, Patch.send_inj.eq_iff]
  refine Eq.trans (J) G he F x «k» z
  congr 1
  funext
  simp +contextual [List.patchSplice]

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

abbrev _root_.Patch.Slice := FnB ℕ

structure _root_.Patch.Space where
  el : Type
  [finite : Fintype el]
  mix : Patch.Slice → el → el → el
  mix_mix «S» x y : mix «S» W mix «S» x y W mix «S» y x = x
attribute [instance] Patch.Space.finite

def _root_.Patch.Space.prod («X» Y : Patch.Space) : Patch.Space where
  el := X.el × Y.el
  mix «S» x y := (X.mix «S» x.1 y.1, Y.mix «S» x.2 y.2)
  mix_mix _  := by simp [Patch.Space.mix_mix]

def _root_.Nat.atom α [Fintype α] (i : ℕ) : Patch.Space where
  el := α
  mix «S» x y := if «S» i then x else y
  mix_mix _ _ _ := by simp_all

def _root_.Function.spaceFamily {«V» : Type} (pos : FnN «V») (α : TyOn «V») [Fintype Q v α v] :
    Patch.Space where
  el := Q v α v
  mix «S» x y v := if «S» <| pos v then x v else y v
  mix_mix _ _ _ := by simp_all
variable {«X» : Patch.Space} {α β : Type}
def _root_.Nat.patchLocal i  (f : X.el → α)  := ∀ «S» x y, f W X.mix «S» x y = if «S» i then f x
    else f y

def _root_.Patch.Slice.SeparableAt «S»  (g : FnZ X.el)  :=
  Q x Q y g W X.mix «S» x y * g W X.mix «S» y x = g x * g y
def _root_.Function.Separable (g : FnZ X.el)  := Q «S» Patch.Slice.SeparableAt «S» g
variable {i } {f : X.el → α}

lemma _root_.Nat.patchLocal.post (hf : i.patchLocal f) («p» : α → β) :
    Nat.patchLocal i J w «p» f := by
  intro «S» x y
  beta_reduce; rw [hf]; grind

lemma _root_.Nat.patchLocal.pair {g : X.el → β} : i.patchLocal f → i.patchLocal g → Nat.patchLocal
    i ν x (f x, g x) :=
  by
  intro hf hg «S» x y
  beta_reduce
  rw [hf,hg]
  grind

lemma _root_.Nat.patchLocal.separable  {g : FnZ X.el} : Nat.patchLocal i g → g.Separable := by
  intro h «S» x y
  rw [h,h]; grind

lemma _root_.Function.Separable.mul {g t : FnZ X.el} : g.Separable → t.Separable →
    Function.Separable ν x g x * t x :=
  by
  intro h «k» «S» x y
  rw [mul_mul_mul_comm,h,«k»,mul_mul_mul_comm]

/-- Sorted edge. -/
@[ext] structure _root_.Nat.Edge N where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N
variable {N }
def _root_.Nat.Edge.code : Nat.Edge N → N.Fin × N.Fin := ν e (mk _ e.le.trans_lt e.lt, .«mk» _ e.lt)

theorem _root_.Nat.Edge.inj : Function.Injective <| @Nat.Edge.code N := by
  intro
  simpa [Nat.Edge.code, Nat.Edge.ext_iff]
instance : Fintype <| Nat.Edge N := Fintype.ofInjective _ Nat.Edge.inj

theorem _root_.Patch.card_edge : Fintype.card N.Edge ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ <| @Nat.Edge.inj N
def _root_.Nat.Edge.cuts («S» : Patch.Slice) (e : Nat.Edge N)  := «S» e.src != «S» e.tgt

structure _root_.Patch.Space.Strand («X» : Patch.Space) (e : Nat.Edge N) where
  d : ℕ
  (a b : X.el → d.crossingLabel)
  la : e.src.patchLocal a
  lb : e.tgt.patchLocal b
variable {e : Nat.Edge N}
def _root_.Patch.Space.Strand.Ok (s : «X».Strand e) x   := s.a x = s.b x

def _root_.Patch.pack a b : a.crossingLabel × b.crossingLabel ≃ Nat.crossingLabel B a b :=
  by
  apply Fintype.equivOfCardEq
  simp [pow_add]

/-- Web puts a strand (possibly width zero) on every edge. -/
structure _root_.Nat.Web N «X» where
  strand : (e : Nat.Edge N) → Patch.Space.Strand «X» e
section
variable («W» : N.Web «X»)
def _root_.Nat.Web.d e := W.strand e |>.d
def _root_.Nat.Web.Ok x   := Q e W.strand e |>.Ok x
def _root_.Nat.Web.cost (f : FnN N.Edge)  := S e W.d e * f e

theorem _root_.Nat.Web.change_strand t :
    ∃ «V» : Nat.Web .., V.strand e = t ∧ ∀ «p» ≠ e , V.strand «p» = W.strand «p» := by
  classical
  use ⟨Function.update W.strand e t⟩
  simp_all

theorem _root_.Nat.Web.change_effect {«V» : Nat.Web ..}
    (rest : ∀ «p» ≠ e , V.strand «p» = W.strand «p»)
    {«k» } (hd : V V.strand e d = V W.strand e d + «k») {«P» : FnP X.el}
    (hok : Q x V V.strand e Ok x ↔ V W.strand e Ok x ∧ «P» x) :
    (Q x V.Ok x ↔ W.Ok x ∧ «P» x) ∧ Q f V.cost f = W.cost f + «k» * f e := by
  classical
  constructor
  intro x
  have eq «p» : V V.strand «p» Ok x ↔ V W.strand «p» Ok x ∧ («p» = e → «P» x)
  by_cases hp : «p» = e
  grind
  simp_all
  simp  [Nat.Web.Ok, eq, forall_and]
  have eq «p» : V.d «p» = W.d «p» + if «p» = e then «k» else 0
  grind [Nat.Web.d]
  simp [Nat.Web.cost, eq, add_mul, Finset.sum_add_distrib]

theorem _root_.Nat.Web.add (t : «X».Strand e) :
    ∃ «V» : Nat.Web .., (Q x V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      Q f V.cost f = W.cost f + t.d * f e := by
  let := W.strand e
  let receipt «V» h rest := W.change_strand ⟨_, _, _, V this.la.pair t.la post Res Patch.pack, V
      this.lb.pair t.lb post Res Patch.pack⟩
  use «V»
  apply W.change_effect rest
  grind
  rw [h]
  simp [Patch.Space.Strand.Ok, this]

/-- Read off the labels on all strands crossing the cut. -/
abbrev _root_.Nat.Web.Tag «S» := («p» : {e : N.Edge // e.cuts «S»}) → Nat.crossingLabel <| W.d «p»
variable («S»)

def _root_.Nat.Web.tag : X.el → W.Tag «S» := μ x «p» W.strand «p» |>.a x
variable {«S»}

/-- Fat strand at width k. -/
def _root_.Nat.Web.Fat «k» a b   := E e e.src = a ∧ e.tgt = b ∧ «k» ≤ W.d e
end

/-- Incidence weight for load (loops count twice). -/
def _root_.Nat.Edge.inc i  (e : N.Edge)  := (if i = e.src then 1 else 0) + if i = e.tgt then 1 else
    0
def _root_.Nat.patchBand (a b : ℕ) : Patch.Slice := ν i Decidable.decide <| a ≤ i ∧ i < b

/-- Energy per bit on a strand. -/
def _root_.Nat.Edge.potential (e : N.Edge)  := C e.tgt e.src * C N C e.tgt e.src

def _root_.Nat.patchTerminal «w» s   := Function.spaceFamily F @Fin.val s k Nat.Msg «w»
abbrev _root_.Nat.patchJoint «w» s «X» := Nat.patchTerminal «w» s |>.prod «X»

/-- Polygon with N sites and s terminals. -/
structure _root_.Nat.Polygon N «w» s where
  Ω : Patch.Space
  web : Nat.Web N <| Nat.patchJoint «w» s Ω
  g : X «w».patchJoint s Ω el → ℤ
  sep : g.Separable
section
variable {«w» s : ℕ} («P» : N.Polygon «w» s)
abbrev _root_.Nat.Polygon.All := «w».patchJoint s P.Ω

open Classical in
def _root_.Nat.Polygon.part (q : FnP P.All.el) (x : Nat.Bdy ..)  := S y if q fee x y then P.g
    fee x y else 0
def _root_.Nat.Polygon.eval := P.part P.web.Ok

structure _root_.Nat.Polygon.Small «C»  where
  card : Fintype.card P.Ω.el ≤ J B  M «C» «w»
  weight : Q z |P.g z| ≤ J B  M «C» «w»
  load : Q i P.web.cost F Nat.Edge.inc i ≤ 32*«w»
def _root_.Nat.Polygon.energy := P.web.cost Nat.Edge.potential

variable {«P» «C» }
  (h : P.Small «C»)
include h

theorem _root_.Nat.Polygon.Small.sum_bound q x :
    |P.part q x| ≤ J B  M M 2 «C»  «w» := by
  refine Finset.abs_sum_le_sum_abs .. R (Finset.sum_le_sum (g := k J B  M «C» «w») cap J).trans J
  split
  exact h.weight _
  tauto
  rw [Finset.sum_const, two_mul, add_mul, pow_add]
  apply mul_le_mul_of_nonneg_right _ <| by tauto
  exact_mod_cast h.card

end
end

/-- Four sites in increasing order. -/
structure _root_.Nat.Quad N where
  (a b c d : ℕ)
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N
variable {N «w» s «k» }
section
variable (q : Nat.Quad N)
def _root_.Nat.Quad.e13 : N.Edge := ⟨q.a, q.c, q.ab.trans q.bc, q.cd.trans q.bound⟩
def _root_.Nat.Quad.e24 : N.Edge := .«mk» q.b q.d F q.bc.trans q.cd q.bound
def _root_.Nat.Quad.e12 : N.Edge := .«mk» q.a q.b q.ab.le w q.bc.trans q.cd.trans q.bound
def _root_.Nat.Quad.e34 : N.Edge := .«mk» q.c q.d q.cd.le q.bound
def _root_.Nat.Quad.e23 : N.Edge := .«mk» q.b q.c q.bc.le <| q.cd.trans q.bound
def _root_.Nat.Quad.e14 : N.Edge := .«mk» q.a q.d w q.ab.trans q.bc.trans q.cd q.bound
variable (f : N.Edge → ℕ)
def _root_.Nat.Quad.cross := f q.e13 + f q.e24
def _root_.Nat.Quad.horiz := f q.e12 + f q.e34
def _root_.Nat.Quad.vert := f q.e23 + f q.e14

end
section
variable {«P» : Nat.Polygon N «w» s}

structure _root_.Nat.Polygon.Spot («P» : N.Polygon «w» s) «k» where
  q : N.Quad
  a : P.All.el → Nat.crossingLabel «k»
  (b c d : P.All.el → «k».crossingLabel)
  la : q.a.patchLocal a
  lb : q.b.patchLocal b
  lc : q.c.patchLocal c
  ld : q.d.patchLocal d
  core : N.Web P.All
  ok z : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost f : P.web.cost f = core.cost f + «k» * q.cross f
section
variable (spt : P.Spot «k»)
variable (z )

open Classical in
def _root_.Nat.Polygon.Spot.kernel := if spt.core.Ok z then P.g z else 0

def _root_.Nat.Polygon.Spot.test : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

def _root_.Nat.Polygon.Spot.resolved (t : «k».Term) z   := t.contract F spt.a z F spt.b z F spt.c z
    <| spt.d z

/-! Auxiliary endpoint states, in square order. -/

variable (t : «k».Term)
abbrev _root_.Nat.Term.spotColor :=
    t.u.crossingLabel × t.v.crossingLabel
abbrev _root_.Nat.Term.Tuple := t.spotColor ×
    t.spotColor × t.spotColor × t.spotColor

def _root_.Nat.Polygon.Spot.aux  :=
  V spt.q.a.atom t.spotColor prod F V spt.q.b.atom t.spotColor prod w V spt.q.c.atom t.spotColor
      prod spt.q.d.atom t.spotColor

/-- Constraints on new strands. -/
abbrev _root_.Nat.Term.spotLinked (r :
    t.Tuple)  :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def _root_.Nat.Polygon.Spot.weight z  (r : t.Tuple)  :=
  t.t₁ F spt.a z r.1.1 r.1.2 *
  t.t₂ F spt.b z r.2.1.1 r.2.1.2 *
  t.t₃ F spt.c z r.2.2.1.1 r.2.2.1.2 *
  t.t₄ F spt.d z r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon  -/

abbrev _root_.Nat.Polygon.Spot.AuxΩ := P.Ω.prod <| spt.aux t
abbrev _root_.Nat.Polygon.Spot.New := «w».patchJoint s F spt.AuxΩ t
variable (z : V spt.New t el)
def _root_.Nat.Polygon.Spot.fst : P.All.el := fee z.1 z.2.1
def _root_.Nat.Polygon.Spot.snd : t.Tuple := z.2.2

def _root_.Nat.Polygon.Spot.newKernel :=
  P.g G spt.fst t z * spt.weight t G spt.fst t z G spt.snd t z

/-- Polygon after installing one term of the crossing resolution. -/
theorem _root_.Nat.Polygon.Spot.child {«C» } : «k» ≤ «w» → P.Small «C» → ∃ «Q» : N.Polygon ..,
      Q.Small B «C» 4 ∧ Q.energy + «k» ≤ P.energy ∧
      Q x Q.eval x =
        S y spt.kernel fee x y * spt.resolved t fee x y := by
  have auxLemma z :
    spt.resolved t z = S r if t.spotLinked r then spt.weight t z r else 0
  simp only [Nat.Polygon.Spot.resolved, Nat.Term.contract, Nat.Term.Tuple, Nat.Term.spotColor,
      Fintype.sum_prod_type,
    Nat.Term.spotLinked, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq,
        Nat.Polygon.Spot.weight]
  congr with i
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact rfl.sum_congr cap Finset.sum_comm
  intro hk hP
  classical
  have up {i α} {f : P.All.el → α} : i.patchLocal f → Nat.patchLocal i (f <| spt.fst t ·) := ν h
      names «S» x
      y h «S» Res spt.fst Res spt.fst
  let := spt.snd t
  obtain ⟨ha,hb,hc,hd⟩ :
    spt.q.a.patchLocal J T this ∧
    spt.q.b.patchLocal (ν z (this z).2.1) ∧
    spt.q.c.patchLocal (ν z (this z).2.2.1) ∧
    spt.q.d.patchLocal ν z (this z).2.2.2
  tauto
  let receipt W₁ ok₁ c₁ := (⟨ν e let := spt.core.strand e
    .«mk» this.d _ _ F up this.la <|
        up this.lb⟩ : Nat.Web ..).add (e := spt.q.e12) ⟨t.u, _, _,
      ha.post Prod.fst, hb.post Prod.fst⟩
  let receipt W₂ ok₂ c₂ := W₁.add (e := spt.q.e34) ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  let receipt W₃ ok₃ c₃ := W₂.add (e := spt.q.e23) ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  let receipt «W» ok₄ c₄ := W₃.add (e := spt.q.e14) ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  have ok z : W.Ok z ↔ spt.core.Ok G spt.fst t z ∧ t.spotLinked G spt.snd t z
  simp  [ok₄,ok₃,ok₂,ok₁,and_assoc]
  rfl
  have cost this : W.cost this = spt.core.cost this + (t.u * spt.q.horiz this +
      t.v * spt.q.vert this)
  simp  [c₄,c₃,c₂,c₁,Nat.Quad.horiz,Nat.Quad.vert,mul_add,add_assoc]
  rfl
  refine ⟨.«mk» _ «W» _ <| by
    have : Function.Separable ν z P.g <| spt.fst t z :=
      names «S» x y P.sep «S» Res spt.fst Res spt.fst
    exact this.mul <| (up spt.la |>.pair ha |>.post ν r t.t₁ r.1 r.2.1
        r.2.2).separable.mul
      (V up spt.lb pair hb |>.post ν r t.t₂ r.1 r.2.1 r.2.2).separable |>.mul
          (V V up spt.lc pair hc post ν r t.t₃ r.1 r.2.1 r.2.2).separable |>.mul
            (V V up spt.ld pair hd post ν r t.t₄ r.1 r.2.1 r.2.2).separable,receipt J J
                J,J,ν x J⟩
  change Fintype.card (P.Ω.el × t.Tuple) ≤ _
  rw [Fintype.card_prod]
  apply V hP.card.mul_le_mul_right _ trans
  simp [Nat.Term.Tuple, Nat.Term.spotColor, Nat.crossingLabel, ←
      pow_add]
  apply Nat.pow_le_pow_right
  decide
  linarith [t.width]
  intro z
  change |spt.newKernel ..| ≤ _
  rw [Nat.Polygon.Spot.newKernel, abs_mul]
  refine mul_le_of_le_one_right eK abs_nonneg (by
    have mul {a b : ℤ} (h : |a| ≤ 1) (g : |b| ≤ 1) : |a*b| ≤ 1
    grind
    exact mul G mul G mul Res t.bound₁ Res t.bound₂ Res t.bound₃ Res t.bound₄) R hP.weight _ R
        pow_le_pow_right₀ (by decide) <| by linarith
  intro i
  apply le_trans _ <| hP.load i
  rw [cost, spt.cost]
  refine le_rfl.add_le_add <| le_trans (J) eK t.width.mul_le_mul_right
  rw [add_mul]
  gcongr <;> grind [Nat.Quad.horiz, Nat.Quad.vert, Nat.Quad.cross, Nat.Edge.inc, Nat.Quad.e12,
      Nat.Quad.e34, Nat.Quad.e23, Nat.Quad.e14, Nat.Quad.e13, Nat.Quad.e24]
  change W.cost _ + «k» ≤ P.web.cost _
  rw [cost, spt.cost, add_assoc]
  apply le_rfl.add_le_add
  have auxLemma e  :
    Nat.Edge.potential e = C e.tgt e.src * C N C e.tgt T e.src ℤ
  rw [Nat.Edge.potential, Nat.cast_mul, Nat.cast_sub <| Nat.sub_le .. R e.lt.le, e.le.cast_sub]
  let q := spt.q
  have := q.ab
  have := q.bc
  have := q.cd
  have := q.bound
  have : q.vert Nat.Edge.potential < q.cross Nat.Edge.potential ∧ q.horiz Nat.Edge.potential <
      q.cross Nat.Edge.potential
  simp [← Int.ofNat_lt, Nat.Quad.vert, Nat.Quad.horiz, Nat.Quad.cross, auxLemma, Nat.Quad.e23,
      Nat.Quad.e14, Nat.Quad.e13,
      Nat.Quad.e24, Nat.Quad.e12, Nat.Quad.e34]
  constructor <;> nlinarith [mul_pos (show OVal T q.c ℤ - q.b by omega) <| show OVal N - C q.d T
      q.a ℤ by omega]
  nlinarith [t.width]
  change (∑ «p» : P.Ω.el × t.Tuple,
    if W.Ok _ then P.g _ * spt.weight .. else 0) = _
  rw [Fintype.sum_prod_type]
  congr with i
  erw [auxLemma, Finset.mul_sum]
  congr with i
  simp only [Nat.Polygon.Spot.kernel, ite_mul]
  simp  [ ← ite_and]
  exact rfl.if_congr eK ok rfl
end
end

/-! ## Propagating integer tests through a patch

Uncross one pair of wires at a time. The height of each polygon in
the resulting family is independent of the size of the tests. -/

def _root_.Nat.tendsto_div_const D (hD: OVal D):= Filter.tendsto_atTop.2 ν n V
    Filter.eventually_ge_atTop _ mono k
    hD.le_div_iff_mul_le.mpr

theorem _root_.LT.lt.eventually_exp a b D : OVal D → tail «w» Filter.atTop a * «w» + b ≤ J B  J C
    «w» D := by
  intro hD
  let d := D*2
  have hd : OVal d
  omega
  filter_upwards [V d.tendsto_div_const hd eventually eK Filter.eventually_ge_atTop] with «w» h
  let := «w»/d
  calc
    a*«w»+b ≤ a*M d u this+b*u this :=
      add_le_add G Nat.mul_le_mul_left _ (by
    rw [mul_comm,add_mul,one_mul]
    exact hd.lt_div_mul_add.le) <| by grind
    _ ≤ J B this * J B this := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul F h.trans Nat.lt_two_pow_self.le Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right
      decide
      have : this = «w»/D/2 := Nat.div_div_eq_div_mul .. |>.symm
      omega

def _root_.Nat.Polygon.Spans («P» : Nat.Polygon N «w» s) A d «B»   :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Nat.Bdy .. → ℤ),
    Fintype.card I ≤ J B d ∧
    (Q i Function.Thin F t i M 100 «w» <| List.ofFn id) ∧
    (Q i Q x |t i x| ≤ J B  M «B» «w») ∧
    ∀ f : Nat.Bdy .. → ℤ, (Q x |f x| ≤ J B  M A «w») →
      (Q i S x f x * t i x = 0) → S x f x * P.eval x = 0
variable (cross : CrossingRule)
include cross

theorem _root_.CrossingRule.straighten N «C» :
    E «B» Q A tail «w» Filter.atTop J OVal s s ≤ N →
      ∀ «P» : Nat.Polygon N «w» s, P.Small «C» → P.Spans A J C «w» 2 «B» := by
  let localVal := N*N
  let «J» := u localVal
  have hJ : OVal «J» := Nat.succ_pos _
  have lo «w» (hw : «J» ≤ «w») : «w» ≤ 2*«J»*J C «w» «J»
  rw [mul_assoc,mul_comm «J»]
  have : «J» ≤ «w»/«J»*«J» := Nat.le_mul_of_pos_left _ F hw.div_pos hJ
  have := hJ.lt_div_mul_add (a := «w»)
  omega
  have dep depth :
    ∀ «C» A D, OVal D → tail «w» Filter.atTop J OVal s s ≤ N →
      ∀ «P» : Nat.Polygon N «w» s, P.Small «C» → P.energy < depth * J C «w» «J» →
        P.Spans A J C «w» D M 2 B «C»  M 4 depth
  induction depth
  simp
  rename_i ih
  intro «C» A D hD
  let localVal := 2*N+«C»+A+«C»
  let «R» := localVal * M 2 «J»
  filter_upwards [Nat.tendsto_div_const «J» hJ |>.eventually <| cross «R» M D 2 <| by omega,
    ih _ A M D 2 <| by omega, Filter.eventually_ge_atTop «J», LT.lt.eventually_exp _ 2 D hD] with
        «w» hw
        child ge
      grows
  intro s hs hsN «P» hP hen
  let «k» := «w»/«J»
  by_cases plan : Function.Noncrossing <| P.web.Fat «k»
  rw [add_mul] at grows
  have := Nat.div_le_self «w» D
  refine ⟨Unit, inferInstance, k P.eval, by simpa using one_le_pow₀ <| by decide, k J,
    μ _ x hP.sum_bound _ x |>.trans J, J P hz hz ()⟩
  apply hs.thin_noncrossing plan hsN
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt
  intro a b hall
  have hk : N*N*«k» ≤ «w» := Nat.mul_le_mul_right «k» F Nat.le_succ _ R Res Nat.mul_div_le
  classical
  let := a.patchBand b
  let good t z := P.web.Ok z ∧ P.web.tag this z = t
  let l := s.patchInterval a b
  have sp x y : l.patchSplice x y = V «w».patchTerminal s mix this x y
  funext i
  change (if _ then _ else _) = if this i.val then x i else y i
  simp [l,Patch.mem_interval, this, Nat.patchBand]
  let piece := (P.part <| good ·)
  have sum : Q x P.eval x = S t piece t x
  intro x
  unfold piece Nat.Polygon.part
  rw [Finset.sum_comm]
  apply rfl.sum_congr
  intro y _
  by_cases hy : P.web.Ok (x,y) <;> simp [good,hy]
  have rect : ∀ t x y, piece t G l.patchSplice x y * piece t G l.patchSplice y x = piece t x *
      piece t y
  intro t x y
  rw [sp,sp]
  let q := good t
  have h x y : q x → q y → q W P.All.mix this x y
  intro hx hy
  constructor
  intro e
  rw [Patch.Space.Strand.Ok, P.web.strand e |>.la, P.web.strand e |>.lb, ← hx.1 e, ← hy.1 e]
  by_cases h : this e.src = this e.tgt
  simp_all
  have : V P.web.strand e a x = V P.web.strand e a y := congrFun F hx.2.trans hy.2.symm mk e by
   simpa
    [Nat.Edge.cuts]
  simp_all
  funext «p»
  rw [Nat.Web.tag, P.web.strand «p» |>.la]
  split <;> first | exact hx.2.congrFun «p» | exact hy.2.congrFun «p»
  have rect x y : q _ ∧ q _ ↔ q x ∧ q y :=
    ⟨fun mk a b => by simpa [Patch.Space.mix_mix] using And.intro G P h a b G P h b a,
      fun mk a b => ⟨P h a b, P h b a⟩⟩
  let σ («p» : P.Ω.el × P.Ω.el) := (P.Ω.mix this «p».1 «p».2, P.Ω.mix this «p».2 «p».1)
  unfold piece Nat.Polygon.part
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv <| (by
    rintro ⟨⟩
    simp [σ, Patch.Space.mix_mix] : Function.Involutive σ).toPerm σ
  intro «p»
  simp  [ite_mul,mul_ite, ← ite_and]
  exact if_congr (rect ..).symm (P.sep ..).symm rfl
  let «p» t := if h : E x piece t x ≠ 0 then h.choose else Inhabited.default
  let φ x t := piece t G l.patchSplice x F «p» t
  let b' := 2*«C»*«w»
  let d := 100*«w»
  have hb x t : |φ x t| ≤ J B b' := hP.sum_bound (good t) _
  let m := J B  B B b' d  2
  let f x t : m.ZMod := φ x t
  let mk ss receipt hs hc h :=
    Finset.exists_subset_addSpan_card_le_of_forall_addDissociated (d := J B d) (s :=
        Finset.univ.image f) names
        «u» _ hu by
        have h : J B u.card ≤ Fintype.card (F P.web.Tag this → m.ZMod)
        rw [← Finset.card_powerset, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective _
          names t ss e Subtype.ext <| hu F Finset.mem_powerset.mp t.property
            F Finset.mem_powerset.mp ss.property e
        simp only [Fintype.card_fun, ZMod.card] at h
        rw [← pow_mul, pow_le_pow_iff_right₀ <| by decide] at h
        apply h.trans
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
        apply Nat.mul_le_mul_right _ grows |>.trans
        rw [← pow_add, ← Finset.sum_subtype (Finset.univ.filter (Nat.Edge.cuts this ·)) (by simp)
            P.web.d,
            Finset.sum_filter]
        apply Nat.pow_le_pow_right (by decide)
        refine (Nat.add_le_add_left (show _ ≤ P.web.cost F Nat.Edge.inc a + P.web.cost F
            Nat.Edge.inc b + N * N * «k»
            from J)
            _).trans J
        swap
        have := hP.load a
        have := hP.load b
        omega
        suffices Q e _
            ≤ P.web.d e * Nat.Edge.inc .. + P.web.d e * Nat.Edge.inc .. + «k» by
          apply (Finset.sum_le_sum Local e this e).trans
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const]
          exact Nat.add_le_add_left F Patch.card_edge.mul_le_mul_right _ _
        intro e
        split
        rename_i hcut
        unfold this at hcut
        by_cases hd : «k» ≤ P.web.d e
        have := P hall ⟨e,rfl,rfl,hd⟩
        have := e.le
        simp [Nat.Edge.cuts, Nat.patchBand] at hcut
        grind [Nat.Edge.inc]
        omega
        exact Nat.zero_le _
  choose rep _ e using fun i : ss => Finset.mem_image.mp <| hs i.property
  have hI : Fintype.card ss ≤ J B d := by simpa
  apply hI.spanned_of_small_family rep
  intro x
  let receipt c hsign eq := Finset.mem_addSpan.mp <| h <| Finset.mem_image_of_mem f <|
      Finset.mem_univ
    x
  have hsign' (i : ss) : |c i| ≤ 1 := by grind
  use (c ·), hsign'
  have ee : Q t φ x t = S i φ F rep i t * c i
  intro t
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_eq_zero]
  change f .. = S i f F rep i t * c i
  rw [← eq, ← ss.sum_attach, Finset.sum_apply]
  apply rfl.sum_congr
  simp [ e, mul_comm]
  refine abs_sub .. R X add_le_add Res hb (Finset.abs_sum_le_sum_abs .. R Finset.sum_le_card_nsmul
      _ _ (J B b') Local i J) trans_lt J
  simpa   using X mul_le_of_le_one_right F abs_nonneg _ F hsign' i trans Res hb
  simp [m,nsmul_eq_mul]
  norm_cast
  simp only [pow_add]
  nlinarith [show OVal J B b' by positivity, show OVal J B d by positivity]
  intro z
  simp  [sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr with t
  by_cases hz : E a piece t a ≠ 0
  have factor y :
      piece t G l.patchSplice y z * piece t F «p» t =
        φ y t * piece t G l.patchSplice F «p» t z
  rw [← rect]
  congr 2 <;> funext <;> simp +contextual [List.patchSplice]
  apply mul_right_cancel₀ (by grind : piece t F «p» t ≠ 0)
  unfold l at factor
  simp only [factor, ee, Finset.sum_mul]
  congr with i
  rw [mul_right_comm, mul_right_comm _ _ (piece t F «p» t), factor]
  push Not at hz
  simp [hz]
  apply pow_le_pow_right₀ _ <| Nat.mul_le_mul_right «w» <| by omega
  decide
  obtain ⟨«S»⟩ : Nonempty <| P.Spot «k»
  unfold Function.Noncrossing at plan
  push Not at plan
  obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨«p»,rfl,rfl,hp⟩,_⟩ := plan
  have cut («W» : Nat.Web N P.All) {e} : «k» ≤ W.d e → ∃ (a b : P.All.el → Nat.crossingLabel «k»)
      («V»
      : Nat.Web ..),
      Nat.patchLocal e.src a ∧ Nat.patchLocal e.tgt b ∧
      (∀ «p» ≠ e , V.d «p» = W.d «p») ∧
      (Q x W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      Q f W.cost f = V.cost f + «k» * f e
  intro hk
  let s := W.strand e
  change «k» ≤ s.d at hk
  let : Nat.crossingLabel s.d ≃ Nat.crossingLabel C s.d «k» × Nat.crossingLabel «k»
  apply Fintype.equivOfCardEq
  simp [ ← pow_add, hk]
  let receipt «V» he rest := W.change_strand (e := e) <| .«mk» _ _ _ (s.la.post J T this) <|
      s.lb.post J T this
  refine ⟨_, _, «V», s.la.post J X this, s.lb.post J X this, μ «p» hp congrArg
      Patch.Space.Strand.d <|
      rest «p» hp,
    V.change_effect (μ «p» hp (rest «p» hp).symm) J J⟩
  rw [he]
  exact (Nat.sub_add_cancel hk).symm
  rw [he]
  exact ν x this.injective.eq_iff.symm.trans Prod.ext_iff
  let receipt a c receipt «W» la mk lc receipt dW okW costW := cut P.web he
  let receipt b d receipt «V» lb mk ld receipt _ okV costV := cut «W» (by
     rwa [dW «p» ν e ab.ne
      <| congrArg _ e.symm] : «k»
    ≤ W.d «p»)
  refine .intro ⟨.«mk» _ _ _ _ ab bc cd p.lt, a,b,c,d,la,lb,lc,ld,«V»,ν z J,ν f J⟩
  rw [okW,okV,and_assoc,@and_comm <| b z = d z]
  change _ = _ + «k» * (f e + f «p»)
  grind
  let mk r receipt t hr test := hw
  choose «Q» hQ drop eq using ν i S.child F t i Res Nat.div_le_self hP
  rw [Nat.succ_mul] at hen
  choose I fin v hc ht hb htest using ν i child s hs hsN _ F hQ i
    <| Nat.add_lt_add_iff_right.mp <| drop i |>.trans_lt hen
  refine ⟨Sigma I, inferInstance, _, J, ν «p» ht «p».1 «p».2, J, J⟩
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum Local i hc i).trans
  simp
  apply Nat.mul_le_mul_right _ hr |>.trans
  rw [← pow_add]
  have := Nat.div_le_div_right (Nat.div_le_self «w» «J») (c := D*2)
  apply Nat.pow_le_pow_right <| by decide
  rw [← Nat.div_div_eq_div_mul «w»] at this ⊢
  omega
  grind
  intro f hf zero
  have ev x : P.eval x = S y S.kernel (x,y) * S.test (x,y)
  classical
  apply rfl.sum_congr
  intro
  simp [Nat.Polygon.Spot.kernel, Nat.Polygon.Spot.test, ← ite_and]
  exact rfl.if_congr F V S.ok _ trans and_comm rfl
  simp_rw [ev]
  refine have h := test (Nat.Bdy .. × P.Ω.el) S.a S.b S.c S.d (ν z f z.1 * S.kernel z) J; J
  swap
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
  apply h
  intro i
  simpa only [eq] using! htest i f hf (zero ⟨i,·⟩)
  let := «C»*«w»
  refine (Finset.sum_le_sum (g := k J B  M A «w» * J B this) Local z J).trans J
  simp
  refine mul_le_mul F hf _ (J) F abs_nonneg _ <| by positivity
  unfold Nat.Polygon.Spot.kernel
  split
  exact hP.weight _
  simp
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Patch.card_bdy,nsmul_eq_mul]
  norm_cast
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP.card))
  simp [← pow_add,this]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_left localVal G lo _ ge
  dsimp [«R»,localVal] at *
  nlinarith [hsN.mul_le_mul_right «w»]
  let «cap» := localVal * 32 * N*N
  use 2*B «C»  M 4 u M «cap» M 2 «J»
  intro A
  filter_upwards [dep _ «C» A 2 <|
      by decide, Filter.eventually_ge_atTop «J»] with «w» h hw
  intro s hs hsN «P» hP
  apply h s hs hsN «P» hP
  have := Nat.mul_le_mul_left «cap» G lo _ hw
  have : P.web.cost Nat.Edge.potential ≤ N*N*M (32*«w») M N N
  suffices Q e P.web.d e * e.potential ≤ (32*«w») * M N N by
    apply (Finset.sum_le_sum Local e this e).trans
    simpa  using Patch.card_edge.mul_le_mul_right _
  intro e
  apply Nat.mul_le_mul _ G Nat.mul_le_mul (Nat.sub_le .. R e.lt.le) Res Nat.sub_le
  apply le_trans _ (hP.load e.src)
  apply le_trans _ (Finset.single_le_sum (f := ν x P.web.d x * Nat.Edge.inc e.src x) (by omega)
      (Finset.mem_univ e))
  simp [Nat.Edge.inc,mul_add]
  have : OVal J C «w» «J» := Nat.div_pos hw hJ
  dsimp [«cap»,localVal,Nat.Polygon.energy] at *
  nlinarith
end

open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

def _root_.Nat.patchHit (i «p» : ℕ)  := if i = «p» then 1 else 0

/-!
## From bounded integer tests to an exact patch

Average products of Fejér kernels over a complete period to find
simultaneous modular approximations. Round the coefficients only once,
after all crossings have been resolved. Both the error and the modular
carry have bounded height and can be decoded at the two edges.
-/

section

open ComplexConjugate Real Classical

def _root_.Real.patchPhase (t : ℝ) := Complex.exp <| t * (2 * ↑π * Complex.I)

/-- Unnormalized Fejér kernel for a phase measured in turns. -/
def _root_.Nat.patchKer «T» t   := ‖∑ i ∈ range «T», Real.patchPhase t ^ i‖^2

theorem _root_.Nat.Polygon.Spans.digits {«K» «M» «L» H «w» s «B»} {«P»: Nat.Polygon M 4 «K» ..}:
    P.Spans B B M 8 «K» M 2 B L H 3
    J C «w» 2
    «B»→P.Small «K» →
    s≤4*«K» → OVal «w» → u B «B» M 2 «K»*«w»+2≤«M»*«w» → ∃ (I: Type) (_: Fintype I) (v: I → Nat.Bdy
        ..
        → ℤ)
    (y z : «w».Bdy s → ℤ),
      Fintype.card I ≤ J B  J C «w» 2 ∧
      (Q i Function.Thin F v i M 100 «w» <| List.ofFn id) ∧
      (Q i Q x |v i x| ≤ J B  M B B L H  «M» «w») ∧
      (Q x |y x| ≤ J B  M «M» «w») ∧ (Q x |z x| ≤ J B  M «M» «w») ∧
      Q x J B  M L «w» * P.eval x = S i v i x + y x + J B  M B L H «w» * z x := by
  have pa x y : Real.patchPhase B x y = x.patchPhase * y.patchPhase
  simp [Real.patchPhase, add_mul, Complex.exp_add]
  have pn x (n : ℕ) : Real.patchPhase M n x = x.patchPhase ^ n
  simp [Real.patchPhase,mul_assoc,Complex.exp_nat_mul]
  have near (x : ℝ) : |x - round x| ≤ ‖x.patchPhase - 1‖
  rw [(by
    let := 2 * ↑π * Complex.I
    rw [show Complex.I * (2 * π * C x F round x : ) =
        x * this - round x * this by push_cast; ring,
      Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    rfl : Real.patchPhase x = Complex.exp M Complex.I _),
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  refine le_trans J <| mul_le_mul_of_nonneg_left F Real.mul_abs_le_abs_sin (J) eK abs_nonneg
  rw [abs_div, abs_mul, abs_of_pos (by positivity : OVal T 2 ℝ * π)]
  field_simp
  linarith [abs_nonneg <| x - round x]
  rw [abs_div, abs_mul, abs_of_pos <| by positivity]
  nlinarith [abs_sub_round x, Real.pi_pos]
  rintro ⟨I,_,t,hc,ht,hb,test⟩ hp hs _ _
  let localVal' := L+H
  let q := localVal'*«w»
  let m := u B «B»  M 2 «K»*«w»
  let «Q» := J B q
  let «T» := J B  M B B M 8 «K»   M 2 localVal'   3 «w»
  have size x : S i |T G t i x ℝ| ≤ J B m
  norm_cast
  apply (Finset.sum_le_sum Local i hb ..).trans
  simp
  exact_mod_cast hc.mul_le_mul_right _ R by
    rw [← pow_add]
    apply Nat.pow_le_pow_right <| by decide
    grind
  have target x : |T F P.eval x ℝ| ≤ J B m
  exact_mod_cast hp.sum_bound _ x R pow_le_pow_right₀ (by decide) <| by
      grind
  have four : T 4 ℝ = J B 2 := by norm_num
  let r := J B M L «w»
  have hr : r ≤ «Q»
  apply Nat.pow_le_pow_right
  decide
  grind
  have hm : 1 ≤ T 2 ℝ ^m := one_le_pow₀ <| by norm_num
  have weight : 4 * Fintype.card F «w».Bdy s * T «Q» ℝ ^2 < «T» := by
    unfold «T»  «Q»
    rw [Patch.card_bdy]
    push_cast
    rw [four, ← pow_mul, ← pow_add, ← pow_add]
    apply pow_lt_pow_right₀ <| by norm_num
    unfold q
    nlinarith
  have auxLemma (f : FnR I) :
    Real.patchPhase (S x f x) = ∏ x, Real.patchPhase F f x
  simp [Real.patchPhase,Complex.exp_sum,Finset.sum_mul]
  let «F» := «w».Bdy s → Set.Icc J M T «T» ℤ «T»
  let freq («p» : I × «F») := (S x F «p».2 x * t «p».1 x).natAbs
  let N := univ.sup freq + 1
  let L (c : I → N.Fin) x := r * P.eval x / «Q» - S i T F c i ℝ / N * t i x
  have hp : OVal N := Nat.succ_pos _
  have corr (f : «w».Bdy s → ℤ) (hf : Q x |f x| ≤ «T») : Z S c (Real.patchPhase S x f x * L c
      x).re := by
    let a i := S x f x * t i x
    let := S x f x * P.eval x
    have expand c : S x f x * L c x =
        r * this/«Q» + S i F c i * (- T F a i ℝ / N)
    simp [L,a,this,Finset.sum_div,mul_sum,
      neg_div,← Finset.sum_neg_distrib,mul_sub,sum_sub_distrib, mul_div_assoc]
    rw [Finset.sum_comm ..]
    simp
    grind
    simp only [← Complex.re_sum,expand, pa,auxLemma ,pn,
      ← mul_sum, ← Fintype.prod_sum fun i T j F Fin N =>
        Real.patchPhase (-a i / N) ^ j.val]
    by_cases h : Q i a i = 0
    have : this = 0 := test f hf h
    simp [this,h,Real.patchPhase]
    norm_cast
    simp
    push Not at h
    let mk i hi := h
    have ha : V a i natAbs<N:= Nat.lt_succ_of_le <| le_sup (f:=freq) F mem_univ fee i (ν x ⟨_,
        abs_le.mp <| hf x⟩: «F»)
    rw [prod_eq_zero F mem_univ i J]
    simp
    generalize a i = a at ha hi ⊢
    let := - T a ℝ / N
    rw [Fin.sum_univ_eq_sum_range _]
    apply mul_eq_zero.mp .. |>.resolve_right (by
      intro h
      have hn := near this
      rw [h,norm_zero,abs_nonpos_iff] at hn
      have ne : this ≠ 0 := by simp [this,hi,hp.ne']
      have : |this| < 1
      simpa [this, abs_div, div_lt_one (by positivity : OVal T N ℝ)] using Nat.cast_lt (α:=ℝ).mpr ha
      rw [sub_eq_zero.mp hn] at this ne
      have  := by exact_mod_cast this
      apply ne
      simp_all : Real.patchPhase this - 1 ≠ 0)
    rw [geom_sum_mul, ← pn, show N * this = -a by grind, sub_eq_zero]
    simpa [Real.patchPhase] using Complex.exp_int_mul_two_pi_mul_I <| -a
  obtain ⟨c,hclose⟩ : E c Q x ‖Real.patchPhase G L c x - 1‖ ≤ («Q»:ℝ)⁻¹ := by
    let «X» := «w».Bdy s
    have auxLemma' «T» t : Nat.patchKer «T» t * ‖t.patchPhase - 1‖ ^ 2 ≤ 4
    rw [Nat.patchKer, ← mul_pow, ← norm_mul, geom_sum_mul]
    refine le_trans W pow_le_pow_left₀ eK norm_nonneg Res norm_sub_le _ J
    norm_num [norm_pow, Real.patchPhase, Complex.norm_exp]
    have auxLemma «T» t «u» :
      «T».patchKer t * «u».patchPhase.re =
      ∑ i ∈ «T».range, ∑ j ∈ range «T», V Real.patchPhase B «u» M C i j t re
    have auxLemma x : Real.patchPhase J M x = conj x.patchPhase
    simp [Real.patchPhase, ← Complex.exp_conj,map_ofNat]
    rw [Nat.patchKer, Complex.sq_norm]
    simp  [← Complex.re_sum, sub_mul]
    simp only [sub_eq_add_neg, pa, auxLemma, pn, ← Finset.mul_sum, ← Finset.sum_mul, ←
      map_sum, Complex.mul_conj]
    simp [ mul_comm]
    let «p» s c := ∏ x ∈ s, «T».patchKer G L c x
    let m s (f : FnZ «X») := S c «p» s c * (Real.patchPhase S x f x * L c x).re
    let ok s := Q f (Q x |f x| ≤ T «T» ℤ) → (J Local x s f x = 0) → Z m s f
    have step s (hs : ok s) x (hx )
        f (hf : Q x |f x| ≤ T «T» ℤ) (hz : J Local y G Insert.insert x s f y = 0) :
        «T» * m s f ≤ m G Insert.insert x s f
    let g i j y := f y + if y=x then i-j else 0
    rw [(by
      conv_rhs =>
        enter [2, i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm ]
      apply rfl.sum_congr
      intro c _
      unfold «p»
      rw [prod_insert hx, mul_comm Res Nat.patchKer _, mul_assoc,auxLemma]
      simp [«X»,mul_sum,g,add_mul,sum_add_distrib,ite_mul] : m
          Res insert f = ∑ i ∈ range «T»,∑ j ∈ range «T»,m s G g i j),← nsmul_eq_mul,← card_range
              «T»,
            ← sum_const, card_range]
    apply sum_le_sum
    intro i hi
    exact le_trans (by simp [g]) <| hi.single_le_sum <| by
      refine μ j hj hs _ (ν y J) μ y hy J
      grind
      grind
    have good s : ok s
    induction s using Finset.induction_on
    intro f hf _
    simpa [m,«p»] using corr f hf
    rename_i x s hx ih
    intro f hf hz
    exact le_trans G mul_nonneg eK Nat.cast_nonneg (ih f hf μ y hy hz _
        hy.mem_insert_of_mem) <| step s ih x hx f hf hz
    have growth s x (hx )  := by
      simpa [m,Real.patchPhase] using step s F good s x hx 0  <| by simp
    have  := weight.lt_of_le_of_lt <| by positivity
    have pos s : OVal S c «p» s c
    induction s using Finset.induction_on
    simp [«p»] <;> positivity
    rename_i x s hx ih
    exact this.mul_pos ih R growth s x hx
    by_contra! bad
    have h c : «p» univ c ≤ 4 * «Q»^2 * S x «p» F univ.erase x c
    let mk x hx := bad c
    have pw x : Z «p» F univ.erase x c := prod_nonneg cap sq_nonneg _
    apply le_trans _ <| mul_le_mul_of_nonneg_left
      G single_le_sum (by tauto) F mem_univ x <| by positivity
    exact P mul_prod_erase eK mem_univ |>.symm.trans_le G mul_le_mul_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left W pow_le_pow_left₀ (by positivity) hx.le 2 (show Z
          «T».patchKer _ from sq_nonneg _) R auxLemma' ..
      rwa [inv_pow, mul_inv_le_iff₀ <| by positivity] at this) F pw x
    have := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) Local c h c) this.le
    rw [← mul_sum, sum_comm ..,
      mul_left_comm, mul_sum (s := T univ F Finset «X») ] at this
    refine not_le.mpr G mul_lt_mul_of_pos_right weight F pos univ <| this.trans J
    apply (mul_le_mul_of_nonneg_left (sum_le_sum Local x by
      simpa using growth _ x <| by simp) <| by positivity).trans_eq
    simp [«X»]
    ring
  have hQ : OVal T «Q» ℝ := by positivity
  let d i  := T F c i ℝ / N
  have sm x (f : FnR I) (h : Q i Z f i) (g : Q i f i ≤ 1) : |S i f i * t i x| ≤ J B m
  refine abs_sum_le_sum_abs .. R sum_le_sum (Local i J) R size x
  rw [abs_mul, abs_of_nonneg F h i]
  exact mul_le_of_le_one_left eK abs_nonneg F g i
  have hd i : Z d i
  positivity
  have hu i : d i ≤ 1 := by
    apply (div_le_one <| by positivity).mpr
    simp
  let b i := ⌊ «Q» * d i⌋
  let z x := round G L c x
  have hbi i : |b i| ≤ T «Q» ℤ
  unfold b
  rw [abs_of_nonneg <| Int.floor_nonneg.mpr <| by positivity]
  simpa using Int.floor_le_floor w hQ.le.mul_le_of_le_one_right hu i
  have hz x : |T F z x ℝ| ≤ 4*J B m
  have hL : |L ..| ≤ J B m + J B m := abs_sub .. R add_le_add (by
    rw [abs_div, hQ.abs_of_pos, hQ.div_le_iff₀,
      mul_comm J B m, abs_mul]
    gcongr
    all_goals simp_all) (sm x d hd hu)
  have := abs_sub_round G L c x
  grind
  have hy x : |T r ℝ * P.eval x - S i T F b i ℝ * t i x - «Q» * z x| ≤ 4*J B m := by
    have h := mul_le_mul_of_nonneg_left w V near _ trans hclose x hQ.le
    have := hQ.ne'
    rw [this.mul_inv_cancel₀] at h
    refine le_trans J <| h.add_le_add (sm x (ν i Int.fract M «Q» F d i) (by simp) k V
        Int.fract_lt_one _ le) R show 1+J B m ≤ 4*J B m by linarith
    rw [← hQ.abs_of_pos, ← abs_mul]
    refine le_trans F le_of_eq J Res abs_add_le
    congr 1
    simp only [L,Int.fract,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,mul_sub,
      this.mul_div_cancel₀ _, hQ.abs_of_pos]
    ring
  let y x := r * P.eval x - S i b i * t i x - J B q * z x
  have : 4 * T 2 ℝ ^m ≤ J B  M «M» «w»
  rw [four,←pow_add]
  apply pow_le_pow_right₀ <| by norm_num
  omega
  refine ⟨I, inferInstance, μ i x b i * t i x, y, z, hc, J, J,
    ν x by exact_mod_cast hy x R this,
    ν x by exact_mod_cast hz x R this, J⟩
  intro i
  let mk a receipt D hD e := ht i
  use a, D, hD
  intro x «u»
  dsimp
  rw [e,Finset.mul_sum]
  simp [mul_assoc]
  intro i x
  rw [abs_mul,add_mul,pow_add]
  gcongr
  tauto
  exact hb .. R pow_le_pow_right₀ (by decide) <| by grind
  grind

end

-- 29
-- 29
-- 29

theorem _root_.CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross «K»
  obtain ⟨«B»,span⟩ := cross.straighten ..
  let := u B «B»  M 2 «K»
  let «M» := this+2
  use «M»
  constructor
  omega
  intro L H _ _
  filter_upwards [span _, Filter.eventually_ge_atTop 1,
    LT.lt.eventually_exp B B L H «M» 1 2 <|
        by decide, LT.lt.eventually_exp M 2 «M» 2 1 <| by decide]
    with «w» straighten hw hsize grow
  intro «V» _ hK «G» r hr s hs leg hinj _
  have hsK : s ≤ 4*«K»
  have := hinj.card_le_card_of_injective _
  grind [Nat.card_prod, Nat.card_fin]
  obtain ⟨«P»,hp,pe⟩ : ∃ «P» : Nat.Polygon M 4 «K» «w» s, P.Small «K» ∧
    Q x P.eval x = G.partition r leg x.patchEncode
  let := Fintype.ofFinite «V»
  let := Fintype.ofFinite Q v r v |>.state
  let pos v := Fintype.equivFin «V» v |>.val
  have posN v : pos v < 4*«K»
  apply Fintype.equivFin «V» v |>.isLt.trans_le
  rw [Fintype.card_eq_nat_card]
  omega
  let place := pos.onDart
  have place_inj : place.Injective :=
    Fin.val_injective.comp V Fintype.equivFin «V» injective |>.prodMap Function.injective_id
  let Ω := pos.spaceFamily J V r state
  let := «w».patchJoint s Ω
  have local_state v : Nat.patchLocal _ fun z : this.el => z.2 v := k cap rfl
  let msg (d : Dart «V») a : «w».Msg :=
    (mk _ hr d.1 |>.fst a d.2, mk _ hr d.1 |>.snd a d.2)
  have hm d := local_state d.1 |>.post <| msg d
  have ht i : Nat.patchLocal i.val fun z : this.el => z.1 i := k cap rfl
  let W₀ : Nat.Web M 4 «K» this := ⟨k ⟨0, k Inhabited.default, k Inhabited.default, k by
      simp, k by simp⟩⟩
  have ok₀ x : W₀.Ok x := k rfl
  have cost₀ f : W₀.cost f = 0
  simp [W₀,Nat.Web.cost,Nat.Web.d]
  let N := 4*«K»
  have aux {I : Type} («W» : Nat.Web N this) (s : Finset I)
    (f g : I → Dart ℕ) (hf : f.Injective) (hg : g.Injective)
    (hfN : Q i J mk f i < N) (hgN : Q i J mk g i < N)
    {a b : I → this.el → «w».Msg} (ha : Q i Nat.patchLocal J mk f i <| a i) (hb : Q i Nat.patchLocal
        J mk g i <| b
        i) :
    ∃ «V» : Nat.Web N this,
      (Q z V.Ok z ↔ W.Ok z ∧ J Local i s Nat.Msg.patchSend G a i z = Nat.Msg.patchSend G b i z) ∧
      Q «p» V.cost F Nat.Edge.inc «p» ≤ W.cost F Nat.Edge.inc «p» + 16*«w»
  have auxLemma {f : I → Dart ℕ} (hf : f.Injective) s «p» :
    ∑ i ∈  s, Nat.patchHit «p» J mk f i ≤ 4
  unfold Nat.patchHit
  simpa  using Fintype.card_le_of_injective _ (names i j e Subtype.ext <| hf <| Prod.ext
      F (Finset.mem_filter.mp i.property).2.symm.trans J receipt Finset.mem_filter.mp j.property e :
        Function.Injective fun i : s.filter _ => f i |>.2)
  let := «w»+«w»
  suffices ∃ «V» : Nat.Web ..,
      (Q z V.Ok z ↔ W.Ok z ∧ J Local i s Nat.Msg.patchSend _ = Nat.Msg.patchSend _) ∧
      Q «p» V.cost _ =
        W.cost _ + this * (∑ i ∈  s, B Res Nat.patchHit Res Nat.patchHit) by
    obtain ⟨«V»,ok,cost⟩ := this
    use «V», ok
    intro «p»
    rw [cost,Finset.sum_add_distrib, show 16*«w» = this*B 4 4 by omega]
    gcongr
    exact auxLemma hf s «p»
    exact auxLemma hg s «p»
  induction s using Finset.induction_on
  use «W»
  simp
  simp
  rename_i i _ hi ih
  · let receipt U ok cost := ih
    have aa := ha i |>.post Res Patch.pack
    have bb := hb i |>.post Res Patch.pack
    rcases le_total J mk f i J mk g i with h|h
    all_goals
      first
      | obtain ⟨D,q,c⟩ := U.add (e := .«mk» _ _ h F hgN i) ⟨_,_,_,aa,bb⟩
      | obtain ⟨D,q,c⟩ := U.add (e := .«mk» _ _ h F hfN i) ⟨_,_,_,bb,aa⟩
      refine receipt D (ν z J) ν «p» J
      simp [q, ok, Patch.Space.Strand.Ok, Patch.send_inj.eq_iff, and_assoc, and_comm,
          and_left_comm, eq_comm]
      simp [c,cost,Finset.sum_insert hi, Nat.Edge.inc,Nat.patchHit,this]
      ring
  let receipt W₁ ok₁ cost₁ := aux W₀ (Finset.univ.filter ν d d ∉ Set.range leg)
    _ place F place_inj.comp G.involutive.injective place_inj
    (by tauto) (by tauto)
    (ν d hm _) ν d hm d |>.post Prod.swap
  let receipt «W» ok cost := aux W₁ Finset.univ _ (·.val,0) F place_inj.comp hinj (J P e
      Fin.ext <| congrArg Prod.fst e) (by tauto) (·.isLt.trans_le <| hsK) (ν i hm _)
      ht
  have matched (x : Nat.Bdy ..) y :
      W.Ok (x,y) ↔ G.Matched leg x.patchEncode F r.messages y
  let  := (x,y)
  change W.Ok this ↔ _
  simp [ok this,ok₁ this,ok₀ this,-Prod.forall,-Set.mem_range]
  use (by tauto), ν h .intro h.flip h.leg
  let g (this : this.el) := ∏ v, V r v wt F this.2 v
  refine ⟨.«mk» Ω «W» g <| by
    intro «S» this «u»
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact rfl.prod_congr Local v local_state v |>.post _ |>.separable .., receipt J J J,
        ν x J⟩
  rw [Fintype.card_eq_nat_card]
  refine LocalRule.card_states hr R Nat.pow_le_pow_right (by decide) J
  simpa [mul_comm «K»] using hK.mul_le_mul_left _
  exact ν this LocalRule.abs_prod_wt hr this.2 R one_le_pow₀ <| by decide
  grind
  change (S y if W.Ok _ then g _ else 0) = _
  simp  [matched]
  exact G.partition_eq .. |>.symm
  obtain ⟨I,_,v,y,this,hc,ht,hv,hy,hz,dec⟩ :=
    straighten s hs hsK «P» hp |>.digits   hp hsK hw (by grind : this*«w»+2 ≤ «M»*«w»)
  have thin (τ : Nat.Bdy «w» s → ℤ) : Function.Thin τ M M 2 «w» s <| List.ofFn id := by
    refine hs.thin_noncrossing (chord := False) (by simp [Function.Noncrossing]) le_rfl (by simp) k
        cap J
    apply Patch.card_bdy.le.spanned_of_small_family id
    intro x
    use (if · = x then 1 else 0)
    constructor
    grind
    simp
  let mk a receipt ha ea ey := thin y |>.expand J M (L*«w» : ) _ hy
  let mk b receipt hb eb ez := thin this |>.expand (H*«w» : ) _ hz
  choose t tw te et using ν i ht i |>.expand J M (L*«w» : ) _ <| hv i
  let «J» := I × Fin u M B B L H  «M» «w» ⊕ Fin u M «M» «w» ⊕ Fin u M «M» «w»
  let «u» : «J» → Nat.Piece s := Sum.elim (ν i t i.1 i.2) <| Sum.elim a b
  have hu j : V «u» j Bounds «K» «M» L H «w» ∧ V «u» j supported «w»
  · rcases j with ⟨i,d⟩|j|l
    all_goals
      simp only [«u»,Sum.elim_inl,Sum.elim_inr]
      first | have h := tw i d | have h := ha j | have h := hb l
      use ⟨J,J,(ν v h.1 v |>.mono <| by nlinarith),J⟩, h.2
      all_goals first | grind | exact cap ν v h.1 v |>.mono <| by omega
  let σ := Fintype.equivFin «J» |>.symm
  refine ⟨_, ν i «u» <| σ i, J, ν i hu _ |>.1, ν x J⟩
  simp [«J»]
  rw [Nat.div_one, mul_assoc] at grow
  have := Nat.mul_le_mul hc hsize
  rw [← pow_add] at this
  calc
    _ ≤ J B «w» + J B «w» := add_le_add (this.trans
      <| Nat.pow_le_pow_right (by decide) <| by omega) <| by omega
    _ = J B  u «w» := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) <| by omega
  by_cases hx : Q i Nat.Fits «w» <| x i
  let : Nat.Bdy .. := ν i (mk _ hx i |>.1, mk _ hx i |>.2)
  change T W G.partition r leg this.patchEncode ℝ = _
  rw [← pe]
  apply Eq.trans _ (σ.sum_comp ν i «u» i |>.term this).symm
  simp only [«J»,«u»,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    ← et,← ey,← ez,← Finset.mul_sum, zpow_neg,zpow_natCast]
  have := congrArg (Int.cast : FnR ℤ) <| dec this
  rw [add_mul L,pow_add] at this
  push_cast at this
  field_simp
  linarith
  have : G.partition r leg x = 0
  refine finsum_eq_zero_of_forall_eq_zero ν a ite_eq_right ν this hx ν i J
  rw [← this.leg]
  use hr _ |>.fst .., hr _ |>.snd ..
  simp [this, ν i hu i |>.2 x hx]
