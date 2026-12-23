-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec

/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
namespace Scale
open Map
variable (s : Scale)

theorem neighbor_induct {«P» : s.pid → Prop} p (base : «P» p)
    (step : R q i «P» q → «P» G s.neighbor q i) q : «P» q := by
  suffices h : ∀ t : Finset _, «P» ν i if i ∈ t then q i else p i by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | insert i t hi ih =>
    by_cases h : q i = p i
    grind
    convert step _ i ih using 1
    funext j
    by_cases e : j = i <;> simp [neighbor,e,hi,Bool.eq_not_of_ne h]

def cableTerm a (i : Fin s.L) (j : Fin s.n)  :=
  Fin.natAdd a <| finProdFinEquiv (i,j)
theorem cableTerm_injective a : Function.Injective <| Function.uncurry <| s.cableTerm a :=
  Fin.natAdd_injective .. |>.comp finProdFinEquiv.injective
def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  receipt G s.neighbor x.1 x.2.1 x.2.1 x.2.2.rev

variable {a} {«V» : s.pid → Type}
    {«G» : (p : s.pid) → Map F «V» p} {terminal : (p : s.pid) → «V» p → Option F Fin B a M s.L s.n}
    (hp : Q p V «G» p Panel F terminal p)

def cableStub p (ij : Fin s.L × Fin s.n) : Dart <| «V» p :=
  (hp p |>.root <| s.cableTerm a ij.1 ij.2,0)
theorem cableStub_injective p : Function.Injective <| s.cableStub hp p :=
  names _ _ e s.cableTerm_injective a <| hp p |>.root_injective <| congrArg Prod.fst e
def joinCables  :=
  by
  apply Map.join «G» _ F s.cableStub_injective hp (μ p _ hp p |>.flip_root _) s.cableFlip
  intro ; simp [cableFlip, neighbor_neighbor]

theorem joinCables_flip_stub p i j :
    V s.joinCables hp flip G embedDart p W s.cableStub hp p (i,j) =
      embedDart _ W s.cableStub hp G s.neighbor p i (i,j.rev) :=
  join_flip_stub «G» F s.cableStub hp _ _ _ _ receipt p i j

theorem joinCables_flip_other p d : d ∉ Set.range G s.cableStub hp p → V s.joinCables hp flip
    G embedDart p d = embedDart p («G» p |>.flip d) :=
  join_flip_other «G» _ _ _ _ _ p d

/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

theorem blocks {a m n } f (hz : Q t t.val < a → f t = 0)
    (hs : Q i S j (f <| Fin.natAdd a <| finProdFinEquiv (i,j)).1 = 0) :
    area F List.ofFn f =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f <| Fin.natAdd a <| finProdFinEquiv (i,j)) :=
        by
  have auxLemma (l : List _) (h : Local m l m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = V l.map area sum
  induction l with
  | nil => constructor
           rfl
           rfl
  | cons m l ih =>
    simp at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) : (f <| Fin.castLE h ·) = k 0 :=
    funext ν i hz _ i.isLt
  have pair i j (h : i.val*n+j.val < m*n) :
      .«mk» _ h = finProdFinEquiv (i,j)
  apply Fin.ext
  simp [Nat.add_comm, Nat.mul_comm]
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate,
    smul_zero, zero_wedge, zero_add, add_zero, auxLemma .. |>.2, List.map_ofFn, List.sum_ofFn]
  rfl
  intro m hm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  simpa only [List.sum_ofFn, Prod.fst_sum] using hs i

theorem joinCables_limited [Q p Finite <| «V» p] : s.joinCables hp |>.Limited <| s.N*s.L := by
  have auxLemma {n } (f g : Fin n → Plane) (h : Q j g j.rev = -f j) :
    area F List.ofFn g = -area F List.ofFn f
  rw [← neg_neg <| area _, ← area_reverse, (by
  apply List.ext_getElem
  simp
  intro i _ hi
  simpa [Fin.rev,Nat.sub_sub,Nat.add_comm] using h ⟨i,_⟩: V List.ofFn g reverse
      = V List.ofFn f map _),area_map_neg]
  let d (pi : s.pid × Fin s.L) j :=
    embedDart  pi.1 <| s.cableStub hp pi.1 (pi.2,j)
  let e : s.pid × Fin s.L ≃ Fin M s.N s.L
  apply Fintype.equivFinOfCardEq
  simp [pid,N]
  use {
    toFun := μ x «k» S j x G d F e.symm «k» j
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  intro «u» hu hk
  let row p := «u» ∘ embedDart p
  let atTerm p t := row p (hp p |>.root t, 0)
  let cableArea p i := area <| List.ofFn («u» <| d (p,i) ·)
  have tested pi  := by
    have : S j («u» <| d _ j).1 = 0 := congrFun hk <| e pi
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea G s.neighbor p i i = -cableArea p i
  apply auxLemma
  intro j
  convert hu.neg _ <| by simp
  simp [d,s.joinCables_flip_stub]

  have pre p t (ht : t.val < a) : atTerm p t = 0
  let port := (hp p |>.root t, T 0 Port)
  apply hu.zero _ <| by simp
  have other : port ∉ Set.range G s.cableStub hp p
  rintro ⟨⟨i,j⟩,he⟩
  rw [← hp p |>.root_injective <| congrArg Prod.fst he] at ht
  simp [cableTerm] at ht
  simp [s.joinCables_flip_other hp p port other, port]
  have panelArea p : totalArea F row p = S i cableArea p i
  rw [hp p |>.disk, List.map_ofFn]
  exact blocks _ F pre p ν i tested (p,i)
  constructor
  exact ν v hu.sum _
  intro port hm
  dsimp  [row,Function.comp_apply]
  simpa  [← s.joinCables_flip_other hp p port <| by
    rintro ⟨ij,rfl⟩
    exact hm <| List.mem_ofFn.mpr mk _ rfl] using hu.neg _ <| by simp
  rw [totalArea_sigma]
  change S p totalArea F row p = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (s.neighbor_neighbor · i))
    _ _ ν p cancel .. |>.symm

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

abbrev headerLen := s.headerCodec.len

/-- Number of terminals each processor. -/
abbrev arity := s.headerLen + s.L*s.n
def headerBit (h : s.Header) (i : Fin s.headerLen)  :=
  s.headerCodec.val h <| Finite.equivFin _ |>.symm i
def early : Fin s.headerLen → Fin s.arity := Fin.castAdd _
abbrev cable : Fin s.L → Fin s.n → Fin s.arity := s.cableTerm s.headerLen
def ask («u» : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases F s.headerBit «u».1
    ν t «u».2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

@[simp] theorem ask_early «u» i :
    s.ask «u» F s.early i = s.headerBit «u».1 i := by simp [ask, early]
@[simp] theorem ask_cable «u» i j :
    s.ask «u» G s.cable i j = «u».2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]

theorem terminal_cases t : (E a t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (.inl ⟨·,rfl⟩) (ν b .inr J) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact receipt i j rfl

theorem ask_inj : Function.Injective s.ask := by
  intro x y h
  apply Prod.ext
  apply s.headerCodec.inj
  funext i
  obtain ⟨a,rfl⟩ := Finite.equivFin _ |>.symm.surjective i
  exact s.ask_early .. |>.symm.trans <| congrFun h _ |>.trans <| s.ask_early ..
  funext i j
  simpa using congrFun h <| s.cable ..

/-- Joint pin, wiring. -/
abbrev Call := s.Pin × s.Wiring
section
variable (x : s.Input) (c : s.Call) (p : s.pid)
def header : s.Header := (p, x p, c.1)

/-- Invocation at one processor. -/
def invoke : s.Invoc := (s.header x c p, c.2.val p)
def query := s.ask <| s.invoke x c p
end
def origin : s.pid := Function.const _ false
theorem query_inj x : Function.Injective <| s.query x := by
  intro c d h
  have h' p  := s.ask_inj <| congrFun h p
  apply Prod.ext
  exact congrArg (·.1.2.2) <| h' s.origin
  exact Subtype.ext <| funext (congrArg Prod.snd <| h' ·)

/-- Exponent from the pin. -/
def shift (i : s.Pin)  := - T i.1.val ℤ
theorem shift_nonpos i : s.shift i ≤ 0 := by simp [shift]
end Scale

structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D

namespace Bus
attribute [instance] finite
variable {s : Scale} («B» : Bus s)
/-! ## Loom definition  -/

abbrev Record := s.Header × B.kit.R
def root : Fin s.arity := .«mk» 0 B.kit.pos
def marked (t : B.kit.R)  := decide <| B.kit.terminal t = some B.root
theorem marked_iff t : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff
def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record)  :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
def offset i d := B.gate.slope d * s.shift i - B.gate.limit d
def Preamble (r : B.Record)  :=
  Q a B.kit.terminal r.2 = some F s.early a → B.kit.bit r.2 = s.headerBit r.1 a
def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n)  :=
  B.kit.terminal d.1 = some G s.cable i j ∧ d.2 = 0
section
variable (d d' : Dart B.kit.R)
def Fits := B.kit.sock d'.1 d'.2 = X B.kit.sock d.1 d.2 swap
def Internal := (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'
def Bridge (i : Fin s.L)  :=
  (E j B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
end

abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)
def Linked (d d' : Dart B.Record)  :=
  B.Internal F B.forget d F B.forget d' ∧ d'.1.1 = d.1.1 ∨
    E i B.Bridge F B.forget d F B.forget d' i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

abbrev loom : Loom s where
  «R» := B.Record
  test e := B.Preamble e.self ∧ Q «u» B.Linked (e.self,«u») <| e.nbr «u»
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _

/-! ## Deals  -/

abbrev Deal x := Σ c , Q p B.kit.Cfg <| s.query x c p

variable {x : s.Input}
section
variable (t : B.Deal x)
def records : Multiset B.Record := S p (t.2 p).rows.map F Prod.mk W s.header x t.1 p
def cost := S p B.kit.cost V t.2 p rows
def Accepted := B.gate.Accept F s.shift t.1.1 <| B.cost t
def exponent := B.gate.exponent F s.shift t.1.1 <| B.cost t
def Bounded  :=
  ∀ x (t : B.Deal x), B.Accepted t →
    S p (t.2 p).rows.card ≤ s.loomCap ∧
    -s.D ≤ B.exponent t ∧ B.exponent t ≤ 0

theorem mmap_sum {I A «C» : Type} «S» (m : I → Multiset A) (f : A → «C») :
    (∑ i ∈ «S», m i).map f = ∑ i ∈ «S», Multiset.map f F m i :=
  map_sum F Multiset.mapAddMonoidHom f ..
theorem filter_sum {I A : Type} «S» (m : I → Multiset A)
    p [DecidablePred p] : (∑ i ∈ «S», m i).filter p = ∑ i ∈ «S», (m i).filter p := by
  induction «S» using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]

theorem records_inj x : Function.Injective <| B.records (x := x) := by
  intro t t' h
  have read («u» : B.Deal x) p :
      (B.records «u» |>.filter ν r r.1.1 = p).map Prod.snd = V «u».2 p rows
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p <| Finset.mem_univ _, Multiset.filter_map]
  simp [Function.comp_def, Scale.header]
  intro q _ hq
  rw [Multiset.filter_map]
  simp [Function.comp_def, Scale.header, hq]
  have he p : V t.2 p rows = V t'.2 p rows
  rw [← read, ← read, h]
  have hcall : t.1 = t'.1
  apply s.query_inj x
  funext p
  have h₁ := t.2 p |>.valid
  have h₂ := t'.2 p |>.valid
  rw [← he] at h₂
  exact (Knit.existsUnique_valid h₁.bal h₁.roots.le <| by
    intro h0
    simpa [h0, Knit.roots] using h₁.roots).unique h₁ h₂
  rcases t with ⟨c,«u»⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg _ <| funext (Knit.Cfg.ext <| he ·)

theorem marks {A : Type} (f : s.Header → A) :
    (B.records t |>.filter ν r B.marked r.2).map (f ·.1) =
      Multiset.tab (f <| s.header x t.1 ·) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  have roots := t.2 p |>.valid.roots
  rw [Knit.roots, Multiset.count_map] at roots
  simpa [B.marked_iff, Bus.root, eq_comm] using congrArg
    (Multiset.replicate · _) roots

theorem sum_bonus {A } [AddCommMonoid A] (f : s.Pin → A) :
    V V B.records t map F B.bonus f sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  rw [(by
    funext
    simp [bonus, g, ite_and] : B.bonus f = ν r if B.marked r.2 then g r.1 else 0), ←
      sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, Scale.header]

theorem sum_cost :
    (B.records t |>.map ν r B.kit.charge r.2).sum = B.cost t := by
  simp  [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl

theorem sum_exp : (B.records t |>.map B.loom.exp).sum = B.exponent t := by
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl
end

/-! ## Correctness condition

If deals always weave uniquely and conversely can be extracted from any
configuration, we get both regularity and correctness of evaluation. -/

structure Correct  where
  neat x (t : B.Deal x) :
    ∃ («V» : Type) (_ : Finite «V») (f : «V» → B.Record) («G» : Map «V»),
      Multiset.tab f = B.records t ∧ B.loom.Neat «G» f
  extract x (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m

theorem regular : B.Correct → B.loom.Regular := by
  intro h x m hm
  obtain ⟨t,rfl⟩ := h.extract _ _ hm
  exact h.neat ..

theorem loom_val (hb : B.Bounded) (h : B.Correct) x :
    B.loom.val x = S c bundleValue (k B.kit) B.gate G s.query x c F s.shift c.1 := by
  have auxLemma (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x F B.records t ↔ B.Accepted t
  have auxLemma (t : B.Deal x) :
    B.Accepted t ↔ Q d (B.records t |>.map B.loom.charge).sum d ≤ 0
  simp only [Accepted, CostGate.Accept, loom]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp only [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]
  use ν hv auxLemma _ |>.mpr hv.charges
  intro ha
  obtain ⟨size,lo,hi⟩ := hb _ _ ha
  obtain ⟨«V»,_,f,«G»,hf,hg⟩ := h.neat ..
  rw [← B.sum_exp] at lo hi
  exact ⟨⟨B.marks t ν r (r.1,r.2.1), auxLemma _ |>.mp ha,
    by simpa [records], lo, hi⟩, «V», _, f, «G», hf, hg.woven⟩
  let g (t : {t  // B.Accepted t}) : B.loom.Config x :=
    mk _ auxLemma hb h _ |>.mpr t.2
  rw [Loom.val, ← finsum_comp_equiv <| Equiv.ofBijective _ (by
    constructor
    exact names _ _ e Subtype.ext <| B.records_inj x <| congrArg Subtype.val e
    rintro ⟨m,hm⟩
    obtain ⟨t,rfl⟩ := h.extract _ _ hm
    exact .intro ⟨t,auxLemma hb h _ |>.mp hm⟩ rfl : Function.Bijective g),
      finsum_eq_sum_of_fintype]
  calc
    _ = S t if B.Accepted t then B.loom.term _ else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (B.loom.term <| B.records ·) |>.symm
    _ = _ := by
      have term (t : B.Deal x) : B.loom.term F B.records t =
          2 ^ B.exponent t * ∏ p, B.kit.weight V t.2 p rows
      rw [Loom.term, B.sum_exp, records, mmap_sum]
      simp only [Multiset.prod_sum, Multiset.map_map]
      rfl
      simp_rw [term]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr
      ext; simp
      intros; rfl

/-!
## Correctness of weaving

From the local environment checks and the aggregate marking constraint
we recover a bundle of configurations, one per processor, consistent
with the input and with reverse matching across cables. Conversely,
every such bundle can be woven in this way; thanks to socket injectivity,
the weaving is unique and regular, with genus bound given by the cables.
-/

variable {«B»}
theorem linked {«V» } {«G» } {f : «V» → B.Record} (h : B.loom.Woven «G» f) d :
    B.Linked G onDart f d <| onDart f <| G.flip d := h d.1 |>.2 d.2

/-! ## Extraction  -/

structure Snapshot («B» : Bus s) x where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  f : «V» → B.Record
  woven : B.loom.Woven «G» f
  inputs : B.loom.Inputs x <| Multiset.tab f

namespace Snapshot
attribute [instance] finite
variable {x : s.Input} («S» : Snapshot «B» x) (p : s.pid)
abbrev «Local» := {v  // (S.f v).1.1 = p}
section
variable (v : S.Local p)
abbrev head := S.f v |>.1
abbrev tile := S.f v |>.2
end
def inner : Map <| S.Local p := S.G.induce _
abbrev terminal v := B.kit.terminal <| S.tile p v
theorem inner_flip d :
    let d' := S.inner p |>.flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits G onDart F S.tile p d G onDart F S.tile p d' := by
  have h  := linked S.woven (d.1, d.2)
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  exact S.G.induce_flip_of_pos _ d (congrArg Prod.fst hh |>.trans d.1.property) ▸ mk hh hfit.2
  rw [S.G.induce_flip_of_neg _ d <| by
    rw [hpid, d.1.property]
    intro h
    simpa [Scale.neighbor] using congrFun h i]
  use rfl, hbridge.2.2

theorem inner_match : S.inner p |>.Match <| onPorts B.kit.sock <| S.tile p :=
  ν d S.inner_flip .. |>.2
abbrev Rooted v := S.terminal p v = some B.root
theorem rooted :
    E v S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      Q «w» S.Rooted p «w» → «w» = v := by
  have he :
      Multiset.tab (fun v : {v  // B.marked (S.f v).2} => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab ν q (q, x q)
  grind [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab, S.inputs]
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let «u» := e.symm p
  have hu  := e.apply_symm_apply p
  have hu' := he «u»
  rw [hu] at hu'
  use mk «u» congrArg Prod.fst hu', B.marked_iff _ |>.mp u.property, congrArg Prod.snd hu'
  intro «w» hw
  exact Subtype.ext <| congrArg (·.val) <| e.injective <| (congrArg Prod.fst <| he
    mk «w» B.marked_iff _ |>.mpr hw).symm.trans w.property |>.trans hu.symm

theorem roots : B.kit.roots w Multiset.tab S.tile p = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  use ⟨μ a b Subtype.ext <| h _ a.2 |>.trans X h _ b.2 symm⟩
  exact .intro mk v hv

theorem panel : S.inner p |>.Panel <| S.terminal p := by
  obtain ⟨v,_⟩ := S.rooted p
  exact B.kit.toKnit.sound ⟨v⟩ _ _ F S.inner_match p V S.roots p le |>.2

def pin := (S.head p <| S.panel p |>.root B.root).2.2
theorem head_eq v : S.head p v = (p, x p, S.pin p) := by
  have hc «w»  :=
    S.panel p |>.preconn v «w» |>.const _ ν d (S.inner_flip ..).1.symm
  obtain ⟨«w»,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property <| Prod.ext
    (hc «w» ▸ hb)
    <| congrArg (·.2.2) <| hc _

def line : s.Cables := μ i j B.kit.bit <| S.tile p <| S.panel p |>.root <| s.cable i j
theorem pair i j :
    S.line p i j = S.line G s.neighbor p i i j.rev ∧ S.pin G s.neighbor p i = S.pin p := by
  have auxLemma {d d' }
    (h : B.Linked d d') {i j} (hd : B.Slot F B.forget d i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot F B.forget d' i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  exact h.1.1 ⟨i,j,hd⟩ |>.elim
  have : (i,j) = (i',j') :=
    s.cableTerm_injective s.headerLen <| Option.some.inj <| hd.1.symm.trans h₁.1
  grind
  let v := S.panel p |>.root <| s.cable i j
  obtain ⟨hq,hs,hpin,hbit⟩ := auxLemma G linked S.woven (v, 0) ⟨S.panel p |>.terminal_root _, rfl⟩
  rw [v.property] at hq
  let «w» : S.Local _ := .«mk» _ hq
  have hw : «w» = V S.panel _ root _ := S.panel _ |>.eq_root hs.1
  constructor
  unfold line
  grind
  change (S.head _ «w»).2.2 = (S.head ..).2.2 at hpin
  simpa  [S.head_eq] using hpin

def call : s.Call := receipt F S.pin s.origin S.line names p i j S.pair .. |>.1
theorem head_call v : S.head p v = s.header x S.call p := by
  rw [S.head_eq, s.neighbor_induct («P» := (S.pin p = S.pin ·)) p rfl
      (names q i h h.trans (S.pair q i mk 0 s.n_pos).2.symm) s.origin]
  rfl

def deal : B.Deal x := mk S.call ν p mk _ by
  use bal_tab.mpr mk _ S.inner_match p, S.roots p, Knit.exposes_tab.mpr J
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simpa [Scale.invoke,  S.head_call ..] using S.woven v |>.1 a hv
  rw [s.ask_cable, S.panel p |>.eq_root hv]
  rfl

end Snapshot

/-! ## Building  -/

variable {x : s.Input}
structure Run (t : B.Deal x) where
  «V» : s.pid → Type
  [finite (p ) : Finite <| «V» p]
  tile p : «V» p → B.kit.R
  «G» p : Map _
  fits p : «G» p |>.Match <| onPorts B.kit.sock <| tile p
  tab p : Multiset.tab F tile p = V t.2 p rows

namespace Run
attribute [instance] finite
open Map
variable {t : B.Deal x} (r : Run t) (p)
def f (v : Sigma r.V) : B.Record := (s.header x t.1 v.1, r.tile v.1 v.2)
def panel := (t.2 p |>.valid.sound F r.tab p <| r.fits p).2
abbrev map  := s.joinCables r.panel
theorem bit {v a} : B.kit.terminal G r.tile p v = some a → B.kit.bit G r.tile p v = s.ask
    W s.invoke x t.1 p a :=
  by
  intro hv
  apply t.2 p |>.valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr mk v rfl

abbrev plug d := onDart r.f <| embedDart p d
abbrev stub := s.cableStub r.panel p
theorem slot i j : B.Slot F B.forget G r.plug p G r.stub p (i,j) i j :=
  by
  use r.panel p |>.terminal_root _
  rfl
theorem eq_stub {d i j} (hs : B.Slot F B.forget G r.plug p d i j) :
    d = r.stub p (i,j) := Prod.ext (r.panel p |>.eq_root hs.1) hs.2
def bit_stub i j := r.bit _ (r.slot p i j).1 |>.trans <| s.ask_cable ..
theorem link_forward d :
    B.Linked G r.plug p d <| onDart r.f <| r.map.flip <| embedDart p d := by
  by_cases hd : d ∈ Set.range F r.stub p
  obtain ⟨⟨i,j⟩,rfl⟩ := hd
  rw [s.joinCables_flip_stub]
  refine .inr ⟨i, ⟨receipt j Res r.slot r.slot .., J, J⟩, rfl,rfl⟩
  exact r.bit_stub .. |>.trans <| t.1.2.property .. |>.trans (r.bit_stub ..).symm
  have h := r.fits p <| r.stub p (i,j)
  rwa [show V r.G p flip Res r.stub = _ from V r.panel p flip_root _] at h
  exact s.joinCables_flip_other r.panel p d hd ▸ .inl mk ⟨fun receipt i j h => hd mk _ r.eq_stub p h
      |>.symm,
    r.fits ..⟩ rfl

theorem link_back {d } q {d' }
    (h : B.Linked G r.plug p d <| r.plug q d') : embedDart q d' = r.map.flip G embedDart p d := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  have : q = p := congrArg Prod.fst hh
  subst q
  rw [s.joinCables_flip_other r.panel p d <| by
    rintro ⟨⟨i,j⟩,rfl⟩
    exact hn receipt i j r.slot ..]
  apply congrArg
  exact t.2 p |>.valid.sock_inj F r.tab p <| Eq.trans hf (r.fits ..).symm
  change q = s.neighbor p i at hq
  subst q
  rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]

theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven
    | .«mk» p v => ⟨μ a hv r.bit p hv |>.trans <| s.ask_early .., ν «u» r.link_forward p
        (v,«u»)⟩
  inj := by
    rintro ⟨p,v⟩ ⟨q,«w»⟩ h
    have : p = q := congrArg (·.1.1) h
    subst q
    exact congrArg _ <| t.2 p |>.valid.inj F r.tab p <| congrArg Prod.snd h
  unique H h := by
    apply Map.ext
    funext d
    have hl := linked h d
    generalize H.flip d = e at *
    rcases d with ⟨⟨p,v⟩,i⟩
    rcases e with ⟨⟨q,«w»⟩,j⟩
    exact r.link_back p (d := (v,i)) q (d' := («w»,j)) hl
  preconn := by
    let : Q p Nonempty _ := ν p ⟨s.cableStub F panel r p (.«mk» 0 s.L_pos,.«mk» 0 s.n_pos) |>.1⟩
    apply join_preconn_iff _ _ _ _ _ _ (F panel r · |>.preconn) |>.mpr
    exact ν p s.neighbor_induct p .refl names _ i ih .«tail» ih mk (i,.«mk» 0 s.n_pos) rfl
  sparse := SparseGenus.sparse <| s.joinCables_limited _
end Run

theorem correct [SparseGenus] («B» : Bus s) : B.Correct where
  neat x t := by
    choose «V» _ f hf using ν p Multiset.exists_tab _
    choose «G» hG using ν p t.2 p |>.valid.exists_match <| hf p
    let r : Run t := .«mk» «V» f «G» hG hf
    refine ⟨_, inferInstance, r.f, r.map, J, r.neat⟩
    rw [Multiset.tab_sigma, Multiset.sum_tab, records]
    simp_rw [← r.tab, Multiset.map_tab]
    rfl
  extract x m hm := by
    obtain ⟨«V»,_,f,«G»,rfl,h⟩ := hm.weavable
    let «S» : Snapshot .. := .«mk» «V» «G» f h hm.inputs
    use S.deal, by
      rw [← Multiset.tab_reindex (Equiv.sigmaFiberEquiv _ : Sigma S.Local ≃ S.V),
        Multiset.tab_sigma, Multiset.sum_tab]
      apply Finset.sum_congr rfl
      intro p _
      change V Multiset.tab _ map F Prod.mk W s.header x S.call p =
        Multiset.tab fun v : S.Local p => S.f v
      simp
      apply congrArg
      funext v
      rw [← S.head_call ..]
