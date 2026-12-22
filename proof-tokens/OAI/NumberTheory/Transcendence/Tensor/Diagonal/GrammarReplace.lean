-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper

/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function Window Classical
/-- Deck decorated with a good partition. -/
structure CutDeck b D rate cap extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own r p : peer (sock r p).1 = part r
  guarantee {V } [Finite V] {x } {f }
      (hv : toKnit.Valid x <| Multiset.tab f) {G : Map V} (hm : G.Match <| onPorts sock f) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

namespace CutDeck
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

def outer (s : Socket L.K)  := L.peer s.1 ≠ L.peer s.2
theorem outer_iff {V } {G : Map V} {f } (hm : G.Match <| onPorts L.sock f)
    d : L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  have : (onPorts L.sock ..).2 = (onPorts L.sock ..).1 := congrArg Prod.fst (hm d).symm
  rw [outer, this, L.own, L.own]

/-- Layout of a part as a window. -/
structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part v : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term v : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross d : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside <| onPorts L.sock row
  lift : W.G.OpenLift <| List.ofFn W.stub
  pos : (∀ v, W.terminal v = none) → 0 < k

@[ext] structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

variable {L}
namespace Desc
variable (d : L.Desc)
def layout  := d.spec.choose
abbrev k := d.layout.k
abbrev W : Window b d.k := d.layout.W
abbrev row (v : d.W.V)  := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge s := onPorts L.sock d.row <| d.W.stub s
abbrev rule (v : d.W.V)  := L.rule <| d.row v
abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass q := L.mass q d.rows
abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ cap := d.card ▸ d.layout.small
theorem k_le : d.k ≤ 4 * d.size := by
  simpa [d.card, mul_comm] using Nat.card_le_card_of_injective _ d.W.inj

theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos
theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  simp [terms, Knit.terms_zero, ← d.tab_row, W, row, d.layout.term]

theorem k_pos (h : d.terms = 0) : 0 < d.k := d.layout.pos <| d.terms_zero.mp h
end Desc

variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2
instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1

/-! ### Existence of decomposition -/

/-- Realize a single part as a descriptor. -/
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x <| Multiset.tab f) i (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab fun v : {v // L.part (f v) = i} => f v.1 := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p v := L.part (f v) = i
  let H := G.induce p
  have conn  := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart <| Subtype p) := ¬ p (G.flip (d.1,d.2)).1
  have fixed d hd : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep v (ht : L.terminal (g v) ≠ none) : p (G.flip (v,0)).1
  simpa  [hp.stub v.1 ht] using v.2
  obtain ⟨v,hv⟩ := hi
  refine .intro ⟨_, ⟨k,
      .mk _ inferInstance ⟨v,hv⟩ H conn stub inj (fun s => fixed _ <| (range _).mp ⟨_,rfl⟩) _ (by
        intro u ht
        rw [G.induce_flip_of_pos _ _ <| sep u ht]
        simp [hp.stub u.1 ht]) fun u ht h => (range _).mp h <| sep u ht,
      g,
      i,
      fun u => u.2,
      ?_,
      fun _ => rfl,
      cut.small i,
      ?_,
      ?_,
      lift,
      ?_⟩, rfl⟩ rfl
  obtain ⟨w,hw,hn⟩ := cut.leader v
  use ⟨w,hw.trans hv⟩, hn.trans hv
  rintro ⟨⟨u,hu⟩,j⟩
  refine (L.outer_iff hm (u,j)).trans <| Iff.trans ?_ (range _).symm
  grind
  rintro ⟨u,j⟩ hd
  exact G.induce_flip_of_pos _ _ (not_not.mp fun h => hd <| (range _).mpr h) ▸ hm _
  intro he
  by_contra hk
  have all w  := (hp.preconn v w).induct hv <| by
    intro u j hu
    by_contra hc
    obtain ⟨s,_⟩ := (range (.mk u hu,j)).mpr hc
    exact hk <| Fin.pos s
  obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
  cases hw.symm.trans <| he ⟨w,all w⟩

/-- Flatten a multiset of descriptors. -/
def flat (p : Multiset L.Desc) := p.bind Desc.rows
theorem cover [HasOpenLift] (c : L.Cfg x) : ∃ p , flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid v := L.part <| f v
  choose d hd using fun i : Set.range pid => realize hv i i.2
  use Multiset.tab d
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex
    ((Equiv.sigmaCongrRight fun i => Equiv.subtypeEquivRight fun _ => Subtype.ext_iff.symm).trans
      <| Equiv.sigmaFiberEquiv <| Set.rangeFactorization pid) f,
    Multiset.tab_sigma _]
  rfl

/-! ### Presenting an assembly -/

section
variable {I : Type} (d : I → L.Desc)
abbrev arity i := (d i).k
abbrev windows i : Window b <| arity d i := (d i).W
abbrev present (v : Vert <| windows d)  := (d v.1).row v.2
theorem tab_present [Finite I] : Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,  funext fun i => (d i).tab_row]
  rfl

abbrev stubs (s : Stubs <| arity d) := (d s.1).edge s.2
theorem cross i p :
    L.outer (onPorts L.sock (present d) <| inc _ i p) ↔
      p ∈ Set.range (windows ..).stub := (d i).layout.cross p

theorem glue_match {φ } (hinv : Involutive φ)
    (hφ : Fits φ <| stubs d) : (glue _ φ hinv).Match <| onPorts L.sock <| present d :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩

variable [Finite I]
theorem bal_flat : Bal L.sock (flat <| Multiset.tab d) ↔ InBal (Multiset.tab <| stubs d) := by
  rw [← tab_present]
  constructor
  rw [Bal, sockets_tab]
  intro h
  exact inBal_boundary _ (s := onPorts L.sock <| present d)
    L.outer (fun _ => ne_comm) (cross d) h
  intro h
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
  exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩

/-! ### Uniqueness of decomposition -/

theorem id_injective (hv : L.Valid x <| flat <| Multiset.tab d) :
    Injective fun i => (d i).layout.id := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  exact congrArg Sigma.fst (hinj <| (hu.trans he).trans hv.symm : (.mk .. : Vert <| windows d) = .mk
    ..)

theorem desc_injective (hv : L.Valid x <| flat <| Multiset.tab d) : Injective d :=
  fun _ _ h => id_injective d hv <| congrArg (fun d => d.layout.id) h

open Classical in
theorem filter_flat (hv : L.Valid x <| flat <| Multiset.tab d) i :
    (flat <| Multiset.tab d).filter fun r => L.part r = (d i).layout.id = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨.mk ..,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  exact fun v w h => eq_of_heq (Sigma.mk.inj <| congrArg Subtype.val h).2
  rintro ⟨⟨j,v⟩,he⟩
  have  := id_injective d hv <| ((d j).layout.part v).symm.trans he
  subst j
  exact .intro v rfl
end

open Classical in
theorem mem_flat {p } (hv : L.Valid x <| flat p) r :
    r ∈ p ↔ (flat p).filter fun a => L.part a = r.layout.id = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  simp
  constructor
  rintro ⟨i,rfl⟩
  exact filter_flat d hv i
  intro he
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
  rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
  obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
  use i, Desc.ext ?_
  rw [← filter_flat d hv i, ((d i).layout.part v).symm.trans ha, he]

/-! ### Exhibits -/

/-- A presentation by descriptors, together with wiring. -/
structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs _ → Stubs _
  inv : Involutive φ
  fits : Fits φ <| stubs d
attribute [instance] Exhibit.finite
theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty <| L.Exhibit c := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp <| (bal_flat d).mp <| hp.symm ▸ c.valid.bal
  exact .intro ⟨I,d,hp,φ,hinv,hφ⟩

namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem valid : L.Valid x <| flat <| Multiset.tab P.d := P.rows.symm ▸ c.valid
theorem inj : Injective P.d := desc_injective P.d P.valid
theorem tab : Multiset.tab (present P.d) = c.rows := (tab_present _).trans P.rows
theorem tab_unique {p } (hp : flat p = c.rows) : p = Multiset.tab P.d := by
  have hv  := hp.symm ▸ c.valid
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.Nodup.ext (Multiset.nodup_tab.mpr <| desc_injective d hv)
    <| Multiset.nodup_tab.mpr P.inj]
  intro 
  rw [mem_flat hv, mem_flat P.valid, hp, P.rows]

abbrev disk : Map <| Vert <| windows P.d := glue _ P.φ P.inv
theorem realized : P.disk.Match <| onPorts L.sock <| present P.d := glue_match P.d P.inv P.fits
theorem panel : P.disk.Panel <| terminals _ := (funext fun v => (Desc.layout _).term v.2 : terminals
  _ = L.terminal ∘ present P.d).symm ▸ (c.valid.sound P.tab P.realized).2

theorem size : ∑ i, (P.d i).size = c.rows.card := by
  simp [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]

theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos

theorem terms : ∑ i, (P.d i).terms = b := by
  apply Eq.trans _ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]

theorem mass q : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]

theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]

theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hb := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2.bound 0 P.panel.sparse
  rw [← P.tab, Multiset.card_tab]
  suffices ∑ i, (P.d i).k = P.disk.cross pid by
    rwa [this]
  obtain ⟨e,_⟩ := stub_bijective _
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    fun i d => (L.outer_iff P.realized _).symm.trans <| cross ..
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp 

abbrev Data l := Boundary P.φ l
theorem data_card l : Fintype.card (P.Data l) = 2^(l * ∑ i, (P.d i).k) := Boundary.card ..
end Exhibit

def Desc.value (d : L.Desc)  := d.W.part d.rule
theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l } (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor _ L.toDeck P.inv c P.tab P.realized fun v => hs _

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

/-- A single alternative. -/
structure Alt (d : L.Desc) where
  W : Window ..
  subs : d.W.Subs W
  bit : W.V → Bool
  roots : (Multiset.tab W.terminal).count (some ⟨0,L.pos⟩) = L.roots d.rows
  exposes x :
    (∀ v i, W.terminal v = some i → bit v = x i) ↔ L.Exposes x d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap v s : |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt
variable {d : L.Desc} (a : Alt d)
def size := Nat.card a.W.V
def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
def value  := a.W.part a.rule
end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → E → ℤ

namespace Catalog
variable {E : Type} (C : L.Catalog E)
abbrev J d := Fin <| C.count d
abbrev Tag := (d : L.Desc) × C.J d
abbrev win (t : C.Tag)  := (C.alt t.1 t.2).W
abbrev edge (t : C.Tag) := t.1.edge
abbrev R := Vert C.win
def bit (r : C.R) := (C.alt ..).bit r.2
def terminal (r : C.R) := (C.win r.1).terminal r.2
abbrev sock := Zipper.sock C.win C.edge

/-- Input expansion of a multiset of tags. -/
def before (p : Multiset C.Tag) := flat <| p.map Sigma.fst

/-- Output expansion. -/
def after (p : Multiset C.Tag) := p.bind <| Zipper.rows C.win

/-- Repackaging map (inverse of `after` on balanced records). -/
abbrev pack := Zipper.pack C.win
theorem bal_after p : Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, Zipper.balanced, before, Multiset.map_tab, bal_flat]

theorem roots_after p :
    ((C.after p).map C.terminal).count (some ⟨0,L.pos⟩) = L.roots (C.before p) := by
  rw [after, Knit.roots, before, flat, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_bind, Multiset.count_bind, Multiset.count_bind]
  congr 
  funext 
  rw [Zipper.rows, Multiset.map_tab]
  exact (C.alt ..).roots

theorem pack_after p : C.pack (C.after p) = p := Zipper.pack_flat ..
theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) : C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h

/-- Soundness after expansion, reduced to the case where the input
expansion is already known valid. -/
theorem sound_valid {V } [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match <| onPorts C.sock g) {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g) (hv : L.Valid x <| C.before <| Multiset.tab f)
      :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d i := (f i).1
  replace hv : L.Valid x <| flat <| Multiset.tab d := by rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp <| (bal_flat d).mp hv.bal
  let P : L.Exhibit ⟨_,hv⟩ := .mk I d rfl φ hinv hφ

  rw [after, ← Zipper.tab_present] at he
  apply Map.Match.transfer (Zipper.matches_glue C.win C.edge f hinv hφ) hm he <|
    Zipper.injective_sock C.win C.edge f (fun _ _ h => P.inj <| congrArg Sigma.fst h)
      <| (hv.sock_inj P.tab).comp <| embedStub_injective _
  exact glue_subs  (fun i => (C.alt ..).subs) P.panel

theorem sound {V } [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match <| onPorts C.sock g)
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid ((C.bal_after p).mp <| hp.symm ▸ hb) (by rwa [←
    C.roots_after p, hp]) <| by
    obtain ⟨v⟩ := hne
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp (hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩ : g v ∈ C.after
      p)
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p := Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩
    grind
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key ..
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt ..).heat r.2
  rule r := (C.alt ..).rule r.2
  cheap r := (C.alt ..).cheap r.2

theorem valid_after p :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.Exposes x (C.after p) ↔ L.Exposes x (C.before p)
  erw [before, flat, Multiset.bind_map, Knit.exposes_bind, Knit.exposes_bind]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  erw [Knit.exposes_tab]
  exact (C.alt ..).exposes _
  use fun h => ⟨(C.bal_after p).mp h.1, (C.roots_after p).symm.trans h.2, he.mp h.3⟩, fun h =>
    ⟨(C.bal_after p).mpr h.1, (C.roots_after p).trans h.2, he.mpr h.3⟩

/-- Send a new configuration to the old. -/
def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨_, (C.valid_after _).mp <| (C.after_pack u.valid.bal).symm ▸ u.valid⟩

section
variable {c : L.Cfg x} (P : L.Exhibit c)
abbrev Choices := (i : P.I) → C.J <| P.d i
abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨_,j i⟩
abbrev tags j := Multiset.tab <| C.tag P j
theorem before_tags j : C.before (C.tags P j) = c.rows := by
  simp_all [before, tags, Multiset.map_tab, P.rows]

/-- Expand an exhibit with a tuple of choices. -/
def expand (j : C.Choices P) : C.output.Cfg x :=
  by
  use C.after <| C.tags P j
  rw [C.valid_after, C.before_tags]
  exact c.valid

theorem back_expand j : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack <| C.after _) = _
  rw [C.pack_after, C.before_tags]

theorem surj u (h : C.back u = c) : ∃ j, C.expand P j = u := by
  obtain ⟨g,hj,hg⟩ := Multiset.exists_tab_of_map_eq <| P.tab_unique <| congrArg Knit.Cfg.rows h
  obtain ⟨j,rfl⟩ := Deck.sigma_decompose g hg
  use j, Knit.Cfg.ext <| (congrArg C.after hj).trans <| C.after_pack u.valid.bal

/-- No overcount, no undercount. -/
def equiv : C.Choices P ≃ {u // C.back u = c} := by
  refine Equiv.ofBijective (fun j => ⟨_,C.back_expand ..⟩) ⟨?_,
    fun u => (C.surj P u.1 u.2).imp fun _ => Subtype.ext⟩
  intro j k h
  exact funext fun i => eq_of_heq (Sigma.mk.inj <| congrFun (Multiset.tab_ext P.inj (p := Sigma.fst)
    (fun _ => rfl) (fun _ => rfl) (by
    rw [← C.pack_after <| C.tags .., ← C.pack_after <| C.tags P k]
    exact congrArg (fun u => C.pack u.val.rows) h : C.tags .. = C.tags ..)) i).2
end

/-! ### Accounting identities -/

theorem charge_cases t (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by grind [output]

variable {c : L.Cfg x} (P : L.Exhibit c)
theorem size j : (C.expand P j).rows.card = ∑ i, (C.alt _ <| j i).size := by
  change (C.after _).card = _
  rw [after, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl

theorem mass q j :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt _ <| j i).mass q := by
  erw [Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  erw [Knit.mass, Multiset.map_tab]
  rfl

theorem cost j :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge _ (j i) := by
  erw [Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  let := Fintype.ofFinite (C.win <| C.tag P j i).V
  erw [Knit.cost, Multiset.map_tab, Multiset.sum_tab]
  dsimp  [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  simp
  exact fun _ h => ite_eq_right h

theorem weight {l } (hs : ∀ d j v, ((C.alt d j).rule v).Small l) j :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt _ <| j i).value (y.get i) :=
  deck_factor _ C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    fun v => hs ..
end Catalog
end CutDeck
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
