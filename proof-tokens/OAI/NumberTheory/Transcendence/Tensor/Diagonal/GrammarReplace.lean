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
structure CutDeck b D rate «cap» extends Deck b D where
  Id : Type
  name : «R» → Id
  part : «R» → Id
  peer : K → Id
  own r p : peer (sock r p).1 = part r
  guarantee {«V» } [Finite «V»] {x f }
      (hv : toKnit.Valid x <| Multiset.tab f) {«G» : Map «V»} : F G.Match G onPorts sock f →
          Injective (name ∘ f) ∧ Cut «G» (name ∘ f) (part ∘ f) rate «cap»

namespace CutDeck
variable {b : ℕ} {D : Type} {rate «cap» : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate «cap»)

def outer (s : Socket L.K)  := L.peer s.1 ≠ L.peer s.2
theorem outer_iff {«V» } {«G» : Map «V»} {f } (hm : G.Match <| onPorts L.sock f)
    d : L.outer W onPorts L.sock f d ↔ L.part F f d.1 ≠ L.part F f (G.flip d).1 := by
  have : (onPorts L.sock ..).2 = (onPorts L.sock ..).1 := congrArg Prod.fst V hm d symm
  rw [outer, this, L.own, L.own]

/-- Layout of a part as a window. -/
structure Layout where
  «k» : ℕ
  «W» : Window b «k»
  row : W.V → L.R
  id : L.Id
  part v : L.part F row v = id
  leader : E v L.name F row v = id
  term v : W.terminal v = L.terminal F row v
  small : Nat.card W.V ≤ «cap»
  cross d : L.outer W onPorts L.sock row d ↔ d ∈ Set.range W.stub
  inside : W.Inside <| onPorts L.sock row
  lift : W.G.OpenLift <| List.ofFn W.stub
  pos : (Q v W.terminal v = none) → OVal «k»

@[ext] structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

variable {L}
namespace Desc
variable (d : L.Desc)
def layout  := d.spec.choose
abbrev «k» := d.layout.k
abbrev «W» : Window b d.k := d.layout.W
section
variable (v : d.W.V)
abbrev row := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge s := onPorts L.sock d.row <| d.W.stub s
abbrev rule := L.rule <| d.row v
end
abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass q := L.mass q d.rows
abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ «cap» := d.card ▸ d.layout.small
theorem k_le : d.k ≤ 4 * d.size := by
  simpa [d.card, mul_comm] using Nat.card_le_card_of_injective _ d.W.inj

def size_pos := d.card ▸ Nat.card_pos
theorem terms_zero : d.terms = 0 ↔ Q v d.W.terminal v = none := by
  simp [terms, Knit.terms_zero, ← d.tab_row, «W», row, d.layout.term]

theorem k_pos (h : d.terms = 0) : OVal d.k := d.layout.pos <| d.terms_zero.mp h
end Desc

variable (L) in
theorem card_desc : Nat.card L.Desc ≤ u F Nat.card L.R^«cap» :=
  finite_card_soup (μ _ _ Desc.ext) Desc.small |>.2
instance : Finite L.Desc := finite_card_soup (μ _ _ Desc.ext) Desc.small |>.1

/-! ### Existence of decomposition -/

/-- Flatten a multiset of descriptors. -/
def flat (p : Multiset L.Desc) := p.bind Desc.rows

/-! ### Presenting an assembly -/

section
variable {I : Type} (d : I → L.Desc)
abbrev arity i := d i |>.«k»
abbrev windows i : Window b <| arity d i := d i |>.«W»
abbrev present (v : Vert <| windows d)  := d v.1 |>.row v.2
theorem tab_present [Finite I] : Multiset.tab F present d = flat F Multiset.tab d := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,  funext (d · |>.tab_row)]
  rfl

abbrev stubs (s : Stubs <| arity d) := d s.1 |>.edge s.2
def cross i p := d i |>.layout.cross p

theorem glue_match {φ } (hinv : Involutive φ)
    (hφ : Fits φ <| stubs d) : glue _ φ hinv |>.Match <| onPorts L.sock <| present d :=
  match_glue_iff .. |>.mpr ⟨(d · |>.layout.inside), hφ⟩

variable [Finite I]
theorem bal_flat : Bal L.sock w flat Multiset.tab d ↔ InBal w Multiset.tab stubs d := by
  rw [← tab_present]
  constructor
  rw [Bal, sockets_tab]
  intro h
  exact inBal_boundary _ (s := onPorts L.sock <| present d)
    L.outer (k ne_comm) F cross d h
  intro h
  obtain ⟨φ,hinv,hφ⟩ := inBal_tab _ |>.mp h
  exact bal_tab.mpr mk _ glue_match d hinv hφ

/-! ### Uniqueness of decomposition -/

variable (hv : L.Valid x <| flat <| Multiset.tab d)
include hv
theorem id_injective :
    Injective (d · |>.layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  have hinj := L.guarantee hv hm |>.1
  intro i j he
  obtain ⟨«u»,hu⟩ := d i |>.layout.leader
  obtain ⟨v,hv⟩ := d j |>.layout.leader
  exact congrArg Sigma.fst (hinj <| hu.trans he |>.trans hv.symm : T Res .«mk» w Vert windows d
      = .«mk»
    ..)

theorem desc_injective : Injective d :=
  names _ _ h id_injective d hv <| congrArg (·.layout.id) h

open Classical in
theorem filter_flat i :
    (flat <| Multiset.tab d).filter (L.part · = (d i).layout.id) = V d i rows := by
  rw [← tab_present, Multiset.filter_tab, ← d i |>.tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr mk G Equiv.ofBijective
      (ν v mk Res .«mk» d i |>.layout.part v) J k rfl
  constructor
  exact names v «w» h eq_of_heq (Sigma.mk.inj <| congrArg Subtype.val h).2
  rintro ⟨⟨j,v⟩,he⟩
  have  := id_injective d hv <| d j |>.layout.part v |>.symm.trans he
  subst j
  exact .intro v rfl
end

/-! ### Exhibits -/

/-- A presentation by descriptors, together with wiring. -/
structure Exhibit (L : CutDeck b D rate «cap») (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat F Multiset.tab d = c.rows
  φ : Stubs _ → Stubs _
  inv : Involutive φ
  fits : Fits φ <| stubs d
attribute [instance] Exhibit.finite
theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty <| L.Exhibit c := by
  obtain ⟨p,hp⟩ : E p flat p = c.rows
  obtain ⟨m,hv⟩ := c
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  let pid v := L.part <| f v
  choose d hd using fun i : Set.range pid => (by
    obtain ⟨«G»,hm⟩ := hv.exists_match rfl
    have hp := hv.sound rfl hm |>.2
    have cut := L.guarantee hv hm |>.2
    let p v := L.part F f v = i
    let H := G.induce p
    have conn  := cut.part i
    let g (v : Subtype p) := f v.1
    let «S» (d : Dart <| Subtype p) := ¬ p (G.flip (d.1,d.2)).1
    have fixed d hd : H.flip d = d := G.induce_flip_of_neg _ _ hd
    obtain ⟨«k»,stub,inj,range,lift⟩ := HasOpenLift.order H conn «S» fixed
    have sep v (ht : L.terminal F g v ≠ none) : p (G.flip (v,0)).1
    simpa  [hp.stub v.1 ht] using v.2
    obtain ⟨v,hv⟩ := i.2
    refine .intro ⟨_, ⟨«k»,
        .«mk» _ inferInstance ⟨v,hv⟩ H conn stub inj (ν s fixed _ <| range _ |>.mp mk _ rfl) _ (by
          intro «u» ht
          rw [G.induce_flip_of_pos _ _ <| sep «u» ht]
          simp [hp.stub «u».1 ht]) names «u» ht h range _ |>.mp h <| sep «u» ht,
        g,
        i,
        Subtype.property,
        J,
        k rfl,
        cut.small i,
        J,
        J,
        lift,
        J⟩, rfl⟩ rfl
    obtain ⟨«w»,hw,hn⟩ := cut.leader v
    use mk «w» hw.trans hv, hn.trans hv
    rintro ⟨⟨«u»,hu⟩,j⟩
    refine L.outer_iff hm («u»,j) |>.trans <| Iff.trans J V range _ symm
    grind
    rintro ⟨«u»,j⟩ hd
    exact G.induce_flip_of_pos _ _ (not_not.mp ν h hd <| range _ |>.mpr h) ▸ hm _
    intro he
    by_contra hk
    have all «w»  := hp.preconn v «w» |>.induct hv <| by
      intro «u» j hu
      by_contra hc
      obtain ⟨s,_⟩ := range (.«mk» «u» hu,j) |>.mpr hc
      exact hk <| Fin.pos s
    obtain ⟨«w»,hw,_⟩ := hp.each mk 0 L.pos
    cases hw.symm.trans <| he ⟨«w»,all «w»⟩: ∃ d : L.Desc,d.rows = Multiset.tab fun v : {v // L.part
        F f v = i} => f v.1)
  use Multiset.tab d
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex
    w (Equiv.sigmaCongrRight ν i Equiv.subtypeEquivRight k Subtype.ext_iff.symm).trans
        Equiv.sigmaFiberEquiv F Set.rangeFactorization pid f,
    Multiset.tab_sigma _]
  rfl
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := inBal_tab _ |>.mp <| bal_flat d |>.mp <| hp.symm ▸ c.valid.bal
  exact .intro ⟨I,d,hp,φ,hinv,hφ⟩

namespace Exhibit
variable {c : L.Cfg x} («P» : L.Exhibit c)
def valid := P.rows.symm ▸ c.valid
def inj := desc_injective P.d P.valid
def tab := tab_present _ |>.trans P.rows
theorem tab_unique {p } : flat p = c.rows → p = Multiset.tab P.d := by
  have auxLemma {p } (hv : L.Valid x <| flat p) r :
    r ∈ p ↔ V flat p filter (L.part · = r.layout.id) = r.rows
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  simp
  constructor
  rintro ⟨i,rfl⟩
  exact filter_flat d hv i
  intro he
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
  rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
  obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
  use i, Desc.ext J
  rw [← filter_flat d hv i, d i |>.layout.part v |>.symm.trans ha, he]
  intro hp
  have hv  := hp.symm ▸ c.valid
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.Nodup.ext F Multiset.nodup_tab.mpr G desc_injective d hv
    <| Multiset.nodup_tab.mpr P.inj]
  intro
  rw [auxLemma hv, auxLemma P.valid, hp, P.rows]

abbrev disk : Map <| Vert <| windows P.d := glue _ P.φ P.inv
def realized := glue_match P.d P.inv P.fits
def panel := (funext ν v Desc.layout _ |>.term v.2 : terminals
  _ = L.terminal ∘ present P.d).symm ▸ c.valid.sound P.tab P.realized |>.2

theorem size : S i V P.d i size = c.rows.card := by
  simp [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]

theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) μ i _ show 1 ≤ V P.d i size from V P.d i size_pos

theorem terms : S i V P.d i terms = b := by
  apply Eq.trans _ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]

theorem mass q : S i V P.d i mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]

theorem cost : S i V P.d i cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]

theorem bound [SparseGenus] : rate * S i V P.d i «k» ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hb := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2.bound 0 P.panel.sparse
  rw [← P.tab, Multiset.card_tab]
  suffices S i V P.d i «k» = P.disk.cross pid by
    rwa [this]
  obtain ⟨e,_⟩ := stub_bijective _
    (p := ν d pid d.1 ≠ pid (P.disk.flip d).1)
    μ i d L.outer_iff P.realized _ |>.symm.trans <| cross ..
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp

abbrev Data l := Boundary P.φ l
end Exhibit

def Desc.value (d : L.Desc)  := d.W.part d.rule
theorem Exhibit.weight {c : L.Cfg x} («P» : L.Exhibit c) {l } (hs : Q r L.rule r |>.Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, V P.d i value F y.get i :=
  deck_factor _ L.toDeck P.inv c P.tab P.realized ν v hs _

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
  «W» : Window ..
  subs : d.W.Subs «W»
  bit : W.V → Bool
  roots : V Multiset.tab W.terminal count (some mk 0 L.pos) = L.roots d.rows
  exposes x :
    (R v i W.terminal v = some i → bit v = x i) ↔ L.Exposes x d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap v s : |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt
variable {d : L.Desc} (a : Alt d)
def size := Nat.card a.W.V
def mass (q : ℕ) := Multiset.tab (q ^ a.heat ·) |>.sum
def value  := a.W.part a.rule
end Alt

structure Catalog (L : CutDeck b D rate «cap») («E» : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin F count d → Alt d
  charge : (d : L.Desc) → Fin F count d → «E» → ℤ

namespace Catalog
variable {«E»} («C» : L.Catalog «E»)
abbrev «J» d := Fin <| C.count d
abbrev Tag := (d : L.Desc) × C.J d
section
variable (t : C.Tag)
abbrev win := C.alt t.1 t.2 |>.«W»
abbrev edge := t.1.edge
end
abbrev «R» := Vert C.win
section
variable (r : C.R)
def bit := C.alt .. |>.bit r.2
def terminal := C.win r.1 |>.terminal r.2
end
abbrev sock := Zipper.sock C.win C.edge

section
variable (p : Multiset C.Tag)
/-- Input expansion of a multiset of tags. -/
def before := flat <| p.map Sigma.fst

/-- Output expansion. -/
def after := p.bind <| Zipper.rows C.win
end

/-- Repackaging map (inverse of `after` on balanced records). -/
abbrev pack := Zipper.pack C.win
theorem bal_after p : Bal C.sock F C.after p ↔ Bal L.sock F C.before p := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, Zipper.balanced, before, Multiset.map_tab, bal_flat]

theorem roots_after p :
    (C.after p |>.map C.terminal).count (some mk 0 L.pos) = L.roots F C.before p := by
  rw [after, Knit.roots, before, flat, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_bind, Multiset.count_bind, Multiset.count_bind]
  congr
  funext
  rw [Zipper.rows, Multiset.map_tab]
  exact C.alt .. |>.roots

theorem pack_after p : C.pack F C.after p = p := Zipper.pack_flat ..
def after_pack {m : Multiset C.R} (h : Bal C.sock m) := Zipper.flat_pack _ _ h

theorem sound {«V»} [Finite «V»] (hne: Nonempty «V») («G»: Map «V») (g: «V» →
    C.R): F G.Match G onPorts C.sock g → (Multiset.tab g |>.map C.terminal).count
    (some mk 0 L.pos) ≤ 1 →
    Injective G onPorts C.sock g ∧ G.Panel (C.terminal ∘ g) :=
  by
  intro hm hr
  have hb := bal_tab.mpr mk _ hm
  obtain ⟨p,hp⟩ : E p C.after p = Multiset.tab g := mk _ C.after_pack hb
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid (C.bal_after p |>.mp <| hp.symm ▸ hb) (by rwa [←
    C.roots_after p, hp]) <| by
    obtain ⟨v⟩ := hne
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp (hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩ : g v ∈ C.after
      p)
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have: a ∈ C.before p:= Multiset.mem_bind.mpr receipt t.1
        (Multiset.mem_map.mpr receipt t ht rfl) ha
    grind
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  let d i := f i |>.1
  replace hv : L.Valid x <| flat <| Multiset.tab d := by rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := inBal_tab _ |>.mp <| bal_flat d |>.mp hv.bal
  let «P» : L.Exhibit mk _ hv := .«mk» I d rfl φ hinv hφ

  rw [after, ← Zipper.tab_present] at hp
  apply Map.Match.transfer (Zipper.matches_glue C.win C.edge f hinv hφ) hm hp <|
    Zipper.injective_sock C.win C.edge f (names _ _ h P.inj <| congrArg Sigma.fst h)
      <| hv.sock_inj P.tab |>.comp <| embedStub_injective _
  exact glue_subs  (ν i C.alt .. |>.subs) P.panel

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def output : Deck b «E» where
  «R» := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key ..
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := C.alt .. |>.heat r.2
  rule r := C.alt .. |>.rule r.2
  cheap r := C.alt .. |>.cheap r.2

theorem valid_after p :
    C.output.Valid x F C.after p ↔ L.Valid x F C.before p := by
  have he : C.output.Exposes x F C.after p ↔ L.Exposes x F C.before p
  erw [before, flat, Multiset.bind_map, Knit.exposes_bind, Knit.exposes_bind]
  refine forall_congr' ν t forall_congr' k J
  erw [Knit.exposes_tab]
  exact C.alt .. |>.exposes _
  use ν h ⟨C.bal_after p |>.mp h.1,C.roots_after p |>.symm.trans h.2,he.mp h.3⟩,ν h ⟨C.bal_after p
      |>.mpr h.1,C.roots_after p |>.trans h.2,he.mpr h.3⟩

/-- Send a new configuration to the old. -/
def back («u» : C.output.Cfg x) : L.Cfg x :=
  mk _ C.valid_after _ |>.mp <| V C.after_pack u.valid.bal symm ▸ u.valid

section
variable {c : L.Cfg x} («P» : L.Exhibit c)
abbrev Choices := (i : P.I) → C.J <| P.d i
abbrev tag : C.Choices «P» → P.I → C.Tag := μ j i mk _ j i
abbrev tags j := Multiset.tab <| C.tag «P» j
theorem before_tags j : C.before G C.tags «P» j = c.rows := by
  simp_all [before, tags, Multiset.map_tab, P.rows]

/-- Expand an exhibit with a tuple of choices. -/
def expand : C.Choices «P» → C.output.Cfg x := by
  intro j
  use C.after <| C.tags «P» j
  rw [C.valid_after, C.before_tags]
  exact c.valid

theorem surj «u» : C.back «u» = c → E j C.expand «P» j = «u» := by
  intro h
  obtain ⟨g,hj,hg⟩ := Multiset.exists_tab_of_map_eq <| P.tab_unique <| congrArg Knit.Cfg.rows h
  obtain ⟨j,rfl⟩ := Deck.sigma_decompose g hg
  use j, Knit.Cfg.ext <| congrArg C.after hj |>.trans <| C.after_pack u.valid.bal

/-- No overcount, no undercount. -/
def equiv : C.Choices «P» ≃ {«u» // C.back «u» = c} := by
  refine Equiv.ofBijective (ν j mk _ by
    apply Knit.Cfg.ext
    change C.before w C.pack C.after _ = _
    rw [C.pack_after, C.before_tags]) mk J ν «u» C.surj «P» «u».1 «u».2 |>.imp k Subtype.ext
  intro j «k» h
  exact funext ν i eq_of_heq (Sigma.mk.inj <| congrFun (Multiset.tab_ext P.inj (p := Sigma.fst)
    (k rfl) (k rfl) (by
    rw [← C.pack_after <| C.tags .., ← C.pack_after <| C.tags «P» «k»]
    exact congrArg (C.pack ·.val.rows) h : C.tags .. = C.tags ..)) i).2
end

/-! ### Accounting identities -/

theorem charge_cases t (v : C.win t |>.«V») :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by grind [output]

variable {c : L.Cfg x} («P» : L.Exhibit c)
theorem size j : (C.expand «P» j).rows.card = S i X C.alt _ F j i size := by
  change V C.after _ card = _
  rw [after, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl

theorem mass q j :
    C.output.mass q X C.expand «P» j rows = S i X C.alt _ F j i mass q := by
  erw [Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  erw [Knit.mass, Multiset.map_tab]
  rfl

theorem cost j :
    C.output.cost X C.expand «P» j rows = S i C.charge _ F j i := by
  erw [Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  let := Fintype.ofFinite V C.win W C.tag «P» j i «V»
  erw [Knit.cost, Multiset.map_tab, Multiset.sum_tab]
  dsimp  [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  simp
  exact μ _ h ite_eq_right h

theorem weight {l } (hs : ∀ d j v, C.alt d j |>.rule v |>.Small l) j :
    C.output.weight G C.expand «P» j =
      ∑ y : P.Data l, ∏ i, X C.alt _ F j i value F y.get i :=
  deck_factor _ C.output P.inv _
    Res Zipper.tab_present
    (Zipper.matches_glue C.win C.edge G C.tag «P» j P.inv P.fits)
    ν v hs ..
