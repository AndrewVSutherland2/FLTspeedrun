import OAI.M277
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReplace.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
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
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReset.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/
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
variable {b D } {rate «cap» x }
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
variable (v : d.W.V)
abbrev row := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge s := onPorts L.sock d.row <| d.W.stub s
abbrev rule := L.rule <| d.row v
abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass q := L.mass q d.rows
abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ «cap» := d.card ▸ d.layout.small
def size_pos := d.card ▸ Nat.card_pos

theorem terms_zero : d.terms = 0 ↔ Q v d.W.terminal v = none := by
  simp [ Knit.terms_zero, ← d.tab_row,  d.layout.term]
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
  exact inBal_boundary _ 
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
    rintro _ hd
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
  simpa  using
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
variable (t : C.Tag)
abbrev win := C.alt t.1 t.2 |>.«W»
abbrev edge := t.1.edge
abbrev «R» := Vert C.win
variable (r : C.R)
def bit := C.alt .. |>.bit r.2
def terminal := C.win r.1 |>.terminal r.2
abbrev sock := Zipper.sock C.win C.edge
variable (p : Multiset C.Tag)

/-- Input expansion of a multiset of tags. -/
def before := flat <| p.map Sigma.fst

/-- Output expansion. -/
def after := p.bind <| Zipper.rows C.win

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
variable {c : L.Cfg x} («P» : L.Exhibit c)
abbrev Choices := (i : P.I) → C.J <| P.d i
abbrev tag : C.Choices «P» → P.I → C.Tag := μ j i mk _ j i
abbrev tags j := Multiset.tab <| C.tag «P» j

theorem before_tags j : C.before G C.tags «P» j = c.rows := by
  simp_all [before,  P.rows]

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
  let := Fintype.ofFinite 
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
end Catalog
end CutDeck
section
variable {b D rate K «w» «Z» n}

/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit ..) (K «w» «Z» n : ℕ)  where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat r : U.heat r ≤ K
  charge r (d : D) : |U.charge r d| ≤ «Z»
  records h : Nat.card {r // U.heat r ≤ h} ≤ eK  M u h «w»

theorem Well.card {U : Kit b D} (h : Well U K «w» «Z» n) : Nat.card U.R ≤ eK  M u K «w» :=
  le_trans (Nat.card_le_card_of_injective (ν r mk r h.heat r)
    μ _ _ congrArg Subtype.val) <| h.records K

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) («w» «Z» n : ℕ)  where
  size {x } (c : L.Cfg x) : c.rows.card ≤ n
  heat r : L.heat r ≤ K
  charge r d : |L.charge r d| ≤ «Z»
  vocabulary : B F Nat.card L.R 2^K ≤ eK «w»
  small r : L.rule r |>.Small <| u K*M 2 «w»
  clean r (h : L.heat r = 0) : L.rule r |>.Small <| 2*«w»
  states r : Nat.card V L.rule r state ≤ eK  M u F L.heat r «w»

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n «Z» d : ℕ)  :=
  let label := u n * M 2 (u K * u M 2 «Z»^d) * (B B n n  2^1000 * B n 2^e)
  (label * M label 4^4 + 2)^K
section
variable [NeZero b] {U : Kit b D}

structure Reset (U : Kit b D) rate K «w» «Z» n where
  well : Well U K «w» «Z» n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send r p :
    max (send r p).1 (send r p).2 < eK  M u K M 2 «w»
  max_clean r (h : U.heat r = 0) p :
    max (send r p).1 (send r p).2 < eK  M 2 «w»
namespace Reset
variable (p : Reset U rate K «w» «Z» n)

/-- Structural data retained from the record. -/
abbrev Profile b (D : Type) (K «Z» : ℕ) :=
  Option F Fin b × Bool × Fin u K × (D → Finset.Icc (- T «Z» ℤ) «Z»)

def profile (r : U.R) : Profile b D K «Z» :=
  (U.terminal r, U.bit r, mk _ Nat.lt_succ_of_le <| p.well.heat r, (⟨_, Finset.mem_Icc.mpr
      <| abs_le.mp <| p.well.charge r ·⟩))
abbrev Label := Profile b D K «Z» × p.cert.alphabet × p.sep.alphabet

def test (e : Env p.Label)  :=
  p.cert.test (e.map ν l (l.1.1,l.2.1)) ∧
  p.sep.test (e.map ν l (p.cert.name l.2.1,l.2.2))
abbrev Tile := {e // p.test e}
variable (r : p.Tile)
abbrev data := r.1.self.1
def terminal r := p.data r |>.1
def name := p.cert.name r.1.self.2.1
def part := p.sep.key r.1.self.2.2
abbrev sock := r.1.sock

def rule  : LocalRule where
  state := {s  // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
variable {«V»}
variable {«G» : Map «V»} {f } (hm : G.Match <| onPorts p.sock f)

def realize v :=
  Map.match_env (e := (f · |>.1)).mp hm v
def pass v := p.realize hm v ▸ (f v).2
variable [Finite «V»]

theorem sound (hne : Nonempty «V») {«G» } {f : «V» → p.Tile}
    (hm : G.Match <| onPorts p.sock f) (hr : (Multiset.tab f |>.map p.terminal).count F some 0
        ≤ 1) :
    (Injective G onPorts p.sock f ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut «G» (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card «V» ≤ n := by
  let t := p.terminal ∘ f
  let c v := (f v).1.self.2.1
  have hc v  := p.pass hm v |>.1
  obtain ⟨v,hv⟩ := p.cert.rooted «G» t c hc <| Classical.choice hne
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound «G» t
    ⟨v,hv,μ «u» hu congrArg Subtype.val <| hr.1 ⟨«u»,hu⟩ mk v hv⟩ c hc
  use mk J hp, hi, p.sep.cut «G» _ hi _ (p.pass hm · |>.2)
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi <| congrArg (p.cert.name ·.1.2.1) he) <| congrArg (·.2) he

theorem unique_lift {«G» : Map «V»} (a : «V» → Profile ..) : G.Panel (a · |>.1) →
    Nat.card «V» ≤ n → ∃! f , (Q v a v = p.data F f v) ∧ G.Match G onPorts p.sock f :=
  by
  intro hp hs
  let t v := a v |>.1
  obtain ⟨c,hc,uc⟩ := p.cert.valid «G» t hs hp
  obtain ⟨s,hcert,us⟩ := p.sep.valid «G» _ (p.cert.sound «G» t F hp.each 0 c hc).2.1
  let l v  := (a v,c v,s v)
  use ν v receipt G G.env l v F hc v hcert v, ⟨k rfl, G.match_env_of l⟩
  rintro f ⟨ha,hm⟩
  have he  := uc _ ν v by
    unfold t
    rw [funext ha]
    exact p.pass hm v |>.1
  exact funext ν v Subtype.ext <| p.realize hm v |>.trans <| by rw [(funext ν v Prod.ext
    V ha v symm <| Prod.ext G congrFun he v <| congrFun (us _ ν v by
    rw [← he]
    exact p.pass hm v |>.2) v : _ = l)]
variable [Finite D]

def deck : CutDeck b D rate K where
  «R» := p.Tile
  terminal := p.terminal
  bit r := p.data r|>.2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => p.sound hne hm hr |>.1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer «k» := p.sep.key «k».1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound F hv.nonempty rfl hm hv.roots.le
    constructor
    assumption
    assumption

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (·.2.1) r.2.2
  charge r := congrArg (μ a d a.2.2.2 d |>.1) r.2.2
  heat r := congrArg (·.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro «V» _ «G» f hv hm
    have hs := p.well.size mk _ hv
    simp at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    use (⟨_, _, ha ·⟩), ⟨k rfl,
      p.deck.toDeck.match_full.mpr mk ht SameMatches.match_iff p.same |>.mp hm⟩
    rintro g ⟨hf,hg⟩
    have  := hu _ ⟨
      by
        intro v
        rw [comp_apply, ← hf]; exact g v|>.2.2,
      p.deck.toDeck.match_full.mp hg |>.1⟩
    subst t
    funext v
    exact congrArg F Sigma.mk _ <| Subtype.ext <| hf v
theorem deck_heat r : p.deck.heat r ≤ K := Nat.le_of_lt_succ (p.data r).2.2.1.isLt

theorem states r : Nat.card V p.deck.rule r state ≤ eK  M u F p.deck.heat r «w» := by
  apply le_trans _ <| p.well.records _
  apply Nat.card_le_card_of_injective ν s mk s.1 p.proj.heat ⟨r,s⟩ |>.le
  intro _ _ h
  have e := congrArg Subtype.val h
  exact Subtype.ext e

theorem ready {e } (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ B n 2^e)
    (hc : overhead K e n «Z» F Nat.card D ≤ eK «w») : Ready p.deck «w» «Z» n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨«G»,hm⟩ := hv.exists_match rfl
    simpa  using (p.sound F hv.nonempty rfl hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr <| Finset.mem_Icc.mp ((p.data r).2.2.2 d).2
  vocabulary := (by
    let localVal := u M 2 «Z»
    let maxLabel :=
      u n * M 2 (u K * localVal^Nat.card D) *
        (B B n n  2^1000 * B n 2^e)
    have lab : Nat.card p.Label ≤ maxLabel
    unfold Label  maxLabel
    simp only [Nat.card_prod, show Nat.card w Option Fin b = u b by simp,
      Nat.card_fin, Nat.card_fun, (by
    grind [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]: Nat.card G Finset.Icc
        (- T «Z» ℤ) «Z» = localVal),
      show Nat.card Bool = 2 by simp]
    gcongr
    apply p.cert.card.trans
    gcongr
    change _ ≤ _^K
    have r : Nat.card p.deck.R ≤ Nat.card _ :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [Env.card] at r
    gcongr
    apply r.trans
    gcongr : B F Nat.card p.deck.R 2^K ≤ overhead ..).trans hc
  states := p.states
  small r := ⟨p.states r |>.trans <| by
        have := p.deck_heat r
        apply Nat.pow_le_pow_right _ <| Nat.mul_le_mul (by omega) <| by omega
        decide,
    μ s i le_max_left .. |>.trans_lt <| p.max_send ..,
    μ s i le_max_right .. |>.trans_lt <| p.max_send ..,
    p.deck.cheap r⟩
  clean r h := ⟨p.states r |>.trans <| h ▸ Nat.pow_le_pow_right (by decide) (by omega),
    μ s i le_max_left .. |>.trans_lt <| p.max_clean s.1 (p.proj.heat ⟨r,s⟩ |>.trans h) i,
    μ s i le_max_right .. |>.trans_lt <| p.max_clean s.1 (p.proj.heat ⟨r,s⟩ |>.trans h) i,
    p.deck.cheap r⟩
end Reset
end

/-- Reset a well-bounded kit into a cut-ready deck. -/
theorem reset [Finite D] [HasPanelCert] {U } (h : Well U K «w» «Z» n)
    (hw : 4 ≤ «w») (hb : b ≤ n) {e } (sep : SepScheme n rate K) : Nat.card sep.alphabet ≤ B n 2^e →
        overhead K e n «Z» F Nat.card D ≤ eK «w» → ∃ L : CutDeck b D rate K, Nonempty
        F L.full.Refines U ∧ Ready L «w» «Z» n :=
  by
  intro hsep hc
  have : NeZero b := .«mk» U.pos.ne'
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock _
  let p : Reset .. := .«mk» h cert sep send hs (by
        intro r i
        refine h₁ .. |>.trans_le <| Nat.mul_le_mul_right _ h.card |>.trans J
        rw [show 16 = eK 4 by decide, ← pow_add]
        apply Nat.pow_le_pow_right <| by decide
        grind) <| by
        intro r hr i
        refine h₂ r hr.le i |>.trans_le <| X Nat.mul_le_mul_right _ F h.records 0 trans J
        rw [show 8 = eK 3 by decide, ← pow_add]
        apply Nat.pow_le_pow_right
        decide
        omega
  use p.deck
  constructor
  exact .intro p.refines
  exact p.ready hb hsep hc

/-! ## Initialization -/

/-- A sigma counting helper (e.g., full record count). -/
theorem card_semidirect {«X» : Type} [Finite «X»] {Y : «X» → Type} [Q i Finite <| Y i]
    {m n } : Nat.card «X» ≤ m → (Q i Nat.card F Y i ≤ n) → Nat.card F Sigma Y ≤ m * n := by
  intro hm hn
  let := Fintype.ofFinite «X»
  rw [Nat.card_sigma]
  calc
    _ ≤ S _i n := Finset.sum_le_sum μ i _ hn i
    _ ≤ _ := by simpa  using Nat.mul_le_mul_right n hm
namespace Init
variable («S» : Slab b)
def socket : S.V → Port → Socket F Dart S.V := μ v i ((v,i), S.G.flip (v,i))

theorem socket_match : S.G.Match <| onPorts F socket «S» id := by
  intro
  simp [socket]
theorem socket_inj : Injective <| onPorts F socket «S» id := μ _ _ congrArg Prod.fst

theorem canonical r {m } : m ≠ 0 → Bal F socket «S» m → (m.map S.terminal).count F some r ≤ 1 → m
    = Multiset.tab id :=
  by
  intro hne hm hr
  classical
  have uniform «u» v  := by
    have inj {x i } y j (e : socket .. = socket «S» ..) : y = x ∧ j = i :=
      Prod.mk.inj <| congrArg Prod.fst e
    exact S.panel.preconn «u» v |>.const (m.count ·) ν d hm.count_eq inj inj <| socket_match ..
  obtain ⟨«w»,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  rw [Multiset.ext]
  simp [le_antisymm
    (le_trans (uniform ..).le <| by
    rw [Multiset.count_map] at hr
    simpa [hv] using le_trans G Multiset.count_le_card v _ hr)
    <| le_trans F Multiset.count_pos.mpr hw (uniform ..).le, Multiset.count_tab]
abbrev «R» := (v : S.V) × V S.rule v state
def sock (r : «R» «S») i := Socket.pair W socket «S» r.1 i <| S.rule r.1 |>.msg r.2 i
variable {«V»}

theorem canonical_of [Finite «V»] (hne : Nonempty «V») r {«G» : Map «V»} {f }
    (hm : G.Match <| onPorts F sock «S» f)
    (hr : (Multiset.tab f |>.map ν r S.terminal r.1).count F some r ≤ 1) :
    V Multiset.tab f map Sigma.fst = Multiset.tab id := by
  simp
  apply canonical 
  simpa [← Multiset.card_eq_zero] using Nat.card_pos.ne'
  exact bal_tab.mpr mk «G» ν d (Socket.pair_swap.mp <| hm d).1
  simpa using hr
variable (hb ) {n «u» : ℕ} (hs : S.Small n «u»)

def kit : Kit b Unit where
  «R» := «R» «S»
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock «S»
  pos := hb
  sound := by
    intro «V» _ hne «G» f hm hr
    have h := canonical_of «S» hne _ hm hr
    simp at h
    obtain ⟨hi,hp⟩ := socket_match «S» |>.transfer (ν d (Socket.pair_swap.mp <| hm d).1) h.symm
      F socket_inj «S» S.panel
    constructor
    exact names _ _ e hi <| congrArg (ν p (p.1.1,p.2.1)) e
    assumption
  charge _ := 0
  heat _ := 0
  wt r := S.rule r.1 |>.wt r.2
  cheap r := hs.small r.1 |>.wt r.2
variable {x } (c : (kit «S» hb hs).Cfg x)

theorem rows_map :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  exact canonical_of «S» F hv.nonempty rfl _ hm hv.roots.le
abbrev Assignment := (v : S.V) → S.rule v |>.state
abbrev tile : Assignment «S» → S.V → «R» «S» := μ a v mk v a v

def Good (x : Fin b → Bool) (a : Assignment «S»)  :=
  S.G.Match G LocalRule.messages S.rule a ∧
    R v i S.terminal v = some i → S.bit v F a v = x i

theorem value x :
    S.value x = ∑ c : (kit ..).Cfg x, (kit «S» hb hs).weight c.rows := by
  have auxLemma x a :
    Good .. ↔ (kit ..).Valid x F Multiset.tab G tile «S» a
  constructor
  rintro ⟨hm,hx⟩
  refine ⟨bal_tab.mpr ⟨S.G,(Socket.pair_swap.mpr ⟨socket_match ..,hm ·⟩)⟩,
    J, Knit.exposes_tab.mpr hx⟩
  exact Knit.roots_eq_of_panel  S.panel
  intro hv
  obtain ⟨«G»,hm⟩ := hv.exists_match rfl
  have pm : G.Match <| onPorts _ id := ν d (Socket.pair_swap.mp <| hm d).1
  obtain rfl := pm.unique F socket_match «S» <| socket_inj «S»
  use ν d (Socket.pair_swap.mp <| hm d).2, Knit.exposes_tab.mp hv.exposes
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite <| Assignment «S»
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans S a if Good «S» x a then ∏ᶠ v, V S.rule v wt F a v else 0
  congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good «S» x) _ <| by simp]
  let f (a : {a // Good «S» x a}) : kit .. |>.Cfg x := mk _ auxLemma .. |>.mp a.2
  apply Fintype.sum_equiv <| Equiv.ofBijective f <| by
    constructor
    intro a c h
    exact Subtype.ext <| funext ν v eq_of_heq (Sigma.mk.inj <| congrFun (Multiset.tab_ext
      injective_id (p := Sigma.fst)
        (k rfl) (k rfl) <| congrArg Knit.Cfg.rows h) v).2
    intro c
    obtain ⟨g,hg,h⟩ := Multiset.exists_tab_of_map_eq <| rows_map ..
    obtain ⟨a,rfl⟩ := Deck.sigma_decompose g h
    have ha  := hg
    use mk a auxLemma .. |>.mpr <| ha.symm ▸ c.valid, Knit.Cfg.ext ha
  intro
  erw [Kit.weight, Multiset.map_tab, finprod_eq_prod_of_fintype]
  rfl

theorem size : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map .., Multiset.card_tab]
  exact hs.size

theorem well (h : n * eK «u» ≤ eK «w») : Well W kit «S» hb hs K «w» «Z» n where
  size := size «S» hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |0| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card _ := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * eK «u» := card_semidirect hs.size (hs.small · |>.card)
      _ ≤ eK «w» := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) <| Nat.le_mul_of_pos_left _ <| by omega
def gate : CostGate Unit := receipt G Function.const _ 1 G Function.const _ 0 ()
end Init

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : Q i Fin F b i → Bool}
variable {L : Q i Knit _ D}

def volume q  (c : Q i L i |>.Cfg <| x i)  :=
  S i V L i mass q V c i rows
def bill (c : Q i L i |>.Cfg <| x i)  := S i V L i cost V c i rows

theorem size_le_volume {q } (hq : OVal q) (c : Q i L i |>.Cfg <| x i) :
    S i (c i).rows.card ≤ volume q c := Finset.sum_le_sum μ _ _ Knit.card_le_mass _ hq _
variable {U L : Q i Knit F b i D} (p : Q i V U i Proj F L i)

theorem volume_proj q («u» : Q i U i |>.Cfg <| x i) :
    volume q (ν i p i |>.cfg <| «u» i) = volume q «u» := by simp [volume]

theorem bill_proj («u» : Q i U i |>.Cfg <| x i) :
    bill (ν i p i |>.cfg <| «u» i) = bill «u» := by simp [bill]

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def Budgeted (U : Q i Kit F b i D) («G» : CostGate D) (x : Q i Fin .. → Bool) j q N
    («P» : ℤ → Prop)  :=
  ∀ c : Q i U i |>.Cfg <| x i, G.Accept j F bill c →
    volume q c ≤ N ∧ «P» G G.exponent j F bill c
variable {«G» : CostGate D} {j q N «P»}

theorem Budgeted.of_proj {U L}: Budgeted L «G» x j q N «P» → (Q i U i |>.toKnit.Proj V L i toKnit) →
    Budgeted U «G» x j q N «P» :=
  by
  intro h p
  intro
  rw [← volume_proj p, ← bill_proj p]
  exact h _

/-- The volume upper bound at a structural configuration of nonzero weight. -/
theorem Budgeted.on_deck {L : Q i Deck ..}
    (h: Budgeted (L · |>.full) «G» x j q N «P») (c: Q i L i |>.Cfg <| x i): G G.Accept j F bill c →
        ∏ i,V L i weight F c i ≠ 0 → volume q c ≤ N :=
  by
  intro hc hw
  rw [Finset.prod_ne_zero_iff] at hw
  choose «u» hu using ν i L i |>.lift_weight <| hw i <| Finset.mem_univ _
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact h «u» hc |>.1
namespace Init
variable {«u»} («S» : Q i Slab F b i) (hb : Q i OVal b i)
    (hs : Q i V «S» i Small n «u»)

theorem bundle : j ≤ 0 → bundleValue (ν i kit _ F hb i <| hs i) gate x j =
      eK j * ∏ i, V «S» i value F x i := by
  intro hj
  classical
  have ha : gate.Accept j 0
  intro
  simpa [gate]
  have free i m :
      (kit _ F hb i <| hs i).cost m = 0
  change Multiset <| «R» _ at m
  simp [Knit.cost, kit]
  simp only [bundleValue, free, Finset.sum_const_zero, ha]
  simp_rw [ν i value _ F hb i <| hs i]
  simp [Fintype.prod_sum,  Finset.mul_sum, CostGate.exponent]

theorem budgeted : (S i b i) * n ≤ N → (Q e «P» e) → Budgeted (ν i kit _ F hb i
    <| hs i) gate x j q N «P» :=
  by
  intro h hP c _
  use le_trans J h, hP _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum μ i _ le_trans J <| Nat.le_mul_of_pos_left _ <| hb i
  apply le_trans _ <| size _ _ _ <| c i
  simp [Knit.mass, kit]
end Init

/-- Count configurations under a volume cap. -/
theorem Ready.count {L : Q i CutDeck _ D rate K} (h : Q i Ready F L i «w» «Z» n)
    (hq : OVal q) (hK : OVal K) (hw : OVal «w») (hN : S i b i ≤ N)
    (A: Finset <| Q i L i |>.Cfg <| x i) (hA: Local c A volume q c ≤ N): A.card
        ≤ eK M M 2 «w» N:= by
  have hc i  := Nat.le_sub_of_add_le <| Nat.le_self_pow hK.ne' _ |>.trans V h i vocabulary
  have count := card_soups hc

    (names _ _ e Subtype.ext <| funext (Knit.Cfg.ext <| congrFun e ·))
    ν c size_le_volume hq c.1 |>.trans <| hA _ c.2
  have hI  :=
    (show Fintype.card I ≤ S i b i by
      simpa using Finset.sum_le_sum (s := Finset.univ) μ i _ show 1 ≤ b i from V L i pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel <| Nat.le_self_pow hw.ne' _, ← pow_mul] at count
  refine count.trans <| Nat.pow_le_pow_right (by decide) J
  rw [mul_comm 2 «w», mul_assoc, two_mul]
  gcongr

theorem Well.tiny {b } {U : Kit b D} (h : Well U K «w» «Z» n)
    {width height } (hr : u K*«w» ≤ width) (hz : «Z» ≤ eK height) :
    Tiny U width height where
  records := h.card.trans <| Nat.pow_le_pow_right (by decide) hr
  charge r d := h.charge .. |>.trans <| by exact_mod_cast hz
end
open CutDeck
section

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  «M» : ℕ
  apos : OVal a
  kpos : OVal K

/-- Patch width. -/
def patchBits «w» := 2*«w»
namespace Params
variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*p.K

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def «B» := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def «F» := 1000*u p.K

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def «C» := p.F*M 12 p.K + p.F + 4

/-- Low patch window. -/
def L := max M M 8 p.B  B p.C 2 <| u M 2 p.M

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits «w» := p.F * patchBits «w»
theorem qpos : OVal p.q := Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos

theorem bpos : OVal p.B :=
  Nat.mul_pos (by decide) <| Nat.mul_pos
    G Nat.mul_pos G Nat.mul_pos (by decide) p.apos p.kpos
    <| Nat.pow_pos p.qpos
theorem rate_pos : OVal p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le <| le_max_right ..
theorem lpos : OVal p.L := Nat.zero_le _ |>.trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ <| Nat.mul_pos (by decide) p.bpos
variable («w» ) (e : ℤ)

def low :=
  if 2*e ≤ -p.L * patchBits «w» then 1 else 0

def high :=
  if 2*p.B*p.L*patchBits «w» ≤ e then 1 else 0
end Params

/-! ## Gate extension -/

variable {D}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK («G» : CostGate D) («S» : ℕ)  where
  slope d : |G.slope d| ≤ 1
  limit d : |G.limit d| ≤ «S»
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

theorem GateOK.nonpos {«G» «S» } (h: GateOK «G» «S») {j } {q: D → ℤ} : G.Accept j q → G.exponent j q
    ≤ 0 :=
  by
  intro ha
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ

/-- New coordinates in order are volume, negated old exponent,
low-tail charge and current exponent. -/
abbrev Extended (D : Type) := D ⊕ Fin 4

theorem extended_card [Finite D] : Nat.card F Extended D = Nat.card D + 4 := by
  simp
def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ := Sum.elim old ![v,n,l,e]

theorem four_bound {A } {old : D → ℤ} {v n l e } : (Q d |old d| ≤ A) → |v| ≤ A → |n| ≤ A → |l|
    ≤ A → |e| ≤ A → Q d |four old v n l e d| ≤ A :=
  by
  intro h hv hn hl he
  simp [four,  Fin.forall_fin_succ, h, hv, hn, hl, he]
namespace Params
variable (p : Params)

def gate («w» N : ℕ) («G» : CostGate D) : CostGate <| Extended D := ⟨four G.slope 0 (-1) 0 1,
    four G.limit N M M p.L F patchBits «w» N N 0,
    .inr 3⟩

def tariff «w» («G» : CostGate D) old (m : ℕ) e :=
  four old m (-old G.τ) M p.B G p.low «w» e <| old G.τ + e

/-- Budget paid for exponent depth in this round. -/
def depth «w» N := 2*p.L * patchBits «w» * N

theorem gate_ok {«w» N «S»} {«G»: CostGate D}: GateOK «G» «S» → OVal «w» → p.depth «w» N ≤ «S» →
    GateOK
    W p.gate «w» N «G» «S» :=
  by
  intro h hw hd
  have hL  :=
    le_trans (Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _
      <| Nat.le_mul_of_pos_left _ <| by decide) hd
  have hN  :=
    X Nat.le_mul_of_pos_left _ G Nat.mul_pos p.lpos G Nat.mul_pos (by decide) hw trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) <| by simp,
    four_bound h.limit (by simpa) J (by simpa) <| by simp, rfl, rfl⟩
  grind
section
variable {I : Type} [Fintype I] («w» N «G» j)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

theorem exponent_sum :
    (p.gate «w» N «G»).exponent j S i p.tariff «w» «G» F old i F m i F e i =
      G.exponent j S i old i + S i e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]

theorem sum_low : S i p.low «w» F e i =
    Finset.card {i | 2*e i ≤ -p.L * patchBits «w»} := by simp [low]

theorem sum_high : S i p.high «w» F e i =
    Finset.card {i | 2*p.B*p.L*patchBits «w» ≤ e i} := by simp [high]

theorem accept_sum :
    (p.gate «w» N «G»).Accept j S i p.tariff «w» «G» F old i F m i F e i ↔
    G.Accept j S i old i ∧ S i m i ≤ N ∧
      Clip p.B p.L F patchBits «w» N (G.exponent j <| S i old i) e := by
  rw [CostGate.Accept, Sum.forall]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero,  Finset.sum_apply, gate, tariff,
    four, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, add_zero,
    Finset.sum_neg_distrib, Finset.sum_add_distrib,  Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul,  ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  grind
end

/-! ## Single-window bounds -/

variable {b} {U : CutDeck b D p.rate p.K} {«w» «Z» n}
variable (d : U.Desc)

/-- Estimate on the volume coming from one part. -/
def allowance «w» e   :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low «w» e + p.high «w» e)

structure AltBounds «w» {d : U.Desc} (a : Alt d)  where
  lower : -p.L * patchBits «w» ≤ a.e
  upper : a.e ≤ B p.H p.M * patchBits «w»
  size : a.size ≤ 12 * d.size
  heat v : a.heat v ≤ p.K
  small v : a.rule v |>.Small <| p.bits «w»
  states v :
    Nat.card V a.rule v state ≤ eK  M M 1000 u F a.heat v F patchBits «w»
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d «w» a.e

theorem wide (h : Ready U «w» «Z» n) r : U.rule r |>.Small <| p.bits «w» :=
  h.small r |>.mono <| Nat.mul_le_mul_right _
    <| Nat.le_mul_of_pos_left _ <| by decide

def cooled  : Alt d where
  «W» := d.W
  subs := .refl
  bit v := U.bit _
  roots := by rw [Knit.roots, ← d.tab_row, Multiset.map_tab, funext d.layout.term]
  exposes x := by rw [← d.tab_row, Knit.exposes_tab, funext d.layout.term]
  heat v := U.heat F d.row v - 1
  rule := d.rule
  cheap v := U.cheap _
  e := 0

theorem mass_le (g : d.W.V → ℕ) {«k» } (h : Q v g v ≤ «k») :
    (Multiset.tab (p.q ^ g ·)).sum ≤ p.K * p.q^«k» := by
  let := Fintype.ofFinite d.W.V
  apply (Finset.sum_le_sum μ v _ Nat.pow_le_pow_right p.qpos <| h v).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, d.card]
  exact Nat.mul_le_mul_right _ d.small

theorem cooled_bounds (h : Ready U «w» «Z» n) d
    (hf : OVal d.terms ∨ E v OVal U.heat F d.row v) :
    p.AltBounds «w» <| cooled p d where
  lower := by simp; exact neg_nonpos.mpr <| by positivity
  upper := by positivity
  size := d.card.trans_le <| Nat.le_mul_of_pos_left _ <| by decide
  heat v := Nat.sub_le .. |>.trans <| h.heat _
  small v := p.wide h _
  states v := by
    refine h.states _ |>.trans <| Nat.pow_le_pow_right (by decide)
      <| Nat.mul_le_mul J <| Nat.le_mul_of_pos_left _ <| by decide
    change U.heat _ + 1 ≤ 1000 * u C F U.heat _ 1
    omega
  shrink := (by
    let := Fintype.ofFinite d.W.V
    let g v := U.heat <| d.row v
    obtain ⟨v,hv,hmax⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
    apply (Nat.mul_le_mul_left _ <| mass_le p d _
      ν «u» Nat.sub_le_sub_right G hmax «u» F Finset.mem_univ _ 1).trans
    rw [← mul_assoc]
    by_cases h : g v = 0
    rw [h, pow_zero, mul_one]
    exact (Nat.le_mul_of_pos_right _ <| hf.resolve_right <| by
      rintro ⟨«u»,hu⟩
      exact V hu.trans_le G hmax «u» F Finset.mem_univ _ ne h.symm).trans <| Nat.le_add_left ..
    change p.q * _ ≤ _
    rw [← pow_succ', Nat.sub_add_cancel <| Nat.pos_of_ne_zero h]
    apply le_trans _ <| Nat.le_add_right ..
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab]
    exact Finset.single_le_sum (f := (p.q ^ g ·)) (μ _ _ Nat.zero_le _) hv : 4*p.a *
        X cooled p d mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms).trans <| by unfold allowance; omega

variable (d : U.Desc) (hd)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H F patchBits «w»)

def fresh : Alt d where
  «W»:= .«mk» t.V inferInstance ⟨t.leg ⟨0,d.k_pos hd⟩ |>.1⟩ t.G t.preconn t.leg t.inj t.fixed
      (k none) (by simp) <| by simp
  subs := .replace _ F d.terms_zero.mp hd (k rfl) d.layout.lift t.disk
  bit _ := false
  roots := by
    rw [Knit.roots, ← d.tab_row, Multiset.map_tab, ← funext d.layout.term,
      funext <| d.terms_zero.mp hd]
    simp
  exposes x := by simp [← d.tab_row,  ← d.layout.term, d.terms_zero.mp hd]
  heat _ := if p.low «w» t.e + p.high «w» t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := ht.wide v |>.wt
  e := t.e

theorem mild {e } : p.low «w» e + p.high «w» e = 0 → (-p.L+p.M) * patchBits «w» < e ∧ e < p.H
    * patchBits «w» :=
  by
  intro h
  simp [low, high] at h
  have hL  := by
    exact_mod_cast Nat.mul_le_mul_right F patchBits «w» p.ML.le
  simp_all [H]
  linarith

theorem fresh_size : Nat.card t.V ≤ 12 * d.size := by
  have := t.size
  have := by simpa [d.card, mul_comm] using Nat.card_le_card_of_injective _ d.W.inj
  omega

theorem fresh_bounds : p.AltBounds «w» <| fresh p d hd t ht where
  lower := ht.lower
  upper := ht.upper
  size := fresh_size ..
  heat v := by dsimp  [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card _ ≤ eK  M M 1000 u (if _ then _ else _) F patchBits «w»
    split
    rename_i h
    let localVal := p.mild h
    exact ht.narrow localVal.1 localVal.2 v |>.card
    exact ht.wide v |>.card
  shrink := by
    unfold allowance Alt.mass
    dsimp  [fresh]
    let := Fintype.ofFinite t.V
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, smul_eq_mul]
    split
    rw [pow_zero, mul_one]
    apply le_trans <| Nat.mul_le_mul_left _ t.size
    unfold rate; ring
    omega
    rename_i he
    apply le_trans _ <| Nat.le_add_left ..
    apply le_trans _ <| Nat.le_mul_of_pos_right p.damage <| Nat.pos_of_ne_zero he
    apply (Nat.mul_le_mul_left _ <| Nat.mul_le_mul_right _ <| fresh_size .. |>.trans <|
      Nat.mul_le_mul_left _ d.small).trans
    apply le_of_eq
    unfold damage; ring

/-! ## Catalog assembly -/

def CanPatch «w» := Patch.CanExpand p.K p.M p.L p.H <| patchBits «w»

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct «w» «Z» n «G» (A : U.Catalog _)  where
  ready : Ready U «w» «Z» n
  count d : A.count d ≤ eK  M 2 F patchBits «w»
  alt d (i : A.J d) : p.AltBounds «w» <| A.alt d i
  exact_expansion d y :
    d.value y = ∑ i : A.J d, T 2 ℝ ^ X A.alt d i e * X A.alt d i value y
  charge d (i : A.J d) :
    A.charge d i = p.tariff «w» «G» d.cost F d.mass p.q X A.alt d i e

theorem catalog (h : Ready U «w» «Z» n) (patch : p.CanPatch «w») «G» :
    ∃ A : U.Catalog _, p.Correct «w» «Z» n «G» A := by
  have auxLemma _ (patch : p.CanPatch «w») d  :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ eK  M 2 F patchBits «w» ∧
      (Q i p.AltBounds «w» <| a i) ∧
      Q y d.value y = S i T 2 ℝ ^ V a i e * V a i value y
  by_cases hf : OVal d.terms ∨ E v OVal U.heat F d.row v
  use 1, k cooled .., Nat.one_le_pow _ _ <| by decide, k cooled_bounds p h d hf
  intro y
  change _ = S _i T 2 ℝ ^ 0 * d.value y
  simp
  push Not at hf
  have hd : d.terms = 0
  omega
  have hc v  :=
    h.clean F d.row v <| by have := hf.2 v; omega
  obtain ⟨c,t,hc,ht,he⟩ := patch F d.card.trans_le d.small
    d.W.G d.rule hc F d.k_pos hd d.W.stub d.W.inj d.W.fixed
  use c, (fresh p d hd _ <| ht ·), hc, ν i fresh_bounds .., he
  choose c a hc ha he using auxLemma h patch
  use .«mk» c a μ d i p.tariff «w» «G» d.cost F d.mass p.q X a d i e, h, hc, ha, he, μ _ _ rfl

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer «w» := p.K*p.q^p.K + p.B + B p.H p.M*patchBits «w»
namespace Correct
variable {p «G»} {A : U.Catalog F Extended D}
    (h : p.Correct «w» «Z» n «G» A)
include h

omit h in
theorem full_records {«E» } {L : Deck b «E»} {t m «k» } : Nat.card L.R ≤ m → (Q r L.heat r ≤ t →
    Nat.card V L.rule r state ≤ «k») → Nat.card {r // L.full.heat r ≤ t} ≤ m*«k» :=
  by
  intro hc hs
  let localVal := (r : {r // L.heat r ≤ t}) × V L.rule r.1 state
  let f (r : {r // L.full.heat r ≤ t}) :
      localVal := ⟨mk r.1.1 r.2,r.1.2⟩
  let g (s : localVal) : L.full.R := mk s.1.1 s.2
  apply (Nat.card_le_card_of_injective f names _ _ h Subtype.ext <| congrArg g h).trans
  exact card_semidirect
    (Nat.card_le_card_of_injective _ Subtype.val_injective |>.trans hc)
    ν r hs _ r.2

theorem charge_bound (hz : p.buffer «w» ≤ «Z») d (i : A.J d) f :
    |A.charge d i f| ≤ B p.K 2*«Z» := by
  have auxLemma  f : |d.cost f| ≤ p.K*«Z»
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  apply Finset.abs_sum_le_sum_abs .. |>.trans
  calc
    _ ≤ S _v T «Z» ℤ := Finset.sum_le_sum μ _ _ h.ready.charge ..
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right «Z» d.small
  unfold buffer at hz
  rw [h.charge, add_mul]
  have hn : Z p.K * «Z»
  positivity
  apply four_bound ν f by
    apply auxLemma .. |>.trans
    omega
  simp
  have : d.mass p.q ≤ p.K * p.q^p.K
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab]
  exact mass_le p d _ k h.ready.heat _
  omega
  simpa  using auxLemma .. |>.trans <| by omega
  simp
  have  := by
    exact_mod_cast Nat.mul_le_mul_left p.B (by unfold low; split <;> simp : p.low «w»
        X A.alt d i e ≤ 1) |>.trans
      V Nat.mul_one _ le
  omega
  exact abs_add_le .. |>.trans <| add_le_add Res auxLemma <| (by
  have hZ : B p.H p.M*patchBits «w» ≤ «Z»
  omega
  refine abs_le.mpr mk G le_trans J (h.alt ..).lower h.alt .. |>.upper.trans J
  simp
  exact_mod_cast X Nat.mul_le_mul_right _ F p.LH.trans Res Nat.le_add_right trans hZ
  exact_mod_cast hZ : |(A.alt ..).e| ≤ «Z»).trans <| by omega

theorem well [HasOpenLift] (hw : 12*p.K ≤ «w») (hz : p.buffer «w» ≤ «Z») :
    Well A.output.full p.K M 4096 «w» M B p.K 2 «Z» <| 12*n where
  size c := by simpa using (by
    obtain ⟨«P»⟩ := exhibit _
    obtain ⟨j,hj⟩ := A.surj «P» F A.output.proj.cfg c rfl
    calc
      _ = S i (A.alt ..).size :=
        congrArg (·.rows.card) hj.symm |>.trans <| A.size ..
      _ ≤ S i 12 * V P.d i size := Finset.sum_le_sum μ i _ h.alt .. |>.size
      _ ≤ _ := by simpa only [← Finset.mul_sum, P.size] using Nat.mul_le_mul_left _
          <| h.ready.size _ : (A.output.proj.cfg c).rows.card ≤ 12 * n)
  heat r := h.alt .. |>.heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases .. with e|e
    exact e ▸ h.charge_bound hz ..
    rw [e]
    positivity
  records := ν t by
    have hs r hr :
        Nat.card V A.output.rule r state ≤ eK  M M 1000 u t   F patchBits «w» :=
      h.alt .. |>.states r.2 |>.trans <| Nat.pow_le_pow_right (by decide)
        <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <| Nat.succ_le_succ hr
    apply full_records (by
      have hv t : Nat.card V A.win t «V» ≤ eK «w» :=
        h.alt .. |>.size.trans <| Nat.mul_le_mul_left _ t.1.small |>.trans
          <| hw.trans Nat.lt_two_pow_self.le
      apply card_semidirect (card_semidirect (card_desc U |>.trans <| Nat.pow_le_pow_left
          (by omega)
        _ |>.trans h.ready.vocabulary) ν d Nat.card_fin _ |>.trans_le <| h.count d) hv |>.trans
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right
      decide
      unfold patchBits; omega : Nat.card A.output.R ≤ eK  M 6 «w») hs |>.trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right
    decide
    unfold patchBits; ring_nf; omega

/-! ## Factor bounds for clipping -/

omit h in
theorem factor_bound {s } («W» : Window b s) r
    (hs : Q v r v |>.Small <| p.bits «w») (hc : Nat.card W.V ≤ 12*p.K) y :
    |W.part r y| ≤ eK  M p.C F patchBits «w» := by
  apply Map.abs_partition_le _ _ _ _ hs |>.trans
  apply pow_le_pow_right₀ <| by decide
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left p.F hc |>.trans <| by unfold «C»; omega

theorem factor_old (d : U.Desc) y : |d.value y| ≤ eK  M p.C F patchBits «w» :=
  factor_bound  d.W d.rule (k p.wide h.ready _)
    (d.card.trans_le d.small |>.trans <| by omega) y

theorem factor_alt d (i : A.J d) y : |(A.alt d i).value y| ≤ eK  M p.C F patchBits «w» :=
  factor_bound _ _ (h.alt ..).small (h.alt .. |>.size.trans <| Nat.mul_le_mul_left _ d.small) y

theorem factor_count d : Fintype.card F A.J d ≤ eK  M p.C F patchBits «w» := by
  simp
  exact h.count d |>.trans <| Nat.pow_le_pow_right (by decide)
    <| Nat.mul_le_mul_right _ <| by unfold «C»; omega
end Correct
end Params
end
namespace Step
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : Q i CutDeck F b i D p.rate p.K} (A : Q i V L i Catalog F Extended D)
    {x : Q i Fin F b i → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : Q i L i |>.Cfg <| x i) := (i : I) → {«u» // V A i back «u» = c i}

variable {c : Q i V L i Cfg F x i}
  («P» : Q i V L i Exhibit F c i)

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × V «P» i I
abbrev desc (s : Parts «P») := «P» s.1 |>.d s.2
abbrev «J» s := A s.1 |>.«J» <| desc «P» s
abbrev Choices := Q s «J» A «P» s
abbrev alt s (t : «J» A «P» s) := A s.1 |>.alt _ t

def equiv : Choices A «P» ≃ Fiber A c :=
  (Equiv.piCurry μ i s «J» A «P» mk i s).trans
    <| Equiv.piCongrRight ν i A i |>.equiv _

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices ..) i := A i |>.expand F «P» i (z ⟨i,·⟩)
abbrev Data «w» := Q i «P» i |>.Data <| p.bits «w»
variable {«w» «Z» n N «S» «G» j} [Fintype I]

theorem parts_le : Fintype.card F Parts «P» ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum μ i _ «P» i |>.parts).trans <| size_le_volume p.qpos c

theorem sum_mass : S s X desc «P» s mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ «P» i |>.mass p.q

theorem sum_cost : S s X desc «P» s cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ «P» i |>.cost

theorem arity [SparseGenus] : p.rate * S s X desc «P» s «k» ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum μ i _ «P» i |>.bound).trans <| size_le_volume p.qpos c
variable {A} (h : Q i p.Correct «w» «Z» n «G» F A i)
include h

theorem bill_next z :
    bill W nextTuple A «P» z =
      S s p.tariff «w» «G» X desc «P» s cost (desc «P» s |>.mass p.q) (alt A «P» s <| z s).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl μ i _ A i |>.cost .. |>.trans
      <| Finset.sum_congr rfl μ _ _ h i |>.charge ..

theorem accept_next z :
    (p.gate «w» N «G»).Accept j F bill W nextTuple A «P» z ↔
      G.Accept j F bill c ∧ volume p.q c ≤ N ∧
      Clip p.B p.L F patchBits «w» N G G.exponent j F bill c
        ν s (alt A «P» s <| z s).e := by rw [bill_next «P» h, p.accept_sum, sum_mass, sum_cost]

include «P» in
/-- Numerical value over an entire fiber. -/
theorem fiber [SparseGenus] : OVal «w» → GateOK «G» «S» → G G.Accept j F bill c → volume p.q c ≤ N →
    Near F err M M 4 F patchBits «w» N
      (G.coeff j F bill c * ∏ i, V L i weight F c i) (∑ «u» : Fiber A c, (p.gate «w» N «G»).coeff j
          (bill («u» · |>.1)) *
        ∏ i, (A i).output.weight («u» i).1) := by
  intro hw hg ha hv
  rw [← equiv A «P» |>.sum_comp]
  change Near _ _
    <| S z (p.gate ..).coeff j F bill W nextTuple A «P» z *
      ∏ i, (A i).output.weight Res nextTuple
  simp_rw [bill_next «P» h, ν i A i |>.weight _
    μ d t h i |>.alt .. |>.small, ν i «P» i |>.weight <| p.wide V h i ready]
  simp only [Fintype.prod_sum]
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits «w» * N)
     J (by simpa using (by
       rw [Fintype.card_pi]
       simp_rw [Window.Boundary.card]
       rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
       apply Nat.pow_le_pow_right <| by decide
       apply Nat.mul_le_mul_left
       have h := Nat.le_mul_of_pos_left _ p.rate_pos |>.trans <| arity «P» |>.trans hv
       rwa [Fintype.sum_sigma] at h : Fintype.card G Data «P» «w» ≤ eK  M F p.bits «w» N)) J
  intro y _
  have hc := clip_prod p.B p.C p.L F patchBits «w» N _
    _
    _
    _
    p.bpos G Nat.mul_pos (by decide) hw Res le_max_left
    F hg.nonpos ha (parts_le «P» |>.trans hv) (ν s h s.1 |>.factor_count _)
    ν s by exact_mod_cast h s.1 |>.factor_old _ <| y s.1 |>.get s.2
    (μ s t h s.1 |>.factor_alt ..) ν s h s.1 |>.exact_expansion ..
  rw [Finset.sum_filter] at hc
  simp only [CostGate.coeff, Params.accept_sum, Params.exponent_sum,
    sum_cost «P», sum_mass «P», ha, hv, true_and, reduceIte, ite_mul, zero_mul]
  simpa only [Fintype.prod_sigma, Int.cast_prod] using hc
  unfold Params.C Params.bits
  ring_nf
  omega
variable [HasOpenLift] [SparseGenus]
section
variable (hw : OVal «w») (ht : 4*p.a*p.K * S i b i ≤ N)
include hw ht

theorem bounds («u» : Fiber A c) (ha : p.gate «w» N «G» |>.Accept j <| bill («u» · |>.1)) :
    p.a * volume p.q («u» · |>.1) ≤ N ∧
      -p.depth «w» N ≤ (p.gate «w» N «G»).exponent j (bill («u» · |>.1)) := by
  let «P» i := Classical.choice <| exhibit <| c i
  obtain ⟨z,rfl⟩ := equiv A «P» |>.surjective «u»
  change p.a * volume p.q .. ≤ N ∧
    _ ≤ (p.gate ..).exponent j F bill W nextTuple A «P» z
  obtain ⟨-,hv,hclip⟩ := accept_next «P» h .. |>.mp ha
  rw [(by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl μ i _ A i |>.mass .. : volume .. = S s (alt A «P» s _).mass p.q),
      bill_next «P» h, p.exponent_sum, sum_cost]
  obtain ⟨lower,hi⟩ := hclip.high_bound (ν s h s.1 |>.alt .. |>.lower)
    (parts_le «P» |>.trans hv) p.lpos <| Nat.mul_pos (by decide) hw
  constructor
  have lo := hclip.2.1
  rw [← Params.sum_low, Params.B] at lo
  rw [← Params.sum_high, Params.B] at hi
  have har := arity «P» |>.trans hv
  have cost := Finset.sum_le_sum (s := Finset.univ) μ s _ (h s.1 |>.alt _ <| z s).shrink
  simp only [Params.allowance, Finset.sum_add_distrib,
    ← Finset.mul_sum, (by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl μ i _ «P» i |>.terms : S s X desc «P» s terms = S i b i), sum_mass
      «P»] at cost
  grind
  unfold Params.depth
  push_cast
  simpa only [neg_mul] using lower

theorem budgeted {N' } : N ≤ p.a * N' → p.depth «w» N
    ≤ «S» → Budgeted (A · |>.output.full) W p.gate «w» N «G» x j p.q N'
      (-«S» ≤ ·) := by
  intro hf _ «u»
  let pr i := A i |>.output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  obtain ⟨hv,he⟩ := bounds h hw ht  (ν i .«mk» _ rfl) ha
  use Nat.le_of_mul_le_mul_left F hv.trans hf p.apos, le_trans (by omega) he
end

theorem near {«P»}: OVal «w» → S i b i ≤ N → GateOK «G» «S» → Budgeted
    (L · |>.full) «G» x j p.q N «P» →
    Near F err M 2 N
      (bundleValue (L · |>.full) «G» x j) (bundleValue (A · |>.output.full)
          W p.gate «w» N «G» x j) :=
  by
  intro hw ht hg hb
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (A · |>.back)]
  let «B» := Finset.univ.filter fun c : Q i L i |>.Cfg <| x i =>
    G.Accept j F bill c ∧ volume p.q c ≤ N
  have hB c : c ∈ «B» ↔ G.Accept j F bill c ∧ volume p.q c ≤ N
  simp [«B»]
  rw [← Finset.sum_subset B.subset_univ .., ← Finset.sum_subset B.subset_univ ..]
  refine Near.sum_budget (n := 4 * patchBits «w» * N)  J
    (Ready.count (h · |>.ready) p.qpos p.kpos hw ht «B»
      μ c hc hB c |>.mp hc |>.2) J
  intro c hc
  obtain ⟨ha,hv⟩ := hB c |>.mp hc
  exact fiber (ν i Classical.choice <| exhibit _) h hw hg ha hv
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  unfold patchBits; omega
  intro c _ hc
  let «P» i := Classical.choice <| exhibit <| c i
  rw [← equiv A «P» |>.sum_comp]
  apply Finset.sum_eq_zero
  intro z _
  erw [CostGate.coeff, ite_eq_right ν ha hc <| hB c |>.mpr <| accept_next «P» h z |>.mp
    ha |>.imp_right And.left, zero_mul]
  intro c _ hc
  by_cases hz : ∏ i, V L i weight F c i = 0
  rw [hz, Int.cast_zero, mul_zero]
  erw [CostGate.coeff, ite_eq_right ν ha hc <| hB c |>.mpr mk ha hb.on_deck c ha hz, zero_mul]
end Step
/-! ## The round schedule -/
namespace Params
variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area m (s : Scale) r := 12^r * s.B m
section
variable (t) (s : Scale)
def width r := 4096^r * s.B u t
def «cap» r := B p.K 2^r * s.B B t 50
end
def dim r := 1 + 4*r
def terminals z (s : Scale) := s.N * s.B z
def quota z s r := p.a^ C s.T r * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Bounds are checked directly at each round. -/
structure Plan m z t (s : Scale) e  where
  shrink : p.a = eK  u m
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^ s.B t ≤ 2^ s.B u t
  basic_width r : 12*p.K ≤ width t s r
  buffer_le_cap {r} : r ≤ s.T → p.buffer W width t s r ≤ p.cap t s r
  depth_ok {r} : r ≤ s.T → p.depth W width t s r W p.quota z s r ≤ s.D
  labels_ok {r d} : r ≤ s.T → d ≤ dim r →
    overhead p.K e W area m s r W p.cap t s r d ≤ 2^ width t s r
  patch r : p.CanPatch <| width t s r
  dimensions : dim s.T ≤ s.B 1
  final_width : u p.K * width t s s.T ≤ s.B B t 100
  final_cap : p.cap t s s.T ≤ 2^ s.B 1
variable (m z t) (s : Scale)

theorem quota_step {r} : r < s.T → p.quota z s r = p.a * p.quota z s u r := by
  intro hr
  rw [quota, quota, show s.T-r = u C s.T u r  by omega, pow_succ', mul_assoc]
theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by simp [quota, terminals]

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {«X» : Type} {b : «X» → ℕ}
  («S» : Q x Slab F b x)

structure Stage r where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  «G» : CostGate D
  ok : GateOK «G» s.D
  U : Q x Kit ..
  well x : Well F U x p.K W width t s r W p.cap t s r <| area m s r
  invariant {I } [Fintype I] (a : I → «X»)
      (ha : S i b F a i ≤ terminals z s) x j : j ≤ 0 → Near F err W p.quota z s r (eK j * ∏ i,
          V «S» _ value F x i)
      (bundleValue (ν i U <| a i) «G» x j) ∧
    Budgeted (ν i U _) «G» x j p.q W p.quota z s r
      (if r = 0 then k True else ν v -s.D ≤ v)
attribute [instance] Stage.finite
namespace Plan
variable {p m z t s «S» e } (π : p.Plan m z t s e)
include π

theorem finish («u» : p.Stage m z t s «S» s.T) : Nonempty <| Compression s z t «S» := by
  refine ⟨.«mk» u.D F u.dim_le.trans π.dimensions u.G u.ok.slope u.ok.limit u.U (ν x u.well
    x |>.tiny π.final_width π.final_cap) J J⟩
  intro I _ a ha x j hj
  simpa [ p.quota_end] using u.invariant a ha x j hj |>.1
  intro I _ a ha x j hj c
  change u.G.Accept .. → _
  intro h
  have hb := u.invariant a ha x j hj |>.2
  rw [ite_eq_right s.T_pos.ne', quota_end] at hb
  obtain ⟨hv,hd⟩ := hb c h
  use size_le_volume p.qpos c |>.trans hv, hd, u.ok.nonpos h

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : Q n ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ B n 2^e)
    (hb : Q x OVal b x) (hs : Q x «S» x |>.Small F s.B m <| s.B t) :
    Nonempty <| Compression s z t «S» := by
  have auxLemma   
    {r } (hr : r < s.T) («u» : p.Stage m z t s «S» r) (hb : Q x b x ≤ area m s r)
    (sep : SepScheme ..) (hsep : Nat.card sep.alphabet ≤ B W area m s r 2^e) :
    Nonempty <| p.Stage m z t s «S» <| u r
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r
  have := p.kpos; omega
  have hpos : OVal width t s r
  omega
  choose L ref ready using ν x reset F u.well x h4 F hb x sep hsep <| π.labels_ok hr.le u.dim_le
  choose A h using ν x p.catalog F ready x F π.patch r u.G
  let refines x := Classical.choice <| ref x
  refine ⟨_,
      J,
      _,
      p.gate_ok u.ok hpos <| π.depth_ok hr.le,
      (A · |>.output.full),
      J,
      J⟩
  rw [extended_card]
  apply Nat.add_le_add_right u.dim_le 4 |>.trans
  unfold dim; omega
  intro x
  rw [width, «cap», area, pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
  exact h x |>.well hw <| π.buffer_le_cap hr.le
  intro I _ a ha x j hj
  obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
  have ht : 4*p.a*p.K * S i b _ ≤ p.quota z s r :=
    Nat.mul_le_mul_left _ ha |>.trans <| by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ π.reserve |>.trans
        <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos p.apos
  constructor
  rw [← Kit.Refines.value ν i refines _] at hn
  let localVal := p.quota z s u r
  have drop : localVal < p.quota ..
  rw [quota_step p z s hr]
  have hp : OVal localVal :=
    Nat.mul_pos F Nat.pow_pos p.apos
      <| Nat.mul_pos G Nat.mul_pos s.N_pos F s.B_pos _ <| s.B_pos _
  simpa using Nat.mul_lt_mul_of_pos_right (π.shrink ▸ Nat.one_lt_two_pow <| by omega : ) hp
  apply hn.trans_budget (Step.near (ν i h _) hpos F X Nat.le_mul_of_pos_left _ G Nat.mul_pos G
      Nat.mul_pos (by decide) p.apos p.kpos trans ht u.ok <| hb.of_proj ν i refines
      _ |>.toProj) drop
  omega
  exact Step.budgeted (ν i h _) hpos ht (p.quota_step _ _ hr).le <| π.depth_ok hr.le
  suffices h : ∀ r ≤ s.T, Nonempty _ from
    π.finish <| Classical.choice <| h s.T le_rfl
  intro r hr
  induction r with
  | zero => refine ⟨Unit,
                by simp [dim],
                Init.gate,
                ⟨k by simp [Init.gate], k by simp [Init.gate], rfl, rfl⟩,
                ν x Init.kit _ F hb x <| hs x,
                ν x J,
                J⟩
            simpa [width, area] using Init.well   _ _ _ π.initial
            intro I _ a ha x j hj
            constructor
            simpa  [Init.bundle _ _ _ hj] using Near.refl _ |>.mono <| err_nonneg _
            apply Init.budgeted _ _ _ <| Nat.mul_le_mul_right _ ha |>.trans ..
            simp
            rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
            apply Nat.mul_le_mul_left
            rw [← s.B_add]
            apply s.B_mono
            omega
  | succ r ih =>
    obtain ⟨«u»⟩ := ih <| by omega
    obtain ⟨sp,hsp⟩ := sep _
    apply auxLemma hr «u» _ sp hsp
    intro x
    calc
      b x ≤ Nat.card _ := by
        simpa using Nat.card_le_card_of_injective _ («S» x).panel.root_injective
      _ ≤ s.B m := V hs x size
      _ ≤ _ := Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
end Plan

/-! ## Comparing costs at large scales -/

open Filter

/-- Take one explicit threshold exceeding all fixed parameters. Upper bounds
on the round and dimension feed directly into the logarithmic estimates. -/
theorem plan e : p.a = eK  u m → (tail «w» atTop Patch.CanExpand p.K p.M p.L p.H «w») →
    E «T» Q s «T» ≤ s.T → p.Plan m z t s e :=
  by
  intro ha patch
  obtain ⟨«w»,hw⟩ := eventually_atTop.mp patch
  use m + t+50 + z + e + p.K + p.a + p.L + «w» + 4*p.a*p.K + 12*p.K +
    p.K*p.q^p.K + p.B + B p.H p.M*2 + p.K+1
  intro s hs
  have hm : m ≤ s.T
  omega
  have ht : t+50 ≤ s.T
  omega
  have hK : p.K ≤ s.T
  omega
  have hT : s.T ≤ s.B 1
  diag_bound s
  have hlo r : s.B 1 ≤ width t s r :=
    (s.B_mono <| by omega).trans <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by decide
  let localVal := t+13
  have hhi {r} (hr : r ≤ s.T) : width t s r ≤ s.B localVal
  rw [show localVal = 12+u t by omega, s.B_add 12, s.B_eq 12, pow_mul]
  exact Nat.mul_le_mul_right _ <| Nat.pow_le_pow_right (by decide) hr
  have slack «C» «Z» (h : «Z»+«C» ≤ s.B 1) {r} (hr : r ≤ s.T) : «Z» + «C» * width t s r ≤ s.B B t 14
  rw [show t+14 = 1+localVal by omega, s.B_add 1]
  apply le_trans _ <| Nat.mul_le_mul_right _ h
  rw [add_mul]
  exact Nat.add_le_add G Nat.le_mul_of_pos_right _ F s.B_pos _ <| Nat.mul_le_mul_left _ <| hhi hr
  refine ⟨ha, by omega, J, ν r le_trans (by omega) <| hlo r, J, J, J, J,
    by diag_bound s, J, J⟩
  rw [s.B_eq m, ← pow_add, s.B_add]
  apply Nat.pow_le_pow_right <| by decide
  apply le_trans _ <| Nat.mul_le_mul_left _ (by diag_bound s [hm] : u M m s.T  ≤ s.B 1)
  exact Nat.add_le_add_right G Nat.le_mul_of_pos_left _ F s.B_pos _ _
  intro r hr
  rw [buffer, patchBits, ← mul_assoc]
  exact slack _ _ (by omega) hr |>.trans <| (s.B_mono <| by omega).trans
    <| Nat.le_mul_of_pos_left _ <| Nat.pow_pos <| by omega
  intro r hr
  rw [depth, width, quota, terminals, 
    show ∀ a b c d , a * M b M M s.N c d = s.N * M M M a b c  d
      from fun _ _ _ _ => by ac_rfl, s.B_eq _, s.B_eq z]
  diag_bound s [hr, show p.L ≤ s.T by omega, show u t ≤ s.T by omega,
    show p.a ≤ s.T by omega, show z ≤ s.T by omega]
  intro r d hr hd
  apply le_trans _ <| Nat.pow_le_pow_right (by decide) <| hlo r
  rw [«cap», area, s.B_eq m, s.B_eq _]
  diag_bound s [hm,ht,show e ≤ s.T by omega,hK,hr,hd]
  intro r
  exact hw _ <| X le_trans (by omega) F hlo r trans <| by unfold patchBits; omega
  simpa using slack _ 0 (by omega) le_rfl |>.trans <| s.B_mono <| by omega
  rw [«cap», s.B_eq _]
  diag_bound s [hK,ht]
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] : PatchImpliesCompression := by
  intro patch m z t _
  let localVal := eK  u m
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme <| 12 * localVal
  obtain ⟨«M», -, exp⟩ := patch K
  let p : Grammar.Params := .«mk» localVal K «M» (Nat.pow_pos <| by decide) hK
  obtain ⟨«T»,hT⟩ := p.plan m z t e rfl <| exp p.L p.H p.ML <| p.ML.trans_le p.LH
  use «T», fun s hs _ _ _ => hT s hs |>.compress sep
