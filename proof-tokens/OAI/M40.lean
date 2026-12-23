import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Cable assemblies

Genus control when gluing panels along the cables of the host architecture
(processors at vertices of the hypercube).
-/
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

structure Loom (s : Scale) where
  /-- Vertex label alphabet. -/
  «R» : Type
  [finite : Finite «R»]
  test : Env «R» → Prop
  mark : «R» → Bool
  label : «R» → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : «R» → D → ℤ
  exp : «R» → ℤ
  weight : «R» → ℤ
  weight_bound : Q r |weight r| ≤ 1
namespace Loom
attribute [instance] finite finiteD
variable {s} (L : Loom s) {«V»}
def Woven («G» : Map «V») f   := Q v L.test <| G.env f v

def Weavable m   :=
  ∃ («V» : Type) (_ : Finite «V») (f : «V» → L.R) («G» : Map «V»),
    Multiset.tab f = m ∧ L.Woven «G» f

def Inputs (x : s.Input) (m : Multiset L.R)  :=
  (m.filter ν r L.mark r).map L.label = Multiset.tab ν «p» («p», x «p»)

structure Checks x m  where
  inputs : L.Inputs x m
  charges : Q d V m.map L.charge sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -s.D ≤ V m.map L.exp sum
  hi : V m.map L.exp sum ≤ 0

structure Valid x m  extends L.Checks x m where
  weavable : L.Weavable m
abbrev Config x := {m // L.Valid x m}
def term (m : Multiset L.R)  := T 2 ℝ ^ V m.map L.exp sum * V m.map L.weight prod
def val x   := ∑ᶠ m : L.Config x, L.term m.val

structure Neat «G» (f : «V» → L.R)  where
  woven : L.Woven «G» f
  inj : Function.Injective f
  unique : Q H L.Woven H f → H = «G»
  preconn : G.Preconn
  sparse : G.Sparse <| s.N * s.L

def Regular  :=
  R x m L.Valid x m →
    ∃ («V» : Type) (_ : Finite «V») (f : «V» → L.R) («G» : Map «V»),
      Multiset.tab f = m ∧ L.Neat «G» f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames
namespace CutParams
variable {L} («P» : CutParams L)
abbrev Alphabet := P.sep.alphabet
abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color)  :=
  L.test F e.map Prod.fst ∧
    P.sep.test (e.map ν a (P.name a.1, a.2))
abbrev Row := {e  // P.good e}
variable (r : P.Row)
def base := r.val.self.1
def key := P.sep.key r.val.self.2
def sock := r.val.sock
end CutParams
abbrev Receipt (s : Scale) := Bool × s.pid × Bool

/-- One charge in each direction to enforce equality. -/
def ticket : ℤ → s.pid × Bool → Receipt s → ℤ :=
  μ j a postAt (true,a) j + postAt (false,a) (-j)
def money r   := ticket (if L.mark r then 1 else 0) <| L.label r
namespace CutParams
variable {L} («P» : CutParams L)

abbrev soup : Soup s := ⟨P.Row,
    _,
    _,
    ν r Sum.elim w L.money P.base r <| Sum.elim w L.charge P.base r <| socketCharge
      P.sock r,
    μ «p» b Sum.elim G ticket (-1) («p»,b) 0,
    k false,
    L.exp ∘ P.base,
    L.weight ∘ P.base,
    k L.weight_bound _,
    s.loomCap,
    P.key⟩
end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    V m.map L.money sum = (m.filter (L.mark ·) |>.map L.label |>.map <| ticket 1).sum := by
  rw [Multiset.map_map, sum_filter_post]
  congr
  funext r
  cases h : L.mark r <;> simp [money, ticket, h]

theorem money_le_iff x m :
    (Q r V m.map L.money sum r + S «p» ticket (-1) («p»,x «p») r ≤ 0) ↔ L.Inputs x m := by
  have auxLemma (m : Multiset _) j b (a : s.pid × Bool) :
    V m.map F ticket j sum (b,a) = m.count a * if b then j else -j
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
  have ext r :
      S «p» ticket (-1) («p»,x «p») r =
        ((Multiset.tab ν «p» («p»,x «p»)).map p ticket -1).sum r
  rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Prod.forall, auxLemma, Inputs]
  constructor
  intro h
  apply Multiset.ext.mpr
  intro a
  have h₁ := h true a.1 a.2
  have := h false a.1 a.2
  simp at h₁ this
  omega
  grind
namespace CutParams
variable {L} («P» : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim X Multiset.map L.money F m.map P.base sum
        G Sum.elim X Multiset.map L.charge F m.map P.base sum
          V m.map F socketCharge P.sock sum := by
  rw [Soup.charges]
  funext c
  rcases c with _ | _ | _ <;>
    simp  [ Pi.multiset_sum_apply] <;> rfl

theorem soup_valid_iff x (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x F m.map P.base ∧ Bal P.sock m := by
  have c :
      (Q a P.soup.charges m a + S «p» P.soup.extCharge «p» F x «p» a ≤
        V P.soup.threshold a toNat) ↔
      L.Inputs x F m.map P.base ∧
        (Q d (m.map P.base |>.map L.charge).sum d ≤ 0) ∧ Bal P.sock m
  rw [P.soup_charges]
  simp only [ Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
    Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
    socketCharge_le_iff]
  have : P.soup.exponent m = (m.map P.base |>.map L.exp).sum
  simp
  rfl
  constructor
  rintro ⟨size, lo, hi, charge⟩
  obtain ⟨i,«u»,b⟩ := c.mp charge
  use ⟨i, «u», by simpa, lo.trans_eq this, this.symm.trans_le hi⟩
  rintro ⟨⟨i,«u»,size,lo,hi⟩,b⟩
  constructor
  simpa using size
  exact lo.trans_eq this.symm
  exact this.trans_le hi
  exact c.mpr receipt i «u» b

/-! ## Correspondence of configurations -/

def label (r : P.Row)  := r.val.self.2

def Certified («G» : Map «V») (f : «V» → L.R) (c : «V» → P.Alphabet)  :=
  Q v P.sep.test <| G.env (ν «u» (P.name <| f «u», c «u»)) v
variable {«P» r} {«G» : Map «V»} {f}

theorem of_match (hg : G.Match <| onPorts P.sock r) (hf : Q v P.base F r v = f v) :
    (Q v V r v val = G.env (ν «u» (f «u», P.label <| r «u»)) v) ∧
      L.Woven «G» f ∧ P.Certified «G» f (P.label ∘ r) := by
  have he v : V r v val = G.env (ν «u» (f «u», P.label <| r «u»)) v
  simpa  [← hf] using! Map.match_env (e := (r · |>.val)).mp hg v
  have hb v : P.good <| G.env (ν «u» (f «u», P.label <| r «u»)) v
  grind
  use he, (hb · |>.1), (hb · |>.2)
variable {x}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) : L.Valid x <| m.map P.base := by
  obtain ⟨«W»,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := P.soup_valid_iff .. |>.mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, «W», _, _, H, Multiset.map_tab .. |>.symm, (of_match hH <| by simp).2.1⟩
section
variable («P» : CutParams L)

def flatten (m : P.soup.Config x) : L.Config x :=
  mk _ flatten_valid m.property

theorem lift_neat [Finite «V»]: L.Neat «G» f → G L.Checks x F Multiset.tab f →
    E r V Multiset.tab r map P.base = Multiset.tab f ∧
      P.soup.Valid x F Multiset.tab r ∧ G.Match G onPorts P.sock r ∧
      Cut «G» (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      Q m P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  intro h hchecks
  have hn  := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid «G» _ hn
  let r v : P.Row := receipt G G.env (ν «u» (f «u», c «u»)) v F h.woven v hc v
  have hr : G.Match <| onPorts P.sock r := Map.match_env_of «G» _
  have hb : V Multiset.tab r map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, J, hr, P.sep.cut «G» _ hn c hc, J⟩
  rw [P.soup_valid_iff]
  grind [bal_tab]
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp (P.soup_valid_iff .. |>.mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc v  := congrFun G huniq _ hc' v
  congr
  funext
  grind
end

variable («P») in
theorem soup_val (hL : L.Regular) x : P.soup.val x = L.val x := by
  apply Eq.trans _ p finsum_comp_equiv Equiv.ofBijective _ (by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨m,hm⟩
    obtain ⟨«W»,_,g,H,rfl,h⟩ := P hL hm
    obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
    use .«mk» _ hv,Subtype.ext hb,μ m' hm' Subtype.ext <| hu _ m'.property
        <| congrArg Subtype.val hm': Function.Bijective <| P.flatten
        )
  apply finsum_congr
  intro m
  change P.soup.term m.val = L.term F m.val.map P.base
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl
end CutParams

/-! ## Sparsity -/

theorem money_sparse {x m } : L.Inputs x m → (m.map <| load ∘ L.money).sum ≤ s.N * 2 := by
  intro hm
  calc
    _ ≤ (m.map (if L.mark · then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      exact load_add_le .. K trans Nat.add_le_add Res load_postAt_le <| load_postAt_le ..
      simp [ticket, load_zero]
    _ = (m.filter (L.mark ·)).card * 2 := by simp [← sum_filter_post]
    _ = _ := by
      rw [← Multiset.card_map L.label, hm]
      simp [ Scale.N]
namespace CutParams
variable {L} («P» : CutParams L) [Finite «V»] {x}

theorem sparsity_le {«G» : Map «V»} {r } : F G.Match G onPorts P.sock r → G.Preconn →
    G P.soup.Valid x F Multiset.tab r → P.soup.sparsity F Multiset.tab r ≤
      u F G.cross (P.key ∘ r) * B 1 F Nat.card L.D +
        B M s.N 2 M F G.cross (P.key ∘ r) 2 := by
  have auxLemma {Y «K» «C» } [Finite «C»] [Fintype «K»] (m : Multiset Y)
    (key : Y → «K») (q : Y → «C» → ℤ) :
    S «k» load V (m.filter ν y key y = «k»).map q sum ≤ (m.map <| load ∘ q).sum
  apply (Finset.sum_le_sum μ «k» _ load_multiset_sum_le ..).trans
  simp [sum_filter_post, ← Multiset.sum_map_sum]
  intro hg hconn hv
  let := Multiset.tab r
  let g := P.soup.group this
  let q := P.key ∘ r
  let money «k» := load (g «k» K map L.money ∘ P.base).sum
  let socket «k» := load V V g «k» map F socketCharge P.sock sum
  let active «k» := if «k» ∈ Set.range q then 1 + Nat.card L.D else 0
  have : S «k» socket «k» ≤ _ := socketCharge_sparse P.key hg
  apply le_trans _ <| Nat.add_le_add (by
    calc
      _ = Nat.card _ * B 1 F Nat.card L.D := by
        simp [active, ← Finset.sum_filter]
      _ ≤ _ := Nat.mul_le_mul_right _ <| G.card_range_le_cross_add_one hconn _ : S «k» active «k» ≤
        u F G.cross q * B 1 F Nat.card L.D) <| Nat.add_le_add (by
    have := L.money_sparse V flatten_valid hv inputs
    rw [Multiset.map_map] at this
    exact auxLemma .. |>.trans this : S «k» money «k» ≤ s.N * 2) this
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro «k» _
  change @ite _ (g «k» = 0) .. + load w P.soup.charges g «k» ≤ _
  split
  next this => simp [this, Soup.charges, load_zero]
  next this =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero this
    unfold g Soup.group at hz
    simp at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have : active «k» = 1 + Nat.card L.D := ite_eq_left mk v hk
    rw [this, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    calc
      _ ≤ 1 + B F money «k» (Nat.card L.D + socket «k») :=
        Nat.add_le_add le_rfl <| Nat.add_le_add le_rfl <| Nat.add_le_add F load_le_card _ le_rfl
      _ = _ := by ac_rfl
set_option exponentiation.threshold 6000

theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} : P.soup.Valid x m → P.soup.sparsity m ≤ s.N * s.B C peak gap ∧
    Q «k» X P.soup.group m «k» card ≤ s.mesoSize := by
  intro hv
  have := flatten_valid hv
  obtain ⟨«W», _, f, «G», he, h⟩ := P hL this
  rw [← he] at this
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h this.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  apply P.sparsity_le hg h.preconn hv |>.trans
  diag_bound s [(by
    apply V Nat.mul_le_mul_left_iff F s.B_pos _ mp
    apply cut.bound _ h.sparse |>.trans
    diag_bound s [Multiset.card_tab f ▸ this.size] : G.cross _ ≤ s.N * s.B C peak cap M 3 gap 2),
        hd]
  intro «k»
  simpa [Soup.group, Multiset.filter_tab] using cut.small «k»

theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  «cap» := le_rfl
  sparse _ _ h := P.sparse_result hL hd h |>.1
  group _ _ h := P.sparse_result hL hd h |>.2
end CutParams
end Loom
namespace Scale
open Map
variable (s : Scale)

theorem neighbor_induct {«P» : s.pid → Prop} «p» (base : «P» «p»)
    (step : R q i «P» q → «P» G s.neighbor q i) q : «P» q := by
  suffices h : ∀ t : Finset _, «P» ν i if i ∈ t then q i else «p» i by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | insert i t hi ih =>
    by_cases h : q i = «p» i
    grind
    convert step _ i ih using 1
    funext j
    by_cases e : j = i <;> simp [neighbor,e,hi,Bool.eq_not_of_ne h]

def cableTerm a (i : Fin s.L) (j : Fin s.n)  :=
  Fin.natAdd a <| finProdFinEquiv (i,j)

def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  receipt G s.neighbor x.1 x.2.1 x.2.1 x.2.2.rev

variable {a} {«V» : s.pid → Type}
    {«G» : («p» : s.pid) → Map F «V» «p»} {terminal : («p» : s.pid) → «V» «p» → Option F Fin B a M
        s.L s.n}
    (hp : Q «p» V «G» «p» Panel F terminal «p»)

def cableStub «p» (ij : Fin s.L × Fin s.n) : Dart <| «V» «p» :=
  (hp «p» K root s.cableTerm a ij.1 ij.2,0)

theorem cableStub_injective «p» : Function.Injective <| s.cableStub hp «p» :=
  names _ _ e Fin.natAdd_injective .. |>.comp finProdFinEquiv.injective <|
      hp «p» K root_injective congrArg Prod.fst e

def joinCables  :=
  by
  apply Map.join «G» _ F s.cableStub_injective hp (μ «p» _ hp «p» |>.flip_root _) s.cableFlip
  intro ; simp [cableFlip, neighbor_neighbor]

theorem joinCables_flip_stub «p» i j :
    V s.joinCables hp flip G embedDart «p» W s.cableStub hp «p» (i,j) =
      embedDart _ W s.cableStub hp G s.neighbor «p» i (i,j.rev) :=
  P P G join_flip_stub «G» F s.cableStub hp receipt «p» i j

theorem joinCables_flip_other «p» d : d ∉ Set.range G s.cableStub hp «p» → V s.joinCables hp flip
    G embedDart «p» d = embedDart «p» («G» «p» |>.flip d) :=
  P P F join_flip_other «G» _ «p» d

/-! A block of vectors summed over the entire width of a cable contributes
one linear test (on the horizontal component of the flow). With those
tests zero, the area decouples into contributions from the individual
cables, which cancel between the two ends. -/

theorem blocks { m n } f (hz : Q t t.val < a → f t = 0)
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
  simp  [pre,  pair]
  rw [area_append, area_replicate_zero, List.sum_replicate,
    smul_zero, zero_wedge, zero_add, add_zero, auxLemma .. |>.2, List.map_ofFn, List.sum_ofFn]
  rfl
  intro m hm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  simpa only [List.sum_ofFn, Prod.fst_sum] using hs i

theorem joinCables_limited [Each Finite «V»] : s.joinCables hp K Limited s.N*s.L := by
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
  simp [N]
  use {
    toFun := μ x «k» S j x G d F e.symm «k» j
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  intro «u» hu hk
  let row «p» := «u» ∘ embedDart «p»
  let atTerm «p» t := row «p» (hp «p» |>.root t, 0)
  let cableArea «p» i := area <| List.ofFn («u» <| d («p»,i) ·)
  have tested pi  := by
    have : S j («u» <| d _ j).1 = 0 := congrFun hk <| e pi
    rwa [e.symm_apply_apply] at this
  have cancel «p» i : cableArea G s.neighbor «p» i i = -cableArea «p» i
  apply auxLemma
  intro j
  convert hu.neg _ <| by simp
  simp [d,s.joinCables_flip_stub]
  have pre «p» t (ht : t.val < a) : atTerm «p» t = 0
  let port := (hp «p» |>.root t, T 0 Port)
  apply hu.zero _ <| by simp
  have : port ∉ Set.range G s.cableStub hp «p»
  rintro ⟨_,he⟩
  rw [← hp «p» K root_injective congrArg Prod.fst he] at ht
  simp [cableTerm] at ht
  simp [s.joinCables_flip_other hp «p» port this, port]
  have panelArea «p» : totalArea F row «p» = S i cableArea «p» i
  rw [hp «p» |>.disk, List.map_ofFn]
  exact blocks _ F pre «p» ν i tested («p»,i)
  constructor
  exact ν v hu.sum _
  intro port hm
  dsimp  [row]
  simpa  [← s.joinCables_flip_other hp «p» port <| by
    rintro ⟨ij,rfl⟩
    exact hm <| List.mem_ofFn.mpr mk _ rfl] using hu.neg _ <| by simp
  rw [totalArea_sigma]
  change S «p» totalArea F row «p» = 0
  simp  [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (s.neighbor_neighbor · i))
    _ _ ν «p» cancel .. |>.symm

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

def headerBit h  (i : Fin s.headerLen)  :=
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
  exact s.ask_early .. K symm.trans congrFun h _ K trans s.ask_early ..
  funext 
  simpa using congrFun h <| s.cable ..

/-- Joint pin, wiring. -/
abbrev Call := s.Pin × s.Wiring
variable (x : s.Input) (c : s.Call) («p» )
def header : s.Header := («p», x «p», c.1)

/-- Invocation at one processor. -/
def invoke : s.Invoc := (s.header x c «p», c.2.val «p»)
def query := s.ask <| s.invoke x c «p»
def origin : s.pid := Function.const _ false

theorem query_inj  : Function.Injective <| s.query x := by
  intro c d h
  have h' «p»  := s.ask_inj <| congrFun h «p»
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
variable {s } («B» : Bus s)

/-! ## Loom definition  -/

abbrev Record := s.Header × B.kit.R
def root : Fin s.arity := .«mk» 0 B.kit.pos
def marked t   := decide <| B.kit.terminal t =  B.root

theorem marked_iff t : B.marked t  ↔ B.kit.terminal t =  B.root :=
  decide_eq_true_iff

def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record)  :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
def offset i d := B.gate.slope d * s.shift i - B.gate.limit d

def Preamble (r : B.Record)  :=
  Q a B.kit.terminal r.2 =  s.early a → B.kit.bit r.2 = s.headerBit r.1 a

def Slot (d : Dart B.kit.R) i j   :=
  B.kit.terminal d.1 =  s.cable i j ∧ d.2 = 0
variable (d d' : Dart B.kit.R)
def Fits := B.kit.sock d'.1 d'.2 = X B.kit.sock d.1 d.2 swap
def Internal := (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'

def Bridge i   :=
  (E j B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)

def Linked d d'   :=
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

abbrev Deal x := Σ c , Q «p» B.kit.Cfg <| s.query x c «p»
variable {x }
variable (t : B.Deal x)
def records : Multiset B.Record := S «p» (t.2 «p»).rows.map F Prod.mk W s.header x t.1 «p»
def cost := S «p» B.kit.cost V t.2 «p» rows
def Accepted := B.gate.Accept F s.shift t.1.1 <| B.cost t
def exponent := B.gate.exponent F s.shift t.1.1 <| B.cost t

def Bounded  :=
  ∀ x (t : B.Deal x), B.Accepted t →
    S «p» (t.2 «p»).rows.card ≤ s.loomCap ∧
    -s.D ≤ B.exponent t ∧ B.exponent t ≤ 0

theorem mmap_sum {I A «C» : Type} «S» (m : I → Multiset A) (f : A → «C») :
    (∑ i ∈ «S», m i).map f = ∑ i ∈ «S», Multiset.map f F m i :=
  map_sum F Multiset.mapAddMonoidHom f ..

theorem filter_sum {I A : Type} «S» (m : I → Multiset A)
    «p» [DecidablePred «p»] : (∑ i ∈ «S», m i).filter «p» = ∑ i ∈ «S», (m i).filter «p» := by
  induction «S» using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]

theorem marks {A : Type} (f : s.Header → A) :
    (B.records t |>.filter ν r B.marked r.2).map (f ·.1) =
      Multiset.tab (f <| s.header x t.1 ·) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro «p» 
  rw [Multiset.filter_map]
  have := t.2 «p» |>.valid.roots
  rw [Knit.roots, Multiset.count_map] at this
  simpa [B.marked_iff, Bus.root, eq_comm] using congrArg
    (Multiset.replicate · _) this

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
  simp  [records, mmap_sum, Multiset.sum_sum]
  rfl

theorem sum_exp : (B.records t |>.map B.loom.exp).sum = B.exponent t := by
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl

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
  obtain ⟨t,rfl⟩ := P h.extract hm
  exact h.neat ..

theorem loom_val (hb : B.Bounded) (h : B.Correct) x :
    B.loom.val x = S c bundleValue (k B.kit) B.gate G s.query x c F s.shift c.1 := by
  have auxLemma (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x F B.records t ↔ B.Accepted t
  have auxLemma (t : B.Deal x) :
    B.Accepted t ↔ Q d (B.records t |>.map B.loom.charge).sum d ≤ 0
  simp only [Accepted, CostGate.Accept]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp  [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]
  use ν hv auxLemma _ |>.mpr hv.charges
  intro ha
  obtain ⟨size,lo,hi⟩ := P hb ha
  obtain ⟨«V»,_,f,«G»,hf,hg⟩ := h.neat ..
  rw [← B.sum_exp] at lo hi
  exact ⟨⟨B.marks t ν r (r.1,r.2.1), auxLemma _ |>.mp ha,
    by simpa [records], lo, hi⟩, «V», _, f, «G», hf, hg.woven⟩
  let g (t : {t  // B.Accepted t}) : B.loom.Config x :=
    mk _ auxLemma hb h _ |>.mpr t.2
  rw [Loom.val, ← finsum_comp_equiv <| Equiv.ofBijective _ (by
    constructor
    exact names _ _ e Subtype.ext p (by
      intro t t' h
      have read «u»  «p» :
          (B.records «u» |>.filter ν r r.1.1 = «p»).map Prod.snd = V «u».2 «p» rows
      rw [records, filter_sum, Finset.sum_eq_single_of_mem «p» <| Finset.mem_univ _,
          Multiset.filter_map]
      simp [Function.comp_def, Scale.header]
      intro q _ hq
      simp [Function.comp_def, Scale.header, hq]
      have he «p» : V t.2 «p» rows = V t'.2 «p» rows
      rw [← read, ← read, h]
      have : t.1 = t'.1
      apply s.query_inj x
      funext «p»
      have h₁ := t.2 «p» |>.valid
      have := t'.2 «p» |>.valid
      rw [← he] at this
      exact (Knit.existsUnique_valid h₁.bal h₁.roots.le <| by
        intro h0
        simpa [h0, Knit.roots] using h₁.roots).unique h₁ this
      rcases t with ⟨c,«u»⟩
      rcases t' with ⟨c',u'⟩
      change c = c' at this
      subst c'
      exact congrArg _ <| funext (Knit.Cfg.ext <| he ·) : Function.Injective <|
          B.records (x := x)) congrArg Subtype.val e
    rintro ⟨m,hm⟩
    obtain ⟨t,rfl⟩ := P h.extract hm
    exact .intro ⟨t,auxLemma hb h _ |>.mp hm⟩ rfl : Function.Bijective g),
      finsum_eq_sum_of_fintype]
  calc
    _ = S t if B.Accepted t then B.loom.term _ else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (B.loom.term <| B.records ·) |>.symm
    _ = _ := by
      have term (t : B.Deal x) : B.loom.term F B.records t =
          2 ^ B.exponent t * ∏ «p», B.kit.weight V t.2 «p» rows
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
variable  («S» : Snapshot «B» x) («p» )
abbrev «Local» := {v  // (S.f v).1.1 = «p»}
variable (v : S.Local «p»)
abbrev head := S.f v |>.1
abbrev tile := S.f v |>.2
def inner : Map <| S.Local «p» := S.G.induce _
abbrev terminal  := B.kit.terminal <| S.tile «p» v

theorem inner_flip d :
    let d' := S.inner «p» |>.flip d
    S.head «p» d'.1 = S.head «p» d.1 ∧ B.Fits G onDart F S.tile «p» d G onDart F S.tile «p» d' := by
  have  := linked S.woven (d.1, d.2)
  unfold inner
  rcases this with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  exact S.G.induce_flip_of_pos _ d (congrArg Prod.fst hh |>.trans d.1.property) ▸ mk hh hfit.2
  rw [S.G.induce_flip_of_neg _ d <| by
    rw [hpid, d.1.property]
    intro this
    simpa [Scale.neighbor] using congrFun this ]
  use rfl, hbridge.2.2

theorem inner_match : S.inner «p» K Match onPorts B.kit.sock <| S.tile «p» :=
  ν d S.inner_flip .. |>.2
abbrev Rooted  := S.terminal «p» v =  B.root

theorem rooted :
    E v S.Rooted «p» v ∧ (S.head «p» v).2.1 = x «p» ∧
      Q «w» S.Rooted «p» «w» → «w» = v := by
  have he :
      Multiset.tab (fun v : {v  // B.marked (S.f v).2} => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab ν q (q, x q)
  grind [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab, S.inputs]
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let «u» := e.symm «p»
  have hu  := e.apply_symm_apply «p»
  have := he «u»
  rw [hu] at this
  use mk «u» congrArg Prod.fst this, B.marked_iff _ |>.mp u.property, congrArg Prod.snd this
  intro «w» hw
  exact Subtype.ext <| congrArg (·.val) p e.injective (congrArg Prod.fst <| he
    mk «w» B.marked_iff _ |>.mpr hw).symm.trans w.property |>.trans hu.symm

theorem roots : B.kit.roots w Multiset.tab S.tile «p» = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted «p»
  use ⟨μ a b Subtype.ext <| h _ a.2 |>.trans X h _ b.2 symm⟩
  tauto

theorem panel : S.inner «p» K Panel S.terminal «p» := by
  obtain ⟨v,_⟩ := S.rooted «p»
  exact B.kit.toKnit.sound ⟨v⟩ _ _ F S.inner_match «p» V S.roots «p» le |>.2
def pin := (S.head «p» <| S.panel «p» |>.root B.root).2.2

theorem head_eq  : S.head «p» v = («p», x «p», S.pin «p») := by
  have hc «w»  :=
    S.panel «p» |>.preconn v «w» |>.const _ ν d (S.inner_flip ..).1.symm
  obtain ⟨«w»,_,hb,_⟩ := S.rooted «p»
  exact Prod.ext v.property <| Prod.ext
    (hc «w» ▸ hb)
    <| congrArg (·.2.2) <| hc _
def line : s.Cables := μ i j B.kit.bit <| S.tile «p» <| S.panel «p» K root s.cable i j

theorem pair i j :
    S.line «p» i j = S.line G s.neighbor «p» i i j.rev ∧ S.pin G s.neighbor «p» i = S.pin «p» := by
  have auxLemma {d d' }
    (h : B.Linked d d')  (hd : B.Slot ..) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot F B.forget d' i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩⟩,hpid⟩
  exact h.1.1 ⟨i,j,hd⟩ |>.elim
  have  :=
    (Fin.natAdd_injective .. |>.comp finProdFinEquiv.injective) p Option.some.inj
        hd.1.symm.trans h₁.1
  grind
  let := S.panel «p» K root s.cable i j
  obtain ⟨hq,hs,hpin,hbit⟩ := auxLemma G linked S.woven (this, 0) ⟨S.panel «p» |>.terminal_root _,
      rfl⟩
  rw [this.property] at hq
  have : (.«mk» _ hq) = V S.panel _ root _ := S.panel _ |>.eq_root hs.1
  constructor
  unfold line
  grind
  change (S.head _ (.«mk» _ hq)).2.2 = (S.head ..).2.2 at hpin
  simpa  [S.head_eq] using hpin
def call : s.Call := receipt F S.pin s.origin S.line names «p» i j S.pair .. |>.1

theorem head_call  : S.head «p» v = s.header x S.call «p» := by
  rw [S.head_eq, s.neighbor_induct («P» := (S.pin «p» = S.pin ·)) «p» rfl
      <|names q i h h.trans (S.pair q i mk 0 s.n_pos).2.symm]
  rfl

def deal : B.Deal x := mk S.call ν «p» mk _ by
  use bal_tab.mpr mk _ S.inner_match «p», S.roots «p», Knit.exposes_tab.mpr J
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  simpa [Scale.invoke,  S.head_call ] using S.woven v |>.1 a hv
  rw [s.ask_cable, S.panel «p» |>.eq_root hv]
  rfl
end Snapshot

/-! ## Building  -/
structure Run (t : B.Deal x) where
  «V» : s.pid → Type
  [finite («p» ) : Finite <| «V» «p»]
  tile «p» : «V» «p» → B.kit.R
  «G» «p» : Map _
  fits «p» : «G» «p» |>.Match <| onPorts B.kit.sock <| tile «p»
  tab «p» : Multiset.tab F tile «p» = V t.2 «p» rows
namespace Run
attribute [instance] finite
open Map
variable {t : B.Deal x} (r : Run t) («p»)
def f (v : Sigma r.V) : B.Record := (s.header x t.1 v.1, r.tile v.1 v.2)
def panel := (t.2 «p» |>.valid.sound F r.tab «p» <| r.fits «p»).2
abbrev map  := s.joinCables r.panel

theorem bit {v a} : B.kit.terminal G r.tile «p» v = some a → B.kit.bit G r.tile «p» v = s.ask
    W s.invoke x t.1 «p» a :=
  by
  intro hv
  apply t.2 «p» |>.valid.exposes _ _ a hv
  rw [← r.tab]
  simp_all
abbrev plug d := onDart r.f <| embedDart «p» d
abbrev stub := s.cableStub r.panel «p»

theorem slot i j : B.Slot F B.forget G r.plug «p» G r.stub «p» (i,j) i j :=
  by
  use r.panel «p» |>.terminal_root _
  rfl

theorem eq_stub {d i j} (hs : B.Slot F B.forget G r.plug «p» d i j) :
    d = r.stub «p» (i,j) := Prod.ext (r.panel «p» |>.eq_root hs.1) hs.2
def bit_stub i j := r.bit _ (r.slot «p» i j).1 K trans s.ask_cable ..

theorem link_forward d :
    B.Linked G r.plug «p» d <| onDart r.f p r.map.flip embedDart «p» d := by
  by_cases hd : d ∈ Set.range F r.stub «p»
  obtain ⟨⟨i,j⟩,rfl⟩ := hd
  rw [s.joinCables_flip_stub]
  refine .inr ⟨i, ⟨receipt j Res r.slot r.slot .., J, J⟩, rfl,rfl⟩
  exact r.bit_stub .. K trans t.1.2.property .. |>.trans (r.bit_stub ..).symm
  have := r.fits «p» <| r.stub «p» (i,j)
  rwa [show V r.G «p» flip Res r.stub = _ from V r.panel «p» flip_root _] at this
  exact s.joinCables_flip_other r.panel «p» d hd ▸ .inl mk ⟨fun receipt i j this =>
      hd mk _ r.eq_stub «p» this
      |>.symm,
    r.fits ..⟩ rfl

theorem link_back {d } q {d' }
    (h : B.Linked G r.plug «p» d <|
        r.plug q d') : embedDart q d' = r.map.flip G embedDart «p» d := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩⟩,hq,_⟩
  have : q = «p» := congrArg Prod.fst hh
  subst q
  rw [s.joinCables_flip_other r.panel «p» d <| by
    rintro ⟨⟨i,j⟩,rfl⟩
    exact hn receipt i j r.slot ..]
  apply congrArg
  exact t.2 «p» |>.valid.sock_inj F r.tab «p» <| Eq.trans hf (r.fits ..).symm
  change q = s.neighbor «p» i at hq
  subst q
  rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]

theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven
    | .«mk» «p» v => ⟨μ a hv r.bit «p» hv K trans s.ask_early .., ν «u» r.link_forward «p»
        (v,«u»)⟩
  inj := by
    rintro ⟨«p»⟩ ⟨⟩ h
    have  q := congrArg (·.1.1) h
    subst q
    exact congrArg _ <| t.2 «p» |>.valid.inj F r.tab «p» <| congrArg Prod.snd h
  unique H h := by
    apply Map.ext
    funext d
    have := linked h d
    generalize H.flip d = e at *
    rcases d with ⟨⟨«p»,v⟩,i⟩
    rcases e with ⟨⟨q,«w»⟩,j⟩
    exact r.link_back «p» (d := (v,i)) q (d' := («w»,j)) this
  preconn := by
    let : Q «p» Nonempty _ := ν «p» ⟨s.cableStub F panel r «p» (.«mk» 0 s.L_pos,.«mk» 0 s.n_pos)
        |>.1⟩
    apply P P P join_preconn_iff ( panel r · |>.preconn) |>.mpr
    exact ν «p» s.neighbor_induct «p» .refl names _ i ih .«tail» ih mk (i,.«mk» 0 s.n_pos) rfl
  sparse := SparseGenus.sparse <| s.joinCables_limited _
end Run

theorem correct [SparseGenus] («B» : Bus s) : B.Correct where
  neat x t := by
    choose «V» _ f hf using ν «p» Multiset.exists_tab _
    choose «G» hG using ν «p» t.2 «p» K valid.exists_match hf «p»
    let : Run t := .«mk» «V» f «G» hG hf
    refine ⟨_, inferInstance, this.f, this.map, J, this.neat⟩
    rw [Multiset.tab_sigma, Multiset.sum_tab, records]
    simp_rw [← this.tab, Multiset.map_tab]
    rfl
  extract x m hm := by
    obtain ⟨«V»,_,f,«G»,rfl,h⟩ := hm.weavable
    let «S» : Snapshot .. := .«mk» «V» «G» f h hm.inputs
    use S.deal, by
      rw [← Multiset.tab_reindex (Equiv.sigmaFiberEquiv _ : Sigma S.Local ≃ S.V),
        Multiset.tab_sigma, Multiset.sum_tab]
      apply Finset.sum_congr rfl
      intro «p» _
      change V Multiset.tab _ map F Prod.mk W s.header x S.call «p» =
        Multiset.tab fun v : S.Local «p» => S.f v
      simp
      apply congrArg
      funext 
      rw [← S.head_call ]
end Bus
open Codec
set_option exponentiation.threshold 6000
abbrev Scale.loomBudget (s : Scale) := s.B <| 10^20
namespace Loom
variable {s}
local notation "ΣK" "cap" => s.B (10^200)

structure Fast («L» : Loom s) (row : Codec L.R)  where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast s.mesoWidth s.loomBudget
  test : Test s.mesoWidth row.env.src s.loomBudget L.test
  mark : Bit s.mesoWidth row.src s.loomBudget L.mark
  label : Soup.inputCodec s |>.Easy s.mesoWidth row.src s.loomBudget L.label
  weight : Digits s.mesoWidth row.src s.loomBudget L.weight
  exp : Digits s.mesoWidth row.src s.loomBudget L.exp
  exp_small r : V L.exp r natAbs ≤ eK s.loomBudget
  charge d : Digits s.mesoWidth row.src s.loomBudget (L.charge · d)
  charge_small r d : X L.charge r d natAbs ≤ eK s.loomBudget
variable {«L» : Loom s} {row}
local notation "ΣK" "receipt" => bool.prod (Soup.inputCodec s)
local notation "ΣK" "names" => Codec.fin s.mesoNames

theorem ticket_easy {σ «S» b } {a : σ → s.pid × Bool}
    (hb : Bit s.mesoWidth «S» s.loomBudget b) (ha : Soup.inputCodec s
        |>.Easy s.mesoWidth «S» s.loomBudget a)
    (v : Bool → ℤ) (hv : Q i V v i natAbs ≤ 1) :
    ΣK receipt |>.Emits s.mesoWidth «S» B u s.loomBudget  u s.loomBudget ν x ticket w v b x <|
        a x := by
  have key «p» : ΣK receipt |>.Easy s.mesoWidth «S» _ ν x («p»,a x) :=
    Easy.prod F .const _ p ha.mono Nat.le_succ _
  have bound i : V v i natAbs ≤ eK  u s.loomBudget := hv i K trans P Nat.one_le_pow <| by decide
  exact Emits.add
    (.single F key true (ν i hb.map ν j v j |>.testBit i)
      (ν x bound _) <| Nat.zero_lt_succ _)
    <| .single F key false (ν i hb.map ν j -v j |>.testBit i)
      (by
        intro 
        simpa using bound _) <| Nat.zero_lt_succ _

theorem exists_soup [HasMeso] : L.Fast row → L.Regular → ∃ A : Soup s, A.SmallA ∧ A.FastA
    ∧ Q x A.val x = L.val x :=
  by
  intro h hr
  have hm : eK row.len ≤ s.mesoNames := Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let «P» : L.CutParams := mk sep row.embedFin hm
  use P.soup, P.smallA hr h.dim, by
    let := row.prod P.sep.codec
    let dart := this.prod port
    let rowC := this.env.subtype P.good
    have rk : row.len * 0 + s.loomBudget ≤ s.loomBudget
    simp
    have : s.loomBudget ≤ ΣK cap
    diag_bound s
    have self  := (.id _ : rowC.Easy s.mesoWidth rowC.src 0 id).val
    have base  := self.self.fst
    refine ⟨rowC,
        ΣK names,
        ΣK receipt K sum tiny L.D K sum dart.prod dart,
        by
          let := row.prod P.sep.codec |>.env.src
          have self : row.prod P.sep.codec |>.env.Easy s.mesoWidth this 0 id := .id _
          apply (h.row_fast.prod P.sep.fast K env.subtype (h.test.comp <| easy_env_iff.mpr
            mk self.self.fst ν i self.nbr i |>.fst.fst.prod V self.nbr i snd).and <|
              P.sep.test_easy.comp (easy_env_iff.mpr ⟨V easy_embedFin_iff hm mpr
                  self.self.fst |>.prod self.self.snd,ν i V easy_embedFin_iff hm mpr
                      (self.nbr i).fst.fst |>.prod
                  (self.nbr i).fst.snd |>.prod
                  V self.nbr i snd⟩ :
                  ΣK names |>.prod
                P.sep.codec |>.env.Easy s.mesoWidth this 0
              ν e e.map ν «p» (P.name «p».1,«p».2))).mono
          simp; diag_bound s,
        J,
        J,
        P.sep.key_easy.comp self.self.snd K mono by
          simp; diag_bound s,
        .const false,
        h.weight.comp base K mono rk.trans this,
        ν r h.exp_small _ K trans Nat.pow_le_pow_right (by decide) this,
        h.exp.comp base K mono rk.trans this,
        J,
        J⟩
    apply fast_fin _ |>.mono
    diag_bound s [((Nat.clog_le_iff_le_pow <| by decide).mpr le_rfl : Nat.clog 2 s.mesoNames ≤
      s.loomBudget)]
    have r : ΣK receipt |>.Fast s.mesoWidth s.loomBudget
    apply (fast_bool.prod <| fast_word _ |>.prod fast_bool).mono
    simp; diag_bound s
    have d := h.row_fast.prod P.sep.fast |>.prod fast_port
    have : tiny L.D |>.Fast s.mesoWidth s.loomBudget
    have : V tiny L.D len ≤ s.B 1
    rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
    exact h.dim.trans Nat.lt_two_pow_self.le
    apply V fast_short w this.trans (show s.B 1 ≤ s.mesoWidth by diag_bound s |>.trans) Res
        le_max_right mono
    diag_bound s [this]
    apply V r.sum w this.sum d.prod d mono
    diag_bound s
    let := Fintype.ofFinite L.D
    have «p» i : dart.prod dart |>.Easy s.mesoWidth rowC.src 1 _ :=
      V self.self.prod F .const i prod F self.nbr i K mono by decide
    apply ((ticket_easy (h.mark.comp base |>.mono rk) (h.label.comp base |>.mono rk)
      (if · then 1 else 0) <| by decide).sumElim <| (Emits.dense (ν d h.charge d |>.comp
        base |>.mono rk)
        (μ r d h.charge_small ..) <| by rw [← Nat.card_eq_fintype_card]; diag_bound s
          [h.dim]).sumElim <| emits_socketCharge «p» le_rfl).mono
    diag_bound s
    apply (ticket_easy F .const true F .id _ (k -1) <| by decide).inl _ |>.mono
    diag_bound s, P.soup_val hr
end Loom
/-!
## Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.
-/
namespace Bus
variable {s}

/-- The required Kit size bounds. -/
structure Small («B» : Bus s)  where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^ s.B 200
  charge r d : |B.kit.charge r d| ≤ 2^ s.B 1
  slope d : |B.gate.slope d| ≤ 1
  limit d : |B.gate.limit d| ≤ s.D
variable {«B» : Bus s}
abbrev recordCodec («B» : Bus s) : Codec B.Record := s.headerCodec.prod <| tiny _
namespace Small
local notation "ΣK" "Q" => s.B (10^9)
local notation "ΣK" "R" => s.B (10^10)
local notation "ΣK" "Z" => s.B (10^12)

theorem tile_len : B.Small → V tiny B.kit.R len ≤ s.B 200 := by
  intro h
  rw [len_tiny, Nat.clog_le_iff_le_pow <| by decide]
  exact h.rows

theorem narrow (h : B.Small) : V tiny B.kit.R len ≤ max 4 s.mesoWidth :=
  le_trans (by diag_bound s [h.tile_len]) <| le_max_right ..
variable {σ} {«S» : Signals σ}

theorem preamble (h : B.Small) {r } : B.recordCodec.Easy s.mesoWidth «S» 0 r →
    Test s.mesoWidth «S» ΣK Q (B.Preamble <| r ·) :=
  by
  intro hr
  have first a : Bit s.mesoWidth «S» 0 ν x s.headerBit _ a := hr.fst _
  let check a := hr.snd.gate_test h.narrow (B.kit.terminal · =
       s.early a) K imp hr.snd.gate h.narrow B.kit.bit K eq first a
  apply Test.all check |>.mono
  rw [Nat.card_fin, Nat.mul_zero]
  diag_bound s [s.header_len]

theorem link (h: B.Small) {d d' : σ → Dart B.Record} :
    V B.recordCodec.prod port Easy s.mesoWidth «S» 0 d →
    V B.recordCodec.prod port Easy s.mesoWidth «S» 0 d' → Test s.mesoWidth «S» ΣK R ν x B.Linked F
        d x <| d' x :=
  by
  intro hd hd'
  have gate «p»  :
      Test s.mesoWidth «S» 1 _ :=
    V V hd.fst.snd.prod hd.snd prod F hd'.fst.snd.prod hd'.snd gate_test (by
      apply le_trans _ <| le_max_right ..
      simp only [len_prod, len_port]
      change V tiny B.kit.R len + 2 + V tiny B.kit.R len + 2 ≤ s.mesoWidth
      diag_bound s [h.tile_len]) «p» K mono by simp
  have outer i :=
    (gate ν a B.Bridge a.1 a.2 i).and
      <| hd'.fst.fst.fst.eq G s.easy_neighbor hd.fst.fst.fst i K and
          hd'.fst.fst.snd.snd.eq hd.fst.fst.snd.snd
  apply V V (gate ν a B.Internal a.1 a.2).and F hd'.fst.fst.eq hd.fst.fst or F Test.ex outer mono
  rw [Nat.card_fin]
  diag_bound s [s.header_len, s.pin_len, s.pid_len.le]
theorem pin_bound (i : s.Pin) : (i.1.val : ℤ).natAbs ≤ s.D := Nat.le_of_lt_succ i.1.isLt
section
variable (h : B.Small)
include h

theorem step_bound i d :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  exact Nat.mul_le_mul (by
    apply Int.ofNat_le.mp; simpa using h.slope d) F pin_bound i K trans_eq Nat.one_mul _

theorem offset_bound i d : X B.offset i d natAbs ≤ s.D + s.D := Int.natAbs_sub_le
  .. K trans Nat.add_le_add Res h.step_bound <| by
    apply Int.ofNat_le.mp; simpa using h.limit d

theorem charge_tile t d :
    X B.kit.charge t d natAbs ≤ 2^ s.B 1 := by
  apply Int.ofNat_le.mp
  simpa using h.charge ..
variable ( r : B.Record )

theorem exp_bound : V B.loom.exp r natAbs ≤ eK ΣK Q := Int.natAbs_add_le
  .. K trans Nat.add_le_add (by
    rw [bonus]
    split
    grind [Scale.shift]
    exact Nat.zero_le _ : X B.bonus s.shift r natAbs ≤ s.D) Res h.charge_tile K trans by
      diag_bound s

theorem charge_bound (d : B.D) : X B.loom.charge r d natAbs ≤ eK ΣK Q :=
  Int.natAbs_add_le .. K trans Nat.add_le_add Res h.charge_tile (by
    rw [bonus]
    split
    exact h.offset_bound ..
    exact Nat.zero_le _ : (B.bonus B.offset ..).natAbs ≤ s.D+s.D) K trans by diag_bound s
end

theorem fast : B.Small → B.loom.Fast B.recordCodec := by
  intro h
  let := B.recordCodec.src
  have r : B.recordCodec.Easy s.mesoWidth this 0 id := .id _
  have mark  :=
    r.snd.gate h.narrow B.marked K mono by rw [Nat.mul_zero]
  have anchor : Test s.mesoWidth this ΣK Q ν t B.marked t.2 ∧ t.1.1 = s.origin
  apply V mark.test.and F r.fst.fst.eq_const s.origin mono
  simp
  diag_bound s
  have shift : Digits s.mesoWidth this ΣK R _ :=
    (r.fst.snd.snd.fst.fin_val.cast.neg ΣK Q
      k by
    apply pin_bound _ |>.trans
    diag_bound s).mono <| by diag_bound s
  have offset d : Digits s.mesoWidth this ΣK Z ν t B.offset t.1.2.2 d
  apply (((.const _ : Digits s.mesoWidth this 0 _).mul shift ΣK Q k by
    apply h.step_bound .. |>.trans
    diag_bound s).sub (.const _ : Digits s.mesoWidth this 0 _) ΣK Q k by
    apply h.offset_bound .. |>.trans
    diag_bound s).mono
  diag_bound s
  have zero : Digits s.mesoWidth this 0 k 0 := .const _
  have tile d  :=
    (r.snd.gate_digits h.narrow ν v B.kit.charge v d).mono <| by rw [Nat.mul_zero]
  have : eK ΣK Q ≤ eK s.loomBudget
  diag_bound s
  refine ⟨h.dim,
      s.fast_headerCodec.prod F fast_short h.narrow K mono by diag_bound s [h.tile_len],
      by
        have : B.recordCodec.env.Easy s.mesoWidth B.recordCodec.env.src 0 id := .id _
        apply (h.preamble this.self K and Test.all ν i h.link w this.self.prod .const i <|
            this.nbr i).mono
        simp; diag_bound s,
      mark.mono <| s.B_pos _,
      r.fst.fst.prod r.fst.snd.fst K mono Nat.zero_le _,
      r.snd.gate_digits h.narrow B.kit.wt K mono by simp; diag_bound s,
      Digits.ite anchor shift zero |>.add F tile B.gate.τ ΣK Q h.exp_bound |>.mono
          <| by diag_bound s,
      ν t h.exp_bound t |>.trans this,
      ν d J,
      μ t d h.charge_bound .. |>.trans this⟩
  apply (V tile d add (Digits.ite anchor F offset d zero|>.congr <| by intro ; rw [Bus.bonus]; split
    <;> rfl) ΣK Q ν t h.charge_bound t d).mono
  diag_bound s
end Small
end Bus
/-!
## First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.
-/
namespace PhaseA
variable {s : Scale}
abbrev «p» := 10^1300
abbrev z := peak + 10^10
section
variable (s )
theorem arity_bound : s.arity ≤ s.B z := by diag_bound s [s.header_len]

theorem total : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  simp
  exact Nat.mul_le_mul_left _ <| arity_bound s
end
abbrev Comp (slab : Slab s.arity) := Grammar.Compression s z 100 fun _ : Unit => slab
variable {slab : Slab s.arity} (c : Comp slab)
abbrev bus : Bus s := .«mk» c.D F c.kit () c.costGate
def Works (slab : Slab s.arity) («F» : Host s)  := Q «u» slab.value F s.ask «u» = F.run «u»

theorem near [SparseGenus] {«F» } (h : Works slab «F») x :
    Near cap 1 4 F F.val x <| bus c |>.loom.val x := by
  rw [(by
    unfold Works at h
    rw [Fintype.sum_prod_type]
    simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
      Scale.query, h]
    rfl : F.val x = S a 2 ^ s.shift a.1 *
      T (∏ «p», slab.value W s.query x a «p» : ) ℝ), bus c |>.loom_val (by
        intro x t ht
        obtain ⟨size,lo,hi⟩ := c.bounds _ F total s _ _ F s.shift_nonpos t.1.1 t.2 ht
        use size.trans <| by diag_bound s, lo, hi) V bus c correct,
    show 1/4 = err 2 by norm_num [err]]
  apply Near.sum_budget μ a _ c.near _ F total s _ _ <| s.shift_nonpos a.1
  exact (by
    have := Fintype.card_le_of_injective _ <| s.query_inj k false
    simp only [Fintype.card_fun, Fintype.card_fin,  ← pow_mul] at this
    rw [mul_comm ] at this
    exact this.trans <| Nat.pow_le_pow_right (by decide) <| Nat.mul_le_mul_left _ <| arity_bound s :
        Fintype.card s.Call ≤ eK  M s.N F s.B z)
  diag_bound s
end PhaseA

open PhaseA in
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨«T»,h⟩ := compress «p» z 100 le_rfl
  use «T»
  intro s hs «F» hf
  obtain ⟨a,small_a,ha⟩ := (by
    have auxLemma «w» «k» : Codec.word _ |>.Easy «w» s.invocCodec.src «k» s.ask
    have : s.invocCodec.Easy «w» s.invocCodec.src «k» id := .id _
    intro t
    change P Bit _ ν «u» s.ask ..
    rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
    simp_rw [s.ask_early]
    exact this.fst _
    simp_rw [s.ask_cable]
    exact this.snd.apply ..
    intro h
    obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono <| by diag_bound s).slab
      G auxLemma _ _ h.digits k h.bound ..
    use a, hs.mono (by diag_bound s [arity_bound s]) <| by diag_bound s
    intro
    simp [hv, finsum_eq_sum_of_fintype, s.ask_inj.eq_iff] : F.Fast → ∃ a,a.Small F
        s.B «p» F s.B 100 ∧ Works a «F») hf
  obtain ⟨c⟩  := h s hs _ (k Nat.mul_pos s.L_pos s.n_pos K trans_le Nat.le_add_left ..)
    k small_a
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup (.«mk» c.dim V c.tiny _ records
      V c.tiny _ charge c.slope c.limit : bus c |>.Small).fast <| bus c |>.regular V bus c correct
  use A, sa, fa
  intro x
  rw [v]; exact near c ha x
