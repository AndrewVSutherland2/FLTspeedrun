-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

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
def Woven («G» : Map «V») (f : «V» → L.R)  := Q v L.test <| G.env f v
def Weavable (m : Multiset L.R)  :=
  ∃ («V» : Type) (_ : Finite «V») (f : «V» → L.R) («G» : Map «V»),
    Multiset.tab f = m ∧ L.Woven «G» f

def Inputs (x : s.Input) (m : Multiset L.R)  :=
  (m.filter ν r L.mark r).map L.label = Multiset.tab ν p (p, x p)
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
def val (x : s.Input)  := ∑ᶠ m : L.Config x, L.term m.val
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
def money (r : L.R)  := ticket (if L.mark r then 1 else 0) <| L.label r

namespace CutParams
variable {L} («P» : CutParams L)
abbrev soup : Soup s := ⟨P.Row,
    _,
    _,
    ν r Sum.elim w L.money P.base r <| Sum.elim w L.charge P.base r <| socketCharge
      P.sock r,
    μ p b Sum.elim G ticket (-1) (p,b) 0,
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
    (Q r V m.map L.money sum r + S p ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have auxLemma (m : Multiset _) j b (a : s.pid × Bool) :
    V m.map F ticket j sum (b,a) = m.count a * if b then j else -j
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
  have ext r :
      S p ticket (-1) (p,x p) r =
        ((Multiset.tab ν p (p,x p)).map <| ticket <| -1).sum r
  rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, auxLemma, Inputs]
  constructor
  intro h
  apply Multiset.ext.mpr
  intro a
  have h₁ := h true a.1 a.2
  have h₂ := h false a.1 a.2
  simp at h₁ h₂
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
    simp  [Sum.elim_inl, Sum.elim_inr, Pi.multiset_sum_apply, Multiset.map_map] <;> rfl

theorem soup_valid_iff x (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x F m.map P.base ∧ Bal P.sock m := by
  have c :
      (Q a P.soup.charges m a + S p P.soup.extCharge p F x p a ≤
        V P.soup.threshold a toNat) ↔
      L.Inputs x F m.map P.base ∧
        (Q d (m.map P.base |>.map L.charge).sum d ≤ 0) ∧ Bal P.sock m
  rw [P.soup_charges]
  simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
    Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
    socketCharge_le_iff]
  have e : P.soup.exponent m = (m.map P.base |>.map L.exp).sum
  simp
  rfl
  constructor
  rintro ⟨size, lo, hi, charge⟩
  obtain ⟨i,«u»,b⟩ := c.mp charge
  use ⟨i, «u», by simpa, lo.trans_eq e, e.symm.trans_le hi⟩
  rintro ⟨⟨i,«u»,size,lo,hi⟩,b⟩
  constructor
  simpa using size
  exact lo.trans_eq e.symm
  exact e.trans_le hi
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
  apply Subtype.ext
  grind
end

variable («P») in
theorem soup_val (hL : L.Regular) x : P.soup.val x = L.val x := by
  apply Eq.trans _ <| finsum_comp_equiv <| Equiv.ofBijective _ (by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨m,hm⟩
    obtain ⟨«W»,_,g,H,rfl,h⟩ := hL _ _ hm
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
      exact load_add_le .. |>.trans <| Nat.add_le_add Res load_postAt_le <| load_postAt_le ..
      simp [ticket, load_zero]
    _ = (m.filter (L.mark ·)).card * 2 := by simp [← sum_filter_post]
    _ = _ := by
      rw [← Multiset.card_map L.label, hm]
      simp [Scale.pid, Scale.N]

namespace CutParams
variable {L} («P» : CutParams L) [Finite «V»] {x}
theorem sparsity_le {«G» : Map «V»} {r } : F G.Match G onPorts P.sock r → G.Preconn →
    G P.soup.Valid x F Multiset.tab r → P.soup.sparsity F Multiset.tab r ≤
      u F G.cross (P.key ∘ r) * B 1 F Nat.card L.D +
        B M s.N 2 M F G.cross (P.key ∘ r) 2 := by
  have auxLemma {Y K «C» : Type} [Finite «C»] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → «C» → ℤ) :
    S «k» load V (m.filter ν y key y = «k»).map q sum ≤ (m.map <| load ∘ q).sum
  apply (Finset.sum_le_sum μ «k» _ load_multiset_sum_le ..).trans
  simp [sum_filter_post, ← Multiset.sum_map_sum]
  intro hg hconn hv
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money «k» := load (g «k» |>.map <| L.money ∘ P.base).sum
  let socket «k» := load V V g «k» map F socketCharge P.sock sum
  let active «k» := if «k» ∈ Set.range q then 1 + Nat.card L.D else 0
  have hsocket : S «k» socket «k» ≤ _ := socketCharge_sparse P.key hg
  apply le_trans _ <| Nat.add_le_add (by
    calc
      _ = Nat.card _ * B 1 F Nat.card L.D := by
        simp [active, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ <| G.card_range_le_cross_add_one hconn _ : S «k» active «k» ≤
        u F G.cross q * B 1 F Nat.card L.D) <| Nat.add_le_add (by
    have h := L.money_sparse V flatten_valid hv inputs
    rw [Multiset.map_map] at h
    exact auxLemma .. |>.trans h : S «k» money «k» ≤ s.N * 2) hsocket
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro «k» _
  change @ite _ (g «k» = 0) .. + load w P.soup.charges g «k» ≤ _
  split
  next h => simp [h, Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active «k» = 1 + Nat.card L.D := ite_eq_left mk v hk
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    calc
      _ ≤ 1 + B F money «k» (Nat.card L.D + socket «k») :=
        Nat.add_le_add le_rfl <| Nat.add_le_add le_rfl <| Nat.add_le_add F load_le_card _ le_rfl
      _ = _ := by ac_rfl

set_option exponentiation.threshold 6000
theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} : P.soup.Valid x m → P.soup.sparsity m ≤ s.N * s.B C peak gap ∧
    Q «k» X P.soup.group m «k» card ≤ s.mesoSize := by
  intro hv
  have raw := flatten_valid hv
  obtain ⟨«W», _, f, «G», he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  apply P.sparsity_le hg h.preconn hv |>.trans
  diag_bound s [(by
    apply V Nat.mul_le_mul_left_iff F s.B_pos _ mp
    apply cut.bound _ h.sparse |>.trans
    diag_bound s [Multiset.card_tab f ▸ raw.size] : G.cross _ ≤ s.N * s.B C peak cap M 3 gap 2), hd]
  intro «k»
  simpa [Soup.group, Multiset.filter_tab] using cut.small «k»

theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  «cap» := le_rfl
  sparse _ _ h := P.sparse_result hL hd h |>.1
  group _ _ h := P.sparse_result hL hd h |>.2
