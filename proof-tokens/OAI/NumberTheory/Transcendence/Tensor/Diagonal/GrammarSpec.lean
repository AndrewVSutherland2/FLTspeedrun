-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSocket
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip

/-!
# A language of local rules generating disk maps

We call it a "knit." It will let us work with sums of many graphs
at once, with all data and consistency checks stored locally. We do
not form a quotient by graph isomorphism: everything starts with
multisets.

See the compression statement below for its use.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-- A knit on `b` terminals with an auxiliary index set `D`.
Graphs can be assembled from its records by pairing sockets. In
every nonempty such assembly having at most one root (terminal 0),
sockets are injective, and we get a valid panel. -/
structure Knit b (D : Type) where
  /-- Record type. -/
  «R» : Type
  [finite : Finite «R»]
  terminal : «R» → Option _
  bit : «R» → Bool
  /-- Socket alphabet. -/
  K : Type
  sock : «R» → Port → Socket K
  pos : OVal b
  sound {«V» } [Finite «V»] (hne : Nonempty «V») («G» : Map «V») f
      (hm : G.Match <| onPorts sock f)
      (hr : (Multiset.tab f |>.map terminal).count (some mk 0 pos) ≤ 1) :
      Function.Injective G onPorts sock f ∧ G.Panel (terminal ∘ f)
  /-- Additive statistics. -/
  charge : «R» → D → ℤ
  /-- A temperature for the compression algorithm; to users of compression,
  this field is just some unknown function. -/
  heat : «R» → ℕ
attribute [instance] Knit.finite
namespace Knit
variable {b D} (L : Knit b D)
section
variable (m : Multiset L.R)
/-- Number of roots (terminal 0). -/
def roots := m.map L.terminal |>.count <| some mk 0 L.pos

/-- Multisets exposing the specified bits at terminals. -/
def Exposes (x : Fin b → Bool) (m : Multiset L.R)  :=
  Local r m Q i L.terminal r = some i → L.bit r = x i

/-- Validity of a configuration at inputs x. -/
structure Valid x m  where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

/-- Configurations with specified terminal bits. -/
@[ext] structure Cfg x where
  rows : Multiset L.R
  valid : L.Valid x rows

/-- Total statistics. -/
def cost := m.map L.charge |>.sum
end

variable {L x m} {«V» : Type} [Finite «V»]
@[simp] theorem exposes_tab {f : «V» → L.R} :
    L.Exposes x F Multiset.tab f ↔ R v i L.terminal F f v = some i → L.bit F f v = x i := by
  simp [Exposes]

section
variable (h : L.Valid x m)
include h
theorem Valid.nonempty {f : «V» → L.R} : Multiset.tab f = m → Nonempty «V» := by
  intro hf
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp <| Nat.one_pos.trans_eq hcount.symm).1
  exact .intro v

/-- Any configuration builds precisely one panel (given a tabulation). -/
theorem Valid.sound {f } (hf : Multiset.tab f = m)
    {«G» : Map «V»} (hm : G.Match <| onPorts L.sock f) :
    Function.Injective G onPorts L.sock f ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound F h.nonempty rfl «G» f hm h.roots.le

theorem Valid.exists_match {f } : Multiset.tab f = m → ∃ «G» : Map «V», G.Match
    <| onPorts L.sock f :=
  by
  intro hf
  subst m
  exact bal_tab.mp h.bal

theorem Valid.sock_inj {f : «V» → L.R} (hf : Multiset.tab f = m) :
    Function.Injective <| onPorts L.sock f := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact h.sound hf hm |>.1

theorem Valid.inj {f : «V» → L.R} : Multiset.tab f = m → Function.Injective f :=
  fun hf v «w» h' => congrArg Prod.fst (h.sock_inj hf <| by simp [onPorts, h']
      : T (v,0) F Dart «V» = («w»,0))

theorem Valid.nodup : m.Nodup := by
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr <| h.inj rfl
end

instance : Fintype <| L.Cfg x := by
  have : Finite <| L.Cfg x :=
    Finite.of_injective (ν c .«mk» c.rows c.valid.nodup)
      names _ _ h Cfg.ext <| congrArg Finset.val h
  exact Fintype.ofFinite _

theorem roots_eq_of_panel {f } {«G» : Map «V»} (hp : G.Panel <| L.terminal ∘ f) :
    L.roots F Multiset.tab f = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each _
  use ⟨μ a b Subtype.ext <| huniq a a.2 |>.trans X huniq b b.2 symm⟩
  exact .intro mk v hv

theorem existsUnique_valid : Bal L.sock m → L.roots m ≤ 1 → m ≠ 0 → ∃! x, L.Valid x m := by
  intro hb hroot hne
  obtain ⟨«V»,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨«G»,hm⟩ := bal_tab.mp hb
  obtain ⟨_,hp⟩:= L.sound w Fintype.card_pos_iff.mp Nat.pos_of_ne_zero (by simpa
      [← Multiset.card_eq_zero] using hne) «G» f hm hroot
  refine .intro (L.bit <| f <| hp.root ·) ⟨hb, roots_eq_of_panel hp, J⟩ J
  rw [exposes_tab]
  intro v i hv
  rw [hp.eq_root hv]
  intro x hx
  funext i
  exact (exposes_tab.mp hx.exposes _ i <| hp.terminal_root i).symm
end Knit

/-- Kit = knit with sign weights. -/
structure Kit b D extends Knit b D where
  wt : «R» → ℤ
  cheap : Q r |wt r| ≤ 1

def Kit.weight {b D } (L : Kit b D) (m : Multiset L.R)  := m.map L.wt |>.prod

/-- Public acceptance conditions with an exponent coordinate. -/
structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

namespace CostGate
variable {D}
variable («C» : CostGate D) (j : ℤ) (cost : D → ℤ)
def Accept := Q d cost d + C.slope d * j ≤ C.limit d
def exponent := j + cost C.τ
end CostGate

variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : Q i Kit F b i D) («C» : CostGate D)

open Classical in
/-- Scalar assembled from compressed slabs after fixing all exposed bits. -/
def bundleValue (x : Q i Fin F b i → Bool) (j : ℤ)  :=
  ∑ c : Q i bundle i |>.Cfg <| x i,
    let cost := S i V bundle i cost V c i rows
    if C.Accept j cost then
      2 ^ C.exponent j cost * T (∏ i, V bundle i weight V c i rows : ) ℝ
    else 0

/-!
## Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

/-- Disk slab: signed sum on a fixed graph. -/
structure Slab b where
  «V» : Type
  [finite : Finite «V»]
  «G» : Map «V»
  terminal : «V» → Option F Fin b
  panel : G.Panel terminal
  rule : «V» → LocalRule
  bit : (v : «V») → V rule v state → Bool
attribute [instance] Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
structure Small n «w»  where
  size : Nat.card s.V ≤ n
  small v : s.rule v |>.Small «w»

theorem Small.mono {s: Slab b} {n «w» n' w' } : s.Small n «w» → n ≤ n' → «w» ≤ w' → s.Small n' w' :=
  names h hn hw mk F h.size.trans hn ν v h.small v |>.mono hw

open Classical in
/-- Signed path count at fixed bits. -/
def value (x : Fin b → Bool)  :=
  ∑ᶠ «u» ,
    if s.G.Match G LocalRule.messages s.rule «u» ∧
        R v i s.terminal v = some i → s.bit v F «u» v = x i
    then ∏ᶠ v, V s.rule v wt F «u» v
    else 0
end Slab

namespace Grammar
/-- Record and charge encodability. -/
structure Tiny {b D } (L : Kit b D) width height  where
  records : Nat.card L.R ≤ eK width
  charge r d : |L.charge r d| ≤ eK height

/-- Result of compressing a library of slabs. -/
structure Compression (s : Scale) z t {A : Type} {b : A → ℕ} («S» : Q a Slab _) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope d : |costGate.slope d| ≤ 1
  limit d : |costGate.limit d| ≤ s.D
  kit a : Kit ..
  tiny a : Tiny F kit a F s.B B t 100 <| s.B 1
  near {I : Type} [Fintype I] (a : I → A)
      (h : S i b F a i ≤ s.N * s.B z) x j (hj : j ≤ 0) :
      Near (err <| s.N * s.B z * s.B 1)
        (eK j * ∏ i, V «S» _ value F x i)
        <| bundleValue (kit <| a ·) costGate x j
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : S i b F a i ≤ s.N * s.B z) (x : Q i Fin F b _ → Bool) j (hj : j ≤ 0)
      (c : Q i kit _ |>.Cfg <| x i) :
      let cost := S i V kit F a i cost V c i rows
      costGate.Accept j cost →
        S i (c i).rows.card ≤ s.N * s.B z * s.B 1 ∧
        -s.D ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
attribute [instance] Compression.finite
end Grammar

/-- For small slabs (size `B p`, width `B t`), compress into a kit whose records
use `B (t+100)` bits. In any contraction of a tuple, with
total terminals ≤ M = N * B z, the tuple of kits approximates the result
(up to even integers and tiny errors) using at most M * B 1 records in total
per term of the expansion, across all slabs. -/
def HasCompression  :=
  ∀ p z t , 100 ≤ t →
    E «T» Q s «T» ≤ s.T →
      ∀ {A } {b : A → ℕ} («S» : Q a Slab <| b a)
        (_ : Q a OVal b a) (_ : Q a «S» a |>.Small F s.B p <| s.B t),
      Nonempty <| Grammar.Compression s z t «S»

/-- Assembly node. -/
def PatchImpliesCompression  := PatchRule → HasCompression
