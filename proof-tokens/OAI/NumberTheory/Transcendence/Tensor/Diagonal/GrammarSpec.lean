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
  R : Type
  [finite : Finite R]
  terminal : R → Option _
  bit : R → Bool
  /-- Socket alphabet. -/
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V } [Finite V] (hne : Nonempty V) (G : Map V) f
      (hm : G.Match <| onPorts sock f)
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  /-- Additive statistics. -/
  charge : R → D → ℤ
  /-- A temperature for the compression algorithm; to users of compression,
  this field is just some unknown function. -/
  heat : R → ℕ
attribute [instance] Knit.finite
namespace Knit
variable {b : ℕ} {D : Type} (L : Knit b D)
/-- Number of roots (terminal 0). -/
def roots (m : Multiset L.R)  := (m.map L.terminal).count <| some ⟨0, L.pos⟩

/-- Multisets exposing the specified bits at terminals. -/
def Exposes (x : Fin b → Bool) (m : Multiset L.R)  :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i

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
def cost (m : Multiset L.R)  := (m.map L.charge).sum

variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]
@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]

theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp <| Nat.one_pos.trans_eq hcount.symm).1
  exact .intro v

/-- Any configuration builds precisely one panel (given a tabulation). -/
theorem Valid.sound (h : L.Valid x m) {f } (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match <| onPorts L.sock f) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le

theorem Valid.exists_match (h : L.Valid x m) {f } (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match <| onPorts L.sock f := by
  subst m
  exact bal_tab.mp h.bal

theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective <| onPorts L.sock f := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1

theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := fun v w h' => congrArg Prod.fst (h.sock_inj hf <| by simp [onPorts, h']
      : ((v,0) : Dart V) = (w,0))

theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr <| h.inj rfl

instance : Fintype <| L.Cfg x := by
  have : Finite <| L.Cfg x :=
    Finite.of_injective (fun c => .mk c.rows c.valid.nodup)
      fun _ _ h => Cfg.ext <| congrArg Finset.val h
  exact Fintype.ofFinite _

theorem roots_eq_of_panel {f } {G : Map V} (hp : G.Panel <| L.terminal ∘ f) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each _
  use ⟨fun a b => Subtype.ext <| (huniq a a.2).trans (huniq b b.2).symm⟩
  exact .intro ⟨v,hv⟩

theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  obtain ⟨_,hp⟩ := L.sound (Fintype.card_pos_iff.mp
      <| Nat.pos_of_ne_zero <| by simpa [← Multiset.card_eq_zero] using hne) G f hm hroot
  refine .intro (fun i => L.bit <| f <| hp.root i) ⟨hb, roots_eq_of_panel hp, ?_⟩ ?_
  rw [exposes_tab]
  intro v i hv
  rw [hp.eq_root hv]
  intro x hx
  funext i
  exact (exposes_tab.mp hx.exposes _ i <| hp.terminal_root i).symm
end Knit

/-- Kit = knit with sign weights. -/
structure Kit b D extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1

def Kit.weight {b } {D } (L : Kit b D) (m : Multiset L.R)  := (m.map L.wt).prod

/-- Public acceptance conditions with an exponent coordinate. -/
structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

namespace CostGate
variable {D : Type}
def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ)  := ∀ d, cost d + C.slope d * j ≤ C.limit d
def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ)  := j + cost C.τ
end CostGate

variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)

open Classical in
/-- Scalar assembled from compressed slabs after fixing all exposed bits. -/
def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ)  :=
  ∑ c : ∀ i, (bundle i).Cfg <| x i,
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      2 ^ C.exponent j cost * ((∏ i, (bundle i).weight (c i).rows : ) : ℝ)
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
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
attribute [instance] Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
structure Small n w  where
  size : Nat.card s.V ≤ n
  small v : (s.rule v).Small w

theorem Small.mono {s : Slab b} {n w n' w' } (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' := ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩

open Classical in
/-- Signed path count at fixed bits. -/
def value (x : Fin b → Bool)  :=
  ∑ᶠ u ,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        ∀ v i, s.terminal v = some i → s.bit v (u v) = x i
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab

namespace Grammar
/-- Record and charge encodability. -/
structure Tiny {b } {D } (L : Kit b D) width height  where
  records : Nat.card L.R ≤ 2^width
  charge r d : |L.charge r d| ≤ 2^height

/-- Result of compressing a library of slabs. -/
structure Compression (s : Scale) z t {A : Type} {b : A → ℕ} (S : ∀ a, Slab _) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope d : |costGate.slope d| ≤ 1
  limit d : |costGate.limit d| ≤ s.D
  kit a : Kit ..
  tiny a : Tiny (kit a) (s.B <| t+100) <| s.B 1
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z) x j (hj : j ≤ 0) :
      Near (err <| s.N * s.B z * s.B 1)
        (2^j * ∏ i, (S _).value (x i))
        <| bundleValue (fun i => kit <| a i) costGate x j
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z) (x : ∀ i, Fin (b _) → Bool) j (hj : j ≤ 0)
      (c : ∀ i, (kit _).Cfg <| x i) :
      let cost := ∑ i, (kit <| a i).cost (c i).rows
      costGate.Accept j cost →
        ∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1 ∧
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
    ∃ T , ∀ s, T ≤ s.T →
      ∀ {A } {b : A → ℕ} (S : ∀ a, Slab <| b a)
        (_ : ∀ a, 0 < b a) (_ : ∀ a, (S a).Small (s.B p) <| s.B t),
      Nonempty <| Grammar.Compression s z t S

/-- Assembly node. -/
def PatchImpliesCompression  := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
