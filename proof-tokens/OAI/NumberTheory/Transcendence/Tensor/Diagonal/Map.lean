-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev Port := Fin 4
abbrev Dart (V : Type) := V × Port

variable {I V W α β : Type}
abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)
@[ext] structure Map V where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

/-- Local environment of a vertex: its own label and the four peer labels with their ports.
Stub peers are flagged only implicitly, which works well with name-injective labels. -/
@[ext] structure Env (α : Type) where
  self : α
  nbr : Port → α × Port

def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f <| e.nbr i⟩
def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩

instance [Finite α] : Finite <| Env α := Finite.of_equiv _ Env.equiv.symm
theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]

namespace Map
variable (G : Map V)
@[simp] theorem flip_flip d : G.flip (G.flip d) = d := G.involutive d
def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L <| G.flip (v, i)⟩
@[simp] theorem env_self (L : V → α) v : (G.env L v).self = L v := rfl
@[simp] theorem env_nbr (L : V → α) v i :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl
def Adj x y := ∃ i, (G.flip (x, i)).1 = y
def Reach := Relation.ReflTransGen G.Adj
def Preconn := ∀ x y, G.Reach x y
theorem adj_flip d : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩

variable {G} {x y z : V}
theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h
theorem reach_flip (G : Map V) d : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach
theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip <| G.flip _

@[refl] theorem Reach.refl x : G.Reach x x := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) x : G.Reach x x := .refl x
theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'
theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ v i, P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => assumption
  | tail _ s ih =>
    rcases s 
    grind

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i => (G.adj_flip (v, i)).symm.reach.trans
theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) <| f (G.flip d).1) : H.Reach (f x) <| f y :=
  h.induct (P := fun y => H.Reach ..) (.refl _) fun v i hv => by
  apply hv.trans
  grind

theorem Reach.const (h : G.Reach x y) (f : V → α) (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  by
  apply h.induct (P := fun y => f x = f y) rfl
  grind
def induce (G : Map V) (p : V → Prop) : Map <| Subtype p := by
  classical
  let f : Dart (Subtype p) → Dart _ :=
    fun d => if h : p _ then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  use f
  rintro ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]

theorem induce_flip_of_pos (G : Map V) p d
    h :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by simp_all
      [induce]

theorem induce_flip_of_neg (G : Map V) p d
    (h : ¬p (G.flip (d.1, d.2)).1) : (G.induce p).flip d = d := by simp_all [induce]
def Part (G : Map V) (p : V → I)  := ∀ i, (G.induce (p · = i)).Preconn
def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e <| G.flip (e.symm d.1, d.2)
  involutive := fun d => by simp [onDart]

theorem rename_flip (G : Map V) e (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl
theorem rename_flip_apply (G : Map V) (e : V ≃ W) d :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h ..).map e
  intro d
  simpa [rename_flip] using (G.rename e).reach_flip (e d.1, d.2)
end Map

/-!
## Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

namespace Map
variable {V : Type}
abbrev Plane := ℚ × ℚ
def wedge (x y : Plane)  := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum

def vertexArea (u : Dart V → Plane) (v : V)  := area [u (v,0), u (v,1), u (v,2), u (v,3)]
def totalArea (u : Dart V → Plane)  := ∑ᶠ v, vertexArea u v

/-- Flow with given exposed darts (elsewhere, stubs have zero). -/
structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List _) (u : Dart V → A)  where
  sum v : ∑ p, u (v,p) = 0
  neg d (hd : d ∉ boundary) : u (G.flip d) = - u d

/-- Disk identity (used with boundary a duplicate-free list of stubs). -/
def Disk (G : Map V) boundary  :=
  ∀ u , G.Flow boundary u → totalArea u = area (boundary.map u)

/-- Ability to lift boundary flows as if in a disk, to use when replacing a patch. -/
def OpenLift (G : Map V) boundary  :=
  ∀ l , l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ)  :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] Fin k → ℚ, ∀ u ,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

/-- A connected disk with numbered terminals, using port zero at each. -/
structure Panel (G : Map V) {b } (terminal : V → Option _)  where
  preconn : G.Preconn
  each i : ∃! v, terminal v = some i
  stub v : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk <| List.ofFn fun i => (r i,0)

namespace Panel
variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)
def root (i : Fin b)  := (h.each i).exists.choose
theorem terminal_root i : terminal (h.root i) = some i := (h.each i).exists.choose_spec
theorem eq_root {v } {i } (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv <| h.terminal_root i
theorem root_injective : Function.Injective h.root :=
  by
  intro i j e
  apply Option.some.inj
  rw [← h.terminal_root, ← h.terminal_root, e]
@[simp] theorem flip_root i : G.flip (h.root i,0) = (h.root i,0) :=
  by
  apply h.stub
  simp [h.terminal_root]
theorem disk : G.Disk <| List.ofFn fun i => (h.root i,0) := h.disk_of _ h.terminal_root
end Panel
end Map

/-!
## A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

open Function
namespace Map
variable {I V : Type}
open Classical in
/-- Arcs of a simple cluster graph on clusters in `s`. -/
def arcs (G : Map V) (p : V → I) (s : Finset I)  :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
@[simp] theorem mem_arcs (G : Map V) p s (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by simp [arcs, and_assoc]

def Sparse (G : Map V) (k : ℕ)  :=
  ∀ {I } [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)

def cross (G : Map V) (p : V → I)  := Nat.card {d  // p d.1 ≠ p (G.flip d).1}
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  simp_all
  let f (d : Option {d  // p d.1 ≠ p (G.flip d).1})  :=
    Set.rangeFactorization p <| d.elim (Classical.arbitrary V) fun d => d.val.1

  simpa [cross] using Nat.card_le_card_of_surjective f <| by
    rintro ⟨_, y, rfl⟩
    apply (h ..).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    use d
    simp_all
    use some ⟨G.flip _, by simpa using Ne.symm hc⟩
    rfl
end Map

/-- The separator specification. -/
structure Cut {V I } (G : Map V) (name key : V → I) a K  where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k

structure SepScheme M a K where
  alphabet : Type
  finite : Finite alphabet
  test : Env _ → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) n (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test <| G.env (fun v => (n v, c v)) v
  cut {V : Type} [Finite V] G n (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test <| G.env (fun v => (n v, c v)) v) :
    Cut G n (fun v => key <| c v) a K
attribute [instance] SepScheme.finite

/-- Bounded-scale statement. -/
class HasSeparator  where
  scheme a : ∃ K e , 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e

/-! ## Related local certificates  -/

/-- Certifies connectivity and assigns unique names. -/
structure NameScheme M where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) <| root v
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    c (hc : ∀ v, test (G.env c v) <| root v) :
    G.Preconn ∧ Injective (fun v => name <| c v) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    c (hc : ∀ v, test (G.env c v) <| root v) (v : V) :
    ∃ w, root w = true
attribute [instance] NameScheme.finite
/-- Provides every vertex the total of local contributions. -/
structure SumScheme M B where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ

  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) <| wt v
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    c (hc : ∀ v, test (G.env c v) (root v) <| wt v) v :
    total (c v) = ∑ u, wt u
attribute [instance] SumScheme.finite
class HasNames  where
  names M : Nonempty <| NameScheme M
  sums M B : Nonempty <| SumScheme M B
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
