-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section
noncomputable section
namespace Multiset
variable {I J X Y : Type*}
/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X)  :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, {f i} := by
  rw [tab_def]
  symm
  convert sum_map_singleton _ 
  simp

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]
@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab fun i => g <| f i := map_map ..

@[simp]
theorem mem_tab {f : I → X} {x } : x ∈ tab f ↔ ∃ i, f i = x := by simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) x :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm ]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g <| e i) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  grind [e.sum_comp]

theorem tab_eq_iff {f } {g : J → X} : tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  intro h
  classical
  have hall x : Nat.card {i // f i = x} = Nat.card {j // g j = x}
  rw [← count_tab, ← count_tab, h]
  let E x := Classical.choice <| Finite.card_eq.mp <| hall x
  use Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map ..).symm
  rintro ⟨e, h⟩
  rw [funext h, tab_reindex]

universe u
theorem exists_tab {Z : Type u} m :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  use m, inferInstance, fun a => ↑a
  simp [tab_def]

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p } {m } {f : I → X} (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  simp at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  use (g <| e ·), tab_reindex ..
  grind

theorem tab_ext {f } (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  grind [tab_eq_iff]

theorem tab_sigma {K : I → Type*} [∀ i, Finite <| K i] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite <| K i
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) : tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab p [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab fun i : {i // p <| f i} => f i := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict ..).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s } (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) : ∃ g , Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc x : Nat.card {i // f i = x} = Nat.card {i // f i = s x}
  rw [← count_tab f <| s x, h, count_tab]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun _ => hs.injective.eq_iff.symm
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    <| Equiv.sigmaCongrRight fun x => Finite.equivFin _
  have fst i : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨_, Fin.cast (hc _) p.2⟩
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  simp [Function.Involutive, (by
  intro p
  apply Sigma.ext <| hs p.1
  exact (Fin.heq_ext_iff <| congrArg (fun x => Nat.card {i // f i = x}) <| hs p.1).mpr rfl :
    Function.Involutive flip) _]
  grind
end Multiset

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev Socket K := K × K

variable {K K' X : Type*} {V W : Type}
/-- Swap-invariance of a multiset of sockets. -/
def InBal (s : Multiset <| Socket K)  := s.map Prod.swap = s

/-- All sockets contributed by a multiset of records. -/
def sockets (sock : X → Port → Socket K) (m : Multiset X)  :=
  m.bind fun x => Multiset.tab <| sock x

/-- Balance of the sockets of a multiset of records. -/
def Bal (sock : X → Port → Socket K) (m : Multiset X)  := InBal <| sockets sock m

/-- Read socket marking from records. -/
abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V)  := sock (f d.1) d.2

/-- Realization of the sockets by a graph. -/
def Map.Match (G : Map V) (s : Dart V → Socket K)  := ∀ d, s (G.flip d) = (s d).swap
theorem InBal.map {s } (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) : InBal <| s.map f := by
  rw [InBal, Multiset.map_map, (by grind : Prod.swap ∘ f = f ∘ Prod.swap), ← Multiset.map_map, hs]

theorem inBal_map {s }
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) : InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  rw [InBal, Multiset.map_map, (by grind : Prod.swap ∘ f = f ∘ Prod.swap), ← Multiset.map_map] at h
  exact Multiset.map_injective hi h

theorem InBal.filter {s } (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) : InBal <| s.filter p := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      simp_all [congrArg, Multiset.filter_congr, Prod.swap]

theorem inBal_count [DecidableEq K] {s : Multiset <| Socket K} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  grind

theorem inBal_tab {I } [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g , Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  use fun h => Multiset.tab_involutive Prod.swap_swap h.symm
  exact fun ⟨g,hg,h⟩ => Multiset.tab_eq_iff.mpr ⟨hg.toPerm, by simp_all⟩

theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod _]
  rfl

theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f } :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match <| onPorts sock f := by
  rw [Bal, sockets_tab, inBal_tab]
  use fun ⟨g,hg,h⟩ => .intro ⟨g,hg⟩ h, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩

theorem Map.Match.unique {s : Dart V → Socket K} {G H : Map V}
    (hG : G.Match s) (hH : H.Match s) (hi : Function.Injective s) : G = H := by
  ext d : 2
  exact hi <| (hG d).trans (hH d).symm

theorem Map.Match.rename {s : Dart V → Socket K} {G : Map V} (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match <| s ∘ onDart e.symm := by
  intro d
  simpa [Map.rename_flip, onDart] using h _

variable {A : Type}
/-- Read-only overlap of local environments. -/
def Env.sock (e : Env A) (i : Port) : Socket <| Dart A := ((e.self,i), e.nbr i)

/-- Realizing environment sockets is the same as faithfully reporting peer labels. -/
theorem Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun u => (e u).self) v := by
  constructor
  intro h v
  apply Env.ext
  rfl
  exact funext fun i => congrArg Prod.fst (h (v,i)).symm
  intro h d
  dsimp  [onPorts]
  rw [h, h d.1]
  simp [Env.sock]

theorem Map.match_env_of (G : Map V) (f : V → A) : G.Match <| onPorts Env.sock <| G.env f :=
  match_env.mpr fun _ => rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
