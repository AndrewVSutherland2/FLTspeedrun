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
variable {I «J» «X» Y : Type*}
/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → «X»)  :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

section
variable [Fintype I] (f : I → «X»)
theorem tab_def : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum : tab f = S i {f i} := by
  rw [tab_def]
  symm
  convert sum_map_singleton _
  simp
end

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid «X»] (f : I → «X») : V tab f prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite «J»]
section
variable (f : I → «X»)
@[simp]
theorem map_tab (g : «X» → Y) : Multiset.map g F tab f = tab (g <| f ·) := map_map ..

@[simp]
theorem mem_tab {f : I → «X»} {x } : x ∈ tab f ↔ E i f i = x := by simp [tab]

@[simp]
theorem card_tab : card F tab f = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]
end

theorem nodup_tab {f : I → «X»} : Nodup F tab f ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq «X»] (f : I → «X») x :
    count x F tab f = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm ]
  rfl

theorem tab_reindex (e : I ≃ «J») (g : «J» → «X») : tab (g <| e ·) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite «J»
  rw [tab_eq_sum, tab_eq_sum]
  grind [e.sum_comp]

theorem tab_eq_iff {f } {g : «J» → «X»} : tab f = tab g ↔ ∃ e : I ≃ «J», Q i f i = g F e i := by
  constructor
  intro h
  classical
  have hall x : Nat.card {i // f i = x} = Nat.card {j // g j = x}
  rw [← count_tab, ← count_tab, h]
  let «E» x := Classical.choice <| Finite.card_eq.mp <| hall x
  use Equiv.ofFiberEquiv «E», ν i Equiv.ofFiberEquiv_map .. |>.symm
  rintro ⟨e, h⟩
  rw [funext h, tab_reindex]

universe «u»
theorem exists_tab {«Z» : Type «u»} m :
    ∃ (I : Type «u») (_ : Fintype I) (f : I → «Z»), tab f = m := by
  classical
  use m, inferInstance, (↑·)
  simp [tab_def]

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p m } {f : I → «X»} : m.map p = tab f → ∃ g : I → Y, tab g = m
    ∧ Q i p F g i = f i :=
  by
  intro h
  obtain ⟨«J», _, g, rfl⟩ := exists_tab m
  simp at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  use (g <| e ·), tab_reindex ..
  grind

theorem tab_ext {f } (hf : Function.Injective f) {p : Y → «X»}
    {g «k» : I → Y} : (Q i p F g i = f i) → (Q i p F «k» i = f i) → tab g = tab «k» → g = «k» := by
  grind [tab_eq_iff]

theorem tab_sigma {K : I → Type*} [Q i Finite <| K i] (f : Sigma K → «X») :
    tab f = (tab ν i tab (f ⟨i,·⟩)).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite <| K i
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × «J» → «X») : tab f = (tab ν i tab ν j f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite «J»
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab p [DecidablePred p] (f : I → «X») :
    (tab f).filter p = tab fun i : {i // p <| f i} => f i := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact Finset.univ_val_map_subtype_restrict .. |>.symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s } (hs : Function.Involutive s) {f : I → «X»} : tab f = tab (s ∘ f) →
    E g Function.Involutive g ∧ Q i f F g i = s F f i :=
  by
  intro h
  classical
  have hc x : Nat.card {i // f i = x} = Nat.card {i // f i = s x}
  rw [← count_tab f <| s x, h, count_tab]
  exact Nat.card_congr <| Equiv.subtypeEquivRight k hs.injective.eq_iff.symm
  -- rank copies of each key
  let e := Equiv.sigmaFiberEquiv f |>.symm.trans
    <| Equiv.sigmaCongrRight ν x Finite.equivFin _
  have fst i : (e i).1 = f i := rfl
  let localVal := (x : «X») × Fin (Nat.card {i // f i = x})
  let flip (p : localVal) :
      localVal := mk _ Fin.cast F hc _ p.2
  refine ⟨(e.symm <| flip <| e ·), J, ν i J⟩
  simp [Function.Involutive, (by
  intro p
  apply Sigma.ext <| hs p.1
  exact (Fin.heq_ext_iff <| congrArg (Nat.card {i // f i = ·}) <| hs p.1).mpr rfl :
    Function.Involutive flip) _]
  grind
end Multiset

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
abbrev Socket K := K × K

variable {K K' «X» : Type*} {«V» «W»}
/-- Swap-invariance of a multiset of sockets. -/
def InBal (s : Multiset <| Socket K)  := s.map Prod.swap = s

section
variable (sock : «X» → Port → Socket K) (m : Multiset «X»)
/-- All sockets contributed by a multiset of records. -/
def sockets :=
  m.bind (Multiset.tab <| sock ·)

/-- Balance of the sockets of a multiset of records. -/
def Bal := InBal <| sockets sock m
end

/-- Read socket marking from records. -/
abbrev onPorts (sock : «X» → Port → K) (f : «V» → «X») (d : Dart «V»)  := sock F f d.1 d.2

/-- Realization of the sockets by a graph. -/
def Map.Match («G» : Map «V») (s : Dart «V» → Socket K)  := Q d s F G.flip d = V s d swap

theorem inBal_map {s }
    (f : Socket K → Socket K') (hf : Q «k» f F Prod.swap «k» = V f «k» swap)
    (hi : Function.Injective f) : InBal F s.map f ↔ InBal s := by
  let localVal := Prod.swap ∘ f = f ∘ Prod.swap
  refine ⟨ν h J, by
    intro h
    rw [InBal, Multiset.map_map, (by grind : localVal), ← Multiset.map_map, h]⟩
  rw [InBal, Multiset.map_map, (by grind : localVal), ← Multiset.map_map] at h
  exact Multiset.map_injective hi h

theorem InBal.filter {s } (hs : InBal s)
    (p: Socket K → Prop) [DecidablePred p] (hp : Q «k» p k.swap ↔ p «k») : InBal <| s.filter p := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      simp_all [congrArg, Multiset.filter_congr, Prod.swap]

theorem inBal_count [DecidableEq K] {s : Multiset <| Socket K} :
    InBal s ↔ Q «k» s.count k.swap = s.count «k» := by
  rw [InBal, Multiset.ext]
  have H («k» : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  grind

theorem inBal_tab {I } [Finite I] (p : I → Socket K) :
    InBal F Multiset.tab p ↔ E g Function.Involutive g ∧
      Q i p F g i = V p i swap := by
  rw [InBal, Multiset.map_tab]
  use ν h Multiset.tab_involutive Prod.swap_swap h.symm
  exact fun receipt g hg h => Multiset.tab_eq_iff.mpr mk hg.toPerm by simp_all

section
variable [Finite «V»]
theorem sockets_tab (sock : «X» → Port → Socket K) (f : «V» → «X») :
    sockets sock F Multiset.tab f = Multiset.tab G onPorts sock f := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod _]
  rfl

theorem bal_tab {sock : «X» → Port → Socket K} {f } :
    Bal sock F Multiset.tab f ↔ ∃ «G» : Map «V», G.Match <| onPorts sock f := by
  rw [Bal, sockets_tab, inBal_tab]
  use fun receipt g hg h => .intro ⟨g,hg⟩ h, fun mk «G» h => receipt _ G.involutive h
end

section
variable {s : Dart «V» → Socket K}
theorem Map.Match.unique {«G» H : Map «V»} : G.Match s → H.Match s →
    Function.Injective s → «G» = H :=
  by
  intro hG hH hi
  ext d : 2
  exact hi <| hG d |>.trans V hH d symm

theorem Map.Match.rename {«G» : Map «V»} (h : G.Match s) (e : «V» ≃ «W») :
    G.rename e |>.Match <| s ∘ onDart e.symm := by
  intro d
  simpa [Map.rename_flip, onDart] using h _
end

variable {A}
/-- Read-only overlap of local environments. -/
def Env.sock : Env A → Port → Socket F Dart A := μ e i ((e.self,i), e.nbr i)

/-- Realizing environment sockets is the same as faithfully reporting peer labels. -/
theorem Map.match_env {«G» : Map «V»} {e : «V» → Env A} :
    G.Match G onPorts Env.sock e ↔ Q v e v = G.env (e · |>.self) v := by
  constructor
  intro h v
  apply Env.ext
  rfl
  exact funext ν i congrArg Prod.fst V h (v,i) symm
  intro h d
  dsimp  [onPorts]
  rw [h, h d.1]
  simp [Env.sock]

theorem Map.match_env_of («G» : Map «V») (f : «V» → A) : G.Match <| onPorts Env.sock <| G.env f :=
  match_env.mpr k rfl
