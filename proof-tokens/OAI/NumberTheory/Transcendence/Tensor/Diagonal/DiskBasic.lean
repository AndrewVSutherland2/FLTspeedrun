-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! # Elementary disk calculus and joining port maps -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Map
/-! ## Signed area  -/

section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring

variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append : area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp  [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring


theorem area_append_closed (h : a.sum + b.sum = 0) : area (a ++ b) = area a + area b := by
  simp [area_append, eq_neg_of_add_eq_zero_left h]

theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]

@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring

@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [List.map_cons, area_cons, ih, ← List.sum_neg]

@[simp] theorem area_replicate_zero n : area (List.replicate n 0) = 0 := by
  induction n with
  | zero 
  | succ n ih => simpa [List.replicate_succ] 
end Area

/-! ## Flow identities  -/

section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)
theorem Flow.pair {l } {x y }
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l <| Map.pair x y := by
  constructor
  intro 
  ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  intro d hd
  simp [Map.pair, hx.neg d hd, hy.neg d hd]

variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) d (hd : d ∉ b) (hs : G.flip d = d) : u d = 0 :=
  by
  apply neg_eq_self.mp
  simpa [hs] using (h.neg d hd).symm
theorem sum_internal_zero [DecidableEq V] [Fintype V] (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) : ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  apply Finset.sum_involution (fun d _ => G.flip d) _ _ _ fun _ _ => G.flip_flip _
  intro d hd
  rw [hn d <| by simpa using hd, add_neg_cancel]
  intro d hd ne eq
  exact ne <| neg_eq_self.mp <| by simpa [eq] using (hn d <| by simpa using hd).symm
  simp only [Finset.mem_compl, List.mem_toFinset]
  intro d hd hm
  apply hd
  rwa [← G.flip_flip d, hs _ hm]


theorem sum_boundary_eq [Fintype V] (hb : b.Nodup) (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) : (b.map u).sum = ∑ v , ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]

theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup) (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]

theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  rw [h u ⟨hu.sum, fun d _ => by
    apply hu.neg d
    simp⟩, (by
    rw [List.eq_replicate_iff]
    use List.length_map ..
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    apply hu.zero _ _ <| hs d hd
    simp : b.map u = List.replicate ..), area_replicate_zero]
  rfl
end Flow

/-! ## Change of names  -/

section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) : totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk <| b.map <| onDart e := by
  intro u hu
  have eq : totalArea (u ∘ onDart e) = totalArea u := finsum_comp_equiv e (f := vertexArea u)
  rw [← eq, List.map_map]
  refine h _ ⟨fun v => hu.sum _, fun d hd => ?_⟩
  rw [Function.comp_apply, ← rename_flip_apply]
  exact hu.neg _ <| mt (List.mem_map_of_injective fun _ _ h => by
    simpa [onDart] using congrArg (onDart e.symm) h).mp hd

theorem Panel.rename {n } {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel <| terminal ∘ e.symm := by
  refine ⟨h.preconn.rename e, fun i => ⟨e <| h.root i, ?_, ?_⟩, ?_, ?_⟩
  simpa using h.terminal_root i
  intro w hw
  rw [← h.eq_root hw, e.apply_symm_apply]
  intro w hw
  simp [rename_flip, onDart, h.stub _ hw]
  intro r hr
  simpa [Function.comp_def, onDart] using (h.disk_of _ hr).rename e
end Rename

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i)) (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i)) (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B) (hinv : Function.Involutive φ)

abbrev embedDart i : Dart (V i) → Dart (Sigma V) := onDart <| Sigma.mk i
def embedStub (s : Sigma B)  := embedDart s.1 <| stub s.1 s.2
def joinFlip (d : Dart <| Sigma V)  := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then embedStub stub <| φ ⟨d.1.1,h.choose⟩
  else
    embedDart d.1.1 <| (G d.1.1).flip (d.1.2,d.2)

include hinj in
theorem joinFlip_stub s :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  change embedStub stub (φ ⟨s.1,h.choose⟩) = _
  rw [hinj _ h.choose_spec]
  apply False.elim
  rename_i he; exact he h

theorem joinFlip_other i d (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) := dite_eq_right hd
theorem stub_cases {P : Dart _ → Prop} (hs : ∀ s, P <| embedStub stub s)
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d := by
    rintro ⟨⟨i,v⟩,p⟩
    by_cases hd : (v,p) ∈ Set.range (stub i)
    obtain ⟨s,hs'⟩ := hd
    simpa [embedStub, hs'] using hs ⟨i,s⟩
    exact ho i _ hd

def join : Map <| Sigma V := by
  use joinFlip G stub φ
  refine stub_cases stub ?_ ?_
  intro 
  rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
  intro i d hd
  rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ <| fun ⟨s,e⟩ => hd ⟨s, (G
    i).involutive.injective <| (hfix ..).trans e⟩, flip_flip]

local notation "J" => join G stub hinj hfix φ hinv
theorem join_flip_stub s : (J).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj ..
theorem join_flip_other i d (hd : d ∉ Set.range (stub i)) :
    (J).flip (embedDart i d) = embedDart i ((G i).flip d) := joinFlip_other G stub φ i d hd
theorem join_inner i {x y } (h : (G i).Reach x y) : (J).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  apply h.map
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  obtain ⟨s,rfl⟩ := hd
  rw [hfix ..]
  simpa  [join_flip_other _ _ _ _ _ _ _ _ hd] using (J).reach_flip <| embedDart i d

def WiringReach  := Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) x y :
    (J).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  intro h
  exact h.induct (P := fun y => WiringReach ..) .refl
    fun v p ih => Relation.ReflTransGen.trans ih <| (by
    refine stub_cases stub ?_ ?_
    intro s
    rw [join_flip_stub]
    exact .tail .refl ⟨s.2,rfl⟩
    intro i d hd
    exact join_flip_other _ _ _ _ _ _ _ _ hd ▸ .refl : ∀ d, WiringReach φ d.1.1 ((J).flip d).1.1)
      (v,p)
  obtain ⟨j,y⟩ := y
  change WiringReach φ x.1 j → _
  intro h
  induction h with
  | refl => exact join_inner _ _ _ _ _ _ x.1 <| conn ..
  | @tail i j _ e ih =>
    obtain ⟨s,rfl⟩ := e
    have k := (J).reach_flip <| embedStub stub ⟨i,s⟩
    rw [join_flip_stub] at k
    exact ((ih _).trans k).trans <| join_inner _ _ _ _ _ _ _ <| conn ..

theorem join_preconn_iff [∀ i, Nonempty <| V i] (conn : ∀ i, (G i).Preconn) :
    (J).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn ..).mp
      <| h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩,
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn ..).mpr <| h ..⟩

theorem totalArea_sigma [Fintype I] [∀ i, Finite <| V i] (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype <| V i := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end Map

/-!
## Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals
-/

class HasOpenLift  where
  order {V } [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)

class SparseGenus  where
  sparse {V } [Finite V] {G : Map V} {k } :
    G.Limited k → G.Sparse k

theorem Map.Panel.sparse [SparseGenus] {V } [Finite V] {G : Map V}
    {b } {terminal : V → Option (Fin b)} (h : G.Panel terminal) : G.Sparse 0 :=
  SparseGenus.sparse ⟨0, fun u hu _ => h.disk.closed (by simp) u hu⟩

structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env _ → Prop
  name : alphabet → Fin M
  valid {V } [Finite V] (G : Map V) terminal
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test <| G.env (fun x => (terminal x,c x)) v
  sound {V } [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test <| G.env (fun x => (terminal x,c x)) v) :
    G.Panel terminal ∧ Function.Injective (fun v => name <| c v) ∧ Nat.card V ≤ M
  rooted {V } [Finite V] (G : Map V) (terminal : V → Option _)
      (c : V → alphabet) (hc : ∀ v, test <| G.env (fun x => (terminal x,c x)) v) (v : V) :
    ∃ w, terminal w = some 0
attribute [instance] PanelCert.finite
class HasPanelCert  where
  scheme M b [NeZero b] : Nonempty <| PanelCert M b

/-!
## Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

structure Window b k where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed s : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed v (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep v (h : terminal v ≠ none) : (v,0) ∉ Set.range stub

namespace Window
open Map
attribute [instance] finite nonempty
variable {b : ℕ}
section
variable {k : ℕ}
inductive Subs old : Window .. → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none) (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift <| List.ofFn old.stub)
      (disk : newW.G.Disk <| List.ofFn newW.stub) : Subs old newW


structure Admissible (W : Window b k) (x : Fin b → Plane)
    (u : Dart W.V → Plane)  where
  sum v : ∑ p, u (v,p) = 0
  neg d (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val v t (ht : W.terminal v = some t) : u (v,0) = x t

theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x } {u } :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ fun _ => h _⟩, ?_⟩
  simpa using hd
  intro hu
  refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
  simpa using hd
  simp [h]


theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x } {u } (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) <| h.boundary_sum (List.nodup_ofFn.mpr newW.inj) <|
      by simp [newW.fixed]
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun <| List.ofFn_injective he

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) t :
    (∃ v, newW.terminal v = some t) ↔ ∃ v, old.terminal v = some t := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t }
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => assumption
  | replace _ _ h₂ => simp [h₂]
end


variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue  :=
  Map.join _ _
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

def terminals (v : Σ i, (W i).V)  := (W v.1).terminal v.2
abbrev embedStub := Map.embedStub fun i => (W i).stub
theorem flip_stub s : (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..
theorem flip_other i d (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem flip_term v (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  apply (flip_other W φ hinv i _ <| (W i).sep v hv).trans
  rw [(W i).term_fixed v hv]

theorem glue_preconn_iff : (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ fun i => (W i).conn
theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    u x :
    (glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x ↔
    (∀ i, (W i).Admissible x <| u ∘ embedDart (V := fun i => (W i).V) i) ∧
      ∀ s, u (embedStub W <| φ s) = -u (embedStub W s) := by
  have not_mem i d :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        d.2 = 0 → (W i).terminal d.1 = none
  rw [List.mem_ofFn]
  obtain ⟨v,p⟩ := d
  constructor
  rintro h rfl
  cases he : (W i).terminal v with
  | none => rfl
  | some t =>
    exact (h ⟨t, by rw [((each t).unique (hr t) he : r t = .mk ..)]⟩).elim
  rintro h ⟨t,he⟩
  have hp  := congrArg Prod.snd he.symm
  have hv : r t = .mk .. := congrArg Prod.fst he
  have := hr t
  rw [hv, terminals, h hp] at this
  cases this
  constructor

  rintro ⟨hu,rfl⟩
  constructor
  intro i
  constructor
  exact fun v => hu.sum _
  intro d hd hn
  rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
  exact hu.neg _ <| (not_mem ..).mpr hn
  intro v t ht
  have : r t = .mk .. := (each t).unique (hr t) ht
  grind
  rintro ⟨i,s⟩
  rw [← flip_stub ..]
  refine hu.neg _ <| (not_mem ..).mpr fun hp => ?_
  by_contra h
  exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  rintro ⟨h,k1⟩
  use ⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t <| hr t
  refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
  intro s _
  simpa  [flip_stub] using k1 s
  intro i d hd hm
  simpa [flip_other W φ hinv i d hd] using (h i).neg _ hd <| (not_mem ..).mp hm

variable {W φ hinv}
/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' } (h : ∀ i, (W i).Subs <| W' i)
    (hp : (glue W φ hinv).Panel <| terminals W) : (glue W' φ hinv).Panel <| terminals W' := by
  have each t : ∃! v, terminals W' v = some t
  obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
  obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
  use .mk i w, hw
  rintro ⟨j,y⟩ hy
  obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
  have e : j = i := congrArg Sigma.fst <| hu ⟨j,x⟩ hx
  subst j
  congr 
  apply (h i).unique _ y w hy hw
  intro a b ha hb
  simpa using (hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm
  use (glue_preconn_iff ..).mpr <| (glue_preconn_iff ..).mp hp.preconn, each, flip_term W' φ hinv
  intro r hr u hu
  let x t := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr ..).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull <| hlocal i

  let u' (d : Dart <| Σ i, (W i).V) := v d.1.1 (d.1.2,d.2)
  have same s : u' (embedStub ..) = u (embedStub W' s) := hstub ..
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] ⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl fun i _ => (harea i).symm
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl
end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
