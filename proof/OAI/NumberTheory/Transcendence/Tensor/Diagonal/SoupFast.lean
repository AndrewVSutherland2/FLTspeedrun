module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

/-- A point mass in a charge vector. -/
def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ := fun x => if x = c then z else 0

theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) : postAt a z b = if b = a then z else 0 := rfl

@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]

/-- Size of support (for sparse charge vectors). -/
def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}

namespace Codec

variable {C : Type} {σ : Type}

/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)

/-- Can emit sparse charges at cost budget `k`. -/
def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ) (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)

end Codec

namespace Soup

variable {s : Scale}

/-- pid and its associated input bit. -/
def inputCodec (s : Scale) : Codec (s.pid × Bool) := (Codec.word (Fin s.L)).prod Codec.bool

/-- Local description of a Soup. -/
structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)

def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)

def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))

def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))

end Soup

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)

/-! ## Emission calculus  -/

namespace Codec

variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}


namespace Emissions

variable {I : Type} [Fintype I]

theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) : c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩

theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl

theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) : ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => ite_eq_right (not_exists.mp hn i)))

/-- Increasing cost budget. -/
def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') : c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec

/-- Concatenate emissions without changing the per-slot cost. -/
def add (r : c.Emissions w S k q I) {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy := Sum.rec r.dst_easy r'.dst_easy
  amount_easy := Sum.rec r.amount_easy r'.amount_easy
  small := Sum.rec r.small r'.small
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)

end Emissions

namespace Emits

/-- Use the bounded index set and the corresponding emissions together. -/
private theorem use_emissions {P : Prop} (h : c.Emits w S k q)
    (f : ∀ (I : Type) [Fintype I], Fintype.card I ≤ k → c.Emissions w S k q I → P) : P := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact f I hI r

theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := (funext fun x => funext (he x)) ▸ h

theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') : c.Emits w S k' q := by
  refine h.use_emissions fun I _ hI r => ?_
  exact (r.mono hk).emits (hI.trans hk)

theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') : c.Emits w' S k q := by
  refine h.use_emissions fun I _ hI r => ?_
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩

/-- Uniform arity (add amount-zero slots if necessary). -/
theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  refine h.use_emissions fun I _ hI r => ?_
  let J := Fin (n - Fintype.card I)
  let e : Fin n ≃ I ⊕ J := Fintype.equivOfCardEq (by simp [J, Nat.add_sub_of_le (hI.trans hn)])
  let pad : c.Emissions w S k (fun _ => 0) J := {
    dst _ _ := Classical.ofNonempty
    amount _ _ := 0
    dst_easy _ := .const _
    amount_easy _ := .const _
    small _ _ := Nat.zero_le _
    spec _ := by simp
  }
  let all := r.add pad
  refine ⟨⟨all.dst ∘ e, all.amount ∘ e, fun i => all.dst_easy _, fun i => all.amount_easy _,
    fun i => all.small _, fun x => ?_⟩⟩
  exact (add_zero _).symm.trans ((all.spec x).trans (e.sum_comp (fun i =>
    postAt (all.dst i x) (all.amount i x))).symm)

theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := h.padLE le_rfl

theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩

theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  refine h.use_emissions fun I _ hI r => ?_
  refine h'.use_emissions fun J _ hJ r' => ?_
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)

/-- Sparse zero/unit postings need no separate representation. -/
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩

theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ} (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)

/-- Emit densely when there are at most `k` destination coordinates. -/
theorem dense [Fintype C] (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) : c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩

variable {D : Type} {d : Codec D}

/-- Transfer into a larger coordinate type, possibly state-dependently. -/
theorem embed (h : c.Emits w S k q) (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x))) (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) : d.Emits w S k q' := by
  refine h.use_emissions fun I _ hI r => ?_
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simpa only [(h_inj x).eq_iff, h_send] using r.apply x a
  · rw [h_zero x b hb]
    symm
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun he => hb ⟨_, he.symm⟩

theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · exact fun _ hf => hf.inl
  · exact fun _ _ => rfl
  · simp

theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · exact fun _ hf => hf.inr
  · exact fun _ _ => rfl
  · simp

/-- Separate charges on disjoint unions. -/
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ} (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp

/-- Tag a charge vector dynamically. -/
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · exact fun _ hf => hu.prod hf
  · simp
  · rintro x ⟨a, b⟩ hn
    exact ite_eq_right fun he => hn ⟨b, Prod.ext he.symm rfl⟩

/-- Sparsity in any state. -/
theorem support_bound (h : c.Emits w S k q) (x : σ) : load (q x) ≤ k := by
  refine h.use_emissions fun I _ hI r => ?_
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  exact fun a b he => Subtype.ext (by rw [hf a, hf b, he])

/-- Magnitude bound. -/
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) : (q x a).natAbs ≤ k * 2^k := by
  refine h.use_emissions fun I _ hI r => ?_
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split <;> simp [r.small])).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))

end Emits
end Codec

section support

variable {C D : Type*}

theorem load_eq_sum [Fintype C] (q : C → ℤ) : load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [load, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Finite C]

theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩

theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]

theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : q a = 0
  · simp [h]
  · rw [ite_eq_left h]
    split
    · exact Nat.le_add_right ..
    · exact Nat.zero_le _

theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  exact Finset.le_sum_of_subadditive _ load_zero.le load_add_le s q

theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]

theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  simpa only [Multiset.map_map, Function.comp_def]
    using Multiset.le_sum_of_subadditive _ load_zero.le load_add_le (m.map q)

theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

end support

namespace Soup.FastData

variable {s : Scale} {A : Soup s} {w k : ℕ}

theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  refine (load_multiset_sum_le m A.charge).trans ?_
  simpa using (Multiset.sum_map_le_sum_map (s := m) (g := fun _ => k)
    (f := load ∘ A.charge) (fun r _ => d.charge_emits.support_bound r))

private theorem sum_bound (m : Multiset A.Row) (f : A.Row → ℤ) {t : ℕ}
    (h : ∀ r, (f r).natAbs ≤ t) : (m.map f).sum.natAbs ≤ m.card * t := by
  refine (Multiset.le_sum_of_subadditive _ le_rfl Int.natAbs_add_le (m.map f)).trans ?_
  rw [Multiset.map_map]
  simpa using (Multiset.sum_map_le_sum_map (s := m) (g := fun _ => t)
    (f := Int.natAbs ∘ f) (fun r _ => h r))

theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  rw [Soup.charges, Pi.multiset_sum_apply, Multiset.map_map]
  exact sum_bound m _ fun r => d.charge_emits.bound r a

theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := sum_bound m A.exp d.exp_small

end Soup.FastData

/-!
## More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {c : Codec C} {q : σ → C → ℤ}

theorem pull (h : c.Emits w S k q) (f : τ → σ) : c.Emits w (S.pull f) k (fun t => q (f t)) := by
  refine h.use_emissions fun I _ hI r => ?_
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩

theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  refine h.use_emissions fun I _ hI r => ?_
  have hk := Nat.le_add_left k (d.len*l)
  exact ⟨I,_,hI.trans hk,⟨{
    dst i s := r.dst i (f s)
    amount i s := r.amount i (f s)
    dst_easy i := (r.dst_easy i).comp hf
    amount_easy i := (r.amount_easy i).comp hf
    small i s := (r.mono hk).small i _
    spec s := r.spec _
  }⟩⟩

/--
Conditional emissions: each branch may use a promise for the
states it applies to.
-/
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  have budget : l+m ≤ k+l+m+1 :=
    Nat.le_succ_of_le (Nat.add_le_add_right (Nat.le_add_left ..) _)
  obtain ⟨y⟩ := yes.padLE (Nat.le_add_right l m)
  obtain ⟨n⟩ := no.padLE (Nat.le_add_left m l)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; exact budget,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.dst_easy i).congr fun s => by rw [dite_eq_right s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.amount_easy i).congr fun s => by rw [dite_eq_right s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono ((Nat.le_add_right l m).trans budget)).small i _
    · exact (n.mono ((Nat.le_add_left m l).trans budget)).small i _
  · by_cases a : P s
    · simpa only [a, ↓reduceDIte] using y.spec ⟨s,a⟩
    · simpa only [a, ↓reduceDIte] using n.spec ⟨s,a⟩

theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [ite_eq_left s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [ite_eq_right s.property])

theorem neg (h : c.Emits w S k q) : c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  refine h.use_emissions fun I _ hI r => ?_
  have hk : k ≤ (k+2)*(k+3) :=
    (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩

theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) : (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

/-- Checking a single destination (addressable in the state). -/
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  refine h.use_emissions fun I _ hI r => ?_
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

/-- Testing all destinations; no dependence on coordinate alphabet size
except code length. -/
theorem test_zero (h : c.Emits w S k q) : Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  refine h.use_emissions fun I _ hI r => ?_
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)

end Codec.Emits

/-! ### Case splits on tagged codecs  -/

variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}

/-- Promised case of a present option. -/
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _

private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test

theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ <;> simp at h; rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩ <;> simp at h; rfl

theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _ <;> simp at h; rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _ <;> simp at h; rfl

theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ <;> simp at h; rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩ <;> simp at h; rfl

theorem Bit.sumElim {f : α → Bool} {g : β → Bool} (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩ <;> simp at h; rfl
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by grind
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩ <;> simp at h; rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
