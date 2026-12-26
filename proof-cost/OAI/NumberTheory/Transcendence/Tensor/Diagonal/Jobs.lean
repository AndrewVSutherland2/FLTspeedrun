module -- Revised for ShortFLT9, adapted from OpenAI.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

namespace Jobs

variable {Key Row Job : Type*}

section grouping

/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

variable (tag : Row → Key)

theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter

theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  simpa [fiber, Multiset.count_filter] using (congrArg (Multiset.count r) (congrFun h (tag r)))

end grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) := (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row := ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

namespace Faithful

variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h

/-- A fiber of the aggregate contains exactly the jobs of its key. -/
private theorem grouped (p : Finset Job) (c : Choices State p) (k : Key) :
    fiber tag (aggregate emit p c) k = ∑ j : p, if key j.val = k then emit _ (c j) else 0 := by
  rw [aggregate, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · next e => exact Multiset.filter_eq_self.mpr fun r hr => (h.tagged _ _ _ hr).trans e
  · next e => exact Multiset.filter_eq_nil.mpr fun r hr => (h.tagged _ _ _ hr) ▸ e

theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) := by
  rw [h.grouped, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left rfl]
  exact fun _ _ hi => ite_eq_right (hi ∘ @hp _ _)

theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key) (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 := by simp [h.grouped, hk]

theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, fun ⟨s,hs⟩ => ?_⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
  exact absurd hs.symm (h.ne j s)

/--
A criterion to express a row multiset as an aggregate:
each nonempty tag fiber can be realized separately by some job.
-/
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := fun i j he =>
    Subtype.ext (h.separates _ _ (c i) (c j) (by rw [hc, hc, show key i.val = _ from he]))
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩

/--
Re-index an aggregate sum.

For each profile passing the external `outer` test, sum over
executions passing the `inner` test. `test` must certify this split
of validity for each profile (with distinct keys) and execution.
-/
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R) (valid : Multiset Row → Prop) (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let C (p : ({p // outer p})) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by

    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val := congrArg Subtype.val e
      have hp := distinct _ p.property
      -- The aggregate determines the profile, then all job executions.
      have : p = q := by
        apply Subtype.ext
        ext j
        rw [h.detects hp c.val, h.detects (distinct _ q.property) d.val, e']
      subst q
      apply congrArg (Sigma.mk p)
      refine Subtype.ext (funext fun j => h.inj j.val ?_)
      rw [← h.read hp, ← h.read hp, e']
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

end Faithful

end Jobs

/-! ## Profiles of capsules -/

namespace Recut

/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
@[ext] structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet

namespace Capsule

variable {Key Packet : Type*} {b : ℕ}

abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)

abbrev length (C : Capsule Key Packet b) := C.index.val+1

abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length

instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

/-- A profile is determined by the occupied (key, length, slot, packet) tuples.
The number of entries is its total volume. -/
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ) (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * (b * Nat.card Packet)) + 1)^t := by
  let R := Key × Fin b × Fin b × Packet
  let code (p : Finset (Capsule Key Packet b)) : Multiset R :=
    ∑ j : p, ∑ i : j.val.Slots,
      {(j.val.key, j.val.index, i.castLE j.val.index.isLt, j.val.packets i)}
  have sub (p q : {p // P p}) (he : code p = code q) : p.val ⊆ q.val := by
    rintro ⟨k, n, v⟩ hp
    have mem (i : Fin (n.val + 1)) : (k, n, i.castLE n.isLt, v i) ∈ code q := by
      rw [← he]
      simp only [code, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_singleton]
      exact ⟨⟨_,hp⟩, i, rfl⟩
    simp only [code, Multiset.mem_sum, Finset.mem_univ, true_and,
      Multiset.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨⟨⟨l, m, w⟩, hq⟩, _, e⟩ := mem 0
    have ek : k = l := e.1
    cases ek
    have en : n = m := e.2.1
    cases en
    have eq (i : Fin (n.val + 1)) : v i = w i := by
      obtain ⟨j, a, e⟩ := mem i
      have : j = ⟨⟨k, n, w⟩, hq⟩ := hd _ q.property e.1.symm
      subst j
      grind
    rwa [funext eq]
  let target := {m : Multiset R // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨code p.val, by simpa [code, Multiset.card_sum, Slots, volume, length] using hv _ p.property⟩
  have hi : Function.Injective enc := fun p q e => Subtype.ext
    (Finset.Subset.antisymm (sub p q (congrArg Subtype.val e))
      (sub q p (congrArg Subtype.val e.symm)))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  simpa only [R, Nat.card_prod, Nat.card_fin] using
    (Multiset.card_of_cardBound (α := R) t (P := fun m => m.card ≤ t) (fun _ h => h))

end Capsule

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I]

export Multiset (contents)

theorem mem_contents (v : I → Option α) (a : α) : a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]

theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))

theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp [Jobs.total]

theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := total_contents (A := Additive A) f v

theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) : ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) : (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))

variable [LinearOrder I] [LinearOrder (Option α)]

theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
  unfold f
  rcases le_total j i with h|h
  · simp [not_lt.mpr (hv h)]; split <;> decide
  · simp [hi.trans_le (hw h)]; split <;> decide

theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)

theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := Multiset.exists_contents m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  refine ⟨(v ∘ (Tuple.sort v)) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
