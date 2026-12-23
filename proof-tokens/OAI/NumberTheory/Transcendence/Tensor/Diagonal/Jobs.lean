-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section -- grouping
/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s «k» := s.filter (tag · = «k»)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A } [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := s.map f |>.sum
  map_zero' := by simp
  map_add' := by simp
theorem total_apply {A } [AddCommMonoid A] (f : Row → A) s :
    total f s = V s.map f sum := rfl

variable (tag : Row → Key)

theorem fiber_apply s «k» : fiber tag s «k» = s.filter (tag · = «k») := rfl
theorem mem_fiber {r s «k» } :
    r ∈ fiber tag s «k» ↔ r ∈ s ∧ tag r = «k» := Multiset.mem_filter

end -- grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job)  :=
  Function.Injective fun i : p => key i.val
abbrev Choices (State : Job → Type*) (p : Finset Job) := (j : p) → State j.val
def aggregate {State } (emit : (j : Job) → State j → Multiset Row)
    p (c : Choices State p)  := S j emit j.val F c j

variable {State : Job → Type*}
structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row)  where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : R j s emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : Q j Function.Injective <| emit j

namespace Faithful
variable {key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
  (h : Faithful key tag emit)
include h
/-- A fiber of the aggregate contains exactly the jobs of its key. -/
theorem grouped p c «k» :
    fiber tag W aggregate emit p c «k» = S j if key j.val = «k» then emit _ <| c j else 0 := by
  rw [aggregate, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split
  next e => exact Multiset.filter_eq_self.mpr μ r hr h.tagged _ _ _ hr |>.trans e
  next e => exact Multiset.filter_eq_nil.mpr μ r hr h.tagged _ _ _ hr ▸ e

theorem read {p } (hp : Distinct key p) c j :
    fiber tag W aggregate emit p c F key j.val = emit j.val F c j := by
  rw [h.grouped, Finset.sum_eq_single_of_mem j <| Finset.mem_univ _, ite_eq_left rfl]
  exact names _ _ hi ite_eq_right <| hi ∘ @hp _ _

theorem read_miss p (c : Choices State p) «k» (hk : ∀ j : p, key j.val ≠ «k») :
    fiber tag W aggregate emit p c «k» = 0 := by simp [h.grouped, hk]

/--
Re-index an aggregate sum.

For each profile passing the external `outer` test, sum over
executions passing the `inner` test. `test` must certify this split
of validity for each profile (with distinct keys) and execution.
-/
theorem tally [Finite Job] [Q j Finite <| State j] {«R» } [AddCommMonoid «R»]
    (f : Multiset Row → «R») (valid : Multiset Row → Prop) (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices .. → Prop)
    (localize : Q m valid m → Q «k» fiber tag m «k» ≠ 0 →
      E j key j = «k» ∧ E s emit j s = fiber tag m «k»)
    (distinct : Q p outer p → Distinct key p)
    (test : Q p Distinct key p → Q c valid W aggregate emit p c ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f W aggregate emit p.val c.val := by
  have auxLemma' {p } (hp : Distinct key p) c j :
    j ∈ p ↔ E s fiber tag W aggregate emit p c F key j = emit j s
  use (⟨_, h.read hp c ⟨j,·⟩⟩)
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  obtain ⟨i,hi⟩ := hk
  rw [← hi, h.read hp] at hs
  exact h.separates _ _ _ _ hs ▸ i.property
  rw [h.read_miss p c _ <| not_exists.mp hk] at hs
  exact absurd hs.symm <| h.ne j s
  let «C» (p : {p // outer p}) := {c // inner p.val c}
  let pack (x : Σ p, «C» p) : {m // valid m} :=
    mk _ test _ G distinct _ x.1.property _ |>.mpr mk x.1.property x.2.property
  apply (finsum_comp_equiv  <| Equiv.ofBijective pack <| by

    constructor
    rintro ⟨p,c⟩ ⟨q,d⟩ e
    have e' : aggregate .. = aggregate .. := congrArg Subtype.val e
    have hp := distinct _ p.property
    -- The aggregate determines the profile, then all job executions.
    have : p = q
    ext
    rw [auxLemma' hp c.val, auxLemma' G distinct _ q.property d.val, e']
    subst q
    apply congrArg _
    refine Subtype.ext <| funext ν j h.inj j.val J
    rw [← h.read hp, ← h.read hp, e']
    rintro ⟨m,hm⟩
    obtain ⟨p,hp,c,rfl⟩ : E p Distinct key p ∧ E c aggregate emit p c = m
    have auxLemma : Function.Injective <| fiber tag
    intro x y h
    ext r
    simpa [fiber] using congrArg F Multiset.count r <| congrFun h <| tag r
    let := Fintype.ofFinite Job
    let p := Finset.univ.filter ν j E s emit j s = fiber tag m F key j
    have hj (j : p) := Finset.mem_filter.mp j.property |>.2
    choose c hc using hj
    have hp:= names i j he Subtype.ext <| h.separates _ _ F c i F c j <| by rw
        [hc,hc,show key i.val = _ from he]
    use p, hp, c, auxLemma J
    funext «k»
    by_cases hk : ∃ i : p, key i.val = «k»
    obtain ⟨i,rfl⟩ := hk
    exact h.read hp .. |>.trans <| hc i
    rw [h.read_miss p c «k» <| not_exists.mp hk]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := G localize m hm «k» hm'
    exact hk ⟨mk j Finset.mem_filter.mpr mk F Finset.mem_univ j hj', rfl⟩
    obtain ⟨o,i⟩ := test p hp c |>.mp hm
    exact .intro ⟨.«mk» p o,c,i⟩ rfl).symm.trans
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite <| State j
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
end Jobs.Faithful

/-! ## Profiles of capsules -/

namespace Recut
/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
@[ext] structure Capsule (Key Packet : Type*) bound where
  key : Key
  index : Fin bound
  packets : Fin u index.val → Packet

namespace Capsule
variable {Key Packet b}

abbrev length («C» : Capsule Key Packet b) := u C.index.val
abbrev volume (p : Finset <| Capsule Key Packet b) := ∑ j : p, j.val.length
instance [Finite Key] [Finite Packet] : Finite <| Capsule Key Packet b :=
  by
  apply Finite.of_injective (β := Key × Σ i , Fin u i.val → Packet) ν «C» (C.key,.«mk» C.index
    C.packets)
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

/-- A profile is determined by the occupied (key, length, slot, packet) tuples.
The number of entries is its total volume. -/
theorem profile_bound [Finite Key] [Finite Packet]
    («P» : Finset W Capsule Key Packet b → Prop) t (hd : Q p «P» p → Jobs.Distinct key p)
    (hv : Q p «P» p → volume p ≤ t) :
    Nat.card {p // «P» p} ≤ u M F Nat.card Key M b M b F Nat.card Packet^t := by
  let «R» := Key × Fin b × Fin b × Packet
  let code (p : Finset <| Capsule ..) : Multiset «R» :=
    ∑ j : p, S i {(j.val.key, j.val.index, i.castLE j.val.index.isLt, j.val.packets i)}
  have sub (p q : {p // «P» p}) (he : code p = code q) : p.val ⊆ q.val
  rintro ⟨«k», n, v⟩ hp
  have mem i : («k», n, i.castLE n.isLt, v i) ∈ code q
  rw [← he]
  simp only [code, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_singleton]
  exact receipt G .«mk» _ hp i rfl
  simp only [code, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨⟨⟨l, m, «w»⟩, hq⟩, _, e⟩ := mem 0
  cases e.1
  cases e.2.1
  have eq i : v i = «w» i
  obtain ⟨j, a, e⟩ := mem i
  have  := hd _ q.property e.1.symm
  subst j
  grind
  rwa [funext eq]
  let target := {m : Multiset «R» // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t μ _ h h
  let enc (p : {p // «P» p}) : target
  use code p.val
  simpa [code, volume] using hv _ p.property
  apply (Nat.card_le_card_of_injective enc names p q e Subtype.ext
    <| Finset.Subset.antisymm W sub p q G congrArg Subtype.val e
      <| sub q p <| congrArg Subtype.val e.symm).trans
  simpa only [«R», Nat.card_prod, Nat.card_fin] using
    Multiset.card_of_cardBound (α := «R») t  μ _ h h
end Capsule

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

variable {I α : Type*} [Fintype I]
export Multiset (contents)

theorem mem_contents (v : I → Option α) a : a ∈ contents v ↔ E i v i = some a := by
  simp  [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  cases v i <;> simp [eq_comm]

theorem contents_equiv {I' } [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := e.sum_comp ν i v i |>.elim ..

theorem total_contents {A } [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f F contents v = S i V v i elim 0 f := by
  rw [contents, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases v i <;> simp [Jobs.total_apply]

theorem prod_contents {A } [CommMonoid A] (f : α → A) (v : I → Option α) :
    (contents v |>.map f).prod = ∏ i, V v i elim 1 f := total_contents (A := Additive A) ..

variable [LinearOrder I] [LinearOrder F Option α]
section
variable {v «w»: I → Option α} (hv: Monotone v) (hw : Monotone «w») (he : contents v = contents «w»)
include hv hw he
theorem contents_inj_aux i : «w» i ≤ v i := by
  have auxLemma {v «w» : I → Option α} (he : contents v = contents «w»)
    {A } [AddCommGroup A] (f : Option α → A) : S i f F v i = S i f F «w» i
  let g x := f F some x - f none
  have h («u» : I → Option α) : S i f F «u» i - ∑ _ : I, f none = Jobs.total g F contents «u»
  rw [total_contents, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases «u» i <;> simp [g]
  exact sub_left_inj.mp <| h v |>.trans <| by rw [he, h]
  by_contra! hi
  let f x : ℤ := if v i < x then 1 else 0
  suffices S j f _ < S j f F «w» j by
    rw [auxLemma he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum _ receipt i F Finset.mem_univ _ by simp [f, hi]
  intro j _
  unfold f
  rcases le_total j i with h|h
  simp [not_lt.mpr <| hv h]; split <;> decide
  simp [hi.trans_le <| hw h]; split <;> decide

theorem contents_inj : v = «w» :=
  funext ν i le_antisymm (contents_inj_aux hw hv he.symm i) <| contents_inj_aux hv hw he i
end

theorem exists_contents_eq m : m.card ≤ Fintype.card I → ∃ v : I → Option α, Monotone v
    ∧ contents v = m :=
  by
  intro h
  obtain ⟨v,hv⟩ := Multiset.exists_contents m _ h
  let e := Fintype.orderIsoFinOfCardEq I rfl |>.symm
  use (v ∘ Tuple.sort v) ∘ e.toEquiv, Tuple.monotone_sort v |>.comp e.monotone
  rw [contents_equiv, contents_equiv, hv]
