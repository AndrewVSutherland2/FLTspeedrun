-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Clip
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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
section
variable {«C» : Type*}
/-- A point mass in a charge vector. -/
def postAt : «C» → ℤ → «C» → ℤ := names c z x if x = c then z else 0
theorem postAt_apply {«C» } (a b : «C») z : postAt a z b = if b = a then z else 0 := rfl
@[simp] theorem postAt_zero {«C» } (a : «C») : postAt a 0 = 0 := by
  ext; simp [postAt]

/-- Size of support (for sparse charge vectors). -/
def load (q : «C» → ℤ) := Nat.card {a // q a ≠ 0}
end

namespace Codec
variable {«C» σ}
/--
A sparse charge-vector expression, with fixed arity. `dst` and `amount`
use a per-coordinate, per-bit cost as usual. `I` is a parameter so when
needed we can normalize it (see `Emits.pad`).
-/
structure Emissions (c : Codec «C») «w» «S» «k»
    (charge : σ → «C» → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → «C»
  amount : I → σ → ℤ
  dst_easy : Q i c.Easy «w» «S» «k» <| dst i
  amount_easy : Q i Digits «w» «S» «k» <| amount i
  small : R i x X amount i x natAbs ≤ eK «k»
  spec : Q x charge x = S i postAt G dst i x G amount i x

/-- Can emit sparse charges at cost budget `k`. -/
def Emits (c : Codec «C») («w» : ℕ) («S» : Signals σ) («k» : ℕ) (charge : σ → «C» → ℤ)  :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ «k» ∧
    Nonempty (c.Emissions «w» «S» «k» charge I)
end Codec

namespace Soup
variable {s}
/-- pid and its associated input bit. -/
def inputCodec (s : Scale) : Codec <| s.pid × Bool := Codec.word _ |>.prod Codec.bool

/-- Local description of a Soup. -/
structure FastData (A : Soup s) «w» «k» where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast «w» «k»
  key_fast : key.Fast «w» «k»
  coord_fast : coord.Fast «w» «k»
  key_easy : key.Easy «w» row.src «k» A.key
  threshold_easy : Bit «w» coord.src «k» A.threshold
  weight_easy : Digits «w» row.src «k» A.weight
  exp_small : Q r V A.exp r natAbs ≤ eK «k»
  exp_easy : Digits «w» row.src «k» A.exp
  charge_emits : coord.Emits «w» row.src «k» A.charge
  ext_emits : coord.Emits «w» V inputCodec s src «k» ν p A.extCharge p.1 p.2

variable (A : Soup s)
def Fast («w» «k» : ℕ)  := Nonempty <| A.FastData «w» «k»
def FastA := A.Fast F s.B 1000 <| s.B <| 10^200
def FastB := A.Fast F s.B 30000 <| s.B <| 10^600
end Soup

/--
At all sufficiently large scales, any Soup meeting the phase-A
volume, key-sparsity and local complexity requirements can be
simultaneously approximated (mod 2) at every input by one meeting
the phase-B requirements.
-/
def PhaseB  :=
  E «T» Q s «T» ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ «B» : Soup s, B.SmallB ∧ B.FastB ∧ Q x Near cap 1 4 F A.val x <| B.val x

/-! ## Emission calculus  -/

namespace Codec
variable {σ «C»} {c : Codec «C»} {«S» : Signals σ}
  {«w» «k» q}

namespace Emissions
variable {I} [Fintype I]
theorem emits : c.Emissions «w» «S» «k» q I → Fintype.card I ≤ «k» → c.Emits «w» «S» «k» q :=
  μ r h ⟨I, _, h, .intro r⟩
variable (r : c.Emissions «w» «S» «k» q I)
theorem apply x b :
    q x b = S i if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  simp
  rfl

theorem hit {x a } : q x a ≠ 0 → E i a = r.dst i x := by
  intro ha
  by_contra hn
  apply ha
  exact r.apply .. |>.trans <| Finset.sum_eq_zero μ i _ ite_eq_right <| not_exists.mp hn i

/-- Increasing cost budget. -/
def mono (r : c.Emissions «w» «S» «k» q I) {k'} (h : «k» ≤ k') : c.Emissions «w» «S» k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := r.dst_easy i |>.mono h
  amount_easy i := r.amount_easy i |>.mono h
  small i x := r.small .. |>.trans <| Nat.pow_le_pow_right (by decide) h
  spec := r.spec

/-- Concatenate emissions without changing the per-slot cost. -/
def add {«J» } [Fintype «J»] {q'} (r' : c.Emissions «w» «S» «k» q' «J») :
    c.Emissions «w» «S» «k» (ν x q x + q' x) <| I ⊕ «J» := by
  use Sum.elim r.dst r'.dst, Sum.elim r.amount r'.amount, Sum.rec r.dst_easy r'.dst_easy, Sum.rec
    r.amount_easy r'.amount_easy, Sum.rec r.small r'.small
  intro x
  rw [Fintype.sum_sum_type]
  exact congrArg₂ _ F r.spec x <| r'.spec x
end Emissions

namespace Emits
section
variable (h : c.Emits «w» «S» «k» q)
include h
theorem congr {q'} (he : R x b q x b = q' x b) :
    c.Emits «w» «S» «k» q' := (funext (funext <| he ·)) ▸ h
theorem mono {k'} : «k» ≤ k' → c.Emits «w» «S» k' q := by
  intro hk
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact r.mono hk |>.emits <| hI.trans hk

theorem widen {w'} : «w» ≤ w' → c.Emits w' «S» «k» q := by
  intro hw
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := r.dst_easy i |>.widen hw
    amount_easy i := r.amount_easy i |>.widen hw
  }⟩⟩
end

section
variable [Nonempty «C»] (h : c.Emits «w» «S» «k» q)
include h
/-- Uniform arity (add amount-zero slots if necessary). -/
theorem padLE {n } (hn : «k» ≤ n) :
    Nonempty <| c.Emissions «w» «S» «k» q <| Fin n := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let «J» := Fin <| n - Fintype.card I
  let e : Fin n ≃ I ⊕ «J»
  apply Fintype.equivOfCardEq
  simp [«J», Nat.add_sub_of_le <| hI.trans hn]
  let all := r.add ({
    dst _ _ := Classical.ofNonempty
    amount _ _ := 0
    dst_easy _ := .const _
    amount_easy _ := .const _
    small _ _ := Nat.zero_le _
    spec _ := by simp
  } : c.Emissions «w» «S» «k» G Function.const _ 0 «J»)
  refine .intro ⟨all.dst ∘ e, all.amount ∘ e, ν i all.dst_easy _, ν i all.amount_easy _,
    ν i all.small _, ν x J⟩
  exact add_zero _ |>.symm.trans <| all.spec x |>.trans V e.sum_comp _ symm

theorem pad :
    Nonempty <| c.Emissions «w» «S» «k» q <| Fin «k» := h.padLE le_rfl
end
theorem zero : c.Emits «w» «S» «k» k 0 :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩

theorem add (h: c.Emits «w» «S» «k» q) {q' k'}: c.Emits «w» «S» k' q' →
    c.Emits «w» «S» B «k» k' ν x q x
    + q' x :=
  by
  intro h'
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨«J»,_,hJ,⟨r'⟩⟩ := h'
  apply V V r.mono Res Nat.le_add_right add F r'.mono Res Nat.le_add_left emits
  simpa using Nat.add_le_add hI hJ

/-- Sparse zero/unit postings need no separate representation. -/
theorem single {d z}: c.Easy «w» «S» «k» d → Digits «w» «S» «k» z → (Q x V z x natAbs ≤ eK «k») →
    1 ≤ «k» →
    c.Emits «w» «S» «k» ν x postAt F d x <| z x :=
  fun hd hz hm hk => ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩

theorem finset_sum {I } s {t : I → ℕ} {f : I → σ → «C» → ℤ}
    (h : Local i s c.Emits «w» «S» F t i <| f i) :
    c.Emits «w» «S» (∑ i ∈ s, t i) (∑ i ∈ s, f i ·) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero ..
  | insert a s ha ih =>
    simp  [Finset.sum_insert ha]
    exact X h _ Res Finset.mem_insert_self add <| ih μ _ hi h _ <| Finset.mem_insert_of_mem
      hi

theorem sum {I } [Fintype I] {f : I → σ → «C» → ℤ} (h : Q i c.Emits «w» «S» «k» <| f i) :
    c.Emits «w» «S» M F Fintype.card I «k» (S i f i ·) := by
  simpa using finset_sum Finset.univ μ i _ h i

/-- Emit densely when there are at most `k` destination coordinates. -/
theorem dense [Fintype «C»] (hq : Q b Digits «w» «S» «k» (q · b))
    (hm : R x b X q x b natAbs ≤ eK «k») (hs : Fintype.card «C» ≤ «k») : c.Emits «w» «S» «k» q :=
  ⟨«C»,_,hs,⟨{
    dst b _ := b
    amount b x := q ..
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm ..
    spec x := by
      ext
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩

variable {D} {d : Codec D}
variable (h : c.Emits «w» «S» «k» q)
include h in
/-- Transfer into a larger coordinate type, possibly state-dependently. -/
theorem embed (send : σ → «C» → D) (h_inj : Q x Function.Injective <| send x)
    (h_easy : Q f c.Easy «w» «S» «k» f → d.Easy «w» «S» «k» ν x send x <| f x) q'
    (h_send : R x a q' x G send x a = q x a)
    (h_zero : R x b b ∉ Set.range F send x → q' x b = 0) : d.Emits «w» «S» «k» q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,_,
      r.amount,
      (h_easy _ <| r.dst_easy ·),
      r.amount_easy,
      r.small,
      ν x J⟩
  ext b
  simp  [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range F send x
  obtain ⟨a,rfl⟩ := hb
  simpa  [h_inj x |>.eq_iff, h_send] using r.apply ..
  grind [Finset.sum_eq_zero]

include h in
theorem inl (d : Codec D) :
    c.sum d |>.Emits «w» «S» «k» ν x Sum.elim F q x 0 := by
  apply h.embed _ k Sum.inl_injective
  exact μ _ hf hf.inl
  exact μ _ _ rfl
  simp

/-- Separate charges on disjoint unions. -/
theorem sumElim {q' k' } : c.Emits «w» «S» «k» q → d.Emits «w» «S» k' q' → V c.sum d Emits «w» «S»
    B «k» k' ν x Sum.elim F q x <| q' x :=
  by
  intro h h'
  apply (h.inl d |>.add <| (by
    apply h'.embed _ k Sum.inr_injective
    exact μ _ hf hf.inr
    exact μ _ _ rfl
    simp : c.sum d |>.Emits «w» «S» k' (Sum.elim 0 <| q' ·))).congr
  simp

include h in
/-- Tag a charge vector dynamically. -/
theorem tag {«u» } : d.Easy «w» «S» «k» «u» →
    V d.prod c Emits «w» «S» «k» μ x a if a.1 = «u» x then q x a.2 else 0 :=
  by
  intro hu
  apply h.embed (μ x a («u» x,a)) names _ _ _ congrArg Prod.snd
  exact k hu.prod
  simp
  grind

include h in
/-- Magnitude bound. -/
theorem bound x a : X q x a natAbs ≤ «k» * eK «k» := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply ..]
  exact Int.natAbs_sum_le .. |>.trans <| (Finset.sum_le_sum (g := k eK «k») <| by
    intro
    split <;> simp [r.small]).trans <| by simpa
end Emits
end Codec

section support
variable {«C» D : Type*}
theorem load_eq_sum [Fintype «C»] (q : «C» → ℤ) : load q = S a if q a ≠ 0 then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [load, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Finite «C»]
section
variable (q : «C» → ℤ)
theorem load_le_card : load q ≤ Nat.card «C» :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
theorem load_pos_iff : OVal load q ↔ E a q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  use fun ⟨.intro mk a h,_⟩ => .intro a h, fun mk a h => .intro ⟨a,h⟩ inferInstance
end

theorem load_zero : load (0 : «C» → ℤ) = 0 := by
  let := Fintype.ofFinite «C»
  simp [load_eq_sum]

theorem load_add_le (q q' : «C» → ℤ) : load B q q' ≤ load q + load q' := by
  let := Fintype.ofFinite «C»
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  grind [Pi.add_apply]

theorem load_finset_sum_le s (q : D → «C» → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load F q i := Finset.le_sum_of_subadditive _ load_zero.le
      load_add_le ..

theorem load_postAt_le (a : «C») z : load G postAt a z ≤ 1 := by
  let := Fintype.ofFinite «C»
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a <| Finset.mem_univ _]
  split <;> decide
  intro b _ hb
  simp [postAt, hb]

theorem load_multiset_sum_le (m : Multiset D) (q : D → «C» → ℤ) :
    load V m.map q sum ≤ (m.map (load <| q ·)).sum := by
  simpa
    using Multiset.le_sum_of_subadditive _ load_zero.le load_add_le <| m.map q

theorem load_sum_elim [Finite D] (q : «C» → ℤ) (q' : D → ℤ) :
    load G Sum.elim q q' = load q + load q' := by
  let := Fintype.ofFinite «C»
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
end support

namespace Soup.FastData
variable {s} {A : Soup s} {«w» «k»}
theorem load_charges (d : A.FastData «w» «k») m :
    load F A.charges m ≤ m.card * «k» := by
  apply load_multiset_sum_le .. |>.trans
  simpa using Multiset.sum_map_le_sum_map  (g := k «k»)
    (f := load ∘ A.charge) μ r _ by
      obtain ⟨I,_,hI,⟨r⟩⟩ := d.charge_emits
      choose f hf using fun a : {a // A.charge .. ≠ 0} => r.hit a.property
      apply Nat.card_le_card_of_injective f .. |>.trans
      simpa
      intro a b he
      apply Subtype.ext
      rw [hf a, hf b, he]

theorem sum_bound (m : Multiset A.Row) (f : A.Row → ℤ) {t }
    (h : Q r V f r natAbs ≤ t) : (m.map f).sum.natAbs ≤ m.card * t := by
  apply Multiset.le_sum_of_subadditive _ le_rfl Int.natAbs_add_le _ |>.trans
  simpa using Multiset.sum_map_le_sum_map  (g := k t)
    (f := Int.natAbs ∘ f) μ r _ h r

variable (d : A.FastData «w» «k»)
include d
theorem charges_bound m a :
    X A.charges m a natAbs ≤ m.card * M «k» eK «k» := by
  rw [Soup.charges, Pi.multiset_sum_apply, Multiset.map_map]
  exact sum_bound m _ ν r d.charge_emits.bound ..

theorem exponent_bound m :
    V A.exponent m natAbs ≤ m.card * eK «k» := sum_bound m A.exp d.exp_small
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

variable {σ τ «C»} {«S» : Signals σ}
variable {«w» «k» l m}
namespace Codec.Emits
variable {c : Codec «C»} {q}
section
variable (h : c.Emits «w» «S» «k» q)
include h in
theorem pull (f : τ → σ) : c.Emits «w» F S.pull f «k» (q <| f ·) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := r.dst_easy i |>.pull _
    amount_easy i := r.amount_easy i |>.pull _
    small i t := r.small ..
    spec t := r.spec _
  }⟩⟩

theorem comp {d : Codec τ} {q f } : c.Emits «w» d.src «k» q → d.Easy «w» «S» l f → c.Emits «w» «S»
    B M d.len l «k» (q <| f ·) :=
  by
  rintro ⟨I,_,hI,⟨r⟩⟩ hf
  have hk := Nat.le_add_left «k» <| d.len*l
  exact ⟨I,_,hI.trans hk,⟨{
    dst i s := r.dst ..
    amount i s := r.amount ..
    dst_easy i := r.dst_easy i |>.comp hf
    amount_easy i := r.amount_easy i |>.comp hf
    small i s := r.mono hk |>.small ..
    spec s := r.spec _
  }⟩⟩

/--
Conditional emissions: each branch may use a promise for the
states it applies to.
-/
theorem by_cases {«P» } : Test «w» «S» «k» «P» → (c.Emits «w» F S.pull Subtype.val l fun s :
    {s // «P» s} => q s.val) → (c.Emits «w» F S.pull Subtype.val m fun s:
        {s // ¬ «P» s} => q s.val) →
    c.Emits «w» «S» u B B «k» l  m q :=
  by
  intro h yes no
  cases isEmpty_or_nonempty «C»
  exact zero.congr k isEmptyElim
  obtain ⟨y⟩ := yes.padLE (n := l+m) <| by omega
  obtain ⟨n⟩ := no.padLE (n := l+m) <| by omega
  refine ⟨_,_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : «P» s then y.dst i ⟨s,a⟩ else n.dst i mk s a
    amount i s := if a : «P» s then y.amount i ⟨s,a⟩ else n.amount i mk s a
    dst_easy i := .by_cases h
      (y.dst_easy i |>.congr ν s by rw [dite_eq_left s.property])
      <| n.dst_easy i |>.congr ν s by rw [dite_eq_right s.property]
    amount_easy i := .by_cases h
      (y.amount_easy i |>.congr ν s by rw [dite_eq_left s.property])
      <| n.amount_easy i |>.congr ν s by rw [dite_eq_right s.property]
    small i s := J
    spec s := J
  }⟩⟩
  split
  exact (y.mono (k' := u B B «k» l  m ) <| by omega).small ..
  exact (n.mono (k' := u B B «k» l  m ) <| by omega).small ..
  by_cases a : «P» s
  simpa only [a, reduceDIte] using y.spec mk s a
  simpa only [a, reduceDIte] using n.spec mk s a

theorem ite {«P» } [DecidablePred «P»] (h : Test «w» «S» «k» «P»)
    {q' } : c.Emits «w» «S» l q → c.Emits «w» «S» m q' → c.Emits «w» «S»
        u B B «k» l  m ν s if «P» s then q s else q' s :=
  μ g i by_cases h
    (g.pull Subtype.val |>.congr μ s _ by rw [ite_eq_left s.property])
    <| i.pull Subtype.val |>.congr μ s _ by rw [ite_eq_right s.property]

include h in
theorem neg : c.Emits «w» «S» M B «k» 2 B «k» 3 (-q ·) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk: «k» ≤ B «k» 2*B «k» 3:= Nat.le_add_right .. |>.trans <| Nat.le_mul_of_pos_right _
      <| by omega
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount ..
    dst_easy i := r.mono hk |>.dst_easy i
    amount_easy i := r.amount_easy i |>.neg «k» <| r.small i
    small i s := by simp; exact r.mono hk |>.small ..
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩

include h in
theorem bound_two s a : X q s a natAbs ≤ eK  B «k» «k» := by
  rw [pow_add]
  exact h.bound .. |>.trans <| Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

def evalCost n «k» l := «k» * M B B «k» «k»  2 B B M n B B l «k»  2 «k» 3

include h in
/-- Checking a single destination (addressable in the state). -/
theorem eval {d } : c.Easy «w» «S» l d → Digits «w» «S»
    W evalCost c.len «k» l ν s q s <| d s :=
  by
  intro hd
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine Digits.sum _ (μ i _ Digits.ite w hd.eq r.dst_easy i F r.amount_easy i <| Digits.const
      («k»:=0) 0)
    B «k» «k» J |>.mono J
  intro s; exact r.apply .. ▸ hb ..
  apply Nat.mul_le_mul_right
  simpa
end

def zeroCost n «k» := «k» * u M B B «k» «k»  2 B W evalCost n «k» «k» 2

/-- Testing all destinations; no dependence on coordinate alphabet size
except code length. -/
theorem test_zero : c.Emits «w» «S» «k» q → Test «w» «S» G zeroCost c.len «k» (q · = 0) := by
  rintro ⟨I,_,hI,⟨r⟩⟩
  have h := r.emits hI
  apply ((Test.all ν i V h.eval F r.dst_easy i eq
    (.const («k»:=0) 0) _ (k h.bound_two ..) k Nat.zero_le _).mono
    <| Nat.mul_le_mul_right _ <| by simpa).congr
  simp [funext_iff]
  intro
  refine ⟨μ g c J, μ g _ g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn <| g i
end Codec.Emits

/-! ### Case splits on tagged codecs  -/

variable {α β} {c : Codec «C»} {a : Codec α} {b : Codec β}
/-- Promised case of a present option. -/
theorem get_present :
    a.Easy «w» F a.option.src.pull Subtype.val 0
      fun s : {x  // x.isSome} => s.val.get s.property :=
  Codec.Easy.id _ |>.pull Subtype.val |>.get _

theorem isSome_test (a : Codec α) :
    Test «w» a.option.src 0 ν x x.isSome := Codec.Easy.id _ |>.isSome.test
variable {f }
theorem Digits.optionElim (h : Digits «w» a.src «k» f) d :
    Digits «w» a.option.src u «k» ν x x.elim d f := by
  apply Digits.by_cases (l:=«k») (m:=0) F isSome_test a J J |>.mono
  simp
  apply (h.comp get_present |>.mono <| by simp).congr
  rintro ⟨(_|x),h⟩ <;> simp at h; rfl
  apply Digits.const d |>.congr
  rintro ⟨(_|x),h⟩ <;> simp at h; rfl

theorem Codec.Emits.optionElim : c.Emits «w» a.src «k» f → c.Emits «w» a.option.src
    u «k» ν x x.elim 0 f :=
  by
  intro h
  apply by_cases (l:=«k») (m:=0) F isSome_test a .. |>.mono
  simp
  apply (h.comp get_present |>.mono <| by simp).congr
  rintro ⟨(_|x),h⟩ _ <;> simp at h; rfl
  apply zero.congr
  rintro ⟨(_|x),h⟩ _ <;> simp at h; rfl

theorem Codec.Easy.optionMap (h : b.Easy «w» a.src «k» f) :
    b.option.Easy «w» a.option.src u «k» <| Option.map f := by
  apply by_cases (l:=«k») (m:=0) F isSome_test a J J |>.mono
  simp
  apply (h.some.comp get_present |>.mono <| by simp).congr
  rintro ⟨(_|x),h⟩ <;> simp at h; rfl
  apply const none |>.congr
  rintro ⟨(_|x),h⟩ <;> simp at h; rfl

theorem Bit.sumElim {g } (h : Bit «w» a.src «k» f) (i : Bit «w» b.src l g) :
    Bit «w» V a.sum b src u B «k» l <| Sum.elim f g := by
  have t := Codec.Easy.id («w»:=«w») («k»:=0) <| a.sum b
  apply by_cases (l:=«k») (m:=l) t.isLeft.test .. |>.mono
  simp
  apply ((h.comp <| t.pull Subtype.val |>.getLeft ν s s.property).mono <| by simp).congr
  rintro ⟨(x|y),h⟩ <;> simp at h; rfl
  have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight
  grind
  apply ((i.comp <| t.pull Subtype.val |>.getRight hr).mono <| by simp).congr
  rintro ⟨(x|y),h⟩ <;> simp at h; rfl
