-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

noncomputable section
namespace Multiset
/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}
/-- Multiset of the non-padding symbols. -/
def contents {I } [Fintype I] (v : I → Option α) : Multiset α := ∑ i,
    (v i).elim 0 fun a => {a}
theorem exists_contents m n (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => use fun _ => none
             simp [contents]
  | cons a m ih =>
    simp at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n <| by omega
      use Fin.cons (some a) v
      simp_all [contents, Fin.sum_univ_succ]

def encoderOfCardBound n {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ Fin n → Option α := by
  choose v hv using fun m : {m // P m} => by
    apply exists_contents m.val n
    grind
  exact ⟨v, fun a b e => by
    apply Subtype.ext
    grind⟩

variable [Finite α]
theorem finite_of_cardBound n {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
theorem card_of_cardBound n {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  apply (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq
  let := Fintype.ofFinite α
  simp
end Multiset

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-- See file header. -/
structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row] [coord_fin : Finite Coord] [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Sparse charges emitted by each row -/
  charge : Row → Coord → ℤ
  /-- Sparse charges emitted by the input -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup
attribute [instance] row_fin coord_fin coord_ne key_fin
variable {s : Scale} (S : Soup s)
def charges (m : Multiset S.Row)  := (m.map S.charge).sum
def exponent (m : Multiset S.Row)  := (m.map S.exp).sum
def weights (m : Multiset S.Row)  := (m.map S.weight).prod
structure Valid (x : s.Input) (m : Multiset S.Row)  where
  size : m.card ≤ S.cap
  lo : -s.D ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

abbrev Config x := {m // S.Valid x m}
instance (x ) : Finite <| S.Config x :=
  Multiset.finite_of_cardBound S.cap fun _ h => h.size
def term (m : Multiset S.Row)  := (2 : ℝ) ^ S.exponent m * S.weights m
def val (x : s.Input)  := ∑ᶠ m : S.Config x, S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ)  :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -i then S.weights m.val else 0

open Classical in
def group (m : Multiset S.Row) (k : S.Key)  := m.filter fun r => S.key r = k

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity (m : Multiset S.Row)  :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

structure SmallA  where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB  := S.cap ≤ s.N * s.B (peak - gap/10)
theorem val_by_pin x :
    S.val x = ∑ i : Fin <| s.D+1, (2 : ℝ) ^ (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite <| S.Config x
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  obtain ⟨i, hi⟩ := (by
    have h := m.property.hi
    have h' := m.property.lo
    use ⟨(- S.exponent m.val).toNat, by omega⟩
    simp ; omega : ∃ i : Fin <| s.D + 1, S.exponent m.val = -i.val)
  rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  simp_all [ite_eq_left, term]
  intro j _ hj
  rw [ite_eq_right <| by omega, Int.cast_zero, mul_zero]
end Soup

namespace Scale
variable (s : Scale)
/-- A weighted pin with one extra selector bit for the constant summand. -/
abbrev Pin := Fin (s.D+1) × Bool
abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor (p : s.pid) (i : Fin s.L) : s.pid := fun j => if j = i then ! p j else p j
theorem neighbor_neighbor p i : s.neighbor (s.neighbor p i) i = p := by
  funext 
  simp_all [neighbor]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables)  := ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
abbrev Wiring := {c  // s.Paired c}
end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host
variable {s : Scale} (F : Host s)
def pinCounts (x : s.Input) (i : s.Pin)  := ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
def val (x : s.Input)  := ∑ i , (2 : ℝ) ^ (-(i.1.val : ℤ)) * F.pinCounts x i

/-- To show `F.val x = 1 + S.val x` (for diagonalization), it suffices to check
integer pin counts. -/
theorem val_eq_one_add (S : Soup s) x
    (h : ∀ i, F.pinCounts x (i, true) + F.pinCounts x (i, false) =
      (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, ← Int.cast_add, h]
  simp_all [Int.cast_add, mul_add, Finset.sum_add_distrib]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
