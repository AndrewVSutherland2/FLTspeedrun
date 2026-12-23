-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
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

variable {α}
/-- Multiset of the non-padding symbols. -/
def contents {I } [Fintype I] (v : I → Option α) : Multiset α := S i V v i elim 0 ({·})
theorem exists_contents m n : m.card ≤ n → ∃ v : Fin n → Option α, contents v = m := by
  intro h
  induction m using Multiset.induction_on generalizing n with
  | empty => use Function.const _ none
             simp [contents]
  | cons a m ih =>
    simp at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n <| by omega
      use Fin.cons F some a v
      simp_all [contents, Fin.sum_univ_succ]

def encoderOfCardBound n {«P» : Multiset α → Prop} (h : Q m «P» m → m.card ≤ n) :
    {m // «P» m} ↪ Fin n → Option α := by
  choose v hv using fun m : {m // «P» m} => by
    apply exists_contents m.val n
    grind
  exact mk v by
    intro a b e
    apply Subtype.ext
    grind

variable [Finite α]
variable (n) {«P» : Multiset α → Prop} (h : Q m «P» m → m.card ≤ n)
include h
theorem finite_of_cardBound :
    Finite {m // «P» m} := Finite.of_injective _ X encoderOfCardBound n h injective
theorem card_of_cardBound :
    Nat.card {m // «P» m} ≤ u F Nat.card α^n := by
  apply Nat.card_le_card_of_injective _ X encoderOfCardBound n h injective |>.trans_eq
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
  weight_bound : Q r |weight r| ≤ 1
  «cap» : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup
attribute [instance] row_fin coord_fin coord_ne key_fin
variable {s} («S» : Soup s)
section
variable (m : Multiset S.Row)
def charges := m.map S.charge |>.sum
def exponent := m.map S.exp |>.sum
def weights := m.map S.weight |>.prod
structure Valid (x : s.Input) (m : Multiset S.Row)  where
  size : m.card ≤ S.cap
  lo : -s.D ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : Q c S.charges m c + S p S.extCharge p F x p c ≤ V S.threshold c toNat

abbrev Config x := {m // S.Valid x m}
instance (x ) : Finite <| S.Config x :=
  Multiset.finite_of_cardBound S.cap μ _ h h.size
def term := T 2 ℝ ^ S.exponent m * S.weights m
end
section
variable (x : s.Input)
def val := ∑ᶠ m : S.Config x, S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (i : ℕ)  :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -i then S.weights m.val else 0
end

section
variable (m : Multiset S.Row)
open Classical in
def group («k» : S.Key)  := m.filter (S.key · = «k»)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
def sparsity :=
  ∑ᶠ «k», ((if S.group m «k» = 0 then 0 else 1) +
    Nat.card {c // S.charges G S.group m «k» c ≠ 0})
end

structure SmallA  where
  «cap» : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : R x m S.Valid x m → S.sparsity m ≤ s.N * s.B C peak gap
  group : R x m S.Valid x m → Q «k» X S.group m «k» card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
def SmallB  := S.cap ≤ s.N * s.B C peak cap gap 10
theorem val_by_pin x :
    S.val x = ∑ i : Fin <| u s.D, T 2 ℝ ^ (- T i.val ℤ) * S.pinCounts x i.val := by
  let := Fintype.ofFinite <| S.Config x
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  obtain ⟨i, hi⟩ := (by
    have h := m.property.hi
    have h' := m.property.lo
    use ⟨- S.exponent m.val |>.toNat, by omega⟩
    simp ; omega : ∃ i : Fin <| u s.D, S.exponent m.val = -i.val)
  rw [Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  simp_all [ite_eq_left, term]
  intro j _ hj
  rw [ite_eq_right <| by omega, Int.cast_zero, mul_zero]
end Soup

namespace Scale
variable (s : Scale)
/-- A weighted pin with one extra selector bit for the constant summand. -/
abbrev Pin := Fin u s.D × Bool
abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
def neighbor : s.pid → Fin s.L → s.pid := names p i j if j = i then ! p j else p j
theorem neighbor_neighbor p i : s.neighbor G s.neighbor p i i = p := by
  funext
  simp_all [neighbor]

/-- Each cable is shared by its two processors in reverse order. -/
def Paired (c : s.pid → s.Cables)  := ∀ p i j, c p i j = c G s.neighbor p i i j.rev
abbrev Wiring := {c  // s.Paired c}
end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host
variable {s} («F» : Host s)
section
variable (x : s.Input)
def pinCounts (i : s.Pin)  := ∑ᶠ c : s.Wiring, ∏ p, «F» p F x p i F c.val p
def val := S i T 2 ℝ ^ (- T i.1.val ℤ) * F.pinCounts x i
end

/-- To show `F.val x = 1 + S.val x` (for diagonalization), it suffices to check
integer pin counts. -/
theorem val_eq_one_add («S» : Soup s) x
    (h : Q i F.pinCounts x (i, true) + F.pinCounts x (i, false) =
      (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_add, ← Int.cast_add, h]
  simp_all [Int.cast_add, mul_add, Finset.sum_add_distrib]
