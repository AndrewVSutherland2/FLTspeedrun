module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Local rules and open partition functions

A rule per vertex and port matching by the map specify a summation.
Each vertex chooses one of finitely many states, which determines
its weight in the product, as well as its messages. Across each edge
the two message pairs must match, in opposite order.

An open map has certain designated stubs called legs. Its partition
function depends on the messages there. On stubs not designated, the
message must match itself.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Single-vertex rule. -/
structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

/-- States encodable in `w` bits, payloads of at most `w` bits in each
direction, weights in {-1,0,1}. -/
structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1

theorem LocalRule.Small.mono {r : LocalRule} {w w' : ℕ}
    (h : r.Small w) (hw : w ≤ w') : r.Small w' :=
  let hle := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  ⟨h.card.trans hle,
   fun s p => (h.fst s p).trans_le hle, fun s p => (h.snd s p).trans_le hle, h.wt⟩

variable {V I : Type}

def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2

theorem LocalRule.card_states [Finite V] {r : V → LocalRule} {w : ℕ} (hr : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card (α := V),
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun v _ => (hr v).card

theorem LocalRule.abs_prod_wt [Fintype V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) : |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun v _ => (hr v).wt _)

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i

open Classical in
/-- Open partition function on a finite map with designated legs. -/
def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0

open Classical in
theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x =
      ∑ s : ∀ v, (r v).state,
        if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v)
        else 0 := by simp only [partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

theorem abs_partition_le [Finite V] {w : ℕ} (hr : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  calc
    _ ≤ ∑ _s : ∀ v, (r v).state, (1:ℤ) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => ?_)
      split
      · exact LocalRule.abs_prod_wt hr s
      · simp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_eq_nat_card]
      exact_mod_cast LocalRule.card_states hr

end Map

/-!
## Patch rule

Every bounded-size patch with an arbitrary order on its designated legs
can be replaced by a short signed sum of disk patches of size linear
in the number of legs, with dyadic factors.

Ordinarily the replacement respects a narrow width cap; exceptionally,
at the edges of the exponent window, greater widths are permitted.
Unlike `CrossingRule`, `PatchRule` asks for exact equality. This is
convenient when composing many replacements.

This is a modular variant of the patch theorem in OpenAI,
*Exponential approximate stabilizer rank and Pauli tests for product
states*.
-/

namespace Patch

/-- Replacement summand with `s` legs. -/
structure Piece (s : ℕ) where
  V : Type
  [finite : Finite V]
  size : Nat.card V ≤ 3*s
  G : Map V
  rule : V → LocalRule
  leg : Fin s → Dart V
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ

attribute [instance] Piece.finite

namespace Piece

variable {s : ℕ}

/-- Integer-valued partition function, without the factor of `2^e`. -/
def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ := t.G.partition t.rule t.leg

structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : t.V) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)

end Piece

/-- All patches of size ≤ K and width w expand within given budgets. -/
def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w) {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V) (_ : Function.Injective leg) (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

end Patch

def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

/-- Assembly node supplying the patch rule from the crossing rule. -/
def CrossingImpliesPatch : Prop := CrossingRule → PatchRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
