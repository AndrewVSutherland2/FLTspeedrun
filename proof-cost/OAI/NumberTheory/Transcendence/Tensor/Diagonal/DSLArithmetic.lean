module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.NatAbs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ := Set.range (fun i : Fin n => fun s => (x s).testBit i)

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop := Makes w S k (lowBits n x)

namespace Low

variable {x y : σ → ℤ}

theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x := Makes.mono h hk

theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) : Low w T (l+k) n x :=
  Makes.trans g h

theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y := (funext he : x = y) ▸ h

theorem empty : Low w S k 0 x := Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)

theorem input (hx : lowBits n x ⊆ S) : Low w S k n x := Makes.stop (hx.trans Set.subset_union_left)

theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)

theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) : Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩

theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) : Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)

theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩

theorem bodd (h : Low w S k (n+1) x) : Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)

theorem div2 (h : Low w S k (n+1) x) : Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩

theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  apply after _ (Makes.union h ha)
  refine (of_bit (n:=n) (k:=1) ?_).mono (Nat.mul_one n).le
  intro i hi
  exact ((Bit.input (k:=0) (.inr (Set.mem_singleton a))).map₂
    (.input (k:=0) (.inl ⟨⟨i,hi⟩,rfl⟩)) (fun b t => if b then t else Int.testBit 0 i)).congr
      (fun s => (apply_ite_left Int.testBit (a s = true) (x s) 0 i).symm)

private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c

private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  -- Only the low bits enter the truth table. The high bits pass through linearly.
  have table (a b t : Bool) :
      Int.bit (parity a b t) (carry a b t).toNat =
      Int.bit a 0 + Int.bit b 0 + t.toNat := by
    cases a <;> cases b <;> cases t <;> decide
  have shift (a : Bool) (x y : ℤ) : Int.bit a (x + y) = Int.bit a y + 2*x := by
    rw [Int.bit_val, Int.bit_val, mul_add]
    exact add_rotate _ _ _
  have split (x : ℤ) : x = Int.bit x.bodd 0 + 2*x.div2 := by
    rw [← shift, add_zero, Int.bit_decomp]
  conv => rhs; rw [split u, split v]
  rw [shift, table, mul_add]
  rw [add_right_comm, add_add_add_comm (Int.bit u.bodd 0) (2*u.div2)]

theorem add_carry (h : Low w S k n x) (g : Low w S l n y) {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x := input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y := input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by lia)

theorem add (h : Low w S k n x) (g : Low w S l n y) : Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)

theorem lnot (h : Low w S k n x) : Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (Nat.mul_one n).le

theorem sub (h : Low w S k n x) (g : Low w S l n y) : Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> lia)).mono (by lia)

private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]

theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    have short : Low w T 0 n x :=
      input (by rintro _ ⟨i,rfl⟩; exact .inl ⟨i.castSucc,rfl⟩)
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih short g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        lia)

theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm _ k]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm _ k]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

end Low

/-! ### Signed arithmetic -/

namespace Digits

variable {x y : σ → ℤ}

theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x := .of_bit (fun i _ => h i)

theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  refine (h (n+1) (Nat.lt_succ_self _)).congr fun s => ?_
  have h₀ : n < i := (Nat.le_succ (n+1)).trans (Nat.le_of_not_gt hi)
  rw [testBit_hi (hx s) (Nat.lt_succ_self n), testBit_hi (hx s) h₀]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x :=
  of_small (fun _ => h.bit) hx

theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ) (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd

theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ) (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd

theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ) (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd

theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)

theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ, mul_two]))
  refine ((h.sub g _ bd) (n+2)).test.congr fun s => ?_
  rw [testBit_hi (bd s) (Nat.lt_succ_self _)]
  simp [sub_neg]

theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)

theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd

theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (2:ℕ) k]
  apply of_low (n:=0) (.prod t (fun i hi => (h i hi).low _))
  intro s
  change Int.natAbsHom (∏ i ∈ t, z i s) ≤ 1
  rw [map_prod]
  exact Finset.prod_le_one (fun i hi => bd i hi s)

end Digits

namespace Codec

@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩

theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h

end Codec

theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  have sx : (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
  simpa using sx.eq (y:=fun s => ⟨y s,hy s⟩) (Codec.easy_signed_iff.mpr g)

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop := Digits w S k (fun s => x s)

namespace NDigits

variable {x y : σ → ℕ}

theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h

theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i

theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk

theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _

theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ) (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simpa [NDigits] using h.cast.add g.cast n
    (fun s => by rw [← Int.natCast_add]; exact bd s)

theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ) (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simpa [NDigits] using h.cast.mul g.cast n
    (fun s => by rw [← Int.natCast_mul]; exact bd s)

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)

theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)

theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)

end NDigits

/-! ### Unsigned words -/

namespace Codec

@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) := len_fin _

theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)

theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h

end Codec

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) : (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  by_cases hi : i < n
  · simpa [Nat.testBit_ofBits, hi] using h ⟨i,hi⟩
  · simpa [Nat.testBit_ofBits, hi] using (Bit.const false : Bit w S k _)

namespace Codec

theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) : u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by
     rintro ⟨x,rfl⟩
     exact (Nat.ofBits_testBit ..).trans_lt ((Nat.mod_le ..).trans_lt x.isLt),
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩

theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by
    rw [len_fin]
    exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (by decide))
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)

theorem fast_tiny (α : Type) [Finite α] : (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _

/-! ### Signed words -/

theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · exact Or.inl ((Nat.ofBits_testBit ..).trans_le ((Nat.mod_le ..).trans ha))
    · right
      simp only [signed, Int.testBit, Bool.not_not, Nat.ofBits_testBit]
      exact (Nat.mod_le ..).trans_lt (show a < 2^n from ha)
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]

theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by
    rw [len_signed]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide)) (by decide : 2 ≤ 37)
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by lia)

/-! ### Packing and ordering -/

variable (c : Codec α)

def pos : c.idx ≃ Fin c.len := Finite.equivFin _

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h := congrArg (fun z : Fin (2^c.len) => z.val.testBit (c.pos i)) e
    simpa [testBit_ofBits_fin] using h

def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m := c.encNat.trans (Fin.castLEEmb hm)

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

variable {c} {x y : σ → α}

theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  change NDigits w S k (fun s => Nat.ofBits (fun i => c.val (x s) (c.pos.symm i))) ↔ _
  rw [NDigits.ofBits_iff]
  exact ⟨fun h i => by simpa using h (c.pos i), fun h i => h (c.pos.symm i)⟩

theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h

theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff

theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)

theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
