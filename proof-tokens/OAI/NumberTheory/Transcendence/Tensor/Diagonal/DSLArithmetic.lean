-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ := Set.range fun i : Fin n => fun s => (x s).testBit i

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ)  := Makes w S k <| lowBits n x

namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x := Makes.mono h hk
theorem after (h : Low w S k n x) {T } (g : Makes w T l S) : Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y := funext he ▸ h
theorem empty : Low w S k 0 x := by
  apply Makes.stop
  rintro _ ⟨i,_⟩; exact i.elim0
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x := Makes.stop <| hx.trans Set.subset_union_left
theorem const a : Low w S k n fun _ => a :=
  by
  apply Makes.stop
  rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩
theorem bit (h : Low w S k n x) {i } (hi : i < n) : Bit w S k fun s => (x s).testBit i :=
  Makes.bit h ⟨.mk i hi,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k fun s => (x s).testBit i) : Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range fun i : Fin n => h i i.isLt

theorem cons {a } (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) fun s => Int.bit (a s) <| x s := by
  apply Makes.sub <| Makes.union ha h
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  left; exact Set.mem_singleton_iff.mpr <| funext fun s => Int.testBit_bit_zero ..
  right; use ⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext fun s => (Int.testBit_bit_succ ..).symm

theorem bodd (h : Low w S k (n+1) x) : Bit w S k fun s => (x s).bodd :=
  by
  apply (h.bit <| Nat.zero_lt_succ _).congr
  intro s
  simpa  [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2

theorem div2 (h : Low w S k (n+1) x) : Low w S k n fun s => (x s).div2 := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  use i.succ, funext fun s => by
    simpa  [Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2

theorem mask {a } (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n fun s => if a s then x s else 0 := by
  apply after _ <| Makes.union h ha
  apply (of_bit  (k:=1) ..).mono
  omega
  intro i hi
  apply ((Bit.input  <| .inr <| Set.mem_singleton a).map₂
    (.input (k:=0) <| .inl ⟨.mk i hi,rfl⟩) fun b t => if b then t else Int.testBit 0 i).congr
  intro s; cases a s <;> rfl

def carry (a b c : Bool)  := a && b || (a || b) && c
def parity (a b c : Bool)  := xor (xor a b) c
theorem ripple u v c :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega

theorem add_carry (h : Low w S k n x) (g : Low w S l n y) {a } (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n fun s => x s + y s + (a s).toNat := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 .. := input <| Set.subset_union_left.trans Set.subset_union_left
    have g' : Low w T 0 .. := input <| Set.subset_union_right.trans Set.subset_union_left
    have ha' : Bit w T 0 a := .input <| .inr <| Set.mem_singleton _
    apply after _ <| (Makes.union h g).union ha
    apply ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      <| ih h'.div2 g'.div2 <| h'.bodd.map₃ g'.bodd ha' carry).congr
        fun _ => ripple ..).mono
    omega

theorem add (h : Low w S k n x) (g : Low w S l n y) : Low w S (k+l+2*n) n fun s => x s + y s := by
  simpa using h.add_carry g <| .const (k:=0) false

theorem lnot (h : Low w S k n x) : Low w S (k+n) n fun s => (x s).lnot := by
  apply after _ h
  apply (of_bit fun _ hi => ((input Set.Subset.rfl : Low w _ 0 ..).bit hi).not.congr
    fun _ => (Int.testBit_lnot ..).symm).mono
  omega

theorem sub (h : Low w S k n x) (g : Low w S l n y) : Low w S (k+l+3*n) n fun s => x s - y s :=
  by
  apply ((h.add_carry g.lnot <| .const (k:=0) true).congr
    <| by intro s; cases y s <;> simp [Int.lnot] <;> omega).mono
  omega

theorem partial_mul u v :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm ..]
  simp [Int.bit_val, add_comm]

theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n fun s => x s * y s := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have g' : Low w T 0 .. := input Set.subset_union_right
    apply after _ <| Makes.union h g
    apply (((cons (.const (k:=0) false) <| ih (input <| by
      rintro _ ⟨i,rfl⟩; exact .inl ⟨i.castSucc,rfl⟩ : Low w T 0 ..) g'.div2).add
      <| (input Set.subset_union_left : Low w T 0 ..).mask g'.bodd).congr fun _ => partial_mul
        ..).mono
    rw [Nat.mul_succ .., Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
    omega

theorem sum t {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n <| z i) :
    Low w S (t.card * (k + 2*n)) n fun s => ∑ i ∈ t, z i s := by
  induction t using Finset.induction_on with
  | empty => exact const 0
  | insert i t hi ih =>
    simp  [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    apply ((h i <| by simp).add <| ih fun j hj => by
      apply h j
      simp [hj]).mono
    omega

theorem prod t {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n <| z i) :
    Low w S (t.card * (k + 3*n*n)) n fun s => ∏ i ∈ t, z i s := by
  induction t using Finset.induction_on with
  | empty => exact const 1
  | insert i t hi ih =>
    simp  [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    apply ((h i <| by simp).mul <| ih fun j hj => by
      apply h j
      simp [hj]).mono
    omega
end Low

/-! ### Signed arithmetic -/

namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) n : Low w S (n*k) n x := .of_bit fun i _ => h i
theorem of_small (h : ∀ i < n+2, Bit w S k fun s => (x s).testBit i)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  exact h i hi
  apply (h (n+1) <| by omega).congr
  intro s
  rw [testBit_hi (hx s) <| by omega, testBit_hi (hx s) <| by omega]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) n (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) fun s => x s + y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 2]
  exact of_low ((h.low _).add <| g.low _) bd

theorem sub (h : Digits w S k x) (g : Digits w S l y) n (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) fun s => x s - y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 3]
  exact of_low ((h.low _).sub <| g.low _) bd

theorem mul (h : Digits w S k x) (g : Digits w S l y) n (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) fun s => x s * y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ <| 3*(n+2)]
  exact of_low ((h.low _).mul <| g.low _) bd

theorem neg (h : Digits w S k x) n (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) fun s => -x s := by
  simpa using (const (k:=0) 0).sub h n fun s => by simpa using bd s

theorem lt (h : Digits w S k x) (g : Digits w S l y) n
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) fun s => x s < y s := by
  have bd s : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans <| (Nat.add_le_add (hx s) <| hy s).trans <| by omega
  apply (h.sub g _ bd <| n+2).test.congr
  intro s
  rw [testBit_hi (bd s) <| by omega]
  simp 

theorem le (h : Digits w S k x) (g : Digits w S l y) n
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) fun s => x s ≤ y s := Nat.add_comm k l ▸ (g.lt h n hy hx).not.congr
      fun _ => not_lt

theorem sum t {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k <| z i) n
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) fun s => ∑ i ∈ t, z i s := by
  rw [Nat.mul_add .., Nat.mul_comm _ 2]
  exact of_low (.sum t fun i hi => (h i hi).low _) bd

theorem prod_sign t {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k <| z i)
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) fun s => ∏ i ∈ t, z i s := by
  apply of_low (n:=0) <| .prod t fun i hi => (h i hi).low _
  intro s
  change Int.natAbsHom _ ≤ 1
  simp
  exact Finset.prod_le_one fun i hi => bd i hi s
end Digits

namespace Codec
@[simp] theorem len_signed n : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

theorem easy_signed_iff {x } :
    (signed n).Easy w S k x ↔ Digits w S k fun s => (x s).val :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) fun s => (x s).property,
   fun h i => h i.val⟩

theorem Easy.signed_val {x } (h : (signed n).Easy w S k x) :
    Digits w S k fun s => (x s).val := easy_signed_iff.mp h
end Codec

theorem Digits.eq {x y } (h : Digits w S k x) (g : Digits w S l y) n
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) fun s => x s = y s := by
  simpa using (Codec.easy_signed_iff.mpr h : (Codec.signed n).Easy w S k fun s => ⟨_,hx s⟩).eq
    (y:=fun s => ⟨_,hy s⟩) <| Codec.easy_signed_iff.mpr g

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ)  := Digits w S k fun s => x s

namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k fun s => x s := h
theorem testBit (h : NDigits w S k x) i : Bit w S k fun s => (x s).testBit i := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem const a : NDigits w S k fun _ => a := Digits.const _
theorem add (h : NDigits w S k x) (g : NDigits w S l y) n (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) fun s => x s + y s := by
  simpa [NDigits] using h.cast.add g.cast n <| by grind

theorem mul (h : NDigits w S k x) (g : NDigits w S l y) n (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) fun s => x s * y s := by
  simpa [NDigits] using h.cast.mul g.cast n <| by grind

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) n
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) fun s => x s < y s := by
  simpa using h.cast.lt g.cast n (by simpa) <| by simpa

theorem le (h : NDigits w S k x) (g : NDigits w S l y) n
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) fun s => x s ≤ y s := by
  simpa using h.cast.le g.cast n (by simpa) <| by simpa

theorem eq (h : NDigits w S k x) (g : NDigits w S l y) n
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) fun s => x s = y s := by
  simpa using h.cast.eq g.cast n (by simpa) <| by simpa
end NDigits

/-! ### Unsigned words -/

namespace Codec
@[simp] theorem len_fin m : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny α [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) := len_fin _
theorem easy_fin_iff {x } :
    (fin m).Easy w S k x ↔ NDigits w S k fun s => (x s).val := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i _ with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr fun s => (finBit_hi _ hi).symm

theorem Easy.fin_val {x } (h : (fin m).Easy w S k x) :
    NDigits w S k fun s => (x s).val := easy_fin_iff.mp h
end Codec

theorem testBit_ofBits_fin u (i : Fin n) : (Nat.ofBits u).testBit i = u i := by
  simp 

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits <| a s) ↔
    ∀ i, Bit w S k (a · i) := by
  use fun h i => (h.testBit i.val).congr fun _ => testBit_ofBits_fin ..
  intro h i
  change Bit w S k fun s => (Nat.ofBits _).testBit i
  by_cases hi : i < n
  simpa [hi] using h _
  simpa [Nat.testBit_ofBits, hi] using Bit.const false

namespace Codec
theorem range_fin (u : Fin _ → Bool) : u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  by
  constructor
  rintro ⟨x,rfl⟩
  exact (Nat.ofBits_testBit ..).trans_lt <| (Nat.mod_le ..).trans_lt x.isLt
  exact fun h => ⟨.mk _ h,funext <| testBit_ofBits_fin u⟩

theorem fast_fin m : (fin m).Fast w <| (Nat.clog 2 m + 3)*3 := by
  constructor
  simp; omega
  exact ((NDigits.ofBits_iff.mpr .coord).lt (.const (k:=0) m) _
  (fun u => (Nat.ofBits_lt_two_pow u).le)
  fun _ => Nat.le_pow_clog (by decide) m).congr fun u => (range_fin u).symm

theorem fast_tiny α [Finite α] : (tiny α).Fast w <| (Nat.clog 2 (Nat.card α) + 3)*3 :=
  (fast_fin _).equiv _

/-! ### Signed words -/

theorem range_signed (u : Fin _ → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => ! u i) < 2^n := by
  constructor
  rintro ⟨⟨(a|a),ha⟩,rfl⟩
  exact Or.inl <| (Nat.ofBits_testBit ..).trans_le <| (Nat.mod_le ..).trans ha
  right
  simp  [signed, Int.testBit, Bool.not_not, Nat.ofBits_testBit]
  exact (Nat.mod_le ..).trans_lt <| ha
  rintro (hu|hu)
  use ⟨Nat.ofBits u,hu⟩, funext <| testBit_ofBits_fin u
  use ⟨.negSucc _,hu⟩, funext ?_
  intro (i : Fin _)
  change (!(Nat.ofBits _).testBit i) = u i
  simp

theorem fast_signed n : (signed n).Fast w <| 7*n+37 := by
  constructor
  simp; omega
  have h : 2^n ≤ 2^(n+2)
  apply Nat.pow_le_pow_right
  decide
  omega
  apply ((((NDigits.ofBits_iff.mpr .coord : NDigits w _ 0 Nat.ofBits).le (.const (k:=0) _) _
  (fun _ => (Nat.ofBits_lt_two_pow _).le) fun _ => h).or <| (NDigits.ofBits_iff.mpr fun i =>
    (Bit.coord  i).not : NDigits w _ 1 _).lt (.const (k:=0) _) _
  (fun _ => (Nat.ofBits_lt_two_pow _).le) fun _ => h).congr fun u => (range_signed u).symm).mono
  omega

/-! ### Packing and ordering -/

variable (c : Codec α)
def pos : c.idx ≃ Fin c.len := Finite.equivFin _
def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits fun i => c.val a <| c.pos.symm i, Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    simpa  using congrArg (fun z  => z.val.testBit <| c.pos i) e

def embedFin (hm : 2^c.len ≤ m)  := c.encNat.trans <| Fin.castLEEmb hm
abbrev order  := LinearOrder.lift' c.encNat c.encNat.injective

variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin _).Easy w S k (fun s => c.encNat <| x s) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  change NDigits w S k (fun s => Nat.ofBits _) ↔ _
  rw [NDigits.ofBits_iff]
  constructor
  intro h i
  simpa using h <| c.pos i
  exact fun h i => h _

theorem Easy.encNat (h : c.Easy w S k x) :
    (fin _).Easy w S k fun s => c.encNat <| x s := easy_encNat_iff.mpr h
theorem easy_embedFin_iff hm :
    (fin m).Easy w S k (fun s => c.embedFin hm <| x s) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact easy_fin_iff (x:=fun s => c.encNat _).symm.trans easy_encNat_iff

theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) fun s => c.order.lt (x s) <| y s :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) fun _ => (c.encNat _).isLt.le

theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) fun s => c.order.le (x s) <| y s :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) fun _ => (c.encNat _).isLt.le
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
