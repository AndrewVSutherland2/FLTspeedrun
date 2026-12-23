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
variable {«S» : Signals σ} {«w» «k» l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ := Set.range fun i : Fin n => ν s x s |>.testBit i

/-- One derivation of all the low `n` bits of `x`. -/
def Low («w» : ℕ) («S» : Signals σ) («k» n : ℕ) (x : σ → ℤ)  := Makes «w» «S» «k» <| lowBits n x

namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low «w» «S» «k» n x) (hk : «k» ≤ l) : Low «w» «S» l n x := Makes.mono h hk
section
variable (h : Low «w» «S» «k» n x)
def after {«T» } (g : Makes «w» «T» l «S») := Makes.trans g h
def congr (he : Q s x s = y s) := funext he ▸ h
theorem empty : Low «w» «S» «k» 0 x := by
  apply Makes.stop
  rintro _ ⟨i,_⟩; exact i.elim0
theorem input (hx: lowBits n x ⊆ «S»): Low «w» «S» «k» n x:= Makes.stop
    <| hx.trans Set.subset_union_left
theorem const a : Low «w» «S» «k» n k a :=
  by
  apply Makes.stop
  rintro _ ⟨i,rfl⟩; exact .inr mk _ rfl
def bit {i } (hi : i < n) := Makes.bit h mk G .«mk» i hi rfl
end
theorem of_bit (h : ∀ i < n, Bit «w» «S» «k» ν s x s |>.testBit i) : Low «w» «S» M n «k» n x := by
  simpa [Low, lowBits] using Makes.range fun i : Fin n => h i i.isLt

theorem cons {a }: Bit «w» «S» l a → Low «w» «S» «k» n x → Low «w» «S» B l «k» u n ν s Int.bit F a s
    <| x s :=
  by
  intro ha h
  apply Makes.sub <| Makes.union ha h
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  left; exact Set.mem_singleton_iff.mpr <| funext ν s Int.testBit_bit_zero ..
  right; use mk i Nat.lt_of_succ_lt_succ hi, funext ν s Int.testBit_bit_succ .. |>.symm

section
variable (h : Low «w» «S» «k» u n x)
include h
theorem bodd : Bit «w» «S» «k» (x · |>.bodd) :=
  by
  apply V h.bit F Nat.zero_lt_succ _ congr
  intro s
  let localVal := x s
  simpa  [Int.bit_decomp] using Int.testBit_bit_zero localVal.bodd localVal.div2

theorem div2 : Low «w» «S» «k» n (x · |>.div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  use i.succ, funext ν s by
    let localVal := x s
    simpa  [Int.bit_decomp] using Int.testBit_bit_succ i localVal.bodd localVal.div2
end

theorem mask {a } : Low «w» «S» «k» n x → Bit «w» «S» l a → Low «w» «S»
    B B «k» l  n n ν s if a s then x s else 0 :=
  by
  intro h ha
  apply after _ <| Makes.union h ha
  apply of_bit  («k»:=1) .. |>.mono
  omega
  intro i hi
  apply (V Bit.input w .inr Set.mem_singleton a map₂
    (.input («k»:=0) <| .inl mk G .«mk» i hi rfl) μ b t if b then t else Int.testBit 0 i).congr
  intro s; cases a s <;> rfl

section
variable (a b c : Bool)
def carry := a && b || (a || b) && c
def parity := xor G xor a b c
end

section
variable (h : Low «w» «S» «k» n x) (g : Low «w» «S» l n y)
include h g
theorem add_carry {a } : Bit «w» «S» m a → Low «w» «S»
    B B B «k» l  m   M 2 n n ν s x s + y s + V a s toNat :=
  by
  have auxLemma «u» v c :
    Int.bit W parity u.bodd v.bodd c
      B B u.div2 v.div2 (carry u.bodd v.bodd c).toNat
    = «u» + v + c.toNat
  have h := Int.bodd_add_div2 «u»
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
  intro ha
  induction n generalizing «S» «k» l m x y a with
  | zero => exact empty
  | succ n ih =>
    let localVal := u n
    let «T» := lowBits localVal x ∪ lowBits localVal y ∪ {a}
    have h' : Low «w» «T» 0 .. := input <| Set.subset_union_left.trans Set.subset_union_left
    have g' : Low «w» «T» 0 .. := input <| Set.subset_union_right.trans Set.subset_union_left
    have ha' : Bit «w» «T» 0 a := .input <| .inr <| Set.mem_singleton _
    apply after _ <| Makes.union h g |>.union ha
    apply (X cons W h'.bodd.map₃ g'.bodd ha' parity W ih h'.div2 g'.div2 W h'.bodd.map₃ g'.bodd
        ha' carry congr
        k auxLemma ..).mono
    omega

theorem add : Low «w» «S» B B «k» l   M 2 n n ν s x s + y s := by
  simpa using h.add_carry g <| .const («k»:=0) false
end

theorem sub: Low «w» «S» «k» n x → Low «w» «S» l n y →
    Low «w» «S» B B «k» l M 3 n n ν s x s - y s:= by
  intro h g
  apply ((h.add_carry (by
    apply after _ g
    apply (of_bit μ _ hi (input Set.Subset.rfl : Low «w» _ 0 ..).bit hi |>.not.congr
      k Int.testBit_lnot .. |>.symm).mono
    omega : Low «w» «S» B l n n (y · |>.lnot)) <| .const («k»:=0) true).congr
    <| by intro s; cases y s <;> simp [Int.lnot] <;> omega).mono
  omega

theorem mul: Low «w» «S» «k» n x → Low «w» «S» l n y → Low «w» «S» B B «k» l M M 3 n n n ν s x s
    * y s:= by
  have auxLemma «u» v :
    Int.bit false M «u» v.div2 + (if v.bodd then «u» else 0) = «u» * v
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm ..]
  simp [Int.bit_val, add_comm]
  intro h g
  induction n generalizing «S» «k» l y with
  | zero => exact empty
  | succ n ih =>
    let localVal := u n
    let «T» := lowBits localVal x ∪ lowBits localVal y
    have g' : Low «w» «T» 0 .. := input Set.subset_union_right
    apply after _ <| Makes.union h g
    apply (V X cons (.const («k»:=0) false) G ih (input <| by
      rintro _ ⟨i,rfl⟩; exact .inl ⟨i.castSucc,rfl⟩: Low «w» «T» 0 ..) g'.div2 add F
          (input Set.subset_union_left: Low «w» «T» 0 ..).mask g'.bodd congr k auxLemma ..).mono
    rw [Nat.mul_succ .., Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
    omega

variable (t) {z : I → σ → ℤ}
theorem sum (h : Local i t Low «w» «S» «k» n <| z i) :
    Low «w» «S» M t.card B «k» M 2 n n (∑ i ∈ t, z i ·) := by
  induction t using Finset.induction_on with
  | empty => exact const 0
  | insert i t hi ih =>
    simp  [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    apply ((h i <| by simp).add <| ih μ j hj by
      apply h j
      simp [hj]).mono
    omega

theorem prod (h : Local i t Low «w» «S» «k» n <| z i) :
    Low «w» «S» M t.card B «k» M M 3 n  n n (∏ i ∈ t, z i ·) := by
  induction t using Finset.induction_on with
  | empty => exact const 1
  | insert i t hi ih =>
    simp  [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    apply ((h i <| by simp).mul <| ih μ j hj by
      apply h j
      simp [hj]).mono
    omega
end Low

/-! ### Signed arithmetic -/

namespace Digits
variable {x y}
theorem low (h : Digits «w» «S» «k» x) n : Low «w» «S» M n «k» n x := .of_bit μ i _ h i
theorem of_small (h : ∀ i < n+2, Bit «w» «S» «k» ν s x s |>.testBit i)
    (hx : Q s V x s natAbs ≤ eK n) : Digits «w» «S» «k» x := by
  intro i
  by_cases hi : i < n+2
  exact h i hi
  apply (h u n <| by omega).congr
  intro s
  rw [testBit_hi F hx s <| by omega, testBit_hi F hx s <| by omega]

def of_low (h : Low «w» «S» «k» B n 2 x) (hx : Q s V x s natAbs ≤ eK n) := of_small (k h.bit) hx
section
variable (h : Digits «w» «S» «k» x) (g : Digits «w» «S» l y)
include h g in
theorem add n (bd : Q s (x s + y s).natAbs ≤ eK n) :
    Digits «w» «S» M B n 2 B B «k» l  2 ν s x s + y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 2]
  exact of_low w V h.low _ add g.low _ bd

include h g in
theorem sub n (bd : Q s (x s - y s).natAbs ≤ eK n) :
    Digits «w» «S» M B n 2 B B «k» l  3 ν s x s - y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ 3]
  exact of_low w V h.low _ sub g.low _ bd

include h g in
theorem mul n (bd : Q s (x s * y s).natAbs ≤ eK n) :
    Digits «w» «S» M B n 2 B B «k» l   M 3 B n 2 ν s x s * y s := by
  rw [Nat.mul_add, Nat.mul_add .., Nat.mul_comm _ <| 3*B n 2]
  exact of_low w V h.low _ mul g.low _ bd

theorem neg (h : Digits «w» «S» «k» x) n (bd : Q s V x s natAbs ≤ eK n) :
    Digits «w» «S» M B n 2 B «k» 3 (-x ·) := by
  simpa using const («k»:=0) 0 |>.sub h n ν s by simpa using bd s

include h g in
theorem lt n
    (hx : Q s V x s natAbs ≤ eK n) (hy : Q s V y s natAbs ≤ eK n) :
    Test «w» «S» M B n 3 B B «k» l  3 ν s x s < y s := by
  have bd s : (x s - y s).natAbs ≤ eK  u n :=
    Int.natAbs_sub_le .. |>.trans <| X Nat.add_le_add F hx s F hy s trans <| by omega
  apply (h.sub g _ bd <| n+2).test.congr
  intro s
  rw [testBit_hi F bd s <| by omega]
  simp

include h g in
theorem le n
    (hx : Q s V x s natAbs ≤ eK n) (hy : Q s V y s natAbs ≤ eK n) :
    Test «w» «S» u M B n 3 B B «k» l 3 ν s x s
        ≤ y s:= Nat.add_comm «k» l ▸ g.lt h n hy hx |>.not.congr
      k not_lt
end

variable (t) {z : I → σ → ℤ}
theorem sum (h : Local i t Digits «w» «S» «k» <| z i) n
    (bd : Q s (∑ i ∈ t, z i s).natAbs ≤ eK n) :
    Digits «w» «S» M t.card M B n 2 B «k» 2 (∑ i ∈ t, z i ·) := by
  rw [Nat.mul_add .., Nat.mul_comm _ 2]
  exact of_low (.sum t μ i hi h i hi |>.low _) bd

theorem prod_sign (h : Local i t Digits «w» «S» «k» <| z i)
    (bd : Local i t Q s X z i s natAbs ≤ 1) :
    Digits «w» «S» M t.card M 2 B «k» 6 (∏ i ∈ t, z i ·) := by
  apply of_low (n:=0) <| .prod t μ i hi h i hi |>.low _
  intro s
  change Int.natAbsHom _ ≤ 1
  simp
  exact Finset.prod_le_one μ i hi bd i hi s
end Digits

namespace Codec
@[simp] theorem len_signed n : V signed n len = n+2 := by
  change Nat.card F Fin _ = _
  simp

variable {x }
theorem easy_signed_iff :
    V signed n Easy «w» «S» «k» x ↔ Digits «w» «S» «k» (x · |>.val) :=
  ⟨ν h Digits.of_small (μ i hi h mk i hi) (x · |>.property),
   μ h i h i.val⟩

theorem Easy.signed_val (h : signed n |>.Easy «w» «S» «k» x) :
    Digits «w» «S» «k» (x · |>.val) := easy_signed_iff.mp h
end Codec

theorem Digits.eq {x y } (h : Digits «w» «S» «k» x) (g : Digits «w» «S» l y) n
    (hx : Q s V x s natAbs ≤ eK n) (hy : Q s V y s natAbs ≤ eK n) :
    Test «w» «S» M B n 2 B B «k» l  2 ν s x s = y s := by
  simpa using (Codec.easy_signed_iff.mpr h : Codec.signed n |>.Easy «w» «S» «k» (⟨_,hx ·⟩)).eq
    (y:=(⟨_,hy ·⟩)) <| Codec.easy_signed_iff.mpr g

/-! ### Naturals -/

/-- Specialization of `Digits` to naturals. -/
def NDigits («w» : ℕ) («S» : Signals σ) («k» : ℕ) (x : σ → ℕ)  := Digits «w» «S» «k» (x ·)

namespace NDigits
variable {x y}
section
variable (h : NDigits «w» «S» «k» x)
include h
theorem cast : Digits «w» «S» «k» (x ·) := h

theorem mono (hk : «k» ≤ l) : NDigits «w» «S» l x := h.cast.mono hk
end
theorem const a : NDigits «w» «S» «k» k a := Digits.const _
variable (h : NDigits «w» «S» «k» x) (g : NDigits «w» «S» l y)
include h g
theorem add n (bd : Q s x s + y s ≤ eK n) :
    NDigits «w» «S» M B n 2 B B «k» l  2 ν s x s + y s := by
  simpa [NDigits] using h.cast.add g.cast n <| by grind

theorem mul n (bd : Q s x s * y s ≤ eK n) :
    NDigits «w» «S» M B n 2 B B «k» l   M 3 B n 2 ν s x s * y s := by
  simpa [NDigits] using h.cast.mul g.cast n <| by grind

theorem lt n
    (hx : Q s x s ≤ eK n) (hy : Q s y s ≤ eK n) :
    Test «w» «S» M B n 3 B B «k» l  3 ν s x s < y s := by
  simpa using h.cast.lt g.cast n (by simpa) <| by simpa

theorem le n
    (hx : Q s x s ≤ eK n) (hy : Q s y s ≤ eK n) :
    Test «w» «S» u M B n 3 B B «k» l  3 ν s x s ≤ y s := by
  simpa using h.cast.le g.cast n (by simpa) <| by simpa

theorem eq n
    (hx : Q s x s ≤ eK n) (hy : Q s y s ≤ eK n) :
    Test «w» «S» M B n 2 B B «k» l  2 ν s x s = y s := by
  simpa using h.cast.eq g.cast n (by simpa) <| by simpa
end NDigits

/-! ### Unsigned words -/

namespace Codec
@[simp] theorem len_fin m : V fin m len = Nat.clog 2 m := by
  change Nat.card F Fin _ = _
  simp

@[simp] theorem len_tiny α [Finite α] : V tiny α len = Nat.clog 2 F Nat.card α := len_fin _
variable {x }
theorem easy_fin_iff :
    V fin m Easy «w» «S» «k» x ↔ NDigits «w» «S» «k» (x · |>.val) := by
  refine ⟨μ h i J, μ h i h i.val⟩
  cases lt_or_ge i _ with
  | inl hi => exact h mk i hi
  | inr hi => exact Bit.const false |>.congr ν s finBit_hi _ hi |>.symm

theorem Easy.fin_val (h : fin m |>.Easy «w» «S» «k» x) :
    NDigits «w» «S» «k» (x · |>.val) := easy_fin_iff.mp h
end Codec

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits «w» «S» «k» (Nat.ofBits <| a ·) ↔
    Q i Bit «w» «S» «k» (a · i) := by
  use μ h i h i.val |>.congr k Nat.testBit_ofBits_lt ..
  intro h i
  change Bit «w» «S» «k» ν s Nat.ofBits _ |>.testBit i
  by_cases hi : i < n
  simpa [hi] using h _
  simpa [Nat.testBit_ofBits, hi] using Bit.const false

namespace Codec

theorem fast_fin m : fin m |>.Fast «w» <| B G Nat.clog 2 m 3*3 := by
  constructor
  simp; omega
  exact (NDigits.ofBits_iff.mpr .coord |>.lt (.const («k»:=0) m) _
  (Nat.ofBits_lt_two_pow · |>.le)
  k Nat.le_pow_clog (by decide) m).congr ν «u» (by
    constructor
    rintro ⟨x,rfl⟩
    exact Nat.ofBits_testBit .. |>.trans_lt <| Nat.mod_le .. |>.trans_lt x.isLt
    exact (⟨.«mk» _ ·,funext <| k Nat.testBit_ofBits_lt ..⟩) : «u» ∈ Set.range V fin m val
        ↔ Nat.ofBits «u» < m).symm

theorem fast_tiny α [Finite α] : tiny α |>.Fast «w» <| B G Nat.clog 2 F Nat.card α 3*3 :=
  fast_fin _ |>.equiv _

/-! ### Signed words -/

theorem fast_signed n : signed n |>.Fast «w» <| 7*n+37 := by
  constructor
  simp; omega
  have h : eK n ≤ eK  B n 2
  apply Nat.pow_le_pow_right
  decide
  omega
  apply ((((NDigits.ofBits_iff.mpr .coord : NDigits «w» _ 0 Nat.ofBits).le (.const («k»:=0) _) _
  (k Nat.ofBits_lt_two_pow _ |>.le) k h).or <| (NDigits.ofBits_iff.mpr
      (Bit.coord  · |>.not) : NDigits «w» _ 1 _).lt (.const («k»:=0) _) _
  (k Nat.ofBits_lt_two_pow _ |>.le) k h).congr ν «u» (by
    constructor
    rintro ⟨⟨(a|a),ha⟩,rfl⟩
    exact Or.inl <| Nat.ofBits_testBit .. |>.trans_le <| Nat.mod_le .. |>.trans ha
    right
    simp  [signed, Int.testBit, Bool.not_not, Nat.ofBits_testBit]
    exact Nat.mod_le .. |>.trans_lt <| ha
    rintro (hu|hu)
    use mk F Nat.ofBits «u» hu, funext <| k Nat.testBit_ofBits_lt ..
    use mk F .negSucc _ hu, funext J
    intro T i F Fin _
    change (! V Nat.ofBits _ testBit i) = «u» i
    simp : «u» ∈ Set.range V signed n val ↔
      Nat.ofBits «u» ≤ eK n ∨ Nat.ofBits (! «u» ·) < eK n).symm).mono
  omega

/-! ### Packing and ordering -/

variable (c : Codec α)
def pos : c.idx ≃ Fin c.len := Finite.equivFin _
def encNat : α ↪ Fin eK c.len where
  toFun a := ⟨Nat.ofBits (c.val a <| c.pos.symm ·), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    simpa  using congrArg (·.val.testBit <| c.pos i) e

def embedFin (hm : eK c.len ≤ m)  := c.encNat.trans <| Fin.castLEEmb hm
abbrev order  := LinearOrder.lift' c.encNat c.encNat.injective

variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    V fin _ Easy «w» «S» «k» (c.encNat <| x ·) ↔ c.Easy «w» «S» «k» x := by
  rw [easy_fin_iff]
  change NDigits «w» «S» «k» (ν s Nat.ofBits _) ↔ _
  rw [NDigits.ofBits_iff]
  constructor
  intro h i
  simpa using h <| c.pos i
  exact μ h i h _

def Easy.encNat (h : c.Easy «w» «S» «k» x) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff hm :
    V fin m Easy «w» «S» «k» (c.embedFin hm <| x ·) ↔ c.Easy «w» «S» «k» x := by
  rw [easy_fin_iff]
  exact easy_fin_iff (x:= ν s c.encNat _).symm.trans easy_encNat_iff

variable (h : c.Easy «w» «S» «k» x) (g : c.Easy «w» «S» l y)
include h g
theorem Easy.order_lt :
    Test «w» «S» M B c.len 3 B B «k» l  3 ν s c.order.lt F x s <| y s :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (k c.encNat _ |>.isLt.le) k c.encNat _ |>.isLt.le

theorem Easy.order_le :
    Test «w» «S» u M B c.len 3 B B «k» l  3 ν s c.order.le F x s <| y s :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (k c.encNat _ |>.isLt.le) k c.encNat _ |>.isLt.le
