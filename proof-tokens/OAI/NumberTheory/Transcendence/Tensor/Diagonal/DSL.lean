-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ α : Type}
abbrev Signals (σ : Type) := Set <| σ → Bool

/-- Available bits (constants are available free of charge). -/
def available (S : Signals σ)  := S ∪ Set.range fun b _ => b

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive Makes w : Signals σ → ℕ → Signals σ → Prop
  | stop {S } {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S } {k} {D} {n } (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool)  := Makes w S k {b}
def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop)  := Bit w S k fun x => decide <| P x
def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ)  :=
  ∀ i, Bit w S k fun x => (z x).testBit i

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
attribute [instance] Codec.finite
/-- Raw bits. -/
def coords (I : Type) : Signals <| I → Bool := Set.range fun i u => u i

namespace Codec
variable {β : Type} (c : Codec α)
def len  := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
def src  := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α)  :=
  ∀ i, Bit w S k fun s => c.val (x s) i

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure Fast (c : Codec α) w k  where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k fun u => u ∈ Set.range c.val

/-! ### Codecs -/

def word (I : Type) [Finite I] : Codec <| I → Bool := .mk I id Function.injective_id

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val _
  inj := c.inj.comp hf

def equiv (e : β ≃ α)  := c.restrict _ e.injective
def subtype (p : α → Prop) : Codec {a // p a} := c.restrict _ Subtype.val_injective
def prod (d : Codec β) : Codec <| α × β where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim _ _
  inj _ _ h :=
    Prod.ext
      (c.inj <| funext fun i => congrFun h <| .inl i)
      <| d.inj <| funext fun j => congrFun h <| .inr j

def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec <| A i) : Codec <| ∀ i, A i where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj <| funext fun j => congrFun h ⟨i, j⟩

def option : Codec <| Option α where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) <| Option.elim x (fun _ => false) c.val
  inj := by
    intro x y h
    have he  := congrFun h <| .inl ()
    cases x <;> cases y <;> try contradiction
    rfl
    exact congrArg some <| c.inj <| funext fun i => congrFun h <| .inr i

def sum (d : Codec β)  :=
  by
  apply (c.option.prod d.option).restrict <| Sum.elim (fun x => (some x, none)) fun x => (none, some
    x)
  rintro (x|x) (y|y) <;> simp
end Codec

theorem finBit_hi {m i } (x : Fin m) (hi : Nat.clog 2 m ≤ i) : x.val.testBit i = false :=
  Nat.testBit_lt_two_pow <| x.isLt.trans_le <| (Nat.clog_le_iff_le_pow <| by decide).mp hi
def Codec.fin m : Codec <| Fin m where
  idx := Fin _
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i <| Nat.clog 2 m with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]

def Codec.tiny α [Finite α]  := (Codec.fin _).equiv <| Finite.equivFin α
abbrev Signed n := {z : ℤ // z.natAbs ≤ 2^n}
theorem testBit_hi {x : ℤ} {n i } (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt <| Nat.pow_lt_pow_right (by decide) hi
  cases x with
  | ofNat x => exact Nat.testBit_lt_two_pow <| h
  | negSucc x =>
    simp [Int.testBit, Nat.testBit_lt_two_pow (by omega : x < 2^i)]

def Codec.signed n : Codec <| Signed n where
  idx := Fin _
  val z i := z.val.testBit i
  inj := by
    -- Recover the sign from the last bit and the magnitude from the low bits.
    let decode (u : Fin (n+2) → Bool) : ℤ :=
      if u <| Fin.last _ then .negSucc <| Nat.ofBits fun i => ! u i else Nat.ofBits u
    have left (x : Signed n) : decode (fun i => x.val.testBit i) = x.val := by
      obtain ⟨x|x,hx⟩ := x
      all_goals
        have pos : 0 < 2^n
        apply Nat.pow_pos
        decide
        have h₁ : x < 2^(n+1)
        simp at hx; omega
        simp [decode, Int.testBit, Nat.testBit_lt_two_pow h₁, Nat.ofBits_testBit,
          Nat.mod_eq_of_lt <| h₁.trans <| Nat.pow_lt_pow_right ..]
    exact fun x y h => Subtype.ext <| (left x).symm.trans <| (congrArg decode h).trans <| left y

theorem Codec.finite_dom (c : Codec α) : Finite α := Finite.of_injective c.val c.inj
instance (n ) : Finite <| Signed n := (Codec.signed n).finite_dom

/-! ### Monotonicity and composition -/

variable {S D E : Signals σ} {w k : ℕ}
theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  exact h hb
  exact .inr hb

theorem available_insert A (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]

namespace Makes
theorem weaken (h : Makes w S k D) {w' k' } {S' D' }
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop <| hd.trans <| Set.union_subset (hd₀.trans <| available_sup hs) <| Set.Subset.refl _
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    omega
    apply step (hn.trans <| max_le_max le_rfl hw) A (fun i => available_sup hs <| hA i) f
    apply ih _ <| Nat.le_of_succ_le_succ hk
    grind [available_insert]
    simp_all [available_insert, Set.insert_subset_insert]

theorem mono (h : Makes w S k D) {k' } (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left
theorem more (h : Makes w S k D) {S' } (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left
theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl <| he.trans Set.subset_union_left
theorem keep (h : Makes w S k D) : Makes w S k <| S ∪ D :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    <| Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left

theorem trans {k' } (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs => exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih => simpa  [Nat.succ_add] using step hn A hA f <| ih g

theorem union (h : Makes w S k D) {k' } (g : Makes w S k' E) : Makes w S (k + k') <| D ∪ E :=
  h.keep.trans <| (g.more Set.subset_union_left).keep.sub
    <| Set.union_subset_union_left _ Set.subset_union_right

theorem bit (h : Makes w S k D) {b } (hb : b ∈ D) : Bit w S k b :=
  h.sub <| Set.singleton_subset_iff.mpr hb
end Makes

/-! ### Monotonicity for per-bit forms

For per-bit forms, weaken cost or arity, change inputs, and introduce constants. -/

namespace Bit
variable {b : σ → Bool}
theorem mono (h : Bit w S k b) {k' } (hk : k ≤ k') : Bit w S k' b := Makes.mono h hk
theorem widen (h : Bit w S k b) {w' } (hw : w ≤ w') : Bit w' S k b :=
  Makes.weaken h hw Set.subset_union_left le_rfl Set.subset_union_left
theorem more (h : Bit w S k b) (hs : S ⊆ D) : Bit w D k b := Makes.more h hs
theorem const a : Bit w S k fun _ => a :=
  Makes.stop <| Set.singleton_subset_iff.mpr <| .inr ⟨a, rfl⟩
theorem congr (h : Bit w S k b) {b' } (he : ∀ s, b s = b' s) : Bit w S k b' :=
  funext he ▸ h
theorem after (h : Bit w D k b) {j } (g : Makes w S j D) : Bit w S (j+k) b := g.trans h
theorem input (hb : b ∈ S) : Bit w S k b := Makes.stop <| Set.singleton_subset_iff.mpr <| .inl hb
theorem coord {I } i : Bit w (coords I) k fun u => u i := input ⟨i, rfl⟩
theorem src (c : Codec α) i : Bit w c.src k fun a => c.val a i := input ⟨i, rfl⟩
end Bit

namespace Test
variable {P : σ → Prop}
theorem mono (h : Test w S k P) {k' } (hk : k ≤ k') : Test w S k' P := Bit.mono h hk
theorem const p : Test w S k fun _ => p := Bit.const _
theorem congr (h : Test w S k P) {Q } (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  funext (fun s => propext <| he s) ▸ h
theorem after (h : Test w D k P) {j } (g : Makes w S j D) : Test w S (j+k) P := Bit.after h g
theorem bit (h : Test w S k P) [DecidablePred P] : Bit w S k fun s => decide <| P s :=
  by
  apply Bit.congr h
  intro; exact decide_eq_decide.mpr Iff.rfl
end Test

theorem Bit.test {b } (h : Bit w S k b) : Test w S k fun s => b s = true :=
  by
  apply h.congr
  simp
theorem test_bit_iff {b } : Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  by
  constructor
  intro h
  apply h.bit.congr
  simp
  exact Bit.test

namespace Digits
variable {x : σ → ℤ}
theorem mono (h : Digits w S k x) {k' } (hk : k ≤ k') : Digits w S k' x := fun i => (h i).mono hk
theorem widen (h : Digits w S k x) {w' } (hw : w ≤ w') : Digits w' S k x :=
  fun i => (h i).widen hw
theorem const a : Digits w S k fun _ => a := fun _ => Bit.const _
theorem congr (h : Digits w S k x) {y } (he : ∀ s, x s = y s) : Digits w S k y :=
  funext he ▸ h
end Digits

namespace Codec.Easy
variable {c : Codec α} {x : σ → α}
theorem mono (h : c.Easy w S k x) {k' } (hk : k ≤ k') : c.Easy w S k' x := fun i => (h i).mono hk
theorem widen (h : c.Easy w S k x) {w' } (hw : w ≤ w') : c.Easy w' S k x :=
  fun i => (h i).widen hw
theorem more (h : c.Easy w S k x) (hs : S ⊆ D) : c.Easy w D k x := fun i => (h i).more hs
theorem const a : c.Easy w S k fun _ => a := fun _ => Bit.const _
theorem congr (h : c.Easy w S k x) {y } (he : ∀ s, x s = y s) : c.Easy w S k y :=
  funext he ▸ h
end Codec.Easy

theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c

namespace Codec.Fast
variable {c : Codec α}
theorem mono (h : c.Fast w k) {k' } (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩
theorem widen (h : c.Fast w k) {w' } (hw : w ≤ w') : c.Fast w' k :=
  ⟨h.len_le, Bit.widen h.test hw⟩
end Codec.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
