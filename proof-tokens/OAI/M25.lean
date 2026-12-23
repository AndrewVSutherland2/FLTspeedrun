import FLT.Terms
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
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
-- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
section
variable {σ α}
abbrev Signals (σ : Type) := Set <| FnB σ

/-- Available bits (constants are available free of charge). -/
def available («S» : Signals σ)  := «S» ∪ Set.range Local b b

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive Makes «w» : Signals σ → ℕ → Signals σ → Prop
  | stop {«S» «k» D} (h : D ⊆ available «S») : Makes «w» «S» «k» D
  | step {«S» «k» D n } (hn : n ≤ max 4 «w»)
      (A : Fin n → σ → Bool) (hA : Q i A i ∈ available «S») (f : (Fin n → Bool) → Bool)
      (h : Makes «w» (insert (ν x f (A · x)) «S») «k» D) : Makes «w» «S» u «k» D
section
variable («w» «S» ) («k» )
def Bit (b : FnB σ)  := Makes «w» «S» «k» {b}
def Test («P» : FnP σ)  := Bit «w» «S» «k» ( «P» ·)

def Digits (z : FnZ σ)  :=
  Q i Bit «w» «S» «k» ν x z x |>.testBit i
end

/-- Binary presentation of a type of legal labels. -/
structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
attribute [instance] Codec.finite

/-- Raw bits. -/
def coords (I : Type) : Signals <| FnB I := Set.range μ i «u» «u» i
namespace Codec
variable {β} (c : Codec α)
def len  := Nat.card c.idx

/-- Encoder outputs. -/
def ofFn (x : σ → α) : Signals σ := Set.range μ i s c.val F x s i
def src  := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def Easy «w» «S» «k»  (x : σ → α)  :=
  Q i Bit «w» «S» «k» ν s c.val F x s i

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure Fast (c : Codec α) «w» «k»  where
  len_le : c.len ≤ «k»
  test : Test «w» F coords c.idx «k» (· ∈ Set.range c.val)

/-! ### Codecs -/

def word (I : Type) [Finite I] : Codec <| FnB I := .«mk» I id Function.injective_id

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val _
  inj := c.inj.comp hf
def equiv (e : β ≃ α)  := c.restrict _ e.injective
def subtype («p» : FnP α) : Codec {a // «p» a} := c.restrict _ Subtype.val_injective

def prod (d : Codec β) : Codec <| α × β where
  idx := c.idx ⊕ d.idx
  val «p» := P Sum.elim
  inj _ _ h :=
    Prod.ext
      w c.inj funext (congrFun h <| .inl ·)
      p d.inj funext (congrFun h <| .inr ·)

def pi {I : Type} [Finite I] {A : TyOn I} (d : Each Codec A) : Codec  Q i A i where
  idx := Σ i, V d i idx
  val x ij := d ij.1 |>.val F x ij.1 ij.2
  inj _ _ h := funext ν i d i K inj funext (congrFun h mk i ·)

def option : Codec <| Option α where
  idx := Unit ⊕ c.idx
  val x := Sum.elim J k x.isSome <| Option.elim x J k false c.val
  inj := by
    intro x y h
    have  := congrFun h <| .inl ()
    cases x <;> cases y <;> try contradiction
    rfl
    exact congrArg some p c.inj funext (congrFun h <| .inr ·)

def sum (d : Codec β)  :=
  by
  apply c.option.prod d.option K restrict Sum.elim (ν x (some x, none)) ν x (none, some
    x)
  rintro (x|x) (y|y) <;> simp
end Codec

theorem finBit_hi {m i } (x : Fin m)  : Nat.clog 2 m ≤ i→ x.val.testBit i = false :=
  ν hi Nat.testBit_lt_two_pow p x.isLt.trans_le (Nat.clog_le_iff_le_pow <| by decide).mp hi

def Codec.fin m : Codec <| Fin m where
  idx := Fin _
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i <| Nat.clog 2 m with
    | inl hi => exact congrFun h mk i hi
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]
def Codec.tiny α [Finite α]  := Codec.fin _ K equiv Finite.equivFin α
abbrev Signed n := {z : ℤ // z.natAbs ≤ J B n}

theorem testBit_hi {x : ℤ} {n i } : x.natAbs ≤ J B n → n < i → x.testBit i =  (x < 0) := by
  intro hx hi
  have := hx.trans_lt <| Nat.pow_lt_pow_right (by decide) hi
  cases x with
  | ofNat  => exact Nat.testBit_lt_two_pow  this
  | negSucc x =>
    simp [Int.testBit, Nat.testBit_lt_two_pow (by omega : x < J B i)]

def Codec.signed n : Codec <| Signed n where
  idx := Fin _
  val z i := z.val.testBit i
  inj := by
    -- Recover the sign from the last bit and the magnitude from the low bits.
    let decode («u» : Fin B n 2 → Bool) : ℤ :=
      if «u» <| Fin.last _ then .negSucc <| Nat.ofBits (! «u» ·) else Nat.ofBits «u»
    have left (x : Signed n) : decode (x.val.testBit ·) = x.val := by
      obtain ⟨x|x,hx⟩ := x
      all_goals
        have : OVal J B n
        apply Nat.pow_pos
        decide
        have : x < J B  u n
        simp at hx; omega
        simp [decode, Int.testBit, Nat.testBit_lt_two_pow this, Nat.ofBits_testBit,
          w Nat.mod_eq_of_lt this.trans Res Nat.pow_lt_pow_right]
    exact names x y h Subtype.ext <| left x K symm.trans congrArg decode h K trans left y
theorem Codec.finite_dom  : Codec α→ Finite α := ν c Finite.of_injective c.val c.inj
instance (n ) : Finite <| Signed n := Codec.signed n |>.finite_dom

/-! ### Monotonicity and composition -/

variable {«S» D «E» : Signals σ} {«w» «k»}

theorem available_sup : «S» ⊆ available D → available «S» ⊆ available D := by
  rintro h b (hb|hb)
  grind
  tauto

theorem available_insert A (b : FnB σ) :
    available G insert b A = insert b F available A := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]
namespace Makes
variable (h : Makes «w» «S» «k» D)

include h in
theorem weaken {w' k' S' D' } : «w» ≤ w' → «S» ⊆ available S' → «k» ≤ k' →
    D' ⊆ D ∪ available S' → Makes w' S' k' D' :=
  by
  intro hw hs hk hd
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop p hd.trans Set.union_subset w hd₀.trans available_sup hs <| Set.Subset.refl _
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    omega
    apply step F hn.trans G max_le_max le_rfl hw A (available_sup hs <| hA ·) f
    apply ih _ <| Nat.le_of_succ_le_succ hk
    grind [available_insert]
    simp_all [available_insert, Set.insert_subset_insert]

local notation "L" => Makes «w» «S»
include h in
theorem mono {k' } : «k» ≤ k' → L k' D :=
    ν hk h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

include h in
def more {S' } (hs : «S» ⊆ S') :=
  h.weaken le_rfl F hs.trans Set.subset_union_left le_rfl Set.subset_union_left

include h in
theorem sub  : «E» ⊆ D→ L «k» «E» :=
  ν he h.weaken le_rfl Set.subset_union_left le_rfl <| he.trans Set.subset_union_left

include h in
theorem keep : L «k» <| «S» ∪ D :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    <| Set.union_subset F Set.subset_union_left.trans Set.subset_union_right Set.subset_union_left

theorem trans {k' } : L «k» D → Makes «w» D k' «E» → L B «k» k' «E» := by
  intro h g
  induction h with
  | stop hs => exact g.weaken le_rfl hs Res Nat.le_add_left Set.subset_union_left
  | step hn A hA f _ ih => simpa  [Nat.succ_add] using step hn A hA f <| ih g

include h in
theorem union {k' } (g : L k' «E») : L B «k» k' <| D ∪ «E» :=
  h.keep.trans <|
      g.more Set.subset_union_left K keep.sub Set.union_subset_union_left _ Set.subset_union_right

include h in
theorem bit {b } : b ∈ D → Bit «w» «S» «k» b := ν hb h.sub <| Set.singleton_subset_iff.mpr hb
end Makes
/-! ### Monotonicity for per-bit forms

For per-bit forms, weaken cost or arity, change inputs, and introduce constants. -/
local notation "L" => Bit «w» «S» «k»
namespace Bit
variable {b}
section
variable (h : Bit «w» «S» «k» b)
include h
theorem mono {k' } : «k» ≤ k' → Bit «w» «S» k' b := ν hk Makes.mono h hk

theorem widen {w' } : «w» ≤ w' → Bit w' «S» «k» b :=
    ν hw Makes.weaken h hw Set.subset_union_left le_rfl Set.subset_union_left
theorem more : «S» ⊆ D → Bit «w» D «k» b := ν hs Makes.more h hs
end

theorem const a : L k a :=
  Makes.stop p Set.singleton_subset_iff.mpr .inr mk a rfl

theorem congr (h : L b) {b' } (he : Q s b s = b' s) : L b' :=
  funext he ▸ h
theorem after (h: Bit «w» D «k» b) {j } : Makes «w» «S» j D → Bit «w» «S» B j «k» b := ν g g.trans h
theorem input : b ∈ «S»→ L b:= ν hb Makes.stop p Set.singleton_subset_iff.mpr .inl hb
theorem coord {I } i : Bit «w» F coords I «k» (· i) := input mk i rfl
theorem src (c : Codec α) i : Bit «w» c.src «k» J F c.val i := input mk i rfl
end Bit
namespace Test
variable {«P»}
  (h : Test «w» «S» «k» «P»)

include h in
theorem mono {k' } : «k» ≤ k' → Test «w» «S» k' «P» := ν hk Bit.mono h hk
theorem const «p» : Test «w» «S» «k» k «p» := Bit.const _

include h in
theorem congr {«Q» } (he : Q s «P» s ↔ «Q» s) : Test «w» «S» «k» «Q» :=
  funext J w propext he ▸ h

theorem after (h: Test «w» D «k» «P») {j}
    : Makes «w» «S» j D → Test «w» «S» B j «k» «P» := ν g Bit.after h g

include h in
theorem bit [DecidablePred «P»] : L J w decide «P» :=
  by
  apply Bit.congr h
  intro; exact decide_eq_decide.mpr Iff.rfl
end Test

theorem Bit.test {b } : L b → Test «w» «S» «k» (b · ) := by
  intro h
  apply h.congr
  simp
namespace Digits
variable {x}
  (h : Digits «w» «S» «k» x)

include h in
theorem mono {k' } : «k» ≤ k' → Digits «w» «S» k' x := ν hk ν i h i |>.mono hk

include h in
theorem widen {w' } : «w» ≤ w' → Digits w' «S» «k» x := ν hw ν i h i |>.widen hw
theorem const a : Digits «w» «S» «k» k a := k Bit.const _

include h in
theorem congr {y } (he : Q s x s = y s) : Digits «w» «S» «k» y :=
  funext he ▸ h
end Digits
namespace Codec.Easy
variable {c : Codec α} {x}
  (h : c.Easy «w» «S» «k» x)

include h in
theorem mono {k' } : «k» ≤ k' → c.Easy «w» «S» k' x := ν hk ν i h i |>.mono hk

include h in
theorem widen {w' } : «w» ≤ w' → c.Easy w' «S» «k» x := ν hw ν i h i |>.widen hw

include h in
theorem more : «S» ⊆ D → c.Easy «w» D «k» x := ν hs ν i h i |>.more hs
theorem const a : c.Easy «w» «S» «k» k a := k Bit.const _

include h in
theorem congr {y } (he : Q s x s = y s) : c.Easy «w» «S» «k» y :=
  funext he ▸ h
end Codec.Easy
theorem Codec.Easy.id (c : Codec α) : c.Easy «w» c.src «k» id := Bit.src c
namespace Codec.Fast
variable {c : Codec α}
  (h : c.Fast «w» «k»)
include h
theorem mono {k' } : «k» ≤ k' → c.Fast «w» k' := ν hk mk F h.len_le.trans hk h.test.mono hk
theorem widen {w' } : «w» ≤ w' → c.Fast w' «k» := ν hw mk h.len_le Bit.widen h.test hw
end Codec.Fast
end

variable {σ τ α β I : Type}
  {«S» : Signals σ} {«w» «k» l m}

/-! ### Parallel derivations -/

local notation "L" "M" => Test «w» «S»
local notation "L" "F" => u B «k» l
section
local notation "L" => Bit «w» «S»
theorem Makes.range [Finite I] {a : I → FnB σ} (h : Q i L «k» <| a i) :
    Makes «w» «S» M F Nat.card I «k» <| Set.range a := by
  let := Fintype.ofFinite I
  have aux (t : Finset I) : Makes «w» «S» M t.card «k» <| a '' t
  induction t using Finset.induction_on with
  | empty => exact .stop <| by simp
  | insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm]
    simpa  using Makes.union F h i ih
  simpa  using aux Finset.univ

theorem Codec.Easy.make {c : Codec α} {x } (h : c.Easy «w» «S» «k» x) :
    Makes «w» «S» M c.len «k» <| c.ofFn x := Makes.range h

theorem Makes.gateFin {D } (h : Makes «w» «S» «k» D) {n } (hn : n ≤ max 4 «w»)
    (a : Fin n → FnB σ) (ha : Q i a i ∈ D) (f : FnB _) :
    L u «k» ν s f J F a s :=
  h.trans <| .step hn a J w .inl ha f
    p .stop w Set.singleton_subset_iff.mpr .inl Res Set.mem_insert
namespace Bit
theorem gate [Finite I] {a : I → FnB σ}
    (h : Q i L «k» <| a i) (hw : Nat.card I ≤ max 4 «w») (f : FnB _) :
    L u M F Nat.card I «k» ν s f J F a s := by
  simpa using Makes.range h |>.gateFin hw (a <| Finite.equivFin I |>.symm ·)
    (ν i .intro _ rfl) ν «u» f («u» <| Finite.equivFin I ·)

variable {a b c}
  (h : Bit «w» «S» «k» a)
include h

theorem map (f : FnB Bool) : L u «k» J w f a :=
  by
  apply Makes.gateFin h (n:=1) _ G Function.const _ a _ (f <| · 0)
  omega
  simp

theorem map₂ (g : L l b) (f : Bool → FnB Bool) :
    L L F ν s f F a s <| b s :=
  by
  apply Makes.union h g |>.gateFin  _ ![a, b] _ ν x f F x 0 <| x 1
  omega
  simp

theorem map₃ (g : L l b) (i : L m c) (f : Bool → Bool → FnB Bool) :
    L u B B «k» l  m ν s f F a s F b s <| c s :=
  by
  apply Makes.union h g |>.union i |>.gateFin  _ ![a, b, c] _ ν x f F x 0 F x 1 <| x 2
  omega
  simp [Fin.forall_fin_succ]
theorem not : L u «k» (! a ·) := h.map _

theorem eq (g : L l b) : L M L F ν s a s = b s :=
  by
  apply h.map₂ g (· == ·)|>.test.congr
  simp
end Bit
end
namespace Test
variable {«P» «Q»}
section
variable (h : Test «w» «S» «k» «P») (g : Test «w» «S» l «Q»)

local notation "L" => Test «w» «S» u B «k» l
include h g in
theorem map₂ (f : Prop → FnP Prop) :
    L ν s f F «P» s <| «Q» s :=
  by
  apply (h.bit.map₂ g.bit μ b c decide <| f (b = true) c = true).test.congr
  simp

theorem not : L M «k» «P» → L M u «k» (¬ «P» ·) := by
  intro h
  apply h.bit.not.test.congr
  simp

include h g in
theorem and :
    L ν s «P» s ∧ «Q» s := h.map₂ g _

include h g in
theorem or :
    L ν s «P» s ∨ «Q» s := h.map₂ g _

include h g in
theorem imp :
    L ν s «P» s → «Q» s := h.map₂ g (· → ·)

include h g in
theorem iff :
    L ν s «P» s ↔ «Q» s := h.map₂ g _
end
variable [Finite I] {«R» : I → σ → Prop} (h : Q i Test «w» «S» «k» <| «R» i)
include h

local notation "L" => Test «w» «S» M F Nat.card I u «k»
theorem all :
    L ν s Q i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, L M M t.card u «k» ν s J Local i t «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const True
  | insert i t hi ih => have := h i |>.and ih; grind

theorem ex :
    L ν s E i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, L M M t.card u «k» ν s ∃ i ∈ t, «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const False
  | insert i t hi ih => have := h i |>.or ih; grind
end Test

/-! ### Change of indexing set -/

local notation "L" "C" => Bit «w» «S»
section
local notation "L" => τ → σ
/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull  : Signals σ→ ( L) → Signals τ := μ «S» f (· ∘ f) '' «S»

theorem Signals.pull_insert a (f : L) :
    Signals.pull G insert a «S» f = insert J W a f F S.pull f := Set.image_insert_eq

theorem Signals.available_pull «S» (f : L) :
    available F S.pull f = V available «S» pull f := by simp [pull, available]

theorem Signals.pull_range (a : I → FnB σ) (f : L) :
    Signals.pull F Set.range a f = Set.range (a · ∘ f) := by grind [pull]
theorem Codec.pull_src (c : Codec σ) (f : L) : c.src.pull f = c.ofFn f := Signals.pull_range ..

theorem Makes.pull {D } (h : Makes «w» «S» «k» D) (f : L) :
    Makes «w» F S.pull f «k» <| D.pull f := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    apply step hn _ _ gate ih
    simpa [Signals.available_pull] using (⟨_, ha ·, rfl⟩)
def Bit.pull {b } (h : L C «k» b) (f : L) := Makes.pull h f |>.bit receipt b rfl rfl

theorem Digits.pull {z } (h : Digits «w» «S» «k» z) (f : L) :
    Digits «w» F S.pull f «k» J w z f := ν i h i |>.pull f

theorem Codec.Easy.pull {c : Codec α} {x } (h : c.Easy «w» «S» «k» x) (f : L) :
    c.Easy «w» F S.pull f «k» J w x f := ν i h i |>.pull f
end
section
 -- Comp
variable {c : Codec τ} {y}

local notation "L" => c.Easy «w» «S» l y
local notation "L" "G" => B M c.len l «k»
/-- Composition. -/
theorem Bit.comp {b } (h : Bit «w» c.src «k» b) (g : L) :
    L C L G J w b y := by
  have := h.pull y
  rw [c.pull_src] at this
  exact this.after g.make

theorem Test.comp {«P» }  : Test «w» c.src «k» «P»→ L→
    L M L G J w«P»  y  := μ h g Bit.comp h g

theorem Digits.comp {z }  : Digits «w» c.src «k» z→ L→
    Digits «w» «S» L G J w z y := μ h g ν i h i |>.comp g

theorem Codec.Easy.comp {d : Codec α} {x }  : d.Easy «w» c.src «k» x→ L→
    d.Easy «w» «S» L G J w x y := μ h g ν i h i |>.comp g
end
 -- Comp
section
 -- CompWord
variable [Finite I] {«u» : σ → I → Bool}

theorem Bit.comp_word {b }  : Bit «w» F coords I «k» b→
    ( Q i L C l J F «u» i) →
    L C B M F Nat.card I  l «k» J w b «u» := μ h g Bit.comp (c := Codec.word I) h g

theorem Test.rewire {«P» } : Test «w» F coords I «k» «P» → (Q i L C 0 J F «u» i) →
    L M «k» J w«P»  «u»  :=
  by
  intro h g
  simpa using Test.comp (c := Codec.word I) h g
end

 -- CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D } (h : Makes «w» «S» «k» D) {f «T» } : «S» ⊆ T.pull f → ∃ «E» :
    Signals τ, Makes «w» «T» «k» «E» ∧ D ⊆ E.pull f := by
  intro hs
  induction h generalizing «T» with
  | stop hd =>
    refine receipt _ w stop Set.Subset.refl _ hd.trans J
    simpa [ Signals.available_pull] using available_sup <| hs.trans Set.subset_union_left
  | step hn a ha gate _ ih =>
    have hex i : a i ∈ V available «T» pull f
    simpa [ Signals.available_pull] using available_sup F hs.trans Set.subset_union_left <| ha i
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨«E», hE, hsub⟩ :=
      ih («T» := insert (ν y gate J F b y) «T»)
        <| by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs
    use «E», step hn b hb gate hE

theorem Bit.extend {f} {b: FnB τ}: Bit «w» F S.pull f «k» b → E a L C «k» a ∧ Q t a F f t
    = b t :=
  by
  intro h
  obtain ⟨_, hE, hsub⟩ := Makes.extend h <| Set.Subset.refl _
  obtain ⟨a, ha, he⟩ := hsub <| Set.mem_singleton b
  use a, hE.bit ha, congrFun he
theorem coords_pull_val (c : Codec α) : V coords c.idx pull c.val = c.src := Signals.pull_range ..
variable {c : Codec α}

theorem Bit.extend_src {b } : Bit «w» c.src «k» b → E a Bit «w» F coords c.idx «k» a
    ∧ Q x a F c.val x = b x :=
  by
  intro 
  apply Bit.extend
  rwa [coords_pull_val]

/-! ### Decisions -/

section
local notation "L" => u B B «k» l m
theorem Bit.ite {«P»} [DecidablePred «P»] {a b}: L M «k» «P» → L C l a →
    L C m b → L C
    L ν s if «P» s then a s else b s :=
  by
  intro h g i
  apply (h.bit.map₃ g i names d «u» v if d then «u» else v).congr
  simp

theorem Digits.ite {«P»} [DecidablePred «P»] {x y}: L M «k» «P» → Digits «w» «S» l x →
    Digits «w» «S» m y →
    Digits «w» «S» L ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply (Bit.ite h F g j <| i j).congr
  grind

theorem Codec.Easy.ite {«P» } [DecidablePred «P»] {x y } : L M «k» «P» →
    c.Easy «w» «S» l x → c.Easy «w» «S» m y →
        c.Easy «w» «S» L ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply (Bit.ite h F g j <| i j).congr
  grind

/-- Case analysis. `.pull` is used to formalize the promise of each branch. -/
theorem Bit.by_cases {«P» a } : L M «k» «P» → (Bit «w» F S.pull Subtype.val l fun s :
    {s // «P» s} => a s.val) → (Bit «w» F S.pull Subtype.val m fun s : {s // ¬ «P» s} => a s.val) →
    L C L a :=
  by
  intro h yes no
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply ite h hy hn |>.congr
  simp_all

local notation "names" => fun h yes no j => Bit.by_cases h F yes j <| no j
theorem Digits.by_cases {«P» x } : L M «k» «P» → (Digits «w» F S.pull Subtype.val l fun s :
    {s // «P» s} => x s.val) → (Digits «w» F S.pull Subtype.val m fun s:
        {s // ¬ «P» s} => x s.val) →
    Digits «w» «S» L x :=
  names

theorem Codec.Easy.by_cases {«P» x } : L M «k» «P» → (c.Easy «w»
    F S.pull Subtype.val l fun s : {s // «P» s} => x s.val) → (c.Easy «w»
    F S.pull Subtype.val m fun s : {s // ¬ «P» s} => x s.val) → c.Easy «w» «S» L x :=
  names
end
/-! ### Structured labels -/
namespace Codec
variable {c : Codec α} {d : Codec β} {x y}
section
variable (h : c.Easy «w» «S» «k» x)
include h

theorem Easy.eq  : c.Easy «w» «S» l y→
    L M M c.len B B «k» l  2 ν s x s = y s :=
  ν g (Test.all ν i h i K eq g i).congr
    k by
  use J w c.inj funext
  grind

theorem Easy.eq_const a : L M M c.len B «k» 2 (x · = a) :=
  h.eq (l:=0) <| .const a
end
section
variable (h : c.Easy «w» «S» «k» x) (hw : c.len ≤ max 4 «w»)
include h hw

/-- Any function can be applied to a value encoded in few bits. -/
theorem Easy.gate (f : FnB α) :
    L C u M c.len «k» J w f x:= (Bit.gate h hw
        <| Function.extend c.val f k false).congr ν s c.inj.extend_apply ..

theorem Easy.gate_test («P» : FnP α) :
    L M u M c.len «k» J w«P»  x  := h.gate hw ν a decide _

theorem Easy.gate_digits (f : FnZ α) :
    Digits «w» «S» u M c.len «k» J w f x := ν j h.gate hw ν a f a |>.testBit j

theorem Easy.gate_easy (f : α → β) :
    d.Easy «w» «S» u M c.len «k» J w f x := ν j h.gate hw ν a d.val ..
end

theorem fast_short (hw : c.len ≤ max 4 «w») : c.Fast «w»  u c.len := by
  constructor
  omega
  apply (Bit.gate  Bit.coord («k»:=0) hw
  ( · ∈ Set.range c.val) K test.congr by simp).mono
  simp
section
variable (h : c.Fast «w» «k»)
include h

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists {«R» } : Test «w» c.src l «R» → Test «w» F coords c.idx
    L F ν «u» E a c.val a = «u» ∧ «R» a :=
  by
  intro g
  obtain ⟨_,hQ,he⟩ := g.bit.extend_src
  apply h.test.and hQ.test |>.congr
  grind

def Fast.check_input («u» : σ → FnB c.idx) (hu : Q i L C 0 J F «u» i) :=
  h.test.rewire hu
end
@[simp] theorem len_word [Finite I] : V word I len = Nat.card I := rfl

theorem fast_word I [Finite I] : word I |>.Fast «w» <| Nat.card I :=
    mk le_rfl Test.const True |>.congr (iff_true_intro ⟨·,rfl⟩ |>.symm)

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem easy_bool_iff {a } : bool.Easy «w» «S» «k» a ↔ L C «k» a :=
 by tauto

theorem fast_bool : bool.Fast «w» 1 := mk len_bool.le Test.const True |>.congr
        ν «u» iff_true_intro ⟨_,funext <| by rintro ⟨⟩; rfl⟩ |>.symm

/-! ### Repacking -/

@[simp] theorem len_equiv (e : β ≃ α) : V c.equiv e len = c.len := rfl
@[simp] theorem len_subtype «p» : V c.subtype «p» len = c.len := rfl

theorem easy_equiv_iff {e } {z : σ → β} :
    V c.equiv e Easy «w» «S» «k» z ↔ c.Easy «w» «S» «k» J w e z := Iff.rfl

theorem Easy.val {«p» } {z } : c.subtype «p» |>.Easy «w» «S» «k» z → c.Easy «w» «S» «k» (z · ) :=
    ν h h
section
variable (h : c.Fast «w» «k»)
include h

theorem Fast.restrict {f : β → α} {hf }
    (g : Test «w» c.src l (· ∈ Set.range f)) :
    c.restrict f hf |>.Fast «w»  L F  := ⟨h.len_le.trans <| by omega,
    h.test_exists g |>.congr k by
  constructor
  rintro ⟨_,ha,⟨b,rfl⟩⟩; use b, ha
  exact fun mk b hb => receipt _ hb mk b rfl⟩

theorem Fast.equiv (e : β ≃ α) : c.equiv e |>.Fast «w» «k» := mk h.len_le h.test.congr ν «u» by
        change «u» ∈ Set.range c.val ↔ «u» ∈ Set.range J W c.val e
        simp

theorem Fast.subtype {«p» } (g : Test «w» c.src l «p») :
    c.subtype «p» |>.Fast «w»  L F  :=
  h.restrict <|  by
  simp_all
end

/-! ### Product -/

@[simp] theorem len_prod : V c.prod d len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

local notation "L" => d.Easy «w» «S» «k»
theorem easy_prod_iff {z } :
    V c.prod d Easy «w» «S» «k» z ↔
      c.Easy «w» «S» «k» J T z ∧ L J X z :=
  by
  use ν h mk J w h .inl J w h .inr
  rintro ⟨h⟩ (i|j)
  tauto
  tauto
section
variable {z } (h : V c.prod d Easy «w» «S» «k» z)
include h

theorem Easy.fst :
    c.Easy «w» «S» «k» J T z := easy_prod_iff.mp h |>.1

theorem Easy.snd :
    L J X z := easy_prod_iff.mp h |>.2
end

theorem Easy.prod {z } (h : c.Easy «w» «S» «k» x) (g : L z) :
    c.prod d |>.Easy «w» «S» «k» ν s (x s, z s) := easy_prod_iff.mpr mk h g

theorem Fast.prod (h : c.Fast «w» «k») (g : d.Fast «w» l) : c.prod d |>.Fast «w»  L F  := by
  constructor
  simp; exact Nat.add_le_add h.len_le g.len_le K trans by omega
  apply ((h.check_input _ k .coord _).and
  <| g.check_input _ k .coord _).congr
  intro
  constructor
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  use (a,b), funext <| Sum.rec F congrFun ha <| congrFun hb
  rintro ⟨⟨⟩,rfl⟩
  tauto

/-! ### Array -/
variable {A : I → Type} {e : Each Codec A}

@[simp] theorem len_pi [Fintype I] : V pi e len = S i V e i len := by
  change Nat.card (Σ i, V e i idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]

theorem easy_pi_iff {z } :
    V pi e Easy «w» «S» «k» z ↔ Q i e i |>.Easy «w» «S» «k» J F z i :=
  ⟨names h i j h mk i j, μ h j h ..⟩

theorem Easy.apply {z } (h : Codec.pi e |>.Easy «w» «S» «k» z) i :
    e i |>.Easy «w» «S» «k» J F z i := easy_pi_iff.mp h i

theorem Fast.pi (h : Q i e i |>.Fast «w» «k») : Codec.pi e |>.Fast «w» <| Nat.card I * u «k» := ⟨by
        let := Fintype.ofFinite 
        rw [len_pi]
        calc
        _ ≤ S _ u «k» := Finset.sum_le_sum Local i h i K len_le.trans by omega
        _ = _ := by simp,
    by
        apply (Test.all ν i h i |>.check_input _ k .coord _).congr
        intro
        constructor
        intro ha
        choose a he using ha
        use a, funext fun mk i j => congrFun F he i j
        rintro ⟨a,rfl⟩ i
        use a i
        rfl⟩

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [ len]

theorem Easy.some (h : c.Easy «w» «S» «k» x) : c.option.Easy «w» «S» «k» ( x ·) := by
  rintro (_|i)
  exact Bit.const true
  tauto
section
variable {z } (h : c.option.Easy «w» «S» «k» z)

include h in
theorem Easy.isSome :
    L C «k» J V z isSome := h <| .inl ()

theorem Easy.of_some  : c.option.Easy «w» «S» «k» ( x ·)→
    c.Easy «w» «S» «k» x := ν h J w h .inr

include h in
theorem Easy.get (g : Q s z s |>.isSome) :
    c.Easy «w» «S» «k» ν s z s K get g s := of_some p h.congr by simp
end

theorem Fast.option (h : c.Fast «w» «k») : c.option.Fast «w»  u M 3 «k»  := by
  constructor
  simp; have := h.len_le; omega
  let v («u» : FnB c.option.idx) i := «u» <| .inr i
  have : Q i Bit «w» _ 0 J F v i := k Bit.coord _
  refine Bit.ite (Bit.coord («k»:=0) <| .inl ()).test X h.check_input v this bit
      (Test.all ν i this i K eq .const («k»:=0) false) |>.test.congr J |>.mono J
  intro «u»
  have eq z : c.option.val z = «u» ↔
  z.isSome = «u» F .inl () ∧ Q i z.elim G Function.const _ false .. = «u» ..
  use ν e ⟨congrFun e <| .inl _, (congrFun e <| .inr ·)⟩
  rintro ⟨e,h⟩
  funext j
  exact Sum.rec G Function.const _ e h j
  cases hu : «u» <| .inl _ <;> simp [ Option.exists, eq, funext_iff, v, hu]
  have : Nat.card c.idx ≤ «k» := h.len_le
  omega

/-! ### Tagged sum -/

theorem Easy.inl (h : c.Easy «w» «S» «k» x) : c.sum d |>.Easy «w» «S» «k» J w Sum.inl x :=
  h.some.prod <| .const none

theorem Easy.inr {z } (h : L z) : c.sum d |>.Easy «w» «S» «k» J w Sum.inr z :=
  (.const none : c.option.Easy ..).prod h.some
namespace Easy
variable {z}
  (h : V c.sum d Easy «w» «S» «k» z)
include h

theorem getLeft? : c.option.Easy «w» «S» «k» J V z getLeft? :=
  by
  apply  h |>.fst.congr
  intro s; cases z s <;> rfl

theorem isLeft : L C «k» J V z isLeft :=
  by
  apply h.getLeft?.isSome.congr
  intro s; cases z s <;> rfl

theorem getLeft (g : Q s z s |>.isLeft) :
    c.Easy «w» «S» «k» ν s z s K getLeft g s := of_some p h.getLeft?.congr by simp

theorem getRight (g : Q s z s |>.isRight) :
    L ν s z s K getRight g s := of_some <| (by
      apply  h |>.snd.congr
      intro s; cases z s <;> rfl : d.option.Easy «w» «S» «k» J V z getRight?).congr <| by simp
end Easy

theorem Fast.sum : c.Fast «w» «k» → d.Fast «w» l → V c.sum d Fast «w» B M 3 B «k» l  5 := by
  intro h g
  apply h.option.prod g.option |>.restrict (l:=1) .. |>.mono
  omega
  have := Easy.id («w»:=«w») («k»:=0) <| c.option.prod d.option
  apply this.fst.isSome.map₂ this.snd.isSome (· != ·)|>.test.congr
  rintro ⟨_|a,_|b⟩ <;> simp
