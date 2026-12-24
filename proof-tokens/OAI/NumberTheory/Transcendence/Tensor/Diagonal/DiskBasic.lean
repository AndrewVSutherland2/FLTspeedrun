import OAI.M226
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
noncomputable section
section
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

open Classical
section
variable {σ α}
abbrev _root_.Signals (σ : Type) := Set <| FnB σ

/-- Available bits (constants are available free of charge). -/
def _root_.Signals.diagonalAvailable («S» : Signals σ)  := «S» ∪ Set.range Local b b

/-- `Makes w S k D`: derive all bits D from S in at most k steps, combining up to
`max 4 w` bits per step. -/
inductive _root_.Nat.Makes «w» : Signals σ → ℕ → Signals σ → Prop
  | stop {«S» «k» D} (h : D ⊆ «S».diagonalAvailable) : Makes «w» «S» «k» D
  | step {«S» «k» D n } (hn : n ≤ Max.max 4 «w»)
      (A : n.Fin → σ → Bool) (hA : Q i A i ∈ «S».diagonalAvailable) (f : (n.Fin → Bool) → Bool)
      (h : Makes «w» G Insert.insert (ν x f (A · x)) «S» «k» D) : Makes «w» «S» u «k» D
section
variable («w» «S» ) («k» )
def _root_.Nat.Bit (b : FnB σ)  := Nat.Makes «w» «S» «k» {b}
def _root_.Nat.Test («P» : FnP σ)  := Nat.Bit «w» «S» «k» J w Decidable.decide «P»

def _root_.Signals.Digits (z : FnZ σ)  :=
  Q i Nat.Bit «w» «S» «k» ν x z x |>.testBit i
end

/-- Binary presentation of a type of legal labels. -/
structure _root_.Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : val.Injective
attribute [instance] Codec.finite

/-- Raw bits. -/
def _root_.coords (I : Type) : Signals <| FnB I := Set.range μ i «u» «u» i
section
variable {β} (c : Codec α)
def _root_.Codec.len  := Nat.card c.idx

/-- Encoder outputs. -/
def _root_.Codec.ofFn (x : σ → α) : Signals σ := Set.range μ i s c.val F x s i
def _root_.Codec.src  := c.ofFn id

/-- Cost per encoded bit of a label-valued function. -/
def _root_.Codec.Easy «w» «S» «k»  (x : σ → α)  :=
  Q i Nat.Bit «w» «S» «k» ν s c.val F x s i

/-- Recognizable presentation at cost `k` and using at most `k` bits. -/
structure _root_.Codec.Fast (c : Codec α) «w» «k»  where
  len_le : c.len ≤ «k»
  test : Nat.Test «w» F coords c.idx «k» (· ∈ Set.range c.val)

/-! ### Codecs -/

def _root_.Codec.word (I : Type) [Finite I] : Codec <| FnB I := .«mk» I id Function.injective_id

def _root_.Codec.bool : Codec Bool := receipt Unit (Local b b) J P h h.congrFun ()

def _root_.Codec.restrict (f : β → α) : f.Injective → Codec β := ν hf receipt c.idx (ν b c.val _)
    c.inj.comp hf
def _root_.Codec.equiv (e : β ≃ α)  := c.restrict _ e.injective
def _root_.Codec.subtype («p» : FnP α) : Codec {a // «p» a} := c.restrict _ Subtype.val_injective

def _root_.Codec.prod (d : Codec β) : Codec <| α × β where
  idx := c.idx ⊕ d.idx
  val «p» := P Sum.elim
  inj _ _ h :=
    Prod.ext w c.inj funext J w h.congrFun .inl w d.inj funext J w h.congrFun .inr

def _root_.Function.Each.codecPi {I : Type} [Finite I] {A : TyOn I} (d : Codec.Each A) : Codec Q
    i A i where
  idx := Σ i, V d i idx
  val x ij := d ij.1 |>.val F x ij.1 ij.2
  inj _ _ h := funext ν i d i K inj funext (congrFun h mk i ·)

def _root_.Codec.option : Codec <| Option α := ⟨Unit ⊕ c.idx, ν x Sum.elim x.isSome G x.elim
    Bool.false c.val, by
    intro x y h
    have  := h.congrFun F .inl ()
    cases x <;> cases y <;> try contradiction
    rfl
    exact congrArg Option.some w c.inj funext J w h.congrFun .inr⟩

def _root_.Codec.sum (d : Codec β)  :=
  by
  apply V c.option.prod d.option restrict G Sum.elim (ν x fee F Option.some x Option.none) ν x fee
      Option.none F Option.some x
  rintro (x|x) (y|y) <;> simp
end

def _root_.LE.le.finBit_hi {m i } (x : m.Fin) (hi : Nat.clog 2 m ≤ i) :=
  Nat.testBit_lt_two_pow F x.isLt.trans_le G Nat.clog_le_iff_le_pow (by decide) hi

def _root_.Nat.codecFin m : Codec <| Fin m where
  idx := Fin _
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i <| Nat.clog 2 m
    rename_i hi
    exact h.congrFun mk i hi
    rename_i hi
    rw [hi.finBit_hi x, hi.finBit_hi y]
def _root_.Codec.tiny α [Finite α]  := Nat.codecFin _ K equiv Finite.equivFin α
abbrev _root_.Nat.Signed n := {z : ℤ // z.natAbs ≤ J B n}

theorem _root_.testBit_hi {x : ℤ} {n i } : x.natAbs ≤ J B n → n < i → x.testBit i = Decidable.decide
    (x < 0) := by
  intro hx hi
  have := hx.trans_lt <| Nat.pow_lt_pow_right (by decide) hi
  cases x
  exact this.testBit_lt_two_pow
  rename_i x
  simp [Int.testBit, Nat.testBit_lt_two_pow (by omega : x < J B i)]

def _root_.Nat.codecSigned n : Codec <| Nat.Signed n := ⟨Fin _, μ z i z.val.testBit i, by
    -- Recover the sign from the last bit and the magnitude from the low bits.
    let decode («u» : Fin B n 2 → Bool) : ℤ :=
      if «u» <| Fin.last _ then .negSucc <| Nat.ofBits (! «u» ·) else Nat.ofBits «u»
    have left (x : n.Signed) : decode (x.val.testBit ·) = x.val := by
      obtain ⟨x|x,hx⟩ := x
      all_goals
        have : OVal J B n
        apply Nat.pow_pos
        decide
        have : x < J B  u n
        simp at hx; omega
        simp [decode, Int.testBit, this.testBit_lt_two_pow, Nat.ofBits_testBit,
          w Nat.mod_eq_of_lt this.trans Res Nat.pow_lt_pow_right]
    exact names x y h Subtype.ext <| left x K symm.trans congrArg decode h R left y⟩
def _root_.Codec.finite_dom (c : Codec α) := Finite.of_injective c.val c.inj
instance (n ) : Finite <| Nat.Signed n := n.codecSigned.finite_dom

/-! ### Monotonicity and composition -/

variable {«S» D «E» : Signals σ} {«w» «k»}

theorem _root_.LE.le.available_sup : «S» ⊆ D.diagonalAvailable → «S».diagonalAvailable ⊆
    D.diagonalAvailable := by
  rintro h b (hb|hb)
  grind
  tauto

theorem _root_.available_insert A (b : FnB σ) :
    Signals.diagonalAvailable G Insert.insert b A = Insert.insert b A.diagonalAvailable := by
  ext
  simp only [Signals.diagonalAvailable, Set.mem_union, Set.mem_insert_iff, or_assoc]
section
variable (h : Nat.Makes «w» «S» «k» D)

def _root_.Nat.Makes.weaken {w' k' S' D' } : «w» ≤ w' → «S» ⊆ S'.diagonalAvailable → «k» ≤ k' →
    D' ⊆ D ∪ S'.diagonalAvailable → w'.Makes S' k' D' :=
  by
  intro hw hs hk hd
  induction h generalizing k' S'
  rename_i hd₀
  exact .stop F hd.trans G Set.union_subset F hd₀.trans hs.available_sup eK Set.Subset.refl
  rename_i hn A hA f _ ih
  obtain _|k' := k'
  omega
  apply Nat.Makes.step w hn.trans le_rfl.max_le_max hw A J w hs.available_sup hA f
  apply ih _ hk.le_of_succ_le_succ
  grind [available_insert]
  simp_all [available_insert, Set.insert_subset_insert]

include h in
def _root_.Nat.Makes.mono {k' } (hk : «k» ≤ k') :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

include h in
def _root_.Nat.Makes.more {S' } (hs : «S» ⊆ S') :=
  h.weaken le_rfl F hs.trans Set.subset_union_left le_rfl Set.subset_union_left

include h in
def _root_.Nat.Makes.sub (he : «E» ⊆ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl <| he.trans Set.subset_union_left

include h in
theorem _root_.Nat.Makes.keep : «w».Makes «S» «k» <| «S» ∪ D :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    <| Set.union_subset F Set.subset_union_left.trans Set.subset_union_right Set.subset_union_left

theorem _root_.Nat.Makes.trans {k' } : «w».Makes «S» «k» D → «w».Makes D k' «E» → «w».Makes «S» B
    «k» k' «E» := by
  intro h g
  induction h
  rename_i hs
  exact g.weaken le_rfl hs Res Nat.le_add_left Set.subset_union_left
  rename_i hn A hA f _ ih
  simpa  [Nat.succ_add] using Nat.Makes.step hn A hA f <| ih g

include h in
theorem _root_.Nat.Makes.union {k' } (g : «w».Makes «S» k' «E») : «w».Makes «S» B «k» k' <| D ∪ «E»
    :=
  h.keep.trans <|
      g.more Set.subset_union_left K keep.sub Set.union_subset_union_left _ Set.subset_union_right

include h in
theorem _root_.Nat.Makes.bit {b } : b ∈ D → «w».Bit «S» «k» b :=
    ν hb h.sub <| Set.singleton_subset_iff.mpr hb
end
/-! ### Monotonicity for per-bit forms

For per-bit forms, weaken cost or arity, change inputs, and introduce constants. -/
section
variable {b}
section
variable (h : Nat.Bit «w» «S» «k» b)
include h
theorem _root_.Nat.Bit.mono {k' } : «k» ≤ k' → «w».Bit «S» k' b := ν hk Nat.Makes.mono h hk

end

theorem _root_.Bool.bitConst a : Nat.Bit «w» «S» «k» k a :=
  Nat.Makes.stop w Set.singleton_subset_iff.mpr .inr mk a rfl

theorem _root_.Nat.Bit.congr (h : «w».Bit «S» «k» b) {b' } (he : Q s b s = b' s) : Nat.Bit «w» «S»
    «k» b' :=
  funext he ▸ h

theorem _root_.Nat.Bit.input : b ∈ «S» → Nat.Bit «w» «S» «k» b := ν hb Nat.Makes.stop w
    Set.singleton_subset_iff.mpr .inl
    hb
theorem _root_.Nat.Bit.coord {I } i : Nat.Bit «w» F coords I «k» (· i) := Nat.Bit.input mk i rfl
end
section
variable {«P»}
  (h : Nat.Test «w» «S» «k» «P»)

include h in
theorem _root_.Nat.Test.mono {k' } : «k» ≤ k' → «w».Test «S» k' «P» := ν hk Nat.Bit.mono h hk
theorem _root_.Nat.Test.const «p» : «w».Test «S» «k» k «p» := Bool.bitConst _

def _root_.Nat.Test.congr {«Q» } (he : Q s «P» s ↔ «Q» s) : «w».Test «S» «k» «Q» :=
  funext J w propext he ▸ h

def _root_.Nat.Test.bit [DecidablePred «P»] : «w».Bit «S» «k» J w Decidable.decide «P» :=
  by
  apply Nat.Bit.congr h
  simp
end

theorem _root_.Nat.Bit.test {b } : «w».Bit «S» «k» b → Nat.Test «w» «S» «k» (b · = Bool.true) := by
  intro h
  apply h.congr
  simp
section
variable {x}
  (h : «S».Digits «w» «k» x)

include h in
theorem _root_.Signals.Digits.mono {k' } : «k» ≤ k' → «S».Digits «w» k' x := ν hk ν i h i |>.mono hk

theorem _root_.Int.digitsConst a : «S».Digits «w» «k» k a := k Bool.bitConst _

def _root_.Signals.Digits.congr {y } (he : Q s x s = y s) : «S».Digits «w» «k» y :=
  funext he ▸ h
end
section
variable {c : Codec α} {x}
  (h : c.Easy «w» «S» «k» x)

include h in
theorem _root_.Codec.Easy.mono {k' } : «k» ≤ k' → c.Easy «w» «S» k' x := ν hk ν i h i |>.mono hk

theorem _root_.Codec.idx.const a : c.Easy «w» «S» «k» k a := k Bool.bitConst _

def _root_.Codec.Easy.congr {y } (he : Q s x s = y s) : c.Easy «w» «S» «k» y :=
  funext he ▸ h
end
theorem _root_.Codec.easyId (c : Codec α) : c.Easy
    «w» c.src «k» id := ν i Nat.Bit.input mk i rfl
section
variable {c : Codec α}
  (h : c.Fast «w» «k»)
include h

theorem _root_.Codec.Fast.mono {k' } : «k» ≤ k' → c.Fast «w» k' := ν hk mk F h.len_le.trans hk
    h.test.mono hk

end
end

variable {σ τ α β I : Type}
  {«S» : Signals σ} {«w» «k» l m}

/-! ### Parallel derivations -/

theorem _root_.Nat.Makes.range [Finite I] {a : I → FnB σ} (h : Q i «w».Bit «S» «k» F a i) :
    Nat.Makes «w» «S» M F Nat.card I «k» <| Set.range a := by
  let := Fintype.ofFinite I
  have aux (t : Finset I) : «w».Makes «S» M t.card «k» <| a '' t
  induction t using Finset.induction_on
  exact .stop <| by simp
  rename_i i _ hi ih
  simpa [hi, Nat.add_mul, add_comm] using Nat.Makes.union F h i ih
  simpa  using aux Finset.univ

theorem _root_.Nat.Makes.gateFin {D } (h : «w».Makes «S» «k» D) {n } (hn : n ≤ Max.max 4 «w»)
    (a : n.Fin → FnB σ) (ha : Q i a i ∈ D) (f : FnB _) :
    «w».Bit «S» u «k» ν s f J F a s :=
  h.trans <| .step hn a (by tauto) f p .stop by tauto
section

variable {a b c}
  (h : Nat.Bit «w» «S» «k» a)
include h

theorem _root_.Nat.Bit.map (f : FnB Bool) : «w».Bit «S» u «k» J w f a :=
  by
  apply h.gateFin (n:=1) _ G Function.const _ a _ (f <| · 0)
  omega
  simp

theorem _root_.Nat.Bit.map₂ (g : «w».Bit «S» l b) (f : Bool → FnB Bool) :
    «w».Bit «S» u B «k» l ν s f F a s <| b s :=
  by
  apply Nat.Makes.union h g |>.gateFin  _ ![a, b] _ ν x f F x 0 <| x 1
  omega
  simp

theorem _root_.Nat.Bit.map₃ (g : «w».Bit «S» l b) (i : «w».Bit «S» m c)
    (f : Bool → Bool → FnB Bool) :
    «w».Bit «S» u B B «k» l  m ν s f F a s F b s <| c s :=
  by
  apply Nat.Makes.union h g |>.union i |>.gateFin  _ ![a, b, c] _ ν x f F x 0 F x 1 <| x 2
  omega
  simp [Fin.forall_fin_succ]
theorem _root_.Nat.Bit.not : «w».Bit «S» u «k» (! a ·) := h.map _

theorem _root_.Nat.Bit.eq : «w».Bit «S» l b → «w».Test «S» u B «k» l ν s a s = b s := by
  intro g
  apply h.map₂ g (· == ·)|>.test.congr
  simp
end
section
variable {«P» «Q»}
section
variable (h : «w».Test «S» «k» «P») (g : Nat.Test «w» «S» l «Q»)

def _root_.Nat.Test.map₂ (f : Prop → FnP Prop) :
    «w».Test «S» u B «k» l ν s f F «P» s <| «Q» s :=
  by
  apply (h.bit.map₂ g.bit μ b c Decidable.decide <| f (b = Bool.true) c = Bool.true).test.congr
  simp

theorem _root_.Nat.Test.not : «w».Test «S» «k» «P» → «w».Test «S» u «k» (¬ «P» ·) := by
  intro h
  apply h.bit.not.test.congr
  simp

def _root_.Nat.Test.and :
    «w».Test «S» u B «k» l ν s «P» s ∧ «Q» s := h.map₂ g _

def _root_.Nat.Test.or :
    «w».Test «S» u B «k» l ν s «P» s ∨ «Q» s := h.map₂ g _

include h g in
def _root_.Nat.Test.imp := h.map₂ g (· → ·)

end
variable [Finite I] {«R» : I → σ → Prop} (h : Q i Nat.Test «w» «S» «k» <| «R» i)
include h

theorem _root_.Nat.Test.all :
    «w».Test «S» M F Nat.card I u «k» ν s Q i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, «w».Test «S» M t.card u «k» ν s J Local i t «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa using Nat.Test.const True
  rename_i i _ _ ih
  have := h i |>.and ih; grind

theorem _root_.Nat.Test.ex :
    «w».Test «S» M F Nat.card I u «k» ν s E i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, «w».Test «S» M t.card u «k» ν s ∃ i ∈ t, «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa using Nat.Test.const False
  rename_i i _ _ ih
  have := h i |>.or ih; grind
end

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def _root_.Signals.pull : Signals σ → (τ → σ) → Signals τ := μ «S» f (· ∘ f) '' «S»

theorem _root_.Signals.available_pull «S» (f : τ → σ) :
    Signals.diagonalAvailable F S.pull f = V Signals.diagonalAvailable «S» pull f := by
        simp [Signals.pull, Signals.diagonalAvailable]

theorem _root_.Codec.pull_src (c : Codec σ) (f : τ → σ) : c.src.pull f = c.ofFn f :=
    by simp only [Signals.pull, Codec.src, Codec.ofFn, coords, ← Set.range_comp]; rfl

theorem _root_.Nat.Makes.pull {D } (h : «w».Makes «S» «k» D) (f : τ → σ) :
    Nat.Makes «w» F S.pull f «k» <| D.pull f := by
  induction h
  rename_i hd
  apply Nat.Makes.stop
  rw [Signals.available_pull]
  exact hd.image_mono
  rename_i hn _ ha gate _ ih
  rw [Signals.pull, Set.image_insert_eq] at ih
  apply ih.step hn _ _ gate
  intro i
  rcases ha i with h|⟨b,h⟩
  exact .inl receipt _ h rfl
  rw [← h]
  tauto
def _root_.Nat.Bit.pull {b } (h : Nat.Bit «w» «S» «k» b) (f : τ → σ) := Nat.Makes.pull h f |>.bit
    receipt b rfl rfl

theorem _root_.Codec.Easy.pull {c : Codec α} {x } (h : c.Easy «w» «S» «k» x) (f : τ → σ) :
    c.Easy «w» F S.pull f «k» J w x f := ν i h i |>.pull f
section
variable {c : Codec τ} {y}

/-- Composition. -/
theorem _root_.Nat.Bit.comp {b } : «w».Bit c.src «k» b → c.Easy «w» «S» l y → «w».Bit «S» B M c.len
    l «k» J w b y := by
  intro h g
  have := h.pull y
  rw [c.pull_src] at this
  exact V Nat.Makes.range g trans this

theorem _root_.Nat.Test.comp {«P» } : «w».Test c.src «k» «P» → c.Easy «w» «S» l y → «w».Test «S» B
    M c.len l «k» J w «P» y := μ h g Nat.Bit.comp h g

theorem _root_.Signals.Digits.comp {z } : c.src.Digits «w» «k» z → c.Easy «w» «S» l y → «S».Digits
    «w» B M c.len l «k» J w z y := μ h g ν i h i |>.comp g

theorem _root_.Codec.Easy.comp {d : Codec α} {x } : d.Easy «w» c.src «k» x → c.Easy «w» «S»
    l y → d.Easy «w» «S» B M c.len l «k» J w x y := μ h g ν i h i |>.comp g
end
section
variable [Finite I] {«u» : σ → I → Bool}

theorem _root_.Nat.Test.rewire {«P» } : «w».Test F coords I «k» «P» → (Q i «w».Bit «S» 0 J F «u» i)
    →
    Nat.Test «w» «S» «k» J w «P» «u» :=
  by
  intro h g
  simpa using h.comp (c := Codec.word I) g
end

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem _root_.Nat.Makes.extend {D } (h : «w».Makes «S» «k» D) {f «T» } : «S» ⊆ T.pull f → ∃ «E» :
    Signals τ, Nat.Makes «w» «T» «k» «E» ∧ D ⊆ E.pull f := by
  intro hs
  induction h generalizing «T»
  all_goals have := LE.le.available_sup <| hs.trans Set.subset_union_left
  all_goals rw [Signals.available_pull] at this
  tauto
  rename_i hn a ha gate _ ih
  have hex i := this <| ha i
  choose b hb he using hex
  rw [← funext he] at ih
  let receipt «E» hE hsub :=
    ih («T» := Insert.insert (ν y gate J F b y) «T»)
      <| by rw [Signals.pull, Set.image_insert_eq]; exact Set.insert_subset_insert hs
  use «E», hE.step hn b hb gate

theorem _root_.Nat.Bit.extend {f} {b: FnB τ}: «w».Bit F S.pull f «k» b → E a Nat.Bit «w» «S» «k»
    a ∧ Q t a F f t
    = b t :=
  by
  intro h
  let receipt _ hE hsub := Nat.Makes.extend h <| Set.Subset.refl _
  let receipt a ha he := hsub <| Set.mem_singleton b
  use a, hE.bit ha, he.congrFun
theorem _root_.Codec.coords_pull_val (c : Codec α) : V coords c.idx pull c.val = c.src := by
    simp only [Signals.pull, Codec.src, Codec.ofFn, coords, ← Set.range_comp]; rfl
variable {c : Codec α}

theorem _root_.Nat.Bit.extend_src {b } : «w».Bit c.src «k» b → E a Nat.Bit «w» F coords c.idx «k» a
    ∧ Q x a F c.val x = b x :=
  by
  intro h
  apply Nat.Bit.extend
  rwa [Codec.coords_pull_val]

/-! ### Decisions -/

theorem _root_.Nat.Test.bitIte {«P»} [DecidablePred «P»]
    {a b}: «w».Test «S» «k» «P» → «w».Bit «S» l a →
    «w».Bit «S» m b → Nat.Bit «w» «S»
    u B B «k» l  m ν s if «P» s then a s else b s :=
  by
  intro h g i
  apply h.bit.map₃ g i cond |>.congr
  simp

theorem _root_.Nat.Test.digitsIte {«P»} [DecidablePred
    «P»] {x y}: «w».Test «S» «k» «P» → «S».Digits «w» l x →
    «S».Digits «w» m y →
    «S».Digits «w» u B B «k» l  m ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply X h.bitIte F g j F i j congr
  grind

theorem _root_.Codec.Easy.ite {«P» } [DecidablePred «P»] {x y } : «w».Test «S» «k» «P» →
    c.Easy «w» «S» l x → c.Easy «w» «S» m y →
        c.Easy «w» «S» u B B «k» l m ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply X h.bitIte F g j F i j congr
  grind

/-- Case analysis. `.pull` is used to formalize the promise of each branch. -/
theorem _root_.Nat.Test.bitBy_cases {«P» a } : «w».Test «S» «k» «P» → «w».Bit F S.pull Subtype.val
    l (fun s :
    {s // «P» s} => a s.val) → «w».Bit F S.pull Subtype.val m (fun s : {s // ¬ «P» s} => a s.val) →
    Nat.Bit «w» «S» u B B «k» l  m a :=
  by
  intro h yes no
  let receipt _ hy hy' := yes.extend
  let receipt _ hn hn' := no.extend
  apply X h.bitIte hy hn congr
  simp_all

/-! ### Structured labels -/

variable {c : Codec α} {d : Codec β} {x y}
section
variable (h : c.Easy «w» «S» «k» x)
include h

theorem _root_.Codec.Easy.eq : c.Easy «w» «S» l y → «w».Test «S» M c.len B B «k» l  2 ν s x s = y
    s := ν g (Nat.Test.all ν i h i K eq g i).congr
    k by
  use J w c.inj funext
  tauto

theorem _root_.Codec.Easy.eq_const a : «w».Test «S» M c.len B «k» 2 (x · = a) :=
  h.eq (l:=0) <| Codec.idx.const a
end
section
variable (h : c.Easy «w» «S» «k» x) (hw : c.len ≤ Max.max 4 «w»)
include h hw

/-- Any function can be applied to a value encoded in few bits. -/
theorem _root_.Codec.Easy.gate (f : FnB α) :
    «w».Bit «S» u M c.len «k» J w f x := by
  simpa [Codec.len] using (V Nat.Makes.range h gateFin hw _ (ν i .intro F V Finite.equivFin c.idx
      symm i rfl) ν «u» c.val.extend f Bool.false («u» <| Finite.equivFin _ ·)).congr (ν s
      by simp [c.inj.extend_apply])

theorem _root_.Codec.Easy.gate_test («P» : FnP α) :
    «w».Test «S» u M c.len «k» J w «P» x := h.gate hw ν a Decidable.decide _

theorem _root_.Codec.Easy.gate_digits (f : FnZ α) :
    «S».Digits «w» u M c.len «k» J w f x := ν j h.gate hw ν a f a |>.testBit j

end

theorem _root_.LE.le.fast_short : c.len ≤ Max.max 4 «w» → c.Fast «w» u c.len := by
  intro hw
  constructor
  omega
  simpa [Nat.Test] using (V Nat.Makes.range (Nat.Bit.coord («k»:=0) (I:=c.idx) («w»:=«w»)) gateFin
      hw _ (ν i
      .intro F V Finite.equivFin c.idx symm i rfl) ν «u» Decidable.decide <| («u» <|
          Finite.equivFin _ ·) ∈
      Set.range c.val).mono (k':= u c.len) (by simp)
section
variable (h : c.Fast «w» «k»)
include h

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem _root_.Codec.Fast.test_exists {«R» } : «w».Test c.src l «R» → «w».Test F coords c.idx u B
    «k» l ν «u» E a c.val a = «u» ∧ «R» a :=
  by
  intro g
  let receipt _ hQ he := g.bit.extend_src
  apply h.test.and hQ.test |>.congr
  grind

def _root_.Codec.Fast.check_input («u» : σ → FnB c.idx) (hu : Q i «w».Bit «S» 0 J F «u» i) :=
  h.test.rewire hu
end
@[simp] theorem _root_.Codec.len_word [Finite I] : V Codec.word I len = Nat.card I := rfl

theorem _root_.Codec.fast_word I [Finite I] : Codec.word I |>.Fast «w» <| Nat.card I :=
    mk le_rfl Nat.Test.const True K congr by tauto

@[simp] theorem _root_.Codec.len_bool : Codec.bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem _root_.Codec.easy_bool_iff {a } : Codec.bool.Easy «w» «S» «k» a ↔ «w».Bit «S» «k» a :=
 by tauto

theorem _root_.Codec.fast_bool : Codec.bool.Fast «w» 1 :=
    mk Codec.len_bool.le Nat.Test.const True K congr by tauto

/-! ### Repacking -/

@[simp] theorem _root_.Codec.len_equiv (e : β ≃ α) : V c.equiv e len = c.len := rfl
@[simp] theorem _root_.Codec.len_subtype «p» : V c.subtype «p» len = c.len := rfl

theorem _root_.Codec.Easy.val {«p» } {z } :
    c.subtype «p» |>.Easy «w» «S» «k» z → c.Easy «w» «S» «k» J V z val := ν h h
section
variable (h : c.Fast «w» «k»)
include h

theorem _root_.Codec.Fast.restrict {f : β → α} {hf } : «w».Test c.src l (· ∈ Set.range f) → X
    c.restrict f hf
    Fast «w» u B «k» l := ν g ⟨h.len_le.trans <| by omega,
    h.test_exists g |>.congr k by
  constructor
  rintro ⟨_,ha,⟨b,rfl⟩⟩; tauto
  intro mk b hb
  tauto⟩

theorem _root_.Codec.Fast.equiv (e : β ≃ α) : c.equiv e |>.Fast «w» «k» := mk h.len_le h.test.congr
    ν «u» by
        change «u» ∈ Set.range c.val ↔ «u» ∈ Set.range J W c.val e
        simp

theorem _root_.Codec.Fast.subtype {«p» } :
    «w».Test c.src l «p» → V c.subtype «p» Fast «w» u B «k» l := k
    h.restrict
    <| by simp_all
end

/-! ### Product -/

@[simp] theorem _root_.Codec.len_prod : V c.prod d len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem _root_.Codec.easy_prod_iff {z } :
    V c.prod d Easy «w» «S» «k» z ↔
      c.Easy «w» «S» «k» J T z ∧ d.Easy «w» «S» «k» J X z :=
  Sum.forall
section
variable {z } (h : V c.prod d Easy «w» «S» «k» z)
include h

theorem _root_.Codec.Easy.fst :
    c.Easy «w» «S» «k» J T z := Codec.easy_prod_iff.mp h

theorem _root_.Codec.Easy.snd :
    d.Easy «w» «S» «k» J X z := Codec.easy_prod_iff.mp h
end

theorem _root_.Codec.Easy.prod {z } : c.Easy «w» «S» «k» x → d.Easy «w» «S» «k» z → V c.prod d Easy
    «w» «S» «k»
    (ν s (x s, z s)) := μ h g Codec.easy_prod_iff.mpr mk h g

theorem _root_.Codec.Fast.prod : c.Fast «w» «k» → d.Fast «w» l → V c.prod d Fast «w» u B «k» l := by
  intro h g
  constructor
  simp; exact Nat.add_le_add h.len_le g.len_le K trans by omega
  apply ((h.check_input _ k .coord _).and
  <| g.check_input _ k .coord _).congr
  intro
  constructor
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  use fee a b, funext G Sum.rec ha.congrFun hb.congrFun
  rintro ⟨⟨a,b⟩,rfl⟩
  tauto

/-! ### Array -/
variable {A : I → Type} {e : Codec.Each A}

@[simp] theorem _root_.Codec.len_pi [Fintype I] : e.codecPi.len = S i V e i len := by
  change Nat.card (Σ i, V e i idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]

theorem _root_.Codec.easy_pi_iff {z } :
    e.codecPi.Easy «w» «S» «k» z ↔ Q i e i |>.Easy «w» «S» «k» J F z i :=
  ⟨names h i j h mk i j, fun h mk i j => h ..⟩

def _root_.Codec.Easy.apply {z } (h : e.codecPi.Easy «w» «S» «k» z) i := Codec.easy_pi_iff.mp h i

theorem _root_.Codec.Fast.pi (h : Q i e i |>.Fast «w» «k») : e.codecPi.Fast «w» <| Nat.card I * u
    «k» := ⟨by
        let := Fintype.ofFinite I
        rw [Codec.len_pi]
        calc
        _ ≤ S _ u «k» := Finset.sum_le_sum Local i h i K len_le.trans by omega
        _ = _ := by simp,
    by
        apply (Nat.Test.all ν i h i |>.check_input _ k .coord _).congr
        intro
        constructor
        intro ha
        choose a he using ha
        use a, funext <| fun mk i j => he i j
        rintro ⟨a,rfl⟩ i
        tauto⟩

/-! ### Option -/

@[simp] theorem _root_.Codec.len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [ Codec.len]

theorem _root_.Codec.Easy.some : c.Easy «w» «S» «k» x → c.option.Easy «w» «S» «k» J w Option.some
    x := by
  intros
  rintro (_|i)
  exact Bool.true.bitConst
  tauto
section
variable {z } (h : c.option.Easy «w» «S» «k» z)

include h in
theorem _root_.Codec.Easy.isSome :
    «w».Bit «S» «k» J V z isSome := h <| .inl ()

theorem _root_.Codec.Easy.of_some : c.option.Easy «w» «S» «k» J w Option.some x → c.Easy «w» «S»
    «k» x := ν h
    J w h .inr

end

theorem _root_.Codec.Fast.option : c.Fast «w» «k» → c.option.Fast «w» u M 3 «k» := by
  intro h
  constructor
  simp
  have := h.len_le
  omega
  let v («u» : FnB c.option.idx) i := «u» <| .inr i
  have : Q i «w».Bit _ 0 J F v i := k Nat.Bit.coord _
  refine Nat.Test.bitIte (Nat.Bit.coord («k»:=0) F .inl ()).test X h.check_input v this bit
      (Nat.Test.all ν i this i K eq Bool.false.bitConst («k»:=0)).bit |>.test.congr J |>.mono J
  intro «u»
  have eq z : c.option.val z = «u» ↔
  z.isSome = «u» F .inl () ∧ Q i z.elim G Function.const _ Bool.false .. = «u» ..
  rw [funext_iff]
  apply Sum.forall.trans
  tauto
  cases hu : «u» <| .inl _ <;> simp [ Option.exists, eq, funext_iff, v, hu]
  have : Nat.card c.idx ≤ «k» := h.len_le
  omega

/-! ### Tagged sum -/

theorem _root_.Codec.Easy.inl : c.Easy «w» «S» «k» x → V c.sum d Easy «w» «S» «k» J w Sum.inl x
    := ν h
    h.some.prod <| Codec.idx.const Option.none

theorem _root_.Codec.Easy.inr {z } (h : d.Easy «w» «S» «k» z) : c.sum d |>.Easy «w» «S» «k»
    J w Sum.inr z :=
  (Codec.idx.const Option.none : c.option.Easy ..).prod h.some
section
variable {z}
  (h : V c.sum d Easy «w» «S» «k» z)
include h

theorem _root_.Codec.Easy.getLeft? : c.option.Easy «w» «S» «k» J V z getLeft? :=
  by
  apply Iff.rfl.mp h |>.fst.congr
  intro s; cases z s <;> rfl

theorem _root_.Codec.Easy.isLeft : «w».Bit «S» «k» J V z isLeft :=
  by
  apply h.getLeft?.isSome.congr
  intro s; cases z s <;> rfl

end

theorem _root_.Codec.Fast.sum : c.Fast «w» «k» → d.Fast «w» l → V c.sum d Fast «w» B M 3 B «k» l  5
    := by
  intro h g
  apply h.option.prod g.option |>.restrict (l:=1) .. |>.mono
  omega
  have := Codec.easyId («w»:=«w») («k»:=0) <| c.option.prod d.option
  apply this.fst.isSome.map₂ this.snd.isSome (· != ·)|>.test.congr
  rintro ⟨_|a,_|b⟩ <;> simp
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# TensorPrice: stretching sites, price extension.

We can insert sites and bound the extended price by the
average cost for two ways of moving the sites back.
-/

section

open Pointwise

lemma _root_.TensorPrice.Price.stretch_finite {«K» «S» S' I : Type} [Field «K»] [Fintype I]
    [Nonempty
    I] («p» : TensorPrice.Price «K» «S») i (f : I → S' → «S») (hf : Q j Function.LeftInverse F f j
        i)
    (t : FnR I) (ht : Q j Z t j) (hone : S j t j = 1) [Finite S'] :
    ∃ q : TensorPrice.Price .., q.pull i = «p» ∧
      Q x q x ≤ S j t j * «p» G Function.objMap F f j x := by
  let r x := S j t j * «p» G Function.objMap F f j x
  let L m b := E A i.menuMap A = m ∧ p.pay A = b
  let U (m : TensorPrice.Menu ..) b := J Local x m r x ≤ b
  have up {x} h : U G Not.menuSingle x h <| r x
  intro
  simp_all
  let mk v receipt hv he hb:= TensorPrice.Menu.compatible.extend TensorPrice.Menu.coin_unit F up
      TensorPrice.coin_ne T ⟨receipt 1 eK map_one
      p.pay_one,
      by
        rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
        simpa  [r,Function.objMap_map, ν j V hf j id,TensorPrice.Obj.map_id,←
            Finset.sum_mul,hone] using p.le_pay hx,
      by
        rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨«B»,rfl,rfl⟩
        exact receipt _ (by simp) p.pay_mul ..,
      by
        rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
        apply le_trans _ <| add_le_add G ha x hx <| hb y hy
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum Local j J
        simpa  [map_mul, mul_add] using mul_le_mul_of_nonneg_left Res p.mul_le <| ht j,
      by
        rintro _ _ _ _ ha hb x (h|h)
        exact le_max_of_le_left <| ha x h
        exact le_max_of_le_right <| hb x h⟩ F L.Constraints U <| by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    have auxLemma (c : FnR I) : E j c j ≤ S l t l * c l
    let mk j hj := Finite.exists_min c
    use j
    simpa [← Finset.sum_mul,hone] using Finset.sum_le_sum (s := Finset.univ) Local l
        mul_le_mul_of_nonneg_left F hj l F ht l
    intro hb h
    unfold U r at hb
    let «W» := Finset.univ.sup' Finset.univ_nonempty ν j Function.menuMap F f j Y
    have mem j y (hy : y ∈ Y) : Function.objMap F f j y ∈ «W» :=
      (Finset.le_sup' _ F Finset.mem_univ j : _ ≤ «W») (by tauto)
    let «M» := p.pay «W»
    apply Tensor.Tropical.le_of_amortized «M»
    intro «k» hk
    -- Z = cheap k-bundles
    rw [← p.pay_pow]
    let «Z» := {x | x ∈ «W»^«k» ∧ «p» x ≤ «k»*b+«M»}
    suffices H : TensorPrice.Menu.R _ receipt «Z» («W»^«k» |>.finite.subset
      μ _ hx hx.1) by
        let receipt y hy z := Y.live
        obtain ⟨j,hj⟩ := auxLemma _
        refine receipt _ ⟨mem j y hy |>.pow_mem_pow (n := «k»),J⟩ by simp_all
        simp
        exact mul_le_mul_of_nonneg_left F hj.trans (by simp_all) (by
            positivity) R le_add_of_nonneg_right eK p.pay_nonneg from
      p.pay_tx H R p.pay_le.mpr μ _ hx hx.2
    have g (m : ℕ) y (hy : y ∈ J G (Y : Set _) «k»^m) : E j Function.objMap F f j y ∈ «Z»^m := by
      rw [← pow_mul] at hy
      obtain ⟨«w»,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
      obtain ⟨j,hj⟩ := auxLemma ν j S l «p» G Function.objMap _ F «w» l
      simp_rw [Finset.mul_sum] at hj
      -- transpose averages, infer one cheap retraction for this word
      rw [Finset.sum_comm] at hj
      let := (Function.objMap F f j <| «w» ·)
      let cost l := «p» F this l
      have hw' l : cost l ∈ Set.Icc 0 «M» := mk eK p.nonneg p.le_pay <| by tauto
      have h := hj.trans <| Finset.sum_le_sum (g := ν _ b) (by tauto)
      simp at h
      obtain _|«k» := «k»
      omega
      let e := X Equiv.prodComm m.Fin F Fin u «k» trans w finProdFinEquiv.trans Tuple.sort cost
      have he i : S l cost F e fee i l ≤ (u «k» : ℕ)*b + «M» := by
        have dif i' : S j cost F e fee i j ≤ S j cost F e fee i' j + «M»
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ _]
        apply add_le_add w (Finset.sum_le_sum Local j J).trans le_add_of_nonneg_left (by grind)
        grind
        apply Tuple.monotone_sort cost
        change i.val + m*j.val ≤ i'.val + m*u j.val
        grind
        rw [← mul_le_mul_iff_right₀ F Nat.cast_pos.mpr i.isLt.zero_lt_of_lt]
        have := Finset.sum_le_sum (s := Finset.univ) Local i' dif i'
        simp [Finset.sum_add_distrib, Fintype.sum_prod_type _ |>.symm.trans <| e.sum_comp _] at this
        grind
      -- split into cheap k-bundles
      use j, Set.mem_pow_iff_prod.mpr receipt _ (ν «u» mk F Set.mem_pow_iff_prod.mpr (by tauto)
          p.prod_le .. R he «u») J
      rw [map_prod]
      exact Fintype.prod_prod_type _ |>.symm.trans <| e.prod_comp _
    have h := h.pow «k»
    erw [← Set.image_pow] at h
    intro «T» _ _ r m x hx s z hr
    let d : «T» → I → «T» := Local a a
    let ev j (a : I → «T») := a j
    have hed j : Function.LeftInverse F ev j d := k rfl
    let b  := μ s j r <| f j s
    have := hr.map d
    simp at this
    intro c ε he
    let mk A receipt hf ha t := h _ b m _ (by
      rw [← Set.image_pow] at hx
      simp only [← Set.image_pow]
      obtain ⟨x,hx,rfl⟩ := hx
      refine receipt _ (receipt x hx rfl) J
      rw [Function.objMap_map,Function.objMap_map,
        show b ∘ i = d ∘ r from by grind]) _ _ this c ε he
    use A.pre d, hf.finite_pre F hed Classical.ofNonempty, J
    filter_upwards [t] with n tn
    rw [← map_pow] at tn
    exact tn.word_unmap F hed Classical.ofNonempty
    intro _ hx
    let receipt «w» hw «k» := ha hx
    rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
    obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
    let mk j hj := P g hy
    have := k.map F ev j
    simp [Function.objMap_map, V hed j id,TensorPrice.Obj.map_id] at this
    rw [show ev j ∘ b = r ∘ f j from rfl, ← Function.objMap_map] at this
    refine receipt _ J this
    rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
    exact Set.mul_mem_mul rfl receipt _ hj rfl
  obtain ⟨q,rfl⟩ := hv.of_tropical
  use q
  constructor
  ext x
  by_cases h : x = 0
  simp_all
  simpa using q.pay_pull i F h.menuSingle x R P he receipt _ rfl rfl
  intro this
  by_cases z : this = 0
  simp_all
  rw [← q.pay_single z]
  grind

end
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

section

open unitInterval

variable {«K» «S» «T»} [Field «K»]
lemma _root_.TensorPrice.Price.geodesicPull_id («p» : TensorPrice.Price «K» «S») :
    p.pull id = «p» := by
  ext; rw [TensorPrice.Price.pull_apply, TensorPrice.Obj.map_id]

-- 5
-- 5

/-- The distance map is proper even on infinite site sets. -/
theorem _root_.Schanuel.Cube.Geodesic.proper : IsProperMap (TensorPrice.Price.d : TensorPrice.Price
    «K» «S» → WireGeometry.Distance «S») := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi k continuous_pi k TensorPrice.Obj.continuous_eval _, J⟩
  intro l d hd
  let D a b := d a b + 1
  have h a b := tendsto_pi_nhds.mp G tendsto_pi_nhds.mp hd a b w ge_mem_nhds lt_add_one _
  let f := @id G TensorPrice.Price «K» «S»
  have lim x : E v Filter.Tendsto J F f x l F nhds v := by
    let receipt «M» s hM := D.priceBound x
    have : tail i l J Local a s J Local b s V f i d a b ≤ D .. :=
      V Filter.eventually_all_finset _ mpr Local a Filter.eventually_all_finset _ K mpr by tauto
    let receipt v _ «k» := CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds (s :=
        Set.Icc 0 «M») eK l.map w
        Filter.le_principal_iff.mpr this.mono μ i hi ⟨f i |>.nonneg _,hM _ hi⟩
    tauto
  choose v hv using lim
  have : Filter.Tendsto _ T l F Filter G TensorPrice.Price «K» «S» F nhds v := tendsto_pi_nhds.mpr
      hv
  exact ⟨mk v TensorPrice.Price.closed.mem_of_tendsto this p Filter.Eventually.of_forall by grind,
    show Filter.Tendsto id _ _ from tendsto_subtype_rng.mpr this⟩

-- 8

section
variable [Finite «S»] [Nonempty «S»]
/-- Stretch, with incidence conclusion. -/
theorem _root_.TensorPrice.Price.geodesicStretch [Finite
    «T»] [Nonempty «T»]
    «p» i (f g : «T» → «S»)
    (hf : f.LeftInverse i) (hg : g.LeftInverse i) {t } : t ∈ Set.Icc 0 1 → ∃ q :
        TensorPrice.Price «K» «T», q.pull i = «p» ∧
      (Q x q x ≤ C 1 t * «p» F f.objMap x + t * «p» F g.objMap x) ∧
      Q z q.d.wireGeometryBetween w i f z w i g z z t := by
  intro ht
  let receipt q eq h := p.stretch_finite i (cond · f g) (by grind) (cond · (1-t) t) (by grind) <|
      by simp
  simp at h
  use q, eq, h
  intro z
  have d x y : q.d x y ≤ C 1 t*p.d F f x .. + t*p.d F g x ..
  rw [← TensorPrice.Price.d_pull, ← TensorPrice.Price.d_pull]
  tauto
  let localVal := i <| f z
  have a := d localVal z
  have b := d z w i g z
  have : q.d .. = p.d F f z F g z
  rw [← TensorPrice.Price.d_pull, eq]
  rw [hf, hg, p.wirelaws.self] at a b
  have := q.wirelaws.triangle localVal z w i g z
  grind [Function.wireGeometryBetween]

def _root_.Schanuel.Cube.Geodesic.family «K» [Field «K»] : WireGeometry.Family :=
    ⟨fun {«S»} _ _ d => ∃
    «p» : TensorPrice.Price «K» «S», p.d = d,
    J P _ Schanuel.Cube.Geodesic.proper.isClosed_range,
    by
        rintro _ _ _ _ _ _ _ ⟨«p», rfl⟩ f
        exact mk _ funext ν a funext ν b TensorPrice.Price.d_pull ..,
    by
        rintro _ _ _ _ ⟨«p», rfl⟩ s hs
        exact mk G p.scale s hs.le rfl,
    by
        rintro _ _ _ _ ⟨«p», rfl⟩ a b t ht
        let receipt q e mk _ h :=
            p.geodesicStretch Option.some (·.getD a) (·.getD b) J k rfl J k rfl ht
        specialize h Option.none
        use q.d, .intro q rfl
        constructor
        rw [← e]
        symm
        exact funext ν a funext ν b TensorPrice.Price.d_pull ..
        assumption,
    by
        rintro _ _ _ _ ⟨«p», rfl⟩
        exact p.wirelaws⟩

/-! ### Compactness construction of geodesic hulls

The price on the term space will supply both the metric realizations used
in sector comparison and the price-preserving CAT hull for amplification.
-/

inductive _root_.Schanuel.Cube.Geodesic.Term («S» : Type)
| leaf (s : «S»)
| join (a b : Term «S») (t : I)

def _root_.Schanuel.Cube.Geodesic.Term.height : Schanuel.Cube.Geodesic.Term «S» → ℕ
  | .leaf _ => 0
  | .join a b _ => Max.max a.height b.height + 1

def _root_.Schanuel.Cube.Geodesic.Term.geodesicRequest «K» [Field «K»] :
    Schanuel.Cube.Geodesic.Term «S» → Set G TensorPrice.Price «K» F Schanuel.Cube.Geodesic.Term «S»
  | .leaf _ => Set.univ
  | .join a b t => {q | q.d.wireGeometryBetween a b G a.join b t t}

lemma _root_.TensorPrice.Price.segments «p» :
    ∃ («X» : Type) (_ : MetricSpace «X») (q : TensorPrice.Price «K» «X») (f : «S» → «X»),
      q.d = Dist.dist ∧ q.pull f = «p» ∧ ∀ (a b : «X») (t : I),
          E z Dist.dist.wireGeometryBetween a b
          z t := by
  have auxLemma (v : Schanuel.Cube.Geodesic.Term «S») : IsClosed F v.geodesicRequest «K»
  cases v
  exact isClosed_univ
  apply IsClosed.inter <;> exact isClosed_eq eK TensorPrice.Obj.continuous_eval w
      continuous_const.mul TensorPrice.Obj.continuous_eval _
  let mk «M» hM := V Set.finite_range p.d.uncurry bddAbove
  obtain ⟨q, ⟨-, he⟩, req⟩:= V V TensorPrice.Price.compact _ inter_right G isClosed_eq
      Schanuel.Cube.Geodesic.Term.leaf.continuous_pull continuous_const inter_iInter_nonempty _
      auxLemma ν s by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ : ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q :
        TensorPrice.Price ..) (f : Schanuel.Cube.Geodesic.Term «S» → A),
      (Q x Q y q.d x y ≤ «M») ∧ q.pull J W f Schanuel.Cube.Geodesic.Term.leaf = «p» ∧
      J Local v s q.pull f ∈ v.geodesicRequest «K»
    induction s using Finset.strongInductionOn
    rename_i s ih
    rcases s.eq_empty_or_nonempty with rfl|hne
    let : Schanuel.Cube.Geodesic.Term «S» → «S»
      | .leaf i => i
      | _ => Classical.arbitrary «S»
    use «S», inferInstance, inferInstance, «p», this, μ x y hM <| by tauto,
        p.geodesicPull_id
    simp
    let receipt v hv hmax := s.exists_max_image Schanuel.Cube.Geodesic.Term.height hne
    let receipt A _ receipt _ q mk this receipt hq he req := ih _ hv.erase_ssubset
    cases v
    use A, inferInstance, inferInstance, q, this, hq, he
    grind [Schanuel.Cube.Geodesic.Term.geodesicRequest]
    rename_i a b t
    let v := a.join b t
    let mk q' receipt e h' bet := q.geodesicStretch Option.some (·.getD F this a) (·.getD F this
        b) J k rfl J k rfl t.2
    let g «u» := if «u» = v then Option.none else Option.some <| this «u»
    refine receipt _ inferInstance receipt inferInstance q' receipt g (μ x y J) mk J J
    refine le_trans eK h' J
    let d h := q.pull h |>.d x y
    change C 1 t * d _ + t*d _ ≤ «M»
    simp [d]
    exact convex_Iic «M» Res hq Res hq F sub_nonneg.mpr t.2.2 t.2.1 Res sub_add_cancel
    rw [show g ∘ Schanuel.Cube.Geodesic.Term.leaf = Option.some ∘ this ∘
        Schanuel.Cube.Geodesic.Term.leaf by ext; simp [g], TensorPrice.Price.pull_comp, e, he]
    rintro (_|⟨x,y,_⟩) hw
    trivial
    have : u Res Max.max ≤ v.height := hmax _ hw
    simp [Schanuel.Cube.Geodesic.Term.geodesicRequest, Function.wireGeometryBetween, g, show x ≠
        v by grind, show y ≠ v by grind]
    split
    have := bet Option.none
    grind [Function.wireGeometryBetween]
    rename_i hh
    simpa [Schanuel.Cube.Geodesic.Term.geodesicRequest,←
        e,Function.wireGeometryBetween] using req _ <| Finset.mem_erase.mpr mk hh hw
    rw [TensorPrice.Price.pull_comp] at he
    exact receipt _ ⟨μ x y q.d_pull .. |>.le.trans Res hq, he⟩ Set.mem_iInter₂.mpr req
  let := q.wirelaws.space
  let := @SeparationQuotient.mk F Schanuel.Cube.Geodesic.Term «S» _
  choose g hg using show this.Surjective from SeparationQuotient.surjective_mk
  have iso x y : q.d .. = Dist.dist F this x F this y := rfl
  refine ⟨_, inferInstance, q.pull g, this ∘ Schanuel.Cube.Geodesic.Term.leaf, by
    funext
    simp_all, J, names x y t J⟩
  rw [← TensorPrice.Price.pull_comp, ← he]
  apply TensorPrice.Price.ext
  intro z
  obtain ⟨r,rfl⟩ := z.exists_rep
  have mov := q.move r r.lay.finite_supp.toFinset <| by simp
  have h i := dist_self F this i
  apply le_antisymm
  simpa [iso, hg, h] using mov (g ∘ this ∘ Schanuel.Cube.Geodesic.Term.leaf)
      Schanuel.Cube.Geodesic.Term.leaf
  simpa [iso, hg, h] using mov Schanuel.Cube.Geodesic.Term.leaf (g ∘ this ∘
      Schanuel.Cube.Geodesic.Term.leaf)
  rw [← hg x, ← hg y]
  use this <| Schanuel.Cube.Geodesic.Term.join F g x F g y t
  exact Set.mem_iInter.mp req Res Schanuel.Cube.Geodesic.Term.join

instance : WireGeometry.Family.Realizable <| Schanuel.Cube.Geodesic.family «K» where
  embed := by
    rintro _ _ _ _ ⟨«p», rfl⟩
    obtain ⟨«X», _, q, f, e, rfl, seg⟩ := p.segments
    use «X», inferInstance, f, ν g by
      use q.pull g
      funext
      rw [TensorPrice.Price.d_pull,e]
      rfl
    simp_all

end
lemma _root_.TensorPrice.Price.space_of_segments
    [MetricSpace «S»] («p» : TensorPrice.Price «K» «S») (e : p.d = Dist.dist)
    (h : ∀ (a b : «S») (t : I), E c Dist.dist.wireGeometryBetween a b c t) : CAT.Space «S» where
  wires := e ▸ p.wirelaws
  segment a b t := by
    let mk c hc := h a b t
    use c, hc
    intro z
    let  := ![a, b, c, z]
    rw [dist_comm .., dist_comm z a, dist_comm z b, mul_comm _ T t ℝ]
    exact WireGeometry.Family.good.comparisons («I» := Fin 4) («F» := Schanuel.Cube.Geodesic.family
        «K») (x := 0) (y := 1) (o := 2) (mk _ by
      funext
      rw [TensorPrice.Price.d_pull,e] : Schanuel.Cube.Geodesic.family
      «K» |>.good μ i j Dist.dist F this i <| this j) t.2 hc 3 |>.1

/-! ### Joint convexity of price -/

theorem _root_.TensorPrice.Price.geodesicJoint («p» : TensorPrice.Price
    ..) (a b c : «S» → «T») {t } (ht : t ∈ Set.Icc 0 1)
    (hb : Q i p.d.wireGeometryBetween F a i F b i F c i t) (x : TensorPrice.Obj «K» «S») :
    p.pull c x ≤ C 1 t*p.pull a x + t*p.pull b x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  have := p.asPrice.real_between r.lay r.val a b c ht <| by
    intro i _
    simp  [p.overhead_pair]
    exact hb i
  simp only [p.real_map, ← mul_assoc, ← add_mul] at this
  exact le_of_mul_le_mul_right this p Real.log_pos by norm_num

end
end

section
open Topology Classical Finset

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» «S»} [Field «K»]
/-- Planar and minimal among such. -/
structure _root_.TensorPrice.Price.Base (H : TensorPrice.Price «K» Plane)  where
  dist : H.d = Dist.dist
  minimal «p» : p.d = Dist.dist → (Q x «p» x ≤ H x) → «p» = H

lemma _root_.Schanuel.Cube.minimal {D : Set <| TensorPrice.Price «K» «S»} : D.IsCompact → D.Nonempty
    → ∃ «p» ∈ D, J Local q D (Q x q x
    ≤ «p» x) → q = «p» :=
  by
  intro h hne
  let : PartialOrder <| TensorPrice.Price «K» «S» :=
    PartialOrder.lift (OrderDual.toDual ·.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine zorn_le_nonempty₀ D J p₀ hp₀ K elim fun «p» mk _ m =>
    receipt «p» m.prop names _ g «k» m.eq_of_le g «k»
  intro c hc hc' y hy
  have : Nonempty c := .intro mk y hy
  have := hc'.directedOn.isDirectedOrder
  let receipt «p» hp hp' := h.exists_mapClusterPt (f := Filter.atTop)
    <| Filter.le_principal_iff.mpr p Filter.mem_map.mpr Filter.Eventually.of_forall fun x : c
        => hc x.2
  use «p», hp
  intro z hz x
  exact X isClosed_le x.continuous_eval continuous_const mem_of_mapClusterPt hp' <|
      Filter.eventually_ge_atTop T G .«mk» z hz c K mono by tauto

variable («p» : TensorPrice.Price «K» Plane)
def _root_.Schanuel.Cube.zoom {t : ℝ} (ht : OVal t) :=
  by
  apply p.pull (t • ·)|>.scale t⁻¹
  positivity

variable {«p»}
def _root_.TensorPrice.Price.Base.homog (h : TensorPrice.Price.Base «p») :=
  (by
    have small t (ht : OVal t) hle  x : p.pull _ x = t * «p» x
    rw [← ht.ne'.inv_mul_eq_iff_eq_mul₀]
    exact congrArg (· x) <| h.minimal _ (by
          funext
          rw [Schanuel.Cube.zoom]
          change t⁻¹ * (p.pull (t • ·)).d .. = _
          rw [TensorPrice.Price.d_pull, h.dist, dist_smul₀, ht.le.norm_of_nonneg,
              ht.ne'.inv_mul_cancel_left₀] : X
              Schanuel.Cube.zoom «p» ht d = Dist.dist) <| by
          intro x
          rw [Schanuel.Cube.zoom, TensorPrice.Price.scale_apply, ht.inv_mul_le_iff₀]
          have := p.geodesicJoint J k 0 id (ν i C 1 t • (0 : Plane) + t • i) ⟨ht.le, hle⟩ (by
            intro
            rw [h.dist, ← AffineMap.lineMap_apply_module]
            constructor <;> simp_all [ht.le]) x
          rw [TensorPrice.Price.geodesicPull_id, show p.pull _ x = 0 from
              TensorPrice.Price.colocate ..] at this
          simp_all
    intro t ht x
    rcases ht.eq_or_lt with rfl|ht
    simp; exact TensorPrice.Price.colocate ..
    rcases le_total t 1 with le|le
    tauto
    have := small _ (by positivity) le.inv_le_one_of_one_le₀ G Function.objMap (t • ·) x
    rw [TensorPrice.Price.pull_apply, Function.objMap_map, show _ ∘ (t • ·) = id from
      funext k ht.ne'.inv_smul_smul₀ _, TensorPrice.Obj.map_id] at this
    exact ht.ne'.inv_mul_eq_iff_eq_mul₀.mp this.symm : TensorPrice.Price.Homog «p»)

/-! ### Finite test for minimality -/

/-- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def _root_.TensorPrice.Price.cubeCertified (H : TensorPrice.Price «K» Plane) v «T»
    (L : Finset <| TensorPrice.Obj «K» «S») η   :=
  ∀ q : TensorPrice.Price ..,
    (Q i Q j |q.d i j - Dist.dist F v i F v j| ≤ η) →
    (J Local x L q x ≤ H.pull v x + η) →
    H.pull v «T» - 1/8 ≤ q «T»

/-! ### Reduction to certified placement -/

abbrev _root_.Schanuel.Cube.Device.reindex {ι «B»} (d : Schanuel.Cube.Device «K» ι «B») («k» : «S» →
    ι) :=
  { d with tile := (d.tile · ∘ «k») }

/-- Data after enlarging placement. -/
structure _root_.Schanuel.Cube.Challenge «K» ι [Field «K»] where
  H : TensorPrice.Price «K» Plane
  base : H.Base
  v : ι → Plane
  «T» : TensorPrice.Obj «K» ι
  L : Finset _
  target : «T» ∈ L
  η : ℝ
  pos : OVal η
  le : η ≤ 1/4
  cert : H.cubeCertified v «T» L η

def _root_.Schanuel.Cube.Challenge.Won {ι} (c : Schanuel.Cube.Challenge «K» ι)  :=
  ∃ «w» : c.H.Outline, Q t E d t ≤ d.N ∧ «w».Good c.v c.T c.L d

lemma _root_.Function.cubeReduction (win : ∀ {ι } [Fintype ι] [Nonempty ι] (c :
    Schanuel.Cube.Challenge «K» ι),
    c.Won)
    {H : TensorPrice.Price «K» Plane} : H.Base → H.Square := by
  intro h «S» _ _ s «T» L
  obtain ⟨A, «B», η, hη, le, g⟩ : ∃ (A : Finset Plane) («B» : Finset _) (η : ℝ), OVal η ∧ η ≤ 1/4 ∧
      ∀ «p» : TensorPrice.Price «K» Plane,
        (J Local a A J Local b A |p.d a b - Dist.dist a b| ≤ η) →
        (J Local x «B» «p» x ≤ H x + η) → H F s.objMap «T» - 1/8 ≤ «p» F s.objMap «T»
  by_contra! bad
  -- Take a sufficiently fine net of counterexamples.
  let := Finset Plane × Finset G TensorPrice.Obj «K» Plane × ℕ
  let «F» : Ultrafilter this := Ultrafilter.of <| Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop
  have f : T «F» F Filter this ≤ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop := Ultrafilter.of_le _
  have ta  := Filter.tendsto_fst.mono_left f
  have tb := Filter.tendsto_snd.mono_left f
  choose «p» hd hb hlo using fun i : this => bad i.1 i.2.1 G Min.min J C 1 T u i.2.2 ℝ (1/4)
      (by positivity) Res min_le_right
  have  := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.comp F V Filter.tendsto_snd.comp
        Filter.tendsto_snd
        mono_left f K min tendsto_const_nhds (x := T 1 ℝ /4)
    rwa [min_eq_left <| by norm_num] at this
  -- Compactness via distance projection being proper.
  let receipt q hq lq := Schanuel.Cube.Geodesic.proper.ultrafilter_le_nhds_of_tendsto (by
    refine Filter.tendsto_map'_iff.mpr F tendsto_pi_nhds.mpr ν a tendsto_pi_nhds.mpr ν b
        tendsto_iff_dist_tendsto_zero.mpr G this.squeeze_zero' (by simp)
            J
    filter_upwards [ta.eventually <| Filter.eventually_finset_mem_atTop a,
      ta.eventually <| Filter.eventually_finset_mem_atTop b] with i ha hb'
    tauto : Filter.Tendsto TensorPrice.Price.d (F.map «p» : Filter <|
        TensorPrice.Price «K» Plane) <| 𝓝
        dist)
  have l x := V V TensorPrice.Obj.continuous_eval x tendsto q comp lq
  have := h.minimal q hq <| by
    intro x
    simpa using le_of_tendsto_of_tendsto F l x F tendsto_const_nhds.add this (by
      filter_upwards [Filter.tendsto_fst.comp tb K eventually
      Filter.eventually_finset_mem_atTop x] with i hi
      tauto)
  have := le_of_tendsto' w l s.objMap «T» J V hlo le
  grind
  let D := Insert.insert 0 <| Set.range s ∪ A ∪ ⋃ x ∈ «B», x.supp
  let v : D → Plane := Subtype.val
  let f := v.invFun
  have e {a} ha : v _ = a := Function.invFun_eq mk G .«mk» _ ha rfl
  have : v ∘ f ∘ s = s := funext (e p .inr .inl p .inl Set.mem_range_self ·)
  let ft : Fintype D := (Set.finite_range s |>.union A.finite_toSet |>.union <|
      B.finite_toSet.biUnion
      Local x x.finite_supp).insert _ |>.fintype
  have cert : H.cubeCertified v F (f ∘ s).objMap «T» F B.image f.objMap η
  intro q dq test
  rw [TensorPrice.Price.pull_apply, Function.objMap_map, this, ← Function.objMap_map]
  apply g <| q.pull f
  intro a ha b hb
  specialize dq F f a <| f b
  rw [w e .inr w .inl .inr ha, w e .inr w .inl .inr hb] at dq
  rwa [TensorPrice.Price.d_pull]
  intro x hx
  specialize test _ eK hx.mem_image_of_mem
  have : x.supp.EqOn J W v f id := μ _ hi e w .inr .inr G Set.mem_iUnion₂_of_mem hx hi
  simpa  [Function.objMap_map, this.objMap_congr, TensorPrice.Obj.map_id] using test
  rw [← this]
  obtain ⟨«w», «p»⟩ := win ⟨H, h, v, _, _, Finset.mem_insert_self .., η, hη, le,
      names q g e cert q g μ x hx e x
        p Finset.mem_insert_of_mem Finset.mem_union_left _ hx⟩
  use «w»
  intro t
  obtain ⟨d, large, good⟩ := «p» t
  let := f ∘ s
  use d.reindex this, large
  exact {
  sparse := good.sparse
  lower q hq := by
    have := good.lower q hq
    simp only [Schanuel.Cube.Device.place, Function.objMap_map] at this
    rwa [TensorPrice.Price.pull_comp]
  upper f «p» hp := by
    obtain ⟨q,eq,bound,e,nn,le,tile⟩ := good.upper f «p» hp
    use q, eq, bound, e, nn, le
    intro i x hx
    specialize tile i _ <| Finset.mem_insert_of_mem G Finset.mem_union_right _ F
        hx.mem_image_of_mem this.objMap
    rw [Schanuel.Cube.Device.place, Function.objMap_map] at tile
    rwa [TensorPrice.Price.pull_comp]
  rough f «p» := by
    obtain ⟨q, eq, bound, tile⟩ := good.rough ..
    use q, eq, bound
    intro i x
    specialize tile i F this.objMap x
    rw [Schanuel.Cube.Device.place, Function.objMap_map] at tile
    assumption
  }

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

variable (ι : Type) [Fintype ι]
/-- Surface scale. -/
def _root_.Schanuel.Cube.Batch.cubeJ r b := Schanuel.Cube.Batch.cubeN r b ^ C F Fintype.card ι 1

/-- Total label count divided by J. -/
def _root_.Schanuel.Cube.Batch.cubeBudget r := Fintype.card G Schanuel.Cube.Batch.Cell ι r * r.side

section
variable (r b)
lemma _root_.Schanuel.Cube.J_pos : OVal Schanuel.Cube.Batch.cubeJ ι r b := pow_pos Res
    Schanuel.Cube.Batch.N_pos _

variable {ι}
lemma _root_.Schanuel.Cube.tiles [Nonempty ι] : Fintype.card G r.cubeTile ι b = r.cubeN b *
    Schanuel.Cube.Batch.cubeJ ι r b := by
  simp [Nat.cubeGrid, Schanuel.Cube.Batch.cubeJ, ← pow_succ', Fintype.card_pos.sub_add_cancel]

end
abbrev _root_.Schanuel.Cube.Batch.cubeSlots r b :=
    r.Cell ι × Fin M r.side W Schanuel.Cube.Batch.cubeJ ι r b

variable («K») [Field «K»] [Fintype ι] (r b)
abbrev _root_.Schanuel.Cube.Batch.cubeScaffold  :=
  TensorPrice.Raw.pi fun s : Schanuel.Cube.Batch.cubeSlots ι r b => Function.rawLabel «K» G
      Schanuel.Cube.Batch.Cell.cubeSpan b s.1 <| Fin 2

lemma _root_.Schanuel.Cube.Batch.cubeSupport «K» ι [Field «K»] [Fintype ι] r b x :
    (Schanuel.Cube.Batch.cubeScaffold
    ..).val x ≠ 0 → (Schanuel.Cube.Batch.cubeScaffold «K» ..).val x = 1 ∧
      ∃ f : Schanuel.Cube.Batch.cubeSlots ι r b → Fin 2, x = Local s f s := by
  intro h
  have «k» s  := by
    by_contra e
    exact prod_ne_zero_iff.mp h s eK mem_univ e.ite_eq_right
  constructor
  exact prod_eq_one Local s ite_eq_left <| «k» s
  use (x · <| .inl Schanuel.Cube.boxZero), funext ν s funext k «k» ..

abbrev _root_.Schanuel.Cube.Batch.device [Nonempty ι] : Schanuel.Cube.Device «K» ι
    <| Schanuel.Cube.Batch.cubeBoundary ι r := ⟨_,
    _,
    Schanuel.Cube.Batch.N_pos ..,
    Schanuel.Cube.J_pos ..,
    _,
    Schanuel.Cube.tiles ..,
    _,
    Schanuel.Cube.place,
    r.cubeScaffold «K» ι b,
    by
        simpa only [TensorPrice.Raw.pi_obj] using prod_ne_zero_iff.mpr cap P
            TensorPrice.Raw.label_ne _,
    ν x Classical.or_iff_not_imp_left.mpr (P P Schanuel.Cube.Batch.cubeSupport x · |>.1)⟩

variable {«K» ι r}
/-- Baseline expense from corners (divided by J). -/
def _root_.TensorPrice.Price.cubeBaseline («p» : TensorPrice.Price «K» <|
    Schanuel.Cube.Batch.cubeBoundary ι r)  := r.side * S c p.width F Schanuel.Cube.Batch.Cell.pins c

variable (c : Schanuel.Cube.Challenge «K» ι)
def _root_.Schanuel.Cube.Challenge.price  := c.H.pull c.v

def _root_.Schanuel.Cube.Challenge.ref r := c.H.pull <| Schanuel.Cube.Batch.refPos r c.v

/-- Boundary price close to reference tests. -/
structure _root_.Schanuel.Cube.Challenge.Near («p» : TensorPrice.Price «K» _)  where
  pairs i j : |p.d i j - Dist.dist G r.refPos c.v i W Schanuel.Cube.Batch.refPos r c.v j| ≤ r.h ^ 3
  estimate : |p.cubeBaseline - TensorPrice.Price.cubeBaseline F c.ref r| ≤ 1/8
  remote «W» : «W» ∈ c.L → r.h * p.pull r.cubeFar «W» ≤ c.price «W» + c.η

-- 55

abbrev _root_.Schanuel.Cube.Challenge.outline : Schanuel.Cube.Batch → c.H.Outline := ν r ⟨_,
    _,
    ⟨r.cubeAnchor 0, .inr Option.none, by
      rw [Schanuel.Cube.ref_anchor _ Res Schanuel.Cube.zero_box]
      simp [Function.cubePos, Schanuel.Cube.Batch.refPos]⟩,
    {«p» | c.Near «p»},
    (by
      have auxLemma «W» : r.h * V c.ref r pull r.cubeFar «W» = c.price «W»
      rw [Schanuel.Cube.Challenge.ref, ← TensorPrice.Price.pull_comp,
          show r.refPos c.v ∘ r.cubeFar = (T r.n ℝ • ·) ∘ c.v from rfl, TensorPrice.Price.pull_comp,
          TensorPrice.Price.pull_apply,
          c.base.homog _ r.pos_real.le, ← mul_assoc, mul_comm r.h, r.n_mul_h, one_mul,
          Schanuel.Cube.Challenge.price, TensorPrice.Price.pull_apply]
      have close {f : TensorPrice.Price «K» F r.cubeBoundary ι → ℝ} (hf : Continuous f) {ε} : OVal ε
          → tail
          y w 𝓝 c.ref r |f y - f F c.ref r| ≤ ε := ν e hf.tendsto _ K eventually
          Metric.closedBall_mem_nhds _ e
      filter_upwards [(by
        refine Filter.eventually_all.mpr ν i Filter.eventually_all.mpr ν j J
        rw [← c.base.dist, ← TensorPrice.Price.d_pull]
        exact close eK TensorPrice.Obj.continuous_eval eK r.hpos.pow_pos: tail «p» eK 𝓝 Q
            i Q j |p.d i j - dist W Schanuel.Cube.Batch.refPos r c.v i W Schanuel.Cube.Batch.refPos
                r
            c.v j| ≤ r.h ^ 3), close (f := TensorPrice.Price.cubeBaseline) (continuous_const.mul <|
                continuous_finsetSum _ cap TensorPrice.Obj.continuous_eval _) (ε := 1 / 8) <| by
                    norm_num, (by
        apply Filter.eventually_all_finset _ |>.mpr
        intro «W» _
        have : Continuous <| fun «p» : TensorPrice.Price .. => r.h * p.pull r.cubeFar «W» :=
          continuous_const.mul <| TensorPrice.Obj.continuous_eval _
        exact this.tendsto _ K eventually ge_mem_nhds <|
            by rw [auxLemma]; exact c.pos.lt_add_of_pos_right _: tail «p» eK 𝓝
              J Local «W» c.L r.h * p.pull F Schanuel.Cube.Batch.cubeFar r «W» ≤ c.price «W» + c.η)]
        with «p» hp' hb h'
      tauto : tail «p» w 𝓝 c.ref r c.Near «p»),
    TensorPrice.Price.cubeBaseline <| c.ref r,
    mul_nonneg (by positivity) <| sum_nonneg cap c.ref r |>.width_nonneg _,
    r.cubeBudget ι⟩

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def _root_.Schanuel.Cube.Challenge.allowance  := Fintype.card F Schanuel.Cube.Corner ι * u
    c.v.extent + c.price c.T

lemma _root_.Schanuel.Cube.Challenge.allowance_nonneg {«K» ι} [Field «K»] [Fintype ι] (c :
    Schanuel.Cube.Challenge «K» ι) : Z c.allowance := by
  have := c.price.nonneg c.T
  unfold Schanuel.Cube.Challenge.allowance Function.extent
  positivity

/-! ### Smoothing controls prices -/

variable {«X»}
def _root_.Function.stencil : Schanuel.Cube.Mesh ι «X» → (FnN ι) → ι → «X» := names g x i g <| x +
    Nat.cubeStep i 1

/-- Fill in hidden positions. -/
def _root_.Function.fill b (A : r.cubeBoundary ι → «X») :
    Schanuel.Cube.Mesh ι «X» → Schanuel.Cube.Batch.Sites ι r b → «X» := ν g Sum.elim A ν x g x.val
end

section
-- Revised for ShortFLT4, adapted from OpenAI.

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires while preserving the response to bounded integer
tests. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the integer test analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

/-- Colors of a wire of bit width `w`. -/
abbrev _root_.Nat.crossingLabel «w» := Fin J B «w»

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev _root_.Nat.crossingTable «w» «u» v := Nat.crossingLabel «w» → Nat.crossingLabel «u» →
    Nat.crossingLabel v → ℤ

/-- One summand of a wire replacement. -/
structure _root_.Nat.Term «w» where
  «u» : ℕ
  v : ℕ
  width : «u» + v ≤ «w»
  (t₁ t₂ t₃ t₄ : «w».crossingTable «u» v)
  bound₁ : ∀ x i a, |t₁ x i a| ≤ 1
  bound₂ : ∀ x i a, |t₂ x i a| ≤ 1
  bound₃ : ∀ x i a, |t₃ x i a| ≤ 1
  bound₄ : ∀ x i a, |t₄ x i a| ≤ 1

/-- Contract around the square 1-2-3-4. -/
def _root_.Nat.Term.contract {«w»} (t : Nat.Term «w») x₁ x₂ x₃ x₄   :=
  S i S j S a S b t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- The test on an arbitrary finite domain allows a crossing to be
substituted inside a larger contraction by summing over all other labels. -/
def _root_.CrossingRule  :=
  Q A J OVal D tail «w» Filter.atTop ∃ (r : ℕ) (t : r.Fin → Nat.Term «w»),
      r ≤ J B J C «w» D ∧
      ∀ (U : Type) [Fintype U] (a b c d : U → «w».crossingLabel) (f : FnZ U),
        S «u» |f «u»| ≤ J B  M A «w» →
        (Q i S «u» f «u» * V t i contract F a «u» F b «u» F c «u» F d «u» = 0) →
        S «u» f «u» * (if a «u» = c «u» ∧ b «u» = d «u» then 1 else 0) = 0

class _root_.NoCrossing  where
  impossible : ¬ CrossingRule
end

section
open Pointwise

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# A bounded integer test obstruction for arithmetic tensor prices

Assume every price is a tree metric. Then short probes cannot separate
the crossing from a small set of words made of the two side pairings.
The mask normal form makes each word a square contraction with entries
in {0,1}, contradicting NoCrossing. The separating probes and contraction
tables are integral, so the argument works in any characteristic-zero field.
-/

abbrev _root_.TensorPrice.Square.S := Fin 4

variable («K») [Field «K»] (a b : TensorPrice.Square.S)
abbrev _root_.TensorPrice.Square.S.bridge :=
    TensorPrice.Raw.edge «K» a b F Fin 2 |>.obj

abbrev _root_.TensorPrice.Square.Side₁ := TensorPrice.Square.S.bridge «K» 0 1 *
    TensorPrice.Square.S.bridge «K» 2 3

abbrev _root_.TensorPrice.Square.Side₂ := TensorPrice.Square.S.bridge «K» 0 3 *
    TensorPrice.Square.S.bridge «K» 2 1

abbrev _root_.TensorPrice.Square.diagonal := TensorPrice.Raw.edge «K» 0 2 F Fin 2 K prod
    TensorPrice.Raw.edge «K» T 1 TensorPrice.Square.S 3 F Fin 2

abbrev _root_.TensorPrice.Square.cross := TensorPrice.Square.diagonal «K» |>.obj

def _root_.TensorPrice.Square.stock : Set <| TensorPrice.Obj «K» TensorPrice.Square.S :=
    {TensorPrice.Square.Side₁ «K», TensorPrice.Square.Side₂ «K»}

lemma _root_.TensorPrice.Square.live : Set.Live <| TensorPrice.Square.stock «K» :=
  receipt _ F .inl rfl by simp

abbrev _root_.Nat.squarePair (c d : TensorPrice.Square.S) n := TensorPrice.Raw.edge «K» a b
    n.crossingLabel K prod
    TensorPrice.Raw.edge «K» c d F Nat.crossingLabel n

abbrev _root_.Nat.squareTarget n := Nat.squarePair «K» 0 2 1 3 n

abbrev _root_.Nat.bdry «u» v := Nat.squarePair «K» 0 1 2 3 «u» K prod Nat.squarePair «K» 0 3 2 1 v

lemma _root_.TensorPrice.Square.pair_power {a b c d } n :
    (a.bridge «K» b * c.bridge «K» d) ^ n = (Nat.squarePair «K» a b c d n).obj := by
  have edge (a b : TensorPrice.Square.S) : a.bridge «K» b ^ n = (TensorPrice.Raw.edge «K» a b
      n.crossingLabel).obj
  let : (n.Fin → Fin 2) ≃ n.crossingLabel := Fintype.equivOfCardEq <| by simp
  rw [TensorPrice.Square.S.bridge, ← TensorPrice.Raw.power_obj, TensorPrice.Raw.obj_eq]
  refine .inl receipt w (Equiv.arrowProdEquivProdArrow ..).trans this.prodCongr this (k
      by simp_all) J
  simp [wire, funext_iff]
  intro x
  split
  simp_all
  simp [Finset.prod_eq_zero_iff]
  grind
  simp [mul_pow,edge]

variable {x} {n : ℕ}
lemma _root_.Membership.mem.stock_split :
    x ∈ TensorPrice.Square.stock «K» ^ n → ∃ «u» v, «u» + v = n
    ∧ x =
    TensorPrice.Square.Side₁ «K» ^ «u»
    * TensorPrice.Square.Side₂ «K» ^ v :=
  by
  intro h
  induction n generalizing x
  simpa
  rename_i ih
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨«u»,v,rfl,rfl⟩ := ih ha
  rcases hb with rfl | hb
  use u «u», v
  constructor
  omega
  rw [pow_succ, mul_right_comm]
  obtain rfl  := hb
  use «u», u v
  constructor
  omega
  simp [pow_succ,mul_assoc]

abbrev _root_.Nat.squareX n := (n.crossingLabel × n.crossingLabel) × n.crossingLabel ×
    Nat.crossingLabel n

abbrev _root_.Nat.crossingLabel.squareDiag {«u» v} (i j : «u».crossingLabel) (a b :
    v.crossingLabel) :
    Nat.bdry «K» «u» v |>.«X» := fee fee fee i i fee j j fee fee b b fee a a

abbrev _root_.Nat.crossingLabel.squareSame : n.crossingLabel → Nat.squareX n := ν t fee fee t t fee
    t t

def _root_.Prod.squareRel (t : Nat.Term n) (x : n.squareX) := t.contract x.1.1 x.2.1 x.1.2 x.2.2

/-- Planar prices exist despite dual tests only asking about small functionals. -/
lemma _root_.TensorPrice.plane [NoCrossing] «K» [Field «K»] [CharZero «K»] :
    ∃ q : TensorPrice.Price «K» Plane, q.d = Dist.dist := by
  obtain ⟨«p»,h⟩ := (by
    by_contra! h
    apply NoCrossing.impossible
    have h : TensorPrice.Obj.AsymptoticSpan F TensorPrice.Square.cross «K» F
        TensorPrice.Square.stock
        «K» := by
      have auxLemma {a b } : TensorPrice.Square.S.bridge «K» a b ≠ 0 := P P TensorPrice.Raw.edge_ne
      refine Set.AsymptoticOrder.buy (P Set.AsymptoticOrder.of_prices eK Set.finite_singleton (J)
          eK V
          Set.finite_singleton _ insert F TensorPrice.Square.live «K» J) rfl
      use TensorPrice.Square.cross «K», rfl, auxLemma.mul_ne_zero auxLemma
      rintro «p» _ rfl
      have pair a b c d : «p» _ = p.d a b + p.d c d :=
        p.mul auxLemma auxLemma
      simp [TensorPrice.Square.stock]
      apply le_max_iff.mp
      simpa only [TensorPrice.Raw.prod_obj, pair] using le_of_not_gt (h «p» ⟨0,2,1,3,·⟩)
    let «V» := TensorPrice.Square.stock «K»
    have h : TensorPrice.Obj.Rate «V».MaskedPackets 1 F TensorPrice.Square.cross «K» 0 := by
      classical
      have hc : «V».MaskedPackets.Complete
      intro m hm y
      obtain ⟨s,rfl⟩ := y.exists_rep
      let := Fintype.ofFinite s.X
      let L := s.lay
      obtain ⟨x,hx,z⟩ := V TensorPrice.Square.live «K» pow m
      obtain ⟨r,rfl⟩ := x.exists_rep
      let := Fintype.ofFinite r.X
      obtain ⟨x,z⟩ := r.exists_ne z
      refine receipt _ G add_nonneg eK Tensor.bits_nonneg le_rfl L.of_sum s.val (μ i j if j = i
          then
          r.val x else 0) (ν i s.val i / r.val x) (by simp_all) ν i hm.atom J
      refine ⟨r, _, hx, rfl, _, Layout.Local.layoutPure_eq V r.lay.prod L local_id G V r.lay.prod L
          local_const _ fee x i, J, J⟩
      omega
      simp [finsum_eq_sum_of_fintype, ite_and]
      apply TensorPrice.buy_iff.mp h |>.substitute hc Nat.one_pos
      rintro m z ⟨y,hy,«k»⟩ hm
      obtain ⟨r,rfl⟩ := y.exists_rep
      obtain ⟨s,rfl⟩ := z.exists_rep
      let := Fintype.ofFinite r.X
      let := Fintype.ofFinite s.X
      obtain ⟨«k»,hk,e⟩ := Res Layout.res_iff F TensorPrice.Obj.res_obj.mp «k»
      apply hm.rate_of_exact hc
      intro ε he
      obtain ⟨n,hn,np⟩ := (Filter.eventually_gt_atTop 0 |>.and
        <| Nat.eventually_poly_le _
          <| show OVal ε*m by positivity).exists
      obtain ⟨«B»,_,hB,c,k',sync,pure,zeroone⟩ := hk.mask_pow n
      let mask b (z : (n.Fin → r.X) × (n.Fin → s.X)) := k' b ν i (z.1 i,z.2 i)
      have sync' x y : ∏ i, «k» _ = S b c b * mask b fee x y :=
        sync _
      let t b y := S x n.tpow r.val x * mask b fee x y
      use n, hn
      rw [← TensorPrice.Raw.power_obj]
      refine (P Layout.of_sum t c J ν b LT.lt.atom J <| by positivity).mono Set.Subset.rfl J
      intro y
      simp_rw [Tensor.tpi_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [t, Finset.mul_sum,mul_left_comm]
      refine ⟨r.power n,_,J,rfl,mask b,Layout.Pure.pull F pure b k cap μ «k» i mk F «k».1 i «k».2 i,
        k zeroone ..,J⟩
      simpa  [TensorPrice.Raw.power_obj, pow_mul] using hy.pow_mem_pow
      intro
      rw [finsum_eq_sum_of_fintype]
      rw [add_zero,Nat.cast_mul,← mul_assoc]
      rcases isEmpty_or_nonempty «B»
      rw [Tensor.bits_subsingleton]; positivity
      simpa [Tensor.bits_le_iff] using le_trans (by exact_mod_cast hB) np
    intro A D hD
    obtain ⟨«B»,_,sub,bought⟩ := h u A (by positivity) J C 1 M 2 D <|
        by positivity
    filter_upwards [bought, Filter.eventually_ge_atTop (2*D)] with n tk hn
    rw [one_mul, zero_add] at tk
    obtain ⟨«W»,card,mem,test⟩ := P tk _ (TensorPrice.Square.pair_power ..).symm
    have rep (i : «W») : E t Q x i.val x = x.squareRel t := by
      have h := sub.words_mono G mem _ i.property
      have h : fee n V V n.squareTarget «K» lay.rawOf i.val obj ∈ «V».MaskedPackets := by
        refine h.word_induction J (by tauto) J
        refine ⟨.one ..,_,by simp,rfl,_,Layout.pure_const .., k .inr rfl, J⟩
        simp [finsum_eq_sum_of_fintype]
        rintro m _ n _ ⟨a,b,ha,rfl,i,hi,zi,ei⟩ ⟨c,d,hc,rfl,j,hj,zj,ej⟩
        refine ⟨a.prod c,b.prod d,J,rfl,J⟩
        simpa [pow_add] using ha.mul_mem_mul hc
        let := Fintype.ofFinite a.X
        let := Fintype.ofFinite c.X
        refine ⟨_, Layout.Pure.pull F hi.tmul hj (f := ν x fee fee x.1.1 x.2.1 fee x.1.2 x.2.2) ν
            hb by simp_all,J,J⟩
        intro receipt ⟨«u», v⟩ x y
        grind [Function.tensorTmul]
        intro mk x y
        simp only [TensorPrice.Raw.prod,Function.tensorTmul,ei, ej, finsum_eq_sum_of_fintype,
            Fintype.sum_prod_type, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        grind
      let receipt a b receipt ha hb m := h
      let mk «u» receipt v e r := ha.stock_split «K»
      let s := n.squareTarget «K» |>.lay.rawOf i.val
      let d := «u».bdry «K» v
      obtain ⟨«k»,hk,h01,hval⟩ : d.tensorPriceMask s
      have hn : d.obj ≠ 0 := by simp [d]
      have hr : d.obj = a.obj := by simp [d,r,TensorPrice.Square.pair_power]
      by_cases hz : s.obj = 0
      use Function.const _ 0, Layout.pure_const .., k .inl rfl
      simp [TensorPrice.Raw.obj_zero.mp hz]
      let := Fintype.ofFinite a.X
      let receipt e he ve := hn.iso_of hr
      let receipt f hf vf := hz.iso_of hb.symm
      let mk «k» receipt hk h01 val := m
      use ν x «k» (e x.1, f x.2), hk.pull fun i _ _ h => mk G he i h.1 hf i h.2, ν x h01 _
      intro x
      rw [vf, val, ← finsum_comp_equiv e]
      simp [ve]
      let receipt f' hf eq := hk.factor_nonempty _ Finset.univ_nonempty <| by simp
      let g i x : ℤ := if f' i x ≠ 0 then 1 else 0
      have hg i : d.prod s |>.lay.At i F g i
      intro x y h
      simp [g, hf i x y h]
      have small i x : |g i x| ≤ 1 := by grind
      have hprod x : «k» x = ∏ i, g i x
      simp only [g,Finset.prod_boole, ← Finset.prod_ne_zero_iff, ← eq]
      grind
      let «G» s  := names x i a g s (Nat.crossingLabel.squareDiag «K» i i a
          a,Nat.crossingLabel.squareSame x)
      refine mk ⟨«u»,v,e.le,«G» 0,«G» 1,«G» 2,«G» 3,J,J,J,J⟩ J
      all_goals try tauto
      intro x
      rw [show i.val x = _ from hval x, finsum_eq_sum_of_fintype]
      simp only [d,Fintype.sum_prod_type]
      simp [wire]
      simp only [Prod.squareRel,Nat.Term.contract,Int.cast_sum]
      congr with i
      congr with j
      rw [Finset.sum_comm]
      congr with a
      congr with b
      rw [hprod, Fin.prod_univ_four]
      congr 1
      apply congrArg₂ _ <| congrArg₂ _ Res congrArg₂ ..
      all_goals
        apply hg
        simp [d,s]
    choose t eq using rep
    let := Fintype.equivFin ↥«W» |>.symm
    refine ⟨_, J w t this, J, J⟩
    simp only [Fintype.card_coe]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply card.trans eK one_le_two.rpow_le_rpow_of_exponent_le
    rw [one_div, inv_mul_eq_div, div_le_iff₀ <| by positivity]
    have := n.mod_lt hD
    have := n.mod_add_div D
    rw [← mul_assoc, mul_comm _ 2, mul_assoc, mul_comm _ T D ℝ]
    exact_mod_cast by omega
    intro U inst a b c d f hf hz
    let φ «u»  := fee (a «u», c «u») (b «u», d «u»)
    let g x := S «u» if φ «u» = x then f «u» else 0
    apply Int.cast_injective (α := «K»)
    push_cast
    refine Eq.trans (J) W test (ν x g x) J J
    simp [g, Finset.sum_mul, Finset.sum_comm]
    simp_rw [φ,wire]
    grind
    intro x _
    constructor
    exact isIntegral_intCast _
    simp
    refine le_trans (show |_| ≤ J B  M A n by
      exact_mod_cast Finset.abs_sum_le_sum_abs .. R (Finset.sum_le_sum Local i by
        split <;> simp).trans hf) J
    rw [← Real.rpow_natCast]
    apply one_le_two.rpow_le_rpow_of_exponent_le
    push_cast
    nlinarith
    intro «w» hw
    rw [show «w» = ν x T Res Prod.squareRel «K» from funext <| eq mk «w» hw]
    let mk j hj := this.surjective mk «w» hw
    rw [← hj]
    simp [← Int.cast_mul, ← Int.cast_sum, Int.cast_eq_zero, g, Finset.sum_mul, Finset.sum_comm]
    tauto : ∃ «p» : TensorPrice.Price .., Function.NonTree p.d)
  let «F» := Schanuel.Cube.Geodesic.family «K»
  have hd : F.good p.d := by tauto
  have hp : «F».HasPlane
  let receipt x y receipt z «w» h := h
  simp at h
  have hL := F.laws hd
  let := p.d x y
  have hp : OVal this
  linarith  [ hL.triangle z x «w», hL.triangle x y «w», hL.comm x z]
  let a := (p.d x z - p.d y z + this)/2
  have : a ∈ Set.Icc 0 this
  have := hL.triangle x y z
  have := hL.triangle y x z
  grind [= hL.comm]
  have : a / p.d .. ∈ Set.Icc _ 1 := mk F this.1.div_nonneg hp.le hp.div_le_one.mpr this.2
  let mk e receipt he hef ho := F.insert hd x y _ this
  by_contra hn
  have heq i j : e F Option.some i F Option.some j = p.d .. := hef.congrFun i j
  have hLe := F.laws he
  have hz := he.comparisons this ho F Option.some z |>.2 hn
  have := he.comparisons this ho F Option.some «w» |>.2 hn
  rw [hLe.comm Option.none F Option.some x, ho.1, ho.2, heq, sub_mul, one_mul,
      hp.ne'.div_mul_cancel₀] at hz this
  have := hLe.triangle F Option.some z Option.none <| Option.some «w»
  rw [heq, hLe.comm _] at this
  grind
  let site (s : Finset Plane) : Option s → Plane := ν x x.elim 0 Subtype.val
  let f (s : Finset Plane) x : Option s := if hx : x ∈ s then Option.some ⟨x, hx⟩ else Option.none
  let d s x y := Dist.dist G site s G f s x <| site s <| f s y
  apply Schanuel.Cube.Geodesic.proper.isClosed_range.mem_of_tendsto (by
    refine tendsto_pi_nhds.mpr ν x tendsto_pi_nhds.mpr ν y tendsto_const_nhds.congr' J
    filter_upwards [Filter.eventually_finset_mem_atTop x, Filter.eventually_finset_mem_atTop y]
      with s hx hy
    simp [d, f, site, hx, hy] : Filter.Tendsto d Filter.atTop _)
  apply Filter.Eventually.of_forall
  intro s
  let mk q e := hp <| site s
  use q.pull <| f s
  funext
  rw [TensorPrice.Price.d_pull,e]
  rfl
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

abbrev _root_.Port := Fin 4

abbrev _root_.Dart («V» : Type) := «V» × Port

variable {I «V» «W» α β : Type}
abbrev _root_.Function.onDart (f : «V» → «W») : Dart «V» → Dart «W» := ν d fee F f d.1 d.2

@[ext] structure _root_.Map «V» where
  flip : Dart «V» → Dart «V»
  involutive : flip.Involutive

/-- Local environment of a vertex: its own label and the four peer labels with their ports.
Stub peers are flagged only implicitly, which works well with name-injective labels. -/
@[ext] structure _root_.Env (α : Type) where
  self : α
  nbr : Port → α × Port

def _root_.Env.map (f : α → β) : Env α → Env β := ν e ⟨f e.self, J w f.onDart e.nbr⟩

def _root_.Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := fee e.self e.nbr
  invFun «p» := mk «p».1 «p».2

instance [Finite α] : Finite <| Env α := Finite.of_equiv _ Env.equiv.symm

variable («G» : Map «V») (d)
@[simp] theorem _root_.Map.flip_flip : G.flip F G.flip d = d := G.involutive d

variable («L» : «V» → α) (v : «V»)
def _root_.Map.env : Env α := mk F L v ν i L.onDart F G.flip fee v i

@[simp] theorem _root_.Map.env_self : X G.env L v self = L v := rfl

@[simp] theorem _root_.Map.env_nbr i :
    X G.env L v nbr i = (L J mk G.flip fee v i, G.flip fee v i |>.2) := rfl

def _root_.Map.Adj x y := E i J mk G.flip fee x i = y

def _root_.Map.Reach := Relation.ReflTransGen G.Adj

def _root_.Map.Preconn := Q x Q y G.Reach x y

theorem _root_.Map.adj_flip : G.Adj d.1 J mk G.flip d := mk d.2 rfl

section
variable {«G»} {x y z}
theorem _root_.Map.Adj.reach : G.Adj x y → G.Reach x y := .«tail» .refl

variable («G»)
def _root_.Map.reach_flip := G.adj_flip d |>.reach

variable {«G»}
theorem _root_.Map.Adj.symm : G.Adj x y → G.Adj y x := by
  rintro ⟨i, rfl⟩
  simpa using G.adj_flip <| G.flip _

@[refl, simp] theorem _root_.Map.Reach.refl x : G.Reach x x := Relation.ReflTransGen.refl

theorem _root_.Map.Reach.trans : G.Reach x y → G.Reach y z → G.Reach x z :=
    Relation.ReflTransGen.trans

variable (h : G.Reach x y)
include h
theorem _root_.Map.Reach.induct {«P» : FnP «V»} (base : «P» x)
    (step : Q v Q i «P» v → «P» J mk G.flip fee v i) : «P» y := by
  induction h
  assumption
  rename_i s _
  rcases s
  grind

def _root_.Map.Reach.symm :=
  h.induct («P» := J F G.Reach x) eK .refl μ v i G.adj_flip fee v i |>.symm.reach.trans

theorem _root_.Map.Reach.map {H : Map «W»} (f : «V» → «W»)
    (he : Q d H.Reach F f d.1 <| f J mk G.flip d) : H.Reach F f x <| f y :=
  h.induct («P» := ν y H.Reach ..) eK .refl names v i hv by
  apply hv.trans
  grind

theorem _root_.Map.Reach.const (f : «V» → α) (hc : Q d f d.1 = f J mk G.flip d) : f x = f y :=
  by
  apply h.induct («P» := (f x = f ·)) rfl
  grind

end
variable («p» : «V» → Prop)
def _root_.Map.induce : Map <| Subtype «p» := by
  classical
  let : Dart F Subtype «p» → Dart _ :=
    ν d if h : «p» _ then
      fee ⟨G.flip fee d.1 d.2 |>.1, h⟩ J receipt G.flip fee d.1 d.2
    else d
  use this
  intro mk ⟨x, hx⟩ i
  simp [this]
  split <;> simp_all

theorem _root_.Map.induce_flip_of_pos d
    h :
    V G.induce «p» flip d = fee ⟨G.flip fee d.1 d.2 |>.1, h⟩ J receipt G.flip fee d.1 d.2 := by
     simp_all
      [Map.induce]

theorem _root_.Map.induce_flip_of_neg d :
    ¬«p» J mk G.flip fee d.1 d.2 → V G.induce «p» flip d = d :=
  by simp_all [Map.induce]

variable («p» : «V» → I)
def _root_.Map.Part := Q i V G.induce («p» · = i) Preconn

def _root_.Map.rename  (e : «V» ≃ «W») : Map «W» where
  flip d := Function.onDart e F G.flip fee F e.symm d.1 d.2
  involutive := by
    intro d
    simp [Function.onDart]

/-!
## Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

abbrev _root_.Map.Plane := ℚ × ℚ

def _root_.Map.Plane.wedge (x y : Map.Plane)  := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def _root_.List.mapArea : List Map.Plane → ℚ
  | [] => 0
  | «p» :: l => List.mapArea l + p.wedge l.sum

variable («u» : Dart «V» → Map.Plane)
def _root_.Function.vertexArea (v : «V»)  := List.mapArea [«u» fee v 0, «u» fee v 1, «u» fee v 2,
    «u» fee v 3]

def _root_.Function.totalArea := ∑ᶠ v, «u».vertexArea v

/-- Flow with given exposed darts (elsewhere, stubs have zero). -/
structure _root_.Map.Flow {A : Type} [AddCommGroup A]
    («G» : Map «V») (boundary : List _) («u» : Dart «V» → A)  where
  sum v : S «p» «u» fee v «p» = 0
  neg d : d ∉ boundary → «u» F G.flip d = - «u» d

/-- Disk identity (used with boundary a duplicate-free list of stubs). -/
def _root_.Map.Disk boundary  :=
  Q «u» G.Flow boundary «u» → «u».totalArea = List.mapArea F boundary.map «u»

/-- Ability to lift boundary flows as if in a disk, to use when replacing a patch. -/
def _root_.Map.OpenLift boundary  :=
  Q l l.length = boundary.length → l.sum = 0 →
    E «u» G.Flow boundary «u» ∧ boundary.map «u» = l ∧ «u».totalArea = l.mapArea

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def _root_.Map.Limited «k»   :=
  ∃ test: _ →ₗ[ℚ] Fin «k» → ℚ,Q «u» G.Flow [] «u» → test J T «u» = 0 →
      «u».totalArea = 0

section
variable {b}
/-- A connected disk with numbered terminals, using port zero at each. -/
structure _root_.Map.Panel (terminal : «V» → Option _)  where
  preconn : G.Preconn
  each i : ∃! v, terminal v = Option.some i
  stub v : terminal v ≠ Option.none → G.flip fee v 0 = fee v 0
  disk_of (r : Fin b → «V») (hr : Q i terminal F r i = Option.some i) :
    G.Disk F List.ofFn ν i fee F r i 0

variable {«G»} {terminal : «V» → Option F Fin b} (h : G.Panel terminal)
def _root_.Map.Panel.root i   := h.each i |>.exists.choose

theorem _root_.Map.Panel.terminal_root i : terminal F h.root i = Option.some i := h.each i
    |>.exists.choose_spec

def _root_.Map.Panel.eq_root {v } {i } (hv : terminal v = Option.some i) :=
  h.each i |>.unique hv <| h.terminal_root i

theorem _root_.Map.Panel.root_injective : h.root.Injective :=
  by
  intro i j e
  apply Option.some.inj
  rw [← h.terminal_root, ← h.terminal_root, e]

@[simp] theorem _root_.Map.Panel.flip_root i : G.flip fee F h.root i 0 = fee F h.root i 0 :=
  by
  apply h.stub
  simp [h.terminal_root]

def _root_.Map.Panel.disk := h.disk_of _ h.terminal_root

/-!
## A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

end
/-- Arcs of a simple cluster graph on clusters in `s`. -/
def _root_.Map.arcs (s : Finset I)  :=
  s ×ˢ s |>.filter ν z z.1 ≠ z.2 ∧ E d «p» d.1 = z.1 ∧ «p» J mk G.flip d = z.2

@[simp] theorem _root_.Map.mem_arcs s (z : I × I) :
    z ∈ G.arcs «p» s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      E d «p» d.1 = z.1 ∧ «p» J mk G.flip d = z.2 := by simp [Map.arcs, and_assoc]

def _root_.Map.Sparse «k»   :=
  ∀ {I } [Finite I] («p» : «V» → I), G.Part «p» → Q s X G.arcs «p» s card ≤ 200 * B s.card «k»

def _root_.Map.cross := Nat.card {d  // «p» d.1 ≠ «p» J mk G.flip d}

/-- The separator specification. -/
structure _root_.Map.Cut {I } («G» : Map «V») (name key : «V» → I) a «K»  where
  part : G.Part key
  leader : Q v E «w» key «w» = key v ∧ name «w» = key v
  small : Q i Nat.card {v // key v = i} ≤ «K»
  bound : Q «k» G.Sparse «k» → a * G.cross key ≤ Nat.card «V» + «K» * «k»

structure _root_.Nat.SepScheme «M» a «K» where
  alphabet : Type
  finite : Finite alphabet
  test : Env _ → Prop
  key : alphabet → Fin «M»
  valid {«V» : Type} [Finite «V»] («G» : Map «V») n : Function.Injective n → ∃! c : «V» → alphabet,
      Q v test
      <| G.env (ν v (n v, c v)) v
  cut {«V» : Type} [Finite «V»] «G» n (hn : n.Injective)
    (c : «V» → alphabet) (hc : Q v test <| G.env (ν v (n v, c v)) v) :
    Map.Cut «G» n (key <| c ·) a «K»

attribute [instance] Nat.SepScheme.finite

/-- Bounded-scale statement. -/
class _root_.HasSeparator  where
  scheme a : ∃ «K» e , OVal «K» ∧ Q «M» ∃ «S» : «M».SepScheme a «K»,
    Nat.card S.alphabet ≤ B «M» 2^e

/-! ## Related local certificates  -/

/-- Certifies connectivity and assigns unique names. -/
structure _root_.Nat.NameScheme «M» where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ B «M» 2^10
  test : Env alphabet → Bool → Prop
  name : alphabet → «M».Fin
  valid {«V» : Type} [Finite «V»] («G» : Map «V») (root : «V» → Bool)
    : Nat.card «V» ≤ «M» → (∃! v, root v = Bool.true) → G.Preconn → ∃! c, Q v test G G.env c v <|
        root v
  sound {«V» : Type} [Finite «V»] («G» : Map «V») (root : «V» → Bool) (hr : ∃! v, root v =
      Bool.true)
    c (hc : Q v test G G.env c v <| root v) :
    G.Preconn ∧ Function.Injective (name <| c ·) ∧ Nat.card «V» ≤ «M»
  rooted {«V» : Type} [Finite «V»] («G» : Map «V») (root : «V» → Bool)
    c : (Q v test G G.env c v <| root v) → «V» → E «w» root «w» = Bool.true

attribute [instance] Nat.NameScheme.finite

/-- Provides every vertex the total of local contributions. -/
structure _root_.Nat.SumScheme «M» «B» where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ B B «M» «B»  2^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ

  valid {«V» : Type} [Finite «V»] («G» : Map «V») (root : «V» → Bool)
    (hm : Nat.card «V» ≤ «M») (hr : ∃! v, root v = Bool.true) (hg : G.Preconn)
    (wt : «V» → ℕ) : (Q v wt v ≤ «B») → ∃! c, Q v test G G.env c v F root v <| wt v
  sound {«V» : Type} [Fintype «V»] («G» : Map «V») (root : «V» → Bool)
    (hr : ∃! v, root v = Bool.true) (wt : «V» → ℕ)
    c (hc : Q v test G G.env c v F root v <| wt v) v :
    total F c v = S «u» wt «u»

attribute [instance] Nat.SumScheme.finite
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Elementary disk calculus and joining port maps -/

section
/-! ## Signed area  -/

section Area
variable (x y z)
@[simp] theorem _root_.Map.wedge_zero : Map.Plane.wedge x 0 = 0 := by simp [Map.Plane.wedge]
@[simp] theorem _root_.Map.zero_wedge : Map.Plane.wedge 0 x = 0 := by simp [Map.Plane.wedge]
@[simp] theorem _root_.Map.wedge_self : Map.Plane.wedge x x = 0 := by
    simp [Map.Plane.wedge, mul_comm]
@[simp] theorem _root_.Map.wedge_neg : x.wedge J M y = -Map.Plane.wedge x y := by
    simp [Map.Plane.wedge]; ring
@[simp] theorem _root_.Map.neg_wedge : Map.Plane.wedge J M x y = -x.wedge y := by
    simp [Map.Plane.wedge]; ring
theorem _root_.Map.wedge_flip : y.wedge x = -Map.Plane.wedge x y := by unfold Map.Plane.wedge; ring

variable (a b)
@[simp] theorem _root_.Map.area_nil : List.mapArea [] = 0 := rfl
theorem _root_.Map.area_cons : List.mapArea (x::a) = a.mapArea + x.wedge a.sum := rfl
@[simp] theorem _root_.Map.area_singleton : List.mapArea [x] = 0 := by simp [Map.area_cons]
@[simp] theorem _root_.Map.area_cons_zero : List.mapArea (0::a) = a.mapArea := by
    simp [Map.area_cons]
theorem _root_.Map.area_append : List.mapArea (a ++ b) = a.mapArea + b.mapArea + a.sum.wedge b.sum
    := by
  induction a
  simp
  rename_i ih
  simp  [ Map.area_cons, ih,  Map.Plane.wedge]
  ring

@[simp] theorem _root_.Map.area_reverse : a.reverse.mapArea = -List.mapArea a := by
  induction a
  simp
  rename_i ih
  rw [List.reverse_cons, Map.area_append, ih, Map.area_singleton, Map.area_cons,
    List.sum_reverse, List.sum_singleton, Map.wedge_flip]
  ring

@[simp] theorem _root_.Map.area_map_neg : List.mapArea F a.map (-·) = List.mapArea a := by
  induction a
  simp
  rename_i ih
  simp [ Map.area_cons, ih, ← List.sum_neg, Map.Plane.wedge]

@[simp] theorem _root_.Map.area_replicate_zero n : List.mapArea G List.replicate n 0 = 0 := by
  induction n with
  | zero
  | succ  => simpa [List.replicate_succ]
end Area

/-! ## Flow identities  -/

section Flow
variable {«V» A : Type} [AddCommGroup A] {«G» : Map «V»} {b : List F Dart «V»} {«u» : Dart «V» → A}
/-- Bundle two scalar flows. -/
abbrev _root_.Function.mapPair {α : Type} (x y : α → ℚ) : α → Map.Plane := ν a (x a,y a)
theorem _root_.Map.Flow.pair {l x y } : G.Flow l x → G.Flow l y → G.Flow l F x.mapPair y := by
  intro hx hy
  constructor
  intro
  ext <;> simp [ Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  intro d hd
  simp [ hx.neg d hd, hy.neg d hd]

variable [IsAddTorsionFree A]
theorem _root_.Map.Flow.zero (h : G.Flow b «u») d : d ∉ b → G.flip d = d → «u» d = 0 := by
  intro hd hs
  apply neg_eq_self.mp
  simpa [hs] using h.neg d hd |>.symm

theorem _root_.List.Nodup.sum_boundary_eq [Fintype «V»] :
    b.Nodup → (J Local d b G.flip d = d) → (∀ d
    ∉ b,«u» F G.flip d
    = - «u» d) → V b.map «u» sum = S v S «p» «u» fee v «p» :=
  by
  intro hb hs hn
  classical
  rw [← Fintype.sum_prod_type, ← b.toFinset.sum_add_sum_compl,
    (by
      apply Finset.sum_involution (Local d G.flip d) _ _ _ cap G.flip_flip _
      simp_all
      intro d hd ne eq
      exact ne p neg_eq_self.mp by simpa [eq] using (hn d <| by simp_all).symm
      simp only [Finset.mem_compl,List.mem_toFinset]
      grind [G.flip_flip] : ∑ d ∈ b.toFinsetᶜ, «u» d
          = 0), add_zero, List.sum_toFinset _ hb]

theorem _root_.Map.Flow.boundary_sum [Finite «V»] : G.Flow b «u» → b.Nodup → (J Local d b G.flip d =
    d) →
    V b.map «u» sum = 0 :=
  by
  intro h hb hs
  let := Fintype.ofFinite «V»
  simp [hb.sum_boundary_eq hs h.neg, h.sum]

end Flow

/-! ## Change of names  -/
variable {«V» «W»} {«G» : Map «V»} {b} (e : «V» ≃ «W»)
theorem _root_.Map.totalArea_eq [Fintype «V»] («u»: Dart «V» → Map.Plane) : «u».totalArea = S v
    «u».vertexArea v :=
  finsum_eq_sum_of_fintype _

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/
variable {I : Type} {«V» «B» : I → Type}
    («G» : (i : I) → Map F «V» i) (stub : (i : I) → «B» i → Dart F «V» i)
    (hinj : Q i Function.Injective F stub i) (hfix : Q i Q s V «G» i flip G stub i s = stub i s)
    (φ : Sigma «B» → Sigma «B») (hinv : φ.Involutive)

abbrev _root_.Dart.embedDart i : Dart F «V» i → Dart F Sigma «V» := Function.onDart <| Sigma.mk i
def _root_.Sigma.mapEmbedStub (s : Sigma «B»)  := Dart.embedDart s.1 <| stub s.1 s.2
def _root_.Map.joinFlip (d : Dart <| Sigma «V»)  := by
  classical
  exact if h : fee d.1.2 d.2 ∈ Set.range F stub d.1.1 then Sigma.mapEmbedStub stub <| φ mk d.1.1
      h.choose
  else
    Dart.embedDart d.1.1 F V «G» d.1.1 flip fee d.1.2 d.2

def _root_.Map.joinFlip_stub s :
    Map.joinFlip «G» stub φ F s.mapEmbedStub stub = Sigma.mapEmbedStub stub F φ s := by
  have := Set.mem_range_self (f := stub s.1) s.2
  unfold Map.joinFlip
  split
  change Sigma.mapEmbedStub stub (φ mk s.1 this.choose) = _
  grind
  tauto

theorem _root_.Map.stub_cases {«P» : Dart _ → Prop} (hs : Q s «P» <| Sigma.mapEmbedStub stub s)
    (ho : Q i Q d d ∉ Set.range F stub i → «P» F d.embedDart i) : Q d «P» d := by
    intro mk ⟨i, v⟩ «p»
    by_cases hd : fee v «p» ∈ Set.range F stub i
    let mk s hs' := hd
    simpa [Sigma.mapEmbedStub, hs'] using hs mk i s
    grind

-- 51
def _root_.Map.join : Map <| Sigma «V» := by
  use Map.joinFlip «G» stub φ
  refine Map.stub_cases stub J J
  intro
  rw [Map.joinFlip_stub «G» stub hinj, Map.joinFlip_stub «G» stub hinj, hinv]
  intro i d hd
  have : V «G» i flip d ∉ Set.range F stub i := fun mk s e => hd mk s «G» i
      K involutive.injective hfix .. R e
  unfold Map.joinFlip
  erw [hd.dite_eq_right, this.dite_eq_right, Map.flip_flip]

local notation "K" => Map.join «G» stub hinj hfix φ hinv
theorem _root_.Map.join_flip_stub s : (K).flip F s.mapEmbedStub stub = Sigma.mapEmbedStub stub F φ
    s :=
  Map.joinFlip_stub «G» stub hinj ..

def _root_.Map.WiringReach  := Relation.ReflTransGen μ i j E s (φ mk i s).1 = j

-- 58
theorem _root_.Map.join_preconn_iff [Nonempty.Each «V»] (conn : Q i «G» i |>.Preconn) :
    (K).Preconn ↔ Q i Q j Map.WiringReach φ i j :=
  by
  have hh x y : (K).Reach x y ↔ Map.WiringReach φ x.1 y.1 := by
    constructor
    intro h
    exact h.induct («P» := ν y Map.WiringReach ..) .refl names v «p» ih ih.trans F (by
        refine Map.stub_cases stub J J
        intro s
        rw [Map.join_flip_stub]
        exact .«tail» .refl mk s.2 rfl
        intro i d hd
        exact (show (K).flip F d.embedDart i = Dart.embedDart i F V «G» i flip d from
            hd.dite_eq_right)
            ▸ .refl : Q d Map.WiringReach φ d.1.1 (K |>.flip d).1.1) fee v «p»
    have inner i x y : K |>.Reach ⟨i,x⟩ mk i y
    apply conn i x y |>.map
    intro d
    by_cases hd : d ∈ Set.range F stub i
    obtain ⟨s,rfl⟩ := hd
    simp_all
    simpa [Map.join, Map.joinFlip, hd] using K |>.reach_flip F d.embedDart i
    let mk j y := y
    change Map.WiringReach φ x.1 j → _
    intro h
    induction h
    tauto
    rename_i i j _ e ih
    obtain ⟨s,rfl⟩ := e
    have := K K reach_flip Sigma.mapEmbedStub stub mk i s
    rw [Map.join_flip_stub] at this
    exact V V ih _ trans this trans Res inner
  exact ⟨names h i j Res hh G h ⟨i,Classical.ofNonempty⟩ mk j Classical.ofNonempty,
   names h x y by grind⟩

end

/-!
## Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals
-/

class _root_.HasOpenLift  where
  order {«V» } [Finite «V»] («G» : Map «V») (conn : G.Preconn)
      («S» : Dart «V» → Prop) : (Q d «S» d → G.flip d = d) → ∃ («k» : ℕ) (stub : «k».Fin →
          Dart «V»), stub.Injective ∧
      (Q d d ∈ Set.range stub ↔ «S» d) ∧ G.OpenLift F List.ofFn stub

class _root_.SparseGenus  where
  sparse {«V» } [Finite «V»] {«G» : Map «V»} {«k» } :
    G.Limited «k» → G.Sparse «k»

structure _root_.Nat.PanelCert («M» b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ B B «M» b  2^1000
  test : Env _ → Prop
  name : alphabet → «M».Fin
  valid {«V» } [Finite «V»] («G» : Map «V») terminal
     : Nat.card «V» ≤ «M» → G.Panel terminal → ∃! c: «V» → alphabet,Q v test <| G.env (ν x
         (terminal x,c x)) v
  sound {«V» } [Finite «V»] («G» : Map «V») (terminal : «V» → Option b.Fin)
      (hr : ∃! v, terminal v = Option.some 0)
      (c : «V» → alphabet) (hc : Q v test <| G.env (ν x (terminal x,c x)) v) :
    G.Panel terminal ∧ Function.Injective (name <| c ·) ∧ Nat.card «V» ≤ «M»
  rooted {«V» } [Finite «V»] («G» : Map «V») (terminal : «V» → Option _)
      (c : «V» → alphabet) : (Q v test <| G.env (ν x (terminal x,c x)) v) → «V» →
          E «w» terminal «w» = Option.some 0
attribute [instance] Nat.PanelCert.finite
class _root_.HasPanelCert  where
  scheme «M» b [NeZero b] : Nonempty <| Nat.PanelCert «M» b

/-!
## Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

structure _root_.Nat.Window b «k» where
  «V» : Type
  finite : Finite «V»
  nonempty : Nonempty «V»
  «G» : Map «V»
  conn : G.Preconn
  stub : Fin «k» → Dart «V»
  inj : stub.Injective
  fixed s : G.flip F stub s = stub s
  terminal : «V» → Option F Fin b
  term_fixed v : terminal v ≠ Option.none → G.flip fee v 0 = fee v 0
  sep v : terminal v ≠ Option.none → fee v 0 ∉ Set.range stub

attribute [instance] Nat.Window.finite Nat.Window.nonempty
variable {b}
section
variable {«k»}
inductive _root_.Nat.Window.Subs old : Nat.Window .. → Prop
  | refl : Subs old old
  | replace (newW : Nat.Window b «k»)
      (emptyOld : Q v old.terminal v = Option.none) (emptyNew : Q v newW.terminal v = Option.none)
      (lift : old.G.OpenLift <| List.ofFn old.stub)
      (disk : newW.G.Disk <| List.ofFn newW.stub) : Subs old newW

structure _root_.Nat.Window.Admissible («W» : Nat.Window b «k») (x : b.Fin → Map.Plane)
    («u» : Dart W.V → Map.Plane)  where
  sum v : S «p» «u» fee v «p» = 0
  neg d : d ∉ Set.range W.stub → (d.2 = 0 → W.terminal d.1 = Option.none) → «u» F W.G.flip d = -«u»
      d
  val v t : W.terminal v = Option.some t → «u» fee v 0 = x t

variable {old newW : Nat.Window b «k»} (h : old.Subs newW)
include h
theorem _root_.Nat.Window.Subs.pull {x «u» } : newW.Admissible x «u» → E u' old.Admissible x u' ∧
      (Q s u' F old.stub s = «u» F newW.stub s) ∧ u'.totalArea = «u».totalArea := by
  intro hu
  cases h with
  | refl => tauto
  | replace _ h₁ h₂ lift disk =>
    have : newW.G.Flow F List.ofFn newW.stub «u» := mk hu.sum μ d hd hu.neg d (by simp_all) k h₂ _
    rw [disk _ this]
    let mk v receipt hv he ha := lift _ (by simp) <|
        this.boundary_sum F List.nodup_ofFn.mpr newW.inj <|
      by simp [newW.fixed]
    refine receipt v receipt hv.sum (names d hd _ hv.neg d <| by simp_all) by simp_all mk J ha
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun <| List.ofFn_injective he

theorem _root_.Nat.Window.Subs.exists_iff t :
    (E v newW.terminal v = Option.some t) ↔ E v old.terminal v = Option.some t := by
  cases h
  rfl
  simp_all

theorem _root_.Nat.Window.Subs.unique {t }
    (ht : Q v Q «w» old.terminal v = Option.some t → old.terminal «w» = Option.some t → v = «w») :
    Q v Q «w» newW.terminal v = Option.some t → newW.terminal «w» = Option.some t → v = «w» := by
  cases h
  assumption
  simp_all
end

variable {I : Type} {«k» : I → ℕ}
    («W» : Q i Nat.Window b F «k» i)
    (φ hinv)

def _root_.Function.Involutive.windowGlue  :=
  P Map.join
    J V «W» inj J V «W» fixed φ hinv

def _root_.Sigma.windowTerminals (v : Σ i, V «W» i «V»)  := «W» v.1 |>.terminal v.2
abbrev _root_.Sigma.windowEmbedStub := Sigma.mapEmbedStub J V «W» stub
-- 90
theorem _root_.Function.Involutive.flip_other i d : d ∉ Set.range V «W» i stub →
    (Function.Involutive.windowGlue «W» φ hinv).flip F d.embedDart i =
        Dart.embedDart i p V «W» i G.flip d := ν hd hd.dite_eq_right

-- 91
-- 91
theorem _root_.Function.Involutive.windowFlow_iff (r : b.Fin → Σ i, V «W» i «V»)
    (each : Q t ∃! v, Sigma.windowTerminals «W» v = Option.some t) (hr : Q t Sigma.windowTerminals
        «W» F r
        t = Option.some t)
    «u» x :
    (Function.Involutive.windowGlue «W» φ hinv).Flow (List.ofFn ν t fee F r t 0) «u» ∧
      (ν t «u» fee F r t 0) = x ↔
    (Q i «W» i |>.Admissible x <| «u» ∘ Dart.embedDart («V» := J V «W» «V») i) ∧
      Q s «u» G Sigma.windowEmbedStub «W» F φ s = -«u» F s.windowEmbedStub «W» := by
  have not_mem i d :
      Dart.embedDart i d ∉ List.ofFn (ν t fee F r t 0) ↔
        d.2 = 0 → V «W» i terminal d.1 = Option.none
  rw [List.mem_ofFn]
  let mk v «p» := d
  constructor
  rintro h rfl
  cases he : «W» i |>.terminal v
  rfl
  rename_i t
  exact h ⟨t, by rw [(each t |>.unique F hr t he : r t = .«mk» ..)]⟩ |>.elim
  intro h mk t he
  have := hr t
  grind [Sigma.windowTerminals]
  constructor
  intro mk hu rfl
  constructor
  intro i
  constructor
  exact ν v hu.sum _
  intro d hd hn
  rw [Function.comp_apply, ← hinv.flip_other «W» φ i d hd]
  exact hu.neg _ <| not_mem .. |>.mpr hn
  intro v t ht
  have : r t = .«mk» .. := each t |>.unique F hr t ht
  grind
  intro mk i s
  unfold Sigma.windowEmbedStub
  rw [← Map.join_flip_stub ..]
  refine hu.neg _ <| not_mem .. |>.mpr ν hp J
  by_contra h
  exact V «W» i sep _ h <| by grind
  intro mk h k1
  use ⟨ν v h v.1 |>.sum v.2, J⟩, funext ν t h _ |>.val _ t <| hr t
  refine Map.stub_cases J V «W» stub J J
  intro s _
  simpa  [Function.Involutive.windowGlue, Sigma.windowEmbedStub, Map.join_flip_stub] using k1 s
  intro i d hd hm
  simpa [hinv.flip_other «W» φ i d hd] using V h i neg _ hd F Res not_mem hm
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

variable {n}
theorem _root_.Fin.cycle_induction [NeZero n] {«P» : Fin n → Prop} (base : «P» 0)
    (step : J Q i «P» «P» u i) i : «P» i := by
  obtain _|n := n
  exact i.elim0
  exact i.induction base <| by
    intro j
    simpa  using step j.castSucc

/-- A single linear choice of potential works for all balanced inputs. -/
theorem _root_.Map.Euler.linear_potential [NeZero n] {«X» : Type} [AddCommMonoid «X»] [Module ℚ «X»]
    (z : n.Fin → «X» →ₗ[ℚ] ℚ) :
    ∃ c : Fin n → «X» →ₗ[ℚ] ℚ, Q x S i z i x = 0 → Q i c u i x - c i x = z i x := by
  obtain _|n := n
  simp
  let : Fin _ → «X» →ₗ[ℚ] ℚ := Fin.induction 0 μ i r r + z i.castSucc
  use this
  intro x h
  have aux (i : n.Fin) : this u i.castSucc x - this i.castSucc x = z i.castSucc x
  simp [this]
  refine Fin.lastCases J aux
  have : S i (this u i x - this i x) = S i z i x
  rw [Finset.sum_sub_distrib, h]
  exact sub_eq_zero.mpr <| Equiv.sum_comp F Equiv.addRight 1 J F this x
  grind [Fin.sum_univ_castSucc]

theorem _root_.Map.Euler.area_formula [NeZero n] (x y c : Fin n → ℚ) : (Q i c u i - c i = x i) → S
    i y i = 0 →
    List.mapArea (List.ofFn ν i (x i, y i)) = S i (2*c i + x i) * y i :=
  by
  have aux {n} (x y c : Fin _ → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    List.mapArea w List.ofFn x.mapPair y +
      (2*c 0 + S i x i) * S i y i =
      S i (2*c i + x i) * y i
  induction n
  simp
  rename_i ih
  have := ih F x.comp Fin.succ F y.comp Fin.succ F c.comp Fin.succ
  have : c _ - c 0 = x 0 := hc 0
  rw [List.ofFn_succ, Map.area_cons, List.sum_ofFn,
    Fin.sum_univ_succ x, Fin.sum_univ_succ y,
    Fin.sum_univ_succ ν i _*y i]
  grind [Map.Plane.wedge, Prod.fst_sum, Prod.snd_sum]
  intro hc hy
  obtain _|n := n
  assumption
  simpa [hy] using aux x y c ν i by simpa  using hc i.castSucc

variable {«V»}
def _root_.Map.Euler.rot : Equiv.Perm <| Dart «V» := Equiv.refl «V» K prodCongr Equiv.addRight 1

def _root_.Map.face («G» : Map «V») : Equiv.Perm <| Dart «V» := G.involutive.toPerm.trans
    Map.Euler.rot

structure _root_.Nat.eulerNet «V» b where
  g : Map «V»
  t : Fin b → Dart «V»
  inj : t.Injective
  fixed : Q i g.flip F t i = t i
  conn : g.Preconn

section
variable {b} (n : Nat.eulerNet «V» b)
def _root_.Nat.eulerNet.boundary  := List.ofFn n.t

theorem _root_.Nat.eulerNet.nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem _root_.Nat.eulerNet.fixed_of_mem d : d ∈ n.boundary → n.g.flip d = d := by
  intro hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem _root_.Nat.eulerNet.other {d } : d ∉ n.boundary → n.g.flip d ∉ n.boundary := by
  intro hd he
  apply hd
  rwa [← n.g.flip_flip d, n.fixed_of_mem _ he]

def _root_.Nat.eulerNet.A : Submodule ℚ <| Dart «V» → ℚ where
  carrier := {x | ∀ d ∉ n.boundary, x F n.g.flip d = -x d}
  add_mem' hx hy := by
    intro d hd
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := by
    tauto
  smul_mem' r _ hx := by
    simp_all

def _root_.Nat.eulerNet.B : n.A →ₗ[ℚ] «V» → ℚ where
  toFun x v := S «p» x.val fee v «p»
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem _root_.Nat.eulerNet.flow_iff x : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨ν h funext h.sum, (⟨congrFun ·, x.property⟩)⟩

def _root_.Nat.eulerNet.C : Submodule ℚ <| Dart «V» → ℚ where
  carrier := {c | ∀ d ∉ n.boundary, c F n.g.face d = c d}
  add_mem' hx hy := by
    simp_all
  zero_mem' := cap rfl
  smul_mem' r _ hx := by
    simp_all

theorem _root_.Nat.eulerNet.cross (c : n.C) {d } (hd : d ∉ n.boundary) :
    c.val F Map.Euler.rot d = c.val F n.g.flip d := by
        simpa [Map.face] using c.property _ <| n.other hd

def _root_.Function.netDeriv (c : Dart «V» → ℚ) d   := c F Map.Euler.rot d - c d

def _root_.Nat.eulerNet.toFlow {x : Dart «V» → ℚ} : n.g.Flow n.boundary x → n.B.ker :=
    ν hx mk G .«mk» x hx.neg n.flow_iff _ hx

variable [NeZero b]
def _root_.Nat.eulerNet.D : n.C →ₗ[ℚ] n.B.ker × ℚ where
  toFun c := fee F n.toFlow (by
    constructor
    intro v
    unfold Function.netDeriv
    simp
    exact sub_eq_zero.mpr <| Equiv.sum_comp _ ν «p» c.val _
    intro d hd
    have : c.val w Map.Euler.rot n.g.flip d = c.val d := c.property d hd
    simp [Function.netDeriv, this, n.cross c hd] : n.g.Flow n.boundary <| Function.netDeriv c.val)
        w c.val n.t 0
  map_add' x y := Prod.ext w Subtype.ext Subtype.ext (funext ν d
      by simp [Nat.eulerNet.toFlow,Function.netDeriv,add_sub_add_comm]) rfl
  map_smul' r x := Prod.ext w Subtype.ext Subtype.ext (funext ν d
      by simp [Nat.eulerNet.toFlow,Function.netDeriv,mul_sub]) rfl

theorem _root_.Nat.eulerNet.D_injective : Function.Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have : c.val _ = 0 := congrArg Prod.snd hc
  have h d  :=
    sub_eq_zero.mp <| congrArg (·.1.val.val d) hc
  have hp' v : Q «p» c.val .. = c.val fee v 0
  exact Fin.cycle_induction rfl ν «p» h _ |>.trans
  have hp d : c.val d = c.val _ := hp' ..
  refine Subtype.ext <| funext ν d J
  change c.val d = 0
  rw [← this, hp d, hp <| n.t 0]
  apply n.conn .. |>.const ν v c.val fee v 0
  intro d
  by_cases hd : d ∈ n.boundary
  rw [n.fixed_of_mem d hd]
  rw [← hp d, ← hp _, ← n.cross c hd, h]

def _root_.Nat.eulerNet.single {α : Type} (a i : α) : ℚ :=
  if i = a then 1 else 0

def _root_.Nat.eulerNet.endSpike : b.Fin → n.A := by
  intro i
  use Nat.eulerNet.single <| n.t i
  intro d hd
  have := n.other hd
  simp [Nat.eulerNet.boundary] at hd this
  simp [Nat.eulerNet.single,hd,this,Ne.symm]

def _root_.Nat.eulerNet.spike (d : Dart «V») : n.A := by
  use Nat.eulerNet.single d - Nat.eulerNet.single F n.g.flip d
  intro «p» _
  simp [Nat.eulerNet.single,
    n.g.involutive.eq_iff]
  split_ifs <;> rfl

variable [Fintype «V»]
theorem _root_.Nat.eulerNet.totalFormula {«G» : Map «V»} {l }
    x y c : Function.netDeriv c = x → G.Flow l y → Function.totalArea F x.mapPair y = S d (2*c d +
        x d)*y d := by
  intro hc hy
  rw [Map.totalArea_eq, Fintype.sum_prod_type]
  congr with v
  simpa [Function.vertexArea] using P Map.Euler.area_formula (ν «p» c _) (ν «p» hc.congrFun fee v
      «p») F
      hy.sum v

def _root_.Nat.eulerNet.discrepancy (a : Dart «V» → ℚ) («w» : b.Fin → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := S d a d * y.val d - S i «w» i * y.val F n.t i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul'  := by simp [mul_left_comm .., mul_sub, Finset.mul_sum]

def _root_.Nat.eulerNet.Follows (c : Dart «V» → ℚ) := Q i c w n.g.face n.t i = c F n.t u i

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure _root_.Nat.Runs (D : Type) «M» b where
  perm : Equiv.Perm D
  mark : D → Option F Fin b
  key : D → Fin «M»
  inj : key.Injective
  priority : Q d Q e mark d ≠ Option.none → mark e = Option.none → key d ≤ key e

abbrev _root_.Nat.runsLabel «M» b := «M».Fin × Fin «M» × Option F Fin b

end
variable {D «M» b} (r : Nat.Runs D «M» b)
/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure _root_.Nat.Runs.Check key mark (l l' : «M».runsLabel b)  where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = Option.none ∧ l.2.1.val = u l'.2.1.val
  carry : mark = Option.none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

variable (d)
def _root_.Nat.Runs.step := if r.mark d = Option.none then r.perm d else d

def _root_.Nat.Runs.orbit d   := Set.range (r.step^[·] d)

theorem _root_.Nat.Runs.best : ∃ e ∈ r.orbit d, J Local f F r.orbit d r.key e ≤ r.key f := by
  have := Finite.of_injective _ r.inj
  exact Set.exists_min_image _ r.key eK Set.toFinite <| by tauto

def _root_.Nat.Runs.root := r.best d |>.choose

theorem _root_.Nat.Runs.mem : E i r.step^[i] d = r.root d := (r.best d).choose_spec.1

theorem _root_.Nat.Runs.root_step : r.root F r.step d = r.root d := by
  have opt x := (r.best x).choose_spec.2
  apply r.inj
  apply le_antisymm
  obtain ⟨_|i,hi⟩ := r.mem d
  have : r.key w r.root r.step d ≤ r.key d
  have := Finite.of_injective _ r.inj
  by_cases hd : r.mark d = Option.none
  swap
  simpa [Nat.Runs.step,hd,Nat.Runs.root] using (by tauto)
  let := r.orbit <| r.step d
  by_cases h : ∃ e ∈ this, r.mark e ≠ Option.none
  let receipt e hem he := h
  exact opt _ e hem R r.priority e d he hd
  let receipt e he h := this.toFinite.injOn_iff_bijOn_of_mapsTo (by
    rintro _ ⟨i,rfl⟩
    use u i, Function.iterate_succ_apply' .. R ite_eq_left F not_not.mp ν ne h receipt _ G .intro i
        rfl ne) r.perm.injective.injOn |>.surjOn G .intro 0 rfl
  exact P opt <| show d ∈ this from r.perm.injective (by simpa [Nat.Runs.step,hd] using h) ▸ he
  exact this.trans_eq <| congrArg _ hi
  tauto
  obtain ⟨i,hi⟩ := r.mem _
  exact P opt mk u i hi

theorem _root_.Nat.Runs.root_next : r.mark d = Option.none → r.root F r.perm d = r.root d := by
  intro hd
  simpa [Nat.Runs.step,hd] using r.root_step d

theorem _root_.Nat.Runs.root_stop : r.mark d ≠ Option.none → r.root d = d := by
  intro hd
  let mk i hi := r.mem d
  exact hi.symm.trans <| Function.iterate_fixed (by simp [Nat.Runs.step,hd]) i

theorem _root_.Nat.Runs.invariant {α : Type} (f : D → α) (hf : Q d r.mark d = Option.none → f F
    r.perm d = f d) d :
    f F r.root d = f d := by
  let mk i hi := r.mem d
  exact hi ▸ Function.iterate_invariant (funext ν x by
    grind [Nat.Runs.step]) i d

def _root_.Nat.Runs.root_root := r.invariant r.root r.root_next d

def _root_.Nat.Runs.distance := Nat.find <| r.mem d

theorem _root_.Nat.Runs.bounded : r.distance d < «M» := by
  let f (i : Fin <| r.distance d+1) := r.step^[i.val] d
  simpa  using Nat.card_le_card_of_injective _ F r.inj.comp (by
    intro i j e
    wlog h : i ≤ j generalizing i j
    grind
    have : r.distance d ≤ r.distance d - j.val + i.val
    apply Nat.find_min' _
    rw [Function.iterate_add_apply, show r.step^[i.val] d = r.step^[j.val] d from e,
      ← Function.iterate_add_apply, j.isLt.le_of_lt_succ.sub_add_cancel]
    exact Nat.find_spec <| r.mem d
    omega : Function.Injective f)

def _root_.Nat.Runs.label  : «M».runsLabel b := (r.key <| r.root d, mk _ r.bounded d, r.mark <|
    r.root d)

theorem _root_.Nat.Runs.valid : Nat.Runs.Check F r.key d F r.mark d F r.label d w r.label r.perm d
    := by
  unfold Nat.Runs.label
  constructor
  exact (r.best _).choose_spec.2 _ <| .intro 0 rfl
  intro e
  have := r.inj e
  use Nat.find_eq_zero _ |>.mpr this.symm, congrArg _ this
  intro e
  have  := by_contra ((e <| congrArg _ ·) <| r.root_stop d ·)
  simpa [Nat.Runs.step,this] using (by
    refine Nat.find_eq_iff _ |>.mpr mk w V Nat.find_spec eK r.mem trans r.root_step d J
    rintro (_|i) hi h
    tauto
    exact Nat.find_min _ hi.lt_of_succ_lt_succ w h.trans r.root_step d :
        r.distance d = u w r.distance r.step d)
  intro this
  simp [r.root_next d this]

def _root_.Nat.Runs.Ordered [NeZero b]  := Q d Q i r.mark d = Option.some i → (r.label <| r.perm
    d).2.2 = Option.some u i
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

section
open  Classical
variable {«M» b «V» }
def _root_.Port.panelCheckerMark (t : Option <| Fin b) («p» : Port) := if «p» = 0 then t else
    Option.none
def _root_.Port.panelCheckerKey : «M».Fin → w Option
    Fin b → Port → Fin M 8 «M» := by
  intro n t «p»
  use 4*n.val + p.val + if «p».panelCheckerMark t = Option.none then 4*«M» else 0
  split <;> omega

def _root_.Map.runs («G» : Map «V») (t : «V» → Option b.Fin) (name : «V» → «M».Fin) :
    name.Injective → Nat.Runs F Dart «V» M 8 «M» b :=
    ν hi ⟨«G».face, ν d d.2.panelCheckerMark F t d.1, ν d
        d.2.panelCheckerKey F name d.1 F t d.1, by
    rintro ⟨⟩ ⟨⟩ e
    grind [Port.panelCheckerKey], by
    intro d e hd he
    simp [Port.panelCheckerKey,hd,he]
    omega⟩

section Criterion
variable («G» : Map «V»)  (name )
def _root_.Map.CountEq (r : Nat.Runs _ M 8 «M» b) :=
  Nat.card {d // r.root d = d} + Nat.card «V» =
    Nat.card {d // r.mark d ≠ Option.none ∨ r.key d < r.key F G.flip d} + 1

end Criterion

def _root_.Function.panelCheckerCount («P» : FnP Port) := Nat.card <| Subtype «P»

abbrev _root_.Nat.Tags «M» b := Port → Nat.runsLabel M 8 «M» b
abbrev _root_.Nat.panelCheckerData «M» b := Option b.Fin × «M».Fin × Nat.Tags «M» b
def _root_.PanelChecker.code (d : Dart <| Nat.panelCheckerData «M» b) := d.2.panelCheckerKey
    d.1.2.1 d.1.1
variable (e : Env <| Nat.panelCheckerData «M» b)
def _root_.Env.nextLabel «p» := (e.nbr «p»).1.2.2 <| u J receipt e.nbr «p»
def _root_.PanelChecker.Generate :=
  Q «p» Nat.Runs.Check F PanelChecker.code fee e.self «p» F «p».panelCheckerMark e.self.1 F
      e.self.2.2 «p» F e.nextLabel «p»
def _root_.PanelChecker.left := Function.panelCheckerCount (ν «p» J mk e.self.2.2 «p» =
    PanelChecker.code fee e.self «p») + 1
def _root_.PanelChecker.right :=
  Function.panelCheckerCount ν «p» «p».panelCheckerMark e.self.1 ≠ Option.none ∨ PanelChecker.code
      fee e.self «p» < PanelChecker.code
      F e.nbr «p»
def _root_.PanelChecker.Verify [NeZero b] (e : Env F «M».panelCheckerData b) :=
  (e.self.1 ≠ Option.none → PanelChecker.code F e.nbr 0 = PanelChecker.code fee e.self 0) ∧
  Q «p» Q i «p».panelCheckerMark e.self.1 = Option.some i → (Env.nextLabel e «p»).2.2 = Option.some
      u i

section Data
variable («G» : Map «V») (t : «V» → Option b.Fin) (name : «V» → «M».Fin)
def _root_.Map.panelCheckerView : («V» → «M».Tags b)
    → «V» → Env F «M».panelCheckerData b := ν c G.env ν x (t x,name x,c x)

variable (hi : name.Injective)
local notation "K" => Map.runs «G» t name hi
local notation "ΣK" "k" => Map.panelCheckerView «G» t name
include hi
theorem _root_.Map.generate_iff c :
    (Q v PanelChecker.Generate <| ΣK k c v) ↔ c = μ v «p» K |>.label fee v «p» := by
  constructor
  intro h
  let r := K
  let := c.uncurry
  have h : Q d Nat.Runs.Check F r.key d F r.mark d F this d w this r.perm d := by tauto
  apply Function.uncurry_injective
  change this = r.label
  have key_le d : J mk this d ≤ r.key ..
  simpa [← r.invariant J T this (μ x e V h x carry e) d] using h _ |>.le
  funext d
  induction d using (measure ν d (this d).2.1.val).wf.induction
  rename_i d ih
  by_cases e : J mk this d = r.key d
  have  := le_antisymm F key_le d <| r.valid d |>.le.trans_eq e.symm
  let mk «k» f := h d |>.here e
  let mk k' f' := r.valid d |>.here <| this.symm.trans e
  exact Prod.ext this G Prod.ext w Fin.ext «k».trans k'.symm F f.trans f'.symm
  let mk m «k» := h d |>.there e
  have eq := ih F r.perm d <| by change _ < (this d).2.1.val; dsimp; omega
  have a := h d |>.carry m
  have b := r.valid d |>.carry m
  rw [eq] at a
  have := a.1.symm.trans b.1
  exact Prod.ext this G Prod.ext F Fin.ext (by rw [«k»,(r.valid d |>.there <|
      by omega).2,eq]) F a.2.symm.trans b.2
  rintro rfl v «p»; exact K |>.valid fee v «p»

end Data

variable (N : «M».NameScheme) («S» : «M».SumScheme 5)
abbrev _root_.Nat.NameScheme.panelCheckerAlphabet b :=
    N.alphabet × «M».Tags b × S.alphabet × S.alphabet

variable [NeZero b]
def _root_.Option.panelCheckerRoot (t : Option b.Fin) := Decidable.decide <| t = Option.some 0

local notation "ΣK" "Local" => Env (Option F Fin b × Nat.NameScheme.panelCheckerAlphabet N «S» b)
def _root_.Nat.NameScheme.panelCheckerProject (e : ΣK
    Local) : Env F «M».panelCheckerData b := e.map ν x (x.1,N.name x.2.1,x.2.2.1)
structure _root_.Nat.NameScheme.Fill (e : ΣK Local)  where
  «names» : N.test (e.map ν x x.2.1) e.self.1.panelCheckerRoot
  tags : PanelChecker.Generate G N.panelCheckerProject «S» e
  lhs : S.test (e.map ν x x.2.2.2.1) e.self.1.panelCheckerRoot F PanelChecker.left G
      N.panelCheckerProject «S» e
  rhs : S.test (e.map ν x x.2.2.2.2) e.self.1.panelCheckerRoot F PanelChecker.right G
      N.panelCheckerProject «S» e

def _root_.Nat.NameScheme.panelCheckerAccept (e : ΣK
    Local) :=
  PanelChecker.Verify G N.panelCheckerProject «S» e ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1
variable [Fintype «V»] («G» : Map «V») (t : «V» → Option b.Fin) (hr : ∃! v, t v = Option.some 0)
def _root_.PanelChecker.loc (c : «V» → N.panelCheckerAlphabet «S» b) v   := G.env (ν x (t x,c x)) v

include hr
local notation "L" => PanelChecker.loc N «S» «G» t

theorem _root_.Nat.NameScheme.fill_sound c (hc : Q v
    Nat.NameScheme.Fill N «S» <| L c v) :
    (G.Panel t ↔ Q v N.panelCheckerAccept «S» G L c v) ∧
    Function.Injective (ν v N.name J mk c v) ∧ Nat.card «V» ≤ «M» := by
  have hu : ∃! v, J W Option.panelCheckerRoot t v = Bool.true
  simpa [Option.panelCheckerRoot]
  let receipt conn hi hm := N.sound «G» _ hu _ J V hc «names»
  refine receipt J hi hm
  let name := ν v N.name J mk c v
  let r := Map.runs «G» t name hi
  let q := Map.panelCheckerView «G» t name
  have check c (hc : Q v PanelChecker.Generate <| q c v) :
    G.Panel t ↔ (Q v PanelChecker.Verify <| q c v) ∧ S v PanelChecker.left G q c v = S v
        PanelChecker.right G q c v + 1
  have auxLemma  («P» : Dart «V» → Prop) :
    S v Function.panelCheckerCount (ν «p» «P» (v,«p»)) = Nat.card F Subtype «P»
  simp only [Function.panelCheckerCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter,
  Fintype.sum_prod_type]
  obtain rfl := «G».generate_iff t name hi _ hc
  let := «G».CountEq r ∧ r.Ordered
  rw [(by
    have aux (each : Q i ∃! v, t v = Option.some i)
        (stub : Q v t v ≠ Option.none → G.flip (v,0) = (v,0)) (f : b.Fin → «V») (hf : Q i t F f i
            = Option.some i) :
        G.Disk Res List.ofFn ↔ this
    let n := (⟨«G», ν i (f i, 0), by intro i j e; grind, ν i stub _ <| by simp [hf], conn⟩ :
        Nat.eulerNet ..)
    have mark : Q d Q i r.mark d = Option.some i ↔ d = n.t i
    rintro ⟨v,«p»⟩ i
    simp [r,Map.runs,n,Port.panelCheckerMark]
    have := each i |>.unique (y₂ := v) (hf i)
    grind
    change n.g.Disk n.boundary ↔ n.g.CountEq r ∧ r.Ordered
    unfold Map.CountEq
    have restrict («S» : Submodule ℚ <| Dart «V» → ℚ) «P»
      (h : Function.Bijective fun c : «S» => fun d : Subtype «P» => c.val d.val) :
      Module.finrank ℚ «S» = Nat.card F Subtype «P»
    rw [LinearEquiv.ofBijective (⟨⟨μ c d c.val d.val,cap rfl⟩,cap rfl⟩ : «S» →ₗ[ℚ] Subtype «P» → ℚ)
        h |>.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
    have inB d : d ∈ n.boundary ↔ r.mark d ≠ Option.none
    simp only [Nat.eulerNet.boundary, List.mem_ofFn, Option.ne_none_iff_exists', mark, eq_comm]
    have mem c : c ∈ n.C ↔ Q d c F r.root d = c d
    constructor
    intro hc
    apply r.invariant
    intro d hd
    exact hc d <| by simp [inB,hd]
    intro hc d hd
    erw [← hc _, r.root_next d <| by simpa [inB] using hd, hc]
    have auxLemma «P»
      (hp : Q d «P» d ↔ d ∈ n.boundary ∨ r.key d < r.key F n.g.flip d) :
      Module.finrank ℚ n.A = Nat.card F Subtype «P»
    rw [restrict ..]
    constructor
    intro x y e
    have h d hd  := e.congrFun mk d hd
    ext d
    by_cases hd : d ∈ n.boundary
    grind
    rcases lt_trichotomy _ <| r.key _ with hlt|he|hgt
    exact h d w V hp d mpr .inr hlt
    have zero (z : n.A)  := neg_eq_self.mp <| by rw [← z.property _ hd, ← r.inj he]
    grind
    rw [← neg_inj, ← x.property d hd, ← y.property d hd]
    simp_all
    intro f
    let x d := if h : «P» d then f ⟨d,h⟩ else
      if h : «P» <| n.g.flip d then -f ⟨_,h⟩ else 0
    refine mk (mk x J) J
    intro d hd
    simp  [x]
    have : «P» d → ¬ «P» F n.g.flip d
    simp [hp, hd, n.other hd]
    grind
    grind
    grind
    have sums (d : Dart «V») v : S «p» Nat.eulerNet.single d (v,«p») = Nat.eulerNet.single d.1 v
    by_cases h : v = d.1 <;> simp [Nat.eulerNet.single,h,Prod.ext_iff]
    have bend i : n.B F n.endSpike i = Nat.eulerNet.single J mk n.t i := funext <| sums _
    have rng v : E z n.B z = Nat.eulerNet.single v
    apply n.conn J mk n.t 0 v |>.induct  mk _ bend _
    intro «w» «p» mk z hz
    use z - n.spike («w»,«p»)
    rw [map_sub,hz]
    ext
    simp [Nat.eulerNet.B, Nat.eulerNet.spike, sums]
    choose «u» hu using rng
    have bs {y : _ → ℚ} : n.g.Flow n.boundary y → S i y F n.t i = 0
    intro hy
    simpa [Nat.eulerNet.boundary, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem
    have disk : n.g.Disk n.boundary ↔ Function.Surjective n.D ∧ ∀ c : n.C, n.Follows c.val
    constructor
    intro h
    have g «p» : E c n.D c = «p» ∧ n.Follows c.val
    let x := «p».1.val.val
    have hx := V n.flow_iff _ mpr «p».1.property
    obtain ⟨c, hc⟩ : E c Function.netDeriv c = x
    let mk «p» hp := Map.Euler.linear_potential (LinearMap.proj : Port → _)
    use ν d «p» d.2 (x ∘ Prod.mk d.1), funext ν d hp _ eK hx.sum _
    let mk q hq := Map.Euler.linear_potential (LinearMap.proj : b.Fin → _)
    let z i := q i J W x n.t
    have hz i : z u i - z i = x F n.t i := by tauto
    let a d := 2*c d + x d
    let «w» i := 2*z i + x F n.t i
    let s v := n.discrepancy a «w» F «u» v
    have «k» y z (e : n.B y = n.B z) : n.discrepancy a «w» y = n.discrepancy a «w» z
    rw [← sub_eq_zero, ← map_sub]
    have := V n.flow_iff (y-z) mpr <| by simp [e]
    exact sub_eq_zero.mpr <| P Nat.eulerNet.totalFormula _ hc this |>.symm.trans <| h _ F hx.pair
        this R (by
      simpa only [Nat.eulerNet.boundary, List.map_ofFn, Function.comp_def, Function.mapPair] using
          P Map.Euler.area_formula _ hz <| bs this)
    let c' d := c d - s d.1/2 + «p».2-z 0
    have : c' ∈ n.C
    intro d hnot
    have := «k» F n.spike d («u» d.1 - «u» J mk n.g.flip d) <| by
      rw [map_sub,hu,hu]
      ext
      simp [Nat.eulerNet.B,Nat.eulerNet.spike,sums]
    have eq j : n.t j = n.g.flip d ↔ n.t j = d
    rw [← n.g.involutive.eq_iff, n.fixed]
    simp at this
    conv_lhs at this => simp [Nat.eulerNet.discrepancy, Nat.eulerNet.spike, Nat.eulerNet.single,
        eq, mul_sub]
    simp [Map.face,c',Map.Euler.rot]
    have hh := hc.congrFun F n.g.flip d
    unfold Function.netDeriv at hh
    linear_combination (norm := ring!) hh - this / 2 + hx.neg d hnot / 2
    have traceVal i : c' F n.t i = z i + «p».2-z 0
    have := «k» _ F «u» J mk n.t i <| by rw [bend, hu]
    conv_lhs at this => simp [Nat.eulerNet.discrepancy, Nat.eulerNet.endSpike, Nat.eulerNet.single,
        n.inj.eq_iff]
    linear_combination this / 2
    have gradient d : c' F Map.Euler.rot d - c' d = x d
    simpa [c', Map.Euler.rot, Function.netDeriv] using hc.congrFun d
    refine mk ⟨c',this⟩ mk (Prod.ext w Subtype.ext Subtype.ext (funext gradient) J) J
    simpa using! traceVal 0
    intro i
    simp [Map.face,n.fixed]
    linear_combination gradient _ + traceVal i - traceVal _ - hz i
    refine mk (ν «p» J) ν c J
    exact mk _ (g «p»).choose_spec.1
    let receipt c' hc' hf := g <| n.D c
    rwa [← n.D_injective hc']
    rintro ⟨hs,hf⟩ «u» hu
    let mk c hc := hs (n.toFlow (⟨by
      intro v
      rw [← Prod.fst_sum,hu.sum]
      rfl, μ d hd congrArg
      Prod.fst <| hu.neg d hd⟩ : n.g.Flow n.boundary J T «u»),0)
    have : c.val.netDeriv = J T «u» := congrArg (·.1.val.val) hc
    let y := J X «u»
    have hy : n.g.Flow n.boundary y := ⟨by
      intro v
      rw [← Prod.snd_sum,hu.sum]
      rfl, μ d hd congrArg Prod.snd <| hu.neg d hd⟩
    rw [show «u» = c.val.netDeriv.mapPair y by rw [this]]
    let z i := c.val <| n.t i
    have hz i : z u i - z i = c.val.netDeriv F n.t i
    simp [z, ← hf c i, Map.face, n.fixed, Function.netDeriv]
    rw [P Nat.eulerNet.totalFormula _ rfl hy, Nat.eulerNet.boundary, List.map_ofFn]
    erw [P Map.Euler.area_formula _ hz <| bs hy]
    let f d := (2*c.val d + c.val.netDeriv d)*y d
    have hn d hd  : f F n.g.flip d = - f d
    have h : c.val w Map.Euler.rot n.g.flip d = c.val d := c.property d hd
    simp only [f, hy.neg d hd, Function.netDeriv, h, n.cross c hd]
    ring
    have hs := n.nodup.sum_boundary_eq n.fixed_of_mem hn
    simp [← Fintype.sum_prod_type, Nat.eulerNet.boundary, List.sum_ofFn] at hs
    tauto
    rw [disk]
    have eq : Module.finrank ℚ n.C + Nat.card «V» = Module.finrank ℚ n.A + 1 ↔ Function.Surjective
        n.D
    symm
    letI : AddCommGroup n.B.ker := inferInstance
    have : Function.Surjective n.D ↔ Module.finrank ℚ n.C = Module.finrank ℚ (n.B.ker × ℚ)
    use (LinearEquiv.ofBijective n.D ⟨n.D_injective,·⟩ |>.finrank_eq), ν h
        LinearMap.injective_iff_surjective_of_finrank_eq_finrank h n.D_injective
    rw [this, Module.finrank_prod, Module.finrank_self, ← n.B.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.mpr <| by
        intro f
        use S v f v • «u» v
        ext
        simp [hu,Nat.eulerNet.single], finrank_top, Module.finrank_pi,
      Nat.card_eq_fintype_card]
    omega
    rw [← eq, (by
      apply restrict
      constructor
      intro c c' e
      ext d
      rw [← mem _ c.property d, ← mem _ c'.property d]
      exact e.congrFun mk _ r.root_root _
      intro f
      let c d := f mk _ r.root_root d
      use ⟨c,by simp [mem,c,r.root_root]⟩, funext
        ν d congrArg f <| Subtype.ext d.property : Module.finrank .. = Nat.card {d // r.root d
            = d}), (by
      constructor
      intro h d i hi
      obtain rfl := Res mark hi
      erw [mark]
      let c d : ℚ := if r.root d = n.t u i then 1 else 0
      simpa [c, r.root_stop _ <| inB (n.t u i) (by simp [Nat.eulerNet.boundary])] using!
          h ⟨c,by
        simp [mem,c,r.root_root]⟩ i
      intro h c i
      erw [← Res mark <| h _ i <| mark .. |>.mpr rfl,
          mem _ c.property]
      rfl : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered),
      auxLemma _]
    simp [inB]
    constructor
    exact ν h mk h.stub aux h.each h.stub _ h.terminal_root h.disk
    rintro ⟨stub,num,ord⟩
    have allMarks i : ∃! d, r.mark d = Option.some i
    let «w» i d  := if r.mark d = Option.some i then 1 else 0
    have hs j : (∃! d, r.mark d = Option.some j) ↔ S d «w» j d = 1
    simp [«w», Finset.card_eq_one_iff_existsUnique]
    apply i.cycle_induction
    simpa [ExistsUnique,r,Map.runs,Port.panelCheckerMark]
    intro j hj
    let g d := «w» u j <| r.root d
    have he d : «w» u j d + g F r.perm d = «w» j d + g d
    cases e : r.mark d
    simp [g,«w»,e,r.root_next ..]
    have : r.mark _ = Option.some _ := ord d _ e
    simp [g,«w»,e,r.root_stop ..,this,add_comm]
    rw [hs] at hj ⊢
    simpa [Finset.sum_add_distrib, r.perm.sum_comp, hj] using rfl.sum_congr (s₁ :=
      Finset.univ) Local d he d
    have := by simpa [ExistsUnique,r,Map.runs,Port.panelCheckerMark] using allMarks
    use conn, this, stub, μ f hf aux this stub f hf |>.mpr (by tauto) : G.Panel t ↔
      (Q v t v ≠ none → G.flip .. = (v,0)) ∧
      this), (by
    constructor
    exact ν h ⟨μ v hv r.inj <| h v |>.1 hv, ν d h d.1 |>.2 d.2⟩
    exact fun ⟨hs,ho⟩ v => ⟨(congrArg r.key <| hs v ·), (by tauto)⟩ :
      (Q v PanelChecker.Verify _) ↔
        (Q v t v ≠ none → G.flip _ = (v,0)) ∧ r.Ordered), (by
    rw [Map.CountEq, ← auxLemma, ← auxLemma]
    simp_rw [← (show Q d J mk r.label d = r.key d ↔ r.root d = d from k r.inj.eq_iff)]
    simp [r,PanelChecker.left, Finset.sum_add_distrib, Nat.card_eq_fintype_card]
    rfl : S v PanelChecker.left _ = S v PanelChecker.right _ + 1 ↔ Map.CountEq «G» r)]
  tauto
  rw [check _ J V hc tags]
  change _ ↔ Q v PanelChecker.Verify _ ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty «V» := .intro hr.exists.choose
  simp  [S.sound «G» _ hu _ (ν v (c v).2.2.1) J V hc lhs,S.sound «G» _ hu _ (ν v (c
    v).2.2.2) J V hc rhs,forall_and]
  rfl

def _root_.PanelChecker.cert : «M».PanelCert b where
  alphabet := Nat.NameScheme.panelCheckerAlphabet ..
  finite := inferInstance
  card := by
    simp only [ Nat.card_prod, Nat.card_fun, Nat.card_fin,
      show Nat.card F Option b.Fin = u b by simp ]
    let «u» := «M»+b+2
    have : 8*«u» ≤ «u»^4
    grind
    have hM : 8*«M» ≤ «u»^4
    omega
    have := S.card.trans <| Nat.pow_le_pow_left (show «M»+5+2 ≤ «u»^4 by omega) _
    apply X Nat.mul_le_mul F N.card.trans G Nat.pow_le_pow_left (show «M»+2
        ≤ «u» by omega) _ G Nat.mul_le_mul G Nat.pow_le_pow_left G Nat.mul_le_mul hM G
        Nat.mul_le_mul hM (by simp; omega: u b ≤ «u»^1) 4 G Nat.mul_le_mul this this trans
    simpa only [← pow_add, ← pow_mul] using Nat.pow_le_pow_right (by omega) <| by decide
  name x := N.name x.1
  test e := N.Fill «S» e ∧ N.panelCheckerAccept «S» e
  valid := by
    intro «V» _ «G» t hm h
    let := Fintype.ofFinite «V»
    let receipt c hc «u» := (by
      have auxLemma «P» : Function.panelCheckerCount «P» ≤ 4
      simpa [Function.panelCheckerCount] using Nat.card_le_card_of_injective _ <|
          Subtype.val_injective
          («p» := «P»)
      have := h.each 0
      have hu : ∃! v, J W Option.panelCheckerRoot t v = Bool.true
      simpa [Option.panelCheckerRoot]
      let receipt n hn un := N.valid «G» _ hm hu h.preconn
      let := N.name ∘ n
      obtain ⟨«p», hp, up⟩ : ∃! c, Q v PanelChecker.Generate <| «G».panelCheckerView t this c v
      simp [Map.generate_iff «G» t this (N.sound «G» _ hu n hn).2.1]
      let := «G».panelCheckerView t this «p»
      let receipt a ha ua := S.valid «G» _ hm hu h.preconn J W PanelChecker.left this k
          Nat.succ_le_succ <|
          auxLemma _
      let receipt b' hb ub := S.valid «G» _ hm hu h.preconn J W PanelChecker.right this
        k by
        tauto
      use ν v (n v,«p» v,a v,b' v), ν v ⟨hn v,hp v,ha v,hb v⟩
      intro c hc
      obtain rfl := un _ J V hc «names»
      obtain rfl := up _ J V hc tags
      obtain rfl := ua _ J V hc lhs
      obtain rfl := ub _ J V hc rhs
      rfl : ∃! c, Q v Nat.NameScheme.Fill N «S» <| PanelChecker.loc N «S» «G» t c v)
    use c, ν v mk F hc v N.fill_sound «S» «G» t F h.each 0 c hc |>.1 h v, μ q hq «u» q
        J T hq
  sound := by
    intro «V» _ «G» t hr c hc
    let := Fintype.ofFinite «V»
    let mk h «k» := N.fill_sound «S» «G» t hr c J T hc
    exact mk F h.mpr J X hc «k»
  rooted := by
    intro «V» _ «G» t c hc v
    simpa [Option.panelCheckerRoot] using N.rooted «G» J W Option.panelCheckerRoot t _ (ν «w» (hc
        «w»).1.«names») v
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

/-! ### Environment codec -/

def _root_.Codec.port : Codec Port := Nat.codecFin 4

def _root_.Codec.env {α } (c : Codec α)  :=
  V c.prod w Function.Each.codecPi c.prod Codec.port equiv Env.equiv

@[simp] theorem _root_.Codec.len_port : Codec.port.len = 2 := by
  change Nat.card eK Fin = _
  norm_num

variable {σ α} {c : Codec α} {«w» «k»} {«S» : Signals σ} {z}
theorem _root_.Codec.fast_port : Codec.port.Fast «w» 3 := by
  simpa using LE.le.fast_short (c := Codec.port)  <| by simp

theorem _root_.Codec.easy_env_iff :
    c.env.Easy «w» «S» «k» z ↔ c.Easy «w» «S» «k» J V z self ∧
      Q i c.prod Codec.port |>.Easy «w» «S» «k» ν x z x |>.nbr i := Codec.easy_prod_iff.trans <|
          and_congr_right k Codec.easy_pi_iff

section
variable (h : c.env.Easy «w» «S» «k» z)
include h
theorem _root_.Codec.Easy.self : c.Easy «w» «S» «k» J V z self :=
  Codec.easy_env_iff.mp h

def _root_.Codec.Easy.nbr i := Codec.easy_env_iff.mp h |>.2 i

/-! ### Specification -/

end
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
/-- Name space. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames := 2 ^ s.B J G 10 20

/-- Shrink goal. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink := s.B <| 2 *
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap

/-- Block size cap. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize := s.B <| 10^950

/-- Bit budget for the scheme. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget := s.B <| 10^100

/-- Bit-combination width for Phase A certificates. -/
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoWidth := s.B 1000

structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme extends
    s.mesoNames.SepScheme
    s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : s.mesoNames.codecFin.Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : s.mesoWidth.Test (s.mesoNames.codecFin.prod codec).env.src s.mesoBudget test

class _root_.HasMeso  where
  scheme s : Nonempty <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme s
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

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

/-- Single-vertex rule. -/
structure _root_.LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

/-- States encodable in `w` bits, payloads of at most `w` bits in each
direction, weights in {-1,0,1}. -/
structure _root_.LocalRule.Small (r : _root_.LocalRule) «w»  where
  card : Nat.card r.state ≤ J B «w»
  fst s «p» : (r.msg s «p»).1 < J B «w»
  snd s «p» : (r.msg s «p»).2 < J B «w»
  wt s : |r.wt s| ≤ 1

theorem _root_.LocalRule.Small.mono {r : LocalRule} {«w» w' } : r.Small «w» → «w» ≤ w' → r.Small w'
    :=
  μ h hw let := hw.pow_le_pow_right <| by decide
  ⟨h.card.trans this,
   μ s «p» h.fst .. R this, μ s «p» h.snd .. R this, h.wt⟩

variable {«V» I : Type}
def _root_.Function.messages (r : «V» → LocalRule) (s : Q v r v |>.state) (d : Dart «V»)  :=
  r d.1 |>.msg F s d.1 d.2

theorem _root_.LocalRule.card_states [Finite «V»] {r: «V» → LocalRule} {«w» } (hr : Q v r v
    |>.Small «w») :
    Nat.card Q v r v |>.state ≤ J B  M «w» F Nat.card «V» := by
  let := Fintype.ofFinite «V»
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card ,
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod Local v hr v |>.card

theorem _root_.LocalRule.abs_prod_wt [Fintype «V»] {r : «V» → LocalRule}
    {«w» } (hr : Q v r v |>.Small «w») (s : Q v r v |>.state) : |∏ v, V r v wt F s v| ≤ 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ _ Local v hr v |>.wt _
  simp

variable («G» : Map «V») (r leg) (x : I → ℕ × ℕ)
structure _root_.Map.Matched (m : Dart «V» → ℕ × ℕ)  where
  flip d : d ∉ Set.range leg → m F G.flip d = V m d swap
  leg i : m F leg i = x i

/-- Open partition function on a finite map with designated legs. -/
def _root_.Map.partition  :=
  ∑ᶠ s ,
    if G.Matched leg x <| Function.messages r s then ∏ᶠ v, V r v wt F s v
    else 0

theorem _root_.Map.partition_eq [Fintype «V»] [Fintype Q v r v |>.state] :
    G.partition r leg x =
      S s if G.Matched leg x F r.messages s then ∏ v, V r v wt F s v
        else 0 := by simp [Map.partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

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

/-- Replacement summand with `s` legs. -/
structure _root_.Nat.Piece s where
  «V» : Type
  [finite : Finite «V»]
  size : Nat.card «V» ≤ 3*s
  «G» : Map «V»
  rule : «V» → LocalRule
  leg : s.Fin → Dart «V»
  inj : leg.Injective
  fixed i : G.flip F leg i = leg i
  preconn : G.Preconn
  disk : G.Disk <| List.ofFn leg
  e : ℤ

attribute [instance] Nat.Piece.finite

variable {s}
/-- Integer-valued partition function, without the factor of `2^e`. -/
def _root_.Nat.Piece.eval : Nat.Piece s → FnZ (s.Fin → ℕ × ℕ) := ν t t.G.partition t.rule t.leg

structure _root_.Nat.Piece.Bounds (t : Nat.Piece s) («K» «M» L H «w» : ℕ)  where
  lower : -L*«w» ≤ t.e
  upper : t.e ≤ B H «M»*«w»
  wide v : t.rule v |>.Small <| 1000*u «K»*«w»
  narrow : (-L+«M»)*«w» < t.e → t.e < H*«w» → Q v t.rule v |>.Small <| 1000*«w»

/-- All patches of size ≤ K and width w expand within given budgets. -/
def _root_.Nat.CanExpand «K» «M» L H «w»   :=
  ∀ {«V» } [Finite «V»] , Nat.card «V» ≤ «K» →
    ∀ («G» : Map «V») r, (Q v r v |>.Small «w») → ∀ {s }, OVal s →
    Q leg leg.Injective → (Q i G.flip F leg i = leg i) →
    ∃ (c : ℕ) (t : c.Fin → Nat.Piece s),
      c ≤ J B  M 2 «w» ∧
      Q i t i |>.Bounds «K» «M» L H «w» ∧
      Q x G.partition r leg x =
        S i T 2 ℝ ^ V t i e * V t i eval x

def _root_.Diagonal.PatchRule  :=
  Q «K» J E «M»
    Q L Q H 2*«M» < L → 2*«M» < H →
      tail «w» Filter.atTop Nat.CanExpand «K» «M» L H «w»

/-- Assembly node supplying the patch rule from the crossing rule. -/
def _root_.CrossingImpliesPatch  := CrossingRule → Diagonal.PatchRule
end

section
open Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

variable {«V» I : Type}
structure _root_.Map.Led («G» : Map «V») (n «p» : «V» → I)  where
  part : G.Part «p»
  leader : Q v E «w» «p» «w» = «p» v ∧ n «w» = «p» v

variable [DecidableEq I] [Fintype «V»]
def _root_.Separator.vol («p» : «V» → I) i   := S v if «p» v = i then 1 else 0

variable («G» : Map «V») («p» : «V» → I)
def _root_.Map.separatorWt i j   :=
  S d if «p» d.1 = i ∧ i ≠ j ∧ «p» J mk G.flip d = j then 1 else 0

theorem _root_.Separator.wt_symm i j : «G».separatorWt «p» i j = Map.separatorWt «G» «p» j i :=
  by
  apply G.involutive.toPerm.sum_equiv
  intro d
  change _ = if «p» J mk G.flip d = j ∧ j ≠ i ∧ «p» (G.flip <| G.flip d).1 = i then _ else _
  grind [G.flip_flip]

variable [Fintype I]
def _root_.Map.separatorDegree «G» («p» : «V» → I) i := S j Map.separatorWt «G» «p» i j

def _root_.Map.separatorLoad «G» («p» : «V» → I) «Q» i := «Q» * Map.separatorDegree «G» «p» i +
    Separator.vol «p» i

/-- Predicate isolating the sufficient properties of a round. -/
structure _root_.Map.Step «G» («p» : «V» → I) «Q» (f : I → I)  where
  idem : Q i f F f i = f i
  heavy : Q i f i ≠ i → «G».separatorLoad «p» «Q» i < 1024 * «Q» * Map.separatorWt «G» «p» i F f i
  light : Q i Q j f i = i → f j =
      j → 1024 * «Q» * «G».separatorWt «p» i j ≤ «G».separatorLoad «p» «Q» i

theorem _root_.Map.hist «G» («p» : «V» → I) i «P»
    [DecidablePred «P»] :
    S j (if «P» j then Map.separatorWt «G» «p» i j else 0) =
      S v if «p» v = i then
        S t if i ≠ «p» J mk G.flip fee v t ∧ «P» F «p» J mk G.flip fee v t then 1 else 0
      else 0 := by
  simp only [Map.separatorWt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  congr with v
  rw [sum_comm]
  by_cases hv : «p» v = i
  simp [hv,@and_comm (i ≠ _) _, ite_and]
  simp_all

def _root_.Nat.separatorLayer m (a : FnN I) (ha : Q i a i ≤ m) :
    S i a i = ∑ t ∈ m.range, V univ.filter (t < a ·) card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply rfl.sum_congr
  intro i _
  rw [←card_filter, show m.range.filter _ = range _ by
    ext; simp; exact and_iff_right_of_imp <| by grind,
    card_range]

/-! ## Iterating -/
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section

variable {I «V»}
/-- Unique solution of a triangular recursion. -/
theorem _root_.Separator.triangular {I A : Type} [Nonempty A] {r } (h : WellFounded r)
    (Φ : (I → A) → I → A) (tri : ∀ i f g, (Q j r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, Q i f i = Φ f i := by
  classical
  let : Q i (Q j r .. → A) → A :=
    μ i g Φ (ν j if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix  this
  have  := ν i h.fix_eq this i R P tri _ μ j hj dite_eq_left hj
  use f, this, μ g hg funext ν i J
  exact h.induction i μ j ih hg j R tri j g f ih R this j

section
variable {«M»}
/-- Distance and uphill port. -/
abbrev _root_.Nat.parentLabel «M» := Fin «M» × Port
def _root_.Nat.parentLabel.parentDepth (c : Nat.parentLabel «M»)  := c.1.val
def _root_.Bool.parentTest (e : Env <| Nat.parentLabel «M») root   :=
  (Q i e.self.parentDepth ≤ Nat.parentLabel.parentDepth J mk e.nbr i + 1) ∧
  (root = Bool.true → e.self.parentDepth = 0 ∧ e.self.2 = 0) ∧
  (root = Bool.false → e.self.parentDepth = Nat.parentLabel.parentDepth J mk e.nbr e.self.2 + 1 ∧
    Q i e.self.parentDepth = Nat.parentLabel.parentDepth J mk e.nbr i + 1 → e.self.2 ≤ i)

def _root_.Map.Valid («G»: Map «V») (root : FnB «V») («p» : «V» → Nat.parentLabel «M») := Q v
    Bool.parentTest G G.env «p» v <| root v

variable {«G» root } {«p» : «V» → Nat.parentLabel «M»}
inductive _root_.Map.Path («G» : Map «V») (root : «V» → Bool) : «V» → ℕ → Prop
  | nil x : root x = Bool.true → Path «G» root x 0
  | step {x y n } : G.Adj x y → Path «G» root y n → Path «G» root x u n

theorem _root_.Map.Valid.root_iff (h : Map.Valid «G» root «p») v : root v = Bool.true ↔
    Nat.parentLabel.parentDepth F «p» v
    = 0 := by
  have := h v |>.2
  cases e : root v <;> simp_all

/-- Uphill along port `i`. -/
abbrev _root_.Port.sends («p» : «M».parentLabel) i :=
    p.parentDepth ≠ 0 ∧ i = «p».2
def _root_.Map.parentChild («G» : Map «V») («p» : «V»
    → «M».parentLabel) v i :=
  Port.sends F «p» J mk G.flip fee v i J receipt G.flip fee v i
instance {v i } : Decidable <| Map.parentChild «G» «p» v i := by
    unfold Map.parentChild; infer_instance

section
variable (h : Map.Valid «G» root «p»)
include h
theorem _root_.Map.Valid.send_eq d : d.2.sends F «p» d.1 → u w Nat.parentLabel.parentDepth «p» J mk
    G.flip d
    = Nat.parentLabel.parentDepth F «p» d.1 :=
  by
  intro hs
  let mk v i := d
  change i.sends F «p» v at hs
  obtain ⟨hn, rfl ⟩ := hs
  exact (h v|>.2.2 p Bool.eq_false_iff.mpr mt V h.root_iff v mp hn).1.symm

/-- Induct from root(s) toward leaves. -/
theorem _root_.Map.Valid.topDown {«P» : FnP «V»} (base : Q v root v = Bool.true → «P» v)
    (step : Q v Q i «G».parentChild «p» v i → «P» v → «P» J mk G.flip fee v i) v : «P» v := by
  induction v using measure J w Nat.parentLabel.parentDepth «p» |>.wf.induction
  rename_i v ih
  by_cases hr : root v = Bool.true
  tauto
  have : Port.sends .. := mk F hr.mt V h.root_iff v mpr rfl
  simpa using step _ J receipt G.flip fee v J receipt «p» v (by simpa [Map.parentChild] using this)
      G ih _ F
      Nat.lt_of_succ_le X h.send_eq fee v J receipt «p» v this le

def _root_.Map.Valid.reached v :=
  h.topDown («P» := ν v E x root x = Bool.true ∧ G.Reach v x)
    (by tauto)
    (fun v i _ receipt x e h => receipt x e G.reach_flip _ |>.symm.trans h) v

theorem _root_.Map.Valid.preconn (hr : ∃! x, root x = Bool.true) : G.Preconn := by
  intro x y
  let receipt _ e hx := h.reached x
  let receipt _ e' hy := h.reached y
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem _root_.Map.Valid.le {q } : «G».Valid root q → «p» ≤ q := by
  intro hq
  have dep {«p» q : «V» → «M».parentLabel} (h : «G».Valid root «p») (hq : «G».Valid root q) v :
    V «p» v parentDepth ≤ V q v parentDepth
  apply P hq.topDown v
  intro x e
  exact h.root_iff x e ▸ Nat.zero_le _
  intro x i hc ih
  have := hq.send_eq _ hc
  simp at this
  exact this ▸ (h _ |>.1 _).trans (by simpa  :
    u w Nat.parentLabel.parentDepth «p» (G.flip <| G.flip _).1 ≤ _)
  have this x := le_antisymm (by tauto) W dep hq h x
  intro v
  use V this v le
  cases e : root v
  apply h v|>.2.2 e |>.2
  simp
  rw [this,this]
  exact hq v|>.2.2 e |>.1
  exact (h v|>.2.1 e).2.trans_le bot_le

end
theorem _root_.LE.le.exists_valid [Finite «V»] (hm : Nat.card «V» ≤ «M») (hg : G.Preconn)
    (hr : ∃! x, root x = Bool.true) : ∃ «p» : «V» → «M».parentLabel, Map.Valid «G» root «p» := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex v  := by
    apply hg r v |>.induct («P» := ν v E n Map.Path «G» root v n) (by tauto)
    exact fun x i mk n h => mk _ .step V G.adj_flip _ symm h
  let d v := Nat.find <| hex v
  have path v : Map.Path «G» root v <| d v := Nat.find_spec _
  have zero v e : d v = 0 := Nat.eq_zero_of_le_zero <| Nat.find_min' _ <| .nil _ e
  have lip v i : d v ≤ d _ + 1 :=
    Nat.find_min' _ <| .step F G.adj_flip (v, i) <| path _
  have down v (e : root v = Bool.false) : E i d v = d .. + 1
  have := path v
  generalize hv : d v = n at this
  cases this with
  | nil _ ee => simp [e] at ee
  | step a this =>
    obtain ⟨i, rfl⟩ := a
    use i, le_antisymm (hv ▸ lip ..) p Nat.succ_le_succ Nat.find_min' _ this
  have bound v : d v < «M»
  have surj «k» z (hk : «k» ≤ d z) : E x d x = «k»
  induction z using measure d |>.wf.induction
  rename_i z ih
  rcases hk.eq_or_lt with he | this
  tauto
  let mk i hi := down z <| Bool.eq_false_iff.mpr ν t by have := zero z t; omega
  apply ih _ hi.symm.le.lt_of_succ_le
  omega
  choose f hf using fun «k» : Fin _ => surj «k» v k.isLt.le_of_lt_succ
  have := Nat.card_le_card_of_injective f names i j e Fin.ext <| hf i K symm.trans by simp_all
  simp at this
  grind
  have slot v : E i (root v = Bool.true → i = 0) ∧
      (root v = Bool.false → d v = d J mk G.flip (v, i) + 1 ∧
        Q j d v = d .. + 1 → i ≤ j)
  cases e : root v
  let receipt i hi hmin := wellFounded_lt.has_min _ <| down v e
  use i, (by simp), k mk hi μ j hj not_lt.mp <| hmin j hj
  simp
  choose slot hs using slot
  use ν v (mk _ bound v, slot v), ν v ⟨lip v, ν e mk G zero v e hs v |>.1 e, hs v |>.2⟩

section
variable («G» «p» )
def _root_.Map.subpay (s : FnN «V») (v : «V») (i : Port)  :=
  if Map.parentChild «G» «p» v i then s J mk G.flip fee v i else 0
def _root_.Map.Totals (wt s : FnN «V»)  :=
  Q v s v = wt v + S i Map.subpay «G» «p» s v i
end

variable {s wt : «V» → ℕ}
theorem _root_.Map.Valid.parentTotals
    (h : «G».Valid root «p») wt : ∃! s, Map.Totals «G» «p» wt s := by
  apply Separator.triangular V measure («M» - Nat.parentLabel.parentDepth <| «p» ·) wf _
  intro v a b hab
  congr 1
  congr with i
  unfold Map.subpay
  split
  next hc =>
    have := h.send_eq _ hc
    simp at this
    have : Nat.parentLabel.parentDepth F «p» J mk G.flip fee v i < «M» := («p» _).1.isLt
    apply hab
    change «M» - Nat.parentLabel.parentDepth _ < «M» - Nat.parentLabel.parentDepth _
    omega
  rfl

section
variable [Fintype «V»] (ht : «G».Totals «p» wt s) (hp : Map.Valid «G» root «p») (hr : ∃! x, root x =
    Bool.true)
include ht hp hr
theorem _root_.Map.Totals.root_val r : root r = Bool.true → s r = S v wt v := by
  intro er
  classical
  have : S v s v = _ := rfl.sum_congr Local v ht v
  rw [Finset.sum_add_distrib, (calc
    _ = S d Map.subpay .. := Fintype.sum_prod_type .. |>.symm
    _ = S d if d.2.sends F «p» d.1 then s d.1 else 0 :=
      P G.involutive.toPerm.sum_equiv k rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      congr with v
      by_cases hv : v = r
      subst v
      simp [ hp.root_iff r er]
      have : Nat.parentLabel.parentDepth _ ≠ 0 := ν h hv G hr.unique F V hp.root_iff v mpr h er
      simp [Port.sends, this, hv] : S v S i Map.subpay .. = S v if v = r then 0 else s v)] at this
  apply Nat.add_right_cancel
  rw [←this]
  conv_lhs => lhs; rw [show s r = S v if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  grind

theorem _root_.Map.Totals.bound v : s v ≤ S «u» wt «u» := by
  apply hp.topDown  μ v e ht.root_val hp hr v e |>.le ..
  intro v i hc ih
  rw [ht v] at ih
  have : Map.subpay .. ≤ S j «G».subpay «p» s v j :=
    Finset.single_le_sum (by omega) <| Finset.mem_univ i
  grind [Map.subpay]
end

/-! ## Names by intervals -/

section
variable («G» )
def _root_.Map.parentStart («p» : «V» →
    «M».parentLabel) s v i   :=
  1 + S j if j < i then Map.subpay «G» «p» s v j else 0
def _root_.Map.Prefix (root : FnB «V») («p» : «V» → «M».parentLabel) (s n : FnN «V»)  :=
  Q v (root v = Bool.true → n v = 0) ∧
    Q i «G».parentChild «p» v i → n J mk G.flip fee v i = n v + Map.parentStart «G» «p» s v i
end

variable {n}
variable (hn : Map.Prefix «G» root «p» s n)

/-- Select a point of a weighted finite sequence by its cumulative mass. -/
theorem _root_.Separator.Parent.window («w» : FnN «M».Fin) x : x < S i «w» i → E i (S j if j < i
    then «w» j else 0) ≤ x ∧
         x < (S j if j < i then «w» j else 0) + «w» i := by
  intro h
  induction «M» generalizing x
  tauto
  rename_i ih
  rw [Fin.sum_univ_succ] at h
  by_cases hx : x < «w» 0
  use 0
  simp_all
  let receipt i lo hi := ih («w» ·.succ) C x F «w» 0 <| by omega
  use i.succ
  simp [Fin.sum_univ_succ]
  omega

theorem _root_.Map.Prefix.numbering [Fintype «V»] (hn : «G».Prefix root «p» s n)
    (hp : «G».Valid root «p») (ht : «G».Totals «p» J k 1 s) (hr : ∃! x, root x = Bool.true) :
    n.Injective ∧ Q v n v < Nat.card «V» := by
  have aux x v : n v ≤ x → x < n v + s v → E y n y = x
  intro lo hi
  induction v using measure (x - n ·) |>.wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    tauto
    rw [ht v] at hi
    let receipt i hlo hhi := P Separator.Parent.window <|
        show x - n v - 1 < S i «G».subpay «p» s v i
        by grind
    have : «G».parentChild «p» v i
    grind [Map.subpay]
    rw [Map.subpay, ite_eq_left this] at hhi
    apply ih _
    change x - n _ < x - n v
    all_goals rw [hn v |>.2 i this, Map.parentStart]; simp only [Port] at *; omega
  let receipt r er _ := id hr
  have := hn r |>.1 er
  choose f hf using fun i : Fin <| Nat.card «V» =>
    by
    apply aux i.val r
    omega
    simpa [this, by simpa  using ht.root_val hp hr r er] using i.isLt
  have := V Fintype.bijective_iff_injective_and_card f mpr ⟨names i j e by grind, by simp⟩
  constructor
  intro a b h
  let mk i hi := this.surjective a
  let mk j hj := this.surjective b
  grind
  intro v
  let mk i hi := this.surjective v
  grind

/-! ## Packaging the local certificates -/

abbrev _root_.Nat.parentRow «M» t «u» := Nat.parentLabel «M» × Fin u t × Fin «u»
theorem _root_.Separator.Parent.row_card «M» t «u» «X» : 2 ≤ «X» → «M» ≤ «X» → u t ≤ «X»^2 → «u» ≤
    «X»^2 → Nat.card G
    «M».parentRow t «u» ≤ «X»^10 := by
  intro hX h ht hu
  simp only [ Nat.card_prod, Nat.card_fin]
  refine le_trans (b := «X» ^ 7) J <| Nat.pow_le_pow_right (by omega) <| by decide
  exact Nat.mul_le_mul G Nat.mul_le_mul h F hX.pow_le_pow_left 2 G Nat.mul_le_mul ht hu R le_of_eq
      (by ring)

variable {t «u»}
def _root_.Env.parentRead (e : Env G «M».parentRow t
    «u») i   :=
  if Port.sends (e.nbr i).1.1 J receipt e.nbr i then (e.nbr i).1.2.1.val else 0
variable (e : Env G «M».parentRow t «u») (r )
def _root_.Env.parentCheck «w»   :=
  Bool.parentTest F e.map Prod.fst r ∧ e.self.2.1.val = «w» + S i e.parentRead i
def _root_.Separator.Parent.CountCheck «w»   :=
  e.parentCheck r «w» ∧
  (r = Bool.true → e.self.2.2.val = e.self.2.1.val) ∧
  Q i e.self.2.2 = (e.nbr i).1.2.2

def _root_.Separator.Parent.NameCheck :=
  e.parentCheck r 1 ∧
  (r = Bool.true → e.self.2.2.val = 0) ∧
  Q i Port.sends (e.nbr i).1.1 J receipt e.nbr i →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + S j if j < i then e.parentRead j else 0)
variable (c : «V» → «M».parentRow t «u»)
theorem _root_.Separator.Parent.checked (h : Q v Env.parentCheck G G.env c v F root v <| wt v) :
    «G».Valid root J T c ∧
    «G».Totals J T c wt ν v (c v).2.1.val := mk J T h J X h

/-- Local certificate for sums. -/
def _root_.Nat.sumScheme «M» «B» : Nat.SumScheme «M» «B» where
  alphabet := «M».parentRow ..
  finite := inferInstance
  card := by
    have ht : u M «M» «B» ≤ B B «M» «B»  2^2
    grind
    apply P P P Separator.Parent.row_card ht ht
    omega
    omega
  test := Separator.Parent.CountCheck
  total r := r.2.2.val
  valid {«V»} _ «G» root hm hr hg wt hw := by
    let := Fintype.ofFinite «V»
    have := Finset.sum_le_sum (s:=Finset.univ) (Local «u» hw «u») R by
        simpa using hm.mul_le_mul_right «B»
    let mk «p» hp := hm.exists_valid hg hr
    let receipt s ht uniq := hp.parentTotals wt
    let c v : Nat.parentRow .. :=
      («p» v, mk _ Nat.lt_succ_of_le <| ht.bound hp hr v R this, mk _ this.lt_succ_of_le)
    use c, ν v receipt (by tauto) (ht.root_val hp hr v · |>.symm) k rfl
    intro b hb'
    let mk hp' ht' := Separator.Parent.checked  b J T hb'
    let mk r er := hr.exists
    have eq v := (congrArg Fin.val <| hp'.preconn hr v r |>.const (ν x (b x).2.2) ν d (hb' d.1).2.2
        d.2).trans <| hb' r|>.2.1 er K trans ht'.root_val hp' hr r er
    have := le_antisymm F hp'.le hp F hp.le hp'
    rw [this] at ht'
    exact funext ν v Prod.ext F this.congrFun v G Prod.ext F Fin.ext W uniq _ ht' v w Fin.ext eq v
  sound _ _ hr _ b hb' v := by
    obtain ⟨hp,ht⟩ := Separator.Parent.checked b J T hb'
    let mk r er := hr.exists
    exact (congrArg Fin.val <| hp.preconn hr v r |>.const (ν x (b x).2.2) ν d (hb' d.1).2.2
        d.2).trans <| hb' r|>.2.1 er K trans ht.root_val hp hr r er

/-- Number-and-connect certificate. -/
def _root_.Nat.nameScheme «M» : Nat.NameScheme «M» where
  alphabet := «M».parentRow ..
  finite := inferInstance
  card := by
    have : u «M» ≤ B «M» 2^2
    grind
    apply P P P Separator.Parent.row_card this
    all_goals omega
  test := Separator.Parent.NameCheck
  name r := r.2.2
  valid {«V»} _ «G» root hm hr hg := by
    let := Fintype.ofFinite «V»
    let mk «p» hp := hm.exists_valid hg hr
    let receipt s this uniq := hp.parentTotals k 1
    obtain ⟨n, hn⟩ : E n «G».Prefix root «p» s n
    let up v := G.flip fee v J receipt «p» v
    let Φ (n : FnN «V») v := if root v then 0 else n J mk up v +
        «G».parentStart «p» s J mk up v J receipt up v
    let receipt n hn _ := Separator.triangular (measure ν v Nat.parentLabel.parentDepth _).wf Φ <|
        by
      intro v a b hab
      dsimp  [Φ]
      split
      rfl
      next hr =>
        rw [hab _ F Nat.lt_of_succ_le (hp.send_eq _ mk w hr.mt hp.root_iff v rfl).le]
    use n, ν v ⟨ν e hn v R ite_eq_left e, μ i hc J⟩
    apply hn _ |>.trans
    simp [Φ, hc.1.mt eK hp.root_iff, (by simp [up, ← hc.2] : up J mk G.flip fee v i = fee v i)]
    have rangeS v  := Nat.lt_succ_of_le <| le_trans
      (by simpa  using this.bound hp hr v) hm
    let c v : Nat.parentRow .. := («p» v, mk _ rangeS v,
      mk _ hm.lt_of_lt_of_le <| hn.numbering hp this hr |>.2 v)
    use c, ν v mk (by tauto) hn v
    intro b hb
    let mk hp' ht' := Separator.Parent.checked  b J T hb
    have p_eq := le_antisymm F hp'.le hp F hp.le hp'
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have : «G».Prefix root «p» s ν v (b v).2.2.val
    exact p_eq ▸ s_eq ▸ J X hb
    refine funext ν v Prod.ext F p_eq.congrFun v G Prod.ext w Fin.ext s_eq.congrFun v F Fin.ext J
    apply P hp.topDown v
    intro v e
    exact F J mk this v e R F J mk hn v e
    intro v i hc ih
    exact (this v |>.2 i hc) R congrArg (· + _) ih R G J receipt hn v i hc
  sound {«V»} _ «G» root hr c hc := by
    let := Fintype.ofFinite «V»
    let mk hp this := Separator.Parent.checked  c J T hc
    have : Function.Injective _ :=
      J P e Map.Prefix.numbering J X hc hp this hr |>.1 <| congrArg Fin.val e
    use hp.preconn hr, this
    simpa using this.card_le_card_of_injective _
  rooted «G» root c hc v := by
    let receipt r er _ := (Separator.Parent.checked  c J T hc).1.reached v
    tauto
end
end
