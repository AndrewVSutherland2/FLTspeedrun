-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSL

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type} {«S» : Signals σ} {«w» «k» l m}
/-! ### Parallel derivations -/

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : Q i Bit «w» «S» «k» <| a i) :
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
    (a : Fin n → σ → Bool) (ha : Q i a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit «w» «S» u «k» ν s f (a · s) :=
  h.trans <| .step hn a (.inl <| ha ·) f
    <| .stop <| w Set.singleton_subset_iff.mpr .inl Res Set.mem_insert

namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : Q i Bit «w» «S» «k» <| a i) (hw : Nat.card I ≤ max 4 «w») (f : (I → Bool) → Bool) :
    Bit «w» «S» u M F Nat.card I «k» ν s f (a · s) := by
  let e := Finite.equivFin I
  simpa using Makes.range h |>.gateFin hw (a <| e.symm ·)
    (ν i .intro _ rfl) ν «u» f («u» <| e ·)

variable {a b c}
variable (h : Bit «w» «S» «k» a)
include h
theorem map (f : Bool → Bool) : Bit «w» «S» u «k» (f <| a ·) :=
  by
  apply Makes.gateFin h (n:=1) _ G Function.const _ a _ (f <| · 0)
  omega
  simp
theorem map₂ (g : Bit «w» «S» l b) (f : Bool → Bool → Bool) :
    Bit «w» «S» u B «k» l ν s f F a s <| b s :=
  by
  apply Makes.union h g |>.gateFin  _ ![a, b] _ ν x f F x 0 <| x 1
  omega
  simp

theorem map₃ (g : Bit «w» «S» l b) (i : Bit «w» «S» m c) (f : Bool → Bool → Bool → Bool) :
    Bit «w» «S» u B B «k» l  m ν s f F a s F b s <| c s :=
  by
  apply Makes.union h g |>.union i |>.gateFin  _ ![a, b, c] _ ν x f F x 0 F x 1 <| x 2
  omega
  simp [Fin.forall_fin_succ]

theorem not : Bit «w» «S» u «k» (! a ·) := h.map _
theorem eq (g : Bit «w» «S» l b) : Test «w» «S» u B «k» l ν s a s = b s :=
  by
  apply (h.map₂ g (· == ·)).test.congr
  simp
end Bit

namespace Test
variable {«P» «Q»}
section
variable (h : Test «w» «S» «k» «P») (g : Test «w» «S» l «Q»)
include h g in
theorem map₂ (f : Prop → Prop → Prop) :
    Test «w» «S» u B «k» l ν s f F «P» s <| «Q» s :=
  by
  apply (h.bit.map₂ g.bit μ b c decide <| f (b = true) c = true).test.congr
  simp

theorem not : Test «w» «S» «k» «P» → Test «w» «S» u «k» (¬ «P» ·) := by
  intro h
  apply h.bit.not.test.congr
  simp
include h g in
theorem and :
    Test «w» «S» u B «k» l ν s «P» s ∧ «Q» s := h.map₂ g _
include h g in
theorem or :
    Test «w» «S» u B «k» l ν s «P» s ∨ «Q» s := h.map₂ g _
include h g in
theorem imp :
    Test «w» «S» u B «k» l ν s «P» s → «Q» s := h.map₂ g (· → ·)
include h g in
theorem iff :
    Test «w» «S» u B «k» l ν s «P» s ↔ «Q» s := h.map₂ g _
end
variable [Finite I] {«R» : I → σ → Prop} (h : Q i Test «w» «S» «k» <| «R» i)
include h
theorem all :
    Test «w» «S» M F Nat.card I u «k» ν s Q i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, Test «w» «S» M t.card u «k» ν s Local i t «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const True
  | insert i t hi ih => have := h i |>.and ih; grind

theorem ex :
    Test «w» «S» M F Nat.card I u «k» ν s E i «R» i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, Test «w» «S» M t.card u «k» ν s ∃ i ∈ t, «R» i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const False
  | insert i t hi ih => have := h i |>.or ih; grind
end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull («S» : Signals σ) (f : τ → σ) : Signals τ := (· ∘ f) '' «S»
theorem Signals.pull_insert a (f : τ → σ) :
    Signals.pull G insert a «S» f = insert (a ∘ f) F S.pull f := Set.image_insert_eq
theorem Signals.available_pull «S» (f : τ → σ) :
    available F S.pull f = V available «S» pull f := by simp [pull, available]
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull F Set.range a f = Set.range (a · ∘ f) := by grind [pull]
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) : c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D } (h : Makes «w» «S» «k» D) (f : τ → σ) :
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

def Bit.pull {b } (h : Bit «w» «S» «k» b) (f : τ → σ) := Makes.pull h f |>.bit receipt b rfl rfl
theorem Digits.pull {z } (h : Digits «w» «S» «k» z) (f : τ → σ) :
    Digits «w» F S.pull f «k» (z <| f ·) := ν i h i |>.pull f
theorem Codec.Easy.pull {c : Codec α} {x } (h : c.Easy «w» «S» «k» x) (f : τ → σ) :
    c.Easy «w» F S.pull f «k» (x <| f ·) := ν i h i |>.pull f

section -- Comp
variable {c : Codec τ} {y}
/-- Composition. -/
theorem Bit.comp {b } (h : Bit «w» c.src «k» b) (g : c.Easy «w» «S» l y) :
    Bit «w» «S» B M c.len l «k» (b <| y ·) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {«P» } (h : Test «w» c.src «k» «P») (g : c.Easy «w» «S» l y) :
    Test «w» «S» B M c.len l «k» («P» <| y ·) := Bit.comp h g
theorem Digits.comp {z } (h : Digits «w» c.src «k» z) (g : c.Easy «w» «S» l y) :
    Digits «w» «S» B M c.len l «k» (z <| y ·) := ν i h i |>.comp g
theorem Codec.Easy.comp {d : Codec α} {x } (h : d.Easy «w» c.src «k» x) (g : c.Easy «w» «S» l y) :
    d.Easy «w» «S» B M c.len l «k» (x <| y ·) := ν i h i |>.comp g
end -- Comp

section -- CompWord
variable [Finite I] {«u» : σ → I → Bool}
theorem Bit.comp_word {b } (h : Bit «w» F coords I «k» b)
    (g : Q i Bit «w» «S» l («u» · i)) :
    Bit «w» «S» B M F Nat.card I  l «k» (b <| «u» ·) := Bit.comp (c := Codec.word I) h g

theorem Test.rewire {«P» } : Test «w» F coords I «k» «P» → (Q i Bit «w» «S» 0 («u» · i)) →
    Test «w» «S» «k» («P» <| «u» ·) :=
  by
  intro h g
  simpa using Test.comp (c := Codec.word I) h g
end -- CompWord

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
      ih («T» := insert (ν y gate (b · y)) «T»)
        <| by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs
    use «E», step hn b hb gate hE

theorem Bit.extend {f} {b: τ → Bool}: Bit «w» F S.pull f «k» b → E a Bit «w» «S» «k» a ∧ Q t a F f t
    = b t :=
  by
  intro h
  obtain ⟨_, hE, hsub⟩ := Makes.extend h <| Set.Subset.refl _
  obtain ⟨a, ha, he⟩ := hsub <| Set.mem_singleton b
  use a, hE.bit ha, congrFun he

theorem coords_pull_val (c : Codec α) : V coords c.idx pull c.val = c.src := Signals.pull_range ..
section
variable {c : Codec α}
theorem Bit.extend_src {b } : Bit «w» c.src «k» b → E a Bit «w» F coords c.idx «k» a
    ∧ Q x a F c.val x = b x :=
  by
  intro h
  apply Bit.extend
  rwa [coords_pull_val]

/-! ### Decisions -/

theorem Bit.ite {«P»} [DecidablePred «P»] {a b}: Test «w» «S» «k» «P» → Bit «w» «S» l a →
    Bit «w» «S» m b → Bit «w» «S»
    u B B «k» l  m ν s if «P» s then a s else b s :=
  by
  intro h g i
  apply (h.bit.map₃ g i names d «u» v if d then «u» else v).congr
  simp

theorem Digits.ite {«P»} [DecidablePred «P»] {x y}: Test «w» «S» «k» «P» → Digits «w» «S» l x →
    Digits «w» «S» m y →
    Digits «w» «S» u B B «k» l  m ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply (Bit.ite h F g j <| i j).congr
  intro s; by_cases t : «P» s <;> simp [t]

theorem Codec.Easy.ite {«P» } [DecidablePred «P»] {x y } : Test «w» «S» «k» «P» →
    c.Easy «w» «S» l x → c.Easy «w» «S» m y →
        c.Easy «w» «S» u B B «k» l m ν s if «P» s then x s else y s :=
  by
  intro h g i j
  apply (Bit.ite h F g j <| i j).congr
  intro s; by_cases t : «P» s <;> simp [t]

/-- Case analysis. `.pull` is used to formalize the promise of each branch. -/
theorem Bit.by_cases {«P» a } : Test «w» «S» «k» «P» → (Bit «w» F S.pull Subtype.val l fun s :
    {s // «P» s} => a s.val) → (Bit «w» F S.pull Subtype.val m fun s : {s // ¬ «P» s} => a s.val) →
    Bit «w» «S» u B B «k» l  m a :=
  by
  intro h yes no
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply ite h hy hn |>.congr
  intro
  split
  exact hy' mk _ by assumption
  exact hn' mk _ by assumption

theorem Digits.by_cases {«P» x } : Test «w» «S» «k» «P» → (Digits «w» F S.pull Subtype.val l fun s :
    {s // «P» s} => x s.val) → (Digits «w» F S.pull Subtype.val m fun s:
        {s // ¬ «P» s} => x s.val) →
    Digits «w» «S» u B B «k» l  m x :=
  fun h yes no j => Bit.by_cases h F yes j <| no j

theorem Codec.Easy.by_cases {«P» x } : Test «w» «S» «k» «P» → (c.Easy «w»
    F S.pull Subtype.val l fun s : {s // «P» s} => x s.val) → (c.Easy «w»
    F S.pull Subtype.val m fun s : {s // ¬ «P» s} => x s.val) → c.Easy «w» «S» u B B «k» l  m x :=
  fun h yes no j => Bit.by_cases h F yes j <| no j
end

/-! ### Structured labels -/

namespace Codec
variable {c : Codec α} {d : Codec β} {x y}
section
variable (h : c.Easy «w» «S» «k» x)
include h
theorem Easy.eq (g : c.Easy «w» «S» l y) :
    Test «w» «S» M c.len B B «k» l  2 ν s x s = y s :=
  (Test.all ν i h i |>.eq <| g i).congr
    k by
  use (c.inj <| funext ·)
  simp +contextual

theorem Easy.eq_const a : Test «w» «S» M c.len B «k» 2 (x · = a) :=
  h.eq (l:=0) <| .const a
end

section
variable (h : c.Easy «w» «S» «k» x) (hw : c.len ≤ max 4 «w»)
include h hw
/-- Any function can be applied to a value encoded in few bits. -/
theorem Easy.gate (f : α → Bool) :
    Bit «w» «S» u M c.len «k» (f <| x ·):= (Bit.gate h hw
        <| Function.extend c.val f k false).congr ν s c.inj.extend_apply ..

theorem Easy.gate_test («P» : α → Prop) :
    Test «w» «S» u M c.len «k» («P» <| x ·) := h.gate hw ν a decide _
theorem Easy.gate_digits (f : α → ℤ) :
    Digits «w» «S» u M c.len «k» (f <| x ·) := ν j h.gate hw ν a f a |>.testBit j
theorem Easy.gate_easy (f : α → β) :
    d.Easy «w» «S» u M c.len «k» (f <| x ·) := ν j h.gate hw ν a d.val ..
end
theorem fast_short (hw : c.len ≤ max 4 «w») : c.Fast «w» <| u c.len := by
  constructor
  omega
  apply (Bit.gate  Bit.coord («k»:=0) hw
  (decide <| · ∈ Set.range c.val) |>.test.congr <| by simp).mono
  simp

section
variable (h : c.Fast «w» «k»)
include h
/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists {«R» } : Test «w» c.src l «R» → Test «w» F coords c.idx
    u B «k» l ν «u» E a c.val a = «u» ∧ «R» a :=
  by
  intro g
  obtain ⟨_,hQ,he⟩ := g.bit.extend_src
  apply h.test.and hQ.test |>.congr
  grind

def Fast.check_input («u» : σ → c.idx → Bool) (hu : Q i Bit «w» «S» 0 («u» · i)) :=
  h.test.rewire hu
end

@[simp] theorem len_word [Finite I] : V word I len = Nat.card I := rfl
theorem fast_word I [Finite I] : word I |>.Fast «w» <| Nat.card I := ⟨le_rfl,
    Test.const True |>.congr (iff_true_intro ⟨·,rfl⟩ |>.symm)⟩

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem easy_bool_iff {a } : bool.Easy «w» «S» «k» a ↔ Bit «w» «S» «k» a :=
  ⟨(· ()), μ h _ h⟩
theorem fast_bool : bool.Fast «w» 1 := mk len_bool.le Test.const True |>.congr
        ν «u» iff_true_intro ⟨_,funext <| by rintro ⟨⟩; rfl⟩ |>.symm

/-! ### Repacking -/

@[simp] theorem len_equiv (e : β ≃ α) : V c.equiv e len = c.len := rfl
@[simp] theorem len_subtype p : V c.subtype p len = c.len := rfl
theorem easy_restrict_iff {f hf} {z : σ → β} :
    X c.restrict f hf Easy «w» «S» «k» z ↔ c.Easy «w» «S» «k» (f <| z ·) := Iff.rfl
theorem easy_equiv_iff {e } {z : σ → β} :
    V c.equiv e Easy «w» «S» «k» z ↔ c.Easy «w» «S» «k» (e <| z ·) := Iff.rfl
theorem Easy.val {p z} (h : c.subtype p |>.Easy «w» «S» «k» z) :
    c.Easy «w» «S» «k» (z · |>.val) := h
section
variable (h : c.Fast «w» «k»)
include h
theorem Fast.restrict {f : β → α} {hf }
    (g : Test «w» c.src l (· ∈ Set.range f)) :
    c.restrict f hf |>.Fast «w» <| u B «k» l  := ⟨h.len_le.trans <| by omega,
    h.test_exists g |>.congr k by
  constructor
  rintro ⟨_,ha,⟨b,rfl⟩⟩; use b, ha
  exact fun mk b hb => ⟨_,hb,b,rfl⟩⟩

theorem Fast.equiv (e : β ≃ α) : c.equiv e |>.Fast «w» «k» := mk h.len_le h.test.congr ν «u» by
        change «u» ∈ Set.range c.val ↔ «u» ∈ Set.range (c.val ∘ e)
        simp

theorem Fast.subtype {p } (g : Test «w» c.src l p) :
    c.subtype p |>.Fast «w» <| u B «k» l  :=
  h.restrict <| g.congr ν a by
  use (.intro ⟨a,·⟩ rfl)
  rintro ⟨b,rfl⟩; exact b.property
end

/-! ### Product -/

@[simp] theorem len_prod : V c.prod d len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z } :
    V c.prod d Easy «w» «S» «k» z ↔
      c.Easy «w» «S» «k» (z · |>.1) ∧ d.Easy «w» «S» «k» (z · |>.2) :=
  by
  use ν h ⟨(h <| .inl ·), (h <| .inr ·)⟩
  rintro ⟨h,g⟩ (i|j)
  exact h i
  exact g j

section
variable {z } (h : V c.prod d Easy «w» «S» «k» z)
include h
theorem Easy.fst :
    c.Easy «w» «S» «k» (z · |>.1) := easy_prod_iff.mp h |>.1
theorem Easy.snd :
    d.Easy «w» «S» «k» (z · |>.2) := easy_prod_iff.mp h |>.2
end
theorem Easy.prod {z } (h : c.Easy «w» «S» «k» x) (g : d.Easy «w» «S» «k» z) :
    c.prod d |>.Easy «w» «S» «k» ν s (x s, z s) := easy_prod_iff.mpr mk h g
theorem Fast.prod (h : c.Fast «w» «k») (g : d.Fast «w» l) : c.prod d |>.Fast «w» <| u B «k» l  := by
  constructor
  simp; exact Nat.add_le_add h.len_le g.len_le |>.trans <| by omega
  apply ((h.check_input _ k .coord _).and
  <| g.check_input _ k .coord _).congr
  intro
  constructor
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  use (a,b), funext <| Sum.rec F congrFun ha <| congrFun hb
  rintro ⟨⟨a,b⟩,rfl⟩
  use .intro a rfl
  use b
  rfl

/-! ### Array -/

section -- Pi
variable {A : I → Type} {e : Q i Codec F A i}
@[simp] theorem len_pi [Fintype I] : V pi e len = S i V e i len := by
  change Nat.card (Σ i, V e i idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]
theorem easy_pi_iff {z } :
    V pi e Easy «w» «S» «k» z ↔ Q i e i |>.Easy «w» «S» «k» (z · i) :=
  ⟨names h i j h mk i j, fun h mk i j => h ..⟩

theorem Easy.apply {z } (h : Codec.pi e |>.Easy «w» «S» «k» z) i :
    e i |>.Easy «w» «S» «k» (z · i) := easy_pi_iff.mp h i
theorem Fast.pi (h : Q i e i |>.Fast «w» «k») : Codec.pi e |>.Fast «w» <| Nat.card I * u «k» := ⟨by
        let := Fintype.ofFinite I
        rw [len_pi]
        calc
        _ ≤ S _ u «k» := Finset.sum_le_sum μ i _ h i |>.len_le.trans <| by omega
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
end -- Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.some (h : c.Easy «w» «S» «k» x) : c.option.Easy «w» «S» «k» (some <| x ·) := by
  rintro (_|i)
  exact Bit.const true
  exact h i

section
variable {z } (h : c.option.Easy «w» «S» «k» z)
include h in
theorem Easy.isSome :
    Bit «w» «S» «k» (z · |>.isSome) := h <| .inl ()
theorem Easy.of_some (h : c.option.Easy «w» «S» «k» (Option.some <| x ·)) :
    c.Easy «w» «S» «k» x := (h <| .inr ·)
include h in
theorem Easy.get (g : Q s z s |>.isSome) :
    c.Easy «w» «S» «k» ν s z s |>.get <| g s := of_some <| h.congr <| by simp
end
theorem Fast.option (h : c.Fast «w» «k») : c.option.Fast «w» <| u M 3 «k»  := by
  constructor
  simp; have := h.len_le; omega
  let v («u» : c.option.idx → Bool) i := «u» <| .inr i
  have hv : Q i Bit «w» _ 0 (v · i) := k Bit.coord _
  refine Bit.ite (Bit.coord («k»:=0) <| .inl ()).test X h.check_input v hv bit
      (Test.all ν i hv i |>.eq <| .const («k»:=0) false).bit |>.test.congr J |>.mono J
  intro «u»
  have eq z : c.option.val z = «u» ↔
  z.isSome = «u» F .inl () ∧ Q i z.elim G Function.const _ false c.val i = «u» F .inr i
  use ν e ⟨congrFun e <| .inl _, (congrFun e <| .inr ·)⟩
  rintro ⟨e,h⟩
  funext j
  exact Sum.rec G Function.const _ e h j
  cases hu : «u» <| .inl _ <;> simp [Set.mem_range, Option.exists, eq, funext_iff, v, hu]
  have : Nat.card c.idx ≤ «k» := h.len_le
  omega

/-! ### Tagged sum -/

theorem Easy.inl (h : c.Easy «w» «S» «k» x) : c.sum d |>.Easy «w» «S» «k» (Sum.inl <| x ·) :=
  h.some.prod <| .const none
theorem Easy.inr {z } (h : d.Easy «w» «S» «k» z) : c.sum d |>.Easy «w» «S» «k» (Sum.inr <| z ·) :=
  (.const none : c.option.Easy ..).prod h.some

namespace Easy
variable {z}
variable (h : V c.sum d Easy «w» «S» «k» z)
include h
theorem getLeft? : c.option.Easy «w» «S» «k» (z · |>.getLeft?) :=
  by
  apply easy_restrict_iff.mp h |>.fst.congr
  intro s; cases z s <;> rfl
theorem getRight? : d.option.Easy «w» «S» «k» (z · |>.getRight?) :=
  by
  apply easy_restrict_iff.mp h |>.snd.congr
  intro s; cases z s <;> rfl
theorem isLeft : Bit «w» «S» «k» (z · |>.isLeft) :=
  by
  apply h.getLeft?.isSome.congr
  intro s; cases z s <;> rfl
theorem getLeft (g : Q s z s |>.isLeft) :
    c.Easy «w» «S» «k» ν s z s |>.getLeft <| g s := of_some <| h.getLeft?.congr <| by simp
theorem getRight (g : Q s z s |>.isRight) :
    d.Easy «w» «S» «k» ν s z s |>.getRight <| g s := of_some <| h.getRight?.congr <| by simp
end Easy

theorem Fast.sum : c.Fast «w» «k» → d.Fast «w» l → V c.sum d Fast «w» B M 3 B «k» l  5 := by
  intro h g
  apply h.option.prod g.option |>.restrict (l:=1) .. |>.mono
  omega
  have hd := Easy.id («w»:=«w») («k»:=0) <| c.option.prod d.option
  apply (hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test.congr
  rintro ⟨(_|a),(_|b)⟩ <;> simp
