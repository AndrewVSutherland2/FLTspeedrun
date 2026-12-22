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
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
/-! ### Parallel derivations -/

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k <| a i) :
    Makes w S (Nat.card I * k) <| Set.range a := by
  let := Fintype.ofFinite I
  have aux (t : Finset I) : Makes w S (t.card*k) <| a '' t
  induction t using Finset.induction_on with
  | empty => exact .stop <| by simp
  | insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm]
    simpa  using Makes.union (h i) ih
  simpa  using aux Finset.univ

theorem Codec.Easy.make {c : Codec α} {x } (h : c.Easy w S k x) :
    Makes w S (c.len * k) <| c.ofFn x := Makes.range h
theorem Makes.gateFin {D } (h : Makes w S k D) {n } (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) fun s => f (a · s) :=
  h.trans <| .step hn a (fun i => .inl <| ha i) f
    <| .stop <| Set.singleton_subset_iff.mpr <| .inl <| Set.mem_insert ..

namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k <| a i) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) fun s => f (a · s) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a <| e.symm i)
    (fun i => .intro _ rfl) fun u => f fun i => u <| e i

variable {a b c : σ → Bool}
theorem map (h : Bit w S k a) (f : Bool → Bool) : Bit w S (k+1) fun s => f <| a s :=
  by
  apply Makes.gateFin h (n:=1) _ (fun _ => a) _ fun x => f <| x 0
  omega
  simp
theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) fun s => f (a s) <| b s :=
  by
  apply (Makes.union h g).gateFin  _ ![a, b] _ fun x => f (x 0) <| x 1
  omega
  simp 

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c) (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) fun s => f (a s) (b s) <| c s :=
  by
  apply ((Makes.union h g).union i).gateFin  _ ![a, b, c] _ fun x => f (x 0) (x 1) <| x 2
  omega
  simp [Fin.forall_fin_succ]

theorem not (h : Bit w S k a) : Bit w S (k+1) fun s => ! a s := h.map _
theorem eq (h : Bit w S k a) (g : Bit w S l b) : Test w S (k+l+1) fun s => a s = b s :=
  by
  apply (h.map₂ g (· == ·)).test.congr
  simp
end Bit

namespace Test
variable {P Q : σ → Prop}
theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) fun s => f (P s) <| Q s :=
  by
  apply (h.bit.map₂ g.bit fun b c => decide <| f (b = true) c = true).test.congr
  simp

theorem not (h : Test w S k P) : Test w S (k+1) fun s => ¬ P s := by
  apply h.bit.not.test.congr
  simp
theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) fun s => P s ∧ Q s := h.map₂ g _
theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) fun s => P s ∨ Q s := h.map₂ g _
theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) fun s => P s → Q s := h.map₂ g (· → ·)
theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) fun s => P s ↔ Q s := h.map₂ g _
theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k <| R i) :
    Test w S (Nat.card I * (k+1)) fun s => ∀ i, R i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, Test w S (t.card * (k+1)) fun s => ∀ i ∈ t, R i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const True
  | insert i t hi ih => have := (h i).and ih; grind

theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k <| R i) :
    Test w S (Nat.card I * (k+1)) fun s => ∃ i, R i s := by
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, Test w S (t.card * (k+1)) fun s => ∃ i ∈ t, R i s by
    simpa  using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using const False
  | insert i t hi ih => have := (h i).or ih; grind
end Test

/-! ### Change of indexing set -/

/-- Regulations for situations in `σ` reindexed along `f : τ → σ`. -/
def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ := (fun b => b ∘ f) '' S
theorem Signals.pull_insert a (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq
theorem Signals.available_pull S (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by simp [pull, available]
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range fun i => a i ∘ f := by grind [pull]
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) : c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D } (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k <| D.pull f := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    apply step hn _ _ gate ih
    simpa [Signals.available_pull] using fun i => ⟨_, ha i, rfl⟩

theorem Bit.pull {b } (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k fun t => b <| f t := (Makes.pull h f).bit ⟨b, rfl, rfl⟩
theorem Digits.pull {z } (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k fun t => z <| f t := fun i => (h i).pull f
theorem Codec.Easy.pull {c : Codec α} {x } (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k fun t => x <| f t := fun i => (h i).pull f

section Comp
variable {c : Codec τ} {y : σ → τ}
/-- Composition. -/
theorem Bit.comp {b } (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) fun s => b <| y s := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make

theorem Test.comp {P } (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) fun s => P <| y s := Bit.comp h g
theorem Digits.comp {z } (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) fun s => z <| y s := fun i => (h i).comp g
theorem Codec.Easy.comp {d : Codec α} {x } (h : d.Easy w c.src k x) (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) fun s => x <| y s := fun i => (h i).comp g
end Comp

section CompWord
variable [Finite I] {u : σ → I → Bool}
theorem Bit.comp_word {b } (h : Bit w (coords I) k b)
    (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) fun s => b <| u s := Bit.comp (c := Codec.word I) h g

theorem Test.rewire {P } (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) : Test w S k fun s => P <| u s := by
  simpa using Test.comp (c := Codec.word I) h g
end CompWord

/-- Derivations on an image can be performed without a promise; some
totalization of their promised outputs is obtained. -/
theorem Makes.extend {D } (h : Makes w S k D) {f }
    {T } (hs : S ⊆ T.pull f) : ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop <| Set.Subset.refl _, hd.trans ?_⟩
    simpa [ Signals.available_pull] using available_sup <| hs.trans Set.subset_union_left
  | step hn a ha gate _ ih =>
    have hex i : a i ∈ (available T).pull f
    simpa [ Signals.available_pull] using available_sup (hs.trans Set.subset_union_left) <| ha i
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        <| by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs
    use E, step hn b hb gate hE

theorem Bit.extend {f } {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h <| Set.Subset.refl _
  obtain ⟨a, ha, he⟩ := hsub <| Set.mem_singleton b
  use a, hE.bit ha, congrFun he

theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src := Signals.pull_range ..
theorem Bit.extend_src {c : Codec α} {b } (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x := by
  apply Bit.extend
  rwa [coords_pull_val]

/-! ### Decisions -/

theorem Bit.ite {P } [DecidablePred P] {a b }
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) fun s => if P s then a s else b s :=
  by
  apply (h.bit.map₃ g i fun d u v => if d then u else v).congr
  simp

theorem Digits.ite {P } [DecidablePred P] {x y }
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) fun s => if P s then x s else y s :=
  by
  intro j
  apply (Bit.ite h (g j) <| i j).congr
  intro s; by_cases t : P s <;> simp [t]

theorem Codec.Easy.ite {c : Codec α} {P } [DecidablePred P] {x y }
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) fun s => if P s then x s else y s :=
  by
  intro j
  apply (Bit.ite h (g j) <| i j).congr
  intro s; by_cases t : P s <;> simp [t]

/-- Case analysis. `.pull` is used to formalize the promise of each branch. -/
theorem Bit.by_cases {P } {a } (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l fun s : {s // P s} => a s.val)
    (no : Bit w (S.pull Subtype.val) m fun s : {s // ¬ P s} => a s.val) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro 
  split
  exact hy' ⟨_, by assumption⟩
  exact hn' ⟨_, by assumption⟩

theorem Digits.by_cases {P } {x } (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l fun s : {s // P s} => x s.val)
    (no : Digits w (S.pull Subtype.val) m fun s : {s // ¬ P s} => x s.val) :
    Digits w S (k+l+m+1) x := fun j => Bit.by_cases h (yes j) <| no j

theorem Codec.Easy.by_cases {c : Codec α} {P } {x } (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l fun s : {s // P s} => x s.val)
    (no : c.Easy w (S.pull Subtype.val) m fun s : {s // ¬ P s} => x s.val) :
    c.Easy w S (k+l+m+1) x := fun j => Bit.by_cases h (yes j) <| no j

/-! ### Structured labels -/

namespace Codec
variable {c : Codec α} {d : Codec β} {x y : σ → α}
theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) fun s => x s = y s :=
  (Test.all fun i => (h i).eq <| g i).congr
    fun _ => by
  use fun ha => c.inj <| funext ha
  simp +contextual

theorem Easy.eq_const (h : c.Easy w S k x) a : Test w S (c.len * (k+2)) fun s => x s = a :=
  h.eq (l:=0) <| .const a

/-- Any function can be applied to a value encoded in few bits. -/
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) fun s => f <| x s := (Bit.gate h hw <| Function.extend c.val f fun _ =>
      false).congr fun s => c.inj.extend_apply ..

theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) fun s => P <| x s := h.gate hw fun a => decide _
theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) fun s => f <| x s := fun j => h.gate hw fun a => (f a).testBit j
theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) fun s => f <| x s := fun j => h.gate hw fun a => d.val ..
theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w <| c.len+1 := by
  constructor
  omega
  apply ((Bit.gate  Bit.coord (k:=0) hw
  fun u => decide <| u ∈ Set.range c.val).test.congr <| by simp).mono
  simp

/-- Partial-domain test `R` over a fast codec can be enforced on arbitrary strings. -/
theorem Fast.test_exists (h : c.Fast w k) {R } (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) fun u => ∃ a, c.val a = u ∧ R a := by
  obtain ⟨_,hQ,he⟩ := g.bit.extend_src
  apply (h.test.and hQ.test).congr
  grind

theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool) (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k fun s => u s ∈ Set.range c.val := h.test.rewire hu
@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl
theorem fast_word I [Finite I] : (word I).Fast w <| Nat.card I := ⟨le_rfl,
    (Test.const True).congr fun u => (iff_true_intro ⟨u,rfl⟩).symm⟩

@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp

theorem easy_bool_iff {a } : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩
theorem fast_bool : bool.Fast w 1 := ⟨len_bool.le,
    (Test.const True).congr
        fun u => (iff_true_intro ⟨_,funext <| by rintro ⟨⟩; rfl⟩).symm⟩

/-! ### Repacking -/

@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype p : (c.subtype p).len = c.len := rfl
theorem easy_restrict_iff {f } {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k fun s => f <| z s := Iff.rfl
theorem easy_equiv_iff {e } {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k fun s => e <| z s := Iff.rfl
theorem Easy.val {p } {z } (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k fun s => (z s).val := h
theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf }
    (g : Test w c.src l fun x => x ∈ Set.range f) :
    (c.restrict f hf).Fast w <| k+l+1 := ⟨h.len_le.trans <| by omega,
    (h.test_exists g).congr fun _ =>
        by
  constructor
  rintro ⟨_,ha,⟨b,rfl⟩⟩; use b, ha
  exact fun ⟨b,hb⟩ => ⟨_,hb,b,rfl⟩⟩

theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k := ⟨h.len_le,
    h.test.congr fun u => by
        change u ∈ Set.range c.val ↔ u ∈ Set.range (c.val ∘ e)
        simp⟩

theorem Fast.subtype (h : c.Fast w k) {p } (g : Test w c.src l p) :
    (c.subtype p).Fast w <| k+l+1 :=
  h.restrict <| g.congr fun a => by
  use fun ha => .intro ⟨a,ha⟩ rfl
  rintro ⟨b,rfl⟩; exact b.property

/-! ### Product -/

@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl

theorem easy_prod_iff {z } :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k fun s => (z s).2 :=
  by
  use fun h => ⟨fun i => h <| .inl i, fun j => h <| .inr j⟩
  rintro ⟨h,g⟩ (i|j)
  exact h i
  exact g j

theorem Easy.fst {z } (h : (c.prod d).Easy w S k z) :
    c.Easy w S k fun s => (z s).1 := (easy_prod_iff.mp h).1
theorem Easy.snd {z } (h : (c.prod d).Easy w S k z) :
    d.Easy w S k fun s => (z s).2 := (easy_prod_iff.mp h).2
theorem Easy.prod {z } (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k fun s => (x s, z s) := easy_prod_iff.mpr ⟨h,g⟩
theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) : (c.prod d).Fast w <| k+l+1 := by
  constructor
  simp; exact (Nat.add_le_add h.len_le g.len_le).trans <| by omega
  apply ((h.check_input _ fun _ => .coord _).and
  <| g.check_input _ fun _ => .coord _).congr
  intro 
  constructor
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  use (a,b), funext <| Sum.rec (congrFun ha) <| congrFun hb
  rintro ⟨⟨a,b⟩,rfl⟩
  use .intro a rfl
  use b
  rfl

/-! ### Array -/

section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}
@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl

variable [Finite I]
theorem easy_pi_iff {z } :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k fun s => z s i :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h ..⟩

theorem Easy.apply {z } (h : (Codec.pi e).Easy w S k z) i :
    (e i).Easy w S k fun s => z s i := easy_pi_iff.mp h i
theorem Fast.pi (h : ∀ i, (e i).Fast w k) : (Codec.pi e).Fast w <| Nat.card I * (k+1) := ⟨by
        let := Fintype.ofFinite I
        rw [len_pi]
        calc
        _ ≤ ∑ _ , (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans <| by omega
        _ = _ := by simp,
    by
        apply (Test.all fun i => (h i).check_input _ fun _ => .coord _).congr
        intro 
        constructor
        intro ha
        choose a he using ha
        use a, funext fun ⟨i,j⟩ => congrFun (he i) j
        rintro ⟨a,rfl⟩ i
        use a i
        rfl⟩
end Pi

/-! ### Option -/

@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]

theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k fun s => some <| x s := by
  rintro (_|i)
  exact Bit.const true
  exact h i

theorem Easy.isSome {z } (h : c.option.Easy w S k z) :
    Bit w S k fun s => (z s).isSome := h <| .inl ()
theorem Easy.of_some (h : c.option.Easy w S k fun s => Option.some <| x s) :
    c.Easy w S k x := fun i => h <| .inr i
theorem Easy.get {z } (h : c.option.Easy w S k z) (g : ∀ s, (z s).isSome) :
    c.Easy w S k fun s => (z s).get <| g s := of_some <| h.congr <| by simp
theorem Fast.option (h : c.Fast w k) : c.option.Fast w <| 3*k+1 := by
  constructor
  simp; have := h.len_le; omega
  let v (u : c.option.idx → Bool) i := u <| .inr i
  have hv : ∀ i, Bit w _ 0 (v · i) := fun _ => Bit.coord _
  refine ((Bit.ite (Bit.coord   (k:=0) <| .inl ()).test (h.check_input v hv).bit (Test.all fun i =>
    (hv i).eq <| .const (k:=0) false).bit).test.congr ?_).mono ?_
  intro u
  have eq z : c.option.val z = u ↔
  z.isSome = u (.inl ()) ∧ ∀ i, z.elim (fun _ => false) c.val i = u (.inr i)
  use fun e => ⟨congrFun e <| .inl _, fun i => congrFun e <| .inr i⟩
  rintro ⟨e,h⟩
  funext j
  exact Sum.rec (fun _ => e) h j
  cases hu : u <| .inl _ <;> simp [Set.mem_range, Option.exists, eq, funext_iff, v, hu]
  have : Nat.card c.idx ≤ k := h.len_le
  omega

/-! ### Tagged sum -/

theorem Easy.inl (h : c.Easy w S k x) : (c.sum d).Easy w S k fun s => Sum.inl <| x s :=
  h.some.prod <| .const none
theorem Easy.inr {z } (h : d.Easy w S k z) : (c.sum d).Easy w S k fun s => Sum.inr <| z s :=
  (.const none : c.option.Easy ..).prod h.some

namespace Easy
variable {z : σ → α ⊕ β}
theorem getLeft? (h : (c.sum d).Easy w S k z) : c.option.Easy w S k fun s => (z s).getLeft? :=
  by
  apply (easy_restrict_iff.mp h).fst.congr
  intro s; cases z s <;> rfl
theorem getRight? (h : (c.sum d).Easy w S k z) : d.option.Easy w S k fun s => (z s).getRight? :=
  by
  apply (easy_restrict_iff.mp h).snd.congr
  intro s; cases z s <;> rfl
theorem isLeft (h : (c.sum d).Easy w S k z) : Bit w S k fun s => (z s).isLeft :=
  by
  apply h.getLeft?.isSome.congr
  intro s; cases z s <;> rfl
theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k fun s => (z s).getLeft <| g s := of_some <| h.getLeft?.congr <| by simp
theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k fun s => (z s).getRight <| g s := of_some <| h.getRight?.congr <| by simp
end Easy

theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) : (c.sum d).Fast w <| 3*(k+l)+5 := by
  apply ((h.option.prod g.option).restrict (l:=1) ..).mono
  omega
  have hd := Easy.id (w:=w) (k:=0) <| c.option.prod d.option
  apply (hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test.congr
  rintro ⟨(_|a),(_|b)⟩ <;> simp 
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
