-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M226
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
set_option maxHeartbeats 800000
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
variable (V₁ : Type)
section
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {σ I}
abbrev _root_.Signals :=
  Set <| FnB V₁
def _root_.Signals.diagonalAvailable (S : Signals σ) :=
  S ∪ Set.range fun b _ => b
inductive _root_.Nat.Makes w : Signals σ → ℕ → Signals σ → Prop
  | stop {S k D} (h : D ⊆ S.diagonalAvailable) : Makes w S k D
  |
  step {S k D n} (hn : n ≤ Max.max 4 w) (A : n.Fin → FnB σ)
    (hA : ∀ i, A i ∈ S.diagonalAvailable) (f : (n.Fin → Bool) → Bool)
    (h : Makes w (Insert.insert (fun x => f (A · x)) S) k D) : Makes w S (k + 1) D
section
variable (w S k)
def _root_.Nat.Bit (b : FnB σ) :=
  Nat.Makes w S k { b }
def _root_.Nat.Test (P : FnP σ) :=
  Nat.Bit w S k fun xc => Decidable.decide (P xc)
def _root_.Signals.Digits (z : FnZ σ) :=
  ∀ i, Nat.Bit w S k fun x => z x |>.testBit i
end
structure _root_.Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : val.Injective
attribute [instance] Codec.finite
def _root_.coords : Signals <| FnB V₁ :=
  Set.range fun i u => u i
variable (c : Codec I) (x : σ → I) (d : Codec σ)
def _root_.Codec.len :=
  Nat.card c.idx
def _root_.Codec.ofFn : Signals σ :=
  Set.range fun i s => c.val (x s) i
def _root_.Codec.src :=
  c.ofFn id
def _root_.Codec.Easy w S k (x : σ → I) :=
  ∀ i, Nat.Bit w S k fun s => c.val (x s) i
structure _root_.Codec.Fast (c : Codec I) w k where
  len_le : c.len ≤ k
  test : Nat.Test w (coords c.idx) k (· ∈ Set.range c.val)
def _root_.Codec.word [Finite V₁] : Codec <| FnB V₁ :=
  .mk V₁ id Function.injective_id
def _root_.Codec.bool : Codec Bool :=
  .mk Unit (fun b _ => b) fun _ _ h => h.congrFun ()
def _root_.Codec.restrict : x.Injective → Codec σ := fun hf =>
  ⟨c.idx, fun b => c.val _, c.inj.comp hf⟩
def _root_.Codec.equiv (e : σ ≃ I) :=
  c.restrict.infer1 e.injective
def _root_.Codec.subtype (p : FnP I) : Codec { a // p a } :=
  c.restrict _ Subtype.val_injective
def _root_.Codec.prod : Codec <| I × σ where
  idx := _
  val p := Sum.elim _ _
  inj _ _
    h :=
    Prod.ext (c.inj (funext fun xc => h.congrFun (.inl xc)))
      (d.inj (funext fun xc => h.congrFun (.inr xc)))
def _root_.Function.Each.codecPi [Finite I] {A : TyOn I} (d : Codec.Each A) : Codec (∀ i, A i)
    where
  idx := Σ i, _
  val x ij := d ij.1 |>.val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun ξ₁ => h <| .mk i ξ₁)
def _root_.Codec.option : Codec <| Option I :=
  ⟨_, fun x => Sum.elim x.isSome (x.elim Bool.false c.val),
    fun x y h => by
      have := h.congrFun (.inl ())
      cases x <;> cases y <;> try contradiction
      rfl
      exact congrArg.infer1 (c.inj (funext fun xc => h.congrFun (.inr xc)))⟩
def _root_.Codec.sum := by
  apply
    (c.option.prod d.option).restrict
      (Sum.elim (fun x => (Option.some x, Option.none)) fun x => (Option.none, Option.some x))
  rintro (y | y) <;> simp
def _root_.LE.le.finBit_hi {m i} (x : m.Fin) (hi : Nat.clog 2 m ≤ i) :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.clog_le_iff_le_pow Nat.one_lt_two hi))
def _root_.Nat.codecFin m : Codec <| Fin m
    where
  idx := Fin.infer1
  val x i := x.val.testBit i
  inj x y
    h := Fin.ext <| Nat.eq_of_testBit_eq fun i => by
        cases lt_or_ge i <| Nat.clog 2 m
        rename_i hi
        exact h.congrFun <| .mk i hi
        rename_i hi
        simp [hi.finBit_hi]
def _root_.Codec.tiny α [Finite α] :=
  (Nat.codecFin.infer1).equiv (Finite.equivFin α)
abbrev _root_.Nat.Signed n :=
  { z : ℤ // z.natAbs ≤ 2 ^ n }
theorem _root_.testBit_hi {x : ℤ} {n i} : x.natAbs ≤ 2 ^ n → n < i → x.testBit i = (x < 0) := by
  intro hx hi
  have := hx.trans_lt <| Nat.pow_lt_pow_right (by decide) hi
  cases x
  exact this.testBit_lt_two_pow
  grind [Int.testBit, Nat.testBit_lt_two_pow]
def _root_.Nat.codecSigned n : Codec <| Nat.Signed n :=
  ⟨Fin _, fun z i => z.val.testBit i,
    by
    let decode (u : Fin (n + 2) → Bool) : ℤ :=
      if u Fin.last.infer1 then .negSucc (Nat.ofBits (fun ξ₁ => !u ξ₁)) else Nat.ofBits u
    have left (x : n.Signed) : decode (x.val.testBit ·) = x.val := by
      obtain ⟨x | x, hx⟩ := x
      all_goals
        have : 0 < 2 ^ n
        apply Nat.pow_pos
        decide
        have : x < 2 ^ (n + 1)
        simp at hx
        omega
        simp [decode, Int.testBit, this.testBit_lt_two_pow, Nat.ofBits_testBit,
          Nat.mod_eq_of_lt (this.trans Nat.pow_lt_pow_right.infer2)]
    exact fun x y h =>
      Subtype.ext <| (left x).symm.trans (Trans.trans (congrArg.infer1 h) (by solve_by_elim))⟩
def _root_.Codec.finite_dom :=
  Finite.of_injective c.val c.inj
instance (n) : Finite <| Nat.Signed n :=
  n.codecSigned.finite_dom
variable {S D E : Signals σ} {w k}
theorem _root_.LE.le.available_sup :
    S ⊆ D.diagonalAvailable → S.diagonalAvailable ⊆ D.diagonalAvailable := by
  rintro h b (hb | hb)
  grind
  tauto
theorem _root_.available_insert A (b : FnB σ) :
    Signals.diagonalAvailable (Insert.insert b A) = Insert.insert b A.diagonalAvailable := by
  grind [Signals.diagonalAvailable]
section
variable (h : Nat.Makes w S k D)
def _root_.Nat.Makes.weaken {w' k' S' D'} :
    w ≤ w' →
      S ⊆ S'.diagonalAvailable → k ≤ k' → D' ⊆ D ∪ S'.diagonalAvailable → w'.Makes S' k' D' := by
  intro hw hs hk hd
  induction h generalizing k' S'
  rename_i hd₀
  exact .stop (hd.trans (Set.union_subset (hd₀.trans hs.available_sup) Set.Subset.refl.infer1))
  rename_i hn A hA f _ ih
  obtain _ | k' := k'
  omega
  apply Nat.Makes.step (hn.trans (le_rfl.max_le_max hw)) A (fun xc => hs.available_sup (hA xc)) f
  apply ih.infer1 hk.le_of_succ_le_succ
  grind [available_insert]
  simp_all [available_insert, Set.insert_subset_insert]
def _root_.Nat.Makes.mono {k'} (hk : k ≤ k') :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left
def _root_.Nat.Makes.more {S'} (hs : S ⊆ S') :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left
def _root_.Nat.Makes.sub (he : E ⊆ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl <| he.trans Set.subset_union_left
include h in
theorem _root_.Nat.Makes.keep : w.Makes S k <| S ∪ D :=
  h.weaken le_rfl Set.subset_union_left le_rfl <|
    Set.union_subset (fun _ hx => .inr (.inl hx)) Set.subset_union_left
variable {k'}
theorem _root_.Nat.Makes.trans :
    w.Makes S k D → w.Makes D k' E → w.Makes S (k + k') E := by
  intro h g
  induction h
  rename_i hs
  exact g.weaken le_rfl hs Nat.le_add_left.infer2 Set.subset_union_left
  rename_i hn A hA f _ ih
  simpa [Nat.succ_add] using Nat.Makes.step hn A hA f (by solve_by_elim)
include h in
theorem _root_.Nat.Makes.union (g : w.Makes S k' E) : w.Makes S (k + k') <| D ∪ E :=
  h.keep.trans <| (g.more Set.subset_union_left).keep.sub (by grind)
include h in
theorem _root_.Nat.Makes.bit {b} : b ∈ D → w.Bit S k b := fun hb =>
  h.sub <| Set.singleton_subset_iff.mpr hb
end
variable {b}
theorem _root_.Nat.Bit.mono (h : Nat.Bit w S k b) {k'} : k ≤ k' → w.Bit S k' b :=
  fun hk => Nat.Makes.mono h hk
theorem _root_.Bool.bitConst a : Nat.Bit w S k fun _ => a :=
  Nat.Makes.stop (Set.singleton_subset_iff.mpr (.inr <| .intro a rfl))
theorem _root_.Nat.Bit.congr (h : w.Bit S k b) {b'} (he : ∀ s, b s = b' s) :
    Nat.Bit w S k b' :=
  funext he ▸ h
theorem _root_.Nat.Bit.input : b ∈ S → Nat.Bit w S k b := fun hb =>
  Nat.Makes.stop (Set.singleton_subset_iff.mpr (.inl hb))
theorem _root_.Nat.Bit.coord i : Nat.Bit w (coords σ) k (· i) :=
  Nat.Bit.input <| .intro i rfl
section
variable {P} (h : Nat.Test w S k P)
include h in
theorem _root_.Nat.Test.mono {k'} : k ≤ k' → w.Test S k' P := fun hk => Nat.Bit.mono h hk
theorem _root_.Nat.Test.const p : w.Test S k fun _ => p :=
  Bool.bitConst.infer1
def _root_.Nat.Test.congr {Q} (he : ∀ s, P s ↔ Q s) : w.Test S k Q :=
  (funext fun xc => propext (he xc)) ▸ h
def _root_.Nat.Test.bit [DecidablePred P] : w.Bit S k P := Nat.Bit.congr h <| by simp
end
theorem _root_.Nat.Bit.test : w.Bit S k b → Nat.Test w S k (b ·) := fun h => h.congr <| by simp
section
variable {x₅} (h : S.Digits w k x₅)
include h in
theorem _root_.Signals.Digits.mono {k'} : k ≤ k' → S.Digits w k' x₅ := fun hk i =>
  h.infer1.mono hk
theorem _root_.Int.digitsConst a : S.Digits w k fun _ => a := fun _ => Bool.bitConst _
def _root_.Signals.Digits.congr {y} (he : ∀ s, x₅ s = y s) : S.Digits w k y :=
  funext he ▸ h
end
section
variable (h : c.Easy w S k x) {c x}
include h in
theorem _root_.Codec.Easy.mono {k'} : k ≤ k' → c.Easy w S k' x := fun hk i =>
  h.infer1.mono hk
theorem _root_.Codec.idx.const a : c.Easy w S k fun _ => a := fun _ => Bool.bitConst.infer1
def _root_.Codec.Easy.congr {y} (he : ∀ s, x s = y s) : c.Easy w S k y :=
  funext he ▸ h
end
theorem _root_.Codec.easyId (c : Codec I) : c.Easy w c.src k id := fun i =>
  Nat.Bit.input <| .intro i rfl
variable (h : c.Fast w k) {c}
include h
theorem _root_.Codec.Fast.mono {k'} : k ≤ k' → c.Fast w k' := fun hk =>
  ⟨h.len_le.trans hk, h.test.mono hk⟩
end
variable {σ β α I : Type} {S : Signals σ} {w k l m}
theorem _root_.Nat.Makes.range [Finite I] {a : I → _} (h : ∀ i, w.Bit S k <| a i) :
    Nat.Makes w S (Nat.card I * k) <| Set.range a := by
  have aux (t : Finset I) : w.Makes S (t.card * k) <| a '' t
  induction t using Finset.induction_on
  exact .stop (by simp)
  rename_i i _ hi ih
  simpa [hi, Nat.add_mul, add_comm] using Nat.Makes.union h.infer1 ih
  simpa using aux Finset.univ
theorem _root_.Nat.Makes.gateFin (h : w.Makes S k m) {n} (hn : n ≤ Max.max 4 w)
    (a : n.Fin → FnB σ) (ha : ∀ i, a i ∈ m) (f : FnB _) :
    w.Bit S (k + 1) fun s => f fun xc => a xc s :=
  h.trans <| .step hn a (fun i => .inl (ha i)) f (.stop (by solve_by_elim))
section
variable {a b c} (h : Nat.Bit w S k a)
include h
theorem _root_.Nat.Bit.map (f : FnB Bool) : w.Bit S (k + 1) fun xc => f (a xc) := by
  apply h.gateFin (n := 1) _ a _ fun ξ₁ => f (ξ₁ 0)
  omega
  simp
theorem _root_.Nat.Bit.map₂ (g : w.Bit S l b) (f : Bool → FnB Bool) :
    w.Bit S (k + l + 1) fun s => f (a s) <| b s := by
  apply Nat.Makes.union h g |>.gateFin _ ![a, b] _ fun x => f (x 0) <| x 1
  omega
  simp
theorem _root_.Nat.Bit.map₃ (g : w.Bit S l b) (i : w.Bit S m c)
    (f : Bool → Bool → FnB Bool) :
    w.Bit S (k + l + m + 1) fun s => f (a s) (b s) <| c s := by
  apply Nat.Makes.union h g |>.union i |>.gateFin _ ![a, b, c] _ fun x => f (x 0) (x 1) <| x 2
  omega
  simp [Fin.forall_fin_succ]
theorem _root_.Nat.Bit.not : w.Bit S (k + 1) fun ξ₁ => !a ξ₁ :=
  h.map.infer1
theorem _root_.Nat.Bit.eq : w.Bit S l b → w.Test S (k + l + 1) fun s => a s = b s :=
    fun g => h.map₂ g (· == ·) |>.test.congr (by simp)
end
section
variable {P Q}
section
variable (h : w.Test S k P) (g : Nat.Test w S l Q)
def _root_.Nat.Test.map₂ (f : Prop → FnP Prop) :
    w.Test S (k + l + 1) <| fun s => f (P s) <| Q s := (h.bit.map₂ g.bit fun b c => f b c
        = Bool.true).test.congr <| by simp
theorem _root_.Nat.Test.not : w.Test S k P → w.Test S (k + 1) (¬P ·) :=
    fun h => h.bit.not.test.congr <| by simp
def _root_.Nat.Test.and : w.Test S (k + l + 1) <| fun s => P s ∧ Q s :=
  h.map₂ g _
def _root_.Nat.Test.or : w.Test S (k + l + 1) <| fun s => P s ∨ Q s :=
  h.map₂ g _
def _root_.Nat.Test.imp :=
  h.map₂ g (· → ·)
end
variable [Finite I] {R : I → FnP σ} (h : ∀ i, Nat.Test w S k <| R i)
include h
theorem _root_.Nat.Test.all : w.Test S (Nat.card I * (k + 1)) <| fun s => ∀ i, R i s := by
  suffices ∀ t : Finset I, w.Test S (t.card * _) fun s => ∀ i ∈ t, R i s by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa using Nat.Test.const True
  rename_i i _ _ ih
  grind [h i |>.and ih]
theorem _root_.Nat.Test.ex : w.Test S (Nat.card I * (k + 1)) <| fun s => ∃ i, R i s := by
  suffices ∀ t : Finset I, w.Test S (t.card * _) fun s => ∃ i ∈ t, R i s by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on
  simpa using Nat.Test.const False
  rename_i i _ _ ih
  grind [h i |>.or ih]
end
def _root_.Signals.pull : Signals σ → (β → σ) → Signals β := fun S f => (· ∘ f) '' S
theorem _root_.Signals.available_pull S (f : β → σ) :
    Signals.diagonalAvailable (S.pull f) = (Signals.diagonalAvailable S).pull f := by
  simp [Signals.pull, Signals.diagonalAvailable]
theorem _root_.Codec.pull_src (c : Codec σ) (f : β → σ) : c.src.pull f = c.ofFn f := by
  simp [Signals.pull, Codec.src, Codec.ofFn, ← Set.range_comp]
  rfl
theorem _root_.Nat.Makes.pull (h : w.Makes S k m) (f : β → σ) :
    Nat.Makes w (S.pull f) k <| m.pull f := by
  induction h
  rename_i hd
  exact Nat.Makes.stop <| Signals.available_pull.infer2 ▸ hd.image_mono
  rename_i hn _ ha gate _ ih
  simp [Signals.pull] at ih
  exact ih.step hn _ fun i => by
    rcases ha i with h | ⟨b, h⟩
    exact .inl ⟨_, h, rfl⟩
    exact h.symm ▸ by tauto
def _root_.Nat.Bit.pull {b} (h : Nat.Bit w S k b) (f : β → σ) :=
  Nat.Makes.pull h f |>.bit ⟨b, rfl, rfl⟩
variable {c₁ : Codec α}
theorem _root_.Codec.Easy.pull (h : c₁.Easy w S k m) (f : β → σ) :
    c₁.Easy w (S.pull f) k fun xc => m (f xc) := fun i => h.infer1.pull f
section
variable {c : Codec β} {y}
theorem _root_.Nat.Bit.comp (h : w.Bit c.src k m) (g : c.Easy w S l y) : w.Bit S (c.len * l
    + k) fun xc => m (y xc) := by
  have := h.pull y
  rw [c.pull_src] at this
  exact (Nat.Makes.range g).trans this
theorem _root_.Nat.Test.comp (h : w.Test c.src k m) (g : c.Easy w S l y) : w.Test S (c.len * l
    + k) fun xc => m (y xc) := Nat.Bit.comp h g
theorem _root_.Signals.Digits.comp (h : c.src.Digits w k m) (g : c.Easy w S l y) : S.Digits w
    (c.len * l + k) fun xc => m (y xc) := fun i => h.infer1.comp g
theorem _root_.Codec.Easy.comp (h : c₁.Easy w c.src k m) (g : c.Easy w S l y) : c₁.Easy w S
    (c.len * l + k) fun xc => m (y xc) := fun i => h.infer1.comp g
end
variable [Finite I] {u : σ → FnB I} in
theorem _root_.Nat.Test.rewire :
    w.Test (coords I) k m →
      (∀ i, w.Bit S 0 fun xc => u xc i) → Nat.Test w S k fun xc => m (u xc) :=
          fun h g => by simpa using h.comp (c := Codec.word I) g
theorem _root_.Nat.Makes.extend (h : w.Makes S k m) {f T} (hs : S ⊆ T.pull f) : ∃ E :
    Signals β, Nat.Makes w T k E ∧ m ⊆ E.pull f := by
  induction h generalizing T
  all_goals have := LE.le.available_sup <| hs.trans Set.subset_union_left
  all_goals rw [Signals.available_pull] at this
  tauto
  rename_i ha gate _ ih
  have hex i := this <| ha i
  choose b hb he using hex
  rw [← funext he] at ih
  let ⟨E, hE, hsub⟩ :=
    ih (T := Insert.insert (fun y => gate fun xc => b xc y) T) <| by
      grind [Signals.pull, Set.image_insert_eq]
  grind [hE.step]
theorem _root_.Nat.Bit.extend {b : FnB β} (h : w.Bit (S.pull m) k b) : ∃ a, Nat.Bit w S k a
    ∧ ∀ t, a (m t) = b t := by
  let ⟨_, hE, hsub⟩ := Nat.Makes.extend h Set.Subset.refl.infer1
  let ⟨a, ha, he⟩ := hsub rfl
  use a, hE.bit ha, he.congrFun
variable {c : Codec α} {d : Codec β} {x y P} [DecidablePred P] (c₁)
theorem _root_.Codec.coords_pull_val : (coords c₁.idx).pull c₁.val = c₁.src := by
  simp [Signals.pull, coords, ← Set.range_comp]
  rfl
theorem _root_.Nat.Bit.extend_src :
    w.Bit c.src k m → ∃ a, Nat.Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = m x := by
  simp_all [Nat.Bit.extend, Codec.coords_pull_val]
theorem _root_.Nat.Test.bitIte {a b} :
    w.Test S k P →
      w.Bit S l a →
        w.Bit S m b →
          Nat.Bit w S ((k + l) + m + 1) fun s => if P s then a s else b s :=
              fun h g i => h.bit.map₃ g i cond |>.congr <| by simp
theorem _root_.Nat.Test.digitsIte {x y} :
    w.Test S k P →
      S.Digits w l x →
        S.Digits w m y →
          S.Digits w ((k + l) + m + 1) fun s => if P s then x s else y s := fun h g i j =>
              (h.bitIte (g j) (i j)).congr <| by grind
theorem _root_.Codec.Easy.ite {P} [DecidablePred P] {x y} :
    w.Test S k P →
      c.Easy w S l x →
        c.Easy w S m y →
          c.Easy w S ((k + l) + m + 1) fun s => if P s then x s else y s := fun h g i j =>
            (h.bitIte (g j) (i j)).congr <| by grind
theorem _root_.Nat.Test.bitBy_cases {P a} :
    w.Test S k P →
      (w.Bit (S.pull Subtype.val) l fun s : { s // P s } => a s.val) →
        (w.Bit (S.pull Subtype.val) m fun s : { s // ¬P s } => a s.val) →
          Nat.Bit w S (k + l + m + 1) a := fun h yes no => by
            let ⟨_, hy, hy'⟩ := yes.extend
            exact no.extend.elim fun _ ⟨hn, hn'⟩ =>
              (h.bitIte hy hn).congr <| by simp_all
variable (h : c.Easy w S k x) (h₃ : c.Fast w k) (e₁ : β ≃ α) {R}
section
include h
theorem _root_.Codec.Easy.eq (g : c.Easy w S l y) : w.Test S (c.len * ((k + l) + 2)) fun s => x s
    = y s := (Nat.Test.all fun i => (h i).eq (by solve_by_elim)).congr fun _ =>
  ⟨fun xc => c.inj (funext xc), by tauto⟩
theorem _root_.Codec.Easy.eq_const a : w.Test S (c.len * (k + 2)) (x · = a) :=
  h.eq (l := 0) <| Codec.idx.const a
end
section
variable (hw : c.len ≤ Max.max 4 w)
include h hw
theorem _root_.Codec.Easy.gate (f : FnB α) : w.Bit S (c.len * k + 1) fun xc => f (x xc) := by
  simpa [Codec.len] using
    ((Nat.Makes.range h).gateFin hw _ (fun i => .intro ((Finite.equivFin c.idx).symm i) rfl)
          fun u => c.val.extend f Bool.false (u <| Finite.equivFin.infer1 ·)).congr
      fun s => by simp [c.inj.extend_apply]
theorem _root_.Codec.Easy.gate_test (P : FnP α) :
    w.Test S (c.len * k + 1) fun xc => P (x xc) :=
  h.gate hw fun a => Decidable.decide.infer1
theorem _root_.Codec.Easy.gate_digits (f : FnZ α) :
    S.Digits w (c.len * k + 1) fun xc => f (x xc) := fun j =>
  h.gate hw fun a => f a |>.testBit j
end
theorem _root_.LE.le.fast_short : c.len ≤ Max.max 4 w → c.Fast w (c.len + 1) := by
  refine fun hw => ⟨by omega, ?_⟩
  simpa [Nat.Test] using
    ((Nat.Makes.range Nat.Bit.coord (k := 0)).gateFin hw _
          (fun i => .intro ((Finite.equivFin c.idx).symm i) rfl) fun u =>
          (u <| Finite.equivFin _ ·) ∈ Set.range c.val).mono
      (k' := c.len + 1)
section
include h₃
theorem _root_.Codec.Fast.test_exists (g : w.Test c.src l R) : w.Test (coords c.idx) ((k + l)
    + 1) fun u => ∃ a, c.val a = u ∧ R a := by
  exact g.bit.extend_src.elim fun _ ⟨hQ, he⟩ =>
    h₃.test.and hQ.test |>.congr <| by grind
def _root_.Codec.Fast.check_input (u : σ → FnB c.idx)
    (hu : ∀ i, w.Bit S 0 fun xc => u xc i) :=
  h₃.test.rewire hu
end
theorem _root_.Codec.len_word [Finite I] : (Codec.word I).len = Nat.card I :=
  rfl
theorem _root_.Codec.fast_word I [Finite I] : Codec.word I |>.Fast w <| Nat.card I :=
  .mk le_rfl <| (Nat.Test.const True).congr fun u => iff_true_intro ⟨u, rfl⟩ |>.symm
theorem _root_.Codec.len_bool : Codec.bool.len = 1 := (by simp : Nat.card Unit = 1)
theorem _root_.Codec.easy_bool_iff : Codec.bool.Easy w S k m ↔ w.Bit S k m :=
  ⟨fun h => h (), fun h _ => h⟩
theorem _root_.Codec.fast_bool : Codec.bool.Fast w 1 :=
  .mk Codec.len_bool.le <| (Nat.Test.const True).congr fun u =>
    (iff_true_intro ⟨u (), funext fun | () => rfl⟩).symm
theorem _root_.Codec.Easy.val {p z} :
    c.subtype p |>.Easy w S k z → c.Easy w S k (z · |>.val) := fun h => h
section
include h₃
theorem _root_.Codec.Fast.restrict {f : β → α} {hf} :
    w.Test c.src l (· ∈ Set.range f) → (c.restrict f hf).Fast w (k + l + 1) := fun g =>
  .mk (h₃.len_le.trans (by omega))
    <| h₃.test_exists g |>.congr fun _ => by
      constructor
      rintro ⟨_, ha, ⟨b, rfl⟩⟩
      tauto
      exact fun ⟨b, hb⟩ => by tauto
theorem _root_.Codec.Fast.equiv : c.equiv e₁ |>.Fast w k :=
  .mk h₃.len_le
    <| h₃.test.congr fun u => by
      change _ ↔ u ∈ Set.range (c.val ∘ e₁)
      simp
theorem _root_.Codec.Fast.subtype :
    w.Test c.src l R → (c.subtype R).Fast w (k + l + 1) := fun _ =>
  h₃.restrict (by simp_all)
end
theorem _root_.Codec.len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  exact Nat.card_sum
theorem _root_.Codec.easy_prod_iff :
    (c.prod d).Easy w S k m ↔
      c.Easy w S k (m · |>.1) ∧ d.Easy w S k (m · |>.2) :=
  Sum.forall
section
variable {z} (h₄ : (c.prod d).Easy w S k z)
include h₄
theorem _root_.Codec.Easy.fst : c.Easy w S k (z · |>.1) :=
  Codec.easy_prod_iff.mp h₄
theorem _root_.Codec.Easy.snd : d.Easy w S k (z · |>.2) :=
  Codec.easy_prod_iff.mp h₄
end
theorem _root_.Codec.Easy.prod (h : c.Easy w S k x) (g : d.Easy w S k m) :
    (c.prod d).Easy w S k fun s => (x s, m s) := Codec.easy_prod_iff.mpr (by solve_by_elim)
attribute [simp] Codec.len_word Codec.len_bool Codec.len_prod
theorem _root_.Codec.Fast.prod :
    c.Fast w k → d.Fast w l → (c.prod d).Fast w (k + l + 1) := by
  intro h g
  constructor
  simpa using (Nat.add_le_add h.len_le g.len_le).trans (by norm_num)
  apply
    ((h.check_input.infer1 fun _ => .coord _) |>.and
        (g.check_input.infer1 fun _ => .coord _)).congr
  intro
  constructor
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  use (a, b), funext (Sum.rec ha.congrFun hb.congrFun)
  rintro ⟨⟨⟩, rfl⟩
  tauto
variable {A : TyOn I} {e : Codec.Each A}
@[simp]
theorem _root_.Codec.len_pi [Fintype I] : e.codecPi.len = ∑ i, (e i).len := by
  change Nat.card (Σ i, _) = _
  exact Nat.card_sigma
variable [Finite I]
theorem _root_.Codec.easy_pi_iff {z} :
    e.codecPi.Easy w S k z ↔ ∀ i, e i |>.Easy w S k fun xc => z xc i :=
  ⟨fun h i j => h <| .mk i j, fun h j => by solve_by_elim⟩
def _root_.Codec.Easy.apply {z} (h : e.codecPi.Easy w S k z) i :=
  Codec.easy_pi_iff.mp h i
theorem _root_.Codec.Fast.pi (h : ∀ i, e i |>.Fast w k) :
    e.codecPi.Fast w <| Nat.card I * (k + 1) :=
  ⟨by
    rw [Codec.len_pi]
    calc
      _ ≤ ∑ _, (k + 1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by norm_num)
      _ = _ := by simp,
    (Nat.Test.all fun i => h.infer1.check_input.infer1 fun _ => .coord _).congr <| by
      intro
      constructor
      intro ha
      choose a he using ha
      use a, funext fun ⟨i, j⟩ => he i j
      rintro ⟨a, rfl⟩
      tauto⟩
@[simp]
theorem _root_.Codec.len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Codec.len]
theorem _root_.Codec.Easy.some :
    c.Easy w S k x → c.option.Easy w S k fun xc => Option.some (x xc) := by
  intros
  rintro (_ | i)
  exact Bool.true.bitConst
  tauto
variable {z}
section
variable (h₄ : c.option.Easy w S k z)
include h₄ in
theorem _root_.Codec.Easy.isSome : w.Bit S k (z · |>.isSome) :=
  h₄ <| .inl ()
theorem _root_.Codec.Easy.of_some :
    (c.option.Easy w S k fun xc => Option.some (x xc)) → c.Easy w S k x := fun h xc => h (.inr xc)
end
theorem _root_.Codec.Fast.option : c.Fast w k → c.option.Fast w (3 * k + 1) := fun h => by
  constructor
  simp
  have := h.len_le
  omega
  let v (u : FnB c.option.idx) i := u <| .inr i
  have : ∀ i, w.Bit.infer1 0 fun xc => v xc i := fun _ => Nat.Bit.coord.infer1
  apply
    ((Nat.Test.bitIte (Nat.Bit.coord (k := 0) <| .inl ()).test (h.check_input v this).bit
              (Nat.Test.all fun i => (this i).eq (Bool.false.bitConst (k := 0)))).test.congr
          ?_).mono
      ..
  intro u
  have eq z :
    c.option.val z = u ↔ z.isSome = u (.inl ()) ∧ ∀ i, z.elim Function.const.infer2 .. = _
  rw [funext_iff]
  apply Sum.forall.trans
  tauto
  cases hu : u (.inl _) <;> simp [Option.exists, eq, funext_iff, v, hu]
  have : Nat.card c.idx ≤ k := h.len_le
  omega
theorem _root_.Codec.Easy.inl :
    c.Easy w S k x → (c.sum d).Easy w S k fun xc => Sum.inl (x xc) := fun h =>
  h.some.prod <| Codec.idx.const Option.none
theorem _root_.Codec.Easy.inr (h : d.Easy w S k m) :
    c.sum d |>.Easy w S k fun xc => Sum.inr (m xc) :=
  Codec.idx.const.infer1.prod h.some
section
variable (h₄ : (c.sum d).Easy w S k z)
include h₄
theorem _root_.Codec.Easy.getLeft? : c.option.Easy w S k (z · |>.getLeft?) :=
    h₄.fst.congr fun s => by cases z s <;> rfl
theorem _root_.Codec.Easy.isLeft : w.Bit S k (z · |>.isLeft) :=
    h₄.getLeft?.isSome.congr fun s => by cases z s <;> rfl
end
theorem _root_.Codec.Fast.sum :
    c.Fast w k → d.Fast w l → (c.sum d).Fast w (3 * (k + l) + 5) := by
  intro h g
  apply h.option.prod g.option |>.restrict (l := 1) .. |>.mono
  omega
  have := Codec.easyId (w := w) (k := 0) <| c.option.prod d.option
  exact this.fst.isSome.map₂ this.snd.isSome (· != ·) |>.test.congr
      <| by rintro ⟨_ | a, _ | b⟩ <;> simp
end
  -- Revised for ShortFLT9, adapted from OpenAI.
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open unitInterval Pointwise
variable {K S₁ T} [Field K]
lemma _root_.TensorPrice.Price.geodesicPull_id (p : TensorPrice.Price K S₁) :
    p.pull id = p := by
  ext
  simp [TensorPrice.Obj.map_id]
section
variable [FiniteNE S₁]
theorem _root_.TensorPrice.Price.geodesicStretch [FiniteNE T] p i (f g : T → S₁)
    (hf : f.LeftInverse i) (hg : g.LeftInverse i) {t} :
    t ∈ Set.Icc 0 1 →
      ∃ q : TensorPrice.Price K T,
        q.pull i = p ∧
          (∀ x, q x ≤ (1 - t) * p (f.objMap x) + t * p (g.objMap x)) ∧
            ∀ z, q.d.wireGeometryBetween (i (f z)) (i (g z)) z t := fun ht0 => by
              let fI : Bool → T → S₁ := (cond · f g)
              let tI : FnR Bool := (cond · (1 - t) t)
              have hfI j : Function.LeftInverse (fI j) i := by cases j <;> assumption
              have htI j : 0 ≤ tI j := by cases j <;> simp [tI, ht0.1, ht0.2]
              have hone : tI true + tI false = 1 := by simp [tI]
              let r x := ∑ j, tI j * p (Function.objMap (fI j) x)
              let L m b := ∃ A, i.menuMap A = m ∧ p.pay A = b
              let (m : TensorPrice.Menu ..) b := ∀ x ∈ m, r x ≤ b
              have up {x} h : this (Not.menuSingle x h) <| r x := fun _ => by simp_all
              let ⟨v, hv, he, hb⟩ :=
                TensorPrice.Menu.compatible.extend TensorPrice.Menu.coin_unit (by solve_by_elim)
                    (⟨⟨1, map_one.infer1, p.pay_one⟩,
                        by
                        rintro _ _ ⟨A, rfl, rfl⟩ _ ⟨x, hx, rfl⟩
                        simpa [r, Function.objMap_map, fun j => (hfI j).id, TensorPrice.Obj.map_id,
                          ← add_mul, hone] using p.le_pay hx,
                        by
                        rintro _ _ _ _ ⟨A, rfl, rfl⟩ ⟨B, rfl, rfl⟩
                        exact ⟨_, by simp, p.pay_mul.infer2⟩,
                        by
                        rintro m n a b ha hb _ ⟨x, hx, y, hy, rfl⟩
                        apply le_trans.infer1 <| add_le_add (ha x hx) <| hb y hy
                        rw [Finset.sum_add_distrib.symm]
                        refine Finset.sum_le_sum fun j _ => ?_
                        simpa [mul_add] using
                          mul_le_mul_of_nonneg_left p.mul_le.infer2 <| htI j,
                        by
                        rintro _ _ _ _ ha hb x (h | h)
                        exact (ha x h).trans le_max_left.infer2
                        exact (hb x h).trans le_max_right.infer2⟩ :
                      L.Constraints this) <|
                  by
                  rintro _ Y _ b ⟨A, rfl, rfl⟩
                  have auxLemma (c : FnR Bool) : ∃ j, c j ≤ ∑ l, tI l * c l
                  let ⟨j, hj⟩ := Finite.exists_min c
                  use j
                  simpa [← add_mul, hone] using
                    Finset.sum_le_sum (s := Finset.univ) fun l _ =>
                      mul_le_mul_of_nonneg_left (hj l) (htI l)
                  intro hb h
                  unfold this r at hb
                  let W :=
                    Finset.univ.sup' Finset.univ_nonempty fun j => Function.menuMap (fI j) Y
                  have mem j y (hy : y ∈ Y) :=
                    (Finset.le_sup' _ (Finset.mem_univ j) : _ ≤ W) (by solve_by_elim)
                  let M := p.pay W
                  refine Tensor.Tropical.le_of_amortized M fun k hk => p.pay_pow.infer2.symm ▸ ?_
                  let := {x | x ∈ W ^ k ∧ p x ≤ k * b + M}
                  suffices H :
                    TensorPrice.Menu.R _
                      ⟨this, W ^ k |>.finite.subset fun _ hx => hx.1,
                        by
                        let ⟨y, hy, z⟩ := Y.live
                        obtain ⟨j, hj⟩ := auxLemma _
                        refine ⟨_, ⟨mem j y hy |>.pow_mem_pow, ?_⟩, by simp_all⟩
                        simp
                        exact
                          Trans.trans
                            (mul_le_mul_of_nonneg_left (hj.trans (by simp_all)) (Nat.cast_nonneg k))
                            (le_add_of_nonneg_right (p.pay_nonneg _))⟩
                    from Trans.trans (p.pay_tx H) (p.pay_le.mpr fun _ hx => hx.2)
                  have g (m : ℕ) y (hy : y ∈ (Y ^ k) ^ m) :
                      ∃ j, Function.objMap (fI j) y ∈ this ^ m := by
                    rw [pow_mul.infer3.symm] at hy
                    obtain ⟨w, hw, rfl⟩ := Set.mem_pow_iff_prod.mp hy
                    obtain ⟨j, hj⟩ := auxLemma fun j => ∑ l, p (Function.objMap _ (w l))
                    simp_rw [Finset.mul_sum] at hj
                    rw [Finset.sum_comm] at hj
                    let x := (Function.objMap (fI j) <| w ·)
                    let cost l := p (x l)
                    have hw' l : cost l ∈ Set.Icc 0 M :=
                      .intro p.nonneg.infer1 <| p.le_pay (by solve_by_elim)
                    have := hj.trans <| Finset.sum_le_sum (g := fun _ => b) (by solve_by_elim)
                    simp at this
                    obtain _ | k := k
                    omega
                    let e :=
                      (Equiv.prodComm m.Fin (Fin (k + 1))).trans
                        (finProdFinEquiv.trans (Tuple.sort cost))
                    have he i : ∑ l, cost (e (i, l)) ≤ (k + 1 : ℕ) * b + M
                    have dif i' : ∑ j, cost (e (i, j)) ≤ ∑ j, cost (e (i', j)) + M
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ.infer1]
                    apply
                      add_le_add ((Finset.sum_le_sum fun j _ => ?_).trans
                        (le_add_of_nonneg_left (by grind)))
                    grind
                    exact Tuple.monotone_sort cost
                      (by grind : i.val + m * j.val ≤ i'.val + m * (j.val + 1))
                    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr i.isLt.zero_lt_of_lt)]
                    have := Finset.sum_le_sum (s := Finset.univ) fun i' _ => dif i'
                    simp [Finset.sum_add_distrib,
                      (Fintype.sum_prod_type.infer1).symm.trans e.sum_comp.infer1] at this
                    grind
                    use j,
                      Set.mem_pow_iff_prod.mpr
                        ⟨fun u => ∏ l, x (e (u, l)),
                          fun u =>
                            ⟨Set.mem_pow_iff_prod.mpr ⟨_, fun _ => mem j _ hw.infer1, rfl⟩,
                              Trans.trans p.prod_le.infer2 (he u)⟩,
                          ?_⟩
                    simpa only [map_prod] using
                      (Fintype.prod_prod_type.infer1).symm.trans e.prod_comp.infer1
                  have h := h.pow k
                  erw [Set.image_pow.infer3.symm] at h
                  intro T _ _ r m x hx s z hr
                  let d : T → Bool → T := fun a _ => a
                  let ev j (a : Bool → T) := a j
                  have hed j : Function.LeftInverse (ev j) d := fun _ => rfl
                  let b := fun s j => r <| fI j s
                  have := hr.map d
                  simp at this
                  intro c ε he
                  let ⟨A, hf, ha, t⟩ :=
                    h _ b m _
                      (by
                        rw [Set.image_pow.infer3.symm] at hx
                        simp only [Set.image_pow.infer3.symm]
                        obtain ⟨x, hx, rfl⟩ := hx
                        refine ⟨_, by solve_by_elim, ?_⟩
                        simp [Function.objMap_map, show b ∘ i = d ∘ r from by grind])
                      _ _ this c ε he
                  use A.pre d, hf.finite_pre (hed Classical.ofNonempty), ?_
                  filter_upwards [t] with n tn
                  rw [map_pow.infer3.symm] at tn
                  exact tn.word_unmap (hed Classical.ofNonempty)
                  intro _ hx
                  let ⟨w, hw, k⟩ := ha hx
                  rw [mul_pow, Set.singleton_pow, pow_mul.infer3.symm,
                    Set.image_pow.infer3.symm] at hw
                  obtain ⟨_, rfl, _, ⟨y, hy, rfl⟩, rfl⟩ := hw
                  let ⟨j, hj⟩ := g _ _ hy
                  have := k.map (ev j)
                  simp [Function.objMap_map, (hed j).id, TensorPrice.Obj.map_id] at this
                  rw [show ev j ∘ b = r ∘ fI j from rfl, Function.objMap_map.infer3.symm] at this
                  refine ⟨_, ?_, this⟩
                  rw [mul_pow, Set.singleton_pow, pow_mul.infer3.symm, Set.image_pow.infer3.symm]
                  exact Set.mul_mem_mul rfl ⟨_, hj, rfl⟩
              obtain ⟨q, rfl⟩ := hv.of_tropical
              have eq : q.pull i = p
              ext x
              by_cases h : x = 0
              simp_all
              simpa using Trans.trans (q.pay_pull i (h.menuSingle x)) (he _ _ ⟨_, rfl, rfl⟩)
              have h x : q x ≤ (1 - t) * p (f.objMap x) + t * p (g.objMap x)
              by_cases z : x = 0
              simp_all
              have := hb _ _ (up z)
              simpa [r, fI, tI, q.pay_single z] using this
              refine ⟨q, eq, h, fun z => ?_⟩
              have d x y : q.d x y ≤ (1 - t) * p.d (f x) (f y) + t * p.d (g x) (g y)
              rw [← TensorPrice.Price.d_pull, ← TensorPrice.Price.d_pull]
              exact h.infer1
              let localVal := i <| f z
              rcases d localVal z, d z (i (g z)) with ⟨a, b⟩
              have : q.d (i (f z)) (i (g z)) = p.d (f z) (g z)
              rw [← TensorPrice.Price.d_pull, eq]
              rw [hf, hg, p.wirelaws.self] at a b
              grind [q.wirelaws.triangle localVal z (i (g z)), Function.wireGeometryBetween]
def _root_.Schanuel.Cube.Geodesic.family K [Field K] : WireGeometry.Family :=
  ⟨fun {S₁} _ _ d => ∃ p : TensorPrice.Price K S₁, _, fun _ _ _ =>
    Schanuel.Cube.Geodesic.proper.isClosed_range,
    by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f
    exact .intro _ <| funext fun a => funext fun b => TensorPrice.Price.d_pull ..,
    by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs
    exact ⟨p.scale s hs.le, rfl⟩,
    by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    let ⟨q, e, _, h⟩ :=
      p.geodesicStretch Option.some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
    specialize h Option.none
    use q.d, by simp
    exact ⟨e.symm ▸ .symm (funext fun a => funext fun b => TensorPrice.Price.d_pull ..), by
        assumption⟩, by
    rintro _ _ _ _ ⟨p, rfl⟩
    exact p.wirelaws⟩
inductive _root_.Schanuel.Cube.Geodesic.Term (S : Type)
  | leaf (s : S)
  | join (a b : Term S) (t : I)
def _root_.Schanuel.Cube.Geodesic.Term.height : Schanuel.Cube.Geodesic.Term S₁ → ℕ
  | .leaf _ => 0
  | .join a b _ => Max.max a.height b.height + 1
def _root_.Schanuel.Cube.Geodesic.Term.geodesicRequest K [Field K] :
    Schanuel.Cube.Geodesic.Term S₁ → Set (TensorPrice.Price K (Schanuel.Cube.Geodesic.Term S₁))
  | .leaf _ => Set.univ
  | .join a b t => {q | q.d.wireGeometryBetween a b (a.join b t) t}
lemma _root_.TensorPrice.Price.segments p :
    ∃ (X : Type) (_ : MetricSpace X) (q : TensorPrice.Price K X) (f : S₁ → X),
      q.d = Dist.dist ∧
        q.pull f = p ∧ ∀ (a b : X) (t : I), ∃ z, Dist.dist.wireGeometryBetween a b z t := by
  have auxLemma (v : Schanuel.Cube.Geodesic.Term S₁) : IsClosed (v.geodesicRequest K)
  cases v
  exact isClosed_univ
  simp only [Schanuel.Cube.Geodesic.Term.geodesicRequest, Function.wireGeometryBetween,
    Set.ofPred_and]
  apply IsClosed.inter <;>
    exact
      isClosed_eq TensorPrice.Obj.continuous_eval.infer1
        (continuous_const.mul TensorPrice.Obj.continuous_eval.infer1)
  let ⟨M, hM⟩ := (Set.finite_range p.d.uncurry).bddAbove
  letI : T2Space (TensorPrice.Price K S₁) := by unfold TensorPrice.Price; infer_instance
  have cp : Continuous fun q : TensorPrice.Price K (Schanuel.Cube.Geodesic.Term S₁) =>
      q.pull Schanuel.Cube.Geodesic.Term.leaf := by
    unfold TensorPrice.Price.pull
    apply Continuous.subtype_mk
    exact continuous_pi fun x => TensorPrice.Obj.continuous_eval
      (Function.objMap Schanuel.Cube.Geodesic.Term.leaf x)
  obtain ⟨q, ⟨-, he⟩, req⟩ :=
    ((TensorPrice.Price.compact fun _ _ => M).inter_right
          (isClosed_eq cp continuous_const)).inter_iInter_nonempty
      _ auxLemma fun s =>
      by
      obtain ⟨A, _, _, q, f, hq, he, req⟩ :
        ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : TensorPrice.Price ..) (f :
          Schanuel.Cube.Geodesic.Term S₁ → A),
          (∀ x y, q.d x y ≤ M) ∧
            q.pull (f ∘ Schanuel.Cube.Geodesic.Term.leaf) = p ∧
              ∀ v ∈ s, q.pull f ∈ v.geodesicRequest K
      induction s using Finset.strongInductionOn
      rename_i s ih
      rcases s.eq_empty_or_nonempty with rfl | hne
      let : Schanuel.Cube.Geodesic.Term S₁ → S₁
        | .leaf i => i
        | _ => Classical.arbitrary S₁
      use S₁, inferInstance, inferInstance, p, this, fun x y => hM (by solve_by_elim),
        p.geodesicPull_id
      simp
      let ⟨v, hv, hmax⟩ := s.exists_max_image Schanuel.Cube.Geodesic.Term.height hne
      let ⟨A, _, ⟨_, q, ⟨this, ⟨hq, he, req⟩⟩⟩⟩ := ih _ hv.erase_ssubset
      cases v
      grind [Schanuel.Cube.Geodesic.Term.geodesicRequest]
      rename_i a b t
      let v := a.join b t
      let ⟨q', e, h', bet⟩ :=
        q.geodesicStretch Option.some (·.getD (this a)) (·.getD (this b)) (fun _ => rfl)
          (fun _ => rfl) t.2
      let g u := if u = v then Option.none else Option.some <| this u
      refine .intro _ <| .intro inferInstance ⟨inferInstance, q', ⟨g, fun x y => ?_, .intro ?_ ?_⟩⟩
      apply le_trans h'.infer1
      let d h := q.pull h |>.d x y
      change _ * d _ + t * d _ ≤ M
      simp [d]
      exact convex_Iic M (hq _ _) (hq _ _) (sub_nonneg.mpr t.2.2) t.2.1 sub_add_cancel.infer2
      rw [show
          g ∘ Schanuel.Cube.Geodesic.Term.leaf =
            Option.some ∘ this ∘ Schanuel.Cube.Geodesic.Term.leaf
          by grind,
        TensorPrice.Price.pull_comp, e, he]
      rintro (_ | ⟨x, y⟩) hw
      trivial
      have : _ + 1 ≤ v.height := hmax _ hw
      simp [Schanuel.Cube.Geodesic.Term.geodesicRequest, Function.wireGeometryBetween, g,
        show x ≠ v by grind, show y ≠ v by grind]
      split
      grind [Function.wireGeometryBetween, bet Option.none]
      rename_i hh
      simpa [Schanuel.Cube.Geodesic.Term.geodesicRequest, ← e, Function.wireGeometryBetween] using
        req.infer1 <| Finset.mem_erase.mpr <| .intro hh hw
      rw [TensorPrice.Price.pull_comp] at he
      exact ⟨q.pull f, ⟨fun x y => (q.d_pull f x y).le.trans (hq _ _), he⟩,
        Set.mem_iInter₂.mpr req⟩
  let := q.wirelaws.space
  let := @SeparationQuotient.mk (Schanuel.Cube.Geodesic.Term S₁)
  choose g hg using show this.Surjective from SeparationQuotient.surjective_mk
  have iso x y : q.d x y = Dist.dist (this x) (this y) := rfl
  refine
    .intro _ <| .intro inferInstance
      <| .intro (q.pull g) <| .intro (this ∘ Schanuel.Cube.Geodesic.Term.leaf)
        ⟨by
            funext
            simp_all, ?_, fun x y t => ?_⟩
  rw [TensorPrice.Price.pull_comp.infer3.symm, he.symm]
  refine TensorPrice.Price.ext fun z => ?_
  obtain ⟨r, rfl⟩ := z.exists_rep
  have mov := q.move r r.lay.finite_supp.toFinset (by simp)
  refine le_antisymm (by
    simpa [iso, hg] using
    mov (g ∘ this ∘ Schanuel.Cube.Geodesic.Term.leaf) Schanuel.Cube.Geodesic.Term.leaf) ?_
  simpa [iso, hg] using
    mov Schanuel.Cube.Geodesic.Term.leaf (g ∘ this ∘ Schanuel.Cube.Geodesic.Term.leaf)
  rw [← hg x, ← hg y]
  exact ⟨this <| Schanuel.Cube.Geodesic.Term.join (g x) (g y) t, Set.mem_iInter.mp req
      Schanuel.Cube.Geodesic.Term.join.infer3⟩
instance : WireGeometry.Family.Realizable <| Schanuel.Cube.Geodesic.family K where
  embed := by
    rintro _ _ _ _ ⟨p, rfl⟩
    obtain ⟨X, _, q, f, e, rfl, seg⟩ := p.segments
    use X, inferInstance, f, fun g => by
      use q.pull g
      funext
      simp_all
      rfl
    simp_all
end
lemma _root_.TensorPrice.Price.space_of_segments [MetricSpace S₁] (p : TensorPrice.Price K S₁)
    (e : p.d = Dist.dist)
    (h : ∀ (a b : S₁) (t : I), ∃ c, Dist.dist.wireGeometryBetween a b c t) : CAT.Space S₁
    where
  wires := e ▸ p.wirelaws
  segment a b
    t := by
    let ⟨c, hc⟩ := h a b t
    use c, hc
    intro z
    let := ![a, b, c, z]
    simp [dist_comm, mul_comm.infer1 (t : ℝ)]
    exact
      WireGeometry.Family.good.comparisons (F₁ := Schanuel.Cube.Geodesic.family K) (x := 0)
          (y := 1) (o := 2)
          (⟨_, by
              funext
              rw [TensorPrice.Price.d_pull, e]⟩ :
            Schanuel.Cube.Geodesic.family K |>.good fun i j => Dist.dist (this i) <| this j)
          t.2 hc 3 |>.1
theorem _root_.TensorPrice.Price.geodesicJoint (p : TensorPrice.Price ..) (a : S₁ → T) b c {t}
    (ht : t ∈ Set.Icc 0 1) (hb : ∀ i, p.d.wireGeometryBetween (a i) (b i) (c i) t)
    (x : TensorPrice.Obj K S₁) : p.pull c x ≤ (1 - t) * p.pull a x + t * p.pull b x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  have :=
    p.asPrice.real_between r.lay r.val a b c ht <|
      by
      intros
      simp [p.overhead_pair]
      exact hb.infer1
  simp [p.real_map, mul_assoc.infer3.symm, add_mul.infer3.symm] at this
  exact le_of_mul_le_mul_right this (by positivity)
end
section
open Topology Classical Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁ S} [Field K₁] (p₁ : TensorPrice.Price K₁ Plane)
structure _root_.TensorPrice.Price.Base (H : TensorPrice.Price K₁ <| Plane) where
  dist : H.d = Dist.dist
  minimal p : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H
lemma _root_.Schanuel.Cube.minimal {D : Set (TensorPrice.Price K₁ S)} (h : D.IsCompact) (hne :
    D.Nonempty) : ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder (TensorPrice.Price K₁ S) :=
    PartialOrder.lift (OrderDual.toDual ·.1) Subtype.val_injective
  let ⟨p₀, hp₀⟩ := hne
  refine
    (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
      ⟨p, m.prop, fun _ g k => m.eq_of_le g k⟩
  intro c hc hc' y hy
  have : Nonempty c := by tauto
  have := hc'.directedOn.isDirectedOrder
  let ⟨p, hp, hp'⟩ :=
    h.exists_mapClusterPt (f := Filter.atTop) <|
      Filter.le_principal_iff.mpr
        (Filter.mem_map.mpr (Filter.Eventually.of_forall fun x : c => hc x.2))
  refine ⟨p, hp, fun z hz x => ?_⟩
  exact
    (isClosed_le x.continuous_eval continuous_const).mem_of_mapClusterPt hp' <|
      (Filter.eventually_ge_atTop (.mk z hz)).mono (by solve_by_elim)
def _root_.Schanuel.Cube.zoom {t : ℝ} (ht : 0 < t) := p₁.pull (t • ·) |>.scale t⁻¹ <| by positivity
variable (ι₁ : Type) [Fintype ι₁] {p₁}
def _root_.TensorPrice.Price.Base.homog (h : TensorPrice.Price.Base p₁) :=
  (by
    have small t (ht : 0 < t) hle x : p₁.pull.infer1 x = t * p₁ x
    rw [← ht.ne'.inv_mul_eq_iff_eq_mul₀]
    exact
      congrArg (· x) <|
        h.minimal.infer1
            (by
              funext
              change t⁻¹ * p₁.pull.infer1.d .. = _
              rw [TensorPrice.Price.d_pull, h.dist, dist_smul₀, ht.le.norm_of_nonneg,
                ht.ne'.inv_mul_cancel_left₀] :
              (Schanuel.Cube.zoom p₁ ht).d = Dist.dist) <|
          fun x => by
            rw [Schanuel.Cube.zoom, TensorPrice.Price.scale_apply, ht.inv_mul_le_iff₀]
            have :=
              p₁.geodesicJoint (fun _ => 0) id (fun i => (1 - t) • 0 + t • i) ⟨ht.le, hle⟩
                (fun _ => by
                  rw [h.dist, AffineMap.lineMap_apply_module.infer3.symm]
                  constructor <;> simp_all [ht.le])
                x
            rw [TensorPrice.Price.geodesicPull_id,
              show p₁.pull.infer1 x = 0 from TensorPrice.Price.colocate.infer3] at this
            simp_all
    intro t ht x
    rcases ht.eq_or_lt with rfl | ht
    simpa using TensorPrice.Price.colocate.infer3
    rcases le_total t 1 with le | le
    tauto
    have := small.infer1 (by positivity) le.inv_le_one_of_one_le₀ (Function.objMap (t • ·) x)
    rw [TensorPrice.Price.pull_apply, Function.objMap_map,
      show _ ∘ (t • ·) = id from funext fun _ => ht.ne'.inv_smul_smul₀.infer1,
      TensorPrice.Obj.map_id] at this
    exact ht.ne'.inv_mul_eq_iff_eq_mul₀.mp this.symm : TensorPrice.Price.Homog p₁)
def _root_.TensorPrice.Price.cubeCertified (H : TensorPrice.Price K₁ <| Plane) v T
    (L : Finset <| TensorPrice.Obj K₁ S) η :=
  ∀ q : TensorPrice.Price ..,
    (∀ i j, |q.d i j - Dist.dist (v i) (v j)| ≤ η) →
      (∀ x ∈ L, q x ≤ H.pull v x + η) → H.pull v T - 1 / 8 ≤ q T
abbrev _root_.Schanuel.Cube.Device.reindex {ι B} (d : Schanuel.Cube.Device K₁ ι B)
    (k : S → ι) :=
  { d with tile := (d.tile · ∘ k) }
structure _root_.Schanuel.Cube.Challenge K ι [Field K] where
  H : TensorPrice.Price K Plane
  base : H.Base
  v : ι → Plane
  T : TensorPrice.Obj K ι
  L : Finset _
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1 / 4
  cert : H.cubeCertified v T L η
def _root_.Schanuel.Cube.Challenge.Won (c : Schanuel.Cube.Challenge K₁ S) :=
  ∃ w : c.H.Outline, ∀ t, ∃ d, t ≤ d.N ∧ w.Good c.v c.T c.L d
lemma _root_.Function.cubeReduction
    (win : ∀ {ι} [Fintype ι] [Nonempty ι] (c : Schanuel.Cube.Challenge K₁ ι), c.Won)
    {H : TensorPrice.Price K₁ <| Plane} : H.Base → H.Square := by
  intro h S _ _ s T L
  obtain ⟨A, B, η, hη, le, g⟩ :
    ∃ (A : Finset Plane) (B : Finset _) (η : ℝ),
      (0 < η ∧
        η ≤ 1 / 4 ∧
          ∀ p : TensorPrice.Price K₁ <| Plane,
            (∀ a ∈ A, ∀ b ∈ A, |p.d a b - Dist.dist a b| ≤ η) →
              (∀ x ∈ B, p x ≤ H x + η) → H (s.objMap T) - 1 / 8 ≤ p (s.objMap T))
  by_contra! bad
  let := Finset Plane × Finset (TensorPrice.Obj K₁ Plane) × ℕ
  let F : Ultrafilter this := Ultrafilter.of <| Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop
  have f : (F : Filter this) ≤ Filter.atTop ×ˢ Filter.atTop ×ˢ Filter.atTop :=
    Ultrafilter.of_le _
  have ta := Filter.tendsto_fst.mono_left f
  choose p hd hb hlo using fun i : this =>
    bad i.1 i.2.1 ((Min.min (1 / (i.2.2 + 1 : ℝ))) _) (by positivity) min_le_right.infer2
  have := by
    have :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            ((Filter.tendsto_snd.comp Filter.tendsto_snd).mono_left f)).min
        (tendsto_const_nhds (x := (1 : ℝ) / 4))
    rwa [min_eq_left (by norm_num)] at this
  let ⟨q, hq, lq⟩ :=
    Schanuel.Cube.Geodesic.proper.ultrafilter_le_nhds_of_tendsto
      (by
        refine
          Filter.tendsto_map'_iff.mpr
            (tendsto_pi_nhds.mpr fun a =>
              tendsto_pi_nhds.mpr fun b =>
                tendsto_iff_dist_tendsto_zero.mpr (this.squeeze_zero' (by simp) ?_))
        filter_upwards [ta.eventually <| Filter.eventually_finset_mem_atTop a,
          ta.eventually <| Filter.eventually_finset_mem_atTop b] with i ha hb'
        exact (Real.dist_eq _ _).symm ▸ hd i a ha b hb' :
        Filter.Tendsto TensorPrice.Price.d (F.map p : Filter <| TensorPrice.Price K₁ Plane) <|
          𝓝 dist)
  have l x := ((TensorPrice.Obj.continuous_eval x).tendsto q).comp lq
  have :=
    h.minimal q hq <| fun x => by
      simpa using
      le_of_tendsto_of_tendsto (by solve_by_elim) (tendsto_const_nhds.add this)
        (by
          filter_upwards [(Filter.tendsto_fst.comp (Filter.tendsto_snd.mono_left f)).eventually
              (Filter.eventually_finset_mem_atTop x)] with
            i hi
          exact hb i x hi)
  have := le_of_tendsto' (by solve_by_elim) (hlo · |>.le)
  grind
  let D := Insert.insert 0 <| Set.range s ∪ A ∪ ⋃ x ∈ B, x.supp
  let v : D → Plane := Subtype.val
  let f := v.invFun
  have e {a} ha : v _ = a := Function.invFun_eq ⟨.mk _ ha, rfl⟩
  have : v ∘ f ∘ s = s := (by grind)
  let ft : Fintype D :=
    (Set.finite_range.infer1.union A.finite_toSet |>.union <|
            B.finite_toSet.biUnion fun x _ => by
              grind [TensorPrice.Obj.supp, Layout.finite_supp]).insert
        _ |>.fintype
  have cert : H.cubeCertified v ((f ∘ s).objMap T) (B.image f.objMap) η := fun q dq test => by
    rw [TensorPrice.Price.pull_apply, Function.objMap_map, this, Function.objMap_map.infer3.symm]
    apply g <| q.pull f
    intro a ha b hb
    specialize dq (f a) <| f b
    rw [e (.inr (.inl (.inr ha))), e (.inr (.inl (.inr hb)))] at dq
    simp_all
    intro x hx
    specialize test _ (hx.mem_image_of_mem _)
    have : x.supp.EqOn (v ∘ f) id := fun _ hi => e (.inr (.inr (Set.mem_iUnion₂_of_mem hx hi)))
    simpa [Function.objMap_map, this.objMap_congr, TensorPrice.Obj.map_id] using test
  rw [this.symm]
  obtain ⟨w, p⟩ :=
    win
      <| .mk H h v _ _ Finset.mem_insert_self.infer2 η hη le fun q g e =>
        cert q g fun x hx => e x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  refine .intro w fun t => ?_
  obtain ⟨d, large, good⟩ := p t
  let := f ∘ s
  use d.reindex this, large
  exact
    { sparse := good.sparse
      lower q
        hq := by
        have := good.lower q hq
        simp only [Schanuel.Cube.Device.place, Function.objMap_map] at this
        rwa [TensorPrice.Price.pull_comp]
      upper f p
        hp := by
        obtain ⟨q, eq, bound, e, nn, le, tile⟩ := good.upper f p hp
        use q, eq, bound, e, nn, le
        intro i x hx
        specialize
          tile i _
            (Finset.mem_insert_of_mem
              ((Finset.mem_union_right _) (hx.mem_image_of_mem this.objMap)))
        rw [Schanuel.Cube.Device.place, Function.objMap_map] at tile
        rwa [TensorPrice.Price.pull_comp]
      rough f
        p := by
        obtain ⟨q, eq, bound, tile⟩ := good.rough ..
        use q, eq, bound
        intro i x
        specialize tile i (this.objMap x)
        rwa [Schanuel.Cube.Device.place, Function.objMap_map] at tile }
def _root_.Schanuel.Cube.Batch.cubeJ r b :=
  Schanuel.Cube.Batch.cubeN r b ^ (Fintype.card ι₁ - 1)
def _root_.Schanuel.Cube.Batch.cubeBudget r :=
  Fintype.card (Schanuel.Cube.Batch.Cell ι₁ r) * r.side
section
variable (r b)
lemma _root_.Schanuel.Cube.J_pos : 0 < Schanuel.Cube.Batch.cubeJ ι₁ r b :=
  pow_pos (Schanuel.Cube.Batch.N_pos ..) _
variable {ι₁}
lemma _root_.Schanuel.Cube.tiles [Nonempty ι₁] :
    Fintype.card (r.cubeTile ι₁ b) = r.cubeN b * Schanuel.Cube.Batch.cubeJ ι₁ r b := by
  simp [Nat.cubeGrid, Schanuel.Cube.Batch.cubeJ, ← pow_succ', Fintype.card_pos.sub_add_cancel]
end
abbrev _root_.Schanuel.Cube.Batch.cubeSlots r b :=
  r.Cell ι₁ × Fin (r.side * Schanuel.Cube.Batch.cubeJ ι₁ r b)
variable (r b K₁)
abbrev _root_.Schanuel.Cube.Batch.cubeScaffold :=
  TensorPrice.Raw.pi fun s : Schanuel.Cube.Batch.cubeSlots ι₁ r b =>
    Function.rawLabel K₁ (Schanuel.Cube.Batch.Cell.cubeSpan b s.1) <| Fin 2
lemma _root_.Schanuel.Cube.Batch.cubeSupport K₁ ι₁ [Field K₁] [Fintype ι₁] r b x (h :
    (Schanuel.Cube.Batch.cubeScaffold ..).val x ≠ 0) :
    (Schanuel.Cube.Batch.cubeScaffold K₁ ..).val x = 1 ∧
        ∃ f : Schanuel.Cube.Batch.cubeSlots ι₁ r b → _, x = fun s _ => f s := by
  have k s := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (by grind) e.ite_eq_right
  exact ⟨prod_eq_one fun s _ => ite_eq_left <| k s, ⟨(x · <| .inl Schanuel.Cube.boxZero),
      by grind⟩⟩
abbrev _root_.Schanuel.Cube.Batch.device [Nonempty ι₁] :
    Schanuel.Cube.Device K₁ ι₁ <| Schanuel.Cube.Batch.cubeBoundary ι₁ r :=
  .mk _ _ Schanuel.Cube.Batch.N_pos.infer2 (Schanuel.Cube.J_pos ..) _ (Schanuel.Cube.tiles ..) _
    Schanuel.Cube.place (r.cubeScaffold K₁ ι₁ b) (by simp [prod_ne_zero_iff.mpr]) fun x =>
    Classical.or_iff_not_imp_left.mpr ((Schanuel.Cube.Batch.cubeSupport.infer2 _ _) x ·)
variable (c : Schanuel.Cube.Challenge K₁ ι₁) {K₁ ι₁ r}
def _root_.TensorPrice.Price.cubeBaseline
    (p : TensorPrice.Price K₁ <| Schanuel.Cube.Batch.cubeBoundary ι₁ r) :=
  r.side * ∑ c, p.width (Schanuel.Cube.Batch.Cell.pins c)
def _root_.Schanuel.Cube.Challenge.price :=
  c.H.pull c.v
def _root_.Schanuel.Cube.Challenge.ref r :=
  c.H.pull <| Schanuel.Cube.Batch.refPos r c.v
structure _root_.Schanuel.Cube.Challenge.Near (p₁ : TensorPrice.Price K₁ _) where
  pairs i j :
    |p₁.d i j - Dist.dist (r.refPos c.v i) (Schanuel.Cube.Batch.refPos r c.v j)| ≤ r.h ^ 3
  estimate : |p₁.cubeBaseline - TensorPrice.Price.cubeBaseline (c.ref r)| ≤ 1 / 8
  remote W : W ∈ c.L → r.h * p₁.pull r.cubeFar W ≤ c.price W + c.η
abbrev _root_.Schanuel.Cube.Challenge.outline : Schanuel.Cube.Batch → c.H.Outline := fun r =>
  .mk _ _
    ⟨_, .inr Option.none,
      by
      rw [Schanuel.Cube.ref_anchor.infer1 Schanuel.Cube.zero_box.infer1]
      simp [Function.cubePos, Schanuel.Cube.Batch.refPos]⟩
    {p | c.Near p}
    (by
      have auxLemma W : r.h * (c.ref r).pull r.cubeFar W = c.price W
      rw [Schanuel.Cube.Challenge.ref, TensorPrice.Price.pull_comp.infer3.symm,
        show _ ∘ r.cubeFar = (_ • ·) ∘ c.v from rfl, TensorPrice.Price.pull_comp,
        TensorPrice.Price.pull_apply, c.base.homog _ r.pos_real.le, mul_assoc.infer3.symm,
        mul_comm r.h, r.n_mul_h, one_mul, Schanuel.Cube.Challenge.price,
        TensorPrice.Price.pull_apply]
      have {f : _ → ℝ} (hf : Continuous f) {ε} : _ → ∀ᶠ y in _, |_ - f (c.ref r)| ≤ ε := fun e =>
        hf.tendsto.infer1.eventually (Metric.closedBall_mem_nhds _ e)
      filter_upwards [(by
          refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
          rw [← c.base.dist, ← TensorPrice.Price.d_pull]
          exact this TensorPrice.Obj.continuous_eval.infer1 (r.hpos.pow_pos _) :
          ∀ᶠ p in _,
            ∀ i j,
                |_ -
                      dist (Schanuel.Cube.Batch.refPos r c.v i)
                        (Schanuel.Cube.Batch.refPos r c.v j)| ≤
                  r.h ^ 3),
        this
            (continuous_const.mul <|
              continuous_finsetSum _ fun _ _ => TensorPrice.Obj.continuous_eval _)
            (ε := 1 / 8) <|
          (by linarith),
        ((Filter.eventually_all_finset _ |>.mpr) fun W _ => by
          exact
          ((continuous_const.mul TensorPrice.Obj.continuous_eval.infer1).tendsto _).eventually
            (ge_mem_nhds <| by simp_all [c.pos.lt_add_of_pos_right]) :
          ∀ᶠ p in _,
            ∀ W ∈ c.L, r.h * p.pull (Schanuel.Cube.Batch.cubeFar r) W ≤ c.price W + c.η)]
      tauto : ∀ᶠ p in 𝓝 (c.ref r), c.Near p)
    (TensorPrice.Price.cubeBaseline <| c.ref r)
    (mul_nonneg (by positivity) <| sum_nonneg fun _ _ => c.ref r |>.width_nonneg _)
    <| r.cubeBudget ι₁
def _root_.Schanuel.Cube.Challenge.allowance :=
  Fintype.card (Schanuel.Cube.Corner ι₁) * (c.v.extent + 1) + c.price c.T
lemma _root_.Schanuel.Cube.Challenge.allowance_nonneg {K₁ ι₁} [Field K₁] [Fintype ι₁]
    (c : Schanuel.Cube.Challenge K₁ ι₁) : 0 ≤ c.allowance := by
  have := c.price.nonneg c.T
  unfold Schanuel.Cube.Challenge.allowance Function.extent
  positivity
def _root_.Function.stencil (g : Schanuel.Cube.Mesh ι₁ S) (x : FnN ι₁) i := g <| x
    + Nat.cubeStep i 1
def _root_.Function.fill (A : r.cubeBoundary ι₁ → S) :
    Schanuel.Cube.Mesh ι₁ S → Schanuel.Cube.Batch.Sites ι₁ r b → S := fun g =>
  Sum.elim A fun x => g x.val
end
  -- Revised for ShortFLT4, adapted from OpenAI.
/-!# The crossing rule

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
abbrev _root_.Nat.crossingLabel w :=
  Fin (2 ^ w)
structure _root_.Nat.Term w where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  (t₁ t₂ t₃ t₄ : w.crossingLabel → Nat.crossingLabel u → Nat.crossingLabel v → ℤ)
  bound₁ : ∀ x i a, |t₁ x i a| ≤ 1
  bound₂ : ∀ x i a, |t₂ x i a| ≤ 1
  bound₃ : ∀ x i a, |t₃ x i a| ≤ 1
  bound₄ : ∀ x i a, |t₄ x i a| ≤ 1
def _root_.Nat.Term.contract {w} (t : Nat.Term w) x₁ x₂ x₃ x₄ :=
  ∑ i, ∑ j, ∑ a, ∑ b, t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b
def _root_.CrossingRule :=
  ∀ A D,
      0 < D →
        ∀ᶠ w in Filter.atTop,
          ∃ (r : ℕ) (t : r.Fin → Nat.Term w),
            r ≤ 2 ^ (w / D) ∧
              ∀ (U : Type) [Fintype U] (a b c d : U → w.crossingLabel) (f : FnZ U),
                ∑ u, |f u| ≤ 2 ^ (A * w) →
                  (∀ i, ∑ u, f u * (t i).contract (a u) (b u) (c u) (d u) = 0) →
                    (∑ u, f u * if (a u = c u ∧ b u = d u) then 1 else 0) = 0
class _root_.NoCrossing where
  impossible : ¬CrossingRule
variable {M₁ : ℕ}
section
open Pointwise
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.TensorPrice.Square.S :=
  Fin 4
variable [Field V₁] (a b : TensorPrice.Square.S) {x}
abbrev _root_.TensorPrice.Square.S.bridge :=
  TensorPrice.Raw.edge V₁ a b (Fin 2) |>.obj
abbrev _root_.TensorPrice.Square.Side₁ :=
  TensorPrice.Square.S.bridge V₁ 0 1 * TensorPrice.Square.S.bridge V₁ 2 3
abbrev _root_.TensorPrice.Square.Side₂ :=
  TensorPrice.Square.S.bridge V₁ 0 3 * TensorPrice.Square.S.bridge V₁ 2 1
abbrev _root_.TensorPrice.Square.diagonal :=
  (TensorPrice.Raw.edge V₁ 0 2 (Fin 2)).prod
    (TensorPrice.Raw.edge V₁ (1 : TensorPrice.Square.S) 3 (Fin 2))
abbrev _root_.TensorPrice.Square.cross :=
  TensorPrice.Square.diagonal V₁ |>.obj
def _root_.TensorPrice.Square.stock : Set <| TensorPrice.Obj V₁ TensorPrice.Square.S :=
  {TensorPrice.Square.Side₁ V₁, TensorPrice.Square.Side₂ V₁}
lemma _root_.TensorPrice.Square.live : Set.Live <| TensorPrice.Square.stock V₁ :=
  ⟨_, .inl rfl, by simp⟩
abbrev _root_.Nat.squarePair c d n :=
  (TensorPrice.Raw.edge V₁ a b n.crossingLabel).prod
    (TensorPrice.Raw.edge V₁ c d (Nat.crossingLabel n))
abbrev _root_.Nat.squareTarget n :=
  Nat.squarePair V₁ 0 2 1 3 n
abbrev _root_.Nat.bdry u v :=
  (Nat.squarePair V₁ 0 1 2 3 u).prod (Nat.squarePair V₁ 0 3 2 1 v)
lemma _root_.TensorPrice.Square.pair_power {a b c d} n :
    (a.bridge V₁ b * c.bridge V₁ d) ^ n = (Nat.squarePair V₁ a b c d n).obj := by
  have (a b : TensorPrice.Square.S) :
    a.bridge V₁ b ^ n = (TensorPrice.Raw.edge V₁ a b n.crossingLabel).obj
  rw [TensorPrice.Raw.power_obj.infer2.symm, TensorPrice.Raw.obj_eq]
  refine
    .inl
      ⟨(Equiv.arrowProdEquivProdArrow ..).trans
          ((fun e => e.prodCongr e) (Fintype.equivOfCardEq (by simp))),
        fun _ => by simp_all, ?_⟩
  simp [wire, funext_iff]
  intro
  split
  simp_all
  grind [Finset.prod_eq_zero_iff]
  simp_all [mul_pow]
lemma _root_.Membership.mem.stock_split (h : x ∈ TensorPrice.Square.stock V₁ ^ M₁) : ∃ u v,
        u + v = M₁ ∧ x = TensorPrice.Square.Side₁ V₁ ^ u * TensorPrice.Square.Side₂ V₁ ^ v := by
  induction M₁ generalizing x
  simpa
  rename_i ih
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨u, v, rfl, rfl⟩ := ih ha
  rcases hb
  exact ⟨u + 1, by grind [pow_succ]⟩
  exact ⟨u, by grind [pow_succ]⟩
def _root_.Prod.squareRel (t : Nat.Term M₁)
    (x : (M₁.crossingLabel × M₁.crossingLabel) × M₁.crossingLabel × M₁.crossingLabel) :=
  t.contract x.1.1 x.2.1 x.1.2 x.2.2
lemma _root_.TensorPrice.plane [NoCrossing] K [Field K] [CharZero K] :
    ∃ q : TensorPrice.Price K Plane, q.d = Dist.dist := by
  obtain ⟨p, h⟩ :=
    (by
      by_contra! h
      apply NoCrossing.impossible
      have h :
        TensorPrice.Obj.AsymptoticSpan (TensorPrice.Square.cross K)
          (TensorPrice.Square.stock K) := by
        have {a b} : TensorPrice.Square.S.bridge K a b ≠ 0 := by simp
        refine
          Set.AsymptoticOrder.buy
            (Set.AsymptoticOrder.of_prices _ _ Set.finite_singleton.infer1 ?_
              Set.finite_singleton.infer1.insert.infer1 (TensorPrice.Square.live K) ?_)
            rfl
        use TensorPrice.Square.cross K, rfl, by simp
        rintro p _ rfl
        have pair a b c d : _ = p.d a b + p.d c d := p.mul this this
        simpa [pair, TensorPrice.Square.stock] using
          le_of_not_gt (fun ξ₁ => h p ⟨0, 2, ⟨1, 3, ξ₁⟩⟩)
      let := TensorPrice.Square.stock K
      have h : TensorPrice.Obj.Rate this.MaskedPackets 1 (TensorPrice.Square.cross K) 0 := by
        have hc : this.MaskedPackets.Complete := fun m hm y => by
          obtain ⟨s, rfl⟩ := y.exists_rep
          let := Fintype.ofFinite s.X
          obtain ⟨x, hx, z⟩ := (TensorPrice.Square.live K).pow m
          obtain ⟨r, rfl⟩ := x.exists_rep
          let := Fintype.ofFinite r.X
          obtain ⟨x, z⟩ := r.exists_ne z
          refine
            ⟨_, add_nonneg Tensor.bits_nonneg.infer1 le_rfl,
              s.lay.of_sum s.val (fun i j => if j = i then r.val x else 0)
                (fun i => s.val i / r.val x) (by simp_all) fun i => hm.atom ?_⟩
          refine
            .intro r <| .intro _
              ⟨hx, rfl,
                ⟨_, Layout.Local.layoutPure_eq (by solve_by_elim)
                  ((r.lay.prod s.lay).local_const _ (x, i)),
                  ?_, ?_⟩⟩
          omega
          simp [finsum_eq_sum_of_fintype, ite_and]
        apply TensorPrice.buy_iff.mp h |>.substitute hc Nat.one_pos
        rintro m z ⟨y, hy, k⟩ hm
        obtain ⟨r, rfl⟩ := y.exists_rep
        obtain ⟨s, rfl⟩ := z.exists_rep
        let := Fintype.ofFinite r.X
        let := Fintype.ofFinite s.X
        obtain ⟨k, hk, e⟩ := (Layout.res_iff ..) (by solve_by_elim)
        refine hm.rate_of_exact hc fun ε he => ?_
        obtain ⟨n, hn, np⟩ :=
          ((Filter.eventually_gt_atTop 0).and
              ((Nat.eventually_poly_le _) (show 0 < ε * m by positivity))).exists
        obtain ⟨B, _, hB, c, k', sync, pure, zeroone⟩ := hk.mask_pow n
        let mask b (z : (n.Fin → r.X) × (n.Fin → s.X)) := k' b fun i => (z.1 i, z.2 i)
        have sync' x y : ∏ i, _ = ∑ b, c b * mask b (x, y) := (by solve_by_elim)
        let t b y := ∑ x, n.tpow r.val x * mask b (x, y)
        use n, hn
        rw [TensorPrice.Raw.power_obj.infer2.symm]
        refine
          (Layout.of_sum _ _ t c ?_ fun b => LT.lt.atom ?_ <| by positivity).mono
            Set.Subset.rfl ?_
        intro
        simp_rw [Tensor.tpi_apply, e, Fintype.prod_sum, Finset.prod_mul_distrib, sync',
          Finset.mul_sum]
        rw [Finset.sum_comm]
        simp [t, Finset.mul_sum, mul_left_comm]
        refine
          ⟨r.power n, _, ?_, rfl, mask b,
            Layout.Pure.pull (pure b) fun _ _ _ k i => ⟨k.1 i, k.2 i⟩,
            by grind, ?_⟩
        simpa [pow_mul] using hy.pow_mem_pow
        exact fun _ => by rw [finsum_eq_sum_of_fintype]
        simp [← mul_assoc]
        rcases isEmpty_or_nonempty B
        rw [Tensor.bits_subsingleton]
        positivity
        simpa [Tensor.bits_le_iff] using le_trans (by exact_mod_cast hB) np
      intro A D hD
      obtain ⟨B, _, sub, bought⟩ := h (A + 1) (Nat.cast_add_one_pos A) (1 / (2 * D)) (by positivity)
      filter_upwards [bought, Filter.eventually_ge_atTop (2 * D)] with n tk hn
      rw [one_mul, zero_add] at tk
      obtain ⟨W, card, mem, test⟩ := tk _ _ _ (TensorPrice.Square.pair_power ..).symm
      have rep (i : W) : ∃ t, ∀ x, i.val x = x.squareRel t := by
        have h := sub.words_mono (mem _ i.property)
        have h : (n, ((n.squareTarget K).lay.rawOf i.val).obj) ∈ this.MaskedPackets := by
          refine h.word_induction ?_ (by solve_by_elim) ?_
          refine ⟨.one .., _, by simp, rfl, _, Layout.pure_const.infer2, fun _ => .inr rfl, ?_⟩
          simp [finsum_eq_sum_of_fintype]
          rintro m _ n _ ⟨a, b, ha, rfl, i, hi, ei⟩ ⟨c, d, hc, rfl, j, hj, zj, ej⟩
          refine ⟨a.prod c, b.prod d, ⟨by simpa [pow_add] using ha.mul_mem_mul hc, rfl, ?_⟩⟩
          let := Fintype.ofFinite a.X
          let := Fintype.ofFinite c.X
          refine
            ⟨_,
              Layout.Pure.pull (hi.tmul hj) (f := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
                fun hb => by simp_all,
              ?_, ?_⟩
          grind [Function.tensorTmul]
          simp only [Function.tensorTmul, ei, ej, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
            Finset.sum_mul]
          grind [Finset.mul_sum]
        let ⟨a, b, ⟨ha, hb, m⟩⟩ := h
        let ⟨u, v, e, r⟩ := ha.stock_split K
        let := n.squareTarget K |>.lay.rawOf i.val
        let d := u.bdry K v
        obtain ⟨k, hk, h01, hval⟩ : d.tensorPriceMask this
        by_cases hz : this.obj = 0
        use Function.const _ 0, Layout.pure_const.infer2, by simp
        simp [TensorPrice.Raw.obj_zero.mp hz]
        let := Fintype.ofFinite a.X
        let ⟨e, he, ve⟩ :=
          (by simp [d] : d.obj ≠ 0).iso_of
            (by simp [d, r, TensorPrice.Square.pair_power] : d.obj = a.obj)
        let ⟨f, hf, vf⟩ := hz.iso_of hb.symm
        let ⟨k, hk, h01, val⟩ := m
        use fun x => k (e x.1, f x.2), hk.pull fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          by grind
        intro
        rw [vf, val, ← finsum_comp_equiv e]
        simp [ve]
        let ⟨f', hf, eq⟩ := hk.factor_nonempty _ Finset.univ_nonempty (by simp)
        let g i x : ℤ := if f' i x ≠ 0 then 1 else 0
        have hg i : d.prod this |>.lay.At i (g i)
        exact fun x y h => by simp [g, hf i x y h]
        have small i x : |g i x| ≤ 1 := by grind
        have hprod x : k x = ∏ i, g i x
        simp only [g, Finset.prod_boole, ← Finset.prod_ne_zero_iff]
        grind
        let dup {α : Type} (x : α) := ((x, x), (x, x))
        let G this := fun x i a => g this ((dup i, dup a), dup x)
        refine .intro (.mk u v e.le (G 0) (G 1) (G 2) (G 3) ?_ ?_ ?_ ?_) ?_
        all_goals try tauto
        intro x
        simp [show i.val x = _ from hval x, finsum_eq_sum_of_fintype, d, Fintype.sum_prod_type]
        simp [wire]
        simp only [Prod.squareRel, Nat.Term.contract, Int.cast_sum]
        congr with
        congr with
        rw [Finset.sum_comm]
        congr with
        congr with
        rw [hprod, Fin.prod_univ_four]
        congr 1
        apply congrArg₂.infer1 <| congrArg₂ _ (congrArg₂ ..) ..
        all_goals
          apply hg
          simp [d, this, dup]
      choose t eq using rep
      let := Fintype.equivFin ↥W |>.symm
      refine ⟨_, fun xc => t (this xc), ?_, ?_⟩
      rw [Fintype.card_coe, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Real.rpow_natCast.infer2.symm]
      apply card.trans one_le_two.rpow_le_rpow_of_exponent_le.infer1
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have := n.mod_lt hD
      have := n.mod_add_div D; simp; exact_mod_cast by grind
      intro U inst a b c d f hf hz
      let g x := ∑ u, if ((a u, c u), (b u, d u)) = x then f u else 0
      apply Int.cast_injective (α := K)
      push_cast
      refine Eq.trans ?_ ((test fun x => g x) ?_ ?_)
      simp [g, Finset.sum_mul, Finset.sum_comm]
      grind [wire]
      refine fun x _ => .intro isIntegral_intCast.infer1 ?_
      simp
      refine
        le_trans
          (show _ ≤ 2 ^ (A * n) by
            exact_mod_cast
              Trans.trans Finset.abs_sum_le_sum_abs.infer2
                ((Finset.sum_le_sum (by grind)).trans hf))
          ?_
      grind [Real.rpow_natCast.infer2.symm, one_le_two.rpow_le_rpow_of_exponent_le]
      refine fun w hw => (show w = _ from funext <| eq <| .mk w hw) ▸ ?_
      let ⟨j, hj⟩ := this.surjective <| .mk w hw
      simp [hj.symm, ← Int.cast_mul, ← Int.cast_sum, g, Finset.sum_mul, Finset.sum_comm]
      tauto : ∃ p : TensorPrice.Price .., Function.NonTree p.d)
  let F := Schanuel.Cube.Geodesic.family K
  have hd : F.good p.d := by solve_by_elim
  have hp : F.HasPlane
  let ⟨x, y, ⟨z, w, h⟩⟩ := h
  simp_all
  have hL := F.laws hd
  let := p.d x y
  have hp : 0 < this := by linarith [hL.triangle z x w, hL.triangle x y w, hL.comm x z]
  let a := (p.d x z - p.d y z + this) / 2
  have : a ∈ Set.Icc 0 this
  have := hL.triangle x
  have := hL.triangle y
  grind [hL.comm]
  have : a / p.d .. ∈ Set.Icc _ 1 := ⟨this.1.div_nonneg hp.le, hp.div_le_one.mpr this.2⟩
  let ⟨e, he, hef, ho⟩ := F.insert hd x y _ this
  by_contra hn
  have heq i j : e (Option.some i) (Option.some j) = p.d .. := hef.congrFun i j
  have hLe := F.laws he
  have hz := he.comparisons this ho (Option.some z) |>.2 hn
  have := he.comparisons this ho (Option.some w) |>.2 hn
  rw [hLe.comm Option.none (Option.some x), ho.1, ho.2, heq, sub_mul,
    hp.ne'.div_mul_cancel₀] at hz this
  have := hLe.triangle <| Option.some w
  grind [hLe.comm]
  let (s : Finset Plane) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : Finset Plane) x : Option s := if hx : _ then Option.some ⟨x, hx⟩ else Option.none
  let d s x y := Dist.dist (this s (f s x)) <| this s <| f s y
  apply
    Schanuel.Cube.Geodesic.proper.isClosed_range.mem_of_tendsto
      (by
        refine
          tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_finset_mem_atTop x,
          Filter.eventually_finset_mem_atTop y] with
        grind : Filter.Tendsto d Filter.atTop _)
  apply Filter.Eventually.of_forall
  intro s
  let ⟨q, e⟩ := hp <| this s
  use q.pull <| f s
  funext
  simp [e]
  rfl
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Port :=
  Fin 4
abbrev _root_.Dart :=
  V₁ × Port
variable {W β : Type}
abbrev _root_.Function.onDart (f : β → W) : Dart β → Dart W := fun d => (f d.1, d.2)
@[ext]
structure _root_.Map V where
  flip : Dart V → Dart V
  involutive : flip.Involutive
@[ext]
structure _root_.Env (α : Type) where
  self : α
  nbr : Port → α × Port
def _root_.Env.map (f : W → β) : Env W → Env β := fun e =>
  ⟨f e.self, fun xc => f.onDart (e.nbr xc)⟩
def _root_.Env.equiv : Env W ≃ W × (Port → W × Port)
    where
  toFun e := (e.self, e.nbr)
  invFun p := .mk p.1 p.2
instance [Finite W] : Finite <| Env W :=
  Finite.of_equiv.infer1 Env.equiv.symm
variable (G : Map β) (d₁) (L : β → W) (v₁ : β)
def _root_.Map.flip_flip := G.involutive d₁
def _root_.Map.env : Env W :=
  ⟨L v₁, fun i => L.onDart (G.flip (v₁, i))⟩
def _root_.Map.Adj :=
  ∃ i, (G.flip (d₁, i) |>.1) = v₁
def _root_.Map.Reach :=
  Relation.ReflTransGen G.Adj
def _root_.Map.Preconn :=
  ∀ x y, G.Reach x y
theorem _root_.Map.adj_flip : G.Adj d₁.1 (G.flip d₁ |>.1) :=
  .intro d₁.2 rfl
section
variable {x y z G}
theorem _root_.Map.Adj.reach : G.Adj x y → G.Reach x y :=
  by solve_by_elim
variable (G)
def _root_.Map.reach_flip :=
  G.adj_flip d₁ |>.reach
variable (h : G.Reach x y) {G}
attribute [simp] Map.flip_flip
attribute [simps self nbr] Map.env
theorem _root_.Map.Adj.symm : G.Adj x y → G.Adj y x := by
  rintro ⟨i, rfl⟩
  simpa using G.adj_flip G.flip.infer1
@[refl, simp]
theorem _root_.Map.Reach.refl : G.Reach d₁ d₁ :=
  Relation.ReflTransGen.refl
theorem _root_.Map.Reach.trans : G.Reach x y → G.Reach y z → G.Reach x z :=
  Relation.ReflTransGen.trans
include h
theorem _root_.Map.Reach.induct {P : FnP β} : P x → (∀ v i, P v → P (G.flip (v, i) |>.1)) → P y :=
  by
  intro base step
  induction h
  assumption
  rename_i s _
  rcases s
  grind
def _root_.Map.Reach.symm :=
  h.induct (P := fun xc => G.Reach xc x) (.refl _) fun v i =>
    G.adj_flip (v, i) |>.symm.reach.trans
theorem _root_.Map.Reach.map {H : Map W} (f : β → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d |>.1))) : H.Reach (f x) <| f y :=
  h.induct (P := fun y => H.Reach ..) (by simp) fun v i hv =>
    hv.trans <| by grind
def _root_.Map.Reach.const (f : β → W) (hc : ∀ d, f d.1 = f (G.flip d |>.1)) := h.induct (P :=
    (f x = f ·)) rfl <| by grind
end
variable (p₁ : FnP β)
def _root_.Map.induce : Map <| Subtype p₁ := by
  let : Dart (Subtype p₁) → Dart.infer1 := fun d =>
    if h : p₁ _ then (⟨G.flip (d.1, d.2) |>.1, h⟩, (G.flip (d.1, d.2)).2) else d
  exact .mk this fun ⟨⟨x, hx⟩, i⟩ => by
      simp [this]
      split <;> simp_all
theorem _root_.Map.induce_flip_of_pos d h :
    (G.induce p₁).flip d = (⟨G.flip (d.1, d.2) |>.1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp_all [Map.induce]
theorem _root_.Map.induce_flip_of_neg d :
    ¬p₁ (G.flip (d.1, d.2) |>.1) → (G.induce p₁).flip d = d := by simp_all [Map.induce]
def _root_.Map.Part :=
  ∀ i, (G.induce (L · = i)).Preconn
def _root_.Map.rename (e : β ≃ W) : Map W
    := ⟨fun d => Function.onDart e (G.flip (e.symm d.1, d.2)),
      fun ⟨x, p⟩ => by simp⟩
/-!## Disk identity and genus control in port maps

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
abbrev _root_.Map.Plane :=
  ℚ × ℚ
def _root_.Map.Plane.wedge (x y : Map.Plane) :=
  x.1 * y.2 - x.2 * y.1
def _root_.List.mapArea : List Map.Plane → ℚ
  | [] => 0
  | p :: l => List.mapArea l + p.wedge l.sum
variable (u₁ : Dart β → Map.Plane)
def _root_.Function.vertexArea v :=
  List.mapArea [u₁ (v, 0), u₁ (v, 1), u₁ (v, 2), u₁ (v, 3)]
def _root_.Function.totalArea :=
  ∑ᶠ v, u₁.vertexArea v
structure _root_.Map.Flow {A : Type} [AddCommGroup A] (G : Map β) (boundary : List _)
    (u : Dart β → A) where
  sum v : ∑ p, u (v, p) = 0
  neg d : d ∉ boundary → u (G.flip d) = -u d
def _root_.Map.Disk :=
  ∀ u, G.Flow d₁ u → u.totalArea = List.mapArea (d₁.map u)
def _root_.Map.OpenLift :=
  ∀ l,
    l.length = d₁.length →
      l.sum = 0 → ∃ u, G.Flow d₁ u ∧ d₁.map u = l ∧ u.totalArea = l.mapArea
def _root_.Map.Limited :=
  ∃ test : _ →ₗ[ℚ] Fin d₁ → ℚ, ∀ u, G.Flow [] u → test (u · |>.1) = 0 → u.totalArea = 0
section
structure _root_.Map.Panel (terminal : β → Option _) where
  preconn : G.Preconn
  each i : ∃! v, terminal v = Option.some i
  stub v : terminal v ≠ Option.none → G.flip (v, 0) = (v, 0)
  disk_of (r : Fin M₁ → β) : (∀ i, terminal (r i) = Option.some i) → G.Disk (List.ofFn fun i =>
      (r i, 0))
variable {terminal : β → Option (Fin M₁)} (h : G.Panel terminal) {G}
def _root_.Map.Panel.root i :=
  h.each i |>.exists.choose
theorem _root_.Map.Panel.terminal_root i : terminal (h.root i) = i :=
  h.each i |>.exists.choose_spec
def _root_.Map.Panel.eq_root {v i} (hv : terminal v = _) :=
  h.each i |>.unique hv <| h.terminal_root i
theorem _root_.Map.Panel.root_injective : h.root.Injective := fun i j e => Option.some.inj
    <| by simp [← h.terminal_root, e]
theorem _root_.Map.Panel.flip_root i : G.flip (h.root i, 0) = (h.root i, 0) := by
  apply h.stub
  simp [h.terminal_root]
def _root_.Map.Panel.disk :=
  h.disk_of.infer1 h.terminal_root
/-!## A local certificate of small cuts: interface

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
def _root_.Map.arcs (s : Finset W) :=
  s ×ˢ s |>.filter fun z => z.1 ≠ z.2 ∧ ∃ d, L d.1 = z.1 ∧ L (G.flip d |>.1) = z.2
theorem _root_.Map.mem_arcs s z :
    z ∈ G.arcs L s ↔
      z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧ ∃ d, L d.1 = z.1 ∧ L (G.flip d |>.1) = z.2 :=
  by grind [Map.arcs]
def _root_.Map.Sparse :=
  ∀ {I} [Finite I] (p : β → I), G.Part p → ∀ s, (G.arcs p s).card ≤ 200 * (s.card + d₁)
def _root_.Map.cross :=
  Nat.card { d // L d.1 ≠ L (G.flip d |>.1) }
structure _root_.Map.Cut {I} (G : Map β) (name key : β → I) a K where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card { v // key v = i } ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card β + K * k
structure _root_.Nat.SepScheme M a K where
  alphabet : Type
  finite : Finite alphabet
  test : Env _ → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) n :
    Function.Injective n → ∃! c : V → alphabet, ∀ v, test <| G.env (fun v => (n v, c v)) v
  cut {V : Type} [Finite V] G n (hn : n.Injective) (c : V → alphabet)
    : (∀ v, test <| G.env (fun v => (n v, c v)) v) → Map.Cut G n (key <| c ·) a K
attribute [instance] Nat.SepScheme.finite
class _root_.HasSeparator where
  scheme a :
    ∃ K e, 0 < K ∧ ∀ M, ∃ S : M.SepScheme a K, Nat.card S.alphabet ≤ (M + 2) ^ e
structure _root_.Nat.NameScheme M where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M + 2) ^ 10
  test : Env alphabet → Bool → Prop
  name : alphabet → M.Fin
  valid {V : Type} [Finite V] (G : Map V) (root : FnB V) :
    Nat.card V ≤ M →
      (∃! v, root v = Bool.true) → G.Preconn → ∃! c, ∀ v, test (G.env c v) <| root v
  sound {V : Type} [Finite V] (G : Map V) (root : FnB V) (hr : ∃! v, root v = Bool.true)
    c : (∀ v, test (G.env c v) <| root v) → G.Preconn ∧ Function.Injective (name <| c ·)
        ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : FnB V) c :
    (∀ v, test (G.env c v) <| root v) → V → ∃ w, root w = Bool.true
attribute [instance] Nat.NameScheme.finite
structure _root_.Nat.SumScheme M B where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M + B + 2) ^ 10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : FnB V) (hm : Nat.card V ≤ M)
    (hr : ∃! v, root v = Bool.true) (hg : G.Preconn) (wt : FnN V) :
    (∀ v, wt v ≤ B) → ∃! c, ∀ v, test (G.env c v) (root v) <| wt v
  sound {V : Type} [Fintype V] (G : Map V) (root : FnB V)
    (hr : ∃! v, root v = Bool.true) (wt : FnN V) c
    (hc : ∀ v, test (G.env c v) (root v) <| wt v) v : total (c v) = ∑ u, wt u
attribute [instance] Nat.SumScheme.finite
end
variable {σ α V₂ : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
section
variable (x a b)
theorem _root_.Map.wedge_zero : Map.Plane.wedge x 0 = 0 := by simp [Map.Plane.wedge]
theorem _root_.Map.zero_wedge : Map.Plane.wedge 0 x = 0 := by simp [Map.Plane.wedge]
theorem _root_.Map.wedge_self : Map.Plane.wedge x x = 0 := by grind [Map.Plane.wedge]
theorem _root_.Map.wedge_neg : x.wedge (-a) = -Map.Plane.wedge x a := by
  simp [Map.Plane.wedge]
  ring
theorem _root_.Map.neg_wedge : Map.Plane.wedge (-x) a = -x.wedge a := by
  simp [Map.Plane.wedge]
  ring
theorem _root_.Map.wedge_flip : a.wedge x = -Map.Plane.wedge x a := by
  unfold Map.Plane.wedge
  ring
theorem _root_.Map.area_nil : List.mapArea [] = 0 :=
  rfl
theorem _root_.Map.area_cons : List.mapArea (x :: a) = a.mapArea + x.wedge a.sum :=
  rfl
attribute [simp] Map.Panel.flip_root Map.mem_arcs Map.wedge_zero Map.zero_wedge Map.wedge_self
  Map.wedge_neg Map.neg_wedge Map.area_nil
theorem _root_.Map.area_singleton : List.mapArea [x] = 0 := by simp [Map.area_cons]
theorem _root_.Map.area_cons_zero : List.mapArea (0 :: a) = a.mapArea := by simp [Map.area_cons]
theorem _root_.Map.area_append :
    List.mapArea (a ++ b) = a.mapArea + b.mapArea + a.sum.wedge b.sum := by
  induction a
  simp
  rename_i ih
  simp [Map.area_cons, ih, Map.Plane.wedge]
  ring
theorem _root_.Map.area_reverse : a.reverse.mapArea = -List.mapArea a := by
  induction a
  simp
  grind [Map.area_append, Map.area_singleton, Map.area_cons, Map.wedge_flip]
theorem _root_.Map.area_map_neg : List.mapArea (a.map (-·)) = List.mapArea a := by
  induction a
  simp
  rename_i ih
  simp [Map.area_cons, ih, ← List.sum_neg]
attribute [simp] Map.area_singleton Map.area_cons_zero Map.area_reverse
@[simp]
theorem _root_.Map.area_replicate_zero : List.mapArea (List.replicate x 0) = 0 := by
  induction x with
  | zero
  | succ => simpa [List.replicate_succ]
end
variable [AddCommGroup α] {G₁ : Map σ} {b : List (Dart σ)} {u : Dart σ → α} [IsAddTorsionFree α]
  {V B : TyOn σ} (G : (i : σ) → Map (V i)) (stub : (i : σ) → B i → Dart (V i))
  (hinj : ∀ i, Function.Injective <| stub i) (hfix : ∀ i, ∀ s, (G i).flip (stub i s) = stub i s)
  (φ : Sigma B → Sigma B) (hinv : φ.Involutive)
abbrev _root_.Function.mapPair (x y : σ → ℚ) : σ → Map.Plane := fun a => (x a, y a)
theorem _root_.Map.Flow.pair {x y} : G₁.Flow b x → G₁.Flow b y → G₁.Flow b (x.mapPair y) :=
    fun hx hy => ⟨fun _ => by ext <;> simp
    [Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum], by simp_all [hx.neg, hy.neg]⟩
theorem _root_.Map.Flow.zero (h : G₁.Flow b u) d : d ∉ b → G₁.flip d = d → u d = 0 :=
    fun hd hs => neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem _root_.List.Nodup.sum_boundary_eq [Fintype σ] :
    b.Nodup →
      (∀ d ∈ b, G₁.flip d = d) →
        (∀ d ∉ b, u (G₁.flip d) = -u d) → (b.map u).sum = ∑ v, ∑ p, u (v, p) := fun hb hs hn => by
          simp [Fintype.sum_prod_type.infer1.symm, ← b.toFinset.sum_add_sum_compl,
          (by
              refine Finset.sum_involution (fun d _ => G₁.flip d) ?_ ?_ ?_
                  fun _ _ => G₁.flip_flip.infer1
              · simp_all
              · intro d hd ne eq
                exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
              · simp only [Finset.mem_compl, List.mem_toFinset]
                exact fun d hd hm => hd (by rwa [← G₁.flip_flip d, hs _ hm]) :
              ∑ d ∈ b.toFinsetᶜ, u d = 0),
          List.sum_toFinset _ hb]
theorem _root_.Map.Flow.boundary_sum [Finite σ] :
    G₁.Flow b u → b.Nodup → (∀ d ∈ b, G₁.flip d = d) → (b.map u |>.sum) = 0 := by
  exact fun h hb hs => by simp [hb.sum_boundary_eq hs h.neg, h.sum]
theorem _root_.Map.totalArea_eq [Fintype σ] (u : Dart σ → Map.Plane) :
    u.totalArea = ∑ v, u.vertexArea v :=
  finsum_eq_sum_of_fintype.infer1
abbrev _root_.Dart.embedDart i : Dart (V i) → Dart (Sigma V) :=
  Function.onDart <| Sigma.mk i
def _root_.Sigma.mapEmbedStub (s : Sigma B) :=
  Dart.embedDart s.1 <| stub s.1 s.2
def _root_.Map.joinFlip (d : Dart <| Sigma V) := by
  classical
    exact
    if h : (d.1.2, d.2) ∈ Set.range stub.infer1 then
      Sigma.mapEmbedStub stub <| φ <| .mk d.1.1 h.choose
    else Dart.embedDart d.1.1 ((G d.1.1).flip (d.1.2, d.2))
def _root_.Map.joinFlip_stub s :
    Map.joinFlip G stub φ (s.mapEmbedStub stub) = Sigma.mapEmbedStub stub (φ s) := by
  have := Set.mem_range_self (f := stub s.1) s.2
  unfold Map.joinFlip
  split
  change Sigma.mapEmbedStub stub (φ <| .mk s.1 this.choose) = _
  grind
  tauto
theorem _root_.Map.stub_cases {P : FnP _} : (∀ s, P <| Sigma.mapEmbedStub stub s) →
    (∀ i d, d ∉ Set.range (stub i) → P d.embedDart) → ∀ d, P d :=
  fun hs _ ⟨.mk i v, p⟩ => by
    by_cases hd : (v, p) ∈ Set.range (stub i)
    let ⟨s, hs'⟩ := hd
    simpa [Sigma.mapEmbedStub, hs'] using hs <| .mk i s
    grind
def _root_.Map.join : Map <| Sigma V := by
  use Map.joinFlip G stub φ
  refine Map.stub_cases stub fun _ => by rw
      [Map.joinFlip_stub G stub hinj, Map.joinFlip_stub G stub hinj, hinv] ?_
  intro i d hd
  have : _ ∉ Set.range (stub i) := fun ⟨s, e⟩ =>
    hd ⟨s, (G i).involutive.injective (Trans.trans (by solve_by_elim) e)⟩
  unfold Map.joinFlip
  erw [hd.dite_eq_right, this.dite_eq_right, Map.flip_flip]
theorem _root_.Map.join_flip_stub s :
    (Map.join G stub hinj hfix φ hinv).flip (s.mapEmbedStub stub) =
      Sigma.mapEmbedStub stub (φ s) :=
  Map.joinFlip_stub G stub hinj ..
def _root_.Map.WiringReach :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i, s⟩ |>.1) = j
theorem _root_.Map.join_preconn_iff [Nonempty.Each V] (conn : ∀ i, G i |>.Preconn) :
    (Map.join G stub hinj hfix φ hinv).Preconn ↔ ∀ i j, Map.WiringReach φ i j := by
  have hh x y : (Map.join G stub hinj hfix φ hinv).Reach x y ↔ Map.WiringReach φ x.1 y.1 := by
    constructor
    intro h
    exact
      h.induct (P := fun y => Map.WiringReach.infer3) .refl fun v p ih =>
        ih.trans
          ((Map.stub_cases stub (fun s => by
            rw [Map.join_flip_stub]
            exact .tail .refl <| .intro s.2 rfl) fun i d hd => by
            exact
            (show (Map.join G stub hinj hfix φ hinv).flip d.embedDart = _ from
                hd.dite_eq_right) ▸
              .refl :
              ∀ d, Map.WiringReach φ d.1.1 (Map.join G stub hinj hfix φ hinv |>.flip d).1.1)
            (v, p))
    have inner i x y : _
    apply conn i x y |>.map
    intro d
    by_cases hd : d ∈ Set.range (stub i)
    obtain ⟨s, rfl⟩ := hd
    simp_all
    simpa [Map.join, Map.joinFlip, hd] using
      Map.join G stub hinj hfix φ hinv |>.reach_flip d.embedDart
    let ⟨j, y⟩ := y
    refine (fun h => ?_ : Map.WiringReach φ x.1 j → _)
    induction h
    tauto
    rename_i i j _ e ih
    obtain ⟨s, rfl⟩ := e
    have := (Map.join G stub hinj hfix φ hinv).reach_flip (Sigma.mapEmbedStub stub <| .mk i s)
    rw [Map.join_flip_stub] at this
    exact (ih.infer1.trans this).trans (by solve_by_elim)
  exact
    .intro (fun h i j => hh.infer2 (h ⟨i, Classical.ofNonempty⟩
        <| .mk j Classical.ofNonempty)) fun h x y =>
      by grind
end
class _root_.HasOpenLift where
  order {V} [Finite V] (G : Map V) (conn : G.Preconn) (S : Dart V → Prop) :
    (∀ d, S d → G.flip d = d) →
      ∃ (k : ℕ) (stub : k.Fin → Dart V),
        stub.Injective ∧ (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
class _root_.SparseGenus where
  sparse {V} [Finite V] {G : Map V} {k} : G.Limited k → G.Sparse k
structure _root_.Nat.PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M + b + 2) ^ 1000
  test : Env _ → Prop
  name : alphabet → M.Fin
  valid {V} [Finite V] (G : Map V) terminal :
    Nat.card V ≤ M →
      G.Panel terminal →
        ∃! c : V → alphabet, ∀ v, test <| G.env (fun x => (terminal x, c x)) v
  sound {V} [Finite V] (G : Map V) (terminal : V → Option b.Fin)
    (hr : ∃! v, terminal v = Option.some 0) (c : V → alphabet)
    (hc : ∀ v, test <| G.env (fun x => (terminal x, c x)) v) :
    G.Panel terminal ∧ Function.Injective (name <| c ·) ∧ Nat.card V ≤ M
  rooted {V} [Finite V] (G : Map V) (terminal : V → Option _) (c : V → alphabet) :
    (∀ v, test <| G.env (fun x => (terminal x, c x)) v) →
      V → ∃ w, terminal w = Option.some 0
attribute [instance] Nat.PanelCert.finite
class _root_.HasPanelCert where
  scheme M b [NeZero b] : Nonempty <| Nat.PanelCert M b
structure _root_.Nat.Window b k where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : stub.Injective
  fixed s : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed v : terminal v ≠ Option.none → G.flip (v, 0) = (v, 0)
  sep v : terminal v ≠ Option.none → (v, 0) ∉ Set.range stub
attribute [instance] Nat.Window.finite Nat.Window.nonempty
section
variable {k}
inductive _root_.Nat.Window.Subs old : Nat.Window .. → Prop
  | refl : Subs old old
  |
  replace (newW : Nat.Window M₁ k) (emptyOld : ∀ v, old.terminal v = Option.none)
    (emptyNew : ∀ v, newW.terminal v = Option.none) (lift : old.G.OpenLift <| List.ofFn old.stub)
    (disk : newW.G.Disk <| List.ofFn newW.stub) : Subs old newW
structure _root_.Nat.Window.Admissible (W : Nat.Window M₁ k) (x : M₁.Fin → Map.Plane)
    (u : Dart W.V → Map.Plane) where
  sum v : ∑ p, u (v, p) = 0
  neg d :
    d ∉ Set.range W.stub →
      (d.2 = 0 → W.terminal d.1 = Option.none) → u (W.G.flip d) = -u d
  val v t : W.terminal v = Option.some t → u (v, 0) = x t
variable {old newW : Nat.Window M₁ k} (h : old.Subs newW)
include h
theorem _root_.Nat.Window.Subs.pull {x u} (hu : newW.Admissible x u) : ∃ u',
        old.Admissible x u' ∧
          (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ u'.totalArea = u.totalArea := by
  cases h with
  | refl => tauto
  | replace _ h₁ h₂ lift
    disk =>
    have : newW.G.Flow (List.ofFn newW.stub) u :=
      .mk hu.sum fun d hd => hu.neg d (by simp_all) (by solve_by_elim)
    rw [disk.infer1 this]
    let ⟨v, hv, he, ha⟩ :=
      lift.infer1 (by simp) <|
        this.boundary_sum (List.nodup_ofFn.mpr newW.inj) <| by simp [newW.fixed]
    refine ⟨v, ⟨hv.sum, fun d hd _ => hv.neg d (by grind), by simp_all⟩, .intro ?_ ha⟩
    simp at he
    exact congrFun he
theorem _root_.Nat.Window.Subs.exists_iff t :
    (∃ v, newW.terminal v = Option.some t) ↔ ∃ v, old.terminal v = t := by
  cases h
  rfl
  simp_all
theorem _root_.Nat.Window.Subs.unique {t}
    (ht : ∀ v w, old.terminal v = Option.some t → old.terminal w = t → v = w) :
    ∀ v w, newW.terminal v = t → newW.terminal w = t → v = w := by
  cases h
  assumption
  simp_all
end
variable {k : FnN V₂} (W : ∀ i, Nat.Window M₁ <| k i) (φ hinv)
def _root_.Function.Involutive.windowGlue :=
  Map.join _ _ (W · |>.inj) (W · |>.fixed) φ hinv
def _root_.Sigma.windowTerminals (v : Σ i, (W i).V) :=
  W v.1 |>.terminal v.2
abbrev _root_.Sigma.windowEmbedStub :=
  Sigma.mapEmbedStub (W · |>.stub)
theorem _root_.Function.Involutive.flip_other i d (hd : d ∉ Set.range (W i).stub) :
    (Function.Involutive.windowGlue W φ hinv).flip d.embedDart =
        Dart.embedDart i ((W i).G.flip d) := hd.dite_eq_right
theorem _root_.Function.Involutive.windowFlow_iff (r : M₁.Fin → Σ i, (W i).V)
    (each : ∀ t, ∃! v, Sigma.windowTerminals W v = Option.some t)
    (hr : ∀ t, Sigma.windowTerminals W (r t) = Option.some t) u x :
    (Function.Involutive.windowGlue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
        (fun t => u (r t, 0)) = x ↔
      (∀ i, (W i).Admissible x <| u ∘ Dart.embedDart (V := (W · |>.V)) i) ∧
        ∀ s, u (Sigma.windowEmbedStub W (φ s)) = -u (s.windowEmbedStub W) := by
  have not_mem i d :
    Dart.embedDart i d ∉ List.ofFn (fun t => (r t, 0)) ↔
      d.2 = 0 → (W i).terminal d.1 = Option.none
  simp
  let ⟨v, p⟩ := d
  constructor
  rintro h rfl
  cases he : W.infer1.terminal v
  rfl
  rename_i t
  exact False.elim <| h t (by rw [(each t |>.unique (by solve_by_elim) he : r t = .mk ..)]) rfl
  grind [Sigma.windowTerminals]
  constructor
  intro ⟨hu, rfl⟩
  constructor
  refine fun i => ⟨fun v => hu.sum.infer1, fun d hd hn => hinv.flip_other W φ i d hd ▸
      hu.neg.infer1 <| by grind, ?_⟩
  intro v t ht
  have : r t = .mk .. := each t |>.unique (by solve_by_elim) ht
  grind
  exact fun ⟨i, s⟩ => Map.join_flip_stub .. ▸ hu.neg.infer1
      <| not_mem.infer2 |>.mpr fun hp => by_contra fun h => (W i).sep.infer1 h (by grind)
  intro ⟨h, k1⟩
  use ⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => h.infer1 |>.val _ t (by solve_by_elim)
  refine Map.stub_cases (W · |>.stub) (by grind
      [Function.Involutive.windowGlue, Map.join_flip_stub]) fun i d hd hm => ?_
  simpa [hinv.flip_other W φ i d hd] using (h i).neg.infer1 hd (by grind)
end
variable {b}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {n₁}
theorem _root_.Fin.cycle_induction [NeZero n₁] {P : Fin n₁ → Prop} (base : P 0)
    (step : ∀ i, P i → P (i + 1)) i : P i := by
  obtain _ | n₁ := n₁
  exact i.elim0
  exact
    i.induction base <| fun j => by simpa using step j.castSucc
theorem _root_.Map.Euler.linear_potential [NeZero n₁] {X : Type} [AddCommMonoid X]
    [Module ℚ X] (z : n₁.Fin → X →ₗ[ℚ] ℚ) :
    ∃ c : Fin n₁ → X →ₗ[ℚ] ℚ, ∀ x, ∑ i, z i x = 0 → ∀ i, c (i + 1) x - c i x = z i x := by
  obtain _ | n₁ := n₁
  simp
  let : _ → _ := Fin.induction 0 fun i r => r + z i.castSucc
  refine .intro this fun x h => ?_
  have aux (i : n₁.Fin) : this (i.castSucc + 1) x - this i.castSucc x = z i.castSucc x := by simp
      [this]
  refine Fin.lastCases ?_ aux
  have : ∑ i, (this (i + 1) x - _) = _
  simpa using sub_eq_zero.mpr <| Equiv.sum_comp (Equiv.addRight 1) fun xc => this xc x
  grind [Fin.sum_univ_castSucc]
theorem _root_.Map.Euler.area_formula [NeZero n₁] (x y c : Fin n₁ → ℚ) :
    (∀ i, c (i + 1) - c i = x i) →
      ∑ i, y i = 0 → List.mapArea (List.ofFn fun i => (x i, y i)) = ∑ i, (2 * c i + x i) * y i := by
  have aux {n₁} (x y c : _ → ℚ) (hc : ∀ i : Fin n₁, c i.succ - c i.castSucc = x i.castSucc) :
    List.mapArea (List.ofFn (x.mapPair y)) + (2 * c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2 * c i + x i) * y i
  induction n₁
  simp
  rename_i ih
  have := ih (x.comp Fin.succ) (y.comp Fin.succ) (c.comp Fin.succ)
  have : _ - c 0 = x 0 := hc 0
  rw [List.ofFn_succ, Map.area_cons, List.sum_ofFn, Fin.sum_univ_succ x, Fin.sum_univ_succ y,
    Fin.sum_univ_succ fun i => _ * _]
  grind [Map.Plane.wedge, Prod.fst_sum, Prod.snd_sum]
  intro hc hy
  obtain _ | n₁ := n₁
  assumption
  simpa [hy] using aux x y c fun i => by simpa using hc i.castSucc
def _root_.Map.Euler.rot : Equiv.Perm <| Dart V₂ :=
  (Equiv.refl V₂).prodCongr (Equiv.addRight 1)
def _root_.Map.face (G : Map V₂) : Equiv.Perm <| Dart V₂ :=
  G.involutive.toPerm.trans Map.Euler.rot
structure _root_.Nat.eulerNet V b where
  g : Map V
  t : Fin b → Dart V
  inj : t.Injective
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn
section
variable (n : Nat.eulerNet V₂ M₁)
def _root_.Nat.eulerNet.boundary :=
  List.ofFn n.t
theorem _root_.Nat.eulerNet.nodup : n.boundary.Nodup :=
  List.nodup_ofFn.mpr n.inj
theorem _root_.Nat.eulerNet.fixed_of_mem d : d ∈ n.boundary → n.g.flip d = d := fun hd => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i
theorem _root_.Nat.eulerNet.other {d} : d ∉ n.boundary → n.g.flip d ∉ n.boundary :=
    fun hd he => by grind [n.g.flip_flip, n.fixed_of_mem.infer1 he]
def _root_.Nat.eulerNet.A : Submodule ℚ (Dart V₂ → ℚ)
    where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx
    hy := fun d hd => by simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := by solve_by_elim
  smul_mem' := by simp_all
def _root_.Nat.eulerNet.B : n.A →ₗ[ℚ] V₂ → ℚ
    where
  toFun x v := ∑ p, x.val (v, p)
  map_add' _
    _ := funext fun _ => by simp [Finset.sum_add_distrib]
  map_smul' _
    _ := funext fun _ => by simp [Finset.mul_sum]
theorem _root_.Nat.eulerNet.flow_iff x : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun ξ₁ => .mk ξ₁ x.property⟩
def _root_.Nat.eulerNet.C : Submodule ℚ (Dart V₂ → ℚ)
    where
  carrier := {c | ∀ d ∉ n.boundary, c (n.g.face d) = c d}
  add_mem' := by simp_all
  zero_mem' := fun _ _ => rfl
  smul_mem' := by simp_all
theorem _root_.Nat.eulerNet.cross (c : n.C) {d} (hd : d ∉ n.boundary) :
    c.val (Map.Euler.rot d) = c.val (n.g.flip d) := by
  simpa [Map.face] using c.property.infer1 <| n.other hd
def _root_.Function.netDeriv (c : Dart V₂ → ℚ) d :=
  c (Map.Euler.rot d) - c d
def _root_.Nat.eulerNet.toFlow {x : Dart V₂ → ℚ} : n.g.Flow n.boundary x → n.B.ker := fun hx =>
  ⟨.mk x hx.neg, n.flow_iff.infer1 hx⟩
variable [NeZero M₁]
def _root_.Nat.eulerNet.D : n.C →ₗ[ℚ] n.B.ker × ℚ
    where
  toFun
    c :=
    (n.toFlow
        (by
          constructor
          intro
          simp [Function.netDeriv]
          exact sub_eq_zero.mpr <| Equiv.sum_comp.infer1 fun p => c.val.infer1
          intro d hd
          have : c.val (Map.Euler.rot (n.g.flip d)) = _ := c.property d hd
          simp_all [Function.netDeriv, n.cross] : n.g.Flow n.boundary <| Function.netDeriv c.val),
      c.val (n.t 0))
  map_add' x
    y :=
    Prod.ext
      (Subtype.ext
        (Subtype.ext
          (funext fun d => by simp [Nat.eulerNet.toFlow, Function.netDeriv, add_sub_add_comm])))
      rfl
  map_smul' r
    x :=
    Prod.ext
      (Subtype.ext
        (Subtype.ext (funext fun d => by simp [Nat.eulerNet.toFlow, Function.netDeriv, mul_sub])))
      rfl
theorem _root_.Nat.eulerNet.D_injective : Function.Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have : c.val.infer1 = 0 := congrArg Prod.snd hc
  have h d := sub_eq_zero.mp <| congrArg (·.1.val.val d) hc
  have hp' v : ∀ p, c.val .. = c.val (v, 0) :=
    Fin.cycle_induction rfl fun p => h.infer1 |>.trans
  have hp d : c.val d = _ := hp'.infer2
  exact Subtype.ext <| funext fun d => by
      simp [this.symm, hp]
      exact (n.conn.infer2 |>.const fun v => c.val (v, 0)) fun d => by
        by_cases hd : d ∈ n.boundary
        rw [n.fixed_of_mem d hd]
        norm_num [← hp, ← n.cross c hd, h]
def _root_.Nat.eulerNet.single (a i : σ) : ℚ :=
  if i = a then 1 else 0
def _root_.Nat.eulerNet.endSpike : M₁.Fin → n.A := by
  refine fun i => ⟨Nat.eulerNet.single <| n.t i, fun d hd => ?_⟩
  have := n.other hd
  simp_all [Nat.eulerNet.boundary, Nat.eulerNet.single, Ne.symm]
def _root_.Nat.eulerNet.spike (d : Dart V₂) : n.A := by
  use Nat.eulerNet.single d - Nat.eulerNet.single (n.g.flip d)
  intro
  simp [Nat.eulerNet.single, n.g.involutive.eq_iff]
  grind
variable [Fintype V₂]
theorem _root_.Nat.eulerNet.totalFormula {G : Map V₂} {l} x y c :
    Function.netDeriv c = x →
      G.Flow l y → Function.totalArea (x.mapPair y) = ∑ d, (2 * c d + x d) * y d := fun hc hy => by
        rw [Map.totalArea_eq, Fintype.sum_prod_type]
        congr with v
        simpa [Function.vertexArea] using
          (Map.Euler.area_formula _ _ (fun p => c.infer1) fun p => hc.congrFun (v, p)) <| hy.sum v
def _root_.Nat.eulerNet.discrepancy (a : Dart V₂ → ℚ) (w : M₁.Fin → ℚ) : n.A →ₗ[ℚ] ℚ
    where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _
    _ := by
    simp [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := by simp [mul_left_comm, mul_sub, Finset.mul_sum]
def _root_.Nat.eulerNet.Follows (c : Dart V₂ → ℚ) :=
  ∀ i, c (n.g.face (n.t i)) = c (n.t (i + 1))
structure _root_.Nat.Runs (D : Type) M b where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : key.Injective
  priority : ∀ d e, mark d ≠ Option.none → mark e = Option.none → key d ≤ key e
abbrev _root_.Nat.runsLabel M b :=
  M.Fin × Fin M × Option (Fin b)
end
variable (r : Nat.Runs σ M₁ b) (d)
structure _root_.Nat.Runs.Check key mark (l l' : M₁.runsLabel b) where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = Option.none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = Option.none → l'.1 = l.1 ∧ l'.2.2 = l.2.2
def _root_.Nat.Runs.step :=
  if r.mark d = Option.none then r.perm d else d
def _root_.Nat.Runs.orbit :=
  Set.range (r.step^[·] d)
theorem _root_.Nat.Runs.best : ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := Finite.of_injective.infer1 r.inj
  exact Set.exists_min_image.infer2 Set.toFinite.infer1 (by solve_by_elim)
def _root_.Nat.Runs.root :=
  r.best d |>.choose
theorem _root_.Nat.Runs.mem : ∃ i, r.step^[i] d = r.root d :=
  r.best.infer1.choose_spec.1
theorem _root_.Nat.Runs.root_step : r.root (r.step d) = r.root d := by
  have opt x := (r.best x).choose_spec.2
  refine r.inj <| le_antisymm ?_ ?_
  obtain ⟨_ | i, hi⟩ := r.mem d
  have : r.key (r.root (r.step d)) ≤ r.key d
  have := Finite.of_injective.infer1 r.inj
  by_cases hd : r.mark d = Option.none
  swap
  simpa [Nat.Runs.step, hd] using by solve_by_elim
  let := r.orbit <| r.step d
  by_cases h : ∃ e ∈ this, r.mark e ≠ Option.none
  exact h.elim fun e ⟨hem, he⟩ =>
    Trans.trans (by solve_by_elim) (r.priority e d he hd)
  let ⟨e, he, h⟩ :=
    this.toFinite.injOn_iff_bijOn_of_mapsTo
        (by
          rintro _ ⟨i, rfl⟩
          use i + 1,
            Trans.trans Function.iterate_succ_apply'.infer3
              (ite_eq_left (not_not.mp fun ne => h ⟨_, .intro i rfl, ne⟩)))
        r.perm.injective.injOn |>.surjOn
      (.intro 0 rfl)
  exact opt.infer2 <| show d ∈ this from r.perm.injective (by simpa
      [Nat.Runs.step, hd] using h) ▸ he
  exact this.trans_eq (congrArg r.key hi)
  exact opt _ _ ⟨i, Function.iterate_succ_apply.infer3.symm.trans hi⟩
  exact (r.mem (r.step d)).elim fun i hi => opt _ _ ⟨i + 1,
      Function.iterate_succ_apply.infer3.trans hi⟩
theorem _root_.Nat.Runs.root_next : r.mark d = Option.none → r.root (r.perm d) = r.root d :=
    fun hd => by simpa [Nat.Runs.step, hd] using r.root_step d
theorem _root_.Nat.Runs.root_stop : r.mark d ≠ Option.none → r.root d = d := by
  let _ := r.mem d
  grind [Function.iterate_fixed, Nat.Runs.step]
theorem _root_.Nat.Runs.invariant {α : Type} (f : σ → α)
    (hf : ∀ d, r.mark d = Option.none → f (r.perm d) = f d) d : f (r.root d) = f d := by
  exact (r.mem d).elim fun i hi =>
    hi ▸ Function.iterate_invariant (by grind [Nat.Runs.step]) i d
def _root_.Nat.Runs.root_root :=
  r.invariant r.root r.root_next d
def _root_.Nat.Runs.distance :=
  Nat.find <| r.mem d
theorem _root_.Nat.Runs.bounded : r.distance d < M₁ := by
  let (i : Fin (r.distance d + 1)) := r.step^[i.val] d
  simpa using
    Nat.card_le_card_of_injective.infer1
      (r.inj.comp
        (fun i j e => by
          wlog h : i ≤ j
          grind
          have : r.distance d ≤ _
          apply Nat.find_min'
          rw [Function.iterate_add_apply, show r.step^[i.val] d = _ from e, ←
            Function.iterate_add_apply, j.isLt.le_of_lt_succ.sub_add_cancel]
          exact Nat.find_spec <| r.mem d
          omega : Function.Injective this))
def _root_.Nat.Runs.label : M₁.runsLabel b :=
  (r.key <| r.root d, .mk _ <| r.bounded d, r.mark <| r.root d)
theorem _root_.Nat.Runs.valid :
    Nat.Runs.Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold Nat.Runs.label
  constructor
  exact r.best.infer1.choose_spec.2 _ (by solve_by_elim)
  intro e
  have := r.inj e
  use Nat.find_eq_zero.infer1 |>.mpr this.symm, congrArg.infer1 this
  intro e
  simpa [Nat.Runs.step, by_contra ((e <| congrArg.infer1 ·) <| r.root_stop d ·)] using
    (by
      refine
        (Nat.find_eq_iff (r.mem d)).mpr ⟨Function.iterate_succ_apply.infer3.trans
          ((Nat.find_spec (r.mem (r.step d))).trans (r.root_step d)), ?_⟩
      rintro (_ | i) hi h
      exact e (congrArg r.key h.symm)
      exact Nat.find_min (r.mem (r.step d)) hi.lt_of_succ_lt_succ
        (Function.iterate_succ_apply.infer3.symm.trans (h.trans (r.root_step d).symm)) :
      r.distance d = r.distance (r.step d) + 1)
  grind [r.root_next]
def _root_.Nat.Runs.Ordered [NeZero b] :=
  ∀ d i, r.mark d = Option.some i → (r.label <| r.perm d).2.2 = Option.some (i + 1)
end
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable (G : Map σ)
def _root_.Port.panelCheckerMark (t : Option <| Fin b) (p : Port) :=
  if p = 0 then t else Option.none
def _root_.Port.panelCheckerKey : M₁.Fin → Option (Fin b) → Port → Fin (8 * M₁) :=
    fun n t p => ⟨4 * n.val + p.val + if p.panelCheckerMark t = Option.none then 4
    * M₁ else 0, by split <;> omega⟩
def _root_.Map.runs (t : σ → Option b.Fin) (name : σ → M₁.Fin) :
    name.Injective → Nat.Runs (Dart σ) (8 * M₁) b := fun hi =>
  .mk G.face (fun d => d.2.panelCheckerMark (t d.1)) (fun d =>
    d.2.panelCheckerKey (name d.1) (t d.1))
    (by
    rintro ⟨⟩ ⟨⟩
    grind [Port.panelCheckerKey]) fun d e hd he => by
      simp [Port.panelCheckerKey, hd, he]
      omega
def _root_.Map.CountEq (r : Nat.Runs _ (8 * M₁) b) :=
  Nat.card { d // r.root d = d } + Nat.card σ =
    Nat.card { d // r.mark d ≠ Option.none ∨ r.key d < r.key (G.flip d) } + 1
def _root_.Function.panelCheckerCount (P : FnP Port) :=
  Nat.card <| Subtype P
abbrev _root_.Nat.Tags M b :=
  Port → Nat.runsLabel (8 * M) b
abbrev _root_.Nat.panelCheckerData M b :=
  Option b.Fin × M.Fin × Nat.Tags M b
def _root_.PanelChecker.code (d : Dart <| Nat.panelCheckerData M₁ b) :=
  d.2.panelCheckerKey d.1.2.1 d.1.1
variable (e : Env <| Nat.panelCheckerData M₁ b)
def _root_.Env.nextLabel p :=
  (e.nbr p).1.2.2 ((e.nbr p).2 + 1)
def _root_.PanelChecker.Generate :=
  ∀ p,
    (Nat.Runs.Check (PanelChecker.code (e.self, p))) (p.panelCheckerMark e.self.1)
        (e.self.2.2 p) <|
      e.nextLabel p
def _root_.PanelChecker.left :=
  (Function.panelCheckerCount fun p =>
      (e.self.2.2 p |>.1) = PanelChecker.code (e.self, p)) +
    1
def _root_.PanelChecker.right :=
  Function.panelCheckerCount fun p =>
    p.panelCheckerMark e.self.1 ≠ Option.none ∨
      PanelChecker.code (e.self, p) < PanelChecker.code (e.nbr p)
def _root_.PanelChecker.Verify [NeZero b] :=
  (e.self.1 ≠ Option.none → PanelChecker.code (e.nbr 0) = PanelChecker.code (e.self, 0)) ∧
    ∀ p i,
        p.panelCheckerMark e.self.1 = Option.some i →
          (Env.nextLabel e p).2.2 = Option.some (i + 1)
section
variable (t : σ → Option b.Fin) (name : σ → M₁.Fin) (hi : name.Injective)
def _root_.Map.panelCheckerView : (σ → M₁.Tags b) → σ → Env (M₁.panelCheckerData b) := fun c =>
  G.env fun x => (t x, (name x, c x))
include hi
theorem _root_.Map.generate_iff c :
    (∀ v, PanelChecker.Generate <| ((Map.panelCheckerView G t name) c) v) ↔
      c = fun v p => Map.runs G t name hi |>.label (v, p) := by
  constructor
  intro
  let r := Map.runs G t name hi
  let := c.uncurry
  have h : ∀ d, Nat.Runs.Check (r.key d) (r.mark d) (this d) (this (r.perm d)) := by tauto
  refine Function.uncurry_injective (?_ : this = r.label)
  have key_le d : (this d |>.1) ≤ r.key ..
  simpa [← r.invariant (this · |>.1) (fun x e => h.infer1.carry e) d] using h.infer1 |>.le
  funext d
  induction d using (measure fun d => this d |>.2.1.val).wf.induction
  rename_i d ih
  by_cases e : (this d |>.1) = r.key d
  have := le_antisymm (by solve_by_elim) <| r.valid d |>.le.trans_eq e.symm
  let _ := h d |>.here e
  let _ := r.valid d |>.here
  grind [Prod.ext]
  let ⟨m, k⟩ := h d |>.there e
  have eq := ih (r.perm d) <| by change _ < this.infer1.2.1.val; grind
  have := h d |>.carry m
  have b := r.valid d |>.carry m
  rw [eq] at this
  exact
    Prod.ext (by omega)
      (Prod.ext (Fin.ext (by rw [k, (r.valid d).there (by omega) |>.2, eq]))
        (this.2.symm.trans b.2))
  rintro rfl v p
  exact Map.runs G t name hi |>.valid (v, p)
end
variable (N : M₁.NameScheme) (S : M₁.SumScheme 5) [NeZero b] [Fintype σ] (G₁ : Map σ)
  (t : σ → Option b.Fin) (hr : ∃! v, t v = Option.some 0)
abbrev _root_.Nat.NameScheme.panelCheckerAlphabet b :=
  N.alphabet × M₁.Tags b × S.alphabet × S.alphabet
def _root_.Option.panelCheckerRoot (t : Option b.Fin) :=
  Decidable.decide <| t = Option.some 0
def _root_.Nat.NameScheme.panelCheckerProject
    (e : Env <| Option (Fin b) × Nat.NameScheme.panelCheckerAlphabet N S b) :
    Env (M₁.panelCheckerData b) :=
  e.map fun x => (x.1, (N.name x.2.1, x.2.2.1))
structure _root_.Nat.NameScheme.Fill
    (e : Env <| Option (Fin b) × Nat.NameScheme.panelCheckerAlphabet N S b) where
  «names» : N.test (e.map fun x => x.2.1) e.self.1.panelCheckerRoot
  tags : PanelChecker.Generate (N.panelCheckerProject S e)
  lhs :
    S.test (e.map fun x => x.2.2.2.1) e.self.1.panelCheckerRoot
      (PanelChecker.left (N.panelCheckerProject S e))
  rhs :
    S.test (e.map fun x => x.2.2.2.2) e.self.1.panelCheckerRoot
      (PanelChecker.right (N.panelCheckerProject S e))
def _root_.Nat.NameScheme.panelCheckerAccept
    (e : Env <| Option (Fin b) × Nat.NameScheme.panelCheckerAlphabet N S b) :=
  PanelChecker.Verify (N.panelCheckerProject S e) ∧
    S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1
def _root_.PanelChecker.loc (c : σ → N.panelCheckerAlphabet S b) v :=
  G₁.env (fun x => (t x, c x)) v
include hr
theorem _root_.Nat.NameScheme.fill_sound c
    (hc : ∀ v, Nat.NameScheme.Fill N S <| PanelChecker.loc N S G₁ t c v) :
    (G₁.Panel t ↔ ∀ v, N.panelCheckerAccept S ((PanelChecker.loc N S G₁ t) c v)) ∧
      (Function.Injective fun v => N.name (c v |>.1)) ∧ Nat.card σ ≤ M₁ := by
  have hu : ∃! v, (Option.panelCheckerRoot ∘ t) v = Bool.true := by simpa [Option.panelCheckerRoot]
  let ⟨conn, hi, hm⟩ := N.sound G₁ _ hu _ (hc · |>.names)
  refine ⟨?_, hi, hm⟩
  let := fun v => N.name (c v |>.1)
  let r := Map.runs G₁ t this hi
  let q := Map.panelCheckerView G₁ t this
  have check c (hc : ∀ v, PanelChecker.Generate <| q c v) :
    G₁.Panel t ↔
      (∀ v, PanelChecker.Verify <| q c v) ∧
        ∑ v, PanelChecker.left (q c v) = ∑ v, PanelChecker.right (q c v) + 1
  have auxLemma (P : Dart σ → Prop) :
    (∑ v, Function.panelCheckerCount fun p => P (v, p)) = Nat.card (Subtype P)
  simp only [Function.panelCheckerCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_prod_type]
  obtain rfl := G₁.generate_iff t this hi _ hc
  let := G₁.CountEq r ∧ r.Ordered
  rw [(by
      have aux (each : ∀ i, ∃! v, t v = Option.some i)
        (stub : ∀ v, t v ≠ Option.none → G₁.flip (v, 0) = (v, 0)) (f : b.Fin → σ)
        (hf : ∀ i, t (f i) = Option.some i) : G₁.Disk (List.ofFn ..) ↔ this
      let n :=
        ((.mk G₁ (fun i => (f i, 0)) (fun e => by grind) (fun i => stub _ <| by grind) conn) :
          Nat.eulerNet ..)
      have mark : ∀ d i, r.mark d = Option.some i ↔ d = n.t i
      rintro ⟨v, p⟩ i
      simp [r, Map.runs, Port.panelCheckerMark]
      have := each i |>.unique (y₂ := v) (by solve_by_elim)
      grind
      change n.g.Disk n.boundary ↔ n.g.CountEq r ∧ r.Ordered
      unfold Map.CountEq
      have restrict (S : Submodule ℚ <| Dart σ → ℚ) P
        (h : Function.Bijective fun c : S => fun d : Subtype P => c.val d.val) :
        Module.finrank ℚ S = Nat.card (Subtype P)
      simp [LinearEquiv.ofBijective
              (⟨.mk _ fun _ _ => rfl, fun _ _ => rfl⟩ : S →ₗ[ℚ] Subtype P → ℚ) h |>.finrank_eq]
      have inB d : d ∈ n.boundary ↔ r.mark d ≠ Option.none
      simp only [Nat.eulerNet.boundary, List.mem_ofFn, Option.ne_none_iff_exists', mark, eq_comm]
      have mem c : c ∈ n.C ↔ ∀ d, c (r.root d) = c d
      refine ⟨fun hc => r.invariant _ fun d hd => hc d <| by grind, fun hc d hd => ?_⟩
      erw [hc.infer1.symm, r.root_next d <| by simp_all, hc]
      have auxLemma P (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ r.key d < r.key (n.g.flip d)) :
        Module.finrank ℚ n.A = Nat.card (Subtype P)
      rw [restrict.infer1]
      constructor
      intro x y e
      have h d hd := e.congrFun <| .mk d hd
      ext d
      by_cases hd : d ∈ n.boundary
      grind
      rcases lt_trichotomy _ (r.key _) with hlt | he | hgt
      exact h d ((hp d).mpr (.inr hlt))
      have (z : n.A) := neg_eq_self.mp <| by rw [← z.property _ hd, ← r.inj he]
      grind
      rw [neg_inj.symm, ← x.property d hd, ← y.property d hd]
      simp_all
      intro f
      let x d := if h : _ then f ⟨d, h⟩ else if h : P <| n.g.flip d then -f ⟨_, h⟩ else 0
      refine .intro ⟨x, ?_⟩ ?_
      intro d hd
      simp [x]
      have : P d → ¬P (n.g.flip d)
      simp [hp, n.other hd]
      grind
      grind
      grind
      have sums (d : Dart σ) v : ∑ p, Nat.eulerNet.single d (v, p) = Nat.eulerNet.single d.1 v
      by_cases h : v = d.1 <;> simp [Nat.eulerNet.single, h, Prod.ext_iff]
      have bend i : n.B (n.endSpike i) = Nat.eulerNet.single (n.t i |>.1) := funext sums.infer1
      have rng v : ∃ z, n.B z = Nat.eulerNet.single v
      apply n.conn (n.t 0).1 v |>.induct
        ⟨_, bend 0⟩
      refine fun w p ⟨z, hz⟩ => ⟨z - n.spike (w, p), ?_⟩
      simpa [hz] using funext fun _ => by simp [Nat.eulerNet.B, Nat.eulerNet.spike, sums]
      choose u hu using rng
      have bs {y : _ → ℚ} : n.g.Flow n.boundary y → ∑ i, y (n.t i) = 0
      intro hy
      simpa [Nat.eulerNet.boundary, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem
      have disk : n.g.Disk n.boundary ↔ Function.Surjective n.D ∧ ∀ c : n.C, n.Follows c.val
      constructor
      intro h
      have g p : ∃ c, n.D c = p ∧ n.Follows c.val
      let := p.1.val.val
      have hx := n.flow_iff.infer1.mpr p.1.property
      obtain ⟨c, hc⟩ : ∃ c, Function.netDeriv c = this
      let ⟨p, hp⟩ := Map.Euler.linear_potential (LinearMap.proj : Port → _)
      use fun d => p d.2 <| this ∘ Prod.mk d.1, funext fun d => hp _ hx.sum.infer1 _
      let ⟨q, hq⟩ := Map.Euler.linear_potential (LinearMap.proj : b.Fin → _)
      let z i := q i (this ∘ n.t)
      have hz i : z (i + 1) - z i = this (n.t i) := by tauto
      let a d := 2 * c d + this d
      let w i := 2 * z i + this (n.t i)
      let s v := n.discrepancy a w (u v)
      have k y z (e : n.B y = n.B z) : n.discrepancy a w y = n.discrepancy a w z
      rw [sub_eq_zero.symm, map_sub.infer3.symm]
      have := (n.flow_iff (y - z)).mpr (by simp [e])
      exact
        sub_eq_zero.mpr <|
          Nat.eulerNet.totalFormula _ _ _ hc this |>.symm.trans <|
            Trans.trans (h _ (hx.pair this))
              (by
                simpa only [Nat.eulerNet.boundary, List.map_ofFn, Function.comp_def] using
                  Map.Euler.area_formula _ _ _ hz <| by solve_by_elim)
      let c' d := c d - s d.1 / 2 + p.2 - z 0
      have : c' ∈ n.C := fun d hnot => by
        have :=
          k (n.spike d) (u d.1 - u (n.g.flip d |>.1)) <|
            by
            simpa [hu] using funext fun _ => by simp [Nat.eulerNet.B, Nat.eulerNet.spike, sums]
        have eq j : n.t j = n.g.flip d ↔ n.t j = d := by rw [n.g.involutive.eq_iff.symm, n.fixed]
        simp at this
        conv_lhs at this =>
          simp [Nat.eulerNet.discrepancy, Nat.eulerNet.spike, Nat.eulerNet.single, eq, mul_sub]
        simp [Map.face]
        have hh := hc.congrFun (n.g.flip d)
        unfold Function.netDeriv at hh
        linear_combination (norm := ring!) hh - this / 2 + hx.neg d hnot / 2
      have traceVal i : c' (n.t i) = z i + p.2 - z 0
      have := k _ (u (n.t i).1) <| by rw [bend, hu]
      conv_lhs at this =>
        simp [Nat.eulerNet.discrepancy, Nat.eulerNet.endSpike, Nat.eulerNet.single, n.inj.eq_iff]
      grind
      have gradient d : c' (Map.Euler.rot d) - c' d = _
      simpa [c', Map.Euler.rot, Function.netDeriv] using hc.congrFun d
      refine ⟨.mk c' this, Prod.ext (Subtype.ext (Subtype.ext (funext gradient)))
          (by simpa using! traceVal 0), ?_⟩
      intro i
      simp [Map.face, n.fixed]
      linear_combination gradient.infer1 + traceVal i - traceVal.infer1 - hz i
      refine ⟨fun p => .intro _ <| g p |>.choose_spec.1, fun c => ?_⟩
      let ⟨c', hc', hf⟩ := g <| n.D c
      rwa [← n.D_injective hc']
      rintro ⟨hs, hf⟩ u hu
      let ⟨c, hc⟩ :=
        hs
          (n.toFlow
              ((.mk (fun v => by
                rw [Prod.fst_sum.symm, hu.sum]
                rfl) fun d hd => congrArg Prod.fst <| hu.neg d hd) :
                n.g.Flow n.boundary (u · |>.1)),
            0)
      have : c.val.netDeriv = (u · |>.1) := congrArg (·.1.val.val) hc
      let y := (u · |>.2)
      have hy : n.g.Flow n.boundary y :=
        ⟨fun _ => by
          rw [Prod.snd_sum.symm, hu.sum]
          rfl, fun d hd => congrArg Prod.snd <| hu.neg d hd⟩
      rw [show u = c.val.netDeriv.mapPair y by rw [this]]
      let z i := c.val <| n.t i
      have hz i : z (i + 1) - z i = c.val.netDeriv (n.t i)
      simp [z, ← hf c i, Map.face, n.fixed, Function.netDeriv]
      simp [Nat.eulerNet.totalFormula _ _ _ rfl hy, Nat.eulerNet.boundary]
      erw [Map.Euler.area_formula _ _ _ hz <| by solve_by_elim]
      let f d := (2 * c.val d + c.val.netDeriv d) * y d
      have hn d hd : f (n.g.flip d) = -f d
      have h : c.val (Map.Euler.rot (n.g.flip d)) = c.val d := c.property d hd
      simp only [f, hy.neg d hd, Function.netDeriv, h, n.cross c hd]
      ring
      have hs := n.nodup.sum_boundary_eq n.fixed_of_mem hn
      grind [Fintype.sum_prod_type, Nat.eulerNet.boundary, List.sum_ofFn]
      rw [disk]
      have eq :
        Module.finrank ℚ n.C + Nat.card σ = Module.finrank ℚ n.A + 1 ↔ Function.Surjective n.D
      symm
      letI : AddCommGroup n.B.ker := inferInstance
      have : _ ↔ Module.finrank ℚ n.C = Module.finrank ℚ (n.B.ker × ℚ)
      use (fun ξ₁ => LinearEquiv.ofBijective n.D ⟨n.D_injective, ξ₁⟩ |>.finrank_eq), fun h =>
        LinearMap.injective_iff_surjective_of_finrank_eq_finrank h n.D_injective
      rw [this, Module.finrank_prod, Module.finrank_self, n.B.finrank_range_add_finrank_ker.symm,
        LinearMap.range_eq_top.mpr <| fun f => ⟨∑ v, f v • u v, funext fun _ => by simp
            [hu, Nat.eulerNet.single]⟩,
        finrank_top, Module.finrank_pi, Nat.card_eq_fintype_card]
      omega
      rw [eq.symm,
        (restrict _ _ ⟨fun c c' e => by
          ext d
          exact mem _ c.property d ▸ mem _ c'.property d ▸ e.congrFun ⟨_, r.root_root.infer1⟩, fun
              f => by
          let c d := f ⟨_, r.root_root d⟩
          use ⟨c, by grind⟩, by grind⟩ : Module.finrank .. = Nat.card { d // r.root d = d }),
        (by
          constructor
          intro h d i hi
          obtain rfl := mark.infer2 hi
          erw [mark]
          let c d : ℚ := if r.root d = n.t (i + 1) then 1 else 0
          simpa [c, r.root_stop _ (inB (n.t (i + 1)) (by grind))] using!
            h ⟨c, by simp [mem, c, r.root_root]⟩ i
          intro h c i
          have e := h (n.t i) i (mark.infer2.mpr rfl)
          have E := (mark _ (i + 1)).mp e
          exact (mem _ c.property (r.perm (n.t i))).symm.trans (congrArg c.val E)
            : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered),
        auxLemma.infer1]
      grind
      constructor
      exact fun h => .intro h.stub <| aux h.each h.stub _ h.terminal_root h.disk
      rintro ⟨stub, num, ord⟩
      have allMarks i : ∃! d, r.mark d = Option.some i
      let w i d := if r.mark d = Option.some i then 1 else 0
      have hs j : (∃! d, r.mark d = Option.some j) ↔ ∑ d, w j d = 1
      simp [w, Finset.card_eq_one_iff_existsUnique]
      apply i.cycle_induction
      simpa [ExistsUnique, r, Map.runs, Port.panelCheckerMark]
      intro j hj
      let g d := w (j + 1) <| r.root d
      have he d : w (j + 1) d + g (r.perm d) = w j d + g d
      cases e : r.mark d
      simp [g, w, e, r.root_next]
      have : r.mark _ = _ := ord d _ e
      simp [g, w, e, r.root_stop, this, add_comm]
      rw [hs] at hj ⊢
      simpa [Finset.sum_add_distrib, r.perm.sum_comp, hj] using
        rfl.sum_congr (s₁ := Finset.univ) fun d _ => he d
      have := by simpa [ExistsUnique, r, Map.runs, Port.panelCheckerMark] using allMarks
      use conn, this, stub, fun f hf => aux this stub f hf |>.mpr (by solve_by_elim) :
      G₁.Panel t ↔ (∀ v, t v ≠ none → G₁.flip .. = (v, 0)) ∧ this),
    (by
      constructor
      exact fun h => ⟨fun v hv => r.inj <| h v |>.1 hv, fun d => h d.1 |>.2 d.2⟩
      exact fun ⟨hs, ho⟩ v => ⟨(congrArg r.key <| hs v ·), by solve_by_elim⟩ :
      (∀ v, PanelChecker.Verify _) ↔ (∀ v, t v ≠ none → G₁.flip _ = (v, 0)) ∧ r.Ordered),
    (by
      rw [Map.CountEq, auxLemma.infer1.symm, auxLemma.infer1.symm]
      simp [← show ∀ d, (r.label d |>.1) = r.key d ↔ r.root d = d from fun _ => r.inj.eq_iff,
        PanelChecker.left, Finset.sum_add_distrib]
      rfl : ∑ v, PanelChecker.left _ = ∑ v, PanelChecker.right _ + 1 ↔ Map.CountEq G₁ r)]
  tauto
  rw [check _ (hc · |>.tags)]
  change _ ↔ ∀ v, _ ∧ S.total (c v).2.2.1 = S.total c.infer1.2.2.2 + 1
  have : Nonempty σ := .intro hr.exists.choose
  simp [S.sound G₁ _ hu _ (fun v => (c v).2.2.1) (hc · |>.lhs),
    S.sound G₁ _ hu _ (fun v => (c v).2.2.2) (hc · |>.rhs), forall_and]
  rfl
def _root_.PanelChecker.cert : M₁.PanelCert b
    where
  alphabet := Nat.NameScheme.panelCheckerAlphabet ..
  finite := inferInstance
  card := by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin,
      show Nat.card (Option b.Fin) = b + 1 by simp]
    let u := M₁ + b + 2
    have : 8 * u ≤ u ^ 4 := by grind
    have hM : 8 * M₁ ≤ u ^ 4 := by omega
    have := S.card.trans <| Nat.pow_le_pow_left (show M₁ + 5 + 2 ≤ u ^ 4 by omega) _
    apply
      (Nat.mul_le_mul (N.card.trans (Nat.pow_le_pow_left (show M₁ + 2 ≤ u by omega) _))
          (Nat.mul_le_mul
            (Nat.pow_le_pow_left
              (Nat.mul_le_mul hM
                (Nat.mul_le_mul hM
                  (by
                    simp
                    omega : b + 1 ≤ u ^ 1)))
              4)
            (Nat.mul_le_mul this this))).trans
    simpa only [pow_add.infer3.symm, pow_mul.infer3.symm] using
      Nat.pow_le_pow_right (by omega) (of_decide_eq_true rfl)
  name x := N.name x.1
  test e := N.Fill S e ∧ N.panelCheckerAccept S e
  valid := @fun V _ G t hm h => by
    let ⟨c, hc, u⟩ :=
      (by
        have auxLemma P : Function.panelCheckerCount P ≤ 4 := by
          simpa [Function.panelCheckerCount] using
          Nat.card_le_card_of_injective.infer1 <| Subtype.val_injective (p := P)
        have := h.each 0
        have hu : ∃! v, (Option.panelCheckerRoot ∘ t) v = Bool.true := by simpa
            [Option.panelCheckerRoot]
        let ⟨n, hn, un⟩ := N.valid G _ hm hu h.preconn
        let := N.name ∘ n
        obtain ⟨p, hp, up⟩ : ∃! c, ∀ v, PanelChecker.Generate <| G.panelCheckerView t this c v
        simp [Map.generate_iff G t this (N.sound G _ hu n hn).2.1]
        let := G.panelCheckerView t this p
        let ⟨a, ha, ua⟩ :=
          S.valid G _ hm hu h.preconn (PanelChecker.left ∘ this) fun _ =>
            Nat.succ_le_succ auxLemma.infer1
        let ⟨b', hb, ub⟩ :=
          S.valid G _ hm hu h.preconn (PanelChecker.right ∘ this) fun _ => by tauto
        use fun v => (n v, (p v, a v, b' v)), fun v => ⟨hn v, hp v, ha v, hb v⟩
        intro c hc
        obtain rfl := un _ (hc · |>.names)
        obtain rfl := up _ (hc · |>.tags)
        obtain rfl := ua _ (hc · |>.lhs)
        obtain rfl := ub _ (hc · |>.rhs)
        rfl : ∃! c, ∀ v, Nat.NameScheme.Fill N S <| PanelChecker.loc N S G t c v)
    use c, fun v => ⟨hc v, N.fill_sound S G t (h.each 0) c hc |>.1 h v⟩, fun q hq =>
      u q (hq · |>.1)
  sound := @fun V _ G t hr c hc => by
    let ⟨h, k⟩ := N.fill_sound S G t hr c (hc · |>.1)
    exact ⟨h.mpr (hc · |>.2), k⟩
  rooted := @fun V _ G t c hc v => by
    simpa [Option.panelCheckerRoot] using
      N.rooted G (Option.panelCheckerRoot ∘ t) _ (fun w => hc w |>.1.names) v
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Codec.port : Codec Port :=
  Nat.codecFin 4
def _root_.Codec.env (c : Codec α) :=
  (c.prod (Function.Each.codecPi (c.prod Codec.port))).equiv Env.equiv
@[simp]
theorem _root_.Codec.len_port : Codec.port.len = 2 := by
  change Nat.card Fin.infer1 = _
  norm_num
variable {c : Codec α} {k} {S : Signals σ} {z} (h : c.env.Easy M₁ S k z)
theorem _root_.Codec.fast_port : Codec.port.Fast M₁ 3 := by
  simpa using LE.le.fast_short (c := Codec.port)
theorem _root_.Codec.easy_env_iff :
    c.env.Easy M₁ S k z ↔
      c.Easy M₁ S k (z · |>.self) ∧
        ∀ i, c.prod Codec.port |>.Easy M₁ S k fun x => z x |>.nbr i :=
  Codec.easy_prod_iff.trans (and_congr_right fun _ => Codec.easy_pi_iff)
include h
theorem _root_.Codec.Easy.self : c.Easy M₁ S k (z · |>.self) :=
  Codec.easy_env_iff.mp h
def _root_.Codec.Easy.nbr i :=
  Codec.easy_env_iff.mp h |>.2 i
variable (s₂ : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames :=
  2 ^ s₂.B (10 ^ 20)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink :=
  s₂.B (2 * OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize :=
  s₂.B <| 10 ^ 950
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget :=
  s₂.B <| 10 ^ 100
abbrev _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoWidth :=
  s₂.B 1000
structure _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme extends
    s₂.mesoNames.SepScheme s₂.mesoShrink s₂.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s₂.mesoWidth s₂.mesoBudget
  key_easy : s₂.mesoNames.codecFin.Easy s₂.mesoWidth codec.src s₂.mesoBudget key
  test_easy : s₂.mesoWidth.Test (s₂.mesoNames.codecFin.prod codec).env.src s₂.mesoBudget test
class _root_.HasMeso where
  scheme s : Nonempty <| OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.MesoScheme s
end
variable {I : Type}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ
attribute [instance] LocalRule.finite
structure _root_.LocalRule.Small (r : _root_.LocalRule) w where
  card : Nat.card r.state ≤ 2 ^ w
  fst s p : (r.msg s p).1 < 2 ^ w
  snd s p : (r.msg s p).2 < 2 ^ w
  wt s : |r.wt s| ≤ 1
theorem _root_.LocalRule.Small.mono {r : LocalRule} {w w'} :
    r.Small w → w ≤ w' → r.Small w' := fun h hw =>
  let := hw.pow_le_pow_right Nat.zero_lt_two
  ⟨h.card.trans this, fun s p => Trans.trans (h.fst ..) this, fun s p =>
    Trans.trans (h.snd ..) this, h.wt⟩
variable (G : Map σ) (r₁ leg) (x : I → ℕ × ℕ) {w}
def _root_.Function.messages (r : σ → LocalRule) (s : ∀ v, r v |>.state) (d : Dart σ) :=
  r d.1 |>.msg s.infer1 d.2
theorem _root_.LocalRule.card_states [Finite σ] {r : σ → LocalRule} (hr : ∀ v, r v |>.Small w) :
    Nat.card (∀ v, r v |>.state) ≤ 2 ^ (w * Nat.card σ) := by
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card, Finset.card_univ.symm,
    Finset.prod_const.infer1.symm]
  exact Finset.prod_le_prod fun v _ => hr.infer1.card
variable [Fintype σ]
theorem _root_.LocalRule.abs_prod_wt {r : σ → LocalRule} (hr : ∀ v, r v |>.Small w)
    (s : ∀ v, _) : |∏ v, (r v).wt (s v)| ≤ 1 := by
  simp_all [Finset.abs_prod, Finset.prod_le_one₀.infer1 fun v _ => hr.infer1.wt.infer1]
structure _root_.Map.Matched (m : Dart σ → ℕ × ℕ) where
  flip d : d ∉ Set.range leg → m (G.flip d) = (m d).swap
  leg i : m (leg i) = x i
def _root_.Map.partition :=
  ∑ᶠ s, if G.Matched leg x <| Function.messages r₁ s then ∏ᶠ v, (r₁ v).wt s.infer1 else 0
theorem _root_.Map.partition_eq [Fintype (∀ v, r₁ v |>.state)] :
    G.partition r₁ leg x =
      ∑ s, if G.Matched leg x (r₁.messages s) then ∏ v, (r₁ v).wt (s v) else 0 :=
  by simp [Map.partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
/-!## Patch rule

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
structure _root_.Nat.Piece s where
  V : Type
  [finite : Finite V]
  size : Nat.card V ≤ 3 * s
  G : Map V
  rule : V → LocalRule
  leg : s.Fin → Dart V
  inj : leg.Injective
  fixed i : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk <| List.ofFn leg
  e : ℤ
attribute [instance] Nat.Piece.finite
def _root_.Nat.Piece.eval : Nat.Piece M₁ → FnZ (M₁.Fin → ℕ × ℕ) := fun t =>
  t.G.partition t.rule t.leg
structure _root_.Nat.Piece.Bounds (t : Nat.Piece M₁) (K M L H w : ℕ) where
  lower : -L * w ≤ t.e
  upper : t.e ≤ (H + M) * w
  wide v : (t.rule v).Small (1000 * (K + 1) * w)
  narrow : (-L + M) * w < t.e → t.e < H * w → ∀ v, (t.rule v).Small (1000 * w)
def _root_.Nat.CanExpand L H w :=
  ∀ {V} [Finite V],
    Nat.card V ≤ r₁ →
      ∀ (G : Map V) r,
        (∀ v, r v |>.Small w) →
          ∀ {s},
            0 < s →
              ∀ M,
                M.Injective →
                  (∀ i, G.flip (M i) = M i) →
                    ∃ (c : ℕ) (t : c.Fin → Nat.Piece s),
                      c ≤ 2 ^ (2 * w) ∧
                        ∀ i, t i |>.Bounds r₁ leg L H w ∧
                          ∀ x, G.partition r M x = ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x
def _root_.Diagonal.PatchRule :=
  ∀ K,
    ∃ M,
      0 < M ∧
        ∀ L H,
            2 * M < L → 2 * M < H → ∀ᶠ w in Filter.atTop, Nat.CanExpand K M L H w
end
section
open Finset
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Map.Led (G : Map α) (n p : α → I) where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
variable [DecidableEq I] [Fintype α] (G₁ : Map α) (p₁ : α → I)
def _root_.Separator.vol (p : α → I) i :=
  ∑ v, if p v = i then 1 else 0
def _root_.Map.separatorWt i j :=
  ∑ d, if p₁ d.1 = i ∧ i ≠ j ∧ p₁ (G₁.flip d |>.1) = j then 1 else 0
theorem _root_.Separator.wt_symm i j : G₁.separatorWt p₁ i j = Map.separatorWt G₁ p₁ j i :=
    G₁.involutive.toPerm.sum_equiv _ _ fun d => by
  change _ = if p₁ (G₁.flip d |>.1) = j ∧ _ ∧ p₁ (G₁.flip G₁.flip.infer1 |>.1) = i then _ else _
  grind [G₁.flip_flip]
variable [Fintype I]
def _root_.Map.separatorDegree i :=
  ∑ j, Map.separatorWt G₁ p₁ i j
def _root_.Map.separatorLoad Q i :=
  Q * Map.separatorDegree G₁ p₁ i + Separator.vol p₁ i
structure _root_.Map.Step G (p : α → I) Q (f : I → I) where
  idem : ∀ i, f (f i) = f i
  heavy :
    ∀ i, f i ≠ i → G.separatorLoad p Q i < 1024 * Q * Map.separatorWt G p i (f i)
  light :
    ∀ i j, f i = i → f j = j → 1024 * Q * G.separatorWt p i j ≤ G.separatorLoad p Q i
theorem _root_.Map.hist i P [DecidablePred P] :
    (∑ j, if P j then (Map.separatorWt G₁ p₁ i) j else 0) =
      ∑ v,
        if p₁ v = i then
          ∑ t, if i ≠ p₁ (G₁.flip (v, t) |>.1) ∧ P (p₁ (G₁.flip (v, t) |>.1)) then 1 else 0
        else 0 := by
  simp only [Map.separatorWt, Fintype.sum_prod_type]
  rw [sum_filter.infer3.symm]
  norm_num [sum_comm, @and_comm <| i ≠ _, ite_and]
def _root_.Nat.separatorLayer m (a : FnN I) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ m.range, (univ.filter (t < a ·)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply rfl.sum_congr
  intros
  rw [card_filter.infer3.symm,
    show m.range.filter _ = range.infer1 by ext; simp; exact and_iff_right_of_imp (by grind),
    card_range]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Separator.triangular [Nonempty α] {r} (h : WellFounded r) (Φ : (σ → α) → σ → α) :
    (∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) → ∃! f, ∀ i, f i = Φ f i :=
  fun tri => by
    let : ∀ i, (∀ j, _ → α) → α := fun i g =>
      Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
    let f := h.fix this
    have := fun i => Trans.trans (h.fix_eq this i) (tri.infer3 fun j hj => dite_eq_left hj)
    use f, this, fun g hg =>
      funext fun i =>
        h.induction i fun j ih => Trans.trans (by solve_by_elim) (Trans.trans (tri j g f ih)
            (this j))
abbrev _root_.Nat.parentLabel M :=
  Fin M × Port
variable {G root V₁} {p : V₁ → Nat.parentLabel M₁} (G₁ : Map V₁) (c₁ : Nat.parentLabel M₁)
def _root_.Nat.parentLabel.parentDepth :=
  c₁.1.val
def _root_.Bool.parentTest (e : Env <| Nat.parentLabel M₁) root :=
  (∀ i, e.self.parentDepth ≤ Nat.parentLabel.parentDepth (e.nbr i |>.1) + 1) ∧
    (root = Bool.true → e.self.parentDepth = 0 ∧ e.self.2 = 0) ∧
      (root = Bool.false →
        e.self.parentDepth = Nat.parentLabel.parentDepth (e.nbr e.self.2 |>.1) + 1 ∧
          ∀ i, e.self.parentDepth = Nat.parentLabel.parentDepth (e.nbr i |>.1) + 1 → e.self.2 ≤ i)
def _root_.Map.Valid (root : FnB V₁) (p : V₁ → Nat.parentLabel M₁) :=
  ∀ v, Bool.parentTest (G₁.env p v) <| root v
inductive _root_.Map.Path (G : Map V₁) (root : FnB V₁) : V₁ → ℕ → Prop
  | nil x : root x = Bool.true → Path G root x 0
  | step {x y n} : G.Adj x y → Path G root y n → Path G root x (n + 1)
theorem _root_.Map.Valid.root_iff (h : Map.Valid G root p) v :
    root v ↔ Nat.parentLabel.parentDepth (p v) = 0 := by
  have := h v |>.2
  cases e : root v <;> simp_all
abbrev _root_.Port.sends i :=
  c₁.parentDepth ≠ 0 ∧ i = c₁.2
def _root_.Map.parentChild (p : V₁ → M₁.parentLabel) v i :=
  Port.sends (p (G₁.flip (v, i)).1) (G₁.flip (v, i)).2
instance {v i} : Decidable <| Map.parentChild G p v i := by
  unfold Map.parentChild
  infer_instance
section
variable (h : Map.Valid G root p)
include h
theorem _root_.Map.Valid.send_eq d (hs : d.2.sends (p d.1)) : Nat.parentLabel.parentDepth (p
    (G.flip d |>.1)) + 1 =
        Nat.parentLabel.parentDepth (p d.1) := by
  let ⟨v, i⟩ := d
  change i.sends (p v) at hs
  obtain ⟨hn, rfl⟩ := hs
  exact (h.infer1.2.2 (Bool.eq_false_iff.mpr (mt h.root_iff.infer1.mp hn))).1.symm
theorem _root_.Map.Valid.topDown {P : FnP V₁} (base : ∀ v, root v → P v)
    (step : ∀ v i, G.parentChild p v i → P v → P (G.flip (v, i) |>.1)) v : P v := by
  induction v using (measure fun xc => Nat.parentLabel.parentDepth (p xc)) |>.wf.induction
  rename_i v ih
  by_cases hr : root v
  tauto
  have : Port.sends .. := ⟨hr.mt h.root_iff.infer1.mpr, rfl⟩
  simpa using
    step.infer1 (G.flip (v, (p v).2)).2 (by simpa [Map.parentChild])
      (ih.infer1 (h.send_eq (v, _) this).le)
def _root_.Map.Valid.reached v := h.topDown (P := fun v => ∃ x, root x ∧ G.Reach v x)
    (fun x e => ⟨x, e, .refl _⟩)
    (fun v i _ ⟨x, e, h⟩ => ⟨x, e, (G.reach_flip (v, i)).symm.trans h⟩) v
theorem _root_.Map.Valid.preconn (hr : ∃! x, root x) : G.Preconn := fun x y => by
  let ⟨_, e, hx⟩ := h.reached x
  exact (h.reached y).elim fun _ ⟨e', hy⟩ =>
    hx.trans ((hr.unique e e').symm ▸ hy.symm)
theorem _root_.Map.Valid.le {q} : G.Valid root q → p ≤ q := fun hq => by
  have dep {p q : V₁ → M₁.parentLabel} (h : G.Valid root p) (hq : G.Valid root q) v :
    (p v).parentDepth ≤ (q v).parentDepth
  apply hq.topDown.infer2 v
  exact fun x e => h.root_iff x e ▸ by positivity
  intro x i hc ih
  exact
    hq.send_eq _ hc ▸
      (h.infer1 |>.1 _).trans
        (by simpa : Nat.parentLabel.parentDepth (p (G.flip G.flip.infer1 |>.1)) + 1 ≤ _)
  have this x := le_antisymm (by solve_by_elim) (dep hq h x)
  refine fun v => ⟨by solve_by_elim, ?_⟩
  cases e : root v
  apply h.infer1.2.2 e |>.2
  simpa [this] using hq.infer1.2.2 e |>.1
  exact h.infer1.2.1 e |>.2.trans_le bot_le
end
theorem _root_.LE.le.exists_valid [Finite V₁] (hm : Nat.card V₁ ≤ M₁) (hg : G.Preconn)
    (hr : ∃! x, root x) : ∃ p : V₁ → M₁.parentLabel, Map.Valid G root p := by
  obtain ⟨r, er, _⟩ := hr
  have hex v : ∃ n, G.Path root v n
  apply hg r v |>.induct ⟨_, .nil _ er⟩
  exact fun x i ⟨n, h⟩ => .intro _ <| .step (G.adj_flip (x, i)).symm h
  let d v := Nat.find <| hex v
  have path v : G.Path root v <| d v := Nat.find_spec (hex v)
  have zero v e : d v = 0 := Nat.eq_zero_of_le_zero <| Nat.find_min'.infer1 <| .nil _ e
  have lip v i : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min'.infer1 <| .step (G.adj_flip (v, i)) path.infer1
  have down v (e : root v = Bool.false) : ∃ i, d v = d (G.flip (v, i)).1 + 1
  have := path v
  generalize hv : d v = n at this ⊢
  cases this with
  | nil => grind
  | step a this =>
    obtain ⟨i, rfl⟩ := a
    exact .intro i <| le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ this))
  have bound v : d v < M₁
  have surj k z (hk : k ≤ d z) : ∃ x, d x = k
  induction z using measure d |>.wf.induction
  rename_i z ih
  rcases hk.eq_or_lt
  tauto
  let ⟨i, hi⟩ := down z (by grind)
  apply ih _ hi.symm.le.lt_of_succ_le
  omega
  choose f hf using fun k : Fin _ => surj k v k.isLt.le_of_lt_succ
  simpa using
    Trans.trans
      (Nat.card_le_card_of_injective f fun i j e => Fin.ext <| (hf i).symm.trans (by simp_all)) hm
  have slot v :
    ∃ i, (root v → i = 0) ∧ (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
      ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j)
  cases e : root v
  let ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | d v = d (G.flip (v, i)).1 + 1} (down v e)
  use i, by simp, fun _ => .intro hi fun j hj => not_lt.mp <| hmin j hj
  simp
  choose slot hs using slot
  use fun v => (⟨_, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, hs v |>.1 e⟩, hs v |>.2⟩
variable (G p)
def _root_.Map.subpay (s : FnN V₁) v i :=
  if Map.parentChild G p v i then s (G.flip (v, i) |>.1) else 0
def _root_.Map.Totals (wt s : FnN V₁) :=
  ∀ v, s v = wt v + ∑ i, Map.subpay G p s v i
variable {s wt : FnN V₁} {G p}
theorem _root_.Map.Valid.parentTotals (h : G.Valid root p) wt :
    ∃! s, Map.Totals G p wt s := Separator.triangular (measure (M₁ - Nat.parentLabel.parentDepth
      <| p ·)).wf _ fun v a b hab => by
        congr with i
        unfold Map.subpay
        split
        next hc =>
          have := h.send_eq.infer1 hc
          simp at this
          have : Nat.parentLabel.parentDepth (p (G.flip (v, i) |>.1)) < M₁ := p.infer1.1.isLt
          exact hab _ (by omega : M₁ - _ < M₁ - _)
        rfl
section
variable [Fintype V₁] (ht : G.Totals p wt s) (hp : Map.Valid G root p)
  (hr : ∃! x, root x = Bool.true)
include ht hp hr
theorem _root_.Map.Totals.root_val r : root r → s r = ∑ v, wt v := fun er => by
  have : ∑ v, _ = _ := rfl.sum_congr fun v _ => ht v
  rw [Finset.sum_add_distrib,
    (calc
        _ = ∑ d, Map.subpay .. := Fintype.sum_prod_type.infer1.symm
        _ = ∑ d, if d.2.sends (p d.1) then s d.1 else 0 :=
          G.involutive.toPerm.sum_equiv.infer2 fun _ => rfl
        _ = _ := by
          rw [Fintype.sum_prod_type]
          congr with v
          by_cases hv : v = r
          subst v
          simp [hp.root_iff r er]
          have _ := fun h => hr.unique ((hp.root_iff v).mpr h) er
          simp_all [Port.sends] :
      _ = ∑ v, if v = r then 0 else s v)] at this
  apply Nat.add_right_cancel
  rw [this.symm, show s r = ∑ v, if v = r then s v else 0 by simp, Finset.sum_add_distrib.symm]
  grind
theorem _root_.Map.Totals.bound v : s v ≤ ∑ u, wt u := by
  apply hp.topDown fun v e => ht.root_val hp hr v e |>.le
  intro v i hc ih
  rw [ht] at ih
  have : _ ≤ ∑ j, G.subpay p s v j := Finset.single_le_sum (by omega) <| Finset.mem_univ i
  grind [Map.subpay]
end
variable (G p)
def _root_.Map.parentStart s v i :=
  1 + ∑ j, if j < i then Map.subpay G p s v j else 0
def _root_.Map.Prefix (root : FnB V₁) (p : V₁ → M₁.parentLabel) s (n : FnN V₁) :=
  ∀ v,
    (root v → n v = 0) ∧
      ∀ i,
        G.parentChild p v i → n (G.flip (v, i) |>.1) = n v + Map.parentStart G p s v i
variable {n G p} (hn : Map.Prefix G root p s n)
theorem _root_.Separator.Parent.window (w : FnN M₁.Fin) x (h : x < ∑ i, w i) : ∃ i,
        (∑ j, if (j < i) then w j else 0) ≤ x ∧
          x < (∑ j, if (j < i) then w j else 0) + w i := by
  induction M₁ generalizing x
  tauto
  rename_i ih
  rw [Fin.sum_univ_succ] at h
  by_cases x < w 0
  exact ⟨0, by simp_all⟩
  let ⟨i, lo, hi⟩ := ih (w ·.succ) (x - w 0) (by omega)
  exact ⟨i.succ, by grind [Fin.sum_univ_succ]⟩
theorem _root_.Map.Prefix.numbering [Fintype V₁] (hn : G.Prefix root p s n)
    (hp : G.Valid root p) (ht : G.Totals p (fun _ => 1) s) (hr : ∃! x, root x) :
    n.Injective ∧ ∀ v, n v < Nat.card V₁ := by
  have aux x v : _ ≤ x → x < n v + s v → ∃ y, n y = x
  intro lo hi
  induction v using measure (x - n ·) |>.wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt
    tauto
    rw [ht] at hi
    let ⟨i, hlo, hhi⟩ :=
      Separator.Parent.window.infer2 <| show x - 1 - n v < ∑ i, G.subpay p s v i by grind
    have : G.parentChild p v i := by grind [Map.subpay]
    rw [Map.subpay, ite_eq_left this] at hhi
    apply ih
    change x - _ < _
    all_goals rw [hn.infer1.2 i this, Map.parentStart]; grind
  let ⟨r, er, _⟩ := hr
  have := hn.infer1.1 er
  choose f hf using fun i : Fin <| Nat.card V₁ =>
    by
    apply aux i.val r
    omega
    simpa [this, ht.root_val hp hr r er] using i.isLt
  have := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j e => by grind, by simp⟩
  constructor
  intro a b
  let hi := this.surjective a
  let := this.surjective b
  grind
  intro v
  let := this.surjective v
  grind
abbrev _root_.Nat.parentRow M t u :=
  Nat.parentLabel M × Fin (t + 1) × Fin u
theorem _root_.Separator.Parent.row_card M₁ t u X :
    2 ≤ X →
      M₁ ≤ X → t + 1 ≤ X ^ 2 → u ≤ X ^ 2 → Nat.card (M₁.parentRow t u) ≤ X ^ 10 :=
          fun hX h ht hu => by
        simp
        refine le_trans (b := X ^ 7) ?_ <| Nat.pow_le_pow_right (by omega) (of_decide_eq_true rfl)
        exact
          Trans.trans (Nat.mul_le_mul (Nat.mul_le_mul h (hX.pow_le_pow_left 2))
              (Nat.mul_le_mul ht hu))
            (le_of_eq (by grind))
variable {t u} (e : Env (M₁.parentRow t u)) (r) (c : V₁ → M₁.parentRow t u)
def _root_.Env.parentRead i :=
  if Port.sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
def _root_.Env.parentCheck w :=
  Bool.parentTest (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, e.parentRead i
def _root_.Separator.Parent.CountCheck w :=
  e.parentCheck r w ∧ (r → e.self.2.2.val = e.self.2.1.val) ∧ ∀ i, e.self.2.2 = (e.nbr i).1.2.2
def _root_.Separator.Parent.NameCheck :=
  e.parentCheck r 1 ∧
    (r → (e.self.2.2.val = 0)) ∧
      ∀ i,
        Port.sends (e.nbr i).1.1 (e.nbr i).2 →
          (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then e.parentRead j else 0)
theorem _root_.Separator.Parent.checked
    (h : ∀ v, Env.parentCheck (G.env c v) (root v) <| wt v) :
    G.Valid root (c · |>.1) ∧ G.Totals (c · |>.1) wt fun v => (c v).2.1.val :=
  .intro (h · |>.1) (h · |>.2)
def _root_.Nat.sumScheme B : Nat.SumScheme r B
    where
  alphabet := r.parentRow ..
  finite := inferInstance
  card := by
    have ht : r * B + 1 ≤ (r + B + 2) ^ 2 := by grind
    apply (((Separator.Parent.row_card _ _) _ _) _ _) ht ht
    omega
    omega
  test := Separator.Parent.CountCheck
  total M := M.2.2.val
  valid {V} _ G root hm hr hg wt
    hw := by
    have :=
      Trans.trans (Finset.sum_le_sum (s := Finset.univ) fun u _ => hw u)
        (by simpa using hm.mul_le_mul_right B)
    let ⟨p, hp⟩ := hm.exists_valid hg hr
    let ⟨s, ht, uniq⟩ := hp.parentTotals wt
    let c v : Nat.parentRow .. :=
      (p v, ⟨_, Nat.lt_succ_of_le (Trans.trans (ht.bound hp hr v) this)⟩,
        ⟨_, this.lt_succ_of_le⟩)
    use c, fun v => ⟨by solve_by_elim, (ht.root_val hp hr v · |>.symm), fun _ => rfl⟩
    refine fun b hb' => (Separator.Parent.checked b
        (hb' · |>.1)).elim fun hp' ht' => hr.exists.elim fun M er => ?_
    have eq v :=
      (congrArg.infer1
            ((hp'.preconn hr v M |>.const fun x => b x |>.2.2) fun d =>
              hb' d.1 |>.2.2 d.2)).trans <|
        (hb' M |>.2.1 er).trans (ht'.root_val hp' hr M er)
    have := le_antisymm (hp'.le hp) (hp.le hp')
    rw [this] at ht'
    exact
      funext fun v =>
        Prod.ext (this.congrFun v) (Prod.ext (Fin.ext (uniq _ ht' v)) (Fin.ext (eq v)))
  sound _ _ hr _ b hb'
    v := by
    let ⟨hp, ht⟩ := Separator.Parent.checked b (hb' · |>.1)
    let ⟨M, er⟩ := hr.exists
    exact
      (congrArg.infer1
            ((hp.preconn hr v M |>.const fun x => b x |>.2.2) fun d =>
              hb' d.1 |>.2.2 d.2)).trans <|
        (hb' M |>.2.1 er).trans (ht.root_val hp hr M er)
def _root_.Nat.nameScheme : Nat.NameScheme r
    where
  alphabet := _
  finite := inferInstance
  card := by
    have : r + 1 ≤ (r + 2) ^ 2 := by grind
    apply ((Separator.Parent.row_card _ _) _ _) _ _
    all_goals omega
  test := Separator.Parent.NameCheck
  name M := M.2.2
  valid {V} _ G root hm hr
    hg := by
    let ⟨p, hp⟩ := hm.exists_valid hg hr
    let ⟨s, this, uniq⟩ := hp.parentTotals fun _ => 1
    obtain ⟨n, hn⟩ : ∃ n, G.Prefix root p s n
    let up v := G.flip (v, (p v).2)
    let Φ (n : FnN V) v :=
      if root v then 0 else n (up v |>.1) + G.parentStart p s (up v).1 (up v).2
    let ⟨n, hn, _⟩ :=
      Separator.triangular (measure fun v => Nat.parentLabel.parentDepth.infer1).wf Φ <|
        fun v a b hab => by
          dsimp [Φ]
          split
          rfl
          next hr => rw [hab.infer1 (hp.send_eq.infer1 ⟨hr.mt (hp.root_iff v), rfl⟩).le]
    use n, fun v => ⟨fun e => Trans.trans (hn v) (ite_eq_left e), fun i hc => ?_⟩
    apply hn.infer1.trans
    simp [Φ, hc.1.mt (hp.root_iff _), (by simp [up, ← hc.2] : up (G.flip (v, i) |>.1) = (v, i))]
    have rangeS v := Nat.lt_succ_of_le <| le_trans (by simpa using this.bound hp hr v) hm
    let c v : Nat.parentRow .. :=
      (p v, .mk _ <| rangeS v, ⟨_, hm.lt_of_lt_of_le (hn.numbering hp this hr |>.2 v)⟩)
    refine ⟨c, fun v => .intro ⟨hp v, this v⟩ <| hn v, fun b hb => ?_⟩
    let ⟨hp', ht'⟩ := Separator.Parent.checked b (hb · |>.1)
    have p_eq := le_antisymm (hp'.le hp) (hp.le hp')
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have : G.Prefix root p s fun v => (b v).2.2 := p_eq ▸ s_eq ▸ (hb · |>.2)
    refine
      funext fun v =>
        Prod.ext (p_eq.congrFun v) (Prod.ext (Fin.ext (s_eq.congrFun v)) (Fin.ext ?_))
    apply hp.topDown _ _ v
    exact fun v e => Trans.trans ((this v).1 e) ((hn v).1 e)
    exact @fun v i hc ih =>
      Trans.trans ((this v).2 i hc) (Trans.trans (congrArg (· + _) ih) ((hn v).2 i hc))
  sound {V} _ G root hr c
    hc := by
    let ⟨hp, this⟩ := Separator.Parent.checked c (hc · |>.1)
    have : Function.Injective _ := fun _ _ e =>
      Map.Prefix.numbering (hc · |>.2) hp this hr |>.1 <| congrArg Fin.val e
    exact ⟨hp.preconn hr, this, by simpa using this.card_le_card_of_injective⟩
  rooted G root c hc
    v := ((Separator.Parent.checked c (hc · |>.1)).1.reached v).elim fun r ⟨er, _⟩ => .intro r er
