module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp] theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X)
    (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on <;> simp_all

theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) : join V = Finset.univ.sup V := by
  ext; simp

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp] theorem copy_le_iff : copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp] theorem copies_le_iff {t : Finset S} : copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp] theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) := fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V := copy_le_iff.mpr h

theorem copies_eq_sup (t : Finset S) (f : X → A) : copies t f = t.sup (copy · f) := by
  ext s; grind [rel_copies, rel_finset_sup, rel_copy]

@[simp] theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by ext; simp

@[simp] theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by ext; simp

theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by simp [copies_eq_sup, Finset.sup_union]

@[simp] theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by ext; simp

/-! ## Label changes and site changes -/

@[simp] theorem map_id (V : View S X) : V.map id = V := by ext; simp

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') : (V.map p).map q = V.map (q ∘ p) := by
  ext t x y
  exact ⟨fun h s e => h (p s) e s rfl, fun h _ e s e' => h s ((congrArg q e').trans e)⟩

@[simp] theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by ext; simp

theorem map_sup (V W : View S X) (p : S → S') : (V ⊔ W).map p = V.map p ⊔ W.map p := by
  ext; simp [forall_and]

theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p :=
  Finset.apply_sup_eq_sup_comp (fun U : View S X => U.map p) (fun U W => map_sup U W p) (map_bot p)

theorem map_copy (s : S) (f : X → A) (p : S → S') : (copy s f).map p = copy (p s) f := by
  ext; grind [rel_map, rel_copy]

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := fun _ ⟨_,_,h⟩ => (Classical.not_imp.mp h).1

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp] theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

end OAI.NumberTheory.Transcendence.Tensor.Layout
