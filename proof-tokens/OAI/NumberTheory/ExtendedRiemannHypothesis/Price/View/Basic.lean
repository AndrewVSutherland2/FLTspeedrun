-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {«S» S' S'' «X» A «B» I}
/-! ## Suprema -/

@[simp] theorem rel_finset_sup {«J» } (t : Finset «J») («V» : «J» → View ..)
    (s : «S») (x y : «X») :
    V t.sup «V» rel s x y ↔ Local j t V «V» j rel s x y := by
  classical
  induction t using Finset.induction_on <;> simp_all

theorem join_eq_sup {«J»} [Fintype «J»] («V»: «J» → View «S» «X»): join «V»
    = Finset.univ.sup «V»:= by
  ext; simp

/-! ## Signals held -/

variable {«V» «W» : View «S» «X»} {s : «S»} {f : «X» → A}
@[simp] theorem copies_le_iff {t } : copies t f ≤ «V» ↔ Local s t V.Has s f :=
  ⟨fun h _ hs _ _ «k» => h «k» hs, fun h _ _ _ «k» e => h _ e «k»⟩
theorem has_copies {t } (hs : s ∈ t) (f : «X» → A) : copies t f |>.Has s f :=
  copies_le_iff.mp le_rfl _ hs
@[simp] theorem has_const («V» : View «S» «X») s (a : A) : V.Has s k a := names _ _ _ rfl
theorem Has.copy_le (h : V.Has s f) : copy s f ≤ «V» := fun _ _ _ a e => h <| e ▸ a
theorem copies_eq_sup (t : Finset «S») (f : «X» → A) : copies t f = t.sup (copy · f) := by
  ext ; grind [rel_copies, rel_finset_sup, rel_copy]

@[simp] theorem copies_empty (f : «X» → A) : copies (∅ : Finset «S») f = ⊥ := by ext; simp
section
variable (s : «S»)
@[simp] theorem copies_singleton (f : «X» → A) : copies {s} f = copy s f := by ext; simp
theorem copies_union [DecidableEq «S»] (t «u» : Finset «S») (f : «X» → A) :
    copies (t ∪ «u») f = copies t f ⊔ copies «u» f := by simp [copies_eq_sup, Finset.sup_union]
@[simp] theorem copy_const (a : A) : copy s (fun _ : «X» => a) = ⊥ := by ext; simp
end

/-! ## Label changes and site changes -/

section
variable («V» : View «S» «X»)
@[simp] theorem map_id : V.map id = «V» := by ext; simp
theorem map_map p (q : S' → S'') : V V.map p map q = V.map (q ∘ p) := by
  ext
  use names h s e h _ e s rfl, fun h _ e s e' => h s <| congrArg q e' |>.trans e
end

@[simp] theorem map_bot (p : «S» → S') : (⊥ : View «S» «X»).map p = ⊥ := by ext; simp
theorem map_sup («V» «W»: View «S» «X») (p : «S» → S') : («V» ⊔ «W»).map p = V.map p ⊔ W.map p := by
  ext; simp [forall_and]

theorem map_join [Finite I] («V» : I → View «S» «X») (p : «S» → S') :
    V join «V» map p = join ν i «V» i |>.map p :=
  ext names _ _ _ ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

theorem map_finset_sup {«J» } (t : Finset «J») («V» : «J» → View «S» «X») (p : «S» → S') :
    V t.sup «V» map p = t.sup ν j «V» j |>.map p := by
  ext; grind [rel_map, rel_finset_sup]

theorem map_copy s (f : «X» → A) (p : «S» → S') : X copy s f map p = copy F p s f := by
  ext; grind [rel_map, rel_copy]

theorem map_copies [DecidableEq S'] t (f : «X» → A) (p : «S» → S') :
    X copies t f map p = copies F t.image p f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem supp_copies (t : Finset «S») (f : «X» → A) :
    X copies t f supp ⊆ t := fun _ receipt _ _ h => Classical.not_imp.mp h |>.1
end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {«S» «X» Y} [Finite «X»] [Finite Y]
@[simp] theorem separates_view (L : Layout «S» «X») : L.view.Separates := μ _ _ L.separate
