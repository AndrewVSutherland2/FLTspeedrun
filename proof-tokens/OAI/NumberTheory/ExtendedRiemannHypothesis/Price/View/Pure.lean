-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y K : Type} {V : View S X} {W : View S Y}
/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A } [Nonempty A] {s }
    {f } {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' , W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  let e y := W.encode y s
  have hg : Function.FactorsThrough g _ :=
    fun _ _ h' => h <| (W.rel_layout_encode ..).mp h'
  let k := Function.extend (e ∘ f) g fun _ => Classical.ofNonempty
  use k ∘ e, fun _ _ h => congrArg k <| (W.rel_layout_encode ..).mpr h, hg.extend_apply fun _ =>
    Classical.ofNonempty

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}
theorem pure_const (V : View S X) (c : K) : V.Pure fun _ => c :=
  by
  use ∅, c, fun _ _ => 1
  simp
theorem Pure.exists_extend {f } (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  use fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩
  grind
end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g } (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure fun x => if f x = g x then (1 : K) else 0 := by
  classical
  let s := W.finite_supp.toFinset
  use s, 1, fun i x => if W.rel i (f x) <| g x then 1 else 0
  constructor
  intro i x y e
  simp  [(⟨fun h => W.trans (W.symm <| hf e) <| W.trans h <| hg e,
     fun h => W.trans (hf e) <| W.trans h <| W.symm <| hg e⟩ : W.rel .. ↔ W.rel ..)]
  intro x
  simp  [one_mul, Finset.prod_boole, (by
    use fun h => hs fun i => ?_
    rintro e; simp [e]
    apply Classical.byCases <| h i
    intro hi
    apply W.rel_of_notMem
    simpa [s] using hi : (∀ i ∈ s, W.rel i (f x) <| g x) ↔ f x = g x)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
