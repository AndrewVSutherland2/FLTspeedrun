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
variable {«S» «X» Y K} {«V» : View «S» «X»} {«W» : View «S» Y}
/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A } [Nonempty A] {s f } {g : «X» → A} : V W.comap f Has s g →
    E g' W.Has s g' ∧ Q x g' F f x = g x :=
  by
  intro h
  let e y := W.encode y s
  have hg : Function.FactorsThrough g _ :=
    names _ _ h' h <| W.rel_layout_encode .. |>.mp h'
  let «k» := Function.extend (e ∘ f) g k Classical.ofNonempty
  use «k» ∘ e,names _ _ h congrArg «k»
      <| W.rel_layout_encode .. |>.mpr h,hg.extend_apply k Classical.ofNonempty

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {«T» : «X» → K}
theorem pure_const («V» : View «S» «X») (c : K) : V.Pure k c :=
  by
  use ∅, c, μ _ _ 1
  simp
theorem Pure.exists_extend {f } : V W.comap f Pure «T» → E T' W.Pure T' ∧ Q x T' F f x = «T» x := by
  rintro ⟨s, c, g, hg, e⟩
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice (hg · |>.exists_extend)
  use (c * ∏ i ∈ s, g' i ·), ⟨s, c, g', (hg' · |>.1), k rfl⟩
  grind
end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g } : W.comap f ≤ «V» → W.comap g ≤ «V» → V.Pure ν x if f x = g x then T 1 K else 0 := by
  intro hf hg
  classical
  let s := W.finite_supp.toFinset
  use s, 1, μ i x if W.rel i F f x <| g x then 1 else 0
  constructor
  intro i x y e
  simp  [(⟨(W.trans w W.symm hf e <| W.trans · <| hg e),
     (W.trans F hf e <| W.trans · <| W.symm <| hg e)⟩ : W.rel .. ↔ W.rel ..)]
  intro x
  simp  [one_mul, Finset.prod_boole, (by
    use ν h hs ν i J
    rintro e; simp [e]
    apply Classical.byCases <| h i
    intro hi
    apply W.rel_of_notMem
    simpa [s] using hi : (Local i s W.rel i F f x <| g x) ↔ f x = g x)]
