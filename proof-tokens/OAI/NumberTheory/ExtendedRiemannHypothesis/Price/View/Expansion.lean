-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Layout completion of a view

The tensor determined by a view V on X and coefficients T : X → K
is the sum over X of the coefficients times the basis vectors indexed at
each site by the local information there. Here we give the precise
construction. This yields a tensor on the free combination of the data
at each site. It is typically sparse when V carries redundant shares;
if V doesn't separate then some X terms can contribute to the same entry.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X : Type} (V : View S X)
/-- Each local coordinate is indexed by what can be observed at its site. -/
def setoid (s : S) : Setoid X := ⟨_, V.equivalence s⟩

/-- The product space of independently possible observations. -/
def Space  := ∀ s, Quotient <| V.setoid s
instance [Finite X] : Finite V.Space := by
  have := V.finite_supp.fintype
  apply Finite.of_injective (fun x s => x s : V.Space → ∀ s : V.supp, Quotient _)
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound <| V.rel_of_notMem hs ..

/-- Sitewise observation of a label. -/
def encode (x : X) : V.Space := fun s => Quotient.mk _ x

/-- Completion to a layout, the product layout on the tuple of observations. -/
def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := .mk (fun _ => rfl) Eq.symm Eq.trans
  separate h := funext h
  glue _ f := ⟨_, fun _ => rfl⟩

@[simp]
theorem rel_layout_encode s x y :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
