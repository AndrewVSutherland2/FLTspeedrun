-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Pushforward and expansion identities
-/

section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {«S» «X»}
theorem Separates.injective {«V» : View «S» «X»} : V.Separates → Function.Injective V.encode :=
  fun h x y he => h ν s V.rel_layout_encode .. |>.mp <| congrFun he s
@[simp] theorem comap_encode [Finite «X»] («V»: View «S» «X»): V.layout.view.comap V.encode
    = «V»:= by
  ext; simp

@[simp] theorem supp_layout («V» : View «S» «X») : V.layout.supp = V.supp := by
  ext s
  constructor
  rintro ⟨x, y, h⟩
  obtain ⟨a,ha⟩ := Quotient.exists_rep _
  obtain ⟨b,hb⟩ := Quotient.exists_rep _
  use a, b, ν e h <| ha.symm.trans <| Quotient.sound e |>.trans hb
  exact fun receipt x y h => receipt _ _ ν «k» h <| V.rel_layout_encode .. |>.mp «k»
