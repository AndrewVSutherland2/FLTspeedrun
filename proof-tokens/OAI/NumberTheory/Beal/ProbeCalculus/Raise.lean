-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
open scoped PointwiseFamily


namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone
variable {ι «u»} {L : Series «u»} {«X» : ι → Type}
  [ΣK i Finite «X»] [ΣK i Nonempty «X»] {A : Q i Env F «X» i} {t}
theorem raise_bot : Z t → (⊥ : Read L A).raise t = tap F up t k id := by
  intro ht
  apply Read.ext
  intro «W» x ha
  rw [World.sees_raise ht, World.sees_bot, World.assigns_shift_iff ha,
    neg_neg, World.sees_tap, and_iff_right ha]
  rfl

theorem raise_sup («R» «S» : Read L A) : Z t → («R» ⊔ «S»).raise t = R.raise t ⊔ S.raise t := by
  intro ht
  apply Read.ext
  intro «W» x _
  rw [World.sees_raise ht, World.sees_sup, World.sees_sup, World.sees_raise ht, World.sees_raise ht]

theorem raise_tap {Y : ι → Type} a (f : Q i «X» i → Y i) : Z t → (tap a f : Read L A).raise t
    = raise ⊥ t ⊔ tap B a  F up t f :=
  by
  intro ht
  apply Read.ext
  intro «W» x ha
  rw [World.sees_raise ht, World.sees_tap, World.shift_at, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tap, sub_neg_eq_add, and_iff_right ha]
