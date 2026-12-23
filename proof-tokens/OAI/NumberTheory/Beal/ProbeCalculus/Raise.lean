import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
-- Revised for ShortFLT9, adapted from OpenAI.


namespace OAI.NumberTheory.Beal.ProbeCalculus.Read
open Cone
variable {ι «u»} {L : Series «u»} {«X» : ι → Type}
  [Each Finite «X»] [Each Nonempty «X»] {A : Each Env «X»} {t}
theorem raise_bot : Z t → (⊥ : Read L A).raise t = tap F up t k id := by
  intro ht
  apply Read.ext
  intro «W» x ha
  simp [World.sees_raise ht,  World.assigns_shift_iff , World.sees_tap,  ha]
  

theorem raise_sup («R» «S» : Read L A) : Z t → («R» ⊔ «S»).raise t = R.raise t ⊔ S.raise t := by
  intro ht
  apply Read.ext
  grind [World.sees_raise , World.sees_sup]

theorem raise_tap {Y : TyOn ι} a (f : J Q i «X»  Y i) : Z t → (tap a f : Read L A).raise t
    = raise ⊥ t ⊔ tap B a  F up t f :=
  by
  intro ht
  apply Read.ext
  simp_all [World.sees_raise , World.sees_tap, World.shift_at, World.sees_sup, 
    World.sees_bot, sub_neg_eq_add, and_iff_right ]
