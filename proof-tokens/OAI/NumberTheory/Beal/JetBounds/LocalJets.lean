-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.JetBounds.FlagOverlap
namespace OAI.NumberTheory.Beal.Jets
theorem jets [Profiles] «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] : JetAPI «K» := by
  have := lower «K» <| prisms «K»
  use taper this, sweep this, flagOverlap this,
      fun hk hu _ hw hl   => realizesProfile_frob_iff this hk hu
    hw hl |>.mp, fun hk hu _ hw _ _ _ ha ht hl le   => feeds_frob this hk hu hw ha ht hl le, fun hk
      hu _ _ _ _ ht hc hl   => covers this hk hu ht hc hl
