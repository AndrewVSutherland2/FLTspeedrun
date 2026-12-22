-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.JetBounds.FlagOverlap
namespace OAI.NumberTheory.Beal.Jets
theorem jets [Profiles] K [Field K] [NumberField K] [IsGalois ℚ K] : JetAPI K := by
  have h := lower K <| prisms K
  use taper h, sweep h, flagOverlap h, fun hk hu _ hw hl _ _ _ => (realizesProfile_frob_iff h hk hu
    hw hl).mp, fun hk hu _ hw _ _ _ ha ht hl le _ _ _ => feeds_frob h hk hu hw ha ht hl le, fun hk
      hu _ _ _ _ ht hc hl _ _ _ => covers h hk hu ht hc hl
end OAI.NumberTheory.Beal.Jets
