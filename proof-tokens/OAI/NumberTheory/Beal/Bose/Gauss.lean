import OAI.M177
import OAI.NumberTheory.Beal.Bose
-- Revised for ShortFLT9, adapted from OpenAI.


namespace OAI.NumberTheory.Beal
/-- Law class: Bose universality. -/
class UnivBose  where
  μ_eq {«K» A } [Field «K»] [NumberField «K»] [Field A] [CharZero A] [IsAlgClosed A]
      {i : «K» →+* A} {«S» : Gauss.System i} (hv : S.Valid)
      {v v' t t'} (ht : OVal t) (ht' : OVal t') (s : S.Ω v t) (s' : S.Ω v' t')
      {«p» p'} (L : LocalModel S.B «p») (L' : LocalModel S.B p')
      : L.toPriceAt = S.lab s → L'.toPriceAt = S.lab s' → L.μ = L'.μ
