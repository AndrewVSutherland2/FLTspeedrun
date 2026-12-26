module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Cone.Costs

namespace OAI.NumberTheory.Beal.Cone

/-- Laws of cone prices. -/
public theorem costs : Costs where
  ord_slide := Proof.slide_ord

end OAI.NumberTheory.Beal.Cone
