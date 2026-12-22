import Init.Prelude

/-! The library theorems with a new proof in `OAI.Injective`. -/

namespace ShortFLT.Library
open Lean

/-- Theorems of this kind for which the lemmas give a shorter proof. -/
def determined : List Name :=
  [`ContinuousLinearEquiv.equivLike._proof_1, `AlgHom.funLike._proof_1,
    `Valuation.toMonoidWithZeroHom_injective, `DistribMulActionHom.instFunLike._proof_1,
    `FrameHom.instFunLike._proof_1, `OrderMonoidWithZeroHom.instFunLike._proof_1,
    `Subring.toSubsemiring_injective, `RingCon.toCon_injective, `AlgEquiv.instEquivLike._proof_1,
    `AlternatingMap.instFunLike._proof_1, `AbsoluteValue.funLike._proof_1,
    `Subgroup.instSetLike._proof_1, `AddSubgroup.instSetLike._proof_1,
    `MonoidWithZeroHom.funLike._proof_1, `OAI.NumberTheory.Beal.Cone.Leg.ext,
    `MultilinearMap.instFunLikeForall._proof_1, `MulAlgebraNorm.instFunLikeReal._proof_2,
    `Seminorm.instFunLike._proof_1, `LinearMap.instFunLike._proof_1, `RingHom.instFunLike._proof_1,
    `IntermediateField.instSetLike._proof_2, `Submonoid.toSubsemigroup_injective,
    `AddSubmonoid.toSubsemigroup_injective, `OAI.NumberTheory.Beal.ProbeCalculus.BProbe.ext,
    `SupBotHom.instFunLike._proof_1, `InfTopHom.instFunLike._proof_1,
    `AddGroupNorm.funLike._proof_1, `ContinuousLinearMap.coe_injective,
    `AlgebraNorm.instFunLikeReal._proof_1, `CocompactMap.instFunLike._proof_1,
    `Subsemiring.instSetLike._proof_1, `RelEmbedding.instFunLike._proof_1,
    `RingEquiv.instEquivLike._proof_1, `AddCon.instFunLikeForallProp._proof_1,
    `Con.instFunLikeForallProp._proof_1, `Submodule.setLike._proof_1,
    `Subfield.instSetLike._proof_1, `Subalgebra.instSetLike._proof_1,
    `MulRingSeminorm.funLike._proof_1, `AddGroupSeminorm.funLike._proof_1,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.ext,
    `OrderRingHom.instFunLike._proof_1, `MonoidHom.instFunLike._proof_1,
    `AddMonoidHom.instFunLike._proof_1, `instFunLikeMulActionHom._proof_1,
    `OAI.NumberTheory.Beal.Mean.instFunLikeForallReal._proof_1,
    `TopologicalSpace.PositiveCompacts.instSetLike._proof_1,
    `OAI.NumberTheory.Beal.Cone.Body.lower_injective, `RingNorm.funLike._proof_1,
    `RingSeminorm.funLike._proof_1, `MulRingNorm.funLike._proof_1, `MulEquiv.instEquivLike._proof_1,
    `AddEquiv.instEquivLike._proof_1, `IsDedekindDomain.HeightOneSpectrum.ext,
    `MulHom.funLike._proof_1, `AddHom.funLike._proof_1, `ZeroHom.funLike._proof_1,
    `OneHom.funLike._proof_1, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.ext,
    `SupHom.instFunLike._proof_1, `SubMulAction.instSetLike._proof_1, `RelHom.instFunLike._proof_1,
    `Subsemigroup.instSetLike._proof_1, `AddSubsemigroup.instSetLike._proof_1,
    `ValuationSubring.instSetLike._proof_3, `OAI.NumberTheory.Beal.Jets.Strip.ext,
    `NonemptyChain.ext, `OrderHom.instFunLike._proof_1, `ContinuousMap.instFunLike._proof_1,
    `InitialSeg.instFunLike._proof_1, `MeasurableEquiv.toEquiv_injective,
    `Function.instFunLikeEmbedding._proof_1, `Bornology.ext,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.ext,
    `TopologicalSpace.Compacts.instSetLike._proof_1, `RelIso.toEquiv_injective, `Finset.eq_of_veq,
    `MeasurableSpace.measurableSet_injective,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj._proof_1,
    `LinearIsometryEquiv.toLinearEquiv_injective, `UniformEquiv.toEquiv_injective,
    `LinearIsometry.toLinearMap_injective, `MeasureTheory.Measure.instFunLike._proof_1,
    `MeasureTheory.Measure.toOuterMeasure_injective, `TopologicalSpace.Opens.instSetLike._proof_1,
    `MeasureTheory.OuterMeasure.instFunLikeSetENNReal._proof_1]

end ShortFLT.Library
