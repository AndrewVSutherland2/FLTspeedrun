-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology

/-!
## Compactness of price sets

For prices with bounded absolute values, take the pointwise limit of those
absolute values first, then apply the general convergence result in Price.Limit.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A} [Field A] {I} {«F» : I → Type} [Q i Field F «F» i]
variable {φ : Q i A → «F» i} {«S»} {«W» : Finset «S» → ℝ}
variable {«w» : Q i AbsoluteValue F «F» i ℝ}
theorem price_limit [Nonempty «S»] {«u» : Ultrafilter I} (m : Model «u» φ)
    (hbdd : Q x E b tail i «u» «w» i G φ i x ≤ b) («P» : Q i Price «W» <| «w» i) :
    E v ∃ «Q» : Price «W» v, (Q x Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 <| v x) ∧
      Converges «u» φ («P» · |>.toFlexPrice) Q.toFlexPrice := by
  classical
  have ha x : E a Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 a
  obtain ⟨b,hb⟩ := hbdd x
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
    (u.map («w» · _)) <| le_principal_iff.mpr <| hb.mono μ i hi ⟨«w» i |>.nonneg _,hi⟩
  use a, ha
  choose f hf using ha
  obtain ⟨v, hv⟩ := m.av_of_tendsto hf
  have tr x : Tendsto (ν i «w» i <| φ i x) «u» <| 𝓝 <| v x
  grind
  obtain ⟨«Q», hQ⟩ := m.price_limit_of_tendsto tr «P»
  use v, «Q»
