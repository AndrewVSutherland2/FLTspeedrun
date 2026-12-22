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
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
variable {φ : ∀ i, A → F i} {S : Type} {W : Finset S → ℝ}
variable {w : ∀ i, AbsoluteValue (F i) ℝ}
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (hbdd : ∀ x, ∃ b, ∀ᶠ i in u, w i (φ i x) ≤ b) (P : ∀ i, Price W <| w i) :
    ∃ v, ∃ Q : Price W v, (∀ x, Tendsto (fun i => w i <| φ i x) u <| 𝓝 <| v x) ∧
      Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  have ha x : ∃ a, Tendsto (fun i => w i <| φ i x) u <| 𝓝 a
  obtain ⟨b,hb⟩ := hbdd x
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
    (u.map fun i => w i _) <| le_principal_iff.mpr <| hb.mono fun i hi => ⟨(w i).nonneg _,hi⟩
  use a, ha
  choose f hf using ha
  obtain ⟨v, hv⟩ := m.av_of_tendsto hf
  have tr x : Tendsto (fun i => w i <| φ i x) u <| 𝓝 <| v x
  grind
  obtain ⟨Q, hQ⟩ := m.price_limit_of_tendsto tr P
  use v, Q
end OAI.NumberTheory.Beal.Gauss
