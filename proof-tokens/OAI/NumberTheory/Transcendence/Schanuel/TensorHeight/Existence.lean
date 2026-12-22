-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
section
open Tensor TensorPrice
/-- A homogeneous arithmetic price realizing the plane metric
and the finite-place height obstruction. -/
def HeightObstruction  :=
  ∀ K [Field K] [NumberField K],
    ∃ H , H.d = dist ∧ Cube.Homog H ∧
      ∀ [Places K], FiniteObstruction K Plane H
end

/-!
# Existence of a price with a height obstruction

For each number field we use a homogeneous arithmetic price realizing the
plane metric. The cube amplifier gives the obstruction on every finite set of places.
-/

theorem HeightObstruction.of_estimates : Cube.Amplification → HeightObstruction := by
  intro cube K _ _
  obtain ⟨H, metric, hom, square⟩ := cube K
  use H, metric, hom
  exact fence_plane H <| fence_square H metric square
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
