module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect

import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

section

open Tensor TensorPrice

/-- A homogeneous arithmetic price realizing the plane metric
and the finite-place height obstruction. -/
def HeightObstruction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : Price K Plane, H.d = dist ∧ Cube.Homog H ∧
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
  refine ⟨H, metric, hom, ?_⟩
  intro places
  exact fence_plane H (fun f => fence_square H metric square f)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
