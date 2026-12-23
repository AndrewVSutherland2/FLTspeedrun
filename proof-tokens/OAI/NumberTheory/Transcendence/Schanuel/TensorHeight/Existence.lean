-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor 
/-- A homogeneous arithmetic price realizing the plane metric
and the finite-place height obstruction. -/
def HeightObstruction  :=
  ∀ «K» [Field «K»] [NumberField «K»],
    E H H.d = dist ∧ Cube.Homog H ∧
      ∀ [Places «K»], FiniteObstruction «K» Plane H

/-!
# Existence of a price with a height obstruction

For each number field we use a homogeneous arithmetic price realizing the
plane metric. The cube amplifier gives the obstruction on every finite set of places.
-/

open TensorPrice Cube in
theorem HeightObstruction.of_estimates : Cube.Amplification → HeightObstruction := by
  intro cube «K» _ _
  obtain ⟨H, metric, hom, square⟩ := cube «K»
  use H, metric, hom
  exact fence_plane H ν s by
    apply fence_of_no_discount
    intro sale
    obtain ⟨«w»⟩ := square s ..
    obtain ⟨a, b, unit⟩ := w.unit
    obtain ⟨D, «C», Y, gap, off⟩ := coupons _ (by rw [H.d_pull, metric, unit]) w.nhds
      (add_nonneg w.nonneg <| H.pull s |>.nonneg sale.tile) w.C
    apply gap.not_ge
    apply Price.pay_tx
    apply Finance.tx
    intro «T» _ _ 
    apply grid_finance <;> assumption
