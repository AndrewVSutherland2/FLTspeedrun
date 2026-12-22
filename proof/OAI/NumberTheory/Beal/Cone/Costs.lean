module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cone.Convexity

import OAI.NumberTheory.Beal.Cone.Entropy
import OAI.NumberTheory.Beal.Cone.Ordinary

public noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body Filter
open scoped Classical Topology

namespace Costs

/- Use the established ordinary and cone laws directly. In particular, the
cross-entropy copying bound, free taps, and empirical concentration require
no further assumptions on prices. -/
export Proof (ord_eq ord_mono wire leg_discount ord_pi ord_shift cost_shift drift drift_mix
  cost_tap_zero cost_iso cost_prod cost_pi cost_atom cost_slide cost_mono
  cost_taps_le cost_taps_eq free_low ord_batch_le concentration)

/-- Rear formula and existence of limit, in any product presentation. -/
theorem tendsto_cost [Costs] {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) :
    Tendsto (fun r => (b.backed R r).ord - r * R.base) atTop (𝓝 (b.cost R.env)) :=
  Proof.tendsto_cost R hb

end Costs

variable {L : PriceModel} {X Y : Type} {b c : Body L X}

theorem Body.frameLE_of_le (h : b ≤ c) : b.FrameLE c 0 := by
  intro Y _ _ f s hs
  rw [add_zero]
  exact Costs.ord_mono (hs.add_right _) (add_le_add le_rfl (comap_mono h f))

alias Body.FrameLE.shift := Proof.frame_shift

variable [Costs] [Finite X] [Nonempty X]

theorem Body.FrameLE.cost {d : ℝ} (h : b.FrameLE c d) (A : Env X)
    (hb : b.Sep) (hc : c.Sep) : b.cost A ≤ c.cost A + d := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (Costs.tendsto_cost R hb)
    ((Costs.tendsto_cost R hc).add_const d) ?_
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (h.stage R r) _

theorem Costs.drift_tap (L : PriceModel) (A : Env X) (a : Plane) :
    (tap L a id).cost A = A.drift a := by
  simpa [cost_tap_zero] using cost_shift A (sep_tap (L := L) 0) a

theorem Costs.stage_antitone (R : Rows X) (hb : b.Sep) :
    Antitone (fun r => (b.backed R r).ord - r * R.base) :=
  antitone_of_convex_bdd (b.stage_convex R)
    (Costs.tendsto_cost R hb).isBoundedUnder_le

end OAI.NumberTheory.Beal.Cone
