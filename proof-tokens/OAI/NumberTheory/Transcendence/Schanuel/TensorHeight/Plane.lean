-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect

/-!
# From obstructions on finite sets of sites to the planar height bound
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice Filter
set_option maxHeartbeats 50000
theorem fence_plane {K} [Field K] [NumberField K] [Places K] H
    (h : ∀ {S} [Finite S] [Nonempty S] f, FiniteObstruction K S <| H.pull f) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  let S := insert 0 L.supp
  let f : S → Plane := Subtype.val
  have : Finite S := L.finite_supp.insert _
  obtain ⟨g, hg⟩ := Subtype.val_injective (p := (· ∈ S)).hasLeftInverse
  have eg x hx  :=
    congrArg f <| hg ⟨x, Set.mem_insert_of_mem _ hx⟩
  let M := L.map g
  have e : M.map f = L
  rw [← Layout.map_comp]
  exact (L.map_congr  fun x => eg x).trans L.map_id
  apply h f M v hn hv a ha δ hd
  apply fail.mono
  intro n h t
  obtain ⟨w, hw, g⟩ := h t
  use w, hw
  rw [(by rw [← e]; rfl : H.pull f _ = H (Raw.of L v).obj)]
  intro nz
  rw [← (by simp  [Layout.pow, Layout.map_pi, e] : (M.pow n).map f = L.pow n)] at g
  exact g (by simpa  : Obj.map f _ ≠ 0)
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
