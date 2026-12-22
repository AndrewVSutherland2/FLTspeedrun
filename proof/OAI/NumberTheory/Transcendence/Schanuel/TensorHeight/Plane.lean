module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect

import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# From obstructions on finite sets of sites to the planar height bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Filter

set_option maxHeartbeats 50000

theorem fence_plane {K} [Field K] [NumberField K] [Places K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  let S := insert (0 : Plane) L.supp
  let f : S → Plane := Subtype.val
  have : Nonempty S := ⟨⟨_, Set.mem_insert _ _⟩⟩
  have : Finite S := L.finite_supp.insert _
  obtain ⟨g, hg⟩ := (Subtype.val_injective (p := (· ∈ S))).hasLeftInverse
  have eg (x : Plane) (hx : x ∈ L.supp) : f (g x) = x :=
    congrArg f (hg ⟨x, Set.mem_insert_of_mem _ hx⟩)
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  refine fail.mono fun n h => ?_
  have en : (M.pow n).map f = L.pow n := by simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by simpa using nz
  rw [← en] at g
  exact g mapnz

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
