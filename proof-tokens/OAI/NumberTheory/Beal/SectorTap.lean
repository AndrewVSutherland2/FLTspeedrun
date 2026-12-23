-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.SectorTap.Interpolation

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
variable {K} [Field K] [NumberField K] {c d}
namespace World
variable {«W» : World L} {x : W.Val (k 𝓞 K)}
theorem HasTapMod.at_exact : W.HasTapMod c d 0 x → W.Typed c.J x → W.At F up d x := by
  intro hx ht
  have hex i : E m OVal m ∧
      (V Set.range F x i Finite → Set.InjOn ..)
  by_cases h : V Set.range F x i Finite
  obtain ⟨m,hm,hi⟩ := (eventually_gt_atTop 0 |>.and <| SectorTap.eventually_injOn_modO h).exists
  use m, hm, Function.const _ hi
  use 1, one_pos, (h · |>.elim)
  choose m hm hi using hex
  have (i : ι) : NeZero _ := ⟨hm i |>.ne'⟩
  refine (at_of_mask c.le F ht.map _ <| hx.send_exact ν i modO _ |>.toAddMonoidHom).of_factors
    <| ht.finite.mono fun i hf «w» v =>
    hi i hf F Set.mem_range_self «w» <| Set.mem_range_self v

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At F up d x :=
  by
  use ν hx hx.at_exact ht
  intro ha
  apply hasTapMod_of_at F ht.mono c.le hf ha
  simp
