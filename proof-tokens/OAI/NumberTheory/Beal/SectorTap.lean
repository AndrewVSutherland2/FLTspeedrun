-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.SectorTap.Interpolation

noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {c : Cut} {d : ℝ}
namespace World
variable {W : World L} {x : W.Val (fun _ => 𝓞 K)}
theorem HasTapMod.at_exact (hx : W.HasTapMod c d 0 x) (ht : W.Typed c.J x) : W.At (up d) x := by
  have hex i : ∃ m , 0 < m ∧
      ((Set.range <| x i).Finite → Set.InjOn ..)
  by_cases h : (Set.range <| x i).Finite
  obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and <| SectorTap.eventually_injOn_modO h).exists
  use m, hm, fun _ => hi
  use 1, one_pos, fun h' => (h h').elim
  choose m hm hi using hex
  have (i : ι) : NeZero _ := ⟨(hm i).ne'⟩
  refine (at_of_mask c.le (ht.map _) <| hx.send_exact fun i => (modO _).toAddMonoidHom).of_factors
    <| ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) <| Set.mem_range_self v

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At (up d) x :=
  by
  use fun hx => hx.at_exact ht
  intro ha
  apply hasTapMod_of_at (ht.mono c.le) hf ha
  simp
end World
end OAI.NumberTheory.Beal.ProbeCalculus
