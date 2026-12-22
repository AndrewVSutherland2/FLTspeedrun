-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Beal.Degree.Rear
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real
theorem ScaledModel.rate {K } [Field K] [NumberField K]
    {v : FinPlace K} {κ } (L : ScaledModel v κ) : Degree.Rate L.u L.lab L.b := by
  obtain ⟨C,hC⟩ := exists_gt <| κ * -log _
  use L.tendsto_b, C
  filter_upwards [(L.tendsto_bt.mul_const _).eventually <| ge_mem_nhds hC] with i hi
  rwa [← map_natCast L.emb, L.av_emb, log_rpow <| v.abv.pos <| Nat.cast_ne_zero.mpr
    v.resPrime.prop.ne_zero, ← mul_neg, ← mul_assoc]
end OAI.NumberTheory.Beal
