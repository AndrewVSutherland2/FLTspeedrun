-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepInstantiate
import OAI.NumberTheory.Beal.SectorTap.Sweep

noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q A «J»}
namespace SweepData
open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter
variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData K q A «J»} {g}
  {ι} {«u» : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
  (L : Series «u») {v}
def residual (hs : s.Valid g) :
    Residual s.B s.depth (ν a 2 * V s.P.leaf a width) s.len := .«mk» s.rank s.lo hs.diag (fun σ a
      b h => hs.tri σ a b h |>.imp_right fun mk hr hd => mk hr max_le_max_left _ hd)
          (μ σ a hs.len .. |>.1) hs.norm_sq

omit [DecidableEq A] [Fintype «J»] [Fact _] in
theorem basal_supply n {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine V Read.tapMod_le_tap Res s.context_typed trans <| Read.le_iff.mpr names «W» y hy J
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr mk hy.1 hy.2.map _

theorem noiseBound (hs : s.Valid g) (hp : PrimeOK g v)
    d «R» (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ «R») (hr : 2 * g.r 510000 ≤ «R»)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound F tile v L (d^2) <| d * g.r 12000 * «R» * exp (-d/4) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup.mp <| h.2 i <| Finset.mem_univ _
    exact (V World.sees_tapMod Res s.context_typed mp <| ha a <| Finset.mem_univ _).2
  bound := by
    let e := d * g.r 12000 * «R» * exp (-d/4)
    rw [(by
      simp [entropy, mul_add, mul_assoc] : s.entropy _ e =
        ∑ _i : Fin q, (s.P.angle.ω *
          S a C F s.depth a s.base * (s.vol a + d^2) + Fintype.card A * e)), map_sum]
    let «B» i: s.OnBoth _ L:= Finset.univ.sup ν a Read.tapMod s.P.angle.cut s.base 0
        (s.mix F tile v i · a)
    refine Read.bound_finset_sup («S» := «B») J |>.mono le_rfl
      <| Finset.sup_le μ _ _ Finset.sup_le μ _ _ basal_supply L _
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L F residual hs  J
      hs.base_nonneg hs.base.2 (ν a mk F s.base_le_depth a hs.depth_le a)
      hdr J _ (k s.context_typed ..) J
    change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
    linarith  [s.P.angle.all_hi, s.P.angle.all_lo]
    intro a
    obtain ⟨ha, hb⟩ := hs.width a
    constructor
    linarith  [ha, g.r_pos 490000]
    linarith
    exact names σ a x hs.mix_norm hp .. |>.trans <| exp_le_exp.mpr <| add_le_add le_rfl hd
