module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.SweepInstantiate
public import OAI.NumberTheory.Beal.SectorTap.Sweep

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.SectorTap.Exact

public noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
variable (L : Series u) {v : FinPlace K}

private def residual (hs : s.Valid g) :
    Residual s.B s.depth (fun a => 2 * (s.P.leaf a).width) s.len where
  rank := s.rank
  lo := s.lo
  diag := hs.diag
  tri := fun σ a b h => (hs.tri σ a b h).imp_right fun ⟨hr, hd⟩ => ⟨hr, max_le_max_left _ hd⟩
  nonneg := fun σ a => (hs.len σ a).1
  norm_sq := hs.norm_sq

omit [DecidableEq A] [Fintype J] [Fact (¬ CountableInterFilter u.toFilter)] in
private theorem basal_supply (n : Noise K) {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine (Read.tapMod_le_tap (s.context_typed n f)).trans (Read.le_iff.mpr fun W y hy => ?_)
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr ⟨hy.1, hy.2.map (fun _ => f)⟩

private theorem resPrime_ne (v : FinPlace K) : NeZero v.resPrime.val :=
  ⟨v.resPrime.property.ne_zero⟩

attribute [local instance] resPrime_ne

theorem noiseBound (hs : s.Valid g) (hp : PrimeOK g v)
    (d R : ℝ) (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ R) (hr : 2 * g.r 510000 ≤ R)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound (tile v) L (d^2) (d * g.r 12000 * R * exp (-d/4)) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup.mp (h.2 i (Finset.mem_univ _))
    exact ((World.sees_tapMod (s.context_typed _ _)).mp (ha a (Finset.mem_univ _))).2
  bound := by
    let e := d * g.r 12000 * R * exp (-d/4)
    have he : s.entropy (d^2) e =
        ∑ _i : Fin q, (s.P.angle.ω *
          (∑ a, (s.depth a - s.base) * (s.vol a + d^2)) + Fintype.card A * e) := by
      simp [entropy, mul_add, mul_assoc]
    rw [he, map_sum]
    let B (i : Fin q) : s.OnBoth (tile v) L := Finset.univ.sup fun a =>
      Read.tapMod s.P.angle.cut s.base 0 (fun y => s.mix (tile v) i y a)
    refine (Read.bound_finset_sup (S := B) ?_).mono le_rfl
      (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => basal_supply L _)
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L (residual hs) (c := s.P.angle.cut) ?_
      hs.base_nonneg hs.base.2 (fun a => ⟨s.base_le_depth a, hs.depth_le a⟩)
      hdr ?_ _ (fun _ => s.context_typed _ _) ?_
    · change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
      exact (sub_le_sub s.P.angle.all_hi s.P.angle.all_lo).trans (by norm_num)
    · intro a
      obtain ⟨ha, hb⟩ := hs.width a
      exact ⟨mul_nonneg zero_le_two ((g.r_pos _).le.trans ha),
        (mul_le_mul_of_nonneg_left hb zero_le_two).trans hr⟩
    · exact fun σ a x => (hs.mix_norm hp σ i x a).trans (exp_le_exp.mpr (add_le_add le_rfl hd))

end SweepData
end OAI.NumberTheory.Beal.Calibration
