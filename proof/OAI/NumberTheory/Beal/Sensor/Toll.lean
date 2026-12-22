module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.ZoomSaturation
public import OAI.NumberTheory.Beal.Sensor.Multiplexing

import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.Profile.Existence

/-! Capacities used in the cost proof. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory

/-! Integrability for the stage radial measures. -/

section
variable [Bose] {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  (I : Sector) (b : ℝ)

theorem μ_ae_pos : ∀ᵐ r ∂(L.μ I b), 0 < r :=
  Filter.Eventually.filter_mono (ae_mono (L.bose.μ_le_logHaar I b)) logHaar_ae_pos

theorem integral_ready {f : ℝ → ℝ} (hf : Radial 0 f) : Integrable f (L.μ I b) := by
  simpa using hf.integrable (μ_ae_pos L I b) (fun _ => L.bose.μ_Ici_lt_top I b)

end

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}

/-- Space taken up by a scalar profile. -/
def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)

theorem len_win [L.WindowLaws] (I : Sector) (hf : Radial 0 f) :
    (L.win I .id 0 f).len = toll L I f := by
  simpa only [up_zero, Probe.cap_zero, sub_zero, LocalModel.μShape_id, toll] using
    L.win_cap_μ (I := I) (S := .id) hf

theorem toll_sub [Bose] (I : Sector) (hf : Radial 0 f) (hg : Radial 0 g) :
    toll L I f - toll L I g = toll L I (fun r => f r - g r) := by
  rw [toll, toll, ← mk_sub, toll]
  exact congrArg _ (funext fun _ =>
    (integral_sub (integral_ready _ _ _ hf) (integral_ready _ _ _ hg)).symm)

section Curve

variable [Bose] {N : ℕ} {c : Curve N}

theorem toll_resid [L.WindowLaws] (p : Cut) (hc : c.Valid) :
    (L.view p .id 0 c.full).defect (L.view p .id 0 c.cap) = toll L p.J c.resid := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      (L.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)),
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl

theorem toll_savings (I : Sector) (hc : c.Valid) :
    ∑ j, (toll L I (listen (c.level j) (c.slope j) c.full) -
      toll L I (listen (c.level j) (c.slope j) (c.comp j))) =
      toll L I c.resid := by
  have hf j := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hg j := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  simp only [toll_sub L I (hf _) (hg _)]
  unfold toll
  rw [← mk_sum]
  congr 1
  funext k
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr => hc.sum_savings hr)
  · exact fun j _ => (integral_ready _ _ _ (hf j)).sub (integral_ready _ _ _ (hg j))

end Curve

theorem slot_defect [L.WindowLaws] (p : Cut) (hf : Window 0 f) (hg : Window 0 g) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  have hi : Integrable (fun r => f r - g r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (fun r => max (f r - g r) 0) logHaar := hi.sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hp, Shape.card_id, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left (integral_mono hp hi.abs ?_) measureReal_nonneg
  exact fun _ => max_le (le_abs_self _) (abs_nonneg _)

end OAI.NumberTheory.Beal.Sensor

/-!
# Hinge reading on common seed

The bound
`ScaledModel.win_seed` is in fact equality by the general defect bound.
The only error, the seed shortfall, vanishes under zoom.
-/

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Asymptotic Filter Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [Bose]

variable {b : L.I → ℝ} (hb : ∃ g > 0, ∀ i, L.b i = g * b i)

include hb

variable [L.WindowLaws]

theorem win_seed (I : Sector) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (σ : F →+* L.B)
    (h : ℝ) {s : ℝ} (hs : 0 < s) :
    let P := L.win I .id 0 (fun r => max 0 (h - s / r))
    P.len ≤
      (P.read (fun j x => L.red j (σ (Seed.value F x))) :
        Read L.series (fun j => Env.atom I (Seed (b j.1)))).cost := by
  let d i := Seed.loss v.resPrime h (b i) (s / L.b i)
  have h0 : Asymptotic.pack L.u (LocalModel.U L.B) (fun i => const _ (d i)) = 0 := by
    rw [pack_const]
    refine (congrArg (outer L.u (LocalModel.U L.B)) (mk_eq_zero.mpr ?_)).trans (map_zero _)
    obtain ⟨g, hg, hbg⟩ := hb
    have beq i : L.b i / g = b i := by rw [hbg, mul_div_cancel_left₀ _ hg.ne']
    have bt : Tendsto b L.u atTop := (L.tendsto_b.atTop_div_const hg).congr beq
    refine Bose.tends_seed_loss _ _ bt (div_pos hs hg) (.of_forall fun i => le_of_eq ?_)
    rw [← beq]
    have hp := L.b_pos i
    field_simp
  dsimp only
  rw [win_hinge hs, up_zero,
    ← Read.pack_read (A := fun i _ => Env.atom I (Seed (b i)))
      (f := fun i k x => (L.lab i).red k (σ (Seed.value F x)))
      _ (.of_forall fun _ => .of_forall fun _ => Env.typed_atom),
    ← add_zero (Read.cost _), ← h0,
    Probe.len_pack, Read.cost_pack, ← pack_add]
  refine monotone_pack fun i => ?_
  simpa only [Probe.cap_zero] using (L.lab i).bose.ask_seed I h (b i) σ (div_pos hs (L.b_pos i))

end OAI.NumberTheory.Beal.ScaledModel
