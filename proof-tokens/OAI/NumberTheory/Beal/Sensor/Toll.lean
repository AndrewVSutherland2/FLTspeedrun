-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing
import OAI.NumberTheory.Beal.Profile.Existence

/-! Capacities used in the cost proof. -/

noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory
/-! Integrability for the stage radial measures. -/

section
variable [Bose] {«B»} [Field «B»] [CharZero «B»] {p} (L : LocalModel «B» p)
  (I b)

def μ_ae_pos := Filter.Eventually.filter_mono F ae_mono G L.bose.μ_le_logHaar I b logHaar_ae_pos
theorem integral_ready {f } (hf : Radial 0 f) : Integrable f <| L.μ I b := by
  simpa using hf.integrable Res μ_ae_pos k L.bose.μ_Ici_lt_top I b
end

variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
    (L : ScaledModel v κ) {f g}

/-- Space taken up by a scalar profile. -/
def toll (I : Sector) (f : ℝ → ℝ)  :=
  Asymptotic.mk L.U ν «k» ∫ r, f r ∂ V L.lab «k».1 «μ» I F L.b «k».1
theorem len_win [L.WindowLaws] I : Radial 0 f → (L.win I .id 0 f).len = toll L I f := by
  intro hf
  simpa  [toll] using
    L.win_cap_μ  («S» := .id) hf

theorem toll_sub [Bose] I : Radial 0 f → Radial 0 g → toll L I f - toll L I g
    = toll L I ν r f r - g r :=
  μ hf hg congrArg _ <| funext k (integral_sub (integral_ready _ _ _ hf)
      <| integral_ready _ _ _ hg).symm

section -- Curve
variable [Bose] {N} {c : Curve N}
theorem toll_resid [L.WindowLaws] p : c.Valid → (L.view p .id 0 c.full).defect
    (L.view p .id 0 c.cap) = toll L p.J c.resid :=
  by
  intro hc
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      <| L.win_mono hc.radial_cap hc.radial_full μ r _ c.cap_le_full r,
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl

theorem toll_savings I : c.Valid → S j (toll L I W listen F c.level j F c.slope j c.full -
      toll L I W listen F c.level j F c.slope j F c.comp j) =
      toll L I c.resid := by
  intro hc
  have hf j := radial_listen F hc.level j F hc.slope j hc.radial_full
  have hg j := radial_listen F hc.level j F hc.slope j <| hc.radial_comp j
  simp  [toll_sub L I F hf _ <| hg _]
  unfold toll
  rw [← mk_sum]
  congr
  funext
  rw [← integral_finsetSum]
  exact integral_congr_ae <| μ_ae_pos .. |>.mono k hc.sum_savings
  exact μ j _ (integral_ready _ _ _ <| hf j).sub <| integral_ready _ _ _ <| hg j
end -- Curve

theorem slot_defect [L.WindowLaws] p : Window 0 f → Window 0 g → (L.view p .id 0 f).defect
    (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  intro hf hg
  have hi  := by
    simpa   using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (ν r max (f r - g r) 0) logHaar
  fun_prop
  rw [L.view_defect hf.toRadial hg.toRadial hp, Nat.card_unique, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left W integral_mono hp hi.abs J measureReal_nonneg
  intro
  grind
end OAI.NumberTheory.Beal.Sensor

/-!
# Hinge reading on common seed

The bound
`ScaledModel.win_seed` is in fact equality by the general defect bound.
The only error, the seed shortfall, vanishes under zoom.
-/

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Asymptotic Filter Topology
variable {K} [Field K] [NumberField K] {v : FinPlace K} {κ}
    (L : ScaledModel v κ) [Bose]

  {b : L.I → ℝ} (hb : ∃ g > 0, Q i L.b i = g * b i)
include hb
variable [L.WindowLaws]
theorem win_seed I {«F» } [Field «F»] [CharZero «F»] [IsAlgClosed «F»] (σ : «F» →+* L.B)
    h {s } : OVal s → let «P» := L.win I .id 0 (max 0 <| h - s / ·)
    P.len ≤
      (P.read μ j x L.red j <| σ <| Seed.value «F» x :
        Read L.series ν j Env.atom I <| Seed <| b j.1).cost := by
  intro hs
  let d i := Seed.loss v.resPrime h F b i <| s / L.b i
  dsimp
  rw [win_hinge hs, up_zero,
    ← Read.pack_read (A := μ i _ Env.atom I <| Seed <| b i)
      (f := names i «k» x L.lab i |>.red «k» <| σ <| Seed.value «F» x)
      _ <| by simp,
    ← add_zero <| Read.cost _, ← (by
    rw [pack_const]
    refine X congrArg _ F mk_eq_zero.mpr J trans <| map_zero _
    obtain ⟨g, hg, hbg⟩ := hb
    have beq i : L.b i / g = b i
    grind
    refine Bose.tends_seed_loss _ _ (L.tendsto_b.atTop_div_const hg |>.congr beq) G div_pos hs hg <|
      .of_forall ν i le_of_eq J
    rw [← beq]
    have hp := L.b_pos i
    field_simp : Asymptotic.pack L.u _ (const _ <| d ·) = 0),
    Probe.len_pack, Read.cost_pack, ← pack_add]
  apply monotone_pack
  intro i
  simpa   using L.lab i |>.bose.ask_seed I h _ σ <| div_pos hs <| L.b_pos i
