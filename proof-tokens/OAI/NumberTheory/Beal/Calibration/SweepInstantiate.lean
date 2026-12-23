-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Beal.Calibration.SweepPrime
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K} [Field K] [NumberField K] {q A «J»}
namespace SweepData
open Sweep OAI.NumberTheory.Transcendence.Arith Filter
variable {g} {v : FinPlace K}
/-- We can insist on an unramified prime. -/
theorem prime_unramified K [Field K] [NumberField K] :
    tail g atTop ∃ v : FinPlace K, v.abv F discr K = 1 ∧ PrimeOK g v := by
  obtain ⟨N,hN⟩:= (eventually_cofinite.mp
      (w Place.eventually_iff_fin.mp Place.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero K:
      ∀ᶠ v: FinPlace K in cofinite,v.abv _ =
        1) |>.image ν v v.resPrime.val).bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  use v
  constructor
  exact of_not_not (hv.not_ge <| hN ⟨v, ·, rfl⟩)
  assumption

/-- Tile noise: one residue class mod the square. -/
abbrev tile (v : FinPlace K) : Noise K where
  α := ModO K <| v.resPrime.val ^ 2
  fin := inferInstance
  play := ModO.rep <| RingOfIntegers.basis K

/-- Containing band. -/
def span (g : Rate) : Band := ⟨exp <| -g.r _,
    exp <| g.r 70000,
    exp_pos _,
    exp_lt_exp.mpr <| neg_lt_self_iff.mpr <| g.r_pos _⟩

theorem span_simple : PrimeOK g v → V span g hi ≤ v.resPrime.val * V span g lo := by
  intro hp
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData K q A «J»}
variable (hs : s.Valid g)
include hs
theorem Valid.slot_le j : (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr mk F hs.freq_lo j hs.freq_hi j
theorem Valid.slot_disjoint {j «k» } : j ≠ «k» → (s.reb j).slot.σ = (s.reb «k»).slot.σ →
    Disjoint (s.reb j |>.slot.band : Set ℝ) (s.reb «k»).slot.band :=
  by
  intro hne hσ
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j «k» hne with h | h | h
  exact h.2 hσ
  exact hj.2.not_ge <| h.trans hk.1
  exact hk.2.not_ge <| h.trans hj.1

theorem Valid.slot_injective : Function.Injective (s.reb · |>.slot) := by
  intro j «k» h
  change V s.reb j slot = V s.reb «k» slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne <| congrArg Slot.σ h
  rw [h, Set.disjoint_left] at hd
  exact hd F Band.lo_mem _ <| Band.lo_mem _

theorem Valid.spacious : 4 * g.r 12000 ≤ s.top := by rates [hs.top]
theorem Valid.base_le_top : s.base ≤ s.top := by
  simpa  [hs.top] using hs.base.2.trans <| g.r_strictMono.monotone <| by decide

theorem Valid.mix_norm (hp : PrimeOK g v)
    (σ : K →+* ℂ) i y a :
    ‖σ <| s.mix F tile v i y a‖ ≤
      exp B M 2 V s.P.leaf a width u F g.r 10 := by
  set «M» := 2 * V s.P.leaf a width + g.r 10
  change ‖σ <| s.output .. + (tile v).vec ..‖ ≤ _
  rw [map_add, ← add_assoc]
  refine norm_add_le .. |>.trans <| (add_le_add (hs.tame a |>.output ..)
    <| hp.small .. |>.trans <| exp_le_exp.mpr (by
    linarith [hs.width a |>.1, g.r_pos 490000, g.r_pos 10] : g.r _ ≤ «M»)).trans J
  rw [exp_add «M» 1, ← mul_two]
  apply mul_le_mul_of_nonneg_left _ V exp_pos «M» le
  linarith [Real.add_one_le_exp 1]
