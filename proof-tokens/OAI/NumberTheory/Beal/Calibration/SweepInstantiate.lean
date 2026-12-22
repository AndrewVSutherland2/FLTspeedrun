-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Beal.Calibration.SweepPrime
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
open Sweep OAI.NumberTheory.Transcendence.Arith Filter
variable {g : Rate} {v : FinPlace K}
/-- We can insist on an unramified prime. -/
theorem prime_unramified K [Field K] [NumberField K] :
    ∀ᶠ g in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ PrimeOK g v := by
  obtain ⟨N, hN⟩ := ((eventually_cofinite.mp (Place.eventually_iff_fin.mp <| Place.eventually_one
      <| Int.cast_ne_zero.mpr <| discr_ne_zero K : ∀ᶠ v : FinPlace K in cofinite, v.abv _ =
        1)).image fun v => v.resPrime.val).bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  use v
  constructor
  exact of_not_not fun h' => hv.not_ge <| hN ⟨v, h', rfl⟩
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

theorem span_simple (hp : PrimeOK g v) : (span g).hi ≤ v.resPrime.val * (span g).lo := by
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}
theorem Valid.slot_le (hs : s.Valid g) j : (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr ⟨hs.freq_lo j, hs.freq_hi j⟩
theorem Valid.slot_disjoint (hs : s.Valid g) {j k } (hne : j ≠ k)
    (hσ : (s.reb j).slot.σ = (s.reb k).slot.σ) :
    Disjoint ((s.reb j).slot.band : Set ℝ) (s.reb k).slot.band := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j k hne with h | h | h
  exact h.2 hσ
  exact hj.2.not_ge <| h.trans hk.1
  exact hk.2.not_ge <| h.trans hj.1

theorem Valid.slot_injective (hs : s.Valid g) : Function.Injective fun j => (s.reb j).slot := by
  intro j k h
  change (s.reb j).slot = (s.reb k).slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne <| congrArg Slot.σ h
  rw [h, Set.disjoint_left] at hd
  exact hd (Band.lo_mem _) <| Band.lo_mem _

theorem Valid.spacious (hs : s.Valid g) : 4 * g.r 12000 ≤ s.top := by rates [hs.top]
theorem Valid.base_le_top (hs : s.Valid g) : s.base ≤ s.top := by
  simpa  [hs.top] using hs.base.2.trans <| g.r_strictMono.monotone <| by decide

theorem Valid.mix_norm (hs : s.Valid g) (hp : PrimeOK g v)
    (σ : K →+* ℂ) i y a :
    ‖σ <| s.mix (tile v) i y a‖ ≤
      exp (2 * (s.P.leaf a).width + (g.r 10 + 1)) := by
  set M := 2 * (s.P.leaf a).width + g.r 10
  change ‖σ <| s.output .. + (tile v).vec ..‖ ≤ _
  rw [map_add, ← add_assoc]
  refine (norm_add_le ..).trans <| (add_le_add ((hs.tame a).output ..)
    <| (hp.small ..).trans <| exp_le_exp.mpr (by
    linarith [(hs.width a).1, g.r_pos 490000, g.r_pos 10] : g.r _ ≤ M)).trans ?_
  rw [exp_add M 1, ← mul_two]
  apply mul_le_mul_of_nonneg_left _ (exp_pos M).le
  linarith [Real.add_one_le_exp 1]
end SweepData
end OAI.NumberTheory.Beal.Calibration
