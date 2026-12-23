-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Beal.Calibration.SweepPrime
noncomputable section
open NumberField Real  
namespace OAI.NumberTheory.Beal.Calibration
variable {«K»} [Field «K»] [NumberField «K»] {q A «J»}
namespace SweepData
open Sweep OAI.NumberTheory.Transcendence.Arith Filter
variable {g} {v : FinPlace «K»}

/-- Tile noise: one residue class mod the square. -/
abbrev tile (v : FinPlace «K») : Noise «K» where
  α := ModO «K» <| v.resPrime.val ^ 2
  play := ModO.rep <| RingOfIntegers.basis «K»

/-- Containing band. -/
def span (g : Rate) : Band := ⟨exp <| - _,
    exp <| g.r 70000,
    exp_pos _,
    exp_lt_exp.mpr p neg_lt_self_iff.mpr g.r_pos _⟩

theorem span_simple : PrimeOK g v → V span g hi ≤ v.resPrime.val * V span g lo := by
  intro hp
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype «J»]
  {s : SweepData «K» q A «J»}
  (hs : s.Valid g)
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
  have := hs.slot_disjoint hne <| congrArg Slot.σ h
  rw [h, Set.disjoint_left] at this
  exact this F Band.lo_mem _ <| Band.lo_mem _
theorem Valid.base_le_top : s.base ≤ s.top := by
  simpa  [hs.top] using hs.base.2.trans p g.r_strictMono.monotone by decide

theorem Valid.mix_norm (hp : PrimeOK g v)
    (σ : «K» →+* ℂ) i y a :
    ‖σ <| s.mix F tile v i y a‖ ≤
      exp B M 2 V s.P.leaf a width u F g.r 10 := by
  set «M» := 2 * V s.P.leaf a width + g.r 10
  change ‖σ <| s.output .. + (tile v).vec ..‖ ≤ _
  rw [map_add, ← add_assoc]
  refine norm_add_le .. K trans (add_le_add (hs.tame a |>.output ..)
    <| hp.small .. K trans exp_le_exp.mpr (by
    linarith [hs.width a |>.1, g.r_pos 490000, g.r_pos 10] :  _ ≤ «M»)).trans J
  rw [exp_add «M» , ← mul_two]
  apply mul_le_mul_of_nonneg_left _ V exp_pos «M» le
  linarith [Real.add_one_le_exp 1]
