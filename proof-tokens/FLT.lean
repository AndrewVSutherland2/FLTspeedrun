-- Revised for ShortFLT9 (from Endgame.lean).
import Height
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import Factor
-- See FLT/Terms.lean for the complete term abbreviation key.
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
/-- Fermat's Last Theorem for all natural exponents greater than two. -/
theorem _root_.fermatLastTheorem : FermatLastTheorem := by
  have hc : NoCrossing := by
    constructor
    intro crossing
    have h :=
        @PatchImpliesCompression.assemblyStep (@HasPanelCert.assemblyStep HasNames.assemblyStep)
      HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
        <| CrossingImpliesPatch.assemblyStep crossing
    exact diagonal_impossible Host.assemblyStep
      (@CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep HasMeso.assemblyStep h)
        <| Recut.assemblyStep h
  apply FermatLastTheorem.of_odd_primes
  intro p hp ho
  rcases (by
    have := hp.two_le
    obtain ⟨⟩ := ho
    omega : p = 3 ∨ 5 ≤ p) with rfl | h
  exact fermatLastTheoremThree
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb _ hg eq
  have ab : a^p |>.Coprime <| b^p
  apply Nat.coprime_of_dvd
  intro q hq qa qb
  exact hq.not_dvd_one <| hg ▸ by
    rw [Finset.dvd_gcd_iff]
    simp [hq.dvd_of_dvd_pow qa, hq.dvd_of_dvd_pow qb, hq.dvd_of_dvd_pow <| eq ▸ dvd_add qa qb]
  replace ha := Nat.pos_of_ne_zero ha
  replace hb := Nat.pos_of_ne_zero hb
  exact no_small_fermat ha hb hp h eq
      (Cyclic.Fiber.fermat_bound G Cyclic.global_of_spectral F Spectral.inequality hc
      Cyclic.localBridge ha hb ab eq.symm h) ab
