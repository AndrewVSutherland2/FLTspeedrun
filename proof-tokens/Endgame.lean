-- Revised for ShortFLT9.
import Height
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import Factor
set_option autoImplicit false
namespace OAI.NumberTheory.Beal
/-- The sole input from the diagonal argument is the four-terminal obstruction. -/
theorem flt_of_noCrossing (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) :
    FermatLastTheorem := by
  apply FermatLastTheorem.of_odd_primes
  intro p hp ho
  rcases (by
    have := hp.two_le
    obtain ⟨⟩ := ho
    omega : p = 3 ∨ 5 ≤ p) with rfl | h
  exact fermatLastTheoremThree
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb _ hg eq
  have ab : (a^p).Coprime <| b^p
  apply Nat.coprime_of_dvd
  intro q hq qa qb
  exact hq.not_dvd_one <| hg ▸ by
    rw [Finset.dvd_gcd_iff]
    simp [hq.dvd_of_dvd_pow qa, hq.dvd_of_dvd_pow qb, hq.dvd_of_dvd_pow <| eq ▸ dvd_add qa qb]
  replace ha := Nat.pos_of_ne_zero ha
  replace hb := Nat.pos_of_ne_zero hb
  exact no_small_fermat ha hb hp h eq (Cyclic.Fiber.fermat_bound (Cyclic.global_of_spectral
    (Spectral.inequality hc) Cyclic.localBridge) ha hb ab eq.symm h) ab
end OAI.NumberTheory.Beal
