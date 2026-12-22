module

public import Mathlib.NumberTheory.FLT.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing

import Factor
import Height
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import OAI.NumberTheory.Beal.SpectralBound.Inequality

set_option autoImplicit false

namespace OAI.NumberTheory.Beal

/-- The sole input from the diagonal argument is the four-terminal obstruction. -/
public theorem flt_of_noCrossing (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) :
    FermatLastTheorem := by
  -- Mathlib reduces to odd primes and supplies the exponent-three case.
  refine FermatLastTheorem.of_odd_primes fun p hp ho => ?_
  rcases eq_or_ne p 3 with rfl | h3
  · exact fermatLastTheoremThree
  have h := hp.five_le_of_ne_two_of_ne_three (hp.mod_two_eq_one_iff_ne_two.mp
    (Nat.odd_iff.mp ho)) h3

  -- In a primitive triple, a prime dividing both a and b would divide c as well.
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun a b c ha hb _ hg eq => ?_
  have ab : (a^p).Coprime (b^p) := by
    refine Nat.coprime_of_dvd fun q hq qa qb => ?_
    have qc : q ∣ c^p := eq ▸ Nat.dvd_add qa qb
    have hd : q ∣ Finset.gcd {a,b,c} id := by
      refine Finset.dvd_gcd ((Finset.forall_mem_insert _ _ _).2 ⟨hq.dvd_of_dvd_pow qa,
        (Finset.forall_mem_insert _ _ _).2 ⟨hq.dvd_of_dvd_pow qb, ?_⟩⟩)
      exact fun x hx => (Finset.eq_of_mem_singleton hx).symm ▸ hq.dvd_of_dvd_pow qc
    exact hq.not_dvd_one (hg ▸ hd)

  -- Height bounds the common power c^p. Factor excludes every case below that bound.
  replace ha := Nat.pos_of_ne_zero ha
  replace hb := Nat.pos_of_ne_zero hb
  exact no_small_fermat ha hb hp h eq
    (Cyclic.Fiber.fermat_bound (Spectral.inequality hc) ha hb ab eq.symm h) ab

end OAI.NumberTheory.Beal
