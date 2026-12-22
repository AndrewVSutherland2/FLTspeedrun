import Mathlib.Algebra.Colimit.TensorProduct
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Order.Zorn
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LinearDisjoint
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.WittVector.StructurePolynomial
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-!
# Shorter proofs of library theorems

Each theorem here has the statement of a library theorem and a proof that needs less of
the library: descent in the integers for the exponents 3 and 4, and short arguments from
analysis and algebra for the others. `compact_base` uses these proofs in place of the
library's.
-/

namespace ShortFLT.Library

-- Instance search otherwise proves simple facts about number fields through flatness.
attribute [-instance] Module.FaithfullyFlat.faithfulSMul Module.Flat.isTorsionFree
  Module.Flat.instOfIsDedekindDomainOfIsTorsionFree
section
theorem lat (n : ℕ) : ∀ s m : ℤ, s.natAbs = n → 0 < s → s % 2 = 1 → s ∣ m^2+3 →
    ∃ a b : ℤ, a^2+3*b^2 = s ∧ s ∣ a + b*m := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro s m hn h0 h2 hd
  by_cases h1 : s = 1
  · exact ⟨1, 0, by simp [h1], by simp [h1]⟩
  obtain ⟨r, j, hr, hr2, hl, hu⟩ : ∃ r j : ℤ, m = r + s*j ∧ r % 2 = 0 ∧ -s < r ∧ r < s := by
    have e := Int.emod_add_mul_ediv m s
    have := Int.emod_nonneg m h0.ne'
    have := Int.emod_lt_of_pos m h0
    by_cases h : m % s % 2 = 0
    · exact ⟨m % s, m / s, e.symm, h, by lia, by lia⟩
    · exact ⟨m % s - s, m / s + 1, by linear_combination (norm := grind only) -e, by lia, by lia, by
            lia⟩
  subst hr
  obtain ⟨t, ht⟩ : s ∣ r^2+3 := by
    obtain ⟨c, hc⟩ := hd; exact ⟨c - 2*r*j - s*j^2, by linear_combination (norm := grind only) hc⟩
  have t0 : 0 < t := (mul_pos_iff_of_pos_left h0).1 (ht ▸ by positivity)
  have ts : t < s := by
    have : 1 < s := by lia
    have : 2 < s := by lia
    have := mul_nonneg (show 0 ≤ s-1-r by lia) (show 0 ≤ s-1+r by lia)
    exact lt_of_mul_lt_mul_left (a := s) (by grind) h0.le
  have t2 : t % 2 = 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, r = 2*q := ⟨r/2, by lia⟩
    by_contra h
    obtain ⟨w, rfl⟩ : ∃ w, t = 2*w := ⟨t/2, by lia⟩
    have : 2*(2*q^2) + 3 = 2*(s*w) := by linear_combination (norm := grind only) ht
    lia
  obtain ⟨a, b, hN, k, hk⟩ := ih _ (by lia) t (-r) rfl t0 t2 ⟨s, by
        linear_combination (norm := grind only) ht⟩
  refine ⟨r*k+b*s, -k, ?_, b - k*j, by grind only⟩
  have : a = t*k + b*r := by linear_combination (norm := grind only) hk
  subst this
  apply mul_left_cancel₀ t0.ne'
  linear_combination (norm := grind only) s*hN + (t*k^2-b^2*s)*ht

theorem step (s S a b m x y c d e : ℤ) (h0 : s ≠ 0) (hN : a^2+3*b^2 = s) (hc : a+b*m = s*c)
    (hx : x^2+3*y^2 = s*S) (hd : x+y*m = s*S*d) (he : m^2+3 = s*S*e) :
    ∃ p q d, x = a*p-3*b*q ∧ y = a*q+b*p ∧ p^2+3*q^2 = S ∧ p+q*m = S*d := by
  have hp : s*(S*d*a-y*m*c+y*b*S*e) = x*a+3*y*b := by
    linear_combination (norm := grind only) -a*hd + y*m*hc - y*b*he
  have hq : s*(y*c-S*d*b) = y*a-x*b := by linear_combination (norm := grind only) b*hd - y*hc
  refine ⟨S*d*a-y*m*c+y*b*S*e, y*c-S*d*b, d*a+y*b*e-d*b*m, ?_, ?_, ?_, by grind only⟩
  · apply mul_left_cancel₀ h0; linear_combination (norm := grind only) -x*hN - a*hp+3*b*hq
  · apply mul_left_cancel₀ h0; linear_combination (norm := grind only) -y*hN - a*hq-b*hp
  · apply mul_left_cancel₀ (mul_ne_zero h0 h0)
    generalize S*d*a-y*m*c+y*b*S*e = p at *
    generalize y*c-S*d*b = q at *
    linear_combination (norm := grind only) (s*p+x*a+3*y*b)*hp + 3*(s*q+y*a-x*b)*hq +
        (x^2+3*y^2)*hN + s*hx

theorem K (u v s : ℤ) (h : u^2+3*v^2 = s^3) (hc : IsCoprime u v) (h2 : s % 2 = 1) :
    ∃ a b, u = a*(a^2-9*b^2) ∧ v = 3*b*(a^2-b^2) ∧ a^2+3*b^2 = s := by
  have h0 : 0 < s := by
    by_contra H
    have : s^3 < 0 := Odd.pow_neg (by decide) (by lia)
    exact this.not_ge (h ▸ by positivity)
  obtain ⟨w, z, hw⟩ : IsCoprime v (s^3) := by
    obtain ⟨i, j, hij⟩ := hc.symm.pow_right (n := 2)
    exact ⟨i - 3*j*v, j, by linear_combination (norm := grind only) hij - j*h⟩
  obtain ⟨e, he⟩ : ∃ e, (-u*w)^2+3 = s*(s*s)*e :=
    ⟨w^2 + 3*z*(1+v*w), by linear_combination (norm := grind only) w^2*h - 3*(1+v*w)*hw⟩
  obtain ⟨a, b, hN, c, hab⟩ := lat _ s (-u*w) rfl h0 h2 ⟨s*s*e, by
        linear_combination (norm := grind only) he⟩
  obtain ⟨p, q, d, rfl, rfl, h1, h3⟩ := step s (s*s) a b _ u v c (u*z) e h0.ne' hN hab
    (by linear_combination (norm := grind only) h) (by
          linear_combination (norm := grind only) -u*hw) he
  obtain ⟨p, q, d, rfl, rfl, h1, h3⟩ := step s s a b _ p q c d (s*e) h0.ne' hN hab
    h1 h3 (by linear_combination (norm := grind only) he)
  obtain ⟨p, q, d, rfl, rfl, h1, h3⟩ := step s 1 a b _ p q c d (s*s*e) h0.ne' hN hab
    (by linear_combination (norm := grind only) h1) (by linear_combination (norm := grind only) h3)
        (by linear_combination (norm := grind only) he)
  have hq : q = 0 := by
    have := sq_nonneg p
    have := sq_nonneg q
    exact pow_eq_zero_iff two_ne_zero |>.1 (by lia)
  subst hq
  obtain rfl | rfl : p = 1 ∨ p = -1 := by
    obtain h | h := mul_eq_zero.1 (show (p-1)*(p+1) = 0 by
          linear_combination (norm := grind only) h1)
    · left; linear_combination (norm := grind only) h
    · right; linear_combination (norm := grind only) h
  · exact ⟨a, b, by grind only, by grind only, hN⟩
  · exact ⟨-a, -b, by grind only, by grind only, by linear_combination (norm := grind only) hN⟩

theorem cub {a b c : ℤ} (h : IsCoprime a b) (e : a*b = c^3) : ∃ d, a = d^3 :=
  Int.eq_pow_of_mul_eq_pow_odd_left h (by decide) e

theorem D (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → IsCoprime x y → z % 2 = 0 → z ≠ 0 →
    x^3+y^3 ≠ z^3 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x y z hn hc h2 h0 h
  have T : ∀ e f r s k : ℤ, IsCoprime e f → (e+f) % 2 = 1 → 2*e*((f-e)*(f+e)) = r^3 →
      z = r*s*k → e^2 ≤ s → False := by
    intro e f r s k hc ho hr hz hs
    have c1 : IsCoprime (f-e) (f+e) := by
      obtain ⟨i, j, hij⟩ := hc
      obtain ⟨g, hg⟩ : ∃ g, e+f = 2*g+1 := ⟨(e+f)/2, by lia⟩
      -- 1 = combination of 2e,2f, and f+e odd
      refine ⟨g*(i-j), 1 - g*(i+j), ?_⟩
      linear_combination (norm := grind only) hg - 2*g*hij
    have c2 : IsCoprime (2*e) ((f-e)*(f+e)) := by
      obtain ⟨g, hg⟩ : ∃ g, e+f = 2*g+1 := ⟨(e+f)/2, by lia⟩
      have a1 : IsCoprime e (f-e) := by
        obtain ⟨i, j, hij⟩ := hc; exact ⟨i+j, j, by linear_combination (norm := grind only) hij⟩
      have a2 : IsCoprime e (f+e) := by
        obtain ⟨i, j, hij⟩ := hc; exact ⟨i-j, j, by linear_combination (norm := grind only) hij⟩
      have b1 : IsCoprime 2 (f-e) := ⟨e-g, 1, by linear_combination (norm := grind only) hg⟩
      have b2 : IsCoprime 2 (f+e) := ⟨-g, 1, by linear_combination (norm := grind only) hg⟩
      exact (b1.mul_left a1).mul_right (b2.mul_left a2)
    obtain ⟨α, ha⟩ := cub c2 hr
    obtain ⟨t, ht⟩ := cub c2.symm (by rw [mul_comm]; exact hr)
    obtain ⟨β, hb⟩ := cub c1 ht
    obtain ⟨γ, hg⟩ := cub c1.symm (by rw [mul_comm]; exact ht)
    have hα : α ≠ 0 := by
      rintro rfl
      have : r = 0 := pow_eq_zero_iff (three_ne_zero) |>.1 (by rw [← hr, ha]; ring)
      exact h0 (by rw [hz, this]; ring)
    have e2 : α % 2 = 0 := by
      by_contra H
      have := (Int.odd_iff.2 (by lia : α % 2 = 1)).pow (n := 3)
      rw [← ha, Int.odd_iff] at this; lia
    obtain ⟨w, rfl⟩ : ∃ w, α = 2*w := ⟨α/2, by lia⟩
    have hw : w^3 ≠ 0 := pow_ne_zero _ (by rintro rfl; exact hα rfl)
    have he : e = 4*w^3 := mul_left_cancel₀ two_ne_zero (by
          linear_combination (norm := grind only) ha)
    have hs2 : 1 < s := by rw [he] at hs; have := sq_pos_of_ne_zero hw; grind
    obtain ⟨l, hl⟩ : 2*w ∣ r := by
      rw [← Int.pow_dvd_pow_iff three_ne_zero, ← hr, ha]; exact Dvd.intro _ rfl
    refine ih (2*w).natAbs ?_ γ (-β) (2*w) rfl ?_ e2 hα (by
          linear_combination (norm := grind only) ha - hg + hb)
    · rw [← hn, hz, hl]
      have hlk : l*k ≠ 0 := by rintro H; exact h0 (by
            rw [hz, hl]; linear_combination (norm := grind only) 2*w*s*H)
      rw [show 2*w*l*s*k = 2*w*(s*(l*k)) by grind only, Int.natAbs_mul (2*w), Int.natAbs_mul s]
      have := Int.natAbs_pos.2 hα; have := Int.natAbs_pos.2 hlk
      have : 1 < s.natAbs := by lia
      exact lt_mul_of_one_lt_right ‹_› (one_lt_mul_of_lt_of_le this ‹_›)
    · rw [hb, hg] at c1
      exact ((IsCoprime.pow_iff three_pos three_pos).1 c1).symm.neg_right
  have hxy : x % 2 = 1 ∧ y % 2 = 1 := by
    have h4 : (x+y) % 2 = 0 := by
      have : Even (x^3+y^3) := by rw [h]; exact (Int.even_iff.2 h2).pow_of_ne_zero (by decide)
      rw [Int.even_add, Int.even_pow' three_ne_zero, Int.even_pow' three_ne_zero, ← Int.even_add,
          Int.even_iff] at this
      exact this
    by_contra H
    obtain ⟨i, j, hij⟩ := hc
    obtain ⟨p, rfl⟩ : ∃ p, x = 2*p := ⟨x/2, by lia⟩
    obtain ⟨q, rfl⟩ : ∃ q, y = 2*q := ⟨y/2, by lia⟩
    have : 2*(i*p+j*q) = 1 := by linear_combination (norm := grind only) hij
    lia
  obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, x = u+v ∧ y = u-v := ⟨(x+y)/2, (x-y)/2, by lia, by lia⟩
  have hc' : IsCoprime u v := by
    obtain ⟨i, j, hij⟩ := hc; exact ⟨i+j, i-j, by linear_combination (norm := grind only) hij⟩
  have odd3 : ∀ s A : ℤ, s^3 = A → A % 2 = 1 → s % 2 = 1 := by
    rintro s _ rfl h
    rw [← Int.odd_iff] at *; exact (Int.odd_pow' three_ne_zero).1 h
  have o1 : (u^2+3*v^2) % 2 = 1 := by
    obtain ⟨g, hg⟩ : ∃ g, u = 2*g+1-v := ⟨(u+v)/2, by lia⟩
    have : u^2+3*v^2 = 2*(2*g^2+2*g-2*g*v-v+2*v^2)+1 := by rw [hg]; grind only
    lia
  obtain ⟨g, hg⟩ : ∃ g, u^2+3*v^2 = 2*g+1 := ⟨(u^2+3*v^2)/2, by lia⟩
  have cb : ∀ r s : ℤ, z^3 = (r*s)^3 → z = r*s := fun r s h => (Odd.strictMono_pow (by
        decide : Odd 3)).injective h
  have cv : IsCoprime u (v^2) := hc'.pow_right
  by_cases h3 : (3:ℤ) ∣ u
  · obtain ⟨w, rfl⟩ := h3
    obtain ⟨i, j, hij⟩ := cv
    have k3 : IsCoprime (3*w) (v^2+3*w^2) := ⟨i-j*w, j, by
          linear_combination (norm := grind only) hij⟩
    have k2 : IsCoprime 2 (v^2+3*w^2) := by
      refine ⟨-(g-v^2-3*w^2), 1, ?_⟩; linear_combination (norm := grind only) hg
    have k9 : IsCoprime (18*w) (v^2+3*w^2) := by
      have := (k2.mul_left k3).mul_left (k3.of_isCoprime_of_dvd_left (Dvd.intro _ rfl))
      rwa [show 2*(3*w)*3 = 18*w by ring] at this
    have hp : (18*w)*(v^2+3*w^2) = z^3 := by linear_combination (norm := grind only) h
    obtain ⟨r, hr⟩ := cub k9 hp
    obtain ⟨s, hs⟩ := cub k9.symm (by rw [mul_comm]; exact hp)
    have os : s % 2 = 1 := odd3 s _ hs.symm (by
      rw [show v^2+3*w^2 = 2*(g-v^2-3*w^2)+1 by linear_combination (norm := grind only) hg]
      exact Int.mul_add_emod_self_left ..)
    obtain ⟨a, b, ha, hb, hN⟩ := K v w s hs (by
      obtain ⟨i, j, hij⟩ := hc'; exact ⟨j, 3*i, by linear_combination (norm := grind only) hij⟩) os
    have hz := cb r s (by rw [← hp, hr, hs]; ring)
    obtain ⟨t, ht⟩ : (3:ℤ) ∣ r := Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨6*w, by rw [← hr]; ring⟩
    subst ht
    refine T b a t s 3 ?_ ?_ ?_ (by rw [hz]; ring) (by
          have := sq_nonneg a; have := sq_nonneg b; lia)
    · obtain ⟨i, j, hij⟩ := hc'
      exact ⟨9*i*(a^2-b^2), j*(a^2-9*b^2), by
            rw [ha, hb] at hij; linear_combination (norm := grind only) hij⟩
    · have : a^2+3*b^2 = 2*(2*b^2-b*a) + (a+b)^2 - 2*b^2 := by ring
      by_contra H
      obtain ⟨g, hg⟩ : ∃ g, b = 2*g-a := ⟨(b+a)/2, by lia⟩
      have : s = 2*(2*a^2+6*g^2-6*g*a) := by rw [← hN, hg]; grind only
      lia
    · exact mul_left_cancel₀ (by decide : (27:ℤ) ≠ 0) (by
            linear_combination (norm := grind only) hr - 18*hb)
  · have k3 : IsCoprime u 3 := ((Int.prime_three.coprime_iff_not_dvd).2 h3).symm
    obtain ⟨i, j, hij⟩ := k3.mul_right cv
    have k1 : IsCoprime u (u^2+3*v^2) := ⟨i-j*u, j, by linear_combination (norm := grind only) hij⟩
    have k2 : IsCoprime 2 (u^2+3*v^2) := ⟨-g, 1, by linear_combination (norm := grind only) hg⟩
    have k9 := k2.mul_left k1
    have hp : (2*u)*(u^2+3*v^2) = z^3 := by linear_combination (norm := grind only) h
    obtain ⟨r, hr⟩ := cub k9 hp
    obtain ⟨s, hs⟩ := cub k9.symm (by rw [mul_comm]; exact hp)
    have os : s % 2 = 1 := odd3 s _ hs.symm o1
    obtain ⟨a, b, ha, hb, hN⟩ := K u v s hs hc' os
    have hz := cb r s (by rw [← hp, hr, hs]; ring)
    refine T a (3*b) (-r) s (-1) ?_ ?_ (by linear_combination (norm := grind only) -hr + 2*ha) (by
          rw [hz]; ring) (by have := sq_nonneg a; have := sq_nonneg b; lia)
    · refine IsCoprime.mul_right ?_ ?_
      · exact k3.of_isCoprime_of_dvd_left ⟨_, ha⟩
      · obtain ⟨i, j, hij⟩ := hc'
        exact ⟨i*(a^2-9*b^2), 3*j*(a^2-b^2), by
              rw [ha, hb] at hij; linear_combination (norm := grind only) hij⟩
    · by_contra H
      obtain ⟨g, hg⟩ : ∃ g, a = 2*g-3*b := ⟨(a+3*b)/2, by lia⟩
      have : s = 2*(2*g^2-6*g*b+6*b^2) := by rw [← hN, hg]; grind only
      lia

theorem flt3 : FermatLastTheoremFor 3 := by
  apply fermatLastTheoremFor_iff_int.2
  intro a b c ha hb hc h
  have g0 : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', b', hco, hab⟩ : ∃ a' b' : ℤ, IsCoprime a' b' ∧ a = Int.gcd a b * a'
      ∧ b = Int.gcd a b * b' := by
    refine ⟨a / Int.gcd a b, b / Int.gcd a b, ?_, ?_, ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd g0)
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm
  generalize Int.gcd a b = d at *
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨c', rfl⟩ : (d:ℤ) ∣ c := (Int.pow_dvd_pow_iff three_ne_zero).1 ⟨a'^3+b'^3, by
        rw [← h]; ring⟩
  have h' : a'^3 + b'^3 = c'^3 := mul_left_cancel₀ (pow_ne_zero 3 (left_ne_zero_of_mul ha)) (by
        linear_combination (norm := grind only) h)
  have P : ∀ a b c : ℤ, IsCoprime a b → a^3+b^3 = c^3 → IsCoprime c b := by
    intro a b c h e
    obtain ⟨i, j, hij⟩ := h.pow_left (m := 3)
    exact ⟨i*c^2, j-i*b^2, by linear_combination (norm := grind only) hij - i*e⟩
  have e : a' % 2 = 0 ∨ b' % 2 = 0 ∨ c' % 2 = 0 := by
    have : Even (a'^3+b'^3) ↔ Even (c'^3) := by rw [h']
    rw [Int.even_add, Int.even_pow' three_ne_zero, Int.even_pow' three_ne_zero,
        Int.even_pow' three_ne_zero, Int.even_iff, Int.even_iff, Int.even_iff] at this
    lia
  rcases e with e | e | e
  · exact D _ c' (-b') a' rfl (P _ _ _ hco h').neg_right e (right_ne_zero_of_mul ha) (by
          linear_combination (norm := grind only) -h')
  · exact D _ c' (-a') b' rfl (P _ _ _ hco.symm (by
          linear_combination (norm := grind only) h')).neg_right e (right_ne_zero_of_mul hb) (by
            linear_combination (norm := grind only) -h')
  · exact D _ a' b' c' rfl hco e (right_ne_zero_of_mul hc) h'
end
section
theorem sqN {a b c : ℕ} (h : a.Coprime b) (e : a * b = c ^ 2) : a = (a.gcd c) ^ 2 := by
  rw [← Nat.pow_gcd_pow, ← e, sq, Nat.gcd_mul_left, h.gcd_eq_one, mul_one]

theorem mod4 (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)]
  have := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases n % 4 <;> rfl

theorem pytN {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : a.Coprime b) (hb : 2 ∣ b)
    (h0 : 0 < b) : ∃ p q, p.Coprime q ∧ a + q ^ 2 = p ^ 2 ∧ b = 2 * p * q ∧ c = p ^ 2 + q ^ 2 := by
  obtain ⟨d, rfl⟩ := hb
  have ha := mod4 a
  have hc' := mod4 c
  have h1 : a < c := lt_of_pow_lt_pow_left₀ 2 c.zero_le (h ▸ Nat.lt_add_of_pos_right (pow_pos h0 2))
  have h2 : (2 * d) ^ 2 = 4 * d ^ 2 := by ring
  obtain ⟨k, rfl⟩ : ∃ k, c = a + 2 * k := ⟨(c - a) / 2, by lia⟩
  have e : k * (a + k) = d ^ 2 := by grind only
  have hk : k.Coprime (a + k) := Nat.coprime_add_self_right.2
    ((hc.coprime_mul_left_right.pow_right 2).coprime_dvd_right ⟨_, e.symm⟩).symm
  have hq := sqN hk e
  have hp := sqN hk.symm ((mul_comm _ _).trans e)
  generalize k.gcd d = q at hq
  generalize (a + k).gcd d = p at hp
  rw [hp, hq] at hk e
  rw [← mul_pow] at e
  refine ⟨p, q, ((Nat.coprime_pow_left_iff two_pos _ _).1
    ((Nat.coprime_pow_right_iff two_pos _ _).1 hk)).symm, hq ▸ hp, ?_, ?_⟩
  · rw [← Nat.pow_left_injective two_ne_zero e, mul_comm q, mul_assoc]
  · lia

theorem desc4 (z : ℕ) : ∀ x y, x.Coprime y → 2 ∣ y → 0 < y → x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  induction z using Nat.strong_induction_on with | _ z ih =>
  intro x y hc hy h0 h
  obtain ⟨p, q, hpq, h1, h2, h3⟩ := pytN (a := x ^ 2) (b := y ^ 2) (c := z)
    (by rw [← pow_mul, ← pow_mul]; exact h) (hc.pow 2 2) (dvd_pow hy two_ne_zero) (pow_pos h0 2)
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h, h0.ne'] at h2
  have hq : 2 ∣ q := by
    have := mod4 x; have := mod4 q; have := mod4 p
    have : x % 2 = 1 := by
      by_contra h
      exact absurd (Nat.dvd_gcd (by lia : 2 ∣ x) hy) (by rw [hc]; decide)
    lia
  have hxq : x.Coprime q := by
    refine (Nat.coprime_pow_left_iff two_pos _ _).1 ((Nat.coprime_add_mul_right_left _ _ q).1 ?_)
    rw [← sq, h1]; exact hpq.pow_left 2
  obtain ⟨m, n, hmn, -, e2, rfl⟩ := pytN h1 hxq hq hq0
  obtain ⟨w, rfl⟩ := hy
  subst e2
  have e : m * n * (m ^ 2 + n ^ 2) = w ^ 2 := by grind only
  have hm : (m * n).Coprime (m ^ 2 + n ^ 2) := .mul_left
    ((Nat.coprime_mul_left_add_right _ _ m).2 (hmn.pow_right 2) |> (sq m ▸ ·))
    ((Nat.coprime_add_mul_left_right _ _ n).2 (hmn.symm.pow_right 2) |> (sq n ▸ ·))
  have hr := sqN hm.symm ((mul_comm _ _).trans e)
  have ha := sqN hm e
  generalize (m ^ 2 + n ^ 2).gcd w = r at hr
  have hi := sqN hmn ha
  have hj := sqN hmn.symm ((mul_comm _ _).trans ha)
  generalize m.gcd _ = i at hi
  generalize n.gcd _ = j at hj
  subst hi hj
  have hij := (Nat.coprime_pow_left_iff two_pos _ _).1
    ((Nat.coprime_pow_right_iff two_pos _ _).1 hmn)
  rw [← pow_mul, ← pow_mul] at hr
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by simp [h] at hq0
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by simp [h] at hq0
  have hlt : r < z := by
    rw [h3, ← pow_mul, ← pow_mul, hr]
    exact ((Nat.le_self_pow two_ne_zero r).trans (Nat.le_self_pow two_ne_zero _)).trans_lt
      (Nat.lt_add_of_pos_right (pow_pos hq0 2))
  by_cases hj2 : 2 ∣ j
  · exact ih r hlt i j hij hj2 hj0 hr
  · refine ih r hlt j i hij.symm ?_ hi0 ((add_comm _ _).trans hr)
    have := mod4 r; have := mod4 (i ^ 2); have := mod4 (j ^ 2); have := mod4 i; have := mod4 j
    have : i ^ 4 = (i ^ 2) ^ 2 := pow_mul i 2 2
    have : j ^ 4 = (j ^ 2) ^ 2 := pow_mul j 2 2
    lia

theorem flt4 : type_of% @fermatLastTheoremFour := by
  intro a b c ha hb hc h
  obtain ⟨a', b', hco, ea, eb⟩ := Nat.exists_coprime a b
  have hd : a.gcd b ≠ 0 := fun h => ha (by rw [ea, h, mul_zero])
  generalize a.gcd b = d at *
  subst ea eb
  obtain ⟨c, rfl⟩ : d ∣ c := (Nat.pow_dvd_pow_iff four_ne_zero).1
    ⟨a' ^ 4 + b' ^ 4, by rw [← h]; ring⟩
  have h : a' ^ 4 + b' ^ 4 = (c ^ 2) ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hd) 4) ?_
    rw [← pow_mul, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, mul_comm d a', mul_comm d b']
    exact h
  by_cases hb2 : 2 ∣ b'
  · exact desc4 _ a' b' hco hb2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hb)) h
  · refine desc4 _ b' a' hco.symm ?_ (Nat.pos_of_ne_zero (left_ne_zero_of_mul ha))
      ((add_comm _ _).trans h)
    have := mod4 (c ^ 2); have := mod4 c
    have := mod4 (a' ^ 2); have := mod4 (b' ^ 2); have := mod4 a'; have := mod4 b'
    have : a' ^ 4 = (a' ^ 2) ^ 2 := pow_mul a' 2 2
    have : b' ^ 4 = (b' ^ 2) ^ 2 := pow_mul b' 2 2
    lia
end
section
open ContinuousMap
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem absC (A : Subalgebra ℝ C(X, ℝ)) (f : A) : |(f : C(X, ℝ))| ∈ A.topologicalClosure := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x, |(f : C(X,ℝ)) x| ≤ M :=
    ⟨‖(f : C(X,ℝ))‖+1, by positivity, fun x => ((f : C(X,ℝ)).norm_coe_le_norm x).trans (by
          grind only)⟩
  -- p (n+1) = p n + (f² - (p n)²)/(2M), 0 ≤ p n ≤ |f|, |f| - p n ≤ 2M/(n+1)
  let p : ℕ → C(X,ℝ) := fun n => Nat.rec 0 (fun _ p => p + (2*M)⁻¹ • ((f:C(X,ℝ))*f - p*p)) n
  have hp : ∀ n, p n ∈ A := by
    intro n; induction n with
    | zero => exact A.zero_mem
    | succ n ih => exact A.add_mem ih (A.smul_mem (A.sub_mem (A.mul_mem f.2 f.2)
        (A.mul_mem ih ih)) _)
  have hb : ∀ n x, 0 ≤ p n x ∧ p n x ≤ |(f:C(X,ℝ)) x| ∧ (|(f:C(X,ℝ)) x| - p n x)*(n+1) ≤ 2*M := by
    intro n x
    induction n with
    | zero => exact ⟨le_rfl, abs_nonneg _, by have := hM x; simp [p]; grind only⟩
    | succ n ih =>
      have e : p (n+1) x = p n x + (2*M)⁻¹*(|(f:C(X,ℝ)) x|^2 - (p n x)^2) := by
        rw [sq_abs, sq, sq]; rfl
      rw [e]
      generalize p n x = q at *
      have hx := hM x
      generalize |(f:C(X,ℝ)) x| = t at *
      obtain ⟨h0, h1, h2⟩ := ih
      have e : q + (2*M)⁻¹*(t^2-q^2) = t - (t-q)*(1-(t+q)/(2*M)) := by field_simp; grind only
      have k : (t+q)/(2*M) ≤ 1 := by rw [div_le_one (by grind only)]; grind only
      have k2 : (t-q)/(2*M) ≤ (t+q)/(2*M) := by gcongr; grind only
      have k3 : 0 ≤ (t-q)/(2*M) := div_nonneg (by grind only) (by grind only)
      refine ⟨add_nonneg h0 (mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ h0 h1 2))),
          ?_, ?_⟩
      · rw [e]; exact sub_le_self _ (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 k))
      · rw [e]; push_cast
        have u : (t-q) = 2*M*((t-q)/(2*M)) := by field_simp
        generalize (t-q)/(2*M) = v at *
        generalize (t+q)/(2*M) = w at *
        have n0 : (0:ℝ) ≤ n := n.cast_nonneg
        have h3 : v*(n+1) ≤ 1 := by
          rw [u] at h2; exact le_of_mul_le_mul_left (a := 2*M) (by grind) (by grind only)
        have h4 : v*(1-w)*(n+1+1) ≤ 1 := by
          have : v*(1-w) ≤ v*(1-v) := by gcongr
          have : v*(1-v)*(n+1+1) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 (k2.trans k))
            have := sq_nonneg v
            grind
          exact (mul_le_mul_of_nonneg_right ‹v*(1-w) ≤ v*(1-v)› (by grind only)).trans this
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*M by grind only)
        rw [u]; grind
  refine mem_closure_of_tendsto (f := p) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall hp)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => 2*M*(1/((n:ℝ)+1))) (fun n => ?_)
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*M))
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  obtain ⟨-, h1, h2⟩ := hb n x
  have : (0:ℝ) < n+1 := by positivity
  rw [ContinuousMap.sub_apply, ContinuousMap.abs_apply, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by grind only), mul_one_div, le_div_iff₀ this]
  exact h2
end
section
open Polynomial Filter Topology
theorem root {f : ℂ[X]} (hf : 0 < degree f) : ∃ z : ℂ, IsRoot f z := by
  obtain ⟨z, hz⟩ := f.exists_forall_norm_le
  by_contra! H
  have h0 : f - C (f.eval z) ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hf; exact hf.not_ge degree_C_le
  obtain ⟨q, hq, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ h0 z
  have k0 : rootMultiplicity z (f - C (f.eval z)) ≠ 0 := by
    rw [← Nat.pos_iff_ne_zero, rootMultiplicity_pos h0]; simp
  generalize rootMultiplicity z (f - C (f.eval z)) = k at *
  rw [dvd_iff_isRoot] at hn
  have ha : 0 < ‖f.eval z‖ := norm_pos_iff.2 (H z)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c^k = -f.eval z / q.eval z := ⟨_, Complex.cpow_nat_inv_pow _ k0⟩
  have ev : ∀ t : ℂ, f.eval (z+t*c) = f.eval z + t^k*c^k*q.eval (z+t*c) := fun t => by
    have := congrArg (eval (z+t*c)) hq
    simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, add_sub_cancel_left, mul_pow] at this
    exact sub_eq_iff_eq_add'.1 this
  have lim : Tendsto (fun t : ℝ => ‖c^k*(q.eval (z+t*c)-q.eval z)‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ‖c^k*(q.eval (z+t*c)-q.eval z)‖ := by fun_prop
    have h := this.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero, sub_self, mul_zero, norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3⟩ := ((lim.eventually (gt_mem_nhds ha)).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  refine (hz (z+t*c)).not_gt ?_
  have e : f.eval (z+t*c) = ((1-t^k : ℝ):ℂ)*f.eval z + ((t^k:ℝ):ℂ)*(c^k*(q.eval
      (z+t*c)-q.eval z)) := by
    have : c^k*q.eval z = -f.eval z := by rw [hc]; exact div_mul_cancel₀ _ hn
    rw [ev]; push_cast; linear_combination (norm := grind only) (t:ℂ)^k*this
  have p1 : 0 < t^k := pow_pos h2 k
  have p2 : t^k < 1 := pow_lt_one₀ h2.le h3 k0
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p1.le,
      Real.norm_of_nonneg (by grind only)]
  have := mul_lt_mul_of_pos_left h1 p1
  grind
end

open Filter Topology

/-- Maximise `‖y‖` minus a steep paraboloid centred at `x`. At the maximum the norm lies
between a supporting functional and a differentiable function that touches it from above. -/
theorem dnorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Dense {x : E | DifferentiableAt ℝ (‖·‖) x} := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  have := FiniteDimensional.proper_real E
  let e := toEuclidean (E := E)
  let T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := e.symm
  let C := ‖T‖
  let K := (C ^ 2 + 1) / r
  let U : E → ℝ := fun y => K * ‖e (y - x)‖ ^ 2
  have dU : Differentiable ℝ U :=
    fun y => ((e.differentiableAt.comp y (differentiableAt_id.sub_const x)).hasFDerivAt.norm_sq
      |>.differentiableAt).const_mul K
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hr.le⟩ (dU.continuous.sub continuous_norm).continuousOn
  have h0 : U y - ‖y‖ ≤ U x - ‖x‖ := hm (Metric.mem_closedBall_self hr.le)
  have h1 : ‖y - x‖ ≤ C * ‖e (y - x)‖ := by
    have := T.le_opNorm (e (y - x))
    rwa [show T (e (y - x)) = y - x from e.symm_apply_apply _] at this
  have hb : y ∈ Metric.ball x r := by
    rw [mem_ball_iff_norm]
    by_contra! h
    have h2 := norm_sub_norm_le y x
    have hK : 0 ≤ K := div_nonneg (add_nonneg (sq_nonneg C) zero_le_one) hr.le
    have h3 : U x = 0 := by simp only [U, sub_self, map_zero, norm_zero]; simp
    have h4 : U y ≤ ‖y - x‖ := by
      rw [h3, zero_sub, sub_le_iff_le_add, neg_add_eq_sub] at h0
      exact h0.trans h2
    have h5 : K * ‖y - x‖ * ‖y - x‖ ≤ C ^ 2 * ‖y - x‖ := by
      have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hK
      rw [mul_pow, mul_left_comm, sq ‖y - x‖, ← mul_assoc] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg C))
    have h7 := (mul_le_mul_of_nonneg_left h hK).trans
      (le_of_mul_le_mul_right h5 (hr.trans_le h))
    rw [div_mul_cancel₀ _ hr.ne'] at h7
    exact h7.not_gt (lt_add_one _)
  obtain ⟨g, hg, hy'⟩ := exists_dual_vector'' ℝ y
  have hl (z : E) : g z ≤ ‖z‖ := (le_abs_self _).trans ((g.le_of_opNorm_le hg z).trans_eq
      (one_mul _))
  have hu : ∀ᶠ z in 𝓝 y, U y + ‖z‖ ≤ U z + ‖y‖ :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hb) fun z hz =>
      sub_le_sub_iff.1 (hm (Metric.ball_subset_closedBall hz))
  have hd := (dU y).hasFDerivAt.sub g.hasFDerivAt
  have hy' : g y = ‖y‖ := hy'
  have hz : fderiv ℝ U y - g = 0 := IsLocalMin.hasFDerivAt_eq_zero (hu.mono fun z hz => by
    refine sub_le_sub_iff.2 ?_
    rw [hy']
    exact (add_le_add_right (hl z) _).trans hz) hd
  refine ⟨y, hb, g, .of_isLittleO ?_⟩
  rw [hz] at hd
  refine (Asymptotics.IsBigO.of_bound 1 (hu.mono fun z hz => ?_)).trans_isLittleO hd.isLittleO
  change |‖z‖ - ‖y‖ - g (z - y)| ≤ 1 * |U z - g z - (U y - g y) - 0|
  rw [map_sub, sub_zero, one_mul, hy', sub_sub_sub_cancel_right, sub_right_comm]
  refine abs_le_abs_of_nonneg (sub_nonneg.2 (hl z)) (sub_le_sub_right ?_ _)
  rwa [le_sub_iff_add_le, ← add_sub_assoc, sub_le_iff_le_add, add_comm ‖z‖]

section
open Filter Topology
theorem dnormf : type_of% @DifferentiableAt.norm := by
  intro 𝕜 E _ _ _ _ G _ _ f x hf h0
  have := (RCLike.reCLM.differentiableAt.comp x (hf.inner 𝕜 hf)).sqrt fun h =>
    h0 (by simpa using h)
  exact this.congr_of_eventuallyEq (.of_forall fun y => norm_eq_sqrt_re_inner _)
theorem idem : type_of% @Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing := by
  intro R _ _ _ I
  constructor
  · intro h
    by_cases t : I = ⊤
    · exact .inr t
    · exact .inl (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
          (IsNoetherian.noetherian I) h.ge
        ((IsLocalRing.le_maximalIdeal t).trans (IsLocalRing.maximalIdeal_le_jacobson _)))
  · rintro (rfl | rfl)
    · exact mul_zero (0 : Ideal R)
    · exact Ideal.top_mul _
theorem fiber : type_of% @Cardinal.exists_infinite_fiber := by
  intro β α f h _
  by_contra! hf
  cases finite_or_infinite α with
  | inl _ => exact (Finite.exists_infinite_fiber f).elim fun a h => (hf a).false
  | inr _ =>
    choose g hg using fun a => Set.countable_iff_exists_injOn.1 (Set.toFinite (f ⁻¹' {a})).countable
    have := Cardinal.mk_le_of_injective (f := fun b => (f b, ULift.up (g (f b) b))) fun b c e => by
      have e1 : f b = f c := congrArg Prod.fst e
      have e2 : g (f b) b = g (f c) c := congrArg (ULift.down ∘ Prod.snd) e
      exact hg (f c) e1 rfl (e1 ▸ e2)
    refine h.not_ge (this.trans_eq ?_)
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 (ULift ℕ),
        Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk α)]
end

section
theorem split : type_of% @Function.Exact.split_tfae' := by
  intro R M N P _ _ _ _ _ _ _ f g h
  refine List.tfae_of_cycle (.cons_cons ?_ (.cons_cons ?_ (.singleton _))) ?_
  · rintro ⟨hf, l, hl⟩
    have hl (x) : g (l x) = x := LinearMap.congr_fun hl x
    let c : N →ₗ[R] f.range := (LinearMap.id - l ∘ₗ g).codRestrict f.range fun n =>
      (h _).1 ((map_sub g _ _).trans (sub_eq_zero.2 (hl _).symm))
    let e := LinearEquiv.ofInjective f hf
    refine ⟨fun x => ⟨_, hl x⟩, e.symm.toLinearMap ∘ₗ c,
      LinearMap.ext fun m => (e.symm_apply_eq (x := c (f m))).2 (Subtype.ext ?_)⟩
    change f m - l (g (f m)) = f m
    rw [h.apply_apply_eq_zero, map_zero, sub_zero]
  · rintro ⟨hg, l, hl⟩
    have hl (x) : l (f x) = x := LinearMap.congr_fun hl x
    have h0 := h.apply_apply_eq_zero
    let e := LinearEquiv.ofBijective (l.prod g) ⟨by
      refine (injective_iff_map_eq_zero _).2 fun n q => ?_
      obtain ⟨m, rfl⟩ := (h n).1 (congrArg Prod.snd q)
      rw [← hl m, show l (f m) = 0 from congrArg Prod.fst q, map_zero], fun x => by
      obtain ⟨n, hn⟩ := hg x.2
      refine ⟨n + f (x.1 - l n), Prod.ext ((map_add l _ _).trans ?_) ((map_add g _ _).trans ?_)⟩
      · rw [hl, add_sub_cancel]
      · rw [h0, add_zero, hn]⟩
    exact ⟨e, LinearMap.ext fun m => (e.symm_apply_eq.2 (Prod.ext (hl m).symm (h0 m).symm)).symm,
        rfl⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨e.symm.injective.comp LinearMap.inl_injective, e.symm.toLinearMap ∘ₗ LinearMap.inr R M P,
      LinearMap.ext fun x => congrArg Prod.snd (e.apply_symm_apply (0, x))⟩
end

section
open Filter Topology
theorem vander : type_of% @Matrix.det_vandermonde := by
  introv
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_eq_of_forall_col_eq_smul_add_pred (B := .of fun i => Fin.cons 1 fun j =>
        (v i - v 0) * v i ^ (j : ℕ))
      (fun _ => v 0) (fun i => pow_zero _) (fun i j => by simp [Matrix.vandermonde_apply]; ring),
      Matrix.det_succ_row_zero, Finset.sum_eq_single 0, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    · refine (congrArg _ (Matrix.det_mul_column (fun i : Fin n => v i.succ - v 0) _)).trans ?_
      refine (congrArg _ (congrArg _ (ih fun i => v i.succ))).trans ?_
      simp only [Fin.prod_Ioi_succ]
      exact (congrArg (· * _) ((mul_one _).trans (pow_zero _))).trans (one_mul _)
    · rintro b - hb
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hb
      simp
    · simp
end

section
open TensorProduct
theorem fgten : type_of% @Submodule.FG.exists_rTensor_fg_inclusion_eq := by
  intro R M P _ _ _ _ _ N hN x y e
  classical
  let F := {L : Submodule R P // L.FG}
  -- Families of tensors over the finitely generated submodules, equal from some point on.
  let c : AddCon ((L : F) → L.1 ⊗[R] M) :=
    { r := fun f g => ∃ K : F, ∀ L : F, K.1 ≤ L.1 → f L = g L
      iseqv := ⟨fun _ => ⟨⟨N, hN⟩, fun _ _ => rfl⟩, fun ⟨K, h⟩ => ⟨K, fun L l => (h L l).symm⟩,
        fun ⟨K, h⟩ ⟨J, i⟩ => ⟨⟨K.1 ⊔ J.1, K.2.sup J.2⟩, fun L l =>
          (h L (le_sup_left.trans l)).trans (i L (le_sup_right.trans l))⟩⟩
      add' := fun ⟨K, h⟩ ⟨J, i⟩ => ⟨⟨K.1 ⊔ J.1, K.2.sup J.2⟩, fun L l =>
          congrArg₂ (· + ·) (h L (le_sup_left.trans l)) (i L (le_sup_right.trans l))⟩ }
  let t (p : P) (m : M) (L : F) : L.1 ⊗[R] M := if h : p ∈ L.1 then ⟨p, h⟩ ⊗ₜ m else 0
  have ht (p : P) (m : M) (L : F) (h : p ∈ L.1) : t p m L = ⟨p, h⟩ ⊗ₜ m := dite_eq_left h
  let S (p q : P) : F := ⟨Submodule.span R {p, q}, Submodule.fg_span (Set.toFinite _)⟩
  have hp (p q : P) (L : F) (h : (S p q).1 ≤ L.1) : p ∈ L.1 ∧ q ∈ L.1 :=
    ⟨h (Submodule.subset_span (.inl rfl)), h (Submodule.subset_span (.inr rfl))⟩
  have q {f g : (L : F) → L.1 ⊗[R] M} (p q : P)
      (h : ∀ L : F, p ∈ L.1 → q ∈ L.1 → f L = g L) : (f : c.Quotient) = g :=
    c.eq.2 ⟨S p q, fun L l => h L (hp p q L l).1 (hp p q L l).2⟩
  let φ : P →+ M →+ c.Quotient :=
    { toFun := fun p =>
        { toFun := fun m => (t p m : c.Quotient)
          map_zero' := q p p fun L h _ => (ht p 0 L h).trans (tmul_zero _ _)
          map_add' := fun a b => q (g := t p a + t p b) p p fun L h _ => by
            rw [Pi.add_apply, ht _ _ _ h, ht _ _ _ h, ht _ _ _ h, tmul_add] }
      map_zero' := AddMonoidHom.ext fun m => q 0 0 fun L h _ =>
        (ht 0 m L h).trans (zero_tmul _ _)
      map_add' := fun a b => AddMonoidHom.ext fun m => q (g := t a m + t b m) a b fun L h k => by
        rw [Pi.add_apply, ht _ _ _ h, ht _ _ _ k, ht _ _ _ (L.1.add_mem h k), ← add_tmul]
        rfl }
  let Φ := liftAddHom φ fun r p m => q p p fun L h _ => by
    rw [ht _ _ _ h, ht _ _ _ (L.1.smul_mem r h), ← smul_tmul]
    rfl
  let u (z : N ⊗[R] M) (L : F) : L.1 ⊗[R] M :=
    if l : N ≤ L.1 then (N.inclusion l).rTensor M z else 0
  have hu (z L) (l : N ≤ L.1) : u z L = (N.inclusion l).rTensor M z := dite_eq_left l
  have w {f g : (L : F) → L.1 ⊗[R] M} (h : ∀ L : F, N ≤ L.1 → f L = g L) :
      (f : c.Quotient) = g := c.eq.2 ⟨⟨N, hN⟩, h⟩
  have k (z : N ⊗[R] M) : Φ (N.subtype.rTensor M z) = (u z : c.Quotient) := by
    induction z with
    | tmul p m => exact w fun L l => (ht p m L (l p.2)).trans (hu (p ⊗ₜ m) L l).symm
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
      exact w (f := u a + u b) fun L l => by
        rw [Pi.add_apply, hu _ L l, hu _ L l, hu _ L l, map_add]
  obtain ⟨K, h⟩ := c.eq.1 ((k x).symm.trans ((congrArg Φ e).trans (k y)))
  let J : F := ⟨N ⊔ K.1, hN.sup K.2⟩
  have l : N ≤ J.1 := le_sup_left
  exact ⟨J.1, J.2, l, (hu x J l).symm.trans ((h J le_sup_right).trans (hu y J l))⟩
end

section
/-- The square root is a local inverse of the square. -/
theorem hsqrt : type_of% @Real.hasDerivAt_sqrt := by
  intro x hx
  rcases hx.lt_or_gt with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, mul_zero, div_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun x hx => Real.sqrt_eq_zero_of_nonpos (le_of_lt hx))
  · have := HasDerivAt.of_local_left_inverse (f := fun y => y ^ 2) (g := Real.sqrt)
      Real.continuous_sqrt.continuousAt (hasDerivAt_pow 2 (√x))
      (mul_ne_zero two_ne_zero (pow_pos (Real.sqrt_pos.2 hx) _).ne')
      ((lt_mem_nhds hx).mono fun y hy => Real.sq_sqrt (le_of_lt hy))
    exact this.congr_deriv (by rw [one_div]; simp)
end

section
section
open NumberField FinitePlace in
/-- The library's proof, with instances that avoid flatness. -/
theorem prodf : type_of% @NumberField.prod_abs_eq_one := by
  intro K _ _ x h
  simp [prod_eq_inv_abs_norm, InfinitePlace.prod_eq_abs_norm, h]
end
end

section
open Complex Topology in
/-- `exp (y + h) - exp y - h * exp x` is small beside `h`, by the quadratic bound at `0`. -/
theorem sexp : type_of% @Complex.hasStrictDerivAt_exp := by
  intro x
  rw [HasStrictDerivAt, hasDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have g : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖ := by fun_prop
  have k : Continuous fun p : ℂ × ℂ => ‖exp p.2‖ * ‖p.1 - p.2‖ + ‖exp p.2 - exp x‖ := by
    have := Complex.continuous_exp
    fun_prop
  filter_upwards [(g.tendsto (x, x)).eventually_lt_const (u := 1) (by simp),
    (k.tendsto (x, x)).eventually_lt_const (u := c) (by simpa)] with p h1 h2
  have e : exp p.1 = exp p.2 * exp (p.1 - p.2) := by rw [← exp_add]; congr 1; ring
  have b := Complex.norm_exp_sub_one_sub_id_le h1.le
  calc _ = ‖exp p.2 * (exp (p.1 - p.2) - 1 - (p.1 - p.2))
          + (exp p.2 - exp x) * (p.1 - p.2)‖ := by
        rw [e]; congr 1; simp only [smul_eq_mul]; linear_combination (norm := grind only) 0
    _ ≤ ‖exp p.2‖ * ‖p.1 - p.2‖ ^ 2 + ‖exp p.2 - exp x‖ * ‖p.1 - p.2‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; gcongr)
    _ = (‖exp p.2‖ * ‖p.1 - p.2‖ + ‖exp p.2 - exp x‖) * ‖p.1 - p.2‖ := by
        linear_combination (norm := grind only) 0
    _ ≤ _ := by gcongr
end

section
theorem boolF : type_of% @Bool.instFinite :=
  @Finite.intro Bool 2 ⟨fun b => cond b 1 0, fun i => i.val == 1, fun b => by cases b <;> rfl,
    fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩
end

section
open MeasureTheory
/-- Instead of polar coordinates, substitute `y = x t` in the product of two integrals. -/
theorem gsq : type_of% @integral_gaussian_sq_complex := by
  intro b hb
  have hc (t : ℝ) : 0 < (b * (1 + t ^ 2 : ℝ)).re := by
    rw [Complex.re_mul_ofReal]; positivity
  have h0 : b ≠ 0 := by rintro rfl; exact lt_irrefl _ hb
  let F (x t : ℝ) : ℂ := |x| * Complex.exp (-(b * (1 + t ^ 2 : ℝ)) * (x : ℂ) ^ 2)
  have hF (t : ℝ) : Integrable (F · t) :=
    (integrable_mul_cexp_neg_mul_sq (hc t)).mono (by unfold F; fun_prop)
      (.of_forall fun x => by simp [F])
  have half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (hg : Integrable g)
      (e : ∀ x, g (-x) = g x) : ∫ x, g x = (2 : ℝ) • ∫ x in Set.Ioi 0, g x := by
    rw [← integral_add_compl measurableSet_Ioi hg, Set.compl_Ioi, two_smul]
    congr 1
    simpa [e] using (integral_comp_neg_Ioi (0 : ℝ) g).symm
  have P {c : ℂ} (h : 0 < c.re) : ∫ x : ℝ, ((|x| : ℝ) : ℂ) * Complex.exp (-c * (x : ℂ) ^ 2) = c⁻¹ :=
      by
    rw [half _ ((integrable_mul_cexp_neg_mul_sq h).mono (by fun_prop) (.of_forall fun x => by simp))
      (by simp), setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ =>
        (x : ℂ) * Complex.exp (-c * (x : ℂ) ^ 2)) fun x hx => by
          simp only [abs_of_pos (Set.mem_Ioi.1 hx)],
      integral_mul_cexp_neg_mul_sq h, mul_inv, Complex.real_smul]
    simp
  have hn (t : ℝ) : ∫ x, ‖F x t‖ = b.re⁻¹ * (1 + t ^ 2)⁻¹ := by
    have h : 0 < b.re * (1 + t ^ 2) := by positivity
    have := P (c := (b.re * (1 + t ^ 2) : ℝ)) h
    rw [← mul_inv, ← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_inv, ← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, norm_mul, norm_cexp_neg_mul_sq, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      Complex.re_mul_ofReal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow]
  have hi : ∫ x, ∫ t, F x t = ∫ t, ∫ x, F x t := by
    refine integral_integral_swap ((integrable_prod_iff' ?_).2 ⟨.of_forall hF, ?_⟩)
    · exact Continuous.aestronglyMeasurable (by unfold F Function.uncurry; fun_prop)
    · exact (integrable_inv_one_add_sq.const_mul _).congr (.of_forall fun t => (hn t).symm)
  have hx (x : ℝ) (h : x ≠ 0) : Complex.exp (-b * (x : ℂ) ^ 2) *
      ∫ y : ℝ, Complex.exp (-b * (y : ℂ) ^ 2) = ∫ t, F x t := by
    have := Measure.integral_comp_mul_left (fun y : ℝ => Complex.exp (-b * (y : ℂ) ^ 2)) x
    have e : ∀ t, F x t = ((|x| : ℝ) * Complex.exp (-b * (x : ℂ) ^ 2)) *
        Complex.exp (-b * ((x * t : ℝ) : ℂ) ^ 2) := fun t => by
      change ((|x| : ℝ) : ℂ) * _ = _
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp_rw [e]
    rw [integral_const_mul, this, abs_inv, Complex.real_smul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.2 (abs_ne_zero.2 h)]
  rw [sq, ← integral_mul_const, integral_congr_ae ((ae_iff.2 (by simp)).mono hx), hi]
  simp only [F, P (hc _), mul_inv, integral_const_mul, ← Complex.ofReal_inv]
  rw [integral_complex_ofReal, integral_univ_inv_one_add_sq, mul_comm, div_eq_mul_inv]

/-- On the right of `1`, compare with a power of `x ^ p` in the exponential series. -/
theorem gint : type_of% @integrableOn_rpow_mul_exp_neg_rpow := by
  intro p s hs hp
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ s * Real.exp (-x ^ p)) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · refine Integrable.mono' (g := fun x : ℝ => x ^ s) ?_ hm.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hs)
    · have := hx.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
        rw [neg_nonpos]; positivity))
  · obtain ⟨n, hn⟩ := exists_nat_ge ((s + 2) / p)
    refine Integrable.mono' (g := fun x : ℝ => n.factorial * x ^ (-2 : ℝ))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _) hm.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) => ?_)
    have h0 : 0 < x := one_pos.trans hx
    have h := Real.pow_div_factorial_le_exp _ (Real.rpow_nonneg h0.le p) n
    rw [div_le_iff₀ (by positivity), ← Real.rpow_mul_natCast h0.le] at h
    rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), mul_right_comm, mul_comm (n.factorial : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h0.le _))
    rw [← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by rw [div_le_iff₀ hp] at hn; linarith)

/-- Integrate `exp (-‖v‖ ^ 2)` over the space and over the balls where it is larger. -/
theorem ballv : type_of% @InnerProductSpace.volume_ball_of_dim_even := by
  intro E _ _ _ _ _ _ k hk x r
  have V : volume (Metric.ball (0 : E) 1) = .ofReal (Real.pi ^ k / k.factorial) := by
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) one_pos
    have h2 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ k = k.factorial := by
      have := Real.Gamma_eq_integral (s := k + 1) (by positivity)
      rw [Real.Gamma_nat_eq_factorial] at this
      simpa using this.symm
    have h3 : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ k) (Set.Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (s := k + 1) (by positivity)
    have h1' : ∫ v : E, Real.exp (-1 * ‖v‖ ^ 2) = Real.pi ^ k := by
      rw [h1, div_one, hk, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hi : Integrable fun v : E => Real.exp (-1 * ‖v‖ ^ 2) := by
      by_contra h
      rw [integral_undef h] at h1'
      exact (pow_pos Real.pi_pos k).ne h1'
    let G (v : E) (s : ℝ) : ENNReal :=
      {p : E × ℝ | ‖p.1‖ ^ 2 < p.2}.indicator (fun p => .ofReal (Real.exp (-p.2))) (v, s)
    have hG : Measurable (Function.uncurry G) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_lt (by fun_prop) (by
            fun_prop))
    have g1 (v : E) : ∫⁻ s in Set.Ioi (0 : ℝ), G v s = .ofReal (Real.exp (-1 * ‖v‖ ^ 2)) := by
      have : ∀ s, G v s = (Set.Ioi (‖v‖ ^ 2)).indicator (fun s => .ofReal (Real.exp (-s))) s :=
        fun s => rfl
      simp_rw [this]
      rw [setLIntegral_indicator measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi
          (sq_nonneg _)),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
          (.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi, neg_one_mul]
    have g2 : ∀ s ∈ Set.Ioi (0 : ℝ), ∫⁻ v, G v s =
        .ofReal (Real.exp (-s) * s ^ k) * volume (Metric.ball (0 : E) 1) := fun s hs => by
      have hs : 0 < s := hs
      have : ∀ v, G v s = (Metric.ball (0 : E) (√s)).indicator (fun _ => .ofReal (Real.exp
          (-s))) v := by
        classical
        intro v
        have : v ∈ Metric.ball (0 : E) (√s) ↔ ‖v‖ ^ 2 < s := by
          rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg v)]
        simp only [Set.indicator_apply, this]; rfl
      simp_rw [this]
      rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, Measure.addHaar_ball _ _
          (Real.sqrt_nonneg s), hk, pow_mul,
        Real.sq_sqrt hs.le, ← mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have key : ENNReal.ofReal (Real.pi ^ k) =
        ENNReal.ofReal k.factorial * volume (Metric.ball (0 : E) 1) := by
      rw [← h1', ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le)]
      simp_rw [← g1]
      rw [lintegral_lintegral_swap hG.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi g2,
        lintegral_mul_const _ (by fun_prop), ← h2, ofReal_integral_eq_lintegral_ofReal h3]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have : 0 < s := hs
      positivity
    rw [ENNReal.ofReal_div_of_pos (by positivity), key, mul_comm, ENNReal.mul_div_cancel_right
      (by simp [Nat.factorial_ne_zero]) (by simp)]
  obtain hr | hr := le_total r 0
  · rw [Metric.ball_eq_empty.mpr hr, measure_empty, ENNReal.ofReal_of_nonpos hr,
      zero_pow Module.finrank_pos.ne', zero_mul]
  · rw [Measure.addHaar_ball _ _ hr, V, ENNReal.ofReal_pow hr]
end

section
open Polynomial in
theorem algfrac : type_of% @IsFractionRing.isAlgebraic_iff := by
  intro A K S _ _ _ _ _ _ _ _ _ x
  refine ⟨fun ⟨p, hp, px⟩ => ⟨p.map (algebraMap A K),
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).2 hp,
    (aeval_map_algebraMap K _ _).trans px⟩, fun ⟨p, hp, px⟩ => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) p.support p.coeff
  choose! a ha using hb
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) b.2
  have h : (∑ i ∈ p.support, monomial i (a i)).map (algebraMap A K) =
      C (algebraMap A K b) * p := by
    conv_rhs => rw [p.as_sum_support, Finset.mul_sum]
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [map_monomial, ha i hi, C_mul_monomial, Algebra.smul_def]
  refine ⟨∑ i ∈ p.support, monomial i (a i), fun h0 => ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at h
    exact mul_ne_zero (C_ne_zero.2 hb0) hp h.symm
  · rw [← aeval_map_algebraMap K, h, map_mul, px, mul_zero]

theorem ctbl : type_of% @instCountable_of_discrete_submodule := by
  intro E _ _ _ L _ _
  have := FiniteDimensional.proper_real E
  exact countable_of_Lindelof_of_discrete

open FractionalIdeal in
theorem primeCompl : type_of%
    @IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq := by
  intro R _ _ K _ _ _ v x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
  set A := algebraMap R K a
  set B := algebraMap R K b
  let G := spanSingleton (nonZeroDivisors R) A + spanSingleton (nonZeroDivisors R) B
  have hB : B ∈ G := FractionalIdeal.mem_add _ _ _ |>.2 ⟨0, zero_mem _, B,
      mem_spanSingleton_self _ _, zero_add _⟩
  have hA : A ∈ G := FractionalIdeal.mem_add _ _ _ |>.2 ⟨A, mem_spanSingleton_self _ _, 0,
      zero_mem _, add_zero _⟩
  have hG : G ≠ 0 := fun h => hb (by simpa [h] using hB)
  have h1 := one_mem_one (P := K) (nonZeroDivisors R)
  rw [← mul_inv_cancel₀ hG, add_mul, FractionalIdeal.mem_add] at h1
  obtain ⟨_, hu, _, hw, h⟩ := h1
  replace ⟨u, hu, hu'⟩ := mem_singleton_mul.1 hu
  subst hu'
  replace ⟨w, hw, hw'⟩ := mem_singleton_mul.1 hw
  subst hw'
  rw [mem_inv_iff hG] at hu hw
  obtain ⟨ua, hua⟩ := (mem_one_iff _).1 (hu _ hA)
  obtain ⟨ub, hub⟩ := (mem_one_iff _).1 (hu _ hB)
  obtain ⟨wa, hwa⟩ := (mem_one_iff _).1 (hw _ hA)
  obtain ⟨wb, hwb⟩ := (mem_one_iff _).1 (hw _ hB)
  by_cases h' : ua ∈ v.asIdeal
  · refine ⟨wa, ⟨wb, fun h2 => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩, .inl ?_⟩
    · convert add_mem h' h2
      apply IsFractionRing.injective R K
      rw [map_one, map_add, hua, hwb, ← h, mul_comm A, mul_comm B]
    · dsimp only; rw [hwa, hwb]; field_simp
  · refine ⟨ub, ⟨ua, h'⟩, .inr ?_⟩
    dsimp only; rw [hua, hub]; field_simp

section
variable {K L E : Type*} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
/-- Multiplication by `x` is diagonal in the coordinates given by the embeddings. -/
theorem embDiag (x : L) : ∃ (n : ℕ) (b : Module.Basis (Fin n) K L) (e : Fin n ≃ (L →ₐ[K] E))
    (A : Matrix (Fin n) (Fin n) E), IsUnit A ∧
    Matrix.diagonal (fun i => e i x) * A = A * (Algebra.leftMulMatrix b x).map (algebraMap K E) :=
        by
  let b := Module.finBasis K L
  let e : Fin (Module.finrank K L) ≃ (L →ₐ[K] E) := (Fintype.equivFinOfCardEq
      (AlgHom.card K L E)).symm
  refine ⟨_, b, e, .of fun i j => e i (b j), ?_, ?_⟩
  · rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
    intro c hc
    have hl : LinearIndependent E (fun i => ((e i).toLinearMap : L →ₗ[K] E)) :=
      (linearIndependent_toLinearMap K L E).comp e e.injective
    refine Fintype.linearIndependent_iff.1 hl c (b.ext fun j => ?_)
    simpa using congrFun hc j
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← b.sum_repr (x * b j)]
    simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def, mul_comm]
end

theorem normEmb : type_of% @Algebra.norm_eq_prod_embeddings := by
  intro L K _ _ _ E _ _ _ _ _ x
  obtain ⟨n, b, e, A, hA, h⟩ := embDiag (K := K) (E := E) x
  have h := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, Matrix.det_diagonal] at h
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, ← e.prod_comp]
  exact (mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 hA).ne_zero h).symm

theorem traceEmb : type_of% @trace_eq_sum_embeddings := by
  intro K L _ _ _ E _ _ _ _ _ x
  obtain ⟨n, b, e, A, hA, h⟩ := embDiag (K := K) (E := E) x
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hA
  rw [Algebra.trace_eq_matrix_trace b, ← e.sum_comp]
  have : (Algebra.leftMulMatrix b x).map (algebraMap K E) =
      A⁻¹ * (Matrix.diagonal (fun i => e i x) * A) := by
    rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  have := congrArg Matrix.trace this
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one,
    Matrix.trace_diagonal] at this
  rw [← this]
  exact AddMonoidHom.map_trace (algebraMap K E).toAddMonoidHom _
end

section
open Filter Topology
open Polynomial in
theorem algDense : type_of% @IsAlgClosed.of_denseRange := by
  intro K L _ _ _ _ _ _ hi _
  refine IsAlgClosed.of_exists_root _ fun f hf hirr => ?_
  set n := f.natDegree with hn
  have hn0 : n ≠ 0 := hirr.natDegree_pos.ne'
  -- a point near `x` where `f` is small
  have step (ε : ℝ) (hε : 0 < ε) (x : L) : ∃ y, ‖y - x‖ ^ n ≤ ‖f.eval x‖ + ε + ε ∧ ‖f.eval y‖ ≤ ε :=
      by
    let R := ‖x‖ + (‖f.eval x‖ + ε + ε + 1)
    have hR : 0 < R := by positivity
    let S := ∑ i ∈ Finset.range n, R ^ i + 1
    have hS : 0 < S := by positivity
    have hc (i : ℕ) : ∃ a : K, ‖f.coeff i - algebraMap K L a‖ < ε / S := by
      simpa [dist_eq_norm] using hi.exists_dist_lt (f.coeff i) (div_pos hε hS)
    choose a ha using hc
    let Q : K[X] := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
    have hQ : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
    have hQn : Q.natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt (by
        rw [degree_X_pow]; exact degree_sum_fin_lt _), natDegree_X_pow]
    have near (y : L) (hy : ‖y‖ ≤ R) : ‖f.eval y - aeval y Q‖ ≤ ε := by
      have : f.eval y - aeval y Q =
          ∑ i ∈ Finset.range n, (f.coeff i - algebraMap K L (a i)) * y ^ i := by
        conv_lhs => rw [hf.as_sum]
        simp [Q, ← hn, eval_finsetSum, Finset.sum_range, sub_mul, Finset.sum_sub_distrib]
      rw [this]
      calc _ ≤ ∑ i ∈ Finset.range n, ε / S * R ^ i := norm_sum_le_of_le _ fun i _ => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul (ha i).le (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity)
              (by positivity)
        _ = ε / S * (S - 1) := by rw [← Finset.mul_sum, add_sub_cancel_right]
        _ ≤ ε / S * S := by gcongr; linarith
        _ = ε := div_mul_cancel₀ _ hS.ne'
    have hx := near x (by simp only [R]; linarith [norm_nonneg (f.eval x)])
    have small (m : Multiset K) (c : ℝ) (h : ∀ r ∈ m, c < ‖x - algebraMap K L r‖ ^ n) (hc : 0 ≤ c) :
        c ^ m.card ≤ ‖(m.map fun r => x - algebraMap K L r).prod‖ ^ n := by
      induction m using Multiset.induction with
      | empty => simp
      | cons r m ih =>
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow, pow_succ']
        have := h r (Multiset.mem_cons_self _ _)
        exact mul_le_mul this.le (ih fun s hs => h s (Multiset.mem_cons_of_mem hs))
          (pow_nonneg hc _) (by positivity)
    have hs := IsAlgClosed.splits Q
    have hval (y : L) : aeval y Q = (Q.roots.map fun r => y - algebraMap K L r).prod := by
      conv_lhs => rw [hs.eq_prod_roots_of_monic hQ]
      simp [map_multiset_prod, Multiset.map_map]
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Q.roots, ‖x - algebraMap K L r‖ ^ n ≤ ‖f.eval x‖ + ε + ε := by
      by_contra! h
      have h1 := small _ _ h (by positivity)
      rw [← hs.natDegree_eq_card_roots, hQn] at h1
      have h2 := le_of_pow_le_pow_left₀ hn0 (by positivity) h1
      have h3 := norm_sub_norm_le (aeval x Q) (f.eval x)
      rw [norm_sub_rev] at h3
      rw [hval] at h3 hx
      linarith
    refine ⟨algebraMap K L r, by rwa [norm_sub_rev], ?_⟩
    have h0 : aeval (algebraMap K L r) Q = 0 := by
      rw [aeval_algebraMap_apply, coe_aeval_eq_eval, (mem_roots'.1 hr).2, map_zero]
    have := near (algebraMap K L r) ?_
    · rwa [h0, sub_zero] at this
    · have h1 : ‖algebraMap K L r - x‖ ≤ ‖f.eval x‖ + ε + ε + 1 := by
        by_contra! h
        have := le_self_pow₀ (a := ‖algebraMap K L r - x‖) (by
              linarith [norm_nonneg (f.eval x)]) hn0
        rw [norm_sub_rev x] at hr'
        linarith
      exact (norm_le_norm_add_norm_sub' _ x).trans (by simp only [R]; linarith)
  choose y hy hy' using step
  let e (k : ℕ) : ℝ := (1 / 2) ^ k
  let d (k : ℕ) : ℝ := e k ^ n / 3
  have hd (k) : 0 < d k := by positivity
  let u : ℕ → L := Nat.rec (y (d 0) (hd 0) 0) fun k x => y (d (k + 1)) (hd _) x
  have hu (k) : ‖f.eval (u k)‖ ≤ d k := by cases k <;> exact hy' ..
  have hc : CauchySeq u := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k => by
    rw [dist_comm, dist_eq_norm, one_mul]
    refine le_of_pow_le_pow_left₀ hn0 (by positivity) ((hy _ (hd (k + 1)) (u k)).trans ?_)
    have : d (k + 1) ≤ d k := by
      simp only [d, e]; gcongr ?_ ^ n / 3; exact pow_le_pow_of_le_one (by norm_num) (by
            norm_num) k.le_succ
    calc _ ≤ d k + d k + d k := add_le_add (add_le_add (hu k) this) this
      _ = _ := add_thirds _
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, tendsto_nhds_unique ((f.continuous.tendsto z).comp hz) (squeeze_zero_norm hu ?_)⟩
  have h1 : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by
        norm_num)
  simpa [hn0] using (h1.pow n).div_const 3

theorem powexp : type_of% @Real.tendsto_one_add_div_pow_exp := by
  intro t
  have h0 : Tendsto (fun n : ℕ => t / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
  have h1 : Tendsto (fun n : ℕ => 1 + t / n) atTop (𝓝 1) := by simpa using h0.const_add 1
  have h2 : Tendsto (fun n : ℕ => Real.exp (t / (1 + t / n))) atTop (𝓝 (Real.exp t)) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := t)).div h1 one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [h1.eventually (lt_mem_nhds one_pos), eventually_gt_atTop 0] with n hn hp
  · have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hp
    rw [show t / (1 + t / n) = n * (t / n / (1 + t / n)) by field_simp, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ n
    rw [← inv_inv (1 + t / n : ℝ), ← inv_inv (Real.exp _), ← Real.exp_neg]
    refine inv_anti₀ (inv_pos.2 hn) (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
    rw [inv_inv, eq_neg_add_iff_add_eq, ← one_div, ← add_div, add_comm, div_self hn.ne']
  · calc _ ≤ Real.exp (t / n) ^ n := pow_le_pow_left₀ hn.le (by
          linarith [Real.add_one_le_exp (t / n)]) n
      _ = Real.exp t := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne')]

theorem hasF.{u, v, u_1} : type_of% @HasFPowerSeriesAt.hasFDerivAt.{u, v, u_1} := by
  intro 𝕜 _ E _ _ F _ _ p f x h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (h.isBigO_sub_partialSum_pow 2).trans_isLittleO ?_ |>.congr_left fun y => ?_
  · exact (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  · rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      h.coeff_zero, sub_sub]
    rfl

open MeasureTheory Module Measure in
theorem volpar : type_of% @OrthonormalBasis.volume_parallelepiped := by
  intro ι F _ _ _ _ _ _ b
  let b' := stdOrthonormalBasis ℝ F
  let e : Fin (finrank ℝ F) ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, finrank_eq_card_basis b.toBasis])
  let φ := b'.equiv b e
  have hm : Measurable φ := φ.continuous.measurable
  have hb : φ ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by ext; simp
  have hv (s : Set F) : volume.map φ s = volume (φ ⁻¹' s) :=
    φ.toHomeomorph.toMeasurableEquiv.map_apply s
  have : (volume.map φ).IsAddLeftInvariant :=
    isAddLeftInvariant_map φ.toLinearEquiv.toLinearMap.toAddMonoidHom.toAddHom hm φ.surjective
  have : SigmaFinite (volume.map φ) := φ.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have hu : volume.map φ = _ • (volume : Measure F) :=
    (addHaarMeasure_unique (volume.map φ) b'.toBasis.parallelepiped).trans
      (by rw [← Basis.addHaar]; rfl)
  have h1 := DFunLike.congr_fun hu (Metric.ball 0 1)
  have h2 := DFunLike.congr_fun hu (parallelepiped b)
  rw [hv, hb, Measure.smul_apply, smul_eq_mul] at h1
  have h3 := (ENNReal.mul_eq_right (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne).1 h1.symm
  rw [h3, one_smul, hv] at h2
  have h4 : φ ⁻¹' parallelepiped b = parallelepiped b' := by
    rw [← φ.injective.preimage_image (parallelepiped b')]
    congr 1
    refine Eq.symm ((image_parallelepiped φ.toLinearEquiv.toLinearMap b').trans ?_)
    rw [← parallelepiped_comp_equiv b e]
    exact congrArg parallelepiped (funext fun i => by simp [φ])
  rw [← h2, h4]
  exact b'.toBasis.addHaar_self
end

section
open Filter Topology
section
open Complex Set MeasureTheory intervalIntegral Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
/-- The integral along the boundary of the rectangle with corner `a + c * I` and sides `h`, `k`. -/
noncomputable def bdry (f : ℂ → E) (a h c k : ℝ) : E :=
  (∫ x in a..a + h, f (x + c * I)) - (∫ x in a..a + h, f (x + (c + k : ℝ) * I)) +
    I • (∫ y in c..c + k, f ((a + h : ℝ) + y * I)) - I • ∫ y in c..c + k, f (a + y * I)

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem bdry_int {f : ℂ → E} {a h c k : ℝ} (H : ContinuousOn f ([[a, a + h]] ×ℂ [[c, c + k]])) :
    (∀ y ∈ [[c, c + k]], ∀ s ∈ [[a, a + h]], ∀ t ∈ [[a, a + h]],
      IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume s t) ∧
    ∀ x ∈ [[a, a + h]], ∀ s ∈ [[c, c + k]], ∀ t ∈ [[c, c + k]],
      IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume s t := by
  constructor <;> intro x hx s hs t ht <;> refine ContinuousOn.intervalIntegrable
    (H.comp (by fun_prop) fun y hy => ?_) <;> have := uIcc_subset_uIcc hs ht hy <;>
    simp [mem_reProdIm, hx, this]

theorem half_mem (a h : ℝ) : a + h / 2 ∈ [[a, a + h]] := by
  rcases le_total 0 h with h0 | h0
  · exact mem_uIcc_of_le (by linarith) (by linarith)
  · exact mem_uIcc_of_ge (by linarith) (by linarith)

theorem bdry_split {f : ℂ → E} {a h c k : ℝ} (H : ContinuousOn f ([[a, a + h]] ×ℂ [[c, c + k]])) :
    bdry f a h c k = bdry f a (h / 2) c (k / 2) + bdry f (a + h / 2) (h / 2) c (k / 2) +
      bdry f a (h / 2) (c + k / 2) (k / 2) + bdry f (a + h / 2) (h / 2) (c + k / 2) (k / 2) := by
  obtain ⟨h1, h2⟩ := bdry_int H
  have l1 (y) (hy : y ∈ [[c, c + k]]) := integral_add_adjacent_intervals
    (h1 y hy _ left_mem_uIcc _ (half_mem a h)) (h1 y hy _ (half_mem a h) _ right_mem_uIcc)
  have l2 (y) (hy : y ∈ [[a, a + h]]) := integral_add_adjacent_intervals
    (h2 y hy _ left_mem_uIcc _ (half_mem c k)) (h2 y hy _ (half_mem c k) _ right_mem_uIcc)
  simp only [bdry, add_assoc, add_halves]
  rw [← l1 _ left_mem_uIcc, ← l1 _ right_mem_uIcc, ← l2 _ left_mem_uIcc, ← l2 _ right_mem_uIcc]
  module

theorem bdry_exact (A B : E) (p : ℂ) (a h c k : ℝ) :
    bdry (fun z => A + (z - p) • B) a h c k = 0 := by
  let G (z : ℂ) : E := z • A + ((z - p) ^ 2 / 2) • B
  have hG (z : ℂ) : HasDerivAt G (A + (z - p) • B) z := by
    have h1 := (((hasDerivAt_id z).sub_const p).pow 2).div_const 2
    convert! ((hasDerivAt_id z).smul_const A).add (h1.smul_const B) using 1
    simp
  have l1 (s t y : ℝ) : ∫ x : ℝ in s..t, (A + (x + y * I - p) • B) = G (t + y * I) - G
      (s + y * I) :=
    integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G (x + y * I))
      (fun x _ => by
        simpa [Function.comp_def] using (hG (x + y * I)).scomp x (ofRealCLM.hasDerivAt.add_const
            (y * I)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have l2 (s t x : ℝ) : I • ∫ y : ℝ in s..t, (A + (x + y * I - p) • B) =
      G (x + t * I) - G (x + s * I) := by
    rw [← intervalIntegral.integral_smul]
    refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G (x + y * I)) (fun y _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simpa [Function.comp_def] using (hG (x + y * I)).scomp y
        ((ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ))
  simp only [bdry, l1, l2]
  abel

theorem bdry_sub {f : ℂ → E} {a h c k : ℝ} (H : ContinuousOn f ([[a, a + h]] ×ℂ [[c, c + k]]))
    (A B : E) (p : ℂ) :
    bdry f a h c k = bdry (fun z => f z - (A + (z - p) • B)) a h c k := by
  have hg : Continuous fun z : ℂ => A + (z - p) • B := by fun_prop
  obtain ⟨h1, h2⟩ := bdry_int H
  obtain ⟨g1, g2⟩ := bdry_int hg.continuousOn (a := a) (h := h) (c := c) (k := k)
  have l1 (y) (hy : y ∈ [[c, c + k]]) := integral_sub
    (h1 y hy _ left_mem_uIcc _ right_mem_uIcc) (g1 y hy _ left_mem_uIcc _ right_mem_uIcc)
  have l2 (y) (hy : y ∈ [[a, a + h]]) := integral_sub
    (h2 y hy _ left_mem_uIcc _ right_mem_uIcc) (g2 y hy _ left_mem_uIcc _ right_mem_uIcc)
  rw [← sub_zero (bdry f a h c k), ← bdry_exact A B p a h c k]
  simp only [bdry]
  rw [l1 _ left_mem_uIcc, l1 _ right_mem_uIcc, l2 _ left_mem_uIcc, l2 _ right_mem_uIcc]
  module

omit [CompleteSpace E] in
theorem bdry_le {f : ℂ → E} {a h c k C : ℝ}
    (H : ∀ z ∈ [[a, a + h]] ×ℂ [[c, c + k]], ‖f z‖ ≤ C) :
    ‖bdry f a h c k‖ ≤ 2 * C * (|h| + |k|) := by
  have l1 (y) (hy : y ∈ [[c, c + k]]) : ‖∫ x : ℝ in a..a + h, f (x + y * I)‖ ≤ C * |h| := by
    simpa using norm_integral_le_of_norm_le_const (a := a) (b := a + h) (C := C)
      (f := fun x : ℝ => f (x + y * I))
      fun x hx => H _ (by simp [mem_reProdIm, hy, uIoc_subset_uIcc hx])
  have l2 (x) (hx : x ∈ [[a, a + h]]) : ‖I • ∫ y : ℝ in c..c + k, f (x + y * I)‖ ≤ C * |k| := by
    simpa [norm_smul] using norm_integral_le_of_norm_le_const (a := c) (b := c + k) (C := C)
      (f := fun y : ℝ => f (x + y * I))
      fun y hy => H _ (by simp [mem_reProdIm, hx, uIoc_subset_uIcc hy])
  have h1 := l1 _ left_mem_uIcc
  have h2 := l1 _ right_mem_uIcc
  have h3 := l2 _ left_mem_uIcc
  have h4 := l2 _ right_mem_uIcc
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le h1 h2) h4) h3).trans ?_
  linarith

theorem bdry_eq_zero {f : ℂ → E} {a h c k : ℝ}
    (H : DifferentiableOn ℂ f ([[a, a + h]] ×ℂ [[c, c + k]])) : bdry f a h c k = 0 := by
  let Q (n : ℕ) (p : ℝ × ℝ) : Set ℂ := [[p.1, p.1 + h / 2 ^ n]] ×ℂ [[p.2, p.2 + k / 2 ^ n]]
  let J (n : ℕ) (p : ℝ × ℝ) := ‖bdry f p.1 (h / 2 ^ n) p.2 (k / 2 ^ n)‖
  have step (n : ℕ) (p : {p // Q n p ⊆ Q 0 (a, c)}) : ∃ q : {p // Q (n + 1) p ⊆ Q 0 (a, c)},
      Q (n + 1) q ⊆ Q n p ∧ J n p ≤ 4 * J (n + 1) q := by
    obtain ⟨⟨s, t⟩, hp⟩ := p
    have hc : ContinuousOn f (Q n (s, t)) := (H.mono (by simpa [Q] using hp)).continuousOn
    have hs := bdry_split hc
    simp only [div_div, ← pow_succ] at hs
    have hu (s h : ℝ) : s + h / 2 ^ (n + 1) ∈ [[s, s + h / 2 ^ n]] := by
      simpa [pow_succ, div_div] using half_mem s (h / 2 ^ n)
    have hv (s h : ℝ) : s + h / 2 ^ (n + 1) + h / 2 ^ (n + 1) = s + h / 2 ^ n := by
      rw [pow_succ]; ring
    have sub (x y : ℝ) (hx : x = s ∨ x = s + h / 2 ^ (n + 1))
        (hy : y = t ∨ y = t + k / 2 ^ (n + 1)) : Q (n + 1) (x, y) ⊆ Q n (s, t) := by
      refine reProdIm_subset_iff.2 (prod_mono ?_ ?_)
      · obtain rfl | rfl := hx
        · exact uIcc_subset_uIcc left_mem_uIcc (hu _ _)
        · exact uIcc_subset_uIcc (hu _ _) (by simp only [hv]; exact right_mem_uIcc)
      · obtain rfl | rfl := hy
        · exact uIcc_subset_uIcc left_mem_uIcc (hu _ _)
        · exact uIcc_subset_uIcc (hu _ _) (by simp only [hv]; exact right_mem_uIcc)
    by_contra! hq
    have q (x y : ℝ) (hx : x = s ∨ x = s + h / 2 ^ (n + 1))
        (hy : y = t ∨ y = t + k / 2 ^ (n + 1)) : 4 * J (n + 1) (x, y) < J n (s, t) :=
      hq ⟨(x, y), (sub x y hx hy).trans hp⟩ (sub x y hx hy)
    have h1 := q s t (.inl rfl) (.inl rfl)
    have h2 := q _ t (.inr rfl) (.inl rfl)
    have h3 := q s _ (.inl rfl) (.inr rfl)
    have h4 := q _ _ (.inr rfl) (.inr rfl)
    have h5 : J n (s, t) ≤ _ := hs ▸ norm_add₄_le
    simp only [J] at *
    linarith
  choose g hg hg' using step
  let u (n : ℕ) : {p // Q n p ⊆ Q 0 (a, c)} := Nat.rec ⟨(a, c), subset_rfl⟩ g n
  have hJ (n) : ‖bdry f a h c k‖ ≤ 4 ^ n * J n (u n).1 := by
    induction n with
    | zero => simp [J, u]
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      gcongr
      exact hg' n (u n)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Q n (u n).1) (fun n => (hg n (u n) : Q (n + 1) (u (n + 1)).1 ⊆ _))
    (fun n => ⟨⟨(u n).1.1, (u n).1.2⟩, by simp [Q, mem_reProdIm]⟩)
    (isCompact_uIcc.reProdIm isCompact_uIcc)
    (fun n => (isCompact_uIcc.reProdIm isCompact_uIcc).isClosed)
  rw [mem_iInter] at hp
  have hp0 : p ∈ [[a, a + h]] ×ℂ [[c, c + k]] := by simpa [Q, u] using hp 0
  obtain ⟨f', hf'⟩ := H p hp0
  let D := |h| + |k|
  have hD : 0 ≤ D := by positivity
  have near (n : ℕ) (z) (hz : z ∈ Q n (u n).1) : ‖z - p‖ ≤ D / 2 ^ n := by
    have h1 := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (hp n).1 hz.1)
    have h2 := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (hp n).2 hz.2)
    refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add h1 h2).trans_eq ?_)
    simp [D, abs_div, add_div]
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
      (norm_nonneg _))
  have hη : 0 < ε / (2 * D ^ 2 + 1) := by positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1
    (hasFDerivWithinAt_iff_isLittleO.1 hf' |>.def hη)
  obtain ⟨n, hn⟩ := ((tendsto_const_nhds (x := D)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (gt_mem_nhds hδ) |>.exists
  have hz := near n
  have hc : ContinuousOn f (Q n (u n).1) := (H.mono (by simpa [Q] using (u n).2)).continuousOn
  have hs := bdry_sub hc (f p) (f' 1) p
  have hle : J n (u n).1 ≤ 2 * (ε / (2 * D ^ 2 + 1) * (D / 2 ^ n)) * (D / 2 ^ n) := by
    simp only [J]
    rw [hs]
    refine (bdry_le (C := ε / (2 * D ^ 2 + 1) * (D / 2 ^ n)) fun z h => ?_).trans_eq ?_
    · have h1 := hb ⟨mem_ball_iff_norm.2 ((hz z h).trans_lt hn), (by simpa [Q] using (u n).2 h)⟩
      have h2 : f z - (f p + (z - p) • f' 1) = f z - f p - f' (z - p) := by
        rw [← map_smul, smul_eq_mul, mul_one, sub_sub]
      rw [h2]
      exact h1.trans (by gcongr; exact hz z h)
    · simp [D, abs_div, add_div]
  refine ((hJ n).trans (mul_le_mul_of_nonneg_left hle (by positivity))).trans ?_
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h4]
  calc _ = ε * (2 * D ^ 2 / (2 * D ^ 2 + 1)) := by field_simp
    _ ≤ ε * 1 := by gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
    _ = ε := mul_one ε

theorem rectZ : type_of% @Complex.integral_boundary_rect_eq_zero_of_differentiableOn := by
  intro E _ _ f z w H
  by_cases hE : CompleteSpace E
  · have h1 (a b : ℝ) : a + (b - a) = b := add_sub_cancel a b
    simpa only [bdry, h1] using
      bdry_eq_zero (f := f) (a := z.re) (h := w.re - z.re) (c := z.im) (k := w.im - z.im)
        (by simpa only [h1] using H)
  · simp [intervalIntegral, integral, hE]
end
end

section
open Filter Topology
section
open Complex Set MeasureTheory intervalIntegral Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem cinv : type_of% @circleIntegral.integral_sub_inv_of_mem_ball := by
  intro c w R hw
  have hR : 0 < R := dist_nonneg.trans_lt hw
  have A : CircleIntegrable (fun _ => (1 : ℂ)) c R := continuousOn_const.circleIntegrable'
  have H := hasSum_two_pi_I_cauchyPowerSeries_integral A (mem_ball_iff_norm.1 hw)
  simp only [smul_eq_mul, mul_one, add_sub_cancel] at H
  refine H.unique ?_
  have h0 : (∮ z in C(c, R), ((w - c) / (z - c)) ^ 0 * (z - c)⁻¹) = 2 * Real.pi * I := by
    simp [hR.ne']
  refine h0 ▸ hasSum_single 0 fun n hn => ?_
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun z => -(w - c) ^ n / n * ((z - c)⁻¹) ^ n) hR.le fun z hz => ?_
  have hz : z - c ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hz hR.ne')
  convert! (((((hasDerivAt_id z).sub_const c).inv hz).pow n).const_mul
    (-(w - c) ^ n / n)).hasDerivWithinAt using 1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [id, Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  simp only [Pi.inv_apply, inv_pow, div_pow]
  field_simp
  ring

/-- Cauchy's formula for a function with continuous derivative: the integral of
`(z - w)⁻¹ • f (w + t (z - w))` does not depend on `t`. -/
theorem cauchyA {f f' : ℂ → E} {c w : ℂ} {R : ℝ} (hf : ContinuousOn f (closedBall c R))
    (hd : ∀ z ∈ ball c R, HasDerivAt f (f' z) z) (hc : ContinuousOn f' (ball c R))
    (hw : w ∈ ball c R) : (∮ z in C(c, R), (z - w)⁻¹ • f z) = (2 * Real.pi * I) • f w := by
  have hR : 0 < R := dist_nonneg.trans_lt hw
  let ζ := circleMap c R
  have hζ (θ : ℝ) : ζ θ - w ≠ 0 := sub_ne_zero.2 (circleMap_ne_mem_ball hw θ)
  have hζc : Continuous ζ := continuous_circleMap c R
  have hζ' : Continuous (deriv ζ) := by
    have : deriv ζ = fun θ => circleMap 0 R θ * I := funext (deriv_circleMap c R)
    rw [this]; exact (continuous_circleMap 0 R).mul_const I
  let p (s θ : ℝ) : ℂ := w + s * (ζ θ - w)
  have hp : Continuous fun x : ℝ × ℝ => p x.1 x.2 := by fun_prop
  let ψ (s : ℝ) : ℝ := |1 - s| * dist w c + |s| * R
  have hψ (s θ : ℝ) : dist (p s θ) c ≤ ψ s := by
    have h1 : p s θ - c = (1 - s : ℝ) * (w - c) + s * (ζ θ - c) := by
      simp only [p]; push_cast; ring
    have h2 : ‖ζ θ - c‖ = R := by simp [ζ, abs_of_pos hR]
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, h2, norm_real, norm_real, ← dist_eq_norm w]; rfl
  let Φ (s θ : ℝ) : E := deriv ζ θ • (ζ θ - w)⁻¹ • f (p s θ)
  have hcont : ContinuousOn (fun s => ∫ θ in 0..2 * Real.pi, Φ s θ) (Icc 0 1) := by
    let q (s : ℝ) : ℝ := max 0 (min 1 s)
    have hq : Continuous fun x : ℝ × ℝ => Φ (q x.1) x.2 := by
      refine (hζ'.comp continuous_snd).smul (((hζc.comp continuous_snd).sub continuous_const |>.inv₀
        fun x => hζ x.2).smul (hf.comp_continuous (hp.comp (by fun_prop :
          Continuous fun x : ℝ × ℝ => (q x.1, x.2))) fun x => (hψ _ _).trans ?_))
      have h0 : 0 ≤ q x.1 := le_max_left _ _
      have h1 : q x.1 ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simp only [ψ, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
      nlinarith [mul_le_mul_of_nonneg_left (mem_ball.1 hw).le (sub_nonneg.2 h1)]
    refine (continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s θ => Φ (q s) θ) hq 0 (2 * Real.pi)).continuousOn.congr
      fun s hs => ?_
    simp only [q, min_eq_right hs.2, max_eq_right hs.1]
  have hder (t : ℝ) (ht : t ∈ Ico 0 1) :
      HasDerivWithinAt (fun s => ∫ θ in 0..2 * Real.pi, Φ s θ) 0 (Ici t) t := by
    have h1 : ψ t < R := by
      simp only [ψ, abs_of_nonneg ht.1, abs_of_pos (sub_pos.2 ht.2)]
      nlinarith [mul_lt_mul_of_pos_left (mem_ball.1 hw) (sub_pos.2 ht.2)]
    obtain ⟨r, hr, hrR⟩ := exists_between h1
    have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
    obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn (hc.mono hsub)
    have hS : {s | ψ s < r} ∈ 𝓝 t :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hr
    have hmem (s) (hs : ψ s < r) (θ) : p s θ ∈ closedBall c r := (hψ s θ).trans hs.le
    let Φ' (s θ : ℝ) : E := deriv ζ θ • f' (p s θ)
    have hpt (s : ℝ) : Continuous (p s) := hp.comp (by fun_prop : Continuous fun θ => (s, θ))
    have c1 (s) (hs : ψ s < r) : Continuous (Φ s) :=
      hζ'.smul (((hζc.sub continuous_const).inv₀ hζ).smul
        (hf.comp_continuous (hpt s) fun θ => ball_subset_closedBall (hsub (hmem s hs θ))))
    have c2 (s) (hs : ψ s < r) : Continuous (Φ' s) :=
      hζ'.smul (hc.comp_continuous (hpt s) fun θ => hsub (hmem s hs θ))
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := Φ) (F' := Φ')
      (a := 0) (b := 2 * Real.pi) (bound := fun _ => R * M) hS
      (Filter.eventually_of_mem hS fun s hs => (c1 s hs).aestronglyMeasurable)
      ((c1 t hr).intervalIntegrable _ _) (c2 t hr).aestronglyMeasurable
      (.of_forall fun θ _ s hs => ?_) intervalIntegrable_const
      (.of_forall fun θ _ s hs => ?_)).2
    · have h0 : ∫ θ in 0..2 * Real.pi, Φ' t θ = 0 := by
        rcases eq_or_ne t 0 with rfl | h0
        · have := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => z • f' w)
            (f' := fun _ => f' w) (c := c) hR.le fun z _ => by
              simpa using ((hasDerivAt_id z).smul_const (f' w)).hasDerivWithinAt
          simp only [Φ', p, ofReal_zero, zero_mul, add_zero]
          exact this
        · refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
            (f := fun z => (t : ℂ)⁻¹ • f (w + t * (z - w))) (f' := fun z => f' (w + t * (z - w)))
            (c := c) hR.le fun z hz => ?_
          have h3 : HasDerivAt (fun z : ℂ => w + t * (z - w)) t z := by
            simpa using (((hasDerivAt_id z).sub_const w).const_mul (t : ℂ)).const_add w
          have hz : w + t * (z - w) ∈ ball c R := by
            obtain ⟨θ, rfl⟩ : z ∈ range ζ := by
              rw [range_circleMap, abs_of_pos hR]; exact hz
            exact hsub (hmem t hr θ)
          have h4 := ((hd _ hz).scomp z h3).const_smul (t : ℂ)⁻¹
          rw [inv_smul_smul₀ (ofReal_ne_zero.2 h0)] at h4
          exact h4.hasDerivWithinAt
      exact (h0 ▸ key).hasDerivWithinAt
    · have h2 : ‖deriv ζ θ‖ = R := by simp [ζ, deriv_circleMap, abs_of_pos hR]
      rw [norm_smul, h2]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem s hs θ)) hR.le
    · have h3 : HasDerivAt (fun s : ℝ => p s θ) (ζ θ - w) s := by
        simpa [p] using ((ofRealCLM.hasDerivAt (x := s)).mul_const (ζ θ - w)).const_add w
      have h4 := (((hd _ (hsub (hmem s hs θ))).scomp s h3).const_smul (ζ θ - w)⁻¹).const_smul
          (deriv ζ θ)
      rwa [inv_smul_smul₀ (hζ θ)] at h4
  have := constant_of_has_deriv_right_zero hcont hder 1 (right_mem_Icc.2 zero_le_one)
  have e1 : (∫ θ in 0..2 * Real.pi, Φ 1 θ) = ∮ z in C(c, R), (z - w)⁻¹ • f z := by
    simp [Φ, p, circleIntegral, ζ]
  have e0 : (∫ θ in 0..2 * Real.pi, Φ 0 θ) = ∮ z in C(c, R), (z - w)⁻¹ • f w := by
    simp [Φ, p, circleIntegral, ζ]
  rw [← e1, this, e0, circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball hw]

theorem cauchyF : type_of% @DiffContOnCl.circleIntegral_sub_inv_smul := by
  intro E _ _ _ R c w f hf hw
  have hR : R ≠ 0 := (dist_nonneg.trans_lt hw).ne'
  exact cauchyA hf.continuousOn_ball (fun z hz => (hf.differentiableAt isOpen_ball hz).hasDerivAt)
    (hf.differentiableOn.deriv isOpen_ball).continuousOn hw

theorem analyticD : type_of% @DifferentiableOn.analyticAt := by
  intro E _ _ _ s f z hf hs
  obtain ⟨r, hr, hrs⟩ := nhds_basis_ball.mem_iff.1 hs
  have hf := hf.mono hrs
  obtain ⟨g, hg⟩ := hf.isExactOn_ball
  have hsub : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (half_lt_self hr)
  have hgc : ContinuousOn g (closedBall z (r / 2)) :=
    fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt
  lift r / 2 to NNReal using (half_pos hr).le with ρ hρ
  have hp : 0 < ρ := by rw [← NNReal.coe_pos, hρ]; exact half_pos hr
  have hρ0 : (0 : ℝ) ≤ ρ := ρ.2
  have hci : CircleIntegrable g z ρ := (hgc.mono sphere_subset_closedBall).circleIntegrable hρ0
  have h1 := hasFPowerSeriesOn_cauchy_integral hci hp
  have h2 : AnalyticAt ℂ g z := by
    refine h1.analyticAt.congr (Filter.eventually_of_mem (ball_mem_nhds z
        (NNReal.coe_pos.2 hp)) fun w hw => ?_)
    dsimp only
    rw [cauchyA hgc (fun x hx => hg x (hsub (ball_subset_closedBall hx)))
      (hf.continuousOn.mono (ball_subset_closedBall.trans hsub)) hw,
          inv_smul_smul₀ two_pi_I_ne_zero]
  exact h2.deriv.congr (Filter.eventually_of_mem (ball_mem_nhds z hr) fun w hw => (hg w hw).deriv)

theorem punct : type_of% @Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt :=
    by
  intro E _ _ _ f c hd hc
  let h (z : ℂ) : E := (z - c) • f z
  have h0 : HasDerivAt h (f c) c := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [slope, h, inv_smul_smul₀ (sub_ne_zero.2 hz)]
  have h1 : AnalyticAt ℂ h c := by
    obtain ⟨s, hs, hs'⟩ := (eventually_nhdsWithin_iff.1 hd).exists_mem
    refine DifferentiableOn.analyticAt (fun z hz => ?_) hs
    rcases eq_or_ne z c with rfl | hz'
    · exact h0.differentiableAt.differentiableWithinAt
    · exact (((differentiableAt_id.sub_const c)).smul (hs' z hz hz')).differentiableWithinAt
  -- Cauchy's formula for `h` gives Cauchy's formula for `f` near `c`, away from `c`.
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.1 h1.eventually_analyticAt
  have hrn : (0 : ℝ) ≤ r := hr.le
  lift r to NNReal using hrn
  have hh : DiffContOnCl ℂ h (ball c r) :=
    ⟨fun z hz => (hs (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, by
      rw [closure_ball c hr.ne']
      exact fun z hz => (hs hz).continuousAt.continuousWithinAt⟩
  have hne {z v : ℂ} (hz : z ∈ sphere c r) (hv : v ∈ ball c r) : z - v ≠ 0 :=
    sub_ne_zero.2 fun h => (mem_ball.1 hv).ne (h ▸ mem_sphere.1 hz)
  have hcc := mem_ball_self (x := c) hr
  have hfc : ContinuousOn f (sphere c r) := by
    refine ContinuousOn.congr (f := fun z => (z - c)⁻¹ • h z)
      (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hne hz hcc).smul
        (hh.continuousOn_ball.mono sphere_subset_closedBall)) fun z hz => ?_
    simp only [h, inv_smul_smul₀ (hne hz hcc)]
  have hci : CircleIntegrable f c r := hfc.circleIntegrable hr.le
  have h2 := (hasFPowerSeriesOn_cauchy_integral hci (NNReal.coe_pos.1 hr)).analyticAt
  refine h2.congr ?_
  have h3 : (fun w => (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z) =ᶠ[𝓝[≠] c] f := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds c hr)] with w hw hw'
    have hi {v} (hv : v ∈ ball c r) : CircleIntegrable (fun z => (z - v)⁻¹ • h z) c r :=
      (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hne hz hv).smul
        (hh.continuousOn_ball.mono sphere_subset_closedBall)).circleIntegrable hr.le
    have h4 := congrArg₂ (· - ·) (hh.circleIntegral_sub_inv_smul hw')
      (hh.circleIntegral_sub_inv_smul hcc)
    rw [← circleIntegral.integral_sub (hi hw') (hi hcc)] at h4
    have h5 : (∮ z in C(c, r), ((z - w)⁻¹ • h z - (z - c)⁻¹ • h z)) =
        (w - c) • ∮ z in C(c, r), (z - w)⁻¹ • f z := by
      rw [← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr hr.le fun z hz => ?_
      have h6 := hne hz hcc
      have h7 := hne hz hw'
      simp only [h, smul_smul, ← sub_smul]
      congr 1
      field_simp
      ring
    rw [h5] at h4
    have h0 : h c = 0 := by simp [h]
    rw [h0, smul_zero, sub_zero, smul_comm _ (w - c) (f w), smul_right_inj (sub_ne_zero.2 hw)] at h4
    rw [h4, inv_smul_smul₀ two_pi_I_ne_zero]
  exact (h2.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).1 h3

theorem derivle : type_of% @Complex.norm_deriv_le_of_forall_mem_sphere_norm_le := by
  intro F _ _ c R C f hR hf hC
  let e : F →L[ℂ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have he (x) : ‖e x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
  have hd := (hf.differentiableAt isOpen_ball (mem_ball_self hR)).hasDerivAt
  have hg : DiffContOnCl ℂ (e ∘ f) (ball c R) := e.differentiable.comp_diffContOnCl hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (c + R) (by simp [hR.le]))
  have key (w) (hw : w ∈ ball c R) : ‖f w - f c‖ ≤ C / (R - ‖w - c‖) * ‖w - c‖ := by
    have hw' : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
    have hi (v) (hv : v ∈ ball c R) : CircleIntegrable (fun z => (z - v)⁻¹ • (e ∘ f) z) c R :=
      ((((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.2 (fun h => (mem_ball.1 hv).ne (by
              obtain rfl : z = v := h; exact mem_sphere.1 hz))).smul
        (hg.continuousOn_ball.mono sphere_subset_closedBall))).circleIntegrable hR.le
    have h1 := congrArg₂ (· - ·) (hg.circleIntegral_sub_inv_smul hw)
      (hg.circleIntegral_sub_inv_smul (mem_ball_self hR))
    rw [← circleIntegral.integral_sub (hi w hw) (hi c (mem_ball_self hR)), ← smul_sub] at h1
    have h2 := congrArg norm h1
    have h3 := circleIntegral.norm_integral_le_of_norm_le_const (c := c) (R := R)
      (C := ‖w - c‖ / ((R - ‖w - c‖) * R) * C) (f := fun z => (z - w)⁻¹ • (e ∘ f) z - (z - c)⁻¹ •
          (e ∘ f) z)
      hR.le fun z hz => ?_
    · rw [h2, norm_smul, Function.comp, Function.comp, ← map_sub, he] at h3
      have h4 : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [h4, mul_assoc (2 * Real.pi), mul_le_mul_iff_right₀ Real.two_pi_pos] at h3
      refine h3.trans_eq ?_
      have := (sub_pos.2 hw').ne'
      field_simp
    · have h5 : ‖z - c‖ = R := mem_sphere_iff_norm.1 hz
      have h6 : R - ‖w - c‖ ≤ ‖z - w‖ := by
        have := norm_sub_norm_le (z - c) (w - c)
        rwa [h5, sub_sub_sub_cancel_right] at this
      have h7 : 0 < R - ‖w - c‖ := sub_pos.2 hw'
      have h8 : z - w ≠ 0 := norm_pos_iff.1 (h7.trans_le h6)
      have h9 : z - c ≠ 0 := norm_pos_iff.1 (h5 ▸ hR)
      rw [← sub_smul, norm_smul, inv_sub_inv h8 h9, sub_sub_sub_cancel_left, norm_div, norm_mul, h5,
        Function.comp, he]
      gcongr
      exact hC z hz
  have ht : Tendsto (fun w => C / (R - ‖w - c‖)) (𝓝[≠] c) (𝓝 (C / R)) := by
    have : ContinuousAt (fun w => C / (R - ‖w - c‖)) c :=
      continuousAt_const.div (by fun_prop) (by simpa using hR.ne')
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd).norm ht ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds c hR)] with w hw hw'
  rw [slope, vsub_eq_sub, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hw)),
    mul_comm]
  exact key w hw'
end
end

section
open MeasureTheory Filter Topology Set Pointwise in
/-- Round every coordinate down to a multiple of `x⁻¹`. The points that are rounded into `s` form
a union of cubes, one for each lattice point in `s`, and the indicator functions converge outside
the frontier. -/
theorem latvol : type_of% @tendsto_card_div_pow_atTop_volume' := by
  intro ι s _ h1 h2 h3 _
  let r (x : ℝ) (v : ι → ℝ) : ι → ℝ := fun i => ⌊x * v i⌋ / x
  have hr (x : ℝ) : Measurable (r x) := by fun_prop
  have hd {x : ℝ} (hx : 0 < x) (v : ι → ℝ) : dist (r x v) v ≤ x⁻¹ := by
    refine (dist_pi_le_iff (inv_nonneg.2 hx.le)).2 fun i => ?_
    have := Int.floor_le (x * v i)
    have := Int.lt_floor_add_one (x * v i)
    rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ hx,
      ← sub_le_iff_le_add', le_div_iff₀ hx]
    constructor
    · nlinarith [inv_mul_cancel₀ hx.ne']
    · nlinarith [inv_mul_cancel₀ hx.ne']
  have hcount {x : ℝ} (hx : 0 < x) : volume.real (r x ⁻¹' s) =
      (Nat.card ↑(s ∩ x⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) : ℝ) /
        x ^ Fintype.card ι := by
    let c (a : ι → ℤ) : ι → ℝ := fun i => a i / x
    let Z : Set (ι → ℤ) := c ⁻¹' s
    have hc : Function.Injective c := fun a b h => funext fun i =>
      Int.cast_injective ((div_left_inj' hx.ne').1 (congrFun h i))
    have e1 : s ∩ x⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) = c '' Z := by
      ext v
      rw [mem_inter_iff, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hx.ne'), inv_inv,
          SetLike.mem_coe,
        Module.Basis.mem_span_iff_repr_mem]
      constructor
      · rintro ⟨hv, h⟩
        choose a ha using h
        have : c a = v := funext fun i => by
          have := ha i
          simp at this
          simp [c, this, hx.ne']
        exact ⟨a, show c a ∈ s from this ▸ hv, this⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, fun i => ⟨a i, by simp [c, mul_div_cancel₀ _ hx.ne']⟩⟩
    have e2 : r x ⁻¹' s = ⋃ a ∈ Z, univ.pi fun i => Ico (a i / x) ((a i + 1) / x) := by
      ext v
      have h0 (a : ι → ℤ) : (v ∈ univ.pi fun i => Ico (a i / x) ((a i + 1) / x)) ↔
          (fun i => ⌊x * v i⌋) = a := by
        rw [mem_univ_pi, funext_iff]
        refine forall_congr' fun i => ?_
        rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀' hx, lt_div_iff₀' hx]
      simp only [mem_iUnion, h0, exists_prop, exists_eq_right', Z, mem_preimage]
      rfl
    have e3 (a : ι → ℤ) : volume (univ.pi fun i => Ico (a i / x) ((a i + 1) / x)) =
        ENNReal.ofReal (x⁻¹ ^ Fintype.card ι) := by
      rw [volume_pi_pi, ENNReal.ofReal_pow (inv_nonneg.2 hx.le)]
      simp [Real.volume_Ico, ← sub_div]
    rw [Measure.real, e2, measure_biUnion Z.to_countable]
    · simp only [e3]
      rw [ENNReal.tsum_const, e1, Nat.card_image_of_injective hc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), inv_pow, div_eq_mul_inv]
      congr 1
      rcases finite_or_infinite Z with h | h
      · rw [ENat.card_eq_coe_natCard]; rfl
      · simp
    · intro a _ b _ hab
      refine disjoint_left.2 fun v ha hb => hab (funext fun i => ?_)
      have ha := ha i (mem_univ i)
      have hb := hb i (mem_univ i)
      rw [mem_Ico, div_le_iff₀' hx, lt_div_iff₀' hx, ← Int.floor_eq_iff] at ha hb
      exact ha.symm.trans hb
    · exact fun a _ => MeasurableSet.univ_pi fun i => measurableSet_Ico
  refine Tendsto.congr' (f₁ := fun x => volume.real (r x ⁻¹' s))
    ((eventually_gt_atTop 0).mono fun x hx => hcount hx) ?_
  refine (ENNReal.tendsto_toReal h1.measure_lt_top.ne).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator atTop h2 (fun x => hr x h2)
    (Metric.isOpen_thickening (δ := 2) (E := s)).measurableSet h1.thickening.measure_lt_top.ne ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx v hv
    refine Metric.mem_thickening_iff.2 ⟨_, hv, ?_⟩
    rw [dist_comm]
    exact ((hd (one_pos.trans_le hx) v).trans (inv_le_one_of_one_le₀ hx)).trans_lt one_lt_two
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with v hv
    have ht : Tendsto (fun x => r x v) atTop (𝓝 v) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
        ((eventually_gt_atTop 0).mono fun x hx => hd hx v) tendsto_inv_atTop_zero
    by_cases hs : v ∈ s
    · have : s ∈ 𝓝 v := by
        by_contra h
        exact hv ⟨subset_closure hs, h ∘ mem_interior_iff_mem_nhds.1⟩
      filter_upwards [ht this] with x hx using iff_of_true hx hs
    · have : sᶜ ∈ 𝓝 v := by
        by_contra h
        refine hv (frontier_compl s ▸ ⟨subset_closure hs, h ∘ mem_interior_iff_mem_nhds.1⟩)
      filter_upwards [ht this] with x hx using iff_of_false hx hs
end

section
open Polynomial in
theorem rootsU : type_of% @IsSepClosed.hasEnoughRootsOfUnity := by
  intro F _ n h _
  have : NeZero n := .of_neZero_natCast F
  have hcy := rootsOfUnity.isCyclic F n
  have hs : (X ^ n - C (1 : F)).Separable := separable_X_pow_sub_C 1 h.out one_ne_zero
  have hc : Nat.card (rootsOfUnity n F) = n := by
    classical
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots F n), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (nthRoots n (1 : F)).toFinset fun _ => Multiset.mem_toFinset,
      Multiset.toFinset_card_of_nodup (by rw [nthRoots]; exact nodup_roots hs), nthRoots,
      ← (IsSepClosed.splits_of_separable _ hs).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  obtain ⟨g, hg⟩ := hcy.exists_generator
  have ho := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hc
  refine ⟨⟨((g : Fˣ) : F), ?_⟩, hcy⟩
  have e (m : ℕ) (h : orderOf ((g : Fˣ) : F) = m) : IsPrimitiveRoot ((g : Fˣ) : F) m :=
      h ▸ .orderOf _
  exact e n (orderOf_units.trans ((Subgroup.orderOf_coe g).trans ho))
end

section
theorem rectS : type_of% @Complex.Convex.rectangle_subset := by
  intro U hU z w hz hw h1 h2 p hp
  obtain ⟨hr, hi⟩ := hp
  have hx (y : ℝ) (ha : (z.re + y * Complex.I : ℂ) ∈ U) (hb : (w.re + y * Complex.I : ℂ) ∈ U) :
      (p.re + y * Complex.I : ℂ) ∈ U := by
    rw [Set.mem_preimage, ← segment_eq_uIcc] at hr
    obtain ⟨a, b, h0, h1, hab, h⟩ := hr
    convert hU ha hb h0 h1 hab using 1
    apply Complex.ext <;> simp [← h, ← add_mul, hab]
  have ha := hx z.im (by rwa [Complex.re_add_im]) h2
  have hb := hx w.im h1 (by rwa [Complex.re_add_im])
  rw [Set.mem_preimage, ← segment_eq_uIcc] at hi
  obtain ⟨a, b, h0, h1, hab, h⟩ := hi
  convert hU ha hb h0 h1 hab using 1
  apply Complex.ext <;> simp [← h, ← add_mul, hab]

open Module in
theorem intHull : type_of% @interior_convexHull_nonempty_iff_affineSpan_eq_top := by
  intro V _ _ _ s
  refine ⟨affineSpan_eq_top_of_nonempty_interior, fun h => ?_⟩
  obtain ⟨x, hx⟩ : s.Nonempty := by
    rw [← affineSpan_nonempty ℝ, h]
    exact ⟨0, trivial⟩
  have hs : ⊤ ≤ Submodule.span ℝ ((· -ᵥ x) '' s) := by
    rw [← vectorSpan_eq_span_vsub_set_right ℝ hx, ← direction_affineSpan, h,
      AffineSubspace.direction_top]
  obtain ⟨ι, _, b, hb⟩ : ∃ (ι : Type _) (_ : Fintype ι) (b : Basis ι ℝ V), ∀ i, b i + x ∈ s := by
    refine ⟨_, FiniteDimensional.fintypeBasisIndex (Basis.ofSpan hs), Basis.ofSpan hs, fun i => ?_⟩
    obtain ⟨y, hy, e⟩ := Basis.ofSpan_subset hs ⟨i, rfl⟩
    have e : y - x = Basis.ofSpan hs i := e
    rwa [← e, sub_add_cancel]
  have hc i : Continuous fun y => b.repr (y - x) i :=
    ((b.coord i).continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
  let U := {y | ∑ i, b.repr (y - x) i < 1} ∩ ⋂ i, {y | 0 < b.repr (y - x) i}
  have hU : IsOpen U := (isOpen_lt (continuous_finsetSum _ fun i _ => hc i) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i))
  obtain ⟨c, h1, h2⟩ : ∃ c : ℝ, 0 < c ∧ ∑ i, b.equivFun (b.equivFun.symm fun _ => c⁻¹) i < 1 := by
    refine ⟨Fintype.card ι + 1, by positivity, ?_⟩
    simp only [LinearEquiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  refine Set.Nonempty.mono (hU.subset_interior_iff.2 fun y hy => ?_)
    ⟨x + b.equivFun.symm fun _ => c⁻¹, ?_, ?_⟩
  · have hp i : 0 < b.repr (y - x) i := Set.mem_iInter.1 hy.2 i
    have := (convex_convexHull ℝ s).sum_mem (t := Finset.univ)
      (w := fun o : Option _ => o.elim (1 - ∑ i, b.repr (y - x) i) fun i => b.repr (y - x) i)
      (z := fun o => o.elim x fun i => b i + x)
      (fun o _ => by cases o with | none => exact sub_nonneg.2 hy.1.le | some i => exact (hp i).le)
      (by simp)
      (fun o _ => subset_convexHull ℝ s (by cases o with | none => exact hx | some i => exact hb i))
    convert this using 1
    simp only [Fintype.sum_option, Option.elim, smul_add, Finset.sum_add_distrib, b.sum_repr,
      ← Finset.sum_smul, sub_smul, one_smul]
    abel
  · simpa only [Set.mem_ofPred_eq, add_sub_cancel_left, b.equivFun_apply] using h2
  · refine Set.mem_iInter.2 fun i => ?_
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left, ← b.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    positivity
end

section
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sublinear functionals. -/
def Sublin (p : E → ℝ) : Prop :=
  (∀ c : ℝ, 0 < c → ∀ x, p (c • x) ≤ c * p x) ∧ ∀ x y, p (x + y) ≤ p x + p y

/-- Infima of families closed under sums and positive multiples are sublinear. -/
theorem infSub (P : E → ℝ → Prop) (h0 : ∀ x, ∃ a, P x a) (h1 : ∀ x, ∃ b, ∀ a, P x a → b ≤ a)
    (h2 : ∀ x y a b, P x a → P y b → ∃ c ≤ a + b, P (x + y) c)
    (h3 : ∀ c : ℝ, 0 < c → ∀ x a, P x a → P (c • x) (c * a)) :
    ∃ q : E → ℝ, Sublin q ∧ ∀ x a, P x a → q x ≤ a := by
  have le x a (h : P x a) : sInf {a | P x a} ≤ a :=
    csInf_le ((h1 x).imp fun b hb a h => hb a h) h
  have ge x b (h : ∀ a, P x a → b ≤ a) : b ≤ sInf {a | P x a} := le_csInf (h0 x) h
  refine ⟨fun x => sInf {a | P x a}, ⟨fun c hc x => ?_, fun x y => ?_⟩, le⟩
  · rw [← inv_mul_le_iff₀ hc]
    exact ge _ _ fun a ha => (inv_mul_le_iff₀ hc).2 (le _ _ (h3 c hc x a ha))
  · refine sub_le_iff_le_add.1 (ge _ _ fun a ha => sub_le_comm.1 (ge _ _ fun b hb => ?_))
    obtain ⟨c, hc, h⟩ := h2 x y a b ha hb
    exact sub_le_iff_le_add'.2 ((le _ _ h).trans hc)

/-- A minimal sublinear functional is linear. -/
theorem linBelow {N : E → ℝ} (hN : Sublin N) : ∃ g : E →ₗ[ℝ] ℝ, ∀ x, g x ≤ N x := by
  have zero {p : E → ℝ} (hp : Sublin p) : 0 ≤ p 0 := by
    have := hp.2 0 0
    rw [add_zero] at this
    exact (le_add_iff_nonneg_left _).1 this
  have neg {p : E → ℝ} (hp : Sublin p) x : -p (-x) ≤ p x := by
    have := hp.2 x (-x)
    rw [add_neg_cancel] at this
    exact neg_le_iff_add_nonneg.2 ((zero hp).trans this)
  obtain ⟨p, -, ⟨hp, hpN⟩, hmin⟩ := zorn_le_nonempty₀ (α := (E → ℝ)ᵒᵈ)
    {p | Sublin (E := E) p ∧ ∀ x, p x ≤ N x} (fun c hc hch q₀ hq₀ => by
      obtain ⟨q, hq, h⟩ := infSub (E := E) (fun x a => ∃ q ∈ c, q x = a) (fun x => ⟨_, q₀, hq₀,
          rfl⟩)
        (fun x => ⟨-N (-x), by
          rintro _ ⟨q, hq, rfl⟩
          exact (neg_le_neg ((hc hq).2 _)).trans (neg (hc hq).1 x)⟩)
        (by
          rintro x y _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
          rcases hch.total hq hr with h | h
          · exact ⟨_, ((hc hr).1.2 x y).trans (add_le_add_left (h x) _), r, hr, rfl⟩
          · exact ⟨_, ((hc hq).1.2 x y).trans (add_le_add_right (h y) _), q, hq, rfl⟩)
        (by
          rintro t ht x _ ⟨q, hq, rfl⟩
          refine ⟨q, hq, le_antisymm ((hc hq).1.1 t ht x) ?_⟩
          have := (hc hq).1.1 t⁻¹ (inv_pos.2 ht) (t • x)
          rwa [inv_smul_smul₀ ht.ne', le_inv_mul_iff₀ ht] at this)
      exact ⟨q, ⟨hq, fun x => (h x _ ⟨q₀, hq₀, rfl⟩).trans ((hc hq₀).2 x)⟩,
        fun r hr x => h x _ ⟨r, hr, rfl⟩⟩) N ⟨hN, fun _ => le_rfl⟩
  have hom (c : ℝ) (hc : 0 < c) x : p (c • x) = c * p x := by
    refine le_antisymm (hp.1 c hc x) ?_
    have := hp.1 c⁻¹ (inv_pos.2 hc) (c • x)
    rwa [inv_smul_smul₀ hc.ne', le_inv_mul_iff₀ hc] at this
  have add x y : p (x + y) = p x + p y := by
    refine le_antisymm (hp.2 x y) ?_
    obtain ⟨q, hq, h⟩ := infSub (E := E) (fun x a => ∃ t : ℝ, 0 < t ∧ p (x + t • y) - t * p y = a)
      (fun x => ⟨_, 1, one_pos, rfl⟩)
      (fun x => ⟨-p (-x), by
        rintro _ ⟨t, ht, rfl⟩
        have := hp.2 (-x) (x + t • y)
        rw [neg_add_cancel_left, hom t ht] at this
        exact neg_le_sub_iff_le_add'.2 this⟩)
      (by
        rintro x z _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
        refine ⟨_, ?_, t + s, add_pos ht hs, rfl⟩
        have := hp.2 (x + t • y) (z + s • y)
        rw [add_add_add_comm, ← add_smul] at this
        rw [add_mul, sub_add_sub_comm]
        exact sub_le_sub_right this _)
      (by
        rintro c hc x _ ⟨t, ht, rfl⟩
        refine ⟨c * t, mul_pos hc ht, ?_⟩
        rw [mul_smul, ← smul_add, hom c hc, mul_sub, mul_assoc])
    have hq' x : q x ≤ p x := by
      refine (h x _ ⟨1, one_pos, rfl⟩).trans ?_
      have := hp.2 x ((1 : ℝ) • y)
      rw [hom 1 one_pos] at this
      exact sub_le_iff_le_add.2 this
    have := (hmin ⟨hq, fun x => (hq' x).trans (hpN x)⟩ hq' x).trans (h x _ ⟨1, one_pos, rfl⟩)
    rw [one_smul, one_mul] at this
    exact le_sub_iff_add_le.1 this
  have h0 : p 0 = 0 := by simpa using add 0 0
  have hneg x : p (-x) = -p x := by
    have := add x (-x)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  refine ⟨⟨⟨p, add⟩, fun c x => ?_⟩, hpN⟩
  change p (c • x) = c * p x
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [← neg_neg (c • x), ← neg_smul, hneg, hom _ (neg_pos.2 h), neg_mul, neg_neg]
  · rw [zero_smul, h0, zero_mul]
  · exact hom c h x
end

theorem riesz : type_of% @riesz_extension := by
  intro E _ _ s f nonneg dense
  obtain ⟨N, hN, h⟩ := infSub (E := E) (fun y a => ∃ x : f.domain, (x : E) - y ∈ s ∧ f x = a)
    (fun y => by
      obtain ⟨x, hx⟩ := dense (-y)
      exact ⟨_, x, by rwa [sub_eq_add_neg], rfl⟩)
    (fun y => by
      obtain ⟨x, hx⟩ := dense y
      refine ⟨-f x, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have := nonneg (x + z) (by
        convert add_mem hx hz using 1
        rw [Submodule.coe_add]
        abel)
      rw [LinearPMap.map_add] at this
      exact neg_le_iff_add_nonneg'.2 this)
    (by
      rintro x y _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      refine ⟨_, le_rfl, a + b, ?_, f.map_add a b⟩
      rw [Submodule.coe_add, add_sub_add_comm]
      exact add_mem ha hb)
    (by
      rintro c hc x _ ⟨a, ha, rfl⟩
      refine ⟨c • a, ?_, f.map_smul c a⟩
      rw [Submodule.coe_smul, ← smul_sub]
      exact s.smul_mem hc.le ha)
  obtain ⟨g, hg⟩ := linBelow hN
  have hle (x : f.domain) : g x ≤ f x :=
    (hg x).trans (h _ _ ⟨x, by rw [sub_self]; exact zero_mem s, rfl⟩)
  refine ⟨g, fun x => le_antisymm (hle x) ?_, fun x hx => ?_⟩
  · have := hle (-x)
    rw [Submodule.coe_neg, map_neg, LinearPMap.map_neg] at this
    exact neg_le_neg_iff.1 this
  · have := (hg (-x)).trans (h _ _ ⟨0, by simpa using hx, rfl⟩)
    rw [map_neg, LinearPMap.map_zero] at this
    exact neg_nonpos.1 this
end

section
open Polynomial in
theorem wfPoly (K : Type*) [Field K] : WfDvdMonoid K[X] := by
  classical
  refine Subrelation.wf (r := InvImage (· < ·) fun f : K[X] =>
    if f = 0 then (⊤ : WithTop ℕ) else (f.natDegree : WithTop ℕ)) ?_ (InvImage.wf _ wellFounded_lt)
  rintro a _ ⟨ha, x, hx, rfl⟩
  change ite _ _ _ < ite _ _ _
  rw [ite_eq_right ha]
  split_ifs with h
  · exact WithTop.coe_lt_top _
  · have h0 : x ≠ 0 := right_ne_zero_of_mul h
    rw [natDegree_mul ha h0]
    refine WithTop.coe_lt_coe.2 (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun h1 => hx ?_))
    rw [eq_C_of_natDegree_eq_zero h1] at h0 ⊢
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 (C_ne_zero.1 h0))

open Polynomial in
theorem factorD : type_of% @Polynomial.factor_dvd_of_not_isUnit := by
  intro K _ f hf1
  by_cases hf2 : f = 0
  · rw [hf2]; exact dvd_zero _
  have := wfPoly K
  have H := WfDvdMonoid.exists_irreducible_factor hf1 hf2
  rw [factor, dite_eq_left H]
  exact (Classical.choose_spec H).2

open Polynomial in
theorem algRoot : type_of% @IsAlgClosed.of_exists_root := by
  intro k _ H
  refine ⟨fun p => ?_⟩
  by_cases hp0 : p = 0
  · rw [hp0]; exact Splits.zero
  have := wfPoly k
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hp0
  | unit u hu => exact hu.splits
  | mul a i ha hi ih =>
    refine Splits.mul ?_ (ih ha)
    obtain ⟨x, hx⟩ := H (i * C i.leadingCoeff⁻¹) (monic_mul_leadingCoeff_inv hi.ne_zero)
      (irreducible_mul_leadingCoeff_inv.mpr hi)
    refine Splits.of_degree_eq_one (degree_eq_one_of_irreducible_of_root hi (x := x) ?_)
    rw [eval_mul, eval_C] at hx
    exact (mul_eq_zero.1 hx).resolve_right (inv_ne_zero (leadingCoeff_ne_zero.2 hi.ne_zero))
end

section
section
open MeasureTheory Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear map of `M` scales the volume by `c`. -/
def Scales (M : Matrix ι ι ℝ) (c : ENNReal) : Prop := Measure.map (toLin' M) volume = c • volume

theorem linMeas (M : Matrix ι ι ℝ) : Measurable (toLin' M) :=
  (LinearMap.continuous_on_pi _).measurable

theorem Scales.mul {A B : Matrix ι ι ℝ} {a b : ENNReal} (hA : Scales A a) (hB : Scales B b) :
    Scales (A * B) (b * a) := by
  unfold Scales at *
  rw [toLin'_mul, LinearMap.coe_comp, ← Measure.map_map (linMeas A) (linMeas B), hB,
    Measure.map_smul, hA, smul_smul]
  exact (linMeas A).aemeasurable

theorem diagScale {d : ι → ℝ} (h : det (diagonal d) ≠ 0) :
    Scales (diagonal d) (ENNReal.ofReal |(det (diagonal d))⁻¹|) := by
  unfold Scales
  nth_rw 2 [← Real.smul_map_diagonal_volume_pi h]
  rw [smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ h, abs_one,
    ENNReal.ofReal_one, one_smul]

/-- The identity matrix with column `j` replaced by `w`. -/
theorem colMul (j : ι) (w v : ι → ℝ) :
    (1 : Matrix ι ι ℝ).updateCol j w *ᵥ v = v + v j • (w - Pi.single j 1) := by
  ext i
  have (k : ι) : (1 : Matrix ι ι ℝ).updateCol j w i k * v k =
      (if k = i then v k else 0) + if k = j then v k * (w i - (Pi.single j 1 : ι → ℝ) i) else 0 :=
          by
    rw [updateCol_apply, one_apply, Pi.single_apply]
    split_ifs <;> grind only
  simp only [mulVec, dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem colDet (j : ι) (w : ι → ℝ) : ((1 : Matrix ι ι ℝ).updateCol j w).det = w j := by
  rw [← cramer_apply, cramer_one]
  rfl

/-- A shear is conjugate to its square. -/
theorem shear (j : ι) (w : ι → ℝ) (hw : w j = 1) :
    Scales ((1 : Matrix ι ι ℝ).updateCol j w) 1 := by
  let S (w : ι → ℝ) := (1 : Matrix ι ι ℝ).updateCol j w
  have inv (u v : ι → ℝ) (hu : u j = 1) (h : u + v = (2 : ℝ) • Pi.single j 1) : S u * S v = 1 := by
    refine toLin'.injective (LinearMap.ext fun x => ?_)
    have hv : v j = 1 := by
      have := congrFun h j
      simp only [Pi.add_apply, hu, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at this
      linarith only [this]
    rw [toLin'_mul, LinearMap.comp_apply, toLin'_apply, toLin'_apply, colMul, colMul, toLin'_one,
      LinearMap.id_apply, eq_sub_iff_add_eq'.2 h]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, hu]
    grind only
  have h2 : w + ((2 : ℝ) • Pi.single j 1 - w) = (2 : ℝ) • Pi.single j 1 := add_sub_cancel _ _
  let e := toLin'OfInv (inv ((2 : ℝ) • Pi.single j 1 - w) w
    (by simp [hw]; norm_num) (by rw [add_comm, h2])) (inv _ _ hw h2)
  have he : (e : (ι → ℝ) → ι → ℝ) = toLin' (S w) := rfl
  have hH : (Measure.map (toLin' (S w)) volume).IsAddHaarMeasure :=
      he ▸ e.toContinuousLinearEquiv.isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c, c = Measure.map (toLin' (S w)) volume
    (TopologicalSpace.PositiveCompacts.piIcc01 ι) := ⟨_, rfl⟩
  have hS : Scales (S w) c := by
    unfold Scales
    have := Measure.addHaarMeasure_unique (Measure.map (toLin' (S w)) volume)
      (TopologicalSpace.PositiveCompacts.piIcc01 ι)
    rwa [addHaarMeasure_eq_volume_pi, ← hc] at this
  have h0 : c ≠ 0 := hc ▸ (Measure.measure_pos_of_nonempty_interior _
    (TopologicalSpace.PositiveCompacts.piIcc01 ι).interior_nonempty).ne'
  have h1 : c ≠ ⊤ := hc ▸ (TopologicalSpace.PositiveCompacts.piIcc01 ι).isCompact.measure_ne_top
  let d (k : ι) : ℝ := if k = j then 1 else 2
  have hd : det (diagonal d) ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun k _ => by unfold d; split_ifs <;> norm_num
  have comm : diagonal d * S w = S w * (S w * diagonal d) := by
    refine toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [toLin'_mul, LinearMap.comp_apply, toLin'_apply]
    rw [colMul, colMul, colMul]
    ext i
    simp only [mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hw,
      Pi.single_eq_same, Pi.single_apply, d]
    split_ifs with h
    · subst h; rw [hw]; ring
    · ring
  have key := (diagScale hd).mul hS
  rw [comm] at key
  have key := key.symm.trans (hS.mul (hS.mul (diagScale hd)))
  have := congrArg (fun μ : Measure (ι → ℝ) => μ (TopologicalSpace.PositiveCompacts.piIcc01 ι)) key
  simp only [Measure.smul_apply, smul_eq_mul, ← addHaarMeasure_eq_volume_pi,
    Measure.addHaarMeasure_self, mul_one] at this
  have hd0 : ENNReal.ofReal |(det (diagonal d))⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hd))).ne'
  rw [mul_assoc, mul_comm c, ENNReal.mul_right_inj hd0 ENNReal.ofReal_ne_top] at this
  have : c = 1 := by
    rw [← ENNReal.mul_right_inj h0 h1, ← this, mul_one]
  exact this ▸ hS

theorem colScale (j : ι) (w : ι → ℝ) (hw : w j ≠ 0) :
    Scales ((1 : Matrix ι ι ℝ).updateCol j w) (ENNReal.ofReal |(w j)⁻¹|) := by
  let d : ι → ℝ := Function.update 1 j (w j)
  have hd : det (diagonal d) = w j := by
    rw [det_diagonal, Finset.prod_eq_single j (fun k _ hk => Function.update_of_ne hk _ _)
      fun h => absurd (Finset.mem_univ _) h]
    exact Function.update_self ..
  have h := (shear j ((w j)⁻¹ • w) (inv_mul_cancel₀ hw)).mul (diagScale (hd.trans_ne hw))
  rw [hd, mul_one] at h
  convert h using 1
  ext i k
  rw [mul_diagonal, updateCol_apply, updateCol_apply]
  split_ifs with hk
  · subst hk
    simp only [d, Function.update_self, Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hw, one_mul]
  · simp only [d, Function.update_of_ne hk, Pi.one_apply, mul_one]

theorem permScale {M : Matrix ι ι ℝ} (hM : det M ≠ 0) (h : ∀ k, ∃ i, M.col k = Pi.single i 1) :
    Scales M (ENNReal.ofReal |(det M)⁻¹|) := by
  choose σ hσ using h
  have hinj : Function.Injective σ := fun a b hab => by_contra fun hne =>
    hM (det_zero_of_column_eq hne fun k => (congrFun (hσ a) k).trans
      ((congrArg (fun i => (Pi.single i 1 : ι → ℝ) k) hab).trans (congrFun (hσ b) k).symm))
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  have hτ : M = Equiv.Perm.permMatrix ℝ τ.symm := by
    ext i k
    refine ((congrFun (hσ k) i).trans (Pi.single_apply _ _ _)).trans
      (Eq.trans ?_ (PEquiv.toMatrix_apply _ _ _).symm)
    refine if_congr ?_ rfl rfl
    rw [Equiv.toPEquiv_apply, Option.mem_some_iff, Equiv.symm_apply_eq]
    rfl
  have h1 : |(det M)⁻¹| = 1 := by
    rw [hτ, det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ.symm) with h | h <;> rw [h] <;> simp
  rw [h1, ENNReal.ofReal_one]
  have := (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) τ).map_eq
  unfold Scales
  rw [one_smul]
  convert this using 2
  ext x i
  obtain ⟨k, rfl⟩ := τ.surjective i
  rw [toLin'_apply, hτ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp [PEquiv.toMatrix_toPEquiv_mulVec]

/-- Replace the columns one at a time by standard basis vectors. -/
theorem matScale (s : Finset ι) : ∀ {M : Matrix ι ι ℝ}, det M ≠ 0 →
    (∀ k ∉ s, ∃ i, M.col k = Pi.single i 1) → Scales M (ENNReal.ofReal |(det M)⁻¹|) := by
  induction s using Finset.induction_on with
  | empty => exact fun hM h => permScale hM fun k => h k (Finset.notMem_empty k)
  | insert j s hj ih =>
    intro M hM h
    obtain ⟨i, hi⟩ : ∃ i, (M.updateCol j (Pi.single i 1)).det ≠ 0 := by
      by_contra! h0
      have : (LinearMap.proj j).comp (cramer M) = 0 := LinearMap.pi_ext' fun i =>
        LinearMap.ext_ring (h0 i)
      refine hM ?_
      have := LinearMap.congr_fun this (M.col j)
      exact (congrArg det (updateCol_eq_self M j)).symm.trans this
    let w := (M.updateCol j (Pi.single i 1))⁻¹ *ᵥ M.col j
    have e : M.updateCol j (Pi.single i 1) * (1 : Matrix ι ι ℝ).updateCol j w = M := by
      rw [mul_updateCol, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hi), one_mulVec,
        mul_one, updateCol_idem]
      exact updateCol_eq_self _ _
    have hdet := congrArg det e
    rw [det_mul, colDet] at hdet
    have hw : w j ≠ 0 := right_ne_zero_of_mul (hdet.trans_ne hM)
    have := (ih hi fun k hk => ?_).mul (colScale j w hw)
    · rwa [e, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← _root_.mul_inv_rev, hdet] at this
    · by_cases hkj : k = j
      · exact ⟨i, by subst hkj; ext; exact updateCol_self⟩
      · obtain ⟨l, hl⟩ := h k (by rw [Finset.mem_insert, not_or]; exact ⟨hkj, hk⟩)
        exact ⟨l, by rw [← hl]; ext; exact updateCol_ne hkj⟩
end

theorem detVol : type_of% @Real.map_matrix_volume_pi_eq_smul_volume_pi := by
  intro ι _ _ M hM
  exact matScale Finset.univ hM fun k hk => absurd (Finset.mem_univ k) hk
end

section
theorem intSpan : type_of% @affineSpan_eq_top_of_nonempty_interior := by
  intro V _ _ s hs
  obtain ⟨x, hx⟩ := hs
  refine top_unique fun y _ => ?_
  have hc : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap x y t) (nhds 0) (nhds x) := by
    have : Continuous fun t : ℝ => AffineMap.lineMap x y t := AffineMap.lineMap_continuous
    simpa only [AffineMap.lineMap_apply_zero] using this.tendsto 0
  obtain ⟨t, ht, h0⟩ := (((hc.eventually (isOpen_interior.mem_nhds hx)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have hsub (z : V) (hz : z ∈ interior (convexHull ℝ s)) := convexHull_subset_affineSpan (𝕜 := ℝ) s
      (interior_subset hz)
  have := AffineMap.lineMap_mem t⁻¹ (hsub x hx) (hsub _ ht)
  convert this using 1
  rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ h0, AffineMap.lineMap_apply_one]
end

section
open Polynomial Matrix in
/-- The determinant trick. -/
theorem intFin : type_of% @IsIntegral.of_finite := by
  classical
  intro R B _ _ _ _ x
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := B)
  have hs y : ∃ c : Fin n → R, ∑ i, c i • b i = y :=
    (Submodule.mem_span_range_iff_exists_fun R).1 (hb ▸ Submodule.mem_top)
  choose A hA using fun i => hs (x * b i)
  let N := charmatrix (of A)
  have h1 i : ∑ j, aeval x (N i j) * b j = 0 := by
    have (j : Fin n) : aeval x (N i j) * b j = (if i = j then x * b i else 0) - A i j • b j := by
      change aeval x (charmatrix (of A) i j) * b j = _
      rw [charmatrix_apply, diagonal_apply, map_sub, sub_mul, aeval_C, Algebra.smul_def]
      split_ifs with h
      · rw [aeval_X, h]; rfl
      · rw [map_zero, zero_mul]; rfl
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hA,
      sub_self]
  have h2 k : aeval x N.det * b k = 0 := by
    calc
      _ = ∑ j, aeval x ((N.adjugate * N) k j) * b j := by
        rw [adjugate_mul, Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          simp [one_apply_ne hj.symm]
        · exact fun h => absurd (Finset.mem_univ k) h
      _ = ∑ i, aeval x (N.adjugate k i) * ∑ j, aeval x (N i j) * b j := by
        simp only [mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp only [h1, mul_zero, Finset.sum_const_zero]
  obtain ⟨c, hc⟩ := hs 1
  refine ⟨N.det, charpoly_monic (of A), ?_⟩
  change aeval x N.det = 0
  rw [← mul_one (aeval x N.det), ← hc, Finset.mul_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [mul_smul_comm, h2, smul_zero]
end

section
open ArithmeticFunction in
/-- Divisors `d` and `p * d` cancel, for a prime factor `p` of `n`. -/
theorem zetaMu : type_of% @ArithmeticFunction.coe_zeta_mul_coe_moebius := by
  intro R _
  ext n
  rw [coe_zeta_mul_apply, one_apply]
  split_ifs with hn
  · rw [hn, Nat.divisors_one, Finset.sum_singleton, intCoe_apply, moebius_apply_one, Int.cast_one]
  rcases eq_or_ne n 0 with rfl | h0
  · rfl
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  have key d (h : ¬p ∣ d) : moebius (p * d) = -moebius d := by
    rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2 h),
      moebius_apply_prime hp, neg_one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors fun d => p ∣ d]
  have hsub : (n.divisors.filter fun d => ¬p ∣ d).image
      (p * ·) ⊆ n.divisors.filter fun d => p ∣ d := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hd, h⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨((Nat.Prime.coprime_iff_not_dvd hp).2 h).mul_dvd_of_dvd_of_dvd hpn
          (Nat.dvd_of_mem_divisors hd),
        h0⟩, Nat.dvd_mul_right _ _⟩
  rw [← Finset.sum_subset hsub fun x hx h => ?_,
    Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h, ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [intCoe_apply, intCoe_apply, key d (Finset.mem_filter.1 hd).2, Int.cast_neg, neg_add_cancel]
  · obtain ⟨hx, e, rfl⟩ := Finset.mem_filter.1 hx
    have hpe : p ∣ e := by_contra fun hpe => h (Finset.mem_image.2 ⟨e, Finset.mem_filter.2
      ⟨Nat.mem_divisors.2 ⟨(Nat.dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors hx), h0⟩, hpe⟩,
          rfl⟩)
    rw [intCoe_apply, moebius_eq_zero_of_not_squarefree fun hs => hp.one_lt.ne'
      (Nat.isUnit_iff.1 (hs p (Nat.mul_dvd_mul_left p hpe))), Int.cast_zero]
end

section
theorem normPol {E : Type*} [NormedAddCommGroup E] [InnerProductSpaceable E] (x y z : E) :
    ‖x + y + z‖ * ‖x + y + z‖ - ‖x + y - z‖ * ‖x + y - z‖ =
      (‖x + z‖ * ‖x + z‖ - ‖x - z‖ * ‖x - z‖) + (‖y + z‖ * ‖y + z‖ - ‖y - z‖ * ‖y - z‖) := by
  have h1 := InnerProductSpaceable.parallelogram_identity (x + z) y
  have h2 := InnerProductSpaceable.parallelogram_identity (x - z) y
  have h3 := InnerProductSpaceable.parallelogram_identity (y + z) x
  have h4 := InnerProductSpaceable.parallelogram_identity (y - z) x
  rw [add_right_comm] at h1 h3
  rw [sub_add_eq_add_sub] at h2 h4
  rw [add_comm y x] at h3 h4
  rw [← norm_neg (y + z - x), show -(y + z - x) = x - z - y by abel] at h3
  rw [← norm_neg (y - z - x), show -(y - z - x) = x + z - y by abel] at h4
  linear_combination (norm := grind only) (h1 - h2 + h3 - h4) / 2

theorem innerAdd : type_of% @InnerProductSpaceable.add_left := by
  intro K _ E _ _ _ x y z
  have h (a b c d e f : ℝ) (h : a * a - b * b = (c * c - d * d) + (e * e - f * f)) :
      (a : K) * a - b * b = (c * c - d * d) + (e * e - f * f) := by
    have := congrArg (RCLike.ofReal : ℝ → K) h
    simpa only [RCLike.ofReal_sub, RCLike.ofReal_add, RCLike.ofReal_mul] using this
  have h1 := h _ _ _ _ _ _ (normPol x y z)
  have h2 := h _ _ _ _ _ _ (normPol ((RCLike.I : K) • x) ((RCLike.I : K) • y) z)
  rw [← smul_add] at h2
  refine (?_ : (4 : K)⁻¹ * _ = 4⁻¹ * _ + 4⁻¹ * _)
  linear_combination (norm := grind only) (h1 + RCLike.I * h2) / 4
end

section
section
open MeasureTheory Set Filter Topology Module Bornology
/-- The reflection has determinant `±1`. -/
theorem negInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.IsNegInvariant := by
  have h : LinearMap.det (-LinearMap.id : E →ₗ[ℝ] E) = (-1) ^ finrank ℝ E := by
    rw [← neg_one_smul ℝ, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (f := -LinearMap.id)
    (h.trans_ne (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  rw [h, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact ⟨this⟩

theorem negIic : type_of% @integral_comp_neg_Iic := by
  intro E _ _ c f
  have := negInv (volume : Measure ℝ)
  have A : MeasurableEmbedding fun x : ℝ => -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have := MeasurableEmbedding.setIntegral_map (μ := volume) A f (Ici (-c))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at this
  simp_rw [← integral_Ici_eq_integral_Ioi, this, neg_preimage, neg_Ici, neg_neg]

theorem expNeg : type_of% @integrableOn_exp_neg_Ioi := by
  intro c
  have := negInv (volume : Measure ℝ)
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_Iic (-c)).comp_neg_Ici

open Real in
theorem rpowGauss : type_of% @integrable_rpow_mul_exp_neg_mul_sq := by
  intro b hb s hs
  have := negInv (volume : Measure ℝ)
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, integrableOn_rpow_mul_exp_neg_mul_sq hb hs⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero]
  apply Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_sq hb hs)
  · apply Measurable.aestronglyMeasurable
    exact (measurable_id'.neg.pow measurable_const).mul
      ((measurable_id'.pow measurable_const).const_mul (-b)).exp
  · have : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    filter_upwards [ae_restrict_mem this] with x hx
    have h'x : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    simpa [abs_of_nonneg h'x] using abs_rpow_le_abs_rpow (-x) s

theorem peak : type_of% @tendsto_integral_comp_smul_smul_of_integrable' := by
  intro E _ _ _ F _ _ _ _ _ μ _ φ hφ h'φ h g x₀ hg h'g
  have := negInv μ
  let f := fun x ↦ g (x₀ - x)
  have If : Integrable f μ := by simpa [f, sub_eq_add_neg] using (hg.comp_add_left x₀).comp_neg
  have : Tendsto (fun (c : ℝ) ↦ ∫ x, (c ^ (finrank ℝ F) * φ (c • x)) • f x ∂μ)
      atTop (𝓝 (f 0)) := by
    apply tendsto_integral_comp_smul_smul_of_integrable hφ h'φ h If
    have A : ContinuousAt g (x₀ - 0) := by simpa using h'g
    exact A.comp <| by fun_prop
  simp only [f, sub_zero] at this
  convert! this using 2 with c
  conv_rhs => rw [← integral_add_left_eq_self x₀ (μ := μ)
    (f := fun x ↦ (c ^ finrank ℝ F * φ (c • x)) • g (x₀ - x)), ← integral_neg_eq_self]
  simp [sub_eq_add_neg]

open Real FourierTransform Convolution in
theorem fourConv : type_of% @Real.fourier_bilin_convolution_eq_integral := by
  intro 𝕜 E F₁ F₂ F₃ _ _ _ _ _ _ _ _ _ _ _ _ _ B f₁ f₂ hf₁ hf₂ ξ
  have := negInv (volume : Measure E)
  exact calc
    _ = 𝓕 (f₂ ⋆[B.flip] f₁) ξ := by
      rw [convolution_flip]
    _ = ∫ x, 𝐞 (-inner ℝ x ξ) • ∫ y, B (f₁ (x - y)) (f₂ y) := by rfl
    _ = ∫ x, ∫ y, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) := by
      congr
      ext x
      simp_rw [Circle.smul_def, integral_smul]
    _ = ∫ y, ∫ x, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) := by
      refine integral_integral_swap ?_
      have hB := hf₂.convolution_integrand B.flip hf₁
      refine hB.mono ?_ ?_
      · exact continuous_fourierChar.comp (by fun_prop) |>.aestronglyMeasurable.smul
          hB.aestronglyMeasurable
      · filter_upwards with ⟨x, y⟩ using by simp
    _ = ∫ y, ∫ x, 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y) := by
      congr
      ext y
      -- Linear change of variables
      convert! integral_sub_right_eq_self _ y (μ := volume)
      congr
      simp
end

section
open Module
/-- The traces against an integral basis embed the integral closure in a free module. -/
theorem intNoeth : type_of% @IsIntegralClosure.isNoetherian := by
  classical
  intro A K _ _ _ _ L _ C _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let P := LinearMap.range (Algebra.linearMap A K)
  have hP (x : C) (i : s) : Algebra.trace K L (algebraMap C L x * b i) ∈ P := by
    refine IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff
      (B := AlgebraicClosure K)).1 ?_)
    rw [trace_eq_sum_embeddings]
    exact IsIntegral.sum _ fun σ _ => (((IsIntegralClosure.isIntegral A L x).algebraMap).mul
      (hb i)).map (σ.restrictScalars A)
  let f : C →ₗ[A] s → P := LinearMap.pi fun i => LinearMap.codRestrict P
    { toFun := fun x => Algebra.trace K L (algebraMap C L x * b i)
      map_add' := fun x y => by rw [map_add, add_mul, map_add]
      map_smul' := fun a x => by
        rw [show algebraMap C L (a • x) = a • algebraMap C L x from
          map_smul (IsScalarTower.toAlgHom A C L) a x, smul_mul_assoc, LinearMap.map_smul_of_tower]
        rfl } fun x => hP x i
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    refine (map_eq_zero_iff _ (IsIntegralClosure.algebraMap_injective C A L)).1
      ((traceForm_nondegenerate K L).1 _ fun y => ?_)
    have : (Algebra.traceForm K L) (algebraMap C L x) = 0 :=
      b.ext fun i => congrArg Subtype.val (congrFun hx i)
    exact LinearMap.congr_fun this y
  have : IsNoetherian A P := isNoetherian_of_surjective (f := (Algebra.linearMap A K).rangeRestrict)
    (LinearMap.range_rangeRestrict _)
  exact isNoetherian_of_injective f hf
end
end

section
open Matrix in
theorem vmUnit : type_of% @Matrix.vecMul_surjective_iff_isUnit := by
  intro m _ R _ _ A
  refine ⟨fun h => ?_, fun h y => ⟨y ᵥ* A⁻¹, ?_⟩⟩
  · choose B hB using fun i => h ((1 : Matrix m m R) i)
    have : of B * A = 1 := funext fun i => hB i
    exact A.isUnit_iff_isUnit_det.2 (IsUnit.of_mul_eq_one_right _
      ((det_mul _ _).symm.trans (this ▸ det_one)))
  · change (y ᵥ* A⁻¹) ᵥ* A = y
    rw [vecMul_vecMul, nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.1 h), vecMul_one]
end

section
open Polynomial in
/-- An injective map from `R ^ (n + 1)` to `R ^ n` gives an endomorphism `g` with last coordinate
zero; the constant term of a monic polynomial killing `g` vanishes, so the degree drops. -/
theorem strongRank : type_of% @commRing_strongRankCondition := by
  classical
  intro R _ _
  refine (strongRankCondition_iff_succ R).2 fun n f hf => ?_
  let g : Module.End R (Fin (n + 1) → R) :=
    LinearMap.pi (Fin.lastCases 0 fun i => LinearMap.proj i) ∘ₗ f
  have g0 v : g v (Fin.last n) = 0 := by
    change (Fin.lastCases (motive := fun _ => (Fin n → R) →ₗ[R] R) 0 _ (Fin.last n)) (f v) = 0
    rw [Fin.lastCases_last, LinearMap.zero_apply]
  have gi : Function.Injective g := fun v w h => hf (funext fun i => by
    have : (Fin.lastCases (motive := fun _ => (Fin n → R) →ₗ[R] R) 0 (fun i => LinearMap.proj i)
      i.castSucc) (f v) = (Fin.lastCases (motive := fun _ => (Fin n → R) →ₗ[R] R) 0
      (fun i => LinearMap.proj i) i.castSucc) (f w) := congrFun h i.castSucc
    rwa [Fin.lastCases_castSucc] at this)
  have hex : ∃ m, ∃ p : R[X], p.Monic ∧ p.natDegree = m ∧ aeval g p = 0 := by
    obtain ⟨p, hp, h⟩ := IsIntegral.of_finite R g
    exact ⟨_, p, hp, rfl, h⟩
  obtain ⟨p, hp, hd, h⟩ := Nat.find_spec hex
  have h1 v : g (aeval g p.divX v) + p.coeff 0 • v = 0 := by
    have := LinearMap.congr_fun h v
    rwa [← X_mul_divX_add p, map_add, map_mul, aeval_X, aeval_C] at this
  have hc : p.coeff 0 = 0 := by
    have := congrFun (h1 (Pi.single (Fin.last n) 1)) (Fin.last n)
    rwa [Pi.add_apply, g0, zero_add, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
  have hd0 : p.natDegree ≠ 0 := fun h0 => one_ne_zero (α := R) (by
        rw [← hp.coeff_natDegree, h0, hc])
  refine Nat.find_min hex (m := p.divX.natDegree) ?_ ⟨p.divX, ?_, rfl, ?_⟩
  · rw [← hd, natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.pred_lt hd0
  · rw [Monic, leadingCoeff, natDegree_divX_eq_natDegree_tsub_one, coeff_divX,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
    exact hp
  · refine LinearMap.ext fun v => gi ?_
    have := h1 v
    rwa [hc, zero_smul, add_zero, ← map_zero g] at this
end

section
theorem sepDual : type_of% @instSeparatingDual := by
  intro E 𝕜 _ _ _
  refine ⟨fun x hx => ?_⟩
  obtain ⟨g, -, h⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.2 hx)
  exact ⟨g, h.trans_ne (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))⟩

open Set in
theorem ftc2 : type_of% @intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le := by
  intro E _ _ a b _ f f' hab hcont hderiv f'int
  refine (@SeparatingDual.eq_iff_forall_dual_eq ℝ _ _ _ _ _ _ sepDual _ _).2 fun g => ?_
  rw [← g.intervalIntegral_comp_comm f'int, g.map_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hab
    (g.continuous.comp_continuousOn hcont)
    (fun x hx => g.hasFDerivAt.comp_hasDerivWithinAt x (hderiv x hx))
    (g.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).1 f'int))
end

section
section
open Metric Set
theorem powComp {a b K : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, a ^ k ≤ K * b ^ k) : a ≤ b := by
  by_contra! hab
  have ha := hb.trans_lt hab
  have hK : 0 < K := by
    have := h 0
    rw [pow_zero, pow_zero, mul_one] at this
    exact one_pos.trans_le this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hK) ((div_lt_one ha).2 hab)
  rw [div_pow, div_lt_iff₀ (pow_pos ha n), lt_inv_mul_iff₀ hK] at hn
  exact hn.not_ge (h n)

/-- The Cauchy formula for the powers of a function gives the maximum principle on disks. -/
theorem maxDisk {u : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hu : DifferentiableOn ℂ u (closedBall 0 r))
    (hM : 0 ≤ M) (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖u w‖ ≤ M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ‖u z‖ ≤ M := by
  rw [mem_ball_zero_iff] at hz
  have hz' := sub_pos.2 hz
  refine powComp (K := r * (r - ‖z‖)⁻¹) hM fun k => ?_
  have h1 := ((hu.fun_pow k).diffContOnCl_ball subset_rfl).circleIntegral_sub_inv_smul
    (mem_ball_zero_iff.2 hz)
  have h2 := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) hr.le
    (f := fun w => (w - z)⁻¹ • u w ^ k) (C := (r - ‖z‖)⁻¹ * M ^ k) fun w hw => by
      have hw' := mem_sphere_zero_iff_norm.1 hw
      rw [norm_smul, norm_inv, norm_pow]
      refine mul_le_mul (inv_anti₀ hz' ?_) (pow_le_pow_left₀ (norm_nonneg _) (hb w hw) k)
        (pow_nonneg (norm_nonneg _) k) (inv_nonneg.2 hz'.le)
      rw [← hw']
      exact norm_sub_norm_le w z
  rw [h1, norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg, mul_assoc (2 * Real.pi)] at h2
  rw [mul_assoc]
  exact le_of_mul_le_mul_left h2 Real.two_pi_pos

theorem schwarzAux {h : ℂ → ℂ} {R M : ℝ} (hd : DifferentiableOn ℂ h (ball 0 R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖h w‖ ≤ M) (h0 : h 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ‖h z‖ ≤ M / R * ‖z‖ := by
  have hR := nonempty_ball.1 ⟨z, hz⟩
  have hM := (norm_nonneg _).trans (hb z hz)
  let u := dslope h 0
  have hu : DifferentiableOn ℂ u (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hd
  have e w : h w = w * u w := by
    have := sub_smul_dslope h 0 w
    rw [sub_zero, h0, sub_zero] at this
    exact this.symm
  have key : ‖u z‖ ≤ M / R := by
    by_contra! H
    have ha := (div_nonneg hM hR.le).trans_lt H
    obtain ⟨r, h1, h2⟩ := exists_between (max_lt (mem_ball_zero_iff.1 hz)
        ((div_lt_comm₀ hR ha).1 H))
    obtain ⟨h1, h3⟩ := max_lt_iff.1 h1
    have hr := (norm_nonneg z).trans_lt h1
    refine ((div_lt_comm₀ ha hr).1 h3).not_ge (maxDisk hr (hu.mono (closedBall_subset_ball h2))
      (div_nonneg hM hr.le) (fun w hw => ?_) (mem_ball_zero_iff.2 h1))
    have hw' := mem_sphere_zero_iff_norm.1 hw
    rw [le_div_iff₀' hr, ← hw', ← norm_mul, ← e]
    exact hb w (closedBall_subset_ball h2 (sphere_subset_closedBall hw))
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right key (norm_nonneg z)

/-- Restrict to a line and apply a norming functional. -/
theorem schwarz : type_of% @Complex.dist_le_div_mul_dist_of_mapsTo_ball := by
  intro E F _ _ _ _ R₁ R₂ f c z hd hm hz
  have hR₁ := nonempty_ball.1 ⟨z, hz⟩
  rcases eq_or_ne z c with rfl | hne
  · rw [dist_self, dist_self, mul_zero]
  rcases eq_or_ne (f z) (f c) with hf | hf
  · rw [hf, dist_self]
    exact mul_nonneg (div_nonneg (nonempty_closedBall.1 ⟨_, hm hz⟩) hR₁.le) dist_nonneg
  obtain ⟨g, hg, hgf⟩ := exists_dual_vector ℂ (f z - f c) (norm_ne_zero_iff.2 (sub_ne_zero.2 hf))
  have hpos := dist_pos.2 hne
  have hl w (hw : w ∈ ball (0 : ℂ) (R₁ / dist z c)) : c + w • (z - c) ∈ ball c R₁ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, ← lt_div_iff₀ hpos]
    exact mem_ball_zero_iff.1 hw
  have := schwarzAux (h := fun w => g (f (c + w • (z - c)) - f c)) (M := R₂) (z := 1)
    (g.differentiable.comp_differentiableOn ((hd.comp (by fun_prop) hl).sub_const _))
    (fun w hw => (g.le_opNorm _).trans (by
      rw [hg, one_mul, ← dist_eq_norm]; exact hm (hl w hw)))
    (by rw [zero_smul, add_zero, sub_self, map_zero])
    (by rwa [mem_ball_zero_iff, norm_one, one_lt_div hpos])
  rw [one_smul, add_sub_cancel, hgf, norm_one, mul_one, RCLike.norm_ofReal, abs_norm,
    ← dist_eq_norm] at this
  exact this.trans_eq (by rw [div_div_eq_mul_div, mul_div_right_comm])
end
end

section
open Equiv.Perm in
theorem signExt : type_of% @Equiv.Perm.sign_prodExtendRight := by
  intro α _ β _ _ _ a σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [show prodExtendRight a (1 : Equiv.Perm β) = 1 from Equiv.ext fun ⟨b, x⟩ => by
      by_cases h : b = a
      · subst h; exact prodExtendRight_apply_eq b 1 x
      · exact prodExtendRight_apply_ne _ h x, map_one, map_one]
  | swap_mul σ x y hxy ih =>
    rw [show prodExtendRight a (Equiv.swap x y * σ) =
      Equiv.swap (a, x) (a, y) * prodExtendRight a σ from Equiv.ext fun ⟨b, z⟩ => by
        rw [mul_apply]
        by_cases h : b = a
        · subst h
          rw [prodExtendRight_apply_eq, prodExtendRight_apply_eq, mul_apply]
          exact ((Prod.mk_right_injective b).swap_apply x y (σ z)).symm
        · rw [prodExtendRight_apply_ne _ h, prodExtendRight_apply_ne _ h]
          exact (Equiv.swap_apply_of_ne_of_ne (fun e => h (congrArg Prod.fst e))
            fun e => h (congrArg Prod.fst e)).symm, map_mul, map_mul, ih, sign_swap hxy,
      sign_swap fun e => hxy (congrArg Prod.snd e)]

open Equiv.Perm in
theorem signConj : type_of% @Equiv.Perm.sign_eq_sign_of_equiv := by
  intro α _ _ β _ _ f g e h
  obtain rfl : g = e.symm.trans (f.trans e) := Equiv.ext fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Equiv.trans_apply, Equiv.trans_apply, e.symm_apply_apply, h]
  clear h
  induction f using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one, show e.symm.trans ((1 : Equiv.Perm α).trans e) = 1 from
      Equiv.ext e.apply_symm_apply, map_one]
  | swap_mul f x y hxy ih =>
    rw [show e.symm.trans ((Equiv.swap x y * f).trans e) =
      Equiv.swap (e x) (e y) * e.symm.trans (f.trans e) from Equiv.ext fun z =>
        (e.injective.swap_apply x y (f (e.symm z))).symm, map_mul, map_mul, ih, sign_swap hxy,
      sign_swap (e.injective.ne hxy)]
end

section
theorem traceComm : type_of% @LinearMap.trace_comp_comm' := by
  intro R _ M _ _ N _ _ _ _ _ _ f g
  classical
  let b := Module.Free.chooseBasis R M
  let c := Module.Free.chooseBasis R N
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace R c,
    LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_comp c b c, Matrix.trace_mul_comm]

open Filter Asymptotics in
theorem diffInv : type_of% @differentiableAt_inv := by
  intro 𝕜 _ R _ _ x hx
  refine ⟨⟨LinearMap.mulLeft 𝕜 x⁻¹ ∘ₗ LinearMap.mulRight 𝕜 (-x⁻¹),
    (continuous_id.mul_const _).const_mul _⟩, .of_isLittleO ?_⟩
  have h1 : Tendsto (fun y : R => x⁻¹ - y⁻¹) (nhds x) (nhds 0) := by
    have := (tendsto_inv₀ hx).const_sub x⁻¹
    rwa [sub_self] at this
  have h2 := (((isLittleO_one_iff ℝ).2 h1).mul_isBigO (isBigO_refl
      (fun y => y - x) _).norm_right).mul_isBigO
    (isBigO_refl (fun _ => x⁻¹) (nhds x)).norm_right
  refine (h2.congr' (?_ : _ =ᶠ[_] fun y => y⁻¹ - x⁻¹ -
    x⁻¹ * ((y - x) * -x⁻¹)) .rfl).trans_isBigO ?_
  · filter_upwards [eventually_ne_nhds hx] with y hy
    simp only [mul_neg, sub_neg_eq_add, mul_sub, sub_mul, inv_mul_cancel₀ hy, inv_mul_cancel₀ hx,
        one_mul, mul_assoc,
      mul_inv_cancel₀ hx, mul_one]
    abel
  · exact .of_bound (‖x⁻¹‖) (.of_forall fun y => by
      rw [norm_mul, one_mul, mul_comm, norm_norm, norm_norm])

theorem finAlgHom : type_of% @instFiniteAlgHomOfFinite := by
  intro R _ K _ _ S _ _ _
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let g : (S →ₗ[R] K) →ₗ[K] Fin n → K :=
    { toFun f i := f (s i), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hg : Function.Injective g := fun a b h => LinearMap.ext_on_range hs (congrFun h)
  exact ((linearIndependent_toLinearMap R S K).map' g (LinearMap.ker_eq_bot.2 hg)).finite
end

section
section
open Complex Metric Set MeasureTheory Filter
theorem normLe {p q : ℂ} (h1 : |p.re| ≤ |q.re|) (h2 : |p.im| ≤ |q.im|) : ‖p‖ ≤ ‖q‖ := by
  rw [Complex.norm_def, Complex.norm_def, normSq_apply, normSq_apply]
  exact Real.sqrt_le_sqrt (add_le_add (abs_le_iff_mul_self_le.1 h1)
    (abs_le_iff_mul_self_le.1 h2))

theorem wedgeD : type_of% @Complex.IsConservativeOn.hasDerivAt_wedgeIntegral := by
  intro E _ _ c r f _ hf z hz h
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have hb := isOpen_ball.mem_nhds hz
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 (inter_mem hb
    ((hf.continuousAt hb).preimage_mem_nhds (closedBall_mem_nhds (f z) (half_pos he))))
  filter_upwards [h.eventually_nhds_wedgeIntegral_sub_wedgeIntegral hf hz,
    ball_mem_nhds z hδ] with w hw hwz
  have hc : ContinuousOn f (ball z δ) := hf.mono fun p hp => (hd hp).1
  have mem {p : ℂ} (h1 : |(p - z).re| ≤ |(w - z).re|) (h2 : |(p - z).im| ≤ |(w - z).im|) :
      p ∈ ball z δ :=
    mem_ball_iff_norm.2 ((normLe h1 h2).trans_lt (mem_ball_iff_norm.1 hwz))
  have side {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (hab : |b - a| ≤ ‖w - z‖)
      (hm : ∀ x ∈ uIcc a b, g x ∈ ball z δ) :
      ‖(∫ x in a..b, f (g x)) - (b - a) • f z‖ ≤ ε / 2 * ‖w - z‖ := by
    have hi : IntervalIntegrable (fun x => f (g x)) volume a b :=
        (hc.comp hg.continuousOn hm).intervalIntegrable
    rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hi
      intervalIntegrable_const]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      mem_closedBall_iff_norm.1 (hd (hm x (uIoc_subset_uIcc hx))).2).trans
      (mul_le_mul_of_nonneg_left hab (half_pos he).le)
  have h1 := side (g := fun x : ℝ => x + z.im * I) (by fun_prop) (a := z.re) (b := w.re)
    (abs_re_le_norm (w - z)) fun x hx => mem (by simpa using abs_sub_left_of_mem_uIcc hx)
      (by simp)
  have h2 := side (g := fun y : ℝ => w.re + y * I) (by fun_prop) (a := z.im) (b := w.im)
    (abs_im_le_norm (w - z)) fun x hx => mem (by simp)
      (by simpa using abs_sub_left_of_mem_uIcc hx)
  rw [hw, wedgeIntegral]
  have e : (w - z) • f z = (w.re - z.re) • f z + I • (w.im - z.im) • f z := by
    nth_rw 1 [← re_add_im (w - z)]
    rw [add_smul, mul_comm, mul_smul, ← sub_re, ← sub_im, Complex.coe_smul, Complex.coe_smul]
  rw [e, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le_of_le h1 ?_).trans_eq (by rw [← add_mul, add_halves])
  rwa [norm_smul, norm_I, one_mul]
end
end

section
theorem conjRoot : type_of% @minpoly.exists_algEquiv_of_root' := by
  intro K L _ _ _ _ x y hx hy
  have hN : Normal K L := inferInstance
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨hN.isIntegral s, hN.splits s⟩) hy
  exact ⟨.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), hφ⟩

/-- The conjugates in `L` of an element of the normal closure stay in the normal closure. -/
theorem normClos : type_of% @normalClosure.normal := by
  intro F K L _ _ _ _ _ hN
  have key (σ : L ≃ₐ[F] L) {x : L} (hx : x ∈ IntermediateField.normalClosure F K L) :
      σ x ∈ IntermediateField.normalClosure F K L := by
    have h : IntermediateField.normalClosure F K L ≤
        (IntermediateField.normalClosure F K L).comap σ.toAlgHom :=
      iSup_le fun f => by
        rintro _ ⟨y, rfl⟩
        exact (σ.toAlgHom.comp f).fieldRange_le_normalClosure ⟨y, rfl⟩
    exact h hx
  have : Algebra.IsAlgebraic F (IntermediateField.normalClosure F K L) := inferInstance
  refine ⟨fun x => ?_⟩
  rw [IntermediateField.minpoly_eq]
  refine IntermediateField.splits_of_splits (hN.splits x) fun y hy => ?_
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (hN.isIntegral x.1).isAlgebraic
    (Polynomial.mem_rootSet.1 hy).2
  exact hσ ▸ key σ x.2

section
open Polynomial Multiset
theorem coeffLe {R : Type*} [CommRing R] [Nontrivial R] {f : R → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hz : f 0 = 0) (h1 : f 1 = 1) (hn : ∀ x, f (-x) = f x) (ha : IsNonarchimedean f)
    (hm : ∀ x y, f (x * y) ≤ f x * f y) {B : ℝ} (hB : 0 ≤ B) (s : Multiset R)
    (hs : ∀ x ∈ s, f x ≤ B) (m k : ℕ) (hk : k + m = card s) :
    f ((s.map fun a => X - C a).prod.coeff k) ≤ B ^ m := by
  induction s using Multiset.induction_on generalizing m k with
  | empty =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hk
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one_zero, h1, pow_zero]
  | cons a s ih =>
    rw [card_cons] at hk
    have ih := ih fun x hx => hs x (mem_cons_of_mem hx)
    have hmul {j m} (hj : j + m = card s) :
        f (-(a * (s.map fun a => X - C a).prod.coeff j)) ≤ B ^ (m + 1) := by
      rw [hn, pow_succ']
      exact (hm _ _).trans (mul_le_mul (hs a (mem_cons_self a s)) (ih _ _ hj) (h0 _) hB)
    rw [map_cons, prod_cons, sub_mul, coeff_sub, coeff_C_mul, sub_eq_add_neg]
    rcases k with _ | k
    · obtain rfl : m = card s + 1 := by rw [← hk, Nat.zero_add]
      rw [coeff_X_mul_zero, zero_add]
      exact hmul (Nat.zero_add _)
    · rw [coeff_X_mul]
      refine (ha _ _).trans (max_le (ih _ _ (by lia)) ?_)
      obtain _ | m := m
      · rw [coeff_eq_zero_of_natDegree_lt (by
          rw [natDegree_multiset_prod_X_sub_C_eq_card]; lia), mul_zero, hn, hz]
        exact pow_nonneg hB _
      · exact hmul (by lia)

theorem specSup : type_of% @spectralNorm_eq_iSup_of_finiteDimensional_normal := by
  intro K _ L _ _ _ hn f hp ha he x
  have h0 := apply_nonneg f
  have hb : BddAbove (Set.range fun σ : Gal(L/K) => f (σ x)) := Set.finite_range _ |>.bddAbove
  have hM : 0 ≤ ⨆ σ : Gal(L/K), f (σ x) := (h0 _).trans (le_ciSup hb 1)
  have h1 : f 1 = 1 := by rw [← map_one (algebraMap K L), he, norm_one]
  refine le_antisymm (ciSup_le fun m => ?_) (ciSup_le fun σ =>
    norm_root_le_spectralValue hp ha (minpoly.monic (hn.isIntegral x))
      (by rw [aeval_algHom_apply, minpoly.aeval, _root_.map_zero]))
  rcases lt_or_ge m (minpoly K x).natDegree with hm | hm
  · have h : (0 : ℝ) < (minpoly K x).natDegree - m := sub_pos.2 (Nat.cast_lt.2 hm)
    rw [spectralValueTerms_of_lt_natDegree _ hm, ← Real.rpow_le_rpow_iff
      (Real.rpow_nonneg (norm_nonneg _) _) hM h, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel h.ne', Real.rpow_one, ← Nat.cast_sub hm.le, Real.rpow_natCast, ← he,
      ← coeff_map, (hn.splits x).eq_prod_roots_of_monic ((minpoly.monic (hn.isIntegral x)).map _)]
    refine coeffLe h0 (map_zero f) h1 (map_neg_eq_map f) ha (map_mul_le_mul f) hM _
      (fun y hy => ?_) _ _ ?_
    · obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (hn.isIntegral x).isAlgebraic
        ((eval_map_algebraMap _ _).symm.trans (isRoot_of_mem_roots hy))
      exact le_ciSup hb σ
    · rw [← (hn.splits x).natDegree_eq_card_roots, natDegree_map]
      lia
  · rw [spectralValueTerms_of_natDegree_le _ hm]
    exact hM
end
end

section
section
open Cardinal Set
/-- The graph of a bijection from `A ×ˢ A` to `A`, where `A` is the set of its values. -/
def SquareGraph {α : Type*} (G : Set ((α × α) × α)) : Prop :=
  (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 ↔ p.2 = q.2) ∧
    ∀ a b, (∃ c, ((a, b), c) ∈ G) ↔ (∃ p ∈ G, p.2 = a) ∧ ∃ p ∈ G, p.2 = b

theorem SquareGraph.sUnion {α : Type*} {c : Set (Set ((α × α) × α))}
    (hc : IsChain (· ⊆ ·) c) (h : ∀ G ∈ c, SquareGraph G) : SquareGraph (⋃₀ c) := by
  have two {p q} (hp : p ∈ ⋃₀ c) (hq : q ∈ ⋃₀ c) : ∃ G ∈ c, p ∈ G ∧ q ∈ G := by
    obtain ⟨G, hG, hp⟩ := hp
    obtain ⟨H, hH, hq⟩ := hq
    rcases hc.total hG hH with k | k
    · exact ⟨H, hH, k hp, hq⟩
    · exact ⟨G, hG, hp, k hq⟩
  constructor
  · intro p hp q hq
    obtain ⟨G, hG, hp, hq⟩ := two hp hq
    exact (h G hG).1 p hp q hq
  · refine fun a b => ⟨fun ⟨c, G, hG, hc⟩ => ?_, fun ⟨⟨p, hp, ha⟩, q, hq, hb⟩ => ?_⟩
    · obtain ⟨⟨p, hp, ha⟩, q, hq, hb⟩ := ((h G hG).2 a b).1 ⟨c, hc⟩
      exact ⟨⟨p, ⟨G, hG, hp⟩, ha⟩, q, ⟨G, hG, hq⟩, hb⟩
    · obtain ⟨G, hG, hp, hq⟩ := two hp hq
      obtain ⟨c, hc⟩ := ((h G hG).2 a b).2 ⟨⟨p, hp, ha⟩, q, hq, hb⟩
      exact ⟨c, G, hG, hc⟩

theorem SquareGraph.nat {α : Type*} (g : ℕ ↪ α) :
    SquareGraph (range fun n : ℕ => ((g n.unpair.1, g n.unpair.2), g n)) := by
  constructor
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨fun h => ?_, fun h => by rw [g.injective h]⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← Nat.pair_unpair m, ← Nat.pair_unpair n, g.injective h1, g.injective h2]
  · refine fun a b => ⟨?_, ?_⟩
    · rintro ⟨c, n, h⟩
      obtain ⟨h1, -⟩ := Prod.mk.inj h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h1
      exact ⟨⟨_, ⟨_, rfl⟩, h1⟩, _, ⟨_, rfl⟩, h2⟩
    · rintro ⟨⟨_, ⟨m, rfl⟩, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      exact ⟨_, Nat.pair m n, by
        dsimp only; rw [Nat.unpair_pair]⟩

theorem SquareGraph.card {α : Type*} {G : Set ((α × α) × α)} (h : SquareGraph G) :
    #(Prod.snd '' G) * #(Prod.snd '' G) = #(Prod.snd '' G) := by
  have e : Prod.fst '' G = (Prod.snd '' G) ×ˢ (Prod.snd '' G) := by
    ext ⟨a, b⟩
    exact Iff.trans ⟨fun ⟨⟨_, c⟩, h, e⟩ => ⟨c, e ▸ h⟩, fun ⟨c, h⟩ => ⟨_, h, rfl⟩⟩ (h.2 a b)
  rw [← mk_setProd, ← e, mk_image_eq_of_injOn _ _ fun p hp q hq hpq =>
    Prod.ext hpq ((h.1 p hp q hq).1 hpq), mk_image_eq_of_injOn _ _ fun p hp q hq hpq =>
    Prod.ext ((h.1 p hp q hq).2 hpq) hpq]

/-- A maximal graph fills the whole type, up to cardinality. -/
theorem cardSq : type_of% @Cardinal.mul_eq_self := by
  intro c hc
  induction c using Cardinal.inductionOn with | mk α
  have := aleph0_le_mk_iff.1 hc
  let g := Infinite.natEmbedding α
  obtain ⟨M, hgM, hM⟩ := zorn_subset_nonempty {G | SquareGraph G}
    (fun c hc hch _ => ⟨⋃₀ c, .sUnion hch hc, fun s => subset_sUnion_of_mem⟩) _ (.nat g)
  set A := Prod.snd '' M
  have hA : #A * #A = #A := hM.prop.card
  have h0 : ℵ₀ ≤ #A := aleph0_le_mk_iff.2
    (.of_injective (fun n => ⟨g n, _, hgM ⟨n, rfl⟩, rfl⟩ : ℕ → A) fun m n h =>
      g.injective (congrArg Subtype.val h))
  have h2 : #A + #A = #A := by
    refine le_antisymm ?_ (self_le_add_right _ _)
    rw [← two_mul]
    exact (mul_le_mul' ((natCast_lt_aleph0 (n := 2)).le.trans h0) le_rfl).trans hA.le
  suffices #α ≤ #A by rwa [← this.antisymm (mk_set_le A)] at hA
  rw [← mk_sum_compl A]
  refine (add_le_add le_rfl ?_).trans h2.le
  by_contra! hlt
  obtain ⟨B, hB, hAB⟩ := le_mk_iff_exists_subset.1 hlt.le
  let D := (A ∪ B) ×ˢ (A ∪ B) \ A ×ˢ A
  have hd : #D = #B := by
    refine le_antisymm ?_ ?_
    · have := mk_union_le A B
      rw [hAB, h2] at this
      rw [hAB, ← hA]
      exact (mk_le_mk_of_subset sdiff_subset).trans
        ((mk_setProd _ _).trans_le (mul_le_mul' this this))
    · conv_lhs => rw [hAB, ← hA, ← hAB, ← mk_setProd]
      exact mk_le_mk_of_subset fun p hp => ⟨⟨.inr hp.1, .inr hp.2⟩, fun h => hB hp.1 h.1⟩
  obtain ⟨e⟩ := Cardinal.eq.1 hd
  have hN : SquareGraph (M ∪ range fun d : D => (d.1, (e d).1)) := by
    have val a : (∃ p ∈ M ∪ range fun d : D => (d.1, (e d).1), p.2 = a) ↔ a ∈ A ∪ B := by
      constructor
      · rintro ⟨p, hp | ⟨d, rfl⟩, rfl⟩
        · exact .inl ⟨p, hp, rfl⟩
        · exact .inr (e d).2
      · rintro (⟨p, hp, rfl⟩ | hb)
        · exact ⟨p, .inl hp, rfl⟩
        · exact ⟨_, .inr ⟨e.symm ⟨a, hb⟩, rfl⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    have dis {p} (hp : p ∈ M) (d : D) : ¬(p.1 = d.1) ∧ ¬(p.2 = (e d).1) :=
      ⟨fun h => d.2.2 (h ▸ (hM.prop.2 p.1.1 p.1.2).1 ⟨p.2, hp⟩),
        fun h => hB (e d).2 (h ▸ ⟨p, hp, rfl⟩)⟩
    constructor
    · rintro p (hp | ⟨d, rfl⟩) q (hq | ⟨d', rfl⟩)
      · exact hM.prop.1 p hp q hq
      · exact iff_of_false (dis hp d').1 (dis hp d').2
      · exact iff_of_false (fun h => (dis hq d).1 h.symm) fun h => (dis hq d).2 h.symm
      · exact ⟨fun h => by rw [Subtype.ext h], fun h => by rw [e.injective (Subtype.ext h)]⟩
    · intro a b
      rw [val, val]
      constructor
      · rintro ⟨c, hp | ⟨d, h⟩⟩
        · obtain ⟨h1, h2⟩ := (hM.prop.2 a b).1 ⟨c, hp⟩
          exact ⟨.inl h1, .inl h2⟩
        · have := d.2.1
          rwa [(Prod.mk.inj h).1] at this
      · intro h
        by_cases h' : (a, b) ∈ A ×ˢ A
        · obtain ⟨c, hc⟩ := (hM.prop.2 a b).2 h'
          exact ⟨c, .inl hc⟩
        · exact ⟨_, .inr ⟨⟨(a, b), h, h'⟩, rfl⟩⟩
  have hsub := hM.le_of_ge hN subset_union_left
  have hne : #B ≠ 0 := fun h => by rw [← hAB, h] at h0; exact h0.not_gt aleph0_pos
  obtain ⟨b⟩ := mk_ne_zero_iff.1 hne
  exact hB b.2 ⟨_, hsub (.inr ⟨e.symm b, rfl⟩), congrArg Subtype.val (e.apply_symm_apply _)⟩
end
end

section
open NumberField InfinitePlace ComplexEmbedding in
/-- Two embeddings with the same absolute value agree up to conjugation at every element, and a
group is not the union of two proper subgroups. -/
theorem mkEq : type_of% @NumberField.InfinitePlace.mk_eq_iff := by
  intro K _ φ ψ
  refine ⟨fun h => ?_, ?_⟩
  · have hn x : ‖φ x‖ = ‖ψ x‖ := DFunLike.congr_fun h x
    have hc x : φ x = ψ x ∨ conjugate φ x = ψ x := by
      have h0 := congrArg (· ^ 2) (hn x)
      have h1 := congrArg (· ^ 2) (hn (x + 1))
      simp only [map_add, map_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at h0 h1
      have hr : (φ x).re = (ψ x).re := by linarith
      rw [hr] at h0
      rcases mul_self_eq_mul_self_iff.1 (add_left_cancel h0) with hi | hi
      · exact .inl (Complex.ext hr hi)
      · exact .inr (Complex.ext hr (by rw [conjugate_coe_eq, Complex.conj_im, hi, neg_neg]))
    by_contra! hne
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hne.1
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hne.2
    rcases hc (x + y) with h | h
    · rw [map_add, map_add, (hc y).resolve_right hy] at h
      exact hx (add_right_cancel h)
    · rw [map_add, map_add, (hc x).resolve_left hx] at h
      exact hy (add_left_cancel h)
  · rintro (rfl | rfl)
    · rfl
    · exact (mk_conjugate_eq φ).symm
end

section
theorem dualVec.{u, v} : type_of% @exists_dual_vector.{u, v} := by
  intro 𝕜 _ E _ _ x hx
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ..
  have hs (t : ℝ) (ht : 0 < t) (y : E) : ‖t • y‖ = t * ‖y‖ := norm_smul_of_nonneg ht.le y
  obtain ⟨N, hN, h⟩ := infSub (E := E) (fun y a => ∃ t : ℝ, 0 < t ∧ ‖y + t • x‖ - t * ‖x‖ = a)
    (fun x => ⟨_, 1, one_pos, rfl⟩)
    (fun y => ⟨-‖y‖, by
      rintro _ ⟨t, ht, rfl⟩
      have := norm_sub_le (y + t • x) y
      rw [add_sub_cancel_left, hs t ht] at this
      linarith only [this]⟩)
    (by
      rintro y z _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
      refine ⟨_, ?_, t + s, add_pos ht hs, rfl⟩
      have := norm_add_le (y + t • x) (z + s • x)
      rw [add_add_add_comm, ← add_smul] at this
      linarith only [this])
    (by
      rintro c hc y _ ⟨t, ht, rfl⟩
      refine ⟨c * t, mul_pos hc ht, ?_⟩
      rw [mul_smul, ← smul_add, hs c hc, mul_sub, mul_assoc])
  obtain ⟨g, hg⟩ := linBelow hN
  have hle (y : E) : g y ≤ ‖y‖ := by
    refine (hg y).trans ((h y _ ⟨1, one_pos, rfl⟩).trans ?_)
    have := norm_add_le y ((1 : ℝ) • x)
    rw [hs 1 one_pos] at this
    linarith only [this]
  obtain ⟨G, hG, hn⟩ : ∃ G : Module.Dual 𝕜 E, (∀ y, RCLike.re (G y) = g y) ∧ ∀ y, ‖G y‖ ≤ ‖y‖ :=
    ⟨_, Module.Dual.re_extendRCLike_apply (𝕜 := 𝕜) g,
      Module.Dual.norm_extendRCLike_le_seminorm (p := normSeminorm 𝕜 E) g fun y =>
        abs_le'.2 ⟨hle y, by have := hle (-y); rwa [map_neg, norm_neg] at this⟩⟩
  have hgx : G x = ‖x‖ := by
    have h1 : ‖x‖ ≤ g x := by
      have := (hg (-x)).trans (h (-x) _ ⟨1, one_pos, rfl⟩)
      rw [one_smul, neg_add_cancel, norm_zero, one_mul, zero_sub, map_neg] at this
      exact neg_le_neg_iff.1 this
    rw [← hG] at h1
    rw [RCLike.norm_le_re_iff_eq_norm.1 ((hn x).trans h1),
      (hn x).antisymm (h1.trans (RCLike.re_le_norm _))]
  have hbd (y : E) : ‖G y‖ ≤ 1 * ‖y‖ := (hn y).trans_eq (one_mul _).symm
  refine ⟨G.mkContinuous 1 hbd, le_antisymm
    (LinearMap.mkContinuous_norm_le _ zero_le_one hbd) ?_, hgx⟩
  have h1 := (G.mkContinuous 1 hbd).le_opNorm x
  rw [LinearMap.mkContinuous_apply, hgx, RCLike.norm_ofReal, abs_norm] at h1
  exact le_of_mul_le_mul_right ((one_mul _).trans_le h1) ((norm_nonneg x).lt_of_ne' hx)
end

section
open MeasureTheory Module ENNReal Pointwise Submodule NumberField mixedEmbedding in
/-- Minkowski's argument for the open boxes, which are visibly measurable. -/
theorem idealLt : type_of% @NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt := by
  intro K _ _ f I h
  classical
  have h_fund := ZSpan.isAddFundamentalDomain' (fractionalIdealLatticeBasis K I) volume
  have : Countable (span ℤ (Set.range (fractionalIdealLatticeBasis K I))).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range (fractionalIdealLatticeBasis K I))))
  have hm : MeasurableSet (convexBodyLT K f) :=
    ((isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball).prod
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)).measurableSet
  have h_vol : volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I)) <
      volume ((2⁻¹ : ℝ) • convexBodyLT K f) := by
    rw [Measure.addHaar_smul_of_nonneg _ (inv_nonneg.2 zero_le_two),
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ (mixedSpace K)) (two_ne_zero' _))
        (pow_ne_top ofNat_ne_top), mul_right_comm, ofReal_pow (inv_nonneg.2 zero_le_two),
      ofReal_inv_of_pos zero_lt_two, ← mul_pow, ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]
    exact h
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd h_fund
    (hm.const_smul₀ _).nullMeasurableSet h_vol
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, hvw⟩ := Set.not_disjoint_iff.mp h
  rw [Set.mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] at hv hw
  have e : ((x - y : _) : mixedSpace K) =
      (2⁻¹ : ℝ) • ((2 : ℝ) • w) + (2⁻¹ : ℝ) • -((2 : ℝ) • v) := by
    have hvw : (y : mixedSpace K) + w = x + v := hvw
    rw [smul_neg, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero, ← sub_eq_add_neg,
      AddSubgroup.coe_sub, sub_eq_sub_iff_add_eq_add, add_comm w, hvw]
  have hx : ((x - y : _) : mixedSpace K) ∈ convexBodyLT K f := e ▸ convexBodyLT_convex K f hw
    (convexBodyLT_neg_mem K f _ hv) (inv_nonneg.2 zero_le_two) (inv_nonneg.2 zero_le_two)
    (by norm_num)
  obtain ⟨a, ha, he⟩ := (mem_span_fractionalIdealLatticeBasis K I).1 (x - y).2
  refine ⟨a, ha, ?_, (convexBodyLT_mem K f).mp (he ▸ hx)⟩
  rintro rfl
  rw [map_zero] at he
  exact sub_ne_zero.2 hxy (Subtype.ext he.symm)
end

section
section
open Filter Topology
variable {R : Type*} [CommRing R] (μ : RingSeminorm R)

theorem smLe (x : R) {n : ℕ} (hn : 0 < n) : smoothingFun μ x ≤ μ (x ^ n) ^ (1 / n : ℝ) :=
  ciInf_le (smoothingSeminormSeq_bddBelow μ x) (⟨n, hn⟩ : ℕ+)

theorem smNonneg (x : R) : 0 ≤ smoothingFun μ x :=
  le_ciInf fun _ => Real.rpow_nonneg (apply_nonneg μ _) _

/-- Above the smoothing, the powers grow at most geometrically. -/
theorem smGrow (x : R) {r : ℝ} (hr : smoothingFun μ x < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, μ (x ^ n) ≤ C * r ^ n := by
  have h0 := (smNonneg μ x).trans_lt hr
  obtain ⟨⟨m, hm⟩, h⟩ := exists_lt_of_ciInf_lt hr
  have h : μ (x ^ m) ^ (1 / m : ℝ) < r := h
  have hx : μ (x ^ m) ≤ r ^ m := by
    have := pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg μ _) _) h.le m
    rwa [one_div, Real.rpow_inv_natCast_pow (apply_nonneg μ _) hm.ne'] at this
  refine ⟨1 + ∑ k ∈ Finset.range m, μ (x ^ k) / r ^ k, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hnm | hnm
    · rw [← div_le_iff₀ (pow_pos h0 n)]
      exact (Finset.single_le_sum (f := fun k => μ (x ^ k) / r ^ k)
        (fun k _ => div_nonneg (apply_nonneg μ _) (pow_pos h0 k).le)
        (Finset.mem_range.2 hnm)).trans (le_add_of_nonneg_left zero_le_one)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [pow_add, pow_add]
      refine (map_mul_le_mul μ _ _).trans ((mul_le_mul hx (ih k (Nat.lt_add_of_pos_left hm))
        (apply_nonneg μ _) (pow_pos h0 m).le).trans_eq (mul_left_comm _ _ _))

/-- Conversely a geometric bound for the powers bounds the smoothing. -/
theorem smOfGrow (x : R) {r C : ℝ} (hr : 0 ≤ r) (hC : 1 ≤ C)
    (h : ∀ n : ℕ, 0 < n → μ (x ^ n) ≤ C * r ^ n) : smoothingFun μ x ≤ r := by
  refine powComp hr (K := C) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · rwa [pow_zero, pow_zero, mul_one]
  · have := pow_le_pow_left₀ (smNonneg μ x) (smLe μ x hn) n
    rw [one_div, Real.rpow_inv_natCast_pow (apply_nonneg μ _) hn.ne'] at this
    exact this.trans (h n hn)

theorem smTends : type_of% @tendsto_smoothingFun_of_map_one_le_one := by
  intro R _ μ _ x
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn using ha.trans_le (smLe μ x hn)
  · obtain ⟨r, hr, hra⟩ := exists_between ha
    obtain ⟨C, hC, h⟩ := smGrow μ x hr
    have h0 := (smNonneg μ x).trans_lt hr
    have hlim : Tendsto (fun n : ℕ => C ^ (1 / n : ℝ) * r) atTop (𝓝 r) := by
      have := ((Real.continuousAt_const_rpow hC.ne').tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const r
      rwa [Real.rpow_zero, one_mul] at this
    filter_upwards [hlim.eventually_lt_const hra, eventually_gt_atTop 0] with n hn hn0
    refine lt_of_le_of_lt ?_ hn
    refine (Real.rpow_le_rpow (apply_nonneg μ _) (h n) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC.le (pow_pos h0 n).le, one_div, Real.pow_rpow_inv_natCast h0.le hn0.ne']

theorem smNA : type_of% @isNonarchimedean_smoothingFun := by
  intro R _ μ _ hna x y
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨C, hC, hx⟩ := smGrow μ x ((le_max_left _ _).trans_lt hr)
  obtain ⟨D, hD, hy⟩ := smGrow μ y ((le_max_right _ _).trans_lt hr)
  have h0 := ((smNonneg μ x).trans (le_max_left _ _)).trans_lt hr
  refine smOfGrow μ _ h0.le (le_max_right (C * D) 1) fun n hn => ?_
  obtain ⟨m, hm, h⟩ := RingSeminorm.exists_index_pow_le μ hna x y n
  rw [Real.rpow_le_rpow_iff (apply_nonneg μ _)
    (mul_nonneg (apply_nonneg μ _) (apply_nonneg μ _)) (by positivity)] at h
  refine h.trans ((mul_le_mul (hx m) (hy (n - m)) (apply_nonneg μ _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hm)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos h0 n).le
end
end

section
section
open Module
theorem freeOfInj {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ) :
    ∀ {N : Type*} [AddCommGroup N] [Module R N] (f : N →ₗ[R] Fin n → R),
      Function.Injective f → ∃ m, Nonempty (Basis (Fin m) R N) := by
  induction n with
  | zero =>
    intro N _ _ f hf
    have := hf.subsingleton
    exact ⟨0, ⟨.empty N⟩⟩
  | succ n ih =>
    intro N _ _ f hf
    let g : N →ₗ[R] R := LinearMap.proj 0 ∘ₗ f
    let h : LinearMap.ker g →ₗ[R] Fin n → R :=
      LinearMap.pi (fun i => LinearMap.proj i.succ) ∘ₗ f ∘ₗ (LinearMap.ker g).subtype
    obtain ⟨m, ⟨b⟩⟩ := ih h fun x y e => Subtype.ext (hf (funext fun i => by
      refine i.cases ?_ (congrFun e)
      exact (LinearMap.mem_ker.1 x.2).trans (LinearMap.mem_ker.1 y.2).symm))
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (LinearMap.range g)).principal
    have mem (r : R) : r ∈ LinearMap.range g ↔ ∃ c, c * d = r := by
      rw [hd]; exact Submodule.mem_span_singleton
    obtain ⟨y, hy⟩ := (mem d).2 ⟨1, one_mul d⟩
    rcases eq_or_ne d 0 with rfl | h0
    · have : LinearMap.ker g = ⊤ := LinearMap.ker_eq_top.2 (LinearMap.ext fun x => by
        obtain ⟨c, hc⟩ := (mem _).1 ⟨x, rfl⟩
        rw [← hc, mul_zero, LinearMap.zero_apply])
      exact ⟨m, ⟨b.map (LinearEquiv.ofTop _ this)⟩⟩
    · refine ⟨m + 1, ⟨.mkFinCons y b (fun c x hx e => ?_) fun z => ?_⟩⟩
      · have := congrArg g e
        rw [map_add, map_smul, LinearMap.mem_ker.1 hx, hy, add_zero, map_zero] at this
        exact (mul_eq_zero.1 this).resolve_right h0
      · obtain ⟨c, hc⟩ := (mem _).1 ⟨z, rfl⟩
        refine ⟨-c, ?_⟩
        rw [LinearMap.mem_ker, map_add, map_smul, hy, ← hc, neg_smul]
        exact add_neg_cancel _

theorem basisPid : type_of% @Submodule.nonempty_basis_of_pid := by
  intro R _ M _ _ _ _ ι _ b N
  cases nonempty_fintype ι
  exact freeOfInj _ ((b.reindex (Fintype.equivFin ι)).equivFun.toLinearMap ∘ₗ N.subtype)
    ((b.reindex (Fintype.equivFin ι)).equivFun.injective.comp N.injective_subtype)

/-- One more prime factor multiplies the index by the size of the residue field. -/
theorem cardPrime {S : Type*} [CommRing S] [IsDedekindDomain S] {P J : Ideal S} (hP : Prime P)
    (hJ : J ≠ 0) : Submodule.cardQuot (P * J) = Submodule.cardQuot P * Submodule.cardQuot J := by
  have hle : P * J ≤ J := Ideal.mul_le_right
  have hmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨a, haJ, ha⟩ := SetLike.exists_of_lt (hle.lt_of_ne fun h =>
    hP.ne_one (mul_right_cancel₀ hJ (h.trans (one_mul J).symm)))
  have hsup : Ideal.span {a} ⊔ P * J = J := by
    obtain ⟨X, hX⟩ := Ideal.dvd_iff_le.2 (sup_le ((Ideal.span_singleton_le_iff_mem J).2 haJ) hle)
    rw [hX]
    have h : J * X ∣ J * P := by
      rw [← hX, mul_comm J]
      exact Ideal.dvd_iff_le.2 le_sup_right
    have hPX : P ≤ X := Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hJ).1 h)
    by_cases hXt : X = ⊤
    · rw [hXt, Ideal.mul_top]
    · refine absurd ?_ ha
      rw [hmax.eq_of_le hXt hPX, mul_comm, ← hX]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hc : (P * J).toAddSubgroup.comap (AddMonoidHom.mulRight a) = P.toAddSubgroup := by
    let Q : Ideal S := Submodule.comap (LinearMap.mulRight S a) (P * J)
    have hQ : P = Q := hmax.eq_of_le (fun h => ha ?_) fun r hr => Ideal.mul_mem_mul hr haJ
    · exact (congrArg Submodule.toAddSubgroup hQ).symm
    · have : (1 : S) ∈ Q := h ▸ Submodule.mem_top
      have : 1 * a ∈ P * J := this
      rwa [one_mul] at this
  have hr : (AddMonoidHom.mulRight a).range = (Ideal.span {a}).toAddSubgroup :=
    SetLike.ext fun x => Ideal.mem_span_singleton'.symm
  have h1 := AddSubgroup.relIndex_mul_index
    (H := (P * J).toAddSubgroup) (K := J.toAddSubgroup) hle
  have h2 : (P * J).toAddSubgroup.relIndex J.toAddSubgroup = P.toAddSubgroup.index := by
    have e := AddSubgroup.relIndex_sup_right (H := (Ideal.span {a}).toAddSubgroup)
      (K := (P * J).toAddSubgroup)
    rw [← Submodule.sup_toAddSubgroup, ← hr, ← AddSubgroup.index_comap, hc] at e
    exact (congrArg (fun I : Ideal S => (P * J).toAddSubgroup.relIndex I.toAddSubgroup)
      hsup.symm).trans e
  exact (h1.symm.trans (congrArg (· * _) h2))

theorem cardMul : type_of% @cardQuot_mul := by
  intro S _ _ _ I J
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [mul_zero]
    exact (mul_eq_zero_of_right _ (Submodule.cardQuot_bot S S)).symm ▸ Submodule.cardQuot_bot S S
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [zero_mul]
    exact (mul_eq_zero_of_left (Submodule.cardQuot_bot S S) _).symm ▸ Submodule.cardQuot_bot S S
  | h₂ I h =>
    rw [isUnit_iff_eq_one.1 h, one_mul, Ideal.one_eq_top]
    exact ((congrArg (· * Submodule.cardQuot J) (Submodule.cardQuot_top S S)).trans
        (one_mul _)).symm
  | h₃ I P hI hP ih =>
    rw [mul_assoc, cardPrime hP (mul_ne_zero hI hJ), cardPrime hP hI, ih, mul_assoc]
end
end

section
section
open Module
/-- A subgroup of `ℤⁿ` has a triangular basis. With `n` elements, its determinant is the index. -/
theorem triBasis (n : ℕ) (N : Submodule ℤ (Fin n → ℤ)) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℤ N), m ≤ n ∧ ∀ h : m = n, N.toAddSubgroup.index ≠ 0 ∧
      (Matrix.of fun i j => (b (Fin.cast h.symm i)).1 j).det.natAbs = N.toAddSubgroup.index := by
  induction n with
  | zero =>
    refine ⟨0, .empty N, le_rfl, fun _ => ?_⟩
    rw [Matrix.det_fin_zero, Subsingleton.elim N ⊤]
    exact ⟨by rw [Submodule.top_toAddSubgroup, AddSubgroup.index_top]; exact one_ne_zero,
      AddSubgroup.index_top.symm⟩
  | succ n ih =>
    let g : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
    let c : (Fin n → ℤ) →ₗ[ℤ] Fin (n + 1) → ℤ :=
      LinearMap.pi (Fin.cons 0 fun i => LinearMap.proj i)
    have c0 x : c x 0 = 0 := rfl
    have cs x i : c x (Fin.succ i) = x i := rfl
    have cinj : Function.Injective c := fun x y h => funext fun i => congrFun h i.succ
    have ck {x} (hx : x 0 = 0) : c (fun i => x i.succ) = x :=
      funext fun i => i.cases hx.symm fun _ => rfl
    obtain ⟨m, b, hm, hb⟩ := ih (N.comap c)
    let gN := g ∘ₗ N.subtype
    let e : N.comap c ≃ₗ[ℤ] LinearMap.ker gN := .ofBijective
      (LinearMap.codRestrict _ (LinearMap.codRestrict N (c ∘ₗ (N.comap c).subtype) fun x => x.2)
        fun x => c0 x.1)
      ⟨fun x y h => Subtype.ext (cinj (congrArg (fun z => z.1.1) h)), fun x =>
        have hx : c (fun i => x.1.1 i.succ) = x.1.1 := ck (LinearMap.mem_ker.1 x.2)
        ⟨⟨fun i => x.1.1 i.succ, Submodule.mem_comap.2 (by rw [hx]; exact x.1.2)⟩, Subtype.ext
            (Subtype.ext hx)⟩⟩
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (LinearMap.range gN)).principal
    have mem (r : ℤ) : r ∈ LinearMap.range gN ↔ ∃ c, c * d = r := by
      rw [hd]; exact Submodule.mem_span_singleton
    obtain ⟨y, hy⟩ := (mem d).2 ⟨1, one_mul d⟩
    rcases eq_or_ne d 0 with rfl | h0
    · have : LinearMap.ker gN = ⊤ := LinearMap.ker_eq_top.2 (LinearMap.ext fun x => by
        obtain ⟨c, hc⟩ := (mem _).1 ⟨x, rfl⟩
        rw [← hc, mul_zero, LinearMap.zero_apply])
      exact ⟨m, b.map (e.trans (LinearEquiv.ofTop _ this)), hm.trans n.le_succ,
        fun h => absurd h (Nat.lt_succ_of_le hm).ne⟩
    have H1 (c : ℤ) (x) (hx : x ∈ LinearMap.ker gN) (e : c • y + x = 0) : c = 0 := by
      have := congrArg gN e
      rw [map_add, map_smul, LinearMap.mem_ker.1 hx, hy, add_zero, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_right h0
    have H2 (z : N) : ∃ c : ℤ, z + c • y ∈ LinearMap.ker gN := by
      obtain ⟨c, hc⟩ := (mem _).1 ⟨z, rfl⟩
      refine ⟨-c, ?_⟩
      rw [LinearMap.mem_ker, map_add, map_smul, hy, ← hc, neg_smul]
      exact add_neg_cancel _
    refine ⟨m + 1, .mkFinCons y (b.map e) H1 H2, Nat.succ_le_succ hm, fun h => ?_⟩
    obtain rfl := Nat.succ.inj h
    obtain ⟨hi, hdet⟩ := hb rfl
    have h1 : N.toAddSubgroup.index = d.natAbs * (N.comap c).toAddSubgroup.index := by
      have e1 := AddSubgroup.relIndex_mul_index (H := N.toAddSubgroup)
        (K := N.toAddSubgroup ⊔ g.toAddMonoidHom.ker) le_sup_left
      have e2 := AddSubgroup.index_map (H := N.toAddSubgroup) g.toAddMonoidHom
      have e3 : g.toAddMonoidHom.range = ⊤ :=
        AddMonoidHom.range_eq_top.2 fun x => ⟨fun _ => x, rfl⟩
      have e4 : N.toAddSubgroup.map g.toAddMonoidHom = AddSubgroup.zmultiples d := by
        ext r
        refine Iff.trans ?_ ((mem r).trans (exists_congr fun _ => Iff.rfl))
        exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩⟩
      have e5 : g.toAddMonoidHom.ker = c.toAddMonoidHom.range := by
        ext x
        exact ⟨fun h => ⟨_, ck h⟩, fun ⟨y, h⟩ => h ▸ c0 y⟩
      rw [e4, Int.index_zmultiples, e3, AddSubgroup.index_top, mul_one] at e2
      rw [← e1, ← e2, mul_comm, AddSubgroup.relIndex_sup_left, e5, ← AddSubgroup.index_comap]
      rfl
    rw [h1]
    refine ⟨mul_ne_zero (Int.natAbs_ne_zero.2 h0) hi, ?_⟩
    have hB := Basis.coe_mkFinCons y (b.map e) H1 H2
    have hz (i : Fin m) : (Basis.mkFinCons y (b.map e) H1 H2 i.succ).1 0 = 0 := by rw [hB]; rfl
    change Int.natAbs (Matrix.det
      (Matrix.of fun i j => (Basis.mkFinCons y (b.map e) H1 H2 i).1 j)) = _
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
        rw [Matrix.of_apply, hz, mul_zero, zero_mul], add_zero, ← hdet, hB]
    have hy : y.1 0 = d := hy
    have h0 : (Matrix.of fun i j =>
        ((Fin.cons y (Subtype.val ∘ b.map e) : Fin (m + 1) → N) i).1 j) 0 0 = d := hy
    rw [h0, Fin.val_zero, pow_zero, one_mul, Int.natAbs_mul]
    rfl

/-- Any other basis differs by a unimodular matrix. -/
theorem triDet {n : ℕ} {N : Submodule ℤ (Fin n → ℤ)} (b : Basis (Fin n) ℤ N) :
    N.toAddSubgroup.index ≠ 0 ∧
      (Matrix.of fun i j => (b i).1 j).det.natAbs = N.toAddSubgroup.index := by
  obtain ⟨m, c, -, hc⟩ := triBasis n N
  have h : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr (c.indexEquiv b)
  obtain rfl := h
  obtain ⟨h0, h1⟩ := hc rfl
  have e : (Matrix.of fun i j => (b i).1 j) =
      (c.toMatrix b).transpose * Matrix.of fun i j => (c i).1 j := by
    ext i j
    have := congrArg (fun x : N => x.1 j) (c.sum_repr (b i))
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
    exact this.symm
  refine ⟨h0, ?_⟩
  rw [e, Matrix.det_mul, Matrix.det_transpose, Int.natAbs_mul, ← c.det_apply,
    Int.isUnit_iff_natAbs_eq.1 (c.isUnit_det b), one_mul]
  exact h1

theorem natAbsDet : type_of% @Submodule.natAbs_det_equiv := by
  intro M _ _ _ N E _ _ e
  let b := finBasis ℤ M
  let f : M ≃ₗ[ℤ] N := (AddEquivClass.toAddEquiv e).toIntLinearEquiv
  have h := (triDet ((b.map f).map (b.equivFun.submoduleMap N))).2
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_transpose]
  refine Eq.trans (congrArg (fun A : Matrix _ _ ℤ => (Matrix.det A).natAbs) ?_)
    (h.trans (AddSubgroup.index_map_equiv N.toAddSubgroup b.equivFun.toAddEquiv))
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rfl

theorem finQuot : type_of% @Submodule.finiteQuotientOfFreeOfRankEq := by
  intro M _ _ _ N h
  let b := finBasis ℤ M
  have h := (triDet ((finBasisOfFinrankEq ℤ N h).map (b.equivFun.submoduleMap N))).1
  have e := AddSubgroup.index_map_equiv N.toAddSubgroup b.equivFun.toAddEquiv
  exact Nat.finite_of_card_ne_zero (e.symm.trans_ne h)

theorem idealRank : type_of% @Ideal.finrank_eq_finrank := by
  intro ι R _ _ _ S _ _ _ _ b I hI
  have : Module.Finite R S := .of_basis b
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let f : S →ₗ[R] I.restrictScalars R :=
    LinearMap.codRestrict _ (LinearMap.mulRight R a) fun x => I.mul_mem_left x ha
  exact (Submodule.finrank_le _).antisymm (LinearMap.finrank_le_finrank_of_injective (f := f)
    fun x y h => mul_right_cancel₀ h0 (congrArg Subtype.val h))
end
end

section
theorem relSup : type_of% @AddSubgroup.relIndex_sup_right := by
  intro G _ H K _
  have h X := AddSubgroup.relIndex_ker (K := X) (QuotientAddGroup.mk' K)
  rw [QuotientAddGroup.ker_mk'] at h
  rw [h, h, AddSubgroup.map_sup, QuotientAddGroup.map_mk'_self, sup_bot_eq]
end

section
section
open FractionalIdeal nonZeroDivisors
attribute [-instance] FractionalIdeal.semifield in
theorem fracInv : type_of% @FractionalIdeal.semifield._proof_9 := by
  intro A K _ _ _ _ _ I hI
  obtain ⟨a, J, ha, rfl⟩ := exists_eq_spanSingleton_mul (K := K) I
  refine (mul_inv_cancel_iff K).2
    ⟨spanSingleton A⁰ (algebraMap A K a) * (J : FractionalIdeal A⁰ K)⁻¹, ?_⟩
  rw [mul_mul_mul_comm, coe_ideal_mul_inv J (coeIdeal_ne_zero.mp (right_ne_zero_of_mul hI)),
    mul_one, spanSingleton_mul_spanSingleton, inv_mul_cancel₀, spanSingleton_one]
  exact mt ((injective_iff_map_eq_zero (algebraMap A K)).mp (IsFractionRing.injective A K) _) ha

attribute [-instance] FractionalIdeal.semifield in
theorem fracDiv : type_of% @FractionalIdeal.semifield._proof_1 := by
  intro A K _ _ _ _ _ I J
  rcases eq_or_ne J 0 with rfl | hJ
  · rw [FractionalIdeal.div_zero, inv_zero' K, mul_zero]
  have h := fracInv K J hJ
  refine le_antisymm ?_ ((le_div_iff_mul_le hJ).2 (by rw [mul_assoc, mul_comm _ J, h, mul_one]))
  have := mul_le_mul_left ((le_div_iff_mul_le hJ).1 (le_refl (I / J))) J⁻¹
  rwa [mul_assoc, h, mul_one] at this
end
end

section
/-- Distinct monomials are distinct characters, so Dedekind's lemma applies. -/
theorem mvFunext : type_of% @MvPolynomial.funext := by
  intro R _ _ _ σ p q h
  classical
  let χ (m : σ →₀ ℕ) : (σ → R) →* R :=
    { toFun x := m.prod fun i k => x i ^ k
      map_one' := by simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one]
      map_mul' x y := by simp only [Pi.mul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib] }
  have hχ : Function.Injective χ := fun m n h => Finsupp.ext fun i => by
    have e (m : σ →₀ ℕ) (t : R) : χ m (Function.update (1 : σ → R) i t) = t ^ m i := by
      change (m.prod fun j k => Function.update (1 : σ → R) i t j ^ k) = _
      rw [Finsupp.prod_eq_single i, Function.update_self]
      · intro j _ hj
        rw [Function.update_of_ne hj, Pi.one_apply, one_pow]
      · exact fun _ => pow_zero _
    have : (Polynomial.X ^ m i : Polynomial R) = Polynomial.X ^ n i :=
      Polynomial.funext fun t => by
        rw [Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← e, ← e, h]
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree this
  have hl := (linearIndependent_monoidHom (σ → R) R).comp χ hχ
  refine sub_eq_zero.1 (MvPolynomial.ext _ _ fun m => ?_)
  by_contra hm
  refine hm (linearIndependent_iff'.1 hl (p - q).support (p - q).coeff (funext fun x => ?_) m
    (MvPolynomial.mem_support_iff.2 hm))
  have : MvPolynomial.eval x (p - q) = 0 := by rw [map_sub, h, sub_self]
  rw [MvPolynomial.eval_eq] at this
  simp only [Finset.sum_apply]
  exact this
end

section
section
open Filter MeasureTheory Topology Set
/-- Differentiate under the integral by applying dominated convergence to the slopes. -/
theorem paramD : type_of% @hasDerivAt_integral_of_dominated_loc_of_lip := by
  intro α _ μ 𝕜 _ E _ _ _ bound F x₀ s F' hs hm hi hm' hl hb hd
  have h0 : x₀ ∈ s := mem_of_mem_nhds hs
  have hsl : ∀ᵐ a ∂μ, Tendsto (fun x => slope (fun x => F x a) x₀ x) (𝓝[≠] x₀) (𝓝 (F' a)) :=
    hd.mono fun a h => hasDerivAt_iff_tendsto_slope.1 h
  have hsb : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖slope (fun x => F x a) x₀ x‖ ≤ |bound a| :=
      hl.mono fun a h x hx => by
    rw [slope_def_module, norm_smul, norm_inv, ← dist_eq_norm, ← dist_eq_norm]
    exact inv_mul_le_of_le_mul₀ dist_nonneg (abs_nonneg _)
      ((h.dist_le_mul x hx x₀ h0).trans_eq (mul_comm _ _))
  have hs' : ∀ᶠ x in 𝓝[≠] x₀, x ∈ s := mem_nhdsWithin_of_mem_nhds hs
  have hF' : Integrable F' μ := hb.abs.mono' hm' (by
    filter_upwards [hsl, hsb] with a h1 h2
    exact le_of_tendsto h1.norm (hs'.mono fun x hx => h2 x hx))
  refine ⟨hF', hasDerivAt_iff_tendsto_slope.2 ?_⟩
  have hme : ∀ᶠ x in 𝓝[≠] x₀, AEStronglyMeasurable (fun a => slope (fun x => F x a) x₀ x) μ := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with x hx
    simp only [slope_def_module]
    exact (hx.sub hi.1).const_smul _
  refine (tendsto_integral_filter_of_dominated_convergence _ hme
    (hs'.mono fun x hx => hsb.mono fun a h => h x hx) hb.abs hsl).congr' ?_
  filter_upwards [hs', hme, self_mem_nhdsWithin] with x hx hx' hne
  have h1 : Integrable (fun a => slope (fun x => F x a) x₀ x) μ :=
    hb.abs.mono' hx' (hsb.mono fun a h => h x hx)
  have h2 : Integrable (F x) μ := ((h1.smul (x - x₀)).add hi).congr (.of_forall fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, slope_def_module]
    rw [smul_inv_smul₀ (sub_ne_zero.2 hne), sub_add_cancel])
  simp only [slope_def_module]
  rw [integral_smul, integral_sub h2 hi]

theorem derivInt : type_of% @intervalIntegral.integrableOn_deriv_of_nonneg := by
  intro g' g a b hcont hderiv g'pos
  rcases lt_or_ge a b with hab | hab
  swap
  · rw [Ioc_eq_empty hab.not_gt]
    exact integrableOn_empty
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have meas_g' : AEMeasurable g' (volume.restrict (Ioo a b)) := by
    let G : ℝ → ℝ := fun x => g (projIcc a b hab.le x)
    have hG : Continuous G :=
        (continuousOn_iff_continuous_domRestrict.1 hcont).comp continuous_projIcc
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun (n : ℕ) x => (n : ℝ) • (G (x + (n : ℝ)⁻¹ • 1) - G x))
      (fun n => (show Continuous fun x => (n : ℝ) • (G (x + (n : ℝ)⁻¹ • 1) - G x) from
        ((hG.comp (continuous_add_const ((n : ℝ)⁻¹ • 1))).sub hG).const_smul
            (n : ℝ)).aemeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have : HasDerivAt G (g' x) x := (hderiv x hx).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact congrArg g (congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self hy))))
    have := this.hasFDerivAt.lim (1 : ℝ) (c := fun n : ℕ => (n : ℝ))
      (by simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using this
  suffices H : (∫⁻ x in Ioo a b, ‖g' x‖₊) ≤ ENNReal.ofReal (g b - g a) from
    ⟨meas_g'.aestronglyMeasurable, H.trans_lt ENNReal.ofReal_lt_top⟩
  by_contra! H
  obtain ⟨f, fle, fint, hf⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral H
  have intF : IntegrableOn (fun x => (f x : ℝ)) (Ioo a b) := by
    refine ⟨f.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_enorm, NNReal.enorm_eq] using fint
  rw [lintegral_coe_eq_integral _ intF] at hf
  refine lt_irrefl _ (hf.trans_le (ENNReal.ofReal_le_ofReal ?_))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hcont
    (fun x hx => (hderiv x hx).hasDerivWithinAt) ?_ fun x hx => ?_
  · rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  · exact (NNReal.coe_le_coe.2 (fle x)).trans_eq (Real.norm_of_nonneg (g'pos x hx))
end
end

section
section
open Filter MeasureTheory Topology Set intervalIntegral
open scoped ENNReal

open scoped NNReal in
theorem vc (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0) (hf : AEMeasurable f μ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ g : ℝ → ℝ≥0∞, (∀ x, (f x : ℝ≥0∞) < g x) ∧ LowerSemicontinuous g ∧
      ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x ∂μ + ε := by
  obtain ⟨δ, h0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, ENNReal.one_ne_top⟩) hε
  obtain ⟨η, hη, hs⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  let A (k : ℕ) : Set ℝ := {x | ((k + 1 : ℕ) : ℝ≥0) ≤ f x / δ}
  choose U hU ho hm using fun k => (A k).exists_isOpen_le_add μ (hη k).ne'
  have hA (k) : AEMeasurable ((A k).indicator (1 : ℝ → ℝ≥0∞)) μ :=
    aemeasurable_one.indicator₀ (nullMeasurableSet_le aemeasurable_const (hf.div_const δ))
  have hm' (k x) : x ∈ A k ↔ k < ⌊f x / δ⌋₊ := (Nat.le_floor_iff' (a :=
      f x / δ) k.succ_ne_zero).symm
  have hN (x) : ∑' k, (A k).indicator (1 : ℝ → ℝ≥0∞) x = (⌊f x / δ⌋₊ : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range ⌊f x / δ⌋₊) fun k hk => indicator_of_notMem
      (fun h => hk (Finset.mem_range.2 ((hm' k x).1 h))) _,
      Finset.sum_congr rfl fun k hk => indicator_of_mem ((hm' k x).2 (Finset.mem_range.1 hk)) _]
    simp
  refine ⟨fun x => δ * (1 + ∑' k, (U k).indicator 1 x), fun x => ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_right (add_le_add_right ((hN x).symm.trans_le
      (ENNReal.tsum_le_tsum fun k => indicator_le_indicator_of_subset (hU k)
          (fun _ => zero_le) x)) 1) (δ : ℝ≥0∞))
    have := (div_lt_iff₀' h0).1 (Nat.lt_floor_add_one (f x / δ))
    rw [add_comm]
    exact_mod_cast this
  · exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      (lowerSemicontinuous_const.add (lowerSemicontinuous_tsum fun k =>
        (ho k).lowerSemicontinuous_indicator zero_le_one)) fun x y h => mul_le_mul_right h _
  · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
      lintegral_one, lintegral_tsum fun k => (measurable_one.indicator
          (ho k).measurableSet).aemeasurable]
    simp only [lintegral_indicator_one (ho _).measurableSet]
    have h1 : ∑' k, μ (U k) ≤ ∑' k, μ (A k) + 1 :=
      (ENNReal.tsum_le_tsum hm).trans (ENNReal.tsum_add.trans_le (add_le_add_right hs.le _))
    have h2 : δ * ∑' k, μ (A k) ≤ ∫⁻ x, f x ∂μ := by
      have : ∑' k, μ (A k) = ∫⁻ x, (⌊f x / δ⌋₊ : ℝ≥0∞) ∂μ := by
        simp only [← hN]
        rw [lintegral_tsum hA]
        exact tsum_congr fun k => (lintegral_indicator_one₀
          (nullMeasurableSet_le aemeasurable_const (hf.div_const δ))).symm
      rw [this, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun x => ?_
      have := (le_div_iff₀' h0).1 (Nat.floor_le (zero_le (a := f x / δ)))
      rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.2 this
    calc _ ≤ (δ : ℝ≥0∞) * (μ univ + (∑' k, μ (A k) + 1)) := by gcongr
      _ = δ * ∑' k, μ (A k) + δ * (μ univ + 1) := by rw [← mul_add, add_left_comm]
      _ ≤ _ := add_le_add h2 hδ.le

theorem ftcPos {g g' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (φint : IntegrableOn φ (Icc a b)) (hφg : ∀ x ∈ Ico a b, g' x ≤ φ x) (h0 : ∀ x, 0 ≤ φ x) :
    g b - g a ≤ ∫ y in Icc a b, φ y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨G, hlt, hG, hi⟩ := vc
    (volume.restrict (Icc a b)) (fun x => (φ x).toNNReal) φint.1.aemeasurable.real_toNNReal
    (ENNReal.ofReal_pos.2 hε).ne'
  have hp : ∫⁻ x in Icc a b, ((φ x).toNNReal : ℝ≥0∞) = ENNReal.ofReal (∫ x in Icc a b, φ x) :=
    (ofReal_integral_eq_lintegral_ofReal φint (.of_forall h0)).symm
  rw [hp, ← ENNReal.ofReal_add (integral_nonneg h0) hε.le] at hi
  have hfin := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hGi : IntegrableOn (fun x => (G x).toReal) (Icc a b) :=
    integrable_toReal_of_lintegral_ne_top hG.measurable.aemeasurable hfin
  have ht : ∀ᵐ x, x ∈ Icc a b → G x < ∞ :=
    (ae_restrict_iff' measurableSet_Icc).1 (ae_lt_top hG.measurable hfin)
  have hI {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) (h : c ≤ d) :
      IntervalIntegrable (fun x => (G x).toReal) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).2 (hGi.mono_set (Icc_subset_Icc hc hd))
  have key : Icc a b ⊆ {t | g t - g a ≤ ∫ u in a..t, (G u).toReal} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp) fun t ht' v hv => ?_
    · have := (hcont.sub (continuousOn_const (c := g a))).prodMk
        (uIcc_of_le hab ▸ continuousOn_primitive_interval (uIcc_of_le hab ▸ hGi))
      rw [inter_comm]
      exact this.preimage_isClosed_of_isClosed isClosed_Icc OrderClosedTopology.isClosed_le'
    · obtain ⟨y, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hlt t)
      have h1 : g' t < y := (hφg t ht'.2).trans_lt (Real.toNNReal_lt_iff_lt_coe (h0 t) |>.1
        (ENNReal.coe_lt_coe.1 h1))
      obtain ⟨m, M, hm, H⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hG t _ h2)
      obtain ⟨u, hu, hu', hs⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min hv ht'.2.2))).and
        ((eventually_mem_set.2 (Ioo_mem_nhdsGT hm.2)).and
          ((hderiv t ht'.2).limsup_slope_le' (notMem_Ioi.2 le_rfl) h1))).exists
      have hub := hu.2.trans (min_le_right _ _)
      refine ⟨u, ?_, hu.1, hu.2.trans (min_le_left _ _)⟩
      have h3 : (u - t) * y ≤ ∫ w in t..u, (G w).toReal := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        refine integral_mono_ae_restrict hu.1.le intervalIntegrable_const
          (hI ht'.2.1 hub hu.1.le) ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun _ => id),
          ae_restrict_of_ae ht] with x hx hx'
        exact ENNReal.toReal_mono (a := y)
          (hx' ⟨ht'.2.1.trans hx.1, hx.2.trans hub⟩).ne
          (H ⟨hm.1.trans_le hx.1, hx.2.trans_lt hu'.2⟩).le
      have h4 : g u - g t ≤ (u - t) * y := by
        have := mul_le_mul_of_nonneg_left hs.le (sub_pos.2 hu.1).le
        rwa [← smul_eq_mul, sub_smul_slope] at this
      have h5 := integral_add_adjacent_intervals (hI le_rfl ht'.2.2.le ht'.2.1)
        (hI ht'.2.1 hub hu.1.le)
      have h6 : g t - g a ≤ ∫ u in a..t, (G u).toReal := ht'.1
      change g u - g a ≤ ∫ u in a..u, (G u).toReal
      linarith
  refine (key (right_mem_Icc.2 hab)).out.trans ?_
  rw [integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    integral_toReal hG.measurable.aemeasurable (ae_lt_top hG.measurable hfin)]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg h0) hε.le) hi

theorem subLe : type_of% @intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico := by
  intro g' g φ a b hab hcont hderiv φint hφg
  have hc (n : ℕ) : IntegrableOn (fun _ : ℝ => -(n : ℝ)) (Icc a b) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  have hc' (n : ℕ) : IntegrableOn (fun _ : ℝ => (n : ℝ)) (Icc a b) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  rw [integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hl : Tendsto (fun n : ℕ => ∫ x in Icc a b, max (φ x) (-n)) atTop
      (𝓝 (∫ x in Icc a b, φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |φ x|)
      (fun n => (φint.sup (hc n)).1) φint.abs (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · exact abs_le.2 ⟨(neg_abs_le _).trans (le_max_left _ _), max_le (le_abs_self _)
        ((neg_nonpos.2 n.cast_nonneg).trans (abs_nonneg _))⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge (-φ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (max_eq_left (neg_le.1 (hN.trans (Nat.cast_le.2 hn)))).symm
  refine ge_of_tendsto' hl fun n => ?_
  have := ftcPos (g := fun x => g x + n * x) (g' := fun x => g' x + n)
    (φ := fun x => max (φ x) (-n) + n) hab
    (hcont.add (continuous_const.mul continuous_id).continuousOn)
    (fun x hx => (hderiv x hx).add (hasDerivAt_const_mul (n : ℝ)).hasDerivWithinAt)
    ((φint.sup (hc n)).add (hc' n))
    (fun x hx => add_le_add_left ((hφg x hx).trans (le_max_left _ _)) _)
    (fun x => neg_le_iff_add_nonneg.1 (le_max_right _ _))
  rw [show ∫ x in Icc a b, max (φ x) (-(n : ℝ)) + n = _ from
    integral_add (φint.sup (hc n)) (hc' n), setIntegral_const,
    Real.volume_real_Icc_of_le hab, smul_eq_mul] at this
  linarith
end
end

section
section
open Set

theorem varsSub : type_of% @MvPolynomial.coe_vars_subset_iff := by
  intro R σ _ p s
  constructor
  · intro h
    let S := (MvPolynomial.rename (R := R) (Subtype.val : s → σ)).range
    have hX (i) (hi : i ∈ s) : (MvPolynomial.X i : MvPolynomial σ R) ∈ S :=
      ⟨MvPolynomial.X ⟨i, hi⟩, MvPolynomial.rename_X _ _⟩
    have key : ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) ∈ S :=
      S.sum_mem fun m hm => by
        rw [MvPolynomial.monomial_eq]
        exact S.mul_mem (S.algebraMap_mem (p.coeff m)) (S.prod_mem fun i hi =>
          S.pow_mem (hX i (h ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩))) _)
    rwa [← p.as_sum] at key
  · rintro ⟨q, rfl⟩ i hi
    classical
    obtain ⟨d, hd, hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _
      (MvPolynomial.mem_support_iff.1 hd)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hi)
    exact j.2

theorem convPre : type_of% @Convex.isPreconnected := by
  intro E _ _ _ _ _ s h
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  refine ⟨(fun t : ℝ => (1 - t) • x + t • y) '' Icc 0 1, ?_, ⟨0, by simp⟩, ⟨1, by simp⟩,
    isPreconnected_Icc.image _ (by fun_prop)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact h hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)

theorem fdSup : type_of% @IntermediateField.finiteDimensional_sup := by
  intro K L _ _ _ E F _ _
  let A := E.toSubalgebra ⊔ F.toSubalgebra
  have hA : A.toSubmodule.FG := by
    rw [← Subalgebra.mul_toSubmodule]
    exact ((Submodule.fg_top _).1 (Module.finite_def.1 ‹_›)).mul ((Submodule.fg_top _).1
        (Module.finite_def.1 ‹_›))
  have : Module.Finite K A := Module.Finite.of_fg hA
  let M : IntermediateField K L := Subalgebra.toIntermediateField' A
      (isField_of_isIntegral_of_isField' (Field.toIsField K))
  have : FiniteDimensional K M := this
  have h : E ⊔ F ≤ M := sup_le (show E.toSubalgebra ≤ A from le_sup_left)
    (show F.toSubalgebra ≤ A from le_sup_right)
  exact Submodule.finiteDimensional_of_le (S₂ := A.toSubmodule) (S₁ :=
      (E ⊔ F).toSubalgebra.toSubmodule) h

theorem cycOn : type_of% @Equiv.Perm.IsCycleOn.pow_card_apply := by
  classical
  intro α f a s hf ha
  have hm (n : ℕ) : f^[n] a ∈ s := hf.1.mapsTo.iterate n ha
  have hp : 0 < Function.minimalPeriod f a := by
    obtain ⟨m, n, h, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨f^[n] a, hm n⟩ : s))
    have e := congrArg Subtype.val e
    wlog h' : m < n generalizing m n
    · exact this n m h.symm (Subtype.ext e.symm) e.symm (h.lt_or_gt.resolve_left h')
    refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨n - m, Nat.sub_pos_of_lt h', ?_⟩
    apply f.injective.iterate m
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h'.le]
    exact e.symm
  have hs : s = (Finset.range (Function.minimalPeriod f a)).image fun n => f^[n] a := by
    ext b
    constructor
    · intro hb
      obtain ⟨z, rfl⟩ := hf.2 ha hb
      have hk : (f ^ Function.minimalPeriod f a) a = a := Function.iterate_minimalPeriod
      have h0 : (0 : ℤ) < Function.minimalPeriod f a := Int.natCast_pos.2 hp
      have h1 := Int.emod_nonneg z h0.ne'
      refine Finset.mem_image.2 ⟨(z % Function.minimalPeriod f a).toNat,
        Finset.mem_range.2 ((Int.toNat_lt h1).2 (Int.emod_lt_of_pos z h0)), ?_⟩
      have h2 : f ^ z = f ^ (z % Function.minimalPeriod f a).toNat *
          (f ^ Function.minimalPeriod f a) ^ (z / Function.minimalPeriod f a) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg h1, ← zpow_add,
          Int.emod_add_mul_ediv]
      rw [h2, Equiv.Perm.mul_apply, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hk]
      rfl
    · rintro h
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
      exact hm n
  have hc : s.card = Function.minimalPeriod f a := by
    rw [hs, Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy e
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hx) (Finset.mem_range.1 hy) e
  rw [hc, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

theorem cardZ : type_of% @Nat.card_zpowers := by
  intro α _ a
  rcases eq_or_ne (orderOf a) 0 with h | h
  · rw [h]
    have := Infinite.of_injective (fun n : ℤ => (⟨a ^ n, n, rfl⟩ : Subgroup.zpowers a))
      fun x y e => injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h)
          (congrArg Subtype.val e)
    exact Nat.card_eq_zero_of_infinite
  · rw [← Nat.card_fin (orderOf a)]
    refine (Nat.card_eq_of_bijective (fun i : Fin (orderOf a) => (⟨a ^ (i : ℕ), i,
        zpow_natCast _ _⟩ :
      Subgroup.zpowers a)) ⟨fun x y e => Fin.ext (pow_injOn_Iio_orderOf x.2 y.2
          (congrArg Subtype.val e)), ?_⟩).symm
    rintro ⟨_, z, rfl⟩
    have h0 : (0 : ℤ) < orderOf a := Int.natCast_pos.2 (Nat.pos_of_ne_zero h)
    have h1 := Int.emod_nonneg z h0.ne'
    refine ⟨⟨(z % orderOf a).toNat, ?_⟩, Subtype.ext ?_⟩
    · exact (Int.toNat_lt h1).2 (Int.emod_lt_of_pos z h0)
    · change a ^ (z % orderOf a).toNat = a ^ z
      rw [← zpow_natCast, Int.toNat_of_nonneg h1, zpow_mod_orderOf]
end
end

section
section
open Polynomial IntermediateField TensorProduct

theorem primAux : type_of% @Field.primitive_element_inf_aux := by
  intro F _ _ E _ α β _ _
  let Ω := AlgebraicClosure E
  have iα := Algebra.IsSeparable.isIntegral F α
  have iβ := Algebra.IsSeparable.isIntegral F β
  let a : Ω := algebraMap E Ω α
  let b : Ω := algebraMap E Ω β
  have hT : (Set.image2 (fun x y => (x - a) / (b - y)) ((minpoly F α).rootSet Ω)
      ((minpoly F β).rootSet Ω)).Finite :=
    (Polynomial.rootSet_finite _ _).image2 _ (Polynomial.rootSet_finite _ _)
  obtain ⟨c, hc⟩ := (hT.preimage (algebraMap F Ω).injective.injOn).exists_notMem
  let γ := α + c • β
  let K := F⟮γ⟯
  have hγ : γ ∈ K := mem_adjoin_simple_self F γ
  suffices hβ : β ∈ K by
    refine ⟨γ, le_antisymm (adjoin_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)⟩
    · have hα : α ∈ K := by
        rw [← add_sub_cancel_right α (c • β)]
        exact K.sub_mem hγ (K.smul_mem hβ)
      rintro x (rfl | rfl) <;> assumption
    · let N := F⟮α, β⟯
      have h1 : α ∈ N := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have h2 : β ∈ N := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact N.add_mem h1 (N.smul_mem h2)
  let m := minpoly K β
  have iK : IsIntegral K β := iβ.tower_top
  have h1 : m ∣ (minpoly F β).map (algebraMap F K) := minpoly.dvd_map_of_isScalarTower F K β
  let q : K[X] := ((minpoly F α).map (algebraMap F K)).comp (C ⟨γ, hγ⟩ - C (algebraMap F K c) * X)
  have h2 : m ∣ q := by
    refine minpoly.dvd K β ?_
    rw [aeval_comp, aeval_map_algebraMap, map_sub, map_mul, aeval_C, aeval_C, aeval_X,
      ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    change aeval (α + c • β - c • β) _ = 0
    rw [add_sub_cancel_right, minpoly.aeval]
  have hr : m.rootSet Ω ⊆ {b} := by
    intro y hy
    have hy := aeval_eq_zero_of_mem_rootSet hy
    by_contra hne
    have y1 : aeval y (minpoly F β) = 0 := by
      rw [← aeval_map_algebraMap K]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero h1 hy
    have y2 := aeval_eq_zero_of_dvd_aeval_eq_zero h2 hy
    rw [aeval_comp, aeval_map_algebraMap, map_sub, map_mul, aeval_C, aeval_C, aeval_X,
      ← IsScalarTower.algebraMap_apply] at y2
    refine hc ⟨_, (mem_rootSet_of_ne (minpoly.ne_zero iα)).2 y2, y,
      (mem_rootSet_of_ne (minpoly.ne_zero iβ)).2 y1, ?_⟩
    have e : algebraMap K Ω ⟨γ, hγ⟩ = a + algebraMap F Ω c * b := by
      change algebraMap E Ω (α + c • β) = _
      rw [map_add, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    refine (div_eq_iff (sub_ne_zero.2 (Ne.symm hne))).2 ?_
    rw [e]
    ring
  have hs : m.Separable := (Polynomial.Separable.map
      (Algebra.IsSeparable.isSeparable F β)).of_dvd h1
  have hd : m.natDegree ≤ 1 := by
    rw [← card_rootSet_eq_natDegree hs (IsAlgClosed.splits (m.map (algebraMap K Ω)))]
    exact (Set.card_le_card hr).trans_eq (Set.card_singleton b)
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1
    (le_antisymm hd (minpoly.natDegree_pos iK))
  exact hx ▸ x.2

theorem extSplit : type_of% @IntermediateField.exists_algHom_adjoin_of_splits := by
  intro F E K _ _ _ _ _ S hS L f hL
  let M := adjoin F S
  obtain ⟨Q, _, i, j, hij⟩ : ∃ (Q : Type _) (_ : Field Q) (i : K →+* Q) (j : M →+* Q),
      ∀ x : L, i (f x) = j (inclusion hL x) := by
    let _ : Algebra L K := f.toRingHom.toAlgebra
    let _ : Algebra L M := (inclusion hL).toRingHom.toAlgebra
    obtain ⟨g, hg⟩ := (Algebra.linearMap L M).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap L M).injective)
    let t : K ⊗[L] M →ₗ[L] K := TensorProduct.lift ((LinearMap.lsmul L K).flip.compl₂ g)
    have ht : t 1 = 1 := by
      have h1 : g 1 = 1 := (congrArg g (map_one (algebraMap L M)).symm).trans
          (LinearMap.congr_fun hg 1)
      change g 1 • (1 : K) = 1
      rw [h1, one_smul]
    have : Nontrivial (K ⊗[L] M) := ⟨1, 0, fun h => one_ne_zero
      (ht.symm.trans ((congrArg t h).trans (map_zero t)))⟩
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[L] M)
    exact ⟨_ ⧸ m, Ideal.Quotient.field m,
      (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
      (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight : M →ₐ[L] K ⊗[L] M).toRingHom,
      fun x => congrArg (Ideal.Quotient.mk m) (Algebra.TensorProduct.tmul_one_eq_one_tmul x)⟩
  have hF (c : F) : i (algebraMap F K c) = j (algebraMap F M c) := by
    rw [← f.commutes, hij, AlgHom.commutes]
  have key (x : E) (hx : x ∈ M) : ∃ y, i y = j ⟨x, hx⟩ := by
    induction hx using adjoin_induction with
    | mem x hx =>
      refine (hS x hx).2.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero
          (hS x hx).1)) ?_
      rw [Polynomial.map_map, show i.comp (algebraMap F K) = j.comp
          (algebraMap F M) from RingHom.ext hF, IsRoot, eval_map]
      have h := congrArg j (minpoly.aeval F (⟨x, subset_adjoin F S hx⟩ : M))
      rwa [map_zero, aeval_def, hom_eval₂, IntermediateField.minpoly_eq] at h
    | algebraMap c => exact ⟨_, hF c⟩
    | add x y hx hy h1 h2 =>
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      exact ⟨u + v, by rw [map_add, hu, hv, ← map_add]; rfl⟩
    | inv x hx h1 =>
      obtain ⟨u, hu⟩ := h1
      exact ⟨u⁻¹, by rw [map_inv₀, hu, ← map_inv₀]; rfl⟩
    | mul x y hx hy h1 h2 =>
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      exact ⟨u * v, by rw [map_mul, hu, hv, ← map_mul]; rfl⟩
  choose g hg using fun x : M => key x.1 x.2
  let φ : M →ₐ[F] K :=
    { toFun := g
      map_one' := i.injective ((hg 1).trans ((map_one j).trans (map_one i).symm))
      map_mul' := fun x y => i.injective ((hg _).trans ((map_mul j x y).trans
        ((congrArg₂ _ (hg x) (hg y)).symm.trans (map_mul i _ _).symm)))
      map_zero' := i.injective ((hg 0).trans ((map_zero j).trans (map_zero i).symm))
      map_add' := fun x y => i.injective ((hg _).trans ((map_add j x y).trans
        ((congrArg₂ _ (hg x) (hg y)).symm.trans (map_add i _ _).symm)))
      commutes' := fun c => i.injective ((hg _).trans (hF c).symm) }
  exact ⟨φ, AlgHom.ext fun x => i.injective ((hg _).trans (hij x).symm)⟩
end
end

section
section
open Matrix Module

theorem sepL {M : Type*} [AddCommGroup M] {A : Type*} [CommRing A] [IsDomain A] [Module A M]
    {ι : Type*} [DecidableEq ι] [Fintype ι] (B : LinearMap.BilinForm A M) (b : Basis ι A M) :
    B.SeparatingLeft ↔ (LinearMap.BilinForm.toMatrix b B).det ≠ 0 := by
  have key (v : ι → A) : (∀ y, B (b.equivFun.symm v) y = 0) ↔
      v ᵥ* LinearMap.BilinForm.toMatrix b B = 0 := by
    have h (j) : B (b.equivFun.symm v) (b j) = (v ᵥ* LinearMap.BilinForm.toMatrix b B) j := by
      rw [Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (LinearMap.congr_fun (map_smul B _ _) _).trans
        (congrArg (v i * ·) (LinearMap.BilinForm.toMatrix_apply b B i j).symm)
    refine ⟨fun hy => funext fun j => (h j).symm.trans (hy _), fun hv => ?_⟩
    exact LinearMap.congr_fun (b.ext (f₂ := 0) fun j => (h j).trans (congrFun hv j))
  rw [ne_eq, ← exists_vecMul_eq_zero_iff]
  constructor
  · rintro h ⟨v, hv, e⟩
    exact hv ((LinearEquiv.map_eq_zero_iff _).1 (h _ ((key v).2 e)))
  · intro h x hx
    by_contra hx0
    refine h ⟨b.equivFun x, (LinearEquiv.map_eq_zero_iff _).not.2 hx0, (key _).1 ?_⟩
    rwa [LinearEquiv.symm_apply_apply]

theorem ndDet : type_of% @LinearMap.BilinForm.nondegenerate_iff_det_ne_zero := by
  intro M _ A _ _ _ ι _ _ B b
  have h : LinearMap.SeparatingRight B ↔ (LinearMap.BilinForm.toMatrix b B).det ≠ 0 := by
    rw [← det_transpose]
    exact sepL (LinearMap.flip B) b
  exact (and_congr (sepL B b) h).trans (and_self_iff)
end
end

section
section
open Filter Topology

theorem sublC : type_of% @List.sublists'_cons := by
  intro α a l
  have h (r : List (List α)) : ∀ x : Array (List α), (r.foldl (fun r l => r.push
      (a :: l)) x).toList =
      x.toList ++ r.map (List.cons a) := by
    induction r with
    | nil => exact fun x => (List.append_nil _).symm
    | cons b r ih =>
      intro x
      refine (ih _).trans ?_
      rw [Array.toList_push, List.append_assoc]
      rfl
  have key (A : Array (List α)) : (A.foldl (fun r l => r.push (a :: l)) A).toList =
      A.toList ++ A.toList.map (List.cons a) := by
    rw [← Array.foldl_toList]
    exact h _ _
  exact key _

theorem extZ : type_of% @IsDenseInducing.extend_Z_bilin := by
  intro α β γ δ G _ _ _ _ _ _ _ _ _ _ _ _ e de f df φ hφ _ _ _
  refine IsDenseInducing.continuous_extend_of_cauchy _ ?_
  rintro ⟨x₀, y₀⟩
  let F := comap e (𝓝 x₀)
  let H := comap f (𝓝 y₀)
  have : NeBot F := de.comap_nhds_neBot _
  have : NeBot H := df.comap_nhds_neBot _
  have e0 : comap (Prod.map e f) (𝓝 (x₀, y₀)) = F ×ˢ H := by
    rw [nhds_prod_eq, prod_comap_comap_eq]; rfl
  have hA : Tendsto (fun p : β × β => p.2 - p.1) (F ×ˢ F) (𝓝 0) := by
    have := tendsto_sub_comap_self de x₀
    rwa [nhds_prod_eq, ← prod_comap_comap_eq] at this
  have hB : Tendsto (fun p : δ × δ => p.2 - p.1) (H ×ˢ H) (𝓝 0) := by
    have := tendsto_sub_comap_self df y₀
    rwa [nhds_prod_eq, ← prod_comap_comap_eq] at this
  have h0 (p : β × δ) (hp : φ p.1 p.2 = 0) : Tendsto (fun p : β × δ => φ p.1 p.2) (𝓝 p) (𝓝 0) :=
    hp ▸ hφ.tendsto p
  rw [e0]
  refine cauchy_map_iff.2 ⟨inferInstance, ?_⟩
  rw [uniformity_eq_comap_nhds_zero G, tendsto_comap_iff]
  intro W hW
  obtain ⟨V, hV, h4⟩ := exists_nhds_zero_quarter hW
  obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 (((h0 (0, 0) (map_zero _)).comp
    ((nhds_prod_eq (x := (0 : β)) (y := (0 : δ))).symm ▸ hA.prodMap hB)) hV)
  obtain ⟨U₁, hU₁, k₁⟩ := mem_prod_same_iff.1 hS
  obtain ⟨V₁, hV₁, k₂⟩ := mem_prod_same_iff.1 hT
  obtain ⟨x₁, hx₁⟩ := nonempty_of_mem hU₁
  obtain ⟨y₁, hy₁⟩ := nonempty_of_mem hV₁
  obtain ⟨U₂, hU₂, k₃⟩ := mem_prod_same_iff.1 (((h0 (0, y₁) (by simp)).comp
    (hA.prodMk_nhds tendsto_const_nhds)) hV)
  obtain ⟨V₂, hV₂, k₄⟩ := mem_prod_same_iff.1 (((h0 (x₁, 0) (map_zero _)).comp
    ((tendsto_const_nhds (x := x₁)).prodMk_nhds hB)) hV)
  have hQ := prod_mem_prod (inter_mem hU₁ hU₂) (inter_mem hV₁ hV₂)
  refine mem_map.2 (mem_of_superset (prod_mem_prod hQ hQ) ?_)
  rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩
  have := h4 (@k₃ (x, x') ⟨hx.2, hx'.2⟩)
    (@hST ((x, x'), (y₁, y')) ⟨k₁ ⟨hx.1, hx'.1⟩, k₂ ⟨hy₁, hy'.1⟩⟩)
    (@k₄ (y, y') ⟨hy.2, hy'.2⟩) (@hST ((x₁, x), (y, y')) ⟨k₁ ⟨hx₁, hx.1⟩, k₂ ⟨hy.1, hy'.1⟩⟩)
  have e1 : φ (x' - x) y₁ + φ (x' - x) (y' - y₁) + φ x₁ (y' - y) + φ (x - x₁) (y' - y) =
      φ x' y' - φ x y := by
    simp only [map_sub, AddMonoidHom.sub_apply]
    abel
  change φ x' y' - φ x y ∈ W
  rwa [← e1]
end
end

section
section
open Complex Metric Set Filter MeasureTheory Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Differentiate a Cauchy integral in its pole. -/
theorem poleD {g : ℂ → E} {c w : ℂ} {R : ℝ} (hg : ContinuousOn g (sphere c R)) (hw : w ∈ ball c R)
    (n : ℕ) : HasDerivAt (fun w => ∮ z in C(c, R), ((z - w)⁻¹) ^ n • g z)
      ((n : ℂ) • ∮ z in C(c, R), ((z - w)⁻¹) ^ (n + 1) • g z) w := by
  have hR : 0 < R := dist_nonneg.trans_lt hw
  let ζ := circleMap c R
  have hζc : Continuous ζ := continuous_circleMap c R
  have hζ' : Continuous (deriv ζ) := by
    have : deriv ζ = fun θ => circleMap 0 R θ * I := funext (deriv_circleMap c R)
    rw [this]; exact (continuous_circleMap 0 R).mul_const I
  have hm (θ) : ζ θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
  have hgc : Continuous (g ∘ ζ) := hg.comp_continuous hζc hm
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hg
  let δ := (R - dist w c) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hw)
  have hd (v) (hv : v ∈ ball w δ) (θ) : δ ≤ ‖ζ θ - v‖ := by
    have h1 := dist_triangle4 (ζ θ) v w c
    have h2 : dist (ζ θ) c = R := hm θ
    have h3 : dist v w < δ := hv
    rw [← dist_eq_norm]
    have h4 : R - dist w c = δ + δ := (add_halves _).symm
    linarith
  have h0 (v) (hv : v ∈ ball w δ) (θ) : ζ θ - v ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hd v hv θ))
  let F (k : ℕ) (v : ℂ) (θ : ℝ) : E := deriv ζ θ • ((ζ θ - v)⁻¹) ^ k • g (ζ θ)
  have hF (k) (v) (hv : v ∈ ball w δ) : Continuous (F k v) :=
    hζ'.smul ((((hζc.sub continuous_const).inv₀ (h0 v hv)).pow k).smul hgc)
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F n) (F' := fun v θ => (n : ℂ) • F (n + 1) v θ) (a := 0) (b := 2 * Real.pi)
    (bound := fun _ => n * (R * ((δ⁻¹) ^ (n + 1) * M))) (ball_mem_nhds w hδ)
    (Filter.eventually_of_mem (ball_mem_nhds w hδ) fun v hv => (hF n v hv).aestronglyMeasurable)
    ((hF n w (mem_ball_self hδ)).intervalIntegrable _ _)
    ((hF (n + 1) w (mem_ball_self hδ)).const_smul (n : ℂ)).aestronglyMeasurable
    (.of_forall fun θ _ v hv => ?_) intervalIntegrable_const (.of_forall fun θ _ v hv => ?_)).2
  · rwa [intervalIntegral.integral_smul] at key
  · have h2 : ‖deriv ζ θ‖ = R := by simp [ζ, deriv_circleMap, abs_of_pos hR]
    rw [norm_smul, norm_smul, norm_smul, h2, norm_pow, norm_inv, norm_natCast]
    gcongr
    · exact hd v hv θ
    · exact hM _ (hm θ)
  · have h3 := (((hasDerivAt_id v).const_sub (ζ θ)).inv (h0 v hv θ)).pow n
    refine ((h3.smul_const (g (ζ θ))).const_smul (deriv ζ θ)).congr_deriv ?_
    simp only [F, smul_smul, id]
    congr 1
    rcases n with - | n
    · simp
    · simp only [Nat.add_sub_cancel, Pi.inv_apply, div_eq_mul_inv, neg_neg, one_mul, ← inv_pow]
      ring

theorem cinv2 : type_of% @circleIntegral.integral_sub_inv_of_mem_ball := by
  intro c w R hw
  have hR : 0 < R := dist_nonneg.trans_lt hw
  have h (v) (hv : v ∈ ball c R) : HasDerivAt (fun w => ∮ z in C(c, R), ((z - w)⁻¹) ^ 1 •
      (1 : ℂ)) 0 v := by
    refine (poleD continuousOn_const hv 1).congr_deriv ?_
    rw [circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => -(z - v)⁻¹) hR.le,
        smul_zero]
    intro z hz
    refine (((hasDerivAt_id z).sub_const v).inv (sub_ne_zero.2 (ne_of_mem_of_not_mem hz
      fun h => (mem_ball.1 hv).ne h))).neg.hasDerivWithinAt.congr_deriv ?_
    simp only [id, smul_eq_mul, mul_one, inv_pow, neg_div, neg_neg, one_div]
  have h1 := (convex_ball c R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (h v hv).hasDerivWithinAt) (fun _ _ => norm_zero.le) (mem_ball_self hR) hw
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  simp only [pow_one, smul_eq_mul, mul_one] at h1
  exact h1.trans (circleIntegral.integral_sub_center_inv c hR.ne')

/-- The derivative of a complex differentiable function is again one, by Cauchy's formula for a
primitive. -/
theorem derivD : type_of% @DifferentiableOn.deriv := by
  intro E _ _ _ s f hf hs z hz
  obtain ⟨r, hr, hrs⟩ := nhds_basis_ball.mem_iff.1 (hs.mem_nhds hz)
  have hf := hf.mono hrs
  obtain ⟨g, hg⟩ := hf.isExactOn_ball
  have hsub : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (half_lt_self hr)
  have hgc : ContinuousOn g (closedBall z (r / 2)) :=
    fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt
  have hB : ball z (r / 2) ∈ 𝓝 z := ball_mem_nhds z (half_pos hr)
  let J (n : ℕ) (w : ℂ) : E := ∮ x in C(z, r / 2), ((x - w)⁻¹) ^ n • g x
  have hJ (n) (w) (hw : w ∈ ball z (r / 2)) : HasDerivAt (J n) ((n : ℂ) • J (n + 1) w) w :=
    poleD (hgc.mono sphere_subset_closedBall) hw n
  have h1 (w) (hw : w ∈ ball z (r / 2)) : J 1 w = (2 * Real.pi * I) • g w := by
    simp only [J, pow_one]
    exact cauchyA hgc (fun x hx => hg x (hsub (ball_subset_closedBall hx)))
      (hf.continuousOn.mono (ball_subset_closedBall.trans hsub)) hw
  have h2 (w) (hw : w ∈ ball z (r / 2)) : (2 * Real.pi * I) • f w = ((1 : ℕ) : ℂ) • J 2 w :=
    (((hg w (hsub (ball_subset_closedBall hw))).const_smul _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) h1)).unique (hJ 1 w hw)
  have h3 (w) (hw : w ∈ ball z (r / 2)) :
      (2 * Real.pi * I) • deriv f w = ((1 : ℕ) : ℂ) • ((2 : ℕ) : ℂ) • J 3 w :=
    ((((hf w (hsub (ball_subset_closedBall hw))).differentiableAt
      (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hw)))).hasDerivAt.const_smul _
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
        fun v hv => (h2 v hv).symm)).unique ((hJ 2 w hw).const_smul _)
  have h4 := (((hJ 3 z (mem_ball_self (half_pos hr))).differentiableAt.const_smul
    ((2 : ℕ) : ℂ)).const_smul ((1 : ℕ) : ℂ)).const_smul (2 * Real.pi * I : ℂ)⁻¹
  refine (h4.congr_of_eventuallyEq
      (Filter.eventually_of_mem hB fun w hw => ?_)).differentiableWithinAt
  exact (inv_smul_smul₀ two_pi_I_ne_zero _).symm.trans (congrArg _ (h3 w hw))

/-- Riemann's removable singularity theorem: Cauchy's formula for `(z - c) • f z` gives the one for
`f` away from `c`, and then everywhere by continuity. -/
theorem remov : type_of% @Complex.differentiableOn_compl_singleton_and_continuousAt_iff := by
  intro E _ _ _ f s c hs
  refine ⟨fun ⟨hd, hc⟩ => ?_, fun h => ⟨h.mono sdiff_subset, (h c
      (mem_of_mem_nhds hs)).differentiableAt hs
    |>.continuousAt⟩⟩
  have hd (z) (hz : z ∈ s) (hzc : z ≠ c) : DifferentiableWithinAt ℂ f s z := by
    refine (hd z ⟨hz, hzc⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin s (isOpen_ne.mem_nhds hzc)
  suffices H : DifferentiableAt ℂ f c by
    intro z hz
    rcases eq_or_ne z c with rfl | hzc
    · exact H.differentiableWithinAt
    · exact hd z hz hzc
  let h (z : ℂ) : E := (z - c) • f z
  have h0 : HasDerivAt h (f c) c := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [slope, h, inv_smul_smul₀ (sub_ne_zero.2 hz)]
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  have hh : DifferentiableOn ℂ h (closedBall c r) := by
    intro z hz
    rcases eq_or_ne z c with rfl | hzc
    · exact h0.differentiableAt.differentiableWithinAt
    · exact ((differentiableAt_id.sub_const c).differentiableWithinAt.smul (hd z
          (hrs hz) hzc)).mono hrs
  have hh : DiffContOnCl ℂ h (ball c r) := hh.diffContOnCl_ball le_rfl
  have hne {z v : ℂ} (hz : z ∈ sphere c r) (hv : v ∈ ball c r) : z - v ≠ 0 :=
    sub_ne_zero.2 fun h => (mem_ball.1 hv).ne (h ▸ mem_sphere.1 hz)
  have hcc := mem_ball_self (x := c) hr
  have hfc : ContinuousOn f (sphere c r) := fun z hz =>
    ((hd z (hrs (sphere_subset_closedBall hz)) (sub_ne_zero.1 (hne hz hcc))).mono
      (sphere_subset_closedBall.trans hrs)).continuousWithinAt
  let F (w : ℂ) : E := (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c, r), ((z - w)⁻¹) ^ 1 • f z
  have hF : DifferentiableAt ℂ F c := (poleD hfc hcc 1).differentiableAt.const_smul _
  have h3 : F =ᶠ[𝓝[≠] c] f := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds c hr)] with w hw hw'
    have hi {v} (hv : v ∈ ball c r) : CircleIntegrable (fun z => (z - v)⁻¹ • h z) c r :=
      (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => hne hz hv).smul
        (hh.continuousOn_ball.mono sphere_subset_closedBall)).circleIntegrable hr.le
    have h4 := congrArg₂ (· - ·) (hh.circleIntegral_sub_inv_smul hw')
      (hh.circleIntegral_sub_inv_smul hcc)
    rw [← circleIntegral.integral_sub (hi hw') (hi hcc)] at h4
    have h5 : (∮ z in C(c, r), ((z - w)⁻¹ • h z - (z - c)⁻¹ • h z)) =
        (w - c) • ∮ z in C(c, r), ((z - w)⁻¹) ^ 1 • f z := by
      rw [← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr hr.le fun z hz => ?_
      have h6 := hne hz hcc
      have h7 := hne hz hw'
      simp only [h, smul_smul, ← sub_smul, pow_one]
      congr 1
      field_simp
      ring
    rw [h5] at h4
    have h0 : h c = 0 := by simp [h]
    rw [h0, smul_zero, sub_zero, smul_comm _ (w - c) (f w), smul_right_inj (sub_ne_zero.2 hw)] at h4
    simp only [F]
    rw [h4, inv_smul_smul₀ two_pi_I_ne_zero]
  exact hF.congr_of_eventuallyEq
    ((hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).1 h3).symm
end
end

section
section
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The Newton-Leibniz formula on a half line, for a nonnegative derivative. -/
theorem antiI {g g' : ℝ → ℝ} {a l : ℝ} (h : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hp : ∀ x ∈ Ioi a, 0 ≤ g' x) (hl : Tendsto g atTop (𝓝 l)) :
    ∫⁻ x in Ioi a, .ofReal (g' x) = .ofReal (l - g a) := by
  have h1 := (aecover_Iic (μ := volume.restrict (Ioi a)) (tendsto_id (α := ℝ))
    ).lintegral_tendsto_of_countably_generated
      (hc.measurable.ennreal_ofReal.aemeasurable (μ := volume.restrict (Ioi a)))
  refine tendsto_nhds_unique (h1.congr' ?_) ((ENNReal.continuous_ofReal.tendsto _).comp
    (hl.sub_const (g a)))
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [id, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hp x hx.1),
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => h x) (hc.intervalIntegrable _ _)]
  rfl

theorem expI (r : ℝ) : ∫⁻ s in Ioi r, .ofReal (Real.exp (-s)) = .ofReal (Real.exp (-r)) := by
  have := antiI (a := r) (l := 0) (g := fun s => -Real.exp (-s)) (g' := fun s => Real.exp (-s))
    (fun x => (hasDerivAt_neg x).exp.neg.congr_deriv (by simp)) (by fun_prop) (fun _ _ =>
        (Real.exp_pos _).le)
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
  simpa using this

theorem gamI (k : ℕ) : ∫⁻ s in Ioi (0 : ℝ), .ofReal (Real.exp (-s) * s ^ k) = k.factorial := by
  have : ∃ g : ℝ → ℝ, (∀ x, HasDerivAt g (Real.exp (-x) * x ^ k) x) ∧ Tendsto g atTop (𝓝 0) ∧
      g 0 = -k.factorial := by
    induction k with
    | zero => exact ⟨fun s => -Real.exp (-s), fun x => (hasDerivAt_neg x).exp.neg.congr_deriv (by
          simp),
        by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg, by simp⟩
    | succ k ih =>
      obtain ⟨g, h1, h2, h3⟩ := ih
      refine ⟨fun x => (k + 1) * g x - x ^ (k + 1) * Real.exp (-x), fun x => ?_, ?_, ?_⟩
      · refine (((h1 x).const_mul _).sub ((hasDerivAt_pow (k + 1) x).mul
          (hasDerivAt_neg x).exp)).congr_deriv ?_
        push_cast [Nat.add_sub_cancel]; ring
      · simpa using (h2.const_mul _).sub (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1))
      · simp [h3, Nat.factorial_succ]
  obtain ⟨g, h1, h2, h3⟩ := this
  rw [antiI h1 (by fun_prop) (fun x hx => mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (le_of_lt hx) k)) h2, h3,
    zero_sub, neg_neg, ENNReal.ofReal_natCast]

theorem scaleI {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ t, f t = .ofReal |a| * ∫⁻ t, f (a * t) := by
  have := lintegral_map (μ := volume) hf (measurable_const_mul a)
  rw [← this, Real.map_volume_mul_left ha, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ ha, abs_one, ENNReal.ofReal_one,
    one_mul]

/-- The square of the Gaussian integral, by the substitution `y = x * t`. -/
theorem gauI : (∫⁻ x : ℝ, .ofReal (Real.exp (-x ^ 2))) ^ 2 = .ofReal Real.pi := by
  let f (x : ℝ) : ℝ≥0∞ := .ofReal (Real.exp (-x ^ 2))
  have hf : Measurable f := by fun_prop
  let J := ∫⁻ x in Ioi 0, f x
  have hJ : ∫⁻ x, f x = 2 * J := by
    have h (x : ℝ) : (Iio 0).indicator f x = (Ioi 0).indicator f (-1 * x) := by
      simp only [indicator, mem_Iio, mem_Ioi, neg_one_mul, neg_pos, f, neg_sq]
    have h1 := scaleI (hf.indicator (measurableSet_Ioi (a := (0 : ℝ)))) (neg_ne_zero.2 one_ne_zero)
    simp only [← h, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h1
    rw [lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Iio] at h1
    rw [← lintegral_add_compl f (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi,
      ← setLIntegral_congr Iio_ae_eq_Iic, ← h1, two_mul]
  have hm (t : ℝ) : ∫⁻ x in Ioi 0, .ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2)) =
      .ofReal (2⁻¹ * (1 + t ^ 2)⁻¹) := by
    have ht : 0 < 1 + t ^ 2 := by positivity
    have := antiI (a := 0) (l := 0) (g' := fun x => x * Real.exp (-(1 + t ^ 2) * x ^ 2))
      (g := fun x => -(2⁻¹ * (1 + t ^ 2)⁻¹) * Real.exp (-(1 + t ^ 2) * x ^ 2)) (fun x => ?_)
      (by fun_prop) (fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) ?_
    · simpa using this
    · refine (((hasDerivAt_pow 2 x).const_mul _).exp.const_mul _).congr_deriv ?_
      field_simp
      simp
    · refine mul_zero (-(2⁻¹ * (1 + t ^ 2)⁻¹)) ▸ (Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (neg_lt_zero.2 ht))).const_mul _
  have key : J * ∫⁻ y, f y = .ofReal (Real.pi / 2) := by
    have h1 : J * ∫⁻ y, f y =
        ∫⁻ x in Ioi 0, ∫⁻ t, .ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2)) := by
      rw [← lintegral_mul_const _ hf]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [scaleI hf hx.ne', abs_of_pos hx, ← mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun t => ?_
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        mul_right_comm, ← Real.exp_add, mul_comm]
      ring_nf
    rw [h1, lintegral_lintegral_swap (by fun_prop), lintegral_congr hm,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
        (.of_forall fun t => by positivity), integral_const_mul, integral_univ_inv_one_add_sq,
      inv_mul_eq_div]
  change (∫⁻ x, f x) ^ 2 = _
  rw [sq]
  nth_rw 1 [hJ]
  rw [mul_assoc, key, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero]

theorem prodI (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f (x i) = (∫⁻ x, f x) ^ n := by
  induction n with
  | zero => simp [volume_pi]
  | succ n ih =>
    rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _).lintegral_comp
      (by fun_prop), Measure.volume_eq_prod]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_prod_mul (g := fun v : Fin n → ℝ => ∏ i, f (v i)) hf.aemeasurable
      (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).aemeasurable, ih,
          pow_succ']

/-- Integrate `exp (-‖v‖ ^ 2)` over the space and over the balls where it is larger. -/
theorem ballw : type_of% @InnerProductSpace.volume_ball_of_dim_even := by
  intro E _ _ _ _ _ _ k hk x r
  have V : volume (Metric.ball (0 : E) 1) = .ofReal (Real.pi ^ k / k.factorial) := by
    let G (v : E) (s : ℝ) : ℝ≥0∞ :=
      {p : E × ℝ | ‖p.1‖ ^ 2 < p.2}.indicator (fun p => .ofReal (Real.exp (-p.2))) (v, s)
    have hG : Measurable (Function.uncurry G) :=
      (Measurable.ennreal_ofReal (by fun_prop)).indicator (measurableSet_lt (by fun_prop)
        (by fun_prop))
    have g1 (v : E) : ∫⁻ s in Ioi (0 : ℝ), G v s = .ofReal (Real.exp (-‖v‖ ^ 2)) := by
      rw [← expI, ← inter_eq_left.2 (Ioi_subset_Ioi (sq_nonneg ‖v‖)),
        ← setLIntegral_indicator measurableSet_Ioi]
      rfl
    have g2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ v, G v s =
        .ofReal (Real.exp (-s) * s ^ k) * volume (Metric.ball (0 : E) 1) := fun s hs => by
      have hs : 0 < s := hs
      have : ∀ v, G v s = (Metric.ball (0 : E) √s).indicator (fun _ => .ofReal (Real.exp (-s))) v :=
          by
        classical
        intro v
        have : v ∈ Metric.ball (0 : E) √s ↔ ‖v‖ ^ 2 < s := by
          rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg v)]
        simp only [indicator_apply, this]; rfl
      simp_rw [this]
      rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet,
        Measure.addHaar_ball _ _ (Real.sqrt_nonneg s), hk, pow_mul, Real.sq_sqrt hs.le, ← mul_assoc,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    have g3 : ∫⁻ v : E, .ofReal (Real.exp (-‖v‖ ^ 2)) = .ofReal (Real.pi ^ k) := by
      let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hk)
      rw [← b.measurePreserving_repr_symm.lintegral_comp (by fun_prop),
        ← (PiLp.volume_preserving_toLp _).lintegral_comp (by fun_prop),
        ENNReal.ofReal_pow Real.pi_nonneg, ← gauI, ← pow_mul, ← prodI _ (by fun_prop)]
      refine lintegral_congr fun v => ?_
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib,
        Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      simp only [Real.norm_eq_abs, sq_abs]
    have key : ENNReal.ofReal (Real.pi ^ k) = k.factorial * volume (Metric.ball (0 : E) 1) := by
      simp_rw [← g3, ← g1]
      rw [lintegral_lintegral_swap hG.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi g2,
        lintegral_mul_const _ (by fun_prop), gamI]
    rw [ENNReal.ofReal_div_of_pos (by positivity), key, ENNReal.ofReal_natCast, mul_comm,
      ENNReal.mul_div_cancel_right (by simp [Nat.factorial_ne_zero]) (by simp)]
  obtain hr | hr := le_total r 0
  · rw [Metric.ball_eq_empty.mpr hr, measure_empty, ENNReal.ofReal_of_nonpos hr,
      zero_pow Module.finrank_pos.ne', zero_mul]
  · rw [Measure.addHaar_ball _ _ hr, V, ENNReal.ofReal_pow hr]
end
end

section
section
open Uniformity Filter Finset

/-- Frink's estimate: `d` is at most twice the length of any chain. -/
theorem chain {X : Type*} {d : X → X → ℝ} (h0 : ∀ x, d x x = 0) (hp : ∀ x y, 0 ≤ d x y)
    (hd : ∀ {a b c e r}, d a b ≤ r → d b c ≤ r → d c e ≤ r → d a e ≤ 2 * r) (n : ℕ) :
    ∀ c : ℕ → X, d (c 0) (c n) ≤ 2 * ∑ i ∈ range n, d (c i) (c (i + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c
    obtain _ | n := n
    · simp [h0]
    let S (m : ℕ) := ∑ i ∈ range m, d (c i) (c (i + 1))
    have hS (m : ℕ) : 0 ≤ S m := sum_nonneg fun _ _ => hp _ _
    let P (m : ℕ) := 2 * S m ≤ S (n + 1)
    classical
    let m := Nat.findGreatest P n
    have hm : m ≤ n := Nat.findGreatest_le n
    have h1 : 2 * S m ≤ S (n + 1) :=
      Nat.findGreatest_spec (P := P) (Nat.zero_le n) (by simpa [P, S] using hS (n + 1))
    refine hd ((ih m (Nat.lt_succ_of_le hm) c).trans h1)
      (single_le_sum (f := fun i => d (c i) (c (i + 1))) (fun _ _ => hp _ _)
        (mem_range.2 (Nat.lt_succ_of_le hm))) ?_
    obtain hmn | hmn := hm.eq_or_lt
    · rw [hmn, h0]; exact hS _
    have h2 : S (n + 1) < 2 * S (m + 1) :=
      not_le.1 (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) hmn)
    have h3 := ih (n - m) (by lia) fun i => c (m + 1 + i)
    have h4 : S (n + 1) = S (m + 1) + ∑ i ∈ range (n - m), d (c (m + 1 + i)) (c (m + 1 + i + 1)) :=
        by
      rw [← sum_range_add, show m + 1 + (n - m) = n + 1 by lia]
    rw [show m + 1 + (n - m) = n + 1 by lia] at h3
    refine h3.trans ?_
    change 2 * ∑ i ∈ range (n - m), d (c (m + 1 + i)) (c (m + 1 + i + 1)) ≤ S (n + 1)
    linarith

/-- The distance is the supremum of the differences `|f x - f y|` over all functions `f` for which
they are at most `d x y`. -/
theorem mtz : type_of% @UniformSpace.metrizable_uniformity := by
  intro X _ _
  classical
  obtain ⟨U, hs, hc, hB⟩ : ∃ U : ℕ → Set (X × X), (∀ n x y, (x, y) ∈ U n → (y, x) ∈ U n) ∧
      (∀ n a b c e, (a, b) ∈ U (n + 1) → (b, c) ∈ U (n + 1) → (c, e) ∈ U (n + 1) → (a, e) ∈ U n) ∧
      (𝓤 X).HasAntitoneBasis U := by
    obtain ⟨V, hB, hV⟩ := UniformSpace.has_seq_basis X
    obtain ⟨φ, -, hφ, hφB⟩ := hB.subbasis_with_rel fun m => hB.tendsto_smallSets.eventually
      (eventually_uniformity_iterate_comp_subset (hB.mem m) 2)
    exact ⟨V ∘ φ, fun n x y => (hV _).symm x y, fun n a b c e h₁ h₂ h₃ =>
      hφ (Nat.lt_succ_self n) ⟨b, h₁, c, h₂, h₃⟩, hφB⟩
  let d (x y : X) : ℝ := if h : ∃ n, (x, y) ∉ U n then 2⁻¹ ^ Nat.find h else 0
  have hp (x y) : 0 ≤ d x y := by unfold d; split <;> positivity
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  have h2' : (2⁻¹ : ℝ) < 1 := by norm_num
  have hU {x y : X} {n : ℕ} : 2⁻¹ ^ n ≤ d x y ↔ (x, y) ∉ U n := by
    unfold d
    split_ifs with h
    · rw [(pow_right_strictAnti₀ h2 h2').le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn => hm (hB.antitone hmn hn), fun h => ⟨n, le_rfl, h⟩⟩
    · exact iff_of_false (pow_pos h2 n).not_ge (h ⟨n, ·⟩)
  have h0 (x) : d x x = 0 := dite_eq_right fun ⟨n, h⟩ => h (refl_mem_uniformity (hB.mem n))
  have hsy (x y) : d x y = d y x := by
    have h (n : ℕ) : (x, y) ∉ U n ↔ (y, x) ∉ U n := not_congr ⟨hs n x y, hs n y x⟩
    simp only [d, h]
  have hd {a b c e : X} {r : ℝ} (h₁ : d a b ≤ r) (h₂ : d b c ≤ r) (h₃ : d c e ≤ r) :
      d a e ≤ 2 * r := by
    by_cases H : ∃ n, (a, e) ∉ U n
    · by_contra! h
      have hr : r < 2⁻¹ ^ (Nat.find H + 1) := by
        rw [show d a e = _ from dite_eq_left H] at h
        rw [pow_succ]; linarith
      have w {x y} (h : d x y ≤ r) : (x, y) ∈ U (Nat.find H + 1) :=
        not_not.1 fun k => ((hU.2 k).trans h).not_gt hr
      exact Nat.find_spec H (hc _ _ _ _ _ (w h₁) (w h₂) (w h₃))
    · rw [show d a e = 0 from dite_eq_right H]
      linarith [hp a b]
  let T := {f : X → ℝ // ∀ x y, |f x - f y| ≤ d x y}
  have : Nonempty T := ⟨⟨0, fun x y => by simpa using hp x y⟩⟩
  have hb (x y : X) : BddAbove (Set.range fun f : T => |f.1 x - f.1 y|) :=
    ⟨d x y, Set.forall_mem_range.2 fun f => f.2 x y⟩
  let I : PseudoMetricSpace X :=
    { dist := fun x y => ⨆ f : T, |f.1 x - f.1 y|
      dist_self := fun x => by simp
      dist_comm := fun x y => by simp only [abs_sub_comm]
      dist_triangle := fun x y z => ciSup_le fun f => (abs_sub_le _ (f.1 y) _).trans
        (add_le_add (le_ciSup (hb x y) f) (le_ciSup (hb y z) f)) }
  have hle (x y : X) : dist x y ≤ d x y := ciSup_le fun f => f.2 x y
  have hge (x y : X) : d x y ≤ 2 * dist x y := by
    let C (z : X) := {p : ℕ × (ℕ → X) // p.2 0 = x ∧ p.2 p.1 = z}
    let s {z} (p : C z) : ℝ := ∑ i ∈ range p.1.1, d (p.1.2 i) (p.1.2 (i + 1))
    have sp {z} (p : C z) : 0 ≤ s p := sum_nonneg fun _ _ => hp _ _
    have sb (z) : BddBelow (Set.range (s (z := z))) := ⟨0, Set.forall_mem_range.2 sp⟩
    have hn (z) : Nonempty (C z) := ⟨⟨(1, fun i => if i = 0 then x else z), by simp⟩⟩
    let f (z : X) : ℝ := ⨅ p : C z, s p
    have hf (a b) : f b ≤ f a + d a b := by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun p => sub_le_iff_le_add.2 ?_
      let q : C b := ⟨(p.1.1 + 1, fun i => if i ≤ p.1.1 then p.1.2 i else b), by simp [p.2.1]⟩
      refine (ciInf_le (sb b) q).trans (le_of_eq ?_)
      change ∑ i ∈ range (p.1.1 + 1), _ = _
      rw [sum_range_succ]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.1 hi
        simp only [q, hi.le, Nat.succ_le_of_lt hi, ite_true]
      · simp [q, p.2.2]
    have hx : f x ≤ 0 := (ciInf_le (sb x) ⟨(0, fun _ => x), rfl, rfl⟩).trans (by simp [s])
    have hy : d x y / 2 ≤ f y := le_ciInf fun p => by
      have := chain h0 hp hd p.1.1 p.1.2
      rw [p.2.1, p.2.2] at this
      exact (div_le_iff₀' two_pos).2 this
    have := le_ciSup (hb x y) ⟨f, fun a b => abs_le.2
      ⟨by linarith [hf a b], by linarith [hf b a, hsy a b]⟩⟩
    change |f x - f y| ≤ dist x y at this
    linarith [neg_le_abs (f x - f y)]
  refine ⟨I, UniformSpace.ext <| (Metric.uniformity_basis_dist_pow h2 h2').ext hB.toHasBasis ?_ ?_⟩
  · exact fun n _ => ⟨n, trivial, fun x hx =>
      (hle _ _).trans_lt (not_le.1 fun h => hU.1 h hx)⟩
  · refine fun n _ => ⟨n + 1, trivial, fun x hx => not_not.1 fun h => ?_⟩
    have h1 := hU.2 h
    have h3 : dist x.1 x.2 < 2⁻¹ ^ (n + 1) := hx
    rw [pow_succ] at h3
    linarith [hge x.1 x.2]
end
end

section
/-- The trace does not vanish, because embeddings are linearly independent. -/
theorem trND : type_of% @traceForm_nondegenerate := by
  intro K L _ _ _ _ _
  obtain ⟨a, ha⟩ : ∃ a, Algebra.trace K L a ≠ 0 := by
    by_contra! h
    let E := AlgebraicClosure K
    have li := (linearIndependent_monoidHom L E).comp (fun σ : L →ₐ[K] E => (σ : L →* E))
      fun _ _ h => AlgHom.ext (DFunLike.congr_fun h :)
    have := Fintype.linearIndependent_iff.1 li (fun _ => 1) (funext fun x => by
      have := trace_eq_sum_embeddings (K := K) (L := L) E (x := x)
      rw [h, map_zero] at this
      simpa using this.symm) IsAlgClosed.lift
    exact one_ne_zero this
  have h (x : L) (hx : ∀ y, Algebra.traceForm K L x y = 0) : x = 0 := by
    by_contra h0
    have := hx (x⁻¹ * a)
    rw [Algebra.traceForm_apply, mul_inv_cancel_left₀ h0] at this
    exact ha this
  exact ⟨h, fun x hx => h x fun y => by
    rw [Algebra.traceForm_apply, mul_comm]; exact hx y⟩
end

section
section
open MeasureTheory
theorem mulBdd : type_of% @MeasureTheory.Integrable.mul_bdd := by
  intro α _ μ 𝕜 _ f g c hf hg hc
  refine (hf.norm.mul_const c).mono' (hf.aestronglyMeasurable.mul hg) (hc.mono fun x hx => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
end
section
open Nat
theorem legendre : type_of% @sub_one_mul_padicValNat_factorial := by
  intro p hp n
  have h2 := hp.out.two_le
  suffices h : (p - 1) * padicValNat p n ! + (p.digits n).sum = n by exact Nat.eq_sub_of_add_eq h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul,
        Nat.digits_def' hp.out.one_lt hn, List.sum_cons]
      have h1 := ih _ (Nat.div_lt_self hn h2)
      have h3 := Nat.div_add_mod n p
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h2
      rw [show q + 2 - 1 = q + 1 from rfl] at h1 ⊢
      linarith
end
section
theorem crtDed : type_of% @IsDedekindDomain.exists_forall_sub_mem_ideal := by
  classical
  intro R _ _ ι s P e hp hc x
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨y, hy⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      fun i => x ⟨i, Finset.mem_insert_of_mem i.2⟩
    have hm := fun i hi => (Ideal.isPrime_of_prime (hp i hi)).isMaximal (hp i hi).ne_zero
    have h : IsCoprime (P a ^ e a) (∏ i ∈ s, P i ^ e i) := IsCoprime.prod_right fun i hi =>
      (Ideal.isCoprime_iff_sup_eq.2 <| (hm a (Finset.mem_insert_self _ _)).coprime_of_ne
        (hm i (Finset.mem_insert_of_mem hi)) (hc a (Finset.mem_insert_self _ _) i
          (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi))).pow
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.1 h
    refine ⟨y + v * (x ⟨a, Finset.mem_insert_self _ _⟩ - y), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | h
    · have h := Ideal.mul_mem_right (y - x ⟨i, hi⟩) _ hu
      convert h using 1
      linear_combination (y - x ⟨i, hi⟩) * -huv
    · rw [add_sub_right_comm]
      exact Ideal.add_mem _ (hy i h) (Ideal.mul_mem_right _ _
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h) hv))
end
end

section
section
open MeasureTheory Filter Topology
theorem invOne : type_of% @integrable_inv_one_add_sq := by
  have hc : Continuous fun x : ℝ => (1 + x ^ 2)⁻¹ :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun x => (by positivity : 0 < 1 + x ^ 2).ne'
  refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ => -(n : ℝ))
    (b := fun n : ℕ => (n : ℝ)) (l := atTop) Real.pi
    (fun n => (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n => ?_)
  have h : ∀ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := fun x =>
    Real.norm_of_nonneg (by positivity)
  simp only [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arctan' x)
    (hc.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two n, Real.neg_pi_div_two_lt_arctan (-n)]
end
end

section
section
open Asymptotics Filter Topology
theorem invO {𝕜 α : Type*} [NontriviallyNormedField 𝕜] {l : Filter α} {u v : α → 𝕜} {c : 𝕜}
    (hc : c ≠ 0) (h : (fun t => v t - u t * c) =o[l] u) : (fun t => u t - v t * c⁻¹) =o[l] v := by
  have h1 : u =O[l] fun t => c * u t := isBigO_self_const_mul hc u l
  have h2 : (fun t => c * u t) =O[l] v :=
    (h.trans_isBigO h1).right_isBigO_add.congr_right fun t => by ring
  refine ((h.trans_isBigO (h1.trans h2)).const_mul_left (-c⁻¹)).congr_left fun t => ?_
  field_simp
  ring

theorem invSD : type_of% @HasStrictDerivAt.of_local_left_inverse := by
  intro 𝕜 _ f g f' a hg hf h0 h
  have hp : Tendsto (fun p : 𝕜 × 𝕜 => (g p.1, g p.2)) (𝓝 (a, a)) (𝓝 (g a, g a)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact hg.tendsto.prodMap hg.tendsto
  have h1 := (hasStrictFDerivAt_iff_isLittleO.1 hf).comp_tendsto hp
  refine hasStrictFDerivAt_iff_isLittleO.2 (invO h0 (h1.congr' ?_ .rfl))
  filter_upwards [(nhds_prod_eq (x := a) (y := a)) ▸ h.prod_mk h] with p hp
  simp only [Function.comp, hp.1, hp.2]; rfl

theorem invD : type_of% @HasDerivAt.of_local_left_inverse := by
  intro 𝕜 _ f g f' a hg hf h0 h
  have h1 := (hasDerivAt_iff_isLittleO.1 hf).comp_tendsto hg.tendsto
  refine hasDerivAt_iff_isLittleO.2 (invO h0 (h1.congr' ?_ .rfl))
  filter_upwards [h] with y hy
  simp only [Function.comp, hy, h.self_of_nhds, smul_eq_mul]
end
end

section
section
open Polynomial
theorem splitOne.{u} (n : ℕ) : ∀ (A : Type u) [CommRing A] [Nontrivial A] (f : A[X]), f.Monic →
    f.natDegree = n → ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (φ : A →+* B)
      (r : Fin n → B), f.map φ = ∏ i, (X - C (r i)) := by
  induction n with
  | zero =>
    intro A _ _ f hf h
    exact ⟨A, _, ‹_›, .id A, Fin.elim0, by simp [hf.natDegree_eq_zero.1 h]⟩
  | succ n ih =>
    intro A _ _ f hf h
    have : Nontrivial (AdjoinRoot f) := Ideal.Quotient.nontrivial_iff.2 fun h1 => by
      rw [Ideal.span_singleton_eq_top, hf.isUnit_iff] at h1
      simp [h1] at h
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 (AdjoinRoot.isRoot_root f)
    have hm := hf.map (AdjoinRoot.of f)
    have h1 := (monic_X_sub_C (AdjoinRoot.root f)).of_mul_monic_left (hg ▸ hm)
    have h2 := congrArg natDegree hg
    rw [hf.natDegree_map, h, (monic_X_sub_C _).natDegree_mul h1, natDegree_X_sub_C, add_comm] at h2
    obtain ⟨B, i1, i2, φ, r, hr⟩ := ih _ g h1 (Nat.add_left_cancel h2).symm
    refine ⟨B, i1, i2, φ.comp (AdjoinRoot.of f), Fin.cons (φ (AdjoinRoot.root f)) r, ?_⟩
    rw [← Polynomial.map_map, hg, Polynomial.map_mul, hr, Fin.prod_univ_succ]
    simp

theorem splitAll.{u} {k : Type u} [Field k] (s : Finset (AlgebraicClosure.Monics k)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (φ : k →+* B)
      (r : AlgebraicClosure.Vars k → B), ∀ f ∈ s, f.1.map φ = ∏ i, (X - C (r ⟨f, i⟩)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, _, inferInstance, .id k, 0, by simp⟩
  | insert f s hf ih =>
    obtain ⟨B, _, _, φ, r, hr⟩ := ih
    obtain ⟨B', i1, i2, ψ, q, hq⟩ := splitOne _ B _ (f.2.map φ) (f.2.natDegree_map φ)
    refine ⟨B', i1, i2, ψ.comp φ, fun v => if h : v.1 = f then q (h ▸ v.2) else ψ (r v),
      fun g hg => ?_⟩
    by_cases h : g = f
    · subst h
      simpa [Polynomial.map_map] using hq
    · have := congrArg (Polynomial.map ψ) (hr g ((Finset.mem_insert.1 hg).resolve_left h))
      simpa [Polynomial.map_map, Polynomial.map_prod, h] using this

theorem spanC : type_of% @AlgebraicClosure.spanCoeffs_ne_top := by
  intro k _
  rw [Ideal.ne_top_iff_one, AlgebraicClosure.spanCoeffs, Ideal.span, ← Set.image_univ,
    Finsupp.mem_span_image_iff_linearCombination]
  rintro ⟨v, _, hv⟩
  classical
  obtain ⟨B, _, _, φ, r, hr⟩ := splitAll (v.support.image Prod.fst)
  replace hv := congrArg (MvPolynomial.eval₂Hom φ r) hv
  rw [map_one, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_zero] at hv
  · exact zero_ne_one hv
  intro j hj
  have h : ((AlgebraicClosure.subProdXSubC j.1).map (MvPolynomial.eval₂Hom φ r)) = 0 := by
    rw [AlgebraicClosure.subProdXSubC, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_prod,
      sub_eq_zero]
    refine .trans ?_ ((hr _ (Finset.mem_image_of_mem _ hj)).trans ?_)
    · congr 1; ext; simp [MvPolynomial.algebraMap_eq]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.map_sub, map_X, map_C]
      exact congrArg (fun z => X - C z) (MvPolynomial.eval₂_X φ r _).symm
  rw [smul_eq_mul, map_mul, ← coeff_map, h, coeff_zero, mul_zero]
end
end

section
theorem natAbsSum : type_of% @Int.natAbs_sum_le := by
  intro ι s f
  exact Finset.le_sum_of_subadditive Int.natAbs le_rfl Int.natAbs_add_le s f

theorem mulSelfInj : type_of% @mul_self_inj_of_nonneg := by
  intro α _ _ _ _ a b ha hb
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · have h1 : b ≤ 0 := neg_nonneg.1 (h ▸ ha)
    have h2 := le_antisymm h1 hb
    rw [h, h2, neg_zero]

theorem tbTwo : type_of% @Nat.testBit_two_pow_sub_one := by
  intro n
  induction n with
  | zero => intro i; rw [pow_zero, Nat.sub_self, Nat.zero_testBit]; rfl
  | succ n ih =>
    intro i
    have h : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos n)
      rw [pow_succ, mul_comm, hk]; rfl
    rw [h]
    cases i with
    | zero => rw [Nat.testBit_zero, Nat.mul_add_mod]; rfl
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_add_div two_pos, show 1 / 2 = 0 from rfl, add_zero, ih]
      exact decide_eq_decide.2 Nat.succ_lt_succ_iff.symm

theorem mapMul : type_of% @Submodule.map_mul := by
  intro R _ A _ _ M N A' _ _ f
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun m hm n hn => ?_))
    (Submodule.mul_le.2 ?_)
  · have h := Submodule.mul_mem_mul (Submodule.mem_map_of_mem (f := f.toLinearMap) hm)
      (Submodule.mem_map_of_mem (f := f.toLinearMap) hn)
    exact Submodule.mem_comap.2 ((map_mul f m n).symm ▸ h)
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    exact ⟨m * n, Submodule.mul_mem_mul hm hn, map_mul f m n⟩

theorem slopeAdj : type_of% @ConvexOn.slope_mono_adjacent := by
  intro 𝕜 _ _ _ s f hf x y z hx hz hxy hyz
  have h1 := sub_pos.2 hxy
  have h2 := sub_pos.2 hyz
  have h3 := add_pos h2 h1
  have h := hf.2 hx hz (div_pos h2 h3).le (div_pos h1 h3).le
    ((add_div _ _ _).symm.trans (div_self h3.ne'))
  have e : ((z - y) / (z - y + (y - x))) • x + ((y - x) / (z - y + (y - x))) • z = y := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff h3.ne']
    ring
  rw [e, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ h3] at h
  rw [div_le_div_iff₀ h1 h2]
  linear_combination h

theorem convSlope : type_of% @strictConvexOn_of_slope_strict_mono_adjacent := by
  intro 𝕜 _ _ _ s f hs hf
  refine LinearOrder.strictConvexOn_of_lt hs fun x hx z hz hxz a b ha hb hab => ?_
  have h0 := sub_pos.2 hxz
  have e1 : a • x + b • z - x = b * (z - x) := by
    rw [smul_eq_mul, smul_eq_mul]; linear_combination x * hab
  have e2 : z - (a • x + b • z) = a * (z - x) := by
    rw [smul_eq_mul, smul_eq_mul]; linear_combination -z * hab
  have h1 := mul_pos hb h0
  have h2 := mul_pos ha h0
  have h := hf hx hz (sub_pos.1 (e1 ▸ h1)) (sub_pos.1 (e2 ▸ h2))
  rw [e1, e2, div_lt_div_iff₀ h1 h2, ← mul_assoc, ← mul_assoc, mul_lt_mul_iff_left₀ h0] at h
  rw [smul_eq_mul _ (f x), smul_eq_mul _ (f z)]
  linear_combination h - f (a • x + b • z) * hab

theorem tmAssoc : type_of% @Algebra.TensorProduct.mul_assoc := by
  intro R A B _ _ _ _ _ _ _ _ _ x y z
  induction x with
  | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a b =>
    induction y with
    | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a' b' =>
      induction z with
      | add z z' h h' => simp only [map_add, h, h']
      | tmul a'' b'' => 
        rw [Algebra.TensorProduct.mul_apply, Algebra.TensorProduct.mul_apply,
          Algebra.TensorProduct.mul_apply, Algebra.TensorProduct.mul_apply, mul_assoc, mul_assoc]

theorem cleInj.{u_1, u_2, u_3, u_4} :
    type_of% @ContinuousLinearEquiv.equivLike._proof_1.{u_1, u_2, u_3, u_4} := by
  intro R₁ R₂ _ _ σ₁₂ σ₂₁ _ _ M₁ _ _ M₂ _ _ _ _ f g h _
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := LinearEquiv.toEquiv_injective (Equiv.coe_fn_injective h)
  rfl

theorem ahInj.{u_1, u_2, u_3} : type_of% @AlgHom.funLike._proof_1.{u_1, u_2, u_3} := by
  intro R A B _ _ _ _ _ f g h
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := DFunLike.coe_injective h
  rfl
theorem dmInj.{u_1, u_2, u_3, u_4} :
    type_of% @DistribMulActionHom.instFunLike._proof_1.{u_1, u_2, u_3, u_4} := by
  intro M _ N _ φ A _ _ B _ _ f g h
  obtain ⟨⟨f, _⟩, _⟩ := f
  obtain ⟨⟨g, _⟩, _⟩ := g
  obtain rfl : f = g := h
  rfl
theorem frInj : type_of% @FrameHom.instFunLike._proof_1 := by
  intro α β _ _ f g h
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := DFunLike.coe_injective h
  rfl
end

section
theorem kronMul : type_of% @Matrix.kroneckerMapBilinear_mul_mul := by
  intro R S α β γ l m n l' m' n' _ _ _ _ _ _ _ _ _ _ _ _ f h A B A' B'
  ext ⟨i, i'⟩ ⟨j, j'⟩
  refine Eq.trans (b := ∑ k, f (A i k * B k j) (∑ k', A' i' k' * B' k' j')) ?_ ?_
  · exact (congrArg (fun g => g (∑ k', A' i' k' * B' k' j')) (map_sum f _ _)).trans
      (LinearMap.sum_apply _ _ _)
  · refine .trans (Finset.sum_congr rfl fun k _ => ?_) (Fintype.sum_prod_type _).symm
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k' _ => h _ _ _ _)

theorem discrimLe : type_of% @discrim_le_zero := by
  intro K _ _ _ a b c h
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [discrim, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero]
    · have := h ((-c - 1) / b)
      rw [zero_mul, zero_add, mul_div_cancel₀ _ hb, sub_add_eq_add_sub, neg_add_cancel,
          zero_sub] at this
      exact absurd this (neg_lt_zero.2 one_pos).not_ge
  have h1 (t : K) : 4 * a * (a * ((t - b) / (2 * a) * ((t - b) / (2 * a))) +
      b * ((t - b) / (2 * a)) + c) = t * t - discrim a b c := by
    have hu := mul_div_cancel₀ (t - b) (mul_ne_zero two_ne_zero ha)
    generalize (t - b) / (2 * a) = u at hu ⊢
    rw [discrim]
    linear_combination (2 * a * u + b + t) * hu
  rcases ha.lt_or_gt with ha | ha
  · by_contra! hd
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_four ha.le)
      (h ((1 + discrim a b c - b) / (2 * a)))
    rw [h1] at this
    refine this.not_gt (sub_pos.2 ?_)
    exact (lt_one_add _).trans_le (le_mul_of_one_le_left (add_pos one_pos hd).le
        (le_add_of_nonneg_right hd.le))
  · have := mul_nonneg (mul_nonneg zero_le_four ha.le) (h ((0 - b) / (2 * a)))
    rwa [h1, zero_mul, zero_sub, neg_nonneg] at this

theorem basisNorm : type_of% @Module.Basis.norm_mul_le_const_mul_norm := by
  intro K L _ _ _ ι _ _ B i _ _
  have hn (x : L) : 0 ≤ B.norm x := (norm_nonneg _).trans (B.norm_repr_le_norm i)
  have hC : 0 ≤ ∑ j, ∑ k, B.norm (B j * B k) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _
  refine ⟨∑ j, ∑ k, B.norm (B j * B k) + 1, by positivity, fun x y => ?_⟩
  refine Finset.sup'_le _ _ fun l _ => ?_
  have e : B.repr (x * y) l = ∑ j, ∑ k, B.repr x j * B.repr y k * B.repr (B j * B k) l := by
    conv_lhs => rw [← B.sum_repr x, ← B.sum_repr y, Finset.sum_mul_sum]
    simp only [map_sum, Finsupp.finsetSum_apply, smul_mul_smul_comm, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  rw [e]
  refine (norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => (?_ :
    _ ≤ B.norm (B j * B k) * (B.norm x * B.norm y))).trans ?_
  · rw [norm_mul, norm_mul, mul_comm]
    exact mul_le_mul (B.norm_repr_le_norm _) (mul_le_mul (B.norm_repr_le_norm _)
      (B.norm_repr_le_norm _) (norm_nonneg _) (hn _)) (by positivity) (hn _)
  · simp only [← Finset.sum_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (hn _) (hn _))

theorem ofFnPmap : type_of% @List.ofFn_eq_pmap := by
  intro α n f
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_pmap, List.length_range])
    fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_pmap]
  congr 2
  exact (List.getElem_range _).symm

theorem icoSub : type_of% @Nat.Ico_image_const_sub_eq_Ico := by
  intro a b c hac
  ext x
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨Nat.add_sub_add_right c 1 y ▸ Nat.sub_le_sub_left h2 (c + 1), ?_⟩
    rw [Nat.succ_sub hac]
    exact Nat.lt_succ_of_le (Nat.sub_le_sub_left h1 c)
  · rintro ⟨h1, h2⟩
    rw [Nat.succ_sub hac, Nat.lt_succ_iff] at h2
    have h3 := h2.trans (Nat.sub_le c a)
    exact ⟨c - x, ⟨Nat.le_sub_of_add_le' (Nat.add_le_of_le_sub hac h2),
      Nat.sub_lt_left_of_lt_add h3 (Nat.sub_le_iff_le_add'.1 h1 |>.trans_eq (add_comm _ _))⟩,
      Nat.sub_sub_self h3⟩

theorem pairUnion : type_of% @Set.pairwise_union := by
  intro α r s t
  constructor
  · intro h
    exact ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right, fun a ha b hb hab =>
      ⟨h (.inl ha) (.inr hb) hab, h (.inr hb) (.inl ha) hab.symm⟩⟩
  · rintro ⟨h1, h2, h3⟩ a (ha | ha) b (hb | hb) hab
    · exact h1 ha hb hab
    · exact (h3 a ha b hb hab).1
    · exact (h3 b hb a ha hab.symm).2
    · exact h2 ha hb hab

theorem mulTmul : type_of% @LinearMap.map_mul_of_map_mul_tmul := by
  intro R S A B C _ _ _ _ _ _ _ _ _ _ _ f h x y
  induction x with
  | add x x' h h' => rw [add_mul, map_add, map_add, add_mul, h, h']
  | tmul a b =>
    induction y with
    | add y y' h h' => rw [mul_add, map_add, map_add, mul_add, h, h']
    | tmul a' b' => rw [Algebra.TensorProduct.tmul_mul_tmul, h]

theorem bagR : type_of% @List.Perm.bagInter_right := by
  intro α _ l₁ l₂ t h
  induction h generalizing t with
  | nil => exact .refl _
  | cons a _ ih =>
    by_cases h : a ∈ t
    · rw [List.cons_bagInter_of_mem _ h, List.cons_bagInter_of_mem _ h]
      exact (ih _).cons _
    · rw [List.cons_bagInter_of_not_mem _ h, List.cons_bagInter_of_not_mem _ h]
      exact ih _
  | swap a b l =>
    rcases eq_or_ne a b with rfl | hab
    · exact .refl _
    by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
    · rw [List.cons_bagInter_of_mem _ hb, List.cons_bagInter_of_mem _ ha,
        List.cons_bagInter_of_mem _ ((List.mem_erase_of_ne hab).2 ha),
        List.cons_bagInter_of_mem _ ((List.mem_erase_of_ne hab.symm).2 hb), List.erase_comm]
      exact .swap _ _ _
    · rw [List.cons_bagInter_of_not_mem _ hb, List.cons_bagInter_of_mem _ ha,
        List.cons_bagInter_of_mem _ ha, List.cons_bagInter_of_not_mem _ fun h => hb (
          List.mem_of_mem_erase h)]
    · rw [List.cons_bagInter_of_mem _ hb, List.cons_bagInter_of_not_mem _ ha,
        List.cons_bagInter_of_mem _ hb, List.cons_bagInter_of_not_mem _ fun h => ha (
          List.mem_of_mem_erase h)]
    · rw [List.cons_bagInter_of_not_mem _ hb, List.cons_bagInter_of_not_mem _ ha,
        List.cons_bagInter_of_not_mem _ ha, List.cons_bagInter_of_not_mem _ hb]
  | trans _ _ h h' => exact (h t).trans (h' t)

theorem erIdx : type_of% @List.getElem?_eraseIdx := by
  intro α l
  induction l with
  | nil => intro i j; cases i <;> simp
  | cons x l ih =>
    intro i j
    cases i with
    | zero => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        refine (ih (i := i) (j := j)).trans ?_
        by_cases h : j < i
        · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]; rfl
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h'))]; rfl
end

section
theorem iocCyc : type_of% @Set.Ioc_union_Ioc_union_Ioc_cycle := by
  intro α _ a b c
  ext x
  simp only [Set.mem_union, Set.mem_Ioc, min_lt_iff, le_max_iff]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨.inl h1, .inr (.inl h2)⟩
    · exact ⟨.inr (.inl h1), .inr (.inr h2)⟩
    · exact ⟨.inr (.inr h1), .inl h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge a x with ha | ha <;> rcases lt_or_ge b x with hb | hb <;>
      rcases lt_or_ge c x with hc | hc
    · exact absurd h2 (by simp [ha, hb, hc])
    · exact .inl (.inr ⟨hb, hc⟩)
    · exact .inl (.inl ⟨ha, hb⟩)
    · exact .inl (.inl ⟨ha, hb⟩)
    · exact .inr ⟨hc, ha⟩
    · exact .inl (.inr ⟨hb, hc⟩)
    · exact .inr ⟨hc, ha⟩
    · exact absurd h1 (by simp [ha, hb, hc])

theorem expLt : type_of% @Real.exp_bound_div_one_sub_of_interval' := by
  intro x h1 h2
  have h := Real.exp_bound' h1.le h2.le (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  push_cast at h
  have h3 := sub_pos.2 h2
  rw [lt_div_iff₀ h3]
  refine (mul_le_mul_of_nonneg_right h h3.le).trans_lt ?_
  linear_combination (1 / 2 : ℝ) * pow_pos h1 2 + (5 / 18 : ℝ) * pow_pos h1 3 +
    (2 / 9 : ℝ) * pow_pos h1 4

theorem sdInv : type_of% @hasStrictDerivAt_inv := by
  intro 𝕜 _ x hx
  suffices (fun p : 𝕜 × 𝕜 => (p.1 - p.2) * ((x ^ 2)⁻¹ - (p.1 * p.2)⁻¹)) =o[nhds (x, x)]
      fun p => (p.1 - p.2) * 1 by
    refine .of_isLittleO (this.congr' ?_ (.of_forall fun _ => mul_one _))
    refine Filter.Eventually.mono ((isOpen_ne.prod isOpen_ne).mem_nhds
      (show (x, x) ∈ {y : 𝕜 | y ≠ 0} ×ˢ {y : 𝕜 | y ≠ 0} from ⟨hx, hx⟩)) ?_
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have h : y⁻¹ - z⁻¹ = (z - y) * (y * z)⁻¹ := (inv_sub_inv hy hz).trans (div_eq_mul_inv _ _)
    change _ = y⁻¹ - z⁻¹ - (y - z) * -(x ^ 2)⁻¹
    rw [h]; ring
  refine (Asymptotics.isBigO_refl (fun p : 𝕜 × 𝕜 => p.1 - p.2) _).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff 𝕜).2 ?_)
  rw [← sub_self (x ^ 2)⁻¹, sq]
  exact tendsto_const_nhds.sub ((continuous_mul.tendsto (x, x)).inv₀ <| mul_ne_zero hx hx)

theorem compFD : type_of% @HasDerivAtFilter.comp_hasFDerivAtFilter := by
  intro 𝕜 _ E _ _ 𝕜' _ _ h₂ h₂' L' f f' L'' hh hf hL
  have e : (ContinuousLinearMap.toSpanSingleton 𝕜' h₂').restrictScalars 𝕜 ∘L f' = h₂' • f' :=
    ContinuousLinearMap.ext fun x => mul_comm _ _
  exact e ▸ (hh.restrictScalars 𝕜).comp hf hL

theorem fgKer : type_of% @Submodule.fg_of_fg_map_of_fg_inf_ker := by
  classical
  intro R M P _ _ _ _ _ f s h1 h2
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  have h (y) (hy : y ∈ t) : ∃ x ∈ s, f x = y := by
    have : y ∈ s.map f := ht ▸ Submodule.subset_span hy
    exact this
  choose! g hg hfg using h
  refine ⟨t.image g ∪ u, ?_⟩
  rw [Finset.coe_union, Submodule.span_union, Finset.coe_image, hu]
  refine le_antisymm (sup_le (Submodule.span_le.2 (Set.image_subset_iff.2 hg)) inf_le_left)
    fun x hx => ?_
  have h3 : (Submodule.span R (g '' t)).map f = s.map f := by
    rw [Submodule.map_span, ← Set.image_comp, ← ht]
    exact congrArg _ ((Set.image_congr hfg).trans (Set.image_id' _))
  have h4 : f x ∈ (Submodule.span R (g '' t)).map f := h3 ▸ Submodule.mem_map_of_mem hx
  obtain ⟨y, hy, hxy⟩ := h4
  have hs := (Submodule.span_le.2 (Set.image_subset_iff.2 hg)) hy
  exact Submodule.mem_sup.2 ⟨y, hy, x - y, ⟨s.sub_mem hx hs, LinearMap.sub_mem_ker_iff.2 hxy.symm⟩,
    add_sub_cancel _ _⟩
end

section
open Filter Topology Finset
/-- An element fixed by the group is the only root of its minimal polynomial. -/
theorem fixMem : type_of% @IsGalois.mem_range_algebraMap_iff_fixed := by
  intro F _ E _ _ _ _ x
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ f
    exact f.commutes y
  have hx := Algebra.IsIntegral.isIntegral (R := F) x
  have hr : (minpoly F x).rootSet E ⊆ {x} := fun y hy => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x)
      (Polynomial.aeval_eq_zero_of_mem_rootSet hy)
    exact hσ.symm.trans (h σ)
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos hx))
  rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable F x)
    (Normal.splits inferInstance x)]
  exact (Set.card_le_card hr).trans_eq (Set.card_singleton x)

section
open MeasureTheory intervalIntegral Set
/-- The difference quotient is a mean of `f` near `b`. -/
theorem intD : type_of% @Continuous.integral_hasStrictDerivAt := by
  intro E _ _ _ f hf a b
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (b, b) hδ] with p hp
  rw [← ball_prod_same] at hp
  have hi (x y) : IntervalIntegrable f volume x y := hf.intervalIntegrable x y
  rw [ContinuousLinearMap.toSpanSingleton_apply, integral_interval_sub_left (hi _ _) (hi _ _),
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
        (hi _ _) intervalIntegrable_const]
  refine norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [← dist_eq_norm]
  exact (h ((convex_ball b δ).segment_subset hp.2 hp.1
      (segment_eq_uIcc p.2 p.1 ▸ uIoc_subset_uIcc ht))).le

/-- On the compact interval `f x` is close to `f x₀` uniformly. -/
theorem parCont : type_of% @continuous_parametric_intervalIntegral_of_continuous' := by
  intro E X _ _ _ μ _ _ f hf a b
  have hc (x) : Continuous (f x) := hf.comp (.prodMk_right x)
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hm : μ (uIoc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hC : 0 < μ.real (uIoc a b) + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  filter_upwards [isCompact_uIcc.eventually_forall_of_forall_eventually (K := uIcc a b)
    (P := fun x t => ‖f x t - f x₀ t‖ < ε / (μ.real (uIoc a b) + 1)) fun t _ => by
      have : Continuous fun p : X × ℝ => ‖f p.1 p.2 - f x₀ p.2‖ :=
        (hf.sub ((hc x₀).comp continuous_snd)).norm
      exact this.continuousAt.eventually_lt_const (by
        dsimp only; rw [sub_self, norm_zero]; exact div_pos hε hC)] with x hx
  rw [dist_eq_norm, ← integral_sub ((hc x).intervalIntegrable _ _) ((hc x₀).intervalIntegrable _ _),
    norm_intervalIntegral_eq]
  refine (norm_setIntegral_le_of_norm_le_const hm.lt_top fun t ht =>
    (hx t (uIoc_subset_uIcc ht)).le).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε
end

section
open Valuation MonoidWithZeroHom
/-- If no nonzero element is small then the open unit ball is zero, by powers. -/
theorem valNhds : type_of% @NormedField.toValued._proof_8 := by
  intro K _ _ U
  let v := NormedField.valuation (K := K)
  have hv (x y : K) : v.restrict x < v.restrict y ↔ ‖x‖ < ‖y‖ := v.restrict_lt_iff
  constructor
  · intro hU
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    by_cases hx : ∃ x : K, x ≠ 0 ∧ ‖x‖ < ε
    · obtain ⟨x, h0, hx⟩ := hx
      refine ⟨Units.mk0 (v.restrict x) ((v.restrict).ne_zero_iff.2 h0), fun y hy => h ?_⟩
      exact mem_ball_zero_iff.2 (((hv y x).1 hy).trans hx)
    · refine ⟨1, fun y (hy : v.restrict y < 1) => ?_⟩
      rw [← map_one v.restrict, hv, norm_one] at hy
      have : y = 0 := by_contra fun h0 => by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hy
        exact hx ⟨y ^ n, pow_ne_zero n h0, (norm_pow y n).trans_lt hn⟩
      exact this ▸ mem_of_mem_nhds hU
  · rintro ⟨γ, h⟩
    obtain ⟨k, hk⟩ := ValueGroup₀.restrict₀_surjective _ γ.1
    have hk : v.restrict k = γ := hk
    have h0 : k ≠ 0 := fun h0 => γ.ne_zero (by rw [← hk, h0, map_zero])
    refine mem_of_superset (Metric.ball_mem_nhds 0 (norm_pos_iff.2 h0)) fun x hx => h ?_
    change v.restrict x < γ
    rw [← hk, hv]
    exact mem_ball_zero_iff.1 hx
end

section
open Matrix
theorem kronFin {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (B : Matrix n n R) (k : ℕ) :
    (kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) R) B).det = B.det ^ k := by
  induction k with
  | zero => rw [det_isEmpty, pow_zero]
  | succ k ih =>
    let e : n ⊕ (Fin k × n) ≃ Fin (k + 1) × n :=
      { toFun := Sum.elim (fun j => (0, j)) fun p => (p.1.succ, p.2)
        invFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (i, p.2)) p.1
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by
          rintro ⟨i, j⟩
          induction i using Fin.cases <;> rfl }
    rw [← det_submatrix_equiv_self e, pow_succ', ← ih, ← det_fromBlocks_zero₂₁ B 0]
    congr 1
    ext (i | i) (j | j)
    · exact (congrArg (· * B i j) (one_apply_eq _)).trans (one_mul _)
    · exact (congrArg (· * B i j.2) (one_apply_ne (Fin.succ_ne_zero _).symm)).trans (zero_mul _)
    · exact (congrArg (· * B i.2 j) (one_apply_ne (Fin.succ_ne_zero _))).trans (zero_mul _)
    · refine congrArg (· * B i.2 j.2) ?_
      simp only [one_apply]
      exact if_congr Fin.succ_inj rfl rfl

theorem kronOne {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n R) :
    (kroneckerMap (· * ·) (1 : Matrix m m R) B).det = B.det ^ Fintype.card m := by
  rw [← kronFin, ← det_submatrix_equiv_self ((Fintype.equivFin m).prodCongr (.refl n))]
  congr 1
  ext i j
  refine congrArg (· * B i.2 j.2) ?_
  simp [one_apply]

/-- `A ⊗ B = (A ⊗ 1) (1 ⊗ B)`. -/
theorem kronDet : type_of% @Matrix.det_kronecker := by
  intro R m n _ _ _ _ _ A B
  have h : kroneckerMap (· * ·) A (1 : Matrix n n R) =
      (kroneckerMap (· * ·) (1 : Matrix n n R) A).submatrix (Equiv.prodComm m n)
        (Equiv.prodComm m n) := by
    ext i j
    exact mul_comm _ _
  rw [← kronOne (m := m), ← kronOne (m := n), ← det_submatrix_equiv_self (Equiv.prodComm m n), ← h,
      ← det_mul]
  congr 1
  ext i j
  simp only [mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  simp
end
end

section
open Finset
/-- Bernoulli's inequality, by the tangents of `exp` at `log x` and at `0`. -/
theorem bernR {x p : ℝ} (hx : 0 < x) (hp : 1 ≤ p) : p * x ≤ x ^ p + (p - 1) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((p - 1) * Real.log x)) hx.le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-Real.log x)) hx.le
  rw [Real.exp_neg, Real.exp_log hx, mul_inv_cancel₀ hx.ne'] at h2
  rw [mul_comm (p - 1), ← Real.rpow_def_of_pos hx, ← Real.rpow_one_add' hx.le (by linarith),
    add_sub_cancel] at h1
  linear_combination h1 + (p - 1) * h2

/-- Compare `a ^ p` and `b ^ p` with the tangent at the mean. -/
theorem powSum {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have p0 := one_pos.trans_le hp
  rcases (add_nonneg ha hb).eq_or_lt' with h | h
  · rw [h, Real.zero_rpow p0.ne']
    positivity
  have hm := half_pos h
  have key {c : ℝ} (hc : 0 ≤ c) : (p * (c / ((a + b) / 2)) - (p - 1)) * ((a + b) / 2) ^ p ≤ c ^ p :=
      by
    rcases hc.eq_or_lt with rfl | hc
    · rw [Real.zero_rpow p0.ne', zero_div, mul_zero, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hp))
          (Real.rpow_nonneg hm.le p)
    · refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 (bernR (div_pos hc hm) hp))
        (Real.rpow_nonneg hm.le p)).trans_eq ?_
      rw [← Real.mul_rpow (div_pos hc hm).le hm.le, div_mul_cancel₀ _ hm.ne']
  have hs := add_le_add (key ha) (key hb)
  rw [← add_mul, sub_add_sub_comm, ← mul_add, ← add_div, div_div_cancel₀ h.ne'] at hs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg zero_le_two
      (p - 1)))
  rw [Real.rpow_sub_one two_ne_zero, Real.div_rpow h.le zero_le_two]
  have := (Real.rpow_pos_of_pos two_pos p).ne'
  field_simp
  ring

theorem powAM : type_of% @ENNReal.rpow_add_le_mul_rpow_add_rpow := by
  intro a b p hp
  have p0 := one_pos.trans_le hp
  have h2 : (2 : ENNReal) ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  induction a with
  | top => rw [ENNReal.top_rpow_of_pos p0, top_add, top_add, ENNReal.mul_top h2]; exact le_top
  | coe a =>
    induction b with
    | top => rw [ENNReal.top_rpow_of_pos p0, add_top, add_top, ENNReal.mul_top h2]; exact le_top
    | coe b =>
      have h := powSum a.2 b.2 hp
      have h2 : (2 : ENNReal) ^ (p - 1) = ((2 ^ (p - 1) : NNReal) : ENNReal) :=
        (ENNReal.coe_rpow_of_nonneg 2 (sub_nonneg.2 hp)).symm
      rw [h2, ← ENNReal.coe_add, ← ENNReal.coe_rpow_of_nonneg _ p0.le,
        ← ENNReal.coe_rpow_of_nonneg _ p0.le, ← ENNReal.coe_rpow_of_nonneg _ p0.le,
        ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact h
end

section
theorem smulTop : type_of% @Ideal.smul_top_eq_map := by
  intro R S _ _ _ I
  refine le_antisymm (Submodule.smul_le.2 fun r hr s _ => ?_) fun x hx => ?_
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem _ hr)
  · refine Submodule.span_induction (p := fun x _ => x ∈ I • (⊤ : Submodule R S)) ?_
      (zero_mem _) (fun _ _ _ _ => add_mem) (fun a y _ hy => ?_) hx
    · rintro _ ⟨r, hr, rfl⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hr trivial
    · refine Submodule.smul_induction_on (p := fun y => a • y ∈ I • (⊤ : Submodule R S)) hy
        (fun r hr s _ => ?_) fun y z hy hz => ?_
      · rw [smul_comm]
        exact Submodule.smul_mem_smul hr trivial
      · rw [smul_add]; exact add_mem hy hz

open Matrix Module in
/-- A vector killed by the trace matrix gives an element with zero trace form. -/
theorem discrNZ.{u, v, w} : type_of% @Algebra.discr_not_zero_of_basis.{u, v, w} := by
  intro ι _ _ K L _ _ _ _ _ b h
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hv ((LinearEquiv.map_eq_zero_iff b.equivFun.symm).1 ((traceForm_nondegenerate K L).2 _ ?_))
  intro y
  refine LinearMap.congr_fun (b.ext (f₁ := (Algebra.traceForm K L).flip (b.equivFun.symm v))
    (f₂ := 0) fun i => ?_) y
  change Algebra.traceForm K L (b i) _ = 0
  rw [Basis.equivFun_symm_apply, map_sum]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (congrFun e i)
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

open MeasureTheory in
theorem compComm : type_of% @ContinuousLinearMap.integral_comp_commSL := by
  intro X E F _ μ 𝕜 𝕜' _ _ _ _ _ _ _ σ _ _ _ _ hσ L φ hφ
  have hi {f : X → E} (hf : Integrable f μ) := L.integrable_comp hf
  refine hφ.induction (P := fun φ => ∫ x, L (φ x) ∂μ = L (∫ x, φ x ∂μ)) (fun c s hs h => ?_)
    (fun f g _ hf hg h1 h2 => ?_) (isClosed_eq ?_ (L.continuous.comp continuous_integral))
    fun f g h _ hf => ?_
  · have (x : X) : L (s.indicator (fun _ => c) x) = s.indicator (fun _ => L c) x :=
      (Set.indicator_comp_of_zero (map_zero L)).symm ▸ rfl
    simp only [this]
    rw [integral_indicator_const _ hs, integral_indicator_const _ hs, map_real_smul L L.continuous]
  · simp only [Pi.add_apply, map_add]
    rw [integral_add (hi hf) (hi hg), integral_add hf hg, map_add, h1, h2]
  · refine LipschitzWith.continuous (K := ‖L‖₊) (.of_dist_le_mul fun f g => ?_)
    rw [dist_eq_norm, ← integral_sub (hi (L1.integrable_coeFn f)) (hi (L1.integrable_coeFn g)),
      dist_eq_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, ← map_sub]
    exact L.le_opNorm _
  · exact (integral_congr_ae (h.fun_comp L)).symm.trans (hf.trans (congrArg L
        (integral_congr_ae h)))

section
open Filter Topology
/-- If the functional is large near `0` then a multiple close to `0` lies on a translate of the
kernel. -/
theorem kerCont : type_of% @LinearMap.continuous_of_isClosed_ker := by
  intro 𝕜 _ E _ _ _ _ _ l hl
  by_cases h0 : ∃ x, l x ≠ 0
  · obtain ⟨x, hx⟩ := h0
    have hU : {y : E | y - (l x)⁻¹ • x ∉ LinearMap.ker l} ∈ 𝓝 0 := by
      refine (hl.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
      change ¬l (0 - _) = 0
      rw [zero_sub, map_neg, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
      exact neg_ne_zero.2 one_ne_zero
    obtain ⟨V, ⟨hV, hb⟩, h⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.1 hU
    have h1 (y) (hy : y ∈ V) : ‖l y‖ ≤ 1 := by
      by_contra! h2
      have hy0 : l y ≠ 0 := norm_pos_iff.1 (one_pos.trans h2)
      refine h (hb.smul_mem (a := (l y)⁻¹) ?_ hy) ?_
      · rw [norm_inv]; exact inv_le_one_of_one_le₀ h2.le
      · change l _ = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hx,
          inv_mul_cancel₀ hy0, sub_self]
    refine continuous_of_continuousAt_zero l (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨c, hc, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
    filter_upwards [(set_smul_mem_nhds_zero_iff (norm_pos_iff.1 hc)).2 hV]
    rintro _ ⟨y, hy, rfl⟩
    rw [map_zero, dist_zero_right, map_smul, norm_smul]
    exact (mul_le_of_le_one_right hc.le (h1 y hy)).trans_lt hcε
  · push Not at h0
    exact (funext h0 : ⇑l = fun _ => 0) ▸ continuous_const
end

theorem piOne : type_of% @Homeomorph.piUnique._proof_2 := by
  intro α _ f _
  refine IsOpenMap.of_inverse (f' := fun x => uniqueElim x)
    (continuous_pi (Unique.forall_iff.2 ?_)) (fun x => uniqueElim_default x) fun g => ?_
  · simp only [uniqueElim_default]; exact continuous_id
  · exact funext (Unique.forall_iff.2 (uniqueElim_default _))

theorem fracLift {R K L : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    [CommRing L] [Algebra R L] [IsFractionRing R L] (h : IsIntegrallyClosedIn R K) :
    IsIntegrallyClosedIn R L := by
  let φ : K →ₐ[R] L := IsLocalization.liftAlgHom (M := nonZeroDivisors R)
    (f := Algebra.ofId R L) (IsLocalization.map_units L)
  let ψ : L →ₐ[R] K := IsLocalization.liftAlgHom (M := nonZeroDivisors R)
    (f := Algebra.ofId R K) (IsLocalization.map_units K)
  refine isIntegrallyClosedIn_iff.2 ⟨IsFractionRing.injective R L, fun {x} hx => ?_⟩
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 h).2 (hx.map ψ)
  refine ⟨y, ?_⟩
  have e : φ.comp ψ = AlgHom.id R L := IsLocalization.algHom_ext (nonZeroDivisors R)
    (AlgHom.ext fun r => ((φ.comp ψ).commutes r))
  rw [← φ.commutes, hy]
  exact DFunLike.congr_fun e x

theorem intClosed : type_of% @isIntegrallyClosed_iff_isIntegrallyClosedIn := by
  intro R _ K _ _ _
  exact ⟨fracLift, fracLift⟩
end

section
theorem erasePerm {α : Type*} [DecidableEq α] (a : α) {s t : List α} (p : s.Perm t) :
    (s.erase a).Perm (t.erase a) := by
  induction p with
  | nil => exact .nil
  | @cons x s t p ih =>
    by_cases h : x = a
    · subst h; rwa [List.erase_cons_head, List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using h), List.erase_cons_tail (by simpa using h)]
      exact ih.cons x
  | swap x y l =>
    by_cases hx : x = a
    · subst hx
      by_cases hy : y = x
      · subst hy; exact .refl _
      · rw [List.erase_cons_tail (b := y) (by simpa using hy), List.erase_cons_head,
          List.erase_cons_head]
    · rw [List.erase_cons_tail (b := x) (by simpa using hx)]
      by_cases hy : y = a
      · subst hy
        rw [List.erase_cons_head, List.erase_cons_head]
      · rw [List.erase_cons_tail (b := y) (by simpa using hy),
          List.erase_cons_tail (b := y) (by simpa using hy),
          List.erase_cons_tail (b := x) (by simpa using hx)]
        exact .swap ..
  | trans _ _ h1 h2 => exact h1.trans h2

theorem consInv : type_of% @List.Perm.cons_inv := by
  classical
  intro α a l₁ l₂ h
  have := erasePerm a h
  rwa [List.erase_cons_head, List.erase_cons_head] at this

open TensorProduct DirectSum LinearMap in
theorem dsA.{u_1, u_2, u_3, u_4, u_5, u_6} :
    type_of% @TensorProduct.directSum._proof_9.{u_1, u_2, u_3, u_4, u_5, u_6} := by
  intro R _ S _ _ ι₁ ι₂ _ _ M₁ M₂ _ _ _ _ _ _
  ext ⟨i₁, i₂⟩ x₁ x₂ : 4
  refine (congrArg _ (toModule_lof S (i₁, i₂) _)).trans ?_
  refine (LinearMap.congr_fun (toModule_lof S i₁ x₁) _).trans ?_
  exact LinearMap.congr_fun (toModule_lof R i₂ x₂) x₁

open IntermediateField in
theorem homAdjoin : type_of% @IntermediateField.nonempty_algHom_of_adjoin_splits := by
  intro F E K _ _ _ _ _ S hK hS
  obtain ⟨φ, -⟩ := IntermediateField.exists_algHom_adjoin_of_splits hK
    ((Algebra.ofId F K).comp (botEquiv F E).toAlgHom) bot_le
  rw [hS] at φ
  exact ⟨φ.comp topEquiv.symm.toAlgHom⟩

theorem arrAux : type_of% @Array.foldlM_toList.aux := by
  intro m β α _ f xs i j H b
  induction i generalizing j b with
  | zero =>
    rw [Array.foldlM.loop, List.drop_eq_nil_of_le (H.trans_eq (Nat.zero_add j))]
    split <;> rfl
  | succ i ih =>
    rw [Array.foldlM.loop]
    split
    · next h =>
      rw [List.drop_eq_getElem_cons (Array.length_toList ▸ h)]
      exact bind_congr fun b => ih (by omega)
    · next h => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]; rfl
end

section
section
open Module Submodule
/-- A multiple of `M` lies in the span of a maximal independent set of generators. -/
theorem freeTF : type_of% @Module.free_of_finite_type_torsion_free' := by
  classical
  intro R _ M _ _ _ _ _ _
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨I, hI⟩ := (S.powerset.filter fun I : Finset M => LinearIndepOn R id
      (I : Set M)).exists_maximal
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset S, by
      rw [Finset.coe_empty]; exact linearIndepOn_empty R id⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hI.1
  have ha (x : M) (hx : x ∈ S) : ∃ a : R, a ≠ 0 ∧ a • x ∈ span R (id '' (I : Set M)) := by
    by_cases hxI : x ∈ I
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact subset_span ⟨x, hxI, rfl⟩⟩
    · by_contra! h
      refine hxI (hI.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.insert_subset hx (Finset.mem_powerset.1 h1)), ?_⟩) (Finset.subset_insert x I)
          (Finset.mem_insert_self x I))
      rw [Finset.coe_insert]
      exact h2.insert' fun r hr => by_contra fun h0 => h r h0 hr
  choose! a ha0 ha using ha
  let A := ∏ x ∈ S, a x
  let N := span R (Set.range fun x : (I : Set M) => id x.1)
  let b : Basis (I : Set M) R N := Basis.span h2
  have hN (x : M) : A • x ∈ N := by
    have : (⊤ : Submodule R M) ≤ N.comap (LinearMap.lsmul R M A) := hS ▸ span_le.2 fun x hx => by
      change A • x ∈ N
      rw [show A = _ from (Finset.prod_erase_mul S a hx).symm, mul_smul]
      refine N.smul_mem _ ?_
      have := ha x hx
      rwa [Set.image_eq_range] at this
    exact this trivial
  let f : M →ₗ[R] Fin I.card → R := (b.reindex I.equivFin).equivFun.toLinearMap ∘ₗ
    LinearMap.codRestrict N (LinearMap.lsmul R M A) hN
  obtain ⟨n, ⟨c⟩⟩ := freeOfInj I.card f fun x y h =>
    smul_right_injective M (Finset.prod_ne_zero_iff.2 ha0)
      (congrArg Subtype.val ((b.reindex I.equivFin).equivFun.injective h))
  exact .of_basis c
end

section
open Module Submodule
/-- Extend an orthonormal set by a unit vector orthogonal to it. -/
theorem onBasis : type_of% @exists_orthonormalBasis := by
  classical
  intro 𝕜 _ E _ _ _
  have key (n : ℕ) : (∃ w : Finset E, Orthonormal 𝕜 ((↑) : w → E) ∧ (span 𝕜 (w : Set E))ᗮ = ⊥) ∨
      ∃ w : Finset E, Orthonormal 𝕜 ((↑) : w → E) ∧ w.card = n := by
    induction n with
    | zero => exact .inr ⟨∅, ⟨fun i => absurd i.2 (Finset.notMem_empty _),
        fun i => absurd i.2 (Finset.notMem_empty _)⟩, rfl⟩
    | succ n ih =>
      rcases ih with h | ⟨w, hw, rfl⟩
      · exact .inl h
      by_cases h : (span 𝕜 (w : Set E))ᗮ = ⊥
      · exact .inl ⟨w, hw, h⟩
      obtain ⟨x, hx, h0⟩ := exists_mem_ne_zero_of_ne_bot h
      let y := (‖x‖⁻¹ : 𝕜) • x
      have hy : ‖y‖ = 1 := norm_smul_inv_norm h0
      have h1 (z : E) (hz : z ∈ w) : inner 𝕜 z y = 0 :=
        (smul_mem _ _ hx : y ∈ (span 𝕜 (w : Set E))ᗮ) z (subset_span hz)
      have hyw : y ∉ w := fun h => one_ne_zero (hy.symm.trans
        (norm_eq_zero.2 (inner_self_eq_zero.1 (h1 y h))))
      refine .inr ⟨insert y w, ⟨?_, ?_⟩, Finset.card_insert_of_notMem hyw⟩
      · rintro ⟨z, hz⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [hy, hw.1 ⟨z, hz⟩]
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
        · exact absurd rfl huv
        · exact inner_eq_zero_symm.1 (h1 v hv)
        · exact h1 u hu
        · refine hw.2 (i := ⟨u, hu⟩) (j := ⟨v, hv⟩) fun h => huv (Subtype.ext ?_)
          exact congrArg (fun z : w => z.1) h
  obtain ⟨w, hw, h⟩ | ⟨w, hw, h⟩ := key (finrank 𝕜 E + 1)
  · refine ⟨w, .mkOfOrthogonalEqBot hw (?_ : (span 𝕜 (Set.range Subtype.val))ᗮ = ⊥),
      OrthonormalBasis.coe_of_orthogonal_eq_bot_mk ..⟩
    rw [Subtype.range_coe_subtype]
    exact h
  · have := hw.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_coe, h] at this
    exact absurd this (Nat.not_succ_le_self _)
end
end

section
theorem absRound : type_of% @abs_sub_round := by
  intro α _ _ _ _ x
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have hf : Int.fract x = x - ⌊x⌋ := rfl
  rw [round]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.2 h0), le_div_iff₀' two_pos, ← hf]
    exact h.le
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.le_ceil x)), le_div_iff₀' two_pos]
    have h2 : (⌈x⌉ : α) ≤ ⌊x⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one x
    rw [hf] at h
    linarith
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal
/-- The integral of the positive part is Lipschitz for the mean distance. -/
theorem posLip {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : α → ℝ} (hs : ∀ᵐ a ∂μ,
    |s a| ≤ 1)
    (f g : α →₁[μ] ℝ) :
    (∫⁻ a, .ofReal (s a * f a) ∂μ).toReal ≤ (∫⁻ a, .ofReal (s a * g a) ∂μ).toReal + dist f g := by
  have fin (h : α →₁[μ] ℝ) : ∫⁻ a, .ofReal (s a * h a) ∂μ ≤ ∫⁻ a, ‖h a‖ₑ ∂μ :=
    lintegral_mono_ae (hs.mono fun a ha => by
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ha)
  have ft (h : α →₁[μ] ℝ) := ((fin h).trans_lt (L1.integrable_coeFn h).2).ne
  rw [dist_eq_norm, L1.norm_def, ← ENNReal.toReal_add (ft g) (L1.integrable_coeFn (f - g)).2.ne,
    ← lintegral_add_right' _ (Lp.aestronglyMeasurable (f - g)).enorm]
  refine ENNReal.toReal_mono ?_ (lintegral_mono_ae ?_)
  · rw [lintegral_add_right' _ (Lp.aestronglyMeasurable (f - g)).enorm]
    exact ENNReal.add_ne_top.2 ⟨ft g, (L1.integrable_coeFn (f - g)).2.ne⟩
  · filter_upwards [Lp.coeFn_sub f g, hs] with a ha h1
    rw [ha, Real.enorm_eq_ofReal_abs]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rw [Pi.sub_apply, ← sub_le_iff_le_add', ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem intPos : type_of% @integral_eq_lintegral_pos_part_sub_lintegral_neg_part := by
  intro α m μ f hf
  have hL {c : ℝ} (hc : |c| ≤ 1) :
      Continuous fun f : α →₁[μ] ℝ => (∫⁻ a, .ofReal (c * f a) ∂μ).toReal :=
    (LipschitzWith.of_le_add (posLip (.of_forall fun _ => hc))).continuous
  refine hf.induction (P := fun f => ∫ a, f a ∂μ = (∫⁻ a, .ofReal (f a) ∂μ).toReal -
    (∫⁻ a, .ofReal (-f a) ∂μ).toReal) (fun c s hs h => ?_) (fun f g hd hf hg h1 h2 => ?_) ?_
    fun f g h _ hf => ?_
  · have (d : ℝ) : (∫⁻ a, .ofReal (s.indicator (fun _ => d) a) ∂μ).toReal = max d 0 * μ.real s := by
      rw [← ENNReal.toReal_ofReal', Measure.real, ← ENNReal.toReal_mul,
          ← lintegral_indicator_const hs]
      congr 2 with a
      by_cases ha : a ∈ s <;> simp [ha]
    have n (a : α) : -(s.indicator (fun _ => c) a) = s.indicator (fun _ => -c) a := by
      by_cases ha : a ∈ s <;> simp [ha]
    simp only [n]
    rw [this, this, integral_indicator_const c hs, ← sub_mul, max_zero_sub_max_neg_zero_eq_self,
      smul_eq_mul, mul_comm]
  · have k {f g : α → ℝ} (hd : ∀ a, f a = 0 ∨ g a = 0) (hf : Integrable f μ) (hg : Integrable g μ) :
        (∫⁻ a, .ofReal (f a + g a) ∂μ).toReal =
          (∫⁻ a, .ofReal (f a) ∂μ).toReal + (∫⁻ a, .ofReal (g a) ∂μ).toReal := by
      rw [← ENNReal.toReal_add hf.lintegral_lt_top.ne hg.lintegral_lt_top.ne,
        ← lintegral_add_right' _ hg.1.aemeasurable.ennreal_ofReal]
      congr 2 with a
      rcases hd a with h | h <;> rw [h] <;> simp
    have hd (a : α) : f a = 0 ∨ g a = 0 := by
      by_contra! h
      exact disjoint_left.1 hd h.1 h.2
    simp only [Pi.add_apply, neg_add]
    rw [integral_add hf hg, h1, h2, k hd hf hg, k (f := fun a => -f a) (g := fun a => -g a)
      (fun a => by simpa only [neg_eq_zero] using hd a) hf.neg hg.neg, add_sub_add_comm]
  · have h1 := hL (abs_one (α := ℝ)).le
    have h2 := hL ((abs_neg (1 : ℝ)).trans abs_one).le
    simp only [one_mul, neg_one_mul] at h1 h2
    exact isClosed_eq continuous_integral (h1.sub h2)
  · rw [← integral_congr_ae h, hf, lintegral_congr_ae
        (h.mono fun a ha => congrArg ENNReal.ofReal ha),
      lintegral_congr_ae (h.mono fun a ha => congrArg (fun x => ENNReal.ofReal (-x)) ha)]
end

section
open Filter Topology
/-- A nearly closest point `w` of `K` is nearly a projection. -/
theorem nearProj {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {K : Submodule 𝕜 E} {u w : E} (hw : w ∈ K) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ K, ‖u - w‖ ^ 2 ≤ ‖u - x‖ ^ 2 + e ^ 2) {z : E} (hz : z ∈ K) :
    ‖inner 𝕜 z (u - w)‖ ≤ e * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  let a : 𝕜 := inner 𝕜 z (u - w)
  let t : ℝ := (‖z‖ ^ 2)⁻¹
  have h := h _ (K.add_mem hw (K.smul_mem ((t : 𝕜) * a) hz))
  have hr : RCLike.re (inner 𝕜 (u - w) (((t : 𝕜) * a) • z)) = t * ‖a‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm, mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hs : ‖((t : 𝕜) * a) • z‖ ^ 2 = t * ‖a‖ ^ 2 := by
    rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (pow_pos hn 2)), mul_pow,
      mul_pow, sq t, mul_right_comm, mul_right_comm, mul_right_comm t t,
      mul_assoc _ t, inv_mul_cancel₀ (pow_pos hn 2).ne', mul_one]
  rw [← sub_sub, norm_sub_sq (𝕜 := 𝕜) (u - w), hr, hs] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg he hn.le)
  rw [mul_pow, ← div_le_iff₀ (pow_pos hn 2), div_eq_inv_mul]
  linarith

theorem orthProj : type_of% @Submodule.HasOrthogonalProjection.ofCompleteSpace := by
  intro 𝕜 E _ _ _ K _
  refine ⟨fun u => ?_⟩
  let S : Set ℝ := (fun w => ‖u - w‖ ^ 2) '' K
  have hS (x) (hx : x ∈ K) : sInf S ≤ ‖u - x‖ ^ 2 :=
    csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact sq_nonneg _⟩ ⟨x, hx, rfl⟩
  have hp (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hw (n : ℕ) : ∃ w : K, ∀ z ∈ K, ‖inner 𝕜 z (u - w)‖ ≤ (1 / 2) ^ n * ‖z‖ := by
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := Real.lt_sInf_add_pos (s := S) ⟨_, 0, K.zero_mem, rfl⟩
      (pow_pos (hp n) 2)
    exact ⟨⟨w, hw⟩, fun z => nearProj hw (hp n).le fun x hx =>
      h.le.trans (add_le_add_left (hS x hx) _)⟩
  choose w hw using hw
  have hc : CauchySeq w := cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun n => by
    rw [dist_comm, dist_eq_norm]
    let z := w (n + 1) - w n
    rcases (norm_nonneg z).eq_or_lt with h | h
    · exact h.symm.trans_le (by positivity)
    have h1 : (‖z‖ : 𝕜) ^ 2 = inner 𝕜 (z : E) (u - w n) - inner 𝕜 (z : E) (u - w (n + 1)) := by
      rw [← inner_sub_right, sub_sub_sub_cancel_left]
      exact (inner_self_eq_norm_sq_to_K (z : E)).symm
    have h2 := (norm_sub_le _ _).trans (add_le_add (hw n z z.2) (hw (n + 1) z z.2))
    rw [← h1, norm_pow, RCLike.norm_ofReal, abs_norm, sq, ← add_mul] at h2
    refine (le_of_mul_le_mul_right h2 h).trans ?_
    rw [pow_succ]
    linarith [hp n]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, v.2, fun z hz => ?_⟩
  have h1 : Tendsto (fun n => ‖inner 𝕜 z (u - w n)‖) atTop (𝓝 ‖inner 𝕜 z (u - v)‖) :=
    ((by fun_prop : Continuous fun x : K => ‖inner 𝕜 z (u - (x : E))‖).tendsto v).comp hv
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_const ‖z‖
  rw [zero_mul] at h2
  exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' h1 h2 fun n => hw n z hz)
end

section
open Finset Nat Real Chebyshev ArithmeticFunction
/-- A proper power of a prime is `a ^ 2` or `a ^ 2 * a.minFac`. -/
theorem psiTheta : type_of% @Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log := by
  intro x hx
  have hl : 0 ≤ log x := log_nonneg hx
  let A := range (Nat.sqrt ⌊x⌋₊)
  let T := A.image (fun a => (a + 1) ^ 2) ∪ A.image (fun a => (a + 1) ^ 2 * (a + 1).minFac)
  have hT : (#T : ℝ) ≤ 2 * √x := by
    have h1 : #T ≤ 2 * Nat.sqrt ⌊x⌋₊ := by
      have := (card_union_le _ _).trans (Nat.add_le_add (card_image_le (s := A)
        (f := fun a => (a + 1) ^ 2)) (card_image_le (s := A)
        (f := fun a => (a + 1) ^ 2 * (a + 1).minFac)))
      rwa [card_range, ← two_mul] at this
    have h2 : (Nat.sqrt ⌊x⌋₊ : ℝ) ≤ √x := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (floor_le (zero_le_one.trans hx)))
      exact_mod_cast sqrt_le' ⌊x⌋₊
    have h3 : (#T : ℝ) ≤ 2 * (Nat.sqrt ⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  rw [psi, theta, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun n => if n ∈ T then
    log x else 0) fun n hn => ?_) ?_)
  · have hn := Finset.mem_Ioc.1 hn
    rw [vonMangoldt_apply]
    split_ifs with h1 h2 h3 h3
    · rw [h2.minFac_eq, sub_self, abs_zero]; exact hl
    · rw [h2.minFac_eq, sub_self, abs_zero]
    · rw [sub_zero, abs_of_nonneg (log_natCast_nonneg _)]
      exact log_le_log (by exact_mod_cast minFac_pos n) ((Nat.cast_le.2 (minFac_le hn.1)).trans
        ((le_floor_iff (zero_le_one.trans hx)).1 hn.2))
    · refine absurd ?_ h3
      obtain ⟨p, k, hp, hk, rfl⟩ := h1
      have hp := hp.nat_prime
      have key (j : ℕ) (hj : p ^ (2 * j) ≤ ⌊x⌋₊) : p ^ j - 1 ∈ A ∧ p ^ j - 1 + 1 = p ^ j :=
        have := Nat.pow_pos (n := j) hp.pos
        have : p ^ j ≤ Nat.sqrt ⌊x⌋₊ := le_sqrt'.2 (by rwa [← pow_mul, mul_comm])
        ⟨Finset.mem_range.2 (by lia), by lia⟩
      obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
      · obtain ⟨h, e⟩ := key j hn.2
        exact mem_union_left _ (Finset.mem_image.2 ⟨_, h, by simp only [e]; ring⟩)
      · obtain ⟨h, e⟩ := key j ((Nat.pow_le_pow_right hp.pos (le_succ _)).trans hn.2)
        have h0 : j ≠ 0 := by rintro rfl; exact h2 (by rwa [mul_zero, zero_add, pow_one])
        exact mem_union_right _ (Finset.mem_image.2 ⟨_, h, by
          simp only [e]; rw [hp.pow_minFac h0]; ring⟩)
    · exact absurd ‹_› (fun h : n.Prime => h1 h.isPrimePow)
    · exact absurd ‹_› (fun h : n.Prime => h1 h.isPrimePow)
    · rw [sub_zero, abs_zero]; exact hl
    · rw [sub_zero, abs_zero]
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_le_card fun n hn =>
      (Finset.mem_filter.1 hn).2)).trans hT) hl
end

section
open Set MeasureTheory
/-- Iterating a step that goes up. -/
theorem climb {P : ℕ → Prop} {Q : ℕ → ℕ → Prop} (h : ∀ m, P m → ∃ n, m < n ∧ P n ∧ Q m n)
    {x : ℕ} (hx : P x) : ∃ g : ℕ ↪o ℕ, ∀ n, P (g n) ∧ Q (g n) (g (n + 1)) := by
  choose! a h1 h2 h3 using h
  let g (n : ℕ) : ℕ := Nat.rec x (fun _ => a) n
  have hg (n : ℕ) : P (g n) := by
    induction n with
    | zero => exact hx
    | succ n hn => exact h2 _ hn
  exact ⟨OrderEmbedding.ofStrictMono g (strictMono_nat_of_lt_succ fun n => h1 _ (hg n)),
    fun n => ⟨hg n, h3 _ (hg n)⟩⟩

theorem ramsey : type_of% @exists_increasing_or_nonincreasing_subseq' := by
  intro α r f
  by_cases h : ∀ N, ∃ m, N < m ∧ ∀ n, m < n → ¬r (f m) (f n)
  · obtain ⟨x, -, hx⟩ := h 0
    obtain ⟨g, hg⟩ := climb (P := fun m => ∀ n, m < n → ¬r (f m) (f n)) (Q := fun _ _ => True)
      (fun m _ => (h m).imp fun n hn => ⟨hn.1, hn.2, trivial⟩) hx
    exact ⟨g, .inr fun m n hn => (hg m).1 _ (g.lt_iff_lt.2 hn)⟩
  · simp only [not_forall, not_exists, not_and, not_not] at h
    obtain ⟨N, h⟩ := h
    obtain ⟨g, hg⟩ := climb (P := (N < ·)) (Q := fun m n => r (f m) (f n))
      (fun m hm => let ⟨n, hn, hr⟩ := h m hm; ⟨n, hn, hm.trans hn, hr⟩) N.lt_succ_self
    exact ⟨g, .inl fun n => (hg n).2⟩

theorem monoInt : type_of% @MonotoneOn.integrableOn_isCompact := by
  intro X E _ _ _ μ s _ _ _ _ _ _ f _ hs hf
  borelize E
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact integrableOn_empty
  have ha := hs.isLeast_sInf h
  have hb := hs.isGreatest_sSup h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_of_bddAbove_of_bddBelow
    (s := f '' s) ⟨_, fun x ⟨y, hy, e⟩ => e ▸ hf hy hb.1 (hb.2 hy)⟩
    ⟨_, fun x ⟨y, hy, e⟩ => e ▸ hf ha.1 hy (ha.2 hy)⟩)
  exact .of_bound hs.measure_lt_top
    (aemeasurable_restrict_of_monotoneOn hs.measurableSet hf).aestronglyMeasurable C
    ((ae_restrict_iff' hs.measurableSet).2 (ae_of_all _ fun y hy => hC _ (mem_image_of_mem f hy)))
end

section
open MvPolynomial Set
theorem wittVars : type_of% @wittStructureRat_vars := by
  intro p idx _ _ Φ n
  rw [← Finset.coe_subset, ← mem_supported]
  let A := supported ℚ ((Finset.univ ×ˢ Finset.range (n + 1) : Finset (idx × ℕ)) : Set (idx × ℕ))
  suffices ∀ m ≤ n, wittStructureRat p Φ m ∈ A from this n le_rfl
  have hC (r : ℚ) : C r ∈ A := A.algebraMap_mem r
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rw [wittStructureRat_rec]
  refine mul_mem (hC _) (sub_mem ?_ (sum_mem fun i hi => ?_))
  · clear ih
    refine Φ.induction_on (motive := fun f => bind₁ _ f ∈ A) (fun a => ?_)
      (fun f g hf hg => ?_) fun f i hf => ?_
    · rw [bind₁_C_right]; exact hC a
    · rw [map_add]; exact add_mem hf hg
    · rw [map_mul, bind₁_X_right]
      refine mul_mem hf ?_
      rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine sum_mem fun j hj => ?_
      rw [map_mul, map_pow _ (X j), rename_X, rename_C]
      exact mul_mem (hC _) (pow_mem (X_mem_supported.2 (Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_univ _, Finset.mem_range.2
          ((Finset.mem_range.1 hj).trans_le (Nat.succ_le_succ hm))⟩))) _)
  · have hi := Finset.mem_range.1 hi
    exact mul_mem (hC _) (pow_mem (ih i hi (hi.le.trans hm)) _)

theorem secant : type_of% @ConvexOn.secant_mono := by
  intro 𝕜 _ _ _ s f hf a x y ha hx hy hxa hya hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  rcases hxa.lt_or_gt with h1 | h1
  · rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rcases hya.lt_or_gt with h2 | h2
    · have h := hf.slope_mono_adjacent hx ha hxy h2
      rw [← neg_div_neg_eq (f y - f a), neg_sub, neg_sub]
      rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 h2)] at h
      rw [div_le_div_iff₀ (sub_pos.2 h1) (sub_pos.2 h2)]
      linear_combination h
    · exact hf.slope_mono_adjacent hx hy h1 h2
  · have h := hf.slope_mono_adjacent ha hy h1 hxy
    rw [div_le_div_iff₀ (sub_pos.2 h1) (sub_pos.2 hxy)] at h
    rw [div_le_div_iff₀ (sub_pos.2 h1) (sub_pos.2 (h1.trans hxy))]
    linear_combination h
end

section
open Module Submodule Cardinal
theorem rankMul.{u, v, w} : type_of% @lift_rank_mul_lift_rank.{u, v, w} := by
  intro F K A _ _ _ _ _ _ _ _ _ _ _
  let b := Free.chooseBasis F K
  let c := Free.chooseBasis K A
  have hl : LinearIndependent F fun p : _ × _ => b p.1 • c p.2 := by
    classical
    refine linearIndependent_iff'ₛ.2 fun s f g h p hp => ?_
    let e (g : _ × _ → F) p := if p ∈ s then g p else 0
    have h1 (g) : ∑ j ∈ s.image Prod.snd, (∑ i ∈ s.image Prod.fst, e g (i, j) • b i) • c j =
        ∑ p ∈ s, g p • b p.1 • c p.2 := by
      simp_rw [Finset.sum_smul, smul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_product']
      have : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun q hq => Finset.mem_product.2
        ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
      rw [← Finset.sum_subset this fun q _ hq => by simp only [e, ite_eq_right hq, zero_smul]]
      exact Finset.sum_congr rfl fun q hq => by simp only [e, ite_eq_left hq]
    have h2 := linearIndependent_iff'ₛ.1 b.linearIndependent _ _ _
      (linearIndependent_iff'ₛ.1 c.linearIndependent _ _ _ ((h1 f).trans (h.trans (h1 g).symm)) _
      (Finset.mem_image_of_mem _ hp)) _ (Finset.mem_image_of_mem _ hp)
    exact (ite_eq_left hp).symm.trans (h2.trans (ite_eq_left hp))
  have hs : span F (Set.range fun p : _ × _ => b p.1 • c p.2) = ⊤ := by
    have h := span_smul_of_span_eq_top b.span_eq (Set.range c)
    rw [c.span_eq, restrictScalars_top] at h
    refine top_le_iff.1 (h.ge.trans (span_mono ?_))
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  rw [← (Module.rank F K).lift_id, ← b.mk_eq_rank, ← (Module.rank K A).lift_id, ← c.mk_eq_rank,
    ← lift_umax.{w, v}, ← (Basis.mk hl hs.ge).mk_eq_rank, mk_prod, lift_mul, lift_lift, lift_lift,
    lift_lift, lift_lift, lift_umax.{v, w}]
end

section
open Filter Topology Set
theorem coneSeg : type_of% @mem_tangentConeAt_of_openSegment_subset := by
  intro E _ _ _ _ s x y h
  refine mem_tangentConeAt_of_add_smul_mem (α := ℝ) (l := 𝓝[>] 0) (c := id)
    (tendsto_id.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  refine h ⟨1 - t, t, sub_pos.2 ht.2, ht.1, sub_add_cancel _ _, ?_⟩
  rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  rfl
end

section
open MeasureTheory Measure
theorem intMul : type_of% @MeasureTheory.Measure.integral_comp_mul_left := by
  intro F _ _ g a
  rcases eq_or_ne a 0 with rfl | h
  · rw [inv_zero, abs_zero, zero_smul]
    simp only [zero_mul]
    rcases eq_or_ne (g 0) 0 with h | h
    · rw [h, integral_zero]
    · refine integral_undef fun hi => ?_
      have := ((integrable_const_iff.1 hi).resolve_left h).measure_univ_lt_top
      rw [Real.volume_univ] at this
      exact lt_irrefl _ this
  have h1 := (Homeomorph.mulLeft₀ a h).isClosedEmbedding.measurableEmbedding.integral_map
    (μ := volume) g
  conv_rhs => rw [← Real.smul_map_volume_mul_left h]
  rw [integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg a), smul_smul, ← abs_mul, inv_mul_cancel₀ h, abs_one,
    one_smul]
  exact h1.symm
end

section
open Filter Topology Metric Uniformity Bornology
theorem opUnif {𝕜 𝕜₂ E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] :
    𝓤 (E →SL[σ₁₂] F) = ⨅ r > 0, 𝓟 {f | ‖-f.1 + f.2‖ < r} := by
  rw [← ContinuousLinearMap.isUniformEmbedding_toUniformOnFun.isUniformInducing.comap_uniformity,
    UniformOnFun.uniformity_eq_of_basis _ _ uniformity_basis_dist_le]
  simp only [comap_iInf, comap_principal]
  refine le_antisymm (le_iInf₂ fun r hr => ?_) (le_iInf₂ fun s hs => le_iInf₂ fun e he => ?_)
  · obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 1
    have h0 := one_pos.trans hc
    have he : 0 < r / 2 / ‖c‖ := div_pos (half_pos hr) h0
    refine iInf₂_le_of_le _ (NormedSpace.isVonNBounded_closedBall 𝕜 E 1)
      (iInf₂_le_of_le _ he (principal_mono.2 fun f hf => ?_))
    refine (ContinuousLinearMap.opNorm_le_of_shell (f := -f.1 + f.2) one_pos (half_pos hr).le hc
      fun x hx h1 => ?_).trans_lt (half_lt_self hr)
    have h2 : dist (f.1 x) (f.2 x) ≤ _ := hf x (mem_closedBall_zero_iff.2 h1.le)
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add] at h2
    refine h2.trans ?_
    rw [div_eq_mul_one_div (r / 2)]
    exact mul_le_mul_of_nonneg_left hx (half_pos hr).le
  · obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).1 hs
    obtain ⟨d, hd, h⟩ := exists_pos_mul_lt he M
    refine iInf₂_le_of_le d hd (principal_mono.2 fun f hf x hx => ?_)
    change dist (f.1 x) (f.2 x) ≤ e
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
    rw [mul_comm] at h
    exact ((-f.1 + f.2).le_of_opNorm_le_of_le (le_of_lt hf) (hM x hx)).trans h.le
end

section
open FractionalIdeal nonZeroDivisors
/-- A maximal ideal is the annihilator of an element modulo each of its nonzero elements. -/
theorem annMax {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.DimensionLEOne A] {a : A}
    (ha : a ≠ 0) {M : Ideal A} [hM : M.IsMaximal] (haM : a ∈ M) :
    ∃ b, ¬a ∣ b ∧ ∀ x ∈ M, a ∣ x * b := by
  let q (b : A) : Ideal A := Submodule.comap (LinearMap.mulRight A b) (Ideal.span {a})
  have hq {b x : A} : x ∈ q b ↔ a ∣ x * b := Ideal.mem_span_singleton
  obtain ⟨_, ⟨b, rfl, hb⟩, hm⟩ := (wellFounded_gt (α := Ideal A)).has_min
    {Q | ∃ b, Q = q b ∧ Q ≤ M} ⟨_, 1, rfl, fun x hx =>
      M.mem_of_dvd (by simpa only [mul_one] using hq.1 hx) haM⟩
  have h0 {c : A} (hc : ∀ x, a ∣ x * c → x ∈ M) (hle : q b ≤ q c) : q c = q b :=
    ((hle.eq_or_lt).resolve_right (hm _ ⟨c, rfl, fun x hx => hc x (hq.1 hx)⟩)).symm
  have h1 {t y : A} (ht : t ∉ M) (h : a ∣ t * y * b) : a ∣ y * b := by
    have := h0 (c := t * b) (fun x hx => (hM.isPrime.mem_or_mem (hb (hq.2 (by
      rwa [← mul_assoc] at hx)))).resolve_right ht) fun x hx => hq.2 (by
        rw [mul_left_comm]; exact (hq.1 hx).mul_left _)
    exact hq.1 (this ▸ hq.2 (by rwa [← mul_assoc, mul_comm y]))
  refine ⟨b, fun h => hM.ne_top ((Ideal.eq_top_iff_one _).2 (hb (hq.2 (h.mul_left 1)))),
    fun x hx => ?_⟩
  have h2 : ∃ n, a ∣ x ^ n * b := by
    by_contra hn
    push Not at hn
    let S : Submonoid A := M.primeCompl ⊔ Submonoid.powers x
    obtain ⟨p, hp, h1p, h2p⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {a}) S (by
      rw [Set.disjoint_left]
      rintro y hy hyS
      obtain ⟨t, ht, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hyS
      exact hn n (h1 ht ((Ideal.mem_span_singleton.1 hy).mul_right b)))
    have hap : a ∈ p := h1p (Ideal.mem_span_singleton_self a)
    have hpM : p ≤ M := fun y hy => by
      by_contra h
      exact Set.disjoint_left.1 h2p hy (Submonoid.mem_sup_left (show y ∈ M.primeCompl from h))
    have := (hp.isMaximal fun h => ha (by rwa [h] at hap)).eq_of_le hM.ne_top hpM
    exact Set.disjoint_left.1 h2p (this ▸ hx)
      (Submonoid.mem_sup_right (Submonoid.mem_powers x))
  classical
  rcases h : Nat.find h2 with _ | n
  · have := Nat.find_spec h2
    rw [h, pow_zero] at this
    exact absurd (hb (hq.2 this)) fun h => hM.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · have h3 := Nat.find_spec h2
    rw [h, pow_succ', mul_assoc] at h3
    have h4 := h0 (c := x ^ n * b) (fun y hy => by
      by_contra ht
      exact Nat.find_min h2 (by rw [h]; exact n.lt_succ_self) (h1 ht (by
            rwa [mul_assoc]))) fun y hy =>
        hq.2 (by rw [mul_left_comm]; exact (hq.1 hy).mul_left _)
    exact hq.1 (h4 ▸ hq.2 h3)

attribute [-instance] FractionalIdeal.semifield in
theorem fracMul : type_of% @FractionalIdeal.coe_ideal_mul_inv := by
  intro A K _ _ _ _ _ I hI
  have h0 : (I : FractionalIdeal A⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hI
  let P := (I : FractionalIdeal A⁰ K)⁻¹
  let J : Ideal A := Submodule.comap (Algebra.linearMap A K)
    (I * P : FractionalIdeal A⁰ K).coeToSubmodule
  refine le_antisymm mul_one_div_le_one (one_le.2 ?_)
  by_contra hn
  obtain ⟨M, hM, hle⟩ := J.exists_le_maximal fun h => hn (by
    have : (1 : A) ∈ J := h ▸ Submodule.mem_top
    rwa [Submodule.mem_comap, Algebra.linearMap_apply, map_one] at this)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have h1 : (1 : K) ∈ P := FractionalIdeal.one_mem_inv_coe_ideal hI
  have hu {y : A} (hy : y ∈ I) {z : K} (hz : z ∈ P) :
      ∃ c ∈ J, algebraMap A K c = algebraMap A K y * z := by
    have h := mul_mem_mul (mem_coeIdeal_of_mem A⁰ hy) hz
    obtain ⟨c, hc⟩ := (mem_one_iff A⁰).1 (mul_one_div_le_one h)
    exact ⟨c, show algebraMap A K c ∈ _ * P from hc ▸ h, hc⟩
  have hi := IsFractionRing.injective A K
  have haJ : a ∈ J := by
    obtain ⟨c, hc, e⟩ := hu ha h1
    rw [mul_one] at e
    exact hi e ▸ hc
  obtain ⟨b, hb, h⟩ := annMax ha0 (hle haJ)
  have ha' : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ hi).2 ha0
  let x := algebraMap A K b / algebraMap A K a
  have hx (z) (hz : z ∈ P) : x * z ∈ P := by
    refine (mem_inv_iff h0).2 fun y hy => ?_
    obtain ⟨y, h', rfl⟩ := (mem_coeIdeal A⁰).1 hy
    obtain ⟨c, hc, e⟩ := hu h' hz
    obtain ⟨d, hd⟩ := h c (hle hc)
    refine (mem_one_iff A⁰).2 ⟨d, ?_⟩
    rw [mul_assoc, mul_comm z]
    erw [← e]
    rw [div_mul_eq_mul_div, ← map_mul, mul_comm b, hd, map_mul, mul_div_cancel_left₀ _ ha']
  have hfg : (AlgHom.range (Polynomial.aeval x : Polynomial A →ₐ[A] K)).toSubmodule.FG := by
    refine Submodule.fg_of_fg_map_injective (LinearMap.mulLeft A (algebraMap A K a))
      (mul_right_injective₀ ha') ?_
    have : Submodule.map (LinearMap.mulLeft A (algebraMap A K a))
        (AlgHom.range (Polynomial.aeval x : Polynomial A →ₐ[A] K)).toSubmodule ≤
          LinearMap.range (Algebra.linearMap A K) := by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      have hz : Polynomial.aeval x p ∈ P := by
        rw [Polynomial.aeval_eq_sum_range]
        refine Submodule.sum_mem P.coeToSubmodule fun i _ => Submodule.smul_mem _ _ ?_
        clear * - hx h1
        induction i with
        | zero => rw [pow_zero]; exact h1
        | succ i ih => rw [pow_succ']; exact hx _ ih
      obtain ⟨c, -, e⟩ := hu ha hz
      exact ⟨c, e⟩
    rw [← Submodule.map_comap_eq_self this]
    exact (IsNoetherian.noetherian _).map _
  have hxi := (mem_integralClosure_iff_mem_fg A K).2 ⟨_, hfg, Polynomial.X, Polynomial.aeval_X x⟩
  rw [IsIntegrallyClosed.integralClosure_eq_bot] at hxi
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hxi
  exact hb ⟨c, hi (by rw [map_mul, hc, mul_div_cancel₀ _ ha'])⟩
end

section
theorem cosThird : type_of% @Real.cos_pi_div_three := by
  have h := Real.cos_three_mul (Real.pi / 3)
  rw [mul_div_cancel₀ Real.pi (three_ne_zero' ℝ), Real.cos_pi] at h
  have p := Real.cos_pos_of_mem_Ioo (x := Real.pi / 3)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have q : (Real.cos (Real.pi / 3) + 1) * (2 * Real.cos (Real.pi / 3) - 1) ^ 2 = 0 := by
    linear_combination (norm := grind only) -h
  have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 q).resolve_left (by positivity))
  linarith
end

section
theorem disjAssoc : type_of% @disjoint_assoc := by
  intro α _ _ a b c
  rw [disjoint_iff_inf_le, disjoint_iff_inf_le, inf_assoc]
theorem disjRight : type_of% @disjoint_right_comm := by
  intro α _ _ a b c
  rw [disjoint_iff_inf_le, disjoint_iff_inf_le, inf_right_comm]
theorem fnMinAdd : type_of% @fn_min_add_fn_max := by
  intro α β _ _ f a b
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]
theorem fnMaxAdd : type_of% @fn_max_add_fn_min := by
  intro α β _ _ f a b
  rw [add_comm, fn_min_add_fn_max]
theorem fnMinMul : type_of% @fn_min_mul_fn_max := by
  intro α β _ _ f a b
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]
theorem fnMaxMul : type_of% @fn_max_mul_fn_min := by
  intro α β _ _ f a b
  rw [mul_comm, fn_min_mul_fn_max]
theorem sqSqrt : type_of% @Real.sq_sqrt' := by
  intro x
  rcases le_total 0 x with h | h
  · rw [Real.sq_sqrt h, max_eq_left h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h, sq, mul_zero]
end

section
open Finset in
theorem cardUI : type_of% @Finset.card_union_add_card_inter := by
  intro α _ s t
  rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint,
    add_right_comm, Finset.card_sdiff_add_card_inter]
theorem imgIns : type_of% @Finset.image_insert := by
  intro α β _ _ f a s
  ext b
  simp only [Finset.mem_image, Finset.mem_insert, or_and_right, exists_or, exists_eq_left,
    eq_comm (a := b)]
theorem iccU : type_of% @Set.Icc_union_Icc' := by
  intro α _ a b c d h₁ h₂
  ext x
  simp only [Set.mem_union, Set.mem_Icc, min_le_iff, le_max_iff]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨.inl h, .inl k⟩
    · exact ⟨.inr h, .inr k⟩
  · rintro ⟨h | h, k | k⟩
    · exact .inl ⟨h, k⟩
    · exact (le_total x b).elim (fun q => .inl ⟨h, q⟩) fun q => .inr ⟨h₁.trans q, k⟩
    · exact (le_total a x).elim (fun q => .inl ⟨q, k⟩) fun q => .inr ⟨h, q.trans h₂⟩
    · exact .inr ⟨h, k⟩
theorem memMap2 : type_of% @Option.mem_map₂_iff := by
  intro α β γ f a b c
  cases a <;> cases b <;> simp [Option.map₂]
theorem swapT : type_of% @Equiv.symm_trans_swap_trans := by
  intro α β _ _ a b e
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def, apply_ite e,
    e.injective.eq_iff]
theorem maxSub : type_of% @max_sub_max_le_max := by
  intro α _ _ _ a b c d
  rw [sub_le_iff_le_add]
  exact max_le ((sub_le_iff_le_add.1 (le_max_left _ _)).trans (add_le_add_right
      (le_max_left _ _) _))
    ((sub_le_iff_le_add.1 (le_max_right _ _)).trans (add_le_add_right (le_max_right _ _) _))
theorem intEven : type_of% @Int.even_add := by
  intro m n
  rw [Int.even_iff, Int.even_iff, Int.even_iff, Int.add_emod]
  rcases Int.emod_two_eq_zero_or_one m with h | h <;>
    rcases Int.emod_two_eq_zero_or_one n with k | k <;> rw [h, k] <;> decide
theorem intPow : type_of% @Int.even_pow := by
  intro m n
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, Int.even_mul, h]; simp; tauto
theorem subSub : type_of% @Nat.sub_sub_right := by
  intro m n k h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, Nat.add_sub_cancel]
theorem powIns : type_of% @Finset.powerset_insert := by
  intro α _ s a
  ext t
  simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h
    by_cases k : a ∈ t
    · exact .inr ⟨t.erase a, Finset.subset_insert_iff.1 h, Finset.insert_erase k⟩
    · exact .inl ((Finset.subset_insert_iff_of_notMem k).1 h)
  · rintro (h | ⟨u, h, rfl⟩)
    · exact h.trans (Finset.subset_insert ..)
    · exact Finset.insert_subset_insert _ h
end

section
theorem embOut : type_of% @Finsupp.embDomain_of_notMem_range := by
  classical
  intro α β M _ f v a h
  by_contra q
  have := Finsupp.mem_support_iff.2 q
  rw [Finsupp.support_embDomain, Finset.mem_map] at this
  obtain ⟨x, -, rfl⟩ := this
  exact h ⟨x, rfl⟩
theorem nodPmap : type_of% @List.Nodup.pmap := by
  intro α β p f l H hf h
  exact List.Pairwise.pmap h H fun a ha b hb q e => q (hf a ha b hb e)
theorem opGeom : type_of% @op_geom_sum₂ := by
  intro R _ x y n
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hj))]
theorem evenXor : type_of% @Nat.even_xor_odd := by
  intro n
  rcases Nat.even_or_odd n with h | h
  · exact .inl ⟨h, Nat.not_odd_iff_even.2 h⟩
  · exact .inr ⟨h, Nat.not_even_iff_odd.2 h⟩
theorem msMem : type_of% @Multiset.mem_sum := by
  intro ι M a s m
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h k => simp only [Finset.sum_cons, Multiset.mem_add, k, Finset.mem_cons,
      or_and_right, exists_or, exists_eq_left]
theorem imgErase : type_of% @Finset.image_erase := by
  intro α β _ _ f hf s a
  ext b
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨h, k⟩, rfl⟩
    exact ⟨hf.ne h, x, k, rfl⟩
  · rintro ⟨h, x, k, rfl⟩
    exact ⟨x, ⟨fun e => h (e ▸ rfl), k⟩, rfl⟩
theorem im2Swap : type_of% @Set.image2_swap := by
  intro α β γ f s t
  ext x
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, h⟩⟩
theorem im2Congr : type_of% @Set.image2_congr := by
  intro α β γ f f' s t h
  ext x
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, h a ha b hb ▸ e⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, (h a ha b hb).trans e⟩⟩
theorem natRange : type_of% @Finset.exists_nat_subset_range := fun s =>
  ⟨s.sup id + 1, fun _ h => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))⟩
theorem rangeSub : type_of% @Finset.range_subset_range := by
  intro n m
  constructor
  · intro h
    by_contra k
    exact Finset.notMem_range_self (h (Finset.mem_range.2 (not_le.1 k)))
  · exact fun h x k => Finset.mem_range.2 ((Finset.mem_range.1 k).trans_le h)
theorem iocInter : type_of% @Set.Ioc_inter_Ioc := by
  intro α _ a b c d
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
  exact and_and_and_comm
theorem map2Assoc : type_of% @Option.map₂_assoc := by
  intro α β γ δ a b c ε ε' f g f' g' h
  cases a <;> cases b <;> cases c <;> simp [Option.map₂, h]
theorem imgInsEq : type_of% @Set.image_insert_eq := by
  intro α β f a s
  ext b
  constructor
  · rintro ⟨x, rfl | h, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x, h, rfl⟩
  · rintro (rfl | ⟨x, h, rfl⟩)
    · exact ⟨a, .inl rfl, rfl⟩
    · exact ⟨x, .inr h, rfl⟩
theorem updComm.{u_1, u_2} : type_of% @Function.update_comm.{u_1, u_2} := by
  intro α _ β a b h v w f
  funext c
  by_cases p : c = a
  · subst p; simp [h]
  · by_cases q : c = b
    · subst q; simp [p]
    · simp [p, q]
theorem mapSwap : type_of% @Function.Injective.map_swap := by
  intro α β _ _ f hf x y z
  simp only [Equiv.swap_apply_def, apply_ite f, hf.eq_iff]
end

section
theorem sLTpw : type_of% @List.sortedLT_iff_pairwise := by
  intro α _ l
  rw [List.sortedLT_iff_strictMono_get, List.pairwise_iff_get]
  rfl
theorem sLEpw : type_of% @List.sortedLE_iff_pairwise := by
  intro α _ l
  rw [List.sortedLE_iff_monotone_get, monotone_iff_forall_lt, List.pairwise_iff_get]
theorem lenErase : type_of% @List.length_eraseP_add_one := by
  intro α p l a h k
  rw [List.length_eraseP_of_mem h k, Nat.sub_add_cancel (List.length_pos_of_mem h)]
theorem imgPre : type_of% @Set.image_preimage_eq_iff := by
  intro α β f s
  exact ⟨fun h => h ▸ Set.image_subset_range .., Set.image_preimage_eq_of_subset⟩
theorem piInter : type_of% @Set.pi_inter_distrib := by
  intro ι α s t t'
  ext x
  exact ⟨fun h => ⟨fun i k => (h i k).1, fun i k => (h i k).2⟩,
    fun h i k => ⟨h.1 i k, h.2 i k⟩⟩
theorem imgCompl : type_of% @Set.image_union_image_compl_eq_range := by
  intro α β s f
  ext x
  constructor
  · rintro (⟨y, -, h⟩ | ⟨y, -, h⟩) <;> exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact (em (y ∈ s)).imp (fun k => ⟨y, k, h⟩) fun k => ⟨y, k, h⟩
theorem imgInterPre : type_of% @Set.image_inter_preimage := by
  intro α β f s t
  ext x
  exact ⟨fun ⟨y, h, e⟩ => ⟨⟨y, h.1, e⟩, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, k⟩ => ⟨y, ⟨h,
      show f y ∈ t from e ▸ k⟩, e⟩⟩
theorem imgPair : type_of% @Set.image_pair := by
  intro α β f a b
  rw [Set.image_insert_eq, Set.image_singleton]
theorem predCard : type_of% @Finset.pred_card_le_card_erase := by
  intro α s a _
  by_cases h : a ∈ s
  · exact (Finset.card_erase_of_mem h).ge
  · exact (Finset.erase_eq_of_notMem h).symm ▸ Nat.sub_le ..
theorem filtSS : type_of% @Finset.filter_ssubset := by
  intro α p _ s
  rw [Finset.ssubset_iff_subset_ne, and_iff_right (Finset.filter_subset p s), Ne,
    Finset.filter_eq_self]
  simp only [not_forall, exists_prop]
theorem maxIff : type_of% @max_eq_iff := by
  intro α _ a b c
  constructor
  · rintro rfl
    exact (le_total b a).imp (fun h => ⟨(max_eq_left h).symm, h⟩)
      fun h => ⟨(max_eq_right h).symm, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact max_eq_left h
    · exact max_eq_right h
theorem minIff : type_of% @min_eq_iff := by
  intro α _ a b c
  constructor
  · rintro rfl
    exact (le_total a b).imp (fun h => ⟨(min_eq_left h).symm, h⟩)
      fun h => ⟨(min_eq_right h).symm, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact min_eq_left h
    · exact min_eq_right h
theorem revInv : type_of% @Polynomial.revAtFun_invol := by
  intro N i
  unfold Polynomial.revAtFun
  by_cases h : i ≤ N
  · rw [if_pos h, if_pos (Nat.sub_le ..), Nat.sub_sub_self h]
  · rw [if_neg h, if_neg h]
theorem eraseU : type_of% @Finset.erase_union_distrib := by
  intro α _ s t a
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, and_or_left]
theorem piCompl : type_of% @Set.pi_inter_compl := by
  intro ι α t s
  ext x
  exact ⟨fun h i _ => (em (i ∈ s)).elim (h.1 i) (h.2 i),
    fun h => ⟨fun i _ => h i trivial, fun i _ => h i trivial⟩⟩
theorem embApp : type_of% @Finsupp.embDomain_apply := by
  intro α β M _ f v b
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    exact Finsupp.embDomain_apply_self ..
  · exact Finsupp.embDomain_of_notMem_range _ _ _ h
theorem piLE : type_of% @sInf_le_iff_forall_lt := by
  intro α _ s a
  refine ⟨fun h b k => ?_, fun h => ?_⟩
  · exact sInf_lt_iff.1 (h.trans_lt k)
  · exact le_of_forall_gt fun c hc => (sInf_lt_iff.2 (h c hc))
end

section
theorem k1 : type_of% @Set.pi_congr := by
  intro ι α s₁ s₂ t₁ t₂ h h'
  subst h
  ext x
  exact forall₂_congr fun i hi => by rw [h' i hi]
theorem k2 : type_of% @Finset.range_add_one := by
  intro n
  ext x
  rw [Finset.mem_insert, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, or_comm]
theorem k3 : type_of% @Set.preimage_swap_prod := by
  intro α β s t
  ext x
  exact and_comm
theorem k4 : type_of% @Finset.insert_subset_iff := by
  intro α _ s t a
  simp only [Finset.subset_iff, Finset.mem_insert, forall_eq_or_imp]
theorem k5 : type_of% @Finset.forall_mem_map := by
  intro α β f s p
  refine ⟨fun h x k => h _ _, fun h y k => ?_⟩
  obtain ⟨x, l, rfl⟩ := Finset.mem_map.1 k
  exact h x l
theorem k6 : type_of% @Set.ssubset_iff_insert := by
  intro α s t
  constructor
  · intro h
    obtain ⟨a, k, l⟩ := Set.exists_of_ssubset h
    exact ⟨a, l, Set.insert_subset k h.1⟩
  · rintro ⟨a, h, k⟩
    exact ⟨(Set.subset_insert ..).trans k, fun q => h (q (k (Set.mem_insert ..)))⟩
theorem k7 : type_of% @Set.forall_mem_image2 := by
  intro α β γ f s t p
  exact ⟨fun h x hx y hy => h _ ⟨x, hx, y, hy, rfl⟩,
    fun h z ⟨x, hx, y, hy, e⟩ => e ▸ h x hx y hy⟩
theorem k8 : type_of% @Equiv.swap_apply_self := by
  intro α _ i j a
  rw [← Equiv.trans_apply, Equiv.swap_swap, Equiv.refl_apply]
theorem k9 : type_of% @Finset.image_singleton := by
  intro α β _ f a
  ext b
  simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]
  exact eq_comm
theorem k10 : type_of% @Set.Ioo_inter_Ioo := by
  intro α _ a b c d
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  exact and_and_and_comm
theorem k11 : type_of% @Set.Ico_inter_Ico := by
  intro α _ a b c d
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ico, max_le_iff, lt_min_iff]
  exact and_and_and_comm
theorem k12 : type_of% @LT.lt.exists_disjoint_Iio_Ioi := by
  intro α _ a b h
  by_cases k : ∃ c, a < c ∧ c < b
  · obtain ⟨c, h, k⟩ := k
    exact ⟨c, h, c, k, fun x p y q => p.trans q⟩
  · exact ⟨b, h, a, h, fun x p y q => (not_lt.1 fun r => k ⟨x, r, p⟩).trans_lt q⟩
theorem k13 : type_of% @Finset.biUnion_singleton := by
  intro α β _ s f
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image, eq_comm]
theorem k14 : type_of% @Finset.coe_map := by
  intro α β f s
  ext b
  exact Finset.mem_map
theorem k15 : type_of% @Finset.biUnion_subset := by
  intro α β _ s t s'
  simp only [Finset.subset_iff, Finset.mem_biUnion]
  exact ⟨fun h x k y l => h ⟨x, k, l⟩, fun h y ⟨x, k, l⟩ => h x k l⟩
theorem k16 : type_of% @Finset.filter_union := by
  intro α p _ _ s t
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, or_and_right]
theorem k17 : type_of% @inf_le_iff := by
  intro α _ a b c
  exact ⟨fun h => (le_total b c).imp (fun k => (inf_eq_left.2 k).ge.trans h)
    fun k => (inf_eq_right.2 k).ge.trans h, fun h => h.elim inf_le_of_left_le inf_le_of_right_le⟩
theorem k18 : type_of% @le_sup_iff := by
  intro α _ a b c
  exact ⟨fun h => (le_total c b).imp (fun k => h.trans (sup_eq_left.2 k).le)
    fun k => h.trans (sup_eq_right.2 k).le, fun h => h.elim le_sup_of_le_left le_sup_of_le_right⟩
theorem k19 : type_of% @Set.singleton_pi := by
  intro ι α i t
  ext x
  simp only [Set.mem_pi, Set.mem_singleton_iff, forall_eq]
  rfl
theorem k20 : type_of% @Finset.eq_singleton_iff_unique_mem := by
  intro α s a
  constructor
  · rintro rfl
    exact ⟨Finset.mem_singleton_self _, fun x => Finset.mem_singleton.1⟩
  · rintro ⟨h, k⟩
    ext x
    rw [Finset.mem_singleton]
    exact ⟨k x, fun e => e ▸ h⟩
theorem k21 : type_of% @Finset.erase_insert_of_ne := by
  intro α _ a b s h
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, and_or_left]
  exact or_congr_left ⟨And.right, fun e => ⟨e ▸ h, e⟩⟩
theorem k22 : type_of% @Set.image_singleton := by
  intro α β f a
  ext x
  exact ⟨fun ⟨y, h, e⟩ => (h ▸ e).symm, fun h => ⟨a, rfl, h.symm⟩⟩
theorem k23 : type_of% @Set.image_preimage_eq_of_subset := by
  intro α β f s h
  ext x
  constructor
  · rintro ⟨y, h, rfl⟩
    exact h
  · intro k
    obtain ⟨y, rfl⟩ := h k
    exact ⟨y, k, rfl⟩
theorem k24 : type_of% @Set.forall_mem_insert := by
  intro α P a s
  exact ⟨fun h => ⟨h a (.inl rfl), fun x k => h x (.inr k)⟩,
    fun h x k => k.elim (fun e => e ▸ h.1) (h.2 x)⟩
theorem k25 : type_of% @SetRel.comp_id := by
  intro α β R
  ext ⟨a, b⟩
  exact ⟨fun ⟨c, h, e⟩ => (show c = b from e) ▸ h, fun h => ⟨b, h, rfl⟩⟩
theorem k26 : type_of% @SetRel.id_comp := by
  intro α β R
  ext ⟨a, b⟩
  exact ⟨fun ⟨c, e, h⟩ => (show a = c from e) ▸ h, fun h => ⟨a, rfl, h⟩⟩
end

section
theorem au1 : type_of% @Equiv.comp_swap_eq_update := by
  intros; aesop
theorem au2 : type_of% @Finset.exists_mem_insert := by
  intros; simp [-_root_.Finset.exists_mem_insert]
theorem au3 : type_of% @Finset.biUnion_singleton_eq_self := by
  intros; ext; simp [-_root_.Finset.biUnion_singleton_eq_self]; done
theorem au4 : type_of% @Set.image_univ := by
  intros; ext; simp [-_root_.Set.image_univ]; done
theorem au5 : type_of% @Equiv.trans_assoc := by
  intros; ext; simp [-_root_.Equiv.trans_assoc]; done
theorem au6 : type_of% @Finset.filter_singleton := by
  intros; aesop
theorem au7 : type_of% @Equiv.permCongr_trans := by
  intros; ext; simp [-_root_.Equiv.permCongr_trans]; done
theorem au8 : type_of% @Finset.forall_mem_cons := by
  intros; simp [-_root_.Finset.forall_mem_cons]
theorem au9 : type_of% @Finset.sdiff_union_of_subset := by
  intros; ext; simp; tauto
theorem au10 : type_of% @Prod.swap_eq_iff_eq_swap := by
  intros; constructor <;> aesop
theorem au11 : type_of% @Finset.singleton_subset_set_iff := by
  intros; simp [-_root_.Finset.singleton_subset_set_iff]
theorem au12 : type_of% @Finset.filter_mem_eq_of_subset := by
  intros; ext; simp; tauto
theorem au13 : type_of% @Finset.card_insert_eq_ite := by
  intros; aesop
theorem au14 : type_of% @Finset.forall_mem_insert := by
  intros; simp [-_root_.Finset.forall_mem_insert]
theorem au15 : type_of% @Finset.coe_empty := by
  intros; simp [-_root_.Finset.coe_empty]
theorem au16 : type_of% @Finset.disjUnion_eq_union := by
  intros; ext; simp [-_root_.Finset.disjUnion_eq_union]; done
theorem au17 : type_of% @apply_ite_left := by
  intros; aesop
theorem au18 : type_of% @Finset.union_inter_cancel_left := by
  intros; ext; simp [-_root_.Finset.union_inter_cancel_left]; tauto
theorem au19 : type_of% @Equiv.symm_trans_self := by
  intros; ext; simp [-_root_.Equiv.symm_trans_self]; done
theorem au20 : type_of% @Finset.union_inter_cancel_right := by
  intros; ext; simp [-_root_.Finset.union_inter_cancel_right]; tauto
theorem au21 : type_of% @Finset.erase_singleton := by
  intros; ext; simp [-_root_.Finset.erase_singleton]; done
theorem au22 : type_of% @Equiv.trans_refl := by
  intros; ext; simp [-_root_.Equiv.trans_refl]; done
theorem au23 : type_of% @Nat.Iio_eq_range := by
  intros; ext; simp [-_root_.Nat.Iio_eq_range]; done
theorem au24 : type_of% @Finset.erase_cons := by
  intros; simp_all [-_root_.Finset.erase_cons]
theorem au25 : type_of% @Set.image_empty := by
  intros; ext; simp [-_root_.Set.image_empty]; done
theorem au26 : type_of% @Finset.erase_insert := by
  intros; simp_all [-_root_.Finset.erase_insert]
theorem au27 : type_of% @Finset.coe_insert := by
  intros; ext; simp [-_root_.Finset.coe_insert]; done
theorem au28 : type_of% @Finset.filter_mem_eq_inter := by
  intros; ext; simp [-_root_.Finset.filter_mem_eq_inter]; done
theorem au29 : type_of% @Finset.sdiff_eq_filter := by
  intros; ext; simp [-_root_.Finset.sdiff_eq_filter]; done
theorem au30 : type_of% @Finset.notMem_range_self := by
  intros; simp [-_root_.Finset.notMem_range_self]
theorem au31 : type_of% @Int.natCast_ne_zero := by
  intros; simp [-_root_.Int.natCast_ne_zero]
end

section
theorem j2 : type_of% @Nat.mod_add_mod_eq := by
  intro a b c
  rw [Nat.add_mod]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]; rfl
  · rcases c.eq_zero_or_pos with rfl | p
    · rw [Nat.mod_zero, Nat.mod_zero, Nat.mod_zero, Nat.add_zero]
    · have k := not_lt.1 h
      rw [Nat.mod_eq_sub_mod k, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add k
        (Nat.add_lt_add (Nat.mod_lt a p) (Nat.mod_lt b p))), Nat.sub_add_cancel k]
theorem j3 : type_of% @Nat.sub_lt_sub_iff_right := fun h =>
  ⟨fun k => Nat.lt_of_not_le fun q => Nat.not_lt.2 (Nat.sub_le_sub_right q _) k,
    Nat.sub_lt_sub_right h⟩
theorem j4 : type_of% @Nat.div_mul_self_eq_mod_sub_self := fun {x k} =>
  Nat.eq_sub_of_add_eq (Nat.div_add_mod' x k)
theorem j5 : type_of% @Nat.succ_div_of_not_dvd := by
  intro a b h
  rcases b.eq_zero_or_pos with rfl | p
  · rw [Nat.div_zero, Nat.div_zero]
  · refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).2 ?_))
      (Nat.div_le_div_right (Nat.le_succ a))
    exact lt_of_le_of_ne ((Nat.div_lt_iff_lt_mul p).1 (Nat.lt_succ_self _))
      fun e => h (e ▸ Nat.dvd_mul_left ..)
theorem j6 : type_of% @Nat.div_le_iff_le_mul := by
  intro k x y h
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul, Nat.lt_iff_le_pred
    (Nat.add_pos_right _ h)]
theorem j7 : type_of% @DFinsupp.zipWith_single_single := by
  intro ι β β₁ β₂ _ _ _ _ f hf i b₁ b₂
  ext j
  rw [DFinsupp.zipWith_apply]
  by_cases h : i = j
  · subst h
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne (Ne.symm h), DFinsupp.single_eq_of_ne (Ne.symm h),
        DFinsupp.single_eq_of_ne (Ne.symm h), hf]
theorem j8 : type_of% @WithBot.lt_def := by
  intro α _ x y
  cases x <;> cases y <;> simp
theorem j9 : type_of% @WithBot.le_def := by
  intro α _ x y
  cases x <;> cases y <;> simp
theorem j10 : type_of% @Nat.choose_mul := by
  intro n k s h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases lt_or_ge n (s + a) with q | q
  · rcases lt_or_ge n s with r | r
    · rw [Nat.choose_eq_zero_of_lt q, Nat.choose_eq_zero_of_lt r, Nat.zero_mul, Nat.zero_mul]
    · rw [Nat.choose_eq_zero_of_lt q, Nat.add_sub_cancel_left, Nat.choose_eq_zero_of_lt
        ((Nat.sub_lt_iff_lt_add' r).2 q), Nat.zero_mul, Nat.mul_zero]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le q
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (s + a) b
  have h2 := Nat.add_choose_mul_factorial_mul_factorial s a
  have h3 := Nat.add_choose_mul_factorial_mul_factorial s (a + b)
  have h4 := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.choose_symm_add] at h1 h2 h3 h4
  rw [← add_assoc] at h3
  rw [Nat.add_sub_cancel_left, add_assoc, Nat.add_sub_cancel_left, ← add_assoc]
  refine Nat.mul_right_cancel (Nat.mul_pos (Nat.mul_pos s.factorial_pos a.factorial_pos)
    b.factorial_pos) ?_
  grind only
end

end ShortFLT.Library
