import Mathlib.Algebra.Colimit.TensorProduct
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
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
      have : 3*(v^2+3*w^2) = 2*g+1 := by linear_combination (norm := grind only) hg
      lia)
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
theorem pyt {a b c : ℤ} (h : a^2+b^2 = c^2) (hc : IsCoprime a b) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (h0 : 0 < c) :
    ∃ p q, IsCoprime p q ∧ a = p^2-q^2 ∧ b = 2*p*q ∧ c = p^2+q^2 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = 2*d := ⟨b/2, by lia⟩
  have c2 : c % 2 = 1 := by
    have e2 := (even_two_mul d).pow_of_ne_zero two_ne_zero
    have : Odd (c^2) := h ▸ (Int.odd_iff.2 ha).pow.add_even e2
    exact Int.odd_iff.1 ((Int.odd_pow' two_ne_zero).1 this)
  obtain ⟨Q, rfl⟩ : ∃ Q, c = a + 2*Q := ⟨(c-a)/2, by lia⟩
  have e : (a+Q)*Q = d^2 := mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (by
        linear_combination (norm := grind only) -h)
  have cp : IsCoprime (a+Q) Q := by
    have : IsCoprime a (d^2) := IsCoprime.pow_right (hc.of_mul_right_right)
    obtain ⟨i, j, hij⟩ := this
    exact ⟨i+j*Q, -i, by linear_combination (norm := grind only) hij + j*e⟩
  have hs : 0 ≤ (a+Q)*Q := e ▸ sq_nonneg d
  have f1 : 0 ≤ a+Q := by
    by_contra H; exact (mul_neg_of_neg_of_pos (by lia) (by lia)).not_ge hs
  have f2 : 0 ≤ Q := by
    by_contra H; exact (mul_neg_of_pos_of_neg (by lia) (by lia)).not_ge hs
  obtain ⟨p, hp⟩ : ∃ p, a+Q = p^2 := by
    obtain ⟨p, hp | hp⟩ := Int.sq_of_isCoprime cp e
    · exact ⟨p, hp⟩
    · exact ⟨0, by have := sq_nonneg p; lia⟩
  obtain ⟨q, hq⟩ : ∃ q, Q = q^2 := by
    obtain ⟨p, hp | hp⟩ := Int.sq_of_isCoprime cp.symm (by rw [mul_comm]; exact e)
    · exact ⟨p, hp⟩
    · exact ⟨0, by have := sq_nonneg p; lia⟩
  have cq : IsCoprime p q := by rw [hp, hq] at cp; exact (IsCoprime.pow_iff two_pos two_pos).1 cp
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.1 (show d^2 = (p*q)^2 by rw [← e, hp, hq]; ring)
  · exact ⟨p, q, cq, by linear_combination (norm := grind only) hp-hq, by
          linear_combination (norm := grind only) 2*h, by
            linear_combination (norm := grind only) hp+hq⟩
  · exact ⟨p, -q, cq.neg_right, by linear_combination (norm := grind only) hp-hq, by
          linear_combination (norm := grind only) 2*h, by
            linear_combination (norm := grind only) hp+hq⟩

theorem D4 (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → IsCoprime x y → x % 2 = 1 → y % 2 = 0 → y ≠ 0 →
    0 < z →
    x^4+y^4 ≠ z^2 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x y z hn hc hx hy h0 hz h
  have od : ∀ x : ℤ, x % 2 = 1 → x^2 % 4 = 1 := by
    intro x h; obtain ⟨g, rfl⟩ : ∃ g, x = 2*g+1 := ⟨x/2, by lia⟩
    have : (2*g+1)^2 = 4*(g^2+g)+1 := by ring
    lia
  obtain ⟨y, rfl⟩ : ∃ d, y = 2*d := ⟨y/2, by lia⟩
  have ev : ∀ y : ℤ, (2*y)^2 = 4*y^2 := fun y => by ring
  obtain ⟨p, q, hpq, h1, h2, h3⟩ := pyt (a := x^2) (b := (2*y)^2) (c := z) (by
        linear_combination (norm := grind only) h) hc.pow
    (by have := od x hx; lia) (by rw [ev]; lia) hz
  have q2 : q % 2 = 0 := by
    by_contra H
    have a1 := od q (by lia); have a2 := od x hx
    obtain h | h : p % 2 = 0 ∨ p % 2 = 1 := by lia
    · obtain ⟨g, rfl⟩ : ∃ d, p = 2*d := ⟨p/2, by lia⟩
      rw [ev] at h1; lia
    · have := od p h; lia
  have y0 : y ≠ 0 := by rintro rfl; exact h0 rfl
  have p0 : p ≠ 0 := by rintro rfl; exact y0 (by simpa using h2)
  have q0 : q ≠ 0 := by rintro rfl; exact y0 (by simpa using h2)
  obtain ⟨m, n, hmn, e1, e2, e3⟩ := pyt (a := x) (b := q) (c := |p|) (by
        rw [sq_abs]; linear_combination (norm := grind only) h1)
    (by obtain ⟨i, j, hij⟩ := hpq.pow_left (m := 2)
        exact ⟨i*x, j+i*q, by linear_combination (norm := grind only) hij + i*h1⟩) hx q2
            (abs_pos.2 p0)
  have co : IsCoprime (m*n) (m^2+n^2) := by
    have a1 : IsCoprime m (m^2+n^2) := by
      obtain ⟨i, j, hij⟩ := hmn.pow_right (n := 2); exact ⟨i-j*m, j, by
            linear_combination (norm := grind only) hij⟩
    have a2 : IsCoprime n (m^2+n^2) := by
      obtain ⟨i, j, hij⟩ := hmn.pow_left (m := 2); exact ⟨j-i*n, i, by
            linear_combination (norm := grind only) hij⟩
    exact a1.mul_left a2
  have sg : ∃ t, m*n*(m^2+n^2) = t ∧ (t = y^2 ∨ t = -y^2) := by
    refine ⟨_, rfl, ?_⟩
    rw [← e3]
    obtain h | h := abs_choice p <;> rw [h]
    · left; exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (by
            linear_combination (norm := grind only) -h2 - 2*p*e2)
    · right; exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (by
            linear_combination (norm := grind only) h2 + 2*p*e2)
  have sq' : ∀ a b : ℤ, IsCoprime a b → (∃ y, a*b = y^2 ∨ a*b = -y^2) → ∃ c, a^2 = c^4 ∧
      (a = c^2 ∨ a = -c^2) := by
    rintro a b h ⟨y, e | e⟩
    · obtain ⟨c, h⟩ := Int.sq_of_isCoprime h e
      exact ⟨c, by obtain rfl | rfl := h <;> grind only, h⟩
    · obtain ⟨c, h⟩ := Int.sq_of_isCoprime h.neg_right (c := y) (by
            linear_combination (norm := grind only) -e)
      exact ⟨c, by obtain rfl | rfl := h <;> grind only, h⟩
  obtain ⟨w, hw, hw'⟩ := sq' _ _ co (by obtain ⟨t, a, b⟩ := sg; exact ⟨y, by rwa [a]⟩)
  obtain ⟨r, hr, hr'⟩ := sq' _ _ co.symm (by obtain ⟨t, a, b⟩ := sg; exact ⟨y, by
        rwa [mul_comm, a]⟩)
  have cmn : ∃ y, m*n = y^2 ∨ m*n = -y^2 := ⟨w, hw'⟩
  obtain ⟨i, hi, hi'⟩ := sq' m n hmn cmn
  obtain ⟨j, hj, hj'⟩ := sq' n m hmn.symm (by rwa [mul_comm])
  have mp : 0 < m^2+n^2 := e3 ▸ abs_pos.2 p0
  have hr2 : m^2+n^2 = r^2 := by
    obtain h | h := hr'
    · exact h
    · have := sq_nonneg r; lia
  have mz : m^2+n^2 < z := by
    have : (m^2+n^2)^2 = p^2 := by rw [← e3, sq_abs]
    have := sq_pos_of_ne_zero q0
    have : m^2+n^2 ≤ (m^2+n^2)^2 := le_self_pow₀ (Int.add_one_le_iff.2 mp) two_ne_zero
    grind only
  have r0 : r ≠ 0 := by rintro rfl; simp [hr2] at mp
  have rl : |r| < z := by
    have h1 : |r| ≤ |r|^2 := le_self_pow₀ (Int.add_one_le_iff.2 (abs_pos.2 r0)) two_ne_zero
    rw [sq_abs, ← hr2] at h1
    exact h1.trans_lt mz
  have fin : ∀ i j : ℤ, IsCoprime i j → i % 2 = 1 → j % 2 = 0 → j ≠ 0 → i^4+j^4 = r^2 → False := by
    intro i j a b c d e
    exact ih _ (hn ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg r) rl) i j |r| rfl a b c d
        (abs_pos.2 r0) (by rw [sq_abs]; exact e)
  have cij : IsCoprime i j := by
    have := hmn.pow (m := 2) (n := 2); rw [hi, hj] at this
    exact (IsCoprime.pow_iff four_pos four_pos).1 this
  have par : ∀ m i : ℤ, (m = i^2 ∨ m = -i^2) → (m % 2 = i % 2) := by
    intro m i h
    obtain ⟨k, hk⟩ : ∃ k, i*(i-1) = 2*k := (Int.even_mul_pred_self i).two_dvd
    obtain rfl | rfl := h
    · have : i^2 = 2*k+i := by linear_combination (norm := grind only) hk
      lia
    · have : i^2 = 2*k+i := by linear_combination (norm := grind only) hk
      lia
  have pm := par m m; have pi := par m i hi'; have pj := par n j hj'
  have hm0 : m ≠ 0 := by rintro rfl; exact q0 (by rw [e2]; ring)
  have hn0 : n ≠ 0 := by rintro rfl; exact q0 (by rw [e2]; ring)
  have i0 : i ≠ 0 := by rintro rfl; exact hm0 (by obtain h | h := hi' <;> rw [h] <;> rfl)
  have j0 : j ≠ 0 := by rintro rfl; exact hn0 (by obtain h | h := hj' <;> rw [h] <;> rfl)
  have p1 := par (m^2) m (.inl rfl); have p2 := par (n^2) n (.inl rfl)
  obtain h | h : j % 2 = 0 ∨ j % 2 = 1 := by lia
  · exact fin i j cij (by lia) h j0 (by rw [← hi, ← hj, hr2])
  · exact fin j i cij.symm h (by lia) i0 (by rw [← hi, ← hj, add_comm, hr2])

theorem flt4 : FermatLastTheoremFor 4 := by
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
  obtain ⟨c', rfl⟩ : (d:ℤ) ∣ c := (Int.pow_dvd_pow_iff four_ne_zero).1 ⟨a'^4+b'^4, by
        rw [← h]; ring⟩
  have h' : a'^4 + b'^4 = (c'^2)^2 := mul_left_cancel₀ (pow_ne_zero 4 (left_ne_zero_of_mul ha)) (by
        linear_combination (norm := grind only) h)
  have c0 : 0 < c'^2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hc)
  have od : ∀ x : ℤ, x % 2 = 1 → ∃ g, x^4 = 4*g+1 := by
    intro x h; obtain ⟨g, rfl⟩ : ∃ g, x = 2*g+1 := ⟨x/2, by lia⟩
    exact ⟨4*g^4+8*g^3+6*g^2+2*g, by grind only⟩
  obtain h1 | h1 : a' % 2 = 0 ∨ a' % 2 = 1 := by lia
  · have h2 : b' % 2 = 1 := by
      by_contra H
      obtain ⟨p, rfl⟩ : ∃ p, a' = 2*p := ⟨a'/2, by lia⟩
      obtain ⟨q, rfl⟩ : ∃ q, b' = 2*q := ⟨b'/2, by lia⟩
      obtain ⟨i, j, hij⟩ := hco
      have : 2*(i*p+j*q) = 1 := by linear_combination (norm := grind only) hij
      lia
    exact D4 _ b' a' _ rfl hco.symm h2 h1 (right_ne_zero_of_mul ha) c0 (by
          linear_combination (norm := grind only) h')
  · obtain h2 | h2 : b' % 2 = 0 ∨ b' % 2 = 1 := by lia
    · exact D4 _ a' b' _ rfl hco h1 h2 (right_ne_zero_of_mul hb) c0 h'
    · obtain ⟨g, hg⟩ := od _ h1; obtain ⟨k, hk⟩ := od _ h2
      obtain h3 | h3 : c' % 2 = 0 ∨ c' % 2 = 1 := by lia
      · obtain ⟨p, rfl⟩ : ∃ p, c' = 2*p := ⟨c'/2, by lia⟩
        have : 4*g+1+(4*k+1) = 4*(4*p^4) := by rw [← hg, ← hk, h']; grind only
        lia
      · obtain ⟨l, hl⟩ := od _ h3
        have : 4*g+1+(4*k+1) = 4*l+1 := by rw [← hg, ← hk, h', ← hl]; grind only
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
/-- The derivative is continuous, so it is a strict derivative. -/
theorem sexp : type_of% @Complex.hasStrictDerivAt_exp := fun _ =>
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall Complex.hasDerivAt_exp)
    Complex.continuous_exp.continuousAt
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

end ShortFLT.Library
