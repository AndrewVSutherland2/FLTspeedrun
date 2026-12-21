import Mathlib.Algebra.Colimit.TensorProduct
import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.Filtration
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

/-- Near a positive point the square root is `exp (log y / 2)`, which is analytic. -/
theorem dsqrt : type_of% @Real.deriv_sqrt_aux := by
  intro x hx
  rcases hx.lt_or_gt with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, mul_zero, div_zero]
    have := (gt_mem_nhds hx).mono fun x hx => Real.sqrt_eq_zero_of_nonpos (le_of_lt hx)
    exact ⟨(hasStrictDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (EventuallyEq.symm this),
      fun n => contDiffAt_const.congr_of_eventuallyEq this⟩
  · have h : (√·) =ᶠ[𝓝 x] fun y => Real.exp (Real.log y * (1/2)) :=
      (lt_mem_nhds hx).mono fun y hy => (Real.sqrt_eq_rpow y).trans (Real.rpow_def_of_pos hy _)
    refine ⟨?_, fun n => ContDiffAt.congr_of_eventuallyEq (AnalyticAt.contDiffAt
      (analyticAt_rexp.comp ((analyticAt_log hx).mul analyticAt_const))) h⟩
    have := ((Real.hasStrictDerivAt_exp _).comp x
      ((Real.hasStrictDerivAt_log hx.ne').mul_const (1/2))).congr_of_eventuallyEq h.symm
    refine this.congr_deriv ?_
    have e : √x = Real.exp (Real.log x * (1/2)) := h.self_of_nhds
    rw [← e, mul_comm 2, ← div_div, one_div (√x), ← mul_assoc, mul_one_div]
    congr 1
    nth_rw 2 [← Real.mul_self_sqrt hx.le]
    rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.2 hx).ne']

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
/-- The norm of a nonvanishing function is the square root of an inner product. -/
theorem dnormf : type_of% @DifferentiableAt.norm := by
  intro 𝕜 E _ _ _ _ G _ _ f x hf h0
  have := (RCLike.reCLM.differentiableAt.comp x (hf.inner 𝕜 hf)).sqrt fun h =>
    h0 (by simpa using h)
  exact this.congr_of_eventuallyEq (.of_forall fun y => norm_eq_sqrt_re_inner _)
/-- Nakayama's lemma: an idempotent proper ideal of a Noetherian local ring vanishes. -/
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
/-- If every fibre were finite, the domain would embed in the codomain times `ℕ`. -/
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
/-- The splitting lemma, proved as a cycle: section, retraction, isomorphism. -/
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
/-- Subtract `v 0` times each column from the next and expand along the first row. -/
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
open MeasureTheory AddCircle
/-- The sum of the series and `f` differ by a function orthogonal to every monomial. The
monomials span a dense subspace, so the difference is orthogonal to itself. -/
theorem fsum : type_of% @hasSum_fourier_series_of_summable := by
  intro T hT f h
  have hi (g : C(AddCircle T, ℂ)) : Integrable g haarAddCircle :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let I : C(AddCircle T, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g => ∫ t, g t ∂haarAddCircle
      map_add' := fun a b => integral_add (hi a) (hi b)
      map_smul' := fun c a => integral_smul c _ } 1 fun g =>
        (norm_integral_le_of_norm_le_const (.of_forall g.norm_coe_le_norm)).trans_eq
          (by rw [probReal_univ, mul_one, one_mul])
  obtain ⟨S, hS⟩ : Summable fun i => fourierCoeff f i • (fourier i : C(AddCircle T, ℂ)) :=
    .of_norm (by simpa only [norm_smul, fourier_norm, mul_one] using h.norm)
  have o (n i : ℤ) (hn : i ≠ n) : I (fourier (-n) * fourier i) = 0 := by
    have : fourier (-n) * fourier i = (fourier (-n + i) : C(AddCircle T, ℂ)) :=
      ContinuousMap.ext fun _ => fourier_add.symm
    rw [this]
    exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index
      (fun h => hn (neg_add_eq_zero.1 h).symm) hT.elim)
  have k (n : ℤ) : I (fourier (-n) * (f - S)) = 0 := by
    have h1 := (hS.mul_left (fourier (-n))).mapL I
    have h2 := h1.unique (hasSum_single n fun i hn => by
      rw [mul_smul_comm, map_smul, o n i hn, smul_zero])
    have h3 : fourier (-n) * fourier n = (1 : C(AddCircle T, ℂ)) :=
      ContinuousMap.ext fun _ => by
        rw [ContinuousMap.mul_apply, ← fourier_add, neg_add_cancel, fourier_zero,
            ContinuousMap.one_apply]
    have h4 : I 1 = 1 := (integral_const (1 : ℂ)).trans (by rw [probReal_univ, one_smul])
    rw [mul_smul_comm, map_smul, h3, h4, smul_eq_mul, mul_one] at h2
    rw [mul_sub, map_sub, h2]
    exact sub_self _
  let J := I.comp ((ContinuousLinearMap.mul ℂ C(AddCircle T, ℂ)).flip (f - S))
  have hJ : (⊤ : Submodule ℂ C(AddCircle T, ℂ)) ≤ J.ker := by
    rw [← span_fourier_closure_eq_top]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) J.isClosed_ker
    rintro _ ⟨n, rfl⟩
    have := k (-n)
    rwa [neg_neg] at this
  have h5 : I (star (f - S) * (f - S)) = 0 := hJ (Submodule.mem_top (x := star (f - S)))
  have h6 : ∫ t, ‖(f - S) t‖ ^ 2 ∂haarAddCircle = 0 := by
    refine Complex.ofReal_injective ((integral_ofReal (𝕜 := ℂ)).symm.trans ((integral_congr_ae
        (.of_forall fun t => ?_)).trans h5))
    exact (Complex.ofReal_pow _ _).trans (Complex.conj_mul' _).symm
  have h7 := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _)
    (((f - S).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))).1 h6
  have h8 := (Continuous.ae_eq_iff_eq _ ((f - S).continuous.norm.pow 2) continuous_const).1 h7
  have h9 : f = S := ContinuousMap.ext fun t =>
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h8 t)))
  exact h9 ▸ hS
end

section
open TensorProduct
/-- Map a tensor to the family of its images over all large finitely generated submodules,
taken up to equality from some point on. This map is balanced, so equal tensors have
eventually equal families. -/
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

end ShortFLT.Library
