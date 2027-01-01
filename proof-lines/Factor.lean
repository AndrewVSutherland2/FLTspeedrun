import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.FLT.Basic

/-! # A three-gap sieve for the small solutions of Fermat's equation

The gaps `x + y`, `z - x` and `z - y` of a primitive solution are pth powers,
except for a possible factor of `p` in the denominator. For a gap `d`, its root
`k` satisfies `k^p ≤ p*d < 2*z*p`. Thus `z^p < 2^75` bounds `k` by a small
number even when `z` itself can be as large as 32767.
-/

private def limit : ℕ → ℕ
  | 5 => 13
  | 7 => 6
  | _ => 3

private def gap p k := k^p / if p ∣ k then p else 1

/-- The first inequality certifies the root cutoffs. For the three gaps `u,v,w`,
the reconstructed coordinates `u+w-v`, `u+v-w`, `u+v+w` are `2*x`, `2*y`, `2*z`.
The kernel checks at most `13^3` triples for any exponent. -/
private theorem table : ∀ i : Fin 75, 5 ≤ i.val → i.val.Prime →
    let p := i.val
    2^p * 2^75 * p^p ≤ (limit p ^ p)^p ∧
    ∀ a b c : Fin (limit p),
      let u := gap p a.val
      let v := gap p b.val
      let w := gap p c.val
      v < u+w → w < u+v → (u+w-v)^p + (u+v-w)^p ≠ (u+v+w)^p := by decide +kernel

/-- In `a^p - b^p = c^p`, take the part of `c` supported on primes dividing `a-b`.
Raising it to `p` recovers the difference, with one extra `p` in the ramified case. -/
private theorem small_gap {a b : ℤ} {c d p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : 0 < c) (hd : 0 < d) (e : a - b = d) (he : a^p - b^p = c^p)
    (cop : IsCoprime a b) (small : d * p < limit p^p) :
    ∃ k : Fin (limit p), d = gap p k.val := by
  let r := if p ∣ d then p else 1
  have hr : 0 < r ∧ r ≤ p ∧ r ∣ d := by
    by_cases hpd : p ∣ d <;> simp [r, hpd, hp.pos, hp.one_le]
  let k := ∏ q ∈ (d*r).primeFactors, q ^ c.factorization q
  have power : d*r = k^p := by
    rw [← Finset.prod_pow]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (mul_pos hd hr.1).ne']
    refine Finset.prod_congr rfl fun q hq =>
        (Nat.mem_primeFactors.mp hq).elim fun hq ⟨hdiv, _⟩ => ?_
    have hqd := (hq.dvd_mul.mp hdiv).elim id (·.trans hr.2.2)
    have hab := e ▸ Nat.cast_dvd_cast hqd
    have h := Nat.prime_iff_prime_int.mp hq
    have ha : ¬ (q:ℤ) ∣ a := fun t => h.not_isUnit
      (cop.isUnit_of_dvd' t ((dvd_iff_dvd_of_dvd_sub hab).mp t))
    have hv (n : ℕ) (hn : 0 < n) : (n.factorization q) = emultiplicity (q:ℤ) n := by
      have : Fact q.Prime := ⟨hq⟩
      rw [Int.natCast_emultiplicity, Nat.factorization_def _ hq,
        multiplicity_eq_emultiplicity hn.ne']
    rw [← pow_mul, mul_comm (c.factorization q), Nat.factorization_mul hd.ne' hr.1.ne',
      add_apply]
    refine congrArg (q ^ ·) <| Nat.cast_injective (R := ℕ∞) ?_
    rw [Nat.cast_add, Nat.cast_mul, hv d hd, hv c hc, ← emultiplicity_pow h, he.symm, e.symm]
    -- Lifting the exponent contributes one extra factor only at `q = p`.
    by_cases eq : q = p
    · subst q
      simp [emultiplicity_pow_prime_sub_pow_prime h ho hab ha, r, hqd, hp.factorization_self]
    · have hn := mt (Nat.prime_dvd_prime_iff_eq hq hp).mp eq
      have hnr : ¬ q ∣ r := by grind [hq.not_dvd_one]
      rw [emultiplicity_pow_sub_pow_of_prime h hab ha (mt Int.ofNat_dvd.mp hn),
        Nat.factorization_eq_zero_of_not_dvd hnr, Nat.cast_zero, add_zero]
  have hk := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp
    (power ▸ (Nat.mul_le_mul_left d hr.2.1).trans_lt small)
  have hpdiv : p ∣ k ↔ p ∣ d := by
    have kpow : p ∣ k^p ↔ p ∣ k := .intro hp.dvd_of_dvd_pow fun t => dvd_pow t hp.ne_zero
    simpa only [kpow.symm, power.symm, hp.dvd_mul] using ⟨fun t => t.elim id (·.trans hr.2.2), .inl⟩
  exact ⟨⟨k, hk⟩, by rw [gap, ← power, if_congr hpdiv rfl rfl, Nat.mul_div_cancel _ hr.1]⟩

/-- One bounded check for every remaining odd prime exponent. -/
theorem no_small_fermat {x y z p : ℕ} : 0 < x → 0 < y → p.Prime → 5 ≤ p → x^p + y^p = z^p → z^p
    < 2^75 → (x^p).Coprime (y^p) → False :=
  fun hx hy hp h5 eq small cop => by
    have xz : x < z := lt_of_pow_lt_pow_left p (by grind)
    have yz : y < z := lt_of_pow_lt_pow_left p (by grind)
    have lim : p < 75 := by
      by_contra! h'
      exact small.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two h').trans
        (Nat.pow_le_pow_left (by omega) p))
    obtain ⟨hr, test⟩ := table ⟨p,lim⟩ h5 hp
    have lt (d) (hd : d < 2*z) : d * p < limit p ^ p := by
      refine (Nat.pow_lt_pow_iff_left hp.ne_zero).mp <| lt_of_lt_of_le ?_ hr
      rw [mul_pow]
      gcongr
      exact (Nat.pow_lt_pow_left hd hp.ne_zero).trans_le
        (mul_pow 2 z p ▸ Nat.mul_le_mul_left _ small.le)
    have ho := hp.odd_of_ne_two (by omega)
    have e : x^p + y^p = (z:ℤ)^p := mod_cast eq
    have cz : (z^p).Coprime (x^p) ∧ (z^p).Coprime (y^p) := by
      rw [eq.symm, Nat.coprime_self_add_left, Nat.coprime_add_self_left]
      exact .intro cop.symm cop
    simp only [Nat.coprime_pow_left_iff hp.pos, Nat.coprime_pow_right_iff hp.pos] at cop cz
    obtain ⟨a, ha⟩ := small_gap hp ho (hx.trans xz) (add_pos hx hy)
      (by grind) (by rw [ho.neg_pow, sub_neg_eq_add, e]) cop.isCoprime.neg_right (lt _ (by omega))
    obtain ⟨b, hb⟩ := small_gap hp ho hy (Nat.sub_pos_of_lt xz) (Int.ofNat_sub xz.le).symm
      (e ▸ add_sub_cancel_left ..) cz.1.isCoprime (lt _ (by omega))
    obtain ⟨c, hc⟩ := small_gap hp ho hx (Nat.sub_pos_of_lt yz) (Int.ofNat_sub yz.le).symm
      (e ▸ add_sub_cancel_right ..) cz.2.isCoprime (lt _ (by omega))
    exact (ha.symm ▸ hb.symm ▸ hc.symm ▸ test a b c) (by omega) (by omega) <| by
      rw [show x+y+(z-y)-(z-x) = 2*x by omega, show x+y+(z-x)-(z-y) = 2*y by omega,
        show x+y+(z-x)+(z-y) = 2*z by omega, mul_pow, mul_pow, mul_pow, ← mul_add, eq]
