import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-! An elementary sieve for the remaining small solutions of Fermat's equation. -/

/-- Divide by y^p modulo q. Every nonzero pth power then has nth power 1. -/
private theorem auxiliary {x y z p : ℕ} (eq : x^p + y^p = z^p) (n : ℕ) (hq : (p*n+1).Prime)
    (test : ∀ a : Fin (p*n+1), (a.val^p+1)^n % (p*n+1) = 1 → a.val = 0) :
    p*n+1 ∣ x ∨ p*n+1 ∣ y ∨ p*n+1 ∣ z := by
  let : Fact (p*n+1).Prime := ⟨hq⟩
  let : Fact (1 < p*n+1) := ⟨hq.one_lt⟩
  by_contra! h
  simp only [← ZMod.natCast_eq_zero_iff] at h
  obtain ⟨hx,hy,hz⟩ := h
  apply div_ne_zero hx hy
  apply (ZMod.val_eq_zero _).mp
  refine test ⟨_, ZMod.val_lt ((x:ZMod (p*n+1)) / (y:ZMod (p*n+1)))⟩ ?_
  dsimp only
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, ZMod.natCast_zmod_val]
  refine (congrArg ZMod.val ?_).trans (ZMod.val_one (p*n+1))
  rw [div_pow, div_add_one (pow_ne_zero p hy), ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_add, eq, Nat.cast_pow, Nat.cast_pow, ← div_pow, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hz hy)

/-- For prime exponents at least 11, a single auxiliary prime suffices. -/
private def index : ℕ → ℕ
  | 11 => 86
  | 13 | 19 | 31 => 10
  | 17 | 71 => 8
  | 37 | 43 | 67 | 73 | 79 => 4
  | 47 | 59 => 14
  | 61 => 16
  | _ => 2

set_option maxHeartbeats 1600000 in
private theorem table : ∀ i : Fin 85, 11 ≤ i.val → i.val.Prime →
    let p := i.val
    let n := index p
    (p*n+1).Prime ∧ (∀ a : Fin (p*n+1), (a.val^p+1)^n % (p*n+1) = 1 → a.val = 0) ∧
      2^85 ≤ (p*n+1)^p := by decide +kernel

/- For exponents 5 and 7 the auxiliary prime can be smaller than the bases.
For each pth root of unity modulo q, give a small fraction v/u lifting it
modulo q^p. A second modulus r rules out v^p - u^p being a nonzero pth power. -/
private def fifthLine : ℕ → ℤ × ℤ
  | 36 => (7111, 24504)
  | 84 => (64081, -6657)
  | 87 => (24504, 7111)
  | 95 => (6657, -64081)
  | _  => (1, 1)

private def seventhLine : ℕ → ℤ × ℤ
  | 7  => (11431, -69014)
  | 16 => (35916, -54499)
  | 20 => (54499, -35916)
  | 23 => (57933, -73606)
  | 24 => (73606, -57933)
  | 25 => (69014, -11431)
  | _  => (1, 1)

private abbrev Lines (p q r : ℕ) [NeZero q] (line : ℕ → ℤ × ℤ) :=
  ∀ t : ZMod q, t^p = 1 →
    let (u,v) := line t.val
    (u : ZMod q) * t = v ∧ (v : ZMod q) ≠ 0 ∧
    v^p ≡ u^p [ZMOD (q:ℤ)^p] ∧ (u.natAbs + v.natAbs) * 131072 < q^p ∧
    ∀ k : ZMod r, k^p = (↑(v^p - u^p : ℤ) : ZMod r) → v = u

private theorem on_line {p q r : ℕ} [Fact q.Prime] (hp : p ≠ 0) (hn : ¬q ∣ p)
    {line : ℕ → ℤ × ℤ} (test : Lines p q r line)
    {a b c : ℤ} (ha : a.natAbs ≤ 131072) (hb : b.natAbs ≤ 131072)
    (eq : a^p-b^p = c^p) (hc : c ≠ 0) (h : (q:ℤ) ∣ c) (nb : ¬(q:ℤ) ∣ b) : False := by
  have pq := Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)
  have H : b^p ≡ a^p [ZMOD (q:ℤ)^p] :=
    Int.modEq_iff_dvd.mpr (eq ▸ pow_dvd_pow_of_dvd h p)
  have nb' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp nb
  have ht : ((a : ZMod q) / b)^p = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nb'), ← Int.cast_pow, ← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff ..).mpr (H.symm.of_dvd (dvd_pow_self _ hp))
  have data := test _ ht
  generalize line ((a : ZMod q) / b).val = pair at data
  obtain ⟨u,v⟩ := pair
  obtain ⟨he,nv,hv,hs,check⟩ := data
  rw [← mul_div_assoc, div_eq_iff nb'] at he
  have he' : (q:ℤ) ∣ u*a - v*b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      he, sub_self]
  have nva : ¬(q:ℤ) ∣ u*a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, he]
    exact mul_ne_zero nv nb'
  -- Lifting the exponent upgrades the line congruence to the full precision q^p.
  have hd : (q:ℤ)^p ∣ u*a - v*b := by
    rw [pow_dvd_iff_le_emultiplicity, ← emultiplicity_pow_sub_pow_of_prime pq he' nva
      (mt Int.natCast_dvd_natCast.mp hn), ← pow_dvd_iff_le_emultiplicity, mul_pow, mul_pow]
    exact Int.modEq_iff_dvd.mp (hv.mul H)
  have lin : u*a = v*b := by
    apply sub_eq_zero.mp
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ((Int.natAbs_sub_le ..).trans_lt ?_)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [add_mul] at hs
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)) hs
  -- The remaining pth power is (u*c/b)^p, and its base must be integral.
  have key : (u*c)^p = b^p * (v^p-u^p) := by
    rw [mul_pow, ← eq, mul_sub, ← mul_pow, lin, mul_pow, mul_sub, mul_comm (v^p), mul_comm (u^p)]
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff hp).mp (show b^p ∣ (u*c)^p from ⟨_, key⟩)
  have bn : b ≠ 0 := fun e => nb (e ▸ dvd_zero _)
  rw [hk, mul_pow] at key
  have kpow := mul_left_cancel₀ (pow_ne_zero p bn) key
  have e := check k (by rw [← kpow, Int.cast_pow])
  rw [e] at lin
  have un : u ≠ 0 := fun h => nva (by rw [h, zero_mul]; exact dvd_zero _)
  rw [mul_left_cancel₀ un lin, sub_self] at eq
  exact pow_ne_zero p hc eq.symm

private theorem small_aux {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (xz : x < z) (yz : y < z)
    (eq : x^p + y^p = z^p) (hp : Odd p) (hz : z ≤ 131072) (cop : (x^p).Coprime (y^p))
    (hq : q.Prime) (hn : ¬q ∣ p) (h : q ∣ x ∨ q ∣ y ∨ q ∣ z)
    {line : ℕ → ℤ × ℤ} (test : @Lines p q r ⟨hq.ne_zero⟩ line) : False := by
  let : Fact q.Prime := ⟨hq⟩
  have e : (x:ℤ)^p + (y:ℤ)^p = (z:ℤ)^p := by exact_mod_cast eq
  have prim (a : q ∣ x) (b : q ∣ y) : False := by
    have d := Nat.dvd_gcd (a.trans (dvd_pow_self _ hp.pos.ne'))
      (b.trans (dvd_pow_self _ hp.pos.ne'))
    exact hq.not_dvd_one (cop.gcd_eq_one ▸ d)
  have go := @on_line p q r _ hp.pos.ne' hn line test
  rcases h with h|h|h
  · exact go (a := z) (b := y) (c := x) hz (yz.le.trans hz) (sub_eq_iff_eq_add.mpr e.symm)
      (by exact_mod_cast hx.ne') (by exact_mod_cast h) (by exact_mod_cast prim h)
  · rw [add_comm] at e
    exact go (a := z) (b := x) (c := y) hz (xz.le.trans hz) (sub_eq_iff_eq_add.mpr e.symm)
      (by exact_mod_cast hy.ne') (by exact_mod_cast h) (by exact_mod_cast fun a => prim a h)
  · have ny (b : q ∣ y) : False := by
      apply prim _ b
      apply hq.dvd_of_dvd_pow (n := p)
      rw [Nat.dvd_add_iff_left (b.trans (dvd_pow_self _ hp.pos.ne')), eq]
      exact h.trans (dvd_pow_self _ hp.pos.ne')
    exact go (a := x) (b := -(y:ℤ)) (c := z) (xz.le.trans hz)
      (by rw [Int.natAbs_neg]; exact yz.le.trans hz)
      (by rwa [hp.neg_pow, sub_neg_eq_add]) (by exact_mod_cast (hx.trans xz).ne')
      (by exact_mod_cast h) (by rw [dvd_neg]; exact_mod_cast ny)

theorem no_small_fermat {x y z p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : p.Prime)
    (h5 : 5 ≤ p) (eq : x^p + y^p = z^p) (small : z^p < 2^85)
    (cop : (x^p).Coprime (y^p)) : False := by
  have xz : x < z := lt_of_pow_lt_pow_left' p (eq ▸ Nat.lt_add_of_pos_right (pow_pos hy p))
  have yz : y < z := lt_of_pow_lt_pow_left' p (eq ▸ Nat.lt_add_of_pos_left (pow_pos hx p))
  have bound : z ≤ 131072 := by
    apply le_of_not_gt fun h => small.not_ge ?_
    exact (show 2^85 ≤ 131072^5 by decide).trans
      ((Nat.pow_le_pow_left h.le _).trans (Nat.pow_le_pow_right (hx.trans xz) h5))
  by_cases h : p = 5
  · subst p
    exact small_aux hx hy xz yz eq (by decide) bound cop (q := 101) (by decide) (by decide)
      (auxiliary eq 20 (by decide) (by decide +kernel))
      (r := 11) (line := fifthLine) (by decide +kernel)
  by_cases h7 : p = 7
  · subst p
    exact small_aux hx hy xz yz eq (by decide) bound cop (q := 29) (by decide) (by decide)
      (auxiliary eq 4 (by decide) (by decide +kernel))
      (r := 43) (line := seventhLine) (by decide +kernel)
  have lim : p < 85 := by
    apply lt_of_not_ge
    intro h'
    have two : 2 ≤ z := (Nat.succ_le_succ hx).trans (Nat.succ_le_of_lt xz)
    exact small.not_ge ((Nat.pow_le_pow_right (by decide) h').trans
      (Nat.pow_le_pow_left two p))
  have lower : 11 ≤ p := by
    by_contra! below
    have check : ∀ i : Fin 11, 5 ≤ i.val → i.val.Prime → i.val = 5 ∨ i.val = 7 := by decide
    exact (check ⟨p, below⟩ h5 hp).elim h h7
  obtain ⟨hq,test,hb⟩ := table ⟨p,lim⟩ lower hp
  have hz : z < p * index p + 1 := lt_of_pow_lt_pow_left' p (small.trans_le hb)
  rcases auxiliary eq (index p) hq test with h | h | h
  · exact (xz.trans hz).not_ge (Nat.le_of_dvd hx h)
  · exact (yz.trans hz).not_ge (Nat.le_of_dvd hy h)
  · exact hz.not_ge (Nat.le_of_dvd (hx.trans xz) h)
