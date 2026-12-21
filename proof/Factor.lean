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
  | 37 | 43 | 67 | 73 => 4
  | 47 | 59 => 14
  | 61 => 16
  | _ => 2

set_option maxHeartbeats 1600000 in
private theorem table : ∀ i : Fin 75, 11 ≤ i.val → i.val.Prime →
    let p := i.val
    let n := index p
    (p*n+1).Prime ∧ (∀ a : Fin (p*n+1), (a.val^p+1)^n % (p*n+1) = 1 → a.val = 0) ∧
      2^75 ≤ (p*n+1)^p := by decide +kernel

/- There are four auxiliary primes and just three bases. Two primes must divide
the same base, although even the smallest possible product is 29 · 71 > 1680. -/
set_option maxRecDepth 5000 in
private theorem seventh {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (xz : x < z) (yz : y < z)
    (eq : x^7+y^7=z^7) (hz : z < 1681) : False := by
  let base : Fin 3 → ℕ := fun i => if i = 0 then x else if i = 1 then y else z

  -- Place each prime in a box labelled by a base it divides.
  have place {q : ℕ} (h : q ∣ x ∨ q ∣ y ∨ q ∣ z) : ∃ i, q ∣ base i := by
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

  obtain ⟨i, hi⟩ := place (auxiliary eq 4 (by decide) (by decide +kernel))
  obtain ⟨j, hj⟩ := place (auxiliary eq 10 (by decide) (by decide +kernel))
  obtain ⟨k, hk⟩ := place (auxiliary eq 16 (by decide) (by decide +kernel))
  obtain ⟨l, hl⟩ := place (auxiliary eq 70 (by decide) (by decide +kernel))

  -- A common box would contain a positive multiple of the product.
  have clash {a b : Fin 3} {p q : ℕ} (ha : p ∣ base a) (hb : q ∣ base b)
      (same : a = b) (cop : p.Coprime q) (big : 1681 ≤ p*q) : False := by
    subst b
    have bounds : 0 < base a ∧ base a < 1681 := by
      unfold base
      split
      · exact ⟨hx, xz.trans hz⟩
      split
      · exact ⟨hy, yz.trans hz⟩
      · exact ⟨hx.trans xz, hz⟩
    exact bounds.2.not_ge (big.trans (Nat.le_of_dvd bounds.1 (cop.mul_dvd_of_dvd_of_dvd ha hb)))

  have pigeonhole : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d :=
    by decide +kernel
  rcases pigeonhole i j k l with h | h | h | h | h | h
  · exact clash hi hj h (by decide) (by decide)
  · exact clash hi hk h (by decide) (by decide)
  · exact clash hi hl h (by decide) (by decide)
  · exact clash hj hk h (by decide) (by decide)
  · exact clash hj hl h (by decide) (by decide)
  · exact clash hk hl h (by decide) (by decide)

private theorem separate {a b : ℤ} (h : 101^5 ∣ a*b) :
    101^5 ∣ a ∨ 101^5 ∣ b ∨ 101 ∣ a ∧ 101 ∣ b := by
  have hp : Prime (101 : ℤ) := by decide
  by_cases ha : 101 ∣ a
  · by_cases hb : 101 ∣ b
    · exact .inr (.inr ⟨ha,hb⟩)
    · exact .inl (hp.pow_dvd_of_dvd_mul_right 5 hb h)
  · exact .inr (.inl (hp.pow_dvd_of_dvd_mul_left 5 ha h))

private lemma distinct {a b x y u v : ℤ} (nb : ¬ 101 ∣ b) (h : 101 ∣ x*a+y*b)
    (k : 101 ∣ u*a+v*b) (det : ¬ 101 ∣ x*v-u*y) : False := by
  have hp : Prime (101 : ℤ) := by decide
  apply nb
  refine (hp.dvd_mul.mp ?_).resolve_left det
  convert dvd_sub (dvd_mul_of_dvd_right k x) (dvd_mul_of_dvd_right h u) using 1
  grobner

/- The five linear factors have distinct projective roots modulo 101.
Expressing their slopes as small rational numbers makes all factors
smaller than 101^5 in absolute value for |a|, |b| below 32768. -/
set_option maxHeartbeats 350000 in
private theorem roots {a b : ℤ} (h : 101^5 ∣ a^5-b^5) (cop : ¬(101 ∣ a ∧ 101 ∣ b)) :
    101^5 ∣ a-b ∨ 101^5 ∣ 7111*a-24504*b ∨ 101^5 ∣ 24504*a-7111*b ∨
    101^5 ∣ 6657*a+64081*b ∨ 101^5 ∣ 64081*a+6657*b := by
  have hp : Prime (101 : ℤ) := by decide
  have hh : 101^5 ∣ (a-b) * (7111*a-24504*b) * (24504*a-7111*b) *
      (6657*a+64081*b) * (64081*a+6657*b) := by
    convert dvd_add (dvd_mul_of_dvd_right h 74331945498931848)
      (dvd_mul_right (101^5) (35318763*a^4*b - 285346685*a^3*b^2 +
        285346685*a^2*b^3 - 35318763*a*b^4)) using 1
    grobner
  have nb (hb : 101 ∣ b) : False := by
    apply cop
    refine ⟨hp.dvd_of_dvd_pow (n := 5) ?_, hb⟩
    have div : 101 ∣ a^5-b^5 := dvd_trans (dvd_pow_self _ (by decide : 5 ≠ 0)) h
    simpa using dvd_add div (hb.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))
  repeat' rcases separate hh with hh|hh|hh
  all_goals try simp only [hp.dvd_mul] at hh
  all_goals try solve | repeat' first | exact hh | exact Or.inl hh | right
  all_goals
    rw [show a-b = 1*a+(-1)*b by grobner] at hh
    simp only [sub_eq_add_neg, ← neg_mul] at hh
    obtain ⟨left,right⟩ := hh
    repeat' (refine Or.elim left ?_ ?_ <;> clear left <;> intro left)
    all_goals exact (distinct nb left right (by decide)).elim

/- Modulo 11 the four lines reduce to just two, a = 7b and a = 8b.
Both 7 and 8 have fifth power −1. If b ≠ 0, then (c/b)^5 = −2, whereas
every fifth power is 0, 1 or −1. If b = 0, all coordinates vanish.
The finite check below covers both cases at once. -/
set_option maxHeartbeats 1600000 in
private theorem lines_mod_eleven : ∀ a b : ZMod 11,
    (7111*a - 24504*b) * (24504*a - 7111*b) *
      (6657*a + 64081*b) * (64081*a + 6657*b) = 0 →
    ∀ c : ZMod 11, a^5 - b^5 = c^5 → a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel

private theorem fifth {a b z : ℤ} (hab : b < a) (hb : -32768 < b) (ha : a < 32768)
    (eq : a^5-b^5=z^5) (hz : 101 ∣ z) (cop : ¬(101 ∣ a ∧ 101 ∣ b))
    (prim : ¬(11 ∣ a ∧ 11 ∣ b ∧ 11 ∣ z)) : False := by
  have div : (101:ℤ)^5 ∣ a^5 - b^5 := eq.symm ▸ pow_dvd_pow_of_dvd hz _
  have ready := roots div cop
  -- The factors are too small to be nonzero multiples of 101^5.
  have line : (7111*a - 24504*b) * (24504*a - 7111*b) *
      (6657*a + 64081*b) * (64081*a + 6657*b) = 0 := by
    simp only [mul_eq_zero, or_assoc]
    have bound {x : ℤ} (lo : -32768 < x) (hi : x < 32768) : x.natAbs ≤ 32768 :=
      Int.ofNat_le.mp ((Int.natCast_natAbs x).le.trans (abs_le.mpr ⟨lo.le, hi.le⟩))
    have ba := bound (hb.trans hab) ha
    have bb := bound hb (hab.trans ha)
    -- Every coefficient has absolute value at most 64081.
    have small {x y t : ℤ} (h : 101^5 ∣ t)
        (ht : t.natAbs ≤ (x*a).natAbs + (y*b).natAbs)
        (hx : x.natAbs ≤ 64081) (hy : y.natAbs ≤ 64081) : t = 0 := by
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (ht.trans_lt ?_)
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact (Nat.add_le_add (Nat.mul_le_mul hx ba) (Nat.mul_le_mul hy bb)).trans_lt (by decide)
    rcases ready with h|h|h|h|h
    · have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((Int.natAbs_sub_le a b).trans_lt
        ((Nat.add_le_add ba bb).trans_lt (by decide)))
      exact (hab.ne (sub_eq_zero.mp e).symm).elim
    · exact .inl (small h (Int.natAbs_sub_le _ _) (by decide) (by decide))
    · exact .inr (.inl (small h (Int.natAbs_sub_le _ _) (by decide) (by decide)))
    · exact .inr (.inr (.inl (small h (Int.natAbs_add_le _ _) (by decide) (by decide))))
    · exact .inr (.inr (.inr (small h (Int.natAbs_add_le _ _) (by decide) (by decide))))
  have lift {x y : ℤ} (h : x = y) : (x : ZMod 11) = y :=
    congrArg (fun t : ℤ => (t : ZMod 11)) h
  have e := lines_mod_eleven a b (by simpa using lift line) z (by simpa using lift eq)
  apply prim
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using e

theorem no_small_fermat {x y z p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : p.Prime)
    (h5 : 5 ≤ p) (eq : x^p + y^p = z^p) (small : z^p < 2^75)
    (cop : (x^p).Coprime (y^p)) : False := by
  have xz : x < z := lt_of_pow_lt_pow_left' p (eq ▸ Nat.lt_add_of_pos_right (pow_pos hy p))
  have yz : y < z := lt_of_pow_lt_pow_left' p (eq ▸ Nat.lt_add_of_pos_left (pow_pos hx p))
  by_cases h : p = 5
  · subst p
    have hz : z < 32768 := lt_of_pow_lt_pow_left' 5 (small.trans_le (by decide))
    have prim {q : ℕ} (hq : 1 < q) : ¬(q ∣ x ∧ q ∣ y) := by
      rintro ⟨a,b⟩
      have d := Nat.dvd_gcd (a.trans (dvd_pow_self x (by decide : 5 ≠ 0)))
        (b.trans (dvd_pow_self y (by decide : 5 ≠ 0)))
      rw [cop.gcd_eq_one] at d
      exact hq.not_ge (Nat.le_of_dvd Nat.one_pos d)
    have n : ¬((101 : ℤ) ∣ x ∧ (101 : ℤ) ∣ y) := by exact_mod_cast prim (q := 101) (by decide)
    have m : ¬((11 : ℤ) ∣ x ∧ (11 : ℤ) ∣ y) := by exact_mod_cast prim (q := 11) (by decide)
    have e : (x:ℤ)^5 + (y:ℤ)^5 = (z:ℤ)^5 := by exact_mod_cast eq
    have top : (z : ℤ) < 32768 := by exact_mod_cast hz
    have low (t : ℕ) : (-32768 : ℤ) < t :=
      lt_of_lt_of_le (by decide : (-32768 : ℤ) < 0) (Int.natCast_nonneg _)
    -- Write the sum as a difference with the multiple of 101 on the right.
    rcases auxiliary eq 20 (by decide) (by decide +kernel) with h | h | h
    · have a : (101 : ℤ) ∣ x := by exact_mod_cast h
      exact fifth (by exact_mod_cast yz) (low y) top (sub_eq_iff_eq_add.mpr e.symm) a
        (fun k => n ⟨a, k.2⟩) (fun k => m ⟨k.2.2, k.2.1⟩)
    · have b : (101 : ℤ) ∣ y := by exact_mod_cast h
      rw [add_comm] at e
      exact fifth (by exact_mod_cast xz) (low x) top (sub_eq_iff_eq_add.mpr e.symm) b
        (fun k => n ⟨k.2, b⟩) (fun k => m ⟨k.2.1, k.2.2⟩)
    · have c : (101 : ℤ) ∣ z := by exact_mod_cast h
      have neg : -(y:ℤ) < x := (neg_nonpos.mpr (Int.natCast_nonneg _)).trans_lt
        (by exact_mod_cast hx)
      exact fifth neg (by rw [neg_lt_neg_iff]; exact_mod_cast yz.trans hz)
        (by exact_mod_cast xz.trans hz)
        (by rwa [(by decide : Odd 5).neg_pow, sub_neg_eq_add]) c
        (fun k => n ⟨k.1, dvd_neg.mp k.2⟩) (fun k => m ⟨k.1, dvd_neg.mp k.2.1⟩)
  by_cases h7 : p = 7
  · subst p
    exact seventh hx hy xz yz eq (lt_of_pow_lt_pow_left' 7 (small.trans_le (by decide)))
  have lim : p < 75 := by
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
