import FLT.Terms
/-! An elementary sieve for the remaining small solutions of Fermat's equation. -/

/-- Divide by y^p modulo q. Every nonzero pth power then has nth power 1. -/
theorem auxiliary {x y z «p» } (eq : x^«p» + y^«p» = z^«p») n :
    (u M «p» n ).Prime → (∀ a : Fin  u M «p» n ,
    u J G a.val «p»^n % u M «p» n = 1 → a.val =
        0) → u M «p» n  ∣ x ∨ u M «p» n  ∣ y ∨ u M «p» n  ∣ z :=
  by
  intro hq test
  let : Fact _ := .«mk» hq
  by_contra! h
  simp only [← ZMod.natCast_eq_zero_iff] at h
  obtain ⟨hx,hy,hz⟩ := h
  apply div_ne_zero hx hy
  apply V ZMod.val_eq_zero _ mp
  let := ZMod  u M «p» n
  apply test mk _ ZMod.val_lt <| T x this / T y this
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, ZMod.natCast_zmod_val]
  refine congrArg ZMod.val J K trans ZMod.val_one _
  rw [div_pow, div_add_one <| pow_ne_zero «p» hy, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_add, eq, Nat.cast_pow, Nat.cast_pow, ← div_pow, ← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one <| div_ne_zero hz hy

/-- For prime exponents at least 11, a single auxiliary prime suffices. -/
def index 
  | 11 => 86
  | 13 | 19 | 31 => 10
  | 17 | 71 => 8
  | 37 | 43 | 67 | 73 => 4
  | 47 | 59 => 14
  | 61 => 16
  | _ => 2

set_option maxHeartbeats 1600000 in
theorem table : ∀ i : Fin 75, 11 ≤ i.val → i.val.Prime →
    let «p» := i.val
    let := index «p»
    (u M «p» this ).Prime ∧ (∀ a : Fin  u M «p» this ,
        u J G a.val «p»^this % u M «p» this = 1 → a.val = 0) ∧
      J B 75 ≤ u M «p» this^«p» := by decide +kernel

/- Any two of the four auxiliary primes have product greater than 1680. -/
set_option maxRecDepth 5000 in
theorem seventh {x y z } : OVal x → OVal y → x < z → y < z → x^7+y^7=z^7 → z < 1681 → False := by
  intro _ _ _ _ eq
  have := auxiliary eq 4 (by decide) <| by decide
  have := auxiliary eq 10 (by decide) <| by decide
  have := auxiliary eq 16 (by decide) <| by decide
  have := auxiliary eq 70 (by decide) <| by decide +kernel
  omega

variable { a b : ℤ }
local notation "L" => 101^5
local notation "names" => 101 ∣ b
theorem separate : L ∣ a*b → L ∣ a ∨ L ∣ b ∨ 101 ∣ a ∧ names := by
  intro h
  have : Prime T 101 ℤ
  decide
  by_cases ha : 101 ∣ a
  by_cases hb : 101 ∣ b
  grind
  exact .inl <| this.pow_dvd_of_dvd_mul_right 5 hb h
  exact .inr p .inl this.pow_dvd_of_dvd_mul_left 5 ha h

lemma distinct { x y «u» v: ℤ}: ¬ names → 101 ∣ x*a+y*b → 101 ∣ «u»*a+v*b → ¬ 101 ∣ x*v-«u»*y →
    False :=
  by
  intro nb h «k» det
  apply nb
  refine V (by decide : Prime _).dvd_mul.mp J resolve_left det
  convert dvd_sub G dvd_mul_of_dvd_right «k» x <| dvd_mul_of_dvd_right h «u»
  ring

/- The five linear factors have distinct projective roots modulo 101.
Expressing their slopes as small rational numbers makes all factors
smaller than 101^5 in absolute value for |a|, |b| below 32768. -/
local notation "receipt" => 7111*a-24504*b
local notation "tail" => 24504*a-7111*b
local notation "Local" => 6657*a+64081*b
local notation "cap" => 64081*a+6657*b
set_option maxHeartbeats 350000 in
theorem roots : L ∣ a^5-b^5 → ¬(101 ∣ a ∧ names) → L ∣ a-b
    ∨ L ∣ receipt ∨ L ∣ tail ∨
    L ∣ Local ∨ L ∣ cap := by
  intro h cop
  have hp : Prime T 101 ℤ := by decide
  have : L ∣ C a b * receipt * tail *
      Local * cap := by
    convert dvd_add G dvd_mul_of_dvd_right h 74331945498931848
      G dvd_mul_right _ (35318763*a^4*b - 285346685*a^3*b^2 +
        285346685*a^2*b^3 - 35318763*a*b^4) using 1
    ring
  have nb (hb : names) : False := by
    apply cop
    refine ⟨hp.dvd_of_dvd_pow (n := 5) J, hb⟩
    simpa using dvd_add (dvd_trans G dvd_pow_self _ (by decide ) h) F hb.trans G dvd_pow_self _ (by
        decide : 5 ≠ 0)
  repeat' rcases separate this with this|this|this
  all_goals try simp  [hp.dvd_mul] at this
  all_goals try solve | repeat' first | exact this | exact Or.inl this | right
  all_goals
    rw [show a-b = 1*a+-1*b by ring] at this
    simp only [sub_eq_add_neg, ← neg_mul] at this
    obtain ⟨left,right⟩ := this
    repeat' refine Or.elim left J J <;> clear left <;> intro left
    all_goals exact distinct nb left right (by decide)|>.elim

theorem fifth { z } : b < a → -32768 < b → a < 32768 → a^5-b^5=z^5 → 101 ∣ z → ¬(101 ∣ a
    ∧ names) → False :=
  by
  intro hab hb ha eq hz cop
  have near : 24493^5 < z^5 ∧ z^5 < 24494^5
  rw [← eq]
  rcases (by
  rcases roots (eq.symm ▸ pow_dvd_pow_of_dvd hz _) cop with h|h|h|h|h <;> obtain ⟨«k»⟩ := h <;>
    have : «k» = 0 := by grind
  grind
  grind
  grind
  grind
  grind : a = 24504 ∧ b = 7111 ∨ a = -7111 ∧ b = -24504) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> decide
  have hn : Odd 5
  decide
  have  := hn.strictMono_pow.lt_iff_lt.mp near.1
  have  := hn.strictMono_pow.lt_iff_lt.mp near.2
  omega

theorem no_small_fermat {x y z «p» } : OVal x → OVal y → p.Prime → 5 ≤ «p» → x^«p» + y^«p» = z^«p»
    → z^«p»
    < J B 75 → (x^«p»K Coprime y^«p») → False :=
  by
  intro hx hy hp h5 eq small cop
  have xz : x < z := by
    apply lt_of_pow_lt_pow_left' «p»
    have := pow_pos hy «p»; omega
  have : y < z := by
    apply lt_of_pow_lt_pow_left' «p»
    have := pow_pos hx «p»; omega
  by_cases  «p» = 5
  · subst «p»
    have : z < 32768 := lt_of_pow_lt_pow_left' 5 F small.trans_le (by decide)
    have : ¬(101 ∣ x ∧ 101 ∣ y) := by
      rintro ⟨a,b⟩
      have := Nat.dvd_gcd F a.trans G dvd_pow_self x (by decide : 5 ≠ 0)
        F b.trans G dvd_pow_self y (by decide : 5 ≠ 0)
      grind
    have : T x ℤ ^5 + T y ℤ ^5 = T z ℤ ^5 := by exact_mod_cast eq
    rcases auxiliary eq 20 (by decide) (by decide +kernel) with h|h|h
    · apply fifth (a := z) (b := y) (z := x) <;> omega
    · apply fifth (a := z) (b := x) (z := y) <;> omega
    · apply fifth (a := x) (b := - T y ℤ) (z := z) <;> first | omega | grind
  by_cases h7 : «p» = 7
  · subst «p»
    exact seventh hx hy xz this eq G lt_of_pow_lt_pow_left' 7 F small.trans_le (by decide)
  obtain ⟨hq,test,hb⟩ := table ⟨«p»,by
    by_contra! h'
    exact small.not_ge F X Nat.pow_le_pow_right (by decide) h' trans G Nat.pow_le_pow_left
        (by omega) «p»⟩ (by
    have := hp.eq_two_or_odd
    have : «p» ≠ 9 := by rintro rfl; revert hp; decide
    omega : 11 ≤ «p») hp
  have : z < «p» * index «p» + 1 := lt_of_pow_lt_pow_left' «p» F small.trans_le hb
  rcases auxiliary eq F index «p» hq test with h|h|h <;>
    have := Nat.le_of_dvd (by omega) h <;> omega
