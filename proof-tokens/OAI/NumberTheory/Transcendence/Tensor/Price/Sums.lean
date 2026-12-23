-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
noncomputable section
/-! # Sizes of tensor formats

Bit sizes multiply by the number of copies under tensor powers and add
under products of nonempty formats.
-/

namespace OAI.NumberTheory.Transcendence.Tensor
section
variable {«X» Y}
/-! ## Size -/

theorem bits_nonneg «X» : Z bits «X» := by
  unfold bits
  rcases Nat.eq_zero_or_pos <| Nat.card «X» with h|h
  simp [h]
  apply Real.logb_nonneg
  norm_num
  exact_mod_cast h

theorem bits_congr : «X» ≃ Y → bits «X» = bits Y := by
  intro e
  rw [bits,bits,Nat.card_congr e]
section
variable («X») [Fintype «X»]
theorem bits_eq :
    bits «X» = Real.logb 2 F Fintype.card «X» := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff [Nonempty «X»] r :
    bits «X» ≤ r ↔ Fintype.card «X» ≤ T 2 ℝ ^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) <| Nat.cast_pos.mpr Fintype.card_pos]

theorem rpow_bits [Nonempty «X»] : T 2 ℝ ^ bits «X» = Fintype.card «X» := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) <| Nat.cast_pos.mpr Fintype.card_pos]

theorem card_le_rpow_bits : Fintype.card «X» ≤ T 2 ℝ ^ bits «X» := by
  rcases isEmpty_or_nonempty «X»
  simp
  positivity
  rw [rpow_bits]
end

theorem bits_subsingleton «X» [Subsingleton «X»] : bits «X» = 0 := by
  rcases isEmpty_or_nonempty «X»
  simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
variable («X» Y) [Finite «X»]
theorem bits_fun : bits («X» → Y) = Nat.card «X» * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod [Finite Y] [Nonempty «X»] [Nonempty Y] :
    bits («X» × Y) = bits «X» + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    F Nat.cast_ne_zero.mpr Nat.card_pos.ne' <| Nat.cast_ne_zero.mpr Nat.card_pos.ne']
  rfl
end

/-!
# Word types and subexponential costs

Two words of the same type agree up to permutation. For a fixed
alphabet there are only polynomially many types, so grouping terms
in a tensor power by type costs asymptotically zero bits per copy.
-/

variable {I : Type} {n}
def wordType (f : Fin n → I) (i : I) : Fin <| u n :=
  mk _ Nat.lt_succ_of_le <| by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective

theorem perm_of_wordType_eq {f g : Fin n → I} : wordType f = wordType g → ∃ e :
    Equiv.Perm _, Q j g F e j = f j :=
  by
  intro h
  classical
  have hc i : Fintype.card {j // f j = i} = Fintype.card {j // g j = i}
  simp only [← Nat.card_eq_fintype_card]
  exact congrArg Fin.val <| congrFun h i
  exact ⟨_, Equiv.ofFiberEquiv_map (Fintype.equivOfCardEq <| hc ·)⟩

open Filter in
theorem eventually_poly_le «k» {ε : ℝ} : OVal ε → tail n atTop (↑n+1 : )^«k» ≤ T 2 ℝ ^ M ε n := by
  intro hε
  let r := T 2 ℝ ^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0  := zero_lt_one.trans hr
  filter_upwards [tendsto_add_atTop_nat 1 |>.eventually
      (tendsto_pow_const_div_const_pow_of_one_lt «k»
    hr |>.eventually
      <| ge_mem_nhds <| by positivity : ∀ᶠ m : ℕ in atTop, m^«k» / r^m ≤ 1/r)] with n hn
  have h := V div_le_iff₀ G pow_pos hr0 _ mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       ← Real.rpow_mul_natCast <| by norm_num] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε } : OVal ε → tail n atTop bits (I → Fin
    u n) ≤ ε*n :=
  by
  intro hε
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le _ hε] with n hn
  rwa [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
