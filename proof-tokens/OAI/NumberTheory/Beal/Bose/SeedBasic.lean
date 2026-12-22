-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology
namespace Seed
/-- Field size in one slot (`n+1` is extension degree). -/
def q (p : Nat.Primes) (n : ℕ)  := p.val ^ (n + 1)

variable (p : Nat.Primes) (n : ℕ)
theorem one_lt_q : 1 < q p n := one_lt_pow₀ p.property.one_lt <| Nat.succ_ne_zero _
instance : NeZero <| q p n := ⟨(lt_trans zero_lt_one <| one_lt_q ..).ne'⟩

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}
/-- Primitive root of order `q p n - 1`. -/
def root (p : Nat.Primes) (n : ℕ)  :=
  haveI : NeZero _ := ⟨(Nat.sub_pos_of_lt <| one_lt_q p n).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A <| q p n - 1).choose

theorem root_isPrimitiveRoot p n : IsPrimitiveRoot (root A p n) <| q p n - 1 :=
  haveI : NeZero _ := ⟨(Nat.sub_pos_of_lt <| one_lt_q p n).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot ..).choose_spec

/-- Single slot value, with label `0` duplicating label `1`. -/
def slot (x : Fin <| q p n)  := root A p n ^ (x.val - 1)

/-- Teich list; restore zero. -/
def teich (x : Fin <| q p n)  :=
  if x = 0 then 0 else slot A x
theorem slot_pow (x : Fin <| q p n) : slot A x ^ (q p n - 1) = 1 := by
  rw [slot, pow_right_comm, (root_isPrimitiveRoot ..).pow_eq_one, one_pow]

theorem slot_finOrder (x : Fin <| q p n) : IsOfFinOrder <| slot A x :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.sub_pos_of_lt <| one_lt_q .., slot_pow ..⟩

theorem slot_ne_zero (x : Fin <| q p n) : slot A x ≠ 0 := (slot_finOrder ..).isUnit.ne_zero
theorem slot_integral (x : Fin <| q p n) : IsIntegral ℤ <| slot A x :=
  by
  apply IsIntegral.of_pow <| Nat.sub_pos_of_lt <| one_lt_q ..
  rw [slot_pow]
  exact isIntegral_one

@[simp] theorem teich_zero : teich A (0 : Fin <| q p n) = 0 := ite_eq_left rfl
theorem teich_pow (x : Fin <| q p n) : teich A x ^ q p n = teich A x := by
  unfold teich
  split
  exact zero_pow <| NeZero.ne _
  rw [← Nat.sub_add_cancel (one_lt_q ..).le, pow_succ, slot_pow, one_mul]

theorem teich_integral (x : Fin <| q p n) : IsIntegral ℤ <| teich A x := by
  grind [teich, isIntegral_zero, slot_integral]

theorem teich_injective : Function.Injective <| teich A (p := p) (n := n) := by
  intro x y h
  have step (hx : x ≠ 0) (hy : y ≠ 0) (e : slot A x = slot A y)  := by
    have  := (root_isPrimitiveRoot ..).pow_inj (by omega) (by omega) e
    omega
  grind [teich, slot_ne_zero]
end Labels

/-- Prime cutoff. -/
def cutoff (b : ℝ)  := ⌊√ √b⌋₊
abbrev Index b := {p : Nat.Primes // p.val < cutoff b}
def embed b : Index b ↪ Fin (cutoff b) :=
  ⟨fun x => .mk x.val.val x.property, fun _ _ h =>
    Subtype.ext <| Subtype.ext <| congrArg Fin.val h⟩

scoped instance (b ) : Finite <| Index b :=
  Finite.of_injective _ (embed b).injective
end Seed

/-- Common seed alphabet for zoom index b. -/
def Seed b := ∀ p : Seed.Index b, Fin <| Seed.q p.val <| Seed.cutoff b

namespace Seed
variable {b : ℝ}
instance : Finite <| Seed b := by unfold Seed; infer_instance
instance : Nonempty <| Seed b := by unfold Seed; infer_instance
local instance (b ) : Fintype <| Index b := Fintype.ofFinite _

section Value
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
/-- Seed value, a root of unity. -/
def value (x : Seed b)  := ∏ p, slot A (x p)
theorem value_eq (x : Seed b) [Fintype <| Index b] : value A x = ∏ p, slot A (x p) := by
  unfold value
  congr
  exact Subsingleton.elim ..

theorem value_finOrder (x : Seed b) : IsOfFinOrder <| value A x :=
  Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
    (by simp) fun _ _ => slot_finOrder ..

theorem value_integral (x : Seed b) : IsIntegral ℤ <| value A x :=
  Finset.prod_induction _ _ (fun _ _ => IsIntegral.mul)
    isIntegral_one fun _ _ => slot_integral ..

@[simp] theorem norm_embedding_value (σ : A →+* ℂ) (x : Seed b) : ‖σ <| value A x‖ = 1 :=
  (σ.toMonoidHom.isOfFinOrder <| value_finOrder ..).norm_eq_one
end Value

theorem tends_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp <| tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
theorem sqrt_sqrt_pow (hb : 0 ≤ b) : √ √b ^ 4 = b := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt <| sqrt_nonneg _, sq_sqrt hb]

theorem log_card_le (hb : 1 ≤ cutoff b) :
    log (Nat.card <| Seed b) ≤ 2 * cutoff b ^ 3 := by
  let d : ℝ := cutoff b
  have hd : 1 ≤ d
  unfold d; exact_mod_cast hb
  unfold Seed
  rw [Nat.card_pi, Nat.cast_prod, log_prod fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne']
  refine le_trans (b := ∑ _ , 2 * d * d) (Finset.sum_le_sum fun i _ => ?_) ?_
  rw [Nat.card_fin, q, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg _ ((log_le_self <| Nat.cast_nonneg _).trans <| by
    unfold d; exact_mod_cast i.property.le) _ <| zero_le_one.trans hd
  linarith
  positivity
  simp
  apply (mul_le_mul_of_nonneg_right (by
  simpa [d] using Nat.cast_le (α := ℝ) |>.mpr <| Fintype.card_le_of_embedding <| embed b :
    Fintype.card _ ≤ d) <| by positivity).trans_eq
  ring

theorem tends_log_card : Tendsto (fun b => log (Nat.card <| Seed b) / b) atTop <| 𝓝 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop
    <| tendsto_natCast_atTop_atTop.comp tends_cutoff : Tendsto (fun b => 2 / (cutoff b : ℝ)) ..)
  filter_upwards [eventually_ge_atTop _] with b hb
  exact div_nonneg (log_nonneg <| by exact_mod_cast Nat.card_pos) hb
  filter_upwards [eventually_gt_atTop _,
    tends_cutoff.eventually <| eventually_ge_atTop 1] with b hb hd
  have hd' : 0 < (cutoff b : ℝ)
  exact_mod_cast hd
  rw [div_le_div_iff₀ hb hd']
  linear_combination (cutoff b : ) * log_card_le hd + 2 * (pow_le_pow_left₀ hd'.le (Nat.floor_le <|
    sqrt_nonneg _) 4).trans_eq
    (sqrt_sqrt_pow hb.le)

theorem tends_q p : Tendsto (q p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).comp
    <| tendsto_atTop_mono   (fun _ => Nat.le_succ _) tendsto_id

theorem tends_div_q p :
    Tendsto (fun b  => b / q p (cutoff b)) atTop <| 𝓝 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds <|
    (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by exact_mod_cast p.property.one_lt : 1 < (p.val : ℝ))).comp <| tendsto_atTop_mono (fun _ =>
      Nat.le_succ _) tends_cutoff
  filter_upwards [eventually_ge_atTop _] with b hb
  exact div_nonneg hb <| Nat.cast_nonneg _
  filter_upwards [eventually_ge_atTop _] with b hb
  simp  [Function.comp_apply, q, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right <| (sqrt_sqrt_pow hb).symm.le.trans
    <| pow_le_pow_left₀ (sqrt_nonneg _) (Nat.lt_floor_add_one _).le _
  positivity
end Seed
end OAI.NumberTheory.Beal
