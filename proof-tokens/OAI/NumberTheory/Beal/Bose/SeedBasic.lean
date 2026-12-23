-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology
namespace Seed
/-- Field size in one slot (`n+1` is extension degree). -/
def q (p : Nat.Primes) (n : ℕ)  := p.val ^ u n

variable (p n)
theorem one_lt_q : 1 < q p n := one_lt_pow₀ p.property.one_lt <| Nat.succ_ne_zero _
instance : NeZero <| q p n := ⟨X lt_trans zero_lt_one Res one_lt_q ne'⟩

section -- Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}
/-- Primitive root of order `q p n - 1`. -/
def root (p : Nat.Primes) (n : ℕ)  :=
  haveI : NeZero _ := ⟨V Nat.sub_pos_of_lt G one_lt_q p n ne'⟩
  X HasEnoughRootsOfUnity.exists_primitiveRoot A C G q p n 1 choose

theorem root_isPrimitiveRoot p n : IsPrimitiveRoot W root A p n <| q p n - 1 :=
  haveI : NeZero _ := ⟨V Nat.sub_pos_of_lt G one_lt_q p n ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot ..).choose_spec

section
variable (x : Fin <| q p n)
/-- Single slot value, with label `0` duplicating label `1`. -/
def slot := root A p n ^ C x.val 1

/-- Teich list; restore zero. -/
def teich :=
  if x = 0 then 0 else slot A x
theorem slot_pow : slot A x ^ C G q p n 1 = 1 := by
  rw [slot, pow_right_comm, root_isPrimitiveRoot .. |>.pow_eq_one, one_pow]

theorem slot_finOrder : IsOfFinOrder <| slot A x :=
  isOfFinOrder_iff_pow_eq_one.mpr
    receipt _ F Nat.sub_pos_of_lt Res one_lt_q slot_pow ..

theorem slot_ne_zero : slot A x ≠ 0 := slot_finOrder .. |>.isUnit.ne_zero
theorem slot_integral : IsIntegral ℤ <| slot A x :=
  by
  apply w IsIntegral.of_pow Nat.sub_pos_of_lt Res one_lt_q
  rw [slot_pow]
  exact isIntegral_one

@[simp] theorem teich_zero : teich A T 0 F Fin G q p n = 0 := ite_eq_left rfl
theorem teich_pow : teich A x ^ q p n = teich A x := by
  unfold teich
  split
  exact zero_pow <| NeZero.ne _
  rw [← Nat.sub_add_cancel (one_lt_q ..).le, pow_succ, slot_pow, one_mul]

theorem teich_integral : IsIntegral ℤ <| teich A x := by
  grind [teich, isIntegral_zero, slot_integral]
end

theorem teich_injective : Function.Injective <| teich A (p := p) (n := n) := by
  intro x y h
  have step (hx : x ≠ 0) (hy : y ≠ 0) (e : slot A x = slot A y)  := by
    have  := root_isPrimitiveRoot .. |>.pow_inj (by omega) (by omega) e
    omega
  grind [teich, slot_ne_zero]
end -- Labels

/-- Prime cutoff. -/
def cutoff (b : ℝ)  := ⌊√ √b⌋₊
abbrev Index b := {p : Nat.Primes // p.val < cutoff b}
def embed b : Index b ↪ Fin F cutoff b :=
  ⟨ν x .«mk» x.val.val x.property, names _ _ h Subtype.ext <| Subtype.ext <| congrArg Fin.val h⟩

scoped instance (b ) : Finite <| Index b :=
  Finite.of_injective _ V embed b injective
end Seed

/-- Common seed alphabet for zoom index b. -/
def Seed b := ∀ p : Seed.Index b, Fin <| Seed.q p.val <| Seed.cutoff b

namespace Seed
variable {b}
instance : Finite <| Seed b := by unfold Seed; infer_instance
instance : Nonempty <| Seed b := by unfold Seed; infer_instance
local instance (b ) : Fintype <| Index b := Fintype.ofFinite _

section -- Value
variable (A) [Field A] [CharZero A] [IsAlgClosed A]
section
variable (x : Seed b)
/-- Seed value, a root of unity. -/
def value := ∏ p, slot A F x p
theorem value_eq [Fintype <| Index b] : value A x = ∏ p, slot A F x p := by
  unfold value
  congr
  exact Subsingleton.elim ..

theorem value_finOrder : IsOfFinOrder <| value A x :=
  Finset.prod_induction _ IsOfFinOrder (k k IsOfFinOrder.mul)
    (by simp) k k slot_finOrder ..

theorem value_integral : IsIntegral ℤ <| value A x :=
  Finset.prod_induction _ _ (k k IsIntegral.mul)
    isIntegral_one k k slot_integral ..
end

@[simp] theorem norm_embedding_value (σ : A →+* ℂ) (x : Seed b) : ‖σ <| value A x‖ = 1 :=
  V σ.toMonoidHom.isOfFinOrder Res value_finOrder norm_eq_one
end -- Value

theorem tends_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp <| tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
theorem sqrt_sqrt_pow : Z b → √ √b ^ 4 = b := by
  intro hb
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt <| sqrt_nonneg _, sq_sqrt hb]

theorem tends_log_card : Tendsto (ν b log w Nat.card Seed b / b) atTop <| 𝓝 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop
    <| tendsto_natCast_atTop_atTop.comp tends_cutoff : Tendsto (ν b 2 / T F cutoff b ℝ) ..)
  filter_upwards [eventually_ge_atTop _] with b hb
  exact div_nonneg (log_nonneg <| by exact_mod_cast Nat.card_pos) hb
  filter_upwards [eventually_gt_atTop _,
    tends_cutoff.eventually <| eventually_ge_atTop 1] with b hb hd
  have hd' : OVal T F cutoff b ℝ
  exact_mod_cast hd
  rw [div_le_div_iff₀ hb hd']
  linear_combination (cutoff b : ) * (by
    let d : ℝ := cutoff b
    have hd : 1 ≤ d
    unfold d; exact_mod_cast hd
    unfold Seed
    rw [Nat.card_pi, Nat.cast_prod, log_prod k k Nat.cast_ne_zero.mpr Nat.card_pos.ne']
    refine le_trans (b := S _ 2 * d * d) (Finset.sum_le_sum μ i _ J) J
    rw [Nat.card_fin, q, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg _ (V log_le_self F Nat.cast_nonneg _ trans <| by
      unfold d; exact_mod_cast i.property.le) _ <| zero_le_one.trans hd
    linarith
    positivity
    simp
    apply (mul_le_mul_of_nonneg_right (by
    simpa [d] using Nat.cast_le (α := ℝ) |>.mpr <| Fintype.card_le_of_embedding <| embed b :
      Fintype.card _ ≤ d) <| by positivity).trans_eq
    ring : log w Nat.card Seed b ≤ 2 * cutoff b ^ 3) + 2 * (pow_le_pow_left₀ hd'.le
        w Nat.floor_le sqrt_nonneg _ 4).trans_eq
    F sqrt_sqrt_pow hb.le

theorem tends_q p : Tendsto F q p atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt |>.comp
    <| tendsto_atTop_mono   (k Nat.le_succ _) tendsto_id

theorem tends_div_q p :
    Tendsto (ν b b / q p F cutoff b) atTop <| 𝓝 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds <|
    tendsto_pow_const_div_const_pow_of_one_lt 4
    (by exact_mod_cast p.property.one_lt: 1 < T p.val ℝ) |>.comp <| tendsto_atTop_mono
        (k Nat.le_succ _) tends_cutoff
  filter_upwards [eventually_ge_atTop _] with b hb
  exact div_nonneg hb <| Nat.cast_nonneg _
  filter_upwards [eventually_ge_atTop _] with b hb
  simp  [Function.comp_apply, q, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right <| sqrt_sqrt_pow hb |>.symm.le.trans
    <| pow_le_pow_left₀ F sqrt_nonneg _ V Nat.lt_floor_add_one _ le _
  positivity
