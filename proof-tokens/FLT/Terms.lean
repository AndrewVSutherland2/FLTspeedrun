import Mathlib
/-!
# Reading the source-token proof

This module is the key to the short notation used in the other files. Each line
below gives its complete expansion as an ordinary Lean term. No tactics are
defined here. Quoted identifiers such as `«X»` are ordinary names, distinguished
from letters that are now notation. Names in `ΣK` pairs are file-local notation.

For example, `Q x Z f x` means `∀ x, 0 ≤ f x`, and `h F f x` means `h (f x)`.
The final operand of a binder extends to the end of its body. Function, tuple
and arithmetic forms instead take arguments at application precedence.
-/

-- Functions of one, two and three arguments, and constant functions. Writing constant functions of
-- several arguments as `k k x`, and leaving short-lived `have` and `let`
-- unnamed, follow Deicyde's PR 36.
notation:max "ν" xa:arg xb:0 => fun xa => xb
notation:max "μ" xa:arg xb:arg xc:0 => fun xa xb => xc
notation:max "names" xa:arg xb:arg xc:arg xd:0 => fun xa xb xc => xd
notation:max "k" xa:0 => fun _ => xa

-- Quantifiers, eventual statements, sums and pairs.
notation:max "Q" xa:arg xb:0 => ∀ xa, xb
notation:max "E" xa:arg xb:0 => ∃ xa, xb
notation:max "tail" xa:arg xb:arg xc:0 => ∀ᶠ xa in xb, xc
notation:max "J" "Local" xa:arg xb:arg xc:0 => ∀ xa ∈ xb, xc
notation:max "S" xa:arg xb:67 => ∑ xa, xb
notation:max "fee" xa:arg xb:arg => (xa, xb)

-- Applications, field projections and nested application.
notation:max "F" xa:arg xb:arg => xa xb
notation:max "G" xa:arg xb:arg xc:arg => xa xb xc
notation:max "W" xa:arg xb:arg xc:arg xd:arg => xa xb xc xd
notation:max "V" xa:arg xb:arg xc:arg => (xa xb).xc
notation:max "X" xa:arg xb:arg xc:arg xd:arg => (xa xb xc).xd
notation:max "w" xa:arg xb:arg xc:arg => xa F xb xc

-- Two arguments left to inference: `P f h` means `f _ _ h` (Deicyde's PR 36).
notation:max "P" xa:arg => xa _ _

-- Method call and application whose last argument runs on: `h K trans g x` means `h.trans (g x)`,
-- and `f a p g x + y` means `f a (g (x + y))`.
notation:67 xa:67 "K" xb:arg xc:0 => (xa).xb xc
notation:max "p" xa:arg xb:0 => xa xb

-- Anonymous constructors.
notation:max "mk" xa:arg xb:0 => ⟨xa, xb⟩
notation:max "receipt" xa:arg xb:arg xc:0 => ⟨xa, xb, xc⟩

-- Arithmetic and sign conditions.
notation:max "B" xa:arg xb:arg => xa + xb
notation:max "M" xa:arg xb:arg => xa * xb
notation:max "C" xa:arg xb:arg => xa - xb
notation:max "OVal" xa:51 => 0 < xa
notation:max "Z" xa:51 => 0 ≤ xa

-- Type ascription, a subgoal placeholder, implicit arguments and special powers.
notation:max "T" xa:arg xb:arg => (xa : xb)
notation:max "J" => ?_
notation:max "Res" xa:arg => xa ..
notation:max "J" "B" xa:arg => 2 ^ xa
notation:max "u" xa:arg => xa + 1
notation:max "J" "C" xa:arg xb:arg => xa / xb

-- Pointwise assumptions on an indexed family: `Each Finite Y` means `∀ i, Finite (Y i)`.
-- The idea is from Deicyde's PR 36, where it is the notation `ΣK i Finite Y`.
abbrev _root_.Function.Each {ι α} (xa : α → Sort*) (xb : ι → α) := Q i xa F xb i

-- Library lemmas used with field notation: `h.mul_pos k` is `mul_pos h k`.
namespace Not
export _root_.Nat (le_of_not_gt pos_of_ne_zero)
export _root_ (dite_eq_right div_ne_zero inv_mul_cancel_left₀ inv_ne_zero inv_smul_smul₀
    ite_eq_right le_of_not_ge left_ne_zero_of_mul lt_of_not_ge lt_or_gt_of_ne mt mul_inv_cancel₀
    mul_ne_zero pow_ne_zero right_ne_zero_of_mul zero_pow)
export _root_.Set (indicator_of_notMem)
export _root_.Finset (card_insert_of_notMem erase_insert prod_insert sum_insert)
end Not
namespace Dvd.dvd
export _root_ (dvd_pow dvd_mul_of_dvd_right dvd_of_mul_left_dvd map_dvd pow_dvd_pow_of_dvd)
end Dvd.dvd
namespace Nat
export _root_ (CharP Fin PadicAlgCl TruncatedWittVector WittVector ZMod harmonic
    lt_of_pow_lt_pow_left' padicValInt padicValNat)
export _root_.Finset (range)
export _root_.WittVector (teichmuller)
export _root_.Fin (last)
end Nat
namespace LT.lt
export Nat (pow_le_pow_right)
export Real (rpow_def_of_pos logb_le_logb_of_le)
export _root_ (neg_lt_self zpow_right_strictMono₀ div_le_div₀ pow_lt_pow_right_of_lt_one₀
    not_lt_of_ge eventually_ge_nhds Ioc_mem_nhdsGT Ioi_mem_nhds Ioo_mem_nhdsGT Ioo_mem_nhdsLT
    LSeries_one_eq_riemannZeta abs_of_pos add_pos add_pos_of_pos_of_nonneg div_le_div_iff₀
    div_le_div_of_nonneg_left div_le_iff₀ div_le_iff₀' div_le_one div_lt_div_iff_of_pos_right
    div_lt_div_iff₀ div_lt_iff₀ div_lt_iff₀' div_lt_one div_pos existsUnique_add_zsmul_mem_Ico
    exists_between ge_mem_nhds gt_mem_nhds half_pos inv_lt_one_of_one_lt₀ inv_mul_le_iff₀
    le_div_iff₀ le_div_iff₀' le_inv_mul_iff₀ le_mem_nhds le_of_lt le_of_mul_le_mul_left
    le_of_mul_le_mul_right lt_add_of_pos_right lt_irrefl lt_max_of_lt_right lt_mem_nhds lt_min
    lt_of_le_of_lt lt_of_lt_of_le max_lt mul_le_mul_iff_left₀ mul_le_mul_iff_of_pos_left
    mul_le_mul_iff_right₀ mul_lt_mul_iff_right₀ mul_lt_mul_of_pos_left mul_pos ne_of_lt neg_lt_neg
    neg_neg_of_pos nonpos_of_mul_nonpos_right not_le_of_gt not_lt_of_gt one_div_lt_one_div_of_lt
    one_lt_div one_lt_pow₀ pow_lt_one₀ pow_lt_pow_left₀ pow_pos pow_unbounded_of_one_lt
    riemannZeta_ne_zero_of_one_lt_re sq_pos_of_pos sub_lt_self
    tendsto_pow_const_div_const_pow_of_one_lt zpow_pos)
export _root_.Real (exp_log le_log_iff_exp_le log_le_iff_le_exp log_lt_iff_lt_exp log_neg log_pos
    rpow_le_rpow_iff rpow_pos_of_pos)
export _root_.Nat (add_div div_eq_of_lt div_lt_iff_lt_mul le_div_iff_mul_le le_mul_of_pos_left
    le_mul_of_pos_right le_of_lt_succ lt_div_mul_add lt_of_succ_lt_succ mod_eq_of_lt mod_lt
    ne_zero_of_lt testBit_lt_two_pow zero_lt_of_lt)
end LT.lt
namespace Eq
export Subtype (ext)
export Prod (ext)
export _root_ (eq_neg_of_add_eq_zero_right mul_left_cancel₀ eq_sub_of_add_eq add_left_cancel
    add_right_cancel congrArg₂ congrFun dvd_of_eq eq_neg_of_add_eq_zero_left if_congr le_of_eq
    sub_right_injective)
export _root_.Finset (expect_congr prod_congr prod_eq_zero sum_congr sup_congr)
export _root_.Prod.mk (inj)
end Eq
namespace LE.le
export Real (rpow_le_rpow_of_exponent_le one_le_rpow one_le_exp)
export Nat (sub_add_cancel pow_le_pow_left)
export _root_ (lt_of_lt_of_le abs_of_nonneg add_le_add add_le_add_left add_le_add_right add_nonneg
    div_le_div_of_nonneg_right div_le_self div_nonneg div_nonpos_of_nonpos_of_nonneg
    inv_le_one_of_one_le₀ le_add_of_nonneg_left le_add_of_nonneg_right le_antisymm le_inf le_min
    le_mul_of_one_le_left le_mul_of_one_le_right le_sup_of_le_right le_trans lt_of_le_of_ne
    lt_of_mul_lt_mul_left max_eq_left max_eq_right max_le max_le_max min_eq_left min_eq_right
    mul_le_mul mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right mul_le_mul_of_nonpos_left
    mul_le_of_le_one_left mul_le_of_le_one_right mul_nonneg mul_nonpos_of_nonneg_of_nonpos
    mul_nonpos_of_nonpos_of_nonneg neg_le_neg nhdsWithin_mono not_lt_of_ge one_le_pow₀
    pos_of_mul_pos_right pow_dvd_pow pow_le_of_le_one pow_le_pow_left₀ pow_le_pow_of_le_one
    smul_le_smul_of_nonneg_left sub_le_self sub_le_sub sub_le_sub_left sub_le_sub_right sup_le
    sup_le_sup sup_le_sup_left sup_le_sup_right)
export _root_.Finset (image_subset_image le_sup_of_le mul₀_sup' sum_le_sum_of_subset_of_nonneg
    sum_subset)
export _root_.Set (Ioi_subset_Ioi image_mono image_mul_left_Icc inter_subset_inter_left uIcc_of_le
    uIoc_of_le union_subset)
export _root_.Nat (cast_sub div_pos exists_eq_add_of_le floor_le le_of_succ_le_succ lt_of_succ_le
    lt_succ_of_le mul_le_mul_right pow_le_pow_right succ_le_succ)
export _root_.Real (log_le_log log_nonneg log_nonpos norm_of_nonneg sq_sqrt sqrt_le_sqrt sqrt_sq)
export _root_.intervalIntegral (integral_mono_on integral_of_le)
export _root_.Fin (castLE castLE_injective)
end LE.le
namespace Filter
export _root_ (CountableInterFilter)
end Filter
namespace Filter.Tendsto
export _root_ (ge_of_tendsto squeeze_zero' tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_of_tendsto_of_tendsto_of_le_of_le')
export _root_.Filter (tendsto_atTop_mono)
end Filter.Tendsto
namespace Ne
export Real (hasDerivAt_log)
export _root_ (hasDerivAt_inv one_lt_pow₀ logDeriv_mul left_ne_zero_of_smul div_mul_cancel₀
    div_self inv_mul_cancel₀ inv_mul_eq_iff_eq_mul₀ le_of_pow_le_pow_left₀ mul_div_cancel_left₀
    mul_div_cancel_right₀ mul_div_cancel₀ mul_inv_cancel_left₀ mul_left_cancel₀
    mul_right_injective₀ ne_zero_of_dvd_ne_zero norm_smul_inv_norm pow_left_inj₀ smul_ne_zero
    zpow_add_one₀)
export _root_.Real (log_div log_mul rpow_inv_natCast_pow)
export _root_.MeasureTheory (integrableOn_const)
end Ne
namespace Finset.Nonempty
export _root_.Finset (exists_max_image exists_mem_eq_sup' expect_const expect_le sum_neg sum_pos
    sup'_cons sup'_induction sup'_insert)
end Finset.Nonempty
namespace RingHom
export _root_.MvPolynomial (eval₂Hom)
end RingHom
namespace Equiv
export _root_.Fintype (expect_equiv prod_equiv sum_equiv)
end Equiv
namespace Membership.mem
export Set (Ioo_subset_Icc_self)
export _root_.MulMemClass (mul_mem)
export _root_ (mem_nhdsWithin_of_mem_nhds interior_subset ne_of_mem_of_not_mem pow_mem)
export _root_.Finset (dvd_prod_of_mem erase_ssubset insert_erase le_sup mem_image_of_mem
    mem_insert_of_mem mem_of_mem_erase single_le_sum sum_eq_single_of_mem)
export _root_.Set (indicator_of_mem mul_mem_mul pow_mem_pow pow_subset_pow_left)
export _root_.Submonoid (closure_mono subset_closure)
export _root_.nonZeroDivisors (ne_zero)
end Membership.mem
namespace Finset
export _root_ (tendsto_finsetSum)
end Finset
namespace Nat.le
export _root_.Nat (mul_le_mul_left sub_add_cancel)
export _root_.Fin (castLEEmb)
end Nat.le
namespace MeasurableSet
export _root_.MeasureTheory (ae_restrict_mem integrable_indicator_iff integral_add_compl
    integral_indicator setIntegral_congr_fun setIntegral_indicator setIntegral_mono_on
    setIntegral_sdiff)
end MeasurableSet
namespace MeasureTheory.Measure
export _root_.MeasureTheory (Integrable IntegrableOn MeasurePreserving NullSingletonClass)
end MeasureTheory.Measure
namespace MeasureTheory.Integrable
export _root_.MeasureTheory (integral_add integral_mono integral_sub)
end MeasureTheory.Integrable
namespace Function
export _root_ (Subtype Monotone Continuous Sigma deriv DecidablePred Measurable LowerSemicontinuous
    Antitone logDeriv HasDerivAt DifferentiableAt dslope StrictMono IntervalIntegrable
    Differentiable)
export Set (range rangeFactorization finite_range InjOn)
export Sum (elim map)
export Filter (Tendsto)
export List (ofFn)
end Function
namespace Nonempty
export Classical (choice)
end Nonempty
namespace Function.Injective
export _root_.Nat (card_le_card_of_injective)
export _root_.Fintype (sum_of_injective)
end Function.Injective
namespace Set
export _root_ (BddAbove Convex ConvexOn Dense IsClosed IsCompact IsOpen MeasurableSet interior
    lowerBounds)
export _root_.Submonoid (closure)
end Set
namespace Real
export _root_.Metric (ball closedBall)
end Real
alias Function.congrOf := congrArg

-- Transitivity of any two relations that chain: `h R l` proves `a < c` from
-- `h : a ≤ b` and `l : b < c`.
notation:10 xa:11 "R" xb:10 => Trans.trans xa xb

-- Steps that go without saying. Lean inserts these coercions where a proof of the type on the
-- left is given and one of the type on the right is expected.
section
variable {α β : Sort*} {a b : α} {«p» q : Prop} {f g : α → β}
instance : Coe (a = b) <| b = a := ⟨Eq.symm⟩
instance : Coe (a ≠ b) <| b ≠ a := ⟨Ne.symm⟩
instance : Coe («p» ↔ q) <| q ↔ «p» := ⟨Iff.symm⟩
instance : Coe («p» ↔ q) <| «p» → q := ⟨Iff.mp⟩
instance : Coe («p» ↔ q) <| q → «p» := ⟨Iff.mpr⟩
instance : CoeFun («p» ↔ q) k «p» → q := ⟨Iff.mp⟩
instance : CoeFun (f = g) k Q x f x = g x := ⟨congrFun⟩
instance : CoeOut («p» ∧ q) «p» := ⟨And.left⟩
instance : CoeOut («p» ∧ q) q := ⟨And.right⟩
instance : Coe «p» <| «p» ∨ q := ⟨.inl⟩
instance : Coe q <| «p» ∨ q := ⟨.inr⟩
instance : Coe β <| α → β := ⟨μ x _ x⟩
end
section
variable {α : Type*} {«p» : α → Prop} {l : Filter α} [Preorder α] {a b : α}
instance : Coe (Q x «p» x) tail x l «p» x := ⟨.of_forall⟩
instance : Coe (a < b) <| a ≤ b := ⟨le_of_lt⟩
instance : Coe (a = b) <| a ≤ b := ⟨le_of_eq⟩
instance : Coe (a = b) <| b ≤ a := ⟨Eq.ge⟩
instance : Coe (a < b) <| a ≠ b := ⟨ne_of_lt⟩
instance : Coe (a < b) <| b ≠ a := ⟨ne_of_gt⟩
end

-- Forms with two atoms: `J` followed by another atom is a new notation. This idea, the
-- moved forms `J B`, `J C`, and the meanings of `eK`, `cap`, `J OVal`
-- and `J P` below are from Deicyde's PR 43.
notation:max "eK" xa:arg => xa _
notation:max "cap" xa:0 => fun _ _ => xa
notation:max "J" "OVal" xa:arg xb:0 => ∀ xa, 0 < xa → xb
notation:max "J" "P" xa:arg xb:0 => fun _ _ xa => xb

-- Functions of one variable that end in a projection or an application, constant functions
-- as arguments, negation, the two parts of a pair, and bounded quantifiers.
notation:max "J" "V" xa:arg xb:arg => (xa · |>.xb)
notation:max "J" "w" xa:arg xb:arg => fun xc => xa (xb xc)
notation:max "J" "k" xa:arg => fun _ => xa
notation:max "J" "M" xa:arg => -xa
notation:max "J" "mk" xa:arg xb:arg => (xa xb).1
notation:max "J" "receipt" xa:arg xb:arg => (xa xb).2
notation:max "J" "E" xa:arg xb:0 => ∃ xa, 0 < xa ∧ xb
notation:max "J" "Q" xa:arg xb:arg xc:0 => ∀ xa, xb xa → xc

-- A function that ignores its second argument, one with the first argument left open,
-- composition, powers, and the two parts of a function's value.
notation:max "Local" xa:arg xb:0 => fun xa _ => xb
notation:max "J" "F" xa:arg xb:arg => fun xc => xa xc xb
notation:max "J" "W" xa:arg xb:arg => xa ∘ xb
notation:max "J" "G" xa:arg xb:arg => xa ^ xb
notation:max "J" "T" xa:arg => (xa · |>.1)
notation:max "J" "X" xa:arg => (xa · |>.2)

-- Function types named by their codomain, as in Deicyde's PR 43.
abbrev FnR α := α → ℝ
abbrev FnN α := α → ℕ
abbrev FnZ α := α → ℤ
abbrev TyOn α := α → Type
abbrev FnB α := α → Bool
abbrev FnP α := α → Prop

-- A number field: one class for the pair of a field and `NumberField`.
class abbrev NFld («K») := Field «K», NumberField «K», CharZero «K»
