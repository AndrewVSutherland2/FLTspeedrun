import Mathlib

-- For an existential, h.l chooses a witness and h.r proves that it works.
-- For a conjunction, the same names give the left and right proofs.
section
variable {α : Sort*} {q : α → Prop} (h : ∃ a, q a)
noncomputable abbrev Exists.l := h.choose
abbrev Exists.r : q h.l := h.choose_spec
end
section
variable {A D : Prop} (h : A ∧ D)
abbrev And.l := h.left
abbrev And.r := h.right
end


-- Apply a dependent function to arguments inferred from the surrounding expression.
-- Named families distinguish the parameter types from the function in dot notation.
namespace Function
def ArgFamily (α : Sort _) := α → Sort _
variable {α : Sort _} {β : ArgFamily α}
    (fn : ∀ x, β x)
abbrev infer1 {x} := fn x
-- Apply a function to the indicated local variable, supplied at the call site.
-- For example f.at_i is f i, and f.at_i.at_j is f i j.
abbrev at_i (value : α := by exact i) := fn value
abbrev at_j (value : α := by exact j) := fn value
abbrev at_x (value : α := by exact x) := fn value
abbrev at_a (value : α := by exact a) := fn value
abbrev at_v (value : α := by exact v) := fn value
abbrev at_s (value : α := by exact s) := fn value
abbrev at_t (value : α := by exact t) := fn value
abbrev at_n (value : α := by exact n) := fn value
abbrev at_b (value : α := by exact b) := fn value
abbrev at_σ (value : α := by exact σ) := fn value
abbrev at_y (value : α := by exact y) := fn value
abbrev at_z (value : α := by exact z) := fn value
abbrev at_r (value : α := by exact r) := fn value
abbrev at_m (value : α := by exact m) := fn value
-- The same convention applies to local hypotheses, e.g. f.at_h is f h.
-- Methods beginning with by_ solve the argument using the named tactic.
abbrev at_A (value : α := by exact A) := fn value
abbrev at_B (value : α := by exact «B») := fn value
abbrev at_D (value : α := by exact D) := fn value
abbrev at_F (value : α := by exact «F») := fn value
abbrev at_H (value : α := by exact H) := fn value
abbrev at_I (value : α := by exact I) := fn value
abbrev at_J (value : α := by exact «J») := fn value
abbrev at_K (value : α := by exact «K») := fn value
abbrev at_L (value : α := by exact «L») := fn value
abbrev at_P (value : α := by exact «P») := fn value
abbrev at_Q (value : α := by exact «Q») := fn value
abbrev at_R (value : α := by exact «R») := fn value
abbrev at_T (value : α := by exact «T») := fn value
abbrev at_U (value : α := by exact U) := fn value
abbrev at_X (value : α := by exact «X») := fn value
abbrev at_c (value : α := by exact c) := fn value
abbrev at_d (value : α := by exact d) := fn value
abbrev at_e (value : α := by exact e) := fn value
abbrev at_f (value : α := by exact f) := fn value
abbrev at_g (value : α := by exact g) := fn value
abbrev at_h (value : α := by exact h) := fn value
abbrev at_ha (value : α := by exact ha) := fn value
abbrev at_hb (value : α := by exact hb) := fn value
abbrev at_hc (value : α := by exact hc) := fn value
abbrev at_hd (value : α := by exact hd) := fn value
abbrev at_he (value : α := by exact he) := fn value
abbrev at_hf (value : α := by exact hf) := fn value
abbrev at_hg (value : α := by exact hg) := fn value
abbrev at_hi (value : α := by exact hi) := fn value
abbrev at_hk (value : α := by exact hk) := fn value
abbrev at_hm (value : α := by exact hm) := fn value
abbrev at_hn (value : α := by exact hn) := fn value
abbrev at_hp (value : α := by exact hp) := fn value
abbrev at_hq (value : α := by exact hq) := fn value
abbrev at_hr (value : α := by exact hr) := fn value
abbrev at_hs (value : α := by exact hs) := fn value
abbrev at_ht (value : α := by exact ht) := fn value
abbrev at_hu (value : α := by exact hu) := fn value
abbrev at_hv (value : α := by exact hv) := fn value
abbrev at_hx (value : α := by exact hx) := fn value
abbrev at_hy (value : α := by exact hy) := fn value
abbrev at_hz (value : α := by exact hz) := fn value
abbrev at_k (value : α := by exact «k») := fn value
abbrev at_l (value : α := by exact l) := fn value
abbrev at_p (value : α := by exact «p») := fn value
abbrev at_q (value : α := by exact q) := fn value
abbrev at_this (value : α := by exact this) := fn value
abbrev at_u (value : α := by exact «u») := fn value
abbrev at_w (value : α := by exact «w») := fn value
abbrev at_τ (value : α := by exact τ) := fn value
abbrev by_positivity (value : α := by positivity) := fn value
abbrev by_tauto (value : α := by tauto) := fn value
def ArgFamily2 (β : ArgFamily α) := ∀ x, β x → Sort _
variable {γ : ArgFamily2 β}
abbrev infer2 (f : ∀ x y, γ x y) {x y} := f x y
def ArgFamily3 (γ : ArgFamily2 β) := ∀ x y, γ x y → Sort _
variable {δ : ArgFamily3 γ}
abbrev infer3 (f : ∀ x y z, δ x y z) {x y z} := f x y z
end Function

-- Default arguments let callers supply routine proof terms such as By.positivity.
-- The original tactic runs at the call site with that goal and its local hypotheses.
section
variable {goal : Prop}
theorem By.tauto (h : goal := by tauto) : goal := h
theorem By.positivity (h : goal := by positivity) : goal := h
theorem By.simp (h : goal := by simp) : goal := h
theorem By.grind (h : goal := by grind) : goal := h
theorem By.omega (h : goal := by omega) : goal := h
theorem By.simp_all (h : goal := by simp_all) : goal := h
theorem By.decide (h : goal := by decide) : goal := h
theorem By.fun_prop (h : goal := by fun_prop) : goal := h
theorem By.norm_num (h : goal := by norm_num) : goal := h
theorem By.linarith (h : goal := by linarith) : goal := h
theorem By.simpa (h : goal := by simpa) : goal := h
end

-- Functions of one, two and three arguments, and constant functions. Writing constant functions of
-- several arguments as `k k x`, and leaving short-lived `have` and `let`
-- unnamed, follow Deicyde's PR 36.
notation:max "ν" xa:arg xb => fun xa => xb
notation:max "μ" xa:arg xb:arg xc => fun xa xb => xc
notation:max "names" xa:arg xb:arg xc:arg xd => fun xa xb xc => xd
notation:max "k" xa => fun _ => xa
notation:max "Q" xa:arg xb => ∀ xa, xb
notation:max "E" xa:arg xb => ∃ xa, xb
notation:max "tail" xa:arg xb:arg xc => ∀ᶠ xa in xb, xc
notation:max "J" "Local" xa:arg xb:arg xc => ∀ xa ∈ xb, xc
notation:max "S" xa:arg xb:67 => ∑ xa, xb
notation:max "fee" xa:arg xb:arg => (xa, xb)
notation:max "F" xa:arg xb:arg => xa xb
notation:max "G" xa:arg xb:arg xc:arg => xa xb xc
notation:max "W" xa:arg xb:arg xc:arg xd:arg => xa xb xc xd
notation:max "V" xa:arg xb:arg xc:arg => (xa xb).xc
notation:max "X" xa:arg xb:arg xc:arg xd:arg => (xa xb xc).xd
notation:max "w" xa:arg xb:arg xc:arg => xa F xb xc
-- Two arguments left to inference: `P f h` means `f _ _ h` (Deicyde's PR 36).
notation:max "P" xa:arg => xa _ _
notation:67 xa:67 "K" xb:arg xc => (xa).xb xc
notation:max "p" xa:arg xb => xa xb
notation:max "mk" xa:arg xb => ⟨xa, xb⟩
notation:max "receipt" xa:arg xb:arg xc => ⟨xa, xb, xc⟩
notation:max "B" xa:arg xb:arg => xa + xb
notation:max "M" xa:arg xb:arg => xa * xb
notation:max "C" xa:arg xb:arg => xa - xb
notation:max "OVal" xa:51 => 0 < xa
notation:max "Z" xa:51 => 0 ≤ xa
notation:max "T" xa:arg xb:arg => (xa : xb)
notation "J" => ?_
notation:max "Res" xa:arg => xa ..
notation:max "J" "B" xa:arg => 2 ^ xa
notation:max "u" xa:arg => xa + 1
notation:max "J" "C" xa:arg xb:arg => xa / xb
-- Pointwise assumptions on an indexed family: `Each Finite Y` means `∀ i, Finite (Y i)`.
-- The idea is from Deicyde's PR 36, where it is the notation `ΣK i Finite Y`.
abbrev _root_.Function.Each {ι α} (xa : α → Sort*) (xb : ι → α) := Q i xa F xb i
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
    lt_of_pow_lt_pow_left' padicValNat)
export _root_.Finset (range)
export _root_.WittVector (teichmuller)
export _root_.Fin (last)
end Nat
namespace LT.lt
export _root_ (neg_lt_self zpow_right_strictMono₀ div_le_div₀ pow_lt_pow_right_of_lt_one₀
    not_lt_of_ge eventually_ge_nhds Ioc_mem_nhdsGT Ioi_mem_nhds Ioo_mem_nhdsGT Ioo_mem_nhdsLT
    LSeries_one_eq_riemannZeta abs_of_pos add_pos add_pos_of_pos_of_nonneg div_le_div_iff₀
    div_le_div_of_nonneg_left div_le_iff₀ div_le_iff₀' div_le_one div_lt_div_iff_of_pos_right
    div_lt_iff₀ div_lt_iff₀' div_lt_one div_pos existsUnique_add_zsmul_mem_Ico exists_between
    ge_mem_nhds gt_mem_nhds half_pos inv_lt_one_of_one_lt₀ inv_mul_le_iff₀ le_div_iff₀ le_div_iff₀'
    le_inv_mul_iff₀ le_mem_nhds le_of_lt le_of_mul_le_mul_left le_of_mul_le_mul_right
    lt_add_of_pos_right lt_irrefl lt_max_of_lt_right lt_mem_nhds lt_min lt_of_le_of_lt
    lt_of_lt_of_le max_lt mul_le_mul_iff_left₀ mul_le_mul_iff_of_pos_left mul_le_mul_iff_right₀
    mul_lt_mul_of_pos_left mul_pos ne_of_lt neg_lt_neg neg_neg_of_pos nonpos_of_mul_nonpos_right
    not_le_of_gt not_lt_of_gt one_div_lt_one_div_of_lt one_lt_div one_lt_pow₀ pow_lt_one₀
    pow_lt_pow_left₀ pow_pos pow_unbounded_of_one_lt riemannZeta_ne_zero_of_one_lt_re sq_pos_of_pos
    sub_lt_self tendsto_pow_const_div_const_pow_of_one_lt zpow_pos)
export _root_.Real (rpow_def_of_pos logb_le_logb_of_le exp_log le_log_iff_exp_le log_le_iff_le_exp
    log_lt_iff_lt_exp log_neg log_pos rpow_le_rpow_iff rpow_pos_of_pos)
export _root_.Nat (pow_le_pow_right add_div div_eq_of_lt div_lt_iff_lt_mul le_div_iff_mul_le
    le_mul_of_pos_left le_mul_of_pos_right le_of_lt_succ lt_div_mul_add lt_of_succ_lt_succ
    mod_eq_of_lt mod_lt ne_zero_of_lt testBit_lt_two_pow zero_lt_of_lt)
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
    union_subset)
export _root_.Nat (sub_add_cancel pow_le_pow_left cast_sub div_pos exists_eq_add_of_le floor_le
    le_of_succ_le_succ lt_of_succ_le lt_succ_of_le mul_le_mul_right pow_le_pow_right succ_le_succ)
export _root_.Real (rpow_le_rpow_of_exponent_le one_le_rpow one_le_exp log_le_log log_nonneg
    log_nonpos norm_of_nonneg sq_sqrt sqrt_le_sqrt sqrt_sq)
export _root_.intervalIntegral (integral_mono_on integral_of_le)
export _root_.Fin (castLE castLE_injective)
end LE.le
namespace Filter.Tendsto
export _root_ (ge_of_tendsto squeeze_zero' tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_of_tendsto_of_tendsto_of_le_of_le')
export _root_.Filter (tendsto_atTop_mono)
end Filter.Tendsto
namespace Ne
export _root_ (hasDerivAt_inv one_lt_pow₀ logDeriv_mul left_ne_zero_of_smul div_mul_cancel₀ div_self
    inv_mul_cancel₀ inv_mul_eq_iff_eq_mul₀ le_of_pow_le_pow_left₀ mul_div_cancel_left₀
    mul_div_cancel_right₀ mul_div_cancel₀ mul_inv_cancel_left₀ mul_left_cancel₀ mul_right_injective₀
    ne_zero_of_dvd_ne_zero norm_smul_inv_norm pow_left_inj₀ smul_ne_zero zpow_add_one₀)
export _root_.Real (hasDerivAt_log log_div log_mul rpow_inv_natCast_pow)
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
notation:10 xa:11 "R" xb:10 => Trans.trans xa xb
-- At the start of a proposition these forms abbreviate two quantifiers and bounded
-- quantification. Their precedence keeps the existing infix R and K available.
notation:100 "R" xa:arg xb:arg xc => Q xa Q xb xc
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
notation:max "cap" xa => fun _ _ => xa
notation:max "J" "OVal" xa:arg xb => ∀ xa, 0 < xa → xb
notation:max "J" "P" xa:arg xb => fun _ _ xa => xb
notation:max "J" "V" xa:arg xb:arg => (xa · |>.xb)
notation:max "J" "w" xa:arg xb:arg => fun xc => xa (xb xc)
notation:max "J" "k" xa:arg => fun _ => xa
notation:max "J" "M" xa:arg => -xa
notation:max "J" "mk" xa:arg xb:arg => (xa xb).1
notation:max "J" "receipt" xa:arg xb:arg => (xa xb).2
notation:max "J" "E" xa:arg xb => ∃ xa, 0 < xa ∧ xb
notation:max "J" "Q" xa:arg xb:arg xc => ∀ xa, xb xa → xc
notation:max "Local" xa:arg xb => fun xa _ => xb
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
class abbrev NFld («K») := Field «K», NumberField «K», CharZero «K»

-- Bundle the two assumptions on ordinary finite nonempty types.
class FiniteNE (α : Sort*) : Prop where
  [fin : Finite α]
  [inh : Nonempty α]
attribute [instance 10] FiniteNE.fin FiniteNE.inh FiniteNE.mk

class abbrev FieldZero (α) := Field α, CharZero α
attribute [instance 10] FieldZero.toField FieldZero.toCharZero FieldZero.mk

-- Further meanings. A sign that stands here a second time has two of them: Lean takes the one with
-- more operands wherever so many follow, and the shorter one elsewhere.
notation:max "L" xa:arg xb:arg xc:arg xd:arg => ⟨xa, xb, xc, xd⟩
notation:max "names" xa:arg xb:arg xc:arg => fun xa => xb <| xc xa
notation:100 "K" xa => xa = 0
notation:max "W" xa:arg xb:arg xc:arg => if xa = xb then xc else 0
notation:max "X" xa:arg xb:arg xc:arg => ∀ xa, xb <| xc xa
notation:max "ν" xa:arg => 2 * xa
notation:max "μ" xa:arg => xa ^ 2
notation:max "names" xa:arg => xa / 2
notation:max "Q" xa:arg => 2 ^ xa
notation:max "E" xa:arg => fun xa => ?_
notation:max "μ" xa:arg xb:arg => if xa then xb else 0
notation:max "tail" xa:arg => xa ≠ 0
notation:max "names" xa:arg xb:arg => xa xb xb
notation:max "tail" xa:arg xb:arg => xa <| -xb
notation:max "S" xa:arg => ‖xa‖
notation:max "G" xa:arg xb:arg => ⟨_, xa, xb⟩
notation:max "W" xa:arg xb:arg => fun _ xa => xb
notation:max "V" xa:arg xb:arg => xa _ _ _ xb
notation:max "fee" xa:arg => xa - 1
notation:max "X" xa:arg xb:arg => xa / xb
notation:max "w" xa:arg xb:arg => xa xb |>.1
notation:max "F" xa:arg => xa ≤ 1
notation:max "G" xa:arg => xa = 1
notation:max "receipt" xa:arg xb:arg => fun xa => xb _
notation "ν" => -1
notation:max "W" xa:arg => xa → xa
notation:100 "R" xa:arg xb:arg => xa → xb
notation:max "V" xa:arg => ⟨_, xa⟩
notation:max "X" xa:arg => xa («k» := 0)
notation:max "w" xa:arg => xa ?_
notation:max "p" xa:arg => xa = _
notation:max "mk" xa:arg => xa 0
notation:max "receipt" xa:arg => fun _ => xa _
notation:max "B" xa:arg => 1 - xa
notation:max "M" xa:arg => ⟨xa, ?_⟩
notation:max "C" xa:arg => xa + xa
notation:max "T" xa:arg => fun _ => xa ..
notation:100 "R" xa:arg => xa ?_ ?_
notation:max "Local" xa:arg => 1 / xa
notation:max "L" xa:arg xb:arg xc:arg => ∑ xa ∈ xb, xc
notation:max "L" xa:arg xb:arg => xa fun _ => xb
notation:max "J" "L" xa:arg xb:arg => ⟨xa, xb⟩
notation:max "J" "S" xa:arg xb:arg xc:arg => fun xa : xb => xc
notation:max "J" "Z" xa:arg xb:arg xc:arg => fun xa => xb xc
notation:max "J" "tail" xa:arg xb:arg xc => fun xa => (xb xa, xc)
notation:max "J" "u" xa:arg xb:arg => fun xa xb => ?_
notation:max "L" xa:arg => -xa

namespace IndexedMap
scoped notation "u" xi:arg xa:arg xb => J Q xi xa xb xi
end IndexedMap
