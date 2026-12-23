-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

noncomputable section

open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step  := T v.resPrime.val ℝ ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    <| inv_pos.mpr <| by exact_mod_cast v.e_pos

lemma step_pos : OVal v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : T 1 ℝ≥0 < mk v.step v.step_pos.le := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ := (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero ·)
lemma valToReal_nonneg z : Z v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  names _ _ h WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
lemma toNNReal_exp {b } (hb : b ≠ 0) n :
    WithZeroMulInt.toNNReal hb F exp n = T b ℝ ^ n := rfl
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_exp n : v.valToReal F exp n = v.step ^ n :=
  toNNReal_exp ..
lemma abv_eq_val x : v.abv x = v.valToReal G v.valuation K x := by
  apply pow_left_inj₀ F v.abv.nonneg _ F v.valToReal_nonneg _ v.deg_pos.ne' |>.mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x } : x ≠ 0 → v.abv x = v.step ^ log G v.valuation K x := by
  intro hx
  rw [abv_eq_val, ← valToReal_exp, exp_log <| by simpa]

lemma abv_eq_step_zpow_iff x n : v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff x n : v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : E x v.abv x = v.step ^ n := by
  simpa [abv_eq_step_zpow_iff] using v.valuation_surjective ..

lemma abv_le_one_iff x : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by simpa using (by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le] : v.abv x ≤ v.abv 1
      ↔ v.valuation K x ≤ v.valuation K 1)
section
variable (x : 𝓞 K)
lemma abv_le_one : v.abv x ≤ 1 := v.abv_le_one_iff _ |>.mpr <| v.valuation_le_one x
lemma abv_eq_one_iff : v.abv x = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, v.abv_le_one x |>.ge_iff_eq]
end

lemma mem_pow_iff x (n : ℕ) : x ∈ v.asIdeal ^ n ↔ v.abv x ≤ v.step ^ (- T n ℤ) := by
  rw [abv_le_step_zpow_iff, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff x : IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  use μ h v v.abv_le_one mk x h
  intro h
  obtain ⟨y,rfl⟩:= HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      (ν v v.abv_le_one_iff x |>.mp <| h v: ∀ v: FinPlace K,v.valuation K x ≤ 1)
  exact y.property

lemma valuation_resPrime : v.valuation K v.resPrime.val = exp (- T v.e ℤ) := by
  have hp := v.resPrime.property.ne_zero
  rw [← map_natCast <| algebraMap F 𝓞 K K, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity <| by exact_mod_cast hp, (by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity <| v.asIdeal.under ℤ,
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    simp_all [under_int] : v.e = multiplicity ..)]

lemma abv_resPrime : v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast v.resPrime.property.one_lt

lemma isNontrivial : v.abv.IsNontrivial :=
  receipt _ (by exact_mod_cast v.resPrime.property.ne_zero) v.abv_resPrime_lt_one.ne
end FinPlace

section
variable {«R»} [CommRing «R»] [Nontrivial «R»]
def valuationOf {«w» : AbsoluteValue «R» ℝ} (hw : IsNonarchimedean «w») : Valuation «R» ℝ≥0 where
  toFun x := mk F «w» x w.nonneg x
  map_zero' := Subtype.ext <| map_zero «w»
  map_one' := Subtype.ext <| map_one «w»
  map_mul' x y := Subtype.ext <| map_mul ..
  map_add_le_max' x y := by
    apply NNReal.coe_le_coe.mp
    exact hw ..

lemma abv_le_one_of_isIntegral {«w» : AbsoluteValue «R» ℝ} (hw : IsNonarchimedean «w»)
    {x } (hx : IsIntegral ℤ x) : «w» x ≤ 1 :=
  (Valuation.integer.integers <| valuationOf hw).isIntegral_iff_v_le_one.mp hx.tower_top
end

namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {«w» : AbsoluteValue K ℝ} (hw : IsNonarchimedean «w») :
    v.abv.IsEquiv «w» ↔ Q x x ∈ v.asIdeal ↔ «w» x < 1 := by
  use μ h x v.abv_lt_one_iff x |>.symm.trans h.lt_one_iff
  intro h
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x <| v.abv_le_one_iff x |>.mp hx.le
  change x * b.val = a at e
  have hb  := b.property
  have ha : a ∈ v.asIdeal
  rwa [← abv_lt_one_iff, ← e, map_mul, v.abv_eq_one_iff _ |>.mpr hb, mul_one]
  have bw : «w» b.val = 1 :=
    abv_le_one_of_isIntegral hw b.val.property |>.antisymm
      <| not_lt.mp <| h _ |>.not.mp hb
  grind

lemma eq_of_equiv {v v' : FinPlace K} : v.abv.IsEquiv v'.abv → v = v' := by
  intro h
  apply HeightOneSpectrum.ext
  exact Ideal.ext ν x v.abv_lt_one_iff x |>.symm.trans <| h.lt_one_iff.trans <| v'.abv_lt_one_iff x

lemma abv_injective: Function.Injective <| abv (K:= K):= names _ _ h eq_of_equiv
    <| h ▸ AbsoluteValue.IsEquiv.rfl
lemma abv_eq_of_equiv {«w» }: v.abv.IsEquiv «w» → «w» v.resPrime.val = (v.resPrime.val: ℝ)⁻¹ → v.abv
    = «w» :=
  by
  intro h hp
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1
  apply Real.rpow_right_inj
    (v.abv.pos <| by exact_mod_cast v.resPrime.property.ne_zero) v.abv_resPrime_lt_one.ne |>.mp
  simpa  using congrFun e _ |>.trans <| hp.trans v.abv_resPrime.symm
  simp_all

@[simp] lemma abv_comap f («w» : FinPlace L) (x : K) :
    V w.comap f abv x = w.abv F f x := by
  let «u» := w.abv.comp f.injective
  rw [(by
    apply abv_eq_of_equiv
    rw [isEquiv_iff _ <| by
      intro x y
      change w.abv F f _ ≤ _
      rw [map_add]
      exact w.isNonarchimedean ..]
    intro
    rw [mem_comap_asIdeal, ← abv_lt_one_iff]
    rfl
    simp
    change w.abv F f _ = _
    rw [map_natCast, abv_resPrime] : V w.comap f abv = «u»)]
  rfl
end FinPlace

namespace PPlace
lemma exists_abv_eq {«w» : AbsoluteValue K ℝ} : IsNonarchimedean «w» → p.Prime → «w» p = (p : ℝ)⁻¹ →
    ∃ v : PPlace K p, v.val.abv = «w» :=
  by
  intro hw h hp
  let «u» := valuationOf hw
  let I := Ideal.comap (algebraMap F 𝓞 K K |>.codRestrict u.valuationSubring
    ν x abv_le_one_of_isIntegral hw x.property) <| IsLocalRing.maximalIdeal u.valuationSubring
  have hj x : x ∈ I ↔ «w» _ < 1 := u.mem_maximalIdeal_iff
  have hI : T p F 𝓞 K ∈ I
  apply hj _ |>.mpr
  simpa using hp ▸ inv_lt_one_of_one_lt₀ <| by exact_mod_cast h.one_lt
  let v : FinPlace K := .«mk» I inferInstance <| by
    intro e
    rw [e] at hI
    exact Nat.cast_ne_zero.mpr h.ne_zero hI
  have e := v.prime_mem_iff p h |>.mp hI
  use .«mk» v e, v.abv_eq_of_equiv (v.isEquiv_iff hw |>.mpr hj) <| by rwa [e]

lemma abv_injective : Function.Injective fun v : PPlace K p => v.val.abv :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace

namespace Place
variable (v : Place K)

lemma isNontrivial : v.abv.IsNontrivial := by
  cases v with
  | inf «w»
  | fin «w» => exact w.isNontrivial

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply V Set.finite_range inf subset
  intro v h
  cases v
  exact .intro _ rfl
  exact False.elim <| not_isInf_fin _ h

open Filter
lemma eventually_iff_fin {«P» : Place K → Prop} :
    (tail v cofinite «P» v) ↔ tail «w» cofinite «P» <| fin «w» := by
  use ν h h.preimage  fun _ _ _ _ => fin.inj
  intro h
  apply V finite_isInf.union F h.image fin subset
  intro v hv
  cases v
  exact Or.inl <| isInf_inf _
  exact Or.inr receipt _ hv rfl

lemma eventually_one {x } : x ≠ 0 → ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  intro hx
  rw [eventually_iff_fin]
  filter_upwards [FinitePlace.hasFiniteMulSupport hx |>.preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn] with «w» hw
  apply pow_left_inj₀ (fin «w» |>.abv.nonneg _) zero_le_one w.deg_pos.ne' |>.mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x } (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : Place K => v.abv x :=
  eventually_cofinite.mp <| eventually_one hx

lemma eventually_le_one x : ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  simp [hx]
  exact eventually_one hx |>.mono μ _ h h.le

lemma eventually_log x : ∀ᶠ v : Place K in cofinite, Real.log F v.abv x = 0 := by
  by_cases hx : x = 0
  simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log x :
    Function.HasFiniteSupport fun v : Place K => Real.log <| v.abv x :=
  eventually_cofinite.mp <| eventually_log x
end Place

lemma FinPlace.finite_resPrime K [Field K] [NumberField K] p :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  apply (Filter.eventually_cofinite.mp <| Place.eventually_iff_fin.mp
    <| Place.eventually_one (x := T p K) <| by exact_mod_cast h.ne_zero).subset
  rintro v rfl
  exact v.abv_resPrime_lt_one.ne
  grind

lemma Place.finite_base K [Field K] [NumberField K] b :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply FinPlace.finite_resPrime .. |>.image fin |>.subset
    rintro (_ | «w») h
    cases h
    use «w»
    constructor
    exact congrArg Subtype.val <| Option.some.inj h
    rfl

lemma Place.finite_comap f (v : Place K) : {«w» : Place L | w.comap f = v}.Finite := by
  apply finite_base .. |>.subset
  rintro «w» rfl
  exact w.base_comap f |>.symm
