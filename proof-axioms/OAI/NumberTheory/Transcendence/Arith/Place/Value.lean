module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

@[expose] public noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ := fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by rfl

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, NumberField.HeightOneSpectrum.adicAbv_def]
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step {x : K} (hx : x ≠ 0) : v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) : v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) : v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simpa [abv_eq_step_zpow_iff] using v.valuation_surjective K _

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 := (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) : x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma finite_int {a : 𝓞 K} (ha : a ≠ 0) :
    Function.HasFiniteMulSupport fun w : FinPlace K => w.mathlib (a : K) := by
  refine (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp ha)).subset fun w hw => ?_
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  exact not_not.mp fun h => hw ((w.adicAbv_coe_eq_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) a).mpr h)

lemma isIntegral_iff (x : K) : IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, fun h => ?_⟩
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime : v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), e]

lemma abv_resPrime : v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

section
variable {R : Type*} [CommRing R] [Nontrivial R]

private def valuationOf {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w) : Valuation R ℝ≥0 where
  toFun x := ⟨w x, w.nonneg x⟩
  map_zero' := Subtype.ext (map_zero w)
  map_one' := Subtype.ext (map_one w)
  map_mul' x y := Subtype.ext (map_mul w x y)
  map_add_le_max' x y := by
    apply NNReal.coe_le_coe.mp
    erw [NNReal.coe_max]
    exact hw x y

lemma abv_le_one_of_isIntegral {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 :=
  (Valuation.integer.integers (valuationOf hw)).isIntegral_iff_v_le_one.mp hx.tower_top

end

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, fun h => ?_⟩
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial fun x hx => ?_
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rwa [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  grind

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    simpa [Real.rpow_one] using (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  simp_all

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) : ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  -- Pull the maximal ideal of the valuation ring back to the integers.
  let u := valuationOf hw
  let j := (algebraMap (𝓞 K) K).codRestrict u.valuationSubring
    (fun x => show w (x : K) ≤ 1 from abv_le_one_of_isIntegral hw x.property)
  let I := Ideal.comap j (IsLocalRing.maximalIdeal u.valuationSubring)
  have hj (x : 𝓞 K) : x ∈ I ↔ w (x : K) < 1 := u.mem_maximalIdeal_iff (a := j x)
  have hI : (p : 𝓞 K) ∈ I := (hj _).mpr (by simpa using hl)
  have h0 : I ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hI
    exact (Nat.cast_ne_zero.mpr h.ne_zero) hI
  let v : FinPlace K := ⟨I, inferInstance, h0⟩
  have e := (v.prime_mem_iff p h).mp hI
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv ((v.isEquiv_iff hw).mpr hj) (by rwa [e])⟩

lemma abv_injective : Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) : (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  cases v with
  | inf w => exact w.isNontrivial
  | fin w => exact w.isNontrivial

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  refine (Set.finite_range (inf (K := K))).subset fun v h => ?_
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  refine (finite_isInf.union (h.image fin)).subset fun v hv => ?_
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) : ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    filter_upwards [FinPlace.finite_int ha, FinPlace.finite_int (nonZeroDivisors.ne_zero hb)]
      with w h₁ h₂
    exact (map_div₀ _ _ _).trans (by rw [h₁, h₂, div_one])
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) : ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) : ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · grind

instance : Fintype (PPlace K p) := (FinPlace.finite_resPrime K p).fintype

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) : {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance : Countable (Place K) := Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith
