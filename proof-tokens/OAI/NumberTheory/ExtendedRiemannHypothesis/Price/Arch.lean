import FLT.Terms
noncomputable section
section
-- Shared facts about primes, collected from modules adapted from OpenAI.

attribute [instance] instFactPrimeValNat
variable («p» : ℕ) [h : Fact p.Prime]
lemma _root_.Nat.prime_one_lt : 1 < («p» : ℝ) := by exact_mod_cast h.out.one_lt
lemma _root_.NumberTheory.prime_pos : 0 < («p» : ℝ) := one_pos.trans p.prime_one_lt
def _root_.Nat.prime_log_pos := Real.log_pos p.prime_one_lt
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»]
/-- Fourth roots used in the square construction. -/
def _root_.Cyclic.Shape.Root («w» : «K»)  := «w»^2 = -1

def _root_.Fin.shapeRow («w» z : «K») : Fin 2 → «K» := ![1 - z, «w» + «w»*z]

/-- Log norm of a flag for the two signs of z². -/
def _root_.Bool.weightLog (short : Bool)  := if short then 0 else Real.log 2 / 2

abbrev _root_.Cyclic.Qbar := AlgebraicClosure ℚ

def _root_.Function.primeSum (g : FnR Nat.Primes)  := ∑ᶠ «p» , g «p» * Real.log p.val

/-- Budget, ex δ and frame size. Uses numerical upper bound
−2γ − 2 log (2π) < −4.65. -/
def _root_.Real.cyclicBudget q   := 2 * q.log + 2 * (q / C q 1 * q.log - Real.log C q 1) - 4.65

abbrev _root_.Cyclic.LocalPred := («p» : Nat.Primes) → ℝ → p.val.PadicAlgCl → FnP ℝ

/-- A pair of conjugate local tests on the primitive rational ratio X/Y. -/
def _root_.Function.Global («Local» : Cyclic.LocalPred)  :=
  ∀ («X» Y : ℤ) q A g,
    Y ≠ 0 → «X» ≠ Y → 1 < q → q ≤ 2 → g.HasFiniteSupport →
    Real.log (√‖ T «X» ℂ‖ + √‖ T Y ℂ‖) ≤ A →
    (∀ «p» : Nat.Primes, Max.max ‖ T «X» p.val.PadicAlgCl‖ ‖ T Y p.val.PadicAlgCl‖ = 1 ∧
      ∀ r : p.val.PadicAlgCl, r^2 = «X» / Y →
        ∃ a b, «Local» «p» q r a ∧ «Local» «p» q J M r b ∧ 2 * g «p» ≤ a + b) →
    9 ≤ A → Function.primeSum g ≤ A + Real.log 2 + Max.max 0 (Real.log 4.001 + q.cyclicBudget)

/-! Convenience lemmas for prime sums and valuations. -/

structure _root_.Cyclic.HasPrimeSum (f : Nat.Primes → ℝ) x  where
  fin : f.HasFiniteSupport
  eq : f.primeSum = x

lemma _root_.Nat.hasPrimeSumFactorization (n : ℕ) : Cyclic.HasPrimeSum (n.factorization ·.val) <|
    Real.log n :=
    by
  constructor
  exact n.factorization.hasFiniteSupport.comp  (by simp)
    |>.comp_of_injective (g := fun «p» : Nat.Primes => p.val) Subtype.val_injective
  rw [Real.log_nat_eq_sum_factorization]
  refine finsum_subtype_eq_finsum_cond (f := ν «p» n.factorization «p» * Real.log
      «p») Nat.Prime R finsum_cond_eq_sum_of_cond_iff _ J
  intro «p» hp
  have : n.factorization «p» ≠ 0
  simp_all
  apply iff_of_true _ <| Finsupp.mem_support_iff.mpr this
  by_contra h; simp_all

lemma _root_.Cyclic.HasPrimeSum.two : Cyclic.HasPrimeSum (if ·.val = 2 then 1 else 0) <| Real.log 2
    := by
  simpa [Nat.prime_two.factorization, Finsupp.single_apply, eq_comm] using
      Nat.hasPrimeSumFactorization 2
end

section
open NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
-/

-- APIs intended for uniform use over number fields

variable («K») [Field «K»]
/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev _root_.FinPlace := IsDedekindDomain.HeightOneSpectrum <| 𝓞 «K»

/-- A place of a number field. -/
inductive _root_.Place
| inf (v : InfinitePlace «K»)
| fin (v : FinPlace «K»)

variable {«K»} [NumberField «K»] {«L»} [Field L] [NumberField L] (v : FinPlace «K»)
/-- The rational prime below a prime. -/
def _root_.FinPlace.resPrime : Nat.Primes := mk w Ideal.absNorm v.asIdeal.under ℤ
    Nat.absNorm_under_prime _

lemma _root_.FinPlace.resPrime_mem : T v.resPrime.val F 𝓞 «K» ∈ v.asIdeal := Int.absNorm_under_mem _

lemma _root_.FinPlace.intCast_mem (n : ℤ) : T n F 𝓞 «K» ∈ v.asIdeal ↔ T v.resPrime.val ℤ ∣ n :=
  Int.cast_mem_ideal_iff

variable (n : ℕ)
lemma _root_.FinPlace.natCast_mem : T n F 𝓞 «K» ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma _root_.FinPlace.prime_mem_iff (hn : n.Prime) : T n F 𝓞 «K» ∈ v.asIdeal ↔ v.resPrime.val = n :=
    by
  rw [FinPlace.natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma _root_.FinPlace.under_int : v.asIdeal.under ℤ = Ideal.span {T v.resPrime.val ℤ} :=
  Int.ideal_span_absNorm_eq_self _ |>.symm

abbrev _root_.FinPlace.place : Place «K» := .fin v

/-- Absolute ramification index. -/
def _root_.FinPlace.e  := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def _root_.FinPlace.f  := v.asIdeal.inertiaDeg ℤ

def _root_.FinPlace.deg  := v.e * v.f

lemma _root_.FinPlace.e_pos : OVal v.e := Ideal.ramificationIdx_pos ..

lemma _root_.FinPlace.f_pos : OVal v.f := Ideal.inertiaDeg_pos ..

lemma _root_.FinPlace.deg_pos : OVal v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def _root_.FinPlace.mathlib  := FinitePlace.equivHeightOneSpectrum.symm v

lemma _root_.FinPlace.absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  Ideal.absNorm_pow_inertiaDeg .. |>.symm

lemma _root_.FinPlace.isNonarchimedean' : IsNonarchimedean (v.mathlib.val · ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rw [← Real.rpow_max]
  apply Real.rpow_le_rpow _ Res v.mathlib.add_le
  all_goals positivity

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def _root_.FinPlace.abv : AbsoluteValue «K» ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y := by rw [map_mul, Real.mul_rpow F v.mathlib.val.nonneg x <| v.mathlib.val.nonneg y]
  nonneg' x := by positivity
  eq_zero' x :=
    V Real.rpow_eq_zero_iff_of_nonneg F v.mathlib.val.nonneg x trans
      ⟨by simp_all,
        (⟨v.mathlib.val.eq_zero.mpr ·, inv_ne_zero <| Nat.cast_ne_zero.mpr v.deg_pos.ne'⟩)⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    ν x by positivity

lemma _root_.FinPlace.isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma _root_.FinPlace.abv_pow_deg x : v.abv x ^ v.deg = v.mathlib x :=
  v.deg_pos.ne'.rpow_inv_natCast_pow eK v.mathlib.val.nonneg

variable (g : «K» →+* L) («w» : FinPlace L)
/-- Restrict a finite place along a field embedding. -/
def _root_.FinPlace.comap : FinPlace «K» :=
  letI := g.toAlgebra
  «w».under _

omit [NumberField «K»] [NumberField L] in
@[simp] lemma _root_.FinPlace.mem_comap_asIdeal (x : 𝓞 «K») :
    x ∈ V w.comap g asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma _root_.FinPlace.resPrime_comap :
    V w.comap g resPrime = w.resPrime := by
  refine Subtype.ext (w.prime_mem_iff _ (by grind) J).symm
  simpa  using w.comap g |>.resPrime_mem

section
variable («K»)
/-- A finite place of specified residue characteristic `p`. -/
abbrev _root_.Nat.PPlace «p» :=
  {v : FinPlace «K» // v.resPrime.val = «p»}

end
def _root_.Nat.PPlace.place {«p»} : Nat.PPlace «K» «p» → Place «K» := ν v .fin v.val

section
variable (v : Place «K»)
/-- Normalized to extend the usual absolute values on ℚ. -/
def _root_.Place.abv  := match v with
  | .inf «w» => w.val
  | .fin «w» => w.abv

def _root_.Place.deg  := match v with
  | .inf «w» => w.mult
  | .fin «w» => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def _root_.Place.base  := match v with
  | .inf _ => Option.none
  | .fin «w» => Option.some w.resPrime

def _root_.Place.IsInf  := v.base = Option.none

def _root_.Place.weight  := v.deg / T G Module.finrank ℚ «K» ℝ

variable («w» : InfinitePlace «K») (z : FinPlace «K»)
@[simp] lemma _root_.Place.abv_fin : V Place.fin z abv = z.abv := rfl

omit [NumberField «K»] in
@[simp] lemma _root_.Place.deg_inf : V Place.inf «w» deg = w.mult := rfl

omit [NumberField «K»] in
@[simp] lemma _root_.Place.deg_fin : V Place.fin z deg = z.deg := rfl

@[simp] lemma _root_.Place.base_inf : V Place.inf «w» base = Option.none := rfl

@[simp] lemma _root_.Place.base_fin : V Place.fin z base = Option.some z.resPrime := rfl

@[simp] lemma _root_.Place.isInf_inf : Place.inf «w» |>.IsInf := rfl

@[simp] lemma _root_.Place.IsInf.not_isInf_fin : ¬ V Place.fin z IsInf := Option.some_ne_none _

omit [NumberField «K»] in
@[simp] lemma _root_.FinPlace.place_eq : z.place = Place.fin z := rfl

lemma _root_.Place.weight_pos : OVal v.weight :=
  div_pos (Nat.cast_pos.mpr <| by
    cases v with
    | inf  => exact InfinitePlace.mult_pos
    | fin «w» => exact w.deg_pos) <| Nat.cast_pos.mpr Module.finrank_pos

variable (f : «K» →+* L) («w» : Place L)
/-- Restrict along a field embedding. -/
def _root_.Place.comap : Place «K» := match «w» with
  | .inf z => .inf <| z.comap f
  | .fin z => .fin <| z.comap f

@[simp] lemma _root_.Place.base_comap : V w.comap f base = w.base := by
  cases «w» <;> simp [Place.comap]

end
lemma _root_.FinPlace.abv_lt_one_iff (x : 𝓞 «K») : v.abv x < 1 ↔ x ∈ v.asIdeal := by
  rw [← pow_lt_one_iff_of_nonneg eK v.abv.nonneg v.deg_pos.ne', v.abv_pow_deg, FinPlace.mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  grind [FinitePlace.norm_lt_one_iff_mem]
end

section
open NumberField WithZero NNReal

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

variable {«K»} [Field «K»] [NumberField «K»] (v : FinPlace «K»)
/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def _root_.FinPlace.step  := T v.resPrime.val ℝ ^ (v.e : ℝ)⁻¹

lemma _root_.FinPlace.one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    p inv_pos.mpr by exact_mod_cast v.e_pos

def _root_.FinPlace.step_pos := zero_lt_one.trans v.one_lt_step

lemma _root_.FinPlace.step_pow_e : v.step ^ v.e = v.resPrime.val :=
  v.e_pos.ne'.rpow_inv_natCast_pow <| by positivity

lemma _root_.FinPlace.step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [FinPlace.deg, pow_mul, FinPlace.step_pow_e, FinPlace.absNorm_eq, Nat.cast_pow]

lemma _root_.FinPlace.one_lt_step_nn : T 1 ℝ≥0 < mk v.step v.step_pos.le := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def _root_.FinPlace.valToReal : ℤᵐ⁰ → ℝ := (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero ·)

lemma _root_.FinPlace.valToReal_nonneg z : Z v.valToReal z := NNReal.coe_nonneg _

lemma _root_.FinPlace.valToReal_strictMono : StrictMono v.valToReal :=
  J P h WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

@[simp] lemma _root_.FinPlace.valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma _root_.FinPlace.valToReal_exp n : v.valToReal F exp n = v.step ^ n :=
 rfl

variable (x)
lemma _root_.FinPlace.abv_eq_val : v.abv x = v.valToReal G v.valuation «K» x := by
  apply X v.deg_pos.ne'.pow_left_inj₀ eK v.abv.nonneg eK v.valToReal_nonneg mp
  rw [FinPlace.abv_pow_deg, FinPlace.mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation «K» x = z
  by_cases hz : z = 0
  simp [hz, v.deg_pos.ne'.zero_pow]
  rw [← exp_log hz, FinPlace.valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, FinPlace.step_pow_deg]
  rfl

lemma _root_.FinPlace.abv_eq_step_zpow_iff n : v.abv x = v.step ^ n ↔ v.valuation «K» x = exp n :=
    by
  rw [FinPlace.abv_eq_val, ← FinPlace.valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma _root_.FinPlace.abv_le_one_iff : v.abv x ≤ 1 ↔ v.valuation «K» x ≤ 1 := by
  simp [FinPlace.abv_eq_val, ← v.valToReal_strictMono.le_iff_le, FinPlace.valToReal]

section
variable (x : 𝓞 «K»)
def _root_.FinPlace.abv_le_one := v.abv_le_one_iff _ K mpr v.valuation_le_one x

lemma _root_.FinPlace.abv_eq_one_iff : v.abv x = 1 ↔ x ∉ v.asIdeal := by
  rw [← FinPlace.abv_lt_one_iff, not_lt, v.abv_le_one x |>.ge_iff_eq]

lemma _root_.FinPlace.mem_pow_iff (n : ℕ) : x ∈ v.asIdeal ^ n ↔ v.abv x ≤ v.step ^ J M T n ℤ := by
  rw [FinPlace.abv_eq_val, ← FinPlace.valToReal_exp, v.valToReal_strictMono.le_iff_le,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_le_pow_iff_mem]

end
lemma _root_.FinPlace.isIntegral_iff : IsIntegral ℤ x ↔ ∀ v : FinPlace «K», v.abv x ≤ 1 := by
  use μ h v v.abv_le_one mk x h
  intro h
  obtain ⟨y, rfl⟩:= IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one «K» x (ν v
      FinPlace.abv_le_one_iff v x F
      h v)
  exact y.property

lemma _root_.FinPlace.abv_resPrime : v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [FinPlace.abv_eq_val]
  have := v.resPrime.property.ne_zero
  rw [← map_natCast <| Algebra.algebraMap F 𝓞 «K» «K»,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity <| by positivity, ← (by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity <| v.asIdeal.under ℤ,
      FinPlace.under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    simp_all [FinPlace.under_int] : v.e = multiplicity ..), FinPlace.valToReal_exp, zpow_neg,
        zpow_natCast, FinPlace.step_pow_e]

lemma _root_.FinPlace.abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [FinPlace.abv_resPrime]
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast v.resPrime.property.one_lt

lemma _root_.FinPlace.isNontrivial : v.abv.IsNontrivial :=
  receipt _ (by exact_mod_cast v.resPrime.property.ne_zero) v.abv_resPrime_lt_one.ne

variable {«R»} [CommRing «R»] [Nontrivial «R»]
def _root_.IsNonarchimedean.valuationOf {«w» : AbsoluteValue «R» ℝ} (hw : IsNonarchimedean «w») :
    Valuation «R» ℝ≥0 where
  toFun x := mk F «w» x w.nonneg x
  map_zero' := Subtype.ext <| map_zero «w»
  map_one' := Subtype.ext <| map_one «w»
  map_mul' x y := Subtype.ext Res map_mul
  map_add_le_max' x y := by
    apply NNReal.coe_le_coe.mp
    tauto

lemma _root_.IsNonarchimedean.abv_le_one_of_isIntegral {«w» : AbsoluteValue «R» ℝ} (hw :
    IsNonarchimedean «w»)
    {x } : IsIntegral ℤ x → «w» x ≤ 1 := ν hx Valuation.integer.integers hw.valuationOf
        |>.isIntegral_iff_v_le_one.mp hx.tower_top

lemma _root_.FinPlace.isEquiv_iff {«w» : AbsoluteValue ..} (hw : IsNonarchimedean «w») :
    v.abv.IsEquiv «w» ↔ Q x x ∈ v.asIdeal ↔ «w» x < 1 := by
  use μ h x v.abv_lt_one_iff x |>.symm.trans h.lt_one_iff
  intro h
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial
  intro x hx
  let receipt a b e := v.exists_primeCompl_mul_eq_of_integer x G v.abv_le_one_iff x hx.le
  change x * b.val = a at e
  have : a ∈ v.asIdeal
  rwa [← FinPlace.abv_lt_one_iff, ← e, map_mul, v.abv_eq_one_iff _ |>.mpr b.property, mul_one]
  have : «w» b.val = 1 :=
    V hw.abv_le_one_of_isIntegral b.val.property antisymm w not_lt.mp V h _ not.mp b.property
  grind

lemma _root_.FinPlace.abv_injective: Function.Injective <| FinPlace.abv («K»:= «K»):= by
  intro a b e
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [← FinPlace.abv_lt_one_iff, ← FinPlace.abv_lt_one_iff, e]

lemma _root_.FinPlace.abv_eq_of_equiv {«w» }: v.abv.IsEquiv «w» → «w» v.resPrime.val =
    (v.resPrime.val: ℝ)⁻¹ → v.abv
    = «w» :=
  by
  intro h hp
  let receipt r _ e := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have : r = 1
  apply Real.rpow_right_inj
    (v.abv.pos <| by exact_mod_cast v.resPrime.property.ne_zero) v.abv_resPrime_lt_one.ne |>.mp
  simpa  using V e.congrFun _ trans F hp.trans v.abv_resPrime.symm
  simp_all

@[simp] lemma _root_.FinPlace.abv_comap {«K» «L»} [Field «K»] [NumberField «K»] [Field L]
    [NumberField
    L] f («w» : FinPlace L) (x : «K») :
    V w.comap f abv x = w.abv F f x := by
  let := w.abv.comp f.injective
  apply DFunLike.congr_fun (by
    apply FinPlace.abv_eq_of_equiv
    rw [FinPlace.isEquiv_iff _ <| by
      intro x y
      change w.abv eK f ≤ _
      rw [map_add]
      exact w.isNonarchimedean ..]
    intro
    exact V w.abv_lt_one_iff _ symm
    simp
    change w.abv eK f = _
    rw [map_natCast, FinPlace.abv_resPrime] : V w.comap f abv = this)

lemma _root_.Place.isNontrivial (v : Place «K») : v.abv.IsNontrivial := by
  cases v with
  | inf «w»
  | fin «w» => exact w.isNontrivial

lemma _root_.Place.finite_isInf : {v : Place «K» | v.IsInf}.Finite := by
  apply V Set.finite_range Place.inf subset
  intro v h
  cases v
  tauto
  tauto

lemma _root_.Place.eventually_iff_fin {«P» : Place «K» → Prop} :
    (tail v Filter.cofinite «P» v) ↔ tail «w» Filter.cofinite «P» <| Place.fin «w» := by
  use ν h h.preimage <| by simp
  intro h
  apply V Place.finite_isInf.union F h.image Place.fin subset
  intro v hv
  cases v
  tauto
  tauto

lemma _root_.Not.eventually_one {x } : x ≠ 0 → ∀ᶠ v : Place «K» in Filter.cofinite, v.abv x = 1 :=
    by
  intro hx
  rw [Place.eventually_iff_fin]
  filter_upwards [FinitePlace.hasFiniteMulSupport hx |>.preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn] with «w» hw
  apply X w.deg_pos.ne'.pow_left_inj₀ (by simp) zero_le_one mp
  rwa [Place.abv_fin, w.abv_pow_deg, one_pow]

lemma _root_.Place.eventually_log : ∀ᶠ v : Place «K» in Filter.cofinite, Real.log F v.abv x = 0 :=
    by
  by_cases hx : x = 0
  simp_all
  filter_upwards [hx.eventually_one] with v hv
  simp_all

lemma _root_.Place.hasFiniteSupport_log :
    Function.HasFiniteSupport fun v : Place «K» => Real.log <| v.abv x :=
  Filter.eventually_cofinite.mp <| Place.eventually_log x

variable («K»)
lemma _root_.Nat.finite_resPrime «p» :
    {v : FinPlace «K» | v.resPrime.val = «p»}.Finite := by
  by_cases h : p.Prime
  apply (Filter.eventually_cofinite.mp p Place.eventually_iff_fin.mp Not.eventually_one (x :=
      T «p» «K») <| by exact_mod_cast h.ne_zero).subset
  rintro v rfl
  exact v.abv_resPrime_lt_one.ne
  grind

lemma _root_.Option.finite_base b :
    {v : Place «K» | v.base = b}.Finite := by
  cases b
  exact Place.finite_isInf
  apply Nat.finite_resPrime .. |>.image Place.fin |>.subset
  rintro (_ | «w») h
  cases h
  use «w»
  constructor
  exact congrArg Subtype.val <| Option.some.inj h
  rfl

lemma _root_.RingHom.finite_comap {«K» «L»} [Field «K»] [NumberField «K»] [Field L]
    [NumberField L] f
    (v : Place «K») : {«w» : Place L | w.comap f = v}.Finite := by
  apply V v.base.finite_base L subset
  rintro «w» rfl
  simp
end

section
open NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Finite places and embeddings

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* A chosen embedding of the field into an algebraic closure of ℚ_p.
* `PPlace.card_fiber` giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section

open Classical

variable {«K» : Type*} [Field «K»] [NumberField «K»] («p») [Fact p.Prime] {«F»} [NormedField «F»]
    [NormedAlgebra ℚ_[«p»] «F»] [IsUltrametricDist «F»] (σ : «K» →+* «F»)
lemma _root_.Nat.exists_place : ∃ v : p.PPlace «K», v.val.abv = NumberField.place σ := by
  let «w» := NumberField.place σ
  have h : p.Prime := Fact.out
  have hw : IsNonarchimedean «w»
  intro x y
  change ‖σ _‖ ≤ Max.max ‖σ x‖ ‖σ y‖
  grind [ IsUltrametricDist.norm_add_le_max]
  have : «w» «p» = («p» : ℝ)⁻¹
  change ‖σ «p»‖ = _
  rw [map_natCast, ← map_natCast <| Algebra.algebraMap ℚ_[«p»] «F», norm_algebraMap', Padic.norm_p]
  let «u» := hw.valuationOf
  let I := Ideal.comap (X Algebra.algebraMap F 𝓞 «K» «K» codRestrict u.valuationSubring ν x
      hw.abv_le_one_of_isIntegral x.property) F IsLocalRing.maximalIdeal u.valuationSubring
  have hj x : x ∈ I ↔ «w» _ < 1 := u.mem_maximalIdeal_iff
  have : T «p» F 𝓞 «K» ∈ I
  apply hj _ |>.mpr
  simpa using this ▸ inv_lt_one_of_one_lt₀ <| by exact_mod_cast h.one_lt
  let v : FinPlace «K» := .«mk» I inferInstance <| by
    intro e
    rw [e] at this
    exact Nat.cast_ne_zero.mpr h.ne_zero this
  have := v.prime_mem_iff «p» h this
  use .«mk» v this, v.abv_eq_of_equiv F V v.isEquiv_iff hw mpr hj <| by rw [this]; assumption

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def _root_.RingHom.ofHom := V p.exists_place σ choose

@[simp] lemma _root_.Nat.abv_ofHom x : V σ.ofHom «p» val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [RingHom.ofHom, Nat.exists_place .. |>.choose_spec]

variable {«p»}
abbrev _root_.RingHom.ofEmb (σ : «K» →+* p.PadicAlgCl) := σ.ofHom «p»

instance : Nonempty F p.PPlace «K» := ⟨RingHom.ofEmb <| Classical.arbitrary _⟩

variable (v : Nat.PPlace «K» «p»)
lemma _root_.Nat.PPlace.card_fiber «F» [NormedField «F»] [NormedAlgebra ℚ_[«p»] «F»]
    [IsUltrametricDist «F»] [IsAlgClosed «F»] :
    Nat.card {σ : «K» →+* «F» // σ.ofHom «p» = v} = v.val.deg := by
  have  := RingHom.charZero_iff (Algebra.algebraMap ℚ_[«p»] «F»).injective inferInstance
  let n := Fintype.card w ClassGroup 𝓞 «K»
  have hn : OVal n := Fintype.card_pos
  obtain ⟨x,hx⟩ : E x Ideal.span {x} = v.val.asIdeal ^ n
  have : Submodule.IsPrincipal <| v.val.asIdeal ^ n
  apply ClassGroup.mk0_eq_one_iff _ |>.mp
  change ClassGroup.mk0 J G ⟨v.val.asIdeal, mem_nonZeroDivisors_of_ne_zero v.val.ne_bot⟩ n = 1
  simpa only [map_pow] using pow_card_eq_one
  exact this.principal.imp k Eq.symm
  have : v.val.abv x = (v.val.step ^ n)⁻¹
  rw [← zpow_natCast, ← zpow_neg, FinPlace.abv_eq_step_zpow_iff,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.val.intValuation_eq_exp_neg_multiplicity <| mt Ideal.span_singleton_eq_bot.mpr <| hx.symm ▸
      v.val.ne_bot.pow_ne_zero _,
    hx, multiplicity_pow_self v.val.ne_bot v.val.irreducible.not_isUnit]
  refine pow_right_strictAnti₀ (a := v.val.abv x) J J |>.injective J
  simpa [this] using inv_pos.mpr F v.val.step_pos.pow_pos n
  exact this ▸ inv_lt_one_of_one_lt₀ <| one_lt_pow₀ v.val.one_lt_step hn.ne'
  calc
    _ = ∏ _ : {σ : «K» →+* «F» // σ.ofHom «p» = v}, v.val.abv x := by simp
    _ = ∏ σ : «K» →+* «F», ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (RingHom.ofHom «p» · = v)]
      have h2 (σ : {σ : «K» →+* «F» // ¬σ.ofHom «p» = v}) : ‖σ.val x‖ = 1
      rw [← p.abv_ofHom, FinPlace.abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, hx]
      exact ν hle σ.property w Subtype.ext IsDedekindDomain.HeightOneSpectrum.ext G
          v.val.isMaximal.eq_of_le V σ.val.ofHom «p» val.isPrime.ne_top F Ideal.IsPrime.le_of_pow_le
          hle
      simp_rw [h2, Finset.prod_const_one, mul_one]
      congr with ⟨σ,rfl⟩
      simp
    _ = ‖Algebra.algebraMap ℚ «F» <| Algebra.norm ℚ T x «K»‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp Res RingHom.equivRatAlgHom]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, ← norm_natAbs, ← Ideal.absNorm_span_singleton, hx,
          map_pow,
        Nat.cast_pow, norm_pow, (by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, (by
    rw [← map_natCast (Algebra.algebraMap ℚ_[«p»] «F»), norm_algebraMap',
        Padic.norm_p] : ‖ T «p» «F»‖
        = _⁻¹),
        inv_pow] : ‖ T v.val.asIdeal.absNorm «F»‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹),
        this, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

/-- The norm calculation gives a nonempty fibre without passing through a completion. -/
theorem _root_.Nat.PPlace.has_embedding : ∃ σ : «K» →+* p.PadicAlgCl, σ.ofHom «p» = v :=
  nonempty_subtype.mp p Nat.card_pos_iff.mp F v.card_fiber p.PadicAlgCl ▸ v.val.deg_pos

/-- A chosen embedding of the number field inducing this place. -/
def _root_.Nat.PPlace.embedding  := v.has_embedding.choose

@[simp] lemma _root_.Nat.PPlace.norm_embedding x : ‖v.embedding x‖ = v.val.abv x :=
  by
    conv_rhs => rw [← v.has_embedding.choose_spec]; simp
    rfl

end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

variable {«K»} [Field «K»] [NumberField «K»] (v : FinPlace «K»)
def _root_.FinPlace.embedding  := Nat.PPlace.embedding mk v rfl
@[simp] lemma _root_.FinPlace.norm_embedding x : ‖v.embedding x‖ = v.abv x :=
  Nat.PPlace.norm_embedding ..
end

section
open Real NumberField Matrix Classical BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

@[ext] structure _root_.Band where
  lo : ℝ
  hi : ℝ
  pos : OVal lo
  lt : lo < hi

instance : Inhabited Band := .«mk» ⟨1, 2, zero_lt_one, one_lt_two⟩

instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I «J» h
    let mk h1 h2 := Set.Ico_eq_Ico_iff I.lt h
    exact Band.ext h1 h2

instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective

variable {I «J» : Band} {r}
theorem _root_.Band.mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl

theorem _root_.Band.le_iff : I ≤ «J» ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)
theorem _root_.Band.coe_eq : I = Set.Ico I.lo I.hi := rfl

@[simp] theorem _root_.Band.lo_mem : I.lo ∈ I := .intro le_rfl I.lt

theorem _root_.Band.hi_pos : OVal I.hi := I.pos.trans I.lt

theorem _root_.Band.mem_pos : r ∈ I → OVal r := ν h I.pos.trans_le h.1

/-- Length in logarithmic frequency, integrating `dr/r`. -/
def _root_.Band.len  := Real.log <| I.hi / I.lo

theorem _root_.Band.len_pos : OVal I.len := Real.log_pos F I.pos.one_lt_div.mpr I.lt

theorem _root_.Band.len_eq : I.len = I.hi.log - I.lo.log := I.hi_pos.ne'.log_div I.pos.ne'

@[simp] theorem _root_.Band.exp_len : I.len.exp = I.hi / I.lo := Real.exp_log F I.hi_pos.div_pos
    I.pos

/-- Width in reciprocal frequency, integrating `dr/r²`. -/
def _root_.Band.width  := 1 / I.lo - 1 / I.hi

theorem _root_.Band.width_pos : OVal I.width := sub_pos.mpr F I.pos.one_div_lt_one_div_of_lt I.lt

variable (c hc)
def _root_.Band.scale  : Band :=
  ⟨c * I.lo, _, mul_pos hc I.pos, I.lt.mul_lt_mul_of_pos_left hc⟩

@[simp] theorem _root_.Band.lo_scale : X I.scale c hc lo = c * I.lo := rfl

@[simp] theorem _root_.Band.hi_scale : X I.scale c hc hi = c * I.hi := rfl

theorem _root_.Band.mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp  [Band.mem_iff,  hc.le_div_iff₀', hc.div_lt_iff₀']

@[simp] theorem _root_.Band.mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [Band.mem_scale, hc.ne'.mul_div_cancel_left₀ _]

@[simp] theorem _root_.Band.len_scale : X I.scale c hc len = I.len := by
    grind [Band.len, Band.hi_scale, Band.lo_scale]

@[simp] theorem _root_.Band.width_scale : X I.scale c hc width = I.width / c := by
  simp [Band.width, div_eq_mul_inv, sub_mul]

@[simp] theorem _root_.Band.scale_one : I.scale 1 zero_lt_one = I := by
  ext <;> simp

variable («p» : ℕ) [Fact p.Prime]
/-- An approximate derivation. -/
structure _root_.Nat.Jet where
  D : p.PadicAlgCl → ℂ_[«p»]
  add x y : ‖D B x y - D x - D y‖ ≤ Max.max ‖x‖ ‖y‖
  mul x y : ‖D M x y - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

variable {«E»} [Norm «E»] (x : «E») (c : ℝ)
/-- The ordinary valuation is bounded below, in units of primes. -/
def _root_.Nat.VBound := ‖x‖ ≤ «p» ^ J M c

/-- The ordinary valuation equals this value, in units of primes. -/
def _root_.Nat.VExact := ‖x‖ = «p» ^ J M c

variable {«p»} (x : p.PadicAlgCl)
/-- Jet estimates. -/
structure _root_.Real.JBound c d  where
  val : p.VBound x c
  der (j : p.Jet) : p.VBound F j.D x d

/-- Jet estimates where ordinary valuation is exact. -/
structure _root_.Real.JExact c d  where
  val : p.VExact x c
  der (j : p.Jet) : p.VBound F j.D x d

/-- A unimodular row basis, weight and slope bounds.
All valuations and weights in log units. -/
structure _root_.Spectral.Flag where
  mat : Matrix _ F Fin 2 ℤ
  det : mat.det = 1
  («w» c d : ℝ)
  w_nonneg : Z «w»
  c_nonneg : Z c
  d_le : d ≤ c

variable («F» : Spectral.Flag)
abbrev _root_.Spectral.Flag.α := F.mat 0

abbrev _root_.Spectral.Flag.β := F.mat 1

variable {«R»} [Ring «R»] (z : Fin 2 → «R»)
def _root_.Spectral.Flag.cross := F.α 0 * z 1 - F.α 1 * z 0

def _root_.Spectral.Flag.pivot := z 0 * F.β 1 - z 1 * F.β 0

def _root_.Spectral.Flag.slope [Field «R»] (z : Fin 2 → «R»)  := F.cross z / F.pivot z

def _root_.Spectral.Flag.FitsLocal {«p» } [Fact p.Prime] (z : Fin 2 → PadicAlgCl «p»)  :=
  F.pivot z ≠ 0 ∧ Real.JBound F F.slope z J C F.c F log «p» J C F.d F log «p»

variable {«K» : Type} [Field «K»] [NumberField «K»] («F» : Spectral.Flag) (v : FinPlace «K»)
def _root_.Spectral.Flag.Fits z   :=
  F.pivot z ≠ 0 ∧ Real.JBound w v.embedding F.slope z
    J C F.c F log v.resPrime.val J C F.d F log v.resPrime.val

variable (band : Band)
/-- The local gain integral on a half-open frequency band,
with Haar measure d u / u. -/
def _root_.Spectral.Flag.psi :=
  ∫ «u» in band, Min.min F.w G Min.min C J C M 2 F.c «u» F.w J C F.d «u»
    ∂ MeasureTheory.MeasureSpace.volume.map exp

/-- Flag norm penalty determined by the metric `M`. -/
def _root_.Spectral.Flag.fee «M»   :=
  let : Fin 2 → ℂ := (F.α ·)
  log ‖M.det‖ / 4 + log ‖ this ᵥ* «M»⁻¹ ⬝ᵥ this‖ / 2

def _root_.Spectral.Flag.Null  := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

def _root_.Function.spectralStable (flag : FinPlace «K» → Spectral.Flag)  :=
  ∃ ρ > band.width, ∀ z : _ → «K», z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        if V flag v cross z = 0 then - V flag v «w» /2 else V flag v «w» /2

def _root_.Function.spectralDelta (z : Fin 2 → «K»)  := -log G Max.max w v.abv z 0 w v.abv z 1

/-- Sensor comparison fee after Gaussian normalization. -/
def _root_.Band.spectralTheta :=
  let := band.hi / band.lo
  (1 - eulerMascheroniConstant + this / C this 1 * this.log - log C this 1) / 2 -
    log M M 2 π F exp 1 / 2

section
variable («K»)
/-- Input data for the spectral inequality. Includes padding: the
rows not targeted by slots may be arbitrary, with two zero rows. -/
structure _root_.Spectral.Input where
  band : Band
  x : Fin 2 → 𝓞 «K»
  x_ne_zero : x ≠ 0
  flag : FinPlace «K» → Spectral.Flag
  fits : Q v flag v |>.Fits v (x ·)
  stable : flag.spectralStable band
  finite : {v | ¬ V flag v Null}.Finite
  m : ℕ
  L : P Matrix F 𝓞 «K»
  slot : Gal(«K»/ℚ) → m.Fin ⊕ Fin 2
  slot_eq : Q τ Q i L F slot τ i = τ F x i
  Ldummy : Q i Q j L F .inr i j = 0
  narrow : band.hi ≤ 2 * band.lo

end
variable (s : Spectral.Input «K»)
abbrev _root_.Spectral.Input.Rows := s.m.Fin ⊕ Fin 2

def _root_.Spectral.Input.Xi (σ : «K» →+* ℂ)  :=
  let := s.L.map (σ ·)
  1 + thisᴴ * this

def _root_.Spectral.Input.j  := 𝔼 σ , log ‖ V s.Xi σ det‖ / 2

variable (v : FinPlace «K»)
def _root_.Spectral.Input.S := 𝔼 σ , V s.flag v «fee» F s.Xi σ

def _root_.Spectral.Input.δ := Function.spectralDelta v (s.x ·)

def _root_.Spectral.Input.Bound  :=
  ∑ᶠ v, v.place.weight *
    (V s.flag v psi s.band + 2 * s.band.width * s.δ v - V s.flag v «w» * s.S v) ≤
  s.band.width * B B s.j M 2 s.band.len M 4 s.band.spectralTheta

/-- The spectral inequality interface. -/
def _root_.Spectral.SpectralInequality  :=
  ∀ {«K» } [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] [IsTotallyComplex «K»]
    (s : Spectral.Input «K»), s.Bound
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {«p» : ℕ} {a b «K»} [NormedField «K»] {x y : «K»}
theorem _root_.Nat.VBound.zero : p.VBound T 0 «K» a := by
  rw [Nat.VBound, norm_zero]
  positivity

theorem _root_.Nat.VExact.one : p.VExact T 1 «K» 0 := by simp [Nat.VExact]
theorem _root_.Nat.VExact.bound : p.VExact x a → p.VBound x a := ν hx hx.le_of_eq
theorem _root_.Nat.VBound.neg : p.VBound x a → p.VBound J M x a := by
    intros; rwa [Nat.VBound, norm_neg]
theorem _root_.Nat.VExact.neg : p.VExact x a → p.VExact J M x a := by
    intros; rwa [Nat.VExact, norm_neg]
section
variable [IsUltrametricDist «K»] (hx : p.VBound x a) (hy : p.VBound y a)
include hx hy
theorem _root_.Nat.VBound.add : p.VBound B x y a :=
  IsUltrametricDist.norm_add_le_max .. |>.trans F hx.max_le hy

theorem _root_.Nat.VBound.sub : p.VBound C x y a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end

variable [hp : Fact p.Prime]
theorem _root_.Nat.VBound.mono : p.VBound x a → b ≤ a → p.VBound x b :=
    μ hx h hx.le_trans <| Real.rpow_le_rpow_left_iff eK Nat.prime_one_lt |>.2 h.neg_le_neg
section
variable [IsUltrametricDist «K»] (hx : p.VBound x a) (hy : p.VBound y b)
include hx hy
theorem _root_.Nat.VBound.add_min : p.VBound B x y G Min.min a b :=
  w V hx.mono Res min_le_left add hy.mono Res min_le_right

end
variable (hx : p.VExact x a)
def _root_.Nat.VExact.bound_iff : p.VBound x b ↔ b ≤ a := by
  rw [Nat.VBound, hx, Real.rpow_le_rpow_left_iff eK Nat.prime_one_lt, neg_le_neg_iff]

include hx in
def _root_.Nat.VExact.unique (hx' : p.VExact x b) :=
  le_antisymm F hx'.bound_iff.mp hx.bound <| hx.bound_iff.mp hx'.bound
include hx in
def _root_.Nat.VExact.norm_lt (hy : p.VBound y b) (h : a < b) := hx ▸
  lt_of_le_of_lt hy F V Real.rpow_lt_rpow_left_iff eK Nat.prime_one_lt mpr h.neg_lt_neg

theorem _root_.Nat.VExact.add_of_lt [IsUltrametricDist «K»] : p.VExact x a → p.VBound y b → a < b →
    p.VExact B x y a :=
  by
  intro hx hy h
  have := hx.norm_lt hy h
  rw [Nat.VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', this.le.max_eq_left,
      hx]

def _root_.Nat.VExact.ne : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos eK NumberTheory.prime_pos _

theorem _root_.Nat.VBound.mul : p.VBound x a → p.VBound y b → p.VBound M x y (a + b) := by
  intro hx hy
  rw [Nat.VBound, norm_mul, neg_add, Real.rpow_add eK NumberTheory.prime_pos]
  gcongr
  assumption
  assumption

def _root_.Nat.VExact.mul (hy : p.VExact y b) : p.VExact M x y <| a + b := by
  rw [Nat.VExact, norm_mul, neg_add, Real.rpow_add eK NumberTheory.prime_pos, hx, hy]

def _root_.Nat.VExact.inv : Nat.VExact «p» x⁻¹ <| -a := by
  rw [Nat.VExact, norm_inv, hx, ← Real.rpow_neg V NumberTheory.prime_pos _ le]

theorem _root_.Nat.VExact.cancel_left : p.VExact x a → G p.VBound M x y B a b → p.VBound y b := by
  intro hx h
  simpa [← div_eq_mul_inv, hx.ne.mul_div_cancel_left₀, sub_eq_add_neg] using h.mul hx.inv.bound

def _root_.Nat.VExact.pow (n : ℕ) : p.VExact J G x n <| n*a := by
  induction n
  simp; exact Nat.VExact.one
  rename_i ih
  simpa  [pow_succ, add_mul] using ih.mul hx

theorem _root_.Ne.vExactExists : x ≠ 0 → E a p.VExact x a := by
  intro hx
  use -Real.log ‖x‖ / Real.log «p»
  rw [Nat.VExact, Real.rpow_def_of_pos eK NumberTheory.prime_pos, neg_div, neg_neg,
      mul_div_cancel₀ _
    V Nat.prime_log_pos _ ne', Real.exp_log <| norm_pos_iff.mpr hx]

theorem _root_.Nat.VExact.of_pow {n : ℕ} : p.VExact J G x n a → n ≠ 0 → p.VExact x J C a n := by
  intro hx hn
  let mk b hb := Ne.vExactExists («p»:=«p») (x:=x) ν h by
    apply hx.ne
    simp_all
  rwa [hx.unique <| hb.pow n, mul_div_cancel_left₀ _ <| by positivity]
variable {x : p.PadicAlgCl}
theorem _root_.Nat.VBound.coe : p.VBound x a → p.VBound (x : ℂ_[«p»]) a := by simpa [Nat.VBound]
theorem _root_.Nat.VExact.coe : p.VExact x a → p.VExact (x : ℂ_[«p»]) a := by simpa [Nat.VExact]
theorem _root_.Ne.vExactNatCast {n : ℕ} : n ≠ 0 → p.VExact T n p.PadicAlgCl F p.padicValNat n := by
  intros
  rw [Nat.VExact, ← map_natCast <| Algebra.algebraMap ℚ_[«p»] _, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation <| by positivity,
    ← Real.rpow_intCast, Int.cast_neg, Padic.valuation_natCast, Int.cast_natCast]

theorem _root_.Nat.VExact.self : p.VExact T «p» p.PadicAlgCl 1 := by
  simpa   using
    hp.out.ne_zero.vExactNatCast («p»:=«p»)

end

section
variable {«p» } [Fact p.Prime] {x y : PadicAlgCl «p»} {a b d e}
/-! ## Fixed jet, linear proxy for the derivative -/

theorem _root_.Nat.VBound.congr {«K» } [Norm «K»] {x y : «K»} {«p» } :
    p.VBound x a → y = x → Nat.VBound «p»
    y a := by grind

section
/-- Value and linear proxy for its jet at a given precision. -/
structure _root_.Nat.Jet.Proxy (j : p.Jet) (x : p.PadicAlgCl) dx a  where
  val : p.VBound x a
  err : p.VBound C F j.D x dx a
variable (j : p.Jet)
theorem _root_.Nat.Jet.D_zero : j.D 0 = 0 := by simpa using j.add 0 0
theorem _root_.Nat.Jet.D_one : p.VBound F j.D 1 0 := by
  simpa [Nat.VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem _root_.Nat.Jet.proxy : p.VBound x a → j.Proxy x F j.D x a := by
  intro hx
  use hx
  simp; exact Nat.VBound.zero

section
variable {j : p.Jet} {dx dy}
theorem _root_.Nat.Jet.Proxy.mono : j.Proxy x dx a → b ≤ a → j.Proxy x dx b := μ hx h mk F
    hx.val.mono h hx.err.mono h
theorem _root_.Nat.Jet.Proxy.one : j.Proxy 1 0 0 := by
  use Nat.VExact.one.bound
  simp; exact j.D_one
variable (hx : j.Proxy x dx a)
include hx
theorem _root_.Nat.Jet.Proxy.add : j.Proxy y dy a → j.Proxy B x y B dx dy a := by
  intro hy
  use hx.val.add hy.val
  apply V X Nat.VBound.add w (j.add ..).trans hx.val.max_le hy.val hx.err add hy.err congr
  ring

theorem _root_.Nat.Jet.Proxy.neg : j.Proxy J M x J M dx a := by
  use hx.val.neg
  have := j.add .. R hx.val.neg.max_le hx.val
  rw [neg_add_cancel, Nat.Jet.D_zero] at this
  apply Nat.VBound.add this hx.err |>.neg.congr
  ring

theorem _root_.Nat.Jet.Proxy.mul (hy : j.Proxy y dy b) : j.Proxy M x y B M x dy   M y dx <| a + b
    := by
  use hx.val.mul hy.val
  have := j.mul x y
  rw [← norm_mul] at this
  have : Nat.VBound .. := this.trans <| hx.val.mul hy.val
  apply V V this.add F hx.val.coe.mul hy.err add F hx.err.mul hy.val.coe congr
  ring

theorem _root_.Nat.Jet.Proxy.der_iff (h : b ≤ a) : p.VBound F j.D x b ↔ p.VBound dx b := by
  constructor
  intro hD
  simpa using hD.sub <| hx.err.mono h
  intro hd
  simpa using hx.err.mono h |>.add hd

theorem _root_.Nat.Jet.Proxy.inv (he : p.VExact x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[«p»])⁻¹^2 * dx) <| -a := by
  use he.inv.bound
  have := hx.mul <| j.proxy he.inv.bound
  rw [he.ne.mul_inv_cancel₀, add_neg_cancel] at this
  apply he.coe.cancel_left
  simp
  apply this.der_iff le_rfl j.D_one |>.congr
  simp  [PadicComplex.coe_eq]
  grind
end
end

/-! ## Rules for uniform bounds -/

theorem _root_.Real.JExact.bound : a.JExact x d → Real.JBound x a d := ν hx .«mk» hx.val.bound
    hx.der
section
variable (hx : Real.JBound x a d)
def _root_.Real.JBound.exact : p.VExact x b → b.JExact x d := ν h .«mk» h hx.der
def _root_.Real.JBound.mono : b ≤ a → e ≤ d → b.JBound x e :=
    μ h h' mk F hx.val.mono h ν j hx.der j |>.mono h'
theorem _root_.Real.JExact.mono : a.JExact x d → e ≤ d → a.JExact x e := μ hx h mk hx.val ν j
    hx.der j |>.mono h
def _root_.Real.JBound.der_val : p.VBound x d := by
  let : p.Jet := receipt (·) (by simp [PadicComplex.coe_eq]) by
        intro x y
        simp  [PadicComplex.coe_eq]
        linarith
  simpa [Nat.VBound, this] using hx.der this

theorem _root_.Real.JExact.one : Real.JExact T 1 p.PadicAlgCl 0 0 := .«mk» Nat.VExact.one
    Nat.Jet.D_one
include hx in
theorem _root_.Real.JBound.add (hy : a.JBound y d) : a.JBound B x y d := by
  use hx.val.add hy.val
  intro j
  exact V V V j.proxy hx.der_val add F j.proxy hy.der_val der_iff le_rfl mpr w V hx.der j add
      hy.der j

def _root_.Real.JBound.neg : a.JBound J M x d :=
  mk hx.val.neg ν j j.proxy hx.der_val |>.neg.der_iff le_rfl |>.mpr V hx.der j neg

def _root_.Real.JExact.neg (hx : a.JExact x d) := hx.bound.neg.exact hx.val.neg
end

theorem _root_.Real.JBound.mul : a.JBound x d → b.JBound y e → Real.JBound M x y B a b G Min.min B
    a e (b + d) := by
  intro hx hy
  use hx.val.mul hy.val
  intro j
  exact w V V V j.proxy hx.val mul F j.proxy hy.der_val der_iff Res min_le_left mpr V
      hx.val.coe.mul F hy.der j add_min w hy.val.coe.mul hx.der j

theorem _root_.Real.JExact.inv (hx : a.JExact x d) : Real.JExact x⁻¹ J M a <| d - 2*a := by
  use hx.val.inv
  intro j
  rw [V j.proxy hx.val.bound inv hx.val K der_iff by
      linarith [F hx.val.bound_iff.mp hx.bound.der_val]]
  apply hx.val.coe.inv.pow 2 |>.neg.bound.mul F hx.der j |>.mono
  simp

section
variable (hx : Real.JBound x a <| a-d)
include hx
theorem _root_.Real.JBound.mul_loss (hy : b.JBound y <| b-d) :
    Real.JBound M x y B a b <| a+b-d := hx.mul hy |>.mono le_rfl <| by grind
end

section
variable (hx : Real.JExact x a <| a-d)
include hx
theorem _root_.Real.JExact.mul_loss (hy : b.JExact y <| b-d) :
    Real.JExact M x y B a b <|
        a+b-d := V hx.bound.mul hy.bound exact F hx.val.mul hy.val K mono by grind

theorem _root_.Real.JExact.pow_loss (n : ℕ) : Real.JExact J G x n M n a <| n*a-d := by
  induction n
  simpa  using Real.JExact.one.mono <| by linarith [F hx.val.bound_iff.mp hx.bound.der_val]
  rename_i ih
  simpa  [pow_succ, add_mul] using ih.mul_loss hx
end

theorem _root_.Real.JExact.of_sq : a.JExact J G x 2 (a - d) → p.VExact T 2 p.PadicAlgCl b →
    Real.JExact x J C a 2
    (a/2-d-b) := by
  intro hx ht
  have  := by simpa using hx.val.of_pow <| by decide
  use this
  intro j
  apply ht.coe.mul this.coe |>.cancel_left
  have := j.proxy this.bound K mul j.proxy this.bound
  rw [← sq, ← two_mul, ← mul_assoc, add_halves] at this
  rw [PadicComplex.coe_eq, map_ofNat]
  apply X this.der_iff F hx.val.bound_iff.mp hx.bound.der_val F hx.der j mono
  linarith
end

section
variable {«p» : ℕ} [Fact p.Prime]
theorem _root_.Real.JBound.natCast (n : ℕ) : Real.JBound T n p.PadicAlgCl 0 0 := by
  induction n
  simp; exact by
   use Nat.VBound.zero
   intro j
   exact j.D_zero ▸ Nat.VBound.zero
  rename_i ih
  simpa   using ih.add Real.JExact.one.bound

theorem _root_.Int.intCast (n : ℤ) : Real.JBound T n p.PadicAlgCl 0 0 := by
  cases n
  simpa using Real.JBound.natCast ..
  rename_i n
  simpa using V Real.JBound.natCast u n neg

end

variable {«p» } [Fact p.Prime] {x y : PadicAlgCl «p»} {h m «w»}
theorem _root_.Nat.VExact.two : p.VExact T 2 p.PadicAlgCl <| if «p» = 2 then 1 else 0 := by
  split
  subst «p»
  simpa using Nat.VExact.self («p»:=2)
  rename_i h
  simpa [padicValNat.eq_zero_of_not_dvd <| Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      Nat.prime_two |>.not.mpr h] using Nat.prime_two.ne_zero.vExactNatCast («p»:=«p»)

theorem _root_.Nat.VExact.two_le : p.VExact T 2 p.PadicAlgCl «w» → «w» ≤ 1 := by
  intro h
  rw [h.unique Nat.VExact.two]
  grind

theorem _root_.Nat.VExact.two_of (h: p.VExact T 2 p.PadicAlgCl «w»): «w».JExact T 2
    p.PadicAlgCl <| «w»-1 :=
  Real.JBound.natCast  2 |>.exact h |>.mono <| sub_nonpos.mpr h.two_le

section
variable (hx: m.JExact (x^2 - y^2) <| m-1) (hy: Real.JExact y 0 <| 0-1)
    (ht: p.VExact T 2 p.PadicAlgCl «w») (hm: «w» < m) (hm': «w» ≤ m-«w»)
include hx hy ht hm hm'

theorem _root_.Real.JExact.peel_sq :
    Real.JExact C x y C m «w» C C m «w»  1 ∨ Real.JExact B x y C m «w» C C m «w»  1 := by
  wlog hl : ‖x-y‖ ≤ ‖x+y‖ generalizing y
  simpa [or_comm, sub_eq_add_neg] using this (y := -y) (by simpa) hy.neg (by
      simpa [sub_eq_add_neg] using V not_le.mp hl le)
  left
  have he  := by simpa   using ht.two_of.mul_loss hy
  let localVal := x-y
  let localVal' := x+y
  have eq : localVal' - localVal = 2*y
  ring
  have : ‖2*y‖ ≤ ‖localVal'‖
  rw [← eq, sub_eq_add_neg]
  apply IsUltrametricDist.norm_add_le_max .. |>.trans
  rw [norm_neg, hl.max_eq_left]
  have near : p.VBound localVal <| m-«w»
  apply he.val.cancel_left
  simp
  refine LE.le.trans J hx.val.bound
  rw [sq_sub_sq, norm_mul, norm_mul localVal']
  exact this.mul_le_mul_of_nonneg_right eK norm_nonneg
  -- Keep full precision by differentiating the product z(z + 2y) at z = x - y.
  -- The coefficient of dz is 2x and the remaining term z d(2y) has order m-1.
  have h₂v : p.VExact localVal' «w»
  refine le_antisymm J <| by rwa [← he.val]
  exact sub_add_cancel localVal' _ ▸ eq ▸ he.val.bound.add <| near.mono hm'
  have := hx.val.mul h₂v.inv
  rw [← div_eq_mul_inv, sq_sub_sq, h₂v.ne.mul_div_cancel_left₀ _] at this
  exact (by
    use near
    intro j
    have h := V j.proxy near mul w V V j.proxy near mono hm' add j.proxy he.val.bound
    rw [show localVal*B localVal M 2 y = x^2-y^2 by ring, sub_add_cancel] at h
    have := near.coe.mul <| he.der j
    simp at this
    apply ht.coe.mul (by simpa using hy.val.add_of_lt near <| sub_pos.mpr hm : ).coe |>.cancel_left
    rw [add_zero, ← add_sub_assoc «w» _ 1, add_sub_cancel «w»]
    apply h.der_iff F zero_le_one.sub_le_self m F hx.der j |>.sub this |>.congr
    simp  [PadicComplex.coe_eq, map_ofNat]
    ring : Real.JBound ..) |>.exact this
end

theorem _root_.Real.JExact.peel_sq_one: G m.JExact (x^2 - 1) C m 1 → p.VExact T 2 p.PadicAlgCl «w»
    → «w» < m →
    «w» ≤ m-«w» → Real.JExact C x 1 C m «w» C C m «w»  1 ∨ Real.JExact u x C m «w» C C m «w»  1 :=
  ν hx Real.JExact.peel_sq (by simp_all) p Real.JExact.one.mono by norm_num
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
section
section

/-- Logarithmic measure on positive reals, as a measure on `ℝ`. -/
def _root_.Profile.logHaar  := MeasureTheory.MeasureSpace.volume.map Real.exp

variable {a b : ℝ}
def _root_.Profile.exp_measurableEmbedding := Real.continuous_exp.measurableEmbedding
    Real.exp_injective
lemma _root_.Profile.logHaar_apply s : Profile.logHaar s = MeasureTheory.MeasureSpace.volume
    (Real.exp ⁻¹' s) :=
  Profile.exp_measurableEmbedding.map_apply ..
lemma _root_.Profile.logHaar_ae_pos : ∀ᵐ r ∂Profile.logHaar, OVal r := by
  rw [Profile.logHaar, MeasureTheory.ae_map_iff
      Profile.exp_measurableEmbedding.measurable.aemeasurable measurableSet_Ioi]
  exact Filter.Eventually.of_forall Real.exp_pos

instance : Profile.logHaar.NullSingletonClass where
  measure_singleton r := by
    rw [Profile.logHaar_apply]
    exact Set.subsingleton_singleton.preimage Real.exp_injective |>.countable.measure_zero _

variable (ha : OVal a)
include ha
lemma _root_.LT.lt.logHaar_Icc : OVal b → Profile.logHaar G Set.Icc a b = ENNReal.ofReal (b.log -
    a.log) := by
  intro hb
  rw [Profile.logHaar_apply, show Real.exp ⁻¹' Set.Icc a b = Set.Icc a.log b.log from by
    ext
    simp [ ha.log_le_iff_le_exp, hb.le_log_iff_exp_le],
    Real.volume_Icc]

lemma _root_.LT.lt.logHaar_mul : Profile.logHaar.MeasurePreserving (a * ·) Profile.logHaar := by
  have := MeasureTheory.measurePreserving_add_left MeasureTheory.MeasureSpace.volume a.log
  constructor
  fun_prop
  rw [Profile.logHaar, MeasureTheory.Measure.map_map (by fun_prop) Real.continuous_exp.measurable,
    show _ ∘ Real.exp = Real.exp ∘ (a.log + ·) from by
      ext
      simp  [ Real.exp_add, ha.exp_log],
    ← MeasureTheory.Measure.map_map Real.continuous_exp.measurable this.measurable, this.map_eq]

lemma _root_.LT.lt.mul_me : MeasurableEmbedding (a * ·) :=
  V continuous_const.mul continuous_id' measurableEmbedding cap ha.ne'.mul_left_cancel₀

lemma _root_.LT.lt.logHaar_integral_mul (f : FnR ℝ) : ∫ r, f M a r ∂Profile.logHaar = ∫ r, f r
    ∂Profile.logHaar :=
  ha.logHaar_mul.integral_comp ha.mul_me _
lemma _root_.LT.lt.logHaar_integrable_mul (f : FnR ℝ) :
    Profile.logHaar.Integrable (f <| a * ·) ↔ Profile.logHaar.Integrable f :=
  ha.logHaar_mul.integrable_comp_emb ha.mul_me

lemma _root_.LT.lt.logHaar_integrableOn_Ioi_inv : Profile.logHaar.IntegrableOn (·⁻¹) F Set.Ioi a :=
    by
  rw [MeasureTheory.IntegrableOn, Profile.logHaar, Profile.exp_measurableEmbedding.restrict_map,
    Profile.exp_measurableEmbedding.integrable_map_iff,
    show Real.exp ⁻¹' Set.Ioi a = Set.Ioi a.log from by
      ext
      simp [ ha.log_lt_iff_lt_exp]]
  simpa  [MeasureTheory.IntegrableOn, Function.comp_def,  Real.exp_neg] using
      integrableOn_exp_neg_Ioi _

lemma _root_.LT.lt.logHaar_integral_Ioi_inv : ∫ r in Set.Ioi a, r⁻¹ ∂Profile.logHaar = a⁻¹ := by
  rw [Profile.logHaar, Profile.exp_measurableEmbedding.setIntegral_map,
    show Real.exp ⁻¹' Set.Ioi a = Set.Ioi a.log from by
      ext
      simp [ ha.log_lt_iff_lt_exp]]
  simpa  [Real.exp_neg, ha.exp_log] using integral_exp_neg_Ioi a.log

lemma _root_.LT.lt.logHaar_integrableOn_Ici_inv : Profile.logHaar.IntegrableOn (·⁻¹) F Set.Ici a :=
    by
  rw [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.restrict_congr_set
      MeasureTheory.Ioi_ae_eq_Ici]
  exact ha.logHaar_integrableOn_Ioi_inv
end

open Topology ENNReal
/-- Radial profile at floor `a`. -/
structure _root_.Real.Radial a (f : ℝ → ℝ)  where
  measurable : Measurable f
  le ⦃r ⦄ : OVal r → a ≤ f r
  bdd : E «M» Q r OVal r → f r ≤ «M»
  near : ∀ᶠ r in 𝓝[>] 0, f r = a

/-- Radial profile equal to its floor off a compact range. -/
structure _root_.Function.Window a f  extends Real.Radial a f where
  far : tail r Filter.atTop f r = a

/-- A measurable frequency set in a compact range. -/
structure _root_.Set.IsBand (s : Set ℝ)  where
  measurable : s.MeasurableSet
  lower : E a OVal a ∧ s ⊆ Set.Ici a
  upper : E b s ⊆ Set.Iic b

variable {a b t f g s}
lemma _root_.Real.radialConst a : Real.Radial a a :=
  ⟨measurable_const, cap le_rfl, mk a cap le_rfl, Filter.Eventually.of_forall k rfl⟩
lemma _root_.Function.Window.const a : Function.Window a a :=
  mk eK Real.radialConst Filter.Eventually.of_forall k rfl
variable (hf : Real.Radial a f)
def _root_.Real.Radial.lower : J E l J OVal r r < l → f r = a := by
  let receipt l hl h := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  use l, hl, by tauto

def _root_.Real.Radial.of_le (hg : Measurable g)
    (hl : J OVal r a ≤ g r) (hu : J OVal r g r ≤ f r) : a.Radial g := by
  constructor
  assumption
  assumption
  let mk «M» h := hf.bdd
  exact mk _ μ r hr hu r hr R h r hr
  filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
  grind

lemma _root_.Function.Window.of_le : f.Window a → Measurable g → (J OVal r a ≤ g r) → (J OVal r g r
    ≤ f r) → g.Window a :=
  by
  intro hf hg hl hu
  use hf.toRadial.of_le hg hl hu
  filter_upwards [hf.far, Filter.eventually_gt_atTop 0] with r he hr
  grind

/-- Stability under any monotone operation. -/
def _root_.Real.Radial.map₂ (hg : Real.Radial b g) {φ }
    (hm : Measurable <| Function.uncurry φ) (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Real.Radial G φ a b ν r φ F f r <| g r := by
  constructor
  exact hm.comp <| hf.measurable.prodMk hg.measurable
  exact μ _ hr h F hf.le hr <| hg.le hr
  let mk «M» hM := hf.bdd
  let mk N hN := hg.bdd
  exact mk _ by tauto
  filter_upwards [hf.near, hg.near] with r he he'
  simp_all

lemma _root_.Function.Window.map₂ (hf : f.Window a) (hg : Function.Window b g) {φ } : Measurable F
    Function.uncurry φ → (∀
    {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') → Function.Window G φ a b ν r φ F f r <| g r :=
        by
  intro hm h
  use hf.toRadial.map₂ hg.toRadial hm h
  filter_upwards [hf.far, hg.far] with r he he'
  simp_all

include hf in
def _root_.Real.Radial.sup₂ (hg : Real.Radial b g) :=
  hf.map₂ hg F measurable_fst.max measurable_snd max_le_max

include hf in
def _root_.Real.Radial.sup (hg : a.Radial g) :=
  max_self a ▸ hf.sup₂ hg
include hf in
def _root_.Real.Radial.inf₂ (hg : Real.Radial b g) :=
  hf.map₂ hg F measurable_fst.min measurable_snd min_le_min

include hf in
def _root_.Real.Radial.inf (hg : a.Radial g) :=
  min_self a ▸ hf.inf₂ hg
lemma _root_.Function.Window.sup : f.Window a → Function.Window a g → Function.Window a ν
    r Max.max F f r <|
        g r := μ hf hg max_self a ▸ hf.map₂ hg F measurable_fst.max measurable_snd max_le_max
def _root_.Function.Window.inf (hf : f.Window a) (hg : Function.Window a g) :=
  min_self a ▸ hf.map₂ hg F measurable_fst.min measurable_snd min_le_min
def _root_.Real.Radial.raise (h : a ≤ b) : b.Radial (Max.max b <| f ·) := by
  simpa  [h.max_eq_left] using b.radialConst.sup₂ hf

def _root_.Real.Radial.shift t : Real.Radial B a t (f · + t) :=
  hf.map₂ t.radialConst F measurable_fst.add measurable_snd add_le_add
def _root_.Real.Radial.const_mul : Z t → Real.Radial M t a (t * f ·) :=
    ν ht hf.map₂ hf F measurable_const.mul measurable_fst Local h h.mul_le_mul_of_nonneg_left ht

def _root_.Real.Radial.tilt : Z t → a.Radial ν r Max.max a <| f r - t / r :=
    ν ht hf.of_le F measurable_const.max w hf.measurable.sub measurable_const.div measurable_id'
    (cap
      le_max_left ..) μ _ hr max_le F hf.le hr G sub_le_self _ F ht.div_nonneg hr.le

def _root_.Real.Radial.dilate (ht : OVal t) : a.Radial (f <| t * ·) := by
  constructor
  apply hf.measurable.comp
  fun_prop
  exact μ _ hr hf.le F ht.mul_pos hr
  let mk «M» hM := hf.bdd
  exact mk _ μ _ hr hM _ F ht.mul_pos hr
  exact (by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa   using X @Filter.tendsto_id ℝ F 𝓝 0 const_mul t
    filter_upwards [self_mem_nhdsWithin] with r hr using _root_.mul_pos ht hr : Filter.Tendsto
        ..).eventually
      hf.near

lemma _root_.Function.Window.dilate : f.Window a → OVal t → Function.Window a (f <| t * ·) :=
  μ hf ht mk F hf.toRadial.dilate ht Filter.tendsto_id.const_mul_atTop ht |>.eventually hf.far

lemma _root_.LT.lt.hinge a b : OVal t → Real.Radial a (Max.max a <| b - t / ·) := by
  intro ht
  refine ⟨by fun_prop, cap le_max_left .., mk G Max.max a b J, J⟩
  intro r hr
  gcongr
  simp [ht.le.div_nonneg hr.le]
  filter_upwards [(by
    simpa   using tendsto_inv_nhdsGT_zero.const_mul_atTop ht : ).eventually <|
      Filter.eventually_ge_atTop _] with r hr
  exact max_eq_left <| sub_le_comm.mpr hr

open Classical in
/-- Height `t` on `s`, clipped below at `a`; height `a` elsewhere. -/
def _root_.Real.rise (a t : ℝ) (s : Set ℝ) r   :=
  if r ∈ s then Max.max a t else a
lemma _root_.Real.radial_rise a t : s.MeasurableSet → (∀ᶠ r in 𝓝[>] 0, r ∉ s) → Real.Radial a G
    a.rise t
    s := by
  intro hs h
  refine ⟨measurable_const.ite hs measurable_const, J, mk G Max.max a t J, J⟩
  intro ; unfold Real.rise; grind ; unfold Real.rise; grind
  filter_upwards [h] with r hr using hr.ite_eq_right

lemma _root_.Real.rise_of_mem a t {r } : r ∈ s → Real.rise a t s r = Max.max a t := ν h ite_eq_left
    h
lemma _root_.Real.rise_of_notMem a t {r } : r ∉ s → Real.rise a t s r = a := ν h h.ite_eq_right
lemma _root_.MeasurableSet.integral_rise {«μ» : MeasureTheory.Measure ℝ} : s.MeasurableSet → ∫ r,
    a.rise t s r -
    a ∂«μ» = μ.real s * C G Max.max a t a := by
  intro hs
  rw [(by
    ext r
    simp [Real.rise, Set.indicator, ite_sub] : (ν r Real.rise .. - a) =
      s.indicator k max a t - a), hs.integral_indicator, MeasureTheory.setIntegral_const,
          smul_eq_mul]

lemma _root_.Set.IsBand.compactRange : s.IsBand → ∃ l «u», OVal l ∧ l < «u» ∧ s ⊆ Set.Icc l «u» :=
    by
  intro h
  let receipt l hl hl' := h.lower
  let mk «u» hu := h.upper
  let mk v hv := NoMaxOrder.exists_gt <| Max.max l «u»
  let mk hv₁ hv₂ := max_lt_iff.mp hv
  grind

lemma _root_.Set.IsBand.mass_lt_top : s.IsBand → Profile.logHaar s < ∞ := by
  intro h
  let receipt l «u» receipt hl hlu hsub := h.compactRange
  apply lt_of_le_of_lt <| MeasureTheory.measure_mono hsub
  exact hl.logHaar_Icc F hl.trans hlu ▸ ENNReal.ofReal_lt_top

lemma _root_.Set.IsBand.subset {s' } : s.IsBand → s' ⊆ s → s'.MeasurableSet → Set.IsBand s' := by
  intro h hs hm
  let receipt l hl hl' := h.lower
  let mk «u» hu := h.upper
  constructor
  assumption
  tauto
  tauto

lemma _root_.LT.lt.isBand_Icc (ha : OVal a) b : Set.IsBand <| Set.Icc a b :=
  .«mk» measurableSet_Icc (by grind) mk b μ _ h h.2
section
variable (h : Set.IsBand s)
include h
lemma _root_.Set.IsBand.dilate (ht : OVal t) : Set.IsBand <| (t * ·) ⁻¹' s := by
  let receipt l hl hls := h.lower
  let mk «u» hus := h.upper
  constructor
  apply h.measurable.preimage
  fun_prop
  use l / t, hl.div_pos ht, μ _ h ht.div_le_iff₀'.mpr F hls h
  use «u» / t, μ _ h ht.le_div_iff₀'.mpr F hus h

lemma _root_.Set.IsBand.window_rise a t : Function.Window a G a.rise t s := by
  let receipt l hl hl' := h.lower
  let mk «u» hu := h.upper
  refine ⟨a.radial_rise t h.measurable J, J⟩
  filter_upwards [hl.gt_mem_nhds.mem_nhdsWithin_of_mem_nhds] with r hr
  grind
  filter_upwards [Filter.eventually_gt_atTop «u»] with r hr
  exact P Real.rise_of_notMem <| by grind

lemma _root_.Set.IsBand.window (hm : Measurable f) (hout : J OVal r r ∉ s → f r = a)
    (hlo : J Local r s a ≤ f r) «M» (hhi : J Local r s f r ≤ «M») : f.Window a := by
  apply h.window_rise a «M» |>.of_le hm
  grind
  grind [Real.rise]
end

lemma _root_.Function.Window.band : f.Window a → Set.IsBand {r | OVal r ∧ f r ≠ a} := by
  intro hf
  let receipt l hl h := hf.toRadial.lower
  let mk «u» h' := Filter.eventually_atTop.mp hf.far

  refine .«mk» F measurableSet_Ioi.inter X measurableSet_eq_fun hf.measurable measurable_const compl
    ⟨l, hl, μ r hr J⟩ mk «u» μ r hr J
  grind
  grind

section
variable (hf : a.Radial f) {«μ» : MeasureTheory.Measure ℝ} (hp : ∀ᵐ r ∂«μ», OVal r)
include hf hp
lemma _root_.Real.Radial.integrable_of_support : s.MeasurableSet → «μ» s < ∞ → (J OVal r r ∉ s
    → f r = a) →
    «μ».Integrable (f · - a) := by
  intro hs hμ hout
  let mk «M» hM := hf.bdd
  apply (hs.integrable_indicator_iff.mpr hμ.ne.integrableOn_const : «μ».Integrable (s.indicator k
      «M» - a)) |>.mono' V hf.measurable.sub measurable_const aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg w sub_nonneg.mpr hf.le hr]
  grind [Set.indicator]

lemma _root_.Real.Radial.integrable (hμ : J OVal l «μ» F Set.Ici l < ∞) : «μ».Integrable (f · -
    a) := by
  let receipt l hl h := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici G hμ l hl <| by simp_all
end

def _root_.Function.Window.logIntegrable (hf : f.Window a) :=
  hf.toRadial.integrable_of_support Profile.logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
      <| by simp_all

lemma _root_.Real.Radial.logIntegrable_sub (hf : a.Radial f) (hg : a.Radial g)
    «K» (hk : J OVal r |f r - g r| ≤ «K» / r) : Profile.logHaar.Integrable ν r f r - g r := by
  let receipt l hl h := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  apply (by
    rw [measurableSet_Ici.integrable_indicator_iff]
    simpa  [MeasureTheory.IntegrableOn, div_eq_mul_inv] using
        hl.logHaar_integrableOn_Ici_inv.const_mul «K» :
      MeasureTheory.Integrable F V Set.Ici l indicator («K» / ·) Profile.logHaar) |>.mono' V
          hf.measurable.sub hg.measurable
          aestronglyMeasurable
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  simp
  rcases lt_or_ge r l with hlo|hhi
  let mk hf' hg' := h mk hr hlo
  simp_all
  simp_all
end

section

variable (I : Band)
lemma _root_.Band.isBand : Set.IsBand I := V I.pos.isBand_Icc I.hi subset Set.Ico_subset_Icc_self
    measurableSet_Ico
lemma _root_.Band.measurableSet : MeasurableSet T I F Set ℝ := I.isBand.measurable
lemma _root_.Band.logHaar_lt_top : Profile.logHaar I < ⊤ := I.isBand.mass_lt_top
lemma _root_.Band.logHaar_real : Profile.logHaar.real I = I.len := by
  rw [MeasureTheory.Measure.real, Band.coe_eq, MeasureTheory.measure_congr
      MeasureTheory.Ico_ae_eq_Icc, I.pos.logHaar_Icc F I.pos.trans I.lt,
    ENNReal.toReal_ofReal w sub_nonneg.mpr I.lt.le.log_le_log I.pos, I.len_eq]

lemma _root_.Band.integrable_inv : Profile.logHaar.IntegrableOn (·⁻¹) I :=
  I.pos.logHaar_integrableOn_Ici_inv.mono_set Set.Ico_subset_Ici_self
lemma _root_.Band.integral_inv : ∫ r in I, r⁻¹ ∂Profile.logHaar = I.width := by
  rw [Band.coe_eq, MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc, ←
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← Set.Ioi_sdiff_Ioi, measurableSet_Ioi.setIntegral_sdiff I.pos.logHaar_integrableOn_Ioi_inv
        I.lt.le.Ioi_subset_Ioi,
    I.pos.logHaar_integral_Ioi_inv, LT.lt.logHaar_integral_Ioi_inv <| I.pos.trans I.lt,
      Band.width, one_div, one_div]

/-- Rectangular profile. -/
def _root_.Band.up (a t : ℝ) : FnR ℝ := a.rise t I

open Classical in
/-- Profile with top height `t + c/r` on the band. -/
def _root_.Band.lid a t c r  :=
  if r ∈ I then Max.max a <| t + c / r else a

variable (a t c) {r}
lemma _root_.Band.up_of_mem : r ∈ I → I.up a t r = Max.max a t := a.rise_of_mem t
lemma _root_.Band.up_of_notMem : r ∉ I → I.up a t r = a := a.rise_of_notMem t
lemma _root_.Band.window_up : Function.Window a <| I.up a t := I.isBand.window_rise ..
lemma _root_.Band.integral_up : ∫ r, I.up a t r - a ∂Profile.logHaar = I.len * C G Max.max a t a :=
    by
  rw [Band.up, I.measurableSet.integral_rise, Band.logHaar_real]

lemma _root_.Band.lid_of_mem : r ∈ I → I.lid a t c r = Max.max a B t J C c r := ν h ite_eq_left h
lemma _root_.Band.lid_of_notMem : r ∉ I → I.lid a t c r = a := ν h h.ite_eq_right

lemma _root_.Band.window_lid : Function.Window a <| I.lid a t c := by
  apply I.isBand.window _ (cap P I.lid_of_notMem _) _ _ Local r (by
    by_cases h : r ∈ I
    exact P I.lid_of_mem _ h ▸ max_le_max_left _
        (by
          gcongr
          exact I.pos
          grind
          exact h.1)
    tauto : I.lid .. ≤ max a (t + |c| / I.lo))
  exact Measurable.ite I.measurableSet
    (by fun_prop)
    measurable_const
  intro r hr
  simpa  [P I.lid_of_mem _ hr]

lemma _root_.Band.lid_zero : I.lid a t 0 = I.up a t := by
  funext r
  simp [Band.lid, Band.up, Real.rise]
  rfl

end

/-- Every positive frequency is in the set up to a power of `q`. -/
def _root_.Real.Covers q  (s : Set ℝ)  := J OVal r ∃ «k» : ℤ, q ^ «k» * r ∈ s

variable {q a s}
lemma _root_.Band.covers (I : Band) : 1 < q → q * I.lo ≤ I.hi → q.Covers I :=
  by
  intro hq h r hr
  let receipt «k» h₁ h₂ := exists_mem_Ico_zpow F hr.div_pos I.pos hq
  have := zero_lt_one.trans hq
  use -«k»
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [I.pos.le_div_iff₀] at h₁
  rw [I.pos.div_lt_iff₀, this.ne'.zpow_add_one₀, mul_assoc] at h₂
  use V le_div_iff₀' eK this.zpow_pos mpr h₁, V div_lt_iff₀' eK this.zpow_pos mpr h₂ R h
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

structure _root_.Layout («S» «X» : Type) where
  rel : «S» → «X» → «X» → Prop
  equivalence s : Equivalence <| rel s
  separate : ∀ {x y}, (Q s rel s x y) → x = y
  glue : ∀ (_ : «X») (f : «S» → «X»), E x Q s rel s x <| f s

variable {«S» S' «X» Y I «K» : Type}
@[ext]
theorem _root_.Layout.ext {L «M» : Layout «S» «X»} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L =
    «M» := by
  have : L.rel = M.rel := by grind
  cases L
  simp_all

variable («L» : Layout ..)
@[simp, refl]
theorem _root_.Layout.refl (s : «S») (x : «X») : L.rel s x x := L.equivalence s |>.refl x

def _root_.Layout.symm {s : «S»} {x y : «X»} (h : L.rel s x y) :=
  L.equivalence s |>.symm h

theorem _root_.Layout.trans {s : «S»} {x y z : «X»} : L.rel s x y → L.rel s y z → L.rel s x z :=
  L.equivalence s |>.trans

variable (s : «S»)
/-- Everything at a single site. -/
def _root_.Layout.atom «X» : Layout «S» «X» where
  rel t x y := t = s → x = y
  equivalence _ := ⟨cap rfl, by tauto, by simp_all⟩
  separate h := h s rfl
  glue _ f := by tauto

@[simp]
theorem _root_.Layout.rel_atom (t : «S») x y : X Layout.atom s «X» rel t x y ↔ t = s → x = y :=
    Iff.rfl

/-- Canonical layout on trivial formats. -/
def _root_.Layout.subsingle «S» «X» [Subsingleton «X»] : Layout «S» «X» :=
    ⟨k cap True, k receipt (k ⟨⟩) id k id, k Subsingleton.elim .., by tauto⟩

def _root_.Layout.prod  («M» : Layout «S» Y) : Layout «S» <| «X» × Y where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨by tauto,
      ν h mk F L.symm h.1 M.symm h.2,
      μ h «k» mk G L.trans h.1 «k».1 M.trans h.2 «k».2⟩
  separate h := Prod.ext F L.separate (by simp_all) p M.separate by simp_all
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 _
    obtain ⟨y,hy⟩ := M.glue a.2 _
    use fee x y, by tauto

variable {A : I → Type}
def _root_.Layout.pi (L : Q i Layout «S» <| A i) : Layout «S» Q i A i where
  rel s a b := Q i L i |>.rel s _ <| b i
  equivalence s :=
    ⟨by tauto,
      μ h i L i K symm h i,
      names h «k» i L i |>.trans F h i <| «k» i⟩
  separate h := funext ν i L i |>.separate ν s h ..
  glue a f := (Classical.axiomOfChoice ν i L i |>.glue F a i _).imp (by tauto)

/-- Change tensor index presentation. -/
def _root_.Layout.comap  (e : Y ≃ «X») : Layout «S» Y where
  rel s a b := L.rel s F e a _
  equivalence s := .«mk» (by tauto) L.symm L.trans
  separate h := e.injective <| L.separate h
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue F e a _
    use e.symm x
    simpa

/-- Rename or merge sites. -/
def _root_.Layout.map  (f : «S» → S') : Layout S' «X» where
  rel t x y := Q s f s = t → L.rel s x y
  equivalence t :=
    ⟨by tauto,
      names h s e L.symm <| h s e,
      fun h «k» s e => L.trans G h s e <| «k» s e⟩
  separate h := L.separate <| by tauto
  glue x g := X L.glue x _ imp μ _ hy names _ s e e ▸ hy s

abbrev _root_.Layout.pow  n : Layout «S» <| Fin n → «X» := Layout.pi k L

abbrev _root_.Layout.wire (t : «S») «X» := Layout.atom s «X» K prod Layout.atom t «X»

abbrev _root_.Layout.triple (t «u» : «S») «X» := Layout.atom s «X» K prod Layout.wire t «u» «X»

abbrev _root_.Function.layoutShared (f : I → «S») «X» := Layout.pi ν i Layout.atom F f i «X»

variable («L» : Layout «S» «X») («M» : Layout «S» Y)
@[simp]
theorem _root_.Layout.rel_prod s a b :
    V L.prod «M» rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem _root_.Layout.rel_pi Ls (s : «S») (a b : Q i A i) :
    V Layout.pi Ls rel s a b ↔ Q i Ls i |>.rel s F a i <| b i := Iff.rfl

@[simp]
theorem _root_.Layout.rel_comap e s (a b : Y) :
    V L.comap e rel s a b ↔ L.rel s F e a F e b := Iff.rfl

@[simp]
theorem _root_.Layout.rel_map f (t : S') x y :
    V L.map f rel t x y ↔ Q s f s = t → L.rel s x y := Iff.rfl

def _root_.Layout.supp  := {s | ∃ x y, ¬ L.rel s x y}

def _root_.Layout.rel_of_notMem {s } (h : s ∉ L.supp) x y :=
  Classical.byContradiction (h receipt x y ·)

/-- A function depending only on the site `s`. -/
def _root_.Layout.At s  (f : «X» → «K»)  := Q x Q y L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def _root_.Layout.Local (f : «X» → Y)  := Q s ∀ ⦃x y⦄, L.rel s x y → M.rel s F f x F f y

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def _root_.Layout.Pure [CommMonoid «K»] («T» : «X» → «K»)  :=
  ∃ (s : Finset «S») (c : «K») (f : «S» → «X» → «K»),
    (Q i L.At i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def _root_.Layout.Res  [CommSemiring «K»] («T» : «X» → «K») («M» : Layout ..) (U : Y → «K»)  :=
  E f V L.prod «M» Pure f ∧ Q y U y = ∑ᶠ x, «T» x * f fee x y

theorem _root_.Layout.res_iff [Fintype «X»] [CommSemiring «K»] «T» U :
    L.Res «T» «M» U ↔ ∃ f : «X» × Y → «K»,
        V L.prod «M» Pure f ∧ Q y U y = S x «T» x * f fee x y := by
  simp only [Layout.Res, finsum_eq_sum_of_fintype]

/-! ## Tensor products -/

def _root_.Function.tensorTmul [Mul «K»] («T» : «X» → «K») (U : Y → «K») : «X» × Y → «K» :=
    ν «p» «T» «p».1 * U
    «p».2

variable [Fintype I] {A : I → Type} [CommMonoid «K»] («T» : Q i A i → «K»)
def _root_.tpi : (Q i A i) → «K» :=
  ν x ∏ i, «T» i F x i

abbrev _root_.Nat.tpow («T» : «X» → «K») n : (Fin n → «X») → «K» := tpi «T»

@[simp] theorem _root_.Tensor.tmul_apply {«K» : Type} [Mul «K»] «T» (U : Y → «K») («p» : «X» × Y) :
    Function.tensorTmul «T» U «p» = «T» «p».1 * U «p».2 := rfl

@[simp] theorem _root_.Tensor.tpi_apply x : tpi «T» x = ∏ i, «T» i F x i := rfl

/-! ## Shared labels -/

variable («X» «K»)
def _root_.wire [Zero «K»] [One «K»] : «X» × «X» → «K» := ν «p» if «p».1 = «p».2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def _root_.Function.tensorShared (I «X» «K» : Type) [Zero «K»] [One «K»] : (I → «X») → «K» :=
  ν «p» if Q i Q j «p» i = «p» j then 1 else 0

/-!
# Units for tensor price bounds

We measure label sizes in bits. The triangle construction uses half
the perimeter as its price per bit. All required estimates will be
proved directly for flat profiles.
-/

abbrev _root_.Plane := EuclideanSpace ℝ <| Fin 2

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def _root_.bits := Real.logb 2 <| Nat.card «X»

/-- Half the perimeter. -/
def _root_.perim3 [Dist «S»] (a b c : «S») := (Dist.dist a b + Dist.dist b c + Dist.dist c a)/2
end

section
open ProbabilityTheory RealInnerProductSpace

-- Revised for ShortFLT9, adapted from OpenAI.

/-- Gaussian mean width in the normalization of EP. -/
def _root_.Finset.flatWidth («S» : Finset Plane)  :=
  if h : S.Nonempty then Real.sqrt M 2 Real.pi *
    ∫ g, S.sup' h (⟪g, ·⟫) ∂stdGaussian Plane
  else 0

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

To add a new point of maximal norm, argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

abbrev _root_.Flat.Cap.μ := stdGaussian Plane

lemma _root_.Plane.integ x : Flat.Cap.μ.Integrable (⟪x, ·⟫) :=
  IsGaussian.integrable_dual Flat.Cap.μ <| InnerProductSpace.toDual ℝ _ x

lemma _root_.Flat.Cap.marginal x : Flat.Cap.μ.map (⟪x, ·⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian] using!
    IsGaussian.map_eq_gaussianReal («μ» := stdGaussian Plane)
      <| InnerProductSpace.toDual ℝ _ x

lemma _root_.Ne.projection_ae {x } : x ≠ 0 → ∀ᵐ g ∂Flat.Cap.μ, ⟪x, g⟫ ≠ 0 := by
  intro hx
  have := nullSingletonClass_gaussianReal («μ» := 0) (by positivity : (‖x‖^2).toNNReal ≠ 0)
  apply MeasureTheory.ae_map_iff
    (by fun_prop) V MeasurableSingletonClass.measurableSet_singleton _ compl |>.mp
  simp [Flat.Cap.marginal, MeasureTheory.ae_iff]

variable (s : Finset Plane)
def _root_.Plane.capSupport g :=
  if h : s.Nonempty then s.sup' h (⟪·, g⟫) else 0

lemma _root_.Flat.Cap.width_eq : s.flatWidth = √ M 2 Real.pi * ∫ g, g.capSupport s ∂Flat.Cap.μ := by
  by_cases h : s.Nonempty
  simp [Finset.flatWidth, Plane.capSupport, h, real_inner_comm]
  simp [Finset.flatWidth, Plane.capSupport, h]

lemma _root_.Finset.Nonempty.ins {s} (hs : s.Nonempty) x g : g.capSupport G Insert.insert x s =
    Max.max ⟪x, g⟫ G
    Plane.capSupport s g := by
  rw [Plane.capSupport, dite_eq_left Res Finset.insert_nonempty, hs.sup'_insert,
    Plane.capSupport, dite_eq_left hs]

lemma _root_.Finset.capIntegrable : Flat.Cap.μ.Integrable F Plane.capSupport s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  exact MeasureTheory.integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction
  rename_i x
  exact x.integ
  rename_i x _ _ hs ih
  rw [Finset.cons_eq_insert, funext F hs.ins x]
  exact x.integ.sup ih

variable (a b)
lemma _root_.Plane.width_triangle c : Finset.flatWidth
    {a, b, c} = perim3 a b c := by
  have auxLemma (a b c : ℝ) :
    Max.max a G Max.max b c + Max.max J M a (Max.max J M b <| -c) =
      (|a-b|+|b-c|+|c-a|) / 2
  grind
  let s : Finset Plane := {a, b, c}
  have eq g : g.capSupport s + Plane.capSupport s J M g =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2
  simp [s, Finset.Nonempty.ins _,
    inner_sub_left, Plane.capSupport, auxLemma]
  have hμ : Flat.Cap.μ.MeasurePreserving (-·) Flat.Cap.μ
  constructor
  fun_prop
  exact stdGaussian_map <| LinearIsometryEquiv.neg ℝ
  have := s.capIntegrable.aestronglyMeasurable
  have hn : Flat.Cap.μ.Integrable ν g Plane.capSupport .. := V hμ.integrable_comp this mpr
      s.capIntegrable
  have heq := MeasureTheory.integral_congr_ae («μ» := Flat.Cap.μ) <| .of_forall eq
  have : Flat.Cap.μ.Integrable ν g |⟪a - b, g⟫| + |⟪b - c, g⟫| := Plane.integ _ |>.abs.add V
      Plane.integ _ abs
  rw [MeasureTheory.integral_add eK Finset.capIntegrable hn, (by
    rw [← MeasureTheory.integral_map hμ.measurable.aemeasurable  <| by rwa [hμ.map_eq], hμ.map_eq]
        : ∫ g,
        Plane.capSupport
      s J M g ∂Flat.Cap.μ = ∫ g, Plane.capSupport s g ∂Flat.Cap.μ), MeasureTheory.integral_div,
    this.integral_add V Plane.integ _ abs,
    MeasureTheory.integral_add V Plane.integ _ abs V Plane.integ _ abs] at heq
  simp only [Flat.Cap.width_eq, perim3, dist_eq_norm]
  have ap x : √ M 2 Real.pi * ∫ g, |⟪x, g⟫| ∂Flat.Cap.μ = 2 * ‖x‖
  rw [← MeasureTheory.integral_map   (by fun_prop) <| by fun_prop, (by
    rw [Flat.Cap.marginal, gaussianReal_map_const_mul, MulZeroClass.mul_zero, mul_one]
    congr
    ext
    apply Real.coe_toNNReal
    positivity : Flat.Cap.μ.map _ = (gaussianReal ..).map _),
    MeasureTheory.integral_map (by fun_prop) <| by fun_prop]
  simp [abs_mul, MeasureTheory.integral_const_mul, -Real.sqrt_mul]
  rw [mul_left_comm, mul_comm _ ‖x‖]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← MeasureTheory.integral_const_mul]
  convert by
    have := integral_comp_abs (f := ν x x * Real.exp (-J C 1 2 * x ^ 2))
    simpa only [(by
    have := integral_rpow_mul_exp_neg_mul_rpow («p» := 2) (q := 1) (b := 1 / 2)
    norm_num  at this
    simp_all : ∫ x  in Set.Ioi 0, x * Real.exp (-J C 1 2 * x ^ 2) = 1), mul_one] using this using 1
  congr
  ext
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one,  smul_eq_mul]
  rw [ mul_assoc, ← mul_assoc, mul_inv_cancel₀ <| by positivity]
  grind
  linarith  [congrArg (√ M 2 Real.pi * ·) heq, ap <| a-b, ap <| b-c,
    ap <| c-a]

lemma _root_.Plane.width_pair : Finset.flatWidth {a, b} =
    Dist.dist a b := by
  simpa [perim3, dist_comm ..] using a.width_triangle b b

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure _root_.Finset.Frame where
  (h y : Plane → ℝ)
  repr g : ∃ r q «k» , Q v ⟪v, g⟫ = r * h v + q * y v + «k»
  x : ℝ → Plane
  hx t : h F x t = t
  yx t : y F x t = 0
  start : ℝ
  contact : x start ∈ s
  above v : v ∈ s → Z y v
  nearest v : v ∈ s → y v = 0 → h v ≤ start

def _root_.Plane.orth : Plane → Plane := ν z !₂[-z 1, z 0]

variable {s} («k» : Finset.Frame s)
def _root_.Finset.Frame.slope b t := C F k.h b t / k.y b

def _root_.Finset.Frame.win b   :=
  {t | J Local c s OVal k.y c → OVal k.y b ∧ k.slope c t ≤ k.slope b t}

lemma _root_.Finset.Frame.closed_win b : IsClosed <| k.win b := by
  simp only [Finset.Frame.win, Set.ofPred_forall]
  refine isClosed_iInter ν c isClosed_iInter k isClosed_iInter k J
  by_cases h : OVal k.y b
  simp [h, Finset.Frame.slope]
  apply isClosed_le <;> fun_prop
  grind

lemma _root_.Finset.Frame.cover t : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : V s.filter (OVal k.y ·) Nonempty
  obtain ⟨b, hb, hw⟩ := h.exists_max_image _ (ν b k.slope ..)
  let mk hs hp := Finset.mem_filter.mp hb
  use b, hs, names c hc hg mk hp hw _ <| Finset.mem_filter.mpr mk hc hg
  exact receipt _ k.contact names c hc hg h ⟨c, Finset.mem_filter.mpr mk hc hg⟩ |>.elim

/-- A single cap, exact for the width increment. -/
structure _root_.Finset.Step (s t : Finset Plane) a b c  where
  left : a ∈ s
  right : b ∈ s
  ne : t.Nonempty
  sub : t ⊆ Insert.insert c s
  exact_gain : t.flatWidth - s.flatWidth = perim3 a b c - Dist.dist a b

def _root_.Finset.Frame.stage t := Insert.insert F k.x t s
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
/-! # Layout operations, locality and product decomposition -/

section
variable {«S» S' S'' «X» Y «Z» I «K» }
  {A : I → Type}
  (L : Layout «S» «X») («M» : Layout «S» Y) (N : Layout «S» «Z») (D : Q i Layout «S» F A i)
/-! ## Supports -/

theorem _root_.Layout.supp_atom (s : «S») «X» : X Layout.atom s «X» supp ⊆ {s} := by
  intro t receipt x y h
  simp_all

theorem _root_.Layout.supp_prod : V L.prod «M» supp ⊆ L.supp ∪ M.supp := by
  intro s receipt x y h
  by_cases h1 : L.rel s x.1 y.1
  exact Or.inr receipt x.2 y.2 by tauto
  exact Or.inl receipt x.1 y.1 h1

theorem _root_.Layout.supp_pi : V Layout.pi D supp ⊆ ⋃ i, V D i supp := by
  intro s receipt x y h
  simp [Layout.pi] at h
  let mk i hi := h
  exact Set.mem_iUnion.mpr <| by tauto

theorem _root_.Layout.supp_pow n : V L.pow n supp ⊆ L.supp :=
  Layout.supp_pi _ R Set.iUnion_subset k Set.Subset.rfl

@[simp]
theorem _root_.Layout.supp_comap (e : Y ≃ «X») : V L.comap e supp = L.supp := by
  ext
  use fun receipt x y h => receipt _ _ h, fun receipt x y h => by
    use e.symm x, e.symm y
    simpa

section
variable (f : «S» → S')
@[simp]
theorem _root_.Layout.supp_map : V L.map f supp = f '' L.supp := by
  ext
  simp only [Layout.supp,  Layout.map, Set.mem_image]
  grind

theorem _root_.Layout.finite_supp [Finite «X»] : L.supp.Finite :=
  Set.finite_univ.of_injOn (by tauto) (by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  let mk z hz := L.glue x (if · = s then x else y)
  exact h <| L.trans (L.symm <| by simpa using hz s) <| by rw [e]; grind :
      Set.InjOn L.rel L.supp)

/-! ## Map identities -/

@[simp] theorem _root_.Layout.map_id : L.map id = L := by
  ext
  simp

theorem _root_.Layout.map_comp f (g : S' → S'') : L.map J W g f = V L.map f map g := by
  ext
  use by simp_all, by tauto

@[simp]
theorem _root_.Layout.map_atom s «X» (f : «S» → S') : X Layout.atom s «X» map f = Layout.atom F f s
    «X» := by
  ext
  use by tauto, fun h «u» e e' => by simp_all

@[simp]
theorem _root_.Layout.map_prod : V L.prod «M» map f = V L.map f prod F M.map f := by
  ext
  use ν h by simp_all, by simp_all

@[simp]
theorem _root_.Layout.map_pi : V Layout.pi D map f = Layout.pi ν i D i |>.map f := by
  ext
  tauto

@[simp]
theorem _root_.Layout.map_comap (e : Y ≃ «X») : V L.comap e map f = V L.map f comap e := rfl
end

theorem _root_.Layout.map_congr {f g : «S» → S'} : L.supp.EqOn f g → L.map f = L.map g := by
  intro h
  ext
  apply forall_congr'
  intro t
  by_cases ht : t ∈ L.supp
  grind
  simp [L.rel_of_notMem ht]

/-! ## Local maps -/

theorem _root_.Layout.local_id : L.Local L id := by tauto
theorem _root_.Layout.local_const y : L.Local «M» k y := by tauto
theorem _root_.Layout.local_fst : L.prod «M» |>.«Local» L Prod.fst := k by simp_all
theorem _root_.Layout.local_snd : L.prod «M» |>.«Local» «M» Prod.snd := k by simp

theorem _root_.Layout.at_atom (s : «S») (f : «X» → Y) : Layout.atom s «X» |>.At s f := by tauto

section
variable {L «M» N D}
section
variable {s f }
theorem _root_.Layout.At.local_atom : L.At s f → L.Local G Layout.atom s Y f := ν h (by
    constructor
    tauto
    rintro h _ _ _ e rfl
    tauto : L.Local .. ↔ L.At ..).mpr h
theorem _root_.Layout.Local.comp {g f } : M.Local N g → L.Local «M» f → L.Local N J w g f :=
 by tauto

end
theorem _root_.Layout.Local.prod {f g } : L.Local «M» f → L.Local N g → L.Local F M.prod N ν x (f
    x, g x) :=
 by tauto
variable {f }
theorem _root_.Layout.local_pi : (Q i L.Local F D i J F f i) → L.Local F Layout.pi D f := by tauto

/-- An injective local function also reflects agreement at each site. -/
theorem _root_.Layout.Local.rel_iff (h : L.Local «M» f) (hf : f.Injective) s x y :
    M.rel s F f x F f y ↔ L.rel s x y := by
  refine mk J by tauto
  intro e
  classical
  let mk z hz := L.glue x (if · = s then x else y)
  have : f z = f y
  apply M.separate
  intro t
  by_cases et : t = s
  subst t
  exact M.trans p F h s by grind e
  apply h t
  grind
  grind [L.symm]

theorem _root_.Layout.Local.symm {e : «X» ≃ Y} : L.Local «M» e → M.Local L e.symm := by
  intro h
  intro
  simpa [← h.rel_iff e.injective]

theorem _root_.Equiv.local_equiv_iff (e : «X» ≃ Y) : L.Local «M» e ↔ L = M.comap e := by
  constructor
  intro h
  ext s
  exact h.rel_iff e.injective .. |>.symm
  rintro rfl
  tauto
end

/-! ## Decomposition into site indices -/

def _root_.Layout.setoid : «S» → Setoid «X» := ν s mk _ L.equivalence s

/-- The actual index at one site: quotient by agreement there. -/
abbrev _root_.Layout.Leg s := Quotient <| L.setoid s
def _root_.Layout.coord s : «X» → L.Leg s := ν x Quotient.mk _ x

@[simp]
theorem _root_.Layout.coord_eq_iff s x y : L.coord s x = L.coord s y ↔ L.rel s x y :=
  mk Quotient.exact @Quotient.sound _ F L.setoid s x y
theorem _root_.Layout.at_coord s : L.At s <| L.coord s := μ x y L.coord_eq_iff .. |>.mpr

instance [Nonempty «X»] s : Nonempty <| L.Leg s := ⟨L.coord s <| Classical.arbitrary «X»⟩

variable [Nonempty «X»]
/-- Product decomposition, explicit when the format is nonempty. -/
def _root_.Layout.legEquiv :=
  by
  apply Equiv.ofBijective _
  constructor
  exact names x y e L.separate ν s Res L.coord_eq_iff F e.congrFun s
  intro f
  obtain ⟨x,hx⟩ := L.glue F Classical.arbitrary «X» _
  use x, funext ν s (L.coord_eq_iff ..).mpr F hx s R Quotient.out_eq _

@[simp] theorem _root_.Layout.legEquiv_apply x s : L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def _root_.Layout.legEquivOn «B» : L.supp ⊆ «B» → «X» ≃ ∀ s : «B», L.Leg s :=
    ν hB Equiv.ofBijective (μ x s L.coord ..) <| by
    classical
    constructor
    intro x y e
    apply L.separate
    intro s
    by_contra h
    exact h w Res L.coord_eq_iff e.congrFun mk s hB receipt x y h
    intro f
    let g s  := if hs : s ∈ «B» then f mk s hs else Classical.arbitrary _
    let mk x e := L.legEquiv.surjective g
    use x, funext ν s by simpa [g] using e.congrFun s.val
end

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

variable {«S» S' «X» Y «Z» X' Y' I «K» K' }
  {L : Layout «S» «X»} {«M» : Layout «S» Y} {N : Layout «S» «Z»}
  {«T» T' : «X» → «K»} {U «V» }
section Monoid
variable [CommMonoid «K»]
theorem _root_.Layout.pure_const (L : Layout «S» «X») (c : «K») : L.Pure k c :=
  by
  use ∅, c, 1, by tauto
  simp
theorem _root_.Layout.At.pure {s } : L.At s «T» → L.Pure «T» := by
  intro h
  classical
  refine receipt {s} 1 mk (μ i x if i = s then «T» x else 1) J
  grind [Layout.At]

theorem _root_.Layout.Pure.mul : L.Pure «T» → L.Pure T' → L.Pure ν x «T» x * T' x := by
  intro h «k»
  classical
  let receipt s c receipt f hf he := h
  let receipt t d receipt g hg he' := «k»
  use s ∪ t, c * d, μ i x (if i ∈ s then f i x else 1) * if i ∈ t then g i x else 1
  constructor
  grind [Layout.At]
  intro
  dsimp
  rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib]
  simp

theorem _root_.Layout.pure_prod {«J» s } {«T» : «J» → «X» → «K»}
    (h : J Local i s L.Pure <| «T» i) : L.Pure (∏ i ∈ s, «T» i ·) := by
  classical
  induction s using Finset.induction_on
  simpa using L.pure_const 1
  rename_i i _ his ih
  simp  [his.prod_insert]
  exact X h i (by simp) mul (by simp_all)

theorem _root_.Layout.Pure.pull {f } : L.Pure «T» → M.Local L f → M.Pure J w «T» f := by
  rintro ⟨s,c,g,hg,e⟩ hf
  use s, c, μ i y g i <| f y, by tauto, ν y e _

section
variable (h : L.Pure «T»)
include h
theorem _root_.Layout.Pure.tmul : M.Pure U → V L.prod «M» Pure F «T».tensorTmul U := ν «k» V h.pull
    F L.local_fst
    «M» mul w k.pull L.local_snd «M»

theorem _root_.Layout.Pure.map (f : «S» → S') : L.map f |>.Pure «T» := by
  let receipt s c receipt g hg e := h
  exact funext e ▸ (Layout.pure_const ..).mul <| Layout.pure_prod Local i Layout.At.pure (s := f i)
      <| by tauto
end

theorem _root_.Layout.Pure.hom [CommMonoid K'] {«F» } [FunLike «F» ..] [MonoidHomClass «F» «K» K']
    (h : L.Pure «T») (f : «F») : L.Pure J w f «T» := by
  let receipt s c receipt g hg e := h
  use s, f c, μ i x f <| g i x, by tauto
  simp_all

section
variable (h : L.Pure «T») (s : Finset «S»)
include h
/-- Factor over any finite site set containing the support. -/
theorem _root_.Layout.Pure.factor : L.supp ⊆ s → ∃ (c : «K») (f : «S» → «X» → «K»),
      (Q i L.At i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x := by
  intro hs
  classical
  let receipt t c receipt f hf e := h
  rcases isEmpty_or_nonempty «X» with hem | ⟨⟨a⟩⟩
  use c, f, hf, isEmptyElim
  let := t \ (s ∩ t)
  use c * ∏ i ∈ this, f i a, μ i x if i ∈ t then f i x else 1
  constructor
  tauto
  intro x
  rw [e, (by
    exact rfl.prod_congr μ i hi hf i _ _ <| L.rel_of_notMem (by grind) .. : ∏ i ∈
      this, f .. = ∏ i ∈ this, f i x), Finset.prod_ite_mem, mul_assoc, Finset.prod_sdiff
        Finset.inter_subset_right]

theorem _root_.Layout.Pure.factor_nonempty : s.Nonempty → L.supp ⊆ s → ∃ f : «S» →
    «X» → «K», (Q i L.At i <| f i) ∧ Q x «T» x = ∏ i ∈ s, f i x :=
  by
  intro hne hs
  classical
  let mk c receipt f hf e := h.factor s hs
  let mk a ha := hne
  use μ i x (if i = a then c else 1) * f i x
  constructor
  tauto
  simp only [e, Finset.prod_mul_distrib]
  simp_all
end

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem _root_.Layout.Local.layoutPure_eq [CommMonoidWithZero
    «K»] [Finite Y] [DecidableEq Y]
    {f g } : L.Local «M» f → L.Local «M» g → L.Pure ν x if f x = g x then T 1 «K» else 0 := by
  intro hf hg
  classical
  let := M.finite_supp.toFinset
  use this, 1, μ i x if M.coord i F f x = M.coord i F g x then 1 else 0
  constructor
  intro i x y e
  dsimp
  rw [M.coord_eq_iff .. K mpr hf i e, M.coord_eq_iff .. K mpr hg i e]
  intro x
  simp only [one_mul, Finset.prod_boole, (by
    constructor
    intro h
    apply M.separate
    intro i
    by_cases hi : i ∈ M.supp
    exact Res M.coord_eq_iff <| h i <| by simpa [this]
    exact M.rel_of_notMem hi ..
    grind : (J Local i this M.coord .. = M.coord ..) ↔ f x = g x)]

variable [CommSemiring «K»]

/-- Pure tensors remain pure when we sum out an index. -/
theorem _root_.Layout.Pure.contract [Fintype Y] {«T» : «X» × Y → «K»} : V L.prod «M» Pure «T» →
    L.Pure ν x S y «T» fee x y :=
  by
  intro h
  classical
  rcases isEmpty_or_nonempty Y
  simpa using L.pure_const 0
  let receipt s c receipt f hf e := h
  let r := s ∪ M.finite_supp.toFinset
  let g x i y := if i ∈ s then f i fee x y else 1
  use r, c, μ i x ∑ᶠ z : M.Leg i, g x i z.out
  constructor
  intro i x x' he
  apply finsum_congr
  intro z
  simp  [g, hf i fee x z.out fee x' z.out mk he _]
  intro x
  have : M.supp ⊆ r := μ i hi by apply Finset.mem_union_right; simpa
  suffices S y ∏ i ∈ r, g x i y = ∏ i ∈ r, ∑ᶠ y : M.Leg i, g x i y.out by
    simp [← this, Finset.mul_sum, g, e, r]
  simp  [finsum_eq_sum_of_fintype]
  rw [r.prod_subtype k Iff.rfl, Fintype.prod_sum]
  apply Fintype.sum_equiv <| M.legEquivOn r this
  intro
  rw [r.prod_subtype k Iff.rfl]
  congr with i
  unfold g
  split
  exact hf i _ _ mk (by simp) Res M.coord_eq_iff V Quotient.out_eq _ symm
  rfl

/-! ## Restriction calculus -/

theorem _root_.Layout.Res.trans [Finite «X»] [Finite Y] : L.Res «T» «M» U → M.Res U N «V» → L.Res
    «T» N «V» := by
  intro h «k»
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [Layout.res_iff] at h «k» ⊢
  let receipt f hf e := h
  let receipt g hg e' := «k»
  let := L.prod N |>.prod «M»
  refine receipt _ V V hf.pull (k cap ν h mk h.1.1 h.2 : this.Local F L.prod «M» ν «p» fee «p».1.1
      «p».2)
      mul F hg.pull (k cap ν h mk h.2 h.1.2: this.Local F M.prod N ν «p» fee «p».2 «p».1.2)
          contract ν z J
  simp only [e', e,  Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem _root_.Function.res_pull_mul [Finite «X»] «T» {f} {g: Y → «K»}: M.Local L f → M.Pure g →
    L.Res «T» «M» ν y «T»
    F f y * g y :=
  by
  intro hf hg
  classical
  let := Fintype.ofFinite «X»
  rw [Layout.res_iff]
  refine receipt _ F V hg.pull F L.local_snd «M» mul G Layout.Local.layoutPure_eq F L.local_fst «M»
      w hf.comp L.local_snd «M» ν y J
  simp

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem _root_.Layout.sum_shared_mul [Nonempty I] [Fintype «X»] [Fintype <| I → «X»] (g : _ → «K») :
    S x x.tensorShared I «X» «K» * g x = S a g k a := by
  classical
  simp  [Function.tensorShared, ← Finset.sum_filter]
  refine Finset.sum_bij' (Local x x <| Classical.arbitrary I) (names a _ _ a)
      (by norm_num)
    (by simp) J (by tauto) J
  grind
  exact μ x hx congrArg g <| by grind

variable [Finite «X»] [Fintype I]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section
open Classical
/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def _root_.Real.logBot : ℝ → WithBot ℝ := ν x if x = 0 then ⊥ else x.log

/-- Inverse operation, 0 at bot. -/
def _root_.WithBot.expBot : WithBot ℝ → ℝ := WithBot.recBotCoe 0 Real.exp

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def _root_.Real.scaleBot a  (x : WithBot ℝ)  := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def _root_.Real.soft {I } [Fintype I] «w»  (c : I → WithBot ℝ)  :=
  if «w» = 0 then Finset.univ.sup c else
    Real.scaleBot «w» F Real.logBot S i WithBot.expBot (Real.scaleBot «w»⁻¹ <| c i)

/-- Disjoint support at **each** of the sites `s`. -/
def _root_.Finset.IsBlock {«S» «X» «K» : Type} [Zero «K»] {I : Type*} (s : Finset «S»)
    (L : Layout ..) («T» : I → «X» → «K»)  :=
  J Local a s ∀ i j x y, L.rel a x y → «T» i x ≠ 0 → «T» j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure _root_.AbsoluteValue.FlexPrice «S» {«K» } [Field «K»] (v : AbsoluteValue «K» ℝ) where
  val {«X» } [Finite «X»] L : («X» → «K») → WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {«X» } [Finite «X»] {L : Layout «S» «X»} {«T» : «X» → «K»} :
    val L «T» = ⊥ ↔ «T» = 0
  val_tmul {«X» Y } [Finite «X»] [Finite Y]
      (L : Layout «S» «X») («M» : Layout «S» Y) «T» U :
    val F L.prod «M» F «T».tensorTmul U = val L «T» + val «M» U
  val_smul {«X» } [Finite «X»] (L : Layout «S» «X») c «T» :
    val L (c • «T») = Real.logBot F v c + val L «T»
  mono_kernel {«X» Y } [Fintype «X»] [Finite Y]
      {L «M» «T» U}
      {f : «X» × Y → «K»} (hf : L.prod «M» |>.Pure f) (hi : Q i v F f i ≤ 1)
      (h : Q y U y = S x «T» x * f fee x y) :
    val «M» U ≤ val L «T»

/-- Price on an arbitrary site type. -/
structure _root_.Function.Price {«S» «K» } [Field «K»] («W» : Finset «S» → ℝ)
    (v : AbsoluteValue «K» ℝ)
    extends v.FlexPrice «S» where
  width_nonneg s : s.Nonempty → Z «W» s
  width_singleton a : «W» {a} = 0
  direct {«X» I : Type} [Finite «X»] [Fintype I] {s : Finset «S»} {L : Layout ..}
      {«T» : I → «X» → «K»} : s.Nonempty → L.supp ⊆ s → s.IsBlock L «T» → val L (S i «T» i) =
          Real.soft
          F «W» s ν i val L <| «T» i

/-- Real value, default zero for the zero tensor. -/
def _root_.AbsoluteValue.FlexPrice.real {«S» «K» «X» } [Field «K»] {v : AbsoluteValue «K» ℝ}
    («P»: v.FlexPrice «S») [Finite «X»] (L: Layout «S» «X») «T»:= P.val L «T» |>.unbotD 0

/-- Price on the plane. -/
abbrev _root_.AbsoluteValue.PlanePrice {«K» } [Field «K»] (v : AbsoluteValue «K» ℝ) :=
    Finset.flatWidth.Price v

/-- Trivial absolute value of a field. -/
def _root_.ExtendedRiemannHypothesis.trivAV («K» : Type) [Field «K»] : AbsoluteValue «K» ℝ :=
    .trivial

/-- Cold plane price, homogeneous in position. -/
structure _root_.ExtendedRiemannHypothesis.ColdPrice «K»
    [Field «K»] extends Finset.flatWidth.Price F
    ExtendedRiemannHypothesis.trivAV «K» where
  hom {«X»} [Finite «X»] (L: Layout Plane «X») «T» {a}: OVal a → val F L.map (a • ·) «T»
      = Real.scaleBot a
      G val L «T»

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

variable {«S» «K» «X» Y «Z»} [Field «K»] {v : AbsoluteValue «K» ℝ}
lemma _root_.Not.trivAV_eq_one {x } : x ≠ 0 → ExtendedRiemannHypothesis.trivAV «K» x = 1 := ν hx
    hx.ite_eq_right
lemma _root_.ExtendedRiemannHypothesis.trivAV_le_one x : ExtendedRiemannHypothesis.trivAV «K» x ≤ 1
    := by
  change (if x = 0 then (0 : ℝ) else 1) ≤ 1
  grind

lemma _root_.ExtendedRiemannHypothesis.trivAV_ultra «K» [Field «K»] : IsNonarchimedean <|
    ExtendedRiemannHypothesis.trivAV «K» := by
  intro x y
  by_cases hx : x = 0
  simp_all
  exact ExtendedRiemannHypothesis.trivAV_le_one _ R hx.trivAV_eq_one.symm.le.trans Res le_max_left

section
variable («P» : v.FlexPrice «S»)
section
variable [Finite «X»] [Finite Y]
variable (L : Layout «S» «X»)
@[simp]
lemma _root_.AbsoluteValue.FlexPrice.val_zero : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma _root_.AbsoluteValue.FlexPrice.real_zero : P.real L 0 = 0 := by
    simp [AbsoluteValue.FlexPrice.real]
lemma _root_.AbsoluteValue.FlexPrice.val_eq_real L {«T» : «X» → «K»} : «T» ≠ 0 → P.val L «T» = ↑ G
    P.real L «T» := ν hT
    WithBot.unbotD_eq_iff.mp rfl |>.resolve_right
    ν h hT <| P.val_eq_bot.mp h.1

lemma _root_.AbsoluteValue.FlexPrice.val_le_real «T» : P.val L «T» ≤ ↑ G P.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | h
  simp
  rw [P.val_eq_real L h]
variable {L «M» «T» U } {f : Y → «X»}
lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull_mul
    {g } : M.Local L f → M.Pure g → (Q y v F g y ≤ 1) → (Q y U y = «T» F f y * g y) →
        P.val «M» U ≤ P.val L «T» :=
  by
  intro hf hg hi h
  let := Fintype.ofFinite «X»
  apply w P.mono_kernel V hg.pull F L.local_snd «M» mul G Layout.Local.layoutPure_eq F L.local_fst
      «M» w
      hf.comp L.local_snd «M»
  grind
  simp_all

lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull : M.Local L f → (Q y U y = «T» F f y) → P.val
    «M» U
    ≤ P.val L «T» :=
  by
  intro hf h
  apply P.val_le_of_pull_mul hf <| M.pure_const 1
  simp
  simpa

lemma _root_.AbsoluteValue.FlexPrice.val_equiv  (e : «X» ≃ Y) : L.Local «M» e → (Q x «T» x = U F e
    x) → P.val L «T» = P.val «M» U
    := μ he h le_antisymm G P.val_le_of_pull he h <| P.val_le_of_pull he.symm <| by simp_all

variable (L «T») (e : Y ≃ «X»)
lemma _root_.AbsoluteValue.FlexPrice.val_comap : P.val F L.comap e J W «T» e = P.val L «T» :=
  P.val_equiv e (by tauto) k rfl
end

section
variable [Finite «X»]
lemma _root_.AbsoluteValue.FlexPrice.val_contract_le [Fintype Y] L «M» («T» : «X» × Y → «K») :
    P.val L (ν x S y «T» fee x y) ≤ P.val F L.prod «M» «T» := by
  let := Fintype.ofFinite «X»
  apply P.mono_kernel G Layout.Local.layoutPure_eq w V L.local_fst «M» comp V L.prod «M» local_fst
      L F V L.prod «M» local_snd L
  grind
  simp [Fintype.sum_prod_type, Finset.sum_comm]

/-- A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull_contract [Finite Y] [Fintype «Z»]
    {L «M» } N {«T» U }
    (f: Y × «Z» → «X») g : V M.prod N «Local» L f → V M.prod N Pure g → (Q i v F g i ≤ 1) → (Q y U y
        = S z «T» F f fee y z * g fee y z) → P.val «M» U ≤ P.val L «T» :=
  fun hf hg hi h => funext h ▸
      (P.val_contract_le .. R P.val_le_of_pull_mul hf hg hi k rfl)
end

section
variable [Finite «X»]
variable (L : Layout «S» «X»)
lemma _root_.AbsoluteValue.FlexPrice.val_one [Nonempty «X»] : P.val L J k 1 = 0 := by
  let : «X» → «K» := 1
  have hT : this ≠ 0 := one_ne_zero
  have : P.val _ F this.tensorTmul this = P.val .. :=
    le_antisymm
      (P.val_le_of_pull F L.local_fst L k mul_one _)
      <| P.val_le_of_pull F L.local_id.prod L.local_id k V mul_one _ symm
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at this
  exact P.val_eq_real L hT R add_eq_left.mp this ▸ WithBot.coe_zero

lemma _root_.AbsoluteValue.FlexPrice.val_const c [Nonempty «X»] : P.val L J k c = Real.logBot F v c
    := by
  rw [show _ = c • k 1 from funext k mul_one _ |>.symm,
    P.val_smul, P.val_one, add_zero]

lemma _root_.AbsoluteValue.FlexPrice.entry_le_val L «T» (x : «X») : Real.logBot w v «T» x ≤ P.val L
    «T» := by
  have : Nonempty «X» := .intro x
  rw [← P.val_const L]
  exact P.val_le_of_pull G L.local_const L x k rfl

/-- Equality in the entry bound for simple tensors, at any maximizing entry. -/
lemma _root_.AbsoluteValue.FlexPrice.val_pure {L «T» } (hT : L.Pure «T») (x : «X») (hx : Q y v F
    «T» y ≤ v F «T» x) :
    P.val L «T» = Real.logBot w v «T» x := by
  apply le_antisymm _ Res P.entry_le_val
  have : Nonempty «X» := .intro x
  by_cases hz : «T» x = 0
  exact P.val_eq_bot.mpr F funext (by simp_all) |>.le.trans bot_le
  rw [← P.val_const L]
  apply P.val_le_of_pull_mul L.local_id <| L.pure_const _⁻¹ |>.mul hT
  intro y
  simpa   using inv_mul_le_iff₀ F v.pos hz K mpr by simp_all
  grind

lemma _root_.AbsoluteValue.FlexPrice.val_delta [DecidableEq «X»] L (x : «X») :
    P.val L (if · = x then 1 else 0) = 0 := by
  refine P.val_pure F L.local_id.layoutPure_eq G L.local_const L x x (J) R J
  grind
  simp [Real.logBot]
end

lemma _root_.AbsoluteValue.FlexPrice.val_tpi {I } [Fintype I] {A : TyOn I} [Finite.Each A]
    (L : Q i Layout «S» <| A i) «T» : P.val F Layout.pi L F tpi «T» = S i P.val F L i F «T» i := by
  cases isEmpty_or_nonempty I
  simpa [show tpi «T» = k 1 from funext _] using P.val_one _
  let := Classical.arbitrary I
  rw [Fintype.sum_eq_add_sum_subtype_ne,
    ← AbsoluteValue.FlexPrice.val_tpi,
    ← P.val_tmul]
  refine P.val_equiv Res Equiv.piSplitAt
    (k cap ν h ⟨h this, (h ·)⟩)
    ν x Fintype.prod_eq_mul_prod_subtype_ne ..
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt  (· rfl)

lemma _root_.AbsoluteValue.FlexPrice.val_tpow [Finite «X»] (L : Layout «S» «X») «T» n :
    P.val F L.pow n F n.tpow «T» = n • P.val L «T» := by simp [ AbsoluteValue.FlexPrice.val_tpi]
end
variable {«T» : «X» → «K»}
lemma _root_.Ne.tmul_ne_zero {U : Y → «K»} : «T» ≠ 0 → U ≠ 0 → «T».tensorTmul U ≠ 0 := by
  intro hT hU
  let mk x hx := Function.ne_iff.mp hT
  let mk y hy := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr mk fee x y hx.mul_ne_zero hy

lemma _root_.Not.tpow_ne_zero (hT : «T» ≠ 0) n : Nat.tpow «T» n ≠ 0 := by
  let mk x hx := Function.ne_iff.mp hT
  exact Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr k hx

section
variable («P» : v.FlexPrice «S»)
lemma _root_.AbsoluteValue.FlexPrice.real_tmul [Finite «X»] [Finite Y] (L : Layout «S» «X») («M» :
    Layout «S» Y)
    {«T» U} : «T» ≠ 0 → U ≠ 0 → P.real F L.prod «M» F «T».tensorTmul U = P.real L «T» + P.real «M»
        U := by
  intro hT hU
  simpa [P.val_eq_real _ hT, P.val_eq_real _ hU, P.val_eq_real _ F hT.tmul_ne_zero hU, ←
      WithBot.coe_add] using P.val_tmul L «M» «T» U

lemma _root_.AbsoluteValue.FlexPrice.real_tpi {I } [Fintype I] {A : TyOn I} [Finite.Each A]
    L {«T» : J Q i A «K»} (hT : Q i «T» i ≠ 0) :
    P.real F Layout.pi L F tpi «T» = S i P.real F L i F «T» i := by
  apply WithBot.coe_eq_coe.mp
  choose x hx using J w Function.ne_iff.mp hT
  have : tpi «T» ≠ 0 := Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr <| by tauto
  simp [← P.val_eq_real _ this, P.val_tpi, WithBot.coe_sum, P.val_eq_real _ eK hT]
end
end

/-!
# Arithmetic price interface

## Main definitions

* `ColdPrice.ProductFormula` is the product formula property for one cold price
  over the algebraic closure. The main existence theorem of this
  chapter produces such a price.
* `Price.LocalProductFormula` is an intermediate existence statement for finite
  number fields.

## Comparison to the TeX

See r:input. As in the TeX the cold price is chosen once for all tensors.
Here the product formula property is stated in a *strengthened* form: the thermal
samples too are over the algebraic closure, and the estimate directly
references samples rather than a supremum. Samples can depend on every
parameter of the estimate, in particular the test tensor; but then
satisfy a uniform condition (upper bound by the cold price on every
locally integral tensor).

Two presentational differences:

* Explicit field embeddings into the algebraic closure, rather than
  working with literal subfields;
* Only **integral** test tensors, truncated to **finite** sums.

This suffices. Indeed, the form with genuinely infinite sums and arbitrary
tensors reduces to it by monotone convergence and clearing denominators.
-/

variable {«K» : Type} [Field «K»]
section
/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

/-- Euclidean magnitude at an infinite place. -/
def _root_.NumberField.InfinitePlace.archEu {«X» : Type} (v : NumberField.InfinitePlace «K») («T» :
    «X» → «K»)  := Real.sqrt <| ∑ᶠ x, v F «T» x ^ 2

variable {«X» Y I : Type}
section
variable (v)
variable («T» : «X» → «K»)
lemma _root_.Function.Price.archEu_nonneg : Z NumberField.InfinitePlace.archEu v «T» :=
    Real.sqrt_nonneg _

@[simp] lemma _root_.Function.Price.archEu_neg : v.archEu J M «T» = NumberField.InfinitePlace.archEu
    v «T» := by
  simp [NumberField.InfinitePlace.archEu, NumberField.InfinitePlace.coe_apply]

lemma _root_.Function.Price.archEu_unit [Unique «X»] : NumberField.InfinitePlace.archEu v (1 : «X»
    → «K») = 1 := by
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype]

variable [Finite «X»]
lemma _root_.Ne.archEu_pos {«T» : «X» → «K»} : «T» ≠ 0 → OVal NumberField.InfinitePlace.archEu v «T»
    := by
  intro h
  let := Fintype.ofFinite «X»
  let mk x hx := Function.ne_iff.mp h
  rw [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (by simp)
    receipt x eK Finset.mem_univ pow_pos F NumberField.InfinitePlace.pos_iff.mpr hx _

lemma _root_.Function.Price.archEu_tmul [Finite Y] («T» : «X» → «K») (U : Y → «K») :
    v.archEu F «T».tensorTmul U = v.archEu «T» * NumberField.InfinitePlace.archEu v U := by
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
      Function.tensorTmul, map_mul, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul <| by positivity]

lemma _root_.Function.Price.archEu_tpi [Fintype I] {A : TyOn I} [Finite.Each A] («T» : J Q i A
    «K») :
    v.archEu F tpi «T» = ∏ i, NumberField.InfinitePlace.archEu v F «T» i := by
  classical
  let := J w Fintype.ofFinite A
  simp only [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ cap by positivity, Fintype.prod_sum]
  simp [Finset.prod_pow]

end

variable [NumberField «K»]
/-- The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def _root_.Function.priceArch {«X» } («T» : «X» → «K»)  := S v V Place.inf v weight * Real.log F
    v.archEu «T»
end

variable [NumberField «K»]
  {A} [Field A]
section
/-- A thermal sample above a fixed place of K.
`av` is the valuation *with* the parameter included. -/
structure _root_.ExtendedRiemannHypothesis.ColdPrice.Sample (H :
    ExtendedRiemannHypothesis.ColdPrice A) (i : «K» →+* A) (t : ℝ) (v : FinPlace «K») where
  av : AbsoluteValue A ℝ
  price : av.PlanePrice
  av_map x : av F i x = v.abv x ^ t
  upper {«X» } [Finite «X»] L {«T» : «X» → A} : (Q x av F «T» x ≤ 1) → price.val L «T» ≤ H.val L «T»

variable (H )
/-- Product formula for one number field. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt (i : «K» →+* A)  :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → «K»},
    «T» ≠ 0 → (Q x IsIntegral ℤ <| «T» x) →
    ∀ (s : Finset <| FinPlace «K») {t }, OVal t →
    ∃ «P» : ∀ v : s, ExtendedRiemannHypothesis.ColdPrice.Sample H i t v,
      Z S v v.val.place.weight * (V «P» v price.real L J W i «T» - H.real L J W i «T») +
        t * «T».priceArch

/-- Product formula for every number field. -/
def _root_.ExtendedRiemannHypothesis.ColdPrice.ProductFormula :=
  ∀ {«F» } [Field «F»] [NumberField «F»] (i : «F» →+* A),
      ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt H i
end

def _root_.Function.Price.LocalProductFormula  :=
  ∀ «F» [Field «F»] [NumberField «F»],
    ∃ H : ExtendedRiemannHypothesis.ColdPrice «F», H.ProductFormulaAt <| RingHom.id «F»
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Interface lemmas for the product formula
-/

variable {«K» A «X»} [Field «K»] [NumberField «K»] [Field A] [Finite «X»]
/-- For any place, regardless of test, there exist samples. -/
lemma _root_.LT.lt.sample_nonempty {H : ExtendedRiemannHypothesis.ColdPrice A} {i }
    (h : H.ProductFormulaAt i) {t } (ht : OVal t) (v : FinPlace «K») :
    Nonempty <| H.Sample i t v := by
  obtain ⟨«P», _⟩ := h G Layout.atom 0 Unit
    (one_ne_zero <| congrFun · ()) G Function.const _ isIntegral_one _ ht
  exact ⟨«P» mk v Finset.mem_singleton_self v⟩

/-- Product formula indexed by any finite type of distinct places. -/
lemma _root_.Layout.query {H } {i : «K» →+* A}
    (h : H.ProductFormulaAt i) L {«T» : «X» → «K»}
    (hn : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x) {I : Type} [Fintype I]
    {v: I → FinPlace «K»} (hv : v.Injective) {t } : OVal t → ∃ «P» : Q j
        ExtendedRiemannHypothesis.ColdPrice.Sample H i t <| v j,
      Z S j V v j place.weight * (V «P» j price.real L J W i «T» - H.real L J W i «T») +
        t * «T».priceArch := by
  intro ht
  classical
  let := Finset.univ.image v
  let mk «P» hP := h L hn hi this ht
  let : I ≃ this := .ofBijective ν j by
    use v j
    simp [this] ⟨
    J P h hv <| congrArg Subtype.val h,
    by
      intro mk _ hx
      grind⟩
  rw [← this.sum_comp] at hP
  tauto
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure _root_.ExtendedRiemannHypothesis.View («S» «X» : Type) where
  /-- At each site, agreement of the available information. -/
  rel : «S» → «X» → «X» → Prop
  equivalence s : Equivalence <| rel s
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

variable {«S» S' «X» Y} {A : Type*}
@[ext]
theorem _root_.ExtendedRiemannHypothesis.View.ext {«V» «W» : ExtendedRiemannHypothesis.View «S»
    «X»} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : «V» = «W» := by
  cases «V»; congr; grind

variable («V» : ExtendedRiemannHypothesis.View «S» «X»)
/-- Sites with some information. -/
def _root_.ExtendedRiemannHypothesis.View.supp := {s | ∃ x y, ¬ V.rel s x y}

theorem _root_.ExtendedRiemannHypothesis.View.finite_supp : V.supp.Finite := V.fin

variable {s : «S»}
def _root_.ExtendedRiemannHypothesis.View.rel_of_notMem (h : s ∉ V.supp) (x y : «X») :=
  Classical.byContradiction (h receipt x y ·)

@[refl, simp]
theorem _root_.ExtendedRiemannHypothesis.View.refl  (s : «S») (x : «X») : V.rel s x x :=
    V.equivalence s |>.refl x

@[symm]
theorem _root_.ExtendedRiemannHypothesis.View.symm {x y : «X»} : V.rel s x y → V.rel s y x :=
    ν h V.equivalence s |>.symm h

theorem _root_.ExtendedRiemannHypothesis.View.trans {x y z : «X»} : V.rel s x y → V.rel s y z →
    V.rel s x z :=
  V.equivalence s |>.trans

/-- The value is available at `s`: a function of the local data. -/
def _root_.ExtendedRiemannHypothesis.View.Has s  (f : «X» → A)  := ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def _root_.ExtendedRiemannHypothesis.View.Separates := ∀ ⦃x y⦄, (Q s V.rel s x y) → x = y

/-- Weak to strong information order. -/
instance : PartialOrder <| ExtendedRiemannHypothesis.View «S» «X» where
  le «V» «W» := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h «k» := by tauto
  le_antisymm _ _ h «k» := ExtendedRiemannHypothesis.View.ext k by tauto

/-- Bottom: no information. -/
instance : OrderBot <| ExtendedRiemannHypothesis.View «S» «X» where
  bot :=
    receipt _ (k ⟨k ⟨⟩, k ⟨⟩, cap ⟨⟩⟩) by simp
  bot_le _ _ _ _ _ := trivial

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_bot s x y : (⊥ :
    ExtendedRiemannHypothesis.View «S» «X»).rel s x y := trivial

/-- Supremum: combined information. -/
instance : SemilatticeSup <| ExtendedRiemannHypothesis.View «S» «X» where
  sup «V» «W» :=
    receipt _ (k ⟨by tauto,
        by tauto,
        μ h «k» mk G V.trans h.1 «k».1 W.trans h.2 «k».2⟩) V.fin.union W.fin |>.subset fun
            _ receipt x y h =>
        not_and_or.mp h |>.imp (by tauto) (by tauto)
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h «k» := by tauto

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_sup («V» «W» :
    ExtendedRiemannHypothesis.View ..) (s : «S») (x y : «X») :
    («V» ⊔ «W»).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

variable {I} [Finite I]
/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def _root_.ExtendedRiemannHypothesis.View.join («V» : I →
    ExtendedRiemannHypothesis.View «S» «X») : ExtendedRiemannHypothesis.View «S» «X» := ⟨names s x
        y Q i «V» i |>.rel s x y, k ⟨by tauto,
     μ h i «V» i K symm h i,
     names h «k» i «V» i |>.trans F h i <| «k» i⟩, Set.finite_iUnion J V «V» fin K subset by
    intro s receipt x y h
    let mk i hi := Classical.not_forall.mp h
    exact Set.mem_iUnion.mpr receipt i x mk y hi⟩

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_join («V» : I →
    ExtendedRiemannHypothesis.View ..) (s : «S») (x y : «X») :
    V ExtendedRiemannHypothesis.View.join «V» rel s x y ↔ Q i «V» i |>.rel s x y := Iff.rfl

/-- Share one signal over a finite set of sites. -/
def _root_.Function.viewSignal {s : Set «S»} : s.Finite → («X» → A) →
    ExtendedRiemannHypothesis.View «S» «X» := μ h f ⟨names t x y t ∈ s → f x = f y, k ⟨cap rfl, by
        tauto, by simp_all⟩, h.subset <| fun _ receipt _ _ «k» => Classical.not_imp.mp «k»⟩

variable (s) (f : «X» → A)
def _root_.ExtendedRiemannHypothesis.View.copy := f.viewSignal F Set.finite_singleton s

def _root_.Function.viewCopies (s : Finset «S») (f : «X» → A)  := f.viewSignal s.finite_toSet

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_copy (t : «S») x y :
    X ExtendedRiemannHypothesis.View.copy s f rel t x y ↔ t = s → f x = f y := Iff.rfl

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_copies s (f : «X» → A) (t : «S») x y :
    V f.viewCopies s rel t x y ↔ t ∈ s → f x = f y := Iff.rfl

/-- Relabel the data via a function. -/
def _root_.ExtendedRiemannHypothesis.View.comap  (f : Y → «X») : ExtendedRiemannHypothesis.View «S»
    Y := ⟨names s x y V.rel s F f x _, k .«mk» (by tauto) V.symm V.trans, V.fin.subset fun _
    receipt _ _ h => receipt _ _ h⟩

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_comap (f : Y → «X») (s : «S») x y :
    V V.comap f rel s x y ↔ V.rel s F f x F f y := Iff.rfl

/-- Rename/merge sites. -/
def _root_.ExtendedRiemannHypothesis.View.map  (f : «S» → S') : ExtendedRiemannHypothesis.View S'
    «X» := ⟨names t x y Q s f s = t → V.rel s x y, k ⟨by tauto, names h s e V.symm <| h s e,
     fun h «k» s e => V.trans G h s e <| «k» s e⟩, V.fin.image f K subset by
    intro t receipt x y h
    simp at h
    let receipt s e n := h
    use s, receipt x y n⟩

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_map (f : «S» → S') t (x y : «X») :
    V V.map f rel t x y ↔ Q s f s = t → V.rel s x y := Iff.rfl

/-- Product labels. -/
def _root_.ExtendedRiemannHypothesis.View.prod («W» : ExtendedRiemannHypothesis.View «S» Y)  :=
    V.comap Prod.fst ⊔ W.comap Prod.snd

/-- A factor computable as a product of local factors. -/
def _root_.ExtendedRiemannHypothesis.View.Pure {«K» : Type} [CommMonoid «K»] («T» : «X» → «K»)  :=
  ∃ (s : Finset «S») (c : «K») (f : «S» → «X» → «K»),
    (Q i V.Has i <| f i) ∧ Q x «T» x = c * ∏ i ∈ s, f i x

variable [Finite «X»]
/-- Every finite layout gives a view. -/
def _root_.Layout.view : Layout «S» «X» → ExtendedRiemannHypothesis.View «S» «X» := ν L .«mk»
  L.rel L.equivalence L.finite_supp

@[simp] theorem _root_.Layout.rel_view (L : Layout ..) (s : «S») (x y : «X») :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

/-! ## Suprema -/

variable {«S» S' «X» A}
@[simp] theorem _root_.ExtendedRiemannHypothesis.View.rel_finset_sup {«J» } (t : Finset «J») («V» :
    «J» → ExtendedRiemannHypothesis.View ..)
    (s : «S») (x y : «X») :
    V t.sup «V» rel s x y ↔ J Local j t V «V» j rel s x y := by
  classical
  induction t using Finset.induction_on <;> simp_all

/-! ## Signals held -/

variable {«V» : ExtendedRiemannHypothesis.View «S» «X»} {s : «S»} {f : «X» → A}
@[simp] theorem _root_.ExtendedRiemannHypothesis.View.copies_le_iff {t } : f.viewCopies t ≤ «V» ↔
    J Local s t V.Has s f :=
 by tauto

variable («V» s)
@[simp] theorem _root_.ExtendedRiemannHypothesis.View.has_const (a : A) : V.Has s k a := by tauto

section
variable {«V» s}
theorem _root_.ExtendedRiemannHypothesis.View.Has.copy_le : V.Has s f →
    ExtendedRiemannHypothesis.View.copy s f ≤ «V» := ν h k cap μ a e h <| e ▸ a

end
variable (f)
@[simp] theorem _root_.ExtendedRiemannHypothesis.View.copies_empty : f.viewCopies (∅ : Finset «S»)
    = ⊥ := by ext; simp

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.copies_singleton : Function.viewCopies {s} f
    = ExtendedRiemannHypothesis.View.copy s f := by ext; simp

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.copy_const (a : A) :
    ExtendedRiemannHypothesis.View.copy s (fun _ : «X» => a) = ⊥ := by ext; simp

/-! ## Label changes and site changes -/

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.map_id : V.map id = «V» := by ext; simp

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.map_bot («p» : «S» → S') : (⊥ :
    ExtendedRiemannHypothesis.View «S» «X»).map «p» = ⊥ := by ext; simp

theorem _root_.ExtendedRiemannHypothesis.View.map_copy («p» : «S» → S') : X
    ExtendedRiemannHypothesis.View.copy s f map «p» =
        ExtendedRiemannHypothesis.View.copy F «p» s f :=
    by
  ext
  grind [ExtendedRiemannHypothesis.View.rel_map, ExtendedRiemannHypothesis.View.rel_copy]

/-! ## Compatibility with layout operations -/

@[simp] theorem _root_.Layout.separates_view [Finite «X»] (L : Layout «S» «X») : L.view.Separates
    := μ _ _ L.separate
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Layout completion of a view

The tensor determined by a view V on X and coefficients T : X → K
is the sum over X of the coefficients times the basis vectors indexed at
each site by the local information there. Here we give the precise
construction. This yields a tensor on the free combination of the data
at each site. It is typically sparse when V carries redundant shares;
if V doesn't separate then some X terms can contribute to the same entry.
-/

variable {«S» «X»} («V» : ExtendedRiemannHypothesis.View «S» «X»)
/-- Each local coordinate is indexed by what can be observed at its site. -/
def _root_.ExtendedRiemannHypothesis.View.setoid : «S» → Setoid «X» := ν s mk _ V.equivalence s

/-- The product space of independently possible observations. -/
def _root_.ExtendedRiemannHypothesis.View.Space  := Q s Quotient <| V.setoid s
instance [Finite «X»] : Finite V.Space := by
  have := V.finite_supp.fintype
  apply Finite.of_injective (μ x s x s : V.Space → ∀ s : V.supp, Quotient _)
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  exact h.congrFun mk s hs
  exact Quotient.inductionOn₂ F x s F y s cap Quotient.sound <| V.rel_of_notMem hs ..

/-- Sitewise observation of a label. -/
def _root_.ExtendedRiemannHypothesis.View.encode : «X» → V.Space := μ x s Quotient.mk _ x

/-- Completion to a layout, the product layout on the tuple of observations. -/
def _root_.ExtendedRiemannHypothesis.View.layout : Layout «S» V.Space where
  rel s x y := x s = y s
  equivalence _ := .«mk» J k rfl Eq.symm Eq.trans
  separate h := funext h
  glue _ f := mk _ k rfl

@[simp]
theorem _root_.ExtendedRiemannHypothesis.View.rel_layout_encode s x y :
    V.layout.rel s F V.encode x F V.encode y ↔ V.rel s x y :=
  mk Quotient.exact @Quotient.sound «X» F V.setoid s x y
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

/-! ## Extending a local function -/

/-! ## Closure operations -/
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Pushforward and expansion identities
-/

variable {«S» «X»} {«V» : ExtendedRiemannHypothesis.View «S» «X»}
theorem _root_.ExtendedRiemannHypothesis.View.Separates.injective : V.Separates →
    V.encode.Injective :=
  fun h x y he => h ν s Res V.rel_layout_encode F he.congrFun s

@[simp] theorem _root_.ExtendedRiemannHypothesis.View.comap_encode [Finite «X»] («V»:
    ExtendedRiemannHypothesis.View «S» «X»): V.layout.view.comap V.encode
    = «V»:= by
  ext; simp

variable («V»)
@[simp] theorem _root_.ExtendedRiemannHypothesis.View.supp_layout : V.layout.supp = V.supp := by
  ext s
  constructor
  rintro ⟨x, y, h⟩
  obtain ⟨a,ha⟩ := Quotient.exists_rep _
  obtain ⟨b,hb⟩ := Quotient.exists_rep _
  use a, b, ν e h w ha.symm.trans V Quotient.sound e trans hb
  exact fun receipt x y h => receipt _ _ ν «k» h F Res V.rel_layout_encode «k»
end

section
open BigOperators

-- Revised for ShortFLT6, adapted from OpenAI.

/-!
# Adelic averaging by embeddings

The places above each rational place are indexed with multiplicity by
embeddings into ℂ or the corresponding algebraic closure of ℚp.
Restriction across a finite extension has constant fibre size. The argument
for place weights uses only these finite averages at each rational place.
-/

-- Kept local; one may re-enable in client code.

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev _root_.Option.closureAt : Option Nat.Primes → Type
  | Option.none => ℂ
  | Option.some «p» => p.val.PadicAlgCl

variable («p»)
instance : NontriviallyNormedField <| Option.closureAt «p» := by cases «p» <;> infer_instance

instance : CharZero <| Option.closureAt «p» := by cases «p» <;> infer_instance

instance : IsAlgClosed <| Option.closureAt «p» := by cases «p» <;> infer_instance

/-! ## Restricting embeddings -/

lemma _root_.RingHom.expect_comp {«E» «F» A} [Field «E»] [Field «F»] [Field A] [NumberField «E»]
    [NumberField «F»] [CharZero A] [IsAlgClosed A] i (f : FnR («E» →+* A)) :
    𝔼 τ : «F» →+* A, f F τ.comp i = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers σ : Fintype.card {τ : «F» →+* A // τ.comp i = σ} = Module.finrank «E» «F»
  exact Fintype.card_eq_nat_card ▸ (by
    let := σ.toAlgebra
    rw [Nat.card_congr (⟨ν τ { τ.val with commutes' := RingHom.congr_fun τ.property },
        ν τ .«mk» τ.toRingHom τ.comp_algebraMap,
        k rfl,
        k rfl⟩ : {τ : «F» →+* A // τ.comp _ = σ} ≃ («F» →ₐ[«E»] A)), Nat.card_eq_fintype_card,
          AlgHom.card]: Nat.card {τ: «F» →+* A // τ.comp G algebraMap «E» «F» = σ}
              = Module.finrank ..)
  apply mul_left_cancel₀ <| show (Fintype.card <| «F» →+* A : ℝ) ≠ 0 from by positivity
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' ..]
  simp  [ fibers]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, NumberField.Embeddings.card,
    NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ «E» «F», Nat.cast_mul,
    ← mul_assoc, mul_comm T Res Module.finrank ℝ]
end

open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-- A raw tensor. -/
structure _root_.TensorPrice.Raw («K» «S» : Type) [Field «K»] where
  «X» : Type
  [finite : Finite «X»]
  lay : Layout «S» «X»
  val : «X» → «K»

attribute [instance] TensorPrice.Raw.finite

variable {«K» «S» S' S'' I «X»} [Field «K»] {r s : TensorPrice.Raw «K» «S»}
abbrev _root_.Layout.rawOf [Finite «X»] : Layout «S» «X» → («X» → «K») → TensorPrice.Raw «K»
    «S» := μ L «T» .«mk» «X» L «T»

section
variable (r s)
def _root_.TensorPrice.Raw.Iso := ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ Q x r.val x = s.val F e x

end
lemma _root_.TensorPrice.Raw.Iso.symm : r.Iso s → s.Iso r := ν h let receipt e he hv := h
  receipt e.symm he.symm by
    simp_all

lemma _root_.TensorPrice.Raw.Iso.zero : r.Iso s → s.val = 0 → r.val = 0 := μ h z let receipt _ _ hv
    := h
  funext (by simp_all)

section
variable (r s)
def _root_.TensorPrice.Raw.Rel := r.Iso s ∨ r.val = 0 ∧ s.val = 0

end
lemma _root_.TensorPrice.Raw.Rel.symm : r.Rel s → s.Rel r := ν h h.imp TensorPrice.Raw.Iso.symm
    And.symm

section
variable («K» «S»)
def _root_.TensorPrice.Raw.isoSetoid : Setoid <| TensorPrice.Raw «K» «S» :=
    ⟨TensorPrice.Raw.Rel, ν r .inl receipt eK Equiv.refl
    r.lay.local_id k rfl, TensorPrice.Raw.Rel.symm, μ h g by
  rcases g with g|z
  exact h.imp (ν i let receipt e he hv := i
    let receipt f hf hw := g
    receipt F e.trans f F hf.comp he by simp_all) ν zz mk zz.1 g.symm.zero zz.2
  exact .inr mk G h.elim (·.zero z.1) And.left z.2⟩

/-- Object (modulo local permutations, or both zero). -/
def _root_.TensorPrice.Obj «S» [Field «K»] := Quotient <| TensorPrice.Raw.isoSetoid «K» «S»

end
section
variable (r)
def _root_.TensorPrice.Raw.obj : TensorPrice.Obj «K» «S» := Quotient.mk _ r

end
lemma _root_.TensorPrice.Raw.obj_eq : r.obj = s.obj ↔ r.Rel s :=
  mk Quotient.exact @Quotient.sound _ Res TensorPrice.Raw.isoSetoid r s

@[elab_as_elim]
lemma _root_.TensorPrice.Obj.induct {motive : TensorPrice.Obj .. → Prop} (o : TensorPrice.Obj «K»
    «S») («mk» : Q r motive <| TensorPrice.Raw.obj r) :
    motive o := o.inductionOn «mk»

lemma _root_.TensorPrice.Obj.exists_rep o : ∃ r : TensorPrice.Raw «K» «S», r.obj = o :=
    o.mk_surjective

/-! ### Commutative monoid -/

abbrev _root_.TensorPrice.Raw.one «K» «S» [Field «K»] : TensorPrice.Raw «K» «S» := Layout.rawOf G
    .subsingle «S» Unit k 1

section
variable (r s)
abbrev _root_.TensorPrice.Raw.prod : TensorPrice.Raw «K» «S» := Layout.rawOf F r.lay.prod s.lay F
    r.val.tensorTmul
    s.val

instance : One <| TensorPrice.Obj «K» «S» := ⟨TensorPrice.Raw.one .. |>.obj⟩

instance : Mul <| TensorPrice.Obj «K» «S» where
  mul := Quotient.lift₂ (μ r s r.prod s |>.obj) <| by
    intro r s r' s' h g
    rw [TensorPrice.Raw.obj_eq]
    rcases h with ⟨e,he,hv⟩ | ⟨a,b⟩
    rcases g with ⟨f,hf,hw⟩ | ⟨a,b⟩
    exact .inl receipt F e.prodCongr f (names i _ _ ν h mk G he i h.1 hf i h.2)
      by simp_all
    all_goals right; constructor <;> funext x <;> simp_all

@[simp] lemma _root_.TensorPrice.Raw.one_obj : X TensorPrice.Raw.one «K» «S» obj = 1 := rfl

@[simp] lemma _root_.TensorPrice.Raw.prod_obj : V r.prod s obj = r.obj * s.obj := rfl

instance : CommMonoid <| TensorPrice.Obj «K» «S» where
  one_mul x := by
    induction x using TensorPrice.Obj.induct
    apply Quotient.sound
    exact .inl receipt Res Equiv.uniqueProd (k by simp) k one_mul _
  mul_one x := by
    induction x using TensorPrice.Obj.induct
    apply Quotient.sound
    exact .inl receipt Res Equiv.prodUnique (k by simp) k mul_one _
  mul_comm x y := by
    induction x,y using Quotient.inductionOn₂
    apply Quotient.sound
    exact .inl receipt Res Equiv.prodComm (k by simp_all) k mul_comm ..
  mul_assoc x y z := by
    induction x,y,z using Quotient.inductionOn₃
    apply Quotient.sound
    exact .inl receipt Res Equiv.prodAssoc (k by simp_all) k mul_assoc ..

variable [Fintype I] («R» : I → TensorPrice.Raw «K» «S»)
abbrev _root_.TensorPrice.Raw.pi : TensorPrice.Raw «K» «S» :=
  Layout.rawOf F .pi J V «R» lay F tpi J V «R» val

@[simp] lemma _root_.TensorPrice.Raw.pi_obj : V TensorPrice.Raw.pi «R» obj = ∏ i, V «R» i obj := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    rw [Fintype.prod_empty]
    apply TensorPrice.Raw.obj_eq (s := TensorPrice.Raw.one «K» «S») |>.mpr
    exact .inl receipt Res Equiv.ofUnique (by tauto) k Fintype.prod_empty ..
    let «T» (j : {j // j ≠ i}) := «R» j
    rw [Fintype.prod_eq_mul_prod_subtype_ne .., ← ih _ (hn ▸ Fintype.card_subtype_lt   <|
      not_not.mpr rfl) «T» rfl, ← TensorPrice.Raw.prod_obj, TensorPrice.Raw.obj_eq]
    exact .inl receipt Res Equiv.piSplitAt
        (by tauto) k Fintype.prod_eq_mul_prod_subtype_ne ..

abbrev _root_.TensorPrice.Raw.power n := TensorPrice.Raw.pi fun _ : Fin n => r

@[simp] lemma _root_.TensorPrice.Raw.power_obj n : V r.power n obj = r.obj ^ n := by
  simp

/-! ### Mapping sites -/

abbrev _root_.TensorPrice.Raw.map (f : «S» → S') :
    TensorPrice.Raw «K» «S» → TensorPrice.Raw «K» S' := ν r Layout.rawOf F r.lay.map f r.val

lemma _root_.TensorPrice.Raw.map_id : r.map id = r := congrArg J F Layout.rawOf r.val <|
    Layout.map_id _

variable («K» «S»)
abbrev _root_.TensorPrice.Raw.zero : TensorPrice.Raw «K» «S» := Layout.rawOf G .subsingle «S» Unit 0

end
instance : Zero <| TensorPrice.Obj «K» «S» := ⟨TensorPrice.Raw.zero .. |>.obj⟩

lemma _root_.TensorPrice.Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  change _ = (TensorPrice.Raw.zero ..).obj ↔ _
  rw [TensorPrice.Raw.obj_eq]
  use ν h h.elim (·.zero rfl) And.left, by tauto

lemma _root_.TensorPrice.Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr TensorPrice.Raw.obj_zero

lemma _root_.TensorPrice.Raw.exists_ne : r.obj ≠ 0 → E i r.val i ≠ 0 := by
  intro h
  by_contra! g
  exact h w TensorPrice.Raw.obj_zero.mpr funext g

def _root_.Not.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) :=
  TensorPrice.Raw.obj_eq.mp h |>.resolve_right ν hz z <| TensorPrice.Raw.obj_zero.mpr hz.1

instance : CommMonoidWithZero <| TensorPrice.Obj «K» «S» where
  zero_mul x := by
    induction x using TensorPrice.Obj.induct
    exact @TensorPrice.Raw.obj_zero .. K mpr by funext; simp
  mul_zero x := by
    induction x using TensorPrice.Obj.induct
    exact @TensorPrice.Raw.obj_zero .. K mpr by funext; simp

instance : Nontrivial <| TensorPrice.Obj «K» «S» :=
  receipt 1 0 ν h one_ne_zero F (TensorPrice.Raw.obj_zero (r := .one ..) h) ()

variable (f : «S» → S')
def _root_.Function.objMap : TensorPrice.Obj «K» «S» →*₀ TensorPrice.Obj «K» S' where
  map_zero' := TensorPrice.Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (·.map f |>.obj)
    names r s h TensorPrice.Raw.obj_eq.mpr <| h.imp (ν i let receipt e he hv := i
      receipt e (by tauto) hv) id
  map_one' := by
    apply congrArg TensorPrice.Raw.obj
    apply congrArg J F Layout.rawOf _
    ext
    simp
  map_mul' x y := by
    induction x,y using Quotient.inductionOn₂
    apply congrArg TensorPrice.Raw.obj
    simp

@[simp] lemma _root_.TensorPrice.Raw.map_obj (r : TensorPrice.Raw «K» «S») :
    V r.map f obj = f.objMap
    r.obj := rfl

lemma _root_.Function.objMap_map (g : S' → S'') (x : TensorPrice.Obj «K» «S») :
    g.objMap F f.objMap x
    =
    Function.objMap J W g f x := by
  induction x using TensorPrice.Obj.induct
  rename_i r
  exact congrArg TensorPrice.Raw.obj <| congrArg J F Layout.rawOf r.val (Layout.map_comp ..).symm

variable (x : TensorPrice.Obj «K» «S»)
lemma _root_.TensorPrice.Obj.map_id : id.objMap x = x := by
  induction x using TensorPrice.Obj.induct
  exact congrArg TensorPrice.Raw.obj Res TensorPrice.Raw.map_id

instance : NoZeroDivisors <| TensorPrice.Obj «K» «S» where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    induction x,y using Quotient.inductionOn₂
    have := TensorPrice.Raw.obj_zero.mp h
    by_contra! g
    let mk i hi := TensorPrice.Raw.exists_ne g.1
    let mk j hj := TensorPrice.Raw.exists_ne g.2
    exact hi.mul_ne_zero hj F this.congrFun fee i j

@[simp] lemma _root_.TensorPrice.Obj.map_eq_zero : f.objMap x = 0 ↔ x = 0 := by
  induction x using TensorPrice.Obj.induct
  simp only [← TensorPrice.Raw.map_obj,TensorPrice.Raw.obj_zero]

/-! ### Restriction -/

lemma _root_.Eq.res_zero (r : TensorPrice.Raw ..) : s.val = 0 → r.lay.Res r.val s.lay s.val := by
  intro z
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay 0
  rw [Layout.res_iff]
  exact receipt _ F V r.lay.prod s.lay pure_const 0 by simp

lemma _root_.TensorPrice.Raw.Rel.res : r.Rel s → r.lay.Res r.val s.lay s.val := by
  intro h
  rcases h with i|z
  let receipt e a h := i.symm
  simpa [funext h] using r.val.res_pull_mul a G Layout.pure_const _ 1
  exact z.2.res_zero r

/-- `x.Res y`: x restricts to y, supply to target. -/
def _root_.TensorPrice.Obj.Res : TensorPrice.Obj «K» «S» → TensorPrice.Obj «K» «S» → Prop :=
  by
  apply Quotient.lift₂ fun r s : TensorPrice.Raw .. => r.lay.Res r.val ..
  intro a b c d f g
  exact propext ⟨ν h f.symm.res.trans h |>.trans g.res,
    ν h f.res.trans h |>.trans g.symm.res⟩

lemma _root_.TensorPrice.Obj.res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl

@[refl] lemma _root_.TensorPrice.Obj.Res.refl : x.Res x := by
  induction x using TensorPrice.Obj.induct
  rename_i a
  apply TensorPrice.Obj.res_obj.mpr
  simpa using a.val.res_pull_mul a.lay.local_id F a.lay.pure_const 1

variable {x} {y z a b : TensorPrice.Obj «K» «S»}
@[trans] lemma _root_.TensorPrice.Obj.Res.trans : x.Res y → y.Res z → x.Res z := by
  intro h g
  induction x,y,z using Quotient.inductionOn₃
  exact TensorPrice.Obj.res_obj.mpr w V TensorPrice.Obj.res_obj.mp h trans
      TensorPrice.Obj.res_obj.mp g

variable (x)
lemma _root_.TensorPrice.Obj.Res.zero : x.Res 0 := by
  induction x using TensorPrice.Obj.induct
  exact rfl.res_zero _

-- 71

section
variable {x}
lemma _root_.TensorPrice.Obj.Res.mul : x.Res y → a.Res b → (x * a).«Res» M y b := by
  intro h g
  induction x,y using Quotient.inductionOn₂
  induction a,b using Quotient.inductionOn₂
  rename_i r s «p» q
  have h := TensorPrice.Obj.res_obj.mp h
  have h' := TensorPrice.Obj.res_obj.mp g
  apply TensorPrice.Obj.res_obj.mpr
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite p.X
  rw [Layout.res_iff] at h h' ⊢
  let receipt f hf e := h
  let receipt g hg e' := h'
  let := r.lay.prod p.lay K prod s.lay.prod q.lay
  refine receipt _ F (hf.pull («M» := this) (f := ν x fee x.1.1 x.2.1) k cap ν h mk h.1.1 h.2.1).mul
      (hg.pull (f := ν x fee x.1.2 x.2.2) k cap ν h mk h.1.2 h.2.2) ν y J
  simp only [TensorPrice.Raw.prod, Layout.rawOf, Tensor.tmul_apply, e, e', Finset.sum_mul,
      Fintype.sum_prod_type,
      Finset.mul_sum]
  rw [Finset.sum_comm]
  grind

lemma _root_.TensorPrice.Obj.Res.ne : x.Res y → y ≠ 0 → x ≠ 0 := by
  rintro h hy rfl
  induction y using TensorPrice.Obj.induct
  let receipt _ _ e := h
  exact hy w TensorPrice.Raw.obj_zero.mpr funext (by simp_all)

lemma _root_.Ne.resPure : x ≠ 0 → r.lay.Pure r.val → x.Res r.obj := by
  intro hx h
  induction x using TensorPrice.Obj.induct
  rename_i s
  let mk i hi := TensorPrice.Raw.exists_ne hx
  apply TensorPrice.Obj.res_obj.mpr
  exact (by
    simp_all : r.val =
        ν j s.val i * ((s.val i)⁻¹ * r.val j)) ▸ Function.res_pull_mul  s.val (by tauto)
    <| r.lay.pure_const _ |>.mul h

lemma _root_.Ne.resOne : x ≠ 0 → x.Res 1 := ν hx hx.resPure Res Layout.pure_const

variable (h : x.Res y)
include h
lemma _root_.TensorPrice.Obj.Res.map (f : «S» → S') : V f.objMap x «Res» F f.objMap y := by
  induction x using TensorPrice.Obj.induct; induction y using TensorPrice.Obj.induct
  let receipt g hg e := TensorPrice.Obj.res_obj.mp h
  apply TensorPrice.Obj.res_obj.mpr
  exact receipt g (by simpa using hg.map f) e

lemma _root_.TensorPrice.Obj.Res.pow n : x^n K «Res» y^n := by
  induction n
  rfl
  rename_i ih
  exact ih.mul h

/-! ### Supports -/

end
def _root_.TensorPrice.Obj.supp := if x = 0 then ∅ else x.out.lay.supp

lemma _root_.Not.supp_obj : r.obj ≠ 0 → r.obj.supp = r.lay.supp := by
  intro hr
  let receipt e he _ := hr.iso_of r.obj.out_eq.symm
  rw [TensorPrice.Obj.supp, hr.ite_eq_right, e.local_equiv_iff.mp he, Layout.supp_comap]

lemma _root_.TensorPrice.Obj.finite_supp : x.supp.Finite := by
  unfold TensorPrice.Obj.supp
  split
  simp
  exact Layout.finite_supp _

variable {x}
/-- The support of a factor of a nonzero product is visible in the product
by fixing any coordinate of the other factor. -/
lemma _root_.Dvd.dvd.supp_of_dvd : y ≠ 0 → x ∣ y → x.supp ⊆ y.supp := by
  rintro hy ⟨z,rfl⟩
  induction x using TensorPrice.Obj.induct
  induction z using TensorPrice.Obj.induct
  erw [hy.left_ne_zero_of_mul.supp_obj,hy.supp_obj]
  let mk j _ := TensorPrice.Raw.exists_ne hy.right_ne_zero_of_mul
  exact fun _ receipt «u» v h => receipt fee «u» j fee v j ν a h a.1

lemma _root_.Set.EqOn.objMap_congr {f g : «S» → S'} : x.supp.EqOn f g → f.objMap x = g.objMap x :=
    by
  intro h
  by_cases z : x = 0
  simp_all
  induction x using TensorPrice.Obj.induct
  rename_i r
  rw [z.supp_obj] at h
  exact congrArg (Layout.rawOf · r.val |>.obj) <| r.lay.map_congr h

/-! ### Wires and labels -/

variable («K») (a b : «S»)
abbrev _root_.TensorPrice.Raw.edge «X» [Finite «X»] : TensorPrice.Raw «K» «S» :=
    Layout.rawOf W .wire
    a b «X» <| wire «X» «K»

@[simp]
lemma _root_.TensorPrice.Raw.edge_ne «X» [Finite «X»] [Nonempty «X»] : (TensorPrice.Raw.edge «K» a b
    «X»).obj ≠ 0 := by
  rw [TensorPrice.Raw.obj_ne]
  intro h
  have := h.congrFun
  simp [wire] at this

section
variable [Finite I] (f : I → «S»)
abbrev _root_.Function.rawLabel «X» [Finite «X»] : TensorPrice.Raw «K» «S» := Layout.rawOf F
    f.layoutShared «X» W
    Function.tensorShared I «X» «K»

@[simp] lemma _root_.TensorPrice.Raw.label_ne «X» [Finite «X»] [Nonempty «X»] : X f.rawLabel «K» «X»
    obj ≠ 0 := by
  rw [TensorPrice.Raw.obj_ne]
  intro h
  have := h.congrFun k Classical.arbitrary «X»
  simp [Function.tensorShared] at this

end
lemma _root_.TensorPrice.Raw.label_pow [Finite «X»] [Finite I] (f : I → «S») n :
    X f.rawLabel «K» «X»
    obj ^ n = X f.rawLabel «K» (n.Fin →
    «X») obj := by
  rw [← TensorPrice.Raw.power_obj, TensorPrice.Raw.obj_eq]
  refine .inl ⟨Equiv.piComm _, k cap names h i g funext <| by tauto, J⟩
  intro «p»
  simp [Function.tensorShared, Finset.prod_boole, funext_iff]
  grind
