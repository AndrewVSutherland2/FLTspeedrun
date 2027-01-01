-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import FLT.Terms
noncomputable section
open Classical
section
  -- Shared facts about primes, collected from modules adapted from OpenAI.
attribute [instance] instFactPrimeValNat
variable (p : ℕ) [h : Fact p.Prime]
lemma _root_.Nat.prime_one_lt : 1 < (p : ℝ) := mod_cast h.out.one_lt
lemma _root_.NumberTheory.prime_pos : 0 < (p : ℝ) :=
  one_pos.trans p.prime_one_lt
def _root_.Nat.prime_log_pos :=
  Real.log_pos p.prime_one_lt
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K]
def _root_.Cyclic.Shape.Root (w : K) :=
  w ^ 2 = -1
def _root_.Fin.shapeRow (w z : K) : Fin 2 → K :=
  ![1 - z, w + w * z]
def _root_.Bool.weightLog (short : Bool) :=
  if short then 0 else Real.log 2 / 2
abbrev _root_.Cyclic.Qbar :=
  AlgebraicClosure ℚ
def _root_.Function.primeSum (g : FnR Nat.Primes) :=
  ∑ᶠ p, g p * Real.log p.val
def q : ℝ :=
  2
theorem hq : 1 < q :=
  one_lt_two
def _root_.Real.cyclicBudget :=
  6 * q.log - 4.65
def _root_.Function.Global («Local» : (p : Nat.Primes) → p.val.PadicAlgCl → FnP ℝ) :=
  ∀ (X Y : ℤ) A g,
    Y ≠ 0 →
      X ≠ Y →
        g.HasFiniteSupport →
          Real.log (√‖(X : ℂ)‖ + √‖(Y : ℂ)‖) ≤ A →
            (∀ p : Nat.Primes,
                Max.max ‖(X : p.val.PadicAlgCl)‖ ‖(Y : p.val.PadicAlgCl)‖ = 1 ∧
                  ∀ r : p.val.PadicAlgCl,
                    r ^ 2 = X / Y →
                      ∃ a b, «Local» p r a ∧ «Local» p (-r) b ∧ 2 * g p ≤ a + b) →
              9 ≤ A →
                Function.primeSum g ≤
                  A + Real.log 2 + Max.max 0 (Real.log 4.001 + Real.cyclicBudget)
structure _root_.Cyclic.HasPrimeSum (f : FnR Nat.Primes) x where
  fin : f.HasFiniteSupport
  eq : f.primeSum = x
lemma _root_.Nat.hasPrimeSumFactorization (n : ℕ) :
    Cyclic.HasPrimeSum (n.factorization ·) <| Real.log n := by
  constructor
  exact
    n.factorization.hasFiniteSupport.comp (by simp) |>.comp_of_injective (g :=
      fun p : Nat.Primes => p.val) Subtype.val_injective
  rw [Real.log_nat_eq_sum_factorization]
  apply
    Trans.trans
      (finsum_subtype_eq_finsum_cond (f := fun p => n.factorization p * Real.log p)
        Nat.Prime)
      (finsum_cond_eq_sum_of_cond_iff ..)
  intro _ h
  exact ⟨fun _ => Finsupp.mem_support_iff.mpr fun e => h (by simp [e]),
    Nat.prime_of_mem_primeFactors⟩
lemma _root_.Cyclic.HasPrimeSum.two :
    Cyclic.HasPrimeSum (if ·.val = 2 then 1 else 0) <| Real.log 2 := by
  simpa [Nat.prime_two.factorization, Finsupp.single_apply] using
    Nat.hasPrimeSumFactorization 2
end
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (K) [Field K]
abbrev _root_.FinPlace :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)
inductive _root_.Place
  | inf (v : InfinitePlace K)
  | fin (v : FinPlace K)
variable [NumberField K] {L K} [Field L] [NumberField L] (v : FinPlace K) (n : ℕ)
def _root_.FinPlace.resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime.infer1⟩
lemma _root_.FinPlace.resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal :=
  Int.absNorm_under_mem.infer1
lemma _root_.FinPlace.intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma _root_.FinPlace.natCast_mem : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [Int.cast_natCast.infer1.symm, v.intCast_mem, Int.natCast_dvd_natCast]
lemma _root_.FinPlace.prime_mem_iff (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  grind [FinPlace.natCast_mem, Nat.prime_dvd_prime_iff_eq]
lemma _root_.FinPlace.under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  Int.ideal_span_absNorm_eq_self.infer1.symm
abbrev _root_.FinPlace.place : Place K :=
  .fin v
def _root_.FinPlace.e :=
  v.asIdeal.ramificationIdx ℤ
def _root_.FinPlace.f :=
  v.asIdeal.inertiaDeg ℤ
def _root_.FinPlace.deg :=
  v.e * v.f
lemma _root_.FinPlace.e_pos : 0 < v.e :=
  Ideal.ramificationIdx_pos ..
lemma _root_.FinPlace.f_pos : 0 < v.f :=
  Ideal.inertiaDeg_pos ..
lemma _root_.FinPlace.deg_pos : 0 < v.deg :=
  Nat.mul_pos v.e_pos v.f_pos
def _root_.FinPlace.mathlib :=
  FinitePlace.equivHeightOneSpectrum.symm v
lemma _root_.FinPlace.absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  Ideal.absNorm_pow_inertiaDeg .. |>.symm
lemma _root_.FinPlace.isNonarchimedean' : IsNonarchimedean (v.mathlib.val · ^ (v.deg : ℝ)⁻¹) :=
    fun x y => by
  rw [Real.rpow_max.infer3.symm]
  apply Real.rpow_le_rpow.infer1 (v.mathlib.add_le ..)
  all_goals positivity
def _root_.FinPlace.abv : AbsoluteValue K ℝ
    where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y := by simp_all [Real.mul_rpow]
  nonneg' x := by positivity
  eq_zero'
    x :=
    (Real.rpow_eq_zero_iff_of_nonneg (by positivity)).trans
      ⟨by simp_all,
        (⟨v.mathlib.val.eq_zero.mpr ·, inv_ne_zero <| Nat.cast_ne_zero.mpr v.deg_pos.ne'⟩)⟩
  add_le' _ _ := v.isNonarchimedean'.add_le fun x => by positivity
lemma _root_.FinPlace.isNonarchimedean : IsNonarchimedean v.abv :=
  v.isNonarchimedean'
lemma _root_.FinPlace.abv_pow_deg x : v.abv x ^ v.deg = v.mathlib x :=
  v.deg_pos.ne'.rpow_inv_natCast_pow (by positivity)
variable (g : K →+* L) (w : FinPlace L)
def _root_.FinPlace.comap : FinPlace K :=
  letI := g.toAlgebra
  w.under _
omit [NumberField K] [NumberField L] in
@[simp]
lemma _root_.FinPlace.mem_comap_asIdeal x :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal :=
  Iff.rfl
lemma _root_.FinPlace.resPrime_comap : (w.comap g).resPrime = w.resPrime := Subtype.ext
    (w.prime_mem_iff.infer1 (w.comap g).resPrime.prop
      (by simpa using w.comap.infer1.resPrime_mem)).symm
variable (K)
abbrev _root_.Nat.PPlace :=
  { v : FinPlace K // v.resPrime.val = n }
variable {K n} (v₁ : Place K) (w₁ : InfinitePlace K) (z : FinPlace K) (f : K →+* L) (w₂ : Place L)
def _root_.Nat.PPlace.place : Nat.PPlace K n → Place K := fun v => .fin v.val
def _root_.Place.abv :=
  match v₁ with
  | .inf w => w.val
  | .fin w => w.abv
def _root_.Place.deg :=
  match v₁ with
  | .inf w => w.mult
  | .fin w => w.deg
def _root_.Place.base :=
  match v₁ with
  | .inf _ => Option.none
  | .fin w => Option.some w.resPrime
def _root_.Place.IsInf :=
  v₁.base = Option.none
def _root_.Place.weight :=
  v₁.deg / (Module.finrank ℚ K : ℝ)
lemma _root_.Place.isInf_inf : Place.inf w₁ |>.IsInf :=
  rfl
lemma _root_.Place.IsInf.not_isInf_fin : ¬(Place.fin z).IsInf :=
  Option.some_ne_none.infer1
lemma _root_.Place.weight_pos : 0 < v₁.weight :=
  div_pos
      (Nat.cast_pos.mpr <| by
        cases v₁ with
        | inf => exact InfinitePlace.mult_pos
        | fin w => exact w.deg_pos) <|
    Nat.cast_pos.mpr Module.finrank_pos
def _root_.Place.comap : Place K :=
  match w₂ with
  | .inf z => .inf <| z.comap f
  | .fin z => .fin <| z.comap f
attribute [simp] FinPlace.resPrime_comap Place.abv.eq_2 Place.deg.eq_2 Place.base.eq_1
  Place.base.eq_2
  Place.isInf_inf Place.IsInf.not_isInf_fin
@[simp]
lemma _root_.Place.base_comap : (w₂.comap f).base = w₂.base := by cases w₂ <;> simp [Place.comap]
lemma _root_.FinPlace.abv_lt_one_iff (x : 𝓞 K) : v.abv x < 1 ↔ x ∈ v.asIdeal := by
  rw [← pow_lt_one_iff_of_nonneg (by positivity) v.deg_pos.ne', v.abv_pow_deg, FinPlace.mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_lt_one_iff_mem]
end
section
open NumberField WithZero NNReal
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (x) (x₁ : 𝓞 K) {R} [CommRing R]
  [Nontrivial R] {w : AbsoluteValue R ℝ}
def _root_.FinPlace.step :=
  (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma _root_.FinPlace.one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (mod_cast v.e_pos))
def _root_.FinPlace.step_pos :=
  zero_lt_one.trans v.one_lt_step
lemma _root_.FinPlace.step_pow_e : v.step ^ v.e = v.resPrime.val :=
  v.e_pos.ne'.rpow_inv_natCast_pow (by positivity)
lemma _root_.FinPlace.step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  simp [FinPlace.deg, pow_mul, FinPlace.step_pow_e, FinPlace.absNorm_eq]
lemma _root_.FinPlace.one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ :=
  v.one_lt_step
def _root_.FinPlace.valToReal : ℤᵐ⁰ → ℝ :=
  (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero ·)
lemma _root_.FinPlace.valToReal_nonneg z : 0 ≤ v.valToReal z :=
  NNReal.coe_nonneg.infer1
lemma _root_.FinPlace.valToReal_strictMono : StrictMono v.valToReal := fun _ _ h =>
  WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
@[simp]
lemma _root_.FinPlace.valToReal_zero : v.valToReal 0 = 0 :=
  rfl
lemma _root_.FinPlace.valToReal_exp n : v.valToReal (exp n) = v.step ^ n :=
  rfl
attribute [local instance 2000] RingOfIntegers.instIsFractionRingOfIsAlgebraicRat
lemma _root_.FinPlace.abv_eq_val : v.abv x = v.valToReal (v.valuation K x) := by
  apply (v.deg_pos.ne'.pow_left_inj₀ (by positivity) v.valToReal_nonneg.infer1).mp
  rw [FinPlace.abv_pow_deg, FinPlace.mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  simp [hz, v.deg_pos.ne'.zero_pow]
  rw [← exp_log hz, FinPlace.valToReal_exp, zpow_natCast.infer2.symm, zpow_mul.infer3.symm,
    mul_comm, zpow_mul, zpow_natCast, FinPlace.step_pow_deg]
  rfl
lemma _root_.FinPlace.abv_eq_step_zpow_iff n : v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [FinPlace.abv_eq_val, FinPlace.valToReal_exp.infer2.symm,
    v.valToReal_strictMono.injective.eq_iff]
lemma _root_.FinPlace.abv_le_one_iff : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simp [FinPlace.abv_eq_val, v.valToReal_strictMono.le_iff_le.symm, FinPlace.valToReal]
def _root_.FinPlace.abv_le_one := (v.abv_le_one_iff x₁).mpr (v.valuation_le_one x₁)
lemma _root_.FinPlace.abv_eq_one_iff : v.abv x₁ = 1 ↔ x₁ ∉ v.asIdeal := by
  simp [FinPlace.abv_lt_one_iff.infer2.symm, v.abv_le_one.infer1.ge_iff_eq]
lemma _root_.FinPlace.mem_pow_iff (n : ℕ) :
    x₁ ∈ v.asIdeal ^ n ↔ v.abv x₁ ≤ v.step ^ (-(n : ℤ)) := by
  rw [FinPlace.abv_eq_val, FinPlace.valToReal_exp.infer2.symm, v.valToReal_strictMono.le_iff_le,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma _root_.FinPlace.isIntegral_iff : IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one <| .mk x h, fun h => ?_⟩
  obtain ⟨y, rfl⟩ :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v =>
      (FinPlace.abv_le_one_iff v x).mp (h v)
  exact y.property
lemma _root_.FinPlace.abv_resPrime : v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [FinPlace.abv_eq_val]
  have := v.resPrime.property.ne_zero
  rw [← map_natCast <| Algebra.algebraMap (𝓞 K) K,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by positivity), ←
    (by
      simp_all [FinPlace.e,
        Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity <| v.asIdeal.under ℤ,
        FinPlace.under_int, Ideal.map_span] :
      v.e = multiplicity ..),
    FinPlace.valToReal_exp, zpow_neg, zpow_natCast, FinPlace.step_pow_e]
lemma _root_.FinPlace.abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  simpa [FinPlace.abv_resPrime] using inv_lt_one_of_one_lt₀ <| mod_cast v.resPrime.property.one_lt
lemma _root_.FinPlace.isNontrivial : v.abv.IsNontrivial :=
  ⟨_, mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
def _root_.IsNonarchimedean.valuationOf (hw : IsNonarchimedean w) : Valuation R ℝ≥0
    where
  toFun x := ⟨w x, w.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := NNReal.coe_le_coe.mp (hw x y)
lemma _root_.IsNonarchimedean.abv_le_one_of_isIntegral (hw : IsNonarchimedean w) {x} :
    IsIntegral ℤ x → w x ≤ 1 := fun hx =>
  Valuation.integer.integers hw.valuationOf |>.isIntegral_iff_v_le_one.mp hx.tower_top
lemma _root_.FinPlace.isEquiv_iff {w} :
    v.abv.IsEquiv w ↔ ∀ x, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => v.abv_lt_one_iff.infer1.symm.trans h.lt_one_iff, fun h =>
      AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial fun x hx => ?_⟩
  let ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x (v.abv_le_one_iff x hx.le)
  apply
    lt_of_le_of_lt
      (le_mul_of_one_le_right (by positivity) (not_lt.mp (h.infer1.not.mp b.property)))
  erw [map_mul.infer3.symm, e, h.infer1.symm, FinPlace.abv_lt_one_iff.infer2.symm, ← congrArg
      v.abv e, map_mul,
    v.abv_eq_one_iff.infer1 |>.mpr b.property]
  grind
lemma _root_.FinPlace.abv_injective : Function.Injective <| FinPlace.abv (K := K) := fun a b e => by
  ext
  grind [FinPlace.abv_lt_one_iff.infer2.symm]
lemma _root_.FinPlace.abv_eq_of_equiv {w} :
    v.abv.IsEquiv w → w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ → v.abv = w := fun h hp => by
      let ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
      have : r = 1
      apply
        Real.rpow_right_inj (v.abv.pos <| mod_cast v.resPrime.property.ne_zero)
            v.abv_resPrime_lt_one.ne |>.mp
      simpa using e.congrFun.infer1.trans (hp.trans v.abv_resPrime.symm)
      simp_all
@[simp]
lemma _root_.FinPlace.abv_comap {L} [Field L] [NumberField L] f (w : FinPlace L)
    (x : K) : (w.comap f).abv x = w.abv (f x) := by
  apply
    DFunLike.congr_fun
      (by
        apply FinPlace.abv_eq_of_equiv
        rw [FinPlace.isEquiv_iff]
        exact fun _ => w.abv_lt_one_iff.infer1.symm
        simp_all [FinPlace.abv_resPrime] : _ = w.abv.comp f.injective)
lemma _root_.Place.isNontrivial (v : Place K) : v.abv.IsNontrivial := by
  cases v with
  | inf w
  | fin w => exact w.isNontrivial
lemma _root_.Place.finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range Place.inf).subset
  rintro ⟨⟩
  tauto
  tauto
lemma _root_.Place.eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in Filter.cofinite, P v) ↔ ∀ᶠ w in Filter.cofinite, P <| Place.fin w := by
  refine ⟨fun h => h.preimage (by simp), fun h => ?_⟩
  apply (Place.finite_isInf.union h.image.infer1).subset
  rintro ⟨⟩
  tauto
  tauto
lemma _root_.Not.eventually_one {x} : x ≠ 0 → ∀ᶠ v : Place K in Filter.cofinite, v.abv x = 1 :=
    fun hx => by
  rw [Place.eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in Filter.cofinite, w.mathlib x = 1 :=
    (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  refine h.mono fun w hw => (w.deg_pos.ne'.pow_left_inj₀ (by simp) zero_le_one).mp ?_
  rwa [Place.abv.eq_2, w.abv_pow_deg, one_pow]
lemma _root_.Place.eventually_log : ∀ᶠ v : Place K in Filter.cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  simp_all
  filter_upwards [hx.eventually_one]
  simp_all
lemma _root_.Place.hasFiniteSupport_log :
    Function.HasFiniteSupport fun v : Place K => Real.log <| v.abv x :=
  Place.eventually_log x
variable (K)
lemma _root_.Nat.finite_resPrime : {v : FinPlace K | v.resPrime.val = x}.Finite := by
  by_cases h : x.Prime
  apply
    (Place.eventually_iff_fin.mp
        (Not.eventually_one (x := (x : K)) <| mod_cast h.ne_zero)).subset
  rintro v rfl
  exact v.abv_resPrime_lt_one.ne
  grind
lemma _root_.Option.finite_base : {v : Place K | v.base = x}.Finite := by
  cases x
  exact Place.finite_isInf
  apply Nat.finite_resPrime .. |>.image Place.fin |>.subset
  rintro (_ | w) h
  trivial
  use w
  constructor
  exact congrArg.infer1 <| Option.some.inj h
  rfl
variable {K x}
lemma _root_.RingHom.finite_comap [Field x] [NumberField x] f (v : Place K) :
    {w : Place x | w.comap f = v}.Finite := by
  apply (v.base.finite_base x).subset
  rintro w rfl
  simp
end
section
open NumberField
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type*} [Field K] [NumberField K] (p) [Fact p.Prime] {F} [NormedField F]
  [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] (σ : K →+* F)
lemma _root_.Nat.exists_place : ∃ v : p.PPlace K, v.val.abv = NumberField.place σ := by
  let := NumberField.place σ
  have h : p.Prime := Fact.out
  have hw : IsNonarchimedean this := fun x y => by simpa
      [this] using IsUltrametricDist.norm_add_le_max.infer2
  have hp : this p = _⁻¹
  change ‖σ p‖ = _
  rw [map_natCast, ← map_natCast <| Algebra.algebraMap ℚ_[p] <| F, norm_algebraMap',
    Padic.norm_p]

  let I :=
    Ideal.comap
      ((Algebra.algebraMap (𝓞 K) K).codRestrict hw.valuationOf.valuationSubring fun x =>
        NNReal.coe_le_coe.mp (hw.abv_le_one_of_isIntegral x.property))
      (IsLocalRing.maximalIdeal hw.valuationOf.valuationSubring)
  have hj (x : 𝓞 K) : x ∈ I ↔ this x < 1 :=
    hw.valuationOf.mem_maximalIdeal_iff.trans NNReal.coe_lt_coe.symm
  have : (p : 𝓞 K) ∈ I
  apply hj.infer1.mpr
  simpa [hp] using inv_lt_one_of_one_lt₀ p.prime_one_lt
  let v : FinPlace K :=
    .mk I inferInstance <| I.ne_bot_iff.mpr ⟨_, this, Nat.cast_ne_zero.mpr h.ne_zero⟩
  have := v.prime_mem_iff p h this
  use .mk v this, v.abv_eq_of_equiv (v.isEquiv_iff.mpr hj) (by grind)
def _root_.RingHom.ofHom :=
  (p.exists_place σ).choose
@[simp]
lemma _root_.Nat.abv_ofHom x : (σ.ofHom p).val.abv x = ‖σ x‖ := by
  simp_all [RingHom.ofHom, Nat.exists_place .. |>.choose_spec]
variable (v : Nat.PPlace K p) {p}
abbrev _root_.RingHom.ofEmb (σ : K →+* p.PadicAlgCl) :=
  σ.ofHom p
instance : Nonempty (p.PPlace K) :=
  ⟨RingHom.ofEmb Classical.arbitrary.infer1⟩
lemma _root_.Nat.PPlace.card_fiber F [NormedField F] [NormedAlgebra ℚ_[p] <| F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card { σ : K →+* F // σ.ofHom p = v } = v.val.deg := by
  have := RingHom.charZero_iff (Algebra.algebraMap ℚ_[p] F).injective inferInstance
  let n := Fintype.card (ClassGroup (𝓞 K))
  obtain ⟨x, hx⟩ : ∃ x, Ideal.span _ = v.val.asIdeal ^ n
  have : Submodule.IsPrincipal <| v.val.asIdeal ^ n
  apply ClassGroup.mk0_eq_one_iff.infer1 |>.mp
  change ClassGroup.mk0 (⟨v.val.asIdeal, mem_nonZeroDivisors_of_ne_zero v.val.ne_bot⟩ ^ n) = 1
  grind [pow_card_eq_one]
  exact this.principal.imp fun _ => Eq.symm
  have : v.val.abv x = (v.val.step ^ n)⁻¹
  rw [zpow_natCast.infer2.symm, zpow_neg.infer2.symm, FinPlace.abv_eq_step_zpow_iff,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.val.intValuation_eq_exp_neg_multiplicity <|
      mt Ideal.span_singleton_eq_bot.mpr <| hx.symm ▸ v.val.ne_bot.pow_ne_zero.infer1,
    hx, multiplicity_pow_self v.val.ne_bot v.val.irreducible.not_isUnit]
  refine pow_right_strictAnti₀ (by simpa
      [this] using v.val.step_pos.pow_pos.infer1) (this ▸ inv_lt_one_of_one_lt₀
      <| one_lt_pow₀ v.val.one_lt_step Fintype.card_pos.ne') |>.injective ?_
  calc
    _ = ∏ _ : { σ : K →+* F // σ.ofHom p = v }, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      refine (Finset.prod_congr_set {σ | _} _ _ ?_ ?_).symm
      rintro σ rfl
      simp
      intro σ h
      rw [p.abv_ofHom.infer2.symm, FinPlace.abv_eq_one_iff,
          Ideal.span_singleton_le_iff_mem.infer2.symm, hx]
      exact fun hle =>
        h
          (Subtype.ext
            (IsDedekindDomain.HeightOneSpectrum.ext
              (v.val.isMaximal.eq_of_le (σ.ofHom p).val.isPrime.ne_top
                (Ideal.IsPrime.le_of_pow_le hle))))
    _ = ‖Algebra.algebraMap ℚ F <| Algebra.norm ℚ (x : K)‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod, ←
        Equiv.prod_comp (RingHom.equivRatAlgHom ..)]
      rfl
    _ = _ := by
      rw [Algebra.coe_norm_int.infer1.symm, map_intCast, norm_natAbs.infer1.symm,
        Ideal.absNorm_span_singleton.infer1.symm, hx, map_pow, Nat.cast_pow, norm_pow, this,
        inv_pow, pow_right_comm, v.val.step_pow_deg, v.val.absNorm_eq, v.property, Nat.cast_pow,
        Nat.cast_pow, norm_pow, ← map_natCast <| Algebra.algebraMap ℚ_[p] <| F,
        norm_algebraMap', Padic.norm_p, inv_pow, inv_pow]
theorem _root_.Nat.PPlace.has_embedding : ∃ σ : K →+* p.PadicAlgCl, σ.ofHom p = v :=
  nonempty_subtype.mp (Nat.card_pos_iff.mp (v.card_fiber p.PadicAlgCl ▸ v.val.deg_pos))
def _root_.Nat.PPlace.embedding :=
  v.has_embedding.choose
lemma _root_.Nat.PPlace.norm_embedding x : ‖v.embedding x‖ = v.val.abv x := by
  conv_rhs => rw [v.has_embedding.choose_spec.symm]; simp
  rfl
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] (v : FinPlace K)
def _root_.FinPlace.embedding :=
  Nat.PPlace.embedding <| .mk v rfl
lemma _root_.FinPlace.norm_embedding x : ‖v.embedding x‖ = v.abv x :=
  Nat.PPlace.norm_embedding.infer2
end
section
open Real NumberField Matrix Classical BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
@[ext]
structure _root_.Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi
instance : Inhabited Band :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩
instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := fun I J h => by
    exact (Set.Ico_eq_Ico_iff I.lt h).elim fun h1 h2 =>
      Band.ext h1 h2
instance : PartialOrder Band :=
  PartialOrder.lift.infer1 SetLike.coe_injective
variable {I : Band} {r}
theorem _root_.Band.mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi :=
  Iff.rfl
theorem _root_.Band.le_iff : I ≤ r ↔ r.lo ≤ I.lo ∧ I.hi ≤ r.hi :=
  Set.Ico_subset_Ico_iff I.lt
variable (c₁ hc I) (p : ℕ) [Fact p.Prime] {E} [Norm E] (x₁ : E) (c₂ : ℝ)
theorem _root_.Band.coe_eq : I = Set.Ico I.lo I.hi :=
  rfl
theorem _root_.Band.lo_mem : I.lo ∈ I :=
  .intro le_rfl I.lt
theorem _root_.Band.hi_pos : 0 < I.hi :=
  I.pos.trans I.lt
theorem _root_.Band.mem_pos : r ∈ I → 0 < r := fun h => I.pos.trans_le h.1
def _root_.Band.len :=
  Real.log (I.hi / I.lo)
theorem _root_.Band.len_pos : 0 < I.len :=
  Real.log_pos (I.pos.one_lt_div.mpr I.lt)
theorem _root_.Band.len_eq : I.len = I.hi.log - I.lo.log :=
  I.hi_pos.ne'.log_div I.pos.ne'
theorem _root_.Band.exp_len : I.len.exp = I.hi / I.lo :=
  Real.exp_log (I.hi_pos.div_pos I.pos)
def _root_.Band.width :=
  1 / I.lo - 1 / I.hi
theorem _root_.Band.width_pos : 0 < I.width :=
  sub_pos.mpr (I.pos.one_div_lt_one_div_of_lt I.lt)
def _root_.Band.scale : Band :=
  ⟨c₁ * I.lo, _, mul_pos hc I.pos, I.lt.mul_lt_mul_of_pos_left hc⟩
attribute [simps] Band.scale
attribute [simp] FinPlace.norm_embedding Band.exp_len
theorem _root_.Band.mem_scale : r ∈ I.scale c₁ hc ↔ r / c₁ ∈ I := by
  simp [Band.mem_iff, hc.le_div_iff₀', hc.div_lt_iff₀']
theorem _root_.Band.mul_mem_scale : c₁ * r ∈ I.scale c₁ hc ↔ r ∈ I := by grind [Band.mem_scale]
theorem _root_.Band.len_scale : (I.scale c₁ hc).len = I.len := by
  grind [Band.len, Band.scale_hi, Band.scale_lo]
theorem _root_.Band.width_scale : (I.scale c₁ hc).width = I.width / c₁ := by
  simp [Band.width, div_eq_mul_inv, sub_mul]
theorem _root_.Band.scale_one : I.scale 1 zero_lt_one = I := by ext <;> simp
structure _root_.Nat.Jet where
  D : p.PadicAlgCl → ℂ_[p]
  add x y : ‖D (x + y) - D x - D y‖ ≤ Max.max ‖x‖ ‖y‖
  mul x y : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
def _root_.Nat.VBound :=
  ‖x₁‖ ≤ p ^ (-c₂)
def _root_.Nat.VExact :=
  ‖x₁‖ = p ^ (-c₂)
variable (x₂ : p.PadicAlgCl) {p}
structure _root_.Real.JBound c d where
  val : p.VBound x₂ c
  der (j : p.Jet) : p.VBound (j.D x₂) d
structure _root_.Real.JExact c d where
  val : p.VExact x₂ c
  der (j : p.Jet) : p.VBound (j.D x₂) d
structure _root_.Spectral.Flag where
  mat : Matrix _ (Fin 2) ℤ
  det : mat.det = 1
  (w c d : ℝ)
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c
variable (F : Spectral.Flag) {R} [Ring R] (z : Fin 2 → R) {K : Type} [Field K]
  [NumberField K] (F₁ : Spectral.Flag) (v₁ : FinPlace K) (band₁ : Band)
abbrev _root_.Spectral.Flag.α :=
  F.mat 0
abbrev _root_.Spectral.Flag.β :=
  F.mat 1
def _root_.Spectral.Flag.cross :=
  F.α 0 * z 1 - F.α 1 * z 0
def _root_.Spectral.Flag.pivot :=
  z 0 * F.β 1 - z 1 * F.β 0
def _root_.Spectral.Flag.slope [Field R] (z : Fin 2 → R) :=
  F.cross z / F.pivot z
def _root_.Spectral.Flag.FitsLocal {p} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) :=
  F.pivot z ≠ 0 ∧ Real.JBound (F.slope z) (F.c / log p) (F.d / log p)
def _root_.Spectral.Flag.Fits z :=
  F₁.pivot z ≠ 0 ∧
    Real.JBound (v₁.embedding (F₁.slope z)) (F₁.c / log v₁.resPrime.val)
      (F₁.d / log v₁.resPrime.val)
def _root_.Spectral.Flag.psi :=
  ∫ u in band₁,
    Min.min F₁.w
      (Min.min (2 * F₁.c / u - F₁.w) (F₁.d / u)) ∂MeasureTheory.MeasureSpace.volume.map exp
def _root_.Spectral.Flag.fee M :=
  let : Fin 2 → ℂ := (F₁.α ·)
  log ‖M.det‖ / 4 + log ‖this ᵥ* M⁻¹ ⬝ᵥ this‖ / 2
def _root_.Spectral.Flag.Null :=
  F₁.w = 0 ∧ F₁.c = 0 ∧ F₁.d = 0
def _root_.Function.spectralStable (flag : FinPlace K → Spectral.Flag) :=
  ∃ ρ > band₁.width,
    ∀ z : _ → K,
      z ≠ 0 →
        ρ ≤
          ∑ᶠ v, v.place.weight * if (flag v).cross z = 0 then -(flag v).w / 2 else (flag v).w / 2
def _root_.Function.spectralDelta (z : Fin 2 → K) :=
  -log (Max.max (v₁.abv (z 0)) (v₁.abv (z 1)))
def _root_.Real.windowPricePsi z :=
  ((1 - Real.eulerMascheroniConstant + Real.exp (-2 * 400) - Real.log (1 - z)) -
      z * z.log / (1 - z)) /
    2
def _root_.Band.spectralTheta :=
  Real.windowPricePsi (band₁.lo / band₁.hi) - log (2 * π * exp 1) / 2
def _root_.Real.cyclicFreq : Band :=
  ⟨q⁻¹, 1, inv_pos.2 two_pos, hq.inv_lt_one_of_one_lt₀⟩
variable (K)
structure _root_.Spectral.Input where
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Spectral.Flag
  fits : ∀ v, flag v |>.Fits v (x ·)
  stable : flag.spectralStable Real.cyclicFreq
  finite : {v | ¬(flag v).Null}.Finite
  m : ℕ
  L : Matrix _ _ (𝓞 K)
  slot : Gal(K/ℚ) → m.Fin ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i)
  Ldummy : ∀ i j, L (.inr i) j = 0
variable (s : Spectral.Input K) (v : FinPlace K) {K}
abbrev _root_.Spectral.Input.Rows :=
  s.m.Fin ⊕ Fin 2
def _root_.Spectral.Input.Xi (σ : K →+* ℂ) :=
  let := s.L.map (σ ·)
  1 + thisᴴ * this
def _root_.Spectral.Input.j :=
  𝔼 σ, log ‖(s.Xi σ).det‖ / 2
def _root_.Spectral.Input.S :=
  𝔼 σ, (s.flag v).fee (s.Xi σ)
def _root_.Spectral.Input.δ :=
  Function.spectralDelta v (s.x ·)
def _root_.Spectral.Input.Bound :=
  ∑ᶠ v,
      v.place.weight *
        ((s.flag v).psi Real.cyclicFreq + 2 * Real.cyclicFreq.width * s.δ v -
          (s.flag v).w * s.S v) ≤
    Real.cyclicFreq.width * (s.j + 2 * Real.cyclicFreq.len + 4 * Real.cyclicFreq.spectralTheta)
def _root_.Spectral.SpectralInequality :=
  ∀ {K} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Spectral.Input K), s.Bound
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {p₁ : ℕ}
section
variable {p : ℕ} {a b K} [NormedField K] {x y : K} (hx₁ : p.VBound x a)
theorem _root_.Nat.VBound.zero : p.VBound (0 : K) a := by
  simp [Nat.VBound]
  positivity
theorem _root_.Nat.VExact.one : p.VExact (1 : K) 0 := by simp [Nat.VExact]
theorem _root_.Nat.VExact.bound : p.VExact x a → p.VBound x a := fun hx => hx.le_of_eq
theorem _root_.Nat.VBound.neg : p.VBound x a → p.VBound (-x) a := by simp [Nat.VBound]
theorem _root_.Nat.VExact.neg : p.VExact x a → p.VExact (-x) a := by simp [Nat.VExact]
section
variable [IsUltrametricDist K] (hy : p.VBound y a)
include hx₁ hy
theorem _root_.Nat.VBound.add : p.VBound (x + y) a :=
  IsUltrametricDist.norm_add_le_max.infer2 |>.trans (hx₁.max_le hy)
theorem _root_.Nat.VBound.sub : p.VBound (x - y) a := by
  simpa [sub_eq_add_neg] using hx₁.add hy.neg
end
variable [hp : Fact p.Prime]
theorem _root_.Nat.VBound.mono : p.VBound x a → b ≤ a → p.VBound x b := fun hx h =>
  hx.le_trans <| Real.rpow_le_rpow_left_iff Nat.prime_one_lt.infer1 |>.2 h.neg_le_neg
section
variable [IsUltrametricDist K] (hy : p.VBound y b)
include hx₁ hy
theorem _root_.Nat.VBound.add_min : p.VBound (x + y) (Min.min a b) :=
  (hx₁.mono min_le_left.infer2).add (hy.mono min_le_right.infer2)
end
variable (hx : p.VExact x a) {x₁ : p.PadicAlgCl}
def _root_.Nat.VExact.bound_iff : p.VBound x b ↔ b ≤ a := by
  rw [Nat.VBound, hx, Real.rpow_le_rpow_left_iff Nat.prime_one_lt.infer1, neg_le_neg_iff]
def _root_.Nat.VExact.unique (hx' : p.VExact x b) :=
  le_antisymm (hx'.bound_iff.mp hx.bound) <| hx.bound_iff.mp hx'.bound
def _root_.Nat.VExact.norm_lt (hy : p.VBound y b) (h : a < b) :=
  hx ▸ lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff Nat.prime_one_lt.infer1).mpr h.neg_lt_neg)
theorem _root_.Nat.VExact.add_of_lt [IsUltrametricDist K] :
    p.VExact x a → p.VBound y b → a < b → p.VExact (x + y) a := by
  exact fun hx hy h => by grind [hx.norm_lt hy h, Nat.VExact,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
def _root_.Nat.VExact.ne : x ≠ 0 := by
  rw [norm_pos_iff.symm, hx]
  exact Real.rpow_pos_of_pos NumberTheory.prime_pos.infer1 _
theorem _root_.Nat.VBound.mul : p.VBound x a → p.VBound y b → p.VBound (x * y) (a + b) := by
  intro hx hy
  simpa only [Nat.VBound, norm_mul, neg_add, Real.rpow_add NumberTheory.prime_pos.infer1] using
      mul_le_mul hx hy norm_nonneg.infer1 (by positivity)
def _root_.Nat.VExact.mul (hy : p.VExact y b) : p.VExact (x * y) (a + b) := by
  rw [Nat.VExact, norm_mul, neg_add, Real.rpow_add NumberTheory.prime_pos.infer1, hx, hy]
def _root_.Nat.VExact.inv : Nat.VExact p x⁻¹ (-a) := by
  rw [Nat.VExact, norm_inv, hx, ← Real.rpow_neg NumberTheory.prime_pos.infer1.le]
theorem _root_.Nat.VExact.cancel_left :
    p.VExact x a → p.VBound (x * y) (a + b) → p.VBound y b := @fun hx h => by
  simpa [div_eq_mul_inv.infer2.symm, hx.ne.mul_div_cancel_left₀] using h.mul hx.inv.bound
def _root_.Nat.VExact.pow (n : ℕ) : p.VExact (x ^ n) (n * a) := by
  induction n
  simpa using Nat.VExact.one
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul hx
theorem _root_.Ne.vExactExists : x ≠ 0 → ∃ a, p.VExact x a :=
    fun hx => ⟨-Real.log ‖x‖ / Real.log p, by
  grind [Nat.VExact, Real.rpow_def_of_pos NumberTheory.prime_pos.infer1,
  mul_div_cancel₀.infer1 Nat.prime_log_pos.infer1.ne', Real.exp_log <| norm_pos_iff.mpr hx]⟩
theorem _root_.Nat.VExact.of_pow : p.VExact (x ^ p₁) a → p₁ ≠ 0 → p.VExact x (a / p₁) :=
    fun hx hn => by
  let ⟨b, hb⟩ :=
    Ne.vExactExists (p := p) (x := x) fun h =>
      hx.ne <| by simp_all
  rwa [hx.unique <| hb.pow p₁, mul_div_cancel_left₀.infer1 (by positivity)]
theorem _root_.Nat.VBound.coe : p.VBound x₁ a → p.VBound (x₁ : ℂ_[p]) a := by
  simpa [Nat.VBound]
theorem _root_.Nat.VExact.coe : p.VExact x₁ a → p.VExact (x₁ : ℂ_[p]) a := by
  simpa [Nat.VExact]
theorem _root_.Ne.vExactNatCast :
    p₁ ≠ 0 → p.VExact (p₁ : p.PadicAlgCl) (multiplicity p p₁) := by
  intros
  rw [Nat.VExact, ← map_natCast <| Algebra.algebraMap ℚ_[p] _, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by positivity), Real.rpow_intCast.infer2.symm, Int.cast_neg,
    Padic.valuation_natCast, Int.cast_natCast]
theorem _root_.Nat.VExact.self : p.VExact (p : p.PadicAlgCl) 1 := by
  simpa using hp.out.ne_zero.vExactNatCast (p := p)
end
section
variable [Fact p₁.Prime] {x y : PadicAlgCl p₁} {a₁ b d e} (j₁ : p₁.Jet)
theorem _root_.Nat.VBound.congr [Norm b] {x : b} {p} :
    p.VBound x a₁ → e = x → Nat.VBound p e a₁ :=
  by grind
structure _root_.Nat.Jet.Proxy (j : p₁.Jet) (x : p₁.PadicAlgCl) dx a where
  val : p₁.VBound x a
  err : p₁.VBound (j.D x - dx) a
theorem _root_.Nat.Jet.D_zero : j₁.D 0 = 0 := by simpa using j₁.add 0 0
theorem _root_.Nat.Jet.D_one : p₁.VBound (j₁.D 1) 0 := by
  simpa [Nat.VBound, PadicComplex.coe_eq] using j₁.mul 1 1
theorem _root_.Nat.Jet.proxy : p₁.VBound x a₁ → j₁.Proxy x (j₁.D x) a₁ := fun hx => by
  use hx
  simpa using Nat.VBound.zero
section
variable {j : p₁.Jet} {dx dy} (hx : j.Proxy x dx a₁)
theorem _root_.Nat.Jet.Proxy.mono : j.Proxy x dx a₁ → b ≤ a₁ → j.Proxy x dx b := fun hx h =>
  ⟨hx.val.mono h, hx.err.mono h⟩
include hx
theorem _root_.Nat.Jet.Proxy.add : j.Proxy y dy a₁ → j.Proxy (x + y) (dx + dy) a₁ :=
    fun hy => ⟨hx.val.add hy.val, ((Nat.VBound.add ((j.add ..).trans
  (hx.val.max_le hy.val)) hx.err).add hy.err).congr (by ring)⟩
theorem _root_.Nat.Jet.Proxy.neg : j.Proxy (-x) (-dx) a₁ := by
  use hx.val.neg
  have := Trans.trans j.add.infer2 (hx.val.neg.max_le hx.val)
  simp [Nat.Jet.D_zero] at this
  exact Nat.VBound.add this hx.err |>.neg.congr <| by ring
theorem _root_.Nat.Jet.Proxy.mul (hy : j.Proxy y dy b) :
    j.Proxy (x * y) (x * dy + y * dx) (a₁ + b) := by
  use hx.val.mul hy.val
  have := j.mul x y
  rw [norm_mul.infer2.symm] at this
  have : Nat.VBound .. := this.trans <| hx.val.mul hy.val
  exact ((this.add (hx.val.coe.mul hy.err)).add (hx.err.mul hy.val.coe)).congr <| by ring
theorem _root_.Nat.Jet.Proxy.der_iff (h : b ≤ a₁) : p₁.VBound (j.D x) b ↔ p₁.VBound dx b :=
    ⟨fun hD => by simpa using hD.sub
    <| hx.err.mono h, fun hd => by simpa using hx.err.mono h |>.add hd⟩
theorem _root_.Nat.Jet.Proxy.inv : p₁.VExact x a₁ → j.Proxy x⁻¹ ((-(x : ℂ_[p₁])⁻¹ ^ 2) * dx)
    (-a₁) :=
  by
  refine fun he => ⟨he.inv.bound, ?_⟩
  have := hx.mul <| j.proxy he.inv.bound
  simp [he.ne.mul_inv_cancel₀] at this
  apply he.coe.cancel_left
  simp
  apply this.der_iff le_rfl j.D_one |>.congr
  simp [PadicComplex.coe_eq]
  grind
end
theorem _root_.Real.JExact.bound : a₁.JExact x d → Real.JBound x a₁ d := fun hx =>
  .mk hx.val.bound hx.der
section
variable (hx : Real.JBound x a₁ d)
def _root_.Real.JBound.exact : p₁.VExact x b → b.JExact x d := fun h => .mk h hx.der
def _root_.Real.JBound.mono : b ≤ a₁ → e ≤ d → b.JBound x e := fun h h' =>
  ⟨hx.val.mono h, fun j => hx.der j |>.mono h'⟩
theorem _root_.Real.JExact.mono : a₁.JExact x d → e ≤ d → a₁.JExact x e := fun hx h =>
  .mk hx.val fun j => hx.der.infer1.mono h
def _root_.Real.JBound.der_val : p₁.VBound x d := by
  let : p₁.Jet :=
    ⟨(·), by simp [PadicComplex.coe_eq], by
      intros
      simp [PadicComplex.coe_eq]
      linarith⟩
  simpa [Nat.VBound, this] using hx.der this
theorem _root_.Real.JExact.one : Real.JExact (1 : p₁.PadicAlgCl) 0 0 :=
  .mk Nat.VExact.one Nat.Jet.D_one
include hx in
theorem _root_.Real.JBound.add (hy : a₁.JBound y d) : a₁.JBound (x + y) d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  exact
    (((j.proxy hx.der_val).add (j.proxy hy.der_val)).der_iff le_rfl).mpr
      ((hx.der j).add (hy.der j))
def _root_.Real.JBound.neg : a₁.JBound (-x) d :=
  ⟨hx.val.neg, fun j => j.proxy hx.der_val |>.neg.der_iff le_rfl |>.mpr (hx.der j).neg⟩
def _root_.Real.JExact.neg (hx : a₁.JExact x d) :=
  hx.bound.neg.exact hx.val.neg
end
theorem _root_.Real.JBound.mul :
    a₁.JBound x d → b.JBound y e → Real.JBound (x * y) (a₁ + b) (Min.min (a₁ + e) (b + d)) := by
  refine fun hx hy => ⟨hx.val.mul hy.val, fun j => ?_⟩
  exact
    (((j.proxy hx.val).mul (j.proxy hy.der_val)).der_iff min_le_left.infer2).mpr
      ((hx.val.coe.mul hy.der.infer1).add_min (hy.val.coe.mul (hx.der j)))
theorem _root_.Real.JExact.inv (hx : a₁.JExact x d) : Real.JExact x⁻¹ (-a₁) (d - 2 * a₁) :=
    .mk hx.val.inv fun j => by
    rw [((j.proxy hx.val.bound).inv hx.val).der_iff
        (by linarith [hx.val.bound_iff.mp hx.bound.der_val])]
    exact hx.val.coe.inv.pow.infer1.neg.bound.mul hx.der.infer1 |>.mono <| by simp
theorem _root_.Real.JBound.mul_loss (hx : Real.JBound x a₁ (a₁ - d)) (hy : b.JBound y (b - d)) :
    Real.JBound (x * y) (a₁ + b) <| a₁ + b - d :=
  (hx.mul hy).mono le_rfl (by grind)
section
variable (hx : Real.JExact x a₁ (a₁ - d))
include hx
theorem _root_.Real.JExact.mul_loss (hy : b.JExact y (b - d)) :
    Real.JExact (x * y) (a₁ + b) <| a₁ + b - d :=
  ((hx.bound.mul hy.bound).exact (hx.val.mul hy.val)).mono (by grind)
theorem _root_.Real.JExact.pow_loss (n : ℕ) : Real.JExact (x ^ n) (n * a₁) (n * a₁ - d) := by
  induction n
  simpa using Real.JExact.one.mono <| by linarith [hx.val.bound_iff.mp hx.bound.der_val]
  rename_i ih
  grind [add_mul, ih.mul_loss]
end
theorem _root_.Real.JExact.of_sq (hx : a₁.JExact (x ^ 2) (a₁ - d)) (ht : p₁.VExact (2 :
    p₁.PadicAlgCl) b) : Real.JExact x (a₁ / 2) (a₁ / 2 - d - b) := by
  have := by simpa using hx.val.of_pow
  refine .mk this fun j => ht.coe.mul this.coe |>.cancel_left ?_
  have := (j.proxy this.bound).mul (j.proxy this.bound)
  rw [sq.infer1.symm, two_mul.infer1.symm, add_halves] at this
  grind [PadicComplex.coe_eq, map_ofNat,
    (this.der_iff (hx.val.bound_iff.mp hx.bound.der_val) (hx.der j)).mono]
end
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {m w}
theorem _root_.Real.JBound.natCast (n : ℕ) : Real.JBound (n : p.PadicAlgCl) 0 0 := by
  induction n
  simpa using .mk Nat.VBound.zero fun j => j.D_zero ▸ Nat.VBound.zero
  rename_i ih
  simpa using ih.add Real.JExact.one.bound
theorem _root_.Int.intCast (n : ℤ) : Real.JBound (n : p.PadicAlgCl) 0 0 := by
  cases n
  exact Real.JBound.natCast.infer1
  rename_i n
  simpa using (Real.JBound.natCast (n + 1)).neg
theorem _root_.Nat.VExact.two : p.VExact (2 : p.PadicAlgCl) (if p = 2 then 1 else 0) := by
  split
  subst p
  grind [Nat.VExact.self]
  rename_i h
  simpa [multiplicity_eq_zero_of_not_dvd <|
        Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two |>.not.mpr h] using
    Nat.prime_two.ne_zero.vExactNatCast (p := p)
theorem _root_.Nat.VExact.two_of (h : p.VExact (2 : p.PadicAlgCl) w) :
    w.JExact (2 : p.PadicAlgCl) (w - 1) :=
  Real.JBound.natCast.infer1.exact h |>.mono <|
    sub_nonpos.mpr (by grind [h.unique Nat.VExact.two])
theorem _root_.Real.JExact.peel_sq (hx : m.JExact (x ^ 2 - y ^ 2) (m - 1))
    (hy : Real.JExact y 0 (0 - 1)) (ht : p.VExact (2 : p.PadicAlgCl) w) (hm : w < m)
    (hm' : w ≤ m - w) :
    Real.JExact (x - y) (m - w) (m - w - 1) ∨ Real.JExact (x + y) (m - w) (m - w - 1) := by
  wlog hl : ‖x - y‖ ≤ ‖x + y‖ generalizing y
  simpa [or_comm, sub_eq_add_neg] using
    this (by simpa) hy.neg (by simpa [sub_eq_add_neg] using (not_le.mp hl).le)
  left
  rw [sq_sub_sq] at hx
  have he := by simpa using ht.two_of.mul_loss hy
  have eq : x + y = x - y + 2 * y := by ring
  have : ‖2 * y‖ ≤ ‖x + y‖
  rw [← sub_eq_iff_eq_add'.mpr eq, sub_eq_add_neg]
  apply IsUltrametricDist.norm_add_le_max.infer2.trans
  rw [norm_neg, max_eq_left hl]
  have near : p.VBound (x - y) (m - w)
  apply he.val.cancel_left
  simp
  refine LE.le.trans ?_ hx.val.bound
  rw [norm_mul, norm_mul (x + y)]
  exact mul_le_mul_of_nonneg_right this norm_nonneg.infer1
  have h₂v : p.VExact (x + y) w := le_antisymm (eq ▸ (near.mono hm').add he.val.bound) <| by rwa
      [he.val.symm]
  have := hx.val.mul h₂v.inv
  rw [div_eq_mul_inv.infer2.symm, h₂v.ne.mul_div_cancel_left₀] at this
  refine .mk this fun j => ?_
  have h := (((j.proxy near).mono hm').add (j.proxy he.val.bound)).mul (j.proxy near)
  simp [eq.symm] at h
  have := near.coe.mul <| he.der j
  simp at this
  apply (ht.coe.mul (hy.val.add_of_lt near (by positivity)).coe).cancel_left
  simp [← add_sub_assoc]
  apply h.der_iff (by simp) (hx.der j) |>.sub this |>.congr
  simp [PadicComplex.coe_eq, map_ofNat]
  ring
theorem _root_.Real.JExact.peel_sq_one :
    m.JExact (x ^ 2 - 1) (m - 1) →
      p.VExact (2 : p.PadicAlgCl) w →
        w < m →
          w ≤ m - w →
            Real.JExact (x - 1) (m - w) (m - w - 1) ∨
              Real.JExact (x + 1) (m - w) (m - w - 1) :=
  fun hx => Real.JExact.peel_sq (by simp_all) (Real.JExact.one.mono (by linarith))
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {q : ℝ}
section
variable {t}
section
def _root_.Profile.logHaar :=
  MeasureTheory.MeasureSpace.volume.map Real.exp
def _root_.Profile.exp_measurableEmbedding :=
  Real.continuous_exp.measurableEmbedding Real.exp_injective
lemma _root_.Profile.logHaar_apply s :
    Profile.logHaar s = MeasureTheory.MeasureSpace.volume (Real.exp ⁻¹' s) :=
  Profile.exp_measurableEmbedding.map_apply ..
lemma _root_.Profile.logHaar_ae_pos : ∀ᵐ r ∂Profile.logHaar, 0 < r := by
  simpa [Profile.logHaar,
    MeasureTheory.ae_map_iff Profile.exp_measurableEmbedding.measurable.aemeasurable
      measurableSet_Ioi] using Filter.Eventually.of_forall Real.exp_pos
instance : Profile.logHaar.NullSingletonClass := ⟨fun r => by
    simpa [Profile.logHaar_apply] using Set.subsingleton_singleton.preimage Real.exp_injective
        |>.countable.measure_zero _⟩
variable (ha : 0 < q) (f : FnR ℝ)
include ha
lemma _root_.LT.lt.logHaar_Icc :
    0 < t → Profile.logHaar (Set.Icc q t) = ENNReal.ofReal (t.log - q.log) := fun hb => by
      simp [Profile.logHaar_apply,
      show Real.exp ⁻¹' Set.Icc q t = Set.Icc q.log t.log by
          grind [ha.log_le_iff_le_exp, hb.le_log_iff_exp_le]]
lemma _root_.LT.lt.logHaar_mul : Profile.logHaar.MeasurePreserving (q * ·) Profile.logHaar := by
  have := MeasureTheory.measurePreserving_add_left MeasureTheory.MeasureSpace.volume q.log
  refine ⟨by fun_prop, ?_⟩
  rw [Profile.logHaar, MeasureTheory.Measure.map_map (by fun_prop) Real.continuous_exp.measurable,
    show _ ∘ Real.exp = Real.exp ∘ (q.log + ·) by grind [Real.exp_add, ha.exp_log], ←
    MeasureTheory.Measure.map_map Real.continuous_exp.measurable this.measurable, this.map_eq]
lemma _root_.LT.lt.mul_me : MeasurableEmbedding (q * ·) :=
  (continuous_const.mul continuous_id').measurableEmbedding fun _ _ => ha.ne'.mul_left_cancel₀
lemma _root_.LT.lt.logHaar_integral_mul :
    ∫ r, f (q * r) ∂Profile.logHaar = ∫ r, f r ∂Profile.logHaar :=
  ha.logHaar_mul.integral_comp ha.mul_me _
lemma _root_.LT.lt.logHaar_integrable_mul :
    Profile.logHaar.Integrable (f ∘ (q * ·)) ↔ Profile.logHaar.Integrable f :=
  ha.logHaar_mul.integrable_comp_emb ha.mul_me
lemma _root_.LT.lt.logHaar_integrableOn_Ioi_inv :
    Profile.logHaar.IntegrableOn (·⁻¹) (Set.Ioi q) := by
  simpa [Profile.logHaar, Profile.exp_measurableEmbedding.restrict_map,
    Profile.exp_measurableEmbedding.integrable_map_iff,
    show Real.exp ⁻¹' Set.Ioi q = Set.Ioi q.log by grind [ha.log_lt_iff_lt_exp],
    MeasureTheory.IntegrableOn, Function.comp_def, Real.exp_neg] using
    integrableOn_exp_neg_Ioi.infer1
lemma _root_.LT.lt.logHaar_integral_Ioi_inv : ∫ r in Set.Ioi q, r⁻¹ ∂Profile.logHaar = q⁻¹ := by
  simpa [Profile.logHaar, Profile.exp_measurableEmbedding.setIntegral_map,
    show Real.exp ⁻¹' Set.Ioi q = Set.Ioi q.log by grind [ha.log_lt_iff_lt_exp], Real.exp_neg,
    ha.exp_log] using integral_exp_neg_Ioi q.log
lemma _root_.LT.lt.logHaar_integrableOn_Ici_inv :
    Profile.logHaar.IntegrableOn (·⁻¹) (Set.Ici q) := by
  simpa [MeasureTheory.IntegrableOn, ←
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici] using
        ha.logHaar_integrableOn_Ioi_inv
end
open Topology ENNReal
structure _root_.Real.Radial a (f : ℝ → ℝ) where
  measurable : Measurable f
  le ⦃r⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] 0, f r = a
structure _root_.Function.Window a f extends Real.Radial a f where
  far : ∀ᶠ r in Filter.atTop, f r = a
structure _root_.Set.IsBand (s : Set ℝ) where
  measurable : s.MeasurableSet
  lower : ∃ a, 0 < a ∧ s ⊆ Set.Ici a
  upper : ∃ b, s ⊆ Set.Iic b
variable {f g : ℝ → ℝ} {s : Set ℝ} (hf : Real.Radial q f)
lemma _root_.Real.radialConst a : Real.Radial a a :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, by simp⟩
def _root_.Real.Radial.lower : ∃ l, 0 < l ∧ ∀ r, 0 < r → r < l → f r = q := by
  let ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ h₁ h₂ => h <| .intro h₁ h₂⟩
def _root_.Real.Radial.of_le : Measurable g → (∀ r, 0 < r → q ≤ g r) → (∀ r, 0 < r → g r ≤ f r) →
    q.Radial g :=
  fun hg hl hu => by
    constructor
    assumption
    assumption
    exact hf.bdd.elim fun M h =>
      .intro _ fun r hr => Trans.trans (hu r hr) (h r hr)
    filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    grind
lemma _root_.Function.Window.of_le :
    f.Window q → Measurable g → (∀ r, 0 < r → q ≤ g r) → (∀ r, 0 < r → g r ≤ f r) → g.Window q :=
        fun hf hg hl hu => by
      use hf.toRadial.of_le hg hl hu
      filter_upwards [hf.far, Filter.eventually_gt_atTop 0]
      grind
variable (hg : Real.Radial t g)
def _root_.Real.Radial.map₂ {φ} (hm : Measurable <| Function.uncurry φ)
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Real.Radial (φ q t) fun r => φ (f r) <| g r :=
  ⟨hm.comp <| hf.measurable.prodMk hg.measurable, fun _ hr => h (hf.le hr) <| hg.le hr,
    hf.bdd.elim fun M hM => hg.bdd.elim fun N hN => ⟨φ M N, fun r hr => h (hM r hr) (hN r hr)⟩,
    (hf.near.and hg.near).mono fun _ ⟨e1, e2⟩ => by simp [e1, e2]⟩
lemma _root_.Function.Window.map₂ (hf : f.Window q) (hg : Function.Window t g) {φ} :
    Measurable (Function.uncurry φ) →
      (∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') →
        Function.Window (φ q t) fun r => φ (f r) <| g r := fun hm h => by
          use hf.toRadial.map₂ hg.toRadial hm h
          filter_upwards [hf.far, hg.far]
          simp_all
def _root_.Real.Radial.sup₂ :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max
variable (hg : q.Radial g)
def _root_.Real.Radial.sup :=
  max_self q ▸ hf.sup₂ hg
def _root_.Real.Radial.inf₂ (hg : Real.Radial t g) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min
def _root_.Real.Radial.inf :=
  min_self q ▸ hf.inf₂ hg
lemma _root_.Function.Window.sup :
    f.Window q → Function.Window q g → Function.Window q fun r => Max.max (f r) <| g r :=
  fun hf hg => max_self q ▸ hf.map₂ hg (by fun_prop) max_le_max
def _root_.Function.Window.inf (hf : f.Window q) (hg : Function.Window q g) :=
  min_self q ▸ hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min
def _root_.Real.Radial.raise (h : q ≤ t) : t.Radial (Max.max t <| f ·) := by
  simpa [h.max_eq_left] using t.radialConst.sup₂ hf
def _root_.Real.Radial.shift t : Real.Radial (q + t) (f · + t) :=
  hf.map₂ t.radialConst (measurable_fst.add measurable_snd) add_le_add
def _root_.Real.Radial.const_mul (ht : 0 ≤ t) := hf.map₂ hf
    (measurable_const.mul measurable_fst) fun h _ => h.mul_le_mul_of_nonneg_left ht
def _root_.Real.Radial.tilt : 0 ≤ t → q.Radial fun r => Max.max q <| f r - t / r := fun ht =>
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..) fun _ hr =>
    max_le (hf.le hr) (sub_le_self.infer1 (ht.div_nonneg hr.le))
def _root_.Real.Radial.dilate (ht : 0 < t) : q.Radial (f ∘ (t * ·)) := by
  constructor
  apply hf.measurable.comp
  fun_prop
  exact fun _ hr => hf.le (ht.mul_pos hr)
  exact hf.bdd.elim fun M hM => .intro _ fun _ hr => hM.infer1 <| ht.mul_pos hr
  exact (by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          apply tendsto_nhdsWithin_of_tendsto_nhds
          simpa using (@Filter.tendsto_id ℝ (𝓝 0)).const_mul t
          filter_upwards [self_mem_nhdsWithin] with r hr using _root_.mul_pos ht hr :
          Filter.Tendsto (t * ·) (𝓝[>] 0) (𝓝[>] 0)).eventually hf.near
lemma _root_.Function.Window.dilate : f.Window q → 0 < t → Function.Window q (f ∘ (t * ·)) :=
  fun hf ht => ⟨hf.toRadial.dilate ht, Filter.tendsto_id.const_mul_atTop ht hf.far⟩
lemma _root_.LT.lt.hinge a b : 0 < t → Real.Radial a fun r => Max.max a (b - t / r) := fun ht =>
  ⟨by fun_prop, fun _ _ => le_max_left ..,
    ⟨Max.max a b, fun r hr => max_le_max le_rfl (sub_le_self _ (ht.le.div_nonneg hr.le))⟩,
    Filter.Eventually.mono
      (tendsto_inv_nhdsGT_zero.const_mul_atTop ht (Filter.eventually_ge_atTop (b - a))) fun _ hr =>
      max_eq_left <| sub_le_comm.mpr hr⟩
def _root_.Real.rise (a : ℝ) t (s : Set ℝ) r :=
  if r ∈ s then Max.max a t else a
lemma _root_.Real.radial_rise a t :
    s.MeasurableSet → (∀ᶠ r in 𝓝[>] 0, r ∉ s) → Real.Radial a (a.rise t s) := by
  refine fun hs h => .mk (measurable_const.ite hs measurable_const) ?_ ⟨Max.max a t, ?_⟩ ?_
  grind [Real.rise]
  grind [Real.rise]
  filter_upwards [h] with r hr using hr.ite_eq_right
lemma _root_.Real.rise_of_mem a t {r} : r ∈ s → Real.rise a t s r = Max.max a t := fun h =>
  ite_eq_left h
lemma _root_.Real.rise_of_notMem a t {r} : r ∉ s → Real.rise a t s r = a := fun h =>
  h.ite_eq_right
lemma _root_.MeasurableSet.integral_rise {μ : MeasureTheory.Measure ℝ} (hs : s.MeasurableSet) :
    ∫ r, q.rise t s r - q ∂μ = μ.real s * (Max.max q t - q) := by
  rw [(by grind [Real.rise, Set.indicator] : (fun r => _) = s.indicator fun _ => max q t - q),
  hs.integral_indicator, MeasureTheory.setIntegral_const, smul_eq_mul]
lemma _root_.Set.IsBand.compactRange (h : s.IsBand) : ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Set.Icc l u := by
  let ⟨l, hl, hl'⟩ := h.lower
  let ⟨u, hu⟩ := h.upper
  let ⟨v, hv⟩ := NoMaxOrder.exists_gt <| Max.max l u
  let := max_lt_iff.mp hv
  grind
lemma _root_.Set.IsBand.mass_lt_top (h : s.IsBand) : Profile.logHaar s < ∞ := by
  let ⟨l, u, ⟨hl, hlu, hsub⟩⟩ := h.compactRange
  apply lt_of_le_of_lt <| MeasureTheory.measure_mono hsub
  exact hl.logHaar_Icc (by linarith) ▸ ENNReal.ofReal_lt_top
lemma _root_.Set.IsBand.subset {s'} : s.IsBand → s' ⊆ s → s'.MeasurableSet → Set.IsBand s' :=
    fun h hs hm => by
  let := h.lower
  let := h.upper
  constructor
  assumption
  tauto
  tauto
lemma _root_.LT.lt.isBand_Icc (ha : 0 < q) b : Set.IsBand <| Set.Icc q b :=
  .mk measurableSet_Icc (by grind) <| .intro b fun _ h => h.2
section
variable (h : Set.IsBand s)
include h
lemma _root_.Set.IsBand.dilate (ht : 0 < t) : Set.IsBand <| (t * ·) ⁻¹' s := by
  refine h.lower.elim fun l ⟨hl, hls⟩ => h.upper.elim fun u hus => .mk ?_ ?_ ?_
  apply h.measurable.preimage
  fun_prop
  use l / t, by positivity, fun _ h => ht.div_le_iff₀'.mpr (hls h)
  use u / t, fun _ h => ht.le_div_iff₀'.mpr <| hus h
lemma _root_.Set.IsBand.window_rise a t : Function.Window a (a.rise t s) := by
  refine h.lower.elim fun l ⟨hl, hl'⟩ => h.upper.elim fun u hu => ?_
  use a.radial_rise t h.measurable ?_, ?_
  filter_upwards [hl.gt_mem_nhds.mem_nhdsWithin_of_mem_nhds]
  grind
  exact (Filter.eventually_gt_atTop u).mono fun r hr => Real.rise_of_notMem.infer2 (by grind)
lemma _root_.Set.IsBand.window (hm : Measurable f) (hout : ∀ r, 0 < r → r ∉ s → f r = q)
    (hlo : ∀ r ∈ s, q ≤ f r) M : (∀ r ∈ s, f r ≤ M) → f.Window q := by
  grind [h.window_rise q M |>.of_le, Real.rise]
end
lemma _root_.Function.Window.band (hf : f.Window q) : Set.IsBand {r | 0 < r ∧ f r ≠ q} := by
  let ⟨l, hl, h⟩ := hf.toRadial.lower
  let ⟨u, h'⟩ := Filter.eventually_atTop.mp hf.far
  refine
    .mk (show MeasurableSet (Set.Ioi 0 ∩ {x | f x = q}ᶜ) from
      measurableSet_Ioi.inter (measurableSet_eq_fun hf.measurable measurable_const).compl)
        ⟨l, ?_⟩ <|
      .intro u ?_
  grind
  grind
section
variable (hf₁ : q.Radial f) {μ : MeasureTheory.Measure ℝ} (hp : ∀ᵐ r ∂μ, 0 < r)
include hf₁ hp
lemma _root_.Real.Radial.integrable_of_support :
    s.MeasurableSet → μ s < ∞ → (∀ r, 0 < r → r ∉ s → f r = q) → μ.Integrable (f · - q) :=
        fun hs hμ hout => hf₁.bdd.elim fun M hM => by
        apply
          (hs.integrable_indicator_iff.mpr (MeasureTheory.integrableOn_const hμ.ne (by simp)) :
                μ.Integrable (s.indicator fun _ => M - q)).mono'
            (hf₁.measurable.sub measurable_const).aestronglyMeasurable
        exact hp.mono fun r hr => by grind [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr
            (hf₁.le hr)), Set.indicator]
def _root_.Real.Radial.integrable (hμ : ∀ l, 0 < l → μ (Set.Ici l) < ∞) :=
    hf₁.lower.elim fun l ⟨hl, h⟩ => hf₁.integrable_of_support hp
        measurableSet_Ici (hμ l hl) (by simp_all)
end
def _root_.Function.Window.logIntegrable (hf : f.Window q) :=
  hf.toRadial.integrable_of_support Profile.logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    (by simp_all)
lemma _root_.Real.Radial.logIntegrable_sub (hf : q.Radial f) (hg : q.Radial g) K
    (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) : Profile.logHaar.Integrable fun r => f r - g r := by
  let ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  apply
    (by
        simp_all [measurableSet_Ici.integrable_indicator_iff, MeasureTheory.IntegrableOn,
          div_eq_mul_inv, hl.logHaar_integrableOn_Ici_inv.const_mul] :
        MeasureTheory.Integrable ((Set.Ici l).indicator (K / ·)) Profile.logHaar) |>.mono'
      (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [Profile.logHaar_ae_pos] with r hr
  rcases lt_or_ge r l with hlo | hhi
  let ⟨hf', hg'⟩ := h <| .intro hr hlo
  simp_all
  simp_all
end
variable (I : Band) (a t c) {r}
lemma _root_.Band.isBand : Set.IsBand I :=
  I.pos.isBand_Icc.infer1.subset Set.Ico_subset_Icc_self measurableSet_Ico
lemma _root_.Band.measurableSet : MeasurableSet (I : Set ℝ) :=
  I.isBand.measurable
lemma _root_.Band.logHaar_lt_top : Profile.logHaar I < ⊤ :=
  I.isBand.mass_lt_top
lemma _root_.Band.logHaar_real : Profile.logHaar.real I = I.len := by
  rw [MeasureTheory.Measure.real, Band.coe_eq,
    MeasureTheory.measure_congr MeasureTheory.Ico_ae_eq_Icc, I.pos.logHaar_Icc (I.pos.trans I.lt),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (I.lt.le.log_le_log I.pos)), I.len_eq]
lemma _root_.Band.integrable_inv : Profile.logHaar.IntegrableOn (·⁻¹) I :=
  I.pos.logHaar_integrableOn_Ici_inv.mono_set Set.Ico_subset_Ici_self
lemma _root_.Band.integral_inv : ∫ r in I, r⁻¹ ∂Profile.logHaar = I.width := by
  rw [Band.coe_eq, MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc, ←
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc, Set.Ioi_sdiff_Ioi.symm,
    measurableSet_Ioi.setIntegral_sdiff I.pos.logHaar_integrableOn_Ioi_inv I.lt.le.Ioi_subset_Ioi,
    I.pos.logHaar_integral_Ioi_inv, LT.lt.logHaar_integral_Ioi_inv <| I.pos.trans I.lt,
    Band.width, one_div, one_div]
def _root_.Band.up (a : ℝ) t :=
  a.rise t I
def _root_.Band.lid r :=
  if r ∈ I then Max.max a (t + c / r) else a
lemma _root_.Band.up_of_mem : r ∈ I → I.up a t r = Max.max a t :=
  a.rise_of_mem t
lemma _root_.Band.up_of_notMem : r ∉ I → I.up a t r = a :=
  a.rise_of_notMem t
lemma _root_.Band.window_up : Function.Window a (I.up a t) :=
  I.isBand.window_rise ..
lemma _root_.Band.integral_up :
    ∫ r, I.up a t r - a ∂Profile.logHaar = I.len * (Max.max a t - a) := by
  rw [Band.up, I.measurableSet.integral_rise, Band.logHaar_real]
lemma _root_.Band.lid_of_mem : r ∈ I → I.lid a t c r = Max.max a (t + c / r) := fun h =>
  ite_eq_left h
lemma _root_.Band.lid_of_notMem : r ∉ I → I.lid a t c r = a := fun h => h.ite_eq_right
lemma _root_.Band.window_lid : Function.Window a <| I.lid a t c := by
  apply
    I.isBand.window.infer1 (fun _ _ => I.lid_of_notMem.infer3) _ _ fun r _ =>
      (by
        by_cases h : r ∈ I
        exact
          I.lid_of_mem.infer3 h ▸ by
            gcongr
            exact I.pos
            grind
            exact h.1
        tauto : _ ≤ max a (t + |c| / I.lo))
  exact Measurable.ite I.measurableSet (by fun_prop) measurable_const
  simp_all [I.lid_of_mem]
lemma _root_.Band.lid_zero : I.lid a t 0 = I.up a t := by
  funext
  simp [Band.lid]
  rfl
def _root_.Real.Covers q (s : Set ℝ) :=
  ∀ r, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s
lemma _root_.Band.covers : 1 < q → q * I.lo ≤ I.hi → q.Covers I := fun hq h r hr => by
  let ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (hr.div_pos I.pos) hq
  have hp := zpow_pos (zero_lt_one.trans hq) k
  use -k
  simp [div_eq_inv_mul.infer2.symm]
  rw [I.pos.le_div_iff₀] at h₁
  rw [I.pos.div_lt_iff₀, (zero_lt_one.trans hq).ne'.zpow_add_one₀, mul_assoc] at h₂
  exact ⟨(le_div_iff₀' hp).mpr h₁, ((div_lt_iff₀' hp).mpr h₂).trans_le h⟩
end
  -- Revised for ShortFLT9, adapted from OpenAI.
/-!# Absolute first moment of the standard Gaussian
Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence s : Equivalence <| rel s
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x <| f s
variable {S Y X I K : Type} (L₁ : Layout ..)
@[ext]
theorem _root_.Layout.ext {L M : Layout S X} : (∀ s x y, L.rel s x y ↔ M.rel s x y) → L = M :=
    fun h => by
  have : L.rel = M.rel := by grind
  cases L
  simp_all
@[simp, refl]
theorem _root_.Layout.refl (s : S) (x : X) : L₁.rel s x x :=
  L₁.equivalence.infer1.refl x
variable {s : S}
def _root_.Layout.symm {x y : X} (h : L₁.rel s x y) :=
  L₁.equivalence s |>.symm h
theorem _root_.Layout.trans {x y z : X} : L₁.rel s x y → L₁.rel s y z → L₁.rel s x z :=
  L₁.equivalence.infer1.trans
variable (s : S)
def _root_.Layout.atom X : Layout S X
    where
  rel t x y := t = s → x = y
  equivalence _ := ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨f s, fun _ h => h ▸ rfl⟩
def _root_.Layout.subsingle S : Layout S Unit :=
  ⟨True, fun _ => ⟨fun _ => trivial, id, fun _ _ => trivial⟩, fun _ => Subsingleton.elim ..,
    fun _ _ => ⟨(), fun _ => trivial⟩⟩
def _root_.Layout.prod (M : Layout S Y) : Layout S <| X × Y
    where
  rel s a b := L₁.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence
    s :=
    .mk (by simp) (fun h => ⟨L₁.symm h.1, M.symm h.2⟩) fun h k =>
      ⟨L₁.trans h.1 k.1, M.trans h.2 k.2⟩
  separate h := Prod.ext (L₁.separate (by simp_all)) (M.separate (by simp_all))
  glue a f := (L₁.glue a.1 fun s => (f s).1).elim fun x hx => (M.glue a.2 fun s =>
      (f s).2).elim fun y hy => .intro (x, y) fun s => ⟨hx s, hy s⟩
variable {A : TyOn I}
def _root_.Layout.pi (L : ∀ i, Layout S <| A i) : Layout S (∀ i, A i)
    where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s := ⟨fun _ i => (L i).refl _ _, fun h i => (L i).symm (h i),
    fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    choose x h using fun i => (L i).glue (a i) fun s => f s i
    exact .intro x fun s i => h i s
def _root_.Layout.comap (e : Y ≃ X) : Layout S Y
    where
  rel s a b := L₁.rel s (e a) (e b)
  equivalence s := .mk (fun x => L₁.refl.infer2) L₁.symm L₁.trans
  separate h := e.injective <| L₁.separate h
  glue a
    f := by
    obtain ⟨x⟩ := L₁.glue (e a) _
    use e.symm x
    simpa
def _root_.Layout.map (f : S → Y) : Layout Y X
    where
  rel t x y := ∀ s, f s = t → L₁.rel s x y
  equivalence t := .mk (by simp) (fun h s e => L₁.symm (h s e))
    fun h k s e => L₁.trans (h s e) (k s e)
  separate h := L₁.separate fun s => h _ s rfl
  glue x g := (L₁.glue x (g ∘ f)).imp fun _ hy _ s e => e ▸ hy s
abbrev _root_.Layout.pow n : Layout S <| Fin n → X :=
  Layout.pi fun _ => L₁
abbrev _root_.Layout.wire t X :=
  (Layout.atom s X).prod (Layout.atom t X)
abbrev _root_.Layout.triple t u X :=
  (Layout.atom s X).prod (Layout.wire t u X)
abbrev _root_.Function.layoutShared (f : I → S) X :=
  Layout.pi fun i => Layout.atom (f i) X
variable (L : Layout S X) (M : Layout S Y)
def _root_.Layout.supp :=
  {s | ∃ x y, ¬L.rel s x y}
def _root_.Layout.rel_of_notMem {s} (h : s ∉ L.supp) x y :=
  Classical.byContradiction (h ⟨x, y, ·⟩)
def _root_.Layout.At s (f : X → K) :=
  ∀ x y, L.rel s x y → f x = f y
def _root_.Layout.Local (f : X → Y) :=
  ∀ s ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
def _root_.Layout.Pure [CommMonoid K] (T : X → K) :=
  ∃ (s : _) (c : K) (f : S → X → K),
    (∀ i, L.At i <| f i) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
def _root_.Layout.Res [CommSemiring K] (T : X → K) M (U : Y → K) :=
  ∃ f, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)
theorem _root_.Layout.res_iff [Fintype X] [CommSemiring K] T U :
    L.Res T M U ↔ ∃ f : _ → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) :=
  by grind [Layout.Res, finsum_eq_sum_of_fintype]
def _root_.Function.tensorTmul [Mul K] : (X → K) → (Y → K) → X × Y → K :=
  fun T U p => T p.1 * U p.2
variable [Fintype I] {A₁ : TyOn I} [CommMonoid K] (T : ∀ i, A₁ i → K)
def _root_.tpi (x : (∀ i, A₁ i)) := ∏ i, T i (x i)
abbrev _root_.Nat.tpow (T : X → K) n : (Fin n → X) → K :=
  tpi T
theorem _root_.Tensor.tmul_apply [Mul S] T (U : Y → S) (p : X × Y) :
    Function.tensorTmul T U p = T p.1 * U p.2 :=
  rfl
theorem _root_.Tensor.tpi_apply x : tpi T x = ∏ i, T i (x i) :=
  rfl
variable (X K)
def _root_.wire [Zero K] [One K] (p : X × X) : K := if p.1 = p.2 then 1 else 0
def _root_.Function.tensorShared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
abbrev _root_.Plane :=
  EuclideanSpace ℝ <| Fin 2
def _root_.bits :=
  Real.logb 2 <| Nat.card X
def _root_.perim3 [Dist S] b c :=
  (Dist.dist s b + Dist.dist b c + Dist.dist c s) / 2
end
section
open ProbabilityTheory RealInnerProductSpace
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Finset.flatWidth (S : Finset Plane) :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) * ∫ g, S.sup' h (⟪g, ·⟫) ∂stdGaussian Plane
  else 0
/-!# Width geometry for the polygon argument
We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.
To add a new point of maximal norm, argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/
abbrev _root_.Flat.Cap.μ :=
  stdGaussian Plane
lemma _root_.Plane.integ x : Flat.Cap.μ.Integrable (⟪x, ·⟫) :=
  IsGaussian.integrable_dual Flat.Cap.μ <| InnerProductSpace.toDual.infer2 x
lemma _root_.Flat.Cap.marginal x : Flat.Cap.μ.map (⟪x, ·⟫) = gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian,
    integral_strongDual_stdGaussian] using!
    IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane) <| InnerProductSpace.toDual.infer2 x
lemma _root_.Ne.projection_ae {x} : x ≠ 0 → ∀ᵐ g ∂Flat.Cap.μ, ⟪x, g⟫ ≠ 0 := fun _ => by
  have := nullSingletonClass_gaussianReal (μ := 0) (by positivity : (‖x‖ ^ 2).toNNReal ≠ 0)
  apply
    MeasureTheory.ae_map_iff (by fun_prop)
        MeasurableSingletonClass.measurableSet_singleton.infer1.compl |>.mp
  simp [Flat.Cap.marginal, MeasureTheory.ae_iff]
variable (s : Finset Plane) (a₁ b₁)
def _root_.Plane.capSupport g :=
  if h : s.Nonempty then s.sup' h (⟪·, g⟫) else 0
lemma _root_.Flat.Cap.width_eq :
    s.flatWidth = √(2 * Real.pi) * ∫ g, g.capSupport s ∂Flat.Cap.μ := by
  by_cases s.Nonempty
  simp_all [Finset.flatWidth, Plane.capSupport, real_inner_comm]
  simp_all [Finset.flatWidth, Plane.capSupport]
lemma _root_.Finset.Nonempty.ins {s} (hs : s.Nonempty) x g :
    g.capSupport (Insert.insert x s) = Max.max ⟪x, g⟫ (Plane.capSupport s g) := by
  simp_all [Plane.capSupport]
lemma _root_.Finset.capIntegrable : Flat.Cap.μ.Integrable (Plane.capSupport s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  apply MeasureTheory.integrable_zero
  induction hs using Finset.Nonempty.cons_induction
  rename_i x
  exact x.integ
  rename_i x _ _ hs ih
  simp [funext hs.ins.infer1]
  exact x.integ.sup ih
lemma _root_.Plane.width_triangle c : Finset.flatWidth { a₁, b₁, c } = perim3 a₁ b₁ c := by
  have auxLemma (a₁ b₁ c : ℝ) :
    Max.max a₁ (Max.max b₁ c) + Max.max (-a₁) (Max.max (-b₁) (-c)) =
      (|a₁ - b₁| + |b₁ - c| + |c - a₁|) / 2
  grind
  let s : Finset Plane := { a₁, b₁, c }
  have eq g :
    g.capSupport s + Plane.capSupport s (-g) =
      (|⟪a₁ - b₁, g⟫| + |⟪b₁ - c, g⟫| + |⟪c - a₁, g⟫|) / 2
  simp [s, inner_sub_left, Plane.capSupport, auxLemma]
  have : Flat.Cap.μ.IsNegInvariant := ⟨stdGaussian_map <| LinearIsometryEquiv.neg ℝ⟩
  have heq := MeasureTheory.integral_congr_ae (μ := Flat.Cap.μ) <| .of_forall eq
  have : Flat.Cap.μ.Integrable fun g => |⟪a₁ - b₁, g⟫| + |⟪b₁ - c, g⟫| :=
    Plane.integ.infer1 |>.abs.add Plane.integ.infer1.abs
  rw [MeasureTheory.integral_add s.capIntegrable s.capIntegrable.comp_neg,
    MeasureTheory.integral_neg_eq_self, MeasureTheory.integral_div,
    this.integral_add Plane.integ.infer1.abs,
    MeasureTheory.integral_add Plane.integ.infer1.abs Plane.integ.infer1.abs] at heq
  simp only [Flat.Cap.width_eq, perim3, dist_eq_norm]
  have ap x : √(2 * Real.pi) * ∫ g, |⟪x, g⟫| ∂Flat.Cap.μ = 2 * ‖x‖
  rw [← MeasureTheory.integral_map (by fun_prop) (by fun_prop),
    (by
      rw [Flat.Cap.marginal, gaussianReal_map_const_mul, MulZeroClass.mul_zero, mul_one]
      congr
      ext
      apply Real.coe_toNNReal
      positivity : Flat.Cap.μ.map _ = (gaussianReal ..).map _),
    MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  simp [MeasureTheory.integral_const_mul, -Real.sqrt_mul]
  rw [mul_left_comm, mul_comm.infer1]
  congr
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    MeasureTheory.integral_const_mul.infer2.symm]
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
  norm_num at this
  have ha := integral_comp_abs (f := fun x => x * Real.exp (-(1 / 2 * x ^ 2)))
  rw [this] at ha
  simpa only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul, sub_zero, mul_assoc,
    mul_inv_cancel_left₀ (by positivity : √(2 * Real.pi) ≠ 0), sq_abs, div_mul_eq_mul_div,
    one_mul, neg_div, mul_comm Real.exp.infer1] using ha
  grind
lemma _root_.Plane.width_pair : Finset.flatWidth { a₁, b₁ } = Dist.dist a₁ b₁ := by
  simpa [perim3, dist_comm] using a₁.width_triangle b₁ b₁
structure _root_.Finset.Frame where
  (h y : FnR Plane)
  repr g : ∃ r q k, ∀ v, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx t : h (x t) = t
  yx t : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above v : v ∈ s → 0 ≤ y v
  nearest v : v ∈ s → y v = 0 → h v ≤ start
def _root_.Plane.orth : Plane → Plane := fun z => !₂[-z 1, z 0]
variable (k : Finset.Frame s) {s}
def _root_.Finset.Frame.slope b t :=
  (k.h b - t) / k.y b
def _root_.Finset.Frame.win b :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma _root_.Finset.Frame.closed_win b : IsClosed <| k.win b := by
  simp [Finset.Frame.win, Set.ofPred_forall]
  refine isClosed_iInter fun c => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  by_cases h : 0 < k.y b
  simp [h, Finset.Frame.slope]
  apply isClosed_le <;> fun_prop
  grind
lemma _root_.Finset.Frame.cover t : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (0 < k.y ·)).Nonempty
  obtain ⟨b, hb, hw⟩ := h.exists_max_image _ fun b => k.slope ..
  let ⟨hs, hp⟩ := Finset.mem_filter.mp hb
  use b, hs, fun c hc hg => .intro hp <| hw.infer1 <| Finset.mem_filter.mpr <| .intro hc hg
  exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr <| .intro hc hg⟩).elim⟩
structure _root_.Finset.Step (s t : Finset Plane) a b c where
  left : a ∈ s
  right : b ∈ s
  ne : t.Nonempty
  sub : t ⊆ Insert.insert c s
  exact_gain : t.flatWidth - s.flatWidth = perim3 a b c - Dist.dist a b
def _root_.Finset.Frame.stage t :=
  Insert.insert (k.x t) s
end
section
attribute [local instance 1] Fintype.ofFinite
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {S S' X X₁} {A : TyOn X} (L : Layout S X₁) (M : Layout S X)
  {N : Layout S S'} (D : ∀ i, Layout S <| A i) (f₁ : S → S') (s₁ : S)
attribute [simp] Band.mul_mem_scale Band.len_scale Band.width_scale Band.scale_one
  Tensor.tmul_apply Tensor.tpi_apply
attribute [simps] Layout.atom Layout.prod Layout.pi Layout.comap Layout.map
theorem _root_.Layout.supp_atom X : (Layout.atom s₁ X).supp ⊆ { s₁ } := by
  rintro t ⟨⟩
  simp_all
theorem _root_.Layout.supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := fun s ⟨x, y, h⟩ => by
  by_cases h1 : L.rel s x.1 y.1
  exact Or.inr ⟨x.2, y.2, by simp_all⟩
  exact Or.inl ⟨x.1, y.1, h1⟩
theorem _root_.Layout.supp_pi : (Layout.pi D).supp ⊆ ⋃ i, (D i).supp := fun s ⟨x, y, h⟩ => by
  simp at h
  exact Set.mem_iUnion.mpr (h.elim fun w hw => ⟨w, x w, y w, hw⟩)
theorem _root_.Layout.supp_pow n : (L.pow n).supp ⊆ L.supp :=
  Trans.trans Layout.supp_pi.infer1 (Set.iUnion_subset (by simp))
theorem _root_.Layout.supp_comap (e : X ≃ X₁) : (L.comap e).supp = L.supp := by
  ext
  use fun ⟨x, y, h⟩ => ⟨_, _, h⟩, fun ⟨x, y, h⟩ =>
    ⟨e.symm x, e.symm y, by simpa⟩
theorem _root_.Layout.supp_map : (L.map f₁).supp = f₁ '' L.supp := by
  simp_rw [Layout.supp, Layout.map]
  grind
theorem _root_.Layout.finite_supp [Finite X₁] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _)
    (by
      rintro s ⟨x, y, h⟩ t - e
      by_contra
      let ⟨z, hz⟩ := L.glue x (if · = s then x else y)
      exact h (L.trans (L.symm (by simpa using hz s)) (by rw [e]; grind)) :
      Set.InjOn L.rel L.supp)
theorem _root_.Layout.map_id : L.map id = L := by
  ext
  simp
theorem _root_.Layout.map_comp (g : S' → X) : L.map (g ∘ f₁) = (L.map f₁).map g := by
  ext
  exact ⟨by simp_all, fun h s hs => h _ hs s rfl⟩
theorem _root_.Layout.map_atom X (f : S → S') :
    (Layout.atom s₁ X).map f = Layout.atom (f s₁) X := by
  ext
  exact ⟨fun h e => h s₁ e rfl, fun h u e e' => by simp_all⟩
theorem _root_.Layout.map_prod : (L.prod M).map f₁ = (L.map f₁).prod (M.map f₁) := by
  ext
  use by simp_all, by simp_all
theorem _root_.Layout.map_pi : (Layout.pi D).map f₁ = Layout.pi fun i => D i |>.map f₁ := by
  ext
  tauto
theorem _root_.Layout.map_comap (e : X ≃ X₁) : (L.comap e).map f₁ = (L.map f₁).comap e :=
  rfl
variable {f₁}
theorem _root_.Layout.map_congr {g} : L.supp.EqOn f₁ g → L.map f₁ = L.map g := fun _ => by
  ext
  exact forall_congr' fun t => by
    by_cases ht : t ∈ L.supp
    grind
    simp [L.rel_of_notMem ht]
theorem _root_.Layout.local_id : L.Local L id :=
  fun _ _ _ h => h
theorem _root_.Layout.local_const y : L.Local M fun _ => y :=
  fun s _ _ _ => M.refl s y
theorem _root_.Layout.local_fst : L.prod M |>.Local L Prod.fst := fun _ => by simp_all
theorem _root_.Layout.local_snd : L.prod M |>.Local M Prod.snd := fun _ => by simp
theorem _root_.Layout.at_atom (f : X₁ → X) : Layout.atom s₁ X₁ |>.At s₁ f :=
  fun _ _ h => congrArg f (h rfl)
section
variable {g f L M D}
theorem _root_.Layout.At.local_atom : L.At g f → L.Local (Layout.atom g X) f := fun h =>
  (by   refine ⟨by tauto, ?_⟩
        rintro h _ _ _ e rfl
        tauto : _ ↔ _).mpr h
theorem _root_.Layout.Local.comp :
    M.Local N g → L.Local M f → L.Local N fun xc => g (f xc) :=
  fun hg hf s _ _ h => hg s (hf s h)
theorem _root_.Layout.Local.prod :
    L.Local M g → L.Local N f → L.Local (M.prod N) fun x => (g x, f x) :=
  fun hg hf s _ _ h => ⟨hg s h, hf s h⟩
theorem _root_.Layout.local_pi :
    (∀ i, L.Local (D i) fun xc => g xc i) → L.Local (Layout.pi D) g :=
  fun hg s _ _ h i => hg i s h
theorem _root_.Layout.Local.rel_iff (h : L.Local M g) (hf : g.Injective) s x y :
    M.rel s (g x) (g y) ↔ L.rel s x y := by
  refine ⟨fun e => ?_, fun e => h s e⟩
  let ⟨z, hz⟩ := L.glue x (if · = s then x else y)
  have : g z = _
  apply M.separate
  intro t
  by_cases t = s
  subst t
  exact M.trans (h.infer1 (by grind)) e
  apply h
  grind
  grind [L.symm]
theorem _root_.Layout.Local.symm {e : X₁ ≃ X} : L.Local M e → M.Local L e.symm :=
    fun h _ => by simpa [← h.rel_iff e.injective]
theorem _root_.Equiv.eq_comap_of_local (e : X₁ ≃ X) : L.Local M e → L = M.comap e := fun h => by
  ext
  exact h.rel_iff e.injective .. |>.symm
end
def _root_.Layout.setoid : S → Setoid X₁ := fun s => .mk _ <| L.equivalence s
abbrev _root_.Layout.Leg :=
  Quotient <| L.setoid s₁
def _root_.Layout.coord : X₁ → L.Leg s₁ := fun x => Quotient.mk.infer1 x
theorem _root_.Layout.coord_eq_iff x y : L.coord s₁ x = L.coord s₁ y ↔ L.rel s₁ x y :=
  .intro Quotient.exact <| @Quotient.sound _ L.setoid.infer1 x y
theorem _root_.Layout.at_coord : L.At s₁ <| L.coord s₁ := fun x y =>
  L.coord_eq_iff .. |>.mpr
instance [Nonempty X₁] : Nonempty <| L.Leg s₁ :=
  ⟨L.coord s₁ <| Classical.arbitrary X₁⟩
variable [Nonempty X₁]
def _root_.Layout.legEquiv := by
  apply Equiv.ofBijective
  constructor
  exact fun x y e => L.separate fun s => (L.coord_eq_iff ..) (e.congrFun s)
  refine fun f => (L.glue Classical.arbitrary.infer1 fun s => (f s).out).elim fun x hx => ?_
  exact .intro x <| funext fun s => (L.coord_eq_iff.infer3.mpr (hx s)).trans (f s).out_eq
theorem _root_.Layout.legEquiv_apply x s : L.legEquiv x s = L.coord s x :=
  rfl
attribute [simp] Layout.supp_comap Layout.supp_map Layout.map_id Layout.map_atom Layout.map_prod
  Layout.map_pi Layout.map_comap Layout.coord_eq_iff Layout.legEquiv_apply
def _root_.Layout.legEquivOn B : L.supp ⊆ B → X₁ ≃ ∀ s : B, L.Leg s := fun hB =>
  Equiv.ofBijective (fun x s => L.coord ..) <|
    by
    constructor
    exact @fun x y e =>
      L.separate fun s => by_contra fun h => (h ((L.coord_eq_iff ..)
        (e.congrFun ⟨s, hB ⟨x, y, h⟩⟩)))
    intro f
    let g s := if hs : _ then f ⟨s, hs⟩ else Classical.arbitrary.infer1
    let ⟨x, e⟩ := L.legEquiv.surjective g
    use x, funext fun s => by simpa [g] using e.congrFun s.val
variable {Z K} {L₁ : Layout S X} {N₁ : Layout S Z} {T T' : X → K} {f V}
section
variable [CommMonoid K] {s}
theorem _root_.Layout.pure_const (L : Layout S X) (c : K) : L.Pure fun _ => c :=
    ⟨∅, c, 1, fun _ _ _ _ => rfl, by simp⟩
theorem _root_.Layout.At.pure : L₁.At s T → L₁.Pure T := fun _ => .intro { s }
    <| .intro 1 ⟨fun i x => if i
    = s then T x else 1, by grind [Layout.At]⟩
theorem _root_.Layout.Pure.mul (h : L₁.Pure T) (k : L₁.Pure T') : L₁.Pure fun x => T x * T' x := by
  let ⟨s, c, ⟨f, hf, he⟩⟩ := h
  let ⟨t, d, ⟨g, hg, he'⟩⟩ := k
  use s ∪ t, c * d, fun i x => (if i ∈ s then f i x else 1) * if i ∈ t then g i x else 1
  refine ⟨by grind [Layout.At], fun _ => ?_⟩
  dsimp
  rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib]
  simp
theorem _root_.Layout.pure_prod {T : f → X → K} (h : ∀ i ∈ s, L₁.Pure <| T i) :
    L₁.Pure (∏ i ∈ s, T i ·) := by
  induction s using Finset.induction_on
  exact L₁.pure_const 1
  rename_i i _ his ih
  simpa [his.prod_insert] using (h i (by simp)).mul (by grind)
theorem _root_.Layout.Pure.pull : L₁.Pure T → N.Local L₁ f → N.Pure fun xc => T (f xc) :=
    fun ⟨s, c, g, hg, e⟩ hf => ⟨s, c, fun i y => g i (f y), fun i _ _ h => hg i _ _
    (hf i h), fun y => e (f y)⟩
variable (h : L₁.Pure T)
section
include h
theorem _root_.Layout.Pure.tmul : N.Pure f → (L₁.prod N).Pure (T.tensorTmul f) := fun k =>
  (h.pull L₁.local_fst.infer1).mul (k.pull (L₁.local_snd N))
theorem _root_.Layout.Pure.map (f : S → S') : L₁.map f |>.Pure T := by
  let ⟨s, c, ⟨g, hg, e⟩⟩ := h
  exact
    funext e ▸ Layout.pure_const.infer2.mul <| Layout.pure_prod fun i _ =>
      Layout.At.pure fun _ _ h => hg i _ _ (h i rfl)
end
theorem _root_.Layout.Pure.hom [CommMonoid S'] [FunLike f ..] [MonoidHomClass f K S']
    (h : L₁.Pure T) (L : f) : L₁.Pure fun xc => L (T xc) := by
  let ⟨s, c, ⟨g, hg, e⟩⟩ := h
  use s, L c, fun i x => L (g i x), fun i _ _ h => congrArg L (hg i _ _ h)
  simp_all
variable (s : Finset S)
include h
theorem _root_.Layout.Pure.factor :
    L₁.supp ⊆ s →
      ∃ (c : K) (f : S → _), (∀ i, L₁.At i <| f i) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  intro
  let ⟨t, c, ⟨f, hf, e⟩⟩ := h
  let ⟨d, hd⟩ :=
    Function.isConst_iff_exists_forall_eq.mp
      (fun x y => rfl.prod_congr fun i hi => hf.infer3 <| L₁.rel_of_notMem (by grind) .. :
        Function.IsConst fun x => ∏ i ∈ t \ (s ∩ t), f i x)
  use c * d, fun i x => if i ∈ t then f i x else 1, ?_
  exact fun _ => by rw [e, hd.infer1.symm, Finset.prod_ite_mem, mul_assoc, Finset.prod_sdiff
      Finset.inter_subset_right]
  tauto
theorem _root_.Layout.Pure.factor_nonempty (hne : s.Nonempty) (hs : L₁.supp ⊆ s) : ∃ f : S → _,
    (∀ i, L₁.At i <| f i) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  let ⟨c, f, hf, e⟩ := h.factor s hs
  let ⟨a, ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ⟨by tauto, ?_⟩⟩
  simp only [Finset.prod_mul_distrib]
  simp_all
end
theorem _root_.Layout.Local.layoutPure_eq [CommMonoidWithZero K] [Finite S'] [DecidableEq S'] (hf :
    L₁.Local N f) (hg : L₁.Local N V) : L₁.Pure fun x => if f x = V x then (1 : K) else 0 := by
  classical
  use N.finite_supp.toFinset, 1, fun i x =>
    if N.coord i (f x) = N.coord i (V x) then 1 else 0, ?_, ?_
  intro i x y e
  dsimp
  rw [N.at_coord.infer3 (hf i e), N.at_coord i _ _ (hg i e)]
  intro
  simp [Finset.prod_boole]
  apply if_congr.infer1 rfl rfl
  exact ⟨by simp_all, fun h => N.separate fun i => by_contra fun hn => hn <| h i ⟨_, _, hn⟩⟩
variable [CommSemiring K]
section
variable [Fintype S']
theorem _root_.Layout.Pure.contract {T : X × S' → K} :
    (L₁.prod N).Pure T → L₁.Pure fun x => ∑ y, T (x, y) := fun h => by
      rcases isEmpty_or_nonempty S'
      simpa using L₁.pure_const 0
      let ⟨s, c, ⟨f, hf, e⟩⟩ := h
      let r := s ∪ N.finite_supp.toFinset
      let g i z := if i ∈ s then f i z else 1
      have : ∀ i, (L₁.prod N).At i (g i) := fun i a => by grind [hf i a]
      use r, c, fun i x => ∑ z : N.Leg i, g i (x, z.out)
      refine ⟨fun i x x' he => rfl.sum_congr fun z _ => this i _ _ ⟨he, by simp⟩, ?_⟩
      intro x
      simp [e, Finset.mul_sum.infer3.symm]
      congr
      rw [r.prod_coe_sort.infer1.symm, Fintype.prod_sum]
      apply
        Fintype.sum_equiv <|
          N.legEquivOn r fun i hi => by
            apply Finset.mem_union_right
            simpa
      intro y
      trans ∏ i ∈ r, g i (x, y)
      simp [g, r]
      rw [r.prod_coe_sort.infer1.symm]
      congr with i
      exact this i _ _ ⟨by simp, N.coord_eq_iff.infer3 Quotient.out_eq.infer1.symm⟩
def _root_.Layout.Pure.chain {a : X × S' → K} {b : S' × Z → K} (hf : (L₁.prod N).Pure a)
    (hg : (N.prod N₁).Pure b) :=
  let h := (L₁.prod N₁).local_fst N
  let g := (L₁.prod N₁).local_snd N
  ((hf.pull (((L₁.local_fst N₁).comp h).prod g)).mul
      (hg.pull (g.prod ((L₁.local_snd N₁).comp h)))).contract
end
section
variable [Finite X]
theorem _root_.Layout.Res.trans [Finite S'] :
    L₁.Res T N f → N.Res f N₁ V → L₁.Res T N₁ V := @fun h k => by
  rw [Layout.res_iff] at h k ⊢
  let ⟨Y, hf, e⟩ := h
  refine k.elim fun g ⟨hg, e'⟩ =>
    ⟨_, hf.chain hg, fun z => ?_⟩
  simp [e', e, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  apply Finset.sum_comm
theorem _root_.Function.res_pull_mul T {f} {g : S' → K} (hf : N.Local L₁ f) (hg : N.Pure g) :
    L₁.Res T N fun y => T (f y) * g y := by
  rw [Layout.res_iff]
  refine
    ⟨_,
      (hg.pull (L₁.local_snd N)).mul
        (Layout.Local.layoutPure_eq (L₁.local_fst N) (hf.comp (L₁.local_snd N))),
      ?_⟩
  simp
end
theorem _root_.Layout.sum_shared_mul [Nonempty S] [Fintype X] [Fintype <| S → X]
    (g : _ → K) : ∑ x, x.tensorShared S X K * g x = ∑ a, g fun _ => a := by
  simp [Function.tensorShared, Finset.sum_filter.infer3.symm]
  refine
    Finset.sum_bij' (fun x _ => x <| Classical.arbitrary S) (fun a _ _ => a) (by norm_num)
      (by simp) ?_ (by solve_by_elim) ?_
  grind
  exact fun x hx => congrArg.infer1 (by grind)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
def _root_.Real.logBot : ℝ → WithBot ℝ := fun x => if x = 0 then ⊥ else x.log
def _root_.WithBot.expBot : WithBot ℝ → ℝ :=
  WithBot.recBotCoe 0 Real.exp
def _root_.Real.scaleBot a (x : WithBot ℝ) :=
  x.map (a * ·)
def _root_.Real.soft {I} [Fintype I] w (c : I → _) :=
  if w = 0 then Finset.univ.sup c
  else Real.scaleBot w (Real.logBot (∑ i, WithBot.expBot (Real.scaleBot w⁻¹ (c i))))
def _root_.Finset.IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout ..) (T : I → X → K) :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
structure _root_.AbsoluteValue.FlexPrice S {K} [Field K] (v : AbsoluteValue K ℝ) where
  val {X} [Finite X] L : (X → K) → WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y) T U :
    val (L.prod M) (T.tensorTmul U) = val L T + val M U
  val_smul {X} [Finite X] (L : Layout S X) c T :
    val L (c • T) = Real.logBot (v c) + val L T
  mono_kernel {X Y} [Fintype X] [Finite Y] {L M T U} {f : X × Y → K}
    : L.prod M |>.Pure f → (∀ i, v (f i) ≤ 1) → (∀ y, U y = ∑ x, T x * f (x, y)) → val M U ≤ val L T
structure _root_.Function.Price {S K} [Field K] (W : Finset S → ℝ)
    (v : AbsoluteValue K ℝ) extends v.FlexPrice S where
  width_nonneg s : s.Nonempty → 0 ≤ W s
  width_singleton a : W { a } = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout ..}
    {T : I → X → K} :
    s.Nonempty →
      L.supp ⊆ s →
        s.IsBlock L T → val L (∑ i, T i) = Real.soft (W s) fun i => val L <| T i
def _root_.AbsoluteValue.FlexPrice.real {S K X} [Field K] {v : AbsoluteValue K ℝ}
    (P : v.FlexPrice S) [Finite X] (L : Layout S X) T :=
  P.val L T |>.unbotD 0
abbrev _root_.AbsoluteValue.PlanePrice {K} [Field K] (v : AbsoluteValue K ℝ) :=
  Finset.flatWidth.Price v
def _root_.ExtendedRiemannHypothesis.trivAV (K : Type) [Field K] : AbsoluteValue K ℝ :=
  .trivial
structure _root_.ExtendedRiemannHypothesis.ColdPrice K [Field K] extends
    Finset.flatWidth.Price (ExtendedRiemannHypothesis.trivAV K) where
  hom {X} [Finite X] (L : Layout Plane X) T {a} :
    0 < a → val (L.map (a • ·)) T = Real.scaleBot a (val L T)
variable {S K X Y x} [Field K] {v : AbsoluteValue K ℝ} (P : v.FlexPrice S)
lemma _root_.Not.trivAV_eq_one : x ≠ 0 → ExtendedRiemannHypothesis.trivAV K x = 1 := fun hx =>
  hx.ite_eq_right
lemma _root_.ExtendedRiemannHypothesis.trivAV_le_one x :
    ExtendedRiemannHypothesis.trivAV K x ≤ 1 := by
  change (if x = 0 then _ else 1) ≤ 1
  grind
lemma _root_.ExtendedRiemannHypothesis.trivAV_ultra K [Field K] :
    IsNonarchimedean <| ExtendedRiemannHypothesis.trivAV K := fun x y => by
      by_cases hx : x = 0
      simp_all
      exact
        Trans.trans ExtendedRiemannHypothesis.trivAV_le_one.infer1
          (hx.trivAV_eq_one.symm.le.trans (by simp))
section
variable [Finite X]
section
variable [Finite Y] (L : Layout S X)
@[simp]
lemma _root_.AbsoluteValue.FlexPrice.val_zero : P.val L 0 = ⊥ :=
  P.val_eq_bot.mpr rfl
@[simp]
lemma _root_.AbsoluteValue.FlexPrice.real_zero : P.real L 0 = 0 := by
  simp [AbsoluteValue.FlexPrice.real]
lemma _root_.AbsoluteValue.FlexPrice.val_eq_real {T} :
    T ≠ 0 → P.val L T = P.real L T := fun hT =>
  WithBot.unbotD_eq_iff.mp rfl |>.resolve_right fun h => hT <| P.val_eq_bot.mp h.1
lemma _root_.AbsoluteValue.FlexPrice.val_le_real T : P.val L T ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  simp
  grind [P.val_eq_real]
variable {M T U L} {f : Y → X}
lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull_mul {g} :
    M.Local L f →
      M.Pure g →
        (∀ y, v (g y) ≤ 1) → (∀ y, U y = T (f y) * g y) → P.val M U ≤ P.val L T :=
            fun hf hg hi h => by
          apply
            P.mono_kernel
              ((hg.pull (L.local_snd M)).mul
                (Layout.Local.layoutPure_eq (L.local_fst M) (hf.comp (L.local_snd M))))
          grind
          simp_all
lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull :
    M.Local L f → (∀ y, U y = T (f y)) → P.val M U ≤ P.val L T := fun hf h =>
        (P.val_le_of_pull_mul hf <| M.pure_const 1) (by simp) (by simpa)
lemma _root_.AbsoluteValue.FlexPrice.val_equiv (e : X ≃ Y) :
    L.Local M e → (∀ x, T x = U (e x)) → P.val L T = P.val M U := fun he h =>
  le_antisymm (P.val_le_of_pull he h) <| P.val_le_of_pull he.symm (by simp_all)
variable (e : Y ≃ X) (L T)
lemma _root_.AbsoluteValue.FlexPrice.val_comap :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (fun _ _ _ h => h) (by simp)
end
lemma _root_.AbsoluteValue.FlexPrice.val_contract_le [Fintype Y] L M (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x, y)) ≤ P.val (L.prod M) T := by
  apply
    P.mono_kernel
      (Layout.Local.layoutPure_eq (L.local_fst.infer1.comp ((L.prod M).local_fst L))
        (L.prod.infer1.local_snd L))
  grind
  simp_all [Fintype.sum_prod_type]
lemma _root_.AbsoluteValue.FlexPrice.val_le_of_pull_contract [Finite Y] [Fintype x] {L M} N
    {T U} (f : Y × x → X) g :
    (M.prod N).Local L f →
      (M.prod N).Pure g →
        (∀ i, v (g i) ≤ 1) →
          (∀ y, U y = ∑ z, T (f (y, z)) * g (y, z)) → P.val M U ≤ P.val L T :=
  fun hf hg hi h =>
  funext h ▸ Trans.trans (P.val_contract_le ..) (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
variable (L : Layout S X)
lemma _root_.AbsoluteValue.FlexPrice.val_one [Nonempty X] : (P.val L fun _ => 1) = 0 := by
  let : X → K := 1
  have : P.val _ (this.tensorTmul this) = _ :=
    le_antisymm (P.val_le_of_pull (L.local_fst L) fun _ => mul_one.infer1) <|
      P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => mul_one.infer1.symm
  rw [P.val_tmul, P.val_eq_real L one_ne_zero, WithBot.coe_add.infer2.symm,
    WithBot.coe_eq_coe] at this
  exact Trans.trans (P.val_eq_real L one_ne_zero) (add_eq_left.mp this ▸ WithBot.coe_zero)
lemma _root_.AbsoluteValue.FlexPrice.val_const c [Nonempty X] :
    (P.val L fun _ => c) = Real.logBot (v c) := by
  simp [show _ = c • fun _ => 1 from mul_one.infer1.symm, P.val_smul, P.val_one]
lemma _root_.AbsoluteValue.FlexPrice.entry_le_val T x :
    Real.logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  grind [P.val_const, P.val_le_of_pull (L.local_const.infer1 x)]
lemma _root_.AbsoluteValue.FlexPrice.val_pure {L T} (hT : L.Pure T) (x : X) : (∀ y, v (T y) ≤ v
    (T x)) → P.val L T = Real.logBot (v (T x)) :=
  by
  intro hx
  apply le_antisymm.infer1 P.entry_le_val.infer3
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  apply P.val_le_of_pull_mul L.local_id <| L.pure_const _⁻¹ |>.mul hT
  intro y
  simpa using inv_mul_le_one_of_le₀ (hx y) (by positivity)
  by_cases T x = 0
  simp_all
  grind
lemma _root_.AbsoluteValue.FlexPrice.val_delta [DecidableEq X] x :
    P.val L (if · = x then 1 else 0) = 0 := Trans.trans (P.val_pure (L.local_id.layoutPure_eq
        (L.local_const L x)) x (by grind)) (by simp [Real.logBot])
end
lemma _root_.AbsoluteValue.FlexPrice.val_tpi {I} [Fintype I] {A : TyOn I} [Finite.Each A]
    (L : ∀ i, Layout S <| A i) T :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  cases isEmpty_or_nonempty I
  simpa [show tpi T = _ from funext.infer1] using P.val_one.infer1
  rw [Fintype.sum_eq_add_sum_subtype_ne, ← AbsoluteValue.FlexPrice.val_tpi, ← P.val_tmul]
  refine
    P.val_equiv Equiv.piSplitAt.infer2
      (fun _ _ => fun _ h => ⟨h (Classical.arbitrary I), (h ·)⟩) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne ..
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (· rfl)
lemma _root_.AbsoluteValue.FlexPrice.val_tpow [Finite X] (L : Layout S X) T n :
    P.val (L.pow n) (n.tpow T) = n • P.val L T := by
  simp [AbsoluteValue.FlexPrice.val_tpi]
variable {T : X → K}
lemma _root_.Ne.tmul_ne_zero {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) : T.tensorTmul U ≠ 0 := by
  let ⟨x, hx⟩ := Function.ne_iff.mp hT
  exact (Function.ne_iff.mp hU).elim fun y hy =>
    Function.ne_iff.mpr ⟨(x, y), by simp_all⟩
lemma _root_.Not.tpow_ne_zero (hT : T ≠ 0) n : Nat.tpow T n ≠ 0 :=
    (Function.ne_iff.mp hT).elim fun x hx => Function.ne_iff.mpr ⟨x, by simp_all⟩
lemma _root_.AbsoluteValue.FlexPrice.real_tmul [Finite X] [Finite Y] (L : Layout S X)
    (M : Layout S Y) {T U} :
    T ≠ 0 →
      U ≠ 0 → P.real (L.prod M) (T.tensorTmul U) = P.real L T + P.real M U := by
  intro hT hU
  simpa [P.val_eq_real.infer1 hT, P.val_eq_real.infer1 hU,
    P.val_eq_real _ (hT.tmul_ne_zero hU), ← WithBot.coe_add] using P.val_tmul L M T U
lemma _root_.AbsoluteValue.FlexPrice.real_tpi {I} [Fintype I] {A : TyOn I} [Finite.Each A] L
    {T : ∀ i, A i → K} : (∀ i, T i ≠ 0) → P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) :=
  fun hT => WithBot.coe_eq_coe.mp <| by
    choose x hx using fun xc => Function.ne_iff.mp (hT xc)
    simp [←
        P.val_eq_real _
          (Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun i _ => hx i⟩ : tpi T ≠ 0),
      P.val_tpi, P.val_eq_real.infer1 hT.infer1]
end
variable {K : Type} [Field K]
section
/-!# Magnitude at infinity: the sum of the absolute values
Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/
def _root_.NumberField.InfinitePlace.archEu {X : Type} (v : NumberField.InfinitePlace K)
    (T : X → K) :=
  ∑ᶠ x, v (T x)
variable {X Y : Type} (v) (T : X → K)
lemma _root_.Function.Price.archEu_nonneg : 0 ≤ NumberField.InfinitePlace.archEu v T :=
  finsum_nonneg fun x => by positivity
lemma _root_.Function.Price.archEu_neg :
    v.archEu (-T) = NumberField.InfinitePlace.archEu v T := by
  simp [NumberField.InfinitePlace.archEu, NumberField.InfinitePlace.coe_apply]
lemma _root_.Function.Price.archEu_unit [Unique X] :
    NumberField.InfinitePlace.archEu v (1 : X → K) = 1 := by
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype]
variable [Finite X]
lemma _root_.Ne.archEu_pos {T : X → K} (h : T ≠ 0) : 0 < NumberField.InfinitePlace.archEu v T := by
  let ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype]
  exact
    Finset.sum_pos' (by simp)
      ⟨x, Finset.mem_univ.infer1, NumberField.InfinitePlace.pos_iff.mpr hx⟩
lemma _root_.Function.Price.archEu_tmul [Finite Y] (T : X → K) (U : Y → K) :
    v.archEu (T.tensorTmul U) = v.archEu T * NumberField.InfinitePlace.archEu v U := by
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.mul_sum.infer3.symm, Finset.sum_mul.infer3.symm]
lemma _root_.Function.Price.archEu_tpi [Fintype Y] {A : TyOn Y} [Finite.Each A]
    (T : ∀ i, A i → K) :
    v.archEu (tpi T) = ∏ i, NumberField.InfinitePlace.archEu v (T i) := by
  simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, Fintype.prod_sum]
variable [NumberField K]
def _root_.Function.priceArch (T : Y → K) :=
  ∑ v, (Place.inf v).weight * Real.log (v.archEu T)
open BigOperators
lemma _root_.Function.Price.expect_mk (f : FnR <| NumberField.InfinitePlace K) :
    𝔼 σ, f (.mk σ) = ∑ v, (Place.inf v).weight * f v := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    Finset.sum_fiberwise'.infer3.symm, Finset.sum_div]
  congr with
  simp [NumberField.InfinitePlace.card_filter_mk_eq]
  apply mul_div_right_comm
end
variable [NumberField K] {A} [Field A]
structure _root_.ExtendedRiemannHypothesis.ColdPrice.Sample
    (H : ExtendedRiemannHypothesis.ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : av.PlanePrice
  av_map x : av (i x) = v.abv x ^ t
  upper {X} [Finite X] L {T : X → A} :
    (∀ x, av (T x) ≤ 1) → price.val L T ≤ H.val L T
variable (H) {E : Type} [Field E] [NumberField E]
def _root_.ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt (i : K →+* A)
    (k : E →+* A) :=
  ∀ {X} [Finite X] L {T : X → E},
    T ≠ 0 →
      (∀ x, IsIntegral ℤ <| T x) →
        ∀ (s : Finset <| FinPlace K) {t},
          0 < t →
            ∃ P : ∀ v : s, ExtendedRiemannHypothesis.ColdPrice.Sample H i t v,
              0 ≤
                ∑ v,
                    v.val.place.weight *
                      ((P v).price.real L (k ∘ T) - H.real L (k ∘ T)) +
                  t * T.priceArch
def _root_.ExtendedRiemannHypothesis.ColdPrice.ProductFormula :=
  ∀ {F E} [Field F] [NumberField F] [Field E] [NumberField E] (i : F →+* A) (k : E →+* A),
    ExtendedRiemannHypothesis.ColdPrice.ProductFormulaAt H i k
def _root_.Function.Price.LocalProductFormula :=
  ∀ F [Field F] [NumberField F],
    ∃ H : ExtendedRiemannHypothesis.ColdPrice F, H.ProductFormulaAt (.id _) (.id _)
end
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K A X} [Field K] [NumberField K] [Field A] [Finite X]
  {H : ExtendedRiemannHypothesis.ColdPrice A}
lemma _root_.LT.lt.sample_nonempty {i} (h : H.ProductFormulaAt i i) {t} (ht : 0 < t)
    (v : FinPlace K) : Nonempty <| H.Sample i t v := by
  obtain ⟨P⟩ := h (Layout.atom 0 Unit) one_ne_zero (Function.const.infer1 isIntegral_one) _ ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩
lemma _root_.Layout.query {i} (h : H.ProductFormulaAt i i) L {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ <| T x) {I : Type} [Fintype I] {v : I → FinPlace K}
    (hv : v.Injective) {t} (ht : 0 < t) : ∃ P :
        ∀ j, ExtendedRiemannHypothesis.ColdPrice.Sample H i t <| v j,
        0 ≤
          ∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T)) +
            t * T.priceArch := by
  let := Function.Embedding.mk v hv
  let ⟨P, hP⟩ := h L hn hi (Finset.univ.map this) ht
  rw [←
    ((Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans
        (Finset.univ.equivMap this)).sum_comp] at hP
  tauto
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.ExtendedRiemannHypothesis.View (S X : Type) where
  rel : S → X → X → Prop
  equivalence s : Equivalence <| rel s
  fin : Set.Finite {s | ∃ x y, ¬rel s x y}
variable {S Y X : Type} {A : Type*} (V : ExtendedRiemannHypothesis.View S X) {s : S}
@[ext]
theorem _root_.ExtendedRiemannHypothesis.View.ext
    {V W : ExtendedRiemannHypothesis.View S X} : (∀ s x y, V.rel s x y ↔ W.rel s x y) → V = W :=
        fun h => by
      cases V
      congr
      grind
def _root_.ExtendedRiemannHypothesis.View.supp :=
  {s | ∃ x y, ¬V.rel s x y}
theorem _root_.ExtendedRiemannHypothesis.View.finite_supp : V.supp.Finite :=
  V.fin
def _root_.ExtendedRiemannHypothesis.View.rel_of_notMem (h : s ∉ V.supp) x y :=
  Classical.byContradiction (h ⟨x, y, ·⟩)
@[refl, simp]
theorem _root_.ExtendedRiemannHypothesis.View.refl s x : V.rel s x x :=
  V.equivalence.infer1.refl x
@[symm]
def _root_.ExtendedRiemannHypothesis.View.symm {x y} (h : V.rel s x y) :=
    V.equivalence.infer1.symm h
theorem _root_.ExtendedRiemannHypothesis.View.trans {x y z} :
    V.rel s x y → V.rel s y z → V.rel s x z :=
  V.equivalence.infer1.trans
def _root_.ExtendedRiemannHypothesis.View.Has s (f : X → A) :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y
def _root_.ExtendedRiemannHypothesis.View.Separates :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y
instance : PartialOrder (ExtendedRiemannHypothesis.View S X)
    where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ e := h (k e)
  le_antisymm _ _ h k := ExtendedRiemannHypothesis.View.ext fun _ _ _ =>
    ⟨fun e => k e, fun e => h e⟩
instance : OrderBot (ExtendedRiemannHypothesis.View S X)
    where
  bot := ⟨fun _ _ _ => True, fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    by simp⟩
  bot_le _ _ _ _ _ := trivial
theorem _root_.ExtendedRiemannHypothesis.View.rel_bot s x y :
    (⊥ : ExtendedRiemannHypothesis.View S X) |>.rel s x y :=
  trivial
instance : SemilatticeSup (ExtendedRiemannHypothesis.View S X)
    where
  sup V W :=
    ⟨fun s x y => V.rel s x y ∧ W.rel s x y,
      fun _ => .mk (by simp) (fun h => ⟨V.symm h.1, W.symm h.2⟩)
        fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩,
      V.fin.union W.fin |>.subset fun _ ⟨x, y, h⟩ =>
        (not_and_or.mp h).imp (fun n => ⟨x, y, n⟩) fun n => ⟨x, y, n⟩⟩
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ e := ⟨h e, k e⟩
theorem _root_.ExtendedRiemannHypothesis.View.rel_sup W s x y :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y :=
  Iff.rfl
variable {I} [Finite I]
def _root_.ExtendedRiemannHypothesis.View.join
    (V : I → ExtendedRiemannHypothesis.View S X) : ExtendedRiemannHypothesis.View S X :=
  ⟨fun s x y => ∀ i, V i |>.rel s x y, fun _ =>
    .mk (by simp) (fun h i => (V i).symm (h i)) fun h k i =>
      V i |>.trans (h i) <| k i,
    (Set.finite_iUnion (V · |>.fin)).subset
      (fun s ⟨x, y, h⟩ => by
        exact (Classical.not_forall.mp h).elim fun i hi =>
          Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)⟩
def _root_.Function.viewSignal {s : Set S} :
    s.Finite → (X → A) → ExtendedRiemannHypothesis.View S X := fun h f =>
  ⟨fun t x y => t ∈ s → f x = f y, fun _ =>
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩,
    h.subset fun _ ⟨_, _, k⟩ => of_not_not fun n => k fun h => (n h).elim⟩
variable (f₁ : X → A) (f : Y → X) (f₂ : S → Y) (s)
def _root_.ExtendedRiemannHypothesis.View.copy :=
  f₁.viewSignal (Set.finite_singleton s)
def _root_.Function.viewCopies (s : Finset S) (f : X → A) :=
  f.viewSignal s.finite_toSet
def _root_.ExtendedRiemannHypothesis.View.comap : ExtendedRiemannHypothesis.View S Y :=
  ⟨fun s x y => V.rel s (f x) (f y), fun _ => .mk (by simp) V.symm V.trans,
    V.fin.subset fun _ ⟨_, _, h⟩ => ⟨_, _, h⟩⟩
def _root_.ExtendedRiemannHypothesis.View.map : ExtendedRiemannHypothesis.View Y X :=
  ⟨fun t x y => ∀ s, f₂ s = t → V.rel s x y, fun _ =>
    .mk (by simp) (fun h s e => V.symm (h s e)) fun h k s e => V.trans (h s e) (k s e),
    (V.fin.image f₂).subset
      (fun t ⟨x, y, h⟩ => by
        simp at h
        exact h.elim fun s ⟨e, n⟩ =>
          ⟨s, ⟨x, y, n⟩, e⟩)⟩
def _root_.ExtendedRiemannHypothesis.View.prod (W : ExtendedRiemannHypothesis.View S Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd
def _root_.ExtendedRiemannHypothesis.View.Pure {K : Type} [CommMonoid K] (T : X → K) :=
  ∃ (s : _) (c : K) (f : S → _), (∀ i, V.Has i <| f i) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
variable [Finite X]
def _root_.Layout.view : Layout S X → ExtendedRiemannHypothesis.View S X := fun L =>
  .mk L.rel L.equivalence L.finite_supp
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {S S' X A} {V : ExtendedRiemannHypothesis.View S X} (s : S) {f : X → A}
attribute [simp] Function.Price.archEu_neg ExtendedRiemannHypothesis.View.rel_bot
  ExtendedRiemannHypothesis.View.rel_sup
attribute [simps] ExtendedRiemannHypothesis.View.join ExtendedRiemannHypothesis.View.comap
  ExtendedRiemannHypothesis.View.map Layout.view
attribute [simps!] ExtendedRiemannHypothesis.View.copy Function.viewCopies
theorem _root_.ExtendedRiemannHypothesis.View.rel_finset_sup (t : Finset S')
    (V : S' → ExtendedRiemannHypothesis.View ..) (s : S) (x : X) y :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  induction t using Finset.induction_on <;> simp_all
variable (a : A) (V) (p : S → S')
theorem _root_.ExtendedRiemannHypothesis.View.has_const : V.Has s fun _ => a :=
  fun _ _ _ => rfl
variable {V s}
theorem _root_.ExtendedRiemannHypothesis.View.Has.copy_le :
    V.Has s f → ExtendedRiemannHypothesis.View.copy s f ≤ V := fun h _ _ _ a e => h (by grind)
variable (V s f) (p : S → S')
theorem _root_.ExtendedRiemannHypothesis.View.copies_empty : f.viewCopies (∅ : Finset S) = ⊥ :=
  ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp
theorem _root_.ExtendedRiemannHypothesis.View.copies_singleton :
    Function.viewCopies { s } f = ExtendedRiemannHypothesis.View.copy s f :=
  ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp
theorem _root_.ExtendedRiemannHypothesis.View.copy_const :
    (ExtendedRiemannHypothesis.View.copy s fun _ : X => a) = ⊥ := by ext; simp
theorem _root_.ExtendedRiemannHypothesis.View.map_id : V.map id = V := by
  ext
  simp
theorem _root_.ExtendedRiemannHypothesis.View.map_bot :
    (⊥ : ExtendedRiemannHypothesis.View S X).map p = ⊥ :=
  ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp
theorem _root_.ExtendedRiemannHypothesis.View.map_copy :
    (ExtendedRiemannHypothesis.View.copy s f).map p =
      ExtendedRiemannHypothesis.View.copy (p s) f := by
  ext
  grind [ExtendedRiemannHypothesis.View.map_rel, ExtendedRiemannHypothesis.View.copy_rel]
end
section
variable {S X}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (V : ExtendedRiemannHypothesis.View S X)
def _root_.ExtendedRiemannHypothesis.View.setoid : S → Setoid X := fun s =>
  .mk _ <| V.equivalence s
def _root_.ExtendedRiemannHypothesis.View.Space :=
  ∀ s, Quotient <| V.setoid s
instance [Finite X] : Finite V.Space := by
  have := V.finite_supp.fintype
  exact Finite.of_injective (fun x s => x s : V.Space → ∀ s : V.supp, _) fun x y h => by
    funext s
    by_cases hs : s ∈ V.supp
    exact h.congrFun <| .mk s hs
    exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound <| V.rel_of_notMem hs ..
def _root_.ExtendedRiemannHypothesis.View.encode : X → V.Space := fun x s =>
  Quotient.mk.infer1 x
def _root_.ExtendedRiemannHypothesis.View.layout : Layout S V.Space
    where
  rel s x y := x s = y s
  equivalence _ := .mk (by simp) Eq.symm Eq.trans
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩
theorem _root_.ExtendedRiemannHypothesis.View.rel_layout_encode s x y :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  .intro Quotient.exact <| @Quotient.sound X V.setoid.infer1 x y
end
  -- Revised for ShortFLT9, adapted from OpenAI.
/-!# Pure factors on views
A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.
Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/
-- Revised for ShortFLT9, adapted from OpenAI.
variable {V : ExtendedRiemannHypothesis.View S X}
theorem _root_.ExtendedRiemannHypothesis.View.Separates.injective :
    V.Separates → V.encode.Injective := fun h x y he =>
  h fun s => (V.rel_layout_encode s x y).mp (he.congrFun s)
variable (V)
attribute [simp] ExtendedRiemannHypothesis.View.rel_finset_sup
  ExtendedRiemannHypothesis.View.has_const ExtendedRiemannHypothesis.View.copies_empty
  ExtendedRiemannHypothesis.View.copies_singleton ExtendedRiemannHypothesis.View.copy_const
  ExtendedRiemannHypothesis.View.map_id ExtendedRiemannHypothesis.View.map_bot
  ExtendedRiemannHypothesis.View.rel_layout_encode
theorem _root_.ExtendedRiemannHypothesis.View.comap_encode [Finite X] :
    V.layout.view.comap V.encode = V :=
  ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp
end
open BigOperators
  -- Revised for ShortFLT6, adapted from OpenAI.
abbrev _root_.Option.closureAt : Option Nat.Primes → Type
  | Option.none => ℂ
  | Option.some p => p.val.PadicAlgCl
variable (p)
instance : NontriviallyNormedField <| Option.closureAt p := by cases p <;> infer_instance
instance : CharZero <| Option.closureAt p := by cases p <;> infer_instance
instance : IsAlgClosed <| Option.closureAt p := by cases p <;> infer_instance
lemma _root_.RingHom.expect_comp {E F A} [Field E] [Field F] [Field A] [NumberField E]
    [NumberField F] [CharZero A] [IsAlgClosed A] i (f : FnR <| E →+* A) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  let := i.toAlgebra
  apply
    (Fintype.expect_equiv
        (RingHom.equivRatAlgHom.infer2.trans <|
          algHomEquivSigma.trans <|
            Equiv.sigmaEquivProdOfEquiv fun σ =>
              (@Field.embEquivOfIsAlgClosed E F _ _ _ A _ σ.toRingHom.toAlgebra).symm)
        _ (fun x => f x.1.toRingHom) fun _ => rfl).trans
  simpa [← Finset.univ_product_univ, Finset.expect_product] using Fintype.expect_equiv
      RingHom.equivRatAlgHom.infer2.symm _ f (by simp)
open Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.TensorPrice.Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K
attribute [instance] TensorPrice.Raw.finite
variable {K S S' I : Type} [Field K] (r s : TensorPrice.Raw K S)
abbrev _root_.Layout.rawOf [Finite S'] : Layout S S' → (S' → K) → TensorPrice.Raw K S :=
  fun L T => .mk S' L T
def _root_.TensorPrice.Raw.Iso :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
variable {r s}
lemma _root_.TensorPrice.Raw.Iso.symm (h : r.Iso s) : s.Iso r := let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, by grind⟩
lemma _root_.TensorPrice.Raw.Iso.zero : r.Iso s → s.val = 0 → r.val = 0 := fun h z =>
  let ⟨_, _, hv⟩ := h
  funext (by simp_all)
variable (r s) in
def _root_.TensorPrice.Raw.Rel :=
  r.Iso s ∨ r.val = 0 ∧ s.val = 0
lemma _root_.TensorPrice.Raw.Rel.symm : r.Rel s → s.Rel r := fun h =>
  h.imp TensorPrice.Raw.Iso.symm And.symm
variable (K S)
def _root_.TensorPrice.Raw.isoSetoid : Setoid (TensorPrice.Raw K S) :=
  ⟨TensorPrice.Raw.Rel, fun r => .inl ⟨Equiv.refl.infer1, r.lay.local_id, by simp⟩,
    TensorPrice.Raw.Rel.symm, fun h g =>
    by
    rcases g with g | z
    exact
      h.imp
        (fun i =>
          let ⟨e, he, hv⟩ := i
          let ⟨f, hf, hw⟩ := g
          ⟨e.trans f, hf.comp he, by simp_all⟩)
        fun zz => .intro zz.1 <| g.symm.zero zz.2
    exact .inr ⟨h.elim (·.zero z.1) And.left, z.2⟩⟩
def _root_.TensorPrice.Obj :=
  Quotient <| TensorPrice.Raw.isoSetoid K S
variable (r) {K S}
def _root_.TensorPrice.Raw.obj : TensorPrice.Obj K S :=
  Quotient.mk.infer1 r
variable {r}
lemma _root_.TensorPrice.Raw.obj_eq : r.obj = s.obj ↔ r.Rel s :=
  .intro Quotient.exact <| @Quotient.sound _ (TensorPrice.Raw.isoSetoid ..) r s
@[elab_as_elim]
lemma _root_.TensorPrice.Obj.induct {motive : _ → Prop} (o : TensorPrice.Obj K S)
    («mk» : ∀ r, motive <| TensorPrice.Raw.obj r) : motive o :=
  o.inductionOn «mk»
lemma _root_.TensorPrice.Obj.exists_rep o : ∃ r : TensorPrice.Raw K S, r.obj = o :=
  o.mk_surjective
abbrev _root_.TensorPrice.Raw.one K S [Field K] : TensorPrice.Raw K S :=
  Layout.rawOf (.subsingle S) fun _ => 1
section
variable [Fintype I] (R : I → TensorPrice.Raw K S) (r s)
abbrev _root_.TensorPrice.Raw.prod :=
  Layout.rawOf (r.lay.prod s.lay) (r.val.tensorTmul s.val)
instance : One (TensorPrice.Obj K S) :=
  ⟨TensorPrice.Raw.one .. |>.obj⟩
instance : Mul (TensorPrice.Obj K S) := ⟨Quotient.lift₂ (fun r s => r.prod s |>.obj) <|
    fun r s r' s' h g => by
      rw [TensorPrice.Raw.obj_eq]
      rcases h with ⟨e, he, hv⟩
      rcases g with ⟨f, hf, hw⟩
      exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩, by simp_all⟩
      all_goals right; constructor <;> funext <;> simp_all⟩
lemma _root_.TensorPrice.Raw.one_obj : (TensorPrice.Raw.one K S).obj = 1 :=
  rfl
lemma _root_.TensorPrice.Raw.prod_obj : (r.prod s).obj = r.obj * s.obj :=
  rfl
instance : CommMonoid (TensorPrice.Obj K S)
    where
  one_mul
    x := by
    induction x using TensorPrice.Obj.induct
    exact Quotient.sound <| .inl ⟨Equiv.uniqueProd.infer2, fun _ => by simp, fun _ => one_mul _⟩
  mul_one
    x := by
    induction x using TensorPrice.Obj.induct
    exact Quotient.sound <| .inl ⟨Equiv.prodUnique.infer2, fun _ => by simp, by simp⟩
  mul_comm x
    y := by
    induction x, y using Quotient.inductionOn₂
    exact Quotient.sound <| .inl ⟨Equiv.prodComm.infer2, fun _ => by simp_all, fun _ =>
        mul_comm.infer2⟩
  mul_assoc x y
    z := by
    induction x, y, z using Quotient.inductionOn₃
    exact Quotient.sound <| .inl ⟨Equiv.prodAssoc.infer3, fun _ => by simp_all, fun _ =>
        mul_assoc.infer3⟩
abbrev _root_.TensorPrice.Raw.pi :=
  Layout.rawOf (.pi (R · |>.lay)) (tpi (R · |>.val))
lemma _root_.TensorPrice.Raw.pi_obj : (TensorPrice.Raw.pi R).obj = ∏ i, (R i).obj := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    rw [Fintype.prod_empty]
    exact TensorPrice.Raw.obj_eq.mpr <| .inl ⟨Equiv.ofUnique.infer2, fun _ _ _ _ => trivial, by
        simp⟩
    let (j : { j // j ≠ i }) := R j
    rw [Fintype.prod_eq_mul_prod_subtype_ne, ←
      ih.infer1 (hn ▸ Fintype.card_subtype_lt <| not_not.mpr rfl) this rfl,
      TensorPrice.Raw.prod_obj.infer2.symm, TensorPrice.Raw.obj_eq]
    exact
      .inl ⟨Equiv.piSplitAt.infer2, fun _ _ _ h => ⟨h i, fun j => h j⟩,
        fun _ => Fintype.prod_eq_mul_prod_subtype_ne.infer2⟩
abbrev _root_.TensorPrice.Raw.power n :=
  TensorPrice.Raw.pi fun _ : Fin n => r
attribute [simp] ExtendedRiemannHypothesis.View.comap_encode TensorPrice.Raw.one_obj
  TensorPrice.Raw.prod_obj TensorPrice.Raw.pi_obj
lemma _root_.TensorPrice.Raw.power_obj n : (r.power n).obj = r.obj ^ n :=
  by simp_all
abbrev _root_.TensorPrice.Raw.map (f : S → S') (r : TensorPrice.Raw K S) := Layout.rawOf
    (r.lay.map f) r.val
lemma _root_.TensorPrice.Raw.map_id : r.map id = r :=
  congrArg (fun xc => Layout.rawOf xc r.val) (by simp)
variable (K S)
abbrev _root_.TensorPrice.Raw.zero : TensorPrice.Raw K S :=
  Layout.rawOf (.subsingle S) 0
end
instance : Zero (TensorPrice.Obj K S) :=
  ⟨TensorPrice.Raw.zero .. |>.obj⟩
lemma _root_.TensorPrice.Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  change _ = (TensorPrice.Raw.zero ..).obj ↔ _
  simpa [TensorPrice.Raw.obj_eq] using ⟨fun h => h.elim (·.zero rfl) And.left, fun h => .inr
      <| .intro h rfl⟩
lemma _root_.TensorPrice.Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 :=
  not_congr TensorPrice.Raw.obj_zero
lemma _root_.TensorPrice.Raw.exists_ne : r.obj ≠ 0 → ∃ i, r.val i ≠ 0 := fun h => by
  by_contra! g
  exact h (TensorPrice.Raw.obj_zero.mpr (funext g))
def _root_.Not.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) :=
  TensorPrice.Raw.obj_eq.mp h |>.resolve_right fun hz => z <| TensorPrice.Raw.obj_zero.mpr hz.1
instance : CommMonoidWithZero (TensorPrice.Obj K S)
    where
  zero_mul
    x := by
    induction x using TensorPrice.Obj.induct
    exact TensorPrice.Raw.obj_zero.mpr (funext fun _ => by simp)
  mul_zero
    x := by
    induction x using TensorPrice.Obj.induct
    exact TensorPrice.Raw.obj_zero.mpr (funext fun _ => by simp)
instance : Nontrivial (TensorPrice.Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero <| TensorPrice.Raw.obj_zero h⟩
variable (f : S → S') (x : TensorPrice.Obj K S)
def _root_.Function.objMap : TensorPrice.Obj K S →*₀ TensorPrice.Obj K S'
    where
  map_zero' := TensorPrice.Raw.obj_zero.mpr rfl
  toFun :=
    Quotient.lift (·.map f |>.obj) fun r s h =>
      TensorPrice.Raw.obj_eq.mpr <|
        h.imp
          (fun i =>
            let ⟨e, he, hv⟩ := i
            ⟨e, fun t _ _ h i eq => he i (h i eq), hv⟩)
          id
  map_one' := congrArg TensorPrice.Raw.obj <| (congrArg fun xc => Layout.rawOf xc _) (by
      ext
      simp)
  map_mul' x
    y := by
    induction x, y using Quotient.inductionOn₂
    exact congrArg TensorPrice.Raw.obj <| by simp
@[simp]
lemma _root_.TensorPrice.Raw.map_obj (r : TensorPrice.Raw K S) :
    (r.map f).obj = f.objMap r.obj :=
  rfl
lemma _root_.Function.objMap_map (g : S' → I) (x : TensorPrice.Obj K S) :
    g.objMap (f.objMap x) = Function.objMap (g ∘ f) x := by
  induction x using TensorPrice.Obj.induct
  rename_i r
  exact congrArg.infer1 <| congrArg (fun xc => Layout.rawOf xc r.val) Layout.map_comp.infer3.symm
lemma _root_.TensorPrice.Obj.map_id : id.objMap x = x := by
  induction x using TensorPrice.Obj.induct
  exact congrArg.infer1 TensorPrice.Raw.map_id.infer1
instance : NoZeroDivisors (TensorPrice.Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y}
    h := by
    induction x, y using Quotient.inductionOn₂
    have := TensorPrice.Raw.obj_zero.mp h
    by_contra! g
    let ⟨i, hi⟩ := TensorPrice.Raw.exists_ne g.1
    exact (TensorPrice.Raw.exists_ne g.2).elim fun j hj =>
      hi.mul_ne_zero hj (this.congrFun (i, j))
lemma _root_.TensorPrice.Obj.map_eq_zero : f.objMap x = 0 ↔ x = 0 := by
  induction x using TensorPrice.Obj.induct
  simp [← TensorPrice.Raw.map_obj, TensorPrice.Raw.obj_zero]
lemma _root_.Eq.res_zero (r : TensorPrice.Raw ..) (z : s.val = 0) : r.lay.Res r.val s.lay s.val :=
    z ▸ ⟨_, r.lay.prod.infer1.pure_const 0, by simp⟩
lemma _root_.TensorPrice.Raw.Rel.res (h : r.Rel s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i | z
  let ⟨e, a, h⟩ := i.symm
  simpa [funext h] using r.val.res_pull_mul a (Layout.pure_const.infer1 1)
  exact z.2.res_zero r
def _root_.TensorPrice.Obj.Res : TensorPrice.Obj K S → TensorPrice.Obj K S → Prop := by
  apply Quotient.lift₂
  intro a b c d f g
  exact
    propext ⟨fun h => (f.symm.res.trans h).trans g.res, fun h => (f.res.trans h).trans g.symm.res⟩
lemma _root_.TensorPrice.Obj.res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val :=
  Iff.rfl
@[refl]
lemma _root_.TensorPrice.Obj.Res.refl : x.Res x := by
  induction x using TensorPrice.Obj.induct
  rename_i a
  apply TensorPrice.Obj.res_obj.mpr
  simpa using a.val.res_pull_mul a.lay.local_id (a.lay.pure_const 1)
variable {y z a₁ b₁ : TensorPrice.Obj K S} {x}
@[trans]
lemma _root_.TensorPrice.Obj.Res.trans : x.Res y → y.Res z → x.Res z := fun h g => by
  induction x, y, z using Quotient.inductionOn₃
  exact (TensorPrice.Obj.res_obj.mp h).trans (TensorPrice.Obj.res_obj.mp g)
variable (x)
lemma _root_.TensorPrice.Obj.Res.zero : x.Res 0 := by
  induction x using TensorPrice.Obj.induct
  exact rfl.res_zero.infer1
section
variable (h : x.Res y) {x}
lemma _root_.TensorPrice.Obj.Res.mul (h : x.Res y) (g : a₁.Res b₁) : (x * a₁).Res (y * b₁) := by
  induction x, y using Quotient.inductionOn₂
  induction a₁, b₁ using Quotient.inductionOn₂
  rename_i r s p q
  let ⟨f, hf, e⟩ := h
  let ⟨g, hg, e'⟩ := g
  have := hf.tmul hg
  refine
    ⟨_,
      this.pull (f := Equiv.prodProdProdComm _ _ _ _) fun _ _ _ h =>
        .intro ⟨h.1.1, h.2.1⟩ ⟨h.1.2, h.2.2⟩,
      fun y => ?_⟩
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite p.X
  simp_all [finsum_eq_sum_of_fintype, Fintype.sum_mul_sum, Fintype.sum_prod_type,
    mul_mul_mul_comm]
lemma _root_.TensorPrice.Obj.Res.ne : x.Res y → y ≠ 0 → x ≠ 0 := by
  rintro h hy rfl
  induction y using TensorPrice.Obj.induct
  exact h.elim fun _ ⟨_, e⟩ =>
    hy (TensorPrice.Raw.obj_zero.mpr (funext (by simp_all)))
lemma _root_.Ne.resPure : x ≠ 0 → r.lay.Pure r.val → x.Res r.obj := fun hx h => by
  induction x using TensorPrice.Obj.induct
  rename_i s
  let ⟨i, hi⟩ := TensorPrice.Raw.exists_ne hx
  apply
    (by simp_all : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j)) ▸
        Function.res_pull_mul s.val (r.lay.local_const s.lay i) <|
      r.lay.pure_const.infer1 |>.mul h
include h
lemma _root_.TensorPrice.Obj.Res.map (f : S → S') : (f.objMap x).Res (f.objMap y) := by
  induction x using TensorPrice.Obj.induct
  induction y using TensorPrice.Obj.induct
  exact h.elim fun g ⟨hg, e⟩ =>
    ⟨g, by simpa using hg.map f, e⟩
lemma _root_.TensorPrice.Obj.Res.pow n : (x ^ n).Res (y ^ n) := by
  induction n
  rfl
  rename_i ih
  exact ih.mul h
end
def _root_.TensorPrice.Obj.supp :=
  if x = 0 then ∅ else x.out.lay.supp
lemma _root_.Not.supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  let ⟨e, he, _⟩ := hr.iso_of r.obj.out_eq.symm
  simp [TensorPrice.Obj.supp, hr.ite_eq_right, e.eq_comap_of_local he]
variable {f x}
lemma _root_.Dvd.dvd.supp_of_dvd : y ≠ 0 → x ∣ y → x.supp ⊆ y.supp := by
  rintro hy ⟨z, rfl⟩
  induction x using TensorPrice.Obj.induct
  induction z using TensorPrice.Obj.induct
  erw [hy.left_ne_zero_of_mul.supp_obj, hy.supp_obj]
  let ⟨j, _⟩ := TensorPrice.Raw.exists_ne hy.right_ne_zero_of_mul
  exact fun _ ⟨u, v, h⟩ => ⟨(u, j), (v, j), by simp_all⟩
lemma _root_.Set.EqOn.objMap_congr {g} : x.supp.EqOn f g → f.objMap x = g.objMap x := fun h => by
  by_cases z : x = 0
  simp_all
  induction x using TensorPrice.Obj.induct
  rename_i r
  rw [z.supp_obj] at h
  exact congrArg (Layout.rawOf · r.val |>.obj) <| r.lay.map_congr h
variable (a b : S) (K)
abbrev _root_.TensorPrice.Raw.edge X [Finite X] :=
  Layout.rawOf (.wire a b X) <| wire X K
lemma _root_.TensorPrice.Raw.edge_ne X [FiniteNE X] :
    (TensorPrice.Raw.edge K a b X).obj ≠ 0 := by
  rw [TensorPrice.Raw.obj_ne]
  intro h
  have := h.congrFun
  simp_all [wire]
variable [Finite I] (f₁ : I → S)
abbrev _root_.Function.rawLabel X [Finite X] :=
  Layout.rawOf (f₁.layoutShared X) (Function.tensorShared I X K)
lemma _root_.TensorPrice.Raw.label_ne X [FiniteNE X] : (f₁.rawLabel K X).obj ≠ 0 := by
  rw [TensorPrice.Raw.obj_ne]
  intro h
  have := h.congrFun fun _ => Classical.arbitrary X
  simp_all [Function.tensorShared]
lemma _root_.TensorPrice.Raw.label_pow [Finite S'] (f : I → S) n :
    (f.rawLabel K S').obj ^ n = (f.rawLabel K (n.Fin → S')).obj := by
  rw [TensorPrice.Raw.power_obj.infer2.symm, TensorPrice.Raw.obj_eq]
  refine .inl ⟨Equiv.piComm.infer1, fun _ _ _ h i g => funext fun j => h j i g, ?_⟩
  simp [Function.tensorShared, Finset.prod_boole, funext_iff]
  grind
attribute [simp] TensorPrice.Obj.map_eq_zero TensorPrice.Raw.edge_ne TensorPrice.Raw.label_ne
