-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
noncomputable section
/-!
# Weighted means over the places of a number field

Only finitely supported real functions enter the height and counting arguments.
We use the normalization in which every rational place has total weight one.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Gauge
section
open Real Filter
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
/-- A cost paid at infinity only. -/
def arch (v : Place K) (c : ℝ)  := if v.IsInf then c else 0
lemma arch_eq {v : Place K} (h : v.IsInf) c : arch v c = c := ite_eq_left h
lemma arch_eq_zero {v : Place K} (h : ¬v.IsInf) c : arch v c = 0 := ite_eq_right h
def mean (f : Place K → ℝ)  := ∑ᶠ v, v.weight * f v
theorem mean_place (f : Place K → ℝ) : mean f = ∑ᶠ v, v.weight * f v := rfl
def Light (f : Place K → ℝ)  := Function.HasFiniteSupport f
structure HasMean (f : Place K → ℝ) m  where
  light : Light f
  eq : mean f = m

variable {f g : Place K → ℝ} {a b : ℝ}
omit [NumberField K] in
theorem light_iff_eventually : Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

omit [NumberField K] in
theorem Light.hasFiniteSupport (hf : Light f) : Function.HasFiniteSupport f := hf

omit [NumberField K] in
theorem Light.eventually (hf : Light f) : ∀ᶠ v in cofinite, f v = 0 := hf
theorem Light.hasMean (hf : Light f) : HasMean f <| mean f := .mk hf rfl

omit [NumberField K] in
theorem Light.neg (hf : Light f) : Light fun v => -f v :=
  hf.eventually.mono fun _ => neg_eq_zero.mpr
theorem mean_neg (_hf : Light f) : mean (fun v => -f v) = -mean f := by
  simp  [mean, mul_neg, finsum_neg_distrib]

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b) (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum (hf.light.hasFiniteSupport.mul_right Place.weight)
    (hg.light.hasFiniteSupport.mul_right Place.weight)
    fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

theorem hasMean_arch c : HasMean (fun v : Place K => arch v c) c := by
  use Place.finite_isInf.subset fun v hv => of_not_not fun h => hv <| arch_eq_zero h c
  apply Eq.trans _ <| (congrArg (· * c) <| Place.sum_weight_base K none).trans <| one_mul _
  rw [finsum_mul]
  apply finsum_congr
  intro v
  by_cases h : v.base = none <;> simp [arch, Place.IsInf, h]

theorem hasMean_log x : HasMean (fun v : Place K => log <| v.abv x) 0 :=
  ⟨Place.hasFiniteSupport_log _, Place.product_formula _⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) <| a + b := by
  use hf.light.hasFiniteSupport.add hg.light.hasFiniteSupport
  simp  [← hf.eq, ← hg.eq, mean, mul_add]
  exact finsum_add_distrib (hf.light.hasFiniteSupport.mul_right _)
    <| hg.light.hasFiniteSupport.mul_right _

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) <| a - b := hf.add ⟨hg.light.neg, by rw [mean_neg hg.light, hg.eq]⟩
theorem HasMean.const_mul c (hf : HasMean f a) : HasMean (fun v => c * f v) <| c * a := by
  use hf.light.hasFiniteSupport.mul_right _
  rw [← hf.eq, mean, mean, mul_finsum]
  exact finsum_congr fun _ => mul_left_comm ..
end

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. We use one scalar in each coordinate and a
simultaneous approximation in the integral basis.

-/

open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem finrank_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
theorem finrank_mul_mean {R } (hR : Light R) :
    finrank ℚ K * mean R = ∑ w , w.mult * R (.inf w) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v , v.deg * R v
  rw [mean_place, mul_finsum]
  apply finsum_congr
  intro 
  rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans <| Place.finsum_split <| hR.hasFiniteSupport.mul_right _

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log <| discr K| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal <| Rat.cast_nonneg.mpr <| FractionalIdeal.absNorm_nonneg _,
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) <| by positivity)
    ?_ (by positivity) <| by positivity
  apply (mul_le_of_le_one_left (sqrt_nonneg _)
    <| pow_le_one₀ (by norm_num) <| by norm_num).trans
  refine (le_exp_log _).trans <| exp_le_exp.mpr ?_
  rw [log_sqrt <| abs_nonneg _, log_abs]
  linarith [le_abs_self <| log <| discr K, abs_nonneg <| log <| discr K]
  rw [← mul_one (finrank .. : ℝ), exp_nat_mul]
  apply pow_le_pow_left₀ zero_le_two
  linarith [add_one_le_exp 1]

theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume <| convexBodyLT K fun w => (exp <| f w).toNNReal).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) <| one_le_convexBodyLTFactor _

theorem exists_small_scalar {R } (hR : Light R)
    (hf : ∀ v , ¬ v.IsInf → ∃ a , v.abv a = exp (R v))
    (hm : |log <| discr K| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal 
    (Place.eventually_iff_fin.mp hR.eventually)
    fun v => by
    apply hf <| .fin v
    simp
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    <| lt_of_not_ge fun he => (by
    apply lt_of_lt_of_le _ <| exp_le_volume _
    refine (minkowskiBound_le I).trans_lt <| exp_lt_exp.mpr ?_
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log _| hpos.ne' : (minkowskiBound ..).toReal <
      (volume <| convexBodyLT K fun w => (exp <| R <| .inf w).toNNReal).toReal).not_ge <|
        ENNReal.toReal_mono (minkowskiBound_lt_top ..).ne he
  use x, hx0
  rintro (w | w)
  exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  exact hI x hx w

/-- The prescribed integral basis gives an explicit error term for counting. -/
def spanLoss K [Field K] [NumberField K]  :=
  log <| ⨆ w : InfinitePlace K, ∑ i, w (integralBasis K i)
def fieldLoss K [Field K] [NumberField K]  :=
  2 + |log <| discr K| / finrank ℚ K + spanLoss K

/-- Extend a finite-place budget by zero at infinity. -/
def away (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin w => f w

lemma light_away {l : FinPlace K → ℝ} (hl : ∀ᶠ v in cofinite, l v = 0) :
    Light <| away l := Place.eventually_iff_fin.mpr hl
theorem scaled {l } (hl : ∀ᶠ v in cofinite, l v = 0)
    (he : ∀ v, ∃ a, v.abv a = exp (l v)) :
    ∃ a , a ≠ 0 ∧ (∀ v , v.abv a ≤ exp (l v)) ∧
      ∀ w : InfinitePlace K, w a ≤ exp (fieldLoss K - spanLoss K - mean (away l)) := by
  have h := (light_away hl).hasMean.add <| hasMean_arch <| fieldLoss K - spanLoss K - mean (away l)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light (fun v hv => by
      rw [arch_eq_zero hv, add_zero]
      cases v with
      | inf  => exact (hv rfl).elim
      | fin v => exact he v) <| by rw [h.eq]; unfold fieldLoss; linarith
  use a, ha0
  constructor
  intro v
  simpa [away, arch] using ha <| .fin v
  intro w
  simpa [away, arch] using! ha <| .inf w

/-- Dirichlet approximation for multiplication by c in an integral basis. -/
theorem grid c {s } (hs : 0 ≤ s) :
    ∃ x y , x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ w : InfinitePlace K, w x ≤ exp (s + log 2 + spanLoss K)) ∧
      ∀ w : InfinitePlace K, w (c*x-y) ≤ exp (-s + spanLoss K) := by
  let b := integralBasis K
  let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 K
  let z (u : I → ℤ) := ∑ i, (u i : ℚ) • b i
  have repr u i : b.repr (z u) i = u i := congrFun (b.repr_sum_self _) i
  have int u : IsIntegral ℤ <| z u
  apply IsIntegral.sum
  intro i _
  rw [Rat.smul_def, Rat.cast_intCast]
  apply isIntegral_algebraMap.mul
  rw [integralBasis_apply ..]
  exact (RingOfIntegers.basis K i).prop
  have norm {x } {r } (h : ∀ i, |(b.repr x i : ℝ)| ≤ exp r) (w : InfinitePlace K) :
      w x ≤ exp (r + spanLoss K)
  rw [exp_add, ← b.sum_repr x]
  apply le_trans (b := ∑ i, w _) <| w.1.sum_le ..
  apply le_trans _ <| mul_le_mul_of_nonneg_left ((le_ciSup 
      (Set.finite_range _).bddAbove w).trans
      <| le_exp_log _) (exp_pos _).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
  exact mul_le_mul_of_nonneg_right (h i) <| w.1.nonneg _
  let N := ⌊exp s⌋₊+1
  let v (u : I → Fin (N+1)) i : ℤ := (u i).val
  let f u i : ℝ := b.repr (c*z (v u)) i
  let g u i := Int.fract (f u i) * N
  let bin u i : Fin N := ⟨⌊g u i⌋₊,
    (Nat.floor_lt <| mul_nonneg (Int.fract_nonneg _) <| by positivity).mpr
      <| mul_lt_of_lt_one_left (by positivity) <| Int.fract_lt_one _⟩
  obtain ⟨u,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin <| by
    simp
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self N) Fintype.card_pos.ne'
  refine ⟨z (v u) - z (v t), z fun i => ⌊f u i⌋ - ⌊f t i⌋, ?_,
    (int _).sub <| int _, int _, norm ?_, norm ?_⟩
  intro h
  apply ne
  funext i
  simpa [repr, v, Fin.ext_iff] using congrArg (fun x => b.repr x i) <| sub_eq_zero.mp h
  intro 
  rw [map_sub, Finsupp.sub_apply, repr, repr]
  push_cast
  apply le_trans _ (by
  simp  [N, Nat.cast_add, Nat.cast_one, exp_add, exp_log zero_lt_two]
  linarith [Nat.floor_le (exp_pos s).le, one_le_exp hs] : N ≤ exp _)
  have he (a : Fin _) : (a.val:ℝ) ≤ N := Nat.cast_le.mpr <| Nat.le_of_lt_succ a.isLt
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ <| by positivity).trans <| he _,
    (sub_le_self _ <| by positivity).trans <| he _⟩
  intro i
  rw [mul_sub, map_sub, Finsupp.sub_apply, map_sub, Finsupp.sub_apply, repr]
  push_cast
  have h a := Nat.floor_le <| show 0 ≤ g a i from mul_nonneg (Int.fract_nonneg _) <| by positivity
  have k a := Nat.lt_floor_add_one <| g a i
  rw [exp_neg, ← one_div, le_div_iff₀ <| exp_pos s]
  apply (mul_le_mul_of_nonneg_left (by simpa [N] using (Nat.lt_floor_add_one _).le : exp s ≤ N) <|
    abs_nonneg _).trans
  rw [← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ) N, ← abs_mul]
  convert (by
    rw [abs_sub_le_iff]
    have he := congrArg (Nat.cast : ℕ → ℝ) <| congrArg Fin.val <| congrFun e i
    constructor <;> linarith [h u,h t,k u,k t] : |g u i - g t i| ≤ 1) 
  unfold g Int.fract
  ring
end OAI.NumberTheory.Transcendence.Arith.Gauge
