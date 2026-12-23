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
variable {K} [Field K] [NumberField K]
/-- A cost paid at infinity only. -/
def arch (v : Place K) (c : ℝ)  := if v.IsInf then c else 0
section
variable {v : Place K}
lemma arch_eq (h : v.IsInf) c : arch v c = c := ite_eq_left h
lemma arch_eq_zero (h : ¬v.IsInf) c : arch v c = 0 := ite_eq_right h
end
section
variable (f : Place K → ℝ)
def mean := ∑ᶠ v, v.weight * f v
theorem mean_place : mean f = ∑ᶠ v, v.weight * f v := rfl
def Light := Function.HasFiniteSupport f
end
structure HasMean (f : Place K → ℝ) m  where
  light : Light f
  eq : mean f = m

variable {f g : Place K → ℝ} {a b}
section
variable (hf : Light f)
include hf
omit [NumberField K] in
theorem Light.hasFiniteSupport : Function.HasFiniteSupport f := hf

omit [NumberField K] in
theorem Light.eventually : tail v cofinite f v = 0 := hf
theorem Light.hasMean : HasMean f <| mean f := .«mk» hf rfl
end

section
variable (hf : HasMean f a) (hg : HasMean g b)
include hf hg in
theorem HasMean.le (h : Q v f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum F hf.light.hasFiniteSupport.mul_right Place.weight
    F hg.light.hasFiniteSupport.mul_right Place.weight
    ν v mul_le_mul_of_nonneg_left F h v v.weight_pos.le

theorem hasMean_arch c : HasMean (fun v : Place K => arch v c) c := by
  use Place.finite_isInf.subset μ v hv of_not_not (hv <| arch_eq_zero · c)
  apply Eq.trans _ <| (congrArg (· * c) <| Place.sum_weight_base K none).trans <| one_mul _
  rw [finsum_mul]
  apply finsum_congr
  intro v
  by_cases h : v.base = none <;> simp [arch, Place.IsInf, h]

theorem hasMean_log x : HasMean (fun v : Place K => log <| v.abv x) 0 :=
  mk F Place.hasFiniteSupport_log _ Place.product_formula _
include hf hg in
theorem HasMean.add :
    HasMean (ν v f v + g v) <| a + b := by
  use hf.light.hasFiniteSupport.add hg.light.hasFiniteSupport
  simp  [← hf.eq, ← hg.eq, mean, mul_add]
  exact finsum_add_distrib F hf.light.hasFiniteSupport.mul_right _
    <| hg.light.hasFiniteSupport.mul_right _

include hf hg in
theorem HasMean.sub :
    HasMean (ν v f v - g v) <| a - b :=
  hf.add ⟨hg.light.eventually.mono k neg_eq_zero.mpr, by rw [(by
    simp  [mean, mul_neg, finsum_neg_distrib] : mean (-g ·) = -mean g), hg.eq]⟩
end
theorem HasMean.const_mul c (hf : HasMean f a) : HasMean (c * f ·) <| c * a := by
  use hf.light.hasFiniteSupport.mul_right _
  rw [← hf.eq, mean, mean, mul_finsum]
  exact finsum_congr k mul_left_comm ..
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
variable {K} [Field K] [NumberField K]
theorem finrank_pos : T 0 ℝ < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

theorem exists_small_scalar {«R» } : Light «R» → (Q v ¬ v.IsInf → E a v.abv a = exp F «R» v) →
    (|log <| discr K| / finrank ℚ K + 1 < mean «R») → ∃ a : K, a ≠ 0 ∧ Q v v.abv a ≤ exp F «R» v :=
  by
  have auxLemma (f : InfinitePlace K → ℝ) :
    exp (S «w» w.mult * f «w») ≤
      (volume <| convexBodyLT K ν «w» V exp F f «w» toNNReal).toReal
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ V exp_pos _ le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) <| one_le_convexBodyLTFactor _
  intro hR hf hm
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal
    F Place.eventually_iff_fin.mp hR
    ν v by
    apply hf <| .fin v
    simp
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    <| lt_of_not_ge ν he (by
    apply lt_of_lt_of_le _ <| auxLemma _
    let localVal := finrank ℚ K
    let localVal' := log <| discr K
    have hLocal : X minkowskiBound K I toReal ≤
      exp (log F FractionalIdeal.absNorm I.val +
        |localVal'| + localVal)
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
    rw [ENNReal.toReal_ofReal <| Rat.cast_nonneg.mpr <| FractionalIdeal.absNorm_nonneg _,
      exp_add, exp_add, mixedEmbedding.finrank]
    refine mul_le_mul (mul_le_mul F le_exp_log _ J (by positivity) <| by positivity)
      J (by positivity) <| by positivity
    apply (mul_le_of_le_one_left F sqrt_nonneg _
      <| pow_le_one₀ (by norm_num) <| by norm_num).trans
    refine le_exp_log _ |>.trans <| exp_le_exp.mpr J
    rw [log_sqrt <| abs_nonneg _, log_abs]
    linarith [le_abs_self <| localVal', abs_nonneg <| localVal']
    rw [← mul_one T Res finrank ℝ, exp_nat_mul]
    apply pow_le_pow_left₀ zero_le_two
    linarith [add_one_le_exp 1]
    refine hLocal.trans_lt <| exp_lt_exp.mpr J
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑localVal * hm + (by
      have : localVal * mean «R» = ∑ᶠ v , v.deg * «R» v
      rw [mean_place, mul_finsum]
      apply finsum_congr
      intro
      rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
      exact this.trans <| Place.finsum_split <| hR.hasFiniteSupport.mul_right _ : localVal
          * mean «R» = S «w» w.mult * «R» F .inf «w» +
        ∑ᶠ «w» : FinPlace K, w.deg * «R» F .fin «w») -
      mul_div_cancel₀ |log _| hpos.ne' : (minkowskiBound ..).toReal <
      (volume <| convexBodyLT K ν «w» V exp w «R» .inf «w» toNNReal).toReal).not_ge <|
        ENNReal.toReal_mono (minkowskiBound_lt_top ..).ne he
  use x, hx0
  rintro («w» | «w»)
  exact le_trans V hx' «w» le X Real.coe_toNNReal _ V exp_pos _ le le
  exact hI x hx «w»

section
variable (K) [Field K] [NumberField K]
/-- The prescribed integral basis gives an explicit error term for counting. -/
def spanLoss :=
  log <| ⨆ «w» : InfinitePlace K, S i «w» G integralBasis K i
def fieldLoss :=
  2 + |log <| discr K| / finrank ℚ K + spanLoss K
end

/-- Extend a finite-place budget by zero at infinity. -/
def away (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin «w» => f «w»

lemma light_away {l : FinPlace K → ℝ} (hl : tail v cofinite l v = 0) :
    Light <| away l := Place.eventually_iff_fin.mpr hl
theorem scaled {l } (hl : tail v cofinite l v = 0)
    (he : Q v E a v.abv a = exp F l v) :
    E a a ≠ 0 ∧ (Q v v.abv a ≤ exp F l v) ∧
      ∀ «w» : InfinitePlace K, «w» a ≤ exp (fieldLoss K - spanLoss K - mean F away l) := by
  have h := light_away hl |>.hasMean.add <| hasMean_arch <| fieldLoss K - spanLoss K - mean F away l
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light (μ v hv by
      rw [arch_eq_zero hv, add_zero]
      cases v with
      | inf  => exact hv rfl |>.elim
      | fin v => exact he v) <| by rw [h.eq]; unfold fieldLoss; linarith
  use a, ha0
  constructor
  intro v
  simpa [away, arch] using ha <| .fin v
  intro «w»
  simpa [away, arch] using! ha <| .inf «w»

/-- Dirichlet approximation for multiplication by c in an integral basis. -/
theorem grid c {s } : Z s → ∃ x y , x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ «w» : InfinitePlace K, «w» x ≤ exp (s + log 2 + spanLoss K)) ∧
      ∀ «w» : InfinitePlace K, «w» C M c x  y ≤ exp (-s + spanLoss K) := by
  intro hs
  let b := integralBasis K
  let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 K
  let z («u» : I → ℤ) := S i T F «u» i ℚ • b i
  have repr «u» i : b.repr F z «u» i = «u» i := congrFun F b.repr_sum_self _ i
  have int «u» : IsIntegral ℤ <| z «u»
  apply IsIntegral.sum
  intro i _
  rw [Rat.smul_def, Rat.cast_intCast]
  apply isIntegral_algebraMap.mul
  rw [integralBasis_apply ..]
  exact RingOfIntegers.basis K i |>.prop
  have norm {x r } (h : Q i |(b.repr x i : ℝ)| ≤ exp r) («w» : InfinitePlace K) :
      «w» x ≤ exp B r F spanLoss K
  rw [exp_add, ← b.sum_repr x]
  apply le_trans (b := S i «w» _) <| «w».1.sum_le ..
  apply le_trans _ <| mul_le_mul_of_nonneg_left w X le_ciSup V Set.finite_range _ bddAbove «w»
      trans le_exp_log _ V exp_pos _ le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
  exact mul_le_mul_of_nonneg_right F h i <| «w».1.nonneg _
  let N := ⌊exp s⌋₊+1
  let v («u» : I → Fin u N) i : ℤ := «u» i |>.val
  let f «u» i : ℝ := b.repr M c  w z v «u» i
  let g «u» i := Int.fract G f «u» i * N
  let bin «u» i : Fin N := ⟨⌊g «u» i⌋₊,
    (Nat.floor_lt <| mul_nonneg F Int.fract_nonneg _ <| by positivity).mpr
      <| mul_lt_of_lt_one_left (by positivity) <| Int.fract_lt_one _⟩
  obtain ⟨«u»,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin <| by
    simp
    exact Nat.pow_lt_pow_left F Nat.lt_succ_self N Fintype.card_pos.ne'
  refine ⟨z F v «u» - z F v t, z ν i ⌊f «u» i⌋ - ⌊f t i⌋, J,
    int _ |>.sub <| int _, int _, norm J, norm J⟩
  intro h
  apply ne
  funext i
  simpa [repr, v, Fin.ext_iff] using congrArg (b.repr · i) <| sub_eq_zero.mp h
  intro
  rw [map_sub, Finsupp.sub_apply, repr, repr]
  push_cast
  apply le_trans _ (by
  simp  [N, Nat.cast_add, Nat.cast_one, exp_add, exp_log zero_lt_two]
  linarith [Nat.floor_le V exp_pos s le, one_le_exp hs] : N ≤ exp _)
  have he (a : Fin _) : T a.val ℝ ≤ N := Nat.cast_le.mpr <| Nat.le_of_lt_succ a.isLt
  exact abs_sub_le_iff.mpr mk w (sub_le_self _ <| by positivity).trans he _ (sub_le_self _
      <| by positivity).trans <| he _
  intro i
  rw [mul_sub, map_sub, Finsupp.sub_apply, map_sub, Finsupp.sub_apply, repr]
  push_cast
  have h a := Nat.floor_le <| show Z g a i from mul_nonneg F Int.fract_nonneg _ <| by positivity
  have «k» a := Nat.lt_floor_add_one <| g a i
  rw [exp_neg, ← one_div, le_div_iff₀ <| exp_pos s]
  apply X mul_le_mul_of_nonneg_left (by simpa [N] using Nat.lt_floor_add_one _ |>.le: exp s
      ≤ N) F abs_nonneg _ trans
  rw [← abs_of_nonneg <| Nat.cast_nonneg (α := ℝ) N, ← abs_mul]
  convert (by
    rw [abs_sub_le_iff]
    have he := congrArg (Nat.cast : ℕ → ℝ) <| congrArg Fin.val <| congrFun e i
    constructor <;> linarith [h «u»,h t,«k» «u»,«k» t] : |g «u» i - g t i| ≤ 1)
  unfold g Int.fract
  ring
