module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import OAI.NumberTheory.Transcendence.Arith.Place.Product

@[expose] public noncomputable section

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
def arch (v : Place K) (c : ℝ) : ℝ := if v.IsInf then c else 0

lemma arch_eq {v : Place K} (h : v.IsInf) (c : ℝ) : arch v c = c := ite_eq_left h
lemma arch_eq_zero {v : Place K} (h : ¬v.IsInf) (c : ℝ) : arch v c = 0 := ite_eq_right h

def mean (f : Place K → ℝ) : ℝ := ∑ᶠ v, v.weight * f v

theorem mean_place (f : Place K → ℝ) : mean f = ∑ᶠ v, v.weight * f v := rfl

def Light (f : Place K → ℝ) : Prop := Function.HasFiniteSupport f

structure HasMean (f : Place K → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m

variable {f g : Place K → ℝ} {a b : ℝ}

omit [NumberField K] in
theorem light_iff_eventually : Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

omit [NumberField K] in
theorem Light.hasFiniteSupport (hf : Light f) : Function.HasFiniteSupport f := hf

omit [NumberField K] in
theorem Light.eventually (hf : Light f) : ∀ᶠ v in cofinite, f v = 0 := hf

theorem Light.hasMean (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

omit [NumberField K] in
theorem Light.neg (hf : Light f) : Light (fun v => -f v) :=
  hf.eventually.mono fun _ h => neg_eq_zero.mpr h

theorem mean_neg (_hf : Light f) : mean (fun v => -f v) = -mean f := by
  simp only [mean, mul_neg, finsum_neg_distrib]

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b) (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum (hf.light.hasFiniteSupport.mul_right Place.weight)
    (hg.light.hasFiniteSupport.mul_right Place.weight)
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le)

theorem hasMean_arch (c : ℝ) : HasMean (fun v : Place K => arch v c) c := by
  refine ⟨Place.finite_isInf.subset fun v hv => of_not_not fun h => hv (arch_eq_zero h c), ?_⟩
  rw [mean]
  refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
  rw [finsum_mul]
  exact finsum_congr fun v => by by_cases h : v.base = none <;> simp [arch, Place.IsInf, h]

theorem hasMean_log (x : K) : HasMean (fun v : Place K => log (v.abv x)) 0 :=
  ⟨Place.hasFiniteSupport_log _, Place.product_formula _⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) := by
  refine ⟨hf.light.hasFiniteSupport.add hg.light.hasFiniteSupport, ?_⟩
  simp only [← hf.eq, ← hg.eq, mean, mul_add]
  exact finsum_add_distrib (hf.light.hasFiniteSupport.mul_right _)
    (hg.light.hasFiniteSupport.mul_right _)

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) := hf.add ⟨hg.light.neg, by rw [mean_neg hg.light, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) : HasMean (fun v => c * f v) (c * a) := by
  refine ⟨hf.light.hasFiniteSupport.mul_right (fun _ => c), ?_⟩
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

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        (log (discr K) / 2) + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two.ge.trans (add_one_le_exp 1)) _

private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : (log (discr K) / 2) / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have h := mul_lt_mul_of_pos_left hm (finrank_pos (K := K))
    rw [mul_add, mul_div_cancel₀ _ (finrank_pos (K := K)).ne', mul_one, finrank_mul_mean hR] at h
    rw [add_assoc, neg_add_lt_iff_lt_add, add_comm (∑ᶠ _ : FinPlace K, _)]
    exact h
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

/-- The prescribed integral basis gives an explicit error term for counting. -/
def spanLoss (K : Type*) [Field K] [NumberField K] : ℝ :=
  |log (⨆ w : InfinitePlace K, ∑ i, w (integralBasis K i))|

def fieldLoss (K : Type*) [Field K] [NumberField K] : ℝ :=
  (log (discr K) / 2) / finrank ℚ K + 2

/-- Extend a finite-place budget by zero at infinity. -/
def away (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin w => f w

lemma light_away {l : FinPlace K → ℝ} (hl : ∀ᶠ v in cofinite, l v = 0) :
    Light (away l) := Place.eventually_iff_fin.mpr hl

theorem scaled {l : FinPlace K → ℝ} (hl : ∀ᶠ v in cofinite, l v = 0)
    (he : ∀ v, ∃ a, v.abv a = exp (l v)) :
    ∃ a : K, a ≠ 0 ∧ (∀ v : FinPlace K, v.abv a ≤ exp (l v)) ∧
      ∀ w : InfinitePlace K, w a ≤ exp (fieldLoss K - mean (away l)) := by
  have h := (light_away hl).hasMean.add (hasMean_arch (fieldLoss K - mean (away l)))
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light (fun v hv => by
      rw [arch_eq_zero hv, add_zero]
      cases v with
      | inf _ => exact (hv rfl).elim
      | fin v => exact he v) (by
        rw [h.eq, add_sub_cancel, fieldLoss]
        exact add_lt_add_right one_lt_two _)
  exact ⟨a, ha0, fun v => by simpa [away, arch] using ha (.fin v),
    fun w => by simpa [away, arch, InfinitePlace.coe_apply] using! ha (.inf w)⟩

/-- Dirichlet approximation for multiplication by c in an integral basis. -/
theorem grid (c : K) (s : ℝ) :
    ∃ x y : K, (x = 0 → y ≠ 0) ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ w : InfinitePlace K, w x ≤ exp (s + log 2 + spanLoss K)) ∧
      ∀ w : InfinitePlace K, w (c*x-y) ≤ exp (-s + spanLoss K) := by
  -- For a nonpositive parameter the vertical unit vector already works.
  obtain hs | hs := le_total 0 s
  case inr =>
    refine ⟨0, 1, fun _ => one_ne_zero, isIntegral_zero, isIntegral_one,
      fun w => by rw [map_zero]; exact (exp_pos _).le, fun w => ?_⟩
    rw [mul_zero, zero_sub, show w (-1) = 1 from (w.1.map_neg _).trans (map_one w)]
    exact one_le_exp (add_nonneg (neg_nonneg.mpr hs)
      (show 0 ≤ spanLoss K from abs_nonneg _))
  let b := integralBasis K
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let z (u : I → ℤ) := ∑ i, (u i : ℚ) • b i
  have repr (u : I → ℤ) (i : I) : b.repr (z u) i = u i := congrFun (b.repr_sum_self _) i
  have int (u : I → ℤ) : IsIntegral ℤ (z u) :=
    IsIntegral.sum _ fun i _ => by
      rw [Rat.smul_def, Rat.cast_intCast]
      exact isIntegral_algebraMap.mul (show IsIntegral ℤ (b i) by
        rw [show b i = _ from integralBasis_apply K i]
        exact (RingOfIntegers.basis K i).prop)
  have norm {x : K} {r : ℝ} (h : ∀ i, |(b.repr x i : ℝ)| ≤ exp r) (w : InfinitePlace K) :
      w x ≤ exp (r + spanLoss K) := by
    have hw : (∑ i, w (b i)) ≤ exp (spanLoss K) :=
      (le_ciSup (f := fun v : InfinitePlace K => ∑ i, v (b i))
        (Set.finite_range _).bddAbove w).trans
        ((le_exp_log _).trans (exp_le_exp.mpr (le_abs_self _)))
    rw [exp_add, ← b.sum_repr x]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
    exact mul_le_mul_of_nonneg_right (h i) (w.1.nonneg _)
  let N := ⌊exp s⌋₊+1
  have hu : (N:ℝ) ≤ exp (s + log 2) := by
    simp only [N, Nat.cast_add, Nat.cast_one, exp_add, exp_log zero_lt_two]
    rw [mul_two]
    exact add_le_add (Nat.floor_le (exp_pos s).le) (one_le_exp hs)
  let v (u : I → Fin (N+1)) (i : I) : ℤ := (u i).val
  let f (u) (i : I) : ℝ := b.repr (c*z (v u)) i
  -- Use intervals of width exp (-s) directly.
  let g (u) (i) := Int.fract (f u i) * exp s
  let bin (u) (i) : Fin N := ⟨⌊g u i⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_of_le_one_left (exp_pos s).le (Int.fract_lt_one _).le))⟩
  obtain ⟨u,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self N) Fintype.card_pos.ne')
  refine ⟨z (v u) - z (v t), z (fun i => ⌊f u i⌋ - ⌊f t i⌋), ?_,
    (int _).sub (int _), int _, norm ?_, norm ?_⟩
  · intro h
    exfalso
    apply ne
    funext i
    simpa [repr, v, Fin.ext_iff] using congrArg (fun x => b.repr x i) (sub_eq_zero.mp h)
  · intro i
    rw [map_sub, Finsupp.sub_apply, repr, repr]
    unfold v
    push_cast
    refine le_trans ?_ hu
    have he (a : Fin (N+1)) : (a.val:ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ a.isLt)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (he _),
      (sub_le_self _ (by positivity)).trans (he _)⟩
  · intro i
    rw [mul_sub, map_sub, Finsupp.sub_apply, map_sub, Finsupp.sub_apply, repr]
    push_cast
    change |f u i - f t i - _| ≤ _
    have eq : ⌊g u i⌋₊ = ⌊g t i⌋₊ := congrArg Fin.val (congrFun e i)
    have pos (a) : 0 ≤ g a i := mul_nonneg (Int.fract_nonneg _) (exp_pos _).le
    have h := congrArg (Nat.cast : ℕ → ℤ) eq
    rw [Int.natCast_floor_eq_floor (pos u), Int.natCast_floor_eq_floor (pos t)] at h
    have close := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
    unfold g Int.fract at close
    rwa [← sub_mul, sub_sub_sub_comm, abs_mul, abs_of_pos (exp_pos _),
      ← le_div_iff₀ (exp_pos s), one_div, ← exp_neg] at close

end OAI.NumberTheory.Transcendence.Arith.Gauge
