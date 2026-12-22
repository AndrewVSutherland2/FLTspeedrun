module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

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

An integral ideal has a small nonzero element by the pigeonhole principle, and
radii that are exact at the finite places are those of an integral ideal after
multiplication by an integer. We use one scalar in each coordinate and a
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

/-- The prescribed integral basis gives an explicit error term for counting. -/
def spanLoss (K : Type*) [Field K] [NumberField K] : ℝ :=
  |log (⨆ w : InfinitePlace K, ∑ i, w (integralBasis K i))|

/-- Logarithm of the constant in the pigeonhole bound for small elements of ideals. -/
def fieldLoss (K : Type*) [Field K] [NumberField K] : ℝ := log (FinPlace.exists_small K).choose

/-- Extend a finite-place budget by zero at infinity. -/
def away (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin w => f w

lemma light_away {l : FinPlace K → ℝ} (hl : ∀ᶠ v in cofinite, l v = 0) :
    Light (away l) := Place.eventually_iff_fin.mpr hl

/-- After multiplication by an integer `d`, the exact radii `l` are those of an integral ideal,
which contains a small element. -/
theorem scaled {l : FinPlace K → ℝ} (hl : ∀ᶠ v in cofinite, l v = 0)
    (he : ∀ v, ∃ a, v.abv a = exp (l v)) :
    ∃ a : K, a ≠ 0 ∧ (∀ v : FinPlace K, v.abv a ≤ exp (l v)) ∧
      ∀ w : InfinitePlace K, w a ≤ exp (fieldLoss K - mean (away l)) := by
  choose a ha using he
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∀ v : FinPlace K, v.abv d * exp (l v) ≤ 1 := by
    have hs := eventually_cofinite.mp hl
    obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) hs.toFinset a
    have hN := Ideal.absNorm_mem (Ideal.span {c.val})
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hN
    refine ⟨(Ideal.span {c.val}).absNorm, fun h => nonZeroDivisors.ne_zero c.2
      (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h)), fun v => ?_⟩
    have h1 : v.abv ((Ideal.span {c.val}).absNorm : K) = v.abv (c.val : K) * v.abv (e : K) := by
      rw [← map_mul]
      exact congrArg v.abv ((map_natCast (algebraMap (𝓞 K) K) _).symm.trans
        ((congrArg _ he).trans (map_mul _ _ _)))
    by_cases h : l v = 0
    · rw [h, exp_zero, mul_one, h1]
      exact mul_le_one₀ (v.abv_le_one _) (v.abv.nonneg _) (v.abv_le_one _)
    · obtain ⟨z, hz⟩ := hc v (hs.mem_toFinset.mpr h)
      have h2 : v.abv (c.val : K) * exp (l v) = v.abv (z : K) := by
        rw [← ha, ← map_mul]; exact congrArg _ hz.symm
      rw [h1, mul_right_comm, h2]
      exact mul_le_one₀ (v.abv_le_one _) (v.abv.nonneg _) (v.abv_le_one _)
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hm (v : FinPlace K) : ∃ m : ℕ, v.abv d * exp (l v) = v.step ^ (-(m : ℤ)) := by
    have h := v.abv_eq_step (mul_ne_zero hdK (v.abv.pos_iff.mp ((exp_pos _).trans_eq (ha v).symm)))
    rw [map_mul, ha] at h
    have h0 := hd v
    rw [h, ← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step] at h0
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0
    exact ⟨m, by rw [h, hm]⟩
  choose m hm using hm
  have hf : ∀ᶠ v in cofinite, m v = 0 := by
    filter_upwards [hl, Place.eventually_iff_fin.mp (Place.eventually_one hdK)] with v h1 h2
    have h := hm v
    rw [show v.abv d = 1 from h2, h1, exp_zero, one_mul, ← zpow_zero v.step,
      (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff] at h
    exact Int.ofNat_eq_zero.mp (neg_eq_zero.mp h.symm)
  have ht := eventually_cofinite.mp hf
  let I := ∏ v ∈ ht.toFinset, v.asIdeal ^ m v
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot
  obtain ⟨hC, h⟩ := (FinPlace.exists_small K).choose_spec
  obtain ⟨x, hx, hx0, k, hk, hw⟩ := h I hI
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx0
  have hlog (v : FinPlace K) : (v.deg : ℝ) * (l v + log (v.abv d)) =
      -log ((v.asIdeal ^ m v).absNorm : ℝ) := by
    rw [map_pow, Nat.cast_pow, ← v.step_pow_deg, add_comm, ← log_exp (l v),
      ← log_mul (v.abv.pos hdK).ne' (exp_pos _).ne', hm, log_zpow, log_pow, log_pow]
    push_cast
    ring
  have hmean : finrank ℚ K * (mean (away l) - log d) = -log (I.absNorm : ℝ) := by
    have h := ((light_away hl).hasMean.add (hasMean_log (d : K))).sub (hasMean_arch (log d))
    rw [add_zero] at h
    rw [← h.eq, finrank_mul_mean h.light, Finset.sum_eq_zero, zero_add, map_prod, Nat.cast_prod,
      log_prod fun v _ => Nat.cast_ne_zero.mpr
        (mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero _ v.ne_bot)), ← Finset.sum_neg_distrib]
    · rw [finsum_eq_sum_of_support_subset (s := ht.toFinset)]
      · exact Finset.sum_congr rfl fun v _ => by simpa [away, arch] using hlog v
      · intro v hv
        refine ht.mem_toFinset.mpr fun h0 => hv ?_
        have := hlog v
        rw [h0, pow_zero] at this
        simpa [away, arch] using this
    · intro w _
      have : log (w.val (d : K)) = log d := congrArg log (InfinitePlace.map_natCast w d)
      simp [away, arch, Place.abv, this]
  refine ⟨x / d, div_ne_zero hxK hdK, fun v => ?_, fun w => ?_⟩
  · rw [map_div₀, div_le_iff₀ (v.abv.pos hdK), mul_comm, hm]
    by_cases h : m v = 0
    · rw [h]; exact (v.abv_le_one x).trans (by simp)
    · exact (v.mem_pow_iff x _).mp
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (ht.mem_toFinset.mpr h)) hx)
  · have h1 := hw w.embedding
    rw [w.norm_embedding_eq] at h1
    have h2 : 0 < w (x : K) := w.pos_iff.mpr hxK
    have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (h2.trans_le h1) hC.le
    have h3 := log_le_log h2 h1
    rw [log_mul hk0.ne' hC.ne'] at h3
    have h4 : finrank ℚ K * log k ≤ log (I.absNorm : ℝ) := by
      rw [← log_pow]
      exact log_le_log (pow_pos hk0 _) (by exact_mod_cast hk)
    have h5 := le_of_mul_le_mul_left
      (show finrank ℚ K * log k ≤ finrank ℚ K * (log d - mean (away l)) by linarith) finrank_pos
    rw [map_div₀, InfinitePlace.map_natCast, ← log_le_iff_le_exp (div_pos h2 hdR),
      log_div h2.ne' hdR.ne', fieldLoss]
    linarith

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
