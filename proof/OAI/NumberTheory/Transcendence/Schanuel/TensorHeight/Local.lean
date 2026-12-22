module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

import Mathlib.Algebra.FiniteSupport.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Local and global estimates

Fix any finite set of finite places. At those places we bound each entry,
and at the infinite places we bound the Frobenius norm. Each place can use
its own expansion of the tensor. We combine their log bounds in bits with
the same weights as in the product formula.

The final test pairing is integral, so its log absolute value is nonpositive
at every omitted place. A strictly negative combined bound on the selected
places therefore forces that pairing to vanish.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor Arith NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open scoped Classical

/-- The finite places under consideration for the current height estimate. -/
class Places (K : Type) [Field K] [NumberField K] where
  selected : Finset (FinPlace K)

abbrev LocalIndex (K : Type) [Field K] [NumberField K] [p : Places K] :=
  (↥p.selected) ⊕ InfinitePlace K

variable {K : Type} [Field K] [NumberField K] [p : Places K]

def place : LocalIndex K → Place K := Sum.elim (fun v => v.val.place) Place.inf

/-- Weighted mean on the selected places. -/
def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ t, (place t).weight * u t) / ∑ t : LocalIndex K, (place t).weight

private lemma total_pos : 0 < ∑ t : LocalIndex K, (place t).weight :=
  Finset.sum_pos (fun t _ => (place t).weight_pos) Finset.univ_nonempty

theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  rw [tax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ total_pos.ne']

theorem tax_add (u v : LocalIndex K → ℝ) : tax (fun t => u t + v t) = tax u + tax v := by
  simp only [tax, mul_add, Finset.sum_add_distrib, add_div]

theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) : tax (fun t => c * u t) = c * tax u := by
  simp only [tax, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff (u : LocalIndex K → ℝ) : tax u < 0 ↔ ∑ t, (place t).weight * u t < 0 := by
  rw [tax, div_lt_iff₀ total_pos, zero_mul]

theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0) (h : ∀ t, (place t).abv x ≤ (2:ℝ) ^ u t) : x = 0 := by
  by_contra hx
  let g (v : Place K) := v.weight * Real.log (v.abv x)
  have hg : Function.HasFiniteSupport g := by
    refine (Place.hasFiniteMulSupport hx).subset ?_
    exact fun v hv e => hv (by simp [g, show v.abv x = 1 from e])
  have hf := hg.fun_comp_of_injective Place.fin_injective
  have pos : 0 ≤ ∑ t : LocalIndex K, g (place t) := by
    have eq : ∑ᶠ v, g v = 0 := Place.product_formula x
    rw [Place.finsum_split hg, add_comm] at eq
    rw [← eq, Fintype.sum_sum_type]
    refine add_le_add_left ?_ _
    rw [finsum_eq_sum_of_support_subset _ (s := p.selected ∪ hf.toFinset)
      (fun v hv => Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hv)))]
    change _ ≤ ∑ v : p.selected, g v.val.place
    have e : ∑ v : p.selected, g v.val.place = ∑ v ∈ p.selected, g (.fin v) :=
      Finset.sum_attach p.selected (fun v => g (.fin v))
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_left fun v _ _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
      (Real.log_nonpos (v.abv.nonneg _) (v.abv_le_one ⟨x,hi⟩))
  have neg := mul_neg_of_neg_of_pos ((tax_neg_iff u).mp hu) (Real.log_pos (by norm_num : (1:ℝ)<2))
  rw [Finset.sum_mul] at neg
  refine neg.not_ge (pos.trans (Finset.sum_le_sum fun t _ => ?_))
  have b := Real.log_le_log ((place t).abv.pos hx) (h t)
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at b
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (place t).weight_pos.le

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..

theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

omit p in
lemma finite_sum (v : FinPlace K) {I : Type} [Fintype I] {f : I → K} {r : ℝ}
    (h : ∀ i, v.abv (f i) ≤ (2:ℝ)^r) : v.abv (∑ i, f i) ≤ (2:ℝ)^r := by
  rcases isEmpty_or_nonempty I with he|hn
  · rw [Fintype.sum_empty, map_zero]; positivity
  obtain ⟨i, _, hi⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f Finset.univ_nonempty
  exact hi.trans (h i)

/-- Supremum at finite places and Frobenius norm at infinity. -/
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | .inl w => ∀ x, w.val.abv (v x) ≤ (2:ℝ) ^ a
  | .inr σ => archEu σ v ≤ (2:ℝ) ^ a

namespace LocalBound

variable {t : LocalIndex K} {a b : ℝ} {v w : X → K}

theorem arch_iff (σ : InfinitePlace K) :
    LocalBound (.inr σ) v a ↔ ∑ x, ‖σ.embedding (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2 := by
  simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, InfinitePlace.norm_embedding_eq]
  rw [Real.sqrt_le_iff, and_iff_right (by positivity)]

omit [Fintype X] in
theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | inl => exact fun x => by simpa using h x
  | inr => simpa [LocalBound] using h

omit [Fintype X] in
theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | inl => exact fun x => (h x).trans (two_mono e)
  | inr => exact le_trans h (two_mono e)

theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | inl => exact fun y => h (e y)
  | inr =>
    simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h

theorem entry {σ : InfinitePlace K} (h : LocalBound (.inr σ) v a) (x) :
    ‖σ.embedding (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ.embedding (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
      ((arch_iff _).mp h)) (by positivity)

theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | inl w =>
    intro x
    rw [tmul_apply, map_mul, two_add]
    exact mul_le_mul (h _) (k _) (w.val.abv.nonneg _) (by positivity)
  | inr σ =>
    rw [LocalBound, archEu_tmul, two_add]
    exact mul_le_mul h k (archEu_nonneg _ _) (by positivity)

theorem sum {u : Y → X → K} (h : ∀ y, LocalBound t (u y) a) :
    LocalBound t (∑ y, u y) (a + bits Y) := by
  cases t with
  | inl w =>
    intro x
    rw [Finset.sum_apply]
    exact (finite_sum _ (fun y => h y x)).trans (two_mono (le_add_of_nonneg_right (bits_nonneg _)))
  | inr σ =>
    refine (archEu_sum_le _ _ _).trans ((Finset.sum_le_sum fun y _ => h y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, two_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (card_le_rpow_bits _) (by positivity)

theorem add (h : LocalBound t v a) (k : LocalBound t w a) : LocalBound t (v+w) (a+1) := by
  simpa using sum (u := fun i : Bool => if i then v else w) (fun i => by cases i <;> simp [h,k])

theorem pi [DecidableEq Y] {u : Y → X → K} {b : Y → ℝ}
    (h : ∀ y, LocalBound t (u y) (b y)) : LocalBound t (tpi u) (∑ y, b y) := by
  cases t with
  | inl w =>
    intro x
    rw [tpi_apply, map_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    exact Finset.prod_le_prod₀ (fun _ _ => w.val.abv.nonneg _) (fun y _ => h y _)
  | inr σ =>
    rw [LocalBound, archEu_tpi, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    exact Finset.prod_le_prod₀ (fun _ _ => archEu_nonneg _ _) (fun y _ => h y)

end LocalBound

section
omit [NumberField K] p

/-- Integral throughout. -/
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)

omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)

lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) := IsIntegral.sum _ (fun x _ => (h x).mul (k x))

open NumberField in
theorem clear [NumberField K] (v : X → K) : ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · simp
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property

omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)

end

omit [Fintype X] in
theorem IntegralEntries.fits {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : InfinitePlace K => archEu σ v)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (w|σ)
  · exact fun x => (w.val.abv_le_one ⟨v x, h x⟩).trans
      (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
  · simpa [LocalBound, Real.rpow_natCast] using (hc (Set.mem_range_self σ)).trans hn.le

omit [Fintype X] in
theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | inl => simp [LocalBound]
  | inr σ => rw [LocalBound, show (fun _ : X => (1 : K)) = 1 from rfl, archEu_unit, Real.rpow_zero]

theorem LocalBound.pow {t : LocalIndex K} {v : X → K} {a} (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  simpa [tpow] using LocalBound.pi (Y := Fin n) (u := fun _ => v) (b := fun _ => a) (fun _ => h)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
