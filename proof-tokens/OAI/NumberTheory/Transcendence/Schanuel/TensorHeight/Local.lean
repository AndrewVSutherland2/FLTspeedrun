-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch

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

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Arith NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open scoped Classical
/-- The finite places under consideration for the current height estimate. -/
class Places (K : Type) [Field K] [NumberField K] where
  selected : Finset <| FinPlace K
abbrev LocalIndex K [Field K] [NumberField K] [p : Places K] :=
  ↥p.selected ⊕ InfinitePlace K

variable {K} [Field K] [NumberField K] [p : Places K]
def place : LocalIndex K → Place K := Sum.elim (·.val.place) Place.inf

section
variable («u» : LocalIndex K → ℝ)
/-- Weighted mean on the selected places. -/
def tax :=
  (S t V place t weight * «u» t) / ∑ t : LocalIndex K, V place t weight
lemma total_pos : OVal ∑ t : LocalIndex K, V place t weight :=
  Finset.sum_pos (μ t _ place t |>.weight_pos) Finset.univ_nonempty
theorem tax_const x : tax (K:=K) (k x) = x := by
  rw [tax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ total_pos.ne']

theorem tax_add («u» v : LocalIndex K → ℝ) : tax (ν t «u» t + v t) = tax «u» + tax v := by
  simp only [tax, mul_add, Finset.sum_add_distrib, add_div]

theorem tax_scale c («u» : LocalIndex K → ℝ) : tax (c * «u» ·) = c * tax «u» := by
  simp only [tax, mul_left_comm .., ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff : tax «u» < 0 ↔ S t V place t weight * «u» t < 0 := by
  rw [tax, div_lt_iff₀ total_pos, zero_mul]
end

theorem exit_zero «u» (x : K) : IsIntegral ℤ x → tax «u» < 0 → (Q t V place t abv x ≤ 2 ^ «u» t) → x
    = 0 :=
  by
  intro hi hu h
  by_contra hx
  let g (v : Place K) := v.weight * Real.log F v.abv x
  have hg : Function.HasFiniteSupport g
  apply Place.hasFiniteMulSupport hx |>.subset
  intro v hv e
  apply hv
  simp [g, e]
  have neg:= mul_neg_of_neg_of_pos (tax_neg_iff «u» |>.mp hu) <| Real.log_pos
      (by norm_num: T 1 ℝ <2)
  rw [Finset.sum_mul] at neg
  refine neg.not_ge <| (by
    have eq  := Place.product_formula x
    rw [Place.finsum_split hg, add_comm] at eq
    rw [← eq, Fintype.sum_sum_type]
    apply add_le_add_left
    rw [finsum_eq_sum_of_support_subset _
      μ v hv Finset.mem_union.mpr <| .inr <| hg.fun_comp_of_injective
        Place.fin_injective |>.mem_toFinset.mpr hv]
    let localVal := ∑ v : p.selected, g v.val.place
    change _ ≤ localVal
    have e : localVal = ∑ v ∈ p.selected, g _ :=
      Finset.sum_attach p.selected ν v g _
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_left
    intro v _ _
    exact mul_nonpos_of_nonneg_of_nonpos V Place.weight_pos _ le
      <| Real.log_nonpos F v.abv.nonneg _ <| v.abv_le_one ⟨x,hi⟩ : Z S t g F place t).trans <|
        Finset.sum_le_sum μ t _ J
  have b := Real.log_le_log (place t |>.abv.pos hx) <| h t
  rw [Real.log_rpow <| by norm_num] at b
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (place t).weight_pos.le

variable {«X» Y : Type} [Fintype «X»] [Fintype Y]
theorem two_add (a b : ℝ) : T 2 ℝ ^ B a b = eK a * eK b := Real.rpow_add (by norm_num) ..
theorem two_mono {a b : ℝ} : a ≤ b → T 2 ℝ ^ a ≤ eK b :=
  Real.rpow_le_rpow_of_exponent_le <| by norm_num

omit p in
lemma finite_sum (v : FinPlace K) {I : Type} [Fintype I] {f : I → K} {r : ℝ}
    (h : Q i v.abv F f i ≤ eK r) : v.abv (S i f i) ≤ eK r := by
  rcases isEmpty_or_nonempty I
  simp; positivity
  obtain ⟨i, _, hi⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f Finset.univ_nonempty
  exact hi.trans <| h i

/-- Supremum at finite places and Frobenius norm at infinity. -/
def LocalBound (t : LocalIndex K) (v : «X» → K) (a : ℝ)  :=
  match t with
  | .inl «w» => Q x w.val.abv F v x ≤ eK a
  | .inr σ => archEu σ v ≤ eK a

namespace LocalBound
variable {t : LocalIndex K} {a b : ℝ} {v «w» : «X» → K}
theorem arch_iff σ :
    LocalBound F .inr σ v a ↔ S x ‖σ.embedding <| v x‖ ^ 2 ≤ eK a ^ 2 := by
  simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, InfinitePlace.norm_embedding_eq]
  rw [Real.sqrt_le_iff, and_iff_right <| by positivity]

section
variable (h : LocalBound t v a)
include h
omit [Fintype «X»] in
theorem neg : LocalBound t (-v) a := by
  cases t with
  | inl
  | inr => simpa [LocalBound]

omit [Fintype «X»] in
theorem mono (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | inl => exact ν x h x |>.trans <| two_mono e
  | inr => exact le_trans h <| two_mono e

theorem comap (e : Y ≃ «X») : LocalBound t (v ∘ e) a := by
  cases t with
  | inl => exact ν y h _
  | inr =>
    simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
end

theorem entry {σ } (h : LocalBound F .inr σ v a) x :
    ‖σ.embedding <| v x‖ ≤ eK a :=
  by
  apply le_of_sq_le_sq <| X Finset.single_le_sum (μ _ _ sq_nonneg _) F Finset.mem_univ x trans
      <| arch_iff _ |>.mp h
  positivity

theorem prod {«u»: Y → K}: LocalBound t v a → LocalBound t «u» b →
    LocalBound t G tmul v «u» B a b:= by
  intro h «k»
  cases t with
  | inl «w» =>
    intro
    rw [tmul_apply, map_mul, two_add]
    apply mul_le_mul F h _ F «k» _ <| w.val.abv.nonneg _
    positivity
  | inr  =>
    rw [LocalBound, archEu_tmul, two_add]
    apply mul_le_mul h «k» <| archEu_nonneg ..
    positivity

theorem sum {«u» : Y → «X» → K} (h : Q y LocalBound t F «u» y a) :
    LocalBound t (S y «u» y) <| a + bits Y := by
  cases t with
  | inl  =>
    intro x
    rw [Finset.sum_apply]
    exact finite_sum _ ν y h .. |>.trans <| two_mono <| le_add_of_nonneg_right <| bits_nonneg _
  | inr  =>
    refine archEu_sum_le .. |>.trans <| (Finset.sum_le_sum μ y _ h y).trans J
    rw [Finset.sum_const, nsmul_eq_mul, two_add, mul_comm]
    apply mul_le_mul_of_nonneg_left <| card_le_rpow_bits _
    positivity

theorem add : LocalBound t v a → LocalBound t «w» a → LocalBound t B v «w» u a := by
  intro h «k»
  simpa using sum («u» := fun i : Bool => if i then v else «w») ν i by cases i <;> simp [h,«k»]

theorem pi [DecidableEq Y] {«u» : Y → «X» → K} {b : Y → ℝ}
    (h : Q y LocalBound t F «u» y <| b y) : LocalBound t F tpi «u» <| S y b y := by
  cases t with
  | inl «w» =>
    intro
    rw [tpi_apply, map_prod, Real.rpow_sum_of_pos <| by norm_num]
    exact Finset.prod_le_prod₀ (μ _ _ w.val.abv.nonneg _) μ y _ h ..
  | inr  =>
    rw [LocalBound, archEu_tpi, Real.rpow_sum_of_pos <| by norm_num]
    exact Finset.prod_le_prod₀ (μ _ _ archEu_nonneg ..) μ y _ h y
end LocalBound

section
omit [NumberField K] p
/-- Integral throughout. -/
def IntegralEntries (v : «X» → K) := Q x IsIntegral ℤ <| v x

variable {v : «X» → K}
omit [Fintype «X»] [Fintype Y] in
lemma IntegralEntries.prod {«u» : Y → K} : IntegralEntries v → IntegralEntries «u» →
    IntegralEntries G tmul v «u» :=
  names h «k» _ h _ |>.mul <| «k» _
lemma solid_dot {v «w» : «X» → K} : IntegralEntries v → IntegralEntries «w» → IsIntegral ℤ (S x v x
    * «w» x) :=
  μ h «k» IsIntegral.sum _ μ x _ h x |>.mul <| «k» x

open NumberField in
theorem clear [NumberField K] (v : «X» → K) : ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    w nonZeroDivisors RingOfIntegers K v
  refine receipt W algebraMap _ K b.val J ν x J
  simp
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  obtain ⟨y, hy⟩ := h x
  exact hy ▸ y.property

omit [Fintype «X»] in
theorem IntegralEntries.pow (h : IntegralEntries v) n :
    IntegralEntries <| tpow v n := k IsIntegral.prod _ μ _ _ h _
end

omit [Fintype «X»] in
theorem IntegralEntries.fits {v : «X» → K} : IntegralEntries v → E a Q t LocalBound t v a := by
  intro h
  obtain ⟨c, hc⟩ := Set.finite_range (archEu · v) |>.bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : T 1 ℝ <2)
  use n
  rintro («w»|σ)
  exact ν x w.val.abv_le_one ⟨_, h x⟩ |>.trans
    <| Real.one_le_rpow (by norm_num) <| Nat.cast_nonneg _
  simpa [LocalBound] using V hc F Set.mem_range_self σ trans hn.le

omit [Fintype «X»] in
theorem LocalBound.unit [Unique «X»] (t : LocalIndex K) : LocalBound t (fun _ : «X» => 1) 0 := by
  cases t with
  | inl => simp [LocalBound]
  | inr  => rw [LocalBound, show (k T 1 K) = 1 from rfl, archEu_unit, Real.rpow_zero]

theorem LocalBound.pow {t } {v : «X» → K} {a} (h : LocalBound t v a) n :
    LocalBound t G tpow v n <| n * a := by
  simpa  using LocalBound.pi (Y := Fin n)   k h
