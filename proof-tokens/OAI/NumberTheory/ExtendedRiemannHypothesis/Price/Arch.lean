-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.Arith.Place.Defs
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot : WithBot ℝ → ℝ := WithBot.recBotCoe 0 Real.exp

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ)  := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I } [Fintype I] («w» : ℝ) (c : I → WithBot ℝ)  :=
  if «w» = 0 then Finset.univ.sup c else
    scaleBot «w» <| logBot <| S i expBot (scaleBot «w»⁻¹ <| c i)

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {«S» «X» K : Type} [Zero K] {I : Type*} (s : Finset «S»)
    (L : Layout «S» «X») («T» : I → «X» → K)  :=
  Local a s ∀ i j x y, L.rel a x y → «T» i x ≠ 0 → «T» j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice «S» {K } [Field K] (v : AbsoluteValue K ℝ) where
  val {«X» } [Finite «X»] L : («X» → K) → WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {«X» } [Finite «X»] {L : Layout «S» «X»} {«T» : «X» → K} :
    val L «T» = ⊥ ↔ «T» = 0
  val_tmul {«X» Y } [Finite «X»] [Finite Y]
      (L : Layout «S» «X») («M» : Layout «S» Y) «T» U :
    val F L.prod «M» G tmul «T» U = val L «T» + val «M» U
  val_smul {«X» } [Finite «X»] (L : Layout «S» «X») c «T» :
    val L (c • «T») = logBot F v c + val L «T»
  mono_kernel {«X» Y } [Fintype «X»] [Finite Y]
      {L «M» «T» U}
      {f : «X» × Y → K} (hf : L.prod «M» |>.Pure f) (hi : Q i v F f i ≤ 1)
      (h : Q y U y = S x «T» x * f (x,y)) :
    val «M» U ≤ val L «T»

/-- Price on an arbitrary site type. -/
structure Price {«S» K } [Field K] («W» : Finset «S» → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice «S» v where
  width_nonneg s : s.Nonempty → Z «W» s
  width_singleton a : «W» {a} = 0
  direct {«X» I : Type} [Finite «X»] [Fintype I] {s : Finset «S»} {L : Layout ..}
      {«T» : I → «X» → K} : s.Nonempty → L.supp ⊆ s → IsBlock s L «T» → val L (S i «T» i) = soft
          F «W» s ν i val L <| «T» i

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {«S» K «X» } [Field K] {v : AbsoluteValue K ℝ}
    («P»: FlexPrice «S» v) [Finite «X»] (L: Layout «S» «X») («T»: «X» → K):= P.val L «T» |>.unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K } [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

/-- Trivial absolute value of a field. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

/-- Cold plane price, homogeneous in position. -/
structure ColdPrice K [Field K] extends Price Flat.width <| trivAV K where
  hom {«X»} [Finite «X»] (L: Layout Plane «X») «T» {a}: OVal a → val (L.map (a • ·)) «T»
      = scaleBot a
      G val L «T»

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

variable {«S» K «X» Y «Z»} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply x : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x } (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx
lemma trivAV_le_one x : trivAV K x ≤ 1 := by
  simp  [trivAV_apply]; split <;> simp

lemma trivAV_ultra K [Field K] : IsNonarchimedean <| trivAV K := by
  intro x y
  by_cases hx : x = 0
  simp [hx]
  exact trivAV_le_one _ |>.trans <| trivAV_eq_one hx |>.symm.le.trans <| le_max_left ..

namespace FlexPrice
variable («P» : FlexPrice «S» v)
section
variable [Finite «X»] [Finite Y]
section
variable (L : Layout «S» «X»)
@[simp]
lemma val_zero : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero : P.real L 0 = 0 := by simp [real]
lemma val_eq_real L {«T» : «X» → K} (hT : «T» ≠ 0) : P.val L «T» = ↑ G P.real L «T» :=
  WithBot.unbotD_eq_iff.mp rfl |>.resolve_right
    ν h hT <| P.val_eq_bot.mp h.1

lemma val_le_real «T» : P.val L «T» ≤ ↑ G P.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | h
  simp
  rw [P.val_eq_real L h]
end

section
variable {L «M» «T» U } {f : Y → «X»}
lemma val_le_of_pull_mul
    {g } : M.Local L f → M.Pure g → (Q y v F g y ≤ 1) → (Q y U y = «T» F f y * g y) →
        P.val «M» U ≤ P.val L «T» :=
  by
  intro hf hg hi h
  let := Fintype.ofFinite «X»
  apply w P.mono_kernel V hg.pull F L.local_snd «M» mul G Layout.pure_eq F L.local_fst «M» w
      hf.comp L.local_snd «M»
  grind
  simp [h]

lemma val_le_of_pull : M.Local L f → (Q y U y = «T» F f y) → P.val «M» U
    ≤ P.val L «T» :=
  by
  intro hf h
  apply P.val_le_of_pull_mul hf <| M.pure_const 1
  simp
  simpa
end

lemma val_pull_le {L «M» } «T» {f : Y → «X»} (hf : M.Local L f) :
    P.val «M» («T» ∘ f) ≤ P.val L «T» := P.val_le_of_pull hf k rfl
lemma val_equiv {L «M» «T» U } (e : «X» ≃ Y)
    (he : L.Local «M» e) (h : Q x «T» x = U F e x) : P.val L «T» = P.val «M» U :=
  le_antisymm G P.val_le_of_pull he h
    <| P.val_le_of_pull he.symm ν y by rw [h, e.apply_symm_apply]

variable (L «T») (e : Y ≃ «X»)
lemma val_comap : P.val F L.comap e («T» ∘ e) = P.val L «T» :=
  P.val_equiv e F L.local_comap e k rfl
lemma real_comap :
    P.real F L.comap e («T» ∘ e) = P.real L «T» := by rw [real, val_comap]; rfl
end

lemma val_le_of_push [Fintype «X»] [Finite Y] [DecidableEq Y]
    {L «M» «T» U } {f : «X» → Y} : L.Local «M» f → (Q y U y = S x if f x = y then «T» x else 0) →
        P.val «M» U ≤ P.val L «T» :=
  by
  intro hf h
  apply P.mono_kernel <| Layout.pure_eq w hf.comp L.local_fst «M» <| L.local_snd «M»
  intro; split <;> simp
  simp [h]

section
variable [Finite «X»]
lemma val_contract_le [Fintype Y] L «M» («T» : «X» × Y → K) :
    P.val L (ν x S y «T» (x,y)) ≤ P.val F L.prod «M» «T» := by
  let := Fintype.ofFinite «X»
  apply P.val_le_of_push <| L.local_fst «M»
  intro
  rw [Fintype.sum_prod_type, Finset.sum_comm ]
  simp

/-- A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite Y] [Fintype «Z»]
    {L «M» } N {«T» U }
    (f: Y × «Z» → «X») g : V M.prod N «Local» L f → V M.prod N Pure g → (Q i v F g i ≤ 1) → (Q y U y
        = S z «T» F f (y,z) * g (y,z)) → P.val «M» U ≤ P.val L «T» :=
  fun hf hg hi h => funext h ▸
      (P.val_contract_le ..).trans
    (P.val_le_of_pull_mul hf hg hi k rfl)
end

section
variable [Finite «X»]
section
variable (L : Layout «S» «X»)
lemma val_one [Nonempty «X»] : P.val L (k 1) = 0 := by
  let «T» : «X» → K := k 1
  change P.val L «T» = 0
  have hT : «T» ≠ 0 := one_ne_zero
  have h : P.val _ G tmul «T» «T» = P.val .. :=
    le_antisymm
      (P.val_le_of_pull F L.local_fst L k mul_one _)
      <| P.val_le_of_pull F L.local_id.prod L.local_id k V mul_one _ symm
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  simp [P.val_eq_real L hT, add_eq_left.mp h]

lemma val_const c [Nonempty «X»] : P.val L (k c) = logBot F v c := by
  rw [show (k c) = c • k 1 from funext k mul_one _ |>.symm,
    P.val_smul, P.val_one, add_zero]
end

lemma entry_le_val L «T» (x : «X») : logBot w v «T» x ≤ P.val L «T» := by
  have : Nonempty «X» := .intro x
  rw [← P.val_const L]
  exact P.val_pull_le «T» <| L.local_const L x

/-- Equality in the entry bound for simple tensors, at any maximizing entry. -/
lemma val_pure {L «T» } (hT : L.Pure «T») (x : «X») (hx : Q y v F «T» y ≤ v F «T» x) :
    P.val L «T» = logBot w v «T» x := by
  apply le_antisymm _ <| P.entry_le_val ..
  have : Nonempty «X» := .intro x
  by_cases hz : «T» x = 0
  exact (P.val_eq_bot.mpr <| funext ν y v.eq_zero.mp <| le_antisymm (by simpa [hz] using hx y)
      <| v.nonneg _).le.trans bot_le
  rw [← P.val_const L]
  apply P.val_le_of_pull_mul L.local_id <| L.pure_const («T» x)⁻¹ |>.mul hT
  intro y
  simpa   using V inv_mul_le_iff₀ F v.pos hz mpr <| by simpa using hx y
  grind

lemma val_delta [DecidableEq «X»] L (x : «X») :
    P.val L (if · = x then 1 else 0) = 0 := by
  refine P.val_pure G Layout.pure_eq L.local_id G L.local_const L x x J |>.trans J
  intro y; by_cases h : y = x <;> simp [h]
  simp [logBot]

/-- Price at total collapse. -/
lemma val_atom a «T» x: (Q y v F «T» y ≤ v F «T» x) → P.val G Layout.atom a «X» «T»
    = logBot w v «T» x :=
  P.val_pure X Layout.at_atom a «T» pure x
end

lemma val_tpi {I } [Fintype I] {A : I → Type} [Q i Finite <| A i]
    (L : Q i Layout «S» <| A i) «T» : P.val F Layout.pi L F tpi «T» = S i P.val F L i F «T» i := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  simpa [show tpi «T» = k 1 from funext _] using P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne,
    ← val_tpi,
    ← P.val_tmul]
  refine P.val_equiv Res Equiv.piSplitAt
    (fun _ _ _ h => ⟨h i, (h ·)⟩)
    ν x Fintype.prod_eq_mul_prod_subtype_ne ..
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt  (· rfl)

lemma val_tpow [Finite «X»] (L : Layout «S» «X») «T» n :
    P.val F L.pow n G tpow «T» n = n • P.val L «T» := by simp [Layout.pow, tpow, val_tpi]
end FlexPrice

section
variable {«T» : «X» → K}
lemma tmul_ne_zero {U : Y → K} : «T» ≠ 0 → U ≠ 0 → tmul «T» U ≠ 0 := by
  intro hT hU
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr mk (x,y) mul_ne_zero hx hy

lemma tpi_ne_zero {I } [Fintype I] {«X» : I → Type} {«T» : Q i «X» i → K}
    (h : Q i «T» i ≠ 0) : tpi «T» ≠ 0 := by
  choose x hx using (Function.ne_iff.mp <| h ·)
  exact Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr μ i _ hx i

lemma tpow_ne_zero (hT : «T» ≠ 0) n : tpow «T» n ≠ 0 := tpi_ne_zero k hT
end

namespace FlexPrice
variable («P» : FlexPrice «S» v)
lemma real_tmul [Finite «X»] [Finite Y] (L : Layout «S» «X») («M» : Layout «S» Y)
    {«T» U} : «T» ≠ 0 → U ≠ 0 → P.real F L.prod «M» G tmul «T» U = P.real L «T» + P.real «M» U := by
  intro hT hU
  rw [← WithBot.coe_eq_coe, ← P.val_eq_real _ <| tmul_ne_zero hT hU,
    WithBot.coe_add, ← P.val_eq_real _ hT, ← P.val_eq_real _ hU, P.val_tmul]

lemma real_tpi {I } [Fintype I] {A : I → Type} [Q i Finite <| A i]
    L {«T» : Q i A i → K} (hT : Q i «T» i ≠ 0) :
    P.real F Layout.pi L F tpi «T» = S i P.real F L i F «T» i := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ <| tpi_ne_zero hT, P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl μ i _ P.val_eq_real _ <| hT i
end FlexPrice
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

open OAI.NumberTheory.Transcendence Tensor Arith NumberField
variable {K : Type} [Field K]
namespace Price
/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

/-- Euclidean magnitude at an infinite place. -/
def archEu {«X» : Type} (v : InfinitePlace K) («T» : «X» → K)  := Real.sqrt <| ∑ᶠ x, v F «T» x ^ 2

variable {«X» Y I : Type}
section
variable (v)
section
variable («T» : «X» → K)
lemma archEu_nonneg : Z archEu v «T» := Real.sqrt_nonneg _

@[simp] lemma archEu_neg : archEu v (-«T») = archEu v «T» := by
  simp [archEu, InfinitePlace.coe_apply]
end

lemma archEu_unit [Unique «X»] : archEu v (1 : «X» → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]

variable [Finite «X»]
lemma archEu_pos {«T» : «X» → K} : «T» ≠ 0 → OVal archEu v «T» := by
  intro h
  let := Fintype.ofFinite «X»
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (μ _ _ sq_nonneg _)
    receipt x F Finset.mem_univ _ pow_pos F InfinitePlace.pos_iff.mpr hx _

lemma archEu_sum_le s («T» : I → «X» → K) :
    archEu v (∑ i ∈ s, «T» i) ≤ ∑ i ∈ s, archEu v F «T» i := by
  have auxLemma [Fintype «X»] σ («T» : «X» → K) :
    archEu F .«mk» σ «T» = ‖WithLp.toLp 2 <| σ ∘ «T»‖
  simp [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  let := Fintype.ofFinite «X»
  rw [← v.mk_embedding]
  simp_rw [auxLemma, (by
    ext; simp  : v.embedding ∘ ∑ i ∈ s, «T» i = ∑ i ∈ s, v.embedding ∘ «T» i), WithLp.toLp_sum]
  exact norm_sum_le ..

lemma archEu_tmul [Finite Y] («T» : «X» → K) (U : Y → K) :
    archEu v G tmul «T» U = archEu v «T» * archEu v U := by
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul <| by positivity]

lemma archEu_tpi [Fintype I] {A : I → Type} [Q i Finite <| A i] («T» : Q i A i → K) :
    archEu v F tpi «T» = ∏ i, archEu v F «T» i := by
  classical
  let := (Fintype.ofFinite <| A ·)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ μ _ _ by positivity, Fintype.prod_sum]
  simp only [Finset.prod_pow]

lemma archEu_tpow («T» : «X» → K) n :
    archEu v G tpow «T» n = archEu v «T» ^ n := by simp [tpow, archEu_tpi]
end

variable [NumberField K]
/-- The archimedean contribution to the product formula inequality (before
multiplication by the thermal parameter). -/
def arch {«X» } («T» : «X» → K)  := S v V Place.inf v weight * Real.log G archEu v «T»
lemma arch_unit [Unique «X»] : arch (1 : «X» → K) = 0 := by simp [arch, archEu_unit]
lemma arch_tmul [Finite «X»] [Finite Y] {«T»: «X» → K} {U: Y → K}: «T» ≠ 0 → U ≠ 0 →
    arch G tmul «T» U
    = arch «T» + arch U :=
  by
  intro hT hU
  unfold arch
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [archEu_tmul, Real.log_mul X archEu_pos v hT ne' X archEu_pos v hU ne', mul_add]
end Price

variable [NumberField K]
variable {A} [Field A]
namespace ColdPrice
/-- A thermal sample above a fixed place of K.
`av` is the valuation *with* the parameter included. -/
structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map x : av F i x = v.abv x ^ t
  upper {«X» } [Finite «X»] L {«T» : «X» → A} : (Q x av F «T» x ≤ 1) → price.val L «T» ≤ H.val L «T»

variable (H : ColdPrice A)
/-- Product formula for one number field. -/
def ProductFormulaAt (i : K →+* A)  :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → K},
    «T» ≠ 0 → (Q x IsIntegral ℤ <| «T» x) →
    ∀ (s : Finset <| FinPlace K) {t }, OVal t →
    ∃ «P» : ∀ v : s, Sample H i t v,
      Z S v v.val.place.weight * ((«P» v).price.real L (i ∘ «T») - H.real L (i ∘ «T»)) +
        t * Price.arch «T»

/-- Product formula for every number field. -/
def ProductFormula :=
  ∀ {«F» } [Field «F»] [NumberField «F»] (i : «F» →+* A), ProductFormulaAt H i
end ColdPrice

def Price.LocalProductFormula  :=
  ∀ «F» [Field «F»] [NumberField «F»],
    ∃ H : ColdPrice «F», H.ProductFormulaAt <| RingHom.id «F»
