import OAI.M232
import OAI.M233
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Expansion.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Defect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Price defects from local approximations
-/
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
section
variable {«K» «S» «X» Y : Type} [Field «K»] [Fintype «X»] [Fintype Y]

/-- Price bound, required only on nonzero tensors. -/
def AtMost («p» : Price «K» «S») x b   := x ≠ 0 → «p» x ≤ b

variable {«p» : Price «K» «S»} {x b b'}
  {I} [Finite I] {L : Layout «S» «X»} {g : I → «S»}
lemma AtMost.mono (h : AtMost «p» x b) (le : b ≤ b') : AtMost «p» x b' := ν hx h hx |>.trans le

lemma AtMost.prod {x : Y → Obj ..} {b : Y → ℝ} (h : Q i AtMost «p» F x i <| b i) :
    AtMost «p» (∏ i, x i) <| S i b i := ν hn p.prod_le .. K trans Finset.sum_le_sum μ i hi h i <|
        Finset.prod_ne_zero_iff.mp hn i hi

lemma AtMost.pi {n v } {b : Fin n → ℝ}
    (h : Q i AtMost «p» X Raw.of L F v i obj <| b i) :
    AtMost «p» X Raw.of F L.pow n F tpi v obj <| S i b i := by
  change AtMost «p» (Raw.pi ν i Raw.of ..).obj _
  simp_all [ prod]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → «X» → «K»} (h : Q i AtMost «p» X Raw.of L F v i obj b) :
    AtMost «p» (Raw.of L <| S i v i).obj <| b + p.width g * bits Y := by
  intro hn
  obtain ⟨i, hi⟩ : E i (Raw.of ..).obj ≠ 0 := by
    by_contra! he
    exact hn p Raw.obj_zero.mpr Finset.sum_eq_zero μ i _ Raw.obj_zero.mp <| he i
  have : Nonempty Y := .intro i
  obtain ⟨j, hj⟩ := Price.summation «p» L v g hg
  refine hj.trans <| add_le_add_left J _
  by_cases e : X Raw.of L F v j obj = 0
  simpa [e] using p.nonneg _ K trans h i hi
  tauto

lemma tally [DecidableEq Y] {n } (f : Fin n → Y) (j : Y → ℤ) :
    S i j F f i = S y X wordType f y val * j y := by
  rw [← Fintype.sum_fiberwise f]
  apply Finset.sum_congr rfl
  intro
  dsimp  [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  grind

/-- Criterion for getting a bond from binary splittings. The hypothesis
budgets for one bit of summation (width on the pricing side, one on the
size side) per copy. -/
theorem PowerBound.binary [NumberField «K»] [Places «K»]
    {D «P» v «u» a} {b: D → ℝ}: IntegralEntries v → L.supp ⊆ Set.range g → tax «u» ≤ a → (Q t ∃
        («w» :
        Bool → «X» → «K») (j : Bool → ℤ),
      v = S i «w» i ∧
      Q i LocalBound t F «w» i («u» t - 1 + j i) ∧
        Q «k» AtMost F P.price «k» X Raw.of L F «w» i obj
          <| b «k» - V P.price «k» width g - P.slope «k» * j i) →
              PowerBound «P» X Raw.of L v obj a b:= by
  intro hv hg hu split
  intro
  use «X», inferInstance, L, v, .refl _, Fintype.card Bool, ν n
    ⟨hv.pow n, _, by rw [tax_scale]; gcongr, ν t J⟩
  obtain ⟨«w», j, eq, e⟩ := split t
  let := Bool → Fin B n 1
  let wt (r : this)  := ∑ i, (r i).val * j i
  let word (f : Fin n → Bool) := tpi («w» <| f ·)
  refine ⟨this, inferInstance, by rw [two_charge]; simp [this],
    (∑ f : {f // wordType f = ·}, word f.val), wt, ν x J, ν r J⟩
  simp only [tpi_apply, eq, Finset.sum_apply]
  exact Fintype.prod_sum _ |>.trans
    (Fintype.sum_fiberwise ..).symm
  let localVal := {f // wordType f = r}
  have wt_eq (f : localVal) : S i T w j f.val i ℝ = wt r
  rw [← Int.cast_sum, tally, f.property]
  have : bits localVal ≤ n
  rcases isEmpty_or_nonempty localVal
  simp [bits]
  rw [bits_le_iff]
  simpa  using
    Nat.cast_le (α := ℝ).mpr <| Fintype.card_subtype_le (wordType · = r)
  constructor
  have each (f : localVal)  := by
    simpa  [Finset.sum_add_distrib, wt_eq f,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using LocalBound.pi ν i (e <| f.val i).1
  apply LocalBound.sum each |>.mono
  linarith
  intro hn «k»
  have each (f : localVal)  := by
    simpa  [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using AtMost.pi ν i (e
          <| f.val i).2 «k»
  linarith  [AtMost.sum (L.supp_pow n |>.trans hg) each hn, mul_le_mul_of_nonneg_left this <|
      P.price
    «k» |>.width_nonneg g]
end
open Classical
variable {«K» «S» «X» Y} [Field «K»] [NumberField «K»] [Places «K»] [Fintype «X»]

 
/-- One tile paying a discounted bill. -/
structure PriceDefect («p» : Price «K» «S») where
  tile : Obj «K» «S»
  live : tile ≠ 0
  tests : Finset _
  slope : ℝ
  nonneg : Z slope
  bond {«T» } {I : Type 1}
      f («P» : WeightedPrices «K» «T» I) (scale err : I → ℝ) :
    (Q i Z scale i) →
    (Q i P.slope i = scale i * slope) →
    (Q i Local x tests P.price i G Obj.map f x ≤ scale i * «p» x + err i) →
    PowerBound «P» G Obj.map f tile (-1)
      ν i scale i * C F «p» tile 20 + 2 * err i
variable [Finite «S»] {«p» : Price «K» «S»} {L : Layout «S» «X»} {v : «X» → «K»}

lemma discount_binary (hn : X Raw.of L v obj ≠ 0)
    (hv : IntegralEntries v) {«u» } (hu : tax «u» ≤ -1) {r } (hr : Z r)
    (split : Q t ∃ («w» : Bool → «X» → «K») (j : Bool → ℤ),
      v = S i «w» i ∧
      Q i LocalBound t F «w» i («u» t - 1 + j i) ∧
        AtMost «p» X Raw.of L F «w» i obj
          («p» X Raw.of L v obj - 20 - p.width id - r * j i)) :
    Nonempty <| PriceDefect «p» := by
  choose «w» j eq h using split
  let : Obj «K» «S» := (Raw.label «K» id <| Fin 2).obj
  refine .intro ⟨_,hn,insert this <| Finset.univ.image fun a: LocalIndex «K» × Bool => X Raw.of L G
      «w» a.1 a.2 obj,_,hr,J⟩
  intro «T» I f «P» scale err nn sl low
  refine PowerBound.binary hv (by simp: V L.map f supp ⊆ Set.range f) hu ν t ⟨_,_,eq t,ν i ⟨h ..
      |>.1,μ «k» live J⟩⟩
  have : V P.price «k» width f ≤ scale «k» * p.width id + err «k»
  exact P.price «k» |>.width_pull .. |>.symm.le.trans <| low «k» this <| Finset.mem_insert_self ..
  let := X Raw.of L G «w» t i obj
  change Obj.map f this ≠ 0 at live
  apply (low «k» this p Finset.mem_insert_of_mem Finset.mem_image.mpr
    receipt (t,i) F Finset.mem_univ _ rfl).trans
  rw [sl]
  linarith  [ mul_le_mul_of_nonneg_left (h .. |>.2 (by
    intro e
    apply live
    rw [e, map_zero] : this ≠ 0)) <| nn «k»]

omit [NumberField «K»] [Places «K»] in
lemma cost_other e (h : AtMost «p» X Raw.of L C v e obj <| «p» X Raw.of L v obj) :
    «p» X Raw.of L e obj ≤ «p» X Raw.of L v obj + p.width id := by
  calc
    _ = «p» (Raw.of L <| v + -C v e).obj := by simp
    _ ≤ _ := by
      let localVal := v-e
      let := X Raw.of L localVal obj
      refine (p.add_le L _ _ id <| by simp).trans
        <| add_le_add_left (max_le le_rfl <| p.res (by
    rw [show -localVal = _ from
      funext k mul_neg_one _ |>.symm]
    exact Layout.res_mul _ <| L.pure_const _ : Obj.Res this _) |>.trans J) _
      by_cases n : this = 0
      rw [n, p.zero]; exact p.nonneg _
      exact h n
open Filter

/-- Height obstruction on a finite site set. -/
def FiniteObstruction «K» «S» [Field «K»] [NumberField «K»] [Places «K»] («p» : Price «K» «S»)  :=
  ∀ {«X»} [Fintype «X»] L (v : «X» → «K»),
    v ≠ 0 → IntegralEntries v →
    Q a tax a < 0 → Q δ OVal δ →
      ¬ ∃ᶠ n : ℕ in atTop, Q t E e LocalBound t e M n F a t ∧
        AtMost «p» X Raw.of F L.pow n C G tpow v n e obj
          M n C F «p» X Raw.of L v obj δ

lemma eventually_large {c } (hc : OVal c) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [w tendsto_natCast_atTop_atTop.eventually eventually_ge_atTop cap a c] with _ hn
  exact div_le_iff₀ hc |>.mp hn

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect «p» → False) : FiniteObstruction «K» «S» «p» := by
  intro «X» tX L v hn hv a ha δ hd fail
  obtain ⟨«C», hc, fit⟩ : ∃ «C» : ℕ, T 0 ℝ < «C» ∧ Q t LocalBound t v <| a t + «C»
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range ν t b - a t).bddAbove
  obtain ⟨«C», hc⟩ := exists_nat_gt <| max m 0
  use «C», le_max_right .. |>.trans_lt hc, ν t by
    apply hb t |>.mono
    linarith  [hm mk t rfl, le_max_left .. |>.trans hc.le]
  have hr  := div_pos F half_pos hd hc
  obtain ⟨«M», hM⟩ := (eventually_large hr <| 20 + 2 * p.width id).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and_eventually
    <| eventually_large F neg_pos.mpr ha B «M» 3 K and eventually_large F half_pos hd <|
        20 + p.width id).exists
  have  := Raw.of L v |>.power_obj n
  refine ng <| Classical.choice J
  apply discount_binary (this.symm ▸ pow_ne_zero n <| mt Raw.obj_zero.mp hn) F hv.pow n (by
    rw [tax_add, tax_const, tax_scale]
    linarith   : tax (ν t n * a t + B «M» 2) ≤ -1) hr.le
  intro t
  obtain ⟨e, he, low⟩ := choose t
  use ν i if i then tpow v n - e else e, ν i if i then n*«C» else -«M»
  constructor
  simp
  intro i
  cases i with
  | false =>
    simp
    use he.mono <| by linarith
    intro
    apply (cost_other e <| by
      apply low.mono
      rw [this, p.pow]
      exact mul_le_mul_of_nonneg_left G sub_le_self _ hd.le <| Nat.cast_nonneg _).trans
    linarith
  | true =>
    simp
    refine mk J low.mono J
    rw [sub_eq_add_neg _]
    refine (fit t |>.pow n |>.add <| he.neg.mono J).mono J
    simp [mul_le_mul_of_nonneg_left]
    grind
    rw [this, p.pow, mul_left_comm _, div_mul_cancel₀ _ hc.ne']
    linarith
