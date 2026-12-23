-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion

/-!
# Price defects from local approximations
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
set_option maxHeartbeats 50000
variable {K «S» «X» Y} [Field K] [NumberField K] [Places K] [Fintype «X»] [Fintype Y]
/-- One tile paying a discounted bill. -/
structure PriceDefect (p : Price K «S») where
  tile : Obj K «S»
  live : tile ≠ 0
  tests : Finset _
  slope : ℝ
  nonneg : Z slope
  bond {«T» } {I : Type 1}
      f («P» : WeightedPrices K «T» I) (scale err : I → ℝ) :
    (Q i Z scale i) →
    (Q i P.slope i = scale i * slope) →
    (Q i Local x tests P.price i G Obj.map f x ≤ scale i * p x + err i) →
    PowerBound «P» G Obj.map f tile (-1)
      ν i scale i * C F p tile 20 + 2 * err i

variable [Finite «S»] {p : Price K «S»} {L : Layout «S» «X»} {v : «X» → K}
lemma discount_binary (hn : X Raw.of L v obj ≠ 0)
    (hv : IntegralEntries v) {«u» } (hu : tax «u» ≤ -1) {r } (hr : Z r)
    (split : Q t ∃ («w» : Bool → «X» → K) (j : Bool → ℤ),
      v = S i «w» i ∧
      Q i LocalBound t F «w» i («u» t - 1 + j i) ∧
        AtMost p X Raw.of L F «w» i obj
          (p X Raw.of L v obj - 20 - p.width id - r * j i)) :
    Nonempty <| PriceDefect p := by
  choose «w» j eq h using split
  let bit : Obj K «S» := (Raw.label K id <| Fin 2).obj
  refine .intro ⟨_,hn,insert bit <| Finset.univ.image fun a: LocalIndex K × Bool => X Raw.of L G
      «w» a.1 a.2 obj,_,hr,J⟩
  intro «T» I f «P» scale err nn sl low
  refine PowerBound.binary hv (by simp: V L.map f supp ⊆ Set.range f) hu ν t ⟨_,_,eq t,ν i ⟨h ..
      |>.1,μ «k» live J⟩⟩
  have width : V P.price «k» width f ≤ scale «k» * p.width id + err «k»
  exact P.price «k» |>.width_pull .. |>.symm.le.trans <| low «k» bit <| Finset.mem_insert_self ..
  let x := X Raw.of L G «w» t i obj
  change Obj.map f x ≠ 0 at live
  apply (low «k» x <| Finset.mem_insert_of_mem <| Finset.mem_image.mpr
    receipt (t,i) F Finset.mem_univ _ rfl).trans
  rw [sl]
  linarith  [width, mul_le_mul_of_nonneg_left (h .. |>.2 (by
    intro e
    apply live
    rw [e, map_zero] : x ≠ 0)) <| nn «k»]

omit [NumberField K] [Places K] in
lemma cost_other e (h : AtMost p X Raw.of L C v e obj <| p X Raw.of L v obj) :
    p X Raw.of L e obj ≤ p X Raw.of L v obj + p.width id := by
  calc
    _ = p (Raw.of L <| v + -C v e).obj := by simp
    _ ≤ _ := by
      let localVal := v-e
      let localVal' := X Raw.of L localVal obj
      refine (p.add_le L _ _ id <| by simp).trans
        <| add_le_add_left (max_le le_rfl <| p.res (by
    rw [show -localVal = (localVal · * -1) from
      funext k mul_neg_one _ |>.symm]
    exact Layout.res_mul _ <| L.pure_const _ : Obj.Res localVal' _) |>.trans J) _
      by_cases n : localVal' = 0
      rw [n, p.zero]; exact p.nonneg _
      exact h n

open Filter
/-- Height obstruction on a finite site set. -/
def FiniteObstruction K «S» [Field K] [NumberField K] [Places K] (p : Price K «S»)  :=
  ∀ {«X»} [Fintype «X»] L (v : «X» → K),
    v ≠ 0 → IntegralEntries v →
    Q a tax a < 0 → Q δ OVal δ →
      ¬ ∃ᶠ n : ℕ in atTop, Q t E e LocalBound t e M n F a t ∧
        AtMost p X Raw.of F L.pow n C G tpow v n e obj
          M n C F p X Raw.of L v obj δ

lemma eventually_large {c } (hc : OVal c) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [w tendsto_natCast_atTop_atTop.eventually eventually_ge_atTop cap a c] with _ hn
  exact div_le_iff₀ hc |>.mp hn

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K «S» p := by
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
    <| X eventually_large F neg_pos.mpr ha B «M» 3 and
    <| eventually_large F half_pos hd <| 20 + p.width id).exists
  have block  := Raw.of L v |>.power_obj n
  refine ng <| Classical.choice J
  apply discount_binary (block.symm ▸ pow_ne_zero n <| mt Raw.obj_zero.mp hn) F hv.pow n (by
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
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left G sub_le_self _ hd.le <| Nat.cast_nonneg _).trans
    linarith
  | true =>
    simp
    refine mk J low.mono J
    rw [sub_eq_add_neg _]
    refine (fit t |>.pow n |>.add <| he.neg.mono J).mono J
    simp [mul_le_mul_of_nonneg_left]
    grind
    rw [block, p.pow, mul_left_comm _, div_mul_cancel₀ _ hc.ne']
    linarith
