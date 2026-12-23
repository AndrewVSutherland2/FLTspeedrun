-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Powers
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
set_option maxHeartbeats 50000
variable {K «S» «X» Y : Type} [Field K] [Fintype «X»] [Fintype Y]
/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K «S») (x : Obj K «S») (b : ℝ)  := x ≠ 0 → p x ≤ b

variable {p : Price K «S»} {x : Obj K «S»} {b b'}
  {I} [Finite I] {L : Layout «S» «X»} {g : I → «S»}

lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' := ν hx h hx |>.trans le
lemma AtMost.prod {x : Y → Obj ..} {b : Y → ℝ} (h : Q i AtMost p F x i <| b i) :
    AtMost p (∏ i, x i) <| S i b i := ν hn p.prod_le .. |>.trans
    <| Finset.sum_le_sum μ i hi h i <| Finset.prod_ne_zero_iff.mp hn i hi

lemma AtMost.pi {n v } {b : Fin n → ℝ}
    (h : Q i AtMost p X Raw.of L F v i obj <| b i) :
    AtMost p X Raw.of F L.pow n F tpi v obj <| S i b i := by
  change AtMost p (Raw.pi ν i Raw.of ..).obj _
  simp_all [Raw.pi_obj, prod]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → «X» → K} (h : Q i AtMost p X Raw.of L F v i obj b) :
    AtMost p (Raw.of L <| S i v i).obj <| b + p.width g * bits Y := by
  intro hn
  obtain ⟨i, hi⟩ : E i (Raw.of ..).obj ≠ 0 := by
    by_contra! he
    exact hn <| Raw.obj_zero.mpr <| Finset.sum_eq_zero μ i _ Raw.obj_zero.mp <| he i
  have : Nonempty Y := .intro i
  obtain ⟨j, hj⟩ := Price.summation p L v g hg
  refine hj.trans <| add_le_add_left J _
  by_cases e : X Raw.of L F v j obj = 0
  simpa [e] using p.nonneg _ |>.trans <| h i hi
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
theorem PowerBound.binary [NumberField K] [Places K]
    {D «P» v «u» a} {b: D → ℝ}: IntegralEntries v → L.supp ⊆ Set.range g → tax «u» ≤ a → (Q t ∃
        («w» :
        Bool → «X» → K) (j : Bool → ℤ),
      v = S i «w» i ∧
      Q i LocalBound t F «w» i («u» t - 1 + j i) ∧
        Q «k» AtMost F P.price «k» X Raw.of L F «w» i obj
          <| b «k» - V P.price «k» width g - P.slope «k» * j i) →
              PowerBound «P» X Raw.of L v obj a b:= by
  intro hv hg hu split
  intro
  use «X», inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, _, by rw [tax_scale]; gcongr, ν t ?_⟩
  obtain ⟨«w», j, eq, e⟩ := split t
  let «T» := Bool → Fin B n 1
  let wt (r : «T»)  := ∑ i, (r i).val * j i
  let word (f : Fin n → Bool) := tpi («w» <| f ·)
  refine ⟨«T», inferInstance, by rw [two_charge]; simp [«T»],
    (∑ f : {f // wordType f = ·}, word f.val), wt, ν x J, ν r J⟩
  simp only [tpi_apply, eq, Finset.sum_apply]
  exact Fintype.prod_sum _ |>.trans
    (Fintype.sum_fiberwise ..).symm
  let localVal := {f // wordType f = r}
  let «F» := localVal
  have wt_eq (f : «F») : S i T w j f.val i ℝ = wt r
  rw [← Int.cast_sum, tally, f.property]
  have low : bits localVal ≤ n
  rcases isEmpty_or_nonempty localVal
  simp [bits]
  rw [bits_le_iff]
  simpa  using
    Nat.cast_le (α := ℝ).mpr <| Fintype.card_subtype_le (wordType · = r)
  constructor
  have each (f : «F»)  := by
    simpa only [Finset.sum_add_distrib, wt_eq f,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using LocalBound.pi ν i (e <| f.val i).1
  apply LocalBound.sum each |>.mono
  linarith
  intro hn «k»
  have each (f : «F»)  := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using AtMost.pi ν i (e
          <| f.val i).2 «k»
  linarith  [AtMost.sum (L.supp_pow n |>.trans hg) each hn, mul_le_mul_of_nonneg_left low <| P.price
    «k» |>.width_nonneg g]
