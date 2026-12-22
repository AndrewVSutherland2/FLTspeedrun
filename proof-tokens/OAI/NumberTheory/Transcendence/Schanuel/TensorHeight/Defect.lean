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
variable {K S X Y : Type} [Field K] [NumberField K] [Places K] [Fintype X] [Fintype Y]
/-- One tile paying a discounted bill. -/
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset _
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T } {I : Type 1}
      f (P : WeightedPrices K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      fun i => scale i * (p tile - 20) + 2 * err i

variable [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}
lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u } (hu : tax u ≤ -1) {r } (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L <| w i).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty <| PriceDefect p := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id <| Fin 2).obj
  refine .intro ⟨_, hn, insert bit <| Finset.univ.image fun a : LocalIndex K × Bool => (Raw.of L <|
    w a.1 a.2).obj, _, hr, ?_⟩
  intro T I f P scale err nn sl low
  refine PowerBound.binary hv (by simp : (L.map f).supp ⊆ Set.range f) hu fun t => ⟨_, _, eq t, fun
    i =>
    ⟨(h ..).1, fun k live => ?_⟩⟩
  have width : (P.price k).width f ≤ scale k * p.width id + err k
  exact ((P.price k).width_pull ..).symm.le.trans <| low k bit <| Finset.mem_insert_self ..
  let x := (Raw.of L <| w t i).obj
  change Obj.map f x ≠ 0 at live
  apply (low k x <| Finset.mem_insert_of_mem <| Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩).trans
  rw [sl]
  linarith  [width, mul_le_mul_of_nonneg_left ((h ..).2 (fun e => by
    apply live
    rw [e, map_zero] : x ≠ 0)) <| nn k]

omit [NumberField K] [Places K] in
lemma cost_other e (h : AtMost p (Raw.of L <| v-e).obj <| p (Raw.of L v).obj) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  calc
    _ = p (Raw.of L <| v + -(v-e)).obj := by simp
    _ ≤ _ := by
      refine (p.add_le L _ _ id <| by simp).trans
        <| add_le_add_left (max_le le_rfl <| (p.res (by
    rw [show -(v-e) = fun i => (v-e) i * -1 from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ <| L.pure_const _ : Obj.Res (Raw.of L <| v-e).obj _)).trans ?_) _
      by_cases n : (Raw.of L <| v-e).obj = 0
      rw [n, p.zero]; exact p.nonneg _
      exact h n

open Filter
/-- Height obstruction on a finite site set. -/
def FiniteObstruction K S [Field K] [NumberField K] [Places K] (p : Price K S)  :=
  ∀ {X} [Fintype X] L (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ a, tax a < 0 → ∀ δ , 0 < δ →
      ¬ ∃ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) <| tpow v n - e).obj
          (n * (p (Raw.of L v).obj - δ))

lemma eventually_large {c } (hc : 0 < c) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    <| eventually_ge_atTop <| a / c] with _ hn
  exact (div_le_iff₀ hc).mp hn

omit [Fintype X] in
theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v <| a t + C := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range fun t => b - a t).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt <| max m 0
  use C, (le_max_right ..).trans_lt hc, fun t => by
    apply (hb t).mono
    linarith  [hm ⟨t,rfl⟩, (le_max_left ..).trans hc.le]

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  have hr  := div_pos (half_pos hd) hc
  obtain ⟨M, hM⟩ := (eventually_large hr <| 20 + 2 * p.width id).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and_eventually
    <| (eventually_large (neg_pos.mpr ha) <| M+3).and
    <| eventually_large (half_pos hd) <| 20 + p.width id).exists
  have block  := (Raw.of L v).power_obj n
  refine ng <| Classical.choice ?_
  apply discount_binary (block.symm ▸ pow_ne_zero n <| mt Raw.obj_zero.mp hn) (hv.pow n) (by
    rw [tax_add, tax_const, tax_scale]
    linarith   : tax (fun t => n * a t + (M+2)) ≤ -1) hr.le
  intro t
  obtain ⟨e, he, low⟩ := choose t
  use fun i => if i then tpow v n - e else e, fun i => if i then n*C else -M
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
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) <| Nat.cast_nonneg _).trans
    linarith  
  | true =>
    simp
    refine ⟨?_, low.mono ?_⟩
    rw [sub_eq_add_neg _]
    refine (((fit t).pow n).add <| he.neg.mono ?_).mono ?_
    simp [mul_le_mul_of_nonneg_left]
    grind
    rw [block, p.pow, mul_left_comm _, div_mul_cancel₀ _ hc.ne']
    linarith  
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
