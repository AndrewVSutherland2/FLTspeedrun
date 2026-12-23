-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.PowerBody
import OAI.NumberTheory.Beal.Degree.LegSum

noncomputable section

namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology
variable {m n : ℕ}
/-- Total degree of a word. -/
def degree («w» : Fin n → Fin m) : Fin <| u M n m  :=
  mk _ Nat.lt_add_one_of_le <| by
    simpa using Finset.sum_le_sum (s := Finset.univ) μ i _ «w» i |>.isLt.le

/-- Fixed-total-degree slice. -/
abbrev Slice m n D := {«w» : Fin n → Fin m // degree «w» = D}
theorem sum_val {D} («w» : Slice m n D) : S i V w.val i val = D.val := congrArg Fin.val w.property

theorem slow a (h : ∀ n : ℕ, a^n ≤ n*m + T 1 ℝ) : a ≤ 1 := by
  by_contra! ha
  exact not_le_of_gt zero_lt_one <| ge_of_tendsto' (by
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using tendsto_pow_const_div_const_pow_of_one_lt 1 ha |>.mul_const _ |>.add <|
        tendsto_pow_const_div_const_pow_of_one_lt 0 ha) ν n (one_le_div <| by positivity).mpr <| h n

/-- Slice estimate implies sharp lower bound. -/
theorem lower {d s t } : OVal d → OVal s → OVal m → (∀ n D [Nonempty <| Slice m n D],
      d * log F Nat.card W Slice m n D ≤ n*t + D.val*s) → boseCost d s - boseCost d M m s ≤ t := by
  have auxLemma n s d :
    (∑ j : Fin m, exp (-M j.val s / d)) ^ n =
      S D Nat.card W Slice m n D * exp (-M D.val s / d)
  have e := Fintype.prod_sum fun (_ : Fin n) T j F Fin m =>
    exp <| -M j.val s / d
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [e, ← Fintype.sum_fiberwise degree]
  apply Finset.sum_congr rfl
  intro D _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro «w» _
  rw [← exp_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Nat.cast_sum, sum_val]
  intro hd hs hm h
  have := NeZero.mk hm.ne'
  rw [boseCost_sub_nat hd.le hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← le_div_iff₀ hd,
      log_le_iff_le_exp <| Finset.sum_pos (μ _ _ exp_pos _) Finset.univ_nonempty,
    ← div_le_one <| exp_pos _]
  apply slow (m := m)
  intro n
  rw [div_pow, auxLemma, div_le_iff₀ <| by positivity, ← exp_nat_mul]
  calc
    _ ≤ S _ exp M n cap t d := by
      apply Finset.sum_le_sum
      intro D _
      rcases isEmpty_or_nonempty <| Slice m n D
      simpa   using by positivity
      have hc : T 0 ℝ < Nat.card W Slice m n D
      exact_mod_cast Nat.card_pos
      rw [← log_le_iff_le_exp <| by positivity,
        log_mul hc.ne' <| by simp, log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
        ← sub_div, le_div_iff₀ hd]
      grind
    _ = _ := by simp

open Cone Finset
variable {L : PriceModel} {«X» D : Type} {«M» : Leg L «X»}
variable {s}
theorem rescue_of_spikes [Costs] [Finite «X»] c
    (h : Q «w» ∃ g ∈ M.space, L.av F g «w» = exp (-s) ∧ ∀ v ≠ «w», g v = 0) :
    Body.tap L c id |>.FrameLE F M.atSite c s := by
  choose g hg hnorm hzero using h
  have hne «w» : g «w» «w» ≠ 0
  apply L.av.pos_iff.mp
  rw [hnorm]; positivity
  suffices hp : Local f (Leg.tap ..).space L.scl s • f ∈ M.space by
    simpa using Costs.leg_discount c _ F L.scl_ne_zero s hp
  intro f hf
  let a «w» := L.scl s / g «w» «w» * f «w»
  have ha «w» : L.av F a «w» ≤ 1
  simpa [a, hnorm] using L.core.mem_int.mp <| Leg.mem_tap.mp hf |>.1 «w»
  let := Fintype.ofFinite «X»
  exact (by
    funext v
    rw [Finset.sum_apply, sum_eq_single_of_mem v <| mem_univ _]
    simp
    rw [mul_right_comm .., div_mul_cancel₀ _ <| hne v]
    grind [Pi.smul_apply,smul_zero]: L.scl s • f
        = S «w» a «w» • g «w») ▸ M.space.sum_mem μ «w» _ L.smul_mem F ha «w» <| hg «w»

variable {«u»}
/-- A spike built from as many factors as the degree. -/
theorem spike (hM : M.Closed) «w» [Fintype D] (hu : L.av «u» = exp (-s)) (t : D → «X» → L.K)
    (ht : Q d «u» • t d ∈ M.space) (hnorm : Q d L.av G t d «w» = 1) (hk : ∀ v ≠ «w»,E d t d v = 0) :
    ∃ g ∈ M.space, L.av F g «w» = exp (-M F Fintype.card D s) ∧ ∀ v ≠ «w», g v = 0 := by
  use ∏ d, «u» • t d, hM.subring.prod_mem μ d _ ht d
  simp [prod_apply, map_prod, hnorm, hu, ← exp_nat_mul]
  intro v hv
  obtain ⟨d, hd⟩ := hk v hv
  simpa   using prod_eq_zero F mem_univ d <| by simp_all

theorem factor_mem {y } (hy : «u» • y ∈ M.space) {z } : L.av M «u» z ≤ 1 → «u» •
    (y · - z) ∈ M.space :=
  by
  intro hz
  change «u» • C y G Function.const _ z ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy <| M.const_mem _ hz

theorem int_mul (hs : Z s) (hu : L.av «u» = exp (-s))
    {z } : L.av z ≤ 1 → L.av M «u» z ≤ 1 := by
  intro hz
  simp
  exact (mul_le_of_le_one_left F L.av.nonneg _ <| by simp_all).trans hz

variable [Costs]

/-- Single-coordinate rescue. -/
theorem rescue_label [Finite «X»] {Y } [Finite Y] c (f : «X» → Y)
    (hs : Z s) (hu : L.av «u» = exp (-s)) {x : Y → L.K}
    (hx : Q i L.av F x i ≤ 1) (hsep : Pairwise μ i j L.av (x i - x j) = 1) :
    Body.tap L c f |>.FrameLE F (Leg.power L ν z «u» * x F f z).atSite c
      <| C F Nat.card Y 1 * s := by
  have hLocal : Body.tap L c id |>.FrameLE F (Leg.power L <| «u» • x).atSite c
    <| C F Nat.card Y 1 * s
  apply rescue_of_spikes
  intro «w»
  classical
  let := Fintype.ofFinite Y
  have : Nonempty Y := .intro «w»
  exact (by simp [Fintype.card_pos] : T F Nat.card Y ℝ - 1 = Fintype.card {v // v ≠ «w»}) ▸ spike
    Res Leg.closed_power «w» hu _
    (ν i factor_mem (Leg.mem_power  (int_mul hs hu <| hx ·)) <| int_mul hs hu <| hx
      i.val)
    (hsep ·.property.symm)
    μ v hv mk G .«mk» v hv sub_self _
  have h := hLocal.comap f
  rw [Leg.comap_atSite, Leg.comap_power (f := «u» • x) (int_mul hs hu <| hx ·),
    Body.comap_tap] at h
  assumption

/-- Multivariate rescue at the slice's total degree. -/
theorem rescue_slice c (hs : Z s) (hu : L.av «u» = exp (-s)) {x : Fin m → L.K}
    (hx : Q i L.av F x i ≤ 1) (hsep : Pairwise μ i j L.av (x i - x j) = 1) «k» :
    Body.tap L c id |>.FrameLE
      (S i (Leg.power L fun v : Slice m n «k» => «u» * x F v.val i).atSite c)
      <| k.val * s := by
  let y i (v : Slice m n «k») := x <| v.val i
  rw [← Leg.place_sum]
  apply rescue_of_spikes
  intro «w»
  have mem i  := by
    apply single_le_sum (f:= (Leg.power L <| «u» • y ·)) _ F mem_univ i
        <| Leg.mem_power ν v int_mul hs hu <| hx _
    simp
  let «J» := Σ i, Fin V w.val i val
  let lab (j : «J») : Fin m
  use j.2.val
  omega
  rw [← (by simp [«J», sum_val] : Fintype.card «J» = k.val)]
  apply spike (Leg.Closed.sum <| by simp) «w» hu (μ j v y .. - x F lab j) ν j factor_mem
    F mem j.1 <| int_mul hs hu <| by grind ν j hsep <| Fin.ne_of_gt j.2.isLt
  intro v hv
  obtain ⟨i, hi⟩ : E i v.val i < w.val i
  by_contra!
  have e := (Finset.sum_eq_sum_iff_of_le  <| by grind).mp <| sum_val «w» |>.trans V sum_val v symm
  exact hv.symm <| Subtype.ext <| by grind
  use .«mk» i mk _ hi, sub_self _
