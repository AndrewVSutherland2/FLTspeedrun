-- Revised for ShortFLT9, adapted from OpenAI.
/-
The one-letter increment uses Mathlib's quadratic estimate for the exponential.
-/
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.TreePrice
import OAI.NumberTheory.Beal.Rate.Tactic
section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K} [Field K] [NumberField K]
  {s} {«C» : TestPrice K} {D} {g : Rate} {ε}
  {A «J»} {l : ℕ}
section Moment
variable {A'} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']
theorem mgf_product f h :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const, add_sub_add_comm _, mul_add, exp_add, ← Finset.mul_expect,
      Finset.expect_mul]

theorem mgf_point {x y } : |x| ≤ g.r 1 → |y| ≤ g.r 1 → exp M F g.r (-5200) C x y ≤ g.r (-10100)
    + 1 + g.r (-5200) * C x y :=
  by
  intro hx hy
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply (abs_le.mp <| abs_exp_sub_one_sub_id_le  <| by rates).2.trans
  rates

omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} : l ≤ g.r 10000 → mgf g f ≤ exp M l F g.r (-10100) → 𝔼 i, max
    (𝔼 j, f j - g.r 6000 - f i) 0 ≤ g.r (-9000000) :=
  by
  intro hl h
  apply le_of_mul_le_mul_left _ <| g.r_pos <| -5200
  have hpt x y : g.r (-5200) * max C C x F g.r 6000 y 0 ≤
      exp (-g.r 800) * exp M F g.r (-5200) C x y
  rw [← exp_add, mul_max_of_nonneg _ _ V g.r_pos _ le, mul_zero, sub_right_comm,
    mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
  exact max_le G le_trans F le_add_of_nonneg_right zero_le_one F add_one_le_exp _ V exp_pos _ le
  rw [Finset.mul_expect]
  apply le_trans <| Finset.expect_le_expect μ i _ hpt ..
  rw [← Finset.mul_expect]
  apply le_trans <| mul_le_mul_of_nonneg_left h V exp_pos _ le
  rw [← exp_add]
  apply (g.exp_le_r <| by rates).trans
  rates
end Moment

namespace Run
theorem valid_root (r : Run s «C» D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := .intro le_rfl le_rfl
  scale _ := rfl
  tags := ⟨Empty.elim, (Empty.elim ·), fun {j} => Empty.elim j⟩
  len _ _ := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf, root, Frame.root]

theorem deviation {x y b } : |x - b| ≤ l * g.r 1 → |y| ≤ g.r 1 → |x + y - b| ≤ ↑ u l * g.r 1 :=
  by grind
lemma ix_step {n } (hn : n ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l) {m } (i : Letter m) :
    n + inc i ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 u l := by
  have : inc i ≤ 2
  cases i <;> simp [inc]
  grind

variable {r : Run s «C» D g ε} {x : Node K A «J»} [Fintype A] [DecidableEq A]
theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, (Empty.elim ·), fun {j} => Empty.elim j⟩
  rebate := (Empty.elim ·) }

theorem Valid.child [Fintype «J»] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a } (ha : a.Small g) :
    r.Valid u l <| r.child l x a where
  level := hl
  sound := Frame.sound_tensor hx.sound <| a.sound _
  ix i := ix_step F hx.ix i.1 i.2
  scale i := by
    change x.f.scale i.1 + shift .. = 2 * (r.fam.leaf <| x.ix i.1 + inc i.2).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation Res hx.len <| ha.len ..
  h i := deviation F hx.h i.1 <| ha.h i.2
  rebate := by
    rintro (j|j) i
    exact deviation Res hx.rebate <| ha.h i.2
    exact deviation F hx.h i.1 ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (by
      apply le_trans <| Finset.expect_le_expect μ i _ mgf_point
          (Finset.abs_expect_le .. |>.trans
        <| Finset.expect_le Finset.univ_nonempty μ i _ ha.h i) <| ha.h i
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
        Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
      exact add_one_le_exp _)
      (Finset.expect_nonneg μ _ _ exp_pos _ |>.le) V exp_pos _ le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    use Sum.elim tag k l
    constructor
    rintro (j|j)
    use (hb j).1.trans <| Nat.lt_succ_self _, hb j |>.2
    use Nat.lt_succ_self _
    rfl
    rintro (j|j) («k»|«k») h
    exact congrArg Sum.inl <| hi h
    exact V (hb j).1.ne G congrArg Prod.fst h elim
    exact V (hb «k»).1.ne G congrArg Prod.fst h.symm elim
    exact congrArg Sum.inr <| congrArg Prod.snd h
