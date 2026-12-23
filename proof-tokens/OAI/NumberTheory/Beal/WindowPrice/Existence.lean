-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Grid
import OAI.NumberTheory.Beal.WindowProtocol.Main
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Mean
variable {K : Type} [Field K]
/-! ## Averaging prices and transferring affine bounds -/

namespace TestPrice
variable {ι : Type*} (p : Mean ι) (b : ι → TestPrice K)
def mean : TestPrice K where
  cost t := p ν i b i |>.cost t

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr
variable (h : Q i V b i At v κ)
include h in
lemma cost_bdd {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} (t : Test K A) :
    Bdd ν i b i |>.cost t := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply Bdd.of_interval  ν i h i |>.cost_nonneg t
  intro i
  simpa  [h i |>.cost_zero] using
    h i |>.cost_le_of_ub (t := t)  (t' := 0)
      ν L by tauto

lemma Aff.mean_info {f } : Aff f → (∀ i, b i |>.At v κ) → f (mean p b) = p (f <| b ·)
    ∧ Bdd (f <| b ·) :=
  by
  intro hf h
  induction hf with
  | const => simp
             exact Bdd.const _
  | cost t => constructor
              rfl
              exact cost_bdd h t
  | add _ _ «u» «w» =>
    simp [«u».1, «w».1, Mean.add]
    exact «u».2.add «w».2
  | const_mul _ _ «u» =>
    simp [«u».1, Mean.mul]
    exact «u».2.smul _

include h in
lemma mean_transfer : mean p b |>.Transfer b := by
  refine ⟨names hf hg he J⟩
  obtain ⟨ef,bf⟩ := hf.mean_info p h
  obtain ⟨eg,bg⟩ := hg.mean_info p h
  grind [p.mono]

include h in
def mean_at := mean_transfer p h |>.trans h
end TestPrice

namespace Pool
variable [NumberField K] {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
  {e : K →+* «F»} {«S» : Gauss.System e} («Z» : Gauss.Zoom «S»)
  (v₀) {κ : ℝ}
/-- Cold lab at given scale. -/
def frozen (g : Factor)  := Z.coldLab v₀ |>.scale g.val g.property

/-- Thermal lab at given scale. -/
def scaledWarm v (hk : OVal κ) (g : Factor) (z : Z.Z v κ)  :=
  Z.thermalLab hk z |>.scale g.val g.property

/-- Thermal bill at given scale. -/
def thermal (v : FinPlace K) (hk : OVal κ) (g : Factor)  :=
  TestPrice.mean Res Z.mean (scaledWarm «Z» v hk g · |>.testPrice)
lemma thermal_at [Profiles] v (hk : OVal κ) g :
    thermal «Z» v hk g |>.At v κ := TestPrice.mean_at _ k ScaledModel.testPrice_at _

section
variable [pr : Profiles]
def frame : Frame K := by
  use TestPrice.mean factorMean (frozen «Z» v₀ · |>.testPrice), μ v «k» if hk : OVal «k» then
    TestPrice.mean factorMean
        <| thermal «Z» v hk else V Z.coldLab v testPrice, v₀, Factor, frozen «Z» v₀,
          TestPrice.mean_transfer _ k ScaledModel.testPrice_at _
  intro v «k» hk
  exact dite_eq_left hk ▸ TestPrice.mean_at _ W thermal_at «Z» v hk

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»} (t : Test K A)
/-- product formula gap for a test, before fee. -/
def gap s (hk : OVal κ) (g : Factor)  :=
  ∑ v ∈ s, v.place.weight * ((frozen «Z» v₀ g).testPrice.cost t - (thermal «Z» v hk g).cost t)
    - C w (frozen «Z» v₀ g).testPrice.cost t.discount κ F (frozen «Z» v₀ g).testPrice.cost t

include pr

lemma C_cost :
    (frame «Z» v₀).C.cost t = factorMean ν g frozen «Z» v₀ g |>.testPrice.cost t := rfl
lemma W_cost v (hk : OVal κ) :
    (frame «Z» v₀ |>.«W» v κ).cost t = factorMean ν g thermal «Z» v hk g |>.cost t := by
  simp_all [frame, TestPrice.mean]
end

variable {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {D} [Fintype D] («P» : Mux K A Unit D 1)
variable [Costs] [Bose] [Profiles] (hs : S.Valid)
/-! ## Single-scale properties -/

lemma stretch g δ :
    V P.stretch g cost F Z.coldLab v₀ δ =
      g.val * P.cost W frozen «Z» v₀ g δ := by
  rw [frozen, Gauss.Zoom.covary «P» e _ S.arena rfl
    ν «k» S.generic_lab _, mul_inv_cancel_left₀ g.property.ne']
  rfl

lemma stretch_v g v hk (z : Z.Z v κ) :
    V P.stretch g cost G Z.thermalLab hk z 0 =
      g.val * P.cost (scaledWarm «Z» v hk g z) 0 := by
  rw [scaledWarm, Gauss.Zoom.covary «P» e _ S.arena rfl
    ν «k» S.generic_lab _, mul_inv_cancel_left₀ g.property.ne']
  rfl

include hs
variable {t} (m : P.Match t)
include m
lemma same (ht : t.Taps) g :
    (frozen «Z» v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch .., Mux.stretch, P.solo_scale_empty <| m.win _ ht]
  exact Z.homogeneous «P» hs v₀ g.property

lemma hom {a } (ha : OVal a) g :
    (frozen «Z» v₀ g).testPrice.cost F t.scale a = a * (frozen «Z» v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm .., ← stretch .., ← stretch .., Mux.stretch,
    P.solo_scale_comm]
  apply Z.homogeneous <;> assumption

lemma dom [UnivBose] (ht : t.Pure) v hk
    g (z : Z.Z v κ) :
    (scaledWarm «Z» v hk g z).testPrice.cost t ≤ (frozen «Z» v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property, ← stretch .., ← stretch_v ..]
  exact Z.dominance F P.stretch g hs v₀ (m.win _ ht · |>.1) ..

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

variable [UnivBose] [Degree.PenaltyTheory]
lemma final_gap «V» (hc : t.Covered «V») (hk : OVal κ) :
    factorMean (gap «Z» v₀ t «V» hk) ≤ κ * t.fee := by
  classical
  apply ge_of_tendsto' <| Mux.Match.limit_gridFee «P» m |>.const_mul κ
  intro n
  exact factorMean_le w (Bdd.sum «V» _ μ v _ V X TestPrice.cost_bdd
      (ν g frozen .. |>.testPrice_at) t sub G TestPrice.cost_bdd W thermal_at «Z» v hk t smul
      v.place.weight).sub X TestPrice.cost_bdd
      (ν g frozen .. |>.testPrice_at) _ sub G TestPrice.cost_bdd
      (ν g frozen .. |>.testPrice_at) t _ ν g (by
      have h0 {v } {«k» } (L : ScaledModel v «k») :
          (P.grid ..).cost L 0 =
            S s (P.stretch _).cost .. := P.cost_grid g L 0 n
      have ineq := Z.sheet Res P.grid hs v₀  (m.win _ hc ·.1) hk |>.trans
        <| add_le_add G sub_le_sub (by
        refine P.cost_grid g _ F P.discount κ n |>.trans_le <| Finset.sum_le_sum μ s _ J
        rw [stretch ..]
        exact mul_le_mul_of_nonneg_left G m.discount_le _ hk.le (P.factor ..).property.le : (P.grid
          ..).cost .. ≤
          S s (P.factor ..).val *
            (frozen ..).testPrice.cost _) le_rfl le_rfl
      simp only [h0, stretch .., stretch_v .., m.cost₀, Mean.sum, Mean.mul, P.fee_grid ..] at ineq
      rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
      refine le_trans F le_of_eq J ineq
      simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      all_goals rw [Finset.sum_comm]; simp only [mul_left_comm, thermal, TestPrice.mean] : ∑ s :
          Mux.WindowProtocol D n, X P.factor g s val * gap «Z» v₀ t «V» hk G P.factor g s ≤
        (∑ s : Mux.WindowProtocol D n, X P.factor g s val) * M κ F P.gridFee n)

/- Apply the scale-by-scale criterion to each literal test. -/
omit m in
theorem literal : t.Literal → X frame «Z» v₀ OK t := by
  intro ht
  obtain ⟨D, _, «P», m⟩ := Mux.exists_match t ht
  constructor
  intro g ht
  simp [C_cost, same «Z» v₀ «P» hs m ht]
  exact same «Z» v₀ «P» hs m ht g
  intro a ha
  simp  [C_cost, hom «Z» v₀ «P» hs m ha, Mean.mul]
  intro v _ hk ht
  rw [W_cost _ _ _ _ hk]
  apply factorMean.mono G TestPrice.cost_bdd W thermal_at «Z» v hk t <| TestPrice.cost_bdd
      (ν g frozen .. |>.testPrice_at) t
  intro g
  exact Z.mean .. |>.le_const
    G TestPrice.cost_bdd (ν z scaledWarm .. |>.testPrice_at) t
    <| dom «Z» v₀ «P» hs m ht v hk g
  intro _ hk «V» ht
  rw [← sub_le_iff_le_add']
  have hg := final_gap «Z» v₀ «P» hs m «V» ht hk
  unfold gap at hg
  simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul] using hg
end Pool

theorem from_inputs [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    [Bose] (g : Gauss.Existence) K [Field K] [NumberField K] : Nonempty <| System K := by
  have := Algebra.IsAlgebraic.trans ℚ K <| AlgebraicClosure K
  obtain ⟨«S», hs⟩ := g <| algebraMap K <| AlgebraicClosure K
  obtain ⟨«Z»⟩ := Gauss.exists_zoom «S»
  exact Pool.frame .. |>.reduce k Pool.literal «Z» (Classical.ofNonempty : PPlace K 2).val hs
