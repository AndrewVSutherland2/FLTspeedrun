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
  cost t := p fun i => (b i).cost t

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr
lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X } [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd fun i => (b i).cost t := by
  obtain ⟨c, hc⟩ := t.exists_ub ..
  apply Bdd.of_interval  fun i => (h i).cost_nonneg t
  intro i
  simpa  [(h i).cost_zero] using
    (h i).cost_le_of_ub (t := t)  (t' := 0)
      fun L => by tauto

lemma Aff.mean_info {f } (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    f (mean p b) = p (fun i => f <| b i) ∧ Bdd fun i => f <| b i := by
  induction hf with
  | const => simp
             exact Bdd.const _
  | cost t => constructor
              rfl
              exact cost_bdd h t
  | add _ _ u w => simp  [u.1, w.1, Mean.add]
                   exact u.2.add w.2
  | const_mul _ _ u => simp  [u.1, Mean.mul]
                       exact u.2.smul _

lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  obtain ⟨ef,bf⟩ := hf.mean_info p h
  obtain ⟨eg,bg⟩ := hg.mean_info p h
  grind [p.mono]

lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ := (mean_transfer p h).trans h
end TestPrice

namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}
/-- Cold lab at given scale. -/
def frozen (g : Factor)  := (Z.coldLab v₀).scale g.val g.property

/-- Thermal lab at given scale. -/
def scaledWarm v (hk : 0 < κ) (g : Factor) (z : Z.Z v κ)  :=
  (Z.thermalLab hk z).scale g.val g.property

/-- Thermal bill at given scale. -/
def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor)  :=
  TestPrice.mean (Z.mean ..) fun z => (scaledWarm Z v hk g z).testPrice
lemma thermal_at [Profiles] v (hk : 0 < κ) g :
    (thermal Z v hk g).At v κ := TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _

section
variable [pr : Profiles]
def frame : Frame K := by
  use TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice, fun v k => if hk : 0 < k then
    TestPrice.mean factorMean
        <| thermal Z v hk else (Z.coldLab v).testPrice, v₀, Factor, frozen Z v₀,
          TestPrice.mean_transfer _ fun _ => ScaledModel.testPrice_at _
  intro v k hk
  exact dite_eq_left hk ▸ TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)
/-- product formula gap for a test, before fee. -/
def gap s (hk : 0 < κ) (g : Factor)  :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)

include pr
lemma gap_bdd s (hk : 0 < κ) : Bdd <| gap Z v₀ t s hk :=
  (Bdd.sum s _ fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen ..).testPrice_at) t).sub
      <| TestPrice.cost_bdd (thermal_at Z v hk) t).smul v.place.weight).sub
    <| (TestPrice.cost_bdd (fun g => (frozen ..).testPrice_at) _).sub
      <| TestPrice.cost_bdd (fun g => (frozen ..).testPrice_at) t

lemma C_cost :
    (frame Z v₀).C.cost t = factorMean fun g => (frozen Z v₀ g).testPrice.cost t := rfl
lemma W_cost v (hk : 0 < κ) :
    ((frame Z v₀).W v κ).cost t = factorMean fun g => (thermal Z v hk g).cost t := by
  simp_all [frame, TestPrice.mean]
end

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable [Costs] [Bose] [Profiles] (hs : S.Valid)
/-! ## Single-scale properties -/

lemma stretch g δ :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, Gauss.Zoom.covary P e _ S.arena rfl
    fun k => S.generic_lab _, mul_inv_cancel_left₀ g.property.ne']
  rfl

lemma stretch_v g v hk (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, Gauss.Zoom.covary P e _ S.arena rfl
    fun k => S.generic_lab _, mul_inv_cancel_left₀ g.property.ne']
  rfl

include hs
variable {t : Test K A} (m : P.Match t)
include m
lemma same (ht : t.Taps) g :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch .., Mux.stretch, P.solo_scale_empty <| m.win _ ht]
  exact Z.homogeneous P hs v₀ g.property

lemma hom {a } (ha : 0 < a) g :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm .., ← stretch .., ← stretch .., Mux.stretch,
    P.solo_scale_comm]
  apply Z.homogeneous <;> assumption

lemma dom [UnivBose] (ht : t.Pure) v hk
    g (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property, ← stretch .., ← stretch_v ..]
  exact Z.dominance (P.stretch g) hs v₀ (fun i => (m.win _ ht i).1) ..

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

section
variable [DecidableEq D] (g : Factor) (n : ℕ) [UnivBose] [Degree.PenaltyTheory]
/-- Weighted product formula for the grid's scale template times arbitrary g. -/
lemma gap_grid V (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have h0 {v } {k } (L : ScaledModel v k) :
      (P.grid ..).cost L 0 =
        ∑ s , (P.stretch _).cost .. := P.cost_grid g L 0 n
  have ineq := (Z.sheet (P.grid ..) hs v₀  (fun i => m.win _ hc i.1) hk).trans
    <| add_le_add (sub_le_sub (by
    refine (P.cost_grid g _ (P.discount κ) n).trans_le <| Finset.sum_le_sum fun s _ => ?_
    rw [stretch ..]
    exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor ..).property.le : (P.grid
      ..).cost .. ≤
      ∑ s , (P.factor ..).val *
        (frozen ..).testPrice.cost _) le_rfl) le_rfl
  simp only [h0, stretch .., stretch_v .., m.cost₀, Mean.sum, Mean.mul, P.fee_grid ..] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm, thermal, TestPrice.mean]
end

variable [UnivBose] [Degree.PenaltyTheory]
lemma final_gap V (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  apply ge_of_tendsto' <| (Mux.Match.limit_gridFee P m).const_mul κ
  intro n
  exact factorMean_le (gap_bdd ..) _ fun g =>
    gap_grid Z v₀ P hs m g n V hc hk

/- Apply the scale-by-scale criterion to each literal test. -/
omit m in
theorem literal (ht : t.Literal) : (frame Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  constructor
  intro g ht
  simp [C_cost, same Z v₀ P hs m ht]
  exact same Z v₀ P hs m ht g
  intro a ha
  simp  [C_cost, hom Z v₀ P hs m ha, Mean.mul]
  intro v _ hk ht
  rw [W_cost _ _ _ _ hk]
  apply factorMean.mono (TestPrice.cost_bdd (thermal_at Z v hk) t) <| TestPrice.cost_bdd (fun g =>
    (frozen ..).testPrice_at) t
  intro g
  exact (Z.mean ..).le_const
    (TestPrice.cost_bdd (fun z => (scaledWarm ..).testPrice_at) t)
    <| dom Z v₀ P hs m ht v hk g
  intro _ hk V ht
  rw [← sub_le_iff_le_add']
  have hg := final_gap Z v₀ P hs m V ht hk
  unfold gap at hg
  simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul] using hg
end Pool

theorem from_inputs [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    [Bose] (g : Gauss.Existence) K [Field K] [NumberField K] : Nonempty <| System K := by
  have := Algebra.IsAlgebraic.trans ℚ K <| AlgebraicClosure K
  obtain ⟨S, hs⟩ := g <| algebraMap K <| AlgebraicClosure K
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  exact (Pool.frame ..).reduce fun _ => Pool.literal Z (Classical.ofNonempty : PPlace K 2).val hs
end OAI.NumberTheory.Beal.WindowPrice
