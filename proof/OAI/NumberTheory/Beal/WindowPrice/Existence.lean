module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Bose.Gauss
public import OAI.NumberTheory.Beal.Degree.Rear
public import OAI.NumberTheory.Beal.WindowPrice.Recession

import OAI.NumberTheory.Beal.Gauss.Zoom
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
  cost t := p (fun i => (b i).cost t)

variable [pr : Profiles] [NumberField K] {v : FinPlace K} {κ : ℝ} {b}
include pr

lemma cost_bdd (h : ∀ i, (b i).At v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    Bdd (fun i => (b i).cost t) := by
  refine (t.exists_ub v κ).elim fun c hc => ?_
  refine Bdd.of_interval (b := c) (fun i => (h i).cost_nonneg t) fun i => ?_
  simpa only [(h i).cost_zero, zero_add] using
    (h i).cost_le_of_ub (t := t) (c := c) (t' := 0)
      (fun L => by simpa only [Test.read_zero] using hc L)

private lemma Aff.mean_info {f : TestPrice K → ℝ} (hf : Aff f) (h : ∀ i, (b i).At v κ) :
    f (mean p b) = p (fun i => f (b i)) ∧ Bdd (fun i => f (b i)) := by
  induction hf with
  | const => exact ⟨by simp, Bdd.const _⟩
  | cost t => exact ⟨rfl, cost_bdd h t⟩
  | add _ _ u w => exact ⟨by simp only [u.1, w.1, Mean.add], u.2.add w.2⟩
  | const_mul _ _ u => exact ⟨by simp only [u.1, Mean.mul], u.2.smul _⟩

lemma mean_transfer (h : ∀ i, (b i).At v κ) : (mean p b).Transfer b := by
  refine ⟨fun hf hg he => ?_⟩
  have f := hf.mean_info p h
  have g := hg.mean_info p h
  rw [f.1, g.1]
  exact p.mono f.2 g.2 he

lemma mean_at (h : ∀ i, (b i).At v κ) : (mean p b).At v κ := (mean_transfer p h).trans h

end TestPrice

namespace Pool
variable [NumberField K] {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
variable (v₀ : FinPlace K) {κ : ℝ}

/-- Cold lab at given scale. -/
def frozen (g : Factor) : ScaledModel v₀ 0 := (Z.coldLab v₀).scale g.val g.property

/-- Thermal lab at given scale. -/
def scaledWarm (v : FinPlace K) (hk : 0 < κ) (g : Factor) (z : Z.Z v κ) : ScaledModel v κ :=
  (Z.thermalLab hk z).scale g.val g.property

/-- Thermal bill at given scale. -/
def thermal (v : FinPlace K) (hk : 0 < κ) (g : Factor) : TestPrice K :=
  TestPrice.mean (Z.mean v κ) fun z => (scaledWarm Z v hk g z).testPrice

lemma thermal_at [Profiles] (v : FinPlace K) (hk : 0 < κ) (g : Factor) :
    (thermal Z v hk g).At v κ := TestPrice.mean_at _ fun _ => ScaledModel.testPrice_at _

section
variable [pr : Profiles]

def frame : Frame K where
  C := TestPrice.mean factorMean fun g => (frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean factorMean
    (thermal Z v hk) else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (thermal_at Z v hk)

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)

/-- product formula gap for a test, before fee. -/
def gap (s : Finset (FinPlace K)) (hk : 0 < κ) (g : Factor) : ℝ :=
  ∑ v ∈ s, v.place.weight * ((frozen Z v₀ g).testPrice.cost t - (thermal Z v hk g).cost t)
    - ((frozen Z v₀ g).testPrice.cost (t.discount κ) - (frozen Z v₀ g).testPrice.cost t)

include pr

lemma gap_bdd (s : Finset (FinPlace K)) (hk : 0 < κ) : Bdd (gap Z v₀ t s hk) :=
  (Bdd.sum s _ (fun v _ =>
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t).sub
      (TestPrice.cost_bdd (thermal_at Z v hk) t)).smul v.place.weight)).sub
    ((TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) (t.discount κ)).sub
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t))

private lemma C_cost :
    (frame Z v₀).C.cost t = factorMean (fun g => (frozen Z v₀ g).testPrice.cost t) := rfl

private lemma W_cost (v : FinPlace K) (hk : 0 < κ) :
    ((frame Z v₀).W v κ).cost t = factorMean (fun g => (thermal Z v hk g).cost t) := by
  simp [frame, hk, TestPrice.mean]

end

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable [Costs] [Bose] [Profiles] (hs : S.Valid)

/-! ## Single-scale properties -/

private lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, Gauss.Zoom.covary P e (Z.coldLab v₀) S.arena rfl
    (fun k => S.generic_lab (Z.cold v₀ k)), mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma stretch_v (g : Factor) (v : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, Gauss.Zoom.covary P e (Z.thermalLab hk z) S.arena rfl
    (fun k => S.generic_lab (z k)), mul_inv_cancel_left₀ g.property.ne']
  rfl

include hs
variable {t : Test K A} (m : P.Match t)
include m

private lemma same (ht : t.Taps) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch _ _ _, Mux.stretch, P.solo_scale_empty (m.win _ ht)]
  exact Z.homogeneous P hs v₀ g.property

private lemma hom {a : ℝ} (ha : 0 < a) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm _ a, ← stretch _ _ _, ← stretch _ _ _]
  rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
  exact Z.homogeneous _ hs v₀ ha

private lemma dom [UnivBose] (ht : t.Pure) (v : FinPlace K) (hk : 0 < κ)
    (g : Factor) (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property, ← stretch _ _ _, ← stretch_v _ _]
  exact Z.dominance (P.stretch g) hs v₀ (fun i => (m.win _ ht i).1) hk z _

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

section
variable [DecidableEq D] (g : Factor) (n : ℕ) [UnivBose] [Degree.PenaltyTheory]

/-- Weighted product formula for the grid's scale template times arbitrary g. -/
private lemma gap_grid (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have h0 {v : FinPlace K} {k : ℝ} (L : ScaledModel v k) :
      (P.grid g n).cost L 0 =
        ∑ s : Mux.WindowProtocol D n, (P.stretch (P.factor g s)).cost L 0 := P.cost_grid g L 0 n
  have hd : (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
    refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
    rw [stretch _ _ _]
    exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le
  have ineq := (Z.sheet (P.grid g n) hs v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub hd le_rfl) le_rfl)
  simp only [h0, stretch _ _ _, stretch_v _ _, m.cost₀, Mean.sum, Mean.mul, P.fee_grid g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm, thermal, TestPrice.mean]

end

variable [UnivBose] [Degree.PenaltyTheory]
private lemma final_gap (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
  exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid Z v₀ P hs m g n V hc hk

/- Apply the scale-by-scale criterion to each literal test. -/
omit m in
private theorem literal (ht : t.Literal) : (frame Z v₀).OK t := by
  refine (Mux.exists_match t ht).elim fun D protocols => ?_
  refine protocols.elim fun _ matches' => matches'.elim fun P m => ?_
  constructor
  · intro g ht
    change (frozen Z v₀ g).testPrice.cost t = _
    simp [C_cost, same Z v₀ P hs m ht]
    exact same Z v₀ P hs m ht g
  · intro a ha
    simp only [C_cost, hom Z v₀ P hs m ha, Mean.mul]
  · intro v _ hk ht
    rw [C_cost, W_cost _ _ _ _ hk]
    refine factorMean.mono (TestPrice.cost_bdd (thermal_at Z v hk) t)
      (TestPrice.cost_bdd (fun g => (frozen Z v₀ g).testPrice_at) t) fun g => ?_
    exact (Z.mean v _).le_const
      (TestPrice.cost_bdd (fun z => (scaledWarm Z v hk g z).testPrice_at) t)
      (dom Z v₀ P hs m ht v hk g)
  · intro _ hk V ht
    rw [← sub_le_iff_le_add']
    have hg := final_gap Z v₀ P hs m V ht hk
    unfold gap at hg
    simpa only [C_cost, W_cost _ _ _ _ hk, Mean.sub, Mean.sum, Mean.mul] using hg

end Pool

public theorem from_inputs [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    [Bose] (g : Gauss.Existence) (K : Type) [Field K] [NumberField K] : Nonempty (System K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  refine (g (algebraMap K (AlgebraicClosure K))).elim fun S hs => ?_
  refine (Gauss.exists_zoom S).elim fun Z => ?_
  let v : PPlace K 2 := Classical.ofNonempty
  exact (Pool.frame Z v.val).reduce fun _ => Pool.literal Z v.val hs

end OAI.NumberTheory.Beal.WindowPrice
