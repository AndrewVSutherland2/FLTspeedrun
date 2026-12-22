module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.WindowProtocol.Near

import OAI.NumberTheory.Beal.Sensor.Toll
import OAI.NumberTheory.Beal.Sensor.Trajectory

/-!
# Taking the large-spacing limit

 We finish the sensor formula, given the
bracket estimate.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter
open Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}

namespace Schedule

variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

omit [NumberField K] in
theorem path_curve (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (S.path i a).curve g T := by
  unfold Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, path]
  split; rfl; rw [add_zero]

omit [NumberField K] in
theorem off_core (i : D) : (S.path i (P.core i)).off = P.start i := by simp [path, core]

theorem sent_core (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (S.path i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

public theorem eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) : ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [S.path_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.off_core i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (S.path i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [path, hne] using P.start_gt i
    simp_rw [curve, S.path_curve]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

public theorem tends_error [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) := by
  have zero {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
      (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
      Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)
  refine zero _ fun _ => zero _ fun i => zero _ fun j => ?_
  have e : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η; grobner
  simp_rw [slotErr, sent_core]
  simpa only [mul_zero, Trajectory.target, e, target, path, band, core, ↓reduceIte,
    Fin.lastCases_castSucc] using
    ((S.path i (P.core i)).tends_sent (S.γ i) (S.η i) lower j).const_mul (P.win i).cut.J.mass

variable [Fintype D]

/-- Exact residual reduction, across sensors and pieces. -/
public def adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar

public theorem tends_adjustment : Tendsto S.adjustment atTop (𝓝 (P.correction v κ S.β)) := by
  unfold adjustment correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j, prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j, prob (P.base i) j * S.γ i j := by
    simp only [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    simpa [(P.win i).cut.partition_parts.mass] using (Finset.sum_attach _ _).symm
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.path i a).tends_reduction (S.γ i)).const_mul a.val.mass

variable {S} [Bose] {T : ℝ} {L : ScaledModel v κ}

variable [Fintype J]

theorem Run.adjustment_eq (R : S.Run T L) :
    P.baseline S.h T L R.b - R.backing = const L.u (S.adjustment T) := by
  unfold baseline backing baseCost
  rw [← mk_sub, mk_eq_const]
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => ?_
  have h₀ := R.ok.nominal i a
  have h := R.ok.curve i a
  rw [curve, S.path_curve] at h
  rw [S.path_curve] at h₀
  have hi := Trajectory.integrable_reduction _ _ h₀ h
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr (fun k => ?_)
  simp_rw [S.path_curve]
  exact integral_sub (integral_ready _ _ _ h₀.radial_resid) (integral_ready _ _ _ h.radial_resid)

public theorem Run.final_bound [Finite X] [Nonempty X] (R : S.Run T L) (h : R.Bracket) {ε : ℝ}
    (he : ∀ lower, S.error T lower ≤ ε / 2) (ha : |S.adjustment T - P.correction v κ S.β| ≤ ε / 2) :
    Near (R.raw - P.baseline S.h T L R.b) (R.protocol - P.correction v κ S.β) ε := by
  apply Near.diff (b := R.backing)
  · exact abs_le.mpr ⟨(neg_le_neg (const_le.mpr (he _))).trans h.1, h.2.trans (const_le.mpr (he _))⟩
  · rwa [Near, R.adjustment_eq, ← map_sub, ← const_abs, const_le]

end Schedule

end OAI.NumberTheory.Beal.WindowPrice.Mux
