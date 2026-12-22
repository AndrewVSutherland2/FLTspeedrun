-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Bracket
import OAI.NumberTheory.Beal.WindowProtocol.Near
import OAI.NumberTheory.Beal.Sensor.Trajectory
import OAI.NumberTheory.Beal.Sensor.Toll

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
def path i (a : P.Piece i) : Trajectory N := ⟨P.base i,
    S.h,
    S.pos,
    if a.val = (P.win i).cut.J then P.start i else N,
    by split; exact (P.start_gt i).le; rfl,
    fun j => if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0,
    by simp⟩

omit [NumberField K] in
theorem path_curve T g i a :
    P.curve S.h T g i a = (S.path i a).curve g T := by
  unfold Mux.curve 
  congr 
  dsimp  [level, path]
  grind

omit [NumberField K] in
theorem off_core i : (S.path i <| P.core i).off = P.start i := by simp [path, core]
theorem sent_core T lower i j :
    S.depth T lower i j =
      (S.path i <| P.core i).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

theorem eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin _ → ℝ) : ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid
  simp_rw [S.path_curve]
  exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 <| S.depth T l i j
  simp_rw [sent_core]
  exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
  have ho : (S.path i a).off < P.start i
  have hne : a.val ≠ (P.win i).cut.J := fun h => ha <| Subtype.ext h
  simpa [path, hne] using P.start_gt i
  simp_rw [S.path_curve]
  apply Trajectory.eventually_exterior <;> assumption
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos ..,
    hcurve S.γ, hcurve 0, eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.off_core i).le _, hw, he]
    with T ht hs hc hn hp hw he
  constructor
  assumption
  assumption
  assumption
  assumption
  assumption
  assumption
  omega

theorem tends_error [Fintype D] [Fintype J] lower :
    Tendsto (fun T => S.error T lower) atTop <| 𝓝 0 := by
  have zero {ι } [Fintype ι] (f : ℝ → ι → ℝ)
      (h : ∀ j, Tendsto (fun T => f T j) atTop <| 𝓝 0)  := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => h j
  refine zero _ fun _ => zero _ fun i => zero _ fun j => ?_
  simp_rw [slotErr, sent_core]
  simpa  [Trajectory.target, (by
    unfold γ η; ring : S.γ .. - S.η .. = S.δ i + (P.win i).slope ..), target, path, band, core]
      using
    ((S.path i <| P.core i).tends_sent (S.γ i) (S.η i) ..).const_mul _

variable [Fintype D]
/-- Exact residual reduction, across sensors and pieces. -/
def adjustment (T : ℝ)  :=
  ∑ i, ∑ a , a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar

theorem tends_adjustment : Tendsto S.adjustment atTop <| 𝓝 <| P.correction v κ S.β := by
  apply tendsto_finsetSum
  intro i _
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, (by
    simpa [(P.win i).cut.partition_parts.mass] using (Finset.sum_attach ..).symm : (P.win
      i).cut.I.mass = ∑ a : P.Piece i, a.val.mass), (by
    simp  [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul] : ∑ j, prob .. *
      S.β .. + (P.win i).slope .. =
      ∑ j, prob (P.base i) j * S.γ i j), Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.path ..).tends_reduction _).const_mul a.val.mass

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
  apply (Bose.tends_μ L.lab a.val L.tendsto_b <| Trajectory.integrable_reduction _ _ h₀ h).congr
  intro 
  simp_rw [S.path_curve]
  exact integral_sub (integral_ready _ _ _ h₀.radial_resid) <| integral_ready _ _ _ h.radial_resid

theorem Run.final_bound [Finite X] [Nonempty X] (R : S.Run T L) (h : R.Bracket) {ε }
    (he : ∀ lower, S.error T lower ≤ ε / 2) (ha : |S.adjustment T - P.correction v κ S.β| ≤ ε / 2) :
    Near (R.raw - P.baseline S.h T L R.b) (R.protocol - P.correction v κ S.β) ε := by
  apply Near.diff 
  exact abs_le.mpr ⟨(neg_le_neg <| const_le.mpr <| he _).trans h.1, h.2.trans <| const_le.mpr <| he
    _⟩
  rwa [Near, R.adjustment_eq, ← map_sub, ← const_abs, const_le]
end Schedule
end OAI.NumberTheory.Beal.WindowPrice.Mux
