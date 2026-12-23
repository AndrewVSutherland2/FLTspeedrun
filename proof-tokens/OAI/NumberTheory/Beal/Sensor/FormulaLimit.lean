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
variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J» D N} {«P» : Mux K A «J» D N}

namespace Schedule
variable {v κ} («S» : Schedule «P» v κ)
def path i (a : P.Piece i) : Trajectory N := ⟨P.base i,
    S.h,
    S.pos,
    if a.val = (P.win i).cut.J then P.start i else N,
    by split; exact P.start_gt i |>.le; rfl,
    (if a.val = (P.win i).cut.J then Fin.lastCases 0 F P.top i · else 0),
    by simp⟩

omit [NumberField K] in
theorem path_curve «T» g i a :
    P.curve S.h «T» g i a = X S.path i a curve g «T» := by
  unfold Mux.curve
  congr
  dsimp  [level, path]
  grind

omit [NumberField K] in
theorem off_core i : X S.path i F P.core i off = P.start i := by simp [path, core]
theorem sent_core «T» lower i j :
    S.depth «T» lower i j =
      X S.path i F P.core i sent F S.γ i F S.η i lower j «T» := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

theorem eventually_ok [Finite D] : tail «T» atTop S.OK «T» := by
  have hcurve (f : D → Fin _ → ℝ) : tail «T» atTop R i a P.curve S.h «T» F f i i a |>.Valid
  simp_rw [S.path_curve]
  exact eventually_all.mpr k eventually_all.mpr k Trajectory.eventually_curve ..
  have hw : tail «T» atTop ∀ l i j, Window 0 <| S.depth «T» l i j
  simp_rw [sent_core]
  exact eventually_all.mpr k eventually_all.mpr k eventually_all.mpr k
      Trajectory.eventually_window ..
  have he : tail «T» atTop ∀ i j a, a ≠ P.core i → Q r OVal r →
      (S.curve «T» i a).«cap» r ≤ X S.port «T» i line j r
  refine eventually_all.mpr ν i eventually_all.mpr ν j eventually_all.mpr ν a eventually_all.mpr ν
      ha J
  have ho : X S.path i a off < P.start i
  have hne : a.val ≠ (P.win i).cut.J := (ha <| Subtype.ext ·)
  simpa [path, hne] using P.start_gt i
  simp_rw [S.path_curve]
  apply Trajectory.eventually_exterior <;> assumption
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos ..,
    hcurve S.γ,hcurve 0,eventually_all.mpr ν i Trajectory.eventually_port _ V S.off_core i le
        _,hw,he]
    with «T» ht hs hc hn hp hw he
  constructor
  assumption
  assumption
  assumption
  assumption
  assumption
  assumption
  omega

theorem tends_error [Fintype D] [Fintype «J»] lower :
    Tendsto (S.error · lower) atTop <| 𝓝 0 := by
  have zero {ι } [Fintype ι] (f : ℝ → ι → ℝ)
      (h : Q j Tendsto (f · j) atTop <| 𝓝 0)  := by
    simpa using tendsto_finsetSum Finset.univ μ j _ h j
  refine zero _ k zero _ ν i zero _ ν j J
  simp_rw [slotErr, sent_core]
  simpa  [Trajectory.target, (by
    unfold γ η; ring : S.γ .. - S.η .. = S.δ i + (P.win i).slope ..), target, path, band, core]
      using
    X S.path i F P.core i tends_sent F S.γ i F S.η i .. |>.const_mul _

variable [Fintype D]
/-- Exact residual reduction, across sensors and pieces. -/
def adjustment («T» : ℝ)  :=
  S i S a a.val.mass *
    ∫ r, X S.path i a reduction F S.γ i «T» r ∂logHaar

theorem tends_adjustment : Tendsto S.adjustment atTop <| 𝓝 <| P.correction v κ S.β := by
  apply tendsto_finsetSum
  intro i _
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, (by
    simpa [P.win i |>.cut.partition_parts.mass] using Finset.sum_attach .. |>.symm : (P.win
      i).cut.I.mass = ∑ a : P.Piece i, a.val.mass), (by
    simp  [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul] : S j prob .. *
      S.β .. + (P.win i).slope .. =
      S j prob F P.base i j * S.γ i j), Finset.sum_mul]
  exact tendsto_finsetSum _ μ a _ S.path .. |>.tends_reduction _ |>.const_mul a.val.mass

variable [Bose] {«T» L}
variable [Fintype «J»]

variable {«S»} in
theorem Run.final_bound [Finite «X»] [Nonempty «X»] («R» : S.Run «T» L) (h : R.Bracket) {ε } :
    (Q lower S.error «T» lower ≤ ε / 2) → |S.adjustment «T» - P.correction v κ S.β| ≤ ε / 2 → Near
    (R.raw - P.baseline S.h «T» L R.b) C R.protocol W P.correction v κ S.β ε :=
  by
  intro he ha
  apply Near.diff
  exact abs_le.mpr mk F V neg_le_neg w const_le.mpr he _ trans h.1 h.2.trans <| const_le.mpr <| he
    _
  rwa [Near, (by
    unfold baseline backing baseCost
    rw [← mk_sub, mk_eq_const]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine tendsto_finsetSum _ μ i _ tendsto_finsetSum _ μ a _ J
    have h₀ := R.ok.nominal i a
    have h := R.ok.curve i a
    rw [curve, S.path_curve] at h
    rw [S.path_curve] at h₀
    apply (Bose.tends_μ L.lab a.val L.tendsto_b <| Trajectory.integrable_reduction _ _ h₀ h).congr
    intro
    simp_rw [S.path_curve]
    exact integral_sub (integral_ready _ _ _ h₀.radial_resid)
        <| integral_ready _ _ _ h.radial_resid : P.baseline S.h «T» L R.b - R.backing = const L.u
        F S.adjustment «T»), ← map_sub, ← const_abs, const_le]
