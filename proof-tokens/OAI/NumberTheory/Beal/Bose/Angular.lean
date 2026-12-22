-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.ProbeCalculus.Partition

noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone Filter MeasureTheory Topology
/-- Sector additivity. -/
def Angular (f : Sector → ℝ)  := ∀ ⦃I J K ⦄, I.Split J K → f I = f J + f K
theorem Angular.sub {f g } (hf : Angular f) (hg : Angular g) :
    Angular fun I => f I - g I := by
  intro _ _ _ h
  dsimp ; rw [hf h, hg h]; abel
theorem Angular.add {f g } (hf : Angular f) (hg : Angular g) :
    Angular fun I => f I + g I := by
  intro _ _ _ h
  dsimp ; rw [hf h, hg h]; abel
theorem Angular.mul {f } (hf : Angular f) c : Angular fun I => c * f I :=
  by
  intro _ _ _ h
  dsimp ; rw [hf h, mul_add]
theorem angular_mass : Angular Sector.mass := fun I J K h => le_antisymm (sup_le h.left_le
  h.right_le)
      (Sector.le_iff.mpr <| by simp; use .inl h.1.ge, .inr h.2.2.ge) ▸ Sector.mass_add h.2.1

/-- Every sufficiently large sector can be split around `I`. -/
theorem eventually_split I :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  filter_upwards [eventually_ge_atTop ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩] with D h
  have h₂  := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨.mk _ _ <| lt_of_le_of_lt (Sector.le_iff.mp h).1 <| sub_lt_self _ one_pos, .mk _ _ h₂, .mk
    _ _ <| I.lt.trans h₂, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto {f g } (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b }
    (h : Tendsto g atTop <| 𝓝 b) I : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  exact show f I ≤ f D by rw [hf h₁, hf h₂]; linarith [hf0 J, hf0 K].trans <| hg D

theorem tends_mass : Tendsto Sector.mass atTop <| 𝓝 1 := by
  let J (n : ℕ) : Sector
  use -(n+1), n+1
  linarith
  have lim := tendsto_atTop_iSup (f := fun I : Sector => slopeVol I) fun _ _ => measure_mono
  rw [(by
    apply le_antisymm <| iSup_le fun _ => prob_le_one
    rw [← measure_univ (μ := slopeVol), ← (by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    grind : ⋃ n, J n = Set.univ), (by
    intro _ _ h
    apply Sector.le_iff.mpr
    dsimp [J]; constructor <;> gcongr : Monotone J).measure_iUnion]
    exact iSup_le fun n => le_iSup (fun I : Sector => slopeVol I) _ : ⨆ I : Sector, slopeVol I = 1)]
      at lim
  exact (ENNReal.tendsto_toReal <| by simp).comp lim
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
