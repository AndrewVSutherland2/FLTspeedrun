module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.ProbeCalculus.Partition

public noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone Filter MeasureTheory Topology
/-- Sector additivity. -/
@[expose] def Angular (f : Sector → ℝ) : Prop := ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K
theorem Angular.sub {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I - g I) := fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel
theorem Angular.add {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I + g I) := fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel
theorem Angular.mul {f : Sector → ℝ} (hf : Angular f) (c : ℝ) : Angular (fun I => c * f I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, mul_add]
theorem angular_mass : Angular Sector.mass := by
  intro I J K h
  have e : J ⊔ K = I :=
    le_antisymm (sup_le h.left_le h.right_le)
      (Sector.le_iff.mpr (by simp; exact ⟨.inl h.1.ge, .inr h.2.2.ge⟩))
  rw [← e]
  exact Sector.mass_add h.2.1

/-- Every sufficiently large sector can be split around `I`. -/
theorem eventually_split (I : Sector) :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  let D₀ : Sector := ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩
  filter_upwards [eventually_ge_atTop D₀] with D h
  have h₁ : D.lo < I.lo := lt_of_le_of_lt (Sector.le_iff.mp h).1 (sub_lt_self _ one_pos)
  have h₂ : I.hi < D.hi := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨⟨_,_,h₁⟩, ⟨_,_,h₂⟩, ⟨_,_,I.lt.trans h₂⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto {f g : Sector → ℝ} (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b : ℝ}
    (h : Tendsto g atTop (𝓝 b)) (I : Sector) : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  exact (show f I ≤ f D by rw [hf h₁, hf h₂]; linarith [hf0 J, hf0 K]).trans (hg D)

theorem tends_mass : Tendsto Sector.mass atTop (𝓝 1) := by
  let J (n : ℕ) : Sector := ⟨-(n+1), n+1, by linarith⟩
  have hm : Monotone (fun n => (J n : Set ℝ)) := fun _ _ h =>
    Sector.le_iff.mpr (by dsimp [J]; constructor <;> gcongr)
  have hu : ⋃ n, (J n : Set ℝ) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    grind
  have full : (⨆ I : Sector, slopeVol I) = 1 := by
    refine le_antisymm (iSup_le fun _ => prob_le_one) ?_
    rw [← measure_univ (μ := slopeVol), ← hu, hm.measure_iUnion]
    exact iSup_le fun n => le_iSup (fun I : Sector => slopeVol I) (J n)
  have lim := tendsto_atTop_iSup (f := fun I : Sector => slopeVol I) (fun _ _ h => measure_mono h)
  rw [full] at lim
  rw [← ENNReal.toReal_one]
  exact (ENNReal.tendsto_toReal (by simp)).comp lim
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
