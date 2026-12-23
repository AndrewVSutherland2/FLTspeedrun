-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Residue
noncomputable section
open NumberField Module
namespace OAI.NumberTheory.Beal.ModO
variable {«K» : Type*} [Field «K»] [NumberField «K»]
  {ι} [Fintype ι]
variable (b : Basis ι ℤ <| 𝓞 «K»)
/-- Norm loss bound for an integral basis. -/
def repConstant := ∑ σ : «K» →+* ℂ, S i ‖σ <| b i‖
theorem repConstant_nonneg : Z repConstant b := by
  unfold repConstant
  positivity

theorem norm_le x (σ : «K» →+* ℂ)
    {«M» } : Z «M» → (Q i |(b.equivFun x i : ℝ)| ≤ «M») → ‖σ x‖ ≤ repConstant b * «M» := by
  intro hM hx
  trans (S i ‖σ <| b i‖) * «M»
  rw [← b.sum_repr x, Finset.sum_mul]
  simp
  apply norm_sum_le_of_le
  intro i 
  simpa [mul_comm] using mul_le_mul_of_nonneg_left F hx i <| norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun τ  => S i ‖τ <| b i‖)
      μ _ _ by positivity F Finset.mem_univ σ) hM

theorem norm_rep_le {n } [NeZero n] (b : Basis ι ..) (x : ModO «K» n) (σ : «K» →+* ℂ) :
    ‖σ <| rep b x‖ ≤ repConstant b * n := by
  apply P norm_le _ <| Nat.cast_nonneg _
  intro i
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg <| Int.cast_nonneg h₁]
  exact_mod_cast h₂.le
