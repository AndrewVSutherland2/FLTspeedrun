import FLT.Terms
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
variable {A «B» : Type*} [AddCommMonoid A] [AddCommMonoid «B»]
/-- Prices from all decompositions. -/
def offers (f : A → ℝ) (x : A)  :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), S i y i = x ∧
    r = S i f F y i}

section
variable (f) (x : A)
/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def hull := sInf <| offers f x
lemma single_mem_offers : f x ∈ offers f x :=
  by
  use Unit, inferInstance, Function.const _ x
  constructor
  simp
  simp
lemma offers_nonempty : offers f x |>.Nonempty := mk _ single_mem_offers ..
end

variable {f : A → ℝ} {g} (hf : Q x Z f x)
include hf
lemma offers_lower x : 0 ∈ lowerBounds G offers f x := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg μ _ _ hf _

lemma hull_glb x : IsGLB G offers f x <| hull f x :=
  isGLB_csInf Res offers_nonempty mk _ offers_lower hf _
lemma hull_nonneg x : Z hull f x := hull_glb hf _ |>.2 <| offers_lower hf _
lemma hull_le x : hull f x ≤ f x := hull_glb hf _ |>.1 <| single_mem_offers ..
lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm (hull_glb hf _ |>.1 J) <| hull_nonneg hf _
  use Empty, inferInstance, 0
  constructor
  simp
  simp

lemma hull_add_le x y : hull f B x y ≤ hull f x + hull f y := by
  apply (hull_glb hf _ |>.add <| hull_glb hf _).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨«J», _, «u», rfl, rfl⟩, rfl⟩
  exact hull_glb hf _ |>.1 ⟨_, inferInstance, Sum.elim z «u», by simp, by simp⟩

lemma hull_sum_le {I } s (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f F x i :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A)  s
    _ V hull_zero hf le μ _ _ hull_add_le hf ..

lemma hull_map_le_mul (hg : Q y Z g y) (e : A →+ «B») {r }
    (hr : Z r) (h : Q x g F e x ≤ r * f x) x : hull g F e x ≤ r * hull f x := by
  apply hull_glb hf _ |>.mul_left hr |>.2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp
  rw [map_sum, Finset.mul_sum]
  exact hull_sum_le hg .. |>.trans <| Finset.sum_le_sum μ _ _ hull_le hg _ |>.trans <| h _

lemma hull_map_le (hg : Q y Z g y) (e : A →+ «B») (h : Q x g F e x ≤ f x) x :
    hull g F e x ≤ hull f x := one_mul G hull f x ▸ hull_map_le_mul hf hg e zero_le_one (by simpa) x
