import Mathlib
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
/-- Prices from all decompositions. -/
def offers (f : A → ℝ) (x : A)  :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}

/-- Greatest subadditive minorant of a nonnegative function,
with value zero at zero. -/
def hull f (x : A) := sInf <| offers f x
lemma single_mem_offers f (x : A) : f x ∈ offers f x :=
  by
  use Unit, inferInstance, fun _ => x
  constructor
  simp
  simp
lemma offers_nonempty f (x : A) : (offers f x).Nonempty := ⟨_, single_mem_offers ..⟩

variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf
lemma offers_lower x : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _

lemma hull_glb x : IsGLB (offers f x) <| hull f x :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩
lemma hull_nonneg x : 0 ≤ hull f x := (hull_glb hf _).2 <| offers_lower hf _
lemma hull_le x : hull f x ≤ f x := (hull_glb hf _).1 <| single_mem_offers ..
lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) <| hull_nonneg hf _
  use Empty, inferInstance, 0
  constructor
  simp
  simp

lemma hull_add_le x y : hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add <| hull_glb hf _).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨_, inferInstance, Sum.elim z u, by simp, by simp⟩

lemma hull_sum_le {I } s (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A)  s
    _ (hull_zero hf).le fun _ _ => hull_add_le hf ..

lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r }
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) x : hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp 
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans <| h _

lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B) (h : ∀ x, g (e x) ≤ f x) x :
    hull g (e x) ≤ hull f x := one_mul (hull f x) ▸ hull_map_le_mul hf hg e zero_le_one (by simpa) x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
