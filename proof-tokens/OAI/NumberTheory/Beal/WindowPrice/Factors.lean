-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Mean.Refine

/-!
# Scale averaging

We need a mean on positive factors with the property that, to prove the
mean of f is ≤ c, we can show that f ≤ c in weighted average on every
dilate of a finite template (multiset). Weight is the factor itself.

An invariant mean would do. For convenience we construct an appropriate
mean directly. Indeed, two templates have a joint refinement (all pairwise
products). We use general results on means rather than introducing another
ultrafilter limit.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Mean
abbrev Factor := {x : ℝ // 0 < x}
def targets  :=
  {f | Bdd f ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → Factor),
    ∀ g , 0 ≤ ∑ j, (g * w j).val * f (g * w j)}

lemma plus {f h } (hf : f ∈ targets) (hh : h ∈ targets) : f + h ∈ targets := by
  obtain ⟨bf, I, _, _, u, hf⟩ := hf
  obtain ⟨bh, J, _, _, v, hh⟩ := hh
  use bf.add bh, I × J, inferInstance, inferInstance, fun p => u p.1 * v p.2
  intro g
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  apply add_nonneg
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_nonneg
  intro j _
  simpa only [mul_comm _ <| v j, ← mul_assoc] using hf _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro i _
  simpa only [mul_assoc] using hh <| g * u i

lemma exists_targets : ∃ m : Mean Factor, ∀ f ∈ targets, 0 ≤ m f := by
  refine solve _ ⟨Bdd.const 0, Unit, inferInstance, inferInstance, fun _ => 1, by simp⟩
    (fun _ hf _ hh => ⟨_, plus hf hh, fun _ => le_rfl⟩) ?_ fun _ h => h.1
  rintro f ⟨-, J, _, _, w, hf⟩ ε hε
  by_contra! bad
  refine (hf 1).not_gt <| Finset.sum_neg (fun j _ => ?_) Finset.univ_nonempty
  exact mul_neg_of_pos_of_neg (1 * w j).2 <| (lt_add_of_pos_right _ hε).trans <| bad _

def factorMean  := exists_targets.choose
lemma factorMean_le {f } {c } (hf : Bdd f)
    {J : Type} [Fintype J] [Nonempty J] (w : J → Factor)
    (h : ∀ g , ∑ j, (g * w j).val * f (g * w j) ≤
      (∑ j, (g * w j).val) * c) : factorMean f ≤ c := by
  rw [← sub_nonneg, ← factorMean.const c, ← Mean.sub]
  refine exists_targets.choose_spec _ ⟨(Bdd.const c).sub hf,
    J, inferInstance, inferInstance, w, fun g => ?_⟩
  simpa only [mul_sub, Finset.sum_sub_distrib,  Finset.sum_mul] using sub_nonneg.mpr <| h g
end OAI.NumberTheory.Beal.WindowPrice
