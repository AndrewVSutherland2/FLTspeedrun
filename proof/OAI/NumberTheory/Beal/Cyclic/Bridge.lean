module -- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib.FieldTheory.Galois.GaloisClosure

public import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Cyclic.BridgeBounds

noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic

open Bridge Spectral Real OAI.NumberTheory.Transcendence.Arith NumberField

open Shape

private lemma exists_field {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K, inferInstance, hK, ?_, K.toIntermediateField.val.toRingHom, ?_⟩
  · exact K.isGalois
  exact fun x hx ↦ ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩

public theorem global_of_spectral (hsi : SpectralInequality)
    (X Y : ℤ) (A : ℝ) (hy : Y ≠ 0) (hne : X ≠ Y)
    (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A)
    {t : Nat.Primes → ℝ} (hl : ∀ p : Nat.Primes, Fiber.Input (X : PadicAlgCl p.val) Y (t p))
    (hbig : 21 ≤ A) : 0.5507 * log ‖((X-Y : ℤ):ℂ)‖ ≤ A + Fiber.expense := by
  obtain ⟨w, hw⟩ := exists_root Qbar
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((X:Qbar) / Y) (by decide : 0 < 4)
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field ((Set.finite_singleton z).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨z', rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw' : Root w' := f.injective (by simpa [Shape.Root] using hw)
  have hz' : z'^4 * Y = (X:K) := by
    apply f.injective
    rw [map_mul, map_pow, map_intCast, map_intCast, hz, div_mul_cancel₀ _ (by exact_mod_cast hy)]
  exact field_bound hsi hy hne hw' hz' hA hl hbig

end OAI.NumberTheory.Beal.Cyclic
