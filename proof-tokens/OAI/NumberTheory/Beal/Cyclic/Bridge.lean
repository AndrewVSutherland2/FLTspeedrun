import OAI.NumberTheory.Beal.Cyclic.BridgeBounds
-- Revised for ShortFLT9, adapted from OpenAI.

namespace OAI.NumberTheory.Beal.Cyclic
open Bridge Spectral   NumberField
  Shape
lemma exists_field {«S» } : S.Finite → ∃ («K» : Type) (_ : Field «K») (_ : NumberField «K») (_ :
    IsGalois ℚ «K»)
      (f : «K» →+* Qbar), «S» ⊆ Set.range f := by
  intro h
  have := h.to_subtype
  let := FiniteGaloisIntermediateField.adjoin ℚ «S»
  refine ⟨this, inferInstance, NumberField.of_module_finite ℚ this, J,
    this.toIntermediateField.val.toRingHom, J⟩
  exact this.isGalois
  intro x hx
  use mk x FiniteGaloisIntermediateField.subset_adjoin ℚ «S» hx
  rfl

theorem global_of_spectral : SpectralInequality → LocalBridge → Global Shape.Local := by
  intro hsi hlb «X» Y q A g hy hne hq htop hg hA hl hbig
  obtain ⟨«w», hw⟩ := (by
    apply IsAlgClosed.exists_pow_nat_eq
    decide : ∃ «w» : Qbar, Root «w»)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq J C T «X» Qbar Y (by decide : OVal 4)
  obtain ⟨«K», _, _, _, f, hf⟩ := exists_field <| Set.finite_singleton z |>.insert «w»
  obtain ⟨w', rfl⟩ := hf <| Set.mem_insert ..
  obtain ⟨z', rfl⟩ := hf <| Set.mem_insert_of_mem _ <| Set.mem_singleton _
  have hw' : Root w'
  apply f.injective
  simpa [Shape.Root] using hw
  have : IsTotallyComplex «K»
  constructor
  intro v
  refine receipt v.embedding (ν hv J) v.mk_embedding
  exact hw'.map v.embedding K conj_ne RingHom.congr_fun hv w'
  exact field_bound hsi hlb hq htop hy hne hw' (by
    apply f.injective
    rw [map_mul, map_pow, map_intCast, map_intCast, hz, div_mul_cancel₀ _ <| by exact_mod_cast hy] :
      z'^4 * Y = «X») hg hA hl hbig
