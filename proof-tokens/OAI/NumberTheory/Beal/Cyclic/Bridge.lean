module -- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib.FieldTheory.Galois.GaloisClosure
public import OAI.NumberTheory.Beal.Cyclic.Gain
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

private lemma totally_complex {K : Type} [Field K] {w : K} (h : Root w) : IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

public theorem global_of_spectral (hsi : SpectralInequality) (hlb : LocalBridge) :
    Global Shape.Local := by
  intro X Y q A g hy hne hq htop hg hA hl hbig
  obtain ⟨w, hw⟩ := exists_root Qbar
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((X:Qbar) / Y) (by decide : 0 < 4)
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field ((Set.finite_singleton z).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨z', rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw' : Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' : z'^4 * Y = (X:K) := by
    apply f.injective
    rw [map_mul, map_pow, map_intCast, map_intCast, hz, div_mul_cancel₀ _ (by exact_mod_cast hy)]
  exact field_bound hsi hlb hq htop hy hne hw' hz' hg hA hl hbig
end OAI.NumberTheory.Beal.Cyclic
