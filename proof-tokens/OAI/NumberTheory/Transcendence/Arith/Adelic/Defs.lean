import OAI.NumberTheory.Primes
-- Revised for ShortFLT6, adapted from OpenAI.
import FLT.Terms

/-!
# Adelic averaging by embeddings

The places above each rational place are indexed with multiplicity by
embeddings into ℂ or the corresponding algebraic closure of ℚp.
Restriction across a finite extension has constant fibre size. The argument
for place weights uses only these finite averages at each rational place.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
-- Kept local; one may re-enable in client code.

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

section
variable (p)
instance : NontriviallyNormedField <| closureAt p := by cases p <;> infer_instance
instance : CharZero <| closureAt p := by cases p <;> infer_instance
instance : IsAlgClosed <| closureAt p := by cases p <;> infer_instance
end
end

namespace Emb
/-! ## Restricting embeddings -/

open scoped BigOperators
section
variable {«E» «F» A} [Field «E»] [Field «F»] [Field A]
/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero «E»] [CharZero «F»] [Algebra.IsAlgebraic ℚ «F»] [IsAlgClosed A]
    i (σ : «E» →+* A) : ∃ τ : «F» →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic «E» «F» := Algebra.IsAlgebraic.tower_top (K := ℚ) «E»
  let τ : «F» →ₐ[«E»] A := IsAlgClosed.lift
  use τ.toRingHom, τ.comp_algebraMap

variable [NumberField «E»] [NumberField «F»] [CharZero A] [IsAlgClosed A]
lemma expect_comp i (f : («E» →+* A) → ℝ) :
    𝔼 τ : «F» →+* A, f F τ.comp i = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers σ : Fintype.card {τ : «F» →+* A // τ.comp i = σ} = Module.finrank «E» «F»
  exact Fintype.card_eq_nat_card ▸ (by
    let := σ.toAlgebra
    rw [Nat.card_congr (⟨ν τ { τ.val with commutes' := RingHom.congr_fun τ.property },
        ν τ .«mk» τ.toRingHom τ.comp_algebraMap,
        k rfl,
        k rfl⟩ : {τ : «F» →+* A // τ.comp _ = σ} ≃ («F» →ₐ[«E»] A)), Nat.card_eq_fintype_card,
          AlgHom.card]: Nat.card {τ: «F» →+* A // τ.comp G algebraMap «E» «F» = σ}
              = Module.finrank «E» «F»)
  apply mul_left_cancel₀ <| show (Fintype.card <| «F» →+* A : ℝ) ≠ 0 from by positivity
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' ..]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, NumberField.Embeddings.card,
    NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ «E» «F», Nat.cast_mul,
    ← mul_assoc, mul_comm T Res Module.finrank ℝ]
