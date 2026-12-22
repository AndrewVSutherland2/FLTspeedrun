-- Revised for ShortFLT6, adapted from OpenAI.
import Mathlib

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
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact
/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

section
variable (p : Option Nat.Primes)
instance : NontriviallyNormedField <| closureAt p := by cases p <;> infer_instance
instance : CharZero <| closureAt p := by cases p <;> infer_instance
instance : IsAlgClosed <| closureAt p := by cases p <;> infer_instance
end
end

namespace Emb
/-! ## Restricting embeddings -/

open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    i (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  use τ.toRingHom, τ.comp_algebraMap

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    σ : Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  rw [Nat.card_congr (⟨fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property },
      fun τ ↦ .mk τ.toRingHom τ.comp_algebraMap,
      fun _ ↦ rfl,
      fun _ ↦ rfl⟩ : {τ : F →+* A // τ.comp _ = σ} ≃ (F →ₐ[E] A)), Nat.card_eq_fintype_card,
        AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp i (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers σ : Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F
  exact Fintype.card_eq_nat_card ▸ card_fiber_comp σ
  apply mul_left_cancel₀ <| show (Fintype.card <| F →+* A : ℝ) ≠ 0 from by positivity
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' ..]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, NumberField.Embeddings.card,
    NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank .. : ℝ)]
end
end Emb
end OAI.NumberTheory.Transcendence.Arith
