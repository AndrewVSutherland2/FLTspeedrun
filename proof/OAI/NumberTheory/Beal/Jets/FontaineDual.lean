module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open DualNumber TrivSqZeroExt

section

variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]

open KaehlerDifferential TensorProduct

-- Smoothness of K splits the conormal map, so the differential of the kernel
-- generator survives in the fiber. Pair it with a functional taking value one.
set_option maxHeartbeats 500000 in
private lemma dual_surj [IsDomain S] (f : S →+* K) (u : S) (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth ℚ K := .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  let := f.toAlgebra
  let g := (IsScalarTower.toAlgHom ℤ S K).kerSquareLift
  have nil : IsNilpotent (RingHom.ker g.toRingHom) :=
    ⟨2, by unfold g; rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]; rfl⟩
  have sg : Function.Surjective g := Function.Surjective.of_comp
    (g := Ideal.Quotient.mk _) (show Function.Surjective f from surj)
  obtain ⟨L, hL⟩ := (retractionKerCotangentToTensorEquivSection (R := ℤ)
    (show Function.Surjective (algebraMap S K) from surj)).symm
    ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) g sg nil,
      AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) g sg nil)⟩
  let a : RingHom.ker (algebraMap S K) := ⟨u, (ker u).mpr dvd_rfl⟩
  have ne : (1 : K) ⊗ₜ[S] D ℤ S u ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun hL ((RingHom.ker (algebraMap S K)).toCotangent a)
    change L ((1 : K) ⊗ₜ[S] D ℤ S u) = _ at hz
    rw [h, map_zero, LinearMap.id_apply, eq_comm, Ideal.toCotangent_eq_zero] at hz
    have hk : RingHom.ker (algebraMap S K) = Ideal.span {u} :=
      Ideal.ext fun x => (ker x).trans Ideal.mem_span_singleton.symm
    change u ∈ _ at hz
    rw [hk, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨x, hx⟩ := hz
    have : 1 = u * x := mul_left_cancel₀ hu (by rw [mul_one, ← mul_assoc, ← sq, ← hx])
    simpa [(ker u).mpr dvd_rfl] using congrArg f this
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K ne
  -- Pair the universal derivation with the negative functional, so d(u) = -1.
  let d := ((-φ).restrictScalars S ∘ₗ TensorProduct.mk S K _ 1).compDer (D ℤ S)
  refine ⟨{ toFun := fun x => (⟨f x, d x⟩ : DualNumber K)
            map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero d)
            map_one' := TrivSqZeroExt.ext (map_one f) d.map_one_eq_zero
            map_add' := fun x y => TrivSqZeroExt.ext (map_add f x y) (map_add d x y)
            map_mul' := fun x y => TrivSqZeroExt.ext (map_mul f x y) ?_ },
            fun _ => rfl, congrArg Neg.neg hφ⟩
  exact (d.leibniz x y).trans (congrArg (f x * d y + ·) (mul_comm (f y) (d x)))

end

variable {p : Nat.Primes} (F : Fontaine p)

lemma exists_dual :
    ∃ g : F.A →+* DualNumber ℂ_[p], (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i := algebraMap F.A L
  have hu (y : P.primeCompl) : IsUnit (F.θ y) := isUnit_iff_ne_zero.mpr y.property
  let f : L →+* ℂ_[p] := IsLocalization.lift hu
  have hf x : f (i x) = F.θ x := IsLocalization.lift_eq hu x
  have surj : Function.Surjective f := by
    refine (IsLocalization.lift_surjective_iff hu).mpr (fun x => ?_)
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨(F.bracket x,1), by simp [F.bracket_spec hx]⟩
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have he : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le)
    have : F.θ (F.bracket x⁻¹) ≠ 0 := he.symm ▸ inv_ne_zero hn
    exact ⟨(1, ⟨F.bracket x⁻¹, this⟩), by simp [he,hn]⟩
  have hk x : f x = 0 ↔ i F.param ∣ x := by
    have h : (RingHom.ker f).under F.A = Ideal.span {F.param} := by
      ext y
      rw [Ideal.mem_span_singleton]
      change f (i y) = 0 ↔ _
      rw [hf]
      refine ⟨F.ker y, ?_⟩
      rintro ⟨z,rfl⟩
      simp
    rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L (RingHom.ker f), h,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hinj : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨g,hg,hgu⟩ := dual_surj f _ surj hk ((map_ne_zero_iff _ hinj).mpr F.param_ne)
  exact ⟨g.comp i, fun x => (hg (i x)).trans (hf x), hgu⟩

def dual : F.A →+* DualNumber ℂ_[p] :=
  @Classical.epsilon _ ⟨(algebraMap ℂ_[p] _).comp F.θ⟩
    fun g => (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1

lemma dual_spec : (∀ x, fst (F.dual x) = F.θ x) ∧ snd (F.dual F.param) = -1 :=
  Classical.epsilon_spec F.exists_dual

@[simp] lemma fst_dual x : fst (F.dual x) = F.θ x := F.dual_spec.1 x

@[simp] lemma snd_dual_param : snd (F.dual F.param) = -1 := F.dual_spec.2

/-- Teichmüller fractions, as a subset of the dual numbers. -/
def Fraction (x : DualNumber ℂ_[p]) : Prop :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a

lemma frac_mul {x y} (hx : F.Fraction x) (hy : F.Fraction y) : F.Fraction (x*y) := by
  obtain ⟨a, ha, b, hb⟩ := hx
  obtain ⟨c, hc, d, hd⟩ := hy
  exact ⟨_, mul_mem ha hc, _, mul_mem hb.1 hd.1, by rw [map_mul]; exact mul_ne_zero hb.2.1 hd.2.1,
    by rw [map_mul, mul_mul_mul_comm, hb.2.2, hd.2.2, map_mul]⟩

lemma frac_range {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ 1) : x ∈ F.dual.range := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  have hn : ‖F.θ a‖ ≤ ‖F.θ b‖ := by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha hn
  have hu : IsUnit (F.dual b) := by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← he, mul_comm])⟩

def jet (x : ℂ_[p]) : DualNumber ℂ_[p] :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹

lemma jet_spec x : fst (F.jet x) = x ∧ F.Fraction (F.jet x) := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, by simp⟩
  next h =>
    have hn : x ≠ 0 := by rintro rfl; simp at h
    have hs : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le)
    rw [fst_inv, F.fst_dual, hs, inv_inv]
    have hne : F.θ (F.bracket x⁻¹) ≠ 0 := by rw [hs]; exact inv_ne_zero hn
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, hne, ?_⟩
    simp_all [map_one, F.fst_dual, TrivSqZeroExt.inv_mul_cancel]

@[simp] lemma fst_jet x : fst (F.jet x) = x := (F.jet_spec x).1

def D (x : ℂ_[p]) := snd (F.jet x)

lemma D_of {x} (hx : ‖x‖ ≤ 1) : snd (F.dual (F.bracket x)) = F.D x := by rw [D, jet, ite_eq_left hx]

@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp

lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [F.fst_dual] at h0
  obtain ⟨b,rfl⟩ : F.param ∣ a := F.ker _ h0
  simp_all [F.norm_le]

lemma scale_mem (z : ℂ_[p]) {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ ‖z‖) :
    F.jet z⁻¹ * x ∈ F.dual.range := by
  refine F.frac_range (F.frac_mul (F.jet_spec _).2 hx) ?_
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h (norm_nonneg _)

lemma scale_bound {x} {z : ℂ_[p]} (hz : z ≠ 0) (h0 : fst x = 0)
    (hr : F.jet z⁻¹ * x ∈ F.dual.range) : ‖snd x‖ ≤ ‖z‖ := by
  have := F.range_bound hr (by rw [fst_mul, h0, mul_zero])
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz)] at this

lemma D_add x y : ‖F.D (x+y) - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], ‖z‖ = max ‖x‖ ‖y‖ :=
    (max_choice ..).elim (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
  have hn : 0 < ‖z‖ := hz.symm ▸ lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left ..)
  rw [← hz]
  refine F.scale_bound (x := F.jet (x+y) - F.jet x - F.jet y) (norm_pos_iff.mp hn) (by simp) ?_
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  · exact IsUltrametricDist.norm_add_le_max ..
  · exact le_max_left ..
  · exact le_max_right ..

lemma D_mul x y : ‖F.D (x*y) - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖snd (F.jet (x*y) - F.jet x * F.jet y)‖ ≤ ‖x*y‖ := by
    refine F.scale_bound (mul_ne_zero hx hy) (by simp) ?_
    rw [mul_sub]
    exact sub_mem (F.scale_mem _ (F.jet_spec _).2 (by simp))
      (F.scale_mem _ (F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2) (by simp))
  rw [snd_sub, DualNumber.snd_mul, F.fst_jet, F.fst_jet, norm_mul] at h
  rwa [sub_sub, mul_comm y]

end Fontaine
end OAI.NumberTheory.Beal.Jets
