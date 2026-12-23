-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral

/-!
Basic lemmas on spectral input data (`OAI.NumberTheory.Beal.Spectral`).
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]
namespace Flag
variable («F» : Flag)
section Map
variable {«R» «S»}
theorem map_pivot [Ring «R»] [Ring «S»] (f : «R» →+* «S») z :
    f F F.pivot z = F.pivot (f <| z ·) := by simp [pivot]
theorem map_cross [Ring «R»] [Ring «S»] (f : «R» →+* «S») z :
    f F F.cross z = F.cross (f <| z ·) := by simp [cross]
theorem map_slope [Field «R»] [Field «S»] (f : «R» →+* «S») z :
    f F F.slope z = F.slope (f <| z ·) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]
end Map

section Coords
variable {«R»} [CommRing «R»] (a : «R»)
theorem det_cast : T F F.α 0 «R» * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ T z «R») h

theorem α_ne_zero [Nontrivial «R»] : (ν i T F F.α i «R») ≠ 0 := by
  intro h
  have hd := F.det_cast («R» := «R»)
  simp [congrFun h] at hd

theorem coords (z : Fin 2 → «R») i : z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  linear_combination -z 0 * F.det_cast («R» := «R»)
  linear_combination -z 1 * F.det_cast («R» := «R»)

theorem pivot_smul z : F.pivot (a • z) = a * F.pivot z := by
  simp [pivot, mul_assoc, mul_sub]

theorem cross_smul z : F.cross (a • z) = a * F.cross z := by
  simp  [cross, Pi.smul_apply, smul_eq_mul]
  ring
end Coords

theorem fits_iff v (z : Fin 2 → K) :
    F.Fits v z ↔ F.FitsLocal (v.embedding <| z ·) := by
  rw [FitsLocal, ← map_pivot, map_ne_zero_iff _ v.embedding.injective, ← map_slope, Fits]

theorem Fits.smul {v } {z : Fin 2 → K} {«F» : Flag}
    (h : F.Fits v z) {a : K} (ha : a ≠ 0) : F.Fits v <| a • z := by
  rw [Fits, pivot_smul, (by
    rw [slope, pivot_smul, cross_smul, mul_div_mul_left _ _ ha, slope] : F.slope (a • z)
        = F.slope z)]
  use mul_ne_zero ha h.1
  exact h.2

theorem Null.psi_eq_zero {«F» : Flag} (h : F.Null) band :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]
end Flag

theorem delta_smul v {z } (hz : z ≠ 0) {a : K} : a ≠ 0 → delta v (a • z) = -log F v.abv a
    + delta v z :=
  by
  intro ha
  simp only [delta, Pi.smul_apply, smul_eq_mul, map_mul]
  have hLocal : OVal max w v.abv z 0 w v.abv z 1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  exact v.abv.pos hi |>.trans_le <| le_max_left ..
  exact v.abv.pos hi |>.trans_le <| le_max_right ..
  rw [← mul_max_of_nonneg _ _ <| v.abv.nonneg _, log_mul V v.abv.pos ha ne' hLocal.ne']
  ring

theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (delta · z) :=
  eventually_cofinite.mp <| (by
  filter_upwards [Place.eventually_iff_fin.mp <| Place.eventually_log _,
    Place.eventually_iff_fin.mp <| Place.eventually_log _] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice _ <| v.abv _ with h | h
  exact h ▸ h₀
  rwa [h] : tail v cofinite delta v z = 0)

namespace Flag
theorem abv_int_mul_le (v : FinPlace K) x (i : ℤ) : v.abv M x i ≤ v.abv x := by
  simp
  exact mul_le_of_le_one_right F v.abv.nonneg _
    <| v.isNonarchimedean.apply_intCast_le_one Res map_zero_le F map_one v.abv v.abv.map_neg

section
variable («F» : Flag) (v : FinPlace K)
theorem abv_pivot_le z :
    v.abv F F.pivot z ≤ max w v.abv z 0 w v.abv z 1 := by
  rw [pivot, sub_eq_add_neg]
  apply v.isNonarchimedean .. |>.trans
  rw [v.abv.map_neg]
  exact max_le_max Res abv_int_mul_le <| abv_int_mul_le ..

theorem abv_cross_le z :
    v.abv F F.cross z ≤ max w v.abv z 0 w v.abv z 1 := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply v.isNonarchimedean .. |>.trans
  rw [v.abv.map_neg, mul_comm _ <| z 0, mul_comm ..]
  exact max_le_max Res abv_int_mul_le <| abv_int_mul_le ..
end

variable {«F» : Flag} {v : FinPlace K} {z}
theorem vBound_iff {p : Nat.Primes} {«E» } [Norm «E»] {x : «E»} {e } :
    VBound p.val x cap e F log p.val ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < T p.val ℝ
  exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos <| zero_lt_one.trans hp, mul_neg,
    mul_div_cancel₀ _ V log_pos hp ne']

section
variable (h : F.Fits v z)
include h
theorem Fits.abv_slope : v.abv F F.slope z ≤ exp (-F.c) := by
  simpa only [ v.norm_embedding] using vBound_iff (p := v.resPrime).mp h.2.val

theorem Fits.der_slope (j : Jet v.resPrime.val) :
    ‖j.D <| v.embedding <| F.slope z‖ ≤ exp (-F.d) := vBound_iff (p := v.resPrime).mp <| h.2.der _
theorem Fits.abv_cross : v.abv F F.cross z ≤ exp (-F.c) * v.abv F F.pivot z :=
  by
  apply V div_le_iff₀ F v.abv.pos h.1 mp
  simpa [slope] using h.abv_slope
end
theorem Fits.delta_eq : F.Fits v z → delta v z = -log w v.abv F.pivot z := by
  have auxLemma («F» : Flag) (v : FinPlace K) z :
    max w v.abv z 0 w v.abv z 1 = max w v.abv F.pivot z w v.abv F.cross z
  have h i : v.abv F z i ≤ max ..
  exact F.coords z i ▸ v.isNonarchimedean .. |>.trans <| max_le_max Res abv_int_mul_le <|
    abv_int_mul_le ..
  exact le_antisymm G max_le F h 0 F h 1 <| max_le Res F.abv_pivot_le <| F.abv_cross_le ..
  intro h
  rw [delta, auxLemma «F», max_eq_left]
  exact h.abv_cross.trans <| mul_le_of_le_one_left F v.abv.nonneg _
    <| exp_le_one_iff.mpr <| neg_nonpos.mpr F.c_nonneg
end Flag

namespace Input
variable (s : Input K)
theorem finite_δ : HasFiniteSupport s.δ := finite_delta _
theorem finite_w : HasFiniteSupport (s.flag · |>.«w») := s.finite.subset names _ hv hn hv hn.1
theorem finite_psi : HasFiniteSupport ν v s.flag v |>.psi s.band :=
  s.finite.subset names _ hv hn hv <| hn.psi_eq_zero s.band
theorem exists_bound_w : E t Q v V s.flag v «w» ≤ t := by
  obtain ⟨t, ht⟩ := s.finite.image (s.flag · |>.«w») |>.insert 0 |>.bddAbove
  use t, ν v ht J
  by_cases hv : V s.flag v Null
  exact Or.inl hv.1
  exact Or.inr receipt v hv rfl
