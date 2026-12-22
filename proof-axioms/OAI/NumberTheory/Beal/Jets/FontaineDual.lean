module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open DualNumber TrivSqZeroExt

section

variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]

open Polynomial in
/-- A field of characteristic zero lifts through a kernel of square zero. Take a maximal
subring `T` that meets the kernel only in zero. It contains the inverses of its elements,
so it is a field. A transcendental element of `K` lifts to any preimage, and an algebraic
one to the root found by one Newton step, so `T` maps onto `K`. -/
private lemma exists_section {K R : Type*} [Field K] [CharZero K] [CommRing R] (f : R →+* K)
    (surj : Function.Surjective f) (nil : ∀ x, f x = 0 → x * x = 0) :
    ∃ σ : K →+* R, ∀ x, f (σ x) = x := by
  have unit (t : R) (h : f t ≠ 0) : ∃ s, t * s = 1 := by
    obtain ⟨s, hs⟩ := surj (f t)⁻¹
    have := nil (t * s - 1) (by rw [map_sub, map_mul, hs, mul_inv_cancel₀ h, map_one, sub_self])
    exact ⟨s * (2 - t * s), by linear_combination -this⟩
  obtain ⟨T, hT, max⟩ := zorn_le₀ {T : Subring R | ∀ x ∈ T, f x = 0 → x = 0} fun c hc h => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⊥, fun x hx h => ?_, by simp⟩
      obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hx
      rw [map_intCast, Int.cast_eq_zero] at h
      rw [h, Int.cast_zero]
    · refine ⟨sSup c, fun x hx => ?_, fun _ => le_sSup⟩
      obtain ⟨T, hT, hx⟩ := (Subring.mem_sSup_of_directedOn hne h.directedOn).1 hx
      exact hc hT x hx
  -- A lift that satisfies the equations of its image can be adjoined to `T`.
  have ext (y : R) (h : ∀ Q : T[X], f (Q.eval₂ T.subtype y) = 0 → Q.eval₂ T.subtype y = 0) :
      y ∈ T := by
    refine max (y := (eval₂RingHom T.subtype y).range) ?_ (fun t ht => ⟨C ⟨t, ht⟩, eval₂_C _ _⟩)
      ⟨X, eval₂_X _ _⟩
    rintro _ ⟨Q, rfl⟩
    exact h Q
  have inv (t : R) (ht : t ∈ T) (h : f t ≠ 0) : ∃ s ∈ T, t * s = 1 := by
    obtain ⟨s, hs⟩ := unit t h
    refine ⟨s, ext s fun Q hQ => ?_, hs⟩
    let : Invertible s := ⟨t, hs, mul_comm t s ▸ hs⟩
    rw [← eval₂_reverse_mul_pow T.subtype s Q] at hQ ⊢
    change f (Q.reverse.eval₂ T.subtype (⟨t, ht⟩ : T).1 * _) = 0 at hQ
    change Q.reverse.eval₂ T.subtype (⟨t, ht⟩ : T).1 * _ = 0
    have hs0 : f s ≠ 0 := fun h => by simpa [h] using congrArg f hs
    rw [map_mul, map_pow, mul_eq_zero_iff_right (pow_ne_zero _ hs0)] at hQ
    rw [show Q.reverse.eval₂ T.subtype (⟨t, ht⟩ : T).1 = _ from
      eval₂_at_apply T.subtype (⟨t, ht⟩ : T)] at hQ ⊢
    exact (congrArg (· * _) (hT _ (Subtype.prop _) hQ)).trans (zero_mul _)
  let φ := f.comp T.subtype
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun t h =>
    Subtype.ext (hT _ t.2 h)
  have : CharZero T := (φ.charZero_iff inj).2 inferInstance
  let : Field T := IsField.toField
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {t} h => by
        obtain ⟨s, hs, e⟩ := inv t.1 t.2 fun h' => h (Subtype.ext (hT _ t.2 h'))
        exact ⟨⟨s, hs⟩, Subtype.ext e⟩ }
  have full (x : K) : ∃ y ∈ T, f y = x := by
    let := φ.toAlgebra
    obtain ⟨y, rfl⟩ := surj x
    have key (Q : T[X]) (y) : f (Q.eval₂ T.subtype y) = aeval (f y) Q := hom_eval₂ _ _ _ _
    by_cases hx : IsIntegral T (f y)
    · let P := minpoly T (f y)
      have h0 : f (P.eval₂ T.subtype y) = 0 := (key _ _).trans (minpoly.aeval _ _)
      have h1 : f (P.derivative.eval₂ T.subtype y) ≠ 0 := by
        rw [key]
        exact (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
      obtain ⟨c, hc⟩ := unit _ h1
      let z := y + -(P.eval₂ T.subtype y * c)
      have hz : f z = f y := by rw [map_add, map_neg, map_mul, h0, zero_mul, neg_zero, add_zero]
      have hr : P.eval₂ T.subtype z = 0 := by
        obtain ⟨k, hk⟩ := binomExpansion (P.map T.subtype) y (-(P.eval₂ T.subtype y * c))
        rw [derivative_map, eval_map, eval_map, eval_map] at hk
        rw [hk]
        linear_combination (-(P.eval₂ T.subtype y)) * hc + (k * c ^ 2) * nil _ h0
      refine ⟨z, ext z fun Q hQ => ?_, hz⟩
      rw [key, hz] at hQ
      obtain ⟨q, rfl⟩ := minpoly.dvd T _ hQ
      rw [eval₂_mul, hr, zero_mul]
    · refine ⟨y, ext y fun Q hQ => ?_, rfl⟩
      by_contra h
      have hQ0 : Q ≠ 0 := by rintro rfl; exact h (eval₂_zero _ _)
      exact hx (isAlgebraic_iff_isIntegral.1 ⟨Q, hQ0, (key _ _).symm.trans hQ⟩)
  let e : T ≃+* K := .ofBijective φ ⟨inj, fun x => let ⟨y, hy, h⟩ := full x; ⟨⟨y, hy⟩, h⟩⟩
  exact ⟨T.subtype.comp e.symm, e.apply_symm_apply⟩

-- A lift of `K` to the quotient by `u ^ 2` identifies this quotient with the dual numbers.
private lemma dual_surj [IsDomain S] (f : S →+* K) (u : S) (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  let I := Ideal.span {u ^ 2}
  let q := Ideal.Quotient.mk I
  have hq (x : S) : q x = 0 ↔ u ^ 2 ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let f' : S ⧸ I →+* K := Ideal.Quotient.lift I f fun x hx =>
    (ker x).2 ((Dvd.intro_left _ (sq u).symm).trans (Ideal.mem_span_singleton.1 hx))
  have hu' : q u * q u = 0 := by rw [← map_mul, hq, sq]
  have hk (z) (h : f' z = 0) : ∃ w, z = q u * w := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, rfl⟩ := (ker x).1 h
    exact ⟨q w, map_mul q u w⟩
  obtain ⟨σ, hσ⟩ := exists_section f' (fun x => let ⟨y, h⟩ := surj x; ⟨q y, h⟩) fun z h => by
    obtain ⟨w, rfl⟩ := hk z h
    rw [mul_mul_mul_comm, hu', zero_mul]
  have hfu : f' (q u) = 0 := (ker u).2 dvd_rfl
  let ψ : K[ε] →+* S ⧸ I :=
    { toFun := fun z => σ (fst z) - σ (snd z) * q u
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun x y => by simp only [fst_add, snd_add, map_add]; ring
      map_mul' := fun x y => by
        simp only [fst_mul, DualNumber.snd_mul, map_add, map_mul]
        linear_combination -(σ (snd x) * σ (snd y)) * hu' }
  have fψ (z) : f' (ψ z) = fst z := by
    change f' (σ (fst z) - σ (snd z) * q u) = _
    rw [map_sub, map_mul, hfu, mul_zero, sub_zero, hσ]
  let e : K[ε] ≃+* S ⧸ I :=
    .ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).2 fun z h => ?_, fun z => ?_⟩
  · refine ⟨(e.symm : S ⧸ I →+* K[ε]).comp q, fun x => ?_, ?_⟩
    · exact (fψ _).symm.trans (congrArg f' (e.apply_symm_apply (q x)))
    · change snd (e.symm (q u)) = -1
      rw [show q u = e (inr (-1)) by
        change _ = σ (fst (inr (-1))) - σ (snd (inr (-1))) * q u
        simp, e.symm_apply_apply, snd_inr]
  · have h0 : fst z = 0 := by rw [← fψ, h, map_zero]
    refine TrivSqZeroExt.ext h0 ?_
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (σ (snd z))
    have h : σ (fst z) - σ (snd z) * q u = 0 := h
    rw [h0, map_zero, zero_sub, neg_eq_zero, ← hs] at h
    have := (hq (s * u)).1 ((map_mul q s u).trans h)
    rw [sq] at this
    exact (hσ _).symm.trans ((congrArg f' hs).symm.trans
      ((ker s).2 ((mul_dvd_mul_iff_right hu).1 this)))
  · obtain ⟨w, hw⟩ := hk (z - σ (f' z)) (by rw [map_sub, hσ, sub_self])
    obtain ⟨v, hv⟩ := hk (w - σ (f' w)) (by rw [map_sub, hσ, sub_self])
    refine ⟨inl (f' z) + inr (-f' w), ?_⟩
    change σ (fst (inl (f' z) + inr (-f' w))) - σ (snd (inl (f' z) + inr (-f' w))) * q u = z
    simp only [fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add, map_neg]
    linear_combination -hw - q u * hv - v * hu'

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
