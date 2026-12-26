module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
public import OAI.NumberTheory.Beal.Jets.LateGhost
public import OAI.NumberTheory.Beal.JetBounds.Cover

public noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open NumberField
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]

/-- Extension of coefficients by the ring of integers of K. -/
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over

variable {K A}

def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom

abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)

def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))

def equiv : Over K A ≃+ (Ix K → A) := ((basis K).baseChange A).equivFun.toAddEquiv

@[expose] def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom

instance [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv

lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) : proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) : ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm

lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section

omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)

/-- Lift a pair of ring homomorphisms, for either stage or prism coefficients. -/
@[expose] def pair : A ⊗[ℤ] 𝓞 K →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

lemma pair_l (x : A) : pair f g (algebraMap A _ x) = f x := by
  change f x * g 1 = _
  simp

lemma pair_r (x : 𝓞 K) : pair f g (Algebra.TensorProduct.includeRight x) = g x := by
  change f 1 * g x = _
  simp

end

variable {n : ℕ}

def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])

omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) : literal hn (modO n x) = r x := ModO.lift_modO ..

lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, ModO.equiv_modO, map_intCast]
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] x) i = _
  simp

end Over

end OAI.NumberTheory.Beal.Jets
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField Module OAI.NumberTheory.Transcendence Arith

abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-! ## Arithmetic embeddings -/

lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact (PPlace.ofHom p σ).val.abv_le_one x

omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] := σ.comp (algebraMap (𝓞 K) K)

lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h

variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq
    (by simp [RingOfIntegers.rank, NumberField.Embeddings.card])).symm

variable (p K) in
def evaluation := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)

lemma branch_det [DecidableEq (Branch p K)] : (evaluation p K).det ^ 2 = (discr K : ℂ_[p]) := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ_[p]
    ((arithBasis p K).localizationLocalization ℚ (nonZeroDivisors ℤ) K)
    (RingHom.equivRatAlgHom K ℂ_[p])
  rw [Algebra.discr_localizationLocalization, discr_eq_discr,
    eq_intCast (algebraMap ℤ ℚ), map_intCast] at h
  rw [← Matrix.det_transpose, h]
  congr 2
  ext i j
  simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Algebra.embeddingsMatrix_apply, Basis.localizationLocalization_apply]
  rfl

lemma branch_det_ne [DecidableEq (Branch p K)] : (evaluation p K).det ≠ 0 := by
  intro h
  have : (evaluation p K).det ^ 2 = 0 := by rw [h]; simp
  rw [branch_det] at this
  exact (discr_ne_zero K) (by exact_mod_cast this)

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let A : Matrix (Branch p K) (Branch p K) (OC p) :=
    Matrix.of fun i j => ⟨_, branch_norm i (arithBasis p K j)⟩
  have hu : IsUnit A.det := by
    rw [Local.isUnit_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    change ‖algebraMap (OC p) ℂ_[p] A.det‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm branch_det).trans hd
  by_contra hn
  apply (hu.map (residue (OC p))).ne_zero
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hn (funext fun j => ?_)
  change residue (OC p) (A σ j) = residue (OC p) (A τ j)
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Local.mem_maximalIdeal_iff_norm]
  exact h _

/-! ## Tensor extension -/

open scoped TensorProduct

variable (F : Fontaine p)

section
omit [NumberField K]

variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A (F.R K)

variable (K) in
def const : 𝓞 K →+* F.R K := Algebra.TensorProduct.includeRight.toRingHom

variable {S : Type} [CommRing S]

lemma pair_ext {f g : F.R K →+* S} (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] := Over.pair (F.atShift s) (restriction σ)

@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := Over.pair_l ..

@[simp] lemma ev_const (s) (σ : Branch p K) (x) : F.ev s σ (F.const K x) = σ x := Over.pair_r ..

end

lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    simpa only [map_add] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) : ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)

variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) := (arithBasis p K).baseChange F.A

lemma basis_apply (τ : Branch p K) : F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..

open scoped Matrix

lemma ev_repr (s) (x : F.R K) :
    evaluation p K *ᵥ (fun j => F.atShift s ((F.basis K).repr x j)) =
      fun σ => F.ev s σ x := by
  funext σ
  conv_rhs => rw [← (F.basis K).sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def _ (F.basis K j)]
  change _ = F.ev _ _ (F.incl K _ * _)
  rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
  rfl

lemma shift_norm (s) (x : F.R K) : F.atShift s (Algebra.norm F.A x) = ∏ σ, F.ev s σ x := by
  classical
  let M := Algebra.leftMulMatrix (F.basis K) x
  have h : evaluation p K * (F.atShift s).mapMatrix M =
      Matrix.diagonal (fun σ => F.ev s σ x) * evaluation p K := by
    ext σ τ
    rw [Matrix.diagonal_mul]
    simpa only [Matrix.mul_apply, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Matrix.mulVec, dotProduct, map_mul,
      basis_apply, ev_const, evaluation, Matrix.of_apply] using
      congrFun (F.ev_repr s (x * F.basis K τ)) σ
  rw [Algebra.norm_eq_matrix_det (F.basis K), RingHom.map_det]
  apply mul_left_cancel₀ (branch_det_ne (p := p) (K := K))
  rw [← Matrix.det_mul, h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

lemma norm_prod_ev (s) (x : F.R K) : ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  simp only [F.shift_norm, norm_prod]

variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)

omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) : ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  simp only [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  classical
  have hz : (fun j => F.atShift s ((F.basis K).repr x j)) = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero branch_det_ne
      (by rw [F.ev_repr, Matrix.mulVec_zero]; exact funext h)
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  exact F.dvd_of_atShift (congrFun hz τ)

variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, (F.basis K).smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)

lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    simpa only [F.shift_norm] using Finset.prod_eq_zero (Finset.mem_univ σ) h
  simp only [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)

/-- The specialization determinant is no larger than that of the integral basis. -/
lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := evaluation p K
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    exact (congrFun (F.ev_repr s (x τ)) σ).symm
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.norm_atShift_le ..))

end Fontaine

namespace Fontaine

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def Match (σ τ : Branch p K) := ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 := by
  rw [← sub_add_sub_cancel (τ x) (σ x ^ p.val) (υ x)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt (ht x) ((norm_sub_rev ..).trans_lt (hu x)))

private def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val

@[simp] private lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ := PPlace.abv_ofHom ..

private lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)

section Digits

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
open Finset

/-- Raising to the power `p` brings close integral elements closer. -/
private lemma pow_close {p : ℕ} {r : ℝ} (hr : ‖(p : F)‖ ≤ r) {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a - b‖ ≤ r) : ‖a ^ p - b ^ p‖ ≤ r * ‖a - b‖ := by
  have r0 := (norm_nonneg _).trans hr
  have k (i : ℕ) : ‖a ^ i - b ^ i‖ ≤ r := by
    induction i with
    | zero => rwa [pow_zero, pow_zero, sub_self, norm_zero]
    | succ i ih =>
      rw [pow_succ, pow_succ, show a ^ i * a - b ^ i * b = a ^ i * (a - b) + (a ^ i - b ^ i) * b by
            ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)).trans h
      · exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ih
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have : ∑ i ∈ range p, a ^ i * b ^ (p - 1 - i) =
      ∑ i ∈ range p, (a ^ i - b ^ i) * b ^ (p - 1 - i) + p * b ^ (p - 1) := by
    rw [← nsmul_eq_mul, ← card_range p, ← sum_const, card_range, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sub_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.1 hi)),
        sub_add_cancel]
  have q (i : ℕ) : ‖b ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (q _)).trans (k i)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (q _)).trans hr

private lemma pow_tendsto {p : ℕ} (hp : ‖(p : F)‖ < 1) {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a - b‖ < 1) :
    Filter.Tendsto (fun N => ‖a ^ p ^ N - b ^ p ^ N‖) Filter.atTop (nhds 0) := by
  let r := max ‖(p : F)‖ ‖a - b‖
  have r0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have r1 : r < 1 := max_lt hp h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1)
  have : ‖a ^ p ^ N - b ^ p ^ N‖ ≤ r ^ N * ‖a - b‖ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_succ', mul_assoc]
      refine (pow_close (le_max_left _ ‖a - b‖) ?_ ?_ ?_).trans (mul_le_mul_of_nonneg_left ih r0)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
      · exact ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r0 r1.le)).trans
            (le_max_right _ _))
  exact this.trans (mul_le_of_le_one_right (pow_nonneg r0 _) h.le)

/-- Ring homomorphisms from a discretely valued field that agree on the residue field
number at most the ramification index. -/
private theorem card_le {K ι : Type*} [Field K] [Finite ι] (t : ι → K →+* F)
    (ht : Function.Injective t)
    (w : K → ℝ) (hw : ∀ i x, ‖t i x‖ = w x) (hm : ∀ i j x, w x ≤ 1 → ‖t i x - t j x‖ < 1)
    {p e : ℕ} (p0 : (p : K) ≠ 0) (p1 : ‖(p : F)‖ < 1) {π : K} (πo : w π ≤ 1) (π1 : ∀ x, w x < 1 →
        w x ≤ w π)
    (πe : w π ^ e = w p) (R : Set K) (hR : R.Finite) (R1 : ∀ r ∈ R, w r ≤ 1)
    (hr : ∀ N x, w x ≤ 1 → ∃ r ∈ R, w (x - r ^ p ^ N) < 1) : Nat.card ι ≤ e := by
  classical
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  by_contra! hc
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 ((Nat.zero_le _).trans_lt hc)
  have wm x y : w (x * y) = w x * w y := by simp only [← hw i₀, map_mul, norm_mul]
  have wp (x : K) (n : ℕ) : w (x ^ n) = w x ^ n := by simp only [← hw i₀, map_pow, norm_pow]
  have w0 x : 0 ≤ w x := hw i₀ x ▸ norm_nonneg _
  have wne {x} (h : x ≠ 0) : 0 < w x := hw i₀ x ▸ norm_pos_iff.2 ((map_ne_zero _).2 h)
  have wi x : w x⁻¹ = (w x)⁻¹ := by simp only [← hw i₀, map_inv₀, norm_inv]
  have hp : w p = ‖(p : F)‖ := by rw [← hw i₀, map_natCast]
  have π0 : π ≠ 0 := by
    rintro rfl
    have := (π1 p (hp ▸ p1)).not_gt
    rw [show w (0 : K) = 0 by rw [← hw i₀, map_zero, norm_zero]] at this
    exact this (wne p0)
  -- A linear relation between the embeddings on the first powers of the uniformizer.
  obtain ⟨φ, φ0, hφ⟩ : ∃ φ : ι → F, φ ≠ 0 ∧ ∀ k < e, ∑ i, φ i * t i (π ^ k) = 0 := by
    let M : (ι → F) →ₗ[F] (Fin e → F) := Matrix.toLin' (.of fun k i => t i (π ^ (k : ℕ)))
    obtain ⟨φ, h, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := M) (by simpa using hc))
    refine ⟨φ, h0, fun k hk => ?_⟩
    refine (sum_congr rfl fun i _ => mul_comm _ _).trans (congrFun (LinearMap.mem_ker.1 h) ⟨k, hk⟩)
  let L (x : K) : F := ∑ i, φ i * t i x
  let C := ∑ i, ‖φ i‖
  have C0 : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  have b (c : ι → F) (B : ℝ) (h : ∀ i, ‖c i‖ ≤ B) : ‖∑ i, φ i * c i‖ ≤ C * B := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  have Lsub x y : L (x - y) = L x - L y := by simp only [L, map_sub, mul_sub, sum_sub_distrib]
  have Lp x : L (p * x) = p * L x := by
    simp only [L, map_mul, map_natCast, mul_sum, mul_left_comm]
  have main (n : ℕ) : ∀ x, w x ≤ 1 → ‖L x‖ ≤ C * ‖(p : F)‖ ^ n := by
    induction n with
    | zero => exact fun x hx => b _ _ fun i => by rwa [hw, pow_zero]
    | succ n ih =>
      intro x hx
      let ε := ‖(p : F)‖ ^ (n + 1)
      have ε0 : 0 < ε := pow_pos (hp ▸ wne p0) _
      obtain ⟨N, hN⟩ : ∃ N, ∀ r ∈ R, ∀ i, ‖t i r ^ p ^ N - t i₀ r ^ p ^ N‖ < ε :=
        (((Set.Finite.eventually_all hR).2 fun r h => Filter.eventually_all.2 fun i =>
          (pow_tendsto p1 ((hw i r).trans_le (R1 r h)) ((hw i₀ r).trans_le (R1 r h))
            (hm i i₀ r (R1 r h))).eventually_lt_const ε0)).exists
      have digits (k : ℕ) (hk : k ≤ e) : ∃ y, w y ≤ 1 ∧ ‖L x - L (π ^ k * y)‖ ≤ C * ε := by
        induction k with
        | zero => exact ⟨x, hx, by rw [pow_zero, one_mul, sub_self, norm_zero]; positivity⟩
        | succ k ik =>
          obtain ⟨y, hy, h⟩ := ik (Nat.le_of_succ_le hk)
          obtain ⟨r, hr, h1⟩ := hr N y hy
          refine ⟨π⁻¹ * (y - r ^ p ^ N), ?_, ?_⟩
          · rw [wm, wi]
            exact inv_mul_le_one_of_le₀ (π1 _ h1) (w0 _)
          rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ π0, mul_sub, Lsub, ← sub_add]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
          have : L (π ^ k * r ^ p ^ N) =
              ∑ i, φ i * (t i (π ^ k) * (t i r ^ p ^ N - t i₀ r ^ p ^ N)) := by
            have := congrArg (· * t i₀ r ^ p ^ N) (hφ k hk)
            simp only [sum_mul, zero_mul, mul_assoc, map_pow] at this
            simp only [mul_sub, sum_sub_distrib, this, sub_zero, L, map_mul, map_pow]
          rw [this]
          refine b _ _ fun i => ?_
          rw [norm_mul, hw, wp]
          exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (w0 _) πo)).trans (hN r hr i).le
      obtain ⟨y, hy, h⟩ := digits e le_rfl
      have h2 : π ^ e * y = p * ((p : K)⁻¹ * (π ^ e * y)) := (mul_inv_cancel_left₀ p0 _).symm
      have h3 := ih ((p : K)⁻¹ * (π ^ e * y)) (by
        rw [wm, wm, wi, wp, πe, inv_mul_cancel_left₀ (wne p0).ne']; exact hy)
      rw [← sub_add_cancel (L x) (L (π ^ e * y))]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
      rw [h2, Lp, norm_mul]
      refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq ?_
      rw [mul_left_comm, ← pow_succ']
  have z x (hx : w x ≤ 1) : L x = 0 := by
    have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).const_mul C)
      fun n => main n x hx
    rw [mul_zero] at this
    exact norm_le_zero_iff.1 this
  have z' x : L x = 0 := by
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const
      (w x)).eventually_le_const (by rw [zero_mul]; exact one_pos)).exists
    have k (n : ℕ) : L ((p : K) ^ n * x) = p ^ n * L x := by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
      | succ n ih => rw [pow_succ', mul_assoc, Lp, ih, pow_succ', mul_assoc]
    have := z (p ^ n * x) (by rwa [wm, wp, hp])
    rw [k] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (norm_pos_iff.1 (hp ▸ wne p0)))
  have li := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K F).comp
    (fun i => (t i : K →* F)) fun i j h => ht (RingHom.ext fun x => DFunLike.congr_fun h x)) φ (by
      ext x; simpa using z' x)
  exact φ0 (funext li)

end Digits

/-- Every integer at `w` is close to an algebraic integer. -/
private lemma near (w : FinPlace K) {x : K} (hx : w.abv x ≤ 1) :
    ∃ a : 𝓞 K, w.abv (x - a) < 1 := by
  obtain ⟨a, b, e⟩ := w.exists_primeCompl_mul_eq_of_integer x ((w.abv_le_one_iff x).1 hx)
  change x * (b.val : K) = a at e
  obtain ⟨c, d, hd, h⟩ := Ideal.IsMaximal.exists_inv (I := w.asIdeal) inferInstance b.2
  refine ⟨c * a, ?_⟩
  have h : (c : K) * b.val + d = 1 := congrArg (algebraMap (𝓞 K) K) h
  have : x - (c * a : 𝓞 K) = x * d := by
    change x - (c : K) * (a : K) = _
    rw [← e]
    linear_combination (norm := grind only) (-x) * h
  rw [this, map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _) hx).trans_lt ((w.abv_lt_one_iff d).2 hd)

/-- Every integer at `w` is close to the `p ^ N`-th power of a representative of a residue. -/
private lemma digit (w : FinPlace K) (N : ℕ) {x : K} (hx : w.abv x ≤ 1) :
    ∃ q : 𝓞 K ⧸ w.asIdeal, w.abv (x - (q.out : K) ^ w.resPrime.val ^ N) < 1 := by
  have := Fact.mk w.resPrime.2
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have := (CharP.charP_iff_prime_eq_zero w.resPrime.2 (R := 𝓞 K ⧸ w.asIdeal)).2
    ((map_natCast (Ideal.Quotient.mk _) _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 w.resPrime_mem))
  obtain ⟨a, ha⟩ := near w hx
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective
    (iterateFrobenius_inj (𝓞 K ⧸ w.asIdeal) w.resPrime.val N) (Ideal.Quotient.mk _ a)
  refine ⟨q, ?_⟩
  have hq : a - q.out ^ w.resPrime.val ^ N ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq, map_pow, Ideal.Quotient.mk_out]
    exact hq.symm
  rw [← sub_add_sub_cancel x (a : K)]
  have hq := (w.abv_lt_one_iff _).2 hq
  push_cast at hq
  exact (w.isNonarchimedean _ _).trans_lt (max_lt ha hq)

/-- The embeddings that match `σ` agree on the residue field of its place, so there are at
most as many as the ramification index. -/
private lemma card_match (σ : Branch p K) : Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  let w := v σ
  have wp : w.resPrime.val = p := (PPlace.ofHom p σ).property
  have wp' : w.abv p = (p : ℝ)⁻¹ := by simpa only [wp] using w.abv_resPrime
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 p.2.one_lt
  obtain ⟨π, hπ⟩ := w.exists_abv_eq_step_zpow (-1)
  rw [zpow_neg_one] at hπ
  have hw (τ : {τ // Match σ τ}) (x : K) : ‖τ.1 x‖ = w.abv x := by
    rw [← v_abv, ← τ.2.place]
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  refine card_le (fun τ : {τ // Match σ τ} => τ.1) Subtype.val_injective w.abv hw
    (fun τ υ x hx => ?_) (p := p) (Nat.cast_ne_zero.2 p.2.ne_zero) ?_ (π := π) ?_
        (fun x hx => ?_) ?_
    (Set.range fun q : 𝓞 K ⧸ w.asIdeal => (q.out : K)) (Set.finite_range _) ?_ fun N x hx => ?_
  · obtain ⟨a, ha⟩ := near w hx
    have : τ.1 x - υ.1 x = τ.1 (x - a) + -υ.1 (x - a) + (τ.1 a - υ.1 a) := by
      rw [map_sub, map_sub]
      ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)) (τ.2.overlap υ.2 a))
    · rwa [hw]
    · rwa [norm_neg, hw]
  · rw [Local.norm_p]
    exact inv_lt_one_of_one_lt₀ p1
  · rw [hπ]
    exact (inv_lt_one_of_one_lt₀ w.one_lt_step).le
  · rcases eq_or_ne x 0 with rfl | h0
    · rw [map_zero]
      exact w.abv.nonneg _
    rw [w.abv_eq_step h0] at hx ⊢
    rw [hπ, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ w.one_lt_step.le
      (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ w.one_lt_step).1 hx))
  · rw [hπ, inv_pow, w.step_pow_e, wp, wp']
  · rintro _ ⟨q, rfl⟩
    exact w.abv_le_one _
  · obtain ⟨q, hq⟩ := digit w N hx
    exact ⟨_, ⟨q, rfl⟩, wp ▸ hq⟩

private def radius (σ : Branch p K) := (v σ).step⁻¹

private lemma rad_pos (σ : Branch p K) : 0 < radius σ := inv_pos.mpr (v σ).step_pos

private lemma rad_lt (σ : Branch p K) : radius σ < 1 := inv_lt_one_of_one_lt₀ (v σ).one_lt_step

variable (F : Fontaine p)

/-- vanishing test element -/
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K := F.const K x - F.incl K (F.br s (σ x))

lemma ev_test (s) (σ τ : Branch p K) (x) : F.ev s τ (F.test s σ x) = τ x - σ x := by
  simp only [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]

lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]

lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  simp only [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]

open Filter in
/-- A mismatch detector. -/
private lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]

private lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K)) (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := (v σ).valuation_exists_uniformizer' K
    have hy : ‖σ y‖ = radius σ := by
      rwa [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · simp_all
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      simpa only [hxm _ hu] using (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)

private lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  have pow : radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
    simp only [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, (PPlace.ofHom p σ).property]
  rw [← pow, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ

variable (K) in
/-- Factorization theorem. -/
lemma factor (s) : ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    suffices h : 1 ≤ ∏ τ, ‖F.ev (s+1) τ u‖ by
      rw [norm_prod_ev] at h
      have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
      rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
      obtain ⟨y, hy⟩ := hu.2 1
      exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) = ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp [map_prod, norm_prod, Finset.prod_comm, hp, Finset.prod_const, Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge
  -- Absorb the unit in any branch.
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  simp only [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]

end Fontaine

end OAI.NumberTheory.Beal.Jets
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

local notation "p" => v.resPrime.val

abbrev T (n : ℕ) (j : Z.ι) := W p n (Red p (Z.R j))

abbrev X (j : Z.ι) := Over K (T Z b.n j)

abbrev Q (j : Z.ι) := Red (p^b.n) (Z.R j)

lemma t_cast (n : ℕ) (j : Z.ι) : ((p^n : ℕ) : T Z n j) = 0 := W.cast_p_pow Red.cast_self

def lit (j : Z.ι) : ModO K (p^b.n) →+* X Z b j := Over.literal (t_cast Z b.n j)

lemma lit_modO (j : Z.ι) (x : 𝓞 K) : lit Z b j (modO _ x) = Over.r x := Over.literal_modO ..

/-- Scalar ghost map. -/
@[expose] def late (s : ℕ) (j : Z.ι) : T Z b.n j →+* Q Z b j :=
  W.late (show b.n ≤ (2*b.n+s)+1 by
    rw [two_mul]
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

/-- Evaluation on global literals at a given stage. -/
def branch (τ : Gal(K/ℚ)) (j : Z.ι) : 𝓞 K →+* Q Z b j :=
  (Red.mk _).comp ((Z.glob j).comp (MulSemiringAction.toRingHom _ _ τ⁻¹))

lemma branch_def (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    branch Z b τ j x = Red.mk _ (Z.glob j (τ⁻¹ • x)) := by rfl

/-- Evaluation of frame elements at a ghost: its profile pullback is
the ghost probe. -/
def listen (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) : X Z b j →+* Q Z b j :=
  Over.pair (late Z b s j) (branch Z b τ j)

@[simp] lemma listen_l (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : T Z b.n j) :
    listen Z b s τ j (Over.l x) = late Z b s j x := Over.pair_l ..

@[simp] lemma listen_r (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    listen Z b s τ j (Over.r x) = branch Z b τ j x := Over.pair_r ..

lemma listen_sum (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : X Z b j) :
    listen Z b s τ j x =
      ∑ i, late Z b s j (Over.proj i x) * branch Z b τ j (Over.basis K i) := by
  conv_lhs => rw [← Over.sum x, map_sum]
  simp

end OAI.NumberTheory.Beal.Jets.Build
