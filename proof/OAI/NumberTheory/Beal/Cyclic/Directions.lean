module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Beal.Cyclic.Gain
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Beal.Jets.Peel
import OAI.Arithmetic

@[expose] public noncomputable section

/-!
Basic identities for fourth roots of unity.
-/

namespace OAI.NumberTheory.Beal.Cyclic.Shape

section

variable {K L : Type*} [Field K] [Field L]

lemma map_row (σ : K →+* L) (w z : K) (i : Fin 2) : σ (row w z i) = row (σ w) (σ z) i := by
  revert i
  simp [Fin.forall_fin_two, row]

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, Root w := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 2 by decide)

namespace Root

variable {w z : K}

lemma map (h : Root w) (σ : K →+* L) : Root (σ w) := by simpa [Root] using congrArg σ h

lemma cases (h : Root w) (hz : Root z) : z = w ∨ z = -w :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (Eq.trans hz (Eq.symm h))

open scoped ComplexConjugate

lemma conj_ne {w : ℂ} (h : Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  unfold Root at h
  have hx : x^2 = -1 := by exact_mod_cast h
  exact (neg_lt_zero.mpr (zero_lt_one : (0:ℝ) < 1)).not_ge (hx ▸ sq_nonneg x)

lemma «conj» {w : ℂ} (h : Root w) : conj w = -w :=
  (h.cases (h.map (starRingEnd ℂ))).resolve_left h.conj_ne

end Root

end

open Real Spectral
open scoped ComplexConjugate Matrix

def Q (y : Fin 2 → ℂ) : ℝ := ‖y 0‖^2 + ‖y 1‖^2

lemma Q_pos {y : Fin 2 → ℂ} (hy : y ≠ 0) : 0 < Q y := by
  unfold Q
  by_cases h : y 0 = 0
  · have h' : y 1 ≠ 0 := fun h' ↦ hy (funext (Fin.forall_fin_two.mpr ⟨h, h'⟩))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h') 2)
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)

lemma Q_smul (a : ℂ) (y : Fin 2 → ℂ) : Q (a • y) = ‖a‖^2 * Q y := by simp [Q, mul_pow, mul_add]

lemma Q_row {w : ℂ} (hw : Root w) (z : ℂ) : Q (row w z) = 2 * (1 + ‖z‖^2) := by
  have hn : ‖w‖^2 = 1 := by rw [← norm_pow, show w^2 = -1 from hw, norm_neg, norm_one]
  simp [Q, row, ← mul_one_add, mul_pow, hn]
  rw [add_comm, parallelogram_law_with_norm ℝ, norm_one, one_pow]

lemma Q_alpha (F : Flag) : Q (fun i ↦ F.α i) = (F.α 0 : ℝ)^2 + (F.α 1 : ℝ)^2 := by simp [Q]

lemma penalty_eq (F : Flag) : penalty F = log (Q (fun i ↦ F.α i)) / 2 := by rw [Q_alpha, penalty]

lemma wedge_le (x y : Fin 2 → ℂ) : ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ Q x * Q y := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_mul, norm_mul, Q, Q]
  linear_combination (norm := grind only) sq_nonneg (‖x 0‖ * ‖y 0‖ - ‖x 1‖ * ‖y 1‖)

lemma scalar_fee (F : Flag) {r : ℝ} (hr : 0 < r) :
    F.fee ((r:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = penalty F := by
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  have hp : 0 < Q a := Q_pos F.α_ne_zero
  have ha : a ⬝ᵥ a = (Q a : ℂ) := by
    rw [Q_alpha]
    simp [dotProduct, Fin.sum_univ_two, a]
    grind only
  rw [penalty_eq]
  let := invertibleOfNonzero (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')
  change log ‖((r:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ / 4 +
    log ‖(a ᵥ* ((r:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) ⬝ᵥ a‖ / 2 = _
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_dotProduct, smul_eq_mul, ha, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hp,
    log_mul (by positivity) hp.ne', log_inv, Matrix.det_smul, Matrix.det_one, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, log_pow, Fintype.card_fin]
  change _ = log (Q a) / 2
  push_cast
  grind only

section
variable (p : ℕ)

theorem wild_nonneg : 0 ≤ wild p := by unfold wild; split <;> norm_num

theorem wild_le : wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vf_le (b : Bool) : vf p b ≤ wild p := by
  unfold vf
  split_ifs
  · exact le_rfl
  · exact half_le_self (wild_nonneg p)

variable [Fact p.Prime]

/-- Determinant of the rows at 0 and infinity. -/
def det {K : Type*} [Field K] (w : K) : K := w + w

theorem row_zero {K : Type*} [Field K] (w z : K) : row w z 0 = 1 - z := rfl

theorem row_one {K : Type*} [Field K] (w z : K) : row w z 1 = w + w * z := rfl

variable {p} {w : PadicAlgCl p}

theorem Root.sq (hw : Root w) : w ^ 2 = -1 := hw

theorem Root.jet (hw : Root w) : JExact w 0 (-wild p) := by
  have h : JExact (w^2) 0 (0-0) := by rw [hw.sq, sub_self]; exact JExact.one.neg
  simpa only [zero_div, sub_zero, zero_sub] using h.of_sq (b := wild p) VExact.two

theorem Root.loss (hw : Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by rw [zero_sub]; exact neg_le_neg (wild_le p))

theorem Root.jet_det (hw : Root w) : JExact (det w) (wild p) (wild p - 1) := by
  rw [det, ← two_mul]
  simpa only [add_zero] using! (JExact.two_of VExact.two).mul_loss hw.loss

theorem Root.val_det (hw : Root w) : VExact p (det w) (wild p) := hw.jet_det.val

end

variable {p : ℕ} [Fact p.Prime]

section

/-- A spectral flag with only its matrix specified. -/
def bare (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : Flag where
  mat := M
  det := hM
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- Given a pivot-valid flag, the pivot controls the matrix-row norm. -/
private theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p) (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [VBound] using (JBound.intCast (p:=p) i).val)
  have hh (i) : ‖z i‖ ≤ ‖F.pivot z‖ := by
    conv_lhs => rw [F.coords z i]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (aux ..) ((aux ..).trans h))
  apply le_antisymm (max_le (hh 0) (hh 1))
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) (aux ..)

variable {w z : PadicAlgCl p} {g a : ℝ}

theorem corr_eq {t b : ℝ} {F : Flag} (hz : VExact p z t) (hp : VExact p (F.pivot (row w z)) b)
    (hc : VBound p (F.cross (row w z)) b) : corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ (hc.trans hp.ge)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  · have ht := hz.bound_iff.mp (by simpa [VBound] using hz' : VBound p z 0)
    rw [max_eq_left hz', log_one, min_eq_left ht, sub_zero, zero_sub, h]
  · have ht := (VExact.one (K := PadicAlgCl p) (p:=p)).bound_iff.mp
      (hz.bound.of_norm_le (by simpa using hz'))
    rw [max_eq_right hz', min_eq_right ht, sub_mul, ← h, ← h', neg_sub_neg]

theorem Witness.zero (hcorr : corr w z = 0)
    (F : Flag) (hp : F.pivot (row w z) ≠ 0)
    (hs : JBound (F.slope (row w z)) 0 (-wild p)) : Witness w z 0 (-wild p) := by
  have hl := log_prime_pos p
  let F' : Flag := { bare F.mat F.det with
    d := -wild p * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (wild_nonneg p)) hl.le }
  refine ⟨hcorr.le.trans (mul_nonneg (wild_nonneg p) hl.le), F', ⟨hp, ?_⟩, ?_,
    fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  · change JBound (F.slope _) (0 / _) (-wild p * _ / _)
    rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  · exact Credible.zero _ rfl F'.d_le (by rw [hcorr, mul_zero, sub_zero])
  · intro _ hn
    have he : -wild p = 0 := by rw [hn, neg_zero]
    exact ⟨he, rfl, rfl, mul_eq_zero_of_left he _⟩

theorem Witness.mark {t : ℝ} (ht : t ≠ 0) (hcorr : corr w z = a * log p) (ha : a ≤ wild p)
    (F : Flag) (hp : F.pivot (row w z) ≠ 0) (hn : F.cross (row w z) ≠ 0)
    (b : Bool) (hσ : penalty F = weightLog b) {c : ℝ} (hc : 0 < c)
    (hs : JBound (F.slope (row w z)) c (c * (4/5)))
    (hg : g = 2*a + c * unitGain b) :
    Witness w z t g := by
  have hl := log_prime_pos p
  let F' : Flag := { F with
    c := log p * c
    d := log p * c * (4/5)
    w := ratio b * (log p * c)
    w_nonneg := (mul_pos (ratio_pos b) (mul_pos hl hc)).le
    c_nonneg := (mul_pos hl hc).le
    d_le := mul_le_of_le_one_right (mul_pos hl hc).le (by norm_num) }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  · change JBound (F.slope _) (_ * c / _) (_ * c * _ / _)
    rwa [mul_assoc, mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  · change Credible F' (penalty F) _
    rw [hσ, hcorr, hg, show (2*a + c*unitGain b) * log p - 2*(a * log p) =
      log p * c * unitGain b by grind only]
    exact Credible.chosen b (mul_pos hl hc) rfl rfl
  · exact fun e ↦ (ht e).elim

end

end OAI.NumberTheory.Beal.Cyclic.Shape
