-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cyclic.Gain
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.Jets.Peel
noncomputable section
/-!
Basic identities for fourth roots of unity.
-/

namespace OAI.NumberTheory.Beal.Cyclic.Shape
section
variable {K L : Type*} [Field K] [Field L]
lemma map_row (σ : K →+* L) w z i : σ (row w z i) = row (σ w) (σ z) i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [row]

lemma exists_root K [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, Root w := by
  apply IsAlgClosed.exists_pow_nat_eq
  decide

namespace Root
variable {w z : K}
lemma map (h : Root w) (σ : K →+* L) : Root <| σ w := by simpa [Root] using congrArg σ h
lemma cases (h : Root w) (hz : Root z) : z = w ∨ z = -w := by grind [Root]

open scoped ComplexConjugate
lemma conj_ne {w : ℂ} (h : Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  unfold Root at h
  have hx : x^2 = -1
  exact_mod_cast h
  nlinarith 

lemma «conj» {w : ℂ} (h : Root w) : conj w = -w :=
  (h.cases <| h.map _).resolve_left h.conj_ne
end Root
end

open Real Spectral
open scoped ComplexConjugate Matrix
def Q (y : Fin 2 → ℂ)  := ‖y 0‖^2 + ‖y 1‖^2
lemma Q_pos {y } (hy : y ≠ 0) : 0 < Q y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold Q
  fin_cases i <;> positivity

lemma Q_smul (a : ℂ) y : Q (a • y) = ‖a‖^2 * Q y := by simp [Q, mul_pow, mul_add]
lemma Q_row {w } (hw : Root w) z : Q (row w z) = 2 * (1 + ‖z‖^2) := by
  simp [Q, row, ← mul_one_add, mul_pow, (by rw [← norm_pow, hw, norm_neg, norm_one] : ‖w‖^2 = 1), ←
    Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add, map_one]
  ring

lemma Q_alpha (F : Flag) : Q (fun i ↦ F.α i) = F.α 0^2 + F.α 1^2 := by simp [Q]
lemma penalty_eq F : penalty F = log (Q fun i ↦ F.α i) / 2 := by rw [Q_alpha, penalty]
lemma wedge_le x y : ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ Q x * Q y := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans
  rw [norm_mul, norm_mul, Q, Q]
  linear_combination sq_nonneg <| ‖x 0‖ * ‖y 0‖ - ‖x 1‖ * ‖y 1‖

lemma scalar_fee F {r : ℝ} (hr : 0 < r) :
    F.fee ((r:ℂ) • 1) = penalty F := by
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  have hp  := Q_pos F.α_ne_zero
  rw [penalty_eq]
  let := invertibleOfNonzero <| show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'
  change log _ / 4 +
    log _ / 2 = _
  rw [Matrix.inv_smul _ _ <| by simp, invOf_eq_inv, inv_one, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_dotProduct, smul_eq_mul, (by
    rw [Q_alpha]
    simp 
    ring : a ⬝ᵥ a = Q a), norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
    log_mul (by positivity) hp.ne', log_inv, Matrix.det_smul, Matrix.det_one, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, log_pow, Fintype.card_fin]
  ring

section
variable (p : ℕ)
theorem wild_nonneg : 0 ≤ wild p := by unfold wild; split <;> norm_num
theorem wild_le : wild p ≤ 1 := by unfold wild; split <;> norm_num
theorem vf_le b : vf p b ≤ wild p := by
  unfold vf
  split_ifs <;> linarith [wild_nonneg p]

theorem depth_pos b {m } (h : wild p < m - wild p) :
    0 < depth p b m := by unfold depth; linarith [vf_le p b]

variable [Fact p.Prime]
/-- Determinant of the rows at 0 and infinity. -/
def det {K } [Field K] (w : K)  := w + w
theorem row_zero {K } [Field K] (w z : K) : row w z 0 = 1 - z := rfl
theorem row_one {K } [Field K] (w z : K) : row w z 1 = w + w * z := rfl

variable {p} {w : PadicAlgCl p}
theorem Root.sq (hw : Root w) : w ^ 2 = -1 := hw
theorem Root.jet (hw : Root w) : JExact w 0 <| -wild p := by
  simpa   using (by rw [hw.sq, sub_self]; exact JExact.one.neg : JExact _ 0 <| 0-0).of_sq (b := wild
    p) VExact.two

theorem Root.loss (hw : Root w) : JExact w 0 <| 0-1 := by
  apply hw.jet.mono
  linarith [wild_le p]
theorem Root.jet_det (hw : Root w) : JExact (det w) (wild p) <| wild p - 1 := by
  rw [det, ← two_mul]
  simpa   using! (JExact.two_of VExact.two).mul_loss hw.loss

theorem Root.val_det (hw : Root w) : VExact p (det w) <| wild p := hw.jet_det.val
end

variable {p : ℕ} [Fact p.Prime]
section
/-- A spectral flag with only its matrix specified. -/
def bare (M : Matrix _ (Fin 2) ℤ) (hM : M.det = 1) : Flag := .mk M hM 0 0 0 le_rfl le_rfl le_rfl

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  by
  apply log_pos
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- Given a pivot-valid flag, the pivot controls the matrix-row norm. -/
theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p) (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖
  simp
  apply mul_le_of_le_one_right <| norm_nonneg _
  simpa [VBound] using (JBound.intCast (p:=p) i).val
  have hh i : ‖z i‖ ≤ ‖F.pivot z‖
  exact F.coords z i ▸ (IsUltrametricDist.norm_add_le_max ..).trans <| max_le (aux ..) <| (aux
    ..).trans h
  apply le_antisymm <| max_le (hh 0) <| hh 1
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) <| aux ..

variable {q : ℝ} {w z : PadicAlgCl p} {g a : ℝ}
theorem corr_eq {t b } {F : Flag} (hz : VExact p z t) (hp : VExact p (F.pivot <| row w z) b)
    (hc : VBound p (F.cross <| row w z) b) : corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ <| hc.trans hp.ge]
  rcases le_total ‖z‖ 1 with hz' | hz'
  have ht := hz.bound_iff.mp (by simpa [VBound]  : VBound p z 0)
  simp_all 
  have ht := VExact.one  (p:=p).bound_iff.mp
    <| hz.bound.of_norm_le <| by simpa 
  grind

theorem Witness.zero (hq : 1 < q) (hg : g = -wild p) (hcorr : corr w z = a * log p)
    (ha : a ≤ wild p)
    (F : Flag) (hp : F.pivot (row w z) ≠ 0)
    (hd : g - 2*a ≤ 0) (hs : JBound (F.slope <| row w z) 0 <| g - 2*a) : Witness hq w z g := by
  have hl := log_prime_pos p
  let F'  := { bare F.mat F.det with
    d := (g - 2*a) * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  change JBound _ (0 / _) _
  rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  apply Credible.zero hq _ rfl F'.d_le
  rw [hcorr]; exact le_of_eq <| by ring
  intro hn _ _
  have h : wild p = 0
  simp [wild, hn]
  constructor
  linarith
  use rfl, rfl, mul_eq_zero_of_left (by linarith) _

theorem Witness.mark (hq : 1 < q) (hcorr : corr w z = a * log p) (ha : a ≤ wild p)
    F (hp : F.pivot (row w z) ≠ 0) (hn : F.cross (row w z) ≠ 0) (hσ : 0 ≤ penalty F)
    {c d } (hd : 0 ≤ d) (hc : d ≤ c) (hs : JBound (F.slope <| row w z) c d)
    (hg : g ≤ 2*a + score q (penalty F) c d) b (hclose : ‖z ^ 2 - ε b‖ < 1) :
    Witness hq w z g := by
  have hl := log_prime_pos p
  refine ⟨by rw [hcorr]; gcongr, { F with
    c := log p * c
    d := log p * d
    w := chosenW q (penalty F) (log p * c) <| log p * d
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg hl.le <| hd.trans hc
    d_le := by gcongr }, ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  rwa [mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  apply Credible.chosen hq hσ rfl <| mul_nonneg hl.le hd
  rw [hcorr, score_scale _ _ _ _ hl.le]
  linear_combination log p * hg
  intro _ h₁ h₂
  exact (hclose.ne <| by cases b <;> simpa [ε]).elim
end

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure Content (M : PadicAlgCl p) r δ  where
  jet : JExact M r <| 2*r - δ - 1
  sq : JExact (M^2) (2*r) <| 2*r - 1

theorem Content.of_loss {M : PadicAlgCl p} {r δ }
    (h : JExact M r <| r - 1) (hr : r ≤ δ) : Content M r δ := by
  use h.mono <| by linarith
  exact_mod_cast h.pow_loss 2

structure TargetRow (w x : PadicAlgCl p) b F M  where
  pow : x ^ 2 = ε b
  unit : VExact p x 0
  penalty : penalty F = weightLog b
  left : 1 - x = M * F.α 0
  right : w + w * x = M * F.α 1
  content : Content M (vf p b) <| wild p

variable {w : PadicAlgCl p} {b : Bool}
theorem long_content (hw : Root w) : Content (1 - w) (wild p / 2) <| wild p := by
  have hs  := (by unfold det; linear_combination hw.sq : (1-w)^2 = -det w).symm ▸ hw.jet_det.neg
  constructor
  rw [mul_div_cancel₀ _ <| by norm_num, sub_self]
  apply ((JExact.one.mono <| by norm_num).bound.sub hw.loss.bound).exact
  simpa using hs.val.of_pow <| by decide
  rwa [mul_div_cancel₀ _ <| by norm_num]

/-- The two signs of each square root give the coordinate axes and diagonals. -/
theorem exists_near_target {z } (hw : Root w)
    {m } (hz : JExact (z ^ 2 - ε b) m <| m - 1) (hm : wild p < m - wild p) :
    ∃ x F M, TargetRow w x b F M ∧
      JBound (z - x) (m - wild p) (m - wild p - 1) := by
  have H  := sub_pos.mp <| (wild_nonneg p).trans_lt hm
  cases b
  rcases (by rwa [hw.sq] : JExact (z^2 - w^2) ..).peel_sq hw.loss VExact.two H hm.le with h | h
  · refine ⟨w, bare !![1,-1;0,1] <| by simp , _,
      ⟨hw.sq, hw.jet.val, ?_, ?_, ?_, long_content hw⟩, h.bound⟩
    all_goals norm_num [penalty, Flag.α, bare, weightLog]
    linear_combination hw.sq
  · have hn : Root <| -w
    simpa [Root] 
    use -w, bare !![1,1;0,1] <| by simp , 1-(-w), ⟨hn.sq, hn.jet.val, ?_, ?_, ?_, long_content hn⟩
    simp; exact h.bound
    all_goals norm_num [penalty, Flag.α, bare, weightLog]
    linear_combination -hw.sq
  rcases hz.peel_sq_one VExact.two H hm.le with h | h
  · refine ⟨1, bare !![0,1;-1,0] <| by simp , _,
      ⟨one_pow _, VExact.one, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩, h.bound⟩
    all_goals norm_num [penalty, Flag.α, bare, weightLog, det]
  use -1, bare !![1,0;0,1] <| by simp , 2, ⟨?_, VExact.one.neg, ?_, ?_, ?_, Content.of_loss
    (JExact.two_of VExact.two) le_rfl⟩
  simp; exact h.bound
  all_goals norm_num [penalty, Flag.α, bare, weightLog, ε]

theorem weightLog_nonneg b : 0 ≤ weightLog b := by
  cases b <;>
    first | rfl | apply div_nonneg <| log_nonneg <| by norm_num
                  norm_num
end OAI.NumberTheory.Beal.Cyclic.Shape
