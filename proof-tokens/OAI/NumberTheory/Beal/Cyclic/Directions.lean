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
variable {«K» L} [Field «K»] [Field L]
lemma map_row (σ : «K» →+* L) «w» z i : σ W row «w» z i = row F σ «w» F σ z i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [row]

namespace Root
variable {«w» z : «K»}
lemma map (h : Root «w») (σ : «K» →+* L) : Root <| σ «w» := by simpa [Root] using congrArg σ h
lemma cases : Root «w» → Root z → z = «w» ∨ z = -«w» := by grind [Root]

open  ComplexConjugate
variable {«w» : ℂ} (h : Root «w»)
include h
lemma conj_ne : conj «w» ≠ «w» := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  unfold Root at h
  have : x^2 = -1
  exact_mod_cast h
  nlinarith

lemma «conj» : conj «w» = -«w» :=
  V h.cases F h.map _ resolve_left h.conj_ne
end Root
end

open Real Spectral
def «Q» (y : Fin 2 → ℂ)  := ‖y 0‖^2 + ‖y 1‖^2
lemma Q_pos {y } : y ≠ 0 → OVal «Q» y := by
  intro hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold «Q»
  fin_cases i <;> positivity

lemma Q_smul (a : ℂ) y : «Q» (a • y) = ‖a‖^2 * «Q» y := by simp [«Q», mul_pow, mul_add]
lemma Q_row {«w» } (hw : Root «w») z : «Q» G row «w» z = 2 * (1 + ‖z‖^2) := by
  simp [«Q»,row,← mul_one_add,mul_pow, (by rw [← norm_pow, hw, norm_neg, norm_one] : ‖«w»‖^2 = 1), ←
    Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add]
  ring

lemma Q_alpha («F» : Flag) : «Q» (F.α ·) = F.α 0^2 + F.α 1^2 := by simp [«Q»]
lemma penalty_eq «F» : penalty «F» = log («Q» (F.α ·)) / 2 := by rw [Q_alpha, penalty]
lemma wedge_le x y : ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ «Q» x * «Q» y := by
  apply pow_le_pow_left₀ F norm_nonneg _ Res norm_sub_le 2 |>.trans
  rw [norm_mul, norm_mul, «Q», «Q»]
  linear_combination sq_nonneg <| ‖x 0‖ * ‖y 0‖ - ‖x 1‖ * ‖y 1‖

lemma scalar_fee «F» {r : ℝ} : OVal r → F.fee (T r ℂ • 1) = penalty «F» := by
  intro hr
  let a : Fin 2 → ℂ := (F.α ·)
  have hp  := Q_pos F.α_ne_zero
  rw [penalty_eq]
  let := invertibleOfNonzero <| show T r ℂ ≠ 0 by exact_mod_cast hr.ne'
  change log _ / 4 +
    log _ / 2 = _
  rw [P Matrix.inv_smul <| by simp, invOf_eq_inv, inv_one, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_dotProduct, smul_eq_mul, (by
    rw [Q_alpha]
    simp
    ring : a ⬝ᵥ a = «Q» a), norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
    log_mul (by positivity) hp.ne', log_inv, Matrix.det_smul, Matrix.det_one, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, log_pow, Fintype.card_fin]
  ring

section
variable («p» : ℕ)
theorem wild_nonneg : Z wild «p» := by unfold wild; split <;> norm_num

theorem vf_le b : vf «p» b ≤ wild «p» := by
  unfold vf
  split_ifs <;> linarith [wild_nonneg «p»]

theorem depth_pos b {m } : wild «p» < m - wild «p» → OVal depth «p» b m := by
  intro h
  unfold depth; linarith [vf_le «p» b]

variable [Fact p.Prime]
variable {«K» } [Field «K»]
/-- Determinant of the rows at 0 and infinity. -/
def det («w» : «K»)  := «w» + «w»
variable ( «w» z : «K» )
theorem row_zero : row «w» z 0 = 1 - z := rfl
theorem row_one : row «w» z 1 = «w» + «w» * z := rfl

variable {«p»} {«w» : PadicAlgCl «p»}
  (hw : Root «w»)
include hw
theorem Root.sq : «w» ^ 2 = -1 := hw
theorem Root.jet : JExact «w» 0 <| -wild «p» := by
  simpa   using (by rw [hw.sq, sub_self]; exact JExact.one.neg : JExact _ 0 <| 0-0).of_sq (b := wild
    «p») VExact.two

theorem Root.loss : JExact «w» 0 <| 0-1 := by
  apply hw.jet.mono
  linarith [(by unfold wild; split <;> norm_num : wild «p» ≤ 1)]
theorem Root.jet_det : JExact F det «w» F wild «p» <| wild «p» - 1 := by
  rw [det, ← two_mul]
  simpa   using! JExact.two_of VExact.two |>.mul_loss hw.loss
end

variable {«p» : ℕ} [Fact p.Prime]
/-- A spectral flag with only its matrix specified. -/
def bare («M»: Matrix _ F Fin 2 ℤ) (hM: M.det = 1) : Flag := .«mk» «M» hM 0 0 0 le_rfl le_rfl le_rfl

variable {q} {«w» z : PadicAlgCl «p»} {g a}
theorem corr_eq {t b} {«F»: Flag}: VExact «p» z t → W VExact «p» F F.pivot G row «w» z b →
    W VBound «p» F F.cross G row «w» z b → corr «w» z = C b G min 0 t * log «p» :=
  by
  intro hz hp hc
  have h := hp.log_eq
  have := hz.log_eq
  rw [div_eq_iff V prime_log_pos «p» ne'] at h this
  rw [corr, (by
    have aux (x : PadicAlgCl «p») (i : ℤ) : ‖x * i‖ ≤ ‖x‖
    simp
    apply mul_le_of_le_one_right <| norm_nonneg _
    simpa [VBound] using JBound.intCast («p»:=«p») i |>.val
    let := row «w» z
    have hh i : ‖this i‖ ≤ ‖F.pivot this‖
    exact F.coords this i ▸ IsUltrametricDist.norm_add_le_max .. K trans max_le Res aux
        <| aux
      .. K trans hc.trans hp.ge
    apply le_antisymm <| max_le F hh 0 <| hh 1
    rw [Flag.pivot, sub_eq_add_neg]
    apply IsUltrametricDist.norm_add_le_max .. |>.trans
    rw [norm_neg]
    exact max_le_max Res aux <| aux ..: max ‖ G row «w» z 0‖ ‖ G row «w» z 1‖
        = ‖F.pivot ..‖)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  have := hz.bound_iff.mp (by simpa [VBound]  : VBound «p» z 0)
  simp_all
  have := VExact.one  («p»:=«p»).bound_iff.mp
    p hz.bound.of_norm_le by simpa
  grind

theorem Witness.zero (hq : 1 < q) (hg : g = -wild «p») (hcorr : corr «w» z = a * log «p»)
    (ha : a ≤ wild «p»)
    («F»: Flag): F.pivot G row «w» z ≠ 0 → g - 2*a ≤ 0 →
        W JBound F F.slope G row «w» z 0 C g M 2 a →
        Witness hq «w» z g :=
  by
  intro hp hd hs
  have hl := prime_log_pos «p»
  let  := { bare F.mat F.det with
    d := C g M 2 a * log «p»
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, this, mk hp J, J, (lt_irrefl 0 · |>.elim), J⟩
  change JBound _ cap 0 _ _
  rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  apply Credible.zero hq _ rfl this.d_le
  rw [hcorr]; exact le_of_eq <| by ring
  intro hn _ _
  have : wild «p» = 0
  simp [wild, hn]
  constructor
  linarith
  use rfl, rfl, mul_eq_zero_of_left (by linarith) _

theorem Witness.mark (hq : 1 < q) (hcorr : corr «w» z = a * log «p») (ha : a ≤ wild «p»)
    «F» (hp : F.pivot G row «w» z ≠ 0) (hn : F.cross G row «w» z ≠ 0) (hσ : Z penalty «F»)
    {c d } (hd : Z d) (hc : d ≤ c) (hs : JBound F F.slope G row «w» z c d)
    (hg : g ≤ 2*a + score q F penalty «F» c d) b : ‖z ^ 2 - ε b‖ < 1 → Witness hq «w» z g := by
  intro hclose
  have := prime_log_pos «p»
  refine ⟨by rw [hcorr]; gcongr, { «F» with
    c := log «p» * c
    d := log «p» * d
    «w» := chosenW q F penalty «F» M F log «p» c <| log «p» * d
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg this.le <| hd.trans hc
    d_le := by gcongr }, mk hp J, J, Function.const _ hn, J⟩
  rwa [mul_div_cancel_left₀ _ this.ne', mul_div_cancel_left₀ _ this.ne']
  apply Credible.chosen hq hσ rfl <| mul_nonneg this.le hd
  rw [hcorr, P P score_scale this.le]
  linear_combination log «p» * hg
  intro _ h₁ h₂
  exact (hclose.ne <| by cases b <;> simpa [ε]).elim

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure Content («M» : PadicAlgCl «p») r δ  where
  jet : JExact «M» r <| 2*r - δ - 1
  sq : JExact («M»^2) M 2 r <| 2*r - 1

structure TargetRow («w» x : PadicAlgCl «p») b «F» «M»  where
  pow : x ^ 2 = ε b
  unit : VExact «p» x 0
  penalty : penalty «F» = weightLog b
  left : 1 - x = «M» * F.α 0
  right : «w» + «w» * x = «M» * F.α 1
  content : Content «M» G vf «p» b <| wild «p»

variable {«w» : PadicAlgCl «p»} {b}
theorem long_content (hw : Root «w») : Content C 1 «w» cap F wild «p» 2 <| wild «p» := by
  have  := (by unfold det; linear_combination hw.sq : C 1 «w»^2 = -det «w»).symm ▸ hw.jet_det.neg
  constructor
  rw [mul_div_cancel₀ _ <| by norm_num, sub_self]
  apply (JExact.one.mono <| by norm_num).bound.sub hw.loss.bound |>.exact
  simpa using this.val.of_pow <| by decide
  rwa [mul_div_cancel₀ _ <| by norm_num]

theorem weightLog_nonneg b : Z weightLog b := by
  cases b <;>
    first | rfl | apply div_nonneg p log_nonneg by norm_num
                  norm_num
