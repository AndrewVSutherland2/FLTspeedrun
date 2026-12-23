-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.Polar
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
namespace GS
/-!
## Orthogonalization with a given order of rows
-/
section -- Gram
variable {i j : Type*} [Fintype i] [Fintype j]
section
variable (A : Matrix i j ℂ)
/-- Row Gram matrix. -/
def gram := A * Aᴴ

/-- Log covolume (over ℂ). -/
def vol [DecidableEq i] (A : Matrix i j ℂ)  := log ‖ V gram A det‖ / 2

omit [Fintype i] in
lemma norm_gram_apply x : ‖gram A x x‖ = S y ‖A x y‖ ^ 2 := by
  rw [(by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] : gram .. =
      Complex.ofReal (S y ‖A x y‖ ^ 2)), Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows {«k» } (f : «k» → i) :
    gram G A.submatrix f id = V gram A submatrix f f := rfl
end
lemma gram_mul {«k» } (L : Matrix «k» i ℂ) (A : Matrix i j ℂ) :
    gram M L A = L * gram A * Lᴴ := by simp [gram, Matrix.mul_assoc]
lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} : IsUnit A → V gram A PosDef := by
  intro h
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same <| vecMul_injective_of_isUnit h

lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1) (A : Matrix i j ℂ) :
    V gram M L A det = V gram A det := by simp [gram_mul, h]
lemma vol_zero [DecidableEq i] {A : Matrix i ..} (h : A.det = 1) : vol A = 0 := by
  simp [vol, gram, h]

/-- Eliminate below the diagonal, using rows in order of increasing rank. -/
structure Orth (r : i ↪ ℕ) (A : Matrix i j ℂ) where
  pos : gram A |>.PosDef
  L : Matrix i i ℂ
  diag x : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram M L A x y = 0

lemma orth_exists {r } {A : Matrix i j ℂ} (ha : gram A |>.PosDef) : Nonempty <| Orth r A := by
  let := LinearOrder.lift' r r.injective
  let : LocallyFiniteOrderBot i := ⟨({y | y < ·}), ({y | y ≤ ·}), by simp, by simp⟩
  refine ⟨ha, LDL.lowerInv ha, J, (LDL.isLowerTriangular_lowerInv ha ·), J⟩
  intro x
  let «S» := (gram A)ᵀ
  let := S.toNormedAddCommGroup ha.transpose
  let := S.toInnerProductSpace ha.transpose.posSemidef
  have h := congrFun W InnerProductSpace.gramSchmidt_def'' ℂ G Pi.basisFun ℂ i x x
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero] at h
  simpa [LDL.lowerInv] using h.symm
  intro y hy
  exact mul_eq_zero_of_right _
    <| LDL.isLowerTriangular_lowerInv ha <| show y < x from Finset.mem_Iio.mp hy
  intro x y h
  simp [gram_mul, ← LDL.diag_eq_lowerInv_conj, LDL.diag, h]

namespace Orth
variable {r} {A : Matrix i j ℂ} (O : Orth r A)
/-- Log lengths after elimination. -/
def len (x : i)  := log ‖gram M O.L A x x‖ / 2
lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular _ k k O.tri]
  simp [O.diag]

lemma nz x : OVal ‖gram M O.L A x x‖ := by
  classical
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same <| vecMul_injective_of_isUnit <| by simp
      [isUnit_iff_isUnit_det, O.det]).diag_pos.ne'

lemma norm x : S y ‖ M O.L A x y‖ ^ 2 = exp M 2 F O.len x := by
  rw [len, mul_div_cancel₀ _ <| by norm_num, exp_log <| O.nz x, norm_gram_apply]

lemma total [DecidableEq i] : S x O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular F gram _ names _ _ h O.off <| ne_of_lt h, norm_prod,
    log_prod μ x _ O.nz x |>.ne']

/-- Sum of lengths over an initial segment. -/
lemma initial {«k» } [Fintype «k»] [DecidableEq «k»] (f : «k» → i) : Function.Injective f →
    (R x y y ∉ Set.range f → r F f x < r y) → S x O.len F f x = vol G A.submatrix f id :=
  by
  intro hf h
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id
  ext x z
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective _ hf _ _ J k rfl
  intro y hy
  rw [O.tri <| h x y hy, zero_mul]
  let «W» : Orth ⟨_, r.injective.comp hf⟩ <| A.submatrix f id
  use O.pos.submatrix hf, O.L.submatrix f f, k O.diag _, O.tri
  intro x y hxy; exact H ▸ O.off F hf.ne hxy
  simp [← W.total, len, «W», H, gram_rows]
end Orth
end -- Gram

/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section -- MoveLift
variable {r : Coord m ↪ ℕ} {A : Matrix F Coord m F Coord m ℂ}
section
variable («w» c)
/-- Log-length increment from replicating a row on Z columns with factor c. -/
def toll  := log (1 + c ^ 2 * exp M 2 «w») / 2
@[simp] lemma toll_zero : toll «w» 0 = 0 := by simp [toll]
def corr  := -M c F exp M 2 «w» / (1 + c ^ 2 * exp M 2 «w»)
lemma exp_toll : exp M 2 G toll «w» c = 1 + c ^ 2 * exp M 2 «w» := by
  rw [toll, mul_div_cancel₀ _ <| by norm_num, exp_log]
  positivity

lemma corr_norm :
    corr «w» c ^ 2 + u M G corr «w» c c ^ 2 * exp M 2 «w»
      = exp M 2 C «w» G toll «w» c := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  ring

variable (O : Orth r A)
def liftedL : Matrix F Letter m F Letter m ℂ := .fromBlocks O.L 0 (corr «w» c • A⁻¹) 1
lemma liftedL_mul : A.det = 1 → liftedL «w» c O * fromBlocks A (c • A) 0 1 =
      fromBlocks M O.L A (c • M O.L A) (corr «w» c • 1) (u M G corr «w» c c • 1) := by
  intro ha
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ <| ha.symm ▸ isUnit_one, add_smul, mul_smul]
  exact smul_comm ..

def lengths : Letter m → ℝ := Sum.elim (O.len · + toll «w» c) k «w» - toll «w» c
section
variable (ha : A.det = 1)
include ha
lemma norm_lifted i :
    S j ‖ M W liftedL «w» c O (fromBlocks A (c • A) 0 1 : Matrix F Letter m ..) i j‖ ^ 2 *
      exp M 2 G Act.logScale «w» j = exp (2 * lengths «w» c O i) := by
  rw [liftedL_mul «w» c O ha, Fintype.sum_sum_type]
  cases i with
  | inl  =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr  =>
    simpa [Act.logScale, lengths, Matrix.one_apply, -Complex.ofReal_add, apply_ite] using corr_norm
      ..

lemma total_lifted : S i lengths «w» c O i = ∑ i : Letter m, Act.logScale «w» i := by
  rw [Fintype.sum_sum_type (f := Act.logScale «w»), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total, vol_zero ha]
end

def liftedRank (r : Coord m ↪ ℕ) : Letter m → ℕ := Sum.elim r k Finset.univ.sup r + 1
lemma tri_lifted {h : Coord m → ℝ} (hr : R i j r j < r i → h i ≤ h j) (hc : c ≠ 0 → Q j Z h j)
    i j : liftedL «w» c O i j ≠ 0 → i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h
        (k 0) i ≤
      Sum.elim h (k 0) j := by
  intro hne
  rcases i with i | i <;> rcases j with j | j <;>
    simp [liftedL, liftedRank, one_apply] at hne ⊢
  have h := O.tri (x := i) (y := j)
  grind
  use Finset.le_sup  <| Finset.mem_univ j, hc J j
  intro hz
  simp [corr, hz] at hne
  assumption
end

lemma exists_lift (a : Act K m) «w» c h r
    («M» : (K →+* ℂ) → Matrix ..) («P» : (K →+* ℂ) → ℝ)
    (hmat : Q σ a.mat.map (σ ·) =
      fromBlocks F «M» σ (c • «M» σ) 0 1)
    (hdet : Q σ V «M» σ det = 1) (hh : a.h = Sum.elim h k 0) (hc : c ≠ 0 → Q j Z h j)
    (hr : R i j r j < r i → h i ≤ h j) (hpred : ∀ σ (O : Orth r <| «M» σ),S i h i * O.len i = «P» σ)
      :
    ∃ «V» : a.Vol «w», V.pred = S σ «P» σ + Module.finrank ℚ K * (S i h i) * toll «w» c := by
  let O σ : Orth r <| «M» σ :=
    (orth_exists <| gram_pos <| by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one).some
  let «V» : a.Vol «w» := {
    len σ := lengths «w» c _
    lo σ := liftedL «w» c _
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, O σ |>.diag]
    tri σ i j hne := hh.symm ▸ tri_lifted «w» c F O σ hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact norm_lifted «w» c _ F hdet σ i |>.le
    total σ := total_lifted «w» c _ <| hdet σ }
  use «V»
  rw [Act.Vol.pred, Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [«V», lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,  Finset.mul_sum]

/-- A rank function with the first block up front. -/
def front : Coord m ↪ ℕ :=
  X Equiv.sumCongr F Fintype.equivFin _ F Equiv.refl _ trans finSumFinEquiv |>.toEmbedding.trans
    Fin.valEmbedding

section
variable (i : XCoord m)
lemma front_lt j : front F .inl i < front (m := m) F .inr j :=
  lt_of_lt_of_le X Fintype.equivFin _ i isLt <| Nat.le_add_right ..

/-- With second block up front. -/
def back : Coord m ↪ ℕ :=
  (Equiv.sumComm .. |>.trans <| X Equiv.sumCongr F Equiv.refl _ F Fintype.equivFin _ trans
    finSumFinEquiv).toEmbedding.trans Fin.valEmbedding

lemma back_lt j : back (m := m) F .inr j < back F .inl i :=
  lt_of_lt_of_le j.isLt <| Nat.le_add_right ..
end
def emb (σ : K →+* ℂ)  := σ.comp <| algebraMap F 𝓞 K K

omit [NumberField K] in
lemma det_map («M» : Matrix _ F Coord m _) (hd : M.det = 1) (σ : K →+* ℂ) :
    V M.map F emb σ det = 1 := emb σ |>.map_det «M» |>.symm.trans <| hd ▸ _root_.map_one _
lemma lift_xOnly «M»
    h «w» (r : Coord m ↪ ℕ) («P» : (K →+* ℂ) → ℝ) : M.det = 1 → (R i j r j < r i → h i ≤ h j) → (∀ σ
        (O : Orth r <| M.map <| emb σ), S i h i * O.len i = «P» σ) → ∃ «V» :
        Act.xOnly «M» h |>.Vol «w», V.pred = S σ «P» σ :=
  by
  intro hdet hr hpred
  have hmat σ : (Act.xOnly «M» h).mat.map F emb σ =
      fromBlocks w M.map emb σ (T 0 ℝ • M.map <| emb σ) 0 1
  ext (i | i) (j | j) <;> simp [Act.xOnly, one_apply, apply_ite _]
  simpa using exists_lift _ «w» 0 h r _ «P»
    hmat G det_map «M» hdet rfl (by simp) hr hpred
end -- MoveLift

/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section -- MoveGraph
variable (s : Input K) (σ)
def linear : Matrix F XCoord s.m F Fin 2 ℂ := s.L.map <| emb σ
def localJ  := log ‖ V s.Xi σ det‖ / 2
lemma sum_localJ : S σ localJ s σ = Module.finrank ℚ K * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl

lemma xi_eq : s.Xi σ = 1 + (linear s σ)ᴴ * linear s σ := rfl
lemma xi_pos : s.Xi σ |>.PosDef :=
  .add_posSemidef .one <| posSemidef_conjTranspose_mul_self _
def xi_ne := xi_pos s σ |>.det_pos.ne'
def «C» : Matrix F XCoord s.m F Coord s.m ℂ := fromCols 1 <| -linear s σ
def Y : Matrix F Fin 2 F Coord s.m ℂ := fromCols 0 1
def H  := (s.Xi σ)⁻¹ * (linear s σ)ᴴ

/-- Orthogonal residual of Y after eliminating C. -/
def proj  := Y s + H s σ * «C» s σ
lemma det_gram_C : V gram G «C» s σ det = V s.Xi σ det := by
  simp [«C», gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact det_one_add_mul_comm ..

lemma vol_C : vol G «C» s σ = localJ s σ := by rw [vol, det_gram_C]; rfl
lemma rows_cipher : V cipher s map F emb σ = fromRows G «C» s σ F Y s := by
  ext (i | i) (j | j) <;> simp [cipher, «C», Y, linear, one_apply, apply_ite _]

lemma proj_eq : proj s σ = fromCols G H s σ (s.Xi σ)⁻¹ := by
  rw [← (by
    rw [H, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ← xi_eq, nonsing_inv_mul _ <| isUnit_iff_ne_zero.mpr <| xi_ne s σ] : 1 - H s σ * linear s σ =
        (s.Xi σ)⁻¹)]
  ext i (j | j) <;> simp [proj, Y, «C», sub_eq_add_neg]

lemma orth_proj : proj s σ * («C» s σ)ᴴ = 0 := by
  simp [proj_eq, «C», conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]

lemma gram_proj : gram G proj s σ = (s.Xi σ)⁻¹ := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc ..,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma vol_proj : vol G proj s σ = -localJ s σ := by simp [vol, gram_proj, localJ, neg_div]
lemma det_gram_rows {i } [Fintype i] [DecidableEq i] («F» : Matrix i F Fin 2 ℂ) :
    V gram G fromRows G «C» s σ M «F» F Y s det =
      V s.Xi σ det * («F» * (s.Xi σ)⁻¹ * «F»ᴴ).det := by
  let L : Matrix (XCoord s.m ⊕ i) (XCoord s.m ⊕ i) ℂ := fromBlocks 1 0 M «F» G H s σ 1
  rw [← det_gram_mul (by simp [L] : L.det = 1), (by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm] : L *
      fromRows G «C» s σ M «F» F Y s = fromRows G «C» s σ M «F» G proj s σ), gram,
        conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show «F» * proj s σ * («C» s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj]
end -- MoveGraph

/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section -- MoveForward
variable (s : Input K)
lemma head_len σ {A }
    (O: Orth front A) (h : A.submatrix Sum.inl id = «C» s σ) : S i O.len F .inl i = localJ s σ := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  exact hj ⟨_, rfl⟩ |>.elim
  exact front_lt ..

/-- Archimedean cost of the pure move. -/
lemma exists_pure U t (htu : t ≤ U) «w» :
    ∃ «V» : Act.pure s U t |>.Vol «w», V.pred = C U t * finrank ℚ K * s.j := by
  rw [mul_assoc, ← sum_localJ, Finset.mul_sum]
  apply lift_xOnly _ _ «w» front _ <| cipher_det s
  rintro (i | i) (j | j) h <;> simp [pureH, htu]
  exact (front_lt ..).not_gt h |>.elim
  intro σ O
  have h := O.total
  rw [vol_zero <| det_map _ F cipher_det s σ, Fintype.sum_sum_type] at h
  rw [Fintype.sum_sum_type]
  simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
    ← head_len s σ O <| by rw [rows_cipher]; rfl]
  linear_combination t * h

variable (v σ)
def basisA  := cipherFlag s v |>.map <| emb σ
lemma basisA_det : (basisA s v σ).det = 1 := det_map _ Res cipherFlag_det σ
lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = «C» s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, «C», linear, one_apply, apply_ite _]

def seg : XCoord m ⊕ Unit → Coord m := Sum.map id k 0
theorem seg_injective : Function.Injective <| @seg m :=
  Function.injective_id.sumMap <| Function.injective_of_subsingleton _
theorem seg_lt (i : XCoord m ⊕ Unit) (j : Coord m) : j ∉ Set.range seg → front F seg i < front j :=
  by
  intro h
  obtain j | j := j
  exact h ⟨.inl j, rfl⟩ |>.elim
  obtain i | i := i
  exact front_lt ..
  fin_cases j
  exact h ⟨.inr (), rfl⟩ |>.elim
  exact Nat.lt_succ_self _

def α : Fin 2 → ℂ := ν i s.flag v |>.α i
def flg : Matrix Unit F Fin 2 ℂ := .of k α s v
lemma seg_rows : (basisA s v σ).submatrix seg id = fromRows G «C» s σ (flg s v * Y s) := by
  ext (i | _) j
  exact congrFun G congrFun Res basisA_head i j
  obtain j | j := j <;>
    simp [basisA, cipherFlag, seg, Y, flg, α]

lemma seg_det :
    (gram <| basisA s v σ |>.submatrix seg id).det =
      V s.Xi σ det * α s v ᵥ* (s.Xi σ)⁻¹ ⬝ᵥ α s v := by
  rw [seg_rows, det_gram_rows, det_unique (n := Unit)]
  simp only [flg, α, Matrix.mul_apply, vecMul, dotProduct, of_apply, conjTranspose_apply,
    star_intCast]

lemma seg_len (O : Orth front <| basisA s v σ) :
    S i O.len F .inl i + O.len F .inr 0 =
      localJ s σ / 2 + V s.flag v «fee» F s.Xi σ := by
  have hlen := O.initial seg seg_injective seg_lt
  rw [Fintype.sum_sum_type, Fintype.sum_unique fun i : Unit => _, vol, seg_det] at hlen
  have ne : (gram <| basisA s v σ |>.submatrix seg id).det ≠ 0 :=
    O.pos.submatrix seg_injective |>.det_pos.ne'
  rw [seg_det, mul_ne_zero_iff] at ne
  apply hlen.trans
  rw [norm_mul, log_mul F norm_ne_zero_iff.mpr ne.1 <| norm_ne_zero_iff.mpr ne.2, localJ]
  unfold α
  grind [Flag.fee]

variable (U t)
lemma pred_flag (O : Orth front <| basisA s v σ) :
    S i flagH s U t v i * O.len i =
      C U t * localJ s σ + V s.flag v «w» * V s.flag v «fee» F s.Xi σ := by
  have h := O.total
  rw [vol_zero <| basisA_det .., Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  let localVal := V s.flag v «w»
  linear_combination
    C t cap localVal 2 * h +
    C C U t cap localVal 2 * head_len s σ O Res basisA_head +
    localVal * seg_len s ..

lemma flagH_front {U t } (h : t + V s.flag v «w» / 2 ≤ U)
    i j : front j < front i → flagH s U t v i ≤ flagH s U t v j := by
  intro hij
  rcases i with i | i <;> rcases j with j | j
  rfl
  exact (front_lt ..).not_gt hij |>.elim
  fin_cases i <;> simp [flagH] <;> linarith [s.flag v |>.w_nonneg]
  have hji : j < i := Nat.lt_of_add_lt_add_left hij
  rw [show i = 1 by omega, show j = 0 by omega]
  simp [flagH]
  linarith [s.flag v |>.w_nonneg]

lemma exists_mix (ht : Z t - V s.flag v «w» / 2) (hu : t + V s.flag v «w» / 2 ≤ U) «w» :
    ∃ «V» : Act.mix s U t v |>.Vol «w»,
      V.pred = C U t * finrank ℚ K * s.j + finrank ℚ K * V s.flag v «w» * s.S v +
        finrank ℚ K * (S i flagH s U t v i) * toll «w» 1 := by
  let localVal := s.flag v
  rw [mul_assoc _, mul_comm _ localVal.w, mul_assoc _, ← (by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl : S σ localVal.fee F s.Xi σ = finrank ..
      * s.S v),
    ← sum_localJ, Finset.mul_sum, Finset.mul_sum ,
    ← Finset.sum_add_distrib]
  apply exists_lift _ «w» 1 _ front _ _ _ G basisA_det s v rfl _ W flagH_front s v hu
      (pred_flag s v · U t)
  intro σ
  change (Act.mix ..).mat.map F emb σ = _
  ext (i | i) (j | j) <;> simp [Act.mix, basisA, one_apply, apply_ite _]
  exact μ _ i (Act.mix_h_mem s v ht hu <| .inl i).1

lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop <| 𝓝 0 := by
  simpa [toll] using ((tendsto_exp_atBot.comp <|
      (V tendsto_log_atTop.comp tendsto_natCast_atTop_atTop const_mul_atTop_of_neg <| show
      (-2: ℝ) < 0 by
      norm_num).const_mul_atBot <| by norm_num).const_add 1 |>.log <| by simp).div_const 2

/-- Archimedean cost of the mixed move for sufficiently large width steps. -/
lemma eventually_mix ε : Z t - V s.flag v «w» / 2 → t + V s.flag v «w» / 2 ≤ U → OVal ε → ∀ᶠ D :
    ℕ in atTop, ∃ «V» : Act.mix s U t v |>.Vol <| -2 * log D,
      V.pred ≤ C U t * finrank ℚ K * s.j + finrank ℚ K * V s.flag v «w» * s.S v + ε := by
  intro ht hu he
  filter_upwards [tendsto_toll.const_mul
      _ |>.eventually
        <| ge_mem_nhds  <| by simpa ] with D hD
  obtain ⟨«V», hV⟩ := exists_mix s v U t ht hu _
  use «V», hV.trans_le <| by gcongr
end -- MoveForward

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/
-- MoveBackward
variable (s : Input K)
def shearCol (n : ℕ) : Matrix F XCoord s.m F Fin 2 <| 𝓞 K := fromRows 0 <| T C n 1 F 𝓞 K • 1

variable (n «B»)
def backward : Matrix F Coord s.m F Coord s.m <| 𝓞 K :=
  fromBlocks 1 G shearCol s n G fromCols «B» 1 (T n F 𝓞 K • 1) * cipher s
lemma backward_det : (backward s n «B»).det = 1 := by
  simp [backward, shearCol, fromCols_mul_fromRows, sub_smul, cipher_det]

def negativeMove (hn : OVal n) : Trans s := ⟨n,
    hn,
    fromCols «B» 1,
    backward s n «B»,
    by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one,
    ν i by
        funext
        simp [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm, one_apply]⟩

variable (σ)
/-- Last two rows. -/
def sent  := (backward s n «B» |>.map <| emb σ).submatrix Sum.inr id
lemma sent_eq : sent s n «B» σ = T n ℂ • Y s + fromCols w B.map emb σ 1 * «C» s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher, fromBlocks_map, fromBlocks_mul_fromRows,
    fromCols_map,
    Matrix.map_smulₛₗ _ F emb σ _ <| by simp, map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) <| by simp, Matrix.smul_mul, Matrix.one_mul]
  exact add_comm ..

lemma sent_pos : (gram <| sent s n «B» σ).PosDef := by
  rw [sent, gram_rows]
  refine gram_pos J |>.submatrix Sum.inr_injective
  simp [isUnit_iff_isUnit_det, det_map _ <| backward_det ..]

lemma pred_negative U t (O : Orth back <| backward s n «B» |>.map <| emb σ) :
    S i pureH s (-U) (-t) i * O.len i = C U t * vol (sent s n «B» σ) := by
  have h := O.total
  rw [vol_zero <| det_map _ Res backward_det σ, Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  linear_combination -U * h
  rintro i (j | j) hj
  exact back_lt ..
  exact hj ⟨j, rfl⟩ |>.elim

lemma H_star : H s F star σ = X H s σ map conj := by
  have hL : linear s F star σ = X linear s σ map conj := rfl
  have hI («M» : Matrix F Fin 2 F Fin 2 ℂ) : «M»⁻¹.map conj = (M.map conj)⁻¹
  change «M»⁻¹ᴴᵀ = «M»ᴴᵀ⁻¹
  rw [conjTranspose_nonsing_inv, transpose_nonsing_inv]
  simp only [H, xi_eq, hL, Matrix.map_mul, conjTranspose_map .., hI]
  rw [Matrix.map_add _ <| by simp, Matrix.map_one _ (by simp) <| by simp,
    Matrix.map_mul, conjTranspose_map conj k rfl]

lemma H_dummy i j : H s σ i F .inr j = 0 := by
  simp [H, Matrix.mul_apply, linear, s.Ldummy]

lemma approx_sent :
    ∃ b: ℕ → Matrix ..,Q σ Tendsto (fun n: ℕ => (n: ℂ)⁻¹ • sent s n F b n σ) atTop <| 𝓝
        <| proj s σ:= by
  choose x hx using μ i j by
    apply ArchApprox.approximate (H s · i <| .inl j)
    intro
    rw [H_star]; rfl
  let b n := Matrix.of μ i j x i j n
  use b
  intro σ
  apply (continuous_const.add <| continuous_id.matrix_mul continuous_const : Continuous fun «M» :
    Matrix .. => Y s + «M» * «C» s σ).tendsto _ |>.comp (by
    refine tendsto_pi_nhds.mpr ν i tendsto_pi_nhds.mpr J
    rintro (j | j)
    exact hx ..
    simp  [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
    simpa   using (tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded : Tendsto (fun n : ℕ
      => (n: ℂ)⁻¹) ..).mul_const _: Tendsto (fun n: ℕ =>
          (n: ℂ)⁻¹ • fromCols w V b n map emb σ 1) ..) |>.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp  [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ <| by exact_mod_cast hn.ne']
  exact congrArg _ <| Matrix.smul_mul ..

section
variable {i j } [Fintype i] [Fintype j] [DecidableEq i] {A : Matrix i j ℂ}
lemma continuousAt_vol (h : V gram A det ≠ 0) : ContinuousAt vol A := (continuous_id.matrix_mul
      continuous_id.matrix_conjTranspose |>.matrix_det.norm.continuousAt.log <| norm_ne_zero_iff.mpr
        h).div_const _

lemma vol_smul (h : V gram A det ≠ 0) (z : ℂ) : z ≠ 0 → vol (z • A) = vol A
        + Fintype.card i * log ‖z‖ :=
  by
  intro hz
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul G pow_ne_zero _ G pow_ne_zero _ F norm_ne_zero_iff.mpr hz
      <| norm_ne_zero_iff.mpr h, log_pow, log_pow, vol]
  ring
end

lemma exists_sent_le «u» ε : OVal ε → E n OVal n ∧ E «B» S σ «u» * vol (sent s n «B» σ) ≤
        «u» * finrank ℚ K * C M 2 F log n s.j + ε := by
  intro he
  obtain ⟨b, hb⟩ := approx_sent s
  have ht σ : Tendsto (ν n vol (sent s n F b n σ) - 2 * log n)
      atTop <| 𝓝 <| -localJ s σ
  rw [← vol_proj]
  apply V (continuousAt_vol <| by simp [gram_proj,det_nonsing_inv,xi_ne]).tendsto.comp F hb σ congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,
    vol_smul (sent_pos ..).det_pos.ne' _
      <| inv_ne_zero <| by exact_mod_cast hn.ne']
  simp [sub_eq_add_neg]
  obtain ⟨n, hn, hk⟩ := (eventually_gt_atTop 0 |>.and
    <| (tendsto_finsetSum Finset.univ μ σ _ ht σ).const_mul «u» |>.eventually <| ge_mem_nhds <|
      lt_add_of_pos_right _ he).exists
  use n, hn, b n
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_localJ, Finset.sum_const,
    Finset.card_univ, Embeddings.card] at hk
  rw [← Finset.mul_sum]
  linear_combination hk

/-- Archimedean cost of the negative move. -/
lemma exists_neg U t ε : t ≤ U → OVal ε → E «T» Q «w» ∃ «V» : Act.neg s U t «T» |>.Vol «w»,
      V.pred ≤ C U t * finrank ℚ K * C M 2 F log T.N s.j + ε := by
  intro htu he
  obtain ⟨n, hn, «B», hB⟩ := exists_sent_le s _ ε he
  use negativeMove s n «B» hn
  intro «w»
  have hr i j (h : back j < back i) : pureH s (-U) (-t) i ≤ pureH s (-U) (-t) j
  rcases i with i | i <;> rcases j with j | j <;> simp [pureH, htu]
  exact (back_lt ..).not_gt h |>.elim
  obtain ⟨«V», hV⟩ := lift_xOnly _ _ «w» back _ Res backward_det hr
    (pred_negative s n «B» · U t)
  use «V», hV.trans_le hB
