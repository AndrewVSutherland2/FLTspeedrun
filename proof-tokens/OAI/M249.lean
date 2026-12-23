import OAI.M247
import OAI.M248
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
import OAI.NumberTheory.Beal.WindowPrice.Recession
-- From OAI/NumberTheory/Beal/Calibration/MoveCosts.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreeSelect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
section
open Matrix NumberField Real Module Filter Spectral Topology ComplexOrder ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {m }
namespace GS
/-!
## Orthogonalization with a given order of rows
-/
section
variable {i j : Type*} [Fintype i] [Fintype j]
variable (A : Matrix i j ℂ)

/-- Row Gram matrix. -/
def gram := A * Aᴴ

/-- Log covolume (over ℂ). -/
def vol [DecidableEq i] (A : Matrix i j ℂ)  := log ‖ V gram A det‖ / 2

omit [Fintype i] in
lemma norm_gram_apply x : ‖gram A x x‖ = S y ‖A x y‖ ^ 2 := by
  rw [(by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] : gram .. =
      Complex.ofReal S y ‖A x y‖ ^ 2), Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows {«k» } (f : «k» → i) :
    gram G A.submatrix f id = V gram A submatrix f f := rfl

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
def len x   := log ‖gram M O.L A x x‖ / 2

lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular _ μ _ _ O.tri]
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
end
/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section
variable {r } {A : Matrix F Coord m F Coord m ℂ}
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
def lengths : Letter m → ℝ := Sum.elim (O.len · + toll «w» c) k «w» - toll «w» c
section
variable (ha : A.det = 1)
include ha

lemma norm_lifted i :
    S j ‖ M W liftedL «w» c O (fromBlocks A (c • A) 0 1 : Matrix F Letter m ..) i j‖ ^ 2 *
      exp M 2 G Act.logScale «w» j = exp (2 * lengths «w» c O i) := by
  rw [((by
    intro ha
    simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ <| ha.symm ▸ isUnit_one, add_smul,
        mul_smul]
    exact smul_comm .. : A.det = 1 → liftedL «w» c O * fromBlocks A (c • A) 0 1 =       fromBlocks
        M O.L A (c • M O.L A) (corr «w» c • 1) (u M G corr «w» c c • 1)) ha), Fintype.sum_sum_type]
  cases i with
  | inl  =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr  =>
    simpa [Act.logScale, lengths, Matrix.one_apply, -Complex.ofReal_add, apply_ite] using corr_norm
      ..

lemma total_lifted : S i lengths «w» c O i = ∑ i : Letter m, Act.logScale «w» i := by
  simp [Act.logScale, lengths, Finset.sum_add_distrib, O.total, vol_zero ha]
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

lemma exists_lift (a : Act K m) «w» c h r
    («M» : (K →+* ℂ) → Matrix ..) («P» : _ → ℝ)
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
  simp only [ Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [«V», lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,  Finset.mul_sum]

/-- A rank function with the first block up front. -/
def front : Coord m ↪ ℕ :=
  X Equiv.sumCongr F Fintype.equivFin _ F Equiv.refl _ trans finSumFinEquiv |>.toEmbedding.trans
    Fin.valEmbedding
variable (i : XCoord m)

lemma front_lt j : front F .inl i < front (m := m) F .inr j :=
  lt_of_lt_of_le X Fintype.equivFin _ i isLt <| Nat.le_add_right ..

/-- With second block up front. -/
def back : Coord m ↪ ℕ :=
  (Equiv.sumComm .. |>.trans <| X Equiv.sumCongr F Equiv.refl _ F Fintype.equivFin _ trans
    finSumFinEquiv).toEmbedding.trans Fin.valEmbedding

lemma back_lt j : back (m := m) F .inr j < back F .inl i :=
  lt_of_lt_of_le j.isLt <| Nat.le_add_right ..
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
  ext (i | i) (j | j) <;> simp [Act.xOnly, one_apply]
  simpa using exists_lift _ «w» 0 h r _ «P»
    hmat G det_map «M» hdet rfl (by simp) hr hpred
end
/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section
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
  ext (i | i) (j | j) <;> simp [cipher, «C», Y, linear, one_apply]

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
end
/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section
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
  exact front_lt ..|>.not_gt h |>.elim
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
  ext i (j | j) <;> simp [basisA, cipherFlag, «C», linear, one_apply]
def seg : XCoord m ⊕ Unit → Coord m := Sum.map id k 0

theorem seg_injective : Function.Injective <| @seg m :=
  Function.injective_id.sumMap <| Function.injective_of_subsingleton _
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
  have hlen := O.initial seg seg_injective (fun i j => by
    intro h
    obtain j | j := j
    exact h ⟨.inl j, rfl⟩ |>.elim
    obtain i | i := i
    exact front_lt ..
    fin_cases j
    exact h ⟨.inr (), rfl⟩ |>.elim
    exact Nat.lt_succ_self _)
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
  exact front_lt ..|>.not_gt hij |>.elim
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
  ext (i | i) (j | j) <;> simp [Act.mix, basisA, one_apply]
  exact μ _ i (Act.mix_h_mem s v ht hu <| .inl i).1

/-- Archimedean cost of the mixed move for sufficiently large width steps. -/
lemma eventually_mix ε : Z t - V s.flag v «w» / 2 → t + V s.flag v «w» / 2 ≤ U → OVal ε → ∀ᶠ D :
    ℕ in atTop, ∃ «V» : Act.mix s U t v |>.Vol <| -2 * log D,
      V.pred ≤ C U t * finrank ℚ K * s.j + finrank ℚ K * V s.flag v «w» * s.S v + ε := by
  intro ht hu he
  filter_upwards [(by
    simpa [toll] using ((tendsto_exp_atBot.comp <|
        (V tendsto_log_atTop.comp tendsto_natCast_atTop_atTop const_mul_atTop_of_neg <| show
        -2 < 0 by
        norm_num).const_mul_atBot <| by norm_num).const_add 1 |>.log <| by simp).div_const 2 :
            Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop <| 𝓝 0).const_mul
      _ |>.eventually
        <| ge_mem_nhds  <| by simpa ] with D hD
  obtain ⟨«V», hV⟩ := exists_mix s v U t ht hu _
  use «V», hV.trans_le <| by gcongr
end

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/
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
        simp [backward, Matrix.mul_apply,  add_comm, one_apply]⟩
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
  simp only [H, xi_eq, hL, Matrix.map_mul,  hI]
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
    simp  [H_dummy]
    simpa   using (tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded : Tendsto (fun n : ℕ
      => (n: ℂ)⁻¹) ..).mul_const _: Tendsto (fun n: ℕ =>
          (n: ℂ)⁻¹ • fromCols w V b n map emb σ 1) ..) |>.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp  [ sent_eq]
  rw [inv_smul_smul₀ <| by exact_mod_cast hn.ne']
  exact congrArg _ <| Matrix.smul_mul ..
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

lemma exists_sent_le «u» ε : OVal ε → E n OVal n ∧ E «B» S σ «u» * vol (sent s n «B» σ) ≤
        «u» * finrank ℚ K * C M 2 F log n s.j + ε := by
  intro he
  obtain ⟨b, hb⟩ := approx_sent s
  have ht σ : Tendsto (ν n vol (sent s n F b n σ) - 2 * log n)
      atTop <| 𝓝 <| -localJ s σ
  rw [← vol_proj]
  apply V (continuousAt_vol <| by simp [gram_proj,xi_ne]).tendsto.comp F hb σ congr'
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
  exact back_lt ..|>.not_gt h |>.elim
  obtain ⟨«V», hV⟩ := lift_xOnly _ _ «w» back _ Res backward_det hr
    (pred_negative s n «B» · U t)
  use «V», hV.trans_le hB
end GS
end
open Spectral WindowPrice NumberField Filter BigOperators
section
variable {K} [Field K] [NumberField K]

/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def Taper s 
    (cost : ∀ {«X» } [Finite «X»] [Nonempty «X»] {e : Cone.Env «X»}, Test K e → ℝ)  :=
  E m m ≠ 0 ∧
  tail g atTop ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q A } [Fintype A] [Nonempty A] («S» : State s q A)
      {ε U t }, ε ≤ 1 → S.Regular g ε → (E n T D F 𝓞 K ∣ S.P.stage.δ ^ n) →
      Z t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + 2 * Module.finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t)
        - g.r (-10000)
      ≤ cost B S.marks F S.taps a / S.denom
end

variable {K} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)
namespace Taper
variable {s : Input K} {q A} [Fintype A] [Nonempty A]
    («S» : State s q A) {v y U t H}

theorem cold (h : OVal H) (hq : OVal q) (hm : Z S.top) (hv : Aux s v y)
    (hδ : T v.resPrime.val F 𝓞 K ∣ S.P.stage.δ) {N } [NeZero N] : v.resPrime.val ^ 2 ∣ N →
        (R x i S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) → let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost B S.marks F S.taps a / S.denom
      + (S.resCost a N H - gain «S» H t)
      + H / v.place.weight * cap M S.κ S.oldMarks.fee S.denom := by
  intro hN hd a
  have hk := mul_pos h S.κ_pos
  let «R» := S.oldMarks + S.taps a + S.reserve a N H
  have hp := O.pf_single v hk <| Test.all_add .. |>.mpr
    ⟨Test.all_add .. |>.mpr mk S.oldMarks_pure S.taps_taps a |>.pure,
      S.reserve_taps a N H |>.pure⟩
  rw [(by
    simp  [«R»,  S.taps_taps a |>.«fee», S.reserve_taps a N H |>.«fee»] : R.fee =
      S.oldMarks.fee)] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc _, div_mul_cancel₀ _ p.ne']
  linear_combination hp + (O.W_transfer v hk |>.le F .cost «R» G .add F .cost _ F .const _
      (thermal «S» · h hq hm hv hδ hN hd)) + O.dom v hk
          (Test.all_add .. |>.mpr mk S.marks_pure S.taps_taps a |>.pure)
end Taper
open Taper

open OAI.NumberTheory.Beal.Calibration.Taper Filter OAI.NumberTheory.Transcendence.Arith in
theorem taper s : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := (by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp s.x_ne_zero
    obtain ⟨b,hb⟩:= (V eventually_cofinite.mp w V Place.eventually_iff_fin.mp w Place.eventually_one
        Int.cast_ne_zero.mpr F discr_ne_zero K and Place.eventually_iff_fin.mp (Place.eventually_one
        (x:= T F s.x y K) <| by simp_all) image ν v T v.resPrime.val ℝ).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt <| max b _
    obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes N
    let := Fact.mk hp'
    obtain ⟨v,hv⟩ := T Classical.ofNonempty G PPlace K p
    have h := hN.trans_le <| show T N ℝ ≤ v.resPrime.val by simp_all
    rw [max_lt_iff, max_lt_iff] at h
    have hg  :=
      of_not_not (h.1.not_ge <| hb ⟨v,·,rfl⟩)
    use v,y,hg.1,div_le_iff₀ s.band.pos |>.mp h.2.1.le,V Real.le_log_iff_exp_le G lt_trans F
        Real.exp_pos _ h.2.2 mpr h.2.2.le,hg.2 : ∃ v y, Aux ..)
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n <| Module.finrank ℚ K, Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ «S» ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero <| D^2 := ⟨pow_ne_zero _ hD⟩
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have hi : a.h i ∈ Set.Icc 0 _ :=
    Set.Icc_subset_Icc le_rfl hU <| Act.pure_h_mem s ht htU i
  constructor <;> rates [hr.d_bounds x]
  have est := cold O «S» F g.r_pos _ hr.q_pos hr.top_pos.le hv (by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ <| Nat.cast_dvd_cast hp |>.trans hn) G pow_dvd_pow_of_dvd hp 2 hd
  dsimp  [gain] at est
  linear_combination est + (by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta, hold «S» hr hε] : waste S.P.angle s.band G Module.finrank ℚ K H
      S.top q
      + H / v.place.weight * cap M S.κ S.oldMarks.fee S.denom
      ≤ g.r (-10000))
end OAI.NumberTheory.Beal.Calibration
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real Module Spectral WindowPrice
open scoped BigOperators

 
variable {K} [Field K] [NumberField K]
  {s : Input K} {«C»} {D : ℕ} {g : Rate} {ε}
section
variable {A}
open Filter OAI.NumberTheory.Transcendence.Arith

/-- Sharp selection target. -/
def Selection (s : Input K) «C»   :=
  ∀ D : ℕ, 1 < D → 1 ≤ log D → Q ε OVal ε →
    tail g atTop ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : State s q A) (base : ℝ), Sharp «S» «C» D g ε base
variable {U t}

def gap (s : Input K) t v   :=
  finrank ℚ K * B M M 2 s.band.len t M V s.flag v «w» F s.S v
variable {q} [Fintype A] {«S» : State s q A} {base}
section
variable («S» )

/-- Rebate-adjusted cost of new markers. -/
def markers t   :=
  2 * finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t)

/-- Predicted increment for the pure move. -/
def target U t   :=
  S.b * B M w Fintype.card XCoord s.m U M 2 t +
  C U t * finrank ℚ K * s.j + markers «S» t
end

theorem lower [Nonempty A] (h : Sharp «S» «C» D g ε base)
    (pol : Polar s «C») «T» m (hD : D^2 ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : Z t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet «C» W .pure s U t m F g.r 500000 + markers «S» t - g.r (-10000) ≤
        S.cost «C» G S.pureTest U t)
    («V»: Act.neg s U t «T» |>.Vol <| -2 * log D): V.pred ≤ C U t * finrank ℚ K
        * C M 2 F log T.N s.j + ε / 7 → V Move.neg «V» Small g → g.r (-1500) ≤ ε / 7 → base
        + target «S» U t ≤ S.cost «C» G S.pureTest U t + 5 * cap ε 7 :=
  by
  intro hp hm he
  have : NeZero q := ⟨g.n_pos _ |>.trans_le h.q_lo |>.ne'⟩
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  unfold target
  linear_combination 2*h.lower + pol «S» U t «T» m _ _ ht htu
    (ν a add_le_add_left (h.d_bounds a).2 U |>.trans hU) hD hdvd + hn + hp + htaper + 4*he +
      (g.r_strictMono.monotone <| by decide : g.r (-10000) ≤ g.r (-1500))

theorem pure_charge htu («V» : Act.pure s U t |>.Vol <| -2 * log D) : V.pred = C U t * finrank ℚ K
    * s.j → Move.charge «S» G Move.pure htu «V» = target «S» U t :=
  by
  intro hp
  simp only [target, markers, Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

theorem pureBare (h : Sharp «S» «C» D g ε base)
    (hl : base + target «S» U t ≤ S.cost «C» G S.pureTest U t + 5 * cap ε 7) htu
    («V» : Act.pure s U t |>.Vol <| -2 * log D) : V.pred = C U t * finrank ℚ K * s.j →
        X Move.pure htu «V» Small g → g.r 30000 + 5 * cap ε 7 ≤ g.r 40000 →
            S.cost «C» F S.taps W .pure s U t ≤
      S.cost «C» G S.pureTest U t - S.budget + g.r 40000 := by
  intro hp hm hg
  have hh := h.bare _ hm rfl
  rw [pure_charge _ «V» hp] at hh
  change S.cost «C» F S.taps Res .pure ≤ _ at hh
  linear_combination hh + hl + hg

theorem multiple {«P» : ℕ → Prop} {m } : OVal m → (tail d atTop «P» d) → ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1
    ≤ log D ∧ «P» D :=
  by
  intro hm h
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    <| eventually_gt_atTop 1 |>.and <| V V tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        eventually F eventually_ge_atTop 1 and h
  use m*d
  constructor
  exact dvd_mul_right ..
  exact hd _ <| Nat.le_mul_of_pos_left _ hm

theorem calibration_of_selection: Selection s «C» → Polar s «C» → Taper s C.cost →
    Calibrated s «C»:= by
  intro sel pol tap U t hwt htu hv hva small «M» hM
  have ht  := s.band.width_pos.trans hwt |>.le
  have hw := sub_le_self t s.band.width_pos.le |>.trans htu.le
  have h₁ := ν v sub_nonneg.mpr V hv v le
  have h₂ := (hva · |>.le)
  refine .of_forall ν r J
  let ε := r.r <| -500
  have he : OVal ε / 7
  positivity
  -- Choose a negative move and a taper modulus; then the width step.
  obtain ⟨«T»,hT⟩ := GS.exists_neg s U t _ htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      G Nat.mul_pos hM G Nat.mul_pos G pow_pos F Nat.pos_of_ne_zero hp 2 T.pos
      <| eventually_all.mpr fun v : ↥small => GS.eventually_mix s v U t _ F h₁ v F h₂ v he
  choose «V» hV using hMix
  obtain ⟨N,hN⟩ := hT _
  obtain ⟨«P»,hP⟩ := GS.exists_pure s U t htu.le _
  obtain ⟨«B»,hB⟩ := GS.exists_pure s U _ hw _
  -- All required moves are fixed before g.
  let localVal' := 6 * cap ε 7
  filter_upwards [sel D hD1 hDl ε <| r.r_pos _, htap, Rate.small he, Rate.big_r U,
    Move.idle s D |>.small_eventually, Move.neg N |>.small_eventually,
    Move.pure htu.le «P» |>.small_eventually, Move.pure hw «B» |>.small_eventually,
    Rate.big_r <| 5 * cap ε 7,
    eventually_all.mpr fun v : ↥small =>
      (Move.mix _ _ <| «V» v).small_eventually.and
       <| Rate.big_r <| gap s t v + localVal']
    with g hs htap' he' hU i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone <| by decide).trans he'
  have hpos : OVal D^2 := pow_pos F Nat.zero_lt_one.trans hD1 _
  have hdvd  := dvd_mul_left .. |>.trans hD
  obtain ⟨q,A,f,ne,«S»,base,h⟩ := hs
  use q, A, f, ne, «S», D^2, hpos, dvd_pow (dvd_mul_right .. |>.trans hD) <| by decide
  -- Match the polar lower bound with markers using tapering.
  have hl := lower h pol «T» _ hpos.ne' (dvd_pow hdvd <| by decide) ht htu.le (by rates)
    (htap' p hp dvd_rfl «S» (r.r_zero ▸ r.r_strictMono.monotone (by decide)) h.toRegular
      (h.dvd_pow.imp k V Nat.cast_dvd_cast G dvd_trans G dvd_mul_of_dvd_left (dvd_pow_self _
        <| by decide) _ hdvd trans) ht htu.le
      <| hU.trans <| g.r_strictMono.monotone <| by decide)
    N hN n herr
  have hm := fun v : ↥small =>
    by
    let localVal := S.pureTest U t
    apply (ν hg by
      have hv : (Move.mix F h₁ v F h₂ v <| «V» v).charge «S» ≤ target «S» U t + gap s t v + ε / 7
      simp only [target, markers, gap, Move.charge, Move.mix, Act.mix_h_sum, ite_true]
      linear_combination F hV v
      constructor
      have hh := h.upper _ (m v |>.1)
      change S.cost «C» Res S.mixTest ≤ _ at hh
      linear_combination hh + hv + hl + herr
      have hh := h.bare _ (m v |>.1) rfl
      change S.cost «C» F S.taps Res .mix ≤ _ at hh
      linear_combination hh + hv + hl + hg : g.r 30000 + B W gap s t v localVal' ≤ g.r 40000 →
          S.cost «C» W S.mixTest U t v ≤ S.cost «C» localVal + gap .. + ε ∧
        S.cost «C» (S.taps <| .mix ..) ≤ S.cost «C» localVal - S.budget + g.r 40000)
    rates [m v |>.2]
  use h.toRegular, by
    have hh := h.upper _ b
    rw [pure_charge _ «B» hB] at hh
    change S.cost «C» Res S.pureTest ≤ _ at hh
    unfold target markers at hh hl
    linear_combination hh + hl + 2*herr
        + V g.r_pos _ le,μ v hv hm ⟨v,hv⟩ |>.1,pureBare h hl htu.le «P» hP
    p' <| by rates, μ v hv hm ⟨v,hv⟩ |>.2, by
      have hl := h.lower
      have hh := h.upper _ i
      rw [(by
        simp  [Move.charge, Move.idle, Act.idle_pred]
        simp [Act.idle] : (Move.idle ..).charge «S» = 0)] at hh
      change S.cost «C» B S.oldMarks F S.taps .idle ≤ _ at hh
      unfold State.resNet at hl
      linear_combination hh + hl + 7*herr + 5* V g.r_pos _ le
end
variable {A «J»} {l : ℕ}
namespace Run
section
variable {x y}
section
variable (hl : l ≤ g.n 10000)
include hl
def level_r := Nat.cast_le.mpr hl |>.trans_eq <| g.cast_n _

lemma depth (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc F g.r 6000 F g.r 12000 := by
  rw [show x = x - g.r _ + g.r 11000 by ring]
  constructor <;> rates

lemma length (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc F g.r 490000 F g.r 510000) : x ∈ Set.Icc 0 F g.r 600000 := by
  rw [show x = x - 2*y + 2*y by ring]
  constructor <;> rates
end
variable (r : Run s «C» D g ε)

lemma width_bounds {n } : l ≤ g.n 10000 → n ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l →
    V r.fam.leaf n width ∈ Set.Icc F g.r 490000 F g.r 510000 :=
  by
  intro hl hn
  rw [r.good.width_eq]
  have hn' := Nat.cast_le (α := ℝ) |>.mpr hn.2
  simp at hn'
  constructor <;> rates [Leaf.width_nonneg <| r.fam.leaf 0, r.good.width_zero,
    r.bounds.step, r.log_one]

lemma log_freq {a } : OVal a → log M G freq g l a = C F g.r 10000 l * g.r 50000 + log a := by
  intro ha
  rw [freq, log_mul V exp_pos _ ne' ha.ne', log_exp]
include r

lemma band_lo : l ≤ g.n 10000 → exp (-g.r 70000) ≤ (band s g l).lo := by
  intro hl
  rw [← le_log_iff_exp_le (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.pos]
  rates [r.bounds.band_lo]

lemma band_hi : (band s g l).hi ≤ exp F g.r 70000 := by
  rw [← log_le_iff_le_exp (band ..).hi_pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos]
  rates [r.bounds.band_hi]
variable {t } (ht : t < l)
include ht

omit r in
lemma separation :
    C F g.r 10000 l * g.r 50000 + g.r 50000 ≤ C F g.r 10000 t * g.r 50000 := by
  linear_combination g.r 50000 * (by exact_mod_cast ht : u T t ℝ ≤ l)

lemma band_apart : (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band ..).hi_pos (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos, log_freq s.band.pos]
  have h : s.band.len ≤ g.r 50000
  rates [r.bounds.band_len]
  rw [s.band.len_eq] at h
  linear_combination h + separation  ht
end

variable {r : Run s «C» D g ε} {x : Node K A «J»}
  [Fintype A] [DecidableEq A] [Fintype «J»] [IsGalois ℚ K]

lemma Valid.count : r.Valid l x → Fintype.card «J» ≤ g.n 12000 := by
  intro hx
  obtain ⟨tag,h,hi⟩ := hx.tags
  apply (Fintype.card_le_of_injective (ν j (mk _ h j |>.1, x.f.reb j |>.slot.σ) : «J» → Fin l ×
    Gal(K/ℚ)) names _ _ e hi <| congrArg (ν p (T p.1 ℕ,p.2)) e).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (mul_le_mul F level_r hx.level r.bounds.degree (by positivity) <| by positivity).trans
  rates
variable [Nonempty A]

/-- Sweep hypotheses. -/
theorem Valid.data_valid (hx : r.Valid l x) : r.data x |>.Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level <| hx.ix i
  base := by
    constructor
    exact sub_nonneg.mpr <| Finset.le_expect Finset.univ_nonempty
      μ i _ (depth hx.level <| hx.h i).1
    exact sub_le_self _ V g.r_pos _ le |>.trans <| Finset.expect_le Finset.univ_nonempty
      μ i _ (depth hx.level <| hx.h i).2
  depth i := (depth hx.level <| hx.h i).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_lo <| ht.le.trans hx.level
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_hi
  apart j «k» hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp  [data, h j |>.2, h «k» |>.2]
    rcases lt_trichotomy _ <| tag «k» with h | h | h
    exact .inr <| .inr <| r.band_apart h
    exact .inl ⟨congrArg _ h, (hjk <| hi <| Prod.ext h ·)⟩
    exact .inr <| .inl <| r.band_apart h
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by simpa  [data,  hx.scale]
    using hx.sound.norm_sq ..
  total σ := by simpa  [data,  hx.scale] using hx.sound.total σ
  len σ i := length hx.level Res hx.len
    <| r.width_bounds hx.level mk le_rfl Nat.le_add_right ..
  mean := by simp [data]
  «tail» := mgf_tail F level_r hx.level hx.moment

theorem Valid.gap_le : r.Valid l x → r.gap x ≤ g.r 7500 := by
  intro hx
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
theorem Chosen.regular (hx : r.Chosen l x) : r.snap l x |>.Regular g ε where
  d_bounds i := by
    have .intro h h' := depth hx.level <| hx.h i
    use g.r_pos _ |>.le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room <| ix_step F hx.ix i.1 i.2).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := x.f.card_slots_le i |>.trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    exact h ▸ (by
      constructor
      rw [freq, le_div_iff₀ <| exp_pos _, ← exp_add, ← le_log_iff_exp_le (band ..).pos]
      simp  [band, Band.scale, log_freq s.band.pos]
      linear_combination separation  ht + (by rates : g.r 49000 + g.r 1 ≤ g.r 50000) + (abs_le.mp
        r.bounds.band_lo).1
      exact X div_le_self (band ..).pos.le F one_le_exp G mul_nonneg w sub_nonneg.mpr level_r
          hx.level V g.r_pos _ le trans <| band .. |>.lt.le.trans r.band_hi :
            (band ..).lo / freq .. ∈ Set.Icc w exp g.r 49000 w exp g.r 70000)

theorem Chosen.sharp (hx : r.Chosen l x) : Sharp G r.snap l x «C» D g ε <| r.refPrice x where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    apply le_trans _ <| r.idle_lower x l hx.sound ν i by rates [(depth hx.level <| hx.h i).2]
    apply sub_le_sub_left
    rates [r.bounds.letters]
  upper a ha := by
    apply (((by
      intro hx hy
      rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy,
          rfl⟩
      grind [gap] : r.Chosen .. → G r.Valid u l W r.child l x a → (r.snap ..).cost «C»     F
          a.test G r.snap l x ≤       r.refPrice x + a.charge .. +         Fintype.card F
              Letter s.m * g.r (-2000)) hx) <| hx.toValid.child hx.room ha).trans
    apply add_le_add le_rfl
    rates [r.bounds.letters]
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    apply (bare_exact a hx hm hy hy.erase μ j i (depth hy.level <| hy.rebate ..).2).trans
    have hh : (r.snap ..).h ≤ g.r _ :=
      Finset.expect_le Finset.univ_nonempty
        μ i _ V Nat.cast_le.mpr F hx.regular.count i trans_eq <| g.cast_n _
    apply add_le_add le_rfl
    rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree]

theorem exists_sharp : Run s «C» D g ε → ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : State s q A) (base : ℝ), Sharp «S» «C» D g ε base := by
  have auxLemma (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : Local x F s n x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, Local y F s u l y ≤ x + τ
  by_contra!
  have go l (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x
  induction l with
  | zero
  | succ  => grind
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact hn x hx |>.not_ge hx'
  intro r
  obtain ⟨l,hl,_,⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩,h⟩ := auxLemma _ _ _ _ (⟨_,
    ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, (by
        rw [gap, le_sub_iff_add_le, price, le_div_iff₀ <| r.denom_pos Unit, SweepData.test, (by rfl
            :
          V r.data r.root slots = 0), Packet.markers_zero, zero_add]
        apply Eq.trans_le _ <| r.good.launch _
          (g.n_strictMono.monotone <| by decide) _ (by positivity)
          <| g.r_strictMono.monotone <| by decide
        simp  [root, Frame.pred_root, denom]
        ring : -g.r (-10000) ≤ r.gap r.root)⟩ : ∃ y ∈ r.heights 0, -g.r _ ≤ y) (by
    rintro _ ⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩
    apply hx.gap_le.trans_lt
    rates : Local y F r.heights _ y < -g.r _ + g.n 10000 * g.r (-2000))
  exact ⟨_,A,f,ne,_,_,(.«mk» hx hl h : r.Chosen ..).sharp⟩
end Run
open Filter

theorem selection [IsGalois ℚ K] s : Width.API C.cost → (tail g atTop SweepUpper K g C.cost) →
    Selection s «C» :=
  by
  intro width sweep D hD hL ε hε
  filter_upwards [(by
    filter_upwards [Rate.big_r _, Rate.big_r _,
      Rate.big_r _, Rate.big_r _,
      Rate.big_r s.band.len, Rate.big_r _] with g a b c d e f
    use a, b, c, d, e : tail g atTop Bounds ..), sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨«F»,hF⟩ := f
  exact Run.exists_sharp ⟨«F»,hF,hD,hL,b,width,sw⟩
