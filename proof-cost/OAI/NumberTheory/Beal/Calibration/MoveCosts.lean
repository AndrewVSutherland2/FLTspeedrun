module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.Polar
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
import OAI.NumberTheory.Beal.Spectral.Basic
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

namespace GS

/-!
## Orthogonalization with a given order of rows
-/
section Gram

variable {i j : Type*} [Fintype i] [Fintype j]

/-- Row Gram matrix. -/
def gram (A : Matrix i j ℂ) : Matrix i i ℂ := A * Aᴴ

/-- Log covolume (over ℂ). -/
def vol [DecidableEq i] (A : Matrix i j ℂ) : ℝ := log ‖(gram A).det‖ / 2

omit [Fintype i] in
lemma norm_gram_apply (A : Matrix i j ℂ) (x : i) : ‖gram A x x‖ = ∑ y, ‖A x y‖ ^ 2 := by
  have : gram A x x = Complex.ofReal (∑ y, ‖A x y‖ ^ 2) := by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows (A : Matrix i j ℂ) {k : Type*} (f : k → i) :
    gram (A.submatrix f id) = (gram A).submatrix f f := rfl

lemma gram_mul {k : Type*} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    gram (L * A) = L * gram A * Lᴴ := by simp [gram, Matrix.mul_assoc]

lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} (h : IsUnit A) : (gram A).PosDef := by
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit h)

lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1) (A : Matrix i j ℂ) :
    (gram (L * A)).det = (gram A).det := by simp [gram_mul, h]

lemma vol_zero [DecidableEq i] {A : Matrix i i ℂ} (h : A.det = 1) : vol A = 0 := by
  simp [vol, gram, h]

/-- Eliminate below the diagonal, using rows in order of increasing rank. -/
structure Orth (r : i ↪ ℕ) (A : Matrix i j ℂ) where
  pos : (gram A).PosDef
  L : Matrix i i ℂ
  diag (x : i) : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram (L * A) x y = 0

lemma orth_exists {r : i ↪ ℕ} {A : Matrix i j ℂ} (ha : (gram A).PosDef) : Nonempty (Orth r A) := by
  let := LinearOrder.lift' r r.injective
  let : LocallyFiniteOrderBot i := ⟨fun x => {y | y < x}, fun x => {y | y ≤ x}, by simp, by simp⟩
  refine ⟨ha, LDL.lowerInv ha, ?_, fun h => LDL.isLowerTriangular_lowerInv ha h, ?_⟩
  · intro x
    let S := (gram A)ᵀ
    let := S.toNormedAddCommGroup ha.transpose
    let := S.toInnerProductSpace ha.transpose.posSemidef
    have h := congrFun (InnerProductSpace.gramSchmidt_def'' ℂ (Pi.basisFun ℂ i) x) x
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero] at h
    · simpa [LDL.lowerInv] using h.symm
    · intro y hy
      exact mul_eq_zero_of_right _
        (LDL.isLowerTriangular_lowerInv ha (show y < x from Finset.mem_Iio.mp hy))
  · intro x y h
    simp [gram_mul, ← LDL.diag_eq_lowerInv_conj, LDL.diag, h]

namespace Orth
variable {r : i ↪ ℕ} {A : Matrix i j ℂ} (O : Orth r A)

/-- Log lengths after elimination. -/
def len (x : i) : ℝ := log ‖gram (O.L * A) x x‖ / 2

lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular _ (fun _ _ h => O.tri h)]
  simp [O.diag]

lemma nz (x : i) : 0 < ‖gram (O.L * A) x x‖ := by
  classical
  have u : IsUnit O.L := by simp [isUnit_iff_isUnit_det, O.det]
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit u)).diag_pos.ne'

lemma norm (x : i) : ∑ y, ‖(O.L * A) x y‖ ^ 2 = exp (2 * O.len x) := by
  rw [len, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (O.nz x), norm_gram_apply]

lemma total [DecidableEq i] : ∑ x, O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular (gram (O.L * A)) (fun _ _ h => O.off (ne_of_lt h)), norm_prod,
    log_prod (fun x _ => (O.nz x).ne')]

/-- Sum of lengths over an initial segment. -/
lemma initial {k : Type*} [Fintype k] [DecidableEq k] (f : k → i) (hf : Function.Injective f)
    (h : ∀ x y, y ∉ Set.range f → r (f x) < r y) : ∑ x, O.len (f x) = vol (A.submatrix f id) := by
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id := by
    ext x z
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hf _ _ ?_ (fun _ => rfl)
    intro y hy
    rw [O.tri (h x y hy), zero_mul]
  let W : Orth (⟨r ∘ f, r.injective.comp hf⟩) (A.submatrix f id) := {
    pos := O.pos.submatrix hf
    L := O.L.submatrix f f
    diag _ := O.diag _
    tri := O.tri
    off := by intro x y hxy; rw [H]; exact O.off (hf.ne hxy) }
  simp [← W.total, len, W, H, gram_rows]

end Orth
end Gram

/-!
## Lift lengths on the X alphabet to the full alphabet
-/
section MoveLift

variable {r : Coord ↪ ℕ} {A : Matrix Coord Coord ℂ}

section
variable (w c : ℝ)

/-- Log-length increment from replicating a row on Z columns with factor c. -/
def toll : ℝ := log (1 + c ^ 2 * exp (2 * w)) / 2

@[simp] lemma toll_zero : toll w 0 = 0 := by simp [toll]

def corr : ℝ := -(c * exp (2 * w)) / (1 + c ^ 2 * exp (2 * w))

lemma exp_toll : exp (2 * toll w c) = 1 + c ^ 2 * exp (2 * w) := by
  rw [toll, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log]
  positivity

lemma corr_norm :
    (corr w c) ^ 2 + (corr w c * c + 1) ^ 2 * exp (2 * w)
      = exp (2 * (w - toll w c)) := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  grobner

variable (O : Orth r A)

def liftedL : Matrix Letter Letter ℂ := .fromBlocks O.L 0 (corr w c • A⁻¹) 1

lemma liftedL_mul (ha : A.det = 1) :
    liftedL w c O * fromBlocks A (c • A) 0 1 =
      fromBlocks (O.L * A) (c • (O.L * A)) (corr w c • 1) ((corr w c * c + 1) • 1) := by
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ (ha.symm ▸ isUnit_one), add_smul, mul_smul]
  exact smul_comm _ _ _

def lengths : Letter → ℝ := Sum.elim (fun i => O.len i + toll w c) (fun _ => w - toll w c)

lemma norm_lifted (ha : A.det = 1) (i : Letter) :
    ∑ j, ‖(liftedL w c O * (fromBlocks A (c • A) 0 1 : Matrix Letter Letter ℂ)) i j‖ ^ 2 *
      exp (2 * Act.logScale w j) = exp (2 * lengths w c O i) := by
  rw [liftedL_mul w c O ha, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    grobner
  | inr i =>
    simpa [Act.logScale, lengths, Matrix.one_apply, -Complex.ofReal_add, -Complex.ofReal_mul,
      apply_ite, ite_mul] using corr_norm w c

lemma total_lifted (ha : A.det = 1) : ∑ i, lengths w c O i = ∑ i : Letter, Act.logScale w i := by
  rw [Fintype.sum_sum_type (f := Act.logScale w), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total, vol_zero ha]

def liftedRank (r : Coord ↪ ℕ) : Letter → ℕ := Sum.elim r (fun _ => Finset.univ.sup r + 1)

lemma tri_lifted {h : Coord → ℝ} (hr : ∀ i j, r j < r i → h i ≤ h j) (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (i j : Letter) (hne : liftedL w c O i j ≠ 0) :
    i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h (fun _ => 0) i ≤
      Sum.elim h (fun _ => 0) j := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [liftedL, liftedRank, one_apply] at hne ⊢
  · rcases lt_trichotomy (r j) (r i) with h | h | h
    · exact Or.inr ⟨h, hr i j h⟩
    · exact Or.inl (r.injective h.symm)
    · exact (hne (O.tri h)).elim
  · refine ⟨Finset.le_sup (f := r) (Finset.mem_univ j), hc ?_ j⟩
    intro hz
    simp [corr, hz] at hne
  · exact hne

end

lemma exists_lift (a : Act K) (w c : ℝ) (h : Coord → ℝ) (r : Coord ↪ ℕ)
    (M : (K →+* ℂ) → Matrix Coord Coord ℂ) (P : (K →+* ℂ) → ℝ)
    (hmat : ∀ σ : K →+* ℂ, a.mat.map (fun x => σ x) =
      fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1) (hh : a.h = Sum.elim h (fun _ => 0)) (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hr : ∀ i j, r j < r i → h i ≤ h j) (hpred : ∀ σ (O : Orth r (M σ)), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = (∑ σ, P σ) + Module.finrank ℚ K * (∑ i, h i) * toll w c := by
  let O (σ) : Orth r (M σ) :=
    (orth_exists (gram_pos (by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one))).some
  let V : a.Vol w := {
    len σ := lengths w c (O σ)
    lo σ := liftedL w c (O σ)
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, (O σ).diag]
    tri σ i j hne := hh.symm ▸ tri_lifted w c (O σ) hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact (norm_lifted w c (O σ) (hdet σ) i).le
    total σ := total_lifted w c (O σ) (hdet σ) }
  refine ⟨V, ?_⟩
  rw [Act.Vol.pred, Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [V, lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]

/-- A rank function with the first block up front. -/
def front : Coord ↪ ℕ :=
  ((Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans finSumFinEquiv).toEmbedding.trans
    Fin.valEmbedding

lemma front_lt (i : XCoord) (j : Fin 2) : front (.inl i) < front (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt (Nat.le_add_right _ _)

/-- With second block up front. -/
def back : Coord ↪ ℕ :=
  ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans
    finSumFinEquiv)).toEmbedding.trans Fin.valEmbedding

lemma back_lt (i : XCoord) (j : Fin 2) : back (.inr j) < back (.inl i) :=
  lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)

omit [NumberField K] in
lemma det_map (M : Matrix Coord Coord (𝓞 K)) (hd : M.det = 1) (σ : K →+* ℂ) :
    (M.map (emb σ)).det = 1 := ((emb σ).map_det M).symm.trans (hd ▸ _root_.map_one (emb σ))

lemma lift_xOnly (M : Matrix Coord Coord (𝓞 K))
    (h : Coord → ℝ) (w : ℝ) (r : Coord ↪ ℕ) (P : (K →+* ℂ) → ℝ) (hdet : M.det = 1)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M.map (emb σ))), ∑ i, h i * O.len i = P σ) :
    ∃ V : (Act.xOnly M h).Vol w, V.pred = ∑ σ, P σ := by
  have hmat (σ : K →+* ℂ) : (Act.xOnly M h).mat.map (emb σ) =
      fromBlocks (M.map (emb σ)) ((0 : ℝ) • M.map (emb σ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Act.xOnly, one_apply, apply_ite (emb σ)]
  simpa using exists_lift (Act.xOnly M h) w 0 h r (fun σ => M.map (emb σ)) P
    hmat (det_map M hdet) rfl (by simp) hr hpred

end MoveLift

/-!
## Volumes via scalar graph metric
-/
section MoveGraph

variable (s : Input K) (σ : K →+* ℂ)

def linear : Matrix XCoord (Fin 2) ℂ := s.L.map (emb σ)

def C : Matrix XCoord Coord ℂ := fromCols 1 (-(linear s σ))

def Y : Matrix (Fin 2) Coord ℂ := fromCols 0 1

def H : Matrix (Fin 2) XCoord ℂ := (s.xi : ℂ)⁻¹ • (linear s σ)ᴴ

/-- Orthogonal residual of Y after eliminating C. -/
def proj : Matrix (Fin 2) Coord ℂ := Y + H s σ * C s σ

lemma xi_ne : (s.xi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.xi_pos.ne'

lemma det_gram_C : (gram (C s σ)).det = (s.xi : ℂ) ^ 2 := by
  have h : 1 + (linear s σ)ᴴ * linear s σ = (s.xi : ℂ) • 1 := s.gram_eq σ
  simp [C, gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  rw [det_one_add_mul_comm, h, det_smul, det_one, Fintype.card_fin, mul_one]

lemma vol_C : vol (C s σ) = s.j := by
  rw [vol, det_gram_C, norm_pow, Complex.norm_real, Real.norm_of_nonneg s.xi_pos.le, log_pow,
    Input.j]
  norm_num

lemma rows_cipher : (cipher s).map (emb σ) = fromRows (C s σ) Y := by
  ext (i | i) (j | j) <;> simp [cipher, C, Y, linear, one_apply, apply_ite (emb σ)]

lemma proj_eq : proj s σ = fromCols (H s σ) ((s.xi : ℂ)⁻¹ • 1) := by
  have hg : (linear s σ)ᴴ * linear s σ = (s.xi : ℂ) • 1 - 1 :=
    eq_sub_iff_add_eq'.mpr (s.gram_eq σ)
  have d : (1 : Matrix (Fin 2) (Fin 2) ℂ) - H s σ * linear s σ = (s.xi : ℂ)⁻¹ • 1 := by
    rw [H, Matrix.smul_mul, hg, smul_sub, smul_smul, inv_mul_cancel₀ (xi_ne s), one_smul,
      sub_sub_cancel]
  rw [← d]
  ext i (j | j) <;> simp [proj, Y, C, sub_eq_add_neg]

lemma orth_proj : proj s σ * (C s σ)ᴴ = 0 := by
  simp [proj_eq, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]

lemma gram_proj : gram (proj s σ) = (s.xi : ℂ)⁻¹ • 1 := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc _ (C s σ)ᴴ,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma vol_proj : vol (proj s σ) = -s.j := by
  rw [vol, gram_proj, det_smul, det_one, Fintype.card_fin, mul_one, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg s.xi_pos.le, log_pow, log_inv, Input.j]
  norm_num [neg_div]

end MoveGraph

/-!
## Costs for pure and mixed moves
-/
section MoveForward

variable (s : Input K)

lemma head_len (σ : K →+* ℂ) {A : Matrix Coord Coord ℂ}
    (O : Orth front A) (h : A.submatrix Sum.inl id = C s σ) : ∑ i, O.len (.inl i) = s.j := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  · exact (hj ⟨_, rfl⟩).elim
  exact front_lt i j

/-- Archimedean cost of the pure move. -/
public lemma exists_pure (U t : ℝ) (htu : t ≤ U) (w : ℝ) :
    ∃ V : (Act.pure s U t).Vol w, V.pred = (U - t) * finrank ℚ K * s.j := by
  have hsum : (U - t) * finrank ℚ K * s.j = ∑ _ : K →+* ℂ, (U - t) * s.j := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
    grind only
  rw [hsum]
  refine lift_xOnly _ _ w front _ (cipher_det s) ?_ ?_
  · rintro (i | i) (j | j) h <;> simp [pureH, htu]
    exact (front_lt i j).not_gt h |>.elim
  · intro σ O
    have h := O.total
    rw [vol_zero (det_map _ (cipher_det s) σ), Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type]
    simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      ← head_len s σ O (by rw [rows_cipher]; rfl)]
    rw [eq_neg_of_add_eq_zero_right h, mul_neg, ← sub_eq_add_neg, sub_mul]

variable (v : FinPlace K) (σ : K →+* ℂ)

def basisA : Matrix Coord Coord ℂ := (cipherFlag s v).map (emb σ)

lemma basisA_det : (basisA s v σ).det = 1 := det_map _ (cipherFlag_det s v) σ

lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = C s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, C, linear, one_apply, apply_ite (emb σ)]

def seg : XCoord ⊕ Unit → Coord := Sum.map id (fun _ => 0)

theorem seg_injective : Function.Injective seg :=
  Function.injective_id.sumMap (Function.injective_of_subsingleton _)

theorem seg_lt (i : XCoord ⊕ Unit) (j : Coord) (h : j ∉ Set.range seg) :
    front (seg i) < front j := by
  obtain j | j := j
  · exact (h ⟨.inl j, rfl⟩).elim
  obtain i | i := i
  · exact front_lt i j
  fin_cases j
  · exact (h ⟨.inr (), rfl⟩).elim
  exact Nat.lt_succ_self _

def α : Fin 2 → ℂ := fun i => (s.flag v).α i

def flg : Matrix Unit (Fin 2) ℂ := .of (fun _ => α s v)

lemma seg_rows : (basisA s v σ).submatrix seg id = fromRows (C s σ) (flg s v * Y) := by
  ext (i | _) j
  · exact congrFun (congrFun (basisA_head s v σ) i) j
  · obtain j | j := j <;>
      simp [basisA, cipherFlag, seg, Y, flg, α]

lemma seg_det :
    (gram ((basisA s v σ).submatrix seg id)).det =
      ((s.xi * (((s.flag v).α 0 : ℝ) ^ 2 + ((s.flag v).α 1 : ℝ) ^ 2) : ℝ) : ℂ) := by
  let L : Matrix (XCoord ⊕ Unit) (XCoord ⊕ Unit) ℂ := fromBlocks 1 0 (flg s v * H s σ) 1
  have hd : L.det = 1 := by simp [L]
  have he : L * fromRows (C s σ) (flg s v * Y) = fromRows (C s σ) (flg s v * proj s σ) := by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  rw [seg_rows, ← det_gram_mul hd, he, gram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show flg s v * proj s σ * (C s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, det_unique (n := Unit)]
  have hne := xi_ne s
  simp only [flg, α, Matrix.smul_apply, Matrix.mul_apply, of_apply, conjTranspose_apply,
    star_intCast, Fin.sum_univ_two, smul_eq_mul]
  push_cast
  rw [sq (s.xi : ℂ), mul_assoc, mul_inv_cancel_left₀ hne]
  grind only

lemma seg_len (O : Orth front (basisA s v σ)) :
    (∑ i, O.len (.inl i)) + O.len (.inr 0) = s.j / 2 + s.S v := by
  have hlen := O.initial seg seg_injective seg_lt
  have hq := (s.flag v).α_sq_pos
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun _ : Unit => _), vol, seg_det,
    Complex.norm_real, Real.norm_of_nonneg (mul_pos s.xi_pos hq).le,
    log_mul s.xi_pos.ne' hq.ne', add_div, ← Input.j, ← Flag.penalty, ← Input.S] at hlen
  exact hlen

lemma pred_flag (U t : ℝ) (O : Orth front (basisA s v σ)) :
    ∑ i, flagH s U t v i * O.len i = (U - t) * s.j + (s.flag v).w * s.S v := by
  have h := O.total
  rw [vol_zero (basisA_det s v σ), Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  linear_combination (norm := grobner)
    (t - (s.flag v).w / 2) * h +
    (U - t - (s.flag v).w / 2) * head_len s σ O (basisA_head s v σ) +
    (s.flag v).w * seg_len s v σ O

lemma flagH_front {U t : ℝ} (h : t + (s.flag v).w / 2 ≤ U)
    (i j : Coord) (hij : front j < front i) : flagH s U t v i ≤ flagH s U t v j := by
  have hw := div_nonneg (s.flag v).w_nonneg zero_le_two
  have hle := (sub_le_self t hw).trans (le_add_of_nonneg_right hw)
  rcases i with i | i <;> rcases j with j | j
  · exact le_rfl
  · exact (front_lt i j).not_gt hij |>.elim
  · fin_cases i
    · exact h
    · exact hle.trans h
  · have hji : j < i := Nat.lt_of_add_lt_add_left hij
    obtain ⟨rfl,rfl⟩ := (show ∀ i j : Fin 2, j < i → i = 1 ∧ j = 0 by decide) i j hji
    exact hle

lemma exists_mix (U t : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2) (hu : t + (s.flag v).w / 2 ≤ U) (w : ℝ) :
    ∃ V : (Act.mix s U t v).Vol w,
      V.pred = (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v +
        finrank ℚ K * (∑ i, flagH s U t v i) * toll w 1 := by
  have hsum : (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v =
      ∑ _ : K →+* ℂ, ((U - t) * s.j + (s.flag v).w * s.S v) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
    grind only
  rw [hsum]
  refine exists_lift _ w 1 _ front (basisA s v) _ ?_ (basisA_det s v) rfl ?_
    (flagH_front s v hu) (fun σ => pred_flag s v σ U t)
  · intro σ
    change (Act.mix s U t v).mat.map (emb σ) = _
    ext (i | i) (j | j) <;> simp [Act.mix, basisA, one_apply, apply_ite (emb σ)]
  · exact fun _ i => (Act.mix_h_mem s v ht hu (.inl i)).1

lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num)
  have h'' := tendsto_exp_atBot.comp (h'.const_mul_atBot (show (0 : ℝ) < 2 by norm_num))
  simpa [toll, Function.comp_def] using ((h''.const_add 1).log (by simp)).div_const 2

/-- Archimedean cost of the mixed move for sufficiently large width steps. -/
public lemma eventually_mix (U t ε : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε := by
  filter_upwards [(tendsto_toll.const_mul
      (finrank ℚ K * ∑ i, flagH s U t v i)).eventually
        (ge_mem_nhds (a := ε) (by simpa using he))] with D hD
  obtain ⟨V, hV⟩ := exists_mix s v U t ht hu (-2 * log D)
  exact ⟨V, hV.trans_le (by gcongr)⟩

end MoveForward

/-!
## Negative move
-/
section MoveBackward

variable (s : Input K)

def shearCol (n : ℕ) : Matrix XCoord (Fin 2) (𝓞 K) := fromRows 0 ((n - 1 : 𝓞 K) • 1)

variable (n : ℕ) (B : Matrix (Fin 2) BaseRows (𝓞 K))

def backward : Matrix Coord Coord (𝓞 K) :=
  fromBlocks 1 (shearCol n) (fromCols B 1) ((n : 𝓞 K) • 1) * cipher s

lemma backward_det : (backward s n B).det = 1 := by
  simp [backward, shearCol, fromCols_mul_fromRows, sub_smul, cipher_det]

def negativeMove (hn : 0 < n) : Trans s where
  N := n
  pos := hn
  A := fromCols B 1
  mat := backward s n B
  unit := by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one
  row i := by
    funext j
    simp [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm, one_apply]

variable (σ : K →+* ℂ)

/-- Last two rows. -/
def sent : Matrix (Fin 2) Coord ℂ := ((backward s n B).map (emb σ)).submatrix Sum.inr id

lemma sent_eq : sent s n B σ = (n : ℂ) • Y + fromCols (B.map (emb σ)) 1 * C s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher]
  rw [fromBlocks_map, fromBlocks_mul_fromRows, fromCols_map,
    Matrix.map_smulₛₗ _ (emb σ) _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) (by simp), Matrix.smul_mul, Matrix.one_mul]
  exact (add_comm _ _)

lemma sent_pos : (gram (sent s n B σ)).PosDef := by
  rw [sent, gram_rows]
  refine (gram_pos ?_).submatrix Sum.inr_injective
  simp [isUnit_iff_isUnit_det, det_map _ (backward_det s n B)]

lemma pred_negative (U t : ℝ) (O : Orth back ((backward s n B).map (emb σ))) :
    ∑ i, pureH (-U) (-t) i * O.len i = (U - t) * vol (sent s n B σ) := by
  have h := O.total
  rw [vol_zero (det_map _ (backward_det s n B) σ), Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  · simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left h, neg_mul_neg, neg_mul, ← sub_eq_add_neg, sub_mul]
  · rintro i (j | j) hj
    · exact back_lt j i
    · exact (hj ⟨j, rfl⟩).elim

lemma H_star (i : Fin 2) (j : XCoord) : H s (star σ) i j = conj (H s σ i j) := by
  simp [H, linear, emb]

lemma H_dummy (i j : Fin 2) : H s σ i (.inr j) = 0 := by
  simp [H, linear, s.Ldummy]

lemma approx_sent :
    ∃ b : ℕ → Matrix (Fin 2) BaseRows (𝓞 K), ∀ σ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • sent s n (b n) σ) atTop (𝓝 (proj s σ)) := by
  choose x hx using fun i j =>
    ArchApprox.approximate (fun σ => H s σ i (.inl j)) (fun σ => H_star s σ i (.inl j))
  let b (n : ℕ) := Matrix.of (fun i j => x i j n)
  refine ⟨b, fun σ => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • fromCols ((b n).map (emb σ)) 1) atTop (𝓝 (H s σ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr ?_)
    rintro (j | j)
    · exact hx i j σ
    · simp only [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
      have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
      simpa only [zero_mul] using ht.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hc : Continuous (fun M : Matrix _ _ ℂ => Y + M * C s σ) :=
    continuous_const.add (continuous_id.matrix_mul continuous_const)
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), Matrix.smul_mul]

lemma continuousAt_vol {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) : ContinuousAt vol A := by
  have hc : Continuous (fun M : Matrix i j ℂ => ‖(gram M).det‖) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm
  exact (hc.continuousAt.log (norm_ne_zero_iff.mpr h)).div_const _

lemma vol_smul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    vol (z • A) = vol A + Fintype.card i * log ‖z‖ := by
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
      (norm_ne_zero_iff.mpr h), log_pow, log_pow, vol]
  push_cast
  grobner

lemma exists_sent_le (u ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ B,
      ∑ σ, u * vol (sent s n B σ) ≤
        u * finrank ℚ K * (2 * log n - s.j) + ε := by
  obtain ⟨b, hb⟩ := approx_sent s
  have ht (σ) : Tendsto (fun n : ℕ => vol (sent s n (b n) σ) - 2 * log n)
      atTop (𝓝 (-s.j)) := by
    rw [← vol_proj s σ]
    have hne : (gram (proj s σ)).det ≠ 0 := by simp [gram_proj, xi_ne s]
    refine ((continuousAt_vol hne).tendsto.comp (hb σ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,
      vol_smul (sent_pos s n (b n) σ).det_pos.ne' _
        (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
    simp [sub_eq_add_neg]
  have hsum := (tendsto_finsetSum Finset.univ (fun σ _ => ht σ)).const_mul u
  obtain ⟨n, hn, hk⟩ := ((eventually_gt_atTop 0).and
    (hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  refine ⟨n, hn, b n, ?_⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul] at hk
  rw [← Finset.mul_sum]
  linear_combination (norm := grind only) hk

/-- Archimedean cost of the negative move. -/
public lemma exists_neg (U t ε : ℝ) (htu : t ≤ U) (he : 0 < ε) :
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U - t) * finrank ℚ K * (2 * log T.N - s.j) + ε := by
  obtain ⟨n, hn, B, hB⟩ := exists_sent_le s (U - t) ε he
  refine ⟨negativeMove s n B hn, fun w => ?_⟩
  have hr (i j) (h : back j < back i) : pureH (-U) (-t) i ≤ pureH (-U) (-t) j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [pureH, htu]
    exact (back_lt j i).not_gt h |>.elim
  obtain ⟨V, hV⟩ := lift_xOnly _ _ w back _ (backward_det s n B) hr
    (fun σ => pred_negative s n B σ U t)
  exact ⟨V, hV.trans_le hB⟩

end MoveBackward

end GS

end OAI.NumberTheory.Beal.Calibration
