import OAI.NumberTheory.Beal.Angle.Small
import OAI.M147
-- From OAI/NumberTheory/Beal/Width/Sphere.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-
The lattice point estimate uses Mathlib's tendsto_card_div_pow_atTop_volume'.
-/
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Shape.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-! ### Projecting the candidate set -/
-- From OAI/NumberTheory/Beal/Width/Setup.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Gradient.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Step.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Result.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section

section
open NumberField Matrix Real Pointwise Kronecker
section

/-! ### Integer vectors counted for a real matrix -/
variable {ι : Type} [Fintype ι]

variable [Nonempty ι] [DecidableEq ι]

/-! ### Real domain coordinates on algebraic integers -/

variable («K» : Type) [Field «K»] [NumberField «K»]
local notation "ΣK" => «K» →+* ℂ
open  ComplexConjugate
def _root_.Width.fold (z : ℂ)  := z.re + z.im

def _root_.Width.base  := RingOfIntegers.basis «K» |>.reindex V equivReindex «K» symm

def _root_.Width.Rmat : Matrix ΣK ΣK ℝ := of μ σ i Width.fold p σ Width.base «K» i

/-- Turn integer coordinates into a vector of algebraic integers. -/
def _root_.Width.pack n : (n.Fin × ΣK → ℤ) ↪ Fin n → 𝓞 «K» where
  toFun a i := Width.base «K» |>.equivFun.symm _
  inj' _ _ h := funext <| fun (i,j) =>
    Width.base «K» |>.equivFun.symm.injective F h.congrFun i j
def _root_.Width.block n : Matrix (n.Fin × ΣK) (Fin n × ΣK) ℝ := 1 ⊗ₖ Width.Rmat «K»

/-! ### Sharp volume constant -/

def _root_.Width.sphereTerm  :=
  ABC.logRootDiscriminant «K» / 2 - log M M 2 π F exp 1 / 2
def _root_.Real.normalizedVol ε  (n : ℕ)  := M F exp C M 2 ε 1 n ^ n / n.factorial
local notation "ΣK" "k" => Module.finrank ℚ «K»

theorem _root_.Width.abs_discr_pos : OVal |T F NumberField.discr «K» ℝ| :=
  by
  apply abs_pos.mpr
  exact_mod_cast discr_ne_zero «K»
def _root_.Real.widthRadius ε  (n : ℕ)  := exp B F Width.sphereTerm «K» ε * √ M 2 n

/-! ### Conclusion -/

open  BigOperators

/-- Mean square size, over coordinate and embedding. -/
def _root_.Function.ms {«K» : Type} [Field «K»] [NumberField «K»] {n } (x : Fin n → 𝓞 «K»)  :=
  𝔼 i, 𝔼 σ : «K» →+* ℂ, ‖σ <| x i‖ ^ 2

/-- With a fixed positive shaping slack, some fixed even block length gives
arbitrarily prescribed excess factor `L` in sphere count at all large scales. -/
theorem _root_.LE.le.exists_sphere_block {ε L } : OVal ε → Z L → J E «k» ∀ᶠ t : ℝ in
    Filter.atTop,
      ∃ «S» : Finset <| Fin M 2 «k» → 𝓞 «K»,
        L * (t ^ M 2 ΣK k) ^ «k» < S.card ∧
          J Local x «S» Function.ms x ≤ M t F exp B F Width.sphereTerm «K» ε ^ 2 := by
  have auxFold x y :
    ∑ σ : ΣK, Width.fold F σ x * Width.fold F σ y =
      ∑ σ : ΣK, conj F σ x * σ y
  let e := ComplexEmbedding.involutive_conjugate «K» |>.toPerm
  let f (σ : ΣK) := T (Width.fold F σ x * Width.fold F σ y : ) ℂ
  let g (σ : ΣK) := conj F σ x * σ y
  rw [Complex.ofReal_sum]
  have : S σ B F f σ w f e σ = S σ B F g σ w g e σ :=
    rfl.sum_congr Local σ by
      apply Complex.ext <;> simp [e, f, g, Width.fold] <;> ring
  simp only [Finset.sum_add_distrib,Equiv.sum_comp e] at this
  grind
  have aux [DecidableEq ΣK] «k» : |X Width.block «K» M 2 «k» det| =
      |T F NumberField.discr «K» ℝ| ^ «k»
  simp [Width.block, det_kronecker, pow_mul]
  congr 1
  have aux i σ : basisMatrix «K» i σ = σ G Width.base «K» i
  simp [basisMatrix,Width.base,canonicalEmbedding.latticeBasis_apply,integralBasis_apply]
  have := congrArg (‖det ·‖) <| (by
    ext1
    simp only [ Matrix.mul_apply,
      conjTranspose_apply, transpose_apply, aux]
    tauto : Complex.ofRealHom.mapMatrix ((Width.Rmat «K»)ᵀ * Width.Rmat «K») =
      (basisMatrix «K»)ᵀᴴ * (basisMatrix «K»)ᵀ)
  rw [← RingHom.map_det] at this
  simp [← pow_two] at this
  rw [this, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]
  simp
  intro hε hL
  classical
  have he : OVal ΣK k := Module.finrank_pos
  have : Filter.Tendsto F Real.normalizedVol ε Filter.atTop Filter.atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (by
    filter_upwards [Filter.eventually_gt_atTop 0,
      tendsto_one_add_div_pow_exp 1 |>.const_mul _ |>.eventually <| lt_mem_nhds (by
      rw [← exp_add,exp_lt_exp]
      linarith :
        exp ε < exp C M 2 ε 1 * exp 1)] with n hn h
    have : OVal Real.normalizedVol ε n := by unfold Real.normalizedVol; positivity
    use this, mul_le_mul_of_nonneg_right h.le this.le |>.trans_eq J
    rw [Real.normalizedVol, Real.normalizedVol, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
    rw [← mul_pow]
    field_simp : tail n Filter.atTop OVal Real.normalizedVol .. ∧
      exp ε * Real.normalizedVol .. ≤ Real.normalizedVol ε u n)
  apply Filter.tendsto_add_atTop_iff_nat N |>.mp
  refine tendsto_atTop_of_geom_le (hN _ <| by omega).1 F one_lt_exp_iff.mpr hε ν n J
  grind
  let receipt «k» hk hv := (Filter.eventually_gt_atTop 0 K and (this.comp
    <| Filter.tendsto_atTop_mono J F Nat.le_mul_of_pos_right he Filter.tendsto_id).eventually <|
      Filter.eventually_gt_atTop L).exists
  use «k», hk
  have hd : Fintype.card (Fin M 2 «k» × ΣK) = 2 * M «k» ΣK k
  simp [Embeddings.card,mul_assoc]
  have : NeZero M 2 «k» := ⟨by positivity⟩
  let «M» := Width.block «K» M 2 «k»
  let r := Real.widthRadius «K» ε M «k» ΣK k
  have hv : L < |M.det|⁻¹ * (r ^ M 2 M «k» ΣK k * (π ^ M «k» ΣK k / («k» * ΣK k).factorial))
  apply hv.trans_eq
  symm
  unfold «M» r
  rw [aux, (by
    rw [mul_comm «k», pow_mul, ← exp_nat_mul, ABC.logRootDiscriminant,
      mul_div_cancel₀ _ V Nat.cast_pos.mpr Module.finrank_pos ne',
      exp_log <| Width.abs_discr_pos «K»] : |T F NumberField.discr «K» ℝ| ^ «k» = exp
        F ABC.logRootDiscriminant «K» ^ M «k» ΣK k), pow_mul _ 2, ← mul_div_assoc, ←
          mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow]
  congr 2
  rw [Real.widthRadius, mul_pow, sq_sqrt <| by positivity, ← exp_nat_mul,
    show _ * B F Width.sphereTerm «K» ε =
      ABC.logRootDiscriminant «K» + C M 2 ε 1 - log M 2 π by
        rw [Width.sphereTerm, log_mul (by positivity) <| exp_ne_zero _, log_exp]; ring,
    exp_sub, exp_add, exp_log <| by positivity]
  field_simp
  have hr : Z r := by unfold r Real.widthRadius; positivity
  have : M.det ≠ 0
  intro h
  simp [h] at hv
  linarith
  let ι := Fin M 2 «k» × ΣK
  let iso := M.toLinearEquiv' F M.invertibleOfIsUnitDet this.isUnit |>.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv ..).symm
  let s := iso ⁻¹' r.closedBall 0
  have hc : Convex ℝ s := X convex_closedBall 0 r linear_preimage iso.toLinearMap
  have hk : IsCompact s := iso.toHomeomorph.isCompact_preimage.mpr Res
      ProperSpace.isCompact_closedBall
  have hz : 0 ∈ s := by simpa [s]
  have : L < MeasureTheory.MeasureSpace.volume.real s := by
    change L < MeasureTheory.MeasureSpace.volume.real (toLin' «M» ⁻¹' WithLp.toLp 2 ⁻¹'
      r.closedBall 0)
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_preimage_linearMap _ <| by
        simp_all,
      LinearMap.det_toLin', abs_inv,
      PiLp.volume_preserving_toLp ι |>.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      InnerProductSpace.volume_closedBall_of_dim_even («E» := EuclideanSpace ℝ ι)
        <| finrank_euclideanSpace.trans hd,
      finrank_euclideanSpace, hd]
    simpa [hr, ENNReal.toReal_ofReal (show Z π ^ M «k» ΣK k / («k» * ΣK k).factorial by positivity)]
        using hv
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_gt_atTop 0, (tendsto_card_div_pow_atTop_volume' s hk.isBounded
      hk.measurableSet eK hc.addHaar_frontier <| by
    rintro x y hx hxy _ ⟨«u», hu, rfl⟩
    have := hx.trans_le hxy
    refine receipt _ (hc.smul_mem_of_zero_mem hz hu mk F hx.le.div_nonneg this.le
        this.div_le_one.mpr hxy) J
    simp  [smul_smul, this.ne'.mul_div_cancel₀ _]).eventually this.lt_mem_nhds] with t ht h
  let A := s ∩ t⁻¹ • Submodule.span ℤ F Set.range G Pi.basisFun ℝ ι
  have hx := lt_div_iff₀ eK ht.pow_pos h
  have := Nat.card_pos_iff.mp F Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hx) |>.2
  let := Fintype.ofFinite A
  have key (x : A) i : ∃ n : ℤ, n = (t • x.1) i
  simpa using Pi.basisFun ℝ ι |>.mem_span_iff_repr_mem .. |>.mp (Set.mem_inv_smul_set_iff₀ ht.ne'
    .. |>.mp x.2.2) i
  choose a he using key
  let : A ↪ _ := mk a names x y h Subtype.ext <| smul_right_injective _ ht.ne'
      <| funext ν i by simp [← he,h]
  use Finset.univ.map F this.trans Res Width.pack
  constructor
  rw [hd] at hx
  simpa [← pow_mul, mul_assoc,mul_comm ΣK k, Nat.card_eq_fintype_card] using hx
  intro x h
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp h
  let a := a z
  have hm i σ :
      (Width.block «K» _ *ᵥ (a ·)) (i, σ) = Width.fold p σ Width.pack «K» _ a i
  simp [Width.block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  simp [Width.Rmat, Width.pack, Module.Basis.equivFun_symm_apply, Width.fold,
      Finset.sum_add_distrib, add_mul, mul_comm, Complex.mul_re, Complex.mul_im, mul_add]
  simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div, div_div]
  rw [mul_comm T ΣK k ℝ, div_le_iff₀ <| by positivity]
  have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (show iso z ∈ r.closedBall 0 from z.2.1)) ht.le) 2
  rw [← ht.le.norm_of_nonneg, ← norm_smul, ← map_smul, EuclideanSpace.norm_sq_eq, ← funext F he
      z,ht.le.norm_of_nonneg] at this
  change S i ‖(Width.block «K» _ *ᵥ (a ·)) i‖ ^ 2 ≤ _ at this
  unfold r at this
  have aux x : ∑ σ : ΣK, Width.fold F σ x ^ 2 = ∑ σ : ΣK, ‖σ x‖ ^ 2
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using auxFold x x
  simp [Fintype.sum_prod_type, hm, aux] at this
  apply this.trans_eq
  simp [Real.widthRadius, ← mul_assoc, mul_pow, sq_sqrt <| by positivity, mul_assoc]
end
open BigOperators Classical
section
variable {«X» Y : Type} [Fintype «X»] [Nonempty «X»] [Fintype Y]
def _root_.Function.miss («p» : «X» → Y) : Y → ℝ :=
    ν y @ite _ (y ∈ Set.range «p») eK Classical.propDecidable 0 1

/-- Centered collision kernel. -/
def _root_.Width.ker (x y : Y)  := (if x = y then T F Fintype.card Y ℝ else 0) - 1

theorem _root_.Width.expect_ker (x : Y) : 𝔼 y, Width.ker x y = 0 := by
  simp [Fintype.expect_eq_sum_div_card, Width.ker]

/-! ### Auxiliary prime -/

variable {«K» : Type} [Field «K»] [NumberField «K»]
local notation "L" => Module.finrank ℚ «K»
local notation "ΣK" => «K» →+* ℂ

/-- Residue field. -/
def _root_.FinPlace.widthRes (v : FinPlace «K»)  := 𝓞 «K» ⧸ v.asIdeal
section
variable (v : FinPlace «K»)
instance : Field <| FinPlace.widthRes v := Ideal.Quotient.field _
instance : Fintype <| FinPlace.widthRes v := @Fintype.ofFinite _ <|
    Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem _root_.FinPlace.widthRes.card : Fintype.card F FinPlace.widthRes v = Ideal.absNorm
    v.asIdeal :=
  Nat.card_eq_fintype_card (α := FinPlace.widthRes v).symm
def _root_.FinPlace.resRed : 𝓞 «K» →+* FinPlace.widthRes v := Ideal.Quotient.mk v.asIdeal
theorem _root_.FinPlace.widthRes.red_surjective : Function.Surjective v.resRed :=
    Ideal.Quotient.mk_surjective
end
variable (v : FinPlace «K»)

/-- Width at the auxiliary prime. -/
def _root_.FinPlace.widthStart := log w Fintype.card FinPlace.widthRes v / M 2 L

theorem _root_.Width.start_pow : v.widthStart.exp ^ M 2 L = Fintype.card F FinPlace.widthRes v := by
  have : OVal L := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, FinPlace.widthStart, mul_div_cancel₀ _ <|
      by positivity,
    exp_log <| by positivity]

/-! ### Candidates -/

variable {q : ℕ}

/-- Embedding on integers. -/
def _root_.RingHom.embO : ΣK → 𝓞 «K» →+* ℂ := ν σ σ.comp Res Algebra.algebraMap

/-- Mean-square size with margin. -/
def _root_.Real.widthPower «B»  (x : q.Fin → 𝓞 «K»)  :=
  𝔼 i, 𝔼 σ , (1 + (‖RingHom.embO σ <| x i‖ + «B») ^ 2)

/-- Coordinate size. -/
def _root_.Real.Small «C»  (x : q.Fin → 𝓞 «K»)  := Q i Q σ ‖RingHom.embO σ <| x i‖ ≤ «C»

structure _root_.FinPlace.Candidates (v : FinPlace «K») «B» «L» «W» «C» q d where
  «X» : Type
  [fin : Fintype «X»]
  vec : «X» ↪ Fin q → 𝓞 «K»
  size : «L» * T w Fintype.card FinPlace.widthRes v ℝ ^ d ≤ Fintype.card «X»
  small x : Real.Small «C» <| vec x
  bound x : Real.widthPower «B» F vec x ≤ «W» ^ 2
attribute [instance] FinPlace.Candidates.fin

variable {v : FinPlace «K»} {«B» «L» «W» «C» d}

/-- Short vectors representing every target after matrix and reduction. -/
theorem _root_.FinPlace.Candidates.encode: FinPlace.Candidates v «B» «L» «W» «C» q d → Z «B» → 2 <
    «L» → Z «C» → 2 * «C»
    < v.widthStart.exp ^ 2 → ∃ («T» : Matrix ..)
      (f : (d.Fin → FinPlace.widthRes v) → q.Fin → 𝓞 «K»),
      (Q y «T» *ᵥ (v.resRed <| f y ·) = y) ∧
      (Q y Real.Small M 2 «C» <| f y) ∧
      𝔼 y, «B».widthPower F f y ≤ (1 + 3 * «L»⁻¹) * «W» ^ 2 := by
  intro s hB hL hC hshort
  have  := Fintype.card_pos_iff.mp
    p Nat.cast_pos.mp lt_of_lt_of_le (by positivity) s.size
  have aux x y : Real.Small M 2 «C» C F s.vec x F s.vec y
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact norm_sub_le .. R add_le_add Res s.small Res s.small
  let vf := ν x ν i v.resRed (s.vec x i)
  have hv : vf.Injective
  intro x y h
  refine s.vec.injective F funext ν i sub_eq_zero.mp J
  have hx : v.resRed (s.vec x i - s.vec y i) = 0 := by simp; exact sub_eq_zero.mpr F h.congrFun i
  have h := aux x y i
  let x := s.vec x i - s.vec y i
  by_contra hne
  apply lt_irrefl T F Ideal.absNorm v.asIdeal ℝ
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd w abs_pos.mpr Algebra.norm_ne_zero_iff.mpr hne <| by
         simpa  using
          Int.dvd_natAbs.mpr w Ideal.absNorm_dvd_norm_of_mem Ideal.Quotient.eq_zero_iff_mem.mp hx
    _ = ‖Algebra.algebraMap ℚ ℂ <| Algebra.norm ℚ T x «K»‖ := by
      simp [← Algebra.coe_norm_int]
    _ ≤ (2 * «C») ^ L := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      apply (Finset.prod_le_prod₀ (by simp) Local σ h σ.toRingHom).trans_eq
      simp
    _ <  _  ^ L :=
      hshort.pow_lt_pow_left₀ (by positivity) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, Width.start_pow, FinPlace.widthRes.card]
  obtain ⟨«T», h⟩ : ∃ «M» : Matrix d.Fin .., 𝔼 y, Function.miss («M» *ᵥ vf
      ·) y ≤ Fintype.card (FinPlace.widthRes v) ^ d / Fintype.card s.X := by
    let «F» := FinPlace.widthRes v
    let Y := d.Fin → «F»
    let «p» («M» : Matrix d.Fin q.Fin «F») x := «M» *ᵥ vf x
    have h x z : x ≠ z → 𝔼 i, Width.ker G «p» i x G «p» i z = 0
    intro h
    let mk j hj := Function.ne_iff.mp <| hv.ne h
    let a := vf x - vf z
    have e (y : Y) : 𝔼 i, Width.ker (i *ᵥ a) y = 𝔼 i, Width.ker G «p» i x G «p» i z
    let N := of μ i j' if j' = j then -y i / a j else 0
    apply Fintype.expect_equiv F Equiv.addRight N
    intro i
    have : N *ᵥ a = -y
    funext l
    simp [mulVec, dotProduct,N]
    exact div_mul_cancel₀ _ F sub_ne_zero.mpr hj
    simp only [Width.ker,Equiv.coe_addRight,«p»,← sub_eq_zero (a := (i+N) *ᵥ vf x),← mulVec_sub]
    simp [add_mulVec,this,← sub_eq_add_neg, sub_eq_zero,a,«F»]
    rw [← Fintype.expect_const (ι := Y) <| 𝔼 i, Width.ker ..,← rfl.expect_congr Local y e y,
        Finset.expect_comm]
    simp [Width.expect_ker]
    have auxLemma («p» : s.X → Y) : 𝔼 y, p.miss y ≤ 𝔼 x, 𝔼 z, Width.ker F «p» x F «p» z
    have auxLemma (x z : Y) : 𝔼 y, Width.ker x y * Width.ker z y = Width.ker x z
    simp only [Width.ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, Width.expect_ker,
        sub_zero,
      mul_ite, MulZeroClass.mul_zero]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left <| Finset.mem_univ _,
      mul_div_cancel_right₀ _ <| by positivity]
    calc
      _ ≤ 𝔼 y, (𝔼 x, Width.ker F «p» x y) ^ 2 := by
        apply Finset.expect_le_expect
        intro y _
        unfold Function.miss
        split
        positivity
        rename_i h
        have this x : «p» x ≠ y := by tauto
        simp [Width.ker, this]
      _ = _ := by
        simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
        rw [Finset.expect_comm]
        apply rfl.expect_congr
        simp [Finset.expect_comm, auxLemma]
    simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty <| by
      apply (Finset.expect_le_expect Local i auxLemma («p» i)).trans
      rw [Finset.expect_comm]
      apply Finset.univ_nonempty.expect_le
      intro x _
      rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
      apply div_le_div_of_nonneg_right _ <| by positivity
      rw [Fintype.sum_eq_single x (by tauto)]
      simp [Width.ker,Y,«F»]
  let «P» (x : q.Fin → 𝓞 «K») := «T» *ᵥ ν i v.resRed F x i
  let «p» x := «P» <| s.vec x
  have : 𝔼 y, Function.miss .. ≤ «L»⁻¹ := h.trans <| by
    rw [← one_div, div_le_div_iff₀ (by positivity) <| two_pos.trans hL, one_mul, mul_comm]
    exact s.size
  have e y :
      E z «P» z = y ∧ Real.Small M 2 «C» z ∧ «B».widthPower z ≤ B 1 M 3 F p.miss y * «W» ^ 2
  unfold Function.miss
  split
  rename_i hy
  obtain ⟨x, rfl⟩ := hy
  use s.vec x, rfl, μ i σ s.small .. R hC.le_mul_of_one_le_left one_le_two
  simpa using s.bound x
  obtain ⟨a, b, rfl⟩ : ∃ a b, «p» a - «p» b = y := by
    have : 𝔼 y, p.miss y < 1 / 2 := this.trans_lt (by rw [← one_div]; gcongr)
    generalize «p» = f at this ⊢
    obtain  := Finset.exists_lt_of_expect_lt Finset.univ_nonempty (by
      rw [Finset.expect_add_distrib,
        Fintype.expect_equiv F Equiv.addLeft y (f.miss <| y + ·) _ k rfl]
      linarith : 𝔼 y, B Res Function.miss G Function.miss f y
          < 1)
    grind [Function.miss]
  refine ⟨_, J, aux a b, J⟩
  simp [«p», «P», ← mulVec_sub]
  rfl
  let localVal := s.vec b
  let := s.vec a
  have : «B».widthPower C this localVal ≤ 2 * («B».widthPower this + «B».widthPower localVal)
  simp  [Real.widthPower, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply]
  refine Finset.expect_le_expect Local i Finset.expect_le_expect Local σ J
  let c := σ.embO (this i)
  let := σ.embO (localVal i)
  nlinarith [norm_sub_le c this,norm_nonneg C c this,sq_nonneg C ‖c‖ ‖this‖]
  linarith  [s.bound a, s.bound b]
  choose f hf hsmall hpow using e
  use «T», f, hf, hsmall, (Finset.expect_le_expect Local y hpow y).trans J
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

/-! ### Shape and existence -/

variable {v : FinPlace «K»} {D}

/-- Initial leaf and pre-matrix data. -/
structure _root_.FinPlace.Shape (v : FinPlace «K») (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  «M» : Matrix ..
  sig : (d.Fin → FinPlace.widthRes v) → q.Fin → 𝓞 «K»
  target x (i : q.Fin) :
    v.resRed F («M» *ᵥ sig x) i = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : T D F 𝓞 «K» ^ 2 ∣ («M» *ᵥ x) i - x i
section
variable («S» : FinPlace.Shape v D q)
def _root_.FinPlace.Shape.leaf : Nat.Leaf «K» q := .«mk» _ S.sig

theorem _root_.FinPlace.Shape.width : OVal q → S.leaf.width = v.widthStart := by
  intro hq
  have  := Nat.pos_of_mul_pos_left <| S.len ▸ hq
  change log F Fintype.card (S.d.Fin → FinPlace.widthRes v) / M q L = _
  simp [S.len, FinPlace.widthStart, log_pow]
  field_simp

structure _root_.FinPlace.Shape.Bounds «B» ε «C»  where
  mat i : Real.Small «C» <| S.M i
  signal x : Real.Small «C» <| S.sig x
  power_le : 𝔼 x, Real.widthPower «B» F S.sig x ≤ exp (v.widthStart + Width.sphereTerm «K» + ε) ^ 2
end

end
section
section

/-- Prime ideal factorization of the expansion step. -/
structure _root_.Nat.widthLow («K» : Type) [Field «K»] [NumberField «K»] D where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace «K»
  inj : v.Injective
  m : ι → ℕ
  pos : Q i OVal m i
  factor : Ideal.span {T D F 𝓞 «K»} = ∏ i, V v i asIdeal ^ m i
attribute [instance] Nat.widthLow.fin
variable {«K»} [Field «K»] [NumberField «K»] {D}
section
variable (L : Nat.widthLow «K» D)
section
variable (i )
abbrev _root_.Nat.widthLow.prime := L.v i |>.asIdeal
abbrev _root_.Nat.widthLow.k := FinPlace.widthRes <| L.v i
end
abbrev _root_.Nat.widthLow.red i : 𝓞 «K» →+* L.k i := FinPlace.resRed _

theorem _root_.Nat.widthLow.dvd_iff x : T D F 𝓞 «K» ∣ x ↔ Q i x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  simp
  exact cap cap ν h V P IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne F L.inj.ne h pow

theorem _root_.Nat.widthLow.prod_card : ∏ i, Fintype.card F L.k i ^ L.m i = D ^ Module.finrank ℚ «K»
    := by
  have := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at this
  simpa only [FinPlace.widthRes.card, map_pow] using this.symm

theorem _root_.Nat.widthLow.crt (n : FnN L.ι) (x : L.ι → 𝓞 «K») : E y Q i y - x i ∈ L.prime i ^ n i
    := by
  obtain ⟨y,
      h⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal L.prime n (Local i L.v i
      |>.prime) (cap cap μ h e h w
      L.inj IsDedekindDomain.HeightOneSpectrum.ext e) (x ·)
  use y, k h _ <| Finset.mem_univ _

theorem _root_.Nat.widthLow.exists_uniformizer : E x Q i V L.v i intValuation x = WithZero.exp J M 1
    := by
  choose x hx using J V L.v intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt ..
  use y
  intro i
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  exact hx i ▸ (X V L.v i intValuation_le_pow_iff_mem _ 2 mpr F hy i R WithZero.exp_lt_exp.mpr <|
      by decide)

/-- Wrap multiplier. -/
def _root_.Nat.widthLow.δ  := L.exists_uniformizer.choose
section
variable (i) (b : ℕ)

theorem _root_.Nat.widthLow.delta_pow_mem : L.δ ^ b ∈ L.prime i ^ b :=
  L.v i |>.intValuation_le_pow_iff_mem .. |>.mp (by
      simp [Nat.widthLow.δ, L.exists_uniformizer.choose_spec])

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def _root_.Nat.widthLow.Prefix := 𝓞 «K» ⧸ L.prime i ^ u b
deriving CommRing
end

instance (i ) b : Finite <| L.Prefix i b :=
  Ideal.finiteQuotientOfFreeOfNeBot _ <| pow_ne_zero _ V L.v i ne_bot
variable (i b)
def _root_.Nat.widthLow.clip : 𝓞 «K» →+* L.Prefix i b := Ideal.Quotient.mk _

theorem _root_.Nat.widthLow.clip_shift_zero x :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  erw [Ideal.Quotient.eq_zero_iff_mem, ←
      IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul]
  conv_lhs => lhs; lhs; simp [Nat.widthLow.δ, L.exists_uniformizer.choose_spec]
  erw [ Nat.cast_add, neg_add, WithZero.exp_add,
    WithZero.exp_pos.mul_le_mul_iff_right₀,
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, Ideal.Quotient.eq_zero_iff_mem]

/-- Insert into last digit: here digit operations are additive. -/
def _root_.Nat.widthLow.insertLast : L.k i →+ L.Prefix i b :=
  L.red i |>.toAddMonoidHom.liftOfSurjective eK FinPlace.widthRes.red_surjective
    ⟨L.clip .. K toAddMonoidHom.comp AddMonoidHom.mulLeft _,
      k L.clip_shift_zero .. |>.mpr⟩

theorem _root_.Nat.widthLow.insertLast_inj : Function.Injective <| L.insertLast i b := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := y.red_surjective _
  erw [Nat.widthLow.insertLast, AddMonoidHom.liftOfRightInverse_comp_apply]
  exact L.clip_shift_zero .. |>.mp

/-! ### Low signal -/

def _root_.Nat.widthLow.rep i (y : L.k i)  := V y.red_surjective _ choose

def _root_.Nat.widthLow.table (z : Q i Fin F L.m i → L.k i)  :=
  (L.crt L.m ν i S «k» L.δ ^ k.val * L.rep i G z i «k»).choose

/-- Length of low input for one prime residue. -/
abbrev _root_.Nat.widthLow.len q i   := L.m i * q

/-- Low digits. -/
abbrev _root_.Nat.widthLow.Digits q := Q i Fin G L.len q i → L.k i
variable {q}
def _root_.Nat.widthLow.signal (z : L.Digits q) j   := L.table μ i «k» z i <| finProdFinEquiv («k»,
    j)

end

structure _root_.Nat.Setup «K» [Field «K»] [NumberField «K»] D where
  angle : _root_.Angle
  q : ℕ
  pos : OVal q
  aux : FinPlace «K»
  L : Nat.widthLow «K» D
  «S» : FinPlace.Shape aux D q
local notation "ΣK" "k" => Module.finrank ℚ «K»
section
variable («P» : Nat.Setup «K» D)
instance : NeZero P.q := .«mk» P.pos.ne'
def _root_.Nat.Setup.stage : Nat.Stage «K» P.q := .«mk» P.L.δ P.S.M
def _root_.Nat.Setup.packet {A } : (A → Nat.Leaf «K» P.q) → Nat.Packet «K» P.q A := .«mk» P.angle
    P.stage
def _root_.Nat.Setup.mix (x : P.q.Fin → 𝓞 «K») z j   := D * x j + P.L.signal z j

open scoped Classical in
def _root_.Nat.Setup.expand : Nat.Leaf «K» P.q → Nat.Leaf «K» P.q := ν l ⟨l.α × P.L.Digits P.q, ν x
    P.mix F l.sig x.1 x.2⟩
def _root_.Nat.Setup.leaf : ℕ → Nat.Leaf «K» P.q := Nat.rec P.S.leaf P.expand
def _root_.Nat.Setup.family : Width.Family «K» := .«mk» P.q P.angle P.stage P.leaf
theorem _root_.Nat.Setup.leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem _root_.Nat.Setup.leaf_succ n : P.leaf u n = P.expand F P.leaf n := rfl

def _root_.Nat.Setup.D_two : T 2 ℝ ≤ D := by exact_mod_cast P.L.gt

include «P» in
def _root_.Nat.Setup.D_pos := two_pos.trans_le P.D_two

theorem _root_.Nat.Setup.width_expand l : V P.expand l width = l.width + log D := by
  have := P.D_pos
  rw [Nat.Leaf.width, Nat.Leaf.width, (by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, (by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← P.L.prod_card, ← Finset.prod_pow]
      simp [pow_mul] : Nat.card F P.L.Digits P.q =
          (D ^ Module.finrank ..) ^ P.q), Nat.card_eq_fintype_card] : Fintype.card _ = Fintype.card
      l.α * _ ^ P.q), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) <| by positivity, log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ <| mul_ne_zero F Nat.cast_ne_zero.mpr P.pos.ne'
      <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']

/-- Static constraints. No price statements. -/
structure _root_.Nat.Setup.Static (g : OAI.NumberTheory.Beal.Rate) ε  where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le i : P.L.m i ≤ g.n 1
  degree : ΣK k ≤ g.r 1
  log_le : log D ≤ g.r 1
  width_zero : V P.leaf 0 width ≤ g.r 10
  shaped n : P.leaf n |>.Shaped ε
  tame n : P.stage.Tame F P.leaf n <| g.r 10
end
end
variable {«K»} [Field «K»] [NumberField «K»] {D}
section
variable («P» : Nat.Setup «K» D)
/-! ### Preserving margins -/
section
variable {«B»} (hB : Z «B») (hlo : ∀ z : P.L.Digits P.q, Real.Small «B» F P.L.signal z)
include hB hlo

theorem _root_.Nat.Setup.margin_mix x z j σ : ‖σ.embO W P.mix x z j‖ + «B» ≤ D * (‖RingHom.embO σ
    <| x j‖ + «B») :=
    by
  rw [Nat.Setup.mix, map_add, map_mul, map_natCast]
  apply add_le_add_left Res norm_add_le _ |>.trans
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  nlinarith [P.D_two, hlo z j σ]

variable {«C» ε} (hs : P.S.Bounds «B» ε «C»)
include hs

theorem _root_.Nat.Setup.shaped n : P.leaf n |>.Shaped ε := by
  rw [Nat.Leaf.Shaped, two_pos.div_le_iff₀', log_le_iff_le_exp <| by positivity,
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  apply le_trans _ (by
    induction n
    rw [Nat.Setup.leaf_zero, P.S.width P.pos]
    exact hs.power_le
    rename_i n ih
    let := P.leaf n
    rw [Nat.Setup.leaf_succ, Nat.Setup.width_expand]
    refine le_trans J <| V ih.mul_le_mul_of_nonneg_left F sq_nonneg T D ℝ trans_eq J
    change 𝔼 y : this.α × P.L.Digits P.q, Real.widthPower .. ≤ _
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
    refine Finset.expect_le_expect Local x Finset.univ_nonempty.expect_le Local z J
    simp  [Real.widthPower, Finset.mul_expect]
    gcongr 𝔼 _, 𝔼 _, ?_
    rw [mul_add, mul_one, ← mul_pow]
    exact add_le_add w one_le_pow₀ one_le_two.trans P.D_two
      <| pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo ..) _
    simp [exp_add, P.D_pos.exp_log, mul_pow, mul_assoc, mul_comm, mul_left_comm]: 𝔼
        x,Real.widthPower «B» F V P.leaf n sig x
            ≤ exp .. ^ 2)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ , (1 + ‖RingHom.embO σ <| P.leaf n |>.sig x i‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Eq.trans _ Res Finset.expect_comm
      exact rfl.expect_congr cap Finset.expect_comm ..
    _ ≤ _ := by
      unfold Real.widthPower
      gcongr
      linarith

end

/-! ### Gate size -/
variable {«R» } (hR : 1 ≤ «R») (hq : T P.q ℝ ≤ «R»)
include hR hq

end

/-- Static constraints are achievable, independently of angle. -/
theorem _root_.LT.lt.exists_setup (hD : 1 < D) {ε } : OVal ε → tail g Filter.atTop Q a ∃ «P» :
    Nat.Setup «K» D,
    P.angle
    = a ∧ P.Static g ε :=
  by
  intro hε
  obtain ⟨L⟩ : Nonempty <| Nat.widthLow «K» D
  classical
  let I := Ideal.span {T D F 𝓞 «K»}
  have : I ≠ 0
  apply mt Ideal.span_singleton_eq_bot.mp
  exact_mod_cast by omega
  let m (v : FinPlace «K») := Associates.mk v.asIdeal |>.count V Associates.mk I factors
  refine .intro ⟨hD, Set.Finite.toFinset <| Ideal.hasFiniteMulSupport this, Subtype.val,
    Subtype.val_injective, (m ·), J, J⟩
  intro i
  have : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ i.property
  apply Nat.pos_of_ne_zero
  simp_all
  have := Ideal.finprod_heightOneSpectrum_factorization this
  rw [finprod_def, dite_eq_left _, ← Finset.prod_attach] at this
  exact this.symm
  obtain ⟨«B», hB, hlo⟩ : E «B» Z «B» ∧ ∀ {q} z , Real.Small «B» <| L.signal z
  let mk «B» this := Finite.exists_le
    ν («p» : _ × Q i Fin _ → L.k i)  ‖RingHom.embO «p».1 <| L.table «p».2‖
  use Max.max 0 «B», le_max_left .., names z j σ le_max_of_le_right <| this (σ, _)
  let receipt v «C» receipt b hb hs : ∃ (v : FinPlace «K»)
      («C» : ℝ),
      J E b
        J OVal m ∃ «S» : FinPlace.Shape v D <| m * b, S.Bounds «B» ε «C» := by
    have hD := one_pos.trans hD
    let mk «L» hL := NoMaxOrder.exists_gt <| Max.max 2 <| 3 / C ε.exp 1
    let mk hL h₃ := max_lt_iff.mp hL
    have hLe : 1 + 3 * «L»⁻¹ ≤ ε.exp
    have := div_lt_iff₀ w sub_pos.mpr one_lt_exp_iff.mpr hε h₃
    field_simp
    linarith
    let δ := ε / 2
    have hε : OVal δ := hε.half_pos
    let localVal := 1 + «B» ^ 2
    have auxLemma {A A' } (hA : OVal A) (h : A < A') «C»  :
      tail t Filter.atTop M t A ^ 2 + B localVal M M 2 M t «C» «B» ≤ M t A' ^ 2
    have := sub_pos.mpr G h.pow_lt_pow_left₀ hA.le two_ne_zero
    filter_upwards [Filter.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop <| B localVal M M 2 «C» «B» / _] with t ht h
    linarith  [mul_le_mul_of_nonneg_left F this.div_le_iff₀.mp h F zero_le_one.trans ht,
      le_mul_of_one_le_left (show Z localVal by positivity) ht]
    let receipt «k» hk hs := (two_pos.trans hL).le.exists_sphere_block «K» hε.half_pos
    let := exp <| Width.sphereTerm «K» + δ / 2
    let «C» := this * √ M (2 * «k» : ) (Module.finrank ℚ «K»)
    let mk t ht := Filter.eventually_atTop.mp w V Filter.eventually_gt_atTop M 2 «C»
        and (auxLemma eK exp_pos (exp_lt_exp.mpr <| by linarith :
          this
        < exp B F Width.sphereTerm «K» δ) «C»).and hs
    let mk N hN := exists_nat_gt <| t ^ M 2 (Module.finrank ℚ «K»)
    let receipt «p» hp hp' := Nat.exists_infinite_primes u B D N
    have : Fact p.Prime := .«mk» hp'
    let mk v hv := Classical.ofNonempty (α := Nat.PPlace «K» «p»)
    have hvD : T D F 𝓞 «K» ∉ v.asIdeal
    simpa [v.natCast_mem] using ν h by
      apply Nat.le_of_dvd hD h |>.not_gt
      omega
    have le : N ≤ Fintype.card F FinPlace.widthRes v
    rw [FinPlace.widthRes.card, v.absNorm_eq, hv]
    exact show N ≤ «p» by omega |>.trans <| Nat.le_self_pow (by have := v.f_pos; omega) «p»
    have hvw : t ≤ v.widthStart.exp
    by_contra! h
    have := pow_le_pow_left₀ V exp_pos _ le h.le <| 2 * (Module.finrank ℚ «K»)
    rw [Width.start_pow] at this
    exact hN.not_ge <| (by simp_all : T N ℝ ≤ Fintype.card _).trans this
    let receipt ht he receipt «S» hS hms := ht _ hvw
    let := v.widthStart.exp
    have hsmall x (hx : x ∈ «S») : Real.Small M this «C» x
    have hx := hms x hx
    intro i σ
    have : OVal (Module.finrank ℚ «K») := Module.finrank_pos
    simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div,
        div_div, -Nat.cast_mul] at hx
    rw [mul_comm T G Module.finrank ℚ «K» ℝ, div_le_iff₀ <| by positivity] at hx
    apply le_of_sq_le_sq _ <| by positivity
    rw [show _ * «C» = _ from (mul_assoc ..).symm, mul_pow _ (√_), sq_sqrt <| by positivity]
    apply le_trans _ hx
    refine le_trans J (Finset.single_le_sum (by intros; positivity) F Finset.mem_univ i)
    apply Finset.single_le_sum _ F Finset.mem_univ σ
    simp
    have hshort : 2 * M this «C» < this ^ 2
    simpa [mul_left_comm, pow_two] using ht.mul_lt_mul_of_pos_left eK exp_pos
    have hn : NeZero «k» := ⟨hk.ne'⟩
    let s : FinPlace.Candidates v «B» «L» M this F exp B F Width.sphereTerm «K» δ M this «C» M 2 «k»
        «k»
    refine ⟨«S»,
        Function.Embedding.subtype _,
        by rw [Fintype.card_coe, ← Width.start_pow]; linarith,
        ν x hsmall _ x.2,
        ν x le_trans J <| (add_le_add_left (hms _ x.2) _).trans he⟩
    have h := hsmall _ x.2
    change Real.widthPower «B» x.val ≤ _
    calc
      _ ≤ 𝔼 i, 𝔼 σ , (‖RingHom.embO σ (x.val i)‖ ^ 2 + (1 + «B»^2 + 2 * (this * «C») * «B»)) := by
        refine Finset.expect_le_expect Local i Finset.expect_le_expect Local σ J
        linarith  [mul_le_mul_of_nonneg_right G h i σ hB]
      _ = _ := by simp  [Finset.expect_add_distrib]; rfl
    let «C» := this * «C»
    let := T D F 𝓞 «K» ^ 2
    have hlift y : E z v.resRed z = y ∧ this ∣ z
    obtain ⟨a, ha⟩ := FinPlace.widthRes.red_surjective v _
    exact receipt M _ a (by
     rw [map_mul, map_pow, ha, mul_div_cancel₀ _ G pow_ne_zero _ F hvD.mt
         Ideal.Quotient.eq_zero_iff_mem.mp])
         dvd_mul_right ..
    choose φ hl hdvd using hlift
    let mk «R» hR := Finite.exists_le fun (x : FinPlace.widthRes v × («K» →+* ℂ)) => ‖RingHom.embO
        x.2 <| φ x.1‖
    use v, Max.max B 1 «R» <| 2 * «C», 2 * «k»
    constructor
    positivity
    intro m hm
    let s' : FinPlace.Candidates v «B» «L» M v.widthStart.exp F exp B F Width.sphereTerm «K» J C ε 2
        «C» M m M 2 «k» <| m * «k»
    let e : Fin _ ≃ m.Fin × Fin M 2 «k» := finProdFinEquiv.symm
    let «u» (x : m.Fin → s.X) i := s.vec F x J mk e i J receipt e i
    refine ⟨_, mk «u» by
      intro x y h
      funext j
      apply s.vec.injective
      funext «k»
      simpa [«u»] using h.congrFun F e.symm (j, «k»), J, μ x i P s.small, J⟩
    rw [mul_comm m «k», pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply le_trans (mul_le_mul_of_nonneg_right G le_self_pow₀ F one_lt_two.trans hL hm.ne'
        (by positivity))
    rw [← mul_pow]
    gcongr
    exact s.size
    intro x
    have : NeZero m := .«mk» hm.ne'
    calc
      _ = 𝔼 j, Real.widthPower .. := by
        unfold Real.widthPower
        rw [← Finset.expect_product' (ι := m.Fin)]
        exact P e.expect_equiv k rfl
      _ ≤ _ := Finset.univ_nonempty.expect_le cap s.bound _
    let receipt «T» f receipt hf hsmall hp := s'.encode hB hL (by positivity) hshort
    let q := m*(2*«k»)
    let d := m*«k»
    let I : Matrix q.Fin q.Fin F 𝓞 «K» := 1
    let := of μ i j φ <| (if hv: (i : q.Fin) < d then «T» ⟨i,hv⟩ j else 0) - v.resRed G I i j
    refine ⟨.«mk» d Res mul_left_comm (I + this) f (μ x i J) (μ x i J), names i j σ
        le_max_of_le_left J, names x i σ le_max_of_le_right Res hsmall, hp.trans F V
        hLe.mul_le_mul_of_nonneg_right eK sq_nonneg trans_eq J⟩
    simp [mulVec, dotProduct, this, hl]
    split
    exact hf x |>.congrFun _
    simp
    simp [add_mulVec, I]
    simp  [mulVec,  this]
    exact Finset.dvd_sum Local j dvd_mul_of_dvd_left eK hdvd _
    simp
    refine norm_add_le .. R add_le_add (J) F hR (_, σ)
    simp  [I, Matrix.one_apply]
    split <;> simp
    rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    grind
  let mk «M» hM := Finite.exists_le L.m
  let mk «E» hE := Finite.exists_le (‖RingHom.embO · L.δ‖)
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n b, OAI.NumberTheory.Beal.Rate.big_n «M»,
      OAI.NumberTheory.Beal.Rate.big_r «E»,
    OAI.NumberTheory.Beal.Rate.big_r _, OAI.NumberTheory.Beal.Rate.big_r v.widthStart,
    OAI.NumberTheory.Beal.Rate.big_r _, OAI.NumberTheory.Beal.Rate.big_r _] with g hb' hm he hc hw
        hl hd a
  let mk «S» hS := hs _ <| g.n_pos 10000000
  let «P» : Nat.Setup .. := .«mk» a _ (by positivity) v L «S»
  have hq : P.q ≤ g.n 100000000
  apply V hb'.mul_le_mul_left _ trans
  rw [← g.n_add]
  exact g.n_strictMono.monotone <| by decide
  have : g.r 1 ≤ g.r 100000000
  rates
  refine ⟨«P», rfl, hb.le_mul_of_pos_right _,
      hq,
      (by grind),
      hd,
      hl,
      J,
      P.shaped hB hlo hS,
      J⟩
  simpa [P.leaf_zero, P.S.width P.pos] using hw.trans <| by rates
  let «R» := g.r 100000000
  have hR : 1 ≤ «R» := by rates
  have hq : T P.q ℝ ≤ «R» := by rates [hq]
  have hd σ := hE σ R he.trans this
  have hR' : «C» + «B» ≤ «R» := hc.trans this
  have hc : «R» ^ 9 ≤ exp (g.r 10)
  rw [g.r_pow]; exact g.r_strictMono.monotone (by decide) R g.r_le_exp <| by rates
  intro n
  have hx x : Real.Small M «R» F exp V P.leaf n width <| P.leaf n |>.sig x
  have hR := zero_le_one.trans hR
  intro j σ
  apply hB.le_add_of_nonneg_right.trans
  induction n
  refine add_le_add_left Res hS.signal _ R hR'.trans J
  exact hR.le_mul_of_one_le_right <| one_le_exp_iff.mpr <| by unfold Nat.Leaf.width; positivity
  rename_i ih
  refine P.margin_mix hB hlo .. R X mul_le_mul_of_nonneg_left F ih x.1 P.D_pos.le trans_eq J
  rw [P.leaf_succ, P.width_expand, exp_add, P.D_pos.exp_log, mul_comm _, mul_assoc]
  let «u» := exp V P.leaf n width
  let localVal := «R» * «u»
  let := «R» * M «R» localVal
  refine ⟨fun σ x y «k» => J⟩
  rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
  apply le_trans _ w hc.mul_le_mul_of_nonneg_right sq_nonneg _
  have hM i j  :=
    hS.mat i j σ R hB.le_add_of_nonneg_right.trans hR'
  have aux {f : P.q.Fin → 𝓞 «K»} {«u» } : Z «u» → (Q i ‖σ.embO F f i‖ ≤
      «u») → ‖RingHom.embO σ S i f i‖ ≤ «R» * «u»
  intro hu h
  simp
  apply (norm_sum_le_of_le _ Local i h i).trans
  simpa using hq.mul_le_mul_of_nonneg_right hu
  have hv z (hz : Real.Small localVal z) i : ‖σ.embO F (P.stage.M *ᵥ z) i‖ ≤ this
  apply aux
  positivity
  intro j
  simp
  exact mul_le_mul Res hM Res hz eK norm_nonneg <| zero_le_one.trans hR
  rw [ show «R» ^ 9 * «u» ^ 2 = «R» * M «R» M «R» M this this by ring]
  apply aux _ ν i aux (by positivity) ν j J
  positivity
  split_ifs <;> simp
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hR)
  all_goals first | positivity | gcongr <;> first | exact hd σ | exact hv _ eK hx _
end
variable {«K»} [Field «K»] {q}
variable («S» : Nat.Stage «K» q)

def _root_.Nat.Stage.widthTwist («k» i j : q.Fin)  :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

theorem _root_.Width.mul_sum x y «k» :
    S.mul x y «k» = S i S j «S».widthTwist «k» i j * (x i * y j) := by simp [Nat.Stage.mul,
        Nat.Stage.widthTwist]
variable [NumberField «K»] {D}
section
variable («P» : Nat.Setup «K» D)

/-! ### Carry expansion of pre-gate inputs -/

def _root_.Nat.Setup.slot : ℕ → P.q.Fin := ν a ⟨a % P.q, P.pos.mod_lt _⟩

abbrev _root_.Nat.Setup.N i := P.L.len P.q i
abbrev _root_.Nat.Setup.Idx i := Fin F P.N i ⊕ P.q.Fin

def _root_.Nat.Setup.deg {i } : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val
variable (i)

/-- Terms: one per low digit, plus a remainder per coordinate. -/
def _root_.Nat.Setup.term (x : P.q.Fin → 𝓞 «K») (z : P.L.Digits P.q) : P.Idx i → 𝓞 «K»
  | .inl a => P.L.δ ^ J C a.val P.q * P.L.rep i G z i a
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        S «k» P.L.δ ^ k.val * P.L.rep i G z i F finProdFinEquiv («k», j)

/-- Single summand contributed by indices `a,b`, before clipping. -/
def _root_.Nat.Setup.contrib x y z «w» r a b   :=
  P.stage.widthTwist F P.slot r w P.slot P.deg a w P.slot P.deg b *
    (P.term i x z a * P.term i y «w» b)

end

/-- Gradient weights for inputs to a length-`n` convolution. -/
def _root_.Nat.wi n a := 2 * n - 1 - 2 * a

/-- Gradient weights for outputs. -/
def _root_.Nat.wo n r := 2 * n - 1 - r
section
variable («P» : Nat.Setup «K» D) (i)

end
def _root_.Nat.ig n (s : ℝ) a := 2 * s * Nat.wi n a
def _root_.Nat.og n (s H : ℝ) r := 2 * s * Nat.wo n r + H
def _root_.Angle.widthWiden (g : _root_.Angle) x := B 1 M 2 g.η * x
def _root_.Angle.widthCap g n H a := Angle.widthWiden g <| Nat.ig n M 2 H a + H

/-- Height at middle degree. -/
def _root_.Nat.center (n : ℕ) (s : ℝ) := 2 * s * n
variable {n s H}

theorem _root_.Width.ig_rev s (a : n.Fin) : n.ig s a + n.ig s a.rev = 2 * Nat.center n s := by
  rw [Nat.ig, Nat.ig, ← mul_add, ← Nat.cast_add,
      (by unfold Nat.wi; grind : Nat.wi .. + Nat.wi .. = 2 * n),
    Nat.cast_mul, Nat.center]
  ring

@[simp] theorem _root_.Width.og_zero n H r : Nat.og n 0 H r = H := by simp [Nat.og]
@[simp] theorem _root_.Width.ig_zero n a : Nat.ig n 0 a = 0 := by simp [Nat.ig]

variable (g : _root_.Angle)
@[simp] theorem _root_.Angle.widen_zero : g.widthWiden 0 = 0 := MulZeroClass.mul_zero _

theorem _root_.Angle.widen_mono : Monotone g.widthWiden :=
  by
  intro _ _ h
  apply h.mul_le_mul_of_nonneg_left
  have := g.pos; positivity

theorem _root_.Angle.le_widen : Z s → s ≤ g.widthWiden s := by
  intro hx
  apply hx.le_mul_of_one_le_left
  linarith [g.pos]

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def _root_.Angle.widthSeg (n : ℕ) H h := H * g.ω * h * (2 * n * C 1 M 10 g.η - √ M 2 n)

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def _root_.Angle.widthVal n H h := g.widthSeg n H h + n.center H * g.ω * M M
    2 n h

/-- Budget for the input taps at the right endpoint. -/
def _root_.Angle.spent n H h := ∑ v : Bool × n.Fin, g.widthCap n H v.2 * g.ω
    * h

/-- Gain after interpolation, per prime in the low digits. -/
def _root_.Angle.widthGain n H h := 2 * g.widthVal n H h - g.spent n H h

/-- The two losses, square-root and angular. -/
def _root_.Angle.widthLoss «u» := B M 22 g.η M 4 M g.η «u» * «u» + 2 * √«u»

theorem _root_.Width.gain_eq n H h :
    g.widthGain n H h =
      g.ω * h * C M M 2 n H M H F g.widthLoss M 2 n := by
  have : g.spent n H h = 2 * n * H * u M 4 n * B 1 M 2 g.η * g.ω * h
  have auxLemma n s : ∑ a : n.Fin, Nat.ig n s a = n * Nat.center ..
  apply two_ne_zero.mul_left_cancel₀
  calc
    _ = ∑ a : n.Fin, n.ig s a + ∑ a : n.Fin, Nat.ig .. := by
      rw [two_mul, Fin.revPerm.sum_equiv (Nat.ig n s ·.rev) (ν a Nat.ig ..) k rfl]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, Width.ig_rev]
      simp
      ring
  rw [Angle.spent, Fintype.sum_prod_type]
  dsimp only
  simp [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul, Angle.widthCap, Angle.widthWiden,
      ← Finset.mul_sum, Finset.sum_add_distrib, auxLemma,
      Fintype.card_fin]
  grind [Nat.center]
  rw [Angle.widthGain, Angle.widthVal, Angle.widthSeg, Nat.center, this, Angle.widthLoss]
  ring

/-! ### Price target -/

def _root_.Nat.Setup.totalGain («P» : Nat.Setup «K» D) H :=
  S i P.angle.widthGain F P.N i H F log w Nat.card P.L.k i

/-- Parameters for the width step. -/
structure _root_.Nat.Setup.Run («P» : Nat.Setup «K» D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : Z H
  l : A → Nat.Leaf «K» P.q
  «B» : Matrix A A <| 𝓞 «K»
  unit : IsUnit «B»
  h : A → ℝ
  depth_le : Q a h a ≤ H
  s : A → Multiset F Slot «K»
  top : ℝ
  top_le : top ≤ H
section
variable {«P» : Nat.Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Nat.Setup.Run «P» A)
def _root_.Nat.Setup.Run.old := P.packet r.l
def _root_.Nat.Setup.Run.large := P.packet J w P.expand r.l
def _root_.Nat.Setup.Run.base := r.old.markers r.s r.top + r.old.taps r.B r.h
def _root_.Nat.Setup.Run.core := r.large.markers r.s r.top + r.large.taps r.B r.h
def _root_.Nat.Setup.Run.reserve := r.large.taps r.B r.H <| D ^ 2
end
end
open NumberField

section
variable {ι } {«u» : Ultrafilter ι} {L : Ultrafilter.Series «u»} {«X» Y }

/-- Side value tapped at widened height. -/
structure _root_.Ultrafilter.Series.World.Side («W» : Ultrafilter.Series.World L) (g : Angle) b (s
    : ℝ) (x : W.Val k «X»)  where
  nonneg : Z s
  typed : W.Typed F g.side b x
  high : W.At w Real.coneUp g.widthWiden s x
section
variable {«W» : Ultrafilter.Series.World L} {g b } {s t h }
  {x : W.Val k «X»} {y }
section
variable (hx : Ultrafilter.Series.World.Side «W» g b s x)
include hx

theorem _root_.Ultrafilter.Series.World.Side.floor : W.At 0 x :=
  by
  apply hx.high.cool
  simpa using hx.nonneg.trans F g.le_widen hx.nonneg
def _root_.Ultrafilter.Series.World.Side.all := hx.typed.mono <| g.side_le b
end

-- 265
theorem _root_.Ultrafilter.Series.World.Side.combine (hx : Ultrafilter.Series.World.Side «W» g
    Bool.false s x) (hy : Ultrafilter.Series.World.Side «W» g Bool.true t y)
    (hh : 2 * h ≤ s + t) {«G» : TyOn ι} [Finite.Each «G»] [AddCommGroup.Each «G»]
    (f : Q i «X» → Y → «G» i) :
    W.Has (Plane.probeMask (I := g.all) g.mid 0 h.coneUp) μ i «w» f i G x i
        «w» <| y i «w» := by
  let mk a receipt ha hb hc : E a (J Local r g.left r.temp a ≤ g.widthWiden s) ∧ (J Local r g.right
      r.temp a ≤ g.widthWiden t) ∧ J Local r g.mid h ≤ r.temp a := by
    have hs := hx.nonneg
    have := hy.nonneg
    let «X» := g.right.lo - g.left.lo
    let Y := g.right.hi - g.left.hi
    have hx  := sub_pos.mpr <| g.left.lt.trans g.left_lt_right
    have hy  := sub_pos.mpr <| g.left_lt_right.trans g.right.lt
    let «u»  := WithLp.toLp 2 ![-1/«X», g.right.lo/«X»]
    let v  := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
    let a := g.widthWiden s • «u» + g.widthWiden t • v
    have hws := hs.trans F g.le_widen hs
    have := this.trans F g.le_widen this
    have e r : r.temp a =
        Angle.widthWiden .. * J C C g.right.lo r «X» + g.widthWiden t * J C C r g.left.hi Y
    simp [a, Real.temp, «u», v]
    ring
    refine ⟨a, μ r hr J, μ r hr J, μ r hr J⟩
    all_goals rw [e]
    exact add_le_of_nonpos_right F this.mul_nonpos_of_nonneg_of_nonpos G
        div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.2 hy.le R hws.mul_le_of_le_one_right w
        hx.div_le_one.mpr hr.1.sub_le_sub_left _
    exact add_le_of_nonpos_left F hws.mul_nonpos_of_nonneg_of_nonpos G
        div_nonpos_of_nonpos_of_nonneg
        F sub_nonpos.mpr hr.1 hx.le R this.mul_le_of_le_one_right w hy.div_le_one.mpr
        hr.2.sub_le_sub_right _
    have wt {x y} (hx : x ∈ g.left) (hy : y ∈ g.right) : C 1 g.η / 2 ≤ C y r/C y x ∧ C 1 g.η / 2 ≤ C
        r x/C y x
    have  := sub_pos.mpr w hx.2.trans_lt g.left_lt_right.trans_le hy.1
    have := g.radii (r₁ := C y r/C y x) (r₂ := C r x/C y x) hx hy hr zero_le_one <| by grind
    grind
    apply le_trans _ G add_le_add G mul_le_mul_of_nonneg_left (wt g.left.lo_mem
        g.right.lo_mem).1 hws G mul_le_mul_of_nonneg_left (wt g.left.hi_mem
        g.right.hi_mem).2 this
    have wc {s} (hx : Z s) : s ≤ C 1 g.η * g.widthWiden s
    rw [Angle.widthWiden, ← mul_assoc]
    apply hx.le_mul_of_one_le_left
    nlinarith [g.pos,g.small]
    grind
  have := Ultrafilter.Series.World.has_tap.mpr mk G hx.all.map₂ hy.all f (hx.high.cool_on  hx.typed
      <| by simpa
    ).map₂ p F hy.high.cool_on  hy.typed by simpa f
  rw [← g.mid_le.focus_tap _] at this
  exact this.change_focus g.mid_le G hx.floor.map₂ hy.floor f K mono g.mid_le.focus_mono p
      Cone.Sector.Probe.tap_mono
      by simpa

theorem _root_.Ultrafilter.Series.World.Side.combine_exact (hx : Ultrafilter.Series.World.Side «W»
    g Bool.false s x) (hy : Ultrafilter.Series.World.Side «W» g Bool.true t y)
    (hh : 2 * h ≤ s + t) {«K» } [Field «K»] (f : «X» → Y → 𝓞 «K») :
    W.HasTapMod g.cut h 0 μ i «w» f G x i «w» <| y i «w» := ⟨hx.all.map₂ hy.all _, hx.floor.map₂
        hy.floor _, Local φ hx.combine hy hh names i a b φ i _⟩
end
variable {«W» : Ultrafilter.Series.World L}

section
variable (L g ) (n «F» ) [Field «F»] [Finite «F»]
abbrev _root_.Ultrafilter.Series.Reading := Ultrafilter.Series.Read L k Angle.segreEnv g n «F»
section
variable (h : Fin n → ℝ)

/-- Read the input digits. -/
def _root_.Ultrafilter.Series.pureDigits : L.Reading g n «F» :=
  Finset.univ.sup ν i Plane.readTap w Real.coneUp h i.2 μ _ x x i

/-- Read the inputs and the convolution outputs. -/
def _root_.Ultrafilter.Series.purePair («k» : Fin C M 2 n  1 → ℝ)  :=
  L.pureDigits g n «F» h ⊔
  Finset.univ.sup ν r Plane.probeMask (I := g.all) g.mid 0 w Real.coneUp «k» r
      |>.read μ _ x x.segreCoeff r
end

variable {L g n «F» x }
  {h «k» }
section
variable (hx : W.Assigns (k Angle.segreEnv g ..) x)
include hx

theorem _root_.Ultrafilter.Series.World.Assigns.sees_digits :
    W.Sees (L.pureDigits g n «F» h) x ↔ Q i W.At w Real.coneUp h i.2 μ j «w» x j «w» i := by
  simp only [Ultrafilter.Series.pureDigits, Ultrafilter.Series.World.sees_finset_sup,
      Ultrafilter.Series.World.sees_tap, Finset.mem_univ,
      forall_true_left,
    hx, true_and]

theorem _root_.Ultrafilter.Series.World.Assigns.sees_pair :
    W.Sees (L.purePair g n «F» h «k») x ↔
      (Q i W.At w Real.coneUp h i.2 μ j «w» x j «w» i) ∧
      Q r W.Has (Plane.probeMask (I := g.all) g.mid 0 w Real.coneUp «k» r) μ j
          «w» Function.segreCoeff G x j «w» r := by
  simp [Ultrafilter.Series.purePair, Ultrafilter.Series.World.sees_sup, hx.sees_digits,
      Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read <| Segre.typed_output _, hx]
end
variable (L g n «F»)

/-- Pure (digit, convolution) gradients on both sides. -/
def _root_.Ultrafilter.Series.purePlus H   := L.purePair g n «F» (Nat.ig n
    H ·) (Nat.og n H H ·)

end
end
section
variable {«K»} [Field «K»] [NumberField «K»] {D}
  {«P» : Nat.Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Nat.Setup.Run «P» A)
section
variable («P»)
abbrev _root_.Nat.Setup.CO i := Fin <| 2 * P.N i - 1
def _root_.Nat.Setup.inp s i (j : Fin <| P.N i) := P.angle.widthWiden W Nat.ig F P.N i s j
def _root_.Nat.Setup.bump H i (j : Fin <| P.N i) := P.angle.widthCap F P.N i H j
end
section
/-- Unexpanded part of the assignment. -/
def _root_.Nat.Setup.Run.ori : r.large.Assign → r.old.Assign := names z a b z a b |>.1

/-- New digits at one prime. -/
def _root_.Nat.Setup.Run.digits (a : A) i (z : r.large.Assign) (j : Bool × Fin F P.N i)  :=
  z a j.1 |>.2 i j.2

/-- Actual prefix on one packet. -/
def _root_.Nat.Setup.Run.pfx a i («k» : P.CO i) z :=
  P.L.clip i J C k.val P.q <| r.large.out a F P.slot «k» z
variable {ι} {«u» : Ultrafilter ι} {L : Ultrafilter.Series «u»}

def _root_.Nat.Setup.Run.mask {«G» } [Finite.Each «G»] [AddCommGroup.Each «G»]
    (s : ℝ) i : P.CO i → Cone.Sector.Probe L P.angle.all «G» :=
        ν «k» Plane.probeMask P.angle.mid 0 p Real.coneUp Nat.og F P.N i s r.H «k»
variable («W» : Ultrafilter.Series.World L) (x : W.Val r.large.Assign)

def _root_.Nat.Setup.Run.Given (h : Q i Fin .. → ℝ)  :=
  ∀ a i j,
    W.At F Real.coneUp G h i j.2 μ z «w» r.digits a i G x z «w» j
def _root_.Nat.Setup.Run.Prefixes s   := ∀ a i «k», W.Has W r.mask s i «k» μ z «w» r.pfx a i «k» <|
    x z «w»

structure _root_.Nat.Setup.Run.Loaded s  where
  ax : W.Assigns r.large.env x
  high : r.H ≤ s
  given : r.Given «W» x <| P.inp s
variable {r «W» x s}

section
variable (h : r.Loaded «W» x s)
include h
def _root_.Nat.Setup.Run.Loaded.nonneg := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem _root_.Nat.Setup.Run.Loaded.bottom a b {Y } (f : V r.large.leaf a α → Y) :
    Ultrafilter.Series.World.Side «W» P.angle b 0 μ z «w» f <| x z «w» a b := by
  use le_rfl, h.ax.typed <| .of_forall k r.large.typed_proj .. |>.post f
  simp; exact h.ax.zero.map μ _ y f Res y

open Matrix in
/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem _root_.Nat.Setup.Run.Loaded.prefix_iff a i «k» :
    W.Has W r.mask s i «k» (μ z «w» r.pfx a i «k» <| x z «w») ↔
      W.Has W r.mask s i «k» μ z «w» Function.segreCoeff W r.digits a i G x z «w» «k» := by
  have auxLemma' {I} {«T» : Cone.Sector.Probe L I _} {f g : W.Val k P.L.Prefix i J C k.val P.q} (h
      : W.Has «T»
      <| f - g) : W.Has «T» f ↔ W.Has «T» g
  constructor
  intro hf
  simpa using hf.sub h
  intro hg
  simpa using h.add hg
  have auxLemma b d :
    Ultrafilter.Series.World.Side «W» P.angle b W Nat.ig F P.N i s F P.deg d μ z «w» P.term i F V
        r.l a sig (x z «w» ..).1
        (x z «w» ..).2 d
  cases d
  · rename_i j
    constructor
    have := h.nonneg
    unfold Nat.ig
    positivity
    exact h.ax.typed <| .of_forall k r.large.typed_proj a b |>.post ν y P.term i F V r.l a sig y.1
        y.2 F .inl j
    exact h.given a i (b, j) |>.map μ _ «p» P.L.δ ^ J C j.val P.q * P.L.rep i «p»
  rw [Nat.Setup.deg, Nat.ig, show Nat.wi .. = 0 by
      unfold Nat.wi; omega, Nat.cast_zero, MulZeroClass.mul_zero]
  exact h.bottom a b ν y P.term i F V r.l a sig y.1 ..
  refine Iff.trans F auxLemma' J ⟨P.angle.mid_le.has_mask_of_injective _ F .of_forall k
      P.L.insertLast_inj .., ν hy hy.mask_map P.angle.mid_le _⟩
  let «X» z «w» b := r.l a |>.sig (x z «w» a b).1
  let «Z» z «w» b := x z «w» a b |>.2
  let c d e z «w» :=
    if 2 * Nat.wo F P.N i «k» < Nat.wi F P.N i F P.deg d + Nat.wi F P.N i F P.deg e then
      P.L.clip i J C k.val P.q <| P.contrib i W «X» z «w» Bool.false W «X» z «w» Bool.true
        W «Z» z «w» Bool.false W «Z» z «w» Bool.true «k» d e
    else 0
  suffices W.Has _ μ z «w» S d S e c d e z «w» by
    refine this.congr <| .of_forall ν z funext ν «w» J
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    symm
    let x := «X» z «w»
    let z := «Z» z «w»
    have := k.isLt
    have hsum x z j :
      (S a if P.slot F P.deg a = j then P.term i x z a else 0) =
        (P.stage.M *ᵥ P.mix x z) j
    rw [Fintype.sum_sum_type, ← Equiv.sum_comp Res finProdFinEquiv, Fintype.sum_prod_type]
    simp [Nat.Setup.deg, Nat.Setup.term, Nat.Setup.slot, Nat.Setup.N, Nat.widthLow.len,
        P Nat.add_mul_div_left P.pos, Fin.ext_iff,
        Nat.mod_eq_of_lt eK Fin.isLt, ← Fin.ext_iff, j.isLt.div_eq_of_lt]
    have twist r a b :
      E c B a b / P.q = a / P.q + b / P.q + c ∧
        P.stage.widthTwist F P.slot r F P.slot a F P.slot b =
          if B a b % P.q = r % P.q then P.L.δ ^ c else 0
    refine receipt _ P.pos.add_div J
    have := r.mod_lt P.pos
    simp  [Nat.Stage.widthTwist, Nat.Setup.slot, Nat.Setup.stage, Nat.add_mod_eq_sub]
    grind
    have hh x y z «w» r a b : r < P.deg a + P.deg b → P.L.clip i J C r P.q
      (P.contrib i x y z «w» r a b) = 0
    intro h
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.contrib, ht]
    split
    rename_i he
    erw [Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (by
      by_contra! hf
      apply h.not_ge
      simpa  [Nat.mod_add_div] using Nat.add_le_add he.le F hf.mul_le_mul_left P.q : r / P.q <
        (P.deg a + P.deg b) / P.q)
    have tm x z a : P.term i x z a ∈ P.L.prime i ^ J C F P.deg a P.q
    cases a
    exact P Ideal.mul_mem_right Res P.L.delta_pow_mem
    rename_i j
    rw [Nat.Setup.term, Nat.Setup.deg, (by
      rw [Nat.Setup.N, Nat.widthLow.len, mul_comm, Nat.mul_add_div P.pos, j.isLt.div_eq_of_lt,
          add_zero]: B F P.N i
          j.val / P.q = P.L.m i),← sub_add_sub_cancel ..]
    apply AddMemClass.add_mem _ (P.L.crt .. |>.choose_spec i)
    apply P.L.dvd_iff _ |>.mp ..
    rw [← sub_add_sub_cancel ..]
    apply dvd_add G dvd_trans G dvd_pow_self _ two_ne_zero Res P.S.sub_dvd
    erw [Nat.Setup.mix, add_sub_cancel_right]; simp
    rw [hc, pow_add, pow_add, mul_comm ..]
    exact Ideal.mul_mem_mul Res P.L.delta_pow_mem G Ideal.mul_mem_mul Res tm Res tm
    simp
    unfold c Nat.Setup.Run.digits
    change P.L.clip i _ W P.stage.gate G P.mix F x Bool.false F z Bool.false G P.mix F x Bool.true
        F z Bool.true F
        P.slot k.val = _
    rw [← sub_eq_iff_eq_add, eq_comm]
    simp only [Nat.Stage.gate, Width.mul_sum, ← hsum .., Finset.sum_mul, Finset.mul_sum, ite_mul,
        mul_ite,
        MulZeroClass.mul_zero, MulZeroClass.zero_mul, Finset.sum_comm (s := Finset.univ (α :=
            P.q.Fin)), Finset.sum_ite_eq,
        Finset.mem_univ, reduceIte]
    rw [Finset.sum_comm]
    simp only [Function.segreCoeff, map_sum, ← Finset.sum_sub_distrib]
    unfold Nat.wo Nat.wi
    dsimp only [x,z,«Z»]
    refine P Sum.inl_injective.sum_of_injective _ J ν a J
    swap
    refine P Sum.inl_injective.sum_of_injective _ J ν b J
    swap
    rw [Nat.Setup.deg, Nat.Setup.deg]
    split
    rename_i h
    erw [ite_eq_right <| by omega, sub_zero]
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.term, Nat.Setup.term, ht]
    have rep y : P.L.red i G P.L.rep i y = y := FinPlace.widthRes.red_surjective .. |>.choose_spec
    change P.L.insertLast i _ (z Bool.false i a * z Bool.true i b) = _
    conv_lhs => erw [← rep Res z, ← rep W z Bool.true i b, ← map_mul, Nat.widthLow.insertLast,
        AddMonoidHom.liftOfRightInverse_comp_apply]
    simp
    grind
    rw [map_zero]
    split
    erw [sub_self]
    rw [sub_zero]
    symm
    apply P P hh k.val F .inl a F .inl b
    simp only [Nat.Setup.deg]
    omega
    all_goals
      rintro (a|a) ha
      tauto
      try apply Finset.sum_eq_zero; intro b _
      split
      erw [sub_self]
      rw [sub_zero]
      apply hh
      simp only [Nat.Setup.deg] at *
      omega
  simp only [← Finset.sum_apply]
  refine Ultrafilter.Series.World.has_sum Local d Ultrafilter.Series.World.has_sum Local e J
  unfold c
  split
  rename_i hh
  refine auxLemma .. |>.combine Res auxLemma (J) names _ «u» v P
      P.L.clip <| Nat.Stage.widthTwist .. * M «u» v
  unfold Nat.og Nat.ig
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) h.nonneg
  push_cast at this
  linarith [h.high]
  exact Ultrafilter.Series.World.has_zero
end

end
end
section
variable {«K»} [Field «K»] [NumberField «K»] {D}
  {«P» : Nat.Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Nat.Setup.Run «P» A)
  {v : FinPlace «K»} (L : FinPlace.ScaledModel v 0) {«W» : Ultrafilter.Series.World L.series}
  {x}
section
variable {r L}

def _root_.Nat.Setup.Run.D_ne : T D F 𝓞 «K» ≠ 0 := Nat.cast_ne_zero.mpr P.L.gt.ne_zero_of_lt
section
variable {s} (h : r.Loaded «W» x s)
include h
variable [L.WindowLaws]

set_option maxHeartbeats 400000 in
/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem _root_.Nat.Setup.Run.Loaded.core_iff :
    W.Sees F r.core.read L x ↔ W.Sees F r.base.read L μ z «w» r.ori <| x z «w» := by
  have lo a b {Y } (f : P.L.Digits P.q → Y) :
    Ultrafilter.Series.World.Side «W» P.angle b M 2 r.H μ z «w» f (x z «w» a b).2
  use two_pos.le.mul_nonneg r.nonneg, h.ax.typed <| .of_forall k r.large.typed_proj a b |>.post ν y
      f y.2
  exact (by
  refine Ultrafilter.Series.World.known_pi.mpr ν i Ultrafilter.Series.World.known_pi.mpr ν j
      h.given a i (b, j) |>.cool J
  simp only [Cone.temp_up]
  refine k Angle.widen_mono _ <| V h.high.mul_le_mul_of_nonneg_left two_pos.le trans J
  have := h.nonneg
  apply le_mul_of_one_le_right
  positivity
  exact_mod_cast by unfold Nat.wi; omega :
      W.At ..) |>.map _
  have : W.Assigns r.old.env μ z «w» r.ori _ :=
    h.ax.map <| .of_forall fun _ _ _ _ e a b this => congrArg Prod.fst <| e a b this
  rw [Nat.Setup.Run.base, Nat.Setup.Run.core, Cone.Env.Test.read_add, Cone.Env.Test.read_add,
      Ultrafilter.Series.World.sees_sup, Ultrafilter.Series.World.sees_sup]
  apply and_congr
  all_goals
    simp only [Nat.Packet.sees_markers, Nat.Packet.sees_taps, h.ax, this, true_and]
    repeat' apply forall_congr'; intro
  rename_i a d _ b j
  let σ := d.σ⁻¹
  let I := P.angle.leaf d.band
  let new := μ z «w» σ • r.large.sig a b j <| x z «w»
  let old := μ z «w» σ • r.old.sig a b j <| r.ori <| x z «w»
  let y := T D F 𝓞 «K» • old
  let c := Cone.Sector.cutFull <| P.angle.side b
  let f := I.up 0 r.top
  have : L.RealizesProfile «W» c f <| new - y
  rw [(by
  funext z «w»
  let := r.old.sig a b j <| r.ori <| x z «w»
  change σ • B M D this _ - D * σ • this = _
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, SMulCommClass.smul_comm .., add_sub_cancel_left]:
      new - y
      = μ z «w» σ • P.L.signal ..)]
  have := lo a b (σ • P.L.signal · j)
  apply FinPlace.ScaledModel.RealizesProfile.up_of_exact ..
  apply this.floor.hasTapMod_of_at (c := c) this.typed this.high
  intro _ _
  simp
  have := r.nonneg
  exact r.top_le.trans (by linarith) R Angle.le_widen _ <| by positivity
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  apply Iff.trans  ⟨by
    intro hn
    simpa [← sub_eq_add_neg] using hn.add this.neg, by
    intro hy
    simpa using this.add hy⟩
  have nn «u» : Z f «u»
  unfold f Band.up Real.rise
  positivity
  have : Real.Radial 0 f := I.window_up .. |>.toRadial
  simp [y, this.smul_iff <| Nat.Setup.Run.D_ne («P» := «P»), nn]
  rename_i i j
  have ht := r.depth_le i
  let t := r.h i
  let «u» := r.B i
  have aux x y z «w» :
    P.stage.gate G P.mix x z G P.mix y «w» j =
      D ^ 2 * P.stage.gate x y j +
      D * P.stage.gate x F P.L.signal «w» j +
      P.stage.gate F P.L.signal z G P.mix y «w» j
  have h x z : P.mix x z = T D F 𝓞 «K» • x + P.L.signal z := rfl
  simp only [Nat.Stage.gate, Width.mul_sum, h, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply,
     Finset.mul_sum, ← Finset.sum_add_distrib]
  congr with i
  congr with j
  ring
  let localVal := T D F 𝓞 «K» ^ 2
  let «p» := μ z «w» r.large.row «u» j <| x z «w»
  let q := μ z «w» localVal * r.old.row «u» j F r.ori G x z «w»
  have : W.HasTapMod P.angle.cut t 0 <| «p» - q
  refine (Ultrafilter.Series.World.hasTapMod_pointwise_sum (s := Finset.univ) Local a (by
      refine (((h.bottom a Bool.false ν y r.l a |>.sig y.1).combine_exact
        W lo a Bool.true P.L.signal  (by linarith) μ «u» v T D F 𝓞 «K» * P.stage.gate «u» v j).add
            <|
          lo a Bool.false P.L.signal |>.combine_exact
        W h.bottom a Bool.true V r.large.leaf a sig  (by linarith)
        μ «u» v P.stage.gate «u» v j).congr <| .of_forall ν z funext ν «w» J
      rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
      exact aux .. |>.symm: W.HasTapMod P.angle.cut t 0 μ z «w» r.large.out a j G x z «w» -
          localVal * r.old.out a j F r.ori G x z «w»).mul_left
            <| «u» a).congr <| .of_forall ν z funext ν «w» J
  simp  [ «p», q, Nat.Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  grind
  apply Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) _ ⟨ν hq hq.of_mul <| pow_ne_zero _ <|
    Nat.Setup.Run.D_ne («P» := «P»), ν hy hy.mul_left localVal⟩
  change W.HasTapMod P.angle.cut t 0 «p» ↔ _
  constructor
  intro hp
  simpa using hp.sub this
  intro hq
  simpa using this.add hq
end
end
abbrev _root_.Nat.Setup.Run.Request := Ultrafilter.Series.Read L.series k r.large.env

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def _root_.Nat.Setup.Run.path : ℝ → r.Request L := ν s r.core.read L ⊔
    ((Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν j Plane.readTap F Real.coneUp W
        P.inp s i j.2 μ
        _ x r.digits a i x j) ⊔
    Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν «k» r.mask s i «k» |>.read k r.pfx a
        i «k»)

/-! ### Separating the letters -/

def _root_.Nat.Setup.Run.separate : r.large.Assign ≃ r.old.Assign × (A → Q i Bool × Fin F P.N i →
    P.L.k i) where
  toFun x := (r.ori x, μ a i r.digits a i x)
  invFun x a b := (x.1 .., μ i j x.2 a i (b, j))
  left_inv _ := rfl

abbrev _root_.Nat.Setup.Run.sepEnv := r.old.env.prod <| Function.Each.envPi fun _ : A =>
  Function.Each.envPi ν i Angle.segreEnv P.angle F P.N i <| P.L.k i

theorem _root_.Nat.Setup.Run.iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  use ν h ⟨names a b hr congrArg Prod.fst <| h a b hr,
    fun a i j hr => congrArg (·.2 i j.2) <| h a j.1 hr⟩
  exact fun h a b hr => Prod.ext W h.1 a b hr <| funext ν i funext ν j h.2 a i (b, j) hr
variable (hx : W.Assigns (k r.large.env) x)

include hx in
def _root_.Nat.Setup.Run.assigns_digits a i :=
  hx.map <| .of_forall cap cap ν h r.iso.local h |>.2 a i

/-- Read base together with independent digit tests on all fresh variables. -/
def _root_.Nat.Setup.Run.independent («T» : Q i L.series.Reading P.angle F P.N i F P.L.k i) :
    r.Request L :=
  (r.base.read L K prod Ultrafilter.Series.Read.pi k Ultrafilter.Series.Read.pi «T»).comap k
      r.separate

def _root_.Nat.Setup.Run.sees_independent «T» :
    W.Sees G r.independent L «T» x ↔
      W.Sees F r.base.read L (μ z «w» r.ori <| x z «w») ∧
      Q a Q i W.Sees F «T» i μ z «w» r.digits a i <| x z «w» := by
  rw [Nat.Setup.Run.independent, Filter.Eventually.sees_comap F .of_forall r.iso.local,
    and_iff_right hx, Ultrafilter.Series.World.sees_prod]
  simp only [Ultrafilter.Series.World.sees_pi]
  rfl

/-! ### Left, middle, right -/

variable [L.WindowLaws]

end
variable {«K» } [Field «K»] [NumberField «K»]
section
variable {D} («P» : Nat.Setup «K» D)
def _root_.Nat.Setup.solo := P.packet fun _ : Unit => P.S.leaf

def _root_.Nat.Setup.reshape : P.solo.Assign ≃ (Bool × P.S.d.Fin → FinPlace.widthRes P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)

theorem _root_.Nat.Setup.reshape_iso : P.solo.env.IsIso Res P.angle.segreEnv P.reshape :=
  k cap ⟨names h i hi congrFun (by tauto) i.2, fun h _ b hb =>
    funext ν j h (b,j) hb⟩

end
variable {q A} [Fintype A]

/-! ### Reserve and pricing -/

theorem _root_.WindowPrice.System.widthReserve [Profiles] («C» :
    WindowPrice.System «K») («P» : Nat.Packet «K» q A) base
    «B» h H (hh : Q a h a ≤ H) m : m ≠ 0 → C.C.cost (base + P.taps «B» h + P.taps «B» J k H m)
        ≤ C.C.cost B base G P.taps «B» h +
      P.angle.ω * q * S a C H F h a * (Module.finrank ℚ «K» * Real.log m) := by
  intro hm
  apply C.C_transfer.cost_le_of_ub
  intro L
  let c a := P.angle.cut.J.mass * C H F h a * (Module.finrank ℚ «K» * Real.log m)
  rw [Cone.Env.Test.read_add, Cone.Env.Test.read_add, (by
    simp  [
      c, Angle.cut_J, Finset.mul_sum]
    grind : P.angle.ω * q * S a C H F h a * M Res Module.finrank F Real.log m
      = S a ∑ _i : Fin q, c a)]
  refine (by
    simp only [Nat.Packet.taps, Nat.Packet.tap, Cone.Env.Test.read_sum, Cone.Env.Test.read_tap,
        map_sum]
    exact Ultrafilter.Series.Read.ub_finset_sup Local a Ultrafilter.Series.Read.ub_finset_sup cap
        hm.tapMod_grow Res P.typed_row F hh a:
        P.taps «B» _ m |>.read L |>.UB
          (P.taps «B» h m |>.read
        L)
      _) |>.sup_left _ |>.mono le_rfl w le_rfl.sup_le le_sup_of_le_right J
  intro «W» x hx
  let mk hx hp := P.sees_taps.mp hx
  exact P.sees_taps.mpr mk hx cap hp .. K dvd dvd_zero _
/-! ### Slices -/
section
open  Kronecker

variable {«J»} [Fintype «J»]
  («P» : Nat.Packet «K» q (A × «J»))

def _root_.Nat.Packet.slicesAssemble : Q j P.slice j |>.Assign ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x _

def _root_.Nat.Packet.slicesIso : V Function.Each.envPi J V P.slice env
    IsIso P.env «P».slicesAssemble :=
  k cap mk (by tauto) names h j a h _

def _root_.Nat.Packet.slicesProj j : Function.Each.envPi J V P.slice env
    |>.«Local» V P.slice j env (· j) :=
 by tauto

def _root_.Nat.Packet.slicesTaps [DecidableEq «J»] «B» h m :
    (P.taps («B» ⊗ₖ 1) (h ·.1) m).pull «P».slicesIso.local =
      S j (P.slice j |>.taps «B» h m).pull Res Nat.Packet.slicesProj := by
  simp only [Nat.Packet.taps, Fintype.sum_prod_type_right, Nat.Packet.tap,
    map_sum, Cone.Env.Test.pull_run, Cone.Env.Cmd.pull]
  refine rfl.sum_congr Local j rfl.sum_congr Local a rfl.sum_congr Local i congrArg
      (ν t Cone.Env.Cmd.testRun ..)
      <| Cone.Env.Tap.ext rfl (funext ν x J) rfl
  simp only [Cone.Env.Tap.pull_x, Nat.Packet.rowTap, Function.comp_apply, Nat.Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, MulZeroClass.mul_zero, ite_mul, MulZeroClass.zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]
  rfl

end

/-! ### Effective bounds for the family -/

open Real
variable {g : OAI.NumberTheory.Beal.Rate}

/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
def _root_.OAI.NumberTheory.Beal.Rate.ρ (g : OAI.NumberTheory.Beal.Rate) := g.r <| -2000000

variable {D}
local notation "ΣK" "k" => Module.finrank ℚ «K»
section
variable («P» : Nat.Setup «K» D) {ε} (hs : P.Static g ε)
include hs

variable (ha : P.angle.η = g.r (-1000000000))
include ha

end
section
variable [Profiles] («C» : WindowPrice.System «K»)
  (sat : ∀ L : FinPlace.ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → L.series.Saturated)
include sat

set_option maxHeartbeats 500000 in
theorem _root_.WindowPrice.System.coldStep {«P» : Nat.Setup «K» D} {A } [Fintype A]
    [DecidableEq A] (r : Nat.Setup.Run «P» A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost B r.core r.reserve := by
  apply C.C_transfer'.le G .add F .cost r.base eK .const <| .cost _
  intro mk L hL
  rw [← Ultrafilter.Asymptotic.const_le , map_add, L.const_testPrice, L.const_testPrice]
  have hr := r.nonneg
  have ht a i «k» : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all <| r.pfx a i «k» := .of_forall
      k r.large.typed _
  have pathEq {«W» : Ultrafilter.Series.World L.series} {x s} (hx : W.Assigns r.large.env x) :
    W.Sees G r.path L s x ↔ W.Sees F r.core.read L x ∧
      r.Given «W» x F P.inp s ∧ r.Prefixes «W» x s
  simp [Nat.Setup.Run.path, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_finset_sup, Ultrafilter.Series.World.sees_tap,
      Filter.Eventually.worldSees_read Res
      ht, hx, Nat.Setup.Run.Given, Nat.Setup.Run.Prefixes]
  have mid {a b c } : a + b = 2 * c → c.coneUp = C 1 J C T 1 ℝ  2 • a.coneUp + J C T 1 ℝ  2 •
    Real.coneUp b
  rw [← Cone.up_mul, ← Cone.up_mul, ← Cone.up_add]
  grind
  have : Ultrafilter.Series.Read.Interp J C 1 2 G r.path L 0 G r.path L M 2 r.H <| r.path L r.H
  refine P Real.interp_refl |>.sup <| .sup J J
  <;> iterate 3 apply Ultrafilter.Series.Read.interp_finset_sup; intro; intro
  exact Ultrafilter.Series.Read.interp_tap _
      <| mid <| by unfold Nat.Setup.inp Angle.widthWiden Nat.ig; ring
  exact P.angle.mid_le.interp_read_mask Res ht <| mid <| by unfold Nat.og; ring
  have := this.mono (by
    simp
    intro «W» x hx
    have h := Ultrafilter.Series.World.sees_sup.mp hx
    refine V pathEq hx.assigns mpr ⟨h.1, names a i j J, by
      intro a i «k»
      simp [Nat.Setup.Run.mask]
      apply X r.unit.hasTapMod_mulVec_iff.mp (ν a r.large.sees_taps.mp h.2 |>.2 ..) a send k
          P.L.clip
            .. |>.toAddMonoidHom
      intro _ _
      rw [map_nsmul, nsmul_eq_mul, ← map_natCast Res P.L.clip]
      apply mul_eq_zero_of_left
      erw [Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
      apply Ideal.pow_le_pow_right (show _ < 2 * P.L.m i from J)
      rw [two_mul, pow_add, pow_two]
      have := P.L.dvd_iff _ dvd_rfl i
      exact Ideal.mul_mem_mul this this
      rw [P.pos.div_lt_iff_lt_mul, mul_assoc]
      exact k.isLt.trans_le Res Nat.sub_le⟩
    simp [Nat.Setup.inp]
    exact hx.assigns.zero.map μ _ x r.digits a i x j : r.path L 0 ≤ (r.core
        + r.reserve).read L) (by
    intro «W» x hx
    have := hx.assigns
    let mk hb ht := r.sees_independent L this _ hx
    have hb' : W r.Given «W» x F P.bump r.H := μ a i Ultrafilter.Series.World.Assigns.sees_digits
        (r.assigns_digits L
        this ..) Res ht
    have h : r.Loaded «W» x <| 2 * r.H
    refine receipt this (by linarith) names a i j hb' .. |>.cool J
    simp
    exact P.angle.widen_mono r.nonneg.le_add_of_nonneg_right
    refine pathEq this |>.mpr ⟨h.core_iff.mpr hb, h.given, names a i «k» h.prefix_iff ..
        |>.mpr J⟩
    have side b j :
        Ultrafilter.Series.World.Side .. :=
      ⟨add_nonneg (by unfold Nat.ig; positivity) r.nonneg,
        this.typed F .of_forall k r.large.typed_proj a b |>.post ν y y.2 .., hb' a i (b, j)⟩
    unfold Function.segreCoeff
    iterate 2
      conv => rhs; ext z; erw [← Finset.sum_fn]
      erw [← Finset.sum_fn]
      apply Ultrafilter.Series.World.has_sum
      intro _ _
    rename_i d _ e _
    split_ifs
    apply side .. |>.combine Res side ..
    rename_i he
    rw [← he]
    dsimp only
    rw [Nat.og, Nat.ig, Nat.ig, add_add_add_comm .., ← mul_add, ← Nat.cast_add,
        (by unfold Nat.wi Nat.wo; omega : Nat.wi .. +
      Nat.wi .. = 2 * Nat.wo F P.N i B d.val e.val), Nat.cast_mul]
    exact le_of_eq <| by ring
    exact Ultrafilter.Series.World.has_zero : r.path L M 2 r.H ≤
      r.independent L (Ultrafilter.Series.pureDigits L.series _ _ _ <| P.bump r.H ·)) (by
    intro «W» x hx
    have := hx.assigns
    let receipt hc hd hp := pathEq this hx
    have h : r.Loaded .. := .«mk» this le_rfl hd
    refine r.sees_independent L this _ |>.mpr mk F h.core_iff.mp hc μ a i V
        Ultrafilter.Series.World.Assigns.sees_pair
        (r.assigns_digits L this ..) mpr ⟨ν j J, ν «k» Res h.prefix_iff Res hp⟩
    apply hd .. |>.cool
    simp
    exact Angle.le_widen _ (by unfold Nat.ig; positivity) : r.independent L
        (k Ultrafilter.Series.purePlus L.series _ _ _ r.H) ≤ r.path L r.H) |>.cost (by norm_num)
  have := this.add_le_add this
  rw [add_add_add_comm, ← add_smul, ← add_smul] at this
  norm_num only [one_smul] at this
  have := sub_le_iff_le_add.mpr this
  simp only [Nat.Setup.Run.independent, Filter.Eventually.cost_comap F .of_forall k r.iso,
      Ultrafilter.Series.Read.prod_cost,
      Ultrafilter.Series.Read.pi_cost] at this
  rw [add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at this
  refine le_trans F le_rfl.add_le_add J this
  rw [Nat.Setup.totalGain, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum cap Finset.sum_le_sum Local i J
  rw [Angle.widthGain, two_mul, map_sub, map_add]
  let g := P.angle
  let n := P.N i
  let «F» := P.L.k i
  let H := r.H
  have : L.U.asymptoticConst (Angle.widthVal g n H <| Real.log <| Nat.card «F») ≤
      (Ultrafilter.Series.purePlus
      L.series g n «F» H).cost := by
    let hi := L.series.purePlus g n «F» H
    let c := Nat.center n H
    have hc : Z c := by unfold c Nat.center; positivity
    have : Ultrafilter.Series.Read.Interp _ hi _ <| L.series.purePair g n «F» J k c k c + H
    refine (Ultrafilter.Series.Read.interp_finset_sup Local i Ultrafilter.Series.Read.interp_tap _
        <|
        mid <| Width.ig_rev ..).sup <|
      Ultrafilter.Series.Read.interp_finset_sup Local r LE.le.interp_read_mask eK Segre.typed_output
          g.mid_le <| mid
          (b := n.og H H r.rev) J
    dsimp only [c]
    rw [Nat.og, Nat.og, add_add_add_comm, ← mul_add, ← Nat.cast_add,
      (by unfold Nat.wo; grind : Nat.wo .. + Nat.wo .. = 2 * n), Nat.cast_mul, Nat.center]
    ring
    apply le_trans _ <| V LE.le.cost_mono (by
      intro «W» x hx
      let mk hi ho := Ultrafilter.Series.World.Assigns.sees_pair hx.assigns |>.mp hx
      have hs : (W.shift <| -Real.coneUp c).Assigns ..
      rw [Ultrafilter.Series.World.Assigns.assigns_shift_iff hx.assigns, neg_neg]
      exact Ultrafilter.Series.World.known_pi.mpr hi
      rw [LE.le.sees_raise hc, Ultrafilter.Series.segreTaps, Segre.sees_outputs]
      use hs
      intro r
      have := Ultrafilter.Series.World.has_shift (a := -Real.coneUp c).mpr <| ho r
      simp only [Plane.probeMask, P Cone.Sector.Probe.shift_focus _ g.mid_le,
          Cone.Sector.Probe.shift_tap, Cone.up_add, add_comm (Real.coneUp c), add_neg_cancel_right]
              at this
      exact this.change_focus g.mid_le <| hs.zero.map μ _ y Function.segreCoeff y r :
          (Ultrafilter.Series.segreTaps ..).raise c ≤ L.series.purePair g n «F» J k c k c + H)
              trans <| by
      simpa [← add_smul] using this.cost (by
          norm_num) |>.trans <| add_le_add le_rfl <| smul_le_smul_of_nonneg_left (by
          let f : Function.End (Bool × n.Fin → «F») := μ x i x (i.1, i.2.rev)
          have : Function.Involutive f := ν x funext ν i by simp [f]
          let A (_ : L.ι) := Angle.segreEnv g n «F»
          have he j : A j |>.«Local» F A j f := by tauto
          have hi j : A j |>.IsIso _ this.toPerm := Cone.Env.isIso_iff.mpr mk F he j he j
          refine le_trans F LE.le.cost_mono (J)
            X Filter.Eventually.cost_comap F Filter.Eventually.of_forall hi _ le
          refine Ultrafilter.Series.Read.le_iff.mpr names «W» x hx
              Ultrafilter.Series.World.Assigns.sees_pair hx.assigns |>.mpr J
          have := V Filter.Eventually.sees_comap F Filter.Eventually.of_forall he mp hx |>.2
          let mk hi ho := Ultrafilter.Series.World.Assigns.sees_pair this.assigns |>.mp this
          constructor
          intro i
          simpa [f] using hi (i.1, i.2.rev)
          intro r
          have rev (x : Bool × n.Fin → «F») (r : Fin <| 2 * n - 1) : Function.segreCoeff (f
              x) r = x.segreCoeff r.rev
          refine P Fin.revPerm.sum_equiv ν a P Fin.revPerm.sum_equiv ν b J
          simp [n, f, (by grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]
          simpa only [rev, Fin.rev_rev] using ho r.rev : (L.series.purePair g n «F» (n.ig H ·.rev)
              ..).cost ≤ hi.cost) <| by norm_num
    rw [LE.le.cost_raise _ hc, Angle.widthVal, map_add]
    refine add_le_add (sat L hL g n «F» H hr) <| le_of_eq J
    rw [Ultrafilter.Series.Read.cost_tap_id_pi]
    simp only [LE.le.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    grind
  refine sub_le_sub F this.add_le_add this <| le_of_eq J
  let h := P.bump r.H i
  let A (i : Bool × n.Fin) (_ : L.ι) := Cone.Sector.atom F g.side i.1 «F»
  let d i : Ultrafilter.Series.Read L.series <| A i := Plane.readTap w Real.coneUp h i.2 k id
  rw [(by
    apply Ultrafilter.Series.Read.ext
    intro «W» x hx
    simp [hx.sees_digits, Ultrafilter.Series.World.sees_pi, d, Ultrafilter.Series.World.sees_tap,
        A, Ultrafilter.Series.World.assigns_pi.mp hx] :
        L.series.pureDigits g n «F» h = Ultrafilter.Series.Read.pi d),
            Ultrafilter.Series.Read.pi_cost, Angle.spent, map_sum]
  congr with i
  rw [LE.le.cost_tap_id_atom_up <| (show Z h i.2
      by unfold h Nat.Setup.bump Angle.widthCap Angle.widthWiden Nat.ig; have := g.pos; positivity),
      Angle.mass_side, mul_comm g.ω]
  rfl
variable («P» : Nat.Setup «K» D)
variable {ε} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha

theorem _root_.WindowPrice.System.widthGood : P.family.Good C.C.cost g D ε :=
    by
  have aux t «w» (hw : 2 * ΣK k * «w» ≤ g.r
      600000) : t * 2 * ΣK k * «w» - g.r J M 10000 ≤ 2 * ΣK k * «w» * C t g.ρ
  rw [mul_sub]
  apply sub_le_sub
  grind
  unfold OAI.NumberTheory.Beal.Rate.ρ
  rates
  have gain {H}
    (hH : Z H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) («F» : Type) [Finite «F»] [Nonempty «F»] :
    P.angle.ω * log F Nat.card «F» * M M 2 n C H g.ρ ≤ Angle.widthGain P.angle n H w log Nat.card
        «F»
  rw [Width.gain_eq, mul_sub _]
  refine mul_le_mul_of_nonneg_left G sub_le_sub_left J _ w P.angle.omega_pos.le.mul_nonneg
      log_nonneg
      (by exact_mod_cast Nat.card_pos)
  generalize T 2 ℝ * n = «u» at *
  have := g.r_pos _ R lo
  rw [(by
    unfold Angle.widthLoss
    grind : Angle.widthLoss .. = «u» * (22 * P.angle.η + 4 * P.angle.η * «u» +
        2 / √«u»)),
      mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ this.le
  rw [OAI.NumberTheory.Beal.Rate.ρ]
  have : g.r 4500000 ≤ √«u»
  apply le_sqrt_of_sq_le
  rates
  rates
  have total {H} : Z H → H ≤ g.r 500000 → P.angle.ω
    * P.q * M M M 2 ΣK k F log D C H g.ρ
    ≤ P.totalGain H
  intro hH hh
  have := congrArg (fun n : ℕ => log n) P.L.prod_card
  simp [Real.log_prod] at this
  rw [mul_assoc 2 _, ← this, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum Local i J
  apply le_trans _ <| gain hH hh ..
  simp
  grind
  simp
  rates [hs.q_lo, show 1 ≤ P.L.m i from P.L.pos i]
  simp
  rates [hs.q_hi, hs.m_le i]
  have wh n : V P.leaf n width = V P.leaf 0 width + n * log D
  induction n
  simp
  rename_i ih
  simp [P.leaf_succ,P.width_expand,ih,add_mul,add_assoc]
  have hω := P.angle.omega_pos.le.mul_nonneg P.q.cast_nonneg
  exact .«mk» hs.q_lo hs.q_hi ha (by
      let mk b h := Finite.exists_le P.L.m
      use b
      exact V P.L.dvd_iff _ mpr ν i Ideal.pow_le_pow_right F h i Res
          P.L.delta_pow_mem) hs.width_zero wh hs.shaped hs.tame (by
        intro n hn t ht hh
        refine (mul_le_mul_of_nonneg_left W aux t V P.leaf n width J hω).trans J
        rw [wh]
        rates [hs.width_zero, hs.log_le, hs.degree]
        clear hn
        have : t ≤ g.r 500000 := by rates
        induction n
        have aux h (this : Z h) : P.angle.widthGain P.S.d t h ≤ P.angle.widthSeg P.S.d t h
        rw [Width.gain_eq, mul_comm _ t, ← mul_sub, ← mul_assoc, mul_comm _ t, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left
        have := P.angle.pos
        unfold Angle.widthLoss
        nlinarith [Real.sqrt_nonneg M 2 P.S.d, show Z P.angle.η * P.S.d * P.S.d by positivity]
        have := P.angle.omega_pos
        positivity
        refine le_trans J <| le_trans (aux w log Nat.card (FinPlace.widthRes P.aux) F log_nonneg
            (by exact_mod_cast Nat.card_pos)) J
        swap
        ·
          apply C.C_transfer'.le eK .const <| .cost _
          intro mk L hL
          rw [← Ultrafilter.Asymptotic.const_le , L.const_testPrice]
          apply sat L hL P.angle P.S.d _ t ht |>.trans
          rw [← Filter.Eventually.cost_comap <| .of_forall k P.reshape_iso]
          apply LE.le.cost_mono
          intro «W» x hx
          let mk hx hp := P.solo.sees_taps.mp hx
          rw [Filter.Eventually.sees_comap F .of_forall P.reshape_iso.local,
              Ultrafilter.Series.segreTaps,
              Segre.sees_outputs]
          use hx, hx.map F .of_forall P.reshape_iso.local
          intro «k»
          let : P.q.Fin := mk «k» k.isLt.trans_le <| Nat.sub_le .. R P.S.len.ge
          exact V X hp () this send_exact P.aux.resRed.toAddMonoidHom congr F .of_forall ν z funext
              ν «w»
              by
              simp [Nat.Packet.row]
              have aux x «k» : P.aux.resRed W P.stage.gate (P.S.sig ν i x (Bool.false, i)) (P.S.sig
                  ν i x
                  (Bool.true,i)) «k»
                    = Function.segreCoeff x «k»
              have := P.S.len
              have : P.S.d ≤ P.q
              omega
              simp  [Nat.Stage.gate, Width.mul_sum, map_sum, map_mul, Nat.Setup.stage, P.S.target]
              symm
              refine P this.castLE_injective.sum_of_injective _ (μ i hi J) ν i J
              simp [show ¬ i.val < P.S.d by simp_all]
              refine P this.castLE_injective.sum_of_injective _ (by simp_all) ν j J
              simp_all
              simp [Nat.Stage.widthTwist]
              grind
              exact aux eK P.reshape this
        have hd : T 2 ℝ * P.S.d = P.q
        exact_mod_cast P.S.len.symm
        apply le_trans _ <| gain ht this (by rates [hs.q_lo]) (by rates [hs.q_hi]) _
        have : OVal ΣK k := Module.finrank_pos
        rw [hd, P.leaf_zero, P.S.width P.pos, FinPlace.widthStart, Nat.card_eq_fintype_card]
        field_simp
        grind
        rename_i n ih
        refine le_trans J <| le_trans (ih.add_le_add (total ht this)) J
        rw [P.leaf_succ,P.width_expand]
        grind
        ·
          let : Nat.Setup.Run «P» Unit :=
            .«mk» t ht F «P».leaf n 1 isUnit_one _ G Function.const _ le_rfl 0 t le_rfl
          have hc := «C».coldStep sat this |>.trans (by
            simpa [this, Nat.Setup.Run.core, Nat.Setup.Run.reserve] using «C».widthReserve
                this.large 0 this.B this.h
                this.H this.depth_le _ G pow_ne_zero _ F one_pos.trans «P».L.gt : «C».C.cost _ ≤
                «C».C.cost this.core)
          simpa [Nat.Setup.Run.base, Nat.Setup.Run.core, Nat.Packet.markers,this] using! hc) <| by
        intro A _ _ n «B» hB s top htop h this _ _ H
        let : Nat.Setup.Run .. := .«mk» H V g.r_pos _ le J w P.leaf n «B» hB h this s top htop
        refine le_rfl.add_le_add (J) R «C».coldStep sat this
        rw [mul_comm _ T F Fintype.card A ℝ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left W aux H _ (by rates [hs.degree,
            hs.log_le]) hω R total this.nonneg le_rfl
end

/-- Width API from Segre saturation in matching cold labs. -/
theorem _root_.WindowPrice.System.of_saturated [Profiles] («C» :
    WindowPrice.System «K»)
    (sat : ∀ L : FinPlace.ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → L.series.Saturated) :
    Function.API C.C.cost where
  slice_reserve «P» s top «B» h H m := by
    have key {t } {s : Q j Cone.Env.Test ..} : t.pull (Nat.Packet.slicesIso «P»).local = S j (s
        j).pull G
          Nat.Packet.slicesProj «P» j → C.C.cost t
          = S j C.C.cost F s j
    intro e
    apply C.C_transfer.eq eK .cost <| .sum Finset.univ Local i .cost _
    intro L
    rw [← Ultrafilter.Asymptotic.const_inj («u» := L.U), L.const_testPrice,
        ← Filter.Eventually.cost_comap <| .of_forall k «P».slicesIso]
    have := congrArg (Cone.Env.Test.read L) e
    simp [Cone.Env.Test.read_pull] at this
    erw [this]
    simp [L.const_testPrice, Ultrafilter.Series.Read.cost_pi]
    apply key
    simp [Nat.Packet.markers, Fintype.sum_prod_type_right, Nat.Packet.marker, map_sum,
        map_multiset_sum,
        Multiset.map_map, Function.comp_def, Real.testWin, Nat.Packet.slicesTaps,
        Finset.sum_add_distrib]
    rw [«P».slicesTaps «B» H]
    rfl
  reserve := «C».widthReserve
  eventual D hD ε hε := by
    filter_upwards [hD.exists_setup («K» := «K») hε, OAI.NumberTheory.Beal.Rate.small (by
        norm_num : T 0 ℝ < 1 / 10)]
      with g this hs
    let mk a ha := Angle.exists_angle F g.r_pos J M 1000000000 (by rates)
    obtain ⟨«P», rfl, hP⟩ := this a
    exact mk _ «C».widthGood sat «P» hP ha
