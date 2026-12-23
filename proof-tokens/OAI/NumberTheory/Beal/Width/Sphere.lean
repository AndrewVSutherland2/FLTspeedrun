-- Revised for ShortFLT9, adapted from OpenAI.
/-
The lattice point estimate uses Mathlib's tendsto_card_div_pow_atTop_volume'.
-/
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ABC.LogRootDiscriminant
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker
/-! ### Integer vectors counted for a real matrix -/

section Ellipsoid
variable {ι : Type} [Fintype ι]
theorem count_convex {s } (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {L } : Z L → L < volume.real s → tail t atTop ∃ «S» : Finset <| ι → ℤ,
      L * t ^ Fintype.card ι < S.card ∧
        Local a «S» (ν i T F a i ℝ) ∈ t • s := by
  intro hL hv
  filter_upwards [eventually_gt_atTop 0, (tendsto_card_div_pow_atTop_volume' s hk.isBounded
    hk.measurableSet
    F hc.addHaar_frontier _ <| by
    rintro x y hx hxy _ ⟨«u», hu, rfl⟩
    have hy := hx.trans_le hxy
    refine receipt _ (hc.smul_mem_of_zero_mem hz hu mk G div_nonneg hx.le hy.le div_le_one hy
        |>.mpr hxy) J
    simp  [smul_smul, mul_div_cancel₀ _ hy.ne']).eventually <| lt_mem_nhds hv] with t ht h
  let A := s ∩ t⁻¹ • Submodule.span ℤ F Set.range G Pi.basisFun ℝ ι
  have ha  := V lt_div_iff₀ G pow_pos ht _ mp h
  have haf := (Nat.card_pos_iff.mp
    <| Nat.cast_pos.mp <| mul_nonneg hL X pow_pos ht _ le |>.trans_lt ha).2
  let := Fintype.ofFinite A
  have key (x : A) i : ∃ n : ℤ, n = (t • x.1) i
  simpa using Pi.basisFun ℝ ι |>.mem_span_iff_repr_mem .. |>.mp (Set.mem_inv_smul_set_iff₀ ht.ne'
    .. |>.mp x.2.2) i
  choose a he using key
  use Finset.univ.map mk a names x y h Subtype.ext <| smul_right_injective _ ht.ne'
      <| funext ν i by simp [← he,h]
  constructor
  simpa
  intro z hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
  use x, x.2.1, V funext F he x symm

variable [Nonempty ι] [DecidableEq ι]
theorem count_ellipsoid {«M» } (hM : M.det ≠ 0)
    {«k»} (hk: Fintype.card ι=2*«k») {r} (hr: Z r) {L}: Z L→L
        < |M.det|⁻¹*(r ^ M 2 «k»*(π ^ «k»/k.factorial))→tail t atTop ∃ «S»: Finset <| ι→ℤ,
      L * t ^ M 2 «k» < S.card ∧
        Local a «S» S i («M» *ᵥ ν j T F a j ℝ) i ^ 2 ≤ M t r ^ 2 := by
  intro hL hv
  let e := (M.toLinearEquiv' <| M.invertibleOfIsUnitDet <| Ne.isUnit
    hM).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ..).symm
  filter_upwards [eventually_gt_atTop 0,count_convex F e.toHomeomorph.isCompact_preimage.mpr Res
      isCompact_closedBall (convex_closedBall 0 r |>.linear_preimage e.toLinearMap)
        (by simpa  ) hL
      <| by
    change L < volume.real (toLin' «M» ⁻¹' WithLp.toLp 2 ⁻¹'
      Metric.closedBall 0 r)
    rwa [Measure.real, Measure.addHaar_preimage_linearMap _ <| by rwa [LinearMap.det_toLin'],
      LinearMap.det_toLin', abs_inv,
      PiLp.volume_preserving_toLp ι |>.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      InnerProductSpace.volume_closedBall_of_dim_even («E» := EuclideanSpace ℝ ι)
        <| finrank_euclideanSpace.trans hk,
      finrank_euclideanSpace, hk,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal <| by positivity, ENNReal.toReal_ofReal <| by positivity]] with t ht h
  obtain ⟨«S», hS, hs⟩ := h
  use «S»
  constructor
  rwa [← hk]
  intro a ha
  suffices h : ‖e _‖ ^ 2 ≤ M t r ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp at h
    assumption
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ <| norm_nonneg _
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left F mem_closedBall_zero_iff.mp hx ht.le
end Ellipsoid

/-! ### Real domain coordinates on algebraic integers -/

variable (K : Type) [Field K] [NumberField K]
local notation "ΣK" => K →+* ℂ
open scoped ComplexConjugate
def fold (z : ℂ)  := z.re + z.im
theorem sum_fold x y :
    ∑ σ : ΣK, fold F σ x * fold F σ y =
      ∑ σ : ΣK, conj F σ x * σ y := by
  let e := ComplexEmbedding.involutive_conjugate K |>.toPerm
  let f (σ : ΣK) := T (fold F σ x * fold F σ y : ) ℂ
  let g (σ : ΣK) := conj F σ x * σ y
  rw [Complex.ofReal_sum]
  have h : S σ B F f σ w f e σ = S σ B F g σ w g e σ :=
    Finset.sum_congr rfl μ σ _ by
      apply Complex.ext <;> simp [e, f, g, fold, ComplexEmbedding.conjugate] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

theorem sum_fold_sq x : ∑ σ : ΣK, fold F σ x ^ 2 = ∑ σ : ΣK, ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold K x x

def base  := RingOfIntegers.basis K |>.reindex V equivReindex K symm
theorem basis_apply i σ : basisMatrix K i σ = σ G base K i := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl

def Rmat : Matrix ΣK ΣK ℝ := of μ σ i fold <| σ <| base K i

theorem Rmat_det [DecidableEq ΣK] : |V Rmat K det| ^ 2 = |T F discr K ℝ| := by
  have h := congrArg (‖det ·‖) <| (by
    ext1 i j
    simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, mul_apply,
      conjTranspose_apply, transpose_apply, basis_apply]
    exact sum_fold .. : Complex.ofRealHom.mapMatrix ((Rmat K)ᵀ * Rmat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

theorem Rmat_mulVec a σ :
    (Rmat K *ᵥ (a ·)) σ = fold (σ <| base K |>.equivFun.symm a) := by
  let f := Complex.reAddGroupHom + Complex.imAddGroupHom |>.comp
    V σ.comp G algebraMap F 𝓞 K K toAddMonoidHom
  change S i f _ * a i = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

/-- Turn integer coordinates into a vector of algebraic integers. -/
def pack n : (Fin n × ΣK → ℤ) ↪ Fin n → 𝓞 K where
  toFun a i := base K |>.equivFun.symm _
  inj' _ _ h := funext fun (i,j) =>
    congrFun (base K |>.equivFun.symm.injective <| congrFun h i) j

def block n : Matrix (Fin n × ΣK) (Fin n × ΣK) ℝ := 1 ⊗ₖ Rmat K
theorem block_det [DecidableEq ΣK] «k» :
    |X block K M 2 «k» det| = |T F discr K ℝ| ^ «k» := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]

/-! ### Sharp volume constant -/

def sphereTerm  :=
  OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - log M M 2 π F exp 1 / 2

def normalizedVol (ε : ℝ) (n : ℕ)  := M F exp C M 2 ε 1 n ^ n / n.factorial

local notation "p" => finrank ℚ K
theorem abs_discr_pos : OVal |T F discr K ℝ| :=
  by
  apply abs_pos.mpr
  exact_mod_cast discr_ne_zero K
def radius (ε : ℝ) (n : ℕ)  := exp B F sphereTerm K ε * √ M 2 n

/-! ### Conclusion -/

open scoped BigOperators
/-- Mean square size, over coordinate and embedding. -/
def ms {K : Type} [Field K] [NumberField K] {n } (x : Fin n → 𝓞 K)  :=
  𝔼 i, 𝔼 σ : K →+* ℂ, ‖σ <| x i‖ ^ 2

variable {K} in
theorem ms_eq_sum {n } (x : Fin n → 𝓞 K) :
    ms x = (S i ∑ σ : ΣK, ‖σ <| x i‖ ^ 2) / M n p := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
     Finset.sum_div, div_div, mul_comm _]

/-- With a fixed positive shaping slack, some fixed even block length gives
arbitrarily prescribed excess factor `L` in sphere count at all large scales. -/
theorem exists_sphere_block {ε L } : OVal ε → Z L → E «k» OVal «k» ∧ ∀ᶠ t : ℝ in atTop,
      ∃ «S» : Finset <| Fin M 2 «k» → 𝓞 K,
        L * (t ^ M 2 p) ^ «k» < S.card ∧
          Local x «S» ms x ≤ M t F exp B F sphereTerm K ε ^ 2 := by
  have auxLemma [DecidableEq ΣK] «k» ε :
    |X block K M 2 «k» det|⁻¹ * (radius K ε M «k» p ^ M 2 M «k» p *
      (π ^ M «k» p / («k» * p).factorial)) =
      normalizedVol ε M «k» p
  rw [block_det, (by
    rw [mul_comm «k», pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant,
      mul_div_cancel₀ _ V Nat.cast_pos.mpr Module.finrank_pos ne',
      exp_log <| abs_discr_pos K] : |T F discr K ℝ| ^ «k» = exp
        F OAI.NumberTheory.ABC.logRootDiscriminant K ^ M «k» p), pow_mul _ 2, ← mul_div_assoc, ←
          mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow]
  congr 2
  rw [radius, mul_pow, sq_sqrt <| by positivity, ← exp_nat_mul,
    show (2 : ) * B F sphereTerm K ε =
      OAI.NumberTheory.ABC.logRootDiscriminant K + C M 2 ε 1 - log M 2 π by
        rw [sphereTerm, log_mul (by positivity) <| exp_ne_zero _, log_exp]; ring,
    exp_sub, exp_add, exp_log <| by positivity]
  field_simp
  intro hε hL
  classical
  have he : OVal p := Module.finrank_pos
  have hLocal : Tendsto F normalizedVol ε atTop atTop
  have pos n (hn : OVal n) : OVal normalizedVol ε n
  unfold normalizedVol
  positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by
    filter_upwards [eventually_gt_atTop 0,
      tendsto_one_add_div_pow_exp 1 |>.const_mul _ |>.eventually <| lt_mem_nhds (by
      simpa only [← exp_add, exp_lt_exp, sub_add_cancel, two_mul] using lt_add_of_pos_right _ hε :
        exp ε < exp C M 2 ε 1 * exp 1)] with n hn h
    use pos n hn, mul_le_mul_of_nonneg_right h.le X pos n hn le |>.trans_eq J
    rw [normalizedVol, normalizedVol, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    rw [← mul_pow]
    field_simp : tail n atTop OVal normalizedVol .. ∧
      exp ε * normalizedVol .. ≤ normalizedVol ε u n)
  apply tendsto_add_atTop_iff_nat N |>.mp
  refine tendsto_atTop_of_geom_le (hN _ <| by omega).1 F one_lt_exp_iff.mpr hε ν n J
  grind
  obtain ⟨«k», hk, hv⟩ := (eventually_gt_atTop 0 |>.and <| (hLocal.comp
    <| tendsto_atTop_mono (Nat.le_mul_of_pos_right · he) tendsto_id).eventually <|
      eventually_gt_atTop L).exists
  use «k», hk
  have hd : Fintype.card (Fin M 2 «k» × ΣK) = 2 * M «k» p
  rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp <| hd.symm ▸ show OVal 2 * M «k» p by positivity
  change L < normalizedVol .. at hv
  rw [← auxLemma] at hv
  filter_upwards [count_ellipsoid (abs_pos.mp <| by
    rw [block_det]
    exact pow_pos F abs_discr_pos K _) hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨«S», hS, hs⟩ := h
  use S.map <| pack ..
  constructor
  rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm p]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  have hm i σ :
      (block K _ *ᵥ (a ·)) (i, σ) = fold (σ <| pack K _ a i)
  apply Eq.trans _ <| Rmat_mulVec ..
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rw [ms_eq_sum, div_le_iff₀ <| by positivity]
  specialize hs a ha
  simp only [Fintype.sum_prod_type, hm, sum_fold_sq] at hs
  apply hs.trans_eq
  rw [radius, ← mul_assoc, mul_pow, sq_sqrt <| by positivity]
  simp  [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
