import OAI.NumberTheory.Beal.Angle.Small
import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.Segre.Twin
import OAI.NumberTheory.Beal.Width.Laws
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Rate.Tactic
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
namespace OAI.NumberTheory.Beal.Width
section
open NumberField Module Matrix Filter MeasureTheory Real Pointwise Kronecker
section

/-! ### Integer vectors counted for a real matrix -/
variable {ι : Type} [Fintype ι]

theorem count_convex {s } (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {«L» } : Z «L» → «L» < volume.real s → tail t atTop ∃ «S» : Finset <| ι → ℤ,
      «L» * t ^ Fintype.card ι < S.card ∧
        Local a «S» (ν i T F a i ℝ) ∈ t • s := by
  intro hL hv
  filter_upwards [eventually_gt_atTop 0, (tendsto_card_div_pow_atTop_volume' s hk.isBounded
    hk.measurableSet
    F hc.addHaar_frontier _ <| by
    rintro x y hx hxy _ ⟨«u», hu, rfl⟩
    have := hx.trans_le hxy
    refine receipt _ (hc.smul_mem_of_zero_mem hz hu mk G div_nonneg hx.le this.le div_le_one this
        |>.mpr hxy) J
    simp  [smul_smul, mul_div_cancel₀ _ this.ne']).eventually <| lt_mem_nhds hv] with t ht h
  let A := s ∩ t⁻¹ • Submodule.span ℤ F Set.range G Pi.basisFun ℝ ι
  have  := V lt_div_iff₀ G pow_pos ht _ mp h
  have := (Nat.card_pos_iff.mp
    p Nat.cast_pos.mp mul_nonneg hL X pow_pos ht _ le |>.trans_lt this).2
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
    {«k»} (hk: Fintype.card ι=2*«k») {r} (hr: Z r) {«L»}: Z «L»→«L»
        < |M.det|⁻¹*(r ^ M 2 «k»*(π ^ «k»/k.factorial))→tail t atTop ∃ «S»: Finset <| ι→ℤ,
      «L» * t ^ M 2 «k» < S.card ∧
        Local a «S» S i («M» *ᵥ ν j T F a j ℝ) i ^ 2 ≤ M t r ^ 2 := by
  intro hL hv
  let := (M.toLinearEquiv' p M.invertibleOfIsUnitDet Ne.isUnit
    hM).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ..).symm
  filter_upwards [eventually_gt_atTop 0,count_convex F this.toHomeomorph.isCompact_preimage.mpr Res
      isCompact_closedBall (convex_closedBall 0 r |>.linear_preimage this.toLinearMap)
        (by simpa  ) hL
      <| by
    change «L» < volume.real (toLin' «M» ⁻¹' WithLp.toLp 2 ⁻¹'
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
  suffices h : ‖this _‖ ^ 2 ≤ M t r ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp at h
    assumption
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ <| norm_nonneg _
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left F mem_closedBall_zero_iff.mp hx ht.le

/-! ### Real domain coordinates on algebraic integers -/

variable («K» : Type) [Field «K»] [NumberField «K»]
local notation "ΣK" => «K» →+* ℂ
open  ComplexConjugate
def fold (z : ℂ)  := z.re + z.im

theorem sum_fold x y :
    ∑ σ : ΣK, fold F σ x * fold F σ y =
      ∑ σ : ΣK, conj F σ x * σ y := by
  let e := ComplexEmbedding.involutive_conjugate «K» |>.toPerm
  let f (σ : ΣK) := T (fold F σ x * fold F σ y : ) ℂ
  let g (σ : ΣK) := conj F σ x * σ y
  rw [Complex.ofReal_sum]
  have : S σ B F f σ w f e σ = S σ B F g σ w g e σ :=
    Finset.sum_congr rfl μ σ _ by
      apply Complex.ext <;> simp [e, f, g, fold] <;> ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this

theorem sum_fold_sq x : ∑ σ : ΣK, fold F σ x ^ 2 = ∑ σ : ΣK, ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold «K» x x
def base  := RingOfIntegers.basis «K» |>.reindex V equivReindex «K» symm

theorem basis_apply i σ : basisMatrix «K» i σ = σ G base «K» i := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl
def Rmat : Matrix ΣK ΣK ℝ := of μ σ i fold p σ base «K» i

theorem Rmat_det [DecidableEq ΣK] : |V Rmat «K» det| ^ 2 = |T F discr «K» ℝ| := by
  have := congrArg (‖det ·‖) <| (by
    ext1 
    simp only [ mul_apply,
      conjTranspose_apply, transpose_apply, basis_apply]
    exact sum_fold .. : Complex.ofRealHom.mapMatrix ((Rmat «K»)ᵀ * Rmat «K») =
      (basisMatrix «K»)ᵀᴴ * (basisMatrix «K»)ᵀ)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at this
  rw [← abs_pow, this, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

theorem Rmat_mulVec a σ :
    (Rmat «K» *ᵥ (a ·)) σ = fold p σ base «K» |>.equivFun.symm a := by
  let := Complex.reAddGroupHom + Complex.imAddGroupHom |>.comp
    V σ.comp G algebraMap F 𝓞 «K» «K» toAddMonoidHom
  change S i this _ * a i = this _
  rw [Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

/-- Turn integer coordinates into a vector of algebraic integers. -/
def pack n : (Fin n × ΣK → ℤ) ↪ Fin n → 𝓞 «K» where
  toFun a i := base «K» |>.equivFun.symm _
  inj' _ _ h := funext fun (i,j) =>
    congrFun (base «K» K equivFun.symm.injective congrFun h i) j
def block n : Matrix (Fin n × ΣK) (Fin n × ΣK) ℝ := 1 ⊗ₖ Rmat «K»

theorem block_det [DecidableEq ΣK] «k» :
    |X block «K» M 2 «k» det| = |T F discr «K» ℝ| ^ «k» := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]

/-! ### Sharp volume constant -/

def sphereTerm  :=
  OAI.NumberTheory.ABC.logRootDiscriminant «K» / 2 - log M M 2 π F exp 1 / 2
def normalizedVol ε  (n : ℕ)  := M F exp C M 2 ε 1 n ^ n / n.factorial
local notation "L" => finrank ℚ «K»

theorem abs_discr_pos : OVal |T F discr «K» ℝ| :=
  by
  apply abs_pos.mpr
  exact_mod_cast discr_ne_zero «K»
def radius ε  (n : ℕ)  := exp B F sphereTerm «K» ε * √ M 2 n

/-! ### Conclusion -/

open  BigOperators

/-- Mean square size, over coordinate and embedding. -/
def ms {«K» : Type} [Field «K»] [NumberField «K»] {n } (x : Fin n → 𝓞 «K»)  :=
  𝔼 i, 𝔼 σ : «K» →+* ℂ, ‖σ <| x i‖ ^ 2

variable {«K»} in
theorem ms_eq_sum {n } (x : Fin n → 𝓞 «K») :
    ms x = (S i ∑ σ : ΣK, ‖σ <| x i‖ ^ 2) / M n L := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
     Finset.sum_div, div_div, mul_comm _]

/-- With a fixed positive shaping slack, some fixed even block length gives
arbitrarily prescribed excess factor `L` in sphere count at all large scales. -/
theorem exists_sphere_block {ε «L» } : OVal ε → Z «L» → E «k» OVal «k» ∧ ∀ᶠ t : ℝ in atTop,
      ∃ «S» : Finset <| Fin M 2 «k» → 𝓞 «K»,
        «L» * (t ^ M 2 L) ^ «k» < S.card ∧
          Local x «S» ms x ≤ M t F exp B F sphereTerm «K» ε ^ 2 := by
  have auxLemma [DecidableEq ΣK] «k» ε :
    |X block «K» M 2 «k» det|⁻¹ * (radius «K» ε M «k» L ^ M 2 M «k» L *
      (π ^ M «k» L / («k» * L).factorial)) =
      normalizedVol ε M «k» L
  rw [block_det, (by
    rw [mul_comm «k», pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant,
      mul_div_cancel₀ _ V Nat.cast_pos.mpr Module.finrank_pos ne',
      exp_log <| abs_discr_pos «K»] : |T F discr «K» ℝ| ^ «k» = exp
        F OAI.NumberTheory.ABC.logRootDiscriminant «K» ^ M «k» L), pow_mul _ 2, ← mul_div_assoc, ←
          mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow]
  congr 2
  rw [radius, mul_pow, sq_sqrt <| by positivity, ← exp_nat_mul,
    show _ * B F sphereTerm «K» ε =
      OAI.NumberTheory.ABC.logRootDiscriminant «K» + C M 2 ε 1 - log M 2 π by
        rw [sphereTerm, log_mul (by positivity) <| exp_ne_zero _, log_exp]; ring,
    exp_sub, exp_add, exp_log <| by positivity]
  field_simp
  intro hε hL
  classical
  have he : OVal L := Module.finrank_pos
  have : Tendsto F normalizedVol ε atTop atTop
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
  obtain ⟨«k», hk, hv⟩ := (eventually_gt_atTop 0 K and (this.comp
    <| tendsto_atTop_mono (Nat.le_mul_of_pos_right · he) tendsto_id).eventually <|
      eventually_gt_atTop «L»).exists
  use «k», hk
  have hd : Fintype.card (Fin M 2 «k» × ΣK) = 2 * M «k» L
  rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp <| hd.symm ▸ show OVal 2 * M «k» L by positivity
  change «L» < normalizedVol .. at hv
  rw [← auxLemma] at hv
  filter_upwards [count_ellipsoid (abs_pos.mp <| by
    rw [block_det]
    exact pow_pos F abs_discr_pos «K» _) hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨«S», hS, hs⟩ := h
  use S.map <| pack ..
  constructor
  rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm L]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  have hm i σ :
      (block «K» _ *ᵥ (a ·)) (i, σ) = fold p σ pack «K» _ a i
  apply Eq.trans _ <| Rmat_mulVec ..
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rw [ms_eq_sum, div_le_iff₀ <| by positivity]
  specialize hs a ha
  simp  [Fintype.sum_prod_type, hm, sum_fold_sq] at hs
  apply hs.trans_eq
  rw [radius, ← mul_assoc, mul_pow, sq_sqrt <| by positivity]
  simp  [ mul_assoc]
end
open OAI.NumberTheory.Transcendence.Arith BigOperators Classical
section
variable {«X» Y : Type} [Fintype «X»] [Nonempty «X»] [Fintype Y]
def miss («p» : «X» → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range «p») F Classical.propDecidable _ 0 1

/-- Centered collision kernel. -/
def ker (x y : Y)  := (if x = y then T F Fintype.card Y ℝ else 0) - 1

theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  simp [Fintype.expect_eq_sum_div_card, ker]

theorem exists_projection {I : Type} [Fintype I] [Nonempty I] («p» : I → «X» → Y)
    (h : R x z x ≠ z → 𝔼 i, ker G «p» i x G «p» i z = 0) :
    E i 𝔼 y, miss F «p» i y ≤ Fintype.card Y / Fintype.card «X» := by
  have auxLemma («p» : «X» → Y) : 𝔼 y, miss «p» y ≤ 𝔼 x, 𝔼 z, ker F «p» x F «p» z
  have auxLemma (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z
  have : Nonempty Y := .intro x
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left <| Finset.mem_univ _,
    mul_div_cancel_right₀ _ <| by positivity]
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker F «p» x y) ^ 2 := by
      apply Finset.expect_le_expect
      intro y _
      unfold miss
      split
      exact sq_nonneg _
      rename_i h
      have hn x : «p» x ≠ y := (h ⟨x, ·⟩)
      simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      simp [Finset.expect_comm, auxLemma]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty <| by
    apply (Finset.expect_le_expect μ i _ auxLemma _).trans
    rw [Finset.expect_comm]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ <| by positivity
    rw [Fintype.sum_eq_single x μ z hz h x z <| Ne.symm hz]
    simp [ker]

omit [Fintype «X»] [Nonempty «X»] in
theorem exists_pair [AddCommGroup Y] {«p» : «X» → Y} (h : 𝔼 y, miss «p» y < 1 / 2)
    z : ∃ x y, «p» x - «p» y = z := by
  obtain  := Finset.exists_lt_of_expect_lt Finset.univ_nonempty (by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv F Equiv.addLeft z (miss «p» <| z + ·) _ k rfl]
    exact add_lt_add h h K trans_eq add_halves _ : 𝔼 y, B Res miss G miss «p» y < 1)
  grind [miss]

theorem matrix_project {«X» «F» } [Fintype «X»] [Nonempty «X»] [Field «F»] [Fintype «F»]
    {q d } (v : «X» → Fin q → «F») : Function.Injective v → ∃ «M» : Matrix F Fin d ..,
      𝔼 y, miss («M» *ᵥ v ·) y ≤ Fintype.card «F» ^ d / Fintype.card «X» := by
  have auxLemma {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : Q y E j Q i g B i j - f B i j = g i - f i + y) : 𝔼 i, ker F f i .. = 0
  have e y : 𝔼 i, ker F f i B F g i y = 𝔼 i, ker F f i ..
  obtain ⟨j, hj⟩ := h y
  apply Fintype.expect_equiv <| Equiv.addRight j
  intro i
  simp  [ker, (by
    rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm] : f i = g i + y ↔ 
      _ = g _)]; rfl
  rw [← Fintype.expect_const (ι := Y) <| 𝔼 i, ker ..,
    ← Finset.expect_congr rfl μ y _ e y, Finset.expect_comm]
  have a i : 𝔼 y, ker _ B F g i y = 0 :=
    (Fintype.expect_equiv F Equiv.addLeft _ _ _ k rfl).trans p expect_ker f i
  simp_rw [a, Fintype.expect_const]
  intro hv
  rw [show T F Fintype.card «F» ℝ ^ d = Fintype.card (Fin d → «F») by simp]
  apply exists_projection
  intro x z h
  apply auxLemma
  obtain ⟨j, hj⟩ := Function.ne_iff.mp <| hv.ne h.symm
  intro y
  let  := of μ i j' if j' = j then y i / (v z j - v x j) else 0
  use this
  intro
  simp  [← mulVec_sub]
  rw [add_mulVec, (by
    funext 
    simpa [mulVec,dotProduct,this] using div_mul_cancel₀ _ <| sub_ne_zero.mpr hj: this *ᵥ
        _ =
      y)]

/-! ### Auxiliary prime -/

variable {«K» : Type} [Field «K»] [NumberField «K»]
local notation "L" => finrank ℚ «K»
local notation "ΣK" => «K» →+* ℂ

/-- Residue field. -/
def «Res» (v : FinPlace «K»)  := 𝓞 «K» ⧸ v.asIdeal
namespace «Res»
variable (v : FinPlace «K»)
instance : Field <| «Res» v := Ideal.Quotient.field _
instance : Fintype <| «Res» v := @Fintype.ofFinite _ <| Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem card : Fintype.card F «Res» v = Ideal.absNorm v.asIdeal :=
  Nat.card_eq_fintype_card (α := «Res» v).symm
def red : 𝓞 «K» →+* «Res» v := Ideal.Quotient.mk v.asIdeal
theorem red_surjective : Function.Surjective <| red v := Ideal.Quotient.mk_surjective
theorem red_eq_zero {x } : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem
end «Res»
variable (v : FinPlace «K»)

/-- Width at the auxiliary prime. -/
def start := log w Fintype.card «Res» v / M 2 L

theorem start_pow : exp F start v ^ M 2 L = Fintype.card F «Res» v := by
  have : OVal L := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ <| by positivity,
    exp_log <| by positivity]

theorem choose_prime {D : ℕ} (hD : OVal D) {«P» : ℝ → Prop} (h : tail t atTop «P» t) :
    E v T D F 𝓞 «K» ∉ v.asIdeal ∧ «P» w exp start v := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt <| t ^ M 2 L
  obtain ⟨«p», hp, hp'⟩ := Nat.exists_infinite_primes  u B D N
  have : Fact p.Prime := .«mk» hp'
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace «K» «p»)
  refine receipt v J ht _ J
  simpa [v.natCast_mem] using ν h by
    apply Nat.le_of_dvd hD h |>.not_gt
    omega
  have le : N ≤ Fintype.card F «Res» v
  rw [Res.card, v.absNorm_eq, hv]
  exact show N ≤ «p» by omega K trans Nat.le_self_pow (by have := v.f_pos; omega) «p»
  by_contra! h
  have := pow_le_pow_left₀ V exp_pos _ le h.le <| 2 * L
  rw [start_pow] at this
  exact hN.not_ge <| (by exact_mod_cast le : T N ℝ ≤  _).trans this

theorem vanish_short {v } {x : 𝓞 «K»} (hx : Res.red v x = 0)
    {r } : (∀ σ : ΣK, ‖σ x‖ ≤ r) → r < exp F start v ^ 2 → x = 0 := by
  intro h hr
  by_contra hne
  suffices T F Ideal.absNorm v.asIdeal ℝ < Ideal.absNorm v.asIdeal from lt_irrefl _ this
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd w abs_pos.mpr Algebra.norm_ne_zero_iff.mpr hne
        <| by simpa  using
          Int.dvd_natAbs.mpr p Ideal.absNorm_dvd_norm_of_mem Res.red_eq_zero v |>.mp hx
    _ = ‖algebraMap ℚ ℂ <| Algebra.norm ℚ T x «K»‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ L := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      apply (Finset.prod_le_prod₀ (k k norm_nonneg _) μ σ _ h σ.toRingHom).trans_eq
      simp
    _ <  _   :=
      pow_lt_pow_left₀ hr w V norm_nonneg _ trans h Classical.ofNonempty Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

/-! ### Candidates -/

variable {q : ℕ}

/-- Embedding on integers. -/
def embO (σ : ΣK) : 𝓞 «K» →+* ℂ := σ.comp <| algebraMap ..

/-- Mean-square size with margin. -/
def power «B»  (x : Fin q → 𝓞 «K»)  :=
  𝔼 i, 𝔼 σ , (1 + (‖embO σ <| x i‖ + «B») ^ 2)

/-- Coordinate size. -/
def Small «C»  (x : Fin q → 𝓞 «K»)  := Q i Q σ ‖embO σ <| x i‖ ≤ «C»

omit [NumberField «K»] in
theorem Small.sub {«C» } {x y : Fin q → 𝓞 «K»} : Small «C» x → Small «C» y → Small M 2 «C» C x y :=
    by
  intro hx hy i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact norm_sub_le .. K trans add_le_add Res hx <| hy ..
variable { x : Fin q → 𝓞 «K» }

theorem small_of_ms {«W» } (hW: Z «W»): ms x ≤ «W» ^ 2 → Small («W» * √ M q L) x :=
  by
  intro hx i σ
  have := i.pos
  have : OVal L := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ <| by positivity] at hx
  apply le_of_sq_le_sq _ <| by positivity
  rw [mul_pow, sq_sqrt <| by positivity]
  apply le_trans _ hx
  exact (Finset.single_le_sum (f := (‖· <| x i‖ ^ 2)) (k k sq_nonneg _)
    <| Finset.mem_univ σ).trans <| Finset.single_le_sum (f := (∑ τ : ΣK, ‖τ <| x ·‖ ^ 2))
    (k k Finset.sum_nonneg k k sq_nonneg _) <| Finset.mem_univ i

theorem power_bound [NeZero q] {«C» «B» } (hB : Z «B») : Small «C» x → power «B» x
    ≤ ms x + (1 + «B» ^ 2 + 2 * «C» * «B») :=
  by
  intro h
  calc
    _ ≤ 𝔼 i, 𝔼 σ , (‖ _‖ ^ 2 + (1 + «B» ^ 2 + 2 * «C» * «B»)) := by
      refine Finset.expect_le_expect μ i _ Finset.expect_le_expect μ σ _ J
      linarith  [mul_le_mul_of_nonneg_right G h i σ hB]
    _ = _ := by simp  [Finset.expect_add_distrib]; rfl

structure Candidates (v : FinPlace «K») «B» «L» «W» «C» q d where
  «X» : Type
  [fin : Fintype «X»]
  vec : «X» ↪ Fin q → 𝓞 «K»
  size : «L» * T w Fintype.card «Res» v ℝ ^ d ≤ Fintype.card «X»
  small x : Small «C» <| vec x
  bound x : power «B» F vec x ≤ «W» ^ 2
attribute [instance] Candidates.fin

theorem exists_candidates {D: ℕ} (hD: OVal D) {«B» «L» ε}: Z «B» → Z «L» → OVal ε →
    E v T D F 𝓞 «K» ∉ v.asIdeal ∧
    E «C» Z «C» ∧ 2 * «C» < exp F start v ^ 2 ∧
    E «k» OVal «k» ∧
      Nonempty (Candidates v «B» «L» M w exp start v F exp B F sphereTerm «K» ε «C» M 2 «k» «k») :=
          by
  let localVal := 1 + «B» ^ 2
  have auxLemma {A A' } (hA : OVal A) (h : A < A') «B» «C»  :
    tail t atTop M t A ^ 2 + B localVal M M 2 M t «C» «B» ≤ M t A' ^ 2
  have := sub_pos.mpr <| pow_lt_pow_left₀ h hA.le two_ne_zero
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop <| B localVal M M 2 «C» «B» / _] with t ht h
  linarith  [mul_le_mul_of_nonneg_left (div_le_iff₀ this |>.mp h) <| zero_le_one.trans ht,
    le_mul_of_one_le_left (show Z localVal by positivity) ht]
  intro hB hL hε
  obtain ⟨«k», hk, hs⟩ := exists_sphere_block «K» F half_pos hε hL
  let := exp <| sphereTerm «K» + ε / 2
  let «C» := this * √ M (2 * «k» : ) L
  obtain ⟨v, hv, ht, he, «S», hS, hms⟩ := choose_prime («K» := «K») hD
    <| eventually_gt_atTop M 2 «C» K and auxLemma F exp_pos _ (exp_lt_exp.mpr <| by linarith :
        this
      < exp B F sphereTerm «K» ε) .. |>.and hs
  let := exp <| start v
  have hsmall x (hx : x ∈ «S») : Small M this «C» x
  simpa only [ mul_assoc] using small_of_ms (by positivity) <| hms x hx
  refine ⟨v, hv, this * «C», by positivity, J, «k», hk, J⟩
  simpa [mul_left_comm, pow_two] using mul_lt_mul_of_pos_left ht <| exp_pos _
  have : NeZero  «k» := ⟨by positivity⟩
  exact ⟨«S»,
      Function.Embedding.subtype _,
      by rw [Fintype.card_coe, ← start_pow]; exact hS.le,
      ν x hsmall _ x.2,
      ν x power_bound hB G hsmall _ x.2 K trans add_le_add_left G hms _ x.2 _ |>.trans he⟩
variable {v : FinPlace «K»} {«B» «L» «W» «C» d}

theorem Candidates.repeatBlock (s : Candidates v «B» «L» «W» «C» q d)
    (hL: 1 ≤ «L») {m } (hm : OVal m) : Nonempty <| Candidates v «B» «L» «W» «C» M m q <| m * d := by
  let e :  _ ≃ Fin m × Fin q := finProdFinEquiv.symm
  let «u» (x : Fin m → s.X) i := s.vec F x (e i).1 (e i).2
  refine  ⟨_, mk «u» by
    intro x y h
    funext j
    apply s.vec.injective
    funext «k»
    simpa [«u»] using congrFun h <| e.symm (j, «k»), J, μ x i s.small _ _, J⟩
  rw [mul_comm m , pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right G le_self_pow₀ hL hm.ne' <| by positivity).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ p F mul_nonneg F zero_le_one.trans hL by positivity s.size _
  intro 
  have : NeZero m := .«mk» hm.ne'
  calc
    _ = 𝔼 j, power .. := by
      unfold power
      rw [← Finset.expect_product' (ι := Fin m)]
      exact Fintype.expect_equiv e _ _ k rfl
    _ ≤ _ := Finset.expect_le Finset.univ_nonempty k k s.bound _

/-- Short vectors representing every target after matrix and reduction. -/
theorem Candidates.encode: Candidates v «B» «L» «W» «C» q d → Z «B» → 2 < «L» → Z «C» → 2 * «C»
    < exp
    F start v ^ 2 → ∃ («T» : Matrix ..)
      (f : (Fin d → «Res» v) → Fin q → 𝓞 «K»),
      (Q y «T» *ᵥ (Res.red v <| f y ·) = y) ∧
      (Q y Small M 2 «C» <| f y) ∧
      𝔼 y, power «B» F f y ≤ (1 + 3 * «L»⁻¹) * «W» ^ 2 := by
  intro s hB hL hC hshort
  have  := Fintype.card_pos_iff.mp
    p Nat.cast_pos.mp lt_of_lt_of_le (by positivity) s.size
  obtain ⟨«T», h⟩ := matrix_project  _ <| by
    intro x y h
    refine s.vec.injective <| funext ν i sub_eq_zero.mp <| vanish_short J
      (s.small x |>.sub F s.small y i) hshort
    simp
    exact sub_eq_zero.mpr <| congrFun h i
  let «P» (x : Fin q → 𝓞 «K») := «T» *ᵥ ν i Res.red v <| x i
  let «p» x := «P» <| s.vec x
  have : 𝔼 y, miss .. ≤ «L»⁻¹ := h.trans <| by
    rw [← one_div, div_le_div_iff₀ (by positivity) <| two_pos.trans hL, one_mul, mul_comm]
    exact s.size
  have e y :
      E z «P» z = y ∧ Small M 2 «C» z ∧ power «B» z ≤ B 1 M 3 G miss «p» y * «W» ^ 2
  unfold miss
  split
  rename_i hy
  obtain ⟨x, rfl⟩ := hy
  use s.vec x, rfl, μ i σ s.small .. K trans le_mul_of_one_le_left hC one_le_two
  simpa using s.bound x
  obtain ⟨a, b, rfl⟩ := exists_pair (this.trans_lt <| by
    rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL) y
  refine ⟨_, J, s.small a K sub s.small b, J⟩
  simp  [ ← mulVec_sub]
  rfl
  let localVal := s.vec b
  let := s.vec a
  have : power «B» C this localVal ≤ 2 * (power «B» this + power «B» localVal)
  simp  [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply]
  refine Finset.expect_le_expect μ i _ Finset.expect_le_expect μ σ _ J
  linarith  [pow_le_pow_left₀ (by positivity) (by
    linarith [norm_sub_le G embO σ F this i <| embO σ <| localVal i] :
        ‖embO σ _ - embO σ _‖ + «B» ≤ ‖embO σ <|
      this i‖ + «B» + (‖embO σ <| localVal i‖ + «B»)) 2 |>.trans add_sq_le]
  linarith  [s.bound a, s.bound b]
  choose f hf hsmall hpow using e
  use «T», f, hf, hsmall, (Finset.expect_le_expect μ y _ hpow y).trans J
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

/-! ### Shape and existence -/

variable {v : FinPlace «K»} {D}

/-- Initial leaf and pre-matrix data. -/
structure Shape (v : FinPlace «K») (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  «M» : Matrix ..
  sig : (Fin d → «Res» v) → Fin q → 𝓞 «K»
  target x (i : Fin q) :
    Res.red v F («M» *ᵥ sig x) i = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : T D F 𝓞 «K» ^ 2 ∣ («M» *ᵥ x) i - x i
namespace Shape
variable («S» : Shape v D q)
def leaf : Leaf «K» q := .«mk» _ S.sig

theorem width : OVal q → S.leaf.width = start v := by
  intro hq
  have  := Nat.pos_of_mul_pos_left <| S.len ▸ hq
  change log (Fintype.card <| Fin S.d → «Res» v) / M q L = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start, show T q ℝ = 2 * S.d by
    exact_mod_cast S.len]
  field_simp

structure Bounds «B» ε «C»  where
  mat i : Small «C» <| S.M i
  signal x : Small «C» <| S.sig x
  power_le : 𝔼 x, power «B» F S.sig x ≤ exp (start v + sphereTerm «K» + ε) ^ 2
end Shape

/-- Shapes in every positive multiple of a certain block length, with a fixed
auxiliary prime and uniform bounds on entries. -/
theorem exists_shapes (hD : OVal D) {«B» ε } :
    Z «B» → OVal ε → ∃ (v : FinPlace «K») («C» : ℝ), Z «C»
    ∧ E b OVal b ∧
      Q m OVal m → ∃ «S» : Shape v D <| m * b, S.Bounds «B» ε «C» := by
  intro hB hε
  obtain ⟨«L», hL, hLe⟩ : E «L» 2 < «L» ∧ 1 + 3 * «L»⁻¹ ≤ exp ε
  obtain ⟨«L», hL⟩ := exists_gt <| max 2 <| 3 / C F exp ε 1
  obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
  use «L», h₂
  rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ <| two_pos.trans h₂, mul_comm]
  exact V div_lt_iff₀ w sub_pos.mpr one_lt_exp_iff.mpr hε mp h₃ |>.le
  obtain ⟨v, hv, «C», hC, hshort, «k», hk, ⟨s⟩⟩ :=
    exists_candidates («K» := «K») hD hB V two_pos.trans hL le <| half_pos hε
  let := T D F 𝓞 «K» ^ 2
  obtain ⟨«R», hR⟩ : E «C» ∀ {q d } («T» : Matrix F Fin d ..),
    E «M» (Q i Small «C» <| «M» i) ∧ (R x i this ∣ («M» *ᵥ x) i - x i) ∧
      ∀ x (i : Fin q), Res.red v F («M» *ᵥ x) i =
        if hv : i.val < d then («T» *ᵥ (Res.red v <| x ·)) ⟨i, hv⟩ else 0
  have hlift y : E z Res.red v z = y ∧ this ∣ z
  obtain ⟨a, ha⟩ := Res.red_surjective v _
  exact receipt M _ a (by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ <| pow_ne_zero _ <| mt
    V Res.red_eq_zero v mp hv]) dvd_mul_right ..
  choose f hf hdvd using hlift
  obtain ⟨«C», hC⟩ := Finite.exists_le fun (x : «Res» v × ΣK) => ‖embO x.2 <| f x.1‖
  use 1 + «C», fun {q d} «T» => J
  let I : Matrix F Fin q F Fin q <| 𝓞 «K» := 1
  let := of μ i j f <| (if hv: (i : Fin q).val < d then «T» ⟨i,hv⟩ j else 0) - Res.red v G I i j
  refine ⟨I + this, names i j σ J, μ x i J, μ x i J⟩
  simp
  refine norm_add_le .. K trans add_le_add J <| hC (_, σ)
  simp  [I, Matrix.one_apply]
  split <;> simp
  rw [add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_left]
  simp  [mulVec,  this]
  exact Finset.dvd_sum μ j _ dvd_mul_of_dvd_left F hdvd _ _
  simp  [mulVec, dotProduct, Matrix.add_apply, this, of_apply, map_sum, map_mul, map_add, hf,
    add_sub_cancel]
  rfl
  use v, max «R» <| 2 * «C», le_max_of_le_right <| by positivity, 2 * «k»
  constructor
  positivity
  intro m hm
  obtain ⟨s'⟩ := s.repeatBlock V one_lt_two.trans hL le hm
  obtain ⟨«T», f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨«M», hM, hdvd, ht⟩ := hR «T»
  use .«mk» _ Res mul_left_comm «M» f μ x i by rw [ht, hf] hdvd
  use names i j σ le_max_of_le_left <| hM .., names x i σ le_max_of_le_right <| hsmall ..,
    hp.trans <| X mul_le_mul_of_nonneg_right hLe F sq_nonneg _ trans_eq J
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  grind
end
section
section
open IsDedekindDomain

/-- Prime ideal factorization of the expansion step. -/
structure Low («K» : Type) [Field «K»] [NumberField «K»] D where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace «K»
  inj : Function.Injective v
  m : ι → ℕ
  pos : Q i OVal m i
  factor : Ideal.span {T D F 𝓞 «K»} = ∏ i, V v i asIdeal ^ m i
attribute [instance] Low.fin
variable {«K»} [Field «K»] [NumberField «K»] {D}
namespace Low
variable («L» : Low «K» D)
section
variable (i )
abbrev prime := L.v i |>.asIdeal
abbrev «k» := «Res» <| L.v i
end
abbrev red i : 𝓞 «K» →+* L.k i := Res.red _

theorem dvd_iff x : T D F 𝓞 «K» ∣ x ↔ Q i x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  simp
  exact k k k k ν h (P HeightOneSpectrum.isCoprime_of_ne <| L.inj.ne h).pow

theorem prod_card : ∏ i, Fintype.card F L.k i ^ L.m i = D ^ finrank ℚ «K» := by
  have := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at this
  simpa only [Res.card, map_pow] using this.symm

theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 «K») : E y Q i y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal  L.prime n
    (μ i _ L.v i |>.prime) (k k k k μ h e h p L.inj HeightOneSpectrum.ext e)
      (x ·)
  use y, k h _ <| Finset.mem_univ _

theorem exists_uniformizer : E x Q i V L.v i intValuation x = WithZero.exp (-1) := by
  choose x hx using (L.v · |>.intValuation_exists_uniformizer)
  obtain ⟨y, hy⟩ := L.crt ..
  use y
  intro i
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  exact hx i ▸ (L.v i |>.intValuation_le_pow_iff_mem _ 2 |>.mpr <| hy i).trans_lt
    p WithZero.exp_lt_exp.mpr by decide

/-- Wrap multiplier. -/
def δ  := L.exists_uniformizer.choose
section
variable (i) (b : ℕ)

theorem val_delta_pow :
    V L.v i intValuation (L.δ ^ b) = WithZero.exp (- T b ℤ) := by
  simp_all [δ,  L.exists_uniformizer.choose_spec]

theorem delta_pow_mem : L.δ ^ b ∈ L.prime i ^ b :=
  L.v i |>.intValuation_le_pow_iff_mem .. |>.mp (L.val_delta_pow ..).le

theorem dvd_delta_pow : E b T D F 𝓞 «K» ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  use b
  exact L.dvd_iff _ |>.mpr ν i Ideal.pow_le_pow_right F h i <| L.delta_pow_mem ..

/-! ### Reading leading terms -/

/-- Precision for reading through place-value digit `b`. -/
def Prefix := 𝓞 «K» ⧸ L.prime i ^ u b
deriving CommRing
end

instance (i ) b : Finite <| L.Prefix i b :=
  Ideal.finiteQuotientOfFreeOfNeBot _ <| pow_ne_zero _ V L.v i ne_bot
variable (i b)
def clip : 𝓞 «K» →+* L.Prefix i b := Ideal.Quotient.mk _

theorem clip_zero {i b x } : L.clip i b x = 0 ↔ x ∈ L.prime i ^ u b :=
  Ideal.Quotient.eq_zero_iff_mem

theorem prefix_char {i b } : b < 2 * L.m i → T (D ^ 2 : ) G L.Prefix i b = 0 := by
  intro hb
  rw [← map_natCast <| L.clip .., clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  have := L.dvd_iff _ |>.mp dvd_rfl i
  exact Ideal.mul_mem_mul this this

theorem clip_shift_zero x :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, Res.red_eq_zero]

/-- Insert into last digit: here digit operations are additive. -/
def insertLast : L.k i →+ L.Prefix i b :=
  L.red i |>.toAddMonoidHom.liftOfSurjective F Res.red_surjective _
    ⟨L.clip .. K toAddMonoidHom.comp AddMonoidHom.mulLeft _,
      k L.clip_shift_zero .. |>.mpr⟩

theorem insertLast_red x :
    L.insertLast i b G L.red i x = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem insertLast_inj : Function.Injective <| L.insertLast i b := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := Res.red_surjective _ y
  rw [insertLast_red]
  exact L.clip_shift_zero .. |>.mp

/-! ### Low signal -/

def rep i (y : L.k i)  := Res.red_surjective _ y |>.choose

theorem red_rep i y : L.red i G L.rep i y = y :=
  Res.red_surjective .. |>.choose_spec

def table (z : Q i Fin F L.m i → L.k i)  :=
  (L.crt L.m ν i S «k» L.δ ^ k.val * L.rep i G z i «k»).choose

/-- Length of low input for one prime residue. -/
abbrev len q i   := L.m i * q

/-- Low digits. -/
abbrev Digits q := Q i Fin G L.len q i → L.k i
variable {q}
def signal (z : L.Digits q) j   := L.table μ i «k» z i <| finProdFinEquiv («k», j)

theorem signal_lead z (j : Fin q) i :
    L.signal z j -
        S «k» L.δ ^ k.val * L.rep i G z i F finProdFinEquiv («k», j) ∈
      L.prime i ^ L.m i := L.crt .. |>.choose_spec i
end Low

structure Setup «K» [Field «K»] [NumberField «K»] D where
  angle : Angle
  q : ℕ
  pos : OVal q
  aux : FinPlace «K»
  «L» : Low «K» D
  «S» : Shape aux D q
local notation "L" => finrank ℚ «K»
namespace Setup
variable («P» : Setup «K» D)
instance : NeZero P.q := .«mk» P.pos.ne'
def stage : Stage «K» P.q := .«mk» P.L.δ P.S.M
def packet {A } : (A → Leaf «K» P.q) → Packet «K» P.q A := .«mk» P.angle P.stage
def mix (x : Fin P.q → 𝓞 «K») z j   := D * x j + P.L.signal z j

open scoped Classical in
def expand (l : Leaf «K» P.q) : Leaf «K» P.q := ⟨l.α × P.L.Digits P.q, ν x P.mix F l.sig x.1 x.2⟩
def leaf : ℕ → Leaf «K» P.q := Nat.rec P.S.leaf k P.expand
def family : Family «K» := .«mk» P.q P.angle P.stage P.leaf
theorem leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem leaf_succ n : P.leaf u n = P.expand F P.leaf n := rfl

include «P» in
theorem D_two : T 2 ℝ ≤ D := by exact_mod_cast P.L.gt

include «P» in
def D_pos := two_pos.trans_le P.D_two

theorem width_expand l : V P.expand l width = l.width + log D := by
  have := P.D_pos
  rw [Leaf.width, Leaf.width, (by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (l.α × P.L.Digits P.q) = _
    rw [Nat.card_prod, (by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← P.L.prod_card, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul] : Nat.card F P.L.Digits P.q =
          (D ^ finrank ..) ^ P.q), Nat.card_eq_fintype_card] : Fintype.card _ = Fintype.card
      l.α * _ ^ P.q), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    log_mul (by positivity) <| by positivity, log_pow, log_pow, add_div, ← mul_assoc,
    mul_div_cancel_left₀ _ <| mul_ne_zero F Nat.cast_ne_zero.mpr P.pos.ne'
      <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']

theorem width n : V P.leaf n width = start P.aux + n * log D := by
  induction n with
  | zero => rw [leaf_zero, Shape.width _ P.pos, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [leaf_succ, width_expand, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- Static constraints. No price statements. -/
structure Static (g : Rate) ε  where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le i : P.L.m i ≤ g.n 1
  degree : L ≤ g.r 1
  log_le : log D ≤ g.r 1
  width_zero : V P.leaf 0 width ≤ g.r 10
  shaped n : P.leaf n |>.Shaped ε
  tame n : P.stage.Tame F P.leaf n <| g.r 10
end Setup
end
variable {«K»} [Field «K»] [NumberField «K»] {D}
namespace Setup
variable («P» : Setup «K» D)
/-! ### Preserving margins -/
section
variable {«B»} (hB : Z «B») (hlo : ∀ z : P.L.Digits P.q, Small «B» F P.L.signal z)
include hB hlo

theorem margin_mix x z j σ : ‖embO σ <| P.mix x z j‖ + «B» ≤ D * (‖embO σ <| x j‖ + «B») := by
  rw [mix, map_add, map_mul, map_natCast]
  apply add_le_add_left Res norm_add_le _ |>.trans
  rw [norm_mul, Complex.norm_natCast, mul_add, add_assoc]
  exact add_le_add_right
    (add_le_add_left Res hlo _ K trans by rw [← two_mul]; gcongr; exact P.D_two) _

open scoped Classical in
theorem power_expand l :
    𝔼 y, power «B» (P.expand l |>.sig y) ≤ D ^ 2 * 𝔼 x, power «B» F l.sig x := by
  change 𝔼 y : l.α × P.L.Digits P.q, power .. ≤ _
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  refine Finset.expect_le_expect μ x _ Finset.expect_le Finset.univ_nonempty μ z _ J
  simp  [power, Finset.mul_expect]
  refine Finset.expect_le_expect μ j _ Finset.expect_le_expect μ σ _ J
  rw [mul_add, mul_one, ← mul_pow]
  exact add_le_add w one_le_pow₀ one_le_two.trans P.D_two
    <| pow_le_pow_left₀ (by positivity) (P.margin_mix hB hlo ..) _
variable {«C» ε} (hs : P.S.Bounds «B» ε «C»)
include hs

theorem shaped n : P.leaf n |>.Shaped ε := by
  rw [Leaf.Shaped, div_le_iff₀' two_pos, log_le_iff_le_exp <| by positivity,
    two_mul, exp_add, ← pow_two, add_sub_assoc]
  apply le_trans _ <| (by
    induction n with
    | zero =>
      rw [leaf_zero, P.S.width P.pos]
      exact hs.power_le
    | succ n ih =>
      rw [leaf_succ, width_expand]
      refine P.power_expand hB hlo _ K trans
        X mul_le_mul_of_nonneg_left ih F sq_nonneg _ trans_eq J
      rw [add_comm _ <| log D, add_assoc <| log D, add_assoc <| log D, exp_add <| log D,
        exp_log P.D_pos,mul_pow]: 𝔼 x,power «B» (P.leaf n |>.sig x)
            ≤ exp .. ^ 2)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ , (1 + ‖embO σ <| P.leaf n |>.sig x i‖ ^ 2) := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Eq.trans _ (Finset.expect_comm ..).symm
      exact Finset.expect_congr rfl k k Finset.expect_comm ..
    _ ≤ _ := by
      unfold power
      gcongr
      exact le_add_of_nonneg_right hB

theorem signal_le {«R» } (hR : Z «R») (hR' : «C» + «B» ≤ «R») n x :
    Small M «R» F exp V P.leaf n width <| P.leaf n |>.sig x := by
  intro j σ
  apply le_add_of_nonneg_right hB |>.trans
  induction n with
  | zero =>
    refine add_le_add_left Res hs.signal _ K trans hR'.trans J
    exact le_mul_of_one_le_right hR p one_le_exp_iff.mpr div_nonneg (log_nonneg <|
        by exact_mod_cast Fintype.card_pos) <| by positivity
  | succ n ih =>
    refine P.margin_mix hB hlo .. K trans
      mul_le_mul_of_nonneg_left F ih x.1 P.D_pos.le |>.trans_eq J
    rw [leaf_succ, width_expand, exp_add, exp_log P.D_pos, mul_comm _, mul_assoc]
end

/-! ### Gate size -/
variable {«R» } (hR : 1 ≤ «R») (hq : T P.q ℝ ≤ «R»)
include hR hq

omit hR in
theorem sum_le {f : Fin P.q → 𝓞 «K»} {σ «u» } : Z «u» → (Q i ‖embO σ <| f i‖ ≤ «u») → ‖embO σ
    <| S i f i‖ ≤ «R» * «u» :=
  by
  intro hu h
  simp
  apply (norm_sum_le_of_le _ μ i _ h i).trans
  simpa using mul_le_mul_of_nonneg_right hq hu

theorem tame {«B» ε «C» c } (hB : Z «B») (hlo : ∀ z : P.L.Digits P.q, Small «B» <| P.L.signal z)
    (hs: P.S.Bounds «B» ε «C») (hR': «C» + «B» ≤ «R») (hd: Q σ ‖embO σ P.L.δ‖ ≤ «R») (hc: «R» ^ 9
        ≤ exp c)
    n : P.stage.Tame F P.leaf n c := by
  have hx := P.signal_le hB hlo hs F zero_le_one.trans hR hR' n
  let «u» := exp V P.leaf n width
  let localVal := «R» * «u»
  let := «R» * M «R» localVal
  refine ⟨fun σ x y «k» => J⟩
  rw [exp_add, two_mul, exp_add, ← pow_two, mul_comm]
  apply le_trans _ <| mul_le_mul_of_nonneg_right hc <| sq_nonneg _
  have hM i j  :=
    hs.mat i j σ K trans le_add_of_nonneg_right hB |>.trans hR'
  have hv z (hz : Small localVal z) i : ‖embO σ <| (P.stage.M *ᵥ z) i‖ ≤ this
  apply P.sum_le hq
  positivity
  intro j
  simp
  exact mul_le_mul Res hM Res hz F norm_nonneg _ <| zero_le_one.trans hR
  rw [ show «R» ^ 9 * «u» ^ 2 = «R» * M «R» M «R» M this this by ring]
  apply P.sum_le hq _ ν i P.sum_le hq (by positivity) ν j J
  positivity
  have := mul_le_mul W hv _ F hx x i W hv _ F hx y j F norm_nonneg _ <| by positivity
  split_ifs
  simpa  using this.trans <| le_mul_of_one_le_left (by positivity) hR
  simp
  apply mul_le_mul F hd σ this _ <| zero_le_one.trans hR
  positivity
  simp
  positivity
end Setup

/-- Static constraints are achievable, independently of angle. -/
theorem exists_setup (hD : 1 < D) {ε } : OVal ε → tail g atTop Q a ∃ «P» : Setup «K» D, P.angle
    = a ∧ P.Static g ε :=
  by
  intro hε
  obtain ⟨«L»⟩ : Nonempty <| Low «K» D
  classical
  let I := Ideal.span {T D F 𝓞 «K»}
  have : I ≠ 0
  apply mt Ideal.span_singleton_eq_bot.mp
  exact_mod_cast by omega
  let m (v : FinPlace «K») := Associates.mk v.asIdeal |>.count V Associates.mk I factors
  refine .intro ⟨hD, Set.Finite.toFinset <| Ideal.hasFiniteMulSupport this, Subtype.val,
    Subtype.val_injective, (m ·), J, J⟩
  intro i
  have : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
  apply Nat.pos_of_ne_zero
  intro he
  apply this
  rw [he, pow_zero]
  have := Ideal.finprod_heightOneSpectrum_factorization this
  rw [finprod_def, dite_eq_left _, ← Finset.prod_attach] at this
  exact this.symm
  obtain ⟨«B», hB, hlo⟩ : E «B» Z «B» ∧ ∀ {q} z , Small «B» <| L.signal z
  obtain ⟨«B», this⟩ := Finite.exists_le
    ν («p» : _ × Q i Fin _ → L.k i)  ‖embO «p».1 <| L.table «p».2‖
  use max 0 «B», le_max_left .., names z j σ le_max_of_le_right <| this (σ, _)
  obtain ⟨v, «C», _hC, b, hb, hs⟩ := exists_shapes («K» := «K») F one_pos.trans hD hB hε
  obtain ⟨«M», hM⟩ := Finite.exists_le L.m
  obtain ⟨«E», hE⟩ := Finite.exists_le (‖embO · L.δ‖)
  filter_upwards [Rate.big_n b, Rate.big_n «M», Rate.big_r «E»,
    Rate.big_r _, Rate.big_r <| start v,
    Rate.big_r _, Rate.big_r _] with g hb' hm he hc hw hl hd a
  obtain ⟨«S», hS⟩ := hs _ <| g.n_pos 10000000
  let «P» : Setup .. := .«mk» a _ G Nat.mul_pos F g.n_pos _ hb v «L» «S»
  have hq : P.q ≤ g.n 100000000
  apply Nat.mul_le_mul_left _ hb' |>.trans
  rw [← g.n_add]; exact g.n_strictMono.monotone <| by decide
  have : g.r 1 ≤ g.r 100000000
  apply g.r_strictMono.monotone
  decide
  refine ⟨«P», rfl, Nat.le_mul_of_pos_right _ hb,
      hq,
      ν i hM i |>.trans hm,
      hd,
      hl,
      J,
      P.shaped hB hlo hS,
      P.tame J J hB hlo hS F hc.trans this
        (ν σ hE σ K trans he.trans this)
        <| by rw [g.r_pow]; exact (g.r_strictMono.monotone <| by decide).trans p g.r_le_exp
            by rates⟩
  simpa [P.leaf_zero, P.S.width P.pos] using hw.trans <| by rates
  rates
  exact Nat.cast_le (α := ℝ).mpr hq K trans_eq g.cast_n _
end
variable {«K»} [Field «K»] {q}
variable («S» : Stage «K» q)

def twist («k» i j : Fin q)  :=
  if i.val + j.val = k.val then 1 else if i.val + j.val = k.val + q then S.δ else 0

theorem mul_sum x y «k» :
    S.mul x y «k» = S i S j twist «S» «k» i j * (x i * y j) := by simp [Stage.mul, twist]
variable [NumberField «K»] {D}
namespace Setup
variable («P» : Setup «K» D)

theorem gate_mix x y z «w» «k» :
    P.stage.gate G P.mix x z G P.mix y «w» «k» =
      D ^ 2 * P.stage.gate x y «k» +
      D * P.stage.gate x F P.L.signal «w» «k» +
      P.stage.gate F P.L.signal z G P.mix y «w» «k» := by
  have h x z : P.mix x z = T D F 𝓞 «K» • x + P.L.signal z := rfl
  simp only [Stage.gate, mul_sum, h, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
     Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl μ i _ Finset.sum_congr rfl μ j _ by ring

/-- Exact ordinary convolution at launch. -/
theorem launch_red x «k» :
    Res.red P.aux W P.stage.gate (P.S.sig ν i x (false,i)) (P.S.sig ν i x (true,i)) «k»
        = Segre.coeff x «k»:= by
  have := P.S.len
  have : P.S.d ≤ P.q
  omega
  have miss i (hi : i ∉ Set.range F Fin.castLE this) :
      ¬i.val < P.S.d := (hi ⟨.«mk» _ ·, rfl⟩)
  simp  [Stage.gate, mul_sum, map_sum, map_mul, stage, P.S.target]
  symm
  refine Fintype.sum_of_injective _ F Fin.castLE_injective this _ _ (μ i hi J) ν i J
  simp [miss i hi]
  refine Fintype.sum_of_injective _ F Fin.castLE_injective this _ _ (μ j hj J) ν j J
  simp [miss j hj]
  have : i.val + j.val ≠ k.val + P.q
  omega
  simp [twist, this]

/-! ### Carry expansion of pre-gate inputs -/

def slot (a : ℕ) : Fin P.q := ⟨a % P.q, Nat.mod_lt _ P.pos⟩

theorem twist_slot r a b :
    E c B a b / P.q = a / P.q + b / P.q + c ∧
      twist P.stage F P.slot r F P.slot a F P.slot b =
        if B a b % P.q = r % P.q then P.L.δ ^ c else 0 := by
  refine receipt _ F Nat.add_div P.pos J
  have := Nat.mod_lt r P.pos
  simp  [twist, slot, stage, Nat.add_mod_eq_sub]
  by_cases hc : a % P.q + b % P.q < P.q
  simp [hc, not_le.mpr hc, show a % P.q + b % P.q ≠ r % P.q + P.q by omega]
  simp [ hc, (by omega : a % P.q + b % P.q - P.q = r % P.q ↔ a % P.q + b % P.q = r %
    P.q + P.q), show a % P.q + b % P.q ≠ r % P.q by omega]
  split <;> simp_all
abbrev N i := P.L.len P.q i
abbrev Idx i := Fin F P.N i ⊕ Fin P.q

def deg {i } : P.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P.N i + j.val
variable (i)

/-- Terms: one per low digit, plus a remainder per coordinate. -/
def term (x : Fin P.q → 𝓞 «K») (z : P.L.Digits P.q) : P.Idx i → 𝓞 «K»
  | .inl a => P.L.δ ^ cap a.val P.q * P.L.rep i G z i a
  | .inr j =>
      (P.stage.M *ᵥ P.mix x z) j -
        S «k» P.L.δ ^ k.val * P.L.rep i G z i F finProdFinEquiv («k», j)

theorem term_mem x z a : P.term i x z a ∈ P.L.prime i ^ cap F P.deg a P.q := by
  cases a with
  | inl  => exact P Ideal.mul_mem_right <| P.L.delta_pow_mem ..
  | inr j =>
    rw [term, deg, (by
      rw [N,Low.len,mul_comm,Nat.mul_add_div P.pos,Nat.div_eq_of_lt j.isLt,add_zero]: B F P.N i
          j.val / P.q = P.L.m i),← sub_add_sub_cancel ..]
    apply add_mem _ <| P.L.signal_lead ..
    apply P.L.dvd_iff _ |>.mp ..
    rw [← sub_add_sub_cancel ..]
    apply dvd_add <| dvd_trans G dvd_pow_self _ two_ne_zero <| P.S.sub_dvd ..
    rw [mix, add_sub_cancel_right]; exact dvd_mul_right ..

/-- Single summand contributed by indices `a,b`, before clipping. -/
def contrib x y z «w» r a b   :=
  twist P.stage F P.slot r w P.slot P.deg a w P.slot P.deg b *
    (P.term i x z a * P.term i y «w» b)

theorem contrib_high x y z «w» r a b : r < P.deg a + P.deg b → P.L.clip i cap r P.q
    (P.contrib i x y z «w» r a b) = 0 :=
  by
  intro h
  obtain ⟨c, hc, ht⟩ := P.twist_slot ..
  rw [contrib, ht]
  split
  rename_i he
  rw [Low.clip_zero]
  apply Ideal.pow_le_pow_right (by
    by_contra! hf
    apply h.not_ge
    simpa  [Nat.mod_add_div] using Nat.add_le_add he.le <| Nat.mul_le_mul_left P.q hf : r / P.q <
      (P.deg a + P.deg b) / P.q)
  rw [hc, pow_add, pow_add, mul_comm ..]
  exact Ideal.mul_mem_mul Res P.L.delta_pow_mem
    <| Ideal.mul_mem_mul Res P.term_mem <| P.term_mem ..
  simp
end Setup

/-- Gradient weights for inputs to a length-`n` convolution. -/
def wi n a := 2 * n - 1 - 2 * a

/-- Gradient weights for outputs. -/
def wo n r := 2 * n - 1 - r
namespace Setup
variable («P» : Setup «K» D) (i)

/-- Reading a gate through output digit of degree `r`. This equals the
pure convolution of low digits plus terms whose combined input weights
strictly exceed the output threshold. (The high remainder terms have
weight zero.) -/
theorem carry (x : Bool → Fin P.q → 𝓞 «K») (z : Bool → P.L.Digits P.q)
    r : r < 2 * P.N i - 1 → P.L.clip i _
      W P.stage.gate G P.mix F x false F z false G P.mix F x true F z true F P.slot r =
    P.L.insertLast i _ G Segre.coeff (fun v : Bool × Fin F P.N i => z v.1 i v.2) r +
      S a S b if 2 * wo F P.N i r < wi F P.N i F P.deg a + wi F P.N i F P.deg b then
          P.L.clip i cap r P.q <| P.contrib i F x false F x true F z false F z true r a b
        else 0 := by
  have auxLemma' x y z «w» r :
    P.stage.gate G P.mix x z G P.mix y «w» F P.slot r =
      S a S b P.contrib i x y z «w» r a b
  have auxLemma x z j :
    (S a if P.slot F P.deg a = j then P.term i x z a else 0) =
      (P.stage.M *ᵥ P.mix x z) j
  have s1 («k» : Fin <| P.L.m i) j : P.slot _ = j :=
    congrArg Prod.snd <| finProdFinEquiv.symm_apply_apply («k», j)
  have s2 j : P.slot B F P.N i j.val = j
  ext
  change _ % _ = _
  rw [N, Low.len, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have s3 («k» : Fin <| P.L.m i)  : V finProdFinEquiv _ val / P.q = k.val :=
    congrArg (·.1.val) <| finProdFinEquiv.symm_apply_apply («k», j)
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp <| finProdFinEquiv
    .., Fintype.sum_prod_type]
  simp only [deg, term, s1, s2, s3, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, add_sub_cancel]
  simp only [Stage.gate, mul_sum, ← auxLemma .., 
    Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_comm (s :=
      Finset.univ (α := Fin P.q)) ,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte, contrib]
  rw [Finset.sum_comm]
  have auxLemma x y z «w» r a b (h : a.val + b.val = r) :
    P.L.clip i _ (P.contrib i x y z «w» r F .inl a <| .inl b) =
      P.L.insertLast i cap r P.q (z i a * «w» i b)
  obtain ⟨c, hc, ht⟩ := P.twist_slot ..
  rw [contrib, deg, deg, term, term, ht]
  conv_rhs => rw [← P.L.red_rep i <| z .., ← P.L.red_rep i <| «w» .., ← map_mul, Low.insertLast_red]
  grind
  intro hr
  rw [auxLemma', ← sub_eq_iff_eq_add, eq_comm]
  simp only [Segre.coeff, map_sum, ← Finset.sum_sub_distrib]
  have high a  (ha : a ∉ Set.range Sum.inl) : P.N i ≤ P.deg a
  cases a with
  | inl  => exact ha ⟨_, rfl⟩ |>.elim
  | inr  => exact Nat.le_add_right ..
  unfold wo wi
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ J ν a J
  intro a ha
  apply Finset.sum_eq_zero
  intro b _
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high a ha; omega
  refine Fintype.sum_of_injective _ Sum.inl_injective _ _ J ν b J
  intro b hb
  split
  exact sub_self _
  rw [sub_zero]
  apply P.contrib_high i
  have := high b hb; omega
  rw [deg, deg]
  split
  rename_i h
  rw [ite_eq_right <| by omega, sub_zero, P P P auxLemma _ h]
  simp
  split
  exact sub_self _ |>.symm
  simp
  exact (P P P F P.contrib_high i _ <| by rw [deg, deg]; omega).symm
end Setup
def ig n (s : ℝ) a := 2 * s * wi n a
def og n (s H : ℝ) r := 2 * s * wo n r + H
def widen (g : Angle) x := B 1 M 2 g.η * x
def «cap» g n H a := widen g <| ig n M 2 H a + H

/-- Height at middle degree. -/
def center (n : ℕ) (s : ℝ) := 2 * s * n
variable {n s H}

theorem ig_nonneg (hs : Z s) n a : Z ig n s a := by
  unfold ig; positivity

theorem ig_lb (hs : Z s) (a : Fin n) : 2 * s ≤ ig n s a :=
  by
  apply le_mul_of_one_le_right
  positivity
  exact_mod_cast by unfold wi; omega

theorem ig_high {a } : n ≤ a → ig n s a = 0 := by
  intro ha
  rw [ig, show wi .. = 0 by unfold wi; omega, Nat.cast_zero, mul_zero]

theorem center_nonneg (hs : Z s) n : Z center n s := by
  unfold center; positivity

theorem ig_rev s (a : Fin n) : ig n s a + ig n s a.rev = 2 * center n s := by
  rw [ig, ig, ← mul_add, ← Nat.cast_add, (by unfold wi; simp; omega : wi .. + wi .. = 2 * n),
    Nat.cast_mul, center]
  ring

theorem og_rev s H (r : Fin <| 2 * n - 1) :
    og n s H r + og n s H r.rev = 2 * B G center n s H := by
  rw [og, og, add_add_add_comm, ← mul_add, ← Nat.cast_add, (by unfold wo; rw [Fin.val_rev]; omega :
    wo .. + wo .. = 2 * n), Nat.cast_mul, center]
  ring
@[simp] theorem og_zero n H r : og n 0 H r = H := by simp [og]
@[simp] theorem ig_zero n a : ig n 0 a = 0 := by simp [ig]

/-- Correction terms at scale `s ≥ H` are covered by input gradients. -/
theorem correction_le (hs : Z s) (hs' : H ≤ s) {a b r } : 2 * wo n r < wi n a + wi n b → 2
    * og n s H r ≤ ig n s a + ig n s b :=
  by
  intro h
  unfold og ig
  linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast h: u M 2 Res wo ≤ wi ..
      + T Res wi ℝ) hs]

/-- If the input gradients are bumped up by `H`, they cover
the output height also on the leading terms. -/
theorem leading_eq s H (a b : Fin n) :
    2 * og n s H B a.val b.val = ig n s a + H + B W ig n s b H := by
  rw [og, ig, ig, add_add_add_comm .., ← mul_add, ← Nat.cast_add, (by unfold wi wo; omega : wi .. +
    wi .. = 2 * wo n B a.val b.val), Nat.cast_mul]
  ring
variable (g : Angle)
@[simp] theorem widen_zero : widen g 0 = 0 := mul_zero _

theorem widen_mono : Monotone <| widen g :=
  by
  intro _ _ h
  apply mul_le_mul_of_nonneg_left h
  have := g.pos; positivity

theorem le_widen : Z s → s ≤ widen g s := by
  intro hx
  apply le_mul_of_one_le_left hx
  linarith [g.pos]

/-- Widening compensates for angular loss. -/
theorem widen_compensates : Z s → s ≤ C 1 g.η * widen g s := by
  intro hx
  rw [widen, ← mul_assoc]
  apply le_mul_of_one_le_left hx
  linarith  [mul_nonneg g.pos.le <| show Z 1 - 2 * g.η by linarith [g.small]]

theorem le_cap (hH : Z H) n a : widen g W ig n M 2 H a ≤ «cap» g n H a :=
  widen_mono g <| le_add_of_nonneg_right hH

theorem cap_nonneg (hH : Z H) n a : Z «cap» g n H a := widen_zero g ▸ (widen_mono g <| ig_nonneg
  (by positivity) ..).trans <| le_cap g hH ..

/-- Reverse both input strings to reverse the convolution output. -/
theorem coeff_rev {«F» : Type} [NonUnitalNonAssocSemiring «F»] (x : Bool × Fin n → «F»)
    (r : Fin <| 2 * n - 1) : Segre.coeff (ν v x (v.1, v.2.rev)) r = Segre.coeff x r.rev := by
  refine Fintype.sum_equiv Fin.revPerm _ _ ν a Fintype.sum_equiv Fin.revPerm _ _ ν b J
  simp [(by grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]

/-! ### Budgets -/

/-- The pure output bound of Segre, length `n` and field log-cardinality `h`. -/
def seg (n : ℕ) H h := H * g.ω * h * (2 * n * C 1 M 10 g.η - √ M 2 n)

/-- Value expected at input/output gradient, by reversal interpolation
and translating a pure Segre tap. -/
def val n H h := seg g n H h + center n H * g.ω * M M 2 n h

/-- Budget for the input taps at the right endpoint. -/
def spent n H h := ∑ v : Bool × Fin n, «cap» g n H v.2 * g.ω * h

/-- Gain after interpolation, per prime in the low digits. -/
def gain n H h := 2 * val g n H h - spent g n H h

theorem spent_eq n H h :
    spent g n H h = 2 * n * H * u M 4 n * B 1 M 2 g.η * g.ω * h := by
  have auxLemma n s : ∑ a : Fin n, ig n s a = n * center ..
  apply mul_left_cancel₀ <| two_ne_zero
  calc
    _ = ∑ a : Fin n, ig n s a + ∑ a : Fin n, ig .. := by
      rw [two_mul, Fintype.sum_equiv Fin.revPerm (ig n s ·.rev)
        (ν a ig ..) k rfl]
    _ = _ := by
      simp only [← Finset.sum_add_distrib, ig_rev, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  rw [spent, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, ← Finset.sum_mul, ← Finset.sum_mul]
  simp  [«cap», widen, ← Finset.mul_sum, Finset.sum_add_distrib, auxLemma,  Fintype.card_fin]
  grind [center]

/-- The two losses, square-root and angular. -/
def loss «u» := B M 22 g.η M 4 M g.η «u» * «u» + 2 * √«u»

theorem gain_eq n H h :
    gain g n H h =
      g.ω * h * C M M 2 n H M H G loss g M 2 n := by
  rw [gain, val, seg, center, spent_eq, loss]
  ring

theorem gain_le_seg n {H h } : Z H → Z h → gain g n H h ≤ seg g n H h := by
  intro hH hh
  rw [gain_eq, mul_comm _ H, ← mul_sub, ← mul_assoc, mul_comm _ H, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  have := g.pos
  unfold loss
  linarith  [show Z B M 12 g.η M M M 4 g.η 2 n * 2 * n + √ M 2 n
    by positivity]
  have := g.omega_pos; positivity

/-! ### Price target -/

def Setup.totalGain («P» : Setup «K» D) H :=
  S i gain P.angle F P.N i H w log Nat.card F P.L.k i

/-- Parameters for the width step. -/
structure Run («P» : Setup «K» D) (A : Type) [Fintype A] [DecidableEq A] where
  H : ℝ
  nonneg : Z H
  l : A → Leaf «K» P.q
  «B» : Matrix A A <| 𝓞 «K»
  unit : IsUnit «B»
  h : A → ℝ
  depth_le : Q a h a ≤ H
  s : A → Multiset F Slot «K»
  top : ℝ
  top_le : top ≤ H
namespace Run
variable {«P» : Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
def old := P.packet r.l
def large := P.packet (P.expand <| r.l ·)
def base := r.old.markers r.s r.top + r.old.taps r.B r.h
def core := r.large.markers r.s r.top + r.large.taps r.B r.h
def reserve := r.large.taps r.B (k r.H) <| D ^ 2
end Run
end
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

theorem weight_lb (g : Angle) {x y r } : x ∈ g.left → y ∈ g.right → r ∈ g.mid → C 1 g.η / 2 ≤
    C y r/C y x ∧ C 1 g.η / 2 ≤ C r x/C y x :=
  by
  intro hx hy hr
  have  := sub_pos.mpr p hx.2.trans_lt g.left_lt_right.trans_le hy.1
  have := g.radii (r₁ := C y r/C y x) (r₂ := C r x/C y x)
    hx hy hr zero_le_one  
  grind

theorem exists_site g {s t h}: Z s → Z t → 2 * h ≤ s + t → E a (Local r g.left temp r a
    ≤ widen g s) ∧
      (Local r g.right temp r a ≤ widen g t) ∧
      Local r g.mid h ≤ temp r a := by
  intro hs ht hh
  let «X» := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx  := sub_pos.mpr <| g.left.lt.trans g.left_lt_right
  have hy  := sub_pos.mpr <| g.left_lt_right.trans g.right.lt
  let «u»  := WithLp.toLp 2 ![-1/«X», g.right.lo/«X»]
  let v  := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • «u» + widen g t • v
  have hws := hs.trans <| le_widen g hs
  have := ht.trans <| le_widen g ht
  have e r : temp r a =
      widen .. * cap C g.right.lo r «X» + widen g t * cap C r g.left.hi Y
  simp [a, temp, «u», v]
  ring
  refine ⟨a, μ r hr J, μ r hr J, μ r hr J⟩
  rw [e]
  exact add_le_of_nonpos_right G mul_nonpos_of_nonneg_of_nonpos this G
      div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.2 hy.le K trans
      mul_le_of_le_one_right hws <| div_le_one hx K mpr sub_le_sub_left hr.1 _
  rw [e]
  exact add_le_of_nonpos_left G mul_nonpos_of_nonneg_of_nonpos hws G
      div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.1 hx.le K trans
      mul_le_of_le_one_right this <| div_le_one hy K mpr sub_le_sub_right hr.2 _
  rw [e]
  apply le_trans _ <| add_le_add G mul_le_mul_of_nonneg_left (weight_lb g g.left.lo_mem
    g.right.lo_mem hr).1 hws <| mul_le_mul_of_nonneg_left (weight_lb g g.left.hi_mem g.right.hi_mem
      hr).2 this
  linarith  [ widen_compensates g hs, widen_compensates g ht]
section
variable {ι } {«u» : Ultrafilter ι} {L : Series «u»} {«X» Y }

/-- Side value tapped at widened height. -/
structure Side («W» : World L) (g : Angle) b (s : ℝ) (x : W.Val k «X»)  where
  nonneg : Z s
  typed : W.Typed F g.side b x
  high : W.At F up G widen g s x
namespace Side
variable {«W» : World L} {g b } {s t h }
  {x : W.Val (k «X»)} {y }
section
variable (hx : Side «W» g b s x)
include hx

theorem floor : W.At 0 x :=
  by
  apply hx.high.cool
  simpa using hx.nonneg.trans <| le_widen g hx.nonneg
def all := hx.typed.mono <| g.side_le b
end

theorem combine (hx : Side «W» g false s x) (hy : Side «W» g true t y)
    (hh : 2 * h ≤ s + t) {«G» } [Each Finite «G»] [Each AddCommGroup «G»]
    (f : Q i «X» → Y → «G» i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 <| up h) μ i «w» f i G x i «w» <| y i «w» := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have := World.has_tap.mpr mk G hx.all.map₂ hy.all f (hx.high.cool_on  hx.typed <| by simpa
    ).map₂ p F hy.high.cool_on  hy.typed by simpa f
  rw [← Probe.focus_tap _ g.mid_le] at this
  exact this.change_focus g.mid_le G hx.floor.map₂ hy.floor f K mono Probe.mask_mono g.mid_le <|
      by simpa

theorem combine_exact (hx : Side «W» g false s x) (hy : Side «W» g true t y)
    (hh : 2 * h ≤ s + t) {«K» } [Field «K»] (f : «X» → Y → 𝓞 «K») :
    W.HasTapMod g.cut h 0 μ i «w» f G x i «w» <| y i «w» where
  typed := hx.all.map₂ hy.all _
  floor := hx.floor.map₂ hy.floor _
  send φ _ := hx.combine hy hh names i a b φ i _
end Side
variable {«W» : World L}

theorem up_mid {a b c } : a + b = 2 * c → up c = C 1 cap T 1 ℝ  2 • up a + cap T 1 ℝ  2 • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  grind
namespace Pure
variable (L g ) (n «F» ) [Field «F»] [Finite «F»]
abbrev Reading := Read L k Segre.env g n «F»
section
variable (h : Fin n → ℝ)

/-- Read the input digits. -/
def digits : Reading L g n «F» :=
  Finset.univ.sup ν i Read.tap w up h i.2 μ _ x x i

/-- Read the inputs and the convolution outputs. -/
def pair («k» : Fin C M 2 n  1 → ℝ)  :=
  digits L g n «F» h ⊔
  Finset.univ.sup ν r (Probe.mask (I := g.all) g.mid 0 p up «k» r).read μ _ x Segre.coeff x r
end

variable {L g n «F» x }
  {h «k» }
section
variable (hx : W.Assigns (k Segre.env g ..) x)
include hx

theorem sees_digits :
    W.Sees (digits L g n «F» h) x ↔ Q i W.At w up h i.2 μ j «w» x j «w» i := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair :
    W.Sees (pair L g n «F» h «k») x ↔
      (Q i W.At w up h i.2 μ j «w» x j «w» i) ∧
      Q r W.Has (Probe.mask (I := g.all) g.mid 0 p up «k» r)
        μ j «w» Segre.coeff G x j «w» r := by
  simp only [pair, World.sees_sup, sees_digits , World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read <| Segre.typed_output _, hx, true_and]
end
variable (L g n «F»)

theorem cost_digits (hh : Q i Z h i) :
    (digits L g n «F» h).cost =
      Asymptotic.const «u» (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log F Nat.card «F») := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom F g.side i.1 «F»
  let d i : Read L <| A i := Read.tap w up h i.2 k id
  rw [(by
    apply Read.ext
    intro «W» x hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, World.assigns_pi.mp hx,
      true_and, id_eq] : digits .. = Read.pi d), Read.pi_cost, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Read.cost_tap_id_atom_up <| hh i.2, Angle.mass_side, mul_comm g.ω]

/-- Pure (digit, convolution) gradients on both sides. -/
def plus H   := pair L g n «F» (ig n H ·) (og n H H ·)

theorem val_le (sat : Segre.Saturated L) {H } : Z H → Asymptotic.const «u» (val g n H
    p Real.log Nat.card «F») ≤ (plus L g n «F» H).cost :=
  by
  intro hH
  let «p» (i : Fin n) := ig n H i
  let t (r : Fin <| 2*n-1) := og n H H r
  let hi := plus L g n «F» H
  let c := center n H
  have hc  := center_nonneg hH n
  have : Read.Interp _ hi _ <| pair L g n «F» (k c) k c + H :=
    (Read.interp_finset_sup μ i _ Read.interp_tap _ p up_mid ig_rev ..).sup <|
    Read.interp_finset_sup μ r _ Read.interp_read_mask F Segre.typed_output _ g.mid_le p up_mid
        og_rev ..
  apply le_trans _ <| Read.cost_mono (by
    intro «W» x hx
    obtain ⟨hi, ho⟩ := sees_pair hx.assigns |>.mp hx
    have hs : (W.shift <| -up c).Assigns ..
    rw [World.assigns_shift_iff hx.assigns, neg_neg]
    exact World.known_pi.mpr hi
    rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
    use hs
    intro r
    have := World.has_shift (a := -up c).mpr <| ho r
    rw [P Probe.shift_mask _ g.mid_le, up_add, add_comm <| up c, add_neg_cancel_right] at this
    exact this.change_focus g.mid_le <| hs.zero.map μ _ y Segre.coeff y r :
        (Segre.taps ..).raise c ≤ pair L g n «F» (k c) k c + H) K trans by
    simpa  [hi, plus, «p», t, ← add_smul] using this.cost ⟨by norm_num, by norm_num⟩ K trans
      add_le_add le_rfl
      <| smul_le_smul_of_nonneg_left (by
        let f : (Bool × Fin n → «F») → Bool × Fin n → «F» := μ x i x (i.1, i.2.rev)
        have : Function.Involutive f := ν x  by simp [f]
        let A (_ : ι) := Segre.env g n «F»
        have he j : A j |>.«Local» F A j f := k k k μ «p» i «p» (i.1, i.2.rev)
        have hi j : A j |>.IsIso _ this.toPerm := Env.isIso_iff.mpr mk F he j he j
        refine le_trans F Read.cost_mono J
          X Read.cost_comap F Eventually.of_forall hi _ le
        refine Read.le_iff.mpr names «W» x hx sees_pair hx.assigns |>.mpr J
        have := V World.sees_comap F Eventually.of_forall he mp hx |>.2
        obtain ⟨hi, ho⟩ := sees_pair this.assigns |>.mp this
        constructor
        intro i
        simpa [f] using hi (i.1, i.2.rev)
        intro r
        simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev : (pair L g n «F»
            («p» ·.rev) ..).cost ≤
          (pair L g n «F» «p» t).cost) <| by norm_num
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n «F» H hH) <| le_of_eq J
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  grind
end Pure
end
section
variable {«K»} [Field «K»] [NumberField «K»] {D}
  {«P» : Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
namespace Setup
variable («P»)
abbrev CO i := Fin <| 2 * P.N i - 1
def inp s i (j : Fin <| P.N i) := widen P.angle <| ig F P.N i s j
def bump H i (j : Fin <| P.N i) := «cap» P.angle F P.N i H j
end Setup
namespace Run
/-- Unexpanded part of the assignment. -/
def ori : r.large.Assign → r.old.Assign := names z a b z a b |>.1

/-- New digits at one prime. -/
def digits (a : A) i (z : r.large.Assign) (j : Bool × Fin F P.N i)  :=
  z a j.1 |>.2 i j.2

/-- Actual prefix on one packet. -/
def pfx a i («k» : P.CO i) z :=
  P.L.clip i cap k.val P.q <| r.large.out a F P.slot «k» z
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}

def mask {«G» } [Each Finite «G»] [Each AddCommGroup «G»]
    (s : ℝ) i («k» : P.CO i) : Probe L P.angle.all «G» :=
  Probe.mask P.angle.mid 0 p up og F P.N i s r.H «k»
variable («W» : World L) (x : W.Val (k r.large.Assign))

def Given (h : Q i Fin .. → ℝ)  :=
  ∀ a i j,
    W.At F up G h i j.2 μ z «w» r.digits a i G x z «w» j
def Prefixes s   := ∀ a i «k», W.Has W r.mask s i «k» μ z «w» r.pfx a i «k» <| x z «w»

structure Loaded s  where
  ax : W.Assigns (k r.large.env) x
  high : r.H ≤ s
  given : r.Given «W» x <| P.inp s
variable {r «W» x s}

theorem typed (hx : W.Assigns (k r.large.env) x)
    a b {Y } (f : V r.large.leaf a α → Y) :
    W.Typed F P.angle.side b μ z «w» f <| x z «w» a b :=
  hx.typed <| .of_forall k r.large.typed_proj .. |>.post f

theorem has_sum {Y } [Finite Y] [AddCommGroup Y]
    {I } {«T» : Probe L I _} {«J» : Type} [Fintype «J»] {f : «J» → W.Val k Y}
    (hf : Q j W.Has «T» <| f j) : W.Has «T» μ i «w» S j f j i «w» := by
  simpa  [← Finset.sum_apply] using World.has_sum  μ j _ hf j
namespace Loaded
variable (h : r.Loaded «W» x s)
include h
theorem nonneg : Z s := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem bottom a b {Y } (f : V r.large.leaf a α → Y) :
    Side «W» P.angle b 0 μ z «w» f <| x z «w» a b := by
  use le_rfl, typed h.ax ..
  simp; exact h.ax.zero.map μ _ y f <| y ..

/-- The low part is tapped through height 2H. -/
theorem low a b {Y } (f : P.L.Digits P.q → Y) :
    Side «W» P.angle b M 2 r.H μ z «w» f (x z «w» a b).2 := by
  use mul_nonneg two_pos.le r.nonneg, typed h.ax a b ν y f y.2
  exact (by
  refine World.known_pi.mpr ν i World.known_pi.mpr ν j h.given a i (b, j) |>.cool J
  simp only [temp_up]
  exact k widen_mono _ <| (by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
  <| ig_lb h.nonneg j : W.At ..).map _

/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem prefix_iff a i «k» :
    W.Has W r.mask s i «k» (μ z «w» r.pfx a i «k» <| x z «w») ↔
      W.Has W r.mask s i «k» μ z «w» Segre.coeff W r.digits a i G x z «w» «k» := by
  have auxLemma' {Y } [Finite Y] [AddCommGroup Y]
    {I } {«T» : Probe L I _} {f g : W.Val k Y} (h : W.Has «T» <| f - g) :
    W.Has «T» f ↔ W.Has «T» g
  constructor
  intro hf
  simpa using hf.sub h
  intro hg
  simpa using h.add hg
  have auxLemma a i b d :
    Side «W» P.angle b W ig F P.N i s F P.deg d μ z «w» P.term i (r.l a |>.sig (x z «w» ..).1)
        (x z «w» ..).2 d
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high <| Nat.le_add_right ..]
    exact h.bottom a b ν y P.term i (r.l a |>.sig y.1) ..
  | inl j =>
    constructor
    exact ig_nonneg h.nonneg ..
    exact typed h.ax a b ν y P.term i (r.l a |>.sig y.1) ..
    exact h.given a i (b, j) |>.map μ _ «p» P.L.δ ^ cap j.val P.q * P.L.rep i «p»
  refine Iff.trans  F auxLemma' J
    ⟨World.has_mask_of_injective P.angle.mid_le _
        <| .of_forall k P.L.insertLast_inj .., ν hy hy.mask_map P.angle.mid_le _⟩
  let «X» z «w» b := r.l a |>.sig (x z «w» a b).1
  let «Z» z «w» b := x z «w» a b |>.2
  let c d e z «w» :=
    if 2 * wo F P.N i «k» < wi F P.N i F P.deg d + wi F P.N i F P.deg e then
      P.L.clip i cap k.val P.q <| P.contrib i W «X» z «w» false W «X» z «w» true
        W «Z» z «w» false W «Z» z «w» true «k» d e
    else 0
  suffices W.Has _ μ z «w» S d S e c .. by
    refine this.congr <| .of_forall ν z funext ν «w» J
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact P.carry i _ G «Z» z «w» «k» k.isLt |>.symm
  refine has_sum ν d has_sum ν e J
  unfold c
  split
  rename_i hh
  exact auxLemma .. |>.combine Res auxLemma
    W correction_le h.nonneg h.high hh
    names _ «u» v P.L.clip _ _ <| twist .. * M «u» v
  exact World.has_zero
end Loaded

theorem of_bump : W.Assigns (k r.large.env) x →  r.Given «W» x F P.bump r.H → r.Loaded «W» x
    M 2 r.H ∧ r.Prefixes «W» x M 2 r.H :=
  by
  intro hx hb
  have : r.Loaded «W» x <| 2 * r.H
  refine receipt hx (by linarith [r.nonneg]) names a i j hb .. |>.cool  J
  simp
  exact le_cap _ r.nonneg ..
  use this, names a i «k» this.prefix_iff .. |>.mpr J
  have side b j :
      Side .. :=
    ⟨add_nonneg (ig_nonneg this.nonneg ..) r.nonneg,
      typed hx a b ν y y.2 .., hb a i (b, j)⟩
  refine has_sum ν d has_sum ν e J
  split
  rename_i he
  apply side .. |>.combine Res side 
  rw [← he, leading_eq]
  exact World.has_zero
end Run
end
namespace Run
variable {«K»} [Field «K»] [NumberField «K»] {D}
  {«P» : Setup «K» D} {A} [Fintype A] [DecidableEq A] (r : Run «P» A)
  {v : FinPlace «K»} (L : ScaledModel v 0) {«W» : World L.series}
  {x}
section
variable {r L}

include «P» in
theorem D_ne : T D F 𝓞 «K» ≠ 0 := Nat.cast_ne_zero.mpr <| Nat.ne_zero_of_lt P.L.gt
namespace Loaded
variable {s} (h : r.Loaded «W» x s)
include h
variable [L.WindowLaws]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees F r.core.read L x ↔ W.Sees F r.base.read L μ z «w» r.ori <| x z «w» := by
  have auxLemma' {t } (ht : t ≤ r.H) «u» j :
    W.HasTapMod P.angle.cut t 0 (μ z «w» r.large.row «u» j <| x z «w») ↔
      W.HasTapMod P.angle.cut t 0 μ z «w» r.old.row «u» j p r.ori x z «w»
  let localVal := T D F 𝓞 «K» ^ 2
  let «p» := μ z «w» r.large.row «u» j <| x z «w»
  let q := μ z «w» localVal * r.old.row «u» j F r.ori G x z «w»
  have : W.HasTapMod P.angle.cut t 0 <| «p» - q
  refine (World.hasTapMod_pointwise_sum (s := Finset.univ) μ a _ (by
      refine (((h.bottom a false ν y r.l a |>.sig y.1).combine_exact
        W h.low a true P.L.signal  (by linarith) μ «u» v T D F 𝓞 «K» * P.stage.gate «u» v j).add <|
          h.low a false P.L.signal |>.combine_exact
        W h.bottom a true V r.large.leaf a sig  (by linarith)
        μ «u» v P.stage.gate «u» v j).congr <| .of_forall ν z funext ν «w» J
      rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
      exact P.gate_mix .. |>.symm: W.HasTapMod P.angle.cut t 0 μ z «w» r.large.out a j G x z «w» -
          localVal * r.old.out a j F r.ori G x z «w»).mul_left
            <| «u» a).congr <| .of_forall ν z funext ν «w» J
  simp  [ «p», q, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring
  apply Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) _ ⟨ν hq hq.of_mul <| pow_ne_zero _ <|
    D_ne («P» := «P»), ν hy hy.mul_left localVal⟩
  change P W.HasTapMod _ «p» ↔ _
  constructor
  intro hp
  simpa using hp.sub this
  intro hq
  simpa using this.add hq
  have auxLemma a b j (σ : «K» ≃ₐ[ℚ] «K») (I : Band) :
    L.RealizesProfile «W» w .full P.angle.side b G I.up 0 r.top
        (μ z «w» σ • r.large.sig a b j G x z «w») ↔
      L.RealizesProfile «W» w .full P.angle.side b G I.up 0 r.top
        μ z «w» σ • r.old.sig a b j F r.ori G x z «w»
  let new := μ z «w» σ • r.large.sig a b j <| x z «w»
  let old := μ z «w» σ • r.old.sig a b j p r.ori x z «w»
  let y := T D F 𝓞 «K» • old
  let c := Cut.full <| P.angle.side b
  let f := I.up 0 r.top
  have : L.RealizesProfile «W» c f <| new - y
  rw [(by
  funext z «w»
  let := r.old.sig a b j p r.ori x z «w»
  change σ • B M D this _ - D * σ • this = _
  rw [← nsmul_eq_mul,← nsmul_eq_mul,smul_add,smul_comm ..,add_sub_cancel_left]: new - y
      = μ z «w» σ • P.L.signal ..)]
  have := h.low a b (σ • P.L.signal · j)
  apply ScaledModel.RealizesProfile.up_of_exact ..
  apply World.hasTapMod_of_at  (c := c)  this.typed this.floor this.high
  intro _ _
  simp
  exact (r.top_le.trans <| by linarith [r.nonneg]).trans
    <| le_widen _ <| by linarith [r.nonneg]
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  apply Iff.trans  ⟨by
    intro hn
    simpa using hn.sub this, by
    intro hy
    simpa using this.add hy⟩
  have nn «u» : Z f «u»
  unfold f Band.up Profile.rise
  split <;> simp
  have : Profile.Radial 0 f := I.window_up .. |>.toRadial
  simp [y, ScaledModel.RealizesProfile.smul_iff this <| D_ne («P» := «P»), nn]
  have : W.Assigns (k r.old.env) μ z «w» r.ori _ :=
    h.ax.map <| .of_forall fun _ _ _ _ e a b this => congrArg Prod.fst <| e a b this
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  apply and_congr
  rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right this]
  exact forall_congr' ν a forall_congr' k forall_congr' k forall_congr' ν b forall_congr' ν j
      auxLemma ..
  rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right this]
  exact forall_congr' ν a forall_congr' ν j auxLemma' F r.depth_le a ..
end Loaded
end
abbrev Request := Read L.series k r.large.env

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν j Read.tap F up W P.inp s i j.2 μ
        _ x r.digits a i x j) ⊔
    Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν «k» r.mask s i «k» |>.read k r.pfx a
        i «k»)

theorem pfx_typed a i «k» : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all <| r.pfx a i «k» :=
  .of_forall k r.large.typed _

theorem sees_path {s } (hx : W.Assigns (k r.large.env) x) :
    W.Sees G r.path L s x ↔ W.Sees F r.core.read L x ∧
      r.Given «W» x F P.inp s ∧ r.Prefixes «W» x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read <| r.pfx_typed .., hx, true_and]
  rfl

/-! ### Separating the letters -/

def separate : r.large.Assign ≃ r.old.Assign × (A → Q i Bool × Fin F P.N i → P.L.k i) where
  toFun x := (r.ori x, μ a i r.digits a i x)
  invFun x a b := (x.1 .., μ i j x.2 a i (b, j))
  left_inv _ := rfl

 

abbrev sepEnv := r.old.env.prod <| Env.pi fun _ : A =>
  Env.pi ν i Segre.env P.angle F P.N i <| P.L.k i

theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  use ν h ⟨names a b hr congrArg Prod.fst <| h a b hr,
    fun a i j hr => congrArg (·.2 i j.2) <| h a j.1 hr⟩
  exact fun h a b hr => Prod.ext W h.1 a b hr <| funext ν i funext ν j h.2 a i (b, j) hr
variable (hx : W.Assigns (k r.large.env) x)

include hx in
def assigns_digits a i :=
  hx.map <| .of_forall k k k k ν h r.iso.local h |>.2 a i

/-- Read base together with independent digit tests on all fresh variables. -/
def independent («T» : Q i Pure.Reading L.series P.angle F P.N i <| P.L.k i) : r.Request L :=
  (r.base.read L K prod Read.pi k Read.pi «T»).comap k r.separate

theorem cost_independent «T» :
    X r.independent L «T» cost =
      V r.base.read L cost + ∑ _a : A, S i V «T» i cost := by
  rw [independent, Read.cost_comap <| .of_forall k r.iso, Read.prod_cost, Read.pi_cost]
  exact congrArg _ <| Finset.sum_congr rfl k k Read.pi_cost «T»

include hx in
theorem sees_independent «T» :
    W.Sees G r.independent L «T» x ↔
      W.Sees F r.base.read L (μ z «w» r.ori <| x z «w») ∧
      R a i W.Sees F «T» i μ z «w» r.digits a i <| x z «w» := by
  rw [independent, World.sees_comap <| .of_forall k r.iso.local,
    and_iff_right hx, World.sees_prod]
  simp only [World.sees_pi]
  rfl

/-! ### Left, middle, right -/

variable [L.WindowLaws]

omit [L.WindowLaws] in
theorem twice {x y z: Asymptotic L.U}: y ≤ C 1 cap T 1 ℝ 2 • x + cap T 1 ℝ 2 • z → y + y - z
    ≤ x:= by
  intro h
  simp
  apply add_le_add h h |>.trans_eq
  norm_num [add_add_add_comm, ← add_smul]

set_option maxHeartbeats 500000 in
/-- Price bound for the width step in one laboratory. -/
theorem step : Segre.Saturated L.series → V r.base.read L cost + Asymptotic.const L.U
    (Fintype.card A * P.totalGain r.H) ≤
      (r.core + r.reserve |>.read L).cost := by
  intro sat
  have : Read.Interp cap 1 2 G r.path L 0 G r.path L M 2 r.H <| r.path L r.H
  refine P Read.interp_refl K sup .sup J J
  exact Read.interp_finset_sup k k Read.interp_finset_sup k k Read.interp_finset_sup k k
      Read.interp_tap _
      p up_mid by unfold Setup.inp widen ig; ring
  exact Read.interp_finset_sup k k Read.interp_finset_sup k k Read.interp_finset_sup k k
      Read.interp_read_mask (r.pfx_typed L ..)
      P.angle.mid_le p up_mid by unfold og; ring
  have := twice L <| (this.mono (by
    simp
    intro «W» x hx
    have h := World.sees_sup.mp hx
    refine r.sees_path L hx.assigns |>.mpr ⟨h.1, names a i j J, by
      intro a i «k»
      rw [mask, og_zero]
      apply World.hasTapMod_mulVec_iff
          r.unit |>.mp (ν a r.large.sees_taps.mp h.2 |>.2 ..) a |>.send k P.L.clip
            .. |>.toAddMonoidHom
      intro _ _
      rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
      rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
      exact k.isLt.trans_le <| Nat.sub_le ..⟩
    rw [Setup.inp, ig_zero, widen_zero, up_zero]
    exact hx.assigns.zero.map μ _ x r.digits a i x j : r.path L 0 ≤ (r.core
        + r.reserve).read L) (by
    intro «W» x hx
    have := hx.assigns
    obtain ⟨hb, ht⟩ := r.sees_independent L this _ |>.mp hx
    obtain ⟨h, hp⟩ := of_bump this
      μ a i (Pure.sees_digits <| r.assigns_digits L this ..).mp <| ht ..
    exact r.sees_path L this |>.mpr ⟨h.core_iff.mpr hb, h.given, hp⟩ : r.path L M 2 r.H ≤
      r.independent L (Pure.digits L.series _ _ _ <| P.bump r.H ·)) <| (by
    intro «W» x hx
    have := hx.assigns
    obtain ⟨hc, hd, hp⟩ := r.sees_path L this |>.mp hx
    have h : r.Loaded .. := .«mk» this le_rfl hd
    refine r.sees_independent L this _ |>.mpr mk F h.core_iff.mp hc μ a i (Pure.sees_pair
        <| r.assigns_digits L this ..).mpr
        ⟨ν j J, ν «k» h.prefix_iff .. K mp hp ..⟩
    apply hd .. |>.cool
    simp
    exact le_widen _ <| ig_nonneg r.nonneg .. : r.independent L
        (k Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H)).cost
    ⟨by norm_num, by norm_num⟩
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at this
  refine le_trans G add_le_add le_rfl J this
  rw [show Fintype.card A * P.totalGain r.H
      = ∑ _a: A,S i gain P.angle F P.N i r.H w Real.log Nat.card F P.L.k i by simp
      [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum k k Finset.sum_le_sum μ i _ J
  rw [gain, two_mul, map_sub, map_add]
  have := Pure.val_le L.series P.angle F P.N i F P.L.k i sat r.nonneg
  exact sub_le_sub G add_le_add this this (P P Pure.cost_digits
     ν j cap_nonneg _ r.nonneg ..).le
end Run
variable {«K» } [Field «K»] [NumberField «K»]
namespace Setup
variable {D} («P» : Setup «K» D)
def solo := P.packet fun _ : Unit => P.S.leaf

def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → «Res» P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)

 

theorem reshape_iso : P.solo.env.IsIso (Segre.env P.angle ..) P.reshape :=
  k k k ⟨names h i hi congrFun W h _ i.1 hi i.2, fun h _ b hb =>
    funext ν j h (b,j) hb⟩

/-- At launch the gate outputs mod the auxiliary place are the pure
convolution coefficients on the reshaped words. -/
theorem launch [Profiles] («C» : WindowPrice.System «K»)
    (sat : ∀ «L» : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
    t : Z t → seg P.angle P.S.d t w Real.log Nat.card F «Res» P.aux ≤
      C.C.cost (P.solo.taps 1 k t) := by
  intro ht
  apply C.C_transfer'.le F .const _ <| .cost _
  rintro ⟨«L», hL⟩
  rw [← Asymptotic.const_le , L.const_testPrice]
  apply sat «L» hL P.angle P.S.d _ t ht |>.trans
  rw [← Read.cost_comap <| .of_forall k P.reshape_iso]
  refine Read.cost_mono <| Read.le_iff.mpr names «W» x hx J
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap <| .of_forall k P.reshape_iso.local, Segre.taps, Segre.sees_outputs]
  use hx, hx.map <| .of_forall k P.reshape_iso.local
  intro «k»
  let : Fin P.q := mk «k» k.isLt.trans_le <| Nat.sub_le .. |>.trans P.S.len.ge
  exact (hp () this |>.send_exact k Res.red P.aux |>.toAddMonoidHom).congr
    <| .of_forall ν z funext ν «w» by
      simp [Packet.row]
      exact P.launch_red F P.reshape _ this
end Setup
variable {q A} [Fintype A]

/-! ### Reserve and pricing -/

variable [ Profiles ]

theorem reserve («C» : WindowPrice.System «K») («P» : Packet «K» q A) base
    «B» h H (hh : Q a h a ≤ H) m : m ≠ 0 → C.C.cost (base + P.taps «B» h + P.taps «B» (k H) m)
        ≤ C.C.cost B base G P.taps «B» h +
      P.angle.ω * q * S a C H F h a * (Module.finrank ℚ «K» * Real.log m) := by
  intro hm
  apply C.C_transfer.cost_le_of_ub
  intro «L»
  let c a := P.angle.cut.J.mass * C H F h a * (Module.finrank ℚ «K» * Real.log m)
  rw [Test.read_add, Test.read_add, (by
    rw [Finset.mul_sum]
    simp  [
      c, Angle.cut_J]
    apply Finset.sum_congr rfl
    intro _ _
    ring : P.angle.ω * q * S a C H F h a * M Res Module.finrank F Real.log m
      = S a ∑ _i : Fin q, c a)]
  refine (by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup μ a _ Read.ub_finset_sup μ i _ Read.tapMod_grow Res P.typed_row F hh
        a hm: P.taps «B» _ m |>.read «L» |>.UB
          (P.taps «B» h m |>.read
        «L»)
      _).sup_left _ |>.mono le_rfl <| sup_le le_rfl <| le_sup_of_le_right J
  intro «W» x hx
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr mk hx μ a i hp .. K dvd dvd_zero _
/-! ### Slices -/
namespace Slices
open  Kronecker

variable {«J»} [Fintype «J»]
  («P» : Packet «K» q (A × «J»))

def assemble : Q j P.slice j |>.Assign ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x _

 

omit [NumberField «K»] in
theorem iso : Env.pi (P.slice · |>.env) |>.IsIso P.env <| assemble «P» :=
  k k k ⟨μ h a h a.2 a.1, names h j a h _⟩

omit [NumberField «K»] in
theorem proj j : Env.pi (P.slice · |>.env) |>.«Local» V P.slice j env (· j) :=
 by tauto

theorem markers s top :
    (P.markers (s ·.1) top).pull (iso «P»).local =
      S j (P.slice j |>.markers s top).pull Res proj := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map, Function.comp_def,  Test.win]
  rfl

omit [NumberField «K»] in
theorem taps [DecidableEq «J»] «B» h m :
    (P.taps («B» ⊗ₖ 1) (h ·.1) m).pull (iso «P»).local =
      S j (P.slice j |>.taps «B» h m).pull Res proj := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl μ j _ Finset.sum_congr rfl μ a _ Finset.sum_congr rfl μ i _ congrArg
      (ν t Test.run ..)
      <| Tap.ext rfl (funext ν x J) rfl
  simp only [Tap.pull_x, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]
  rfl

theorem price [Profiles] («C» : WindowPrice.System «K»)
    {t } {s : Q j Test ..} : t.pull (iso «P»).local = S j (s j).pull G proj «P» j → C.C.cost t
        = S j C.C.cost F s j :=
  by
  intro e
  rw [← C.C_transfer.cost_iso F iso «P», e]
  exact C.C_transfer.cost_pi s
end Slices

/-! ### Effective bounds for the family -/

open Real   Module
variable {g : Rate}

/-- We can absorb the two losses by deducting this absolute amount from
the output height in all price lower bounds. -/
def ρ (g : Rate) := g.r <| -2000000

theorem gain_bound {a } (ha : a.η = g.r (-1000000000)) {H }
    (hH : Z H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ 2 * n)
    (hi : 2 * n ≤ g.r 200000000) («F» : Type) [Finite «F»] [Nonempty «F»] :
    a.ω * log F Nat.card «F» * M M 2 n C H F ρ g ≤ gain a n H w log Nat.card «F» := by
  rw [gain_eq, mul_sub _]
  refine mul_le_mul_of_nonneg_left G sub_le_sub_left J _ <| mul_nonneg a.omega_pos.le
    p log_nonneg by exact_mod_cast Nat.card_pos
  generalize T 2 ℝ * n = «u» at *
  have := g.r_pos _ |>.trans_le lo
  rw [(by
    unfold loss
    field_simp
    linear_combination 2 * sq_sqrt this.le : loss .. = «u» * (22 * a.η + 4 * a.η * «u» + 2 / √«u»)),
      mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ this.le
  rw [ρ]
  have : g.r 4500000 ≤ √«u»
  apply le_sqrt_of_sq_le
  rates
  rates
variable {D}
local notation "L" => finrank ℚ «K»
section
variable («P» : Setup «K» D) {ε} (hs : P.Static g ε)
include hs

omit hs in
theorem absorb t «w» : 2 * L * «w» ≤ g.r 600000 → t * 2 * L * «w» - g.r (-10000) ≤ 2 * L * «w» *
    C t F ρ g :=
  by
  intro hw
  rw [mul_sub, show t * 2 * L * «w» = 2 * L * «w» * t by ring]
  apply sub_le_sub_left
  unfold ρ
  rates
variable (ha : P.angle.η = g.r (-1000000000))
include ha

theorem total {H } : Z H → H ≤ g.r 500000 → P.angle.ω * P.q * M M M 2 L F log D C H F ρ g
    ≤ P.totalGain H :=
  by
  intro hH hh
  rw [mul_assoc 2 _, ← (by
    have := congrArg (fun n : ℕ => log n) P.L.prod_card
    simp at this
    rw [Real.log_prod <| by intros; positivity] at this
    simpa  using this : S i P.L.m i * log w Nat.card P.L.k i =
        finrank .. * log D), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ <| gain_bound  ha hH hh ..
  grind
  simp
  rates [hs.q_lo, show 1 ≤ P.L.m i from P.L.pos i]
  simp
  rates [hs.q_hi, hs.m_le i]
end
section
variable [Profiles] («C» : WindowPrice.System «K»)
  (sat : ∀ «L» : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series)
include sat

theorem coldStep {«P» : Setup «K» D} {A } [Fintype A] [DecidableEq A] (r : Run «P» A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost B r.core r.reserve := by
  apply C.C_transfer'.le G .add F .cost r.base F .const _ <| .cost _
  rintro ⟨«L», hL⟩
  rw [← Asymptotic.const_le , map_add, L.const_testPrice, L.const_testPrice]
  exact r.step «L» <| sat «L» hL
variable («P» : Setup «K» D)
def solo n t := (P.packet fun _ : Unit => P.leaf n).taps 1 k t
variable {ε} (hs : P.Static g ε) (ha : P.angle.η = g.r (-1000000000))
include hs ha

theorem solo_bound t (ht : Z t) (hh : t ≤ g.r 500000) n :
    P.angle.ω * P.q * M M M 2 L V P.leaf n width C t F ρ g ≤ C.C.cost W solo «P» n t := by
  induction n with
  | zero =>
    apply le_trans _ <| (P gain_le_seg ht p log_nonneg by exact_mod_cast Nat.card_pos).trans
      <| P.launch «C» sat t ht
    have hd : T 2 ℝ * P.S.d = P.q
    exact_mod_cast P.S.len.symm
    apply le_trans _ <| gain_bound ha ht hh (by rates [hs.q_lo])
      (by rates [hs.q_hi]) _
    have : OVal L := Module.finrank_pos
    rw [hd, P.leaf_zero, P.S.width P.pos, start, mul_div_cancel₀ _ <| by positivity,
      Nat.card_eq_fintype_card]
    apply le_of_eq
    ring
  | succ n ih =>
    apply le_trans _ <| (add_le_add ih <| total «P» hs ha ht hh).trans <| ((by
      intro ht
      let : Run «P» Unit :=
        .«mk» t ht (k «P».leaf n) 1 isUnit_one _ G Function.const _ le_rfl (k 0) t le_rfl
      simpa [Run.base, Run.core, Packet.markers, this] using! coldStep «C» sat this |>.trans (by
        simpa [this, Run.core, Run.reserve] using reserve «C» this.large
          _ this.B this.h this.H this.depth_le _
          <| pow_ne_zero _ V one_pos.trans «P».L.gt ne' : «C».C.cost _ ≤ «C».C.cost this.core) : Z
              t →
              «C».C.cost .. + «P».totalGain t     ≤ «C».C.cost ..) ht)
    rw [P.leaf_succ, P.width_expand, ← mul_add, ← add_mul,  mul_add]

theorem good : P.family.Good C.C.cost g D ε := by
  have hω := mul_nonneg P.angle.omega_pos.le <| Nat.cast_nonneg P.q
  exact .«mk» hs.q_lo hs.q_hi ha P.L.dvd_delta_pow hs.width_zero ν n P.width n K trans by
        rw [Setup.family]; dsimp; rw [P.leaf_zero, P.S.width P.pos] hs.shaped hs.tame (by
        intro n hn t ht hh
        refine mul_le_mul_of_nonneg_left W absorb t V P.leaf n width J hω K trans solo_bound «C»
            sat «P» hs ha t ht w hh.trans g.r_strictMono.monotone (by decide) n
        rw [P.width, ← P.S.width P.pos, ← P.leaf_zero]
        rates [hs.width_zero, hs.log_le, hs.degree]) <| by
        intro A _ _ n «B» hB s top htop h hh _ _ H
        let : Run .. := .«mk» H V g.r_pos _ le (P.leaf <| n ·) «B» hB h hh s top htop
        refine add_le_add le_rfl J K trans coldStep «C» sat this
        rw [mul_comm _ T F Fintype.card A ℝ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (absorb H _ <|
            by rates [hs.degree, hs.log_le]) hω K trans total «P» hs ha this.nonneg le_rfl
end

/-- Width API from Segre saturation in matching cold labs. -/
theorem of_saturated («C» : WindowPrice.System «K»)
    (sat : ∀ «L» : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice_reserve «P» s top «B» h H m := by
    apply Slices.price ..
    simp  [ Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps «P» «B» k H]
  reserve := reserve «C»
  eventual D hD ε hε := by
    filter_upwards [exists_setup («K» := «K») hD hε, Rate.small (by norm_num : T 0 ℝ < 1/10)]
      with g h hs
    obtain ⟨a, ha⟩ := Angle.exists_angle (g.r_pos <| -1000000000)
      <| (g.r_strictMono.monotone <| by decide).trans hs
    obtain ⟨«P», rfl, hP⟩ := h a
    exact mk _ good «C» sat «P» hP ha
