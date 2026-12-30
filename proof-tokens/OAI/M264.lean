import OAI.NumberTheory.Beal.Angle.Small
import OAI.M147
-- From OAI/NumberTheory/Beal/Width/Sphere.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Shape.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Setup.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Gradient.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Step.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Width/Result.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
local instance {ι α : Type} [Finite α] [Nonempty α] : FiniteFamily (fun _ : ι => α) :=
  FiniteFamily.mk
noncomputable section
variable {D₁ : ℕ}
section
open NumberField Matrix Real Pointwise Kronecker
section
variable («K» : Type) [NFld «K»]
local notation "ΣK" => «K» →+* ℂ
open ComplexConjugate
def _root_.Width.fold (z : ℂ) := z.re + z.im
def _root_.Width.base := RingOfIntegers.basis «K» |>.reindex V equivReindex «K» symm
def _root_.Width.Rmat : Matrix ΣK ΣK ℝ := of μ σ i Width.fold p σ Width.base «K» i
local notation "μ" => ΣK
def _root_.Width.pack n : (n.Fin × μ → ℤ) ↪ Fin n → 𝓞 «K» where
  toFun a i := Width.base «K» |>.equivFun.symm _
  inj' _ _ h := funext fun fee i j =>
    Width.base «K» |>.equivFun.symm.injective F h.congrFun i j
def _root_.Width.block n : Matrix (n.Fin × μ) (Fin n × μ) ℝ := 1 ⊗ₖ Width.Rmat «K»
def _root_.Width.sphereTerm := ABC.logRootDiscriminant «K» / 2 - names p log ν π * exp 1
def _root_.Real.normalizedVol ε (n : ℕ) := M (exp fee ν ε) n ^ n / n.factorial
def _root_.Real.widthRadius ε (n : ℕ) := exp B F Width.sphereTerm «K» ε * √ M 2 n
open BigOperators
def _root_.Function.ms {«K» : Type} [NFld «K»] (x : Fin D₁ → 𝓞 «K») :=
  𝔼 i, 𝔼 σ : «K» →+* ℂ, μ S w σ x i
local notation "k" => Module.finrank ℚ «K»
theorem _root_.LE.le.exists_sphere_block {ε «L»} : OVal ε → Z «L» → J E «k» ∀ᶠ t : ℝ in
    Filter.atTop, ∃ «S» : Finset <| Fin ν «k» → 𝓞 «K», «L» * J G t ν k ^ «k» < S.card ∧ J Local x
        «S» Function.ms x ≤ μ M t p exp Width.sphereTerm «K» + ε := by
  have auxFold x y : ∑ σ : μ, Width.fold F σ x * Width.fold F σ y = ∑ σ : μ, conj F σ x * σ y
  let e := ComplexEmbedding.involutive_conjugate «K» |>.toPerm
  let f (σ : μ) := T (Width.fold F σ x * Width.fold F σ y :) ℂ
  let g (σ : μ) := conj F σ x * σ y
  rw [Complex.ofReal_sum]
  have : S σ B F f σ w f e σ = S σ B F g σ w g e σ := rfl.sum_congr Local σ by
      apply Complex.ext <;> simp [e, f, g, Width.fold] <;> ring
  simp only [Finset.sum_add_distrib,Equiv.sum_comp e] at this
  grind
  have aux [DecidableEq μ] «k» : |X Width.block «K» M 2 «k» det| =
      |T F NumberField.discr «K» ℝ| ^ «k»
  simp [Width.block, det_kronecker, pow_mul]
  congr 1
  have aux i σ : basisMatrix «K» i σ = σ G Width.base «K» i
  simp [basisMatrix,Width.base,canonicalEmbedding.latticeBasis_apply,integralBasis_apply]
  have := congrArg (‖det ·‖) <| (by
    ext1
    simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, aux]
    tauto : Complex.ofRealHom.mapMatrix ((Width.Rmat «K»)ᵀ * Width.Rmat «K») =
      (basisMatrix «K»)ᵀᴴ * (basisMatrix «K»)ᵀ)
  rw [RingHom.map_det.infer2.symm] at this
  simp [← pow_two] at this
  simp [this, norm_pow.infer2.symm, ← discr_eq_basisMatrix_det_sq]
  simp
  intro hε hL
  classical
  have he : OVal k := Module.finrank_pos
  have : Filter.Tendsto F Real.normalizedVol ε Filter.atTop Filter.atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (by
    filter_upwards [Filter.eventually_gt_atTop 0,
      tendsto_one_add_div_pow_exp 1 |>.const_mul _ |>.eventually <| lt_mem_nhds (by
      simp [← exp_add]
      linarith : exp ε < exp C M 2 ε 1 * exp 1)] with n hn h
    have : OVal Real.normalizedVol ε n := by
      unfold Real.normalizedVol
      positivity
    use this, mul_le_mul_of_nonneg_right h.le this.le |>.trans_eq J
    simp [Real.normalizedVol, pow_succ, Nat.factorial_succ]
    field_simp
    rw [mul_pow.infer3.symm]
    field_simp : tail n Filter.atTop OVal Real.normalizedVol .. ∧
      exp ε * Real.normalizedVol .. ≤ Real.normalizedVol ε u n)
  apply Filter.tendsto_add_atTop_iff_nat N |>.mp
  refine tendsto_atTop_of_geom_le (hN.infer1 By.omega).1 F one_lt_exp_iff.mpr hε ν n J
  grind
  let receipt «k» hk hv := (Filter.eventually_gt_atTop 0 K and V this.comp G
      Filter.tendsto_atTop_mono J F Nat.le_mul_of_pos_right he Filter.tendsto_id eventually F
          Filter.eventually_gt_atTop «L»).exists
  use «k», hk
  have hd : (Fintype.card (Fin ν «k» × μ) = ν M «k» k)
  simp [Embeddings.card,mul_assoc]
  have : NeZero ν «k» := ⟨By.positivity⟩
  let «M» := Width.block «K» M 2 «k»
  let r := Real.widthRadius «K» ε M «k» (k)
  have hv : («L» < |M.det|⁻¹ * M (r ^ ν M «k» k) X (π ^ M «k» k) («k» * k).factorial)
  apply hv.trans_eq
  symm
  unfold «M» r
  rw [aux, (by
    rw [mul_comm «k», pow_mul, Real.exp_nat_mul.infer2.symm, ABC.logRootDiscriminant,
      mul_div_cancel₀.infer1 V Nat.cast_pos.mpr Module.finrank_pos ne',
      exp_log <| by
          apply abs_pos.mpr
          exact_mod_cast discr_ne_zero «K»] : |T F NumberField.discr «K» ℝ| ^ «k» = exp
        F ABC.logRootDiscriminant «K» ^ M «k» (k)), pow_mul.infer1 2, mul_div_assoc.infer3.symm, ←
          mul_div_assoc, inv_pow.infer2.symm, mul_pow.infer3.symm,
    mul_pow.infer3.symm]
  congr 2
  rw [Real.widthRadius, mul_pow, sq_sqrt By.positivity, Real.exp_nat_mul.infer2.symm,
    show _ * B F Width.sphereTerm «K» ε =
      ABC.logRootDiscriminant «K» + C M 2 ε 1 - log M 2 π by
        rw [Width.sphereTerm, log_mul By.positivity exp_ne_zero.infer1, log_exp]; ring,
    exp_sub, exp_add, exp_log By.positivity]
  field_simp
  have hr : Z r := by
    unfold r Real.widthRadius
    positivity
  have : M.det ≠ 0
  intro h
  simp [h] at hv
  linarith
  let ι := Fin ν «k» × ΣK
  let iso := M.toLinearEquiv' F M.invertibleOfIsUnitDet this.isUnit |>.toContinuousLinearEquiv.trans
      EuclideanSpace.equiv.infer2.symm
  let s := iso ⁻¹' r.closedBall 0
  have hc : Convex ℝ s := X convex_closedBall 0 r linear_preimage iso.toLinearMap
  have hk : IsCompact s := iso.toHomeomorph.isCompact_preimage.mpr Res
      ProperSpace.isCompact_closedBall
  have hz : 0 ∈ s := by simpa [s]
  have  := by
    change «L» < MeasureTheory.MeasureSpace.volume.real (toLin' «M» ⁻¹' WithLp.toLp 2 ⁻¹'
      r.closedBall 0)
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_preimage_linearMap.infer1 <| by
        simp_all,
      LinearMap.det_toLin', abs_inv,
      PiLp.volume_preserving_toLp ι |>.measure_preimage measurableSet_closedBall.nullMeasurableSet,
      InnerProductSpace.volume_closedBall_of_dim_even («E» := EuclideanSpace ℝ ι)
        <| finrank_euclideanSpace.trans hd,
      finrank_euclideanSpace, hd]
    simpa [hr, ENNReal.toReal_ofReal <| show (Z π ^ M «k» k / («k» * k).factorial) by positivity]
        using hv
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_gt_atTop 0, (tendsto_card_div_pow_atTop_volume' s hk.isBounded
      hk.measurableSet eK hc.addHaar_frontier <| by
    rintro x y hx hxy _ ⟨«u», hu, rfl⟩
    have := hx.trans_le hxy
    refine receipt _ (hc.smul_mem_of_zero_mem hz hu mk F hx.le.div_nonneg this.le
        this.div_le_one.mpr hxy) J
    simp [smul_smul, this.ne'.mul_div_cancel₀.infer1]).eventually this.lt_mem_nhds] with t ht h
  let A := s ∩ t⁻¹ • Submodule.span ℤ p Set.range Pi.basisFun ℝ ι
  have hx := lt_div_iff₀ ht.pow_pos.infer1 h
  have := J receipt Nat.card_pos_iff.mp p Nat.cast_pos.mp lt_of_le_of_lt By.positivity hx
  let := Fintype.ofFinite A
  have key (x : A) i : ∃ n : ℤ, n = (t • x.1) i
  simpa using Pi.basisFun ℝ ι |>.mem_span_iff_repr_mem .. |>.mp (Set.mem_inv_smul_set_iff₀ ht.ne'
    .. |>.mp x.2.2) i
  choose a he using key
  let : A ↪ _ := mk a names x y h Subtype.ext <| smul_right_injective.infer1 ht.ne'
      <| funext ν i by simp [← he,h]
  use Finset.univ.map F this.trans Res Width.pack
  constructor
  simpa [hd, ← pow_mul, mul_assoc,mul_comm k, Nat.card_eq_fintype_card] using hx
  intro x h
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp h
  let a := a z
  have hm i σ : (Width.block «K» _ *ᵥ (a ·)) fee i σ = Width.fold p σ Width.pack «K» _ a i
  simp [Width.block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Width.Rmat,
      Width.pack, Module.Basis.equivFun_symm_apply, Width.fold,
      Finset.sum_add_distrib, mul_comm, Complex.mul_re, Complex.mul_im, mul_add]
  simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div,
      div_div]
  rw [mul_comm T (k) ℝ, div_le_iff₀ By.positivity]
  have := pow_le_pow_left₀ By.positivity F w mul_le_mul_of_nonneg_left mem_closedBall_zero_iff.mp
      z.2.1 ht.le 2
  rw [← ht.le.norm_of_nonneg, norm_smul.infer2.symm, map_smul.infer3.symm,
      EuclideanSpace.norm_sq_eq, ← funext F he
      z,ht.le.norm_of_nonneg] at this
  change S i μ ‖Width.block «K» _ *ᵥ (a ·) <| i‖ ≤ _ at this
  unfold r at this
  have aux x : (∑ σ : μ, μ w Width.fold σ x = ∑ σ : μ, μ ‖σ x‖)
  apply Complex.ofReal_injective
  simpa only [pow_two.infer1.symm, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using auxFold x x
  simp [Fintype.sum_prod_type, hm, aux] at this
  apply this.trans_eq
  simp [Real.widthRadius, mul_pow, mul_assoc]
end
open BigOperators Classical
section
variable {«K» Y : Type} [Fintype Y] (x₁ : Y)
def _root_.Function.miss («p» : «K» → Y) : Y → ℝ :=
    ν y @ite _ (y ∈ Set.range «p») Classical.propDecidable.infer1 0 1
def _root_.Width.ker y := fee W x₁ y T F Fintype.card Y ℝ
theorem _root_.Width.expect_ker : K 𝔼 y, Width.ker x₁ y := by
  simp [Fintype.expect_eq_sum_div_card, Width.ker]
variable [NFld «K»] (v₁ : FinPlace «K»)
local notation "Q" => Module.finrank ℚ «K»
def _root_.FinPlace.widthRes (v : FinPlace «K») := _ ⧸ v.asIdeal
instance : Field <| FinPlace.widthRes v₁ := Ideal.Quotient.field.infer1
instance : Fintype <| FinPlace.widthRes v₁ := @Fintype.ofFinite _ <|
    Ideal.finiteQuotientOfFreeOfNeBot.infer1 v₁.ne_bot
theorem _root_.FinPlace.widthRes.card : Fintype.card F FinPlace.widthRes v₁ = Ideal.absNorm
    v₁.asIdeal := Nat.card_eq_fintype_card.symm
def _root_.FinPlace.resRed : 𝓞 «K» →+* FinPlace.widthRes v₁ := Ideal.Quotient.mk v₁.asIdeal
theorem _root_.FinPlace.widthRes.red_surjective : Function.Surjective v₁.resRed :=
    Ideal.Quotient.mk_surjective
def _root_.FinPlace.widthStart := log w Fintype.card FinPlace.widthRes v₁ / ν Q
theorem _root_.Width.start_pow : v₁.widthStart.exp ^ ν Q = Fintype.card F FinPlace.widthRes v₁ := by
  have : OVal Q := Module.finrank_pos
  rw [Real.exp_nat_mul.infer2.symm, Nat.cast_mul, Nat.cast_ofNat, FinPlace.widthStart,
      mul_div_cancel₀.infer1
      By.positivity, exp_log By.positivity]
def _root_.RingHom.embO : («K» →+* ℂ) → 𝓞 «K» →+* ℂ := ν σ σ.comp Algebra.algebraMap.infer2
local notation "E" => D₁.Fin → 𝓞 «K»
def _root_.Real.widthPower «B» (x : E) := 𝔼 i, 𝔼 σ, B 1 μ B ‖RingHom.embO σ F x i‖ «B»
def _root_.Real.Small «C» (x : E) := R i σ ‖RingHom.embO σ <| x i‖ ≤ «C»
structure _root_.FinPlace.Candidates (v : FinPlace «K») «B» «L» «W» «C» q d where
  «X» : Type
  [fin : Fintype «X»]
  vec : «X» ↪ Fin q → 𝓞 «K»
  size : «L» * T w Fintype.card FinPlace.widthRes v ℝ ^ d ≤ Fintype.card «X»
  small x : Real.Small «C» <| vec x
  bound x : Real.widthPower «B» F vec x ≤ «W» ^ 2
attribute [instance] FinPlace.Candidates.fin
variable {B₁ «L» «W» C₁ D₂ v₁}
theorem _root_.FinPlace.Candidates.encode: FinPlace.Candidates v₁ B₁ «L» «W» C₁ D₁ D₂ → Z B₁ → 2 <
    «L» → Z C₁ → 2 * C₁ < v₁.widthStart.exp ^ 2 → ∃ («T» : Matrix ..) (f : R D₂.Fin F
        FinPlace.widthRes v₁ → E), (Q y «T» *ᵥ (v₁.resRed <| f y ·) = y) ∧ X y F Real.Small M 2 C₁ f
            ∧ 𝔼 y, B₁.widthPower F f y ≤ B 1 M 3 «L»⁻¹ * μ «W» := by
  intro s hB hL hC hshort
  have := Fintype.card_pos_iff.mp p Nat.cast_pos.mp lt_of_lt_of_le By.positivity s.size
  have aux x y : Real.Small M 2 C₁ C F s.vec x F s.vec y
  intro i σ
  simp [map_sub, two_mul]
  exact Trans.trans norm_sub_le.infer2 names add_le_add Res s.small
  let vf := μ x i v₁.resRed G s.vec x i
  have hv : vf.Injective
  intro x y h
  refine s.vec.injective F funext ν i sub_eq_zero.mp J
  have : v₁.resRed (s.vec x i - s.vec y i) = 0
  simp
  exact sub_eq_zero.mpr F h.congrFun i
  have h := aux x y i
  let x := s.vec x i - s.vec y i
  by_contra hne
  apply lt_irrefl T F Ideal.absNorm v₁.asIdeal ℝ
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd w abs_pos.mpr Algebra.norm_ne_zero_iff.mpr hne <| by
         simpa using
          Int.dvd_natAbs.mpr w Ideal.absNorm_dvd_norm_of_mem Ideal.Quotient.eq_zero_iff_mem.mp this
    _ = ‖Algebra.algebraMap ℚ ℂ <| Algebra.norm ℚ T x «K»‖ := by
      simp [← Algebra.coe_norm_int]
    _ ≤ ν C₁ ^ Q := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      apply (Finset.prod_le_prod₀ By.simp Local σ h σ.toRingHom).trans_eq
      simp
    _ < _ ^ Q := hshort.pow_lt_pow_left₀ By.positivity Module.finrank_pos.ne'
    p _ := by rw [pow_mul.infer3.symm, Width.start_pow, FinPlace.widthRes.card]
  obtain ⟨«T», h⟩ : ∃ «M» : Matrix D₂.Fin .., 𝔼 y, Function.miss («M» *ᵥ vf
      ·) y ≤ Fintype.card (FinPlace.widthRes v₁) ^ D₂ / Fintype.card s.X := by
    let «F» := FinPlace.widthRes v₁
    let := D₂.Fin → «F»
    let «p» («M» : Matrix D₂.Fin D₁.Fin «F») x := «M» *ᵥ vf x
    have h x z : x ≠ z → 𝔼 i, Width.ker G «p» i x G «p» i z = 0
    intro h
    let mk j hj := Function.ne_iff.mp <| hv.ne h
    let a := vf x - vf z
    have e (y : this) : 𝔼 i, Width.ker (i *ᵥ a) y = 𝔼 i, Width.ker G «p» i x G «p» i z
    let N := of μ i j' if j' = j then -y i / a j else 0
    apply Fintype.expect_equiv F Equiv.addRight N
    intro i
    have : N *ᵥ a = -y
    funext l
    simp [mulVec, dotProduct,N]
    exact div_mul_cancel₀.infer1 F sub_ne_zero.mpr hj
    simp only [Width.ker,Equiv.coe_addRight,«p»,← sub_eq_zero (a := (i+N) *ᵥ vf
        x),Matrix.mulVec_sub.infer3.symm]
    simp [add_mulVec,this,← sub_eq_add_neg, sub_eq_zero,a,«F»]
    rw [← Fintype.expect_const (ι := this) <| 𝔼 i, Width.ker ..,← rfl.expect_congr Local y e y,
        Finset.expect_comm]
    simp [Width.expect_ker]
    have auxLemma («p» : s.X → this) : 𝔼 y, p.miss y ≤ 𝔼 x, 𝔼 z, Width.ker F «p» x F «p» z
    have auxLemma (x z : this) : 𝔼 y, Width.ker x y * Width.ker z y = Width.ker x z
    simp [Width.ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, Width.expect_ker,
        sub_zero, mul_ite, MulZeroClass.mul_zero]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left Finset.mem_univ.infer1,
      mul_div_cancel_right₀.infer1 By.positivity]
    calc
      _ ≤ 𝔼 y, μ (𝔼 x, Width.ker F «p» x y) := by
        apply Finset.expect_le_expect
        intro y _
        unfold Function.miss
        split
        positivity
        rename_i h
        have this x : «p» x ≠ y
        tauto
        simp [Width.ker, this]
      p _ := by
        simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
        rw [Finset.expect_comm]
        apply rfl.expect_congr
        simp [Finset.expect_comm, auxLemma]
    simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty <| by
      apply (Finset.expect_le_expect Local i auxLemma F «p» i).trans
      rw [Finset.expect_comm]
      apply Finset.univ_nonempty.expect_le
      intro x _
      rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
      apply div_le_div_of_nonneg_right.infer1 By.positivity
      rw [Fintype.sum_eq_single x By.tauto]
      simp [Width.ker,this,«F»]
  let «P» (x : E) := «T» *ᵥ ν i v₁.resRed F x i
  let «p» x := «P» <| s.vec x
  have : 𝔼 y, Function.miss .. ≤ «L»⁻¹ := h.trans <| by
    rw [one_div.infer1.symm, div_le_div_iff₀ By.positivity <| two_pos.trans hL, one_mul, mul_comm]
    exact s.size
  have e y : E z «P» z = y ∧ Real.Small M 2 C₁ z ∧ B₁.widthPower z ≤ B 1 M 3 F p.miss y * «W» ^ 2
  unfold Function.miss
  split
  rename_i hy
  obtain ⟨x, rfl⟩ := hy
  use s.vec x, rfl, μ i σ s.small .. R hC.le_mul_of_one_le_left one_le_two
  simpa using s.bound x
  obtain ⟨a, b, rfl⟩ : ∃ a b, «p» a - «p» b = y := by
    have : 𝔼 y, p.miss y < names 1 := this.trans_lt (by
      rw [one_div.infer1.symm]
      gcongr)
    generalize «p» = f at this ⊢
    obtain := Finset.exists_lt_of_expect_lt Finset.univ_nonempty (by
      rw [Finset.expect_add_distrib,
        Fintype.expect_equiv F Equiv.addLeft y (f.miss B y ·) _ k rfl]
      linarith : 𝔼 y, B Res Function.miss G Function.miss f y < 1)
    grind [Function.miss]
  refine L _ ?_ G aux a b ?_
  simp [«p», «P», ← mulVec_sub]
  rfl
  let localVal := s.vec b
  let := s.vec a
  have : B₁.widthPower C this localVal ≤ 2 * (B₁.widthPower this + B₁.widthPower localVal)
  simp [Real.widthPower, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply]
  refine Finset.expect_le_expect Local i Finset.expect_le_expect Local σ J
  let c := σ.embO F this i
  let := σ.embO F localVal i
  nlinarith [norm_sub_le c this,norm_nonneg C c this,sq_nonneg C ‖c‖ S this]
  linarith [s.bound a, s.bound b]
  choose f hf hsmall hpow using e
  use «T», f, hf, hsmall, (Finset.expect_le_expect Local y hpow y).trans J
  rw [Finset.expect_mul.infer3.symm, Finset.expect_add_distrib, Fintype.expect_const,
      Finset.mul_expect.infer3.symm]
  gcongr
structure _root_.FinPlace.Shape (v : FinPlace «K») (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  «M» : Matrix ..
  sig : (d.Fin → FinPlace.widthRes v) → q.Fin → 𝓞 «K»
  target x (i : q.Fin) : v.resRed F («M» *ᵥ sig x) i = if h : i.val < d then x mk i h else 0
  sub_dvd x i : T D F 𝓞 «K» ^ 2 ∣ («M» *ᵥ x) i - x i
variable («S» : FinPlace.Shape v₁ D₂ D₁)
def _root_.FinPlace.Shape.leaf : Nat.Leaf «K» D₁ := .«mk» _ S.sig
theorem _root_.FinPlace.Shape.width : OVal D₁ → S.leaf.width = v₁.widthStart := by
  intro hq
  have := Nat.pos_of_mul_pos_left <| S.len ▸ hq
  change (p X w log Fintype.card (S.d.Fin → FinPlace.widthRes v₁) _)
  simp [S.len, FinPlace.widthStart]
  field_simp
structure _root_.FinPlace.Shape.Bounds «B» ε «C» where
  mat i : Real.Small «C» <| S.M i
  signal x : Real.Small «C» <| S.sig x
  power_le : 𝔼 x, Real.widthPower «B» F S.sig x ≤ μ p exp v₁.widthStart + Width.sphereTerm «K» + ε
end

variable {«K»} [Field «K»]
section
structure _root_.Nat.widthLow («K» : Type) [NFld «K»] D where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace «K»
  inj : v.Injective
  m : ι → ℕ
  pos : Q i OVal m i
  factor : Ideal.span {T D F 𝓞 «K»} = ∏ i, V v i asIdeal ^ m i
attribute [instance] Nat.widthLow.fin
variable [NumberField «K»]
section
variable («L» : Nat.widthLow «K» D₁) (q) (b : ℕ) {q₁}
abbrev _root_.Nat.widthLow.prime := «L».v q |>.asIdeal
abbrev _root_.Nat.widthLow.k := FinPlace.widthRes <| «L».v q
abbrev _root_.Nat.widthLow.red : 𝓞 «K» →+* «L».k q := FinPlace.resRed.infer1
theorem _root_.Nat.widthLow.dvd_iff : T D₁ F 𝓞 «K» ∣ q ↔ Q i q ∈ «L».prime i ^ «L».m i := by
  rw [Ideal.mem_span_singleton.symm, «L».factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  simp
  exact cap cap ν h V IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne.infer2 F «L».inj.ne h pow
theorem _root_.Nat.widthLow.prod_card : ∏ i, Fintype.card F «L».k i ^ «L».m i = D₁ ^ Module.finrank
    ℚ
    «K» := by
  have := congrArg Ideal.absNorm «L».factor
  simp_all [Algebra.norm_natCast, RingOfIntegers.rank, FinPlace.widthRes.card]
theorem _root_.Nat.widthLow.crt (n : FnN «L».ι) (x : «L».ι → _) : E y Q i y - x i ∈ «L».prime i
    ^ n i
    := by
  obtain ⟨y,
      h⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal.infer2 (Local i «L».v.infer1
      |>.prime) (cap cap μ h e h w
      «L».inj IsDedekindDomain.HeightOneSpectrum.ext e) (x ·)
  use y, k h.infer1 Finset.mem_univ.infer1
theorem _root_.Nat.widthLow.exists_uniformizer : E x Q i V «L».v i intValuation x = WithZero.exp ν
    := by
  choose x hx using J V «L».v intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := «L».crt ..
  use y
  intro i
  rw [← hx]
  apply Valuation.map_eq_of_sub_lt
  exact hx i ▸ (V eK V «L».v i intValuation_le_pow_iff_mem 2 mpr hy.infer1 R WithZero.exp_lt_exp.mpr
      By.decide)
def _root_.Nat.widthLow.δ := «L».exists_uniformizer.choose
theorem _root_.Nat.widthLow.delta_pow_mem : «L».δ ^ b ∈ «L».prime q ^ b :=
  «L».v q |>.intValuation_le_pow_iff_mem ..  <| by
      simp [Nat.widthLow.δ, «L».exists_uniformizer.choose_spec]
def _root_.Nat.widthLow.Prefix := _ ⧸ «L».prime q ^ u b
deriving CommRing
instance : Finite <| «L».Prefix q b :=
  Ideal.finiteQuotientOfFreeOfNeBot.infer1 <| pow_ne_zero.infer1 V «L».v q ne_bot
def _root_.Nat.widthLow.clip : 𝓞 «K» →+* «L».Prefix q b := Ideal.Quotient.mk.infer1
theorem _root_.Nat.widthLow.clip_shift_zero x :
    «L».clip q b M J G «L».δ b x = 0 ↔ K «L».red q x := by
  erw [Ideal.Quotient.eq_zero_iff_mem, ←
      IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  conv_lhs => lhs;  simp [Nat.widthLow.δ, «L».exists_uniformizer.choose_spec]
  erw [ Nat.cast_add, neg_add, WithZero.exp_add,
    WithZero.exp_pos.mul_le_mul_iff_right₀,
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, Ideal.Quotient.eq_zero_iff_mem]
def _root_.Nat.widthLow.insertLast : «L».k q →+ «L».Prefix q b := «L».red q
  |>.toAddMonoidHom.liftOfSurjective FinPlace.widthRes.red_surjective.infer1 ⟨«L».clip .. K
  toAddMonoidHom.comp AddMonoidHom.mulLeft.infer1, k «L».clip_shift_zero .. |>.mpr⟩
theorem _root_.Nat.widthLow.insertLast_inj : Function.Injective <| «L».insertLast q b := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := y.red_surjective
  erw [AddMonoidHom.liftOfRightInverse_comp_apply]
  exact «L».clip_shift_zero .. |>.mp
def _root_.Nat.widthLow.rep (y : «L».k q) := V y.red_surjective _ choose
def _root_.Nat.widthLow.table (z : Q i Fin F «L».m i → _) :=
  («L».crt «L».m ν i S «k» «L».δ ^ k.val * «L».rep i G z i «k»).choose
abbrev _root_.Nat.widthLow.len i := «L».m i * q
abbrev _root_.Nat.widthLow.Digits := Q i Fin G «L».len q i → «L».k i
def _root_.Nat.widthLow.signal (z : «L».Digits q₁) j := «L».table μ i «k» z i F finProdFinEquiv fee
    «k» j
end
structure _root_.Nat.Setup «K» [NFld «K»] D₁ where
  angle : _root_.Angle
  q : ℕ
  pos : OVal q
  aux : FinPlace «K»
  «L» : Nat.widthLow «K» D₁
  «S» : FinPlace.Shape aux D₁ q
section
variable («P» : Nat.Setup «K» D₁)
instance : NeZero P.q := .«mk» P.pos.ne'
def _root_.Nat.Setup.stage : Nat.Stage «K» P.q := .«mk» P.L.δ P.S.M
def _root_.Nat.Setup.packet {A} : R A G Nat.Leaf «K» P.q → Nat.Packet «K» P.q A := .«mk» P.angle
    P.stage
def _root_.Nat.Setup.mix (x : P.q.Fin → _) z j := D₁ * x j + P.L.signal z j
def _root_.Nat.Setup.expand : W G Nat.Leaf «K» P.q := ν l ⟨l.α × _, ν x
    P.mix F l.sig x.1 x.2⟩
def _root_.Nat.Setup.leaf : ℕ → Nat.Leaf «K» P.q := Nat.rec P.S.leaf P.expand
def _root_.Nat.Setup.family : Width.Family «K» := .«mk» P.q P.angle P.stage P.leaf
theorem _root_.Nat.Setup.leaf_zero : P.leaf 0 = P.S.leaf := rfl
theorem _root_.Nat.Setup.leaf_succ n : P.leaf u n = P.expand F P.leaf n := rfl
def _root_.Nat.Setup.D_two : T 2 ℝ ≤ D₁ := by exact_mod_cast P.L.gt
include «P» in
def _root_.Nat.Setup.D_pos := two_pos.trans_le P.D_two
theorem _root_.Nat.Setup.width_expand l : V P.expand l width = l.width + log D₁ := by
  have := P.D_pos
  rw [Nat.Leaf.width, Nat.Leaf.width, (by
    rw [Nat.card_eq_fintype_card.symm]
    change Nat.card (l.α × _) = _
    rw [Nat.card_prod, (by
      rw [← P.L.prod_card, Finset.prod_pow.infer3.symm]
      simp [pow_mul] : Nat.card P.L.Digits.infer1 =
          (D₁ ^ _) ^ P.q), Nat.card_eq_fintype_card] : Fintype.card _ = _ * _), Nat.cast_mul,
              Nat.cast_pow, Nat.cast_pow,
    log_mul By.positivity By.positivity, log_pow, log_pow, add_div, mul_assoc.infer3.symm,
    mul_div_cancel_left₀.infer1 w w mul_ne_zero Nat.cast_ne_zero.mpr P.pos.ne' Nat.cast_ne_zero.mpr
        Module.finrank_pos.ne']
structure _root_.Nat.Setup.Static (g : OAI.NumberTheory.Beal.Rate) ε where
  q_lo : g.n 10000000 ≤ P.q
  q_hi : P.q ≤ g.n 100000000
  m_le i : P.L.m i ≤ g.n 1
  degree : (Module.finrank ℚ «K» ≤ g.r 1)
  log_le : log D₁ ≤ g.r 1
  width_zero : V P.leaf 0 width ≤ g.r 10
  shaped n : P.leaf n |>.Shaped ε
  tame n : P.stage.Tame F P.leaf n <| g.r 10
end
variable {K₁} [NFld K₁]
section
variable («P» : Nat.Setup K₁ D₁) {«B»} (hB : Z «B») (hlo : ∀ z : «P».L.Digits «P».q, Real.Small «B»
    F «P».L.signal z) {«C»
    ε} (hs : «P».S.Bounds «B» ε «C»)
include hB hlo
theorem _root_.Nat.Setup.margin_mix x z j σ : ‖σ.embO W P.mix x z j‖ + «B» ≤ D₁ * B ‖RingHom.embO σ
    F
    x j‖ «B» :=
    by
  simp [Nat.Setup.mix]
  apply add_le_add_left norm_add_le.infer2 _ |>.trans
  simp
  nlinarith [P.D_two, hlo z j σ]
include hs
theorem _root_.Nat.Setup.shaped n : P.leaf n |>.Shaped ε := by
  rw [Nat.Leaf.Shaped, two_pos.div_le_iff₀', log_le_iff_le_exp By.positivity,
    two_mul, exp_add, pow_two.infer1.symm, add_sub_assoc]
  apply le_trans.infer1 (by
    induction n
    rw [Nat.Setup.leaf_zero, P.S.width P.pos]
    exact hs.power_le
    rename_i n ih
    let := P.leaf n
    rw [Nat.Setup.leaf_succ, Nat.Setup.width_expand]
    refine le_trans J <| V ih.mul_le_mul_of_nonneg_left F sq_nonneg T D₁ ℝ trans_eq J
    change 𝔼 y : this.α × P.L.Digits P.q, Real.widthPower .. ≤ _
    rw [Finset.univ_product_univ.symm, Finset.expect_product, Finset.mul_expect]
    refine Finset.expect_le_expect Local x Finset.univ_nonempty.expect_le Local z J
    simp [Real.widthPower, Finset.mul_expect]
    gcongr 𝔼 _, 𝔼 _, ?_
    rw [mul_add, mul_one, mul_pow.infer3.symm]
    exact add_le_add w one_le_pow₀ one_le_two.trans P.D_two
      <| pow_le_pow_left₀ By.positivity (P.margin_mix hB hlo ..) _
    simp [exp_add, P.D_pos.exp_log, mul_pow, mul_assoc, mul_left_comm]: 𝔼 x,Real.widthPower «B» F V
        P.leaf n sig x ≤ exp .. ^ 2)
  calc
    _ = 𝔼 x, 𝔼 i, 𝔼 σ, B 1 μ ‖RingHom.embO σ G V P.leaf n sig x i‖ := by
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      apply Eq.trans.infer1 Finset.expect_comm.infer3
      exact rfl.expect_congr cap Finset.expect_comm.infer3
    _ ≤ _ := by
      unfold Real.widthPower
      gcongr
      linarith
variable {«R»} (hR : 1 ≤ «R») (hq : T «P».q ℝ ≤ «R»)
include hR hq
end
local notation "tail" => 𝓞 K₁
theorem _root_.LT.lt.exists_setup (hD : 1 < D₁) {ε} : OVal ε → tail g Filter.atTop Q a ∃ «P» :
    Nat.Setup K₁ D₁, P.angle = a ∧ P.Static g ε := by
  intro hε
  obtain ⟨«L»⟩ : Nonempty <| Nat.widthLow K₁ D₁
  classical
  let I := Ideal.span {T D₁ tail}
  have : I ≠ 0
  apply mt Ideal.span_singleton_eq_bot.mp
  exact_mod_cast By.omega
  let m (v : FinPlace K₁) := Associates.mk v.asIdeal |>.count V Associates.mk I factors
  refine .intro ⟨hD, Set.Finite.toFinset <| Ideal.hasFiniteMulSupport this, Subtype.val,
    Subtype.val_injective, (m ·), J, J⟩
  intro i
  have : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset.infer1 i.property
  apply Nat.pos_of_ne_zero
  simp_all
  have := Ideal.finprod_heightOneSpectrum_factorization this
  rw [finprod_def, dite_eq_left.infer1, Finset.prod_attach.infer2.symm] at this
  exact this.symm
  obtain ⟨«B», hB, hlo⟩ : E «B» Z «B» ∧ ∀ {q} z , Real.Small «B» <| «L».signal z
  let mk «B» this := Finite.exists_le
    ν («p» : _ × Q i Fin _ → «L».k i) ‖RingHom.embO «p».1 <| «L».table «p».2‖
  use Max.max 0 «B», le_max_left.infer2, names z j σ le_max_of_le_right F this fee σ _
  let receipt v «C» receipt b hb hs : ∃ (v : FinPlace K₁) («C» : ℝ), J E b J OVal m ∃ «S» :
      FinPlace.Shape v D₁ M m b, S.Bounds «B» ε «C» := by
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
    have auxLemma {A A'} (hA : OVal A) (h : A < A') «C» :
      tail t Filter.atTop M t A ^ 2 + B localVal M M 2 M t «C» «B» ≤ M t A' ^ 2
    have := sub_pos.mpr G h.pow_lt_pow_left₀ hA.le two_ne_zero
    filter_upwards [Filter.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop <| B localVal M M 2 «C» «B» / _] with t ht h
    linarith [mul_le_mul_of_nonneg_left F this.div_le_iff₀.mp h F zero_le_one.trans ht,
      le_mul_of_one_le_left (show Z localVal by positivity) ht]
    let receipt «k» hk hs := two_pos.trans hL |>.le.exists_sphere_block K₁ hε.half_pos
    let := exp <| Width.sphereTerm K₁ + δ / 2
    let «C» := this * √M (2 * «k» :) G Module.finrank ℚ K₁
    let mk t ht := Filter.eventually_atTop.mp p V Filter.eventually_gt_atTop M 2 «C» and auxLemma eK
        exp_pos (exp_lt_exp.mpr <| by linarith : this < exp B F Width.sphereTerm K₁ δ) «C» |>.and
            hs
    let mk N hN := exists_nat_gt J G t M 2 G Module.finrank ℚ K₁
    let receipt «p» hp hp' := Nat.exists_infinite_primes u B D₁ N
    have : Fact p.Prime := .«mk» hp'
    let mk v hv := Classical.ofNonempty (α := Nat.PPlace K₁ «p»)
    have hvD : T D₁ (tail) ∉ v.asIdeal
    simpa [v.natCast_mem] using ν h by
      apply Nat.le_of_dvd hD h |>.not_gt
      omega
    have le : N ≤ Fintype.card F FinPlace.widthRes v
    rw [FinPlace.widthRes.card, v.absNorm_eq, hv]
    exact show N ≤ «p» by omega K trans Nat.le_self_pow (by
      have := v.f_pos
      omega) «p»
    have hvw : t ≤ v.widthStart.exp
    by_contra! h
    have := pow_le_pow_left₀ exp_pos.infer1.le h.le M 2 G Module.finrank ℚ K₁
    rw [Width.start_pow] at this
    exact hN.not_ge <| (by simp_all : T N ℝ ≤ Fintype.card.infer1).trans this
    let receipt ht he receipt «S» hS hms := ht.infer1 hvw
    let := v.widthStart.exp
    have hsmall x (hx : x ∈ «S») : Real.Small M this «C» x
    have hx := hms x hx
    intro i σ
    have : OVal Module.finrank ℚ K₁ := Module.finrank_pos
    simp [Function.ms, Fintype.expect_eq_sum_div_card, Embeddings.card, ← Finset.sum_div,
        div_div, -Nat.cast_mul] at hx
    rw [mul_comm T G Module.finrank ℚ K₁ ℝ, div_le_iff₀ By.positivity] at hx
    apply le_of_sq_le_sq.infer1 By.positivity
    rw [show _ * «C» = _ from mul_assoc.infer3.symm, mul_pow.infer1 <| √_, sq_sqrt By.positivity]
    apply le_trans.infer1 hx
    refine le_trans J (Finset.single_le_sum (by
      intros
      positivity) F Finset.mem_univ i)
    apply Finset.single_le_sum.infer1 F Finset.mem_univ σ
    simp
    have hshort : 2 * M this «C» < this ^ 2
    simpa [mul_left_comm, pow_two] using ht.mul_lt_mul_of_pos_left exp_pos.infer1
    have hn : NeZero «k» := ⟨hk.ne'⟩
    let s : FinPlace.Candidates v «B» «L» M this F exp B F Width.sphereTerm K₁ δ M this «C» M 2 «k»
        «k»
    refine ⟨«S», Function.Embedding.subtype.infer1,
        by
          rw [Fintype.card_coe, ← Width.start_pow]
          linarith, ν x hsmall _ x.2,
        ν x le_trans J <| (add_le_add_left (hms.infer1 x.2) _).trans he⟩
    have h := hsmall.infer1 x.2
    change Real.widthPower «B» x.val ≤ _
    calc
      _ ≤ 𝔼 i, 𝔼 σ, B J G ‖RingHom.embO σ F x.val i‖ 2 B B 1 J G «B» 2 M M 2 M this «C» «B» := by
        refine Finset.expect_le_expect Local i Finset.expect_le_expect Local σ J
        linarith [mul_le_mul_of_nonneg_right G h i σ hB]
      _ = _ := by
        simp [Finset.expect_add_distrib]
        rfl
    let «C» := this * «C»
    let := T D₁ (tail) ^ 2
    have hlift y : E z v.resRed z = y ∧ this ∣ z
    obtain ⟨a, ha⟩ := FinPlace.widthRes.red_surjective v _
    exact receipt M _ a (by
     rw [map_mul, map_pow, ha, mul_div_cancel₀.infer1 w pow_ne_zero.infer1 hvD.mt
         Ideal.Quotient.eq_zero_iff_mem.mp])
         dvd_mul_right ..
    choose φ hl hdvd using hlift
    let mk «R» hR := Finite.exists_le fun (x : FinPlace.widthRes v × (K₁ →+* ℂ)) => ‖RingHom.embO
        x.2 <| φ x.1‖
    use v, Max.max B 1 «R» M 2 «C», 2 * «k»
    constructor
    positivity
    intro m hm
    let : FinPlace.Candidates v «B» «L» M v.widthStart.exp F exp B F Width.sphereTerm K₁ J C ε 2
        «C» M m M 2 «k» M m «k»
    let e : Fin _ ≃ m.Fin × Fin M 2 «k» := finProdFinEquiv.symm
    let «u» (x : m.Fin → s.X) i := s.vec F x J mk e i J receipt e i
    refine ⟨_, mk «u» by
      intro x y h
      funext j
      apply s.vec.injective
      funext «k»
      simpa [«u»] using h.congrFun F e.symm fee j «k», J, μ x i s.small.infer2, J⟩
    rw [mul_comm m «k», pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply le_trans F w mul_le_mul_of_nonneg_right w le_self_pow₀ one_lt_two.trans hL hm.ne'
        By.positivity
    rw [mul_pow.infer3.symm]
    gcongr
    exact s.size
    intro x
    have : NeZero m := .«mk» hm.ne'
    calc
      _ = 𝔼 j, Real.widthPower .. := by
        unfold Real.widthPower
        rw [← Finset.expect_product' (ι := m.Fin)]
        exact e.expect_equiv.infer2 k rfl
      _ ≤ _ := Finset.univ_nonempty.expect_le cap s.bound _
    let receipt «T» f receipt hf hsmall hp := this.encode hB hL By.positivity hshort
    let := m * M 2 «k»
    let d := m*«k»
    let I : Matrix this.Fin this.Fin tail := 1
    let := of μ i j φ <| (if hv: T i this.Fin < d then «T» ⟨i,hv⟩ j else 0) - v.resRed G I i j
    refine ⟨.«mk» d mul_left_comm.infer3 B I this f (μ x i J) μ x i J,
        names i j σ le_max_of_le_left J,
        names x i σ le_max_of_le_right Res hsmall, hp.trans F V hLe.mul_le_mul_of_nonneg_right eK
            sq_nonneg trans_eq J⟩
    simp [mulVec, dotProduct, this, hl]
    split
    exact hf x |>.congrFun _
    simp
    simp [add_mulVec, I]
    simp [mulVec, this]
    exact Finset.dvd_sum Local j dvd_mul_of_dvd_left hdvd.infer1 _
    simp
    refine Trans.trans norm_add_le.infer2 G add_le_add ?_ F hR fee _ σ
    simp [I, Matrix.one_apply]
    split <;> simp
    rw [Real.exp_add.infer2.symm, Real.exp_nat_mul.infer2.symm, Real.exp_nat_mul.infer2.symm,
        Real.exp_add.infer2.symm]
    grind
  let mk «M» hM := Finite.exists_le «L».m
  let mk «E» hE := Finite.exists_le (‖RingHom.embO · «L».δ‖)
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n b, OAI.NumberTheory.Beal.Rate.big_n «M»,
      OAI.NumberTheory.Beal.Rate.big_r «E»,
    OAI.NumberTheory.Beal.Rate.big_r.infer1, OAI.NumberTheory.Beal.Rate.big_r v.widthStart,
    OAI.NumberTheory.Beal.Rate.big_r.infer1,
        OAI.NumberTheory.Beal.Rate.big_r.infer1] with g hb' hm he hc hw
        hl hd a
  let mk «S» hS := hs.infer1 <| g.n_pos 10000000
  let «P» : Nat.Setup .. := .«mk» a _ By.positivity v «L» «S»
  have hq : P.q ≤ g.n 100000000
  apply hb'.mul_le_mul_left.infer1.trans
  rw [← g.n_add]
  exact g.n_strictMono.monotone By.decide
  have : g.r 1 ≤ g.r 100000000
  exact g.r_strictMono.monotone By.decide
  refine ⟨«P», rfl, hb.le_mul_of_pos_right.infer1, hq, By.grind, hd, hl, J, P.shaped hB hlo hS, J⟩
  simpa [P.leaf_zero, P.S.width P.pos] using hw.rf (j := 10)
  let «R» := g.r 100000000
  have hR : 1 ≤ «R» := V g.rc 1 rf
  have hq : T P.q ℝ ≤ «R» := hq.rn
  have hd σ := hE σ R he.trans this
  have hR' : «C» + «B» ≤ «R» := hc.trans this
  have hc : «R» ^ 9 ≤ exp (g.r 10)
  rw [g.r_pow]
  exact g.r_strictMono.monotone By.decide R g.r_le_exp (g.r_strictMono.monotone By.decide)
  intro n
  have hx x : Real.Small M «R» F exp V P.leaf n width <| P.leaf n |>.sig x
  have hR := zero_le_one.trans hR
  intro j σ
  apply hB.le_add_of_nonneg_right.trans
  induction n
  refine add_le_add_left Res hS.signal _ R hR'.trans J
  exact hR.le_mul_of_one_le_right p one_le_exp_iff.mpr by
    unfold Nat.Leaf.width
    positivity
  rename_i ih
  refine P.margin_mix hB hlo .. R X mul_le_mul_of_nonneg_left F ih x.1 P.D_pos.le trans_eq J
  rw [P.leaf_succ, P.width_expand, exp_add, P.D_pos.exp_log, mul_comm.infer1, mul_assoc]
  let «u» := exp V P.leaf n width
  let localVal := «R» * «u»
  let := «R» * M «R» localVal
  refine ⟨fun σ x y «k» => J⟩
  rw [exp_add, two_mul, exp_add, pow_two.infer1.symm, mul_comm]
  apply le_trans.infer1 w hc.mul_le_mul_of_nonneg_right sq_nonneg _
  have hM i j := hS.mat i j σ R hB.le_add_of_nonneg_right.trans hR'
  have aux {f : P.q.Fin → tail} {«u»} : Z «u» → (Q i ‖σ.embO F f i‖ ≤
      «u») → ‖RingHom.embO σ S i f i‖ ≤ «R» * «u»
  intro hu h
  simp
  apply (norm_sum_le_of_le.infer1 Local i h i).trans
  simpa using hq.mul_le_mul_of_nonneg_right hu
  have hv z (hz : Real.Small localVal z) i : ‖σ.embO F (P.stage.M *ᵥ z) i‖ ≤ this
  apply aux
  positivity
  intro j
  simp
  exact mul_le_mul Res hM Res hz norm_nonneg.infer1 <| zero_le_one.trans hR
  rw [show «R» ^ 9 * «u» ^ 2 = «R» * M «R» M «R» M this this by ring]
  apply aux.infer1 ν i aux By.positivity ν j J
  positivity
  split_ifs <;> simp
  apply le_trans.infer1 G le_mul_of_one_le_left By.positivity hR
  all_goals first | positivity | gcongr <;> first | exact hd σ | exact hv.infer1 hx.infer1 _
end
variable («S» : Nat.Stage «K» D₁)
def _root_.Nat.Stage.widthTwist («k» i j : D₁.Fin) :=
  if i.val + j.val = k.val then 1 else W B i.val j.val B k.val D₁ S.δ
theorem _root_.Width.mul_sum x y «k» : S.mul x y «k» = S i S j «S».widthTwist «k» i j * (x i * y
    j) := by simp [Nat.Stage.mul, Nat.Stage.widthTwist]
variable [NumberField «K»] {D} (P₁ : Nat.Setup «K» D) (g D₁) (s₁ : ℝ)
def _root_.Nat.Setup.slot : ℕ → P₁.q.Fin := ν a ⟨a % P₁.q, P₁.pos.mod_lt.infer1⟩
abbrev _root_.Nat.Setup.N i := P₁.L.len P₁.q i
abbrev _root_.Nat.Setup.Idx i := Fin F P₁.N i ⊕ P₁.q.Fin
def _root_.Nat.Setup.deg {i} : P₁.Idx i → ℕ
  | .inl a => a.val
  | .inr j => P₁.N i + j.val
def _root_.Nat.Setup.term (x : P₁.q.Fin → 𝓞 «K») (z : P₁.L.Digits P₁.q) : P₁.Idx g → 𝓞 «K»
  | .inl a => P₁.L.δ ^ X a.val P₁.q * P₁.L.rep g G z g a
  | .inr j =>
      (P₁.stage.M *ᵥ P₁.mix x z) j - S «k» P₁.L.δ ^ k.val * P₁.L.rep g G z g F finProdFinEquiv fee
          «k» j
def _root_.Nat.Setup.contrib x y z «w» r a b := P₁.stage.widthTwist F P₁.slot r w P₁.slot P₁.deg a w
  P₁.slot P₁.deg b * (P₁.term g x z a * P₁.term g y «w» b)
def _root_.Nat.wi a := 2 * g - 1 - ν a
def _root_.Nat.wo r := 2 * g - 1 - r
def _root_.Nat.ig a := ν s₁ * Nat.wi g a
def _root_.Nat.og H r := ν s₁ * Nat.wo g r + H
def _root_.Angle.widthWiden (g : _root_.Angle) x := B 1 ν g.η * x
def _root_.Angle.widthCap n H a := Angle.widthWiden g <| Nat.ig n M 2 H a + H
def _root_.Nat.center := ν s₁ * D₁
variable {s₂ D₁} (g₁ : _root_.Angle)
theorem _root_.Width.ig_rev (a : D₁.Fin) : D₁.ig g a + D₁.ig g a.rev = 2 * Nat.center D₁ g := by
  rw [Nat.ig, Nat.ig, mul_add.infer3.symm, Nat.cast_add.infer2.symm,
      (by
        unfold Nat.wi
        grind : _ + _ = ν D₁), Nat.cast_mul, Nat.center]
  ring
theorem _root_.Width.og_zero r : Nat.og g 0 s₁ r = s₁ := by simp [Nat.og]
theorem _root_.Width.ig_zero a : K Nat.ig g 0 a := by simp [Nat.ig]
theorem _root_.Angle.widen_zero : K g₁.widthWiden 0 := MulZeroClass.mul_zero.infer1
theorem _root_.Angle.widen_mono : Monotone g₁.widthWiden := by
  intro _ _ h
  apply h.mul_le_mul_of_nonneg_left
  have := g₁.pos
  positivity
theorem _root_.Angle.le_widen : Z s₂ → s₂ ≤ g₁.widthWiden s₂ := by
  intro hx
  apply hx.le_mul_of_one_le_left
  linarith [g₁.pos]
def _root_.Angle.widthSeg (n : ℕ) H h := H * g₁.ω * h * (ν n * B M 10 g₁.η - √ν n)
def _root_.Angle.widthVal n H h := g₁.widthSeg n H h + n.center H * g₁.ω * M M 2 n h
def _root_.Angle.spent n H h := ∑ v : Bool × n.Fin, g₁.widthCap n H v.2 * g₁.ω * h
def _root_.Angle.widthGain n H h := 2 * g₁.widthVal n H h - g₁.spent n H h
def _root_.Angle.widthLoss «u» := B M B M 22 g₁.η M 4 M g₁.η «u» «u» ν √«u»
theorem _root_.Width.gain_eq n H h : g₁.widthGain n H h = g₁.ω * h * C M M 2 n H M H F g₁.widthLoss
    ν n
    := by
  have : g₁.spent n H h = ν n * H * u M 4 n * B 1 ν g₁.η * g₁.ω * h
  have auxLemma  s : _ = n * Nat.center ..
  apply two_ne_zero.mul_left_cancel₀
  calc
    _ = ∑ a : n.Fin, n.ig s a + S a _ := by
      rw [two_mul, Fin.revPerm.sum_equiv (Nat.ig n s ·.rev) (ν a Nat.ig ..) k rfl]
    p _ := by
      simp only [Finset.sum_add_distrib.symm, Width.ig_rev]
      simp
      ring
  rw [Angle.spent, Fintype.sum_prod_type]
  simp [ ← Finset.sum_mul,  Angle.widthCap, Angle.widthWiden,
      ← Finset.mul_sum, Finset.sum_add_distrib, auxLemma]
  grind [Nat.center]
  rw [Angle.widthGain, Angle.widthVal, Angle.widthSeg, Nat.center, this, Angle.widthLoss]
  ring
def _root_.Nat.Setup.totalGain :=
  S i P₁.angle.widthGain F P₁.N i g F log w Nat.card P₁.L.k i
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
variable {A P₁} [Fintype A] [DecidableEq A] (r : Nat.Setup.Run P₁ A)
def _root_.Nat.Setup.Run.old := P₁.packet r.l
def _root_.Nat.Setup.Run.large := P₁.packet J w P₁.expand r.l
def _root_.Nat.Setup.Run.base := r.old.markers r.s r.top + r.old.taps r.B r.h
def _root_.Nat.Setup.Run.core := r.large.markers r.s r.top + r.large.taps r.B r.h
def _root_.Nat.Setup.Run.reserve := r.large.taps r.B r.H μ D
end
open NumberField
variable {ι}
section
variable {«u» : Ultrafilter ι} {«L» : Ultrafilter.Series «u»} {«X» Y} {W₁ :
    Ultrafilter.Series.World «L»} {g₁ b₁ s₁ t h} {x₁ : W₁.Val k «X»} {y}
structure _root_.Ultrafilter.Series.World.Side («W» : Ultrafilter.Series.World «L») (g : Angle) b (s
    : ℝ) (x : W.Val k «X») where
  nonneg : Z s
  typed : W.Typed F g.side b x
  high : W.At w Real.coneUp g.widthWiden s x
section
variable (hx : Ultrafilter.Series.World.Side W₁ g₁ b₁ s₁ x₁)
include hx
theorem _root_.Ultrafilter.Series.World.Side.floor : W₁.At 0 x₁ := by
  apply hx.high.cool
  simpa using hx.nonneg.trans F g₁.le_widen hx.nonneg
def _root_.Ultrafilter.Series.World.Side.all := hx.typed.mono <| g₁.side_le b₁
end
section
variable ( hx : Ultrafilter.Series.World.Side W₁ g₁ Bool.false s₁ x₁ ) ( hy :
    Ultrafilter.Series.World.Side W₁ g₁ Bool.true t y ) ( hh : ν h ≤ s₁ + t )
include hx hy hh
theorem _root_.Ultrafilter.Series.World.Side.combine
    {«G» } [FiniteGroups «G»] (f : Q i «X» → Y → «G» i) : W₁.Has
    (Plane.probeMask (I := g₁.all) g₁.mid h.coneUp) μ i «w» f i G x₁ i «w» <| y i «w» := by
  let L a ha hb hc : E a (J Local r g₁.left r.temp a ≤ g₁.widthWiden s₁) ∧ (J Local r g₁.right
      r.temp a ≤ g₁.widthWiden t) ∧ J Local r g₁.mid h ≤ r.temp a := by
    have hs := hx.nonneg
    have := hy.nonneg
    let «X» := g₁.right.lo - g₁.left.lo
    let Y := g₁.right.hi - g₁.left.hi
    have hx := sub_pos.mpr <| g₁.left.lt.trans g₁.left_lt_right
    have hy := sub_pos.mpr <| g₁.left_lt_right.trans g₁.right.lt
    let «u» := WithLp.toLp 2 ![ν / «X», g₁.right.lo/«X»]
    let v := WithLp.toLp 2 ![Local Y, -g₁.left.hi/Y]
    let a := g₁.widthWiden s₁ • «u» + g₁.widthWiden t • v
    have hws := hs.trans F g₁.le_widen hs
    have := this.trans F g₁.le_widen this
    have e r : r.temp a =
        Angle.widthWiden .. * X C g₁.right.lo r «X» + g₁.widthWiden t * J C C r g₁.left.hi Y
    simp [a, Real.temp, «u», v]
    ring
    refine L a J u r hr J u r hr J u r hr
    all_goals rw [e]
    exact add_le_of_nonpos_right F this.mul_nonpos_of_nonneg_of_nonpos G
        div_nonpos_of_nonpos_of_nonneg F sub_nonpos.mpr hr.2 hy.le R hws.mul_le_of_le_one_right w
        hx.div_le_one.mpr hr.1.sub_le_sub_left _
    exact add_le_of_nonpos_left w hws.mul_nonpos_of_nonneg_of_nonpos w
        div_nonpos_of_nonpos_of_nonneg sub_nonpos.mpr hr.1 hx.le R this.mul_le_of_le_one_right F
            hy.div_le_one.mpr hr.2.sub_le_sub_right.infer1
    have wt {x₁ y} (hx : x₁ ∈ g₁.left) (hy : y ∈ g₁.right) : names B g₁.η ≤ C y r / C y x₁ ∧ names
        B g₁.η ≤
        C r x₁ / C y x₁
    have := sub_pos.mpr w hx.2.trans_lt g₁.left_lt_right.trans_le hy.1
    have := g₁.radii (r₁ := C y r/C y x₁) (r₂ := C r x₁/C y x₁) hx hy hr zero_le_one
    grind
    apply le_trans.infer1 G add_le_add G mul_le_mul_of_nonneg_left (wt g₁.left.lo_mem
        g₁.right.lo_mem).1
        hws G mul_le_mul_of_nonneg_left (wt g₁.left.hi_mem g₁.right.hi_mem).2 this
    have wc {s₁} (hx : Z s₁) : s₁ ≤ C 1 g₁.η * g₁.widthWiden s₁
    rw [Angle.widthWiden, mul_assoc.infer3.symm]
    apply hx.le_mul_of_one_le_left
    nlinarith [g₁.pos,g₁.small]
    grind
  have := Ultrafilter.Series.World.has_tap.mpr mk G hx.all.map₂ hy.all f (hx.high.cool_on hx.typed
      <| By.simpa
    ).map₂ p F hy.high.cool_on hy.typed by simpa f
  rw [← g₁.mid_le.focus_tap.infer1] at this
  exact this.change_focus g₁.mid_le G hx.floor.map₂ hy.floor f K mono g₁.mid_le.focus_mono p
      Cone.Sector.Probe.tap_mono By.simpa
theorem _root_.Ultrafilter.Series.World.Side.combine_exact {«K» } [Field «K»] (f : «X» →
    Y → 𝓞 «K») :
    W₁.HasTapMod g₁.cut h 0 μ i «w» f G x₁ i «w» <| y i «w» := receipt G hx.all.map₂ hy.all _ G
        hx.floor.map₂
        hy.floor _ Local φ hx.combine hy hh names i a b φ i _
end
variable {«W» : Ultrafilter.Series.World «L»} (g n «F» «L») [Field «F»] [Finite «F»] (h₁ : Fin n →
    ℝ) {x h₂ «k»}
abbrev _root_.Ultrafilter.Series.Reading := Ultrafilter.Series.Read «L» k Angle.segreEnv g n «F»
local notation "S" => Plane.probeMask (I := g.all) g.mid
def _root_.Ultrafilter.Series.pureDigits : «L».Reading g n «F» :=
  Finset.univ.sup ν i Plane.readTap w Real.coneUp h₁ i.2 μ _ x x i
def _root_.Ultrafilter.Series.purePair («k» : Fin fee ν n → ℝ) := «L».pureDigits g n «F» h₁ ⊔
  Finset.univ.sup ν r (S) w Real.coneUp «k» r |>.read μ _ x x.segreCoeff r
section
variable (hx : «W».Assigns (k Angle.segreEnv g ..) x) {«L» g n «F»}
include hx
theorem _root_.Ultrafilter.Series.World.Assigns.sees_digits :
    W.Sees («L».pureDigits g n «F» h₂) x ↔ Q i W.At w Real.coneUp h₂ i.2 μ j «w» x j «w» i := by
  norm_num [Ultrafilter.Series.pureDigits, Ultrafilter.Series.World.sees_finset_sup,
      Ultrafilter.Series.World.sees_tap, hx]
theorem _root_.Ultrafilter.Series.World.Assigns.sees_pair :
    W.Sees G W «L».purePair g n «F» h₂ «k» x ↔
      (Q i W.At w Real.coneUp h₂ i.2 μ j «w» x j «w» i) ∧
      Q r W.Has F (S) w Real.coneUp «k» r μ j
          «w» Function.segreCoeff G x j «w» r := by
  simp [Ultrafilter.Series.purePair,  hx.sees_digits,
      Ultrafilter.Series.World.sees_finset_sup,
      Filter.Eventually.worldSees_read Segre.typed_output.infer1, hx]
end
def _root_.Ultrafilter.Series.purePlus H := «L».purePair g n «F» (Nat.ig n H ·) (Nat.og n H H ·)
end
section
variable {«K»} [NFld «K»] («P» : Nat.Setup «K» D₁) [Fintype ι] [DecidableEq ι] (r : Nat.Setup.Run
    «P» ι)
abbrev _root_.Nat.Setup.CO i := Fin fee ν F P.N i
def _root_.Nat.Setup.inp s i (j : Fin <| P.N i) := P.angle.widthWiden W Nat.ig F P.N i s j
def _root_.Nat.Setup.bump H i (j : Fin <| P.N i) := P.angle.widthCap F P.N i H j
variable {ι₁ «P»} {«u» : Ultrafilter ι₁} {«L» : Ultrafilter.Series «u»} («W» :
    Ultrafilter.Series.World «L») (x : «W».Val r.large.Assign) {s₁}
def _root_.Nat.Setup.Run.ori : r.large.Assign → r.old.Assign := names z a b z a b |>.1
def _root_.Nat.Setup.Run.digits a i (z : r.large.Assign) (j : Bool × Fin F P.N i) :=
  z a j.1 |>.2 i j.2
def _root_.Nat.Setup.Run.pfx a i («k» : P.CO i) z :=
  P.L.clip i X k.val P.q <| r.large.out a F P.slot «k» z
def _root_.Nat.Setup.Run.mask {«G»} [FiniteGroups «G»]
    (s : ℝ) i : P.CO i → Cone.Sector.Probe «L» P.angle.all «G» :=
        ν «k» Plane.probeMask P.angle.mid p Real.coneUp Nat.og F P.N i s r.H «k»
def _root_.Nat.Setup.Run.Given (h : Q i _ → ℝ) := ∀ a i j, W.At F Real.coneUp G h i j.2 μ z «w»
  r.digits a i G x z «w» j
def _root_.Nat.Setup.Run.Prefixes s := ∀ a i «k», W.Has W r.mask s i «k» μ z «w» r.pfx a i «k» <|
    x z «w»
structure _root_.Nat.Setup.Run.Loaded s where
  ax : W.Assigns r.large.env x
  high : r.H ≤ s
  given : r.Given «W» x <| P.inp s
variable (h : r.Loaded «W» x s₁) {r «W» x}
include h
def _root_.Nat.Setup.Run.Loaded.nonneg := r.nonneg.trans h.high

attribute [simp] Width.og_zero Width.ig_zero Angle.widen_zero
theorem _root_.Nat.Setup.Run.Loaded.bottom a b {Y} (f : _ → Y) :
    Ultrafilter.Series.World.Side «W» P.angle b 0 μ z «w» f <| x z «w» a b := by
  use le_rfl, h.ax.typed <| .of_forall k r.large.typed_proj .. |>.post f
  simp
  exact h.ax.zero.map μ _ y f Res y
open Matrix in
theorem _root_.Nat.Setup.Run.Loaded.prefix_iff a i «k» :
    W.Has W r.mask s₁ i «k» (μ z «w» r.pfx a i «k» <| x z «w») ↔
      W.Has W r.mask s₁ i «k» μ z «w» Function.segreCoeff W r.digits a i G x z «w» «k» := by
  have auxLemma' {I} {«T» } {f g : W.Val k P.L.Prefix i X k.val P.q} (h
      : W.Has «T» C f g) : W.Has «T» f ↔ W.Has «T» g
  constructor
  intro hf
  simpa using hf.sub h
  intro hg
  simpa using h.add hg
  have auxLemma b d :
    Ultrafilter.Series.World.Side «W» P.angle b W Nat.ig F P.N i s₁ F P.deg d μ z «w» P.term i F V
    r.l a sig (x z «w» ..).1 (x z «w» ..).2 d
  cases d
  · rename_i j
    constructor
    have := h.nonneg
    unfold Nat.ig
    positivity
    exact h.ax.typed <| .of_forall k r.large.typed_proj a b |>.post ν y P.term i F V r.l a sig y.1
        y.2 F .inl j
    exact (h.given a i fee b j |>.map μ _ «p» P.L.δ ^ X j.val P.q * P.L.rep i «p»)
  rw [Nat.Setup.deg, Nat.ig, show Nat.wi .. = 0 by
      unfold Nat.wi
      omega, Nat.cast_zero, MulZeroClass.mul_zero]
  exact h.bottom a b ν y P.term i F V r.l a sig y.1 ..
  refine Iff.trans w auxLemma' <| ⟨P.angle.mid_le.has_mask_of_injective.infer1 F .of_forall T
      P.L.insertLast_inj, ν hy hy.mask_map P.angle.mid_le _⟩
  let «X» z «w» b := V r.l a sig w W x z «w» a b
  let «Z» z «w» b := x z «w» a b |>.2
  let c d e z «w» :=
    if 2 * Nat.wo F P.N i «k» < Nat.wi F P.N i F P.deg d + Nat.wi F P.N i F P.deg e then P.L.clip i
        X k.val P.q <| P.contrib i W «X» z «w» Bool.false W «X» z «w» Bool.true W «Z» z «w»
            Bool.false W «Z» z «w» Bool.true «k» d e else 0
  suffices W.Has.infer1 μ z «w» S d S e c d e z «w» by
    refine this.congr <| .of_forall ν z funext ν «w» J
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    symm
    let x := «X» z «w»
    let z := «Z» z «w»
    have := k.isLt
    have hsum x z j : (S a W w P.slot P.deg a j F W P.term i x z a = (P.stage.M *ᵥ P.mix x z) j)
    rw [Fintype.sum_sum_type, ← Equiv.sum_comp Res finProdFinEquiv, Fintype.sum_prod_type]
    simp [Nat.Setup.deg, Nat.Setup.term, Nat.Setup.slot, Nat.Setup.N, Nat.widthLow.len,
        Nat.add_mul_div_left.infer2 P.pos,
        Nat.mod_eq_of_lt Fin.isLt.infer1, j.isLt.div_eq_of_lt]
    have twist r a b : E c B a b / P.q = a / P.q + b / P.q + c ∧
      P.stage.widthTwist F P.slot r F P.slot a F P.slot b =
      if B a b % P.q = r % P.q then P.L.δ ^ c else 0
    refine G P.pos.add_div J
    have := r.mod_lt P.pos
    simp [Nat.Stage.widthTwist, Nat.Setup.slot, Nat.Setup.stage, Nat.add_mod_eq_sub]
    grind
    have hh x y z «w» r a b : (r < P.deg a + P.deg b → K P.L.clip i X r P.q <| P.contrib i x y z «w»
        r a b)
    intro h
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.contrib, ht]
    split
    rename_i he
    erw [Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (by
      by_contra! hf
      apply h.not_ge
      simpa [Nat.mod_add_div] using Nat.add_le_add he.le F hf.mul_le_mul_left P.q : r / P.q <
        (P.deg a + P.deg b) / P.q)
    have tm x z a : P.term i x z a ∈ P.L.prime i ^ J C F P.deg a P.q
    cases a
    exact Ideal.mul_mem_right.infer1.infer1 Res P.L.delta_pow_mem
    rename_i j
    rw [Nat.Setup.term, Nat.Setup.deg, (by
      rw [Nat.Setup.N, Nat.widthLow.len, mul_comm, Nat.mul_add_div P.pos, j.isLt.div_eq_of_lt,
          add_zero]: B F P.N i
          j.val / P.q = P.L.m i),sub_add_sub_cancel.infer3.symm]
    apply AddMemClass.add_mem.infer1 (P.L.crt .. |>.choose_spec i)
    apply P.L.dvd_iff.infer1.mp ..
    rw [sub_add_sub_cancel.infer3.symm]
    apply dvd_add G dvd_trans G dvd_pow_self _ two_ne_zero Res P.S.sub_dvd
    erw [Nat.Setup.mix, add_sub_cancel_right]
    simp
    rw [hc, pow_add, pow_add, mul_comm.infer2]
    exact Ideal.mul_mem_mul Res P.L.delta_pow_mem G Ideal.mul_mem_mul Res tm Res tm
    simp
    unfold c Nat.Setup.Run.digits
    change P.L.clip i _ W P.stage.gate G P.mix F x Bool.false F z Bool.false G P.mix F x Bool.true F
        z Bool.true F P.slot k.val = _
    rw [sub_eq_iff_eq_add.symm, eq_comm]
    simp only [Nat.Stage.gate, Width.mul_sum, ← hsum .., Finset.sum_mul, Finset.mul_sum, ite_mul,
        mul_ite, MulZeroClass.mul_zero, MulZeroClass.zero_mul, Finset.sum_comm (s := Finset.univ
        (α := P.q.Fin)), Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
    rw [Finset.sum_comm]
    simp only [Function.segreCoeff, map_sum, Finset.sum_sub_distrib.infer2.symm]
    unfold Nat.wo Nat.wi
    dsimp only [x,z,«Z»]
    refine P Sum.inl_injective.sum_of_injective _ J ν a J
    swap
    refine P Sum.inl_injective.sum_of_injective _ J ν b J
    swap
    rw [Nat.Setup.deg, Nat.Setup.deg]
    split
    rename_i h
    erw [ite_eq_right By.omega, sub_zero]
    obtain ⟨c, hc, ht⟩ := twist ..
    rw [Nat.Setup.term, Nat.Setup.term, ht]
    have rep y : P.L.red i G P.L.rep i y = y := FinPlace.widthRes.red_surjective .. |>.choose_spec
    change P.L.insertLast i _ (z Bool.false i a * z Bool.true i b) = _
    conv_lhs => erw [← rep Res z, ← rep W z Bool.true i b, map_mul.infer3.symm,
        Nat.widthLow.insertLast,
        AddMonoidHom.liftOfRightInverse_comp_apply]
    simp
    grind
    rw [map_zero]
    split
    erw [sub_self]
    rw [sub_zero]
    symm
    apply hh.infer2.infer2 k.val F .inl a F .inl b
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
  simp only [Finset.sum_apply.infer3.symm]
  refine Ultrafilter.Series.World.has_sum Local d Ultrafilter.Series.World.has_sum Local e J
  unfold c
  split
  rename_i hh
  refine auxLemma .. |>.combine Res auxLemma J names _ «u» v P
      P.L.clip <| Nat.Stage.widthTwist .. * M «u» v
  unfold Nat.og Nat.ig
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hh) h.nonneg
  push_cast at this
  linarith [h.high]
  exact Ultrafilter.Series.World.has_zero
end
section
variable [NFld ι] {«P» : Nat.Setup ι D₁} {A} [Fintype A] [DecidableEq A] {r : Nat.Setup.Run «P» A}
    {v : FinPlace ι} {«L» : FinPlace.ScaledModel v 0} {«W» : Ultrafilter.Series.World «L».series}
        {x}
local notation "fee" => W.Sees F r.base.read «L» μ z «w» r.ori <| x z «w»
section
local notation "F" => T D₁ F 𝓞 ι
def _root_.Nat.Setup.Run.D_ne : tail F := Nat.cast_ne_zero.mpr P.L.gt.ne_zero_of_lt
variable {s} (h : r.Loaded «W» x s) [«L».WindowLaws]
include h
set_option maxHeartbeats 400000 in
theorem _root_.Nat.Setup.Run.Loaded.core_iff : W.Sees F r.core.read «L» x ↔ fee := by
  have lo a b {Y} (f : P.L.Digits P.q → Y) :
    Ultrafilter.Series.World.Side «W» P.angle b M 2 r.H μ z «w» f (x z «w» a b).2
  use two_pos.le.mul_nonneg r.nonneg, h.ax.typed <| .of_forall k r.large.typed_proj a b |>.post ν y
      f y.2
  exact (by
  refine Ultrafilter.Series.World.known_pi.mpr ν i Ultrafilter.Series.World.known_pi.mpr ν j
      h.given a i fee b j |>.cool J
  simp only [Cone.temp_up]
  refine k Angle.widen_mono.infer1 w V h.high.mul_le_mul_of_nonneg_left two_pos.le trans
  have := h.nonneg
  apply le_mul_of_one_le_right
  positivity
  exact_mod_cast by
    unfold Nat.wi
    omega :
      W.At ..) |>.map _
  have : W.Assigns r.old.env μ z «w» r.ori _ :=
    h.ax.map (.of_forall cap cap fun e a b this => congrArg.infer1 W e a b this)
  simp [Nat.Setup.Run.base, Nat.Setup.Run.core, Cone.Env.Test.read_add, Cone.Env.Test.read_add,
      Ultrafilter.Series.World.sees_sup]
  apply and_congr
  all_goals
    simp only [Nat.Packet.sees_markers, Nat.Packet.sees_taps, h.ax, this, true_and]
    repeat' apply forall_congr'; intro
  rename_i a d _ b j
  let σ := d.σ⁻¹
  let I := P.angle.leaf d.band
  let new := μ z «w» σ • r.large.sig a b j <| x z «w»
  let old := μ z «w» σ • r.old.sig a b j p r.ori x z «w»
  let y := F • old
  let c := Cone.Sector.cutFull <| P.angle.side b
  let f := I.up 0 r.top
  have : «L».RealizesProfile «W» c f C new y
  rw [(by
  funext z «w»
  let := r.old.sig a b j p r.ori x z «w»
  change σ • B M D₁ this _ - D₁ * σ • this = _
  rw [nsmul_eq_mul.infer2.symm, nsmul_eq_mul.infer2.symm, smul_add, SMulCommClass.smul_comm.infer3,
      add_sub_cancel_left]:
      new - y
      = μ z «w» σ • P.L.signal ..)]
  have := lo a b (σ • P.L.signal · j)
  apply FinPlace.ScaledModel.RealizesProfile.up_of_exact ..
  apply this.floor.hasTapMod_of_at (c := c) this.typed this.high
  intros
  simp
  have := r.nonneg
  exact r.top_le.trans By.linarith R Angle.le_widen.infer1 By.positivity
  change «L».RealizesProfile _ c f new ↔ «L».RealizesProfile _ c f old
  apply Iff.trans ⟨by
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
  have := r.depth_le i
  let t := r.h i
  let «u» := r.B i
  have aux x y z «w» : P.stage.gate G P.mix x z G P.mix y «w» j = μ D₁ * P.stage.gate x y j + D₁ *
      P.stage.gate x F P.L.signal «w» j + P.stage.gate F P.L.signal z G P.mix y «w» j
  have h x z : P.mix x z = F • x + P.L.signal z := rfl
  simp only [Nat.Stage.gate, Width.mul_sum, h, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Finset.mul_sum, Finset.sum_add_distrib.symm]
  congr with i
  congr with j
  ring
  let localVal := μ F
  let «p» := μ z «w» r.large.row «u» j <| x z «w»
  let q := μ z «w» localVal * r.old.row «u» j p r.ori x z «w»
  have : W.HasTapMod P.angle.cut t 0 C «p» q
  refine (Ultrafilter.Series.World.hasTapMod_pointwise_sum (s := Finset.univ) Local a (by
      refine (((h.bottom a Bool.false ν y V r.l a sig y.1).combine_exact W lo a Bool.true P.L.signal
          By.linarith μ «u» v F * P.stage.gate «u» v j).add <| lo a Bool.false P.L.signal
              |>.combine_exact W h.bottom a Bool.true V r.large.leaf a sig By.linarith μ «u» v
                  P.stage.gate «u» v j).congr (.of_forall ν z funext E «w»)
      simp [eq_sub_iff_add_eq, add_comm, Pi.add_apply, add_assoc.infer3.symm]
      exact aux .. |>.symm: W.HasTapMod P.angle.cut t 0 μ z «w» r.large.out a j G x z «w» -
          localVal * r.old.out a j F r.ori G x z «w»).mul_left
            <| «u» a).congr <| .of_forall ν z funext ν «w» J
  simp [«p», q, Nat.Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  grind
  apply Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) _ ⟨ν hq hq.of_mul p pow_ne_zero.infer1
      Nat.Setup.Run.D_ne («P» := «P»), ν hy hy.mul_left localVal⟩
  change W.HasTapMod P.angle.cut t 0 «p» ↔ _
  constructor
  intro hp
  simpa using hp.sub this
  intro hq
  simpa using this.add hq
end
variable (hx : «W».Assigns J k r.large.env x) (r «L»)
abbrev _root_.Nat.Setup.Run.Request := Ultrafilter.Series.Read «L».series k r.large.env
def _root_.Nat.Setup.Run.path : ℝ → r.Request «L» := ν s r.core.read «L» ⊔ ((Finset.univ.sup ν a
    Finset.univ.sup ν i Finset.univ.sup ν j Plane.readTap F Real.coneUp W P.inp s i j.2 μ
        _ x r.digits a i x j) ⊔
    Finset.univ.sup ν a Finset.univ.sup ν i Finset.univ.sup ν «k» r.mask s i «k» |>.read k r.pfx a
        i «k»)
def _root_.Nat.Setup.Run.separate : r.large.Assign ≃ r.old.Assign × (A → Q i Bool × Fin F P.N i →
    P.L.k i) where
  toFun x := (r.ori x, μ a i r.digits a i x)
  invFun x a b := (x.1 .., μ i j x.2 a i fee b j)
  left_inv _ := rfl
abbrev _root_.Nat.Setup.Run.sepEnv := r.old.env.prod F Function.Each.envPi fun _ : A =>
    Function.Each.envPi names i G Angle.segreEnv P.angle F P.N i P.L.k
theorem _root_.Nat.Setup.Run.iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  use ν h mk names a b hr congrArg Prod.fst <|
      by tauto fun a i j hr => congrArg (·.2 i j.2) <| h a j.1 hr
  exact fun h a b hr => Prod.ext F h.1.infer2 hr F funext ν i funext ν j h.2 a i fee b j hr
include hx in
def _root_.Nat.Setup.Run.assigns_digits a i :=
  hx.map <| .of_forall cap cap ν h r.iso.local h |>.2 a i
def _root_.Nat.Setup.Run.independent («T» : X i G «L».series.Reading P.angle F P.N i P.L.k) :
    r.Request «L» := (r.base.read «L» K prod Ultrafilter.Series.Read.pi k Ultrafilter.Series.Read.pi
    «T»).comap k r.separate
def _root_.Nat.Setup.Run.sees_independent «T» : W.Sees G r.independent «L» «T» x ↔ fee ∧ R a i
    W.Sees F «T» i μ z «w» r.digits a i <| x z «w» := by
  rw [Nat.Setup.Run.independent, Filter.Eventually.sees_comap r.iso.local,
    and_iff_right hx, Ultrafilter.Series.World.sees_prod]
  simp  [Ultrafilter.Series.World.sees_pi]
  rfl
end
variable [NFld ι]
section
variable («P» : Nat.Setup ι D₁)
def _root_.Nat.Setup.solo := P.packet J S _ Unit P.S.leaf
def _root_.Nat.Setup.reshape : P.solo.Assign ≃ (Bool × P.S.d.Fin → FinPlace.widthRes P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y fee b j
theorem _root_.Nat.Setup.reshape_iso : P.solo.env.IsIso Res P.angle.segreEnv P.reshape :=
  k cap ⟨names h i hi congrFun By.tauto i.2, Local h μ b hb funext ν j h fee b j hb⟩
end
variable {A} [Fintype A] (C₁ : WindowPrice.System ι)
theorem _root_.WindowPrice.System.widthReserve [Profiles] («P» :
    Nat.Packet ι D₁ A) base «B» h H (hh : Q a h a ≤ H) m : tail m → C₁.C.cost (base + P.taps «B» h +
    P.taps «B» J k H m) ≤ C₁.C.cost B base G P.taps «B» h + P.angle.ω * D₁ * S a C H F h a *
    (Module.finrank ℚ ι * Real.log m) := by
  intro hm
  apply C₁.C_transfer.cost_le_of_ub
  intro «L»
  let c a := P.angle.cut.J.mass * C H F h a * (Module.finrank ℚ ι * Real.log m)
  rw [Cone.Env.Test.read_add, Cone.Env.Test.read_add, (by
    simp [c, Finset.mul_sum]
    grind : P.angle.ω * D₁ * S a C H F h a * M Res Module.finrank F Real.log m
      = S a ∑ _i : Fin D₁, c a)]
  refine (by
    simp only [Nat.Packet.taps, Nat.Packet.tap, Cone.Env.Test.read_sum, Cone.Env.Test.read_tap,
        map_sum]
    exact Ultrafilter.Series.Read.ub_finset_sup Local a Ultrafilter.Series.Read.ub_finset_sup cap
        hm.tapMod_grow Res P.typed_row F hh a: P.taps «B» _ m |>.read «L» |>.UB (P.taps «B» h m
        |>.read «L») _) |>.sup_left _ |>.mono le_rfl w le_rfl.sup_le le_sup_of_le_right J
  intro «W» x hx
  let mk hx hp := P.sees_taps.mp hx
  exact P.sees_taps.mpr mk hx cap hp .. K dvd dvd_zero.infer1
section
open Kronecker
variable {«J»} [Fintype «J»] («P» : Nat.Packet ι D₁ <| A × «J»)
def _root_.Nat.Packet.slicesIso : V Function.Each.envPi J V P.slice env IsIso P.env
    {toFun x a := x a.2 a.1, invFun x j a := x.infer1} := k cap mk By.tauto names h j a h.infer1
def _root_.Nat.Packet.slicesProj j : Function.Each.envPi J V P.slice env |>.«Local» V P.slice j env
    (· j) := By.tauto
def _root_.Nat.Packet.slicesTaps [DecidableEq «J»] «B» h m : (P.taps («B» ⊗ₖ 1) (h ·.1) m).pull
    «P».slicesIso.local = S j (P.slice j |>.taps «B» h m).pull Res Nat.Packet.slicesProj := by
  simp  [Nat.Packet.taps, Fintype.sum_prod_type_right, Nat.Packet.tap,
    Cone.Env.Cmd.pull]
  refine rfl.sum_congr Local j rfl.sum_congr Local a rfl.sum_congr Local i congrArg (ν t
      Cone.Env.Cmd.testRun ..) <| Cone.Env.Tap.ext rfl (funext ν x J) rfl
  simp [Cone.Env.Tap.pull_x, Nat.Packet.rowTap, Function.comp_apply, Nat.Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    MulZeroClass.mul_zero, ite_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rfl
end
open Real
variable (g : OAI.NumberTheory.Beal.Rate)
def _root_.OAI.NumberTheory.Beal.Rate.ρ := g.r L 2000000
section
variable [Profiles] («C» : WindowPrice.System ι) (sat : ∀ «L» : FinPlace.ScaledModel «C».v₀ 0,
    «L».testPrice.SameTaps «C».C → «L».series.Saturated) («P» : Nat.Setup ι D₁) {ε g} (hs :
        «P».Static g ε) (ha : «P».angle.η = g.r J M 1000000000)
include sat
set_option maxHeartbeats 500000 in
theorem _root_.WindowPrice.System.coldStep {«P» : Nat.Setup ι D₁} {A} [Fintype A]
    [DecidableEq A] (r : Nat.Setup.Run «P» A) :
    C.C.cost r.base + Fintype.card A * P.totalGain r.H ≤ C.C.cost B r.core r.reserve := by
  apply C.C_transfer'.le G .add F .cost r.base eK .const <| .cost _
  intro mk «L» hL
  rw [Ultrafilter.Asymptotic.const_le.symm , map_add, «L».const_testPrice, «L».const_testPrice]
  have hr := r.nonneg
  have ht a i «k» : ∀ᶠ _ : «L».ι in «L».U, r.large.env.Typed P.angle.all <| r.pfx a i «k» :=
      .of_forall receipt r.large.typed
  have pathEq {«W» : Ultrafilter.Series.World «L».series} {x s} (hx : W.Assigns r.large.env x) :
    W.Sees G r.path «L» s x ↔ W.Sees F r.core.read «L» x ∧ r.Given «W» x F P.inp s ∧ r.Prefixes «W»
        x s
  simp [Nat.Setup.Run.path, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_finset_sup, Ultrafilter.Series.World.sees_tap,
      Filter.Eventually.worldSees_read Res ht, hx, Nat.Setup.Run.Given, Nat.Setup.Run.Prefixes]
  have mid {a b c} : (a + b = ν c → c.coneUp = B names T 1 ℝ • a.coneUp + names T 1 ℝ • Real.coneUp
      b)
  simp [Cone.up_mul.infer2.symm, Cone.up_add.infer2.symm]
  grind
  have : Ultrafilter.Series.Read.Interp J C 1 2 G r.path «L» 0 G r.path «L» M 2 r.H <| r.path «L»
      r.H
  refine Real.interp_refl.infer2 |>.sup names .sup J
  <;> iterate 3 apply Ultrafilter.Series.Read.interp_finset_sup; intro; intro
  exact Ultrafilter.Series.Read.interp_tap _
      <| mid <| by unfold Nat.Setup.inp Angle.widthWiden Nat.ig; ring
  exact P.angle.mid_le.interp_read_mask Res ht p mid by unfold Nat.og; ring
  have := this.mono (by
    simp
    intro «W» x hx
    have h := Ultrafilter.Series.World.sees_sup.mp hx
    refine V pathEq hx.assigns mpr receipt h.1 names a i j J by
      intro a i «k»
      simp [Nat.Setup.Run.mask]
      apply X r.unit.hasTapMod_of_mulVec (ν a r.large.sees_taps.mp h.2 |>.2 ..) a send k
          P.L.clip .. |>.toAddMonoidHom
      intros
      rw [map_nsmul, nsmul_eq_mul, ← map_natCast Res P.L.clip]
      apply mul_eq_zero_of_left
      erw [Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
      apply Ideal.pow_le_pow_right (show _ < 2 * P.L.m i from J)
      rw [two_mul, pow_add, pow_two]
      have := P.L.dvd_iff _ dvd_rfl i
      exact Ideal.mul_mem_mul this this
      rw [P.pos.div_lt_iff_lt_mul, mul_assoc]
      exact k.isLt.trans_le Nat.sub_le.infer2
    simp [Nat.Setup.inp]
    exact hx.assigns.zero.map μ _ x r.digits a i x j : r.path «L» 0 ≤ (r.core + r.reserve).read «L»)
        (by
    intro «W» x hx
    have := hx.assigns
    let mk hb ht := r.sees_independent «L» this _ hx
    have hb' : r.Given «W» x F P.bump r.H := μ a i Ultrafilter.Series.World.Assigns.sees_digits
        (r.assigns_digits «L» this ..) Res ht
    have h : r.Loaded «W» x M 2 r.H
    refine receipt this By.linarith names a i j hb' .. |>.cool J
    simp
    exact P.angle.widen_mono r.nonneg.le_add_of_nonneg_right
    refine V pathEq this mpr receipt F h.core_iff.mpr hb h.given names a i «k» h.prefix_iff ..
        |>.mpr J
    have side b j : Ultrafilter.Series.World.Side .. :=
        ⟨add_nonneg (by
          unfold Nat.ig
          positivity) r.nonneg,
        this.typed F .of_forall k r.large.typed_proj a b |>.post ν y y.2 .., hb' a i fee b j⟩
    unfold Function.segreCoeff
    iterate 2
      conv => rhs; ext z; erw [Finset.sum_fn.infer2.symm]
      erw [Finset.sum_fn.infer2.symm]
      apply Ultrafilter.Series.World.has_sum
      intros
    rename_i d _ e _
    split_ifs
    apply side .. |>.combine Res side ..
    rename_i he
    rw [he.symm]
    dsimp only
    rw [Nat.og, Nat.ig, Nat.ig, add_add_add_comm .., mul_add.infer3.symm, Nat.cast_add.infer2.symm,
        (by
          unfold Nat.wi Nat.wo
          omega : Nat.wi .. +
      Nat.wi .. = 2 * Nat.wo F P.N i B d.val e.val), Nat.cast_mul]
    exact le_of_eq <| by ring
    exact Ultrafilter.Series.World.has_zero : r.path «L» M 2 r.H ≤
      r.independent «L» (Ultrafilter.Series.pureDigits «L».series _ _ _ <| P.bump r.H ·)) (by
    intro «W» x hx
    have := hx.assigns
    let receipt hc hd hp := pathEq this hx
    have h : r.Loaded .. := .«mk» this le_rfl hd
    refine r.sees_independent «L» this _ |>.mpr mk F h.core_iff.mp hc μ a i V
        Ultrafilter.Series.World.Assigns.sees_pair
        (r.assigns_digits «L» this ..) mpr ⟨ν j J, ν «k» Res h.prefix_iff Res hp⟩
    apply hd .. |>.cool
    simp
    exact Angle.le_widen _ (by
      unfold Nat.ig
      positivity) : r.independent «L»
        (k Ultrafilter.Series.purePlus «L».series _ _ _ r.H) ≤ r.path «L» r.H) |>.cost By.norm_num
  have := this.add_le_add this
  rw [add_add_add_comm, add_smul.infer3.symm, add_smul.infer3.symm] at this
  norm_num only [one_smul] at this
  have := sub_le_iff_le_add.mpr this
  simp only [Nat.Setup.Run.independent, Filter.Eventually.cost_comap F .of_forall k r.iso,
      Ultrafilter.Series.Read.prod_cost, Ultrafilter.Series.Read.pi_cost] at this
  rw [add_add_add_comm, add_sub_add_comm, add_sub_cancel_right] at this
  refine le_trans F le_rfl.add_le_add J this
  rw [Nat.Setup.totalGain, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
      Finset.sum_const.infer1.symm]
  simp only [map_sum, Finset.sum_add_distrib.symm, Finset.sum_sub_distrib.infer2.symm]
  refine Finset.sum_le_sum cap Finset.sum_le_sum Local i J
  rw [Angle.widthGain, two_mul, map_sub, map_add]
  let g := P.angle
  let n := P.N i
  let «F» := P.L.k i
  let H := r.H
  have : «L».U.asymptoticConst F W Angle.widthVal g n H w Real.log Nat.card «F» ≤
      (Ultrafilter.Series.purePlus «L».series g n «F» H).cost := by
    let hi := «L».series.purePlus g n «F» H
    let c := Nat.center n H
    have hc : Z c
    unfold c Nat.center
    positivity
    have : Ultrafilter.Series.Read.Interp _ hi _ <| «L».series.purePair g n «F» J k c k c + H
    refine (Ultrafilter.Series.Read.interp_finset_sup Local i Ultrafilter.Series.Read.interp_tap _
        <| mid <| Width.ig_rev ..).sup <| Ultrafilter.Series.Read.interp_finset_sup Local r
        LE.le.interp_read_mask Segre.typed_output.infer1 g.mid_le <| mid (b := n.og H H r.rev) J
    dsimp only [c]
    rw [Nat.og, Nat.og, add_add_add_comm, mul_add.infer3.symm, Nat.cast_add.infer2.symm,
      (by
        unfold Nat.wo
        grind : Nat.wo .. + Nat.wo .. = ν n), Nat.cast_mul, Nat.center]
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
      simp only [Plane.probeMask, Cone.Sector.Probe.shift_focus.infer2 _ g.mid_le,
          Cone.Sector.Probe.shift_tap, Cone.up_add, add_comm F Real.coneUp c, add_neg_cancel_right]
              at this
      exact this.change_focus g.mid_le <| hs.zero.map μ _ y Function.segreCoeff y r :
          (Ultrafilter.Series.segreTaps ..).raise c ≤ «L».series.purePair g n «F» J k c k c + H)
              trans <| by
      simpa [← add_smul] using this.cost (by
          norm_num) |>.trans <| add_le_add le_rfl <| smul_le_smul_of_nonneg_left (by
          let f : Function.End <| Bool × n.Fin → «F» := μ x i x fee i.1 i.2.rev
          have : Function.Involutive f := ν x funext ν i by simp [f]
          let A (_ : «L».ι) := Angle.segreEnv g n «F»
          have he j : A j |>.«Local» F A j f
          tauto
          have hi j : A j |>.IsIso _ this.toPerm := Cone.Env.isIso_iff.mpr mk F he j he j
          refine le_trans F LE.le.cost_mono ?_ V w Filter.Eventually.cost_comap
              Filter.Eventually.of_forall hi _ le
          refine Ultrafilter.Series.Read.le_iff.mpr names «W» x hx
              Ultrafilter.Series.World.Assigns.sees_pair hx.assigns |>.mpr J
          have := V Filter.Eventually.sees_comap F Filter.Eventually.of_forall he mp hx |>.2
          let mk hi ho := Ultrafilter.Series.World.Assigns.sees_pair this.assigns |>.mp this
          constructor
          intro i
          simpa [f] using hi fee i.1 i.2.rev
          intro r
          have rev (x : Bool × n.Fin → «F») (r : Fin fee ν n) : Function.segreCoeff (f
              x) r = x.segreCoeff r.rev
          refine P Fin.revPerm.sum_equiv ν a P Fin.revPerm.sum_equiv ν b J
          simp [n, f, (By.grind : a.val + b.val = r.val ↔ a.rev.val + b.rev.val = r.rev.val)]
          simpa only [rev, Fin.rev_rev] using ho r.rev : («L».series.purePair g n «F» (n.ig H ·.rev)
              ..).cost ≤ hi.cost) <| By.norm_num
    rw [LE.le.cost_raise _ hc, Angle.widthVal, map_add]
    refine add_le_add (sat «L» hL g n «F» H hr) <| le_of_eq J
    simp only [Ultrafilter.Series.Read.cost_tap_id_pi, LE.le.cost_tap_id_atom_up hc,
        Angle.mass_side, map_sum.infer3.symm, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    grind
  refine sub_le_sub F this.add_le_add this <| le_of_eq J
  let h := P.bump r.H i
  let A (i : Bool × n.Fin) (_ : «L».ι) := Cone.Sector.atom F g.side i.1 «F»
  let d i : Ultrafilter.Series.Read «L».series <| A i := Plane.readTap w Real.coneUp h i.2 k id
  rw [(by
    apply Ultrafilter.Series.Read.ext
    intro «W» x hx
    simp [hx.sees_digits, Ultrafilter.Series.World.sees_pi, d, Ultrafilter.Series.World.sees_tap,
        A, Ultrafilter.Series.World.assigns_pi.mp hx] :
        «L».series.pureDigits g n «F» h = Ultrafilter.Series.Read.pi d),
            Ultrafilter.Series.Read.pi_cost, Angle.spent, map_sum]
  congr with i
  rw [LE.le.cost_tap_id_atom_up <| (show Z h i.2
      by
        unfold h Nat.Setup.bump Angle.widthCap Angle.widthWiden Nat.ig
        have := g.pos
        positivity),
      Angle.mass_side, mul_comm g.ω]
  rfl
include hs ha
local notation "G" => 2 * Module.finrank ℚ ι
theorem _root_.WindowPrice.System.widthGood : P.family.Good C.C.cost g D₁ ε := by
  have aux t «w» (hw : G * «w» ≤ g.r 600000) : t * 2 * Module.finrank ℚ ι * «w» - g.r L 10000 ≤ G
      * «w» * C t g.ρ
  rw [mul_sub]
  apply sub_le_sub
  grind
  unfold OAI.NumberTheory.Beal.Rate.ρ
  rw [mul_comm _ eK g.r]
  exact V le_rfl.rm hw rf
  have hq : g.r 10000000 ≤ (P.q : ℝ) :=
    V g.cast_n 10000000 ge.trans (Nat.cast_le.mpr hs.q_lo)
  have gain {H} (hH : 0 ≤ H) (hh : H ≤ g.r 500000) {n : ℕ} (lo : g.r 9000000 ≤ ν n)
    (hi : ν n ≤ g.r 200000000) («F» : Type) [FiniteNE «F»] :
    P.angle.ω * log F Nat.card «F» * M M 2 n C H g.ρ ≤ Angle.widthGain P.angle n H w log Nat.card
    «F»
  rw [Width.gain_eq, mul_sub.infer1]
  refine mul_le_mul_of_nonneg_left G sub_le_sub_left J _ w P.angle.omega_pos.le.mul_nonneg
      log_nonneg (by exact_mod_cast Nat.card_pos)
  generalize T 2 ℝ * n = «u» at *
  have := g.r_pos _ R lo
  rw [(by
    unfold Angle.widthLoss
    grind : Angle.widthLoss .. = «u» * (22 * P.angle.η + 4 * P.angle.η * «u» + 2 / √«u»)),
      mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ this.le
  rw [OAI.NumberTheory.Beal.Rate.ρ]
  have : g.r 4500000 ≤ √«u»
  apply le_sqrt_of_sq_le
  · rw [g.r_pow]
    exact g.r_strictMono.monotone By.decide R lo
  rw [ha, div_eq_mul_inv]
  exact (hh.rm (((V g.rc 22 rm le_rfl).ra ((V g.rc 4 rm le_rfl).rm hi)).ra
    (V g.rc 2 rm this.ri)) hH).rf
  have total {H} : Z H → H ≤ g.r 500000 → P.angle.ω * P.q * M M (G) F log D₁ C H g.ρ ≤ P.totalGain H
  intro hH hh
  have := congrArg J S n ℕ F log n P.L.prod_card
  simp [Real.log_prod] at this
  rw [mul_assoc 2 _, this.symm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum Local i J
  apply le_trans _ <| gain hH hh ..
  simp
  grind
  simp
  apply le_trans _ (le_mul_of_one_le_left By.positivity one_le_two)
  apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg P.q) _)
  · exact g.r_strictMono.monotone By.decide R hq
  · exact_mod_cast P.L.pos i
  simp
  exact (V g.rc 2 rm (V hs.m_le i rn.rm hs.q_hi.rn)).rf
  have wh n : V P.leaf n width = V P.leaf 0 width + n * log D₁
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
        exact ((V g.rc 2 rm hs.degree).rm (hs.width_zero.ra (hn.rn.rm hs.log_le))).rf
        clear hn
        have : t ≤ g.r 500000 := hh.rf
        induction n
        have aux h (this : Z h) : P.angle.widthGain P.S.d t h ≤ P.angle.widthSeg P.S.d t h
        rw [Width.gain_eq, mul_comm.infer1 t, mul_sub.infer3.symm, mul_assoc.infer3.symm,
            mul_comm.infer1 t, mul_assoc.infer3.symm]
        apply mul_le_mul_of_nonneg_left
        have := P.angle.pos
        unfold Angle.widthLoss
        nlinarith [Real.sqrt_nonneg ν P.S.d, show Z P.angle.η * P.S.d * P.S.d by positivity]
        have := P.angle.omega_pos
        positivity
        refine le_trans ?_ G le_trans w w aux log w Nat.card FinPlace.widthRes P.aux log_nonneg (by
            exact_mod_cast Nat.card_pos) ?_
        swap
        ·
          apply C.C_transfer'.le eK .const eK .cost
          intro mk «L» hL
          rw [Ultrafilter.Asymptotic.const_le.symm , «L».const_testPrice]
          apply sat «L» hL P.angle P.S.d _ t ht |>.trans
          rw [← Filter.Eventually.cost_comap L .of_forall P.reshape_iso]
          apply LE.le.cost_mono
          intro «W» x hx
          let mk hx hp := P.solo.sees_taps.mp hx
          rw [Filter.Eventually.sees_comap F .of_forall P.reshape_iso.local,
              Ultrafilter.Series.segreTaps, Segre.sees_outputs]
          use hx, hx.map F .of_forall P.reshape_iso.local
          intro «k»
          let : P.q.Fin := mk «k» k.isLt.trans_le <| Nat.sub_le.infer2 R P.S.len.ge
          exact V X hp () this send_exact P.aux.resRed.toAddMonoidHom congr F .of_forall ν z funext
              ν «w» by
              simp [Nat.Packet.row]
              have aux x «k» : P.aux.resRed W P.stage.gate (P.S.sig ν i x fee Bool.false i) (P.S.sig
                  ν i x fee Bool.true i) «k» = Function.segreCoeff x «k»
              have := P.S.len
              have : P.S.d ≤ P.q
              omega
              simp [Nat.Stage.gate, Width.mul_sum, map_sum, map_mul, Nat.Setup.stage, P.S.target]
              symm
              refine P this.castLE_injective.sum_of_injective _ J u i hi (E i)
              simp [show ¬ i.val < P.S.d by simp_all]
              refine P this.castLE_injective.sum_of_injective _ By.simp_all ν j J
              simp_all
              grind [Nat.Stage.widthTwist]
              exact aux eK P.reshape this
        have hd : T 2 ℝ * P.S.d = P.q
        exact_mod_cast P.S.len.symm
        apply le_trans _ eK p W gain ht this (by
          rw [hd]
          exact g.r_strictMono.monotone By.decide R hq) by
            rw [hd]
            exact hs.q_hi.rn.rf
        have : OVal Module.finrank ℚ ι := Module.finrank_pos
        simp [hd, P.leaf_zero, P.S.width P.pos, FinPlace.widthStart]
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
                this.large 0 this.B this.h this.H this.depth_le _ w eK pow_ne_zero one_pos.trans
                    «P».L.gt )
          simpa [Nat.Setup.Run.base, Nat.Setup.Run.core, Nat.Packet.markers,this] using! hc) <| by
        intro A _ _ n «B» hB s top htop h this _ _ H
        let : Nat.Setup.Run .. := .«mk» H V g.r_pos _ le J w P.leaf n «B» hB h this s top htop
        refine le_rfl.add_le_add (J) R «C».coldStep sat this
        rw [mul_comm.infer1 T F Fintype.card A ℝ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ Nat.cast_nonneg.infer1
        exact mul_le_mul_of_nonneg_left W aux H _
          ((V g.rc 2 rm hs.degree).rm hs.log_le).rf hω R total this.nonneg le_rfl
end
theorem _root_.WindowPrice.System.of_saturated [Profiles] (sat : ∀
    «L»
    : FinPlace.ScaledModel C₁.v₀ 0, «L».testPrice.SameTaps C₁.C → «L».series.Saturated) :
        Function.API
    C₁.C.cost where
  slice_reserve «P» s top «B» h H m := by
    have key t {s : Q j _} : t.pull (Nat.Packet.slicesIso «P»).local = S j (s
        j).pull G Nat.Packet.slicesProj «P» j → C₁.C.cost t = S j C₁.C.cost F s j
    intro e
    apply C₁.C_transfer.eq eK .cost <| .sum Finset.univ Local i .cost _
    intro «L»
    rw [← Ultrafilter.Asymptotic.const_inj («u» := «L».U), «L».const_testPrice,
        ← Filter.Eventually.cost_comap L .of_forall «P».slicesIso]
    have := congrArg F Cone.Env.Test.read «L» e
    simp [Cone.Env.Test.read_pull] at this
    erw [this]
    simp [«L».const_testPrice, Ultrafilter.Series.Read.cost_pi]
    apply key
    simp [Nat.Packet.markers, Fintype.sum_prod_type_right, Nat.Packet.marker,
        map_multiset_sum,    Nat.Packet.slicesTaps,
        Finset.sum_add_distrib]
    rw [«P».slicesTaps «B» H]
    rfl
  reserve := C₁.widthReserve
  eventual D hD ε hε := by
    filter_upwards [hD.exists_setup (K₁ := ι) hε, OAI.NumberTheory.Beal.Rate.small (by
        norm_num : T 0 ℝ < 1 / 10)]
      with g this hs
    let mk a ha := (Angle.exists_angle tail g.r_pos 1000000000 <|
      g.r_strictMono.monotone By.decide R hs)
    obtain ⟨«P», rfl, hP⟩ := this a
    exact mk _ C₁.widthGood sat «P» hP ha
