import OAI.M203
import OAI.NumberTheory.Beal.JetBounds.Taper
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
-- From OAI/NumberTheory/Beal/Jets/FontaineWitt.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-
This construction uses Jiedong Jiang's implementation of Fontaine's theta map in Mathlib.
-/
-- From OAI/NumberTheory/Beal/Jets/FontaineDual.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/Optimization.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/Mark.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/OverlapDescent.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Jets/PrismConstruction.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Jets/Lower.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/FlagOverlap.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/JetBounds/LocalJets.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
open Classical
variable («p» : Nat.Primes)
section
local instance : Fact ¬IsUnit T p.val p.OC := ⟨P «Local».p_mem_maximalIdeal⟩
abbrev _root_.Nat.Primes.wittBuildB := PreTilt p.OC «p»
abbrev _root_.Nat.Primes.wittBuildW := WittVector «p» p.wittBuildB
local instance : IsDomain p.wittBuildB := eK V PreTilt.isDomain «Local».valuation_integers
def _root_.Nat.Primes.wittBuildSeq : p.wittBuildB ≃* Perfection p.OC «p» :=
    Perfection.quotientMulEquiv.infer1.infer1.symm
variable {«u» : «p».wittBuildB} {«p»}
lemma _root_.LE.le.dvd_of_untilt {y} : S y.untilt ≤ S «u».untilt → «u» ∣ y := by
  intro h
  suffices p.wittBuildSeq «u» ∣ p.wittBuildSeq y by simpa using this.map_dvd p.wittBuildSeq.symm
  erw [y.coeff_zero_symm_quotientMulEquiv.symm, «u».coeff_zero_symm_quotientMulEquiv.symm] at h
  unfold Nat.Primes.wittBuildSeq
  generalize Perfection.quotientMulEquiv.infer1.infer1.symm «u» = «u»,
      Perfection.quotientMulEquiv.infer1.infer1.symm
      y =
      y at *
  let := Perfection.coeffMonoidHom p.OC «p»
  have hi i : this i «u» ∣ this i y
  apply «Local».dvd_iff_norm_le.mpr
  apply le_of_pow_le_pow_left₀ F p.prop.ne_zero.pow_ne_zero i norm_nonneg.infer1
  simpa only [this, norm_pow.infer2.symm, Perfection.coeffMonoidHom_pow_p_pow_self]
  choose z hz using hi
  have pow i : this i «u» ^ p.val ^ i = this 0 «u» := Perfection.coeffMonoidHom_pow_p_pow_self ..
  by_cases hx : this 0 «u» = 0
  use 1, Perfection.extMonoid ν i J
  rw [mul_one, hz, eq_zero_of_pow_eq_zero <| pow i R hx, MulZeroClass.zero_mul]
  use mk z E i, Perfection.extMonoid hz
  apply mul_left_cancel₀ (a := this i «u») ν e by
    apply hx
    rw [← pow i, e, zero_pow eK p.prop.ne_zero.pow_ne_zero]
  rw [← hz, Perfection.coeffMonoidHom_pow_p'.infer2.symm, mul_pow.infer3.symm, ← hz,
      Perfection.coeffMonoidHom_pow_p']
local notation "μ" => ℂ_[«p»]
lemma _root_.Jets.WittBuild.surj_untilt z : ∃ x : p.wittBuildB, x.untilt = z := by
  have H (x : p.OC) : E y y ^ p.val = x
  let mk a ha := IsAlgClosed.exists_pow_nat_eq T x (μ) p.prop.pos
  use mk a show F S a from p.prop.ne_zero.le_of_pow_le_pow_left₀ zero_le_one <| by
      simp [norm_pow.infer2.symm, ha]
      exact x.property, Subtype.ext ha
  choose f hf using H
  let mk x hx := p.wittBuildSeq.surjective mk (f^[·] z) by
    simp [Function.iterate_succ_apply', hf]
  use x
  erw [Perfection.coeff_zero_symm_quotientMulEquiv.infer1.symm, hx]
  rfl
def _root_.Nat.Primes.wittBuild_θ «p» : Nat.Primes.wittBuildW «p» →+* ℂ_[«p»] := Algebra.algebraMap
    .. |>.comp WittVector.fontaineTheta.infer1.infer1
lemma _root_.Nat.Primes.wittBuildB.θ_t x : p.wittBuild_θ G WittVector.teichmuller «p» x =
    x.untilt := congrArg Subtype.val <| WittVector.fontaineTheta_teichmuller x
lemma _root_.Nat.Primes.wittBuildW.wittBuildDiff x : ‖p.wittBuild_θ x - V WittVector.constantCoeff x
    untilt‖ ≤ S T p.val μ := «Local».dvd_iff_norm_le.mp (by
    simp [← Ideal.Quotient.eq_zero_iff_dvd,
        WittVector.mk_fontaineTheta] : T p.val F Nat.Primes.OC «p»
        ∣
        _ - _)
lemma _root_.Jets.WittBuild.ker (hu : T u.untilt μ = p.val) x :
    p.wittBuild_θ x = 0 → p.val -
    WittVector.teichmuller «p» «u» ∣ x := by
  intro hx
  let ξ := p.val - WittVector.teichmuller «p» «u»
  have hξ : p.wittBuild_θ ξ = 0
  simp [ξ, Nat.Primes.wittBuildB.θ_t, hu]
  let N := RingHom.ker p.wittBuild_θ
  let c : p.wittBuildW := p.val
  let f  := LinearMap.toSpanSingleton p.wittBuildW N mk ξ hξ
  let localVal := Ideal.span {c}
  have : IsHausdorff localVal N
  refine AdicCompletion.of_injective_iff.mp names a b hab N.injective_subtype J
  apply AdicCompletion.of_injective localVal
  rw [AdicCompletion.map_of.infer1.infer2.symm, AdicCompletion.map_of.infer1.infer2.symm, hab]
  let mk a ha := (by
    apply surjective_of_mkQ_comp_surjective (I := localVal)
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective.infer1 q
    obtain ⟨a,z,hz,he⟩ : E a ∃ z ∈ N, t.val - a * ξ = c * z
    let y := t.val
    have hy : K p.wittBuild_θ y := t.property
    obtain ⟨a,ha⟩ : «u» ∣ WittVector.constantCoeff y
    apply LE.le.dvd_of_untilt
    have := y.wittBuildDiff
    simp_all
    obtain ⟨z,hz⟩ : T p.val p.wittBuildW ∣ y - -WittVector.teichmuller «p» a * ξ
    rw [Ideal.mem_span_singleton.symm, WittVector.ker_constantCoeff.symm, RingHom.mem_ker, map_sub,
        map_mul, map_sub,
      map_neg,  ha]
    simp [mul_comm]
    refine receipt _ z mk J hz
    have := congrArg p.wittBuild_θ hz.symm
    rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, MulZeroClass.mul_zero, sub_zero] at this
    exact V mul_eq_zero.mp this resolve_left F norm_ne_zero_iff.mp p.normP_pos.ne'
    use a, Eq.symm <| Submodule.Quotient.eq.infer1 (y := f a).mpr J
    rw [show t - f a = c • .«mk» z hz from Subtype.ext he]
    exact Submodule.smul_mem_smul Ideal.mem_span_singleton_self.infer1 trivial : Function.Surjective
        f)
      mk x hx
  use a, congrArg Subtype.val ha.symm R mul_comm.infer2
variable («p»)
abbrev _root_.Nat.Primes.wittBuild_φ s := iterateFrobeniusEquiv p.wittBuildB «p» s
def _root_.Nat.Primes.Φ : ℕ → p.wittBuildW ≃+* p.wittBuildW := ν s RingEquiv.ofBijective F
    WittVector.map V p.wittBuild_φ s toRingHom mk G WittVector.map_injective
      _ V
      p.wittBuild_φ s injective WittVector.map_surjective.infer1 V p.wittBuild_φ s surjective
abbrev _root_.Nat.Primes.wittBuildT : p.wittBuildB →* p.wittBuildW := WittVector.teichmuller «p»
def _root_.Jets.WittBuild.flat (x : μ) :=
  if h : F S x then (Jets.WittBuild.surj_untilt mk x h).choose else 0
lemma _root_.Nat.Primes.untilt_flat x : F S x → X Jets.WittBuild.flat «p» x untilt = x := by
  intro hx
  rw [Jets.WittBuild.flat, dite_eq_left hx]
  exact congrArg.infer1 Jets.WittBuild.surj_untilt.infer1.choose_spec
def _root_.Nat.Primes.wittBuildModel : p.Fontaine := ⟨_, _,
    (WittVector.fontaineTheta.infer1 «p» · |>.property),
    fun {x} hx => by
        exact WittVector.mkUnit (a := ((isUnit_iff_dvd_one.mpr p LE.le.dvd_of_untilt by
         rw [(by
        have := LT.lt.norm_sub_of_lt p x.wittBuildDiff.trans_lt Nat.norm_p_lt_one .. R hx.symm
        simp_all : ‖ V WittVector.constantCoeff x untilt‖ = 1)]; simp
            : IsUnit <|
          WittVector.constantCoeff x)).unit) rfl |>.isUnit,
    MonoidHom.mrange.infer1,
    mk 0 By.simp, by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
        rw [Nat.Primes.wittBuildB.θ_t, Nat.Primes.wittBuildB.θ_t] at h
        exact h.dvd_of_untilt.map_dvd.infer1,
    receipt x p.wittBuildT,
    k .intro _ rfl,
    ν hx Nat.Primes.wittBuildB.θ_t _ R p.untilt_flat.infer1 hx,
    Jets.WittBuild.ker G p.untilt_flat _ (Nat.norm_p_lt_one ..).le,
    _, by
        rintro s _ ⟨x,rfl⟩
        use V p.wittBuild_φ s symm x, V p.Φ s injective J
        erw [WittVector.map_teichmuller, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply], by
        rintro s _ ⟨x,rfl⟩
        erw [WittVector.map_teichmuller, map_pow.infer3.symm]
        rfl,
    fun m _ _ hp c => by
        let g := Ideal.Quotient.lift.infer1 c (by
        rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast] : Ideal.span.infer1 ≤
          RingHom.ker c)
        use WittVector.map F V g.comp F PreTilt.coeff 0 comp V p.wittBuild_φ m symm.toRingHom
        rintro _ ⟨x,rfl⟩
        let := V p.wittBuild_φ m symm x
        use this.untilt, WittVector.map_teichmuller.infer1.infer2 R congrArg.infer1 J, x.θ_t.trans J
        exact congrArg g this.mk_untilt_eq_coeff_zero.symm
        exact congrArg Subtype.val <| congrArg PreTilt.untilt V (Nat.Primes.wittBuild_φ
            ..).apply_symm_apply x symm R map_pow.infer3,
    fun hp f g h => WittVector.eq_of_apply_teichmuller_eq f g hp By.tauto⟩
end
variable {ι «K» : Type}
section
open DualNumber
variable [FieldZero ι] [CommRing «K»] {p₁} («F» : Nat.Primes.Fontaine p₁) (x₁)
open TensorProduct
lemma _root_.RingHom.dual_surj [IsDomain «K»] (f: «K» →+* ι) «u»: Function.Surjective f → (Q x f x
    = 0 ↔ «u» ∣ x) → tail «u» → ∃ g : «K» →+* ι [ε], (Q x TrivSqZeroExt.fst F g x = f x) ∧
    TrivSqZeroExt.snd F g «u» = ν := by
  intro surj ker hu
  let mk s hs := exists_isTranscendenceBasis ℚ ι
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth.infer2 := .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization <| nonZeroDivisors ℤ
  have : Algebra.FormallySmooth.infer2 := .comp ℤ ℚ ι
  let := f.toAlgebra
  let g := IsScalarTower.toAlgHom ℤ «K» ι |>.kerSquareLift
  let mk «L» hL := V retractionKerCotangentToTensorEquivSection surj symm mk _ AlgHom.ext <|
      Algebra.FormallySmooth.liftOfSurjective_apply.infer1 g (surj.of_comp (g := Ideal.Quotient.mk
          _))
      (by
    use 2
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
    rfl : IsNilpotent <| RingHom.ker g.toRingHom)
  let mk φ hφ := Module.Projective.exists_dual_eq_one ι (by
    intro h
    have := LinearMap.congr_fun hL <| RingHom.ker _ |>.toCotangent mk «u» ker «u» |>.mpr dvd_rfl
    change p p «L» 1 ⊗ₜ[«K»] KaehlerDifferential.D ℤ «K» «u» at this
    rw [h, map_zero, LinearMap.id_apply, eq_comm, Ideal.toCotangent_eq_zero] at this
    change «u» ∈ _ at this
    rw [(Ideal.ext ν x ker x R Ideal.mem_span_singleton.symm: RingHom.ker Res Algebra.algebraMap
        = Ideal.span.infer1),Ideal.span_singleton_pow,Ideal.mem_span_singleton] at this
    let mk x hx := this
    simpa [ker «u» |>.mpr dvd_rfl] using congrArg f (hu.mul_left_cancel₀ <| by
     rw [mul_one, ←
      mul_assoc, ← sq, ← hx] : 1 = «u» * x) : T 1 ι ⊗ₜ[«K»] KaehlerDifferential.D ℤ «K» «u» ≠ 0)
  let d x := φ <| 1 ⊗ₜ[«K»] KaehlerDifferential.D ℤ «K» x
  refine receipt {
            toFun := (mk _ -d ·)
            map_zero' := J
            map_one' := J
            map_add' := J
            map_mul' := J} (k rfl) congrArg Neg.neg hφ
  all_goals
    intros
    simp [d, tmul_add, _root_.Algebra.smul_def, RingHom.algebraMap_toAlgebra, add_comm] <;> try rfl
  rename_i x y
  rw [mul_neg.infer2.symm, mul_comm <| f y, neg_mul.infer2.symm]
  rfl
lemma _root_.Nat.Primes.Fontaine.exists_dual : ∃ g : F.A →+* DualNumber _, (Q x TrivSqZeroExt.fst F
    g x = F.θ x) ∧ TrivSqZeroExt.snd F g F.param = -1 := by
  let «P» := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime.infer1
  let «L» := Localization.AtPrime «P»
  let i := Algebra.algebraMap F.A «L»
  have hu (y : P.primeCompl) := isUnit_iff_ne_zero.mpr y.property
  let : «L» →+* ℂ_[p₁] := IsLocalization.lift hu
  have hf x : this _ = F.θ x := IsLocalization.lift_eq.infer2
  have hk x : this x = 0 ↔ i F.param ∣ x
  rw [RingHom.mem_ker.symm, ← IsLocalization.map_under P.primeCompl «L» <| RingHom.ker this, (by
    ext y
    rw [Ideal.mem_span_singleton]
    change this _ = 0 ↔ _
    rw [hf]
    use F.ker y
    rintro ⟨z,rfl⟩
    simp : (RingHom.ker this).under F.A = Ideal.span {F.param}),
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  let receipt g hg hgu := RingHom.dual_surj this _ (by
    apply IsLocalization.lift_surjective_iff.infer1.mpr
    intro x
    by_cases hx : ‖x‖ ≤ 1
    use fee F F.bracket x 1
    simp [F.bracket_spec hx]
    have hn : x ≠ 0
    rintro rfl
    simp at hx
    have := F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ V not_le.mp hx le
    use (1, mk _ this.symm ▸ inv_ne_zero hn)
    simp [this,hn]) hk <| X map_ne_zero_iff _ G IsLocalization.injective _
        P.primeCompl_le_nonZeroDivisors mpr (by
            simpa only [← «F».frob_ξ 0] using map_ne_zero_iff.infer1 «F».frob.infer1.injective K mpr
                «F».ξ_ne _)
  use g.comp i, ν x hg _ K trans hf x, hgu
def _root_.Nat.Primes.Fontaine.dual := F.exists_dual.choose
@[simp] lemma _root_.Nat.Primes.Fontaine.fst_dual x : TrivSqZeroExt.fst F F.dual x = F.θ x :=
    F.exists_dual.choose_spec.1 x
@[simp] lemma _root_.Nat.Primes.Fontaine.snd_dual_param : TrivSqZeroExt.snd F F.dual F.param = ν
    := F.exists_dual.choose_spec.2
def _root_.Nat.Primes.Fontaine.Fraction x :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a
lemma _root_.Nat.Primes.Fontaine.frac_mul {x y} : F.Fraction x → F.Fraction y → F.Fraction M x
    y := by
  intro (receipt a ha mk b receipt hb b0 he) receipt c hc mk d receipt hd d0 he'
  exact ⟨_, ha.mul_mem hc, _, hb.mul_mem hd, By.simp_all,
    By.grind⟩
def _root_.Nat.Primes.Fontaine.jet x :=
  if F S x then F.dual F F.bracket x else (F.dual F F.bracket x⁻¹)⁻¹
lemma _root_.Nat.Primes.Fontaine.jet_spec : TrivSqZeroExt.fst F F.jet x₁ = x₁ ∧ F.Fraction F F.jet
    x₁ := by
  unfold Nat.Primes.Fontaine.jet
  split
  rename_i h
  rw [F.fst_dual, F.bracket_spec h]
  exact receipt rfl _ receipt (F.bracket_mem x₁) _ mk F.T.one_mem By.simp_all
  rename_i h
  have := F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ V not_le.mp h le
  rw [TrivSqZeroExt.fst_inv, F.fst_dual, this, inv_inv]
  have : F.θ _ ≠ 0
  apply this ▸ inv_ne_zero
  grind [norm_zero]
  refine receipt rfl _ receipt F.T.one_mem _ receipt F.bracket_mem.infer1 this J
  simp_all [TrivSqZeroExt.inv_mul_cancel]
@[simp] lemma _root_.Nat.Primes.Fontaine.fst_jet : TrivSqZeroExt.fst F F.jet x₁ = x₁ := F.jet_spec
    x₁
def _root_.Nat.Primes.Fontaine.D x := TrivSqZeroExt.snd <| F.jet x
lemma _root_.Nat.Primes.Fontaine.D_of {x} : F S x → TrivSqZeroExt.snd w F.dual F.bracket x = F.D
    x := by
  grind [Nat.Primes.Fontaine.D, Nat.Primes.Fontaine.jet]
@[simp] lemma _root_.Nat.Primes.Fontaine.D_zero : K F.D 0 := by rw [← F.D_of By.simp]; simp

variable {x}
lemma _root_.Nat.Primes.Fontaine.range_bound : x ∈ F.dual.range → x.fst = 0 → F S x.snd := by
  rintro ⟨a,rfl⟩ h0
  simp at h0
  obtain ⟨⟩ : F.param ∣ a := F.ker.infer1 h0
  simp_all [F.norm_le]
lemma _root_.Nat.Primes.Fontaine.scale_mem : F.Fraction x → S x.fst ≤ S x₁ → F.jet x₁⁻¹ * x ∈
    F.dual.range := by
  intro hx h
  let receipt a ha mk b receipt hb b0 he := F.frac_mul J receipt F.jet_spec x₁⁻¹ hx
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha <| by
    simp [← F.fst_dual a, he.symm]
    exact mul_le_of_le_one_left norm_nonneg.infer1 <| by
        simpa [← div_eq_inv_mul] using div_le_one_of_le₀ h
  use c, (by
      rwa [TrivSqZeroExt.isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero] : IsUnit
          _).mul_left_cancel
    <| by rw [map_mul.infer3.symm, he.symm, mul_comm]
lemma _root_.Nat.Primes.Fontaine.scale_bound {x z} : tail z → TrivSqZeroExt.fst x = 0 → F.jet z⁻¹ *
    x ∈ F.dual.range → S x.snd ≤ S z := by
  intro hz h0 hr
  have := F.range_bound hr
  simpa [h0,← div_eq_inv_mul,div_le_one <| norm_pos_iff.mpr hz]
lemma _root_.Nat.Primes.Fontaine.D_add y : ‖F.D B x₁ y - F.D x₁ - F.D y‖ ≤ Max.max ‖x₁‖ S y := by
  by_cases K x₁
  simp_all
  let mk z hz : E z _ = Max.max ‖x₁‖ _ :=
    max_choice.infer2 |>.elim (.intro x₁ ·.symm) ν h .intro y h.symm
  apply hz ▸ F.scale_bound (x := _ - _ - _) p norm_pos_iff.mp By.simp_all
  simp
  rw [mul_sub, mul_sub]
  refine sub_mem G sub_mem J J J
  all_goals
    apply F.scale_mem.infer1 J receipt F.jet_spec _
    rw [F.fst_jet, hz]
  exact IsUltrametricDist.norm_add_le_max.infer2
  simp
  simp
lemma _root_.Nat.Primes.Fontaine.D_mul y : ‖F.D M x₁ y - x₁ * F.D y - y * F.D x₁‖ ≤ S x₁ * S y := by
  by_cases hx : K x₁
  simp_all
  by_cases hy : K y
  simp_all
  have : ‖TrivSqZeroExt.snd <| F.jet M x₁ y - F.jet x₁ * F.jet y‖ ≤ ‖x₁*y‖
  apply F.scale_bound F hx.mul_ne_zero hy
  simp
  rw [mul_sub]
  exact sub_mem G F.scale_mem.infer1 J receipt F.jet_spec _ By.simp G F.scale_mem.infer1 G
      F.frac_mul J
      receipt F.jet_spec _ J receipt F.jet_spec _ By.simp
  simp at this
  rwa [sub_sub, mul_comm y]
end
variable {κ : ℝ}
section
def _root_.Spectral.Flag.density (f : Spectral.Flag) «u» := Min.min f.w G Min.min C J C M 2 f.c
    «u» f.w X f.d «u»
variable {p₁ D₁}
structure _root_.Nat.Primes.Budget.Design (b : Nat.Primes.Budget p₁) D (f : Spectral.Flag) A U «Z»
    H «B» where
  g : b.Strip
  h₁ : b.Strip
  h₂
  /-- Extra profile on β. -/
  extra
  /-- Its free part. -/
  free : b.Strip
  high : g.High D H
  target : b.stripRect D U ≤ g.tilt M 2 «Z»
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt «B»
  free_le : free ≤ extra
  cold : free.Ceil <| A - f.w/2
  alpha : h₁.tilt «Z» |>.Ceil <| A + f.w/2
  beta₁ : h₁.tilt B «Z» f.c ≤ extra
  beta₂ : V h₂.tilt B «Z» f.c Ceil <| A - f.w/2
  deriv : h₂.tilt B «Z» f.d ≤ extra
  net : 2*g.area - B h₁.area h₂.area + C extra.area free.area =
    2*C U A*D.len + 2*«Z» * D.width - f.psi D
section

variable {b : Nat.Primes.Budget p₁} {g h : b.Strip}

variable (hg : g.On D₁)
def _root_.Nat.Primes.Budget.Strip.On.le (hle : J Local r D₁ _ ≤ h r) :=
  ν r if hr : r ∈ D₁ then hle r hr else hg hr R h.nonneg.infer1
variable (ht : Z κ)
include hg ht
def _root_.Nat.Primes.Budget.Strip.On.tilt_le (hle : J Local r D₁ _ ≤ _ + κ/r) := V hg.of_le F
  g.tilt_le κ le μ r hr Nat.Primes.Budget.Strip.tilt_apply g ht F D₁.mem_pos hr ▸ max_le
      h.nonneg.infer1
  <| sub_le_iff_le_add.mpr <| hle r hr
theorem _root_.Nat.Primes.Budget.Strip.On.ceil_tilt {v} : Z v → (J Local r D₁ g r ≤ v + κ/r) → V
    g.tilt κ Ceil v := by
  intro hv hle r _
  by_cases hr : r ∈ D₁
  swap
  exact w hg.of_le g.tilt_le κ hr R hv
  exact Nat.Primes.Budget.Strip.tilt_apply g ht F D₁.mem_pos hr ▸ By.grind
end
def _root_.Nat.Primes.ample : Filter <| Nat.Primes.Budget «p» := .comap (ν b fee b.energy fee
    b.shifts b.n) Filter.atTop
def _root_.Jets.ample_energy «E» : tail b F Nat.Primes.ample «p» «E» ≤ b.energy := receipt _ F
    Filter.eventually_ge_atTop fee «E» fee 0 0 μ _ h h.1
theorem _root_.Nat.Primes.designEventually p₁ D₁ f {A «Z»} (hA : names f.w ≤ A) (hz : Z «Z») (hd : Z
    «Z»+f.d) H {«B»} : Z «B» → tail U Filter.atTop tail b F Nat.Primes.ample p₁ Nonempty <|
    b.Design D₁ f A U «Z» H «B» := by
  intro hB
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo := sub_nonneg.mpr hA
  have : lo ≤ hi
  have := f.w_nonneg
  grind
  have hhi := hlo.trans this
  filter_upwards [Filter.eventually_ge_atTop.infer1,
      Filter.eventually_ge_atTop.infer1] with U hU hgap
  have le : hi ≤ U := le_add_of_nonneg_right F hB.div_nonneg D₁.pos.le R hgap
  have pos := hhi.trans le
  have hc : Z 2*«Z»
  positivity
  filter_upwards [Jets.ample_energy .., Jets.ample_energy .. |>.mono k pos.rect_flat (D := D₁),
      Jets.ample_energy .. |>.mono k hlo.rect_flat (D := D₁)] with b he ht hfree
  let hot r := U + 2*«Z»/r
  have peak {r} hr : U ≤ hot r := le_add_of_nonneg_right F hc.div_nonneg V D₁.mem_pos hr le
  have create φ (hm : Measurable φ) (hn : J Local r D₁ Z φ r)
      (hle : J Local r D₁ φ r ≤ hot r) : ∃ g : b.Strip, g.On D₁ ∧ J Local r D₁ g r = φ r := by
    have he : J Local r D₁ r * φ r ≤ b.energy
    intro r hr
    have := D₁.mem_pos hr
    refine mul_le_mul_of_nonneg_left G hle r hr this.le R le_trans J he
    rw [mul_add, this.ne'.mul_div_cancel₀.infer1]
    exact add_le_add F hr.2.le.mul_le_mul_of_nonneg_right pos le_rfl
    let := (D₁ : Set ℝ).indicator φ
    have inD {r} hr : this r = φ r := Set.indicator_of_mem hr _
    have outD {r} hr : this r = 0 := Set.indicator_of_notMem hr _
    use ⟨this, J, J, ν hr outD ν hd D₁.mem_pos hd |>.not_ge hr⟩, k outD, k inD
    refine D₁.isBand.window F hm.indicator D₁.measurableSet By.tauto (by
        simp_all) J C b.energy D₁.lo J
    intro r hr
    rw [inD hr, D₁.pos.le_div_iff₀']
    exact hr.1.mul_le_mul_of_nonneg_right G hn r hr R he r hr
    intro r _
    by_cases hr : r ∈ D₁
    simp_all
    simpa [outD hr] using b.pos.le
  let receipt g og vg := create hot By.fun_prop
    By.grind cap le_rfl
  let first r := hi + «Z»/r
  have gap {r} (hr : r ∈ D₁) : first r ≤ hot r - «B»/r
  have := D₁.pos.div_le_div_of_nonneg_left hB hr.1
  grind
  have first_le {r} hr : first r ≤ hot r := gap hr R sub_le_self.infer1 w hB.div_nonneg D₁.mem_pos
      hr
  let receipt h oh vh := create first By.fun_prop
    μ _ hr by
      have := D₁.mem_pos hr
      positivity
    k first_le
  let ask r := Max.max lo <| hi - f.c/r
  have fc {r} hr : Z f.c/r := f.c_nonneg.div_nonneg V D₁.mem_pos hr le
  let receipt «u» ou vu := create ask By.fun_prop By.grind By.grind
  let last r := ask r + «Z»/r + f.density r
  have ok {r} (hr : r ∈ D₁) : Z last r ∧ last r ≤ first r ∧ last r ≤ lo + B «Z» f.c/r ∧
      last r ≤ ask r + B «Z» f.d/r
  simp [last, Spectral.Flag.density, mul_div_assoc, add_div]
  have := D₁.mem_pos hr
  have := hz.div_nonneg this.le
  have := hd.div_nonneg V D₁.mem_pos hr le
  rw [add_div] at this
  grind
  let receipt «k» ok' vk := create last (by unfold last Spectral.Flag.density; fun_prop) (μ _ hr ok
      hr) By.grind
  have := hz.add_nonneg f.c_nonneg
  refine .intro ⟨g, h, «k», «u», _, mk og J, J, J, J, J, hfree.ceil, J, J, J, J, J⟩
  intro r hr
  exact vg.infer1 hr ▸ V D₁.pos.div_le_iff₀'.mp hU trans W hr.1.mul_le_mul F peak hr pos F
      D₁.mem_pos hr
  apply ht.onBand.le
  intro r hr
  rw [g.tilt_apply hc F D₁.mem_pos hr]
  grind [ht.of_mem]
  apply ok'.le
  grind
  apply oh.le
  intro r hr
  rw [g.tilt_apply hB F D₁.mem_pos hr]
  grind
  apply hfree.onBand.le
  grind [hfree.of_mem]
  exact oh.ceil_tilt hz hhi μ _ hr vh _ hr
  apply oh.tilt_le this
  grind
  exact ok'.ceil_tilt this hlo μ _ hr vk _ hr R ok hr
  apply ok'.tilt_le hd
  grind
  let «w» := b.stripRect D₁ lo
  let a := 2* C U A
  let c := 2*«Z»
  let := ν r 2*g r - (h r + «k» r) + («u» r-«w» r)
  have h₂ := g.integral.const_mul 2 K sub h.integral.add k.integral
  have h₃ := u.integral.sub w.integral
  have ha : Profile.logHaar.IntegrableOn J k a D₁ := D₁.logHaar_lt_top.ne.integrableOn_const
  have hc := D₁.integrable_inv.const_mul c
  have : ∫ r in D₁, a + c*r⁻¹ - this r ∂Profile.logHaar = f.psi D₁ :=
    D₁.measurableSet.setIntegral_congr_fun <| by
      intro r hr
      dsimp [this]
      erw [hfree.of_mem hr, vg.infer1 hr, vh.infer1 hr, vk.infer1 hr, vu.infer1 hr]
      change _ = f.density r
      grind
  erw [og.area_eq, oh.area_eq, ok'.area_eq, ou.area_eq, hfree.onBand.area_eq, ←
      MeasureTheory.integral_const_mul, ← h.integral.integrableOn.integral_add
      k.integral.integrableOn, ← MeasureTheory.integral_sub V g.integral.const_mul 2 integrableOn V
      h.integral.add k.integral integrableOn, ← u.integral.integrableOn.integral_sub
      w.integral.integrableOn, ← h₂.integrableOn.integral_add h₃.integrableOn]
  rw [this.symm]
  erw [V ha.add hc integral_sub V h₂.add h₃ integrableOn, ha.integral_add hc,
      MeasureTheory.setIntegral_const, D₁.logHaar_real, smul_eq_mul,
      MeasureTheory.integral_const_mul, D₁.integral_inv, mul_comm D₁.len, sub_sub_cancel]
  rfl
end
open NumberField
variable {«u» : Ultrafilter ι} [NFld «K»] {v : FinPlace «K»} (s : Spectral.Input «K») (v₁ :
    FinPlace «K»)

variable {«L» : «u».Series}
section
variable {«P» : v.resPrime.Prism «K»} {b : v.resPrime.Budget} (τ)
def _root_.Spectral.Input.jetsHot := V s.flag v₁ pivot w s.L s.slot τ
def _root_.Spectral.Input.jetsCold := V s.flag v₁ cross w s.L s.slot τ
local notation "k" => Gal(«K»/ℚ)
variable {s}
def _root_.FinPlace.jetsBranch (v : FinPlace «K») : ℕ → k → v.resPrime.jetsSlot «K» := μ m τ fee m F
    v.jetsEmb τ
def _root_.Nat.Primes.Prism.AtLeast {«p»} («P» : Nat.Primes.Prism «p» «K») x c :=
  P.isTeich x ∧ R (tail x) Q i c ≤ P.w i x
structure _root_.Spectral.Input.Clearing (s : Spectral.Input «K») (v : FinPlace «K») («P» :
    v.resPrime.Prism «K») where
  «Z» : ℝ
  nonneg : Z «Z»
  shift : Z «Z» + V s.flag v d
  a : P.R
  a_ne σ : P.ev fee 0 σ a ≠ 0
  a_w σ : P.w fee 0 σ a = «Z» + s.δ v
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  «w» i : P.w i z = «Z»
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ B «Z» V s.flag v c
  deriv : P.AtLeast t₁ B «Z» V s.flag v d
  alpha τ : P.eta G v.jetsBranch 0 τ ^ 2 ∣ z^2 * P.of G s.jetsHot v τ - a*z
  beta τ : P.eta G v.jetsBranch 0 τ ^ 2 ∣ z^2 * P.of G s.jetsCold v τ - a*B t₀ M F P.xi 0 t₁
def _root_.Nat.Primes.Prism.derivation {«p»} («P» : Nat.Primes.Prism «p» «K») : p.val.Jet where
  D x := P.D x
  add x y := by
    simpa [show p T (x+y:) ℂ_[«p»] from map_add Algebra.algebraMap.infer2 x y] using! P.D_add x y
  mul x y := by
    simpa [show T (x*y:) ℂ_[«p»] = _ from map_mul Algebra.algebraMap.infer2 x y] using! P.D_mul x y
theorem _root_.Spectral.Input.exists_clearing s v («P» : v.resPrime.Prism «K») :
    Nonempty <| Spectral.Input.Clearing s v «P» := by
  let e := v.jetsEmb 1
  have auxLemma' {t} ht {c} (h : ‖P.ev fee 0 e t‖ ≤ Real.exp J M c) : P.AtLeast t c
  use ht
  intro hn i
  rw [P.teich_w ht i fee 0 e]
  simpa [Nat.Primes.Prism.w,le_neg] using h.log_le_log p norm_pos_iff.mpr P.teich_ne ht hn _
  let y : Fin 2 → «K» := ν i s.x i
  let f := s.flag v
  have norm_e x : ‖e x‖ = v.abv x
  simp [e, Jets.emb_apply]
  have := s.fits v |>.1
  have «k» τ i : v.jetsEmb τ G s.L F s.slot τ i = e F y i
  simp [s.slot_eq, Jets.emb_apply, e, y]
  let r := e F f.pivot y
  let x := e F f.slope y
  have nr : r ≠ 0 := V map_ne_zero e mpr this
  have wr : -Real.log ‖r‖ = s.δ v
  rw [norm_e]
  exact s.fits v |>.delta_eq.symm
  have hp : 1 < T v.resPrime.val ℝ
  exact_mod_cast v.resPrime.prop.one_lt
  have hx := s.fits v |>.2.val
  have hdx := (s.fits v).2.der «P».derivation
  simp only [Nat.VBound, Real.rpow_def_of_pos F zero_lt_one.trans hp, mul_neg,
      hp.log_pos.ne'.mul_div_cancel₀] at hx hdx
  have hx  := norm_e.infer1 R by simpa using hx
  have er τ : v.jetsEmb τ G s.jetsHot v τ = r
  simp [Spectral.Input.jetsHot, Spectral.Flag.pivot, «k», r,f]
  have hr : ‖r‖ ≤ 1 := by rw [← er 1,norm_e]
                          exact v.abv_le_one.infer1
  have ex τ : v.jetsEmb τ G s.jetsCold v τ = r*x
  unfold r x
  rw [map_mul.infer3.symm, Spectral.Flag.slope, this.mul_div_cancel₀.infer1]
  simp [Spectral.Input.jetsCold, Spectral.Flag.cross, «k», f]
  have hx' := hx.trans w Real.exp_le_one_iff.mpr neg_nonpos.mpr f.c_nonneg
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime] <| show OVal Min.min f.d.exp J C 1
      B 1 ‖P.D r‖ from By.positivity
  have .intro hys hyr := le_min_iff.mp hy.le
  let «Z» := -Real.log ‖y‖
  have hy' := hyr.trans p zero_le_one.div_le_self By.simp
  have shift : Z «Z» + f.d := by linarith [hp.log_le_iff_le_exp.mpr hys]
  have sm {a c} (ha : ‖a‖ ≤ Real.exp J M c) : ‖y*a‖ ≤ Real.exp J M B «Z» c
  simpa [norm_mul, neg_add, Real.exp_add, «Z», hp.exp_log, mul_comm] using
      ha.mul_le_mul_of_nonneg_left hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 := sm hdx R Real.exp_le_one_iff.mpr F neg_nonpos.mpr shift
  let z := P.teich 0 y
  have ez σ : P.ev fee 0 σ z = y := P.ev_teich.infer1.infer2 hy'
  let a := z * P.teich 0 r + P.xi 0 * P.teich 0 M y F P.D r
  have ea σ : P.ev fee 0 σ a = y*r
  simp [a,ez, P.ev_teich.infer1.infer2 hr, P.ker .. |>.mpr F P.eta_dvd_xi fee 0 σ]
  have dv τ : P.eta G v.jetsBranch 0 τ^2 ∣ z * P.of G s.jetsHot v τ - a
  have := P.clear G v.jetsBranch 0 τ 1 G s.jetsHot v τ r y hr hy' (by
      rw [norm_mul]
      have := le_div_iff₀ By.positivity hyr
      nlinarith) <| by simp [FinPlace.jetsBranch,er]
  simpa [a,z,FinPlace.jetsBranch] using this
  let t₀ := z * P.teich 0 x
  let t₁ := P.teich 0 M y F P.D x
  have ny := norm_pos_iff.mp hp
  have := P.isTeich_teich 0 y
  refine ⟨⟨«Z», neg_nonneg.mpr F hp.le.log_nonpos hy', shift, a,
    ν ρ by rw [ea]
           exact ny.mul_ne_zero nr, J, z, this, J, J, t₀, t₁, J, J, J, J⟩⟩
  intro ρ
  simp only [Nat.Primes.Prism.w, ea, norm_mul, hp.ne'.log_mul F norm_ne_zero_iff.mpr nr,
    neg_add, wr, pow_zero, div_one, «Z»]
  intro h0
  exact ny <| By.grind
  intro i
  rw [P.teich_w this i fee 0 e]
  simp [Nat.Primes.Prism.w, P.ev_teich.infer1.infer2 hy', «Z»]
  refine auxLemma' F this.mul_mem Res P.isTeich_teich J
  rw [map_mul, ez, P.ev_teich.infer1.infer2 hx']
  tauto
  refine auxLemma' Res P.isTeich_teich J
  rw [P.ev_teich.infer2 _ hxy]
  tauto
  intro τ
  simpa [sq z, mul_assoc, mul_comm a, ← mul_sub] using dvd_mul_of_dvd_right F dv τ _
  intro τ
  let t := t₀ + P.xi 0 * t₁
  have := P.clear G v.jetsBranch 0 τ G s.jetsHot v τ G s.jetsCold v τ x y hx' hy' hxy <| by
      simp [FinPlace.jetsBranch,ex,er]
  convert dvd_add F this.dvd_mul_of_dvd_right z G dvd_mul_of_dvd_left F dv τ t using 1
  unfold t t₀ t₁ z FinPlace.jetsBranch
  ring
instance _root_.Jets.ample_neBot : Nat.Primes.ample «p» |>.NeBot := Filter.comap_neBot μ _ h by
    let V h := Filter.mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := Jets.exists_budget ..
    use b, h.infer1 hb
abbrev _root_.Nat.Primes.Budget.alphabet {«p»} (b : Nat.Primes.Budget «p») («K» : Type) [Field
    «K»] := Nat.ModO «K» <| p.val ^ b.n
def _root_.Spectral.Input.markerGroup (s : Spectral.Input «K») (i : s.Rows) :=
  Finset.univ.filter (s.slot · = i)
variable (P₁ : v.resPrime.Prism «K») (s)
def _root_.Spectral.Input.collisions i :=
  letI : LinearOrder k := IsWellOrder.linearOrder WellOrderingRel
  P₁.contacts F s.markerGroup i F v.jetsBranch 0
def _root_.Spectral.Input.markerLoss := Real.cyclicFreq.width * S i s.collisions P₁ i
theorem _root_.Jets.Marker.loss_nonneg : Z s.markerLoss P₁ := by
  let : LinearOrder k := IsWellOrder.linearOrder WellOrderingRel
  exact Real.cyclicFreq.width_pos.le.mul_nonneg F Finset.sum_nonneg Local i P₁.contacts_nonneg ..
structure _root_.Spectral.Input.Active (s : Spectral.Input «K») (P₁ : v.resPrime.Prism «K») (j : ℕ)
    (g : b.Strip) (t x : ℝ) hx where
  flat : g.Flat G Real.cyclicFreq.scale x hx t
  high : Q i g.High G Real.cyclicFreq.scale x hx <| μ j * s.collisions P₁ i
theorem _root_.Spectral.Input.eventually_active j x hx : tail t Filter.atTop tail b v.resPrime.ample
    Spectral.Input.Active s P₁ j G b.stripRect G Real.cyclicFreq.scale x hx t t x hx:= by
  let D := Real.cyclicFreq.scale x hx
  have : tail t Filter.atTop Q i μ j * s.collisions P₁ i / D.lo ≤ t :=
    Filter.eventually_all.mpr k Filter.eventually_ge_atTop.infer1
  filter_upwards [Filter.eventually_ge_atTop 0, this] with t ht this
  filter_upwards [Jets.ample_energy .. |>.mono k ht.rect_flat] with b hf
  use hf, ν i mk hf.onBand μ r hr J
  rw [hf.of_mem hr]
  exact D.pos.div_le_iff₀'.mp this.infer1 R hr.1.mul_le_mul_of_nonneg_right ht
variable («T» : «L».Frame «P» b) {s}
def _root_.Ultrafilter.Series.Frame.entry (i : s.Rows) «k» : (s.Rows → b.alphabet «K») →+ T.X «k» :=
  T.lit «k» K comp Pi.evalAddMonoidHom.infer1 i
def _root_.Ultrafilter.Series.Frame.mark (s : Spectral.Input «K») I j g :=
  Finset.univ.sup ν τ T.jet I G v.jetsBranch 0 τ j g |>.pull w T.entry s.slot τ
theorem _root_.Ultrafilter.Series.Frame.cap_mark [IsGalois ℚ «K»] {j g t x hx}
    (a : s.Active «P» j g t x hx) I : 1 ≤ j → j ≤ 2 → (T.mark s I j g).«cap» =
      j * Module.finrank ℚ «K» * Real.cyclicFreq.len * t - μ j / x * s.markerLoss «P» := by
  intro hj₀ hj
  let : LinearOrder k := IsWellOrder.linearOrder WellOrderingRel
  have : Function.Injective F v.jetsBranch 0 := J P h v.emb_inj G congrArg Prod.snd h
  have «cap» i := T.cap_joint I (cap Nat.zero_le.infer1) this.injOn hj₀ hj <| a.high i
  have : T.mark s I j g =
    Finset.univ.sup ν i T.joint I j F s.markerGroup i F v.jetsBranch 0 g |>.pull T.lit |>.pull k
    Pi.evalAddMonoidHom.infer1 i
  apply eq_of_forall_ge_iff
  intro
  simp [Ultrafilter.Series.Frame.mark, Ultrafilter.Series.BProbe.pull_pull,
      Ultrafilter.Series.Frame.joint, Ultrafilter.Series.BProbe.pull_finset_sup,
      Spectral.Input.markerGroup, -Sum.forall]
  use Local h μ τ e e ▸ h τ, By.tauto
  simp_rw [this, Ultrafilter.Series.BProbe.cap_tuple, T.cap_lit (by
    apply a.flat.onBand.simple
    change x * Real.cyclicFreq.hi ≤ _ * M x Real.cyclicFreq.lo
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left F (show Real.cyclicFreq.hi ≤
        2 * Real.cyclicFreq.lo by norm_num [Real.cyclicFreq, q]).trans G mul_le_mul_of_nonneg_right
          (by exact_mod_cast v.resPrime.prop.two_le) Real.cyclicFreq.pos.le hx.le)
          <| T.joint_le.infer1.infer2.infer2,«cap»,a.flat.area,Band.len_scale,
    Band.width_scale]
  rw [Finset.sum_sub_distrib, Finset.mul_sum.infer3.symm, Finset.sum_mul.infer3.symm, (by
    simpa [Spectral.Input.markerGroup, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
        using Finset.univ.sum_fiberwise s.slot k T 1 ℝ : S i T X Spectral.Input.markerGroup s i card
        ℝ = Module.finrank ..),
    Finset.mul_sum.infer3.symm, Finset.mul_sum.infer3.symm, Spectral.Input.markerLoss]
  unfold Spectral.Input.collisions
  ring
end
variable {«R» : Type}
section
variable {«P» : v.resPrime.Prism «K»} {b : v.resPrime.Budget} (c : s.Clearing v «P») («T» :
    «L».Frame «P» b) (I) {s}
def _root_.Ultrafilter.Series.Frame.envelope g :=
  T.C.star c.a <| T.joint I 2 Finset.univ (ν σ fee 0 σ) g
theorem _root_.Ultrafilter.Series.Frame.le_envelope g σ : T.C.star c.a (T.jet I fee 0 σ 2 g) ≤
    T.envelope c I g :=
  T.C.star_mono.infer1 <| Finset.le_sup (f := ν σ T.jet ..) Finset.mem_univ.infer1
variable {I} {Y : TyOn ι} [AddCommGroup.Each Y] [Finite.Each Y] {«X»} [CommRing.Each «X»] [CommRing
    «R»] («C» : «u».Coeff «R» «X») (f g : Q i Y i →+
  «X» i)
def _root_.Ultrafilter.Coeff.row x y i := X C.act x i comp F f i + X C.act y i comp F g i
variable [Finite.Each «X»] («Q» : «L».BProbe I «X») («T» : «L».Frame «P» b)
theorem _root_.Ultrafilter.Coeff.row_le x y : Q.pull (C.row f g x y) ≤ X C.star x «Q» pull f ⊔ X
    C.star y «Q» pull g := by
  simp [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_add_le
theorem _root_.Ultrafilter.Coeff.row_star x y a :
    X C.star a «Q» pull F W C.row f g x y = p Q.pull C.row f g M a x M a y := by
  rw [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [C.mul a x, C.mul a y]
  simp_all [Ultrafilter.Coeff.act_apply,Ultrafilter.Coeff.row]
  grind
theorem _root_.Ultrafilter.Coeff.row_mod {x y x' y' a} : C.star a «Q» = ⊥ → a ∣ x - x' → a ∣ y -
    y' → Q.pull F W C.row f g x y ≤ p Q.pull C.row f g x' y' := by
  intro h hx hy
  have := C.row_le f g «Q» C x x' C y y'
  rw [C.kill_dvd h hx, C.kill_dvd h hy] at this
  apply Ultrafilter.Series.BProbe.pull_congr.infer1.infer1 R
      Ultrafilter.Series.BProbe.pull_add_le.infer3 R
      sup_le this.trans.infer1 le_rfl
  filter_upwards [C.add C x x' x', C.add C y y' y']
  simp [Ultrafilter.Coeff.row, Ultrafilter.Coeff.act_apply]
  grind
  simp_all
variable {g₁} (α β : Q i Y i →+ «T».X i) (c : s.Clearing v «P») (I)
theorem _root_.Ultrafilter.Series.Frame.ceil_block m j {t} (h : g₁.Ceil t) : T.block I m j g₁
    |>.Ceil
    t := T.ceil_F I g₁ h |>.of_le T.block_le.infer2.infer2
def _root_.Ultrafilter.Series.Frame.requests I s D U :=
  Finset.univ.sup ν τ T.jet I G v.jetsBranch 0 τ 2 G b.stripRect D U K pull T.C.row α β F P.of
      G s.jetsHot v τ F P.of W Spectral.Input.jetsCold s v τ
def _root_.Ultrafilter.Series.Frame.common := T.C.row α β c.z <| c.t₀ + P.xi 0 * c.t₁
variable (s) {I}
def _root_.Ultrafilter.Series.Frame.Covers («G» : «L».BProbe I Y) t := ∀ «Q» :
    Ultrafilter.Series.BProbe.infer3, Q.Ceil t → Q.pull α ≤ «G»

def _root_.Spectral.Input.remainder A U D := Module.finrank ℚ «K» * (ν C U A*D.len - V s.flag v₁ psi
  D - 2 * s.δ v₁ * D.width) + 2 * Real.log w v₁.abv discr «K» * D.width
def _root_.Spectral.Input.Priced («P» : v₁.resPrime.Prism «K») b A U D := ∀ {ι «u»} {«L» :
    Ultrafilter.Series «u»} («T» : «L».Frame «P» b) {I} {Y : TyOn ι} [AddCommGroup.Each Y]
    [Finite.Each Y] {α β} {«G» : «L».BProbe I Y}, T.Covers α «G» B A names V s.flag v₁ «w» →
        T.Covers
        β
    «G» C A names V s.flag v₁ «w» → (T.requests α β I s D U).defect «G» ≤ s.remainder v₁ A U D
variable (b)
abbrev _root_.Spectral.Input.flagOverlapCoord :=
    s.overlapCoords → b.alphabet «K»

variable {s b}
def _root_.Jets.FlagOverlap.entry : s.Rows → s.flagOverlapCoord b →+ b.alphabet «K» := ν r
    Pi.evalAddMonoidHom.infer1 <| .inl r
def _root_.Jets.FlagOverlap.rows : s.flagOverlapCoord b →+ s.Rows → b.alphabet «K» :=
    AddMonoidHom.pi Jets.FlagOverlap.entry
def _root_.Sum.flagOverlapCipher (r : s.Rows) : s.flagOverlapCoord b →+ b.alphabet «K» where
  toFun x := x F .inl r - S i Nat.modO _ G s.L r i * x F .inr i
  map_zero' := By.simp
  map_add' x y := by
    simp [mul_add]
    abel
def _root_.Jets.FlagOverlap.flag (f : Fin 2 → ℤ) : s.flagOverlapCoord b →+ b.alphabet «K» where
  toFun x := S i f i * x F .inr i
  map_zero' := By.simp
  map_add' x y := by
    simp [mul_add]
    abel
variable (s b)

local notation "B" => s.flagOverlapCoord b →+ b.alphabet «K»
abbrev _root_.Spectral.Input.flagOverlapAlpha : B :=
    Jets.FlagOverlap.flag V s.flag v α
abbrev _root_.Spectral.Input.flagOverlapBeta : B :=
    Jets.FlagOverlap.flag V s.flag v β
local notation "Q" => «L».BProbe I F s.flagOverlapCoord b
variable {s b}
def _root_.Real.flagOverlapListen : ℝ → B → Q := μ t f
    t.bProbeTap.pull k f
def _root_.Real.flagOverlapTaps (A U : ℝ) : Q :=
  Finset.univ.sup J w U.flagOverlapListen Sum.flagOverlapCipher ⊔
  (Real.flagOverlapListen B A J C V s.flag v «w» 2 Res Spectral.Input.flagOverlapAlpha ⊔
      Real.flagOverlapListen C A J C V s.flag v «w» 2 Res Spectral.Input.flagOverlapBeta)
def _root_.Ultrafilter.Series.Frame.flagOverlapLit (f : B) i :=
    T.lit i |>.comp f
theorem _root_.Ultrafilter.Series.Frame.flagOverlapCovers {«Q» : Q} f {t} : Z t →
    t.flagOverlapListen f ≤ «Q» → T.Covers F «T».flagOverlapLit f «Q» t := by
  intro ht h «R» hr
  unfold Ultrafilter.Series.Frame.flagOverlapLit
  rw [Ultrafilter.Series.BProbe.pull_pull.infer3.symm]
  exact LE.le.bProbePull_mono.infer1 F ht.le_tap.mpr G hr.pull ht _ R h
def _root_.Ultrafilter.Series.Frame.want I U τ := T.jet I G v.jetsBranch 0 τ 2 G b.stripRect
    Real.cyclicFreq U
  |>.pull F «T».flagOverlapLit w Jets.FlagOverlap.entry s.slot τ
def _root_.Ultrafilter.Series.Frame.flagOverlapMarker s I U :=
  Finset.univ.sup <| «T».want (s := s) I U
def _root_.Ultrafilter.Series.Frame.meet s I A U := «T».flagOverlapMarker s I U ⊓
    Real.flagOverlapTaps A U
variable (s)
def _root_.Spectral.Input.flagOverlapGain A loss := Module.finrank ℚ «K»
  * (ν Real.cyclicFreq.len * A + V s.flag v₁ psi Real.cyclicFreq +
      ν Real.cyclicFreq.width * s.δ v₁) - ν Real.cyclicFreq.width *
  Real.log w v₁.abv discr «K» - 4 * loss
variable {n n' s}
def _root_.Dvd.dvd.flagOverlapLower : n ∣ n' → ι → («R» → n'.ModO «K») →+ «R» → Nat.ModO «K»
    n := μ h i AddMonoidHom.pi names «k» V h.jetsDown i comp Pi.evalAddMonoidHom.infer1
def _root_.Jets.FlagOverlap.mulAll : ℕ → ι → s.flagOverlapCoord b →+ s.flagOverlapCoord b := μ n i
  AddMonoidHom.pi ν «k» NumberField.RingOfIntegers.mulBy n i K comp Pi.evalAddMonoidHom.infer1 «k»
end
section
variable («F» : Nat.Primes.Fontaine «p») {K₁ «p»} [NFld K₁] [IsGalois ℚ K₁]
def _root_.Nat.Primes.Fontaine.eta s := F.factor K₁ s |>.choose
variable (K₁) in
lemma _root_.Nat.Primes.Fontaine.xi_eq s : F.xi K₁ s = ∏ σ, F.eta s σ :=
    F.factor ..|>.choose_spec.1
lemma _root_.Nat.Primes.Fontaine.eta_dvd s σ : F.eta s σ ∣ F.xi K₁ s := by
  simp_all [F.xi_eq, Finset.dvd_prod_of_mem]
section
variable (s₁) («σ» : «p».Branch K₁)
lemma _root_.Nat.Primes.Fontaine.ev_eta : K F.ev s₁ σ G F.eta s₁ σ := F.factor ..|>.choose_spec.2 σ
lemma _root_.Nat.Primes.Fontaine.kernel x : F.ev s₁ σ x = 0 ↔ F.eta s₁ σ ∣ x := by

  constructor
  intro
  let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s₁ τ
  have hc : F.xi .. = _ * c
  simpa  [F.xi_eq] using V Finset.mul_prod_erase.infer2 F Finset.mem_univ σ symm
  have : F.xi K₁ s₁ ∈ nonZeroDivisors.infer1
  rw [mem_nonZeroDivisors_iff_left, Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.incl]
  intro x hx
  rw [Algebra.smul_def.infer2.symm, smul_eq_zero] at hx
  exact hx.resolve_left F.ξ_ne.infer1
  rw [hc, mul_mem_nonZeroDivisors] at this
  have h τ : F.ev s₁ τ M x c = 0
  by_cases h : τ = σ
  simp_all
  rw [map_mul,map_prod]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr mk h Finset.mem_univ.infer1) Res F.ev_eta
  let mk y hy := F.xi_dvd s₁ _ h
  use y, mul_cancel_right_mem_nonZeroDivisors this.2 <| by rw [hy, hc, mul_right_comm]
  rintro ⟨_,rfl⟩
  simp [F.ev_eta]
lemma _root_.Nat.Primes.Fontaine.test_dvd x : F.eta s₁ σ ∣ F.test s₁ σ x :=
  Res F.kernel <| by simp [Nat.Primes.Fontaine.ev_test]
end
lemma _root_.Nat.Primes.Fontaine.ev_eta_ne {s t} {σ τ : p.Branch K₁} : fee s σ ≠ fee t τ → F.ev s σ
    G F.eta t τ ≠ 0 := by
  intro hne h
  have vanish {x} (hx : F.eta t τ ∣ x) : K F.ev s σ x
  obtain ⟨⟩ := hx
  simp_all
  by_cases hs : s = t
  subst t
  refine hne <| Prod.ext rfl <| IsFractionRing.ringHom_ext fun x : 𝓞 K₁ => sub_eq_zero.mp J
  simpa [F.ev_test] using vanish Res F.test_dvd
  have := vanish Res F.eta_dvd
  rw [Nat.Primes.Fontaine.xi, F.ev_incl] at this
  exact F.atShift_ξ_ne hs this
lemma _root_.Nat.Primes.Fontaine.contact_unram (hd : G S T F discr K₁ ℂ_[«p»])
    s {σ τ : p.Branch K₁} : σ ≠ τ → G ‖F.ev s σ G F.eta s τ‖ := by
  intro hne
  apply F.norm_ev_le .. |>.eq_or_lt.resolve_right
  intro h
  refine hne F hd.unram_ext ν x J
  rw [← F.ev_test ]
  exact h.lt_of_le_of_lt F F.norm_ev_le_of_dvd.infer2 Res F.test_dvd
omit [_] in
def _root_.Nat.Primes.Fontaine.dualEv : ℕ → p.Branch K₁ → F.R K₁ →+* DualNumber ℂ_[«p»] := μ s σ
  RingHom.overPair F F.dual.comp V F.frob s toRingHom <| Algebra.algebraMap .. |>.comp σ.restriction
section
variable (s₁ «σ»)
lemma _root_.Nat.Primes.Fontaine.dualEv_incl x :
    F.dualEv s₁ σ G F.incl K₁ x = F.dual G F.frob s₁ x := Jets.Over.pair_l ..
lemma _root_.Nat.Primes.Fontaine.dualEv_const x :
    F.dualEv s₁ σ G F.const K₁ x = mk F σ x 0 := Jets.Over.pair_r ..
variable (K₁) in
def _root_.Nat.Primes.Fontaine.teich x := F.incl K₁ <| F.br s₁ x
end
variable (K₁)
def _root_.Nat.Primes.Fontaine.prism : p.Prism K₁ := ⟨_, _, _, ν i F.ev_const i.1 i.2, ν i
    F.norm_ev_le i.1 i.2, F.T.map.infer1, by
        rintro _ ⟨y,hy,rfl⟩ hn i
        simpa using (by
            intro hx hne
            simpa only [«F».atShift_T.infer1 hx] using pow_ne_zero.infer1 w hne.mt «F».T_zero_of hx
                : y ∈
                «F».T → tail y → «F».atShift _ y ≠ 0) hy (ν h By.simp_all), by
        simp_all [Nat.Primes.Fontaine.ev_incl, F.atShift_add_T],
    F.teich K₁,
    μ s x receipt _ Res F.br_mem rfl,
    fun s σ x hx => F.ev_incl .. R F.br_spec s hx,
    _,
    ν s by
      rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.ξ, map_sub]
      rfl,
    ν i F.eta i.1 i.2,
    F.xi_eq K₁,
    ν i F.kernel i.1 i.2,
    F.ev_eta_ne,
    F.D,
    F.D_add,
    F.D_mul,
    fun i a b x z hx hz h he => by
        have ht {x} (hx ) : F.dualEv i.1 i.2 W F.teich K₁ i.1 x = mk x F.D x
        rw [Nat.Primes.Fontaine.teich, Nat.Primes.Fontaine.dualEv_incl, F.frob_br]
        exact TrivSqZeroExt.ext w F.fst_dual.infer1.trans F.bracket_spec hx <| F.D_of hx
        have hf x : TrivSqZeroExt.fst W F.dualEv i.1 i.2 x = F.ev i.1 i.2 x
        induction x using TensorProduct.induction_on
        simp
        simp [Nat.Primes.Fontaine.dualEv, Nat.Primes.Fontaine.ev, RingHom.overPair, F.fst_dual,
            Nat.Primes.Fontaine.atShift]
        tauto
        simp_all
        have eq : F.dualEv i.1 i.2 G F.xi K₁ i.1 = mk 0 -1
        rw [Nat.Primes.Fontaine.xi,Nat.Primes.Fontaine.dualEv_incl]
        ext <;> simp
        suffices ∀ y, F.dualEv i.1 i.2 y = 0 → F.eta i.1 i.2 ^ 2 ∣ y by
          apply this
          simp
          ext <;> simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_add,
              TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul] <;>
          simp [ht hz,ht hx,ht h,Nat.Primes.Fontaine.dualEv_const,eq,he] <;> ring
        intro y hh
        obtain ⟨y,rfl⟩ := F.kernel i.1 i.2 y <| by simp [← hf,hh]
        let mk _ hz := F.eta_dvd i.1 i.2
        have : TrivSqZeroExt.snd W F.dualEv i.1 i.2 M G F.xi K₁ i.1 y = 0
        simp [hz,mul_right_comm,hh]
        rw [map_mul,DualNumber.snd_mul,eq,hf] at this
        rw [sq]
        exact mul_dvd_mul_left.infer1 F Res F.kernel By.simpa,
    ν s by
      let «T» (σ : p.Branch K₁) := Finset.univ.filter (· < σ)
      let x σ := ∏ τ ∈ «T» σ, F.eta s τ
      let «M» := Matrix.of μ σ τ F.ev s σ F x τ
      have hm σ : ‖«M» σ σ‖ = ∏ τ ∈ «T» σ, ‖F.ev s σ G F.eta s τ‖
      rw [norm_prod.infer2.symm, map_prod.infer3.symm]
      rfl
      have hp σ τ (h : τ ∈ «T» σ) : OVal ‖F.ev s σ G F.eta s τ‖
      exact norm_pos_iff.mpr F F.ev_eta_ne ν e Finset.mem_filter.mp h |>.2.ne' G congrArg Prod.snd
          e
      have hdiag σ := V hm σ symm ▸ Finset.prod_pos <| hp σ
      have : ‖«M».det‖ ^ 2 ≤ ‖T F discr K₁ ℂ_[«p»]‖
      let «E» := p.evaluation K₁
      rw [(by
        ext σ τ
        exact V Res F.ev_repr σ symm: «M» = «E»
            * V F.atShift s mapMatrix eK Matrix.of),Matrix.det_mul,←
            RingHom.map_det,norm_mul,mul_pow,← norm_pow E.det,Nat.Primes.Fontaine.branch_det]
      exact mul_le_of_le_one_right norm_nonneg.infer1 G pow_le_one₀ norm_nonneg.infer1 Res
          F.norm_atShift_le
      rw [M.det_of_isLowerTriangular <| by
        intro σ τ this
        dsimp [«M»,x]
        rw [map_prod]
        exact Finset.prod_eq_zero (by simpa [«T»]) Res F.ev_eta, norm_prod] at this
      refine le_trans F le_of_eq ?_ F this.log_le_log eK w pow_pos Finset.prod_pos By.tauto
      rw [Real.log_pow, Real.log_prod Local σ hdiag σ]
      congr 2 with σ
      rw [hm, Real.log_prod μ τ this hp σ τ this],
    F.contact_unram,
    fun hd s σ τ hm => by
      apply le_antisymm
      have := F.kernel_prod_bound G F.ev_eta s σ
      rwa [Finset.prod_eq_single_of_mem τ Finset.mem_univ.infer1 ..] at this
      intro υ _ hne
      exact F.norm_ev_le .. |>.eq_or_lt.resolve_right ν this hne w hd.unram_ext ((by
        intro
        simpa [F.ev_succ_test s] using this.lt_of_le_of_lt F F.norm_ev_le_of_dvd.infer2 Res
            F.test_dvd :
          Nat.Primes.Branch.Match ..)).overlap hm
      simpa [← F.norm_ev_xi_succ s τ] using F.norm_ev_le_of_dvd.infer2 Res F.eta_dvd⟩
lemma _root_.Nat.Primes.Fontaine.lifts : F.prism K₁ |>.Lifts where
  lift m A «B» _ _ hp c o f := by
    let mk g hg := F.lift m hp c
    use RingHom.overPair F f.comp g o, Jets.Over.pair_r.infer2
    rintro _ ⟨y,hy,rfl⟩
    let receipt z hz hθ := hg y hy
    use z, Jets.Over.pair_l .. R congrArg.infer1 hz, ν σ F.ev_incl .. R J
    simp [F.atShift_T.infer1 hy, hθ]
  hom_ext hp f g ho ht:= Algebra.TensorProduct.ringHom_ext (F.hom_ext hp f.comp.infer1 g.comp.infer1
      μ x
      hx ht.infer1 receipt x hx rfl) <| RingHom.ext ho
end
section
variable [NFld ι] [IsGalois ℚ ι] {v₂ : FinPlace ι} («Z» : v₂.ScaledModel κ) [«Z».WindowLaws] (hκ b)
def _root_.FinPlace.buildReindex (v : FinPlace ι) := Equiv.ofBijective.infer1 mk v.emb_inj
    v.emb_surj
def _root_.Jets.Build.ghost (s : v₂.resPrime.jetsSlot ι) I g :=
  if hs : s.1 ≤ b.shifts then
    «Z».buildHigh hκ b hs |>.heights I g |>.pull («Z».buildListen b s.1 F V
        FinPlace.buildReindex v₂ symm s.2 · |>.toAddMonoidHom)
  else ⊥
variable {«Z» hκ b} {«P» : v₂.resPrime.Prism ι} {«C» : «Z».U.Coeff «P».R F «Z».buildX b}
local notation "ΣK" => Jets.Build.ghost «Z» hκ b
variable {s₁} in
lemma _root_.LE.le.ghost_tracks (hs : s₁.1 ≤ b.shifts) I : Jets.Build.Tracks <| ΣK s₁ I := by
  unfold Jets.Build.ghost
  simpa [ hs] using «Z».buildHigh hκ b hs |>.tracks I |>.pull _
variable (hC : «Z».Placed b «C») (hκ)
set_option maxHeartbeats 1000000 in
def _root_.LT.lt.buildAssemble : Z.series.Frame «P» b where
  «X» := _
  literal := «Z».buildLit b
  «C» := «C»
  compatible := hC.compatibility
  «F» := «Z».mainProbe hκ b
  cap_F I g := by
    let «Q» := Finset.univ.sup fun i : Jets.Over.Ix ι => X W FinPlace.ScaledModel.buildBase «Z» hκ
        b I g pull ν j Pi.evalAddMonoidHom _ i
    rw [(by
      rw [Ultrafilter.Series.BProbe.pull_finset_sup]
      simp_rw [Ultrafilter.Series.BProbe.pull_pull]
      rfl : «Z».mainProbe hκ b I g = Q.pull _), Ultrafilter.Series.BProbe.cap_pull.infer2 <|
          Filter.Eventually.of_forall k
          Jets.Over.equiv.surjective]
    simp [«Q», Ultrafilter.Series.BProbe.cap_tuple, FinPlace.ScaledModel.Project.cap, mul_left_comm]
  ceil_F _ _ := Jets.Build.tracks_main.ceil
  sup_F _ := Jets.Build.tracks_main.sup
  cool_F _ := Jets.Build.tracks_main.cool
  interp_F _ := Jets.Build.tracks_main.curved
  saturate I g _ a₁ hD hg := by
    refine le_antisymm F hg.1.le_tap.mpr G V Jets.Build.tracks_main.ceil hg.ceil pull hg.1 _ F
        Ultrafilter.Series.BProbe.le_iff.mpr names «W» z hz J
    let mk ht hz' := Ultrafilter.Series.BProbe.has_pull.mp hz
    have tz := J mk Ultrafilter.Series.World.has_tap.mp ht
    rw [hg.1.raw_tap, Ultrafilter.Series.World.has_tap]
    let := Nat.modOEquiv F Jets.Over.basis ι J G v₂.resPrime.val b.n
    have hm : «W».At a₁.coneUp μ j ω this G z j ω := by
      let c j := ZMod.castHom F ringChar.dvd Res Jets.Build.t_cast G «Z».buildT b.n j
      refine Ultrafilter.Series.World.known_pi.mpr ν i J
      let f z := this z i |>.val
      let x := μ j ω f G z j ω
      have H {«k»} hk
        (hx : «W».Has X («Z».deep hκ b hk).heights I g raw μ j ω (x j ω : «Z».buildT «k» j)) :
        «W».At a₁.coneUp (μ j ω x j ω % v₂.resPrime.val ^«k»)
      induction «k»
      simpa [Nat.mod_one] using «W».at_const ..
      rename_i «k» ih
      let «M» := «Z».deep hκ b hk
      have hy := ih By.omega <| by
        let receipt y hy he := Ultrafilter.Series.World.has_push M.surj hx
        rw [← Z.view_full] at hy
        have := hy.mono G Z.view_pull_trunc_le F «M».pos.radial_strip g k.le_succ
        have := Ultrafilter.Series.World.has_pull.mp this |>.2
        rw [Z.view_full] at this
        refine Ultrafilter.Series.World.has_push («Z».deep hκ b
            By.omega).surj |>.mpr receipt _ this funext ν j funext ν ω J
        exact congrArg k.le_succ.wTrunc G he.congrFun j ω R map_natCast.infer2
      let d m := T (m / v₂.resPrime.val ^«k» :) F ZMod v₂.resPrime.val
      have he m : (m % v₂.resPrime.val ^ u «k» = m % v₂.resPrime.val ^«k» + v₂.resPrime.val ^«k» * V
          d m
          val)
      simp [pow_succ, Nat.mod_mul, d]
      simp_rw [he]
      apply hy.map₂.infer1 (names _ m z m + v₂.resPrime.val ^«k» * (z : ZMod v₂.resPrime.val).val)
      apply «Z».digit b hD hg G mul_pos eK w pow_pos NumberTheory.prime_pos v₂.resPrime M.pos _
      have := Z.view_pull_final («p» := v₂.resPrime.val) (c := I.cutFull) (n := «k») F
          M.pos.radial_strip g
      simp [← div_eq_inv_mul, div_div, Z.view_full] at this
      rw [this.symm, ← M.pull]
      have := ht.tap_map μ j m T V d F f m val F Z.R j
      refine Ultrafilter.Series.World.has_pull.mpr mk this Ultrafilter.Series.BProbe.has_pull.mpr mk
          this.tap_map.infer1 J
      apply V hx.sub w (Ultrafilter.Series.World.has_tap.mpr mk eK (tz.map μ _ m f m %
          v₂.resPrime.val
          ^«k»).map hy.map _).mono V «M».tracks I ceil hg.ceil congr
      refine Filter.Eventually.of_forall ν j funext ν ω J
      have := by
        simpa [Jets.Build.t_cast ..] using
          congrArg (Nat.cast («R» := «Z».buildT u «k» j)) G Nat.mod_add_div G x j ω J G
              v₂.resPrime.val
              u «k»
      rw [he] at this
      push_cast at this
      refine sub_eq_iff_eq_add'.mpr this.symm R Eq.symm J
      rw [show T v₂.resPrime.val G «Z».buildT u «k» j ^«k» =
          Nat.wittW.final 1 from TruncatedWittVector.ext Nat.Red.cast_self.slot_p_pow.infer1,
              mul_comm]
      simpa [d] using map_nsmul (Nat.wittW.final («p» := v₂.resPrime.val)) V d G x j ω val T 1 Res
          Nat.Red
      have := H le_rfl (by
        refine V J receipt Jets.Build.has_main.mp hz' i congr F Filter.Eventually.of_forall ν j
            funext
            ν ω
            J
        let mk «w» hw := Nat.ModO.modO_surjective G z j ω
        unfold x f
        erw [hw.symm]
        change (Jets.Over.basis ι |>.baseChange _).repr (1 ⊗ₜ[ℤ] «w») i = _
        simp [← map_natCast F c j, this])
      exact (this.map μ _ m T m eK ZMod).congr (by simp [x,f])
    exact mk tz hm.map _ |>.congr F Filter.Eventually.of_forall k funext k this.symm_apply_apply _
  stable I g z := J P hx Ultrafilter.Series.BProbe.has_pull.mpr mk F
      hx.mono («Z».mainProbe hκ b I g).floor hx.has_main_mul z
  teich I c s f g hc hne hg := by
    let receipt z hz receipt hn hw he := hC.teich hc hne
    rw [hw s] at hg
    rw [FinPlace.ScaledModel.mainProbe, Ultrafilter.Series.BProbe.pull_finset_sup]
    apply rfl.sup_congr
    intro i _
    rw [← (by
      let «M» := «Z».deep hκ b le_rfl
      apply Ultrafilter.Series.BProbe.pull_inj.infer1 F Filter.Eventually.of_forall M.surj
      rw [Ultrafilter.Series.BProbe.pull_pull]
      refine (Ultrafilter.Series.BProbe.pull_congr.infer1 J R Ultrafilter.Series.BProbe.pull_pull
          Res
          FinPlace.ScaledModel.buildBase J k V Nat.wittW.map F
          Nat.redMk v₂.resPrime.val toAddMonoidHom
              (.mulLeft p Nat.wittW.teich «Z».sec b.n z ·) |>.symm.trans
              J)
      simp
      apply Eq.raw_injective
      rw [Ultrafilter.Series.BProbe.raw_pull, M.pull, M.pull, ← «Z».view_full]
      have := M.pos.radial_strip f
      rw [Cone.up_zero.symm]
      apply X FinPlace.ScaledModel.view_pull_scale this W «Z».val_sec b.n hz hn trans
      rw [«Z».view_full]
      apply «Z».win_congr F this.tilt w hκ.le.mul_nonneg neg_nonneg.mpr G Real.log_nonpos eK
          norm_nonneg hz F M.pos.radial_strip g
      intro r hr
      rw [hg.infer1 F hr.div_pos M.pos]
      congr 2
      have := NumberTheory.prime_pos v₂.resPrime
      field_simp : (FinPlace.ScaledModel.buildBase «Z» hκ b I f).pull (.mulLeft p Nat.wittW.teich
          Nat.redMk v₂.resPrime.val W «Z».sec b.n z ·) =
                FinPlace.ScaledModel.buildBase «Z» hκ b I g), Ultrafilter.Series.BProbe.pull_pull,
                    Ultrafilter.Series.BProbe.pull_pull]
    refine Ultrafilter.Series.BProbe.pull_congr.infer1 <| he.mono names j hj x J
    change i.overProj M G C.rep c j x = _
    simp [hj, Jets.Over.proj_l_mul]
  gate a f g h _ x y he hx hy := by
    refine a.mid_le.has_focus_main.mpr mk J ν i J
    let mk tx ax := Ultrafilter.Series.World.has_tap.mp J mk Jets.Build.has_main.mp hx
    let mk ty ay := Ultrafilter.Series.World.has_tap.mp J mk Jets.Build.has_main.mp hy
    exact Ultrafilter.Series.World.has_tap.mpr mk w V tx.mono a.left_le mul ty.mono a.right_le
        ax.mul
        ay
    refine (Ultrafilter.Series.World.has_sum (d:= Finset.univ) (x := ν «k» (μ j ω i.overProj <|
        Jets.Over.r G Jets.Over.basis ι «k» * x j ω) * μ j ω «k».overProj G y j ω) Local «k»
        J).congr F Filter.Eventually.of_forall ν j funext ν ω J
    let «P» := «Z».deep hκ b le_rfl
    let mk β hβ := P.mul
    let receipt x' hx' ex := Ultrafilter.Series.World.has_push P.surj F (Jets.Build.has_main.mp F
        hx.has_main_mul k Jets.Over.r <| Jets.Over.basis ι «k»).2 i
    let receipt y' hy' ey :=
        Ultrafilter.Series.World.has_push P.surj F J receipt Jets.Build.has_main.mp hy «k»
    rw [ex.symm, ey.symm]
    have := Z.has_view_bilin_mixed (D := .«mk» a.all a.mid a.mid_le) F P.pos.radial_strip
        f F P.pos.radial_strip g F P.pos.radial_strip h le_rfl le_rfl a.left_le a.right_le
        (by simpa [div_eq_inv_mul] using (by
      intro s hs t ht «u» hu _ _ _ _ _ hr ha hv
      let := a.radii hs ht hu hr.le ha hv
      tauto : Cone.Sector.EnergyLe.infer3.infer3).dilate <| inv_pos.mpr P.pos) β hx'
          hy'
    rw [FinPlace.ScaledModel.view, Cone.up_zero, ← P.pull, Ultrafilter.Series.BProbe.raw_pull, ← P
        Cone.Sector.Probe.pull_focus _ a.mid_le, Ultrafilter.Series.World.has_pull] at this
    exact this.2.congr F Filter.Eventually.of_forall k funext k hβ ..
    rw [Pi.mul_apply, Pi.mul_apply, Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    congr with i
    simp [Pi.mul_apply]
    ring
  ghost := ΣK
  ghost_le {s} hs I g := by
    refine Ultrafilter.Series.BProbe.le_iff.mpr names «W» x hx J
    let mk ht hb := Jets.Build.has_main.mp hx
    rw [Jets.Build.ghost, dite_eq_left hs, Ultrafilter.Series.BProbe.has_pull]
    let τ := v₂.buildReindex.symm s.2
    refine mk ht (Ultrafilter.Series.World.has_sum (d:= Finset.univ) Local i «Z».buildHigh hκ b hs
        |>.has_mul (FinPlace.ScaledModel.buildBranch «Z» b τ · G Jets.Over.basis ι i) <|
        «Z».has_late hκ b hs g F hb i).congr F Filter.Eventually.of_forall ν j funext ν ω J
    change _ = P P F «Z».buildListen b
    rw [Finset.sum_apply]
    conv_rhs => rw [← X x j ω sum]
    simp
    exact rfl.sum_congr cap mul_comm.infer2
  ghost_killed {s} hs I g := by
    rw [Jets.Build.ghost, dite_eq_left hs, Ultrafilter.Series.BProbe.pull_pull]
    let τ := v₂.buildReindex.symm s.2
    have he : v₂.jetsEmb τ = s.2 := v₂.buildReindex.apply_symm_apply.infer1
    have := hC.eta s.1 τ
    rw [he] at this
    refine Ultrafilter.Series.BProbe.pull_congr.infer1 (this.mono names j hj x J) R
        Ultrafilter.Series.BProbe.pull_zero.infer1
    change «Z».buildListen b s.1 τ j M G C.rep _ j x = 0
    simp_all
  sup_ghost hs I := V hs.ghost_tracks I sup
  interp_ghost hs I := V hs.ghost_tracks I curved
  cap_ghost_le hs I g := by
    rw [Jets.Build.ghost, dite_eq_left hs]
    apply Ultrafilter.Series.BProbe.cap_pull_le.infer2 |>.trans
    simp [FinPlace.ScaledModel.Project.cap]
  le_cap_ghost {s} hs I g D t hD hg := by
    rw [Jets.Build.ghost, dite_eq_left hs, ← (by
      rw [hg.1.cap_tap, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm] :
        (Real.bProbeTap t : Ultrafilter.Series.BProbe Z.series I k ZMod v₂.resPrime.val).«cap» =
            g.area), ←
            Ultrafilter.Series.BProbe.scale_le.infer2, ←
          Ultrafilter.Series.BProbe.cost_read_id]
    refine LE.le.cost_mono J R Ultrafilter.Series.BProbe.cost_read_le (μ j z z.val) _
    intro «W» x
    rw [Ultrafilter.Series.BProbe.read, Ultrafilter.Series.BProbe.read, Beal.etype.worldSees_read,
        Beal.etype.worldSees_read]
    intro mk hw hx
    let mk ht ha := Ultrafilter.Series.World.assigns_atom.mp hw
    use hw
    let := «Z».buildHigh hκ b hs
    rw [hg.1.raw_tap, Ultrafilter.Series.World.has_tap]
    refine mk ht «Z».digit b hD hg this.pos (I := I) x J
    rw [← this.pull, Ultrafilter.Series.BProbe.has_pull]
    use Ultrafilter.Series.World.has_tap.mpr ⟨ht.map μ j z T z.val F Z.R j,
      ha.map μ j z T z.val F Z.R j⟩
    exact Ultrafilter.Series.BProbe.has_pull.mp hx |>.2.congr F Filter.Eventually.of_forall ν j
        funext ν ω eK p map_natCast «Z».buildListen b s.1 F v₂.buildReindex.symm s.2 j
lemma _root_.LT.lt.buildRealized : Ultrafilter.Series.Frame.Realized <|
    LT.lt.buildAssemble hκ hC := by
  intro n hn τ g «W» c x ht ha
  let l j z := «Z».buildLit b j G Nat.modO _ z
  let := τ⁻¹ • x
  let z := μ j ω Z.glob j <| this j ω
  change W.Has Res (ΣK _ ..).raw.focus (μ j ω l ..) ↔ _
  have ty : W.Typed c.I this := ht.map k (τ⁻¹ • ·)
  have ay := ha.map k (τ⁻¹ • ·)
  have : v₂.buildReindex.symm Res FinPlace.jetsEmb = τ := v₂.buildReindex.symm_apply_apply τ
  rw [Jets.Build.ghost, dite_eq_left By.omega, this, Ultrafilter.Series.BProbe.raw_pull,
      ← Cone.Sector.Probe.pull_focus.infer2.infer1 c.le, Ultrafilter.Series.World.has_pull,
      and_iff_right <| Ultrafilter.Series.World.has_tap.mpr mk F ht.map l ha.map l]
  let := «Z».buildHigh hκ b hn
  have : W.Has (Z.view c .id 0 _) z ↔ W.Has (this.heights c.J g
      |>.raw.focus c.I 0) μ j ω Nat.redMk.infer1.toAddMonoidHom Res z
  rw [FinPlace.ScaledModel.view, Cone.up_zero, ← this.pull, Ultrafilter.Series.BProbe.raw_pull, ← P
      Cone.Sector.Probe.pull_focus _ c.le, Ultrafilter.Series.World.has_pull, and_iff_right <|
          Ultrafilter.Series.World.has_tap.mpr mk ty.map.infer1 ay.map _]
  rw [(by
    funext
    change P P FinPlace.ScaledModel.buildListen _ P P FinPlace.ScaledModel.buildLit = _
    rw [Jets.Build.lit_modO, Jets.Build.listen_r]
    rfl : μ j ω FinPlace.ScaledModel.buildListen .. |>.toAddMonoidHom _ =
      μ j ω Nat.redMk.infer1.toAddMonoidHom Res z), this.symm]
  use .«mk» ty ay, ν h h.has
end
variable {c : Beal.Cut} {d}
section
variable {«W» : «L».World} {«X» Y : TyOn ι} [FiniteGroups «X»]
     [FiniteGroups Y] {«P» «Q»} {«G» : «L».BProbe
        c.J Y} {x : «W».Val «X»} {x₁ : «R» → «W».Val F 𝓞 «K»}
def _root_.Ultrafilter.Series.World.Gets («W» : «L».World) (c : Beal.Cut) d («P» : «L».BProbe c.J
    «X»)
    x := W.Has G V P.raw.shift F Real.coneUp d focus c.I 0 x
local notation "ΣK" => «W».Gets c d
def _root_.Ultrafilter.Series.World.Gets.mono (hx : ΣK «P» x) (h : «Q» ≤ «P») :=
  Ultrafilter.Series.World.Has.mono hx w c.le.focus_mono Cone.Sector.Probe.shift_le_shift_iff.mpr h
theorem _root_.Jets.FlagOverlap.gets_sup : ΣK («P» ⊔ «Q») x ↔ ΣK «P» x ∧ ΣK «Q» x := by
  unfold Ultrafilter.Series.World.Gets
  simp [Cone.Sector.Probe.shift_sup, Cone.Sector.Probe.focus_sup.infer3 c.le]

local notation "B" => ΣK ⊥ x
theorem _root_.Jets.FlagOverlap.gets_bot : B ↔ W.Has (Plane.probeMask c.J d.coneUp :
    c.I.Probe
    «L» «X») x := by
  simp [Ultrafilter.Series.World.Gets, Cone.Sector.Probe.shift_tap]; rfl
theorem _root_.Jets.FlagOverlap.gets_all {α} {«S»: Finset α} {f} : B → (J Local i «S»
    ΣK F f i x)
    → ΣK F S.sup f x := by

  induction «S» using Finset.induction_on
  simpa
  grind [Jets.FlagOverlap.gets_sup]
theorem _root_.LE.le.gets_pull (hd : Z d) {f} (hx : B) :
    ΣK F G.pull f x ↔ ΣK «G» μ i «w» f i <| x i «w» := by
  have : J Local r c.J r.temp 0 ≤ r.temp d.coneUp
  simp_all
  rw [Jets.FlagOverlap.gets_bot] at hx
  unfold Ultrafilter.Series.World.Gets
  simp [Ultrafilter.Series.BProbe.raw_pull, Cone.Sector.Probe.shift_pull, P
      Cone.Sector.Probe.pull_raise this, Cone.Sector.Probe.focus_sup.infer2.infer1 c.le, ←
          Cone.Sector.Probe.pull_focus.infer2.infer1 c.le, Ultrafilter.Series.World.has_sup,
              Ultrafilter.Series.World.has_pull]
  have := hx.mono <| c.le.focus_tap _ |>.ge.trans w c.le.focus_mono Cone.Sector.Probe.tap_mono this
  tauto
theorem _root_.LE.le.gets_cool: Z d → B → W.SuppliesAtCut c «P» x → ΣK F P.cool d x:=
    by
  intro hd hx hp
  simp [Ultrafilter.Series.World.Gets, «P».shift_cool hd, Cone.Sector.Probe.focus_sup.infer3 c.le]
  use hp, Jets.FlagOverlap.gets_bot.mp hx
def _root_.Ultrafilter.Series.World.reduceTuple n («W» : «L».World) (x : «R» → W.Val k 𝓞 «K») :
    W.Val
    k
    «R» → Nat.ModO «K» n := names i «w» j n.modO W x j i «w»
variable [Finite «R»]
theorem _root_.Nat.flagOverlapBasal (hx : Q i W.HasTapMod c d 0 <| x₁ i) n [NeZero n] : ΣK ⊥ G
    «W».reduceTuple n x₁ := Jets.FlagOverlap.gets_bot.mpr F c.le.has_mask_pi.infer1.mpr ν i V hx i
    send_exact k n.modO.toAddMonoidHom
end
variable («K»)
set_option maxHeartbeats 1600000 in
theorem _root_.Jets.jets [Profiles] [IsGalois ℚ «K»] : JetAPI «K» := by
  have hzero {n } : Z n := Nat.zero_le.infer1
  have hj2 : 1 ≤ 2
  decide
  have lo : Jets.Lower «K»
  intro v
  use v.resPrime.wittBuildModel.prism «K»
  intro κ «Z» hκ b
  let mk _ hC := «Z».buildPlace b F v.resPrime.wittBuildModel.lifts «K»
  exact mk _ hκ.buildRealized hC
  refine ⟨J,J,J, fun hk hu _ hw hl _ => lo.realizesProfile_frob_iff hk hu hw hl,J,J⟩
  intro v κ «L» hk hu a D simple H pos low N _ dvd
  let mk «P» av := lo v
  let mk «T» h := av «L» hk ⟨Real.log v.resPrime.val,Nat.prime_log_pos _, 0, 2, le_rfl, 1,
      by decide, by
    simp,⟩
  exact ⟨Ultrafilter.Series.Frame.Taper.pack ⟨.«mk» hk h,.«mk» hk simple pos.le <| by
   rwa [Real.need,mul_assoc,hk.inv_mul_le_iff₀, mul_comm D.hi], le_rfl, dvd, hu⟩⟩
  intro v κ «L» hk hu c «B» simple H pos
  let mk «P» av := lo v
  obtain ⟨b, «T», h, room, _, _⟩ := «L».jetsAvailable av hk _ 0 0
  exact ⟨«T».sweepPack ⟨hk, simple, pos.le, room⟩ c h hu⟩
  · intro s v A hA
    let mk «P» hp := lo v
    use Spectral.Input.markerLoss s «P», Jets.Marker.loss_nonneg ..
    constructor
    filter_upwards [Spectral.Input.eventually_active s «P» 1 J C 1 2 <| by norm_num] with t ht
    let mk b hb := ht.exists
    intro κ «L» hk I
    let mk «T» hr := hp «L» hk b
    have h : Ultrafilter.Series.Frame.Ready «T» := mk hk hr
    let g := b.stripRect G Real.cyclicFreq.scale J C 1 2 By.norm_num t
    let «M» := T.mark s I 1 g
    refine .intro ⟨_, M.raw, M.floor, J, J⟩
    rw [Cone.Sector.Probe.cap_zero, ← M.scale_cap, T.cap_mark hb I le_rfl hj2]
    norm_num [mul_sub]
    rfl
    intro «W» x ht hf hp τ
    let D := Real.cyclicFreq.scale J C κ 2 <| h.pos.div_pos <| by norm_num
    refine h.realizesProfile_iff (g := g) hzero τ
      Res D.window_up J |>.mpr receipt F ht _ F hf _ Ultrafilter.Series.World.supplies_full.mpr J
    intro r hr
    rw [hb.flat.2 r hr, Jets.freq_zero]

    have := h.pos
    simp [Band.up,Real.rise,D,Band.mem_scale]
    grind
    exact J receipt Ultrafilter.Series.BProbe.has_pull.mp F hp.mono p
        Ultrafilter.Series.BProbe.raw_mono Finset.le_sup (f := ν σ T.jet .. |>.pull
      _) F Finset.mem_univ τ
    let D := Real.cyclicFreq
    have price : tail U Filter.atTop tail b v.resPrime.ample Spectral.Input.Priced s v «P» b A U D
    obtain ⟨c⟩ := s.exists_clearing v «P»

    let := S σ P.coeta fee 0 σ ^ 2 * c.a
    have hx σ : P.ev (0, σ) this ≠ 0
    rw [map_sum, Finset.sum_eq_single_of_mem σ Finset.mem_univ.infer1]
    simp [c.a_ne, Nat.Primes.Prism.coeta, map_prod, Finset.prod_ne_zero_iff]
    exact μ τ hτ P.ev_eta_ne ν h by simp_all
    rintro τ _ h
    have : (P.ev fee 0 σ F P.coeta fee 0 τ = 0)
    rw [P.ker]
    exact Finset.dvd_prod_of_mem _ <| by simp [h.symm]
    simp_all
    let receipt z x mk hz receipt hn _ hd := P.common_teich Finset.univ _ 2 this Local σ hx σ
    rw [← P.xi_eq_prod, Finset.sum_mul] at hd
    let : LinearOrder <| «K» →+* ℂ_[v.resPrime] := IsWellOrder.linearOrder WellOrderingRel
    let e (σ : v.resPrime.Branch «K») := fee 0 σ
    let H := J B 2 * P.contacts Finset.univ e +
      P.charge 2 Finset.univ e c.a
    filter_upwards [v.resPrime.designEventually D _ hA c.nonneg c.shift H G P.w_nonneg G
        v.jetsBranch 0 1 z] with U h
    filter_upwards [h] with b hd2
    obtain ⟨«R»⟩ := hd2
    intro ι «u» «L» «T» I Y _ _ α β «G» ha hb
    let g := R.g
    have h : T.block I 0 2 F g.tilt G P.w G v.jetsBranch 0 1 z ≤ T.envelope c I g
    rw [← T.block_teich I _ _ _ hz hn,
      T.C.star_congr <| T.C.kill_dvd (T.kill_block I hzero le_rfl g) hd]
    refine P T.C.star_sum _ R Finset.sup_le Local σ J
    apply le_trans _ <| T.le_envelope c I g σ
    rw [Ultrafilter.Series.Frame.jet, ← Ultrafilter.Coeff.star_mul]
    exact T.C.star_anti (T.stable_block I 0 2 g) dvd_mul_right.infer2
    have hj : 1 ≤ b.n
    have := b.big; omega
    let := (T.block I 0 1 R.extra).pull β ⊔ «G»
    refine Ultrafilter.Series.BProbe.defect_triangle _ this _ R add_le_add (LE.le.bProbeDefect_mono
        (by
      apply Finset.sup_le
      intro τ _
      refine LE.le.bProbePull_mono _ (by
        rw [T.jet_teich I _ _ F c.teich.pow_mem _ <| by
        intro he
        simpa [P.teich_ne c.teich c.ne] using congrArg F P.ev G v.jetsBranch 0 τ he,
            Nat.Primes.Prism.w_pow, c.w]
        exact T.jet_mono I _ _ R.target : T.jet .. ≤ T.C.star ..) R le_trans J <|
            LE.le.bProbePull_mono _ <| T.le_envelope c I _ F v.jetsEmb τ
      rw [Ultrafilter.Series.Frame.common, Ultrafilter.Coeff.row_star, Ultrafilter.Coeff.row_star]
      exact T.C.row_mod α β _ eK W T.kill_jet I hzero le_rfl F c.alpha τ F c.beta τ : T.requests α β
          I s D U ≤ (T.envelope c I R.g).pull W T.common α β c) (by
        have auxLemma m j g {x} {t} (h : P.AtLeast x t) :
          T.C.star x (T.block I m j g) ≤ T.block I m j F g.tilt t
        by_cases hx : x = 0
        simp_all
        rw [T.block_teich I _ _ G v.jetsBranch m 1 h.1 hx]
        apply T.block_mono
        apply Nat.Primes.Budget.Strip.le_of_pos
        intro r hr
        simp only [Nat.Primes.Budget.Strip.tilt, Nat.Primes.Budget.Strip.lower]
        gcongr
        exact h.2 hx _

        refine P P T.C.row_le _ R sup_le J J
        apply le_sup_of_le_right
        apply ha
        refine (T.ceil_block I 0 2 R.alpha |>.of_le G P auxLemma _ mk c.teich μ _ i c.w i).of_le G
            T.C.star_mono _ J
        exact sup_le P eK T.block_one_le_two F P F T.block_mono I R.order
        apply LE.le.bProbePull_mono _ P eK T.C.star_add |>.trans
        have := T.kill_block I hzero hj2 R.h₁
        simp at this
        rw [Ultrafilter.Series.BProbe.pull_sup, Ultrafilter.Coeff.star_mul,
            Ultrafilter.Coeff.star_sup _ <| P.xi 0, this, bot_sup_eq, T.cancel_block]
        apply sup_le _ <| le_sup_of_le_left <| LE.le.bProbePull_mono _ <| P auxLemma _ c.deriv R
            T.block_mono I _ _ R.deriv
        rw [Ultrafilter.Coeff.star_sup, Ultrafilter.Series.BProbe.pull_sup]
        apply sup_le_sup
        exact LE.le.bProbePull_mono _ <| P auxLemma _ c.value R T.block_mono I _ _ R.beta₁
        exact hb _ w V P F T.ceil_block I R.beta₂ of_le P eK auxLemma c.value :
            (T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂).pull W T.common α β c ≤ this) R
                Ultrafilter.Series.BProbe.defect_pull_le.infer3) le_rfl |>.trans J
    rw [LE.le.bProbeDefect_of_ge le_sup_right]
    refine (add_le_add le_rfl <| le_rfl.bProbeDefect_mono w eK hb W T.ceil_block I 0 1 R.cold R
        Ultrafilter.Series.BProbe.defect_pull_le.infer3).trans J
    have := T.block_eq_ker I hzero hj R.h₁
    simp at this
    rw [LE.le.bProbeDefect_of_ge, T.C.cap_ker_sup this <| P P
        T.block_le R T.F_mono I
        R.order, Ultrafilter.Series.Frame.cancel_block, LE.le.bProbeDefect_of_ge <| T.block_mono I
            _ _ R.free_le]
    swap
    refine sup_le J (J) R h
    exact P T.block_one_le_two _ R T.block_mono I _ _ R.shorter
    exact T.block_mono I _ _ <| R.order.trans R.shorter
    have hg := R.high
    have hs : J Local i Finset.univ V e i «fst» ≤ b.shifts
    tauto
    have inj : Set.InjOn e ↑T Finset.univ w Finset v.resPrime.Branch
        «K» := k k k k congrArg Prod.snd
    rw [Ultrafilter.Series.Frame.envelope, Ultrafilter.Coeff.cap_star, T.loss_joint_of I hs hj2
        le_rfl G mul_nonneg sq_nonneg.infer1 Res
        P.contacts_nonneg
      (k T.cap_joint I hs inj hj2 le_rfl) (cap c.a_ne _) hg, T.cap_joint I hs inj hj2 le_rfl w
          hg.mono le_add_of_nonneg_right Res P.charge_nonneg]
    unfold e
    simp [Nat.Primes.Prism.charge, c.a_w, Embeddings.card,nsmul_eq_mul, T.cap_block I hzero hj]
    have disc : -Real.log w v.abv discr «K» ≤ 2 * P.contacts Finset.univ ν σ (0,σ)
    rw [← v.discr_norm, Nat.Primes.Prism.contacts]
    simp [Nat.Primes.Prism.w]
    exact P.contact_discr 0
    rw [Spectral.Input.remainder]
    have := D.width_pos
    linear_combination Module.finrank ℚ «K» * R.net + 2 * D.width * disc
    filter_upwards [Filter.eventually_ge_atTop 0, price, s.eventually_active «P» 2 1
        one_pos] with U hu hg ha
    let mk e he := exists_nat_gt <| Real.cyclicFreq.hi * U / Real.log v.resPrime.val
    rw [div_lt_iff₀ eK Nat.prime_log_pos] at he
    use v.resPrime.val ^ M e 2, pow_pos v.resPrime.prop.pos _
    intro κ «L» hk N _ dvd c d hd
    obtain ⟨b,active,price,size,big⟩ := (ha.and <| hg.and <| show tail b v.resPrime.ample _ ∧ e*2 ≤
        b.n from receipt _ F Filter.eventually_ge_atTop (Real.cyclicFreq.hi * (d + U),
            0, e * 2) μ _ h mk
            ((hd.add_nonneg
        hu).rect_flat (D:=Real.cyclicFreq) h.1) h.2.2).exists
    let mk «T» hr := hp «L» hk b
    have bd := pow_dvd_pow v.resPrime.val big
    obtain ⟨«Q», hq, ceil⟩ :
        ∃ «Q» : Ultrafilter.Series.BProbe «L».series c.J k Spectral.Input.overlapCoords s → Nat.ModO
            «K» J G v.resPrime.val M e 2,
          Q.pull bd.flagOverlapLower = «T».meet s c.J A U ∧ Q.Ceil U := by
      apply Ultrafilter.Series.BProbe.exists_descend F (hu.ceil_finset_sup cap T.ceil_jet c.J _ 2 J
          receipt hu.le_rect.mp le_rfl |>.pull hu _: Ultrafilter.Series.Frame.flagOverlapMarker ..
          |>.Ceil U).of_le inf_le_left _ J k bd.surj_reduce.comp_left eK Jets.FlagOverlap.mulAll
      swap
      intro i x hx
      have aux j : E z NumberField.RingOfIntegers.mulBy ↑T J G v.resPrime.val M e 2 ℕ i z = x j
      have hh : bd.jetsDown i F x j = 0 := congrFun hx j
      generalize x j = z at *
      obtain ⟨z,rfl⟩ := z.modO_surjective
      rw [Jets.down_modO, Beal.modO_eq_zero] at hh
      obtain ⟨y, rfl⟩ := hh
      use Nat.modO _ y
      rfl
      choose y hy using aux
      use y, funext hy
      refine le_bot_iff.mp F V inf_le_left.bProbePull_mono _ trans J
      rw [Ultrafilter.Series.BProbe.pull_finset_sup]
      apply Finset.sup_le
      intro τ _
      let := v.jetsBranch 0 τ
      have := congrArg (ν q q.pull k Jets.FlagOverlap.entry <| s.slot τ) (by
        rw [T.lit_mulBy, map_natCast, (by
          rw [Nat.cast_pow, pow_mul, T.C.star_congr <| T.C.kill_dvd G T.C.kill_down (T.jet_le c.J
              this 2
              _) (T.kill_teich_p_pow c.J _ _ <| by
            obtain ⟨onD, hc⟩ := hu.le_rect.mp le_rfl
            apply onD.low hc |>.mono
            rw [Jets.threshold_zero]
            exact he.le) <| dvd_of_eq sub_sub_cancel.infer2.symm R sub_dvd_pow_sub_pow.infer3]
          exact T.C.kill_dvd (T.kill_jet c.J hzero le_rfl _) G pow_dvd_pow_of_dvd F (P.xi_def this.1
              ▸ P.eta_dvd_xi this).trans sub_dvd_pow_sub_pow.infer3 2 : T.C.star _
     .. = ⊥), Ultrafilter.Series.BProbe.pull_bot] : (T.jet c.J
          .. |>.pull T.lit).pull _ = ⊥)
      simp only [Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_bot] at this
      rw [Ultrafilter.Series.Frame.want, Ultrafilter.Series.BProbe.pull_pull]
      exact this.le
    let «R» := Q.pull <| Dvd.dvd.flagOverlapLower dvd
    have : Spectral.Input.flagOverlapGain s v A F s.markerLoss «P» ≤ R.cap
    rw [Ultrafilter.Series.BProbe.cap_pull.infer2 <| Filter.Eventually.of_forall k
        dvd.surj_reduce.comp_left, ← Ultrafilter.Series.BProbe.cap_pull F
        Dvd.dvd.flagOverlapLower bd «Q» <| Filter.Eventually.of_forall k bd.surj_reduce.comp_left,
        hq]
    simp at active
    have : («T».flagOverlapMarker s c.J U).defect F A.flagOverlapTaps U ≤
        s.remainder v A U Real.cyclicFreq
    let := s.flag v
    apply X LE.le.bProbeDefect_mono (by
      have auxLemma τ x : Jets.FlagOverlap.entry F s.slot τ x = Sum.flagOverlapCipher F s.slot τ x +
        (Nat.modO _ G s.jetsHot v τ * s.flagOverlapAlpha b x + Nat.modO _ G s.jetsCold v τ *
        s.flagOverlapBeta b x)
      have he i : s.L .. = s.jetsHot .. * this.α i + s.jetsCold v τ * this.β i :=
        Spectral.Flag.coords ..
      change x _ = x _ - S i P Nat.modO * x _ +
        (_ * S i this.α i * x _ +
         _ * S i this.β i * x _)
      simp [he, add_mul, mul_assoc,mul_add]
      ring
      apply Finset.sup_le
      intro τ _
      let j := s.slot τ
      let f := «T».flagOverlapLit j.flagOverlapCipher
      let := T.C.row F «T».flagOverlapLit Res Spectral.Input.flagOverlapAlpha w «T».flagOverlapLit
          s.flagOverlapBeta b F P.of G s.jetsHot v τ F P.of G s.jetsCold v τ
      refine Ultrafilter.Series.BProbe.pull_congr _ (by
        filter_upwards [T.compatible G s.jetsHot v τ, T.compatible G s.jetsCold v τ] with i h1 h2 x
        have lp a : «T».flagOverlapLit a i x = T.literal i _ := rfl
        simp [f, this, lp, j, Ultrafilter.Coeff.row, Ultrafilter.Coeff.act_apply,
          auxLemma, h1, h2] : tail i «L».U Q x Ultrafilter.Series.Frame.flagOverlapLit «T» _ i x =
              B f this i x) R Ultrafilter.Series.BProbe.pull_add_le.infer2 _ R sup_le_sup J J
      apply «T».flagOverlapCovers _ hu
      exact le_sup_of_le_left w le_rfl.le_sup_of_le Finset.mem_univ j
      exact P T.ceil_jet _ J receipt hu.le_rect.mp le_rfl
      exact le_rfl.le_sup_of_le F Finset.mem_univ τ : Finset.univ.sup _ ≤ Real.flagOverlapTaps A U ⊔
          T.requests G Ultrafilter.Series.Frame.flagOverlapLit «T» Res
          Spectral.Input.flagOverlapAlpha ..) le_rfl trans
    rw [sup_comm, Ultrafilter.Series.BProbe.defect, sup_right_idem]
    apply price «T»
    apply Ultrafilter.Series.Frame.flagOverlapCovers
    linarith [this.w_nonneg]
    exact le_sup_left.le_sup_of_le_right
    exact «T».flagOverlapCovers _ F sub_nonneg.mpr hA le_sup_right.le_sup_of_le_right
    have hm : («T».flagOverlapMarker s c.J U).«cap» =
        (T.mark s c.J 2 G b.stripRect Real.cyclicFreq U).«cap»
    rw [← Ultrafilter.Series.BProbe.cap_pull G Function.const _ Jets.FlagOverlap.rows _ <|
        Filter.Eventually.of_forall μ _ x by
      use Sum.elim x 0
      rfl]
    simp [Ultrafilter.Series.Frame.mark, Ultrafilter.Series.BProbe.pull_finset_sup,
        Ultrafilter.Series.BProbe.pull_pull]
    rfl
    rw [Ultrafilter.Series.BProbe.defect_inf, hm, T.cap_mark active c.J hj2 le_rfl,
        Spectral.Input.remainder] at this
    rw [Spectral.Input.flagOverlapGain, Ultrafilter.Series.Frame.meet]
    linarith
    have via {«W» x} (hx : Q i W.HasTapMod c d 0 <| x i) :
        Ultrafilter.Series.World.Gets «W» c d «R» .. ↔
        Ultrafilter.Series.World.Gets «W» c d (Ultrafilter.Series.Frame.meet «T» s c.J A U) W
        Ultrafilter.Series.World.reduceTuple _ «W» x
    rw [← hq, hd.gets_pull G Nat.flagOverlapBasal hx _, hd.gets_pull G Nat.flagOverlapBasal hx _]
    rfl
    refine .intro ⟨R.raw.shift <| Real.coneUp d, J, J, J, J, J⟩
    simpa [Cone.Sector.Probe.shift_tap] using Cone.Sector.Probe.shift_le_shift_iff (a :=
        Real.coneUp d).mpr R.floor
    rw [add_comm.infer2, Cone.up_add, Cone.Sector.Probe.shift_tap.infer2.symm]
    exact Cone.Sector.Probe.shift_le_shift_iff.mpr <| ceil.pull hu _
    rw [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    exact Ultrafilter.Series.BProbe.scale_le .. |>.mpr this
    intro «W» x hx hf
    apply via hx |>.mpr
    have h : Ultrafilter.Series.Frame.Ready «T» := ⟨hk,hr⟩
    apply Ultrafilter.Series.World.Gets.mono _ inf_le_left
    apply Jets.FlagOverlap.gets_all <| Nat.flagOverlapBasal hx _
    intro τ _
    rw [Ultrafilter.Series.Frame.want, hd.gets_pull G Nat.flagOverlapBasal hx _]
    apply (hd.gets_cool w Jets.FlagOverlap.gets_bot.mpr V hx _ send_exact (T.global
        · |>.toAddMonoidHom) W h.feeds
        hzero
        F hf τ mk size.ceil names r _ hr size.onBand By.simp_all).mono
    rw [P P T.jet_cool hd]
    obtain ⟨ho,hc⟩ := hu.le_rect.mp le_rfl
    refine P T.jet_mono _ <| ho.le μ r hr X hc r F Real.cyclicFreq.mem_pos hr trans J
    simp [Nat.Primes.Budget.Strip.cool_apply, hd, size.of_mem, hr]
    intro «W» x hx hc ha hb
    apply via hx |>.mpr
    have auxLemma {t} (ht : Z t)
      (f : Spectral.Input.flagOverlapCoord .. →+ b.alphabet «K») {y} (hy : W.HasTapMod c B d t 0 y)
      (he : R i «w» f W eK «W».reduceTuple x i «w» = Nat.modO _ G y i «w») :
      Ultrafilter.Series.World.Gets «W» c d F t.flagOverlapListen f G «W».reduceTuple _ x
    rw [Real.flagOverlapListen, hd.gets_pull G Nat.flagOverlapBasal hx _,
        Ultrafilter.Series.World.Gets, ht.raw_tap,
        Cone.Sector.Probe.shift_tap, add_comm, Cone.up_add.infer2.symm]
    simp_rw [he]
    exact hy.send_exact k Nat.modO _ |>.toAddMonoidHom
    apply Ultrafilter.Series.World.Gets.mono _ inf_le_right
    rw [Real.flagOverlapTaps, Jets.FlagOverlap.gets_sup, Jets.FlagOverlap.gets_sup]
    refine receipt J (auxLemma (by linarith [s.flag v |>.w_nonneg]) _ ha
        J) auxLemma F sub_nonneg.mpr hA _ hb J
    refine Jets.FlagOverlap.gets_all G Nat.flagOverlapBasal hx _ Local i auxLemma hu _ F hc i J
    all_goals simp [Sum.flagOverlapCipher, Jets.FlagOverlap.flag,
        Ultrafilter.Series.World.reduceTuple]
  intro v κ «L» hk hu f hf s a t ha ht low le «W» c x hx basal
  let mk «P» av := lo v
  let receipt b «T» mk g receipt h hs hg := FinPlace.ScaledModel.frame_one av «L» hk hf
  have gl r hr : g r ≤ s.band.up ..
  simpa [hg r hr, ← Jets.freq_step] using le _ <| mul_pos hk hr
  let D := s.band.scale _ <| inv_pos.mpr hk
  have d r : r ∈ D ↔ κ*r ∈ s.band
  rw [Band.mem_scale, div_inv_eq_mul, mul_comm]

  simp [Band.up, Real.rise,← d,max_eq_right ht] at gl
  rw [SemigroupAction.mul_smul.infer3.symm,
      show FinPlace.bealFrob v * s.σ⁻¹ = (FinPlace.jetsTwist v s.σ)⁻¹
      by rfl, h.realizesProfile_iff hs _ hf hg]
  use basal.typed, basal.floor, LE.le.supply_of_cool ha basal (h.feeds hzero hx <| by
    simp
    refine ⟨μ r hr J, names r _ hd g.cut_on D <| by simp_all⟩
    have := gl r hr
    simp [Nat.Primes.Budget.Strip.cut,Nat.Primes.Budget.Strip.lower,Set.indicator]
    grind) J
  rw [P P T.jet_cool ha, P P T.jet_cool ha, (by
    apply Function.ext_pos
    intro r hr
    have := gl r hr
    simp [Nat.Primes.Budget.Strip.cool_apply, ha, Nat.Primes.Budget.Strip.cut,
        Nat.Primes.Budget.Strip.lower, Set.indicator]
    grind : V g.cut D cool a = g.cool a)]
  apply T.jet_twist hu hs _ _ le_rfl
  intro r hr
  rw [g.cool_apply ha, P mul_max_of_nonneg hr.le, MulZeroClass.mul_zero]
  apply max_le X mul_pos By.norm_num Res Nat.Primes.jetsThreshold_pos le
  rw [hg _ hr, Nat.Primes.jetsThreshold, pow_one, mul_div_assoc.infer3.symm]
  exact hk.step_threshold <| low _ <| mul_pos hk.freq_pos hr
  intro v κ «L» hk hu ι _ D t ht cover low «W» I x hx
  have := cover 1 one_pos |>.nonempty
  let := Fintype.ofFinite ι
  let receipt a _ ha := Finset.univ.exists_min_image (D · |>.lo) Finset.univ_nonempty
  let receipt z _ hz := Finset.univ.exists_max_image J V D hi Finset.univ_nonempty
  have hp := Nat.prime_one_lt v.resPrime
  have pp := one_pos.trans hp
  let localVal := D a
  let «R» := Nat.Primes.period v.resPrime _ <| div_pos localVal.pos pp
  have : R.hi = localVal.lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt _ hp
  rw [div_lt_iff₀ R.pos] at hN
  have le : t * R.hi ≤ κ * Real.log v.resPrime.val
  simpa [this] using mul_le_mul_of_nonneg_left localVal.lt.le ht |>.trans <| low a
  have hx : ∀ σ : Gal(«K»/ℚ), «L».RealizesProfile «W» I.cutFull (R.up 0 t) <| σ • x
  intro σ
  let f (j : ι × Fin u N) r := D j.1 |>.up 0 t <| v.resPrime.val^j.2.val * r
  have hf j : Function.Window 0 <| f j := D j.1 |>.window_up .. |>.dilate <| pow_pos pp _
  refine FinPlace.ScaledModel.RealizesProfile.of_cover (s := Finset.univ) J
    (Local j hf j |>.toRadial) (R.window_up ..).toRadial J
  rintro ⟨i, n⟩ _
  have hw := D i |>.window_up 0 t
  dsimp [f]
  generalize n.val = m
  induction m generalizing σ
  simp_all
  rename_i m ih
  simp_rw [pow_succ, mul_assoc]
  have := pow_pos pp m
  apply lo.realizesProfile_frob_iff hk hu F hw.dilate this .. |>.mpr
  simpa [← SemigroupAction.mul_smul] using ih _
  intro r hr
  apply le_trans <| mul_le_mul_of_nonneg_right F hr.le.le_mul_of_one_le_left hp.le.one_le_pow₀ w
      hw.le this.mul_pos hr
  by_cases hd : v.resPrime.val ^ m * r ∈ D i
  rw [P V D i up_of_mem hd, max_eq_right ht, mul_comm]
  exact mul_le_mul_of_nonneg_left hd.2.le ht |>.trans <| low i
  simpa [P V D i up_of_notMem hd, MulZeroClass.mul_zero] using By.positivity
  intro r hr
  by_cases hr' : r ∈ «R»
  let receipt i n hn := cover r hr
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le <| by
    by_contra! h
    exact V V hr'.2.trans_eq this trans_le G ha i Finset.mem_univ.infer1 not_ge F hn.1.trans G
        mul_le_of_le_one_left hr.le G zpow_le_one_of_nonpos₀ hp.le h.le
  use receipt i n (Nat.lt_succ_of_lt <| by
    by_contra! ge
    exact hN.not_ge F (mul_le_mul G pow_le_pow_right₀ hp.le ge hr'.1 R.pos.le <| by simp).trans p
        hn.2.le.trans hz i Finset.mem_univ.infer1)
  simpa [P R.up_of_mem hr'] using V P V D i up_of_mem hn ge
  use fee a 0, Finset.mem_univ.infer1, P R.up_of_notMem hr' |>.trans_le <| hf _ |>.le hr
  let D := «R»
  have hd : Nat.Primes.Period v.resPrime D := rfl
  let mk «P» av := lo v
  obtain ⟨b, «T», h, he, _, hb⟩ := «L».jetsAvailable av hk _ 0 1
  let «R» := D.scale _ <| inv_pos.mpr hk
  have hr : Nat.Primes.Period v.resPrime «R»
  rw [Nat.Primes.Period, Band.scale_hi, Band.scale_lo, hd, mul_left_comm]
  have : R.hi * t ≤ Real.log v.resPrime.val
  rw [Band.scale_hi, mul_assoc, mul_comm D.hi, hk.inv_mul_le_iff₀]
  assumption
  have hf := ht.rect_flat F this.trans he
  have hw r hr : b.stripRect «R» t r ≤ D.up 0 t M G v.jetsFreq κ 0 r
  rw [Jets.freq_zero, hf.2 r hr]

  simp [Band.up, Real.rise,«R», Band.mem_scale, div_inv_eq_mul, mul_comm]
  have one τ := h.of_realizesProfile hzero F hx τ⁻¹ Res D.window_up hw
  have := by simpa using hx 1
  have : W.Has (T.block .. |>.pull T.lit).raw _ :=
    Ultrafilter.Series.World.supplies_full.mp <| this.typed.supply_lit this.floor <| by
    rw [← T.joint_unram F v.discr_norm.trans hu hzero le_rfl <| by decide]
    apply V Ultrafilter.Series.World.SuppliesAtCut.supplies_finset_sup F V one 1 mono bot_le mpr
    intro σ _
    obtain ⟨τ, rfl⟩ := v.emb_surj σ
    exact one τ
  rw [T.lit_block I hr hf (hf.onBand.low hf.ceil |>.mono <| by simp_all) hb,
      Ultrafilter.Series.BProbe.has_pull, ht.raw_tap] at this
  have := Ultrafilter.Series.World.has_tap.mp this.2 |>.2
  simp at this
  rwa [pow_one] at this
