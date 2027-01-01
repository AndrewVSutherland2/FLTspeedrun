-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
variable (p : Nat.Primes)
section
local instance : Fact ¬IsUnit (p.val : p.OC) :=
  ⟨«Local».p_mem_maximalIdeal _ _⟩
abbrev _root_.Nat.Primes.wittBuildB :=
  PreTilt p.OC p
abbrev _root_.Nat.Primes.wittBuildW :=
  WittVector p p.wittBuildB
local instance : IsDomain p.wittBuildB :=
  PreTilt.isDomain _ _ _ «Local».valuation_integers _
def _root_.Nat.Primes.wittBuildSeq : p.wittBuildB ≃* Perfection p.OC p :=
  Perfection.quotientMulEquiv .. |>.symm
variable {u : p.wittBuildB} {p}
lemma _root_.LE.le.dvd_of_untilt {y} : ‖y.untilt‖ ≤ ‖u.untilt‖ → u ∣ y := fun h => by
  suffices p.wittBuildSeq u ∣ p.wittBuildSeq y by
    simpa using this.map_dvd p.wittBuildSeq.symm
  erw [y.coeff_zero_symm_quotientMulEquiv.symm, u.coeff_zero_symm_quotientMulEquiv.symm] at h
  unfold Nat.Primes.wittBuildSeq
  generalize (Perfection.quotientMulEquiv ..).symm u = u,
    (Perfection.quotientMulEquiv ..).symm y = y at *
  let := Perfection.coeffMonoidHom p.OC p
  have hi i : this i u ∣ this i y
  exact «Local».dvd_iff_norm_le.mpr <| le_of_pow_le_pow_left₀
      (p.prop.ne_zero.pow_ne_zero i) norm_nonneg.infer1 (by simpa only
          [this, norm_pow.infer2.symm, Perfection.coeffMonoidHom_pow_p_pow_self])
  choose z hz using hi
  have pow i : this i u ^ p.val ^ i = this 0 u :=
    Perfection.coeffMonoidHom_pow_p_pow_self.infer2
  by_cases hx : this 0 u = 0
  use 1, Perfection.extMonoid fun i => ?_
  rw [mul_one, hz, eq_zero_of_pow_eq_zero <| Trans.trans (pow i) hx, MulZeroClass.zero_mul]
  use ⟨z, fun i => ?_⟩, Perfection.extMonoid hz
  apply
    mul_left_cancel₀ (a := this i u) fun e =>
      hx <| by rw [← pow i, e, zero_pow p.prop.ne_zero.pow_ne_zero.infer1]
  rw [hz.infer1.symm, Perfection.coeffMonoidHom_pow_p'.infer2.symm, mul_pow.infer3.symm,
      hz.infer1.symm,
    Perfection.coeffMonoidHom_pow_p']
lemma _root_.Jets.WittBuild.surj_untilt z : ∃ x : p.wittBuildB, x.untilt = z := by
  have H (x : p.OC) : ∃ y, y ^ p.val = x
  let ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
  use
    (.mk a
      <| show ‖a‖ ≤ 1 from
        p.prop.ne_zero.le_of_pow_le_pow_left₀ zero_le_one <|
          by
          simp [norm_pow.infer2.symm, ha]
          exact x.property),
    Subtype.ext ha
  choose f hf using H
  let ⟨x, hx⟩ :=
    p.wittBuildSeq.surjective ⟨(f^[·] z), by simp [Function.iterate_succ_apply', hf]⟩
  use x
  erw [Perfection.coeff_zero_symm_quotientMulEquiv.infer1.symm, hx]
  rfl
def _root_.Nat.Primes.wittBuild_θ p : Nat.Primes.wittBuildW p →+* ℂ_[p] :=
  Algebra.algebraMap .. |>.comp (WittVector.fontaineTheta ..)
lemma _root_.Nat.Primes.wittBuildB.θ_t x :
    p.wittBuild_θ (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val <| WittVector.fontaineTheta_teichmuller x
lemma _root_.Nat.Primes.wittBuildW.wittBuildDiff x :
    ‖p.wittBuild_θ x - (WittVector.constantCoeff x).untilt‖ ≤ ‖(p.val : ℂ_[p])‖ :=
  «Local».dvd_iff_norm_le.mp
    (by simp [← Ideal.Quotient.eq_zero_iff_dvd, WittVector.mk_fontaineTheta] :
      (p.val : Nat.Primes.OC p) ∣ _ - _)
lemma _root_.Jets.WittBuild.ker (hu : (u.untilt : ℂ_[p]) = p.val) x (hx : p.wittBuild_θ x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ := p.val - WittVector.teichmuller p u
  have hξ : p.wittBuild_θ ξ = 0 := by simp [ξ, Nat.Primes.wittBuildB.θ_t, hu]
  let N := RingHom.ker p.wittBuild_θ
  let c : p.wittBuildW := p.val
  let f := LinearMap.toSpanSingleton p.wittBuildW N <| .mk ξ hξ
  let localVal := Ideal.span { c }
  have : IsHausdorff localVal N := AdicCompletion.of_injective_iff.mp fun a b hab =>
      N.injective_subtype
    (AdicCompletion.of_injective localVal _ (by rw
        [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]))
  let ⟨a, ha⟩ :=
    (surjective_of_mkQ_comp_surjective fun q => by
      obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective.infer1 q
      obtain ⟨a, z, hz, he⟩ : ∃ a, ∃ z ∈ N, t.val - a * ξ = c * z
      let y := t.val
      have hy : p.wittBuild_θ y = 0 := t.property
      obtain ⟨a, ha⟩ : u ∣ WittVector.constantCoeff y
      apply LE.le.dvd_of_untilt
      have := y.wittBuildDiff
      simp_all
      obtain ⟨z, hz⟩ : (p.val : p.wittBuildW) ∣ y - -WittVector.teichmuller p a * ξ
      rw [Ideal.mem_span_singleton.symm, WittVector.ker_constantCoeff.symm, RingHom.mem_ker,
        map_sub, map_mul, map_sub, map_neg, ha]
      simp [mul_comm]
      refine .intro _ <| .intro z <| .intro ?_ hz
      have := congrArg p.wittBuild_θ hz.symm
      rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, MulZeroClass.mul_zero,
        sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp p.normP_pos.ne')
      use a, Eq.symm <| Submodule.Quotient.eq.infer1.mpr ?_
      rw [show t - f a = c • .mk z hz from Subtype.ext he]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial :
        Function.Surjective f) <| .mk x hx
  use a, Trans.trans (congrArg Subtype.val ha.symm) mul_comm.infer2
variable (p)
abbrev _root_.Nat.Primes.wittBuild_φ s :=
  iterateFrobeniusEquiv p.wittBuildB p s
def _root_.Nat.Primes.Φ : ℕ → p.wittBuildW ≃+* p.wittBuildW := fun s =>
  RingEquiv.ofBijective (WittVector.map (p.wittBuild_φ s).toRingHom)
    ⟨WittVector.map_injective _ (p.wittBuild_φ s).injective,
      WittVector.map_surjective.infer1 (p.wittBuild_φ s).surjective⟩
abbrev _root_.Nat.Primes.wittBuildT : p.wittBuildB →* p.wittBuildW :=
  WittVector.teichmuller p
def _root_.Jets.WittBuild.flat (x : ℂ_[p]) :=
  if h : ‖x‖ ≤ 1 then (Jets.WittBuild.surj_untilt <| .mk x h).choose else 0
lemma _root_.Nat.Primes.untilt_flat x : ‖x‖ ≤ 1 → (Jets.WittBuild.flat p x).untilt = x :=
    fun hx => by
  simpa [Jets.WittBuild.flat, dite_eq_left hx] using congrArg.infer1
      Jets.WittBuild.surj_untilt.infer1.choose_spec
def _root_.Nat.Primes.wittBuildModel : p.Fontaine :=
  .mk _ _ (WittVector.fontaineTheta _ p · |>.property) (fun {x} hx => by
    exact
      WittVector.mkUnit (a :=
          ((isUnit_iff_dvd_one.mpr
                (LE.le.dvd_of_untilt
                  (by
                    rw [(by
                        have :=
                          LT.lt.norm_sub_of_lt
                            (x.wittBuildDiff.trans_lt
                              (Trans.trans Nat.norm_p_lt_one.infer3 hx.symm))
                        simp_all : ‖(WittVector.constantCoeff x).untilt‖ = 1)];
                    simp)) :
              IsUnit <| WittVector.constantCoeff x)).unit)
          rfl |>.isUnit)
    (MonoidHom.mrange _) ⟨0, by simp⟩
    (by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h
    rw [Nat.Primes.wittBuildB.θ_t, Nat.Primes.wittBuildB.θ_t] at h
    exact h.dvd_of_untilt.map_dvd.infer1) (fun x => p.wittBuildT _) (fun _ => .intro _ rfl)
        (fun hx =>
    Trans.trans (Nat.Primes.wittBuildB.θ_t _) (p.untilt_flat _ hx))
    (Jets.WittBuild.ker (p.untilt_flat _ (Nat.norm_p_lt_one ..).le)) _
    (by
    rintro s _ ⟨x, rfl⟩
    use (p.wittBuild_φ s).symm x, (p.Φ s).injective ?_
    erw [WittVector.map_teichmuller, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])
    (by
    rintro s _ ⟨x, rfl⟩
    erw [WittVector.map_teichmuller, map_pow.infer3.symm]
    rfl) (fun m _ _ hp c =>
    by
    let g :=
      Ideal.Quotient.lift _ c
        (by rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast] :
          Ideal.span _ ≤ RingHom.ker c)
    use WittVector.map ((g.comp (PreTilt.coeff 0)).comp (p.wittBuild_φ m).symm.toRingHom)
    rintro _ ⟨x, rfl⟩
    let := (p.wittBuild_φ m).symm x
    use this.untilt, Trans.trans (WittVector.map_teichmuller ..) (congrArg _ ?_), x.θ_t.trans ?_
    exact congrArg g this.mk_untilt_eq_coeff_zero.symm
    exact
      congrArg Subtype.val <|
        Trans.trans
          (congrArg PreTilt.untilt (Nat.Primes.wittBuild_φ.infer2.apply_symm_apply x).symm)
          map_pow.infer3)
    fun hp f g h => WittVector.eq_of_apply_teichmuller_eq f g hp (by solve_by_elim)
end
variable {ι K : Type} {κ : ℝ}
section
open DualNumber
variable [Field ι] [CharZero ι] [CommRing K] {p₁} (F : Nat.Primes.Fontaine p₁) (x₁)
open TensorProduct
lemma _root_.RingHom.dual_surj [IsDomain K] (f : K →+* ι) u :
    Function.Surjective f →
      (∀ x, f x = 0 ↔ u ∣ x) →
        u ≠ 0 →
          ∃ g : K →+* ι[ε],
            (∀ x, TrivSqZeroExt.fst (g x) = f x) ∧ TrivSqZeroExt.snd (g u) = -1 :=
                fun surj ker hu => by
              let ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ι
              have := hs.isAlgebraic_field
              have : Algebra.FormallySmooth .. := .of_algebraicIndependent_of_isSeparable hs.1
              have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization <| nonZeroDivisors ℤ
              have : Algebra.FormallySmooth .. := .comp ℤ ℚ ι
              let := f.toAlgebra
              let g := IsScalarTower.toAlgHom ℤ K ι |>.kerSquareLift
              let ⟨L, hL⟩ :=
                (retractionKerCotangentToTensorEquivSection surj).symm
                  ⟨_,
                    AlgHom.ext <|
                      Algebra.FormallySmooth.liftOfSurjective_apply _ g
                        (surj.of_comp (g := Ideal.Quotient.mk.infer1))
                        (by
                          use 2
                          rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
                          rfl : IsNilpotent <| RingHom.ker g.toRingHom)⟩
              let ⟨φ, hφ⟩ :=
                Module.Projective.exists_dual_eq_one ι
                  (fun h => by
                    have :=
                      LinearMap.congr_fun hL <| RingHom.ker _ |>.toCotangent ⟨u, ker u |>.mpr
                          dvd_rfl⟩
                    change L (1 ⊗ₜ[K] KaehlerDifferential.D ℤ K u) = _ at this
                    rw [h, map_zero, LinearMap.id_apply, eq_comm, Ideal.toCotangent_eq_zero] at this
                    change u ∈ _ at this
                    rw [(Ideal.ext fun x => Trans.trans (ker x) Ideal.mem_span_singleton.symm :
                        RingHom.ker Algebra.algebraMap.infer2 = Ideal.span.infer1),
                      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
                    let ⟨x, hx⟩ := this
                    simpa [ker u |>.mpr dvd_rfl] using
                      congrArg f
                        (hu.mul_left_cancel₀ <| by rw [mul_one, mul_assoc.infer3.symm,
                            sq.infer1.symm, hx.symm] : 1 = u
                            * x) :
                    (1 : ι) ⊗ₜ[K] KaehlerDifferential.D ℤ K u ≠ 0)
              let d x := φ <| 1 ⊗ₜ[K] KaehlerDifferential.D ℤ K x
              refine
                ⟨{  toFun := fun ξ₁ => ⟨_, -d ξ₁⟩
                    map_zero' := ?_
                    map_one' := ?_
                    map_add' := ?_
                    map_mul' := ?_ }, fun _ => rfl, congrArg Neg.neg hφ⟩
              all_goals
                intros
                simp [d, tmul_add, _root_.Algebra.smul_def, RingHom.algebraMap_toAlgebra,
                    add_comm] <;>
                  try rfl
              rename_i x y
              rw [mul_neg.infer2.symm, mul_comm <| f y, neg_mul.infer2.symm]
              rfl
lemma _root_.Nat.Primes.Fontaine.exists_dual :
    ∃ g : F.A →+* DualNumber _,
      (∀ x, TrivSqZeroExt.fst (g x) = F.θ x) ∧ TrivSqZeroExt.snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime.infer1
  let L := Localization.AtPrime P
  let i := Algebra.algebraMap F.A L
  have hu (y : P.primeCompl) := isUnit_iff_ne_zero.mpr y.property
  let : L →+* ℂ_[p₁] := IsLocalization.lift hu
  have hf x : this _ = F.θ x := IsLocalization.lift_eq.infer2
  have hk x : this x = 0 ↔ i F.param ∣ x
  rw [RingHom.mem_ker.symm, ← IsLocalization.map_under P.primeCompl L <| RingHom.ker this,
    (by
      ext y
      rw [Ideal.mem_span_singleton]
      change this _ = 0 ↔ _
      rw [hf]
      use F.ker y
      rintro ⟨z, rfl⟩
      simp : (RingHom.ker this).under F.A = Ideal.span { F.param }),
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  let ⟨g, hg, hgu⟩ :=
    RingHom.dual_surj this _
        (IsLocalization.lift_surjective_iff.infer1.mpr fun x => by
          by_cases hx : ‖x‖ ≤ 1
          exact ⟨(F.bracket x, 1), by simp [F.bracket_spec hx]⟩
          have hn : x ≠ 0
          rintro rfl
          simp at hx
          have :=
            F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le
          exact ⟨(1, ⟨_, this.symm ▸ inv_ne_zero hn⟩), by simp [this, hn]⟩)
        hk <|
      (map_ne_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).mpr
        (by
          simpa only [← F.frob_ξ 0] using
            (map_ne_zero_iff _ F.frob.infer1.injective).mpr F.ξ_ne.infer1)
  use g.comp i, fun x => hg.infer1.trans (hf x), hgu
def _root_.Nat.Primes.Fontaine.dual :=
  F.exists_dual.choose
@[simp]
lemma _root_.Nat.Primes.Fontaine.fst_dual x : TrivSqZeroExt.fst (F.dual x) = F.θ x :=
  F.exists_dual.choose_spec.1 x
@[simp]
lemma _root_.Nat.Primes.Fontaine.snd_dual_param : TrivSqZeroExt.snd (F.dual F.param) = -1 :=
  F.exists_dual.choose_spec.2
def _root_.Nat.Primes.Fontaine.Fraction x :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a
lemma _root_.Nat.Primes.Fontaine.frac_mul {x y} :
    F.Fraction x → F.Fraction y → F.Fraction (x * y) :=
        fun ⟨a, ha, .intro b ⟨hb, b0, he⟩⟩ ⟨c, hc, .intro d ⟨hd, d0, he'⟩⟩ => ⟨_, ha.mul_mem hc,
        _, hb.mul_mem hd, by simp_all, by grind⟩
def _root_.Nat.Primes.Fontaine.jet x :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹
lemma _root_.Nat.Primes.Fontaine.jet_spec :
    TrivSqZeroExt.fst (F.jet x₁) = x₁ ∧ F.Fraction (F.jet x₁) := by
  unfold Nat.Primes.Fontaine.jet
  split
  rename_i h
  rw [F.fst_dual, F.bracket_spec h]
  exact .intro rfl <| .intro _ ⟨F.bracket_mem x₁, _, ⟨F.T.one_mem, by simp_all⟩⟩
  rename_i h
  have := F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le
  rw [TrivSqZeroExt.fst_inv, F.fst_dual, this, inv_inv]
  have : F.θ _ ≠ 0
  apply this ▸ inv_ne_zero
  grind [norm_zero]
  exact .intro rfl <| .intro _ ⟨F.T.one_mem, _, ⟨F.bracket_mem.infer1, this, by simp_all
      [TrivSqZeroExt.inv_mul_cancel]⟩⟩
@[simp]
lemma _root_.Nat.Primes.Fontaine.fst_jet : TrivSqZeroExt.fst (F.jet x₁) = x₁ :=
  F.jet_spec x₁
def _root_.Nat.Primes.Fontaine.D x :=
  TrivSqZeroExt.snd <| F.jet x
lemma _root_.Nat.Primes.Fontaine.D_of {x} :
    ‖x‖ ≤ 1 → TrivSqZeroExt.snd (F.dual (F.bracket x)) = F.D x := by
  grind [Nat.Primes.Fontaine.D, Nat.Primes.Fontaine.jet]
@[simp]
lemma _root_.Nat.Primes.Fontaine.D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp
variable {x}
lemma _root_.Nat.Primes.Fontaine.range_bound : x ∈ F.dual.range → x.fst = 0 → ‖x.snd‖ ≤ 1 := by
  rintro ⟨a, rfl⟩ h0
  simp at h0
  obtain ⟨⟩ : F.param ∣ a := F.ker.infer1 h0
  simp_all [F.norm_le]
lemma _root_.Nat.Primes.Fontaine.scale_mem :
    F.Fraction x → ‖x.fst‖ ≤ ‖x₁‖ → F.jet x₁⁻¹ * x ∈ F.dual.range := fun hx h => by
      let ⟨a, ha, ⟨b, ⟨hb, b0, he⟩⟩⟩ := F.frac_mul (F.jet_spec x₁⁻¹).2 hx
      obtain ⟨c, rfl⟩ :=
        F.T_dvd hb ha <| by
          simp [← F.fst_dual a, he.symm]
          exact
            mul_le_of_le_one_left norm_nonneg.infer1 <| by
              simpa [← div_eq_inv_mul] using div_le_one_of_le₀ h
      use c,
        (by rwa [TrivSqZeroExt.isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero] :
              IsUnit _).mul_left_cancel <|
          by rw [map_mul.infer3.symm, he.symm, mul_comm]
lemma _root_.Nat.Primes.Fontaine.scale_bound {x z} :
    z ≠ 0 → TrivSqZeroExt.fst x = 0 → F.jet z⁻¹ * x ∈ F.dual.range → ‖x.snd‖ ≤ ‖z‖ := by
  intro hz h0 hr
  have := F.range_bound hr
  simpa [h0, ← div_eq_inv_mul, div_le_one <| norm_pos_iff.mpr hz]
lemma _root_.Nat.Primes.Fontaine.D_add y :
    ‖F.D (x₁ + y) - F.D x₁ - F.D y‖ ≤ Max.max ‖x₁‖ ‖y‖ := by
  by_cases x₁ = 0
  simp_all
  let ⟨z, hz⟩ : ∃ z, _ = Max.max ‖x₁‖ _ :=
    max_choice.infer2 |>.elim (.intro x₁ ·.symm) fun h => .intro y h.symm
  apply hz ▸ F.scale_bound (x := _ - _ - _) (norm_pos_iff.mp (by simp_all))
  simp
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem.infer1 (F.jet_spec _).2
    rw [F.fst_jet, hz]
  exact IsUltrametricDist.norm_add_le_max.infer2
  simp
  simp
lemma _root_.Nat.Primes.Fontaine.D_mul y :
    ‖F.D (x₁ * y) - x₁ * F.D y - y * F.D x₁‖ ≤ ‖x₁‖ * ‖y‖ := by
  by_cases hx : x₁ = 0
  simp_all
  by_cases hy : y = 0
  simp_all
  have : ‖TrivSqZeroExt.snd <| F.jet (x₁ * y) - F.jet x₁ * F.jet y‖ ≤ ‖x₁ * y‖
  refine F.scale_bound (hx.mul_ne_zero hy) (by simp) ?_
  rw [mul_sub]
  exact
    sub_mem (F.scale_mem.infer1 (F.jet_spec _).2 (by simp))
      (F.scale_mem _ (F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2) (by simp))
  simp at this
  rwa [sub_sub, mul_comm y]
end
section
def _root_.Spectral.Flag.density (f : Spectral.Flag) u :=
  Min.min f.w (Min.min (2 * f.c / u - f.w) (f.d / u))
variable {p₁ D₁}
structure _root_.Nat.Primes.Budget.Design (b : Nat.Primes.Budget p₁) D (f : Spectral.Flag) A U Z
    H B where
  g : b.Strip
  h₁ : b.Strip
  h₂
  /-- Extra profile on β. -/
  extra
  /-- Its free part. -/
  free : b.Strip
  high : g.High D H
  target : b.stripRect D U ≤ g.tilt (2 * Z)
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt B
  free_le : free ≤ extra
  cold : free.Ceil <| A - f.w / 2
  alpha : h₁.tilt Z |>.Ceil <| A + f.w / 2
  beta₁ : h₁.tilt (Z + f.c) ≤ extra
  beta₂ : (h₂.tilt (Z + f.c)).Ceil <| A - f.w / 2
  deriv : h₂.tilt (Z + f.d) ≤ extra
  net :
    2 * g.area - (h₁.area + h₂.area) + (extra.area - free.area) =
      2 * (U - A) * D.len + 2 * Z * D.width - f.psi D
section
variable {b : Nat.Primes.Budget p₁} {g h : b.Strip} (hg : g.On D₁) (ht : 0 ≤ κ)
def _root_.Nat.Primes.Budget.Strip.On.le (hle : ∀ r ∈ D₁, _ ≤ h r) := fun r =>
  if hr : r ∈ D₁ then hle r hr else Trans.trans (hg hr) h.nonneg.infer1
include hg ht
def _root_.Nat.Primes.Budget.Strip.On.tilt_le (hle : ∀ r ∈ D₁, _ ≤ _ + κ / r) :=
  (hg.of_le (g.tilt_le κ)).le fun r hr =>
    Nat.Primes.Budget.Strip.tilt_apply g ht (D₁.mem_pos hr) ▸ max_le h.nonneg.infer1 <|
      sub_le_iff_le_add.mpr <| hle r hr
theorem _root_.Nat.Primes.Budget.Strip.On.ceil_tilt {v} :
    0 ≤ v → (∀ r ∈ D₁, g r ≤ v + κ / r) → (g.tilt κ).Ceil v := by
  intro hv hle r _
  by_cases hr : r ∈ D₁
  swap
  exact Trans.trans (hg.of_le (g.tilt_le κ) hr) hv
  exact Nat.Primes.Budget.Strip.tilt_apply g ht (D₁.mem_pos hr) ▸ by grind
end
def _root_.Nat.Primes.ample : Filter <| Nat.Primes.Budget p :=
  .comap (fun b => (b.energy, (b.shifts, b.n))) Filter.atTop
def _root_.Jets.ample_energy E : ∀ᶠ b in Nat.Primes.ample p, E ≤ b.energy :=
  ⟨_, Filter.eventually_ge_atTop (E, (0, 0)), fun _ h => h.1⟩
theorem _root_.Nat.Primes.designEventually p₁ D₁ f {A Z} (hA : f.w / 2 ≤ A) (hz : 0 ≤ Z)
    (hd : 0 ≤ Z + f.d) H {B} (hB : 0 ≤ B) : ∀ᶠ U in Filter.atTop,
        ∀ᶠ b in Nat.Primes.ample p₁, Nonempty <| b.Design D₁ f A U Z H B := by
  let lo := A - f.w / 2
  let hi := A + f.w / 2
  have hlo := sub_nonneg.mpr hA
  have : lo ≤ hi
  have := f.w_nonneg
  grind
  have hhi := hlo.trans this
  filter_upwards [Filter.eventually_ge_atTop _, Filter.eventually_ge_atTop.infer1] with U hU hgap
  have le : hi ≤ U := Trans.trans (le_add_of_nonneg_right (hB.div_nonneg D₁.pos.le)) hgap
  have pos := hhi.trans le
  have hc : 0 ≤ 2 * Z := by positivity
  filter_upwards [Jets.ample_energy ..,
    Jets.ample_energy .. |>.mono fun _ => pos.rect_flat (D := D₁),
    Jets.ample_energy .. |>.mono fun _ => hlo.rect_flat (D := D₁)] with b he ht hfree
  let hot r := U + 2 * Z / r
  have peak {r} hr : U ≤ hot r := le_add_of_nonneg_right (hc.div_nonneg (D₁.mem_pos hr).le)
  have create φ (hm : Measurable φ) (hn : ∀ r ∈ D₁, 0 ≤ φ r) (hle : ∀ r ∈ D₁, φ r ≤ hot r) :
    ∃ g : b.Strip, g.On D₁ ∧ ∀ r ∈ D₁, g r = φ r := by
    have he : ∀ r ∈ D₁, r * φ r ≤ b.energy
    intro r hr
    have := D₁.mem_pos hr
    refine Trans.trans (mul_le_mul_of_nonneg_left (hle r hr) this.le) (le_trans ?_ he)
    rw [mul_add, this.ne'.mul_div_cancel₀ _]
    exact add_le_add (hr.2.le.mul_le_mul_of_nonneg_right pos) le_rfl
    let := (D₁ : Set ℝ).indicator φ
    have inD {r} hr : this r = φ r := Set.indicator_of_mem hr _
    have outD {r} hr : this r = 0 := Set.indicator_of_notMem hr _
    use .mk this ?_ ?_ fun hr => outD fun hd => D₁.mem_pos hd |>.not_ge hr, fun _ => outD,
      fun _ => inD
    refine
      D₁.isBand.window (hm.indicator D₁.measurableSet) (by solve_by_elim) (by simp_all)
        (b.energy / D₁.lo)
        ?_
    intro r hr
    rw [inD hr, D₁.pos.le_div_iff₀']
    exact Trans.trans (hr.1.mul_le_mul_of_nonneg_right (hn r hr)) (he r hr)
    intro r _
    by_cases hr : r ∈ D₁
    simp_all
    simpa [outD hr] using b.pos.le
  let ⟨g, og, vg⟩ := create hot (by fun_prop) (by grind) fun _ _ => le_rfl
  let first r := hi + Z / r
  have gap {r} (hr : r ∈ D₁) : first r ≤ hot r - B / r
  have := D₁.pos.div_le_div_of_nonneg_left hB hr.1
  grind
  have first_le {r} hr : first r ≤ hot r :=
    Trans.trans (gap hr) (sub_le_self _ (hB.div_nonneg (D₁.mem_pos hr)))
  let ⟨h, oh, vh⟩ :=
    create first (by fun_prop)
      fun _ hr => by
        have := D₁.mem_pos hr
        positivity
      fun _ => first_le
  let ask r := Max.max lo <| hi - f.c / r
  have fc {r} hr : 0 ≤ f.c / r := f.c_nonneg.div_nonneg (D₁.mem_pos hr).le
  let ⟨u, ou, vu⟩ := create ask (by fun_prop) (by grind) (by grind)
  let last r := ask r + Z / r + f.density r
  have ok {r} (hr : r ∈ D₁) :
    0 ≤ last r ∧
      last r ≤ first r ∧ last r ≤ lo + (Z + f.c) / r ∧ last r ≤ ask r + (Z + f.d) / r
  simp [last, Spectral.Flag.density, mul_div_assoc, add_div]

  have := hz.div_nonneg (D₁.mem_pos hr).le
  have := hd.div_nonneg (D₁.mem_pos hr).le
  rw [add_div] at this
  grind
  let ⟨k, ok', vk⟩ :=
    create last (by unfold last Spectral.Flag.density; fun_prop) (fun _ hr => ok hr) (by grind)
  have := hz.add_nonneg f.c_nonneg
  refine .intro <| .mk g h k u _ ⟨og, ?_⟩ ?_ ?_ ?_ ?_ hfree.ceil ?_ ?_ ?_ ?_ ?_
  intro r hr
  exact
    vg _ hr ▸ (D₁.pos.div_le_iff₀'.mp hU).trans (hr.1.mul_le_mul (peak hr) pos (D₁.mem_pos hr))
  exact ht.onBand.le fun r hr => g.tilt_apply hc (D₁.mem_pos hr) ▸ by grind [ht.of_mem]
  apply ok'.le
  grind
  exact oh.le fun r hr => g.tilt_apply hB (D₁.mem_pos hr) ▸ by grind
  apply hfree.onBand.le
  grind [hfree.of_mem]
  exact oh.ceil_tilt hz hhi fun _ hr => vh _ hr
  apply oh.tilt_le this
  grind
  exact ok'.ceil_tilt this hlo fun _ hr => Trans.trans (vk _ hr) (ok hr)
  apply ok'.tilt_le hd
  grind
  let w := b.stripRect D₁ lo
  let a := 2 * (U - A)
  let c := 2 * Z
  let := fun r => 2 * g r - (h r + k r) + (u r - w r)
  have h₂ := (g.integral.const_mul 2).sub (h.integral.add k.integral)
  have h₃ := u.integral.sub w.integral
  have ha : Profile.logHaar.IntegrableOn (fun _ => a) D₁ :=
    D₁.logHaar_lt_top.ne.integrableOn_const (by simp)
  have hc := D₁.integrable_inv.const_mul c
  have : ∫ r in D₁, a + c * r⁻¹ - this r ∂Profile.logHaar = f.psi D₁ :=
    D₁.measurableSet.setIntegral_congr_fun <|
      fun r hr => by
        dsimp [this]
        erw [hfree.of_mem hr, vg _ hr, vh _ hr, vk _ hr, vu _ hr]
        change _ = f.density r
        grind
  erw [og.area_eq, oh.area_eq, ok'.area_eq, ou.area_eq, hfree.onBand.area_eq,
      MeasureTheory.integral_const_mul.infer2.symm, ←
    h.integral.integrableOn.integral_add k.integral.integrableOn, ←
    MeasureTheory.integral_sub (g.integral.const_mul 2).integrableOn
      (h.integral.add k.integral).integrableOn,
    ← u.integral.integrableOn.integral_sub w.integral.integrableOn, ←
    h₂.integrableOn.integral_add h₃.integrableOn]
  rw [this.symm]
  erw [(ha.add hc).integral_sub (h₂.add h₃).integrableOn, ha.integral_add hc,
    MeasureTheory.setIntegral_const, D₁.logHaar_real, smul_eq_mul,
    MeasureTheory.integral_const_mul, D₁.integral_inv, mul_comm D₁.len, sub_sub_cancel]
  rfl
end
open NumberField
variable {u : Ultrafilter ι} [Field K] [NumberField K] {v : FinPlace K} (s : Spectral.Input K) (v₁ :
  FinPlace K) {L : u.Series}
section
variable {P : v.resPrime.Prism K} {b : v.resPrime.Budget} (τ)
def _root_.Spectral.Input.jetsHot :=
  (s.flag v₁).pivot (s.L (s.slot τ))
def _root_.Spectral.Input.jetsCold :=
  (s.flag v₁).cross (s.L (s.slot τ))
variable {s}
def _root_.FinPlace.jetsBranch (v : FinPlace K) : ℕ → Gal(K/ℚ) → v.resPrime.jetsSlot K :=
  fun m τ => (m, v.jetsEmb τ)
def _root_.Nat.Primes.Prism.AtLeast {p} (P : Nat.Primes.Prism p K) x c :=
  P.isTeich x ∧ ((x ≠ 0) → ∀ i, c ≤ P.w i x)
structure _root_.Spectral.Input.Clearing (s : Spectral.Input K) (v : FinPlace K)
    (P : v.resPrime.Prism K) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d
  a : P.R
  a_ne σ : P.ev (0, σ) a ≠ 0
  a_w σ : P.w (0, σ) a = Z + s.δ v
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ (Z + (s.flag v).c)
  deriv : P.AtLeast t₁ (Z + (s.flag v).d)
  alpha τ : P.eta (v.jetsBranch 0 τ) ^ 2 ∣ z ^ 2 * P.of (s.jetsHot v τ) - a * z
  beta τ :
    P.eta (v.jetsBranch 0 τ) ^ 2 ∣ z ^ 2 * P.of (s.jetsCold v τ) - a * (t₀ + P.xi 0 * t₁)
def _root_.Nat.Primes.Prism.derivation {p} (P : Nat.Primes.Prism p K) : p.val.Jet
    where
  D x := P.D x
  add x
    y := by
    simpa [show ((x + y :) : ℂ_[p]) = _ from map_add Algebra.algebraMap.infer2 x y] using!
      P.D_add x y
  mul x
    y := by
    simpa [show ((x * y :) : ℂ_[p]) = _ from map_mul Algebra.algebraMap.infer2 x y] using!
      P.D_mul x y
theorem _root_.Spectral.Input.exists_clearing s v (P : v.resPrime.Prism K) :
    Nonempty <| Spectral.Input.Clearing s v P := by
  let e := v.jetsEmb 1
  have auxLemma' {t} ht {c} (h : ‖P.ev (0, e) t‖ ≤ Real.exp (-c)) : P.AtLeast t c
  use ht
  intro hn i
  rw [P.teich_w ht i (0, e)]
  simpa [Nat.Primes.Prism.w, le_neg] using h.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _))
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  have norm_e x : ‖e x‖ = v.abv x := by simp [e, Jets.emb_apply]
  have := s.fits v |>.1
  have k τ i : v.jetsEmb τ (s.L (s.slot τ) i) = e (y i)
  simp [s.slot_eq, Jets.emb_apply, e, y]
  let r := e (f.pivot y)
  let x := e (f.slope y)
  have nr : r ≠ 0 := (map_ne_zero e).mpr this
  have wr : -Real.log ‖r‖ = s.δ v
  rw [norm_e]
  exact s.fits v |>.delta_eq.symm
  have hp : 1 < (v.resPrime.val : ℝ) := mod_cast v.resPrime.prop.one_lt
  have hx := s.fits v |>.2.val
  have hdx := (s.fits v).2.der P.derivation
  simp only [Nat.VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    hp.log_pos.ne'.mul_div_cancel₀] at hx hdx
  have hx := Trans.trans norm_e.infer1 (by simpa using hx)
  have er τ : v.jetsEmb τ (s.jetsHot v τ) = r := by simp
      [Spectral.Input.jetsHot, Spectral.Flag.pivot, k, r, f]
  have hr : ‖r‖ ≤ 1 := by
    rw [← er 1, norm_e]
    exact v.abv_le_one.infer1
  have ex τ : v.jetsEmb τ (s.jetsCold v τ) = r * x
  unfold r x
  rw [map_mul.infer3.symm, Spectral.Flag.slope, this.mul_div_cancel₀.infer1]
  simp [Spectral.Input.jetsCold, Spectral.Flag.cross, k, f]
  have hx' := hx.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr f.c_nonneg))
  obtain ⟨y, hp, hy⟩ :=
    NormedField.exists_norm_lt ℂ_[v.resPrime] <|
      show 0 < Min.min f.d.exp (1 / (1 + ‖P.D r‖)) from by positivity
  have .intro hys hyr := le_min_iff.mp hy.le
  let Z := -Real.log ‖y‖
  have hy' := hyr.trans (zero_le_one.div_le_self (by simp))
  have shift : 0 ≤ Z + f.d := by linarith [hp.log_le_iff_le_exp.mpr hys]
  have sm {a c} (ha : ‖a‖ ≤ Real.exp (-c)) : ‖y * a‖ ≤ Real.exp (-(Z + c))
  simpa [Real.exp_add, Z, hp.exp_log, mul_comm] using
    ha.mul_le_mul_of_nonneg_left hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    Trans.trans (sm hdx) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  let z := P.teich 0 y
  have ez σ : P.ev (0, σ) z = y := P.ev_teich.infer1 _ _ hy'
  let a := z * P.teich 0 r + P.xi 0 * P.teich 0 (y * P.D r)
  have ea σ : P.ev (0, σ) a = y * r
  simp [a, ez, P.ev_teich.infer1 _ _ hr, P.ker.infer2 |>.mpr (P.eta_dvd_xi (0, σ))]
  have dv τ : P.eta (v.jetsBranch 0 τ) ^ 2 ∣ z * P.of (s.jetsHot v τ) - a
  have :=
    P.clear (v.jetsBranch 0 τ) 1 (s.jetsHot v τ) r y hr hy'
        (by
          rw [norm_mul]
          have := le_div_iff₀ (by positivity) hyr
          nlinarith) <|
      by simp [FinPlace.jetsBranch, er]
  simpa [FinPlace.jetsBranch] using this
  let t₀ := z * P.teich 0 x
  let t₁ := P.teich 0 (y * P.D x)
  have ny := norm_pos_iff.mp hp
  have := P.isTeich_teich 0 y
  refine
    ⟨.mk Z (neg_nonneg.mpr (hp.le.log_nonpos hy')) shift a (fun ρ =>
        by
        rw [ea]
        exact ny.mul_ne_zero nr) ?_ z this ?_ ?_ t₀ t₁ ?_ ?_ ?_ ?_⟩
  exact fun ρ => by
    simp only [Nat.Primes.Prism.w, ea, norm_mul, hp.ne'.log_mul (norm_ne_zero_iff.mpr nr), neg_add,
    wr, pow_zero, div_one, Z]
  exact fun h0 => ny <| by grind
  intro i
  rw [P.teich_w this i (0, e)]
  simp [Nat.Primes.Prism.w, P.ev_teich.infer1 _ _ hy', Z]
  refine auxLemma' (this.mul_mem P.isTeich_teich.infer2) ?_
  rw [map_mul, ez, P.ev_teich.infer1 _ _ hx']
  exact sm hx
  refine auxLemma' P.isTeich_teich.infer2 ?_
  rw [P.ev_teich _ _ _ hxy]
  exact sm hdx
  intro τ
  simpa [sq z, mul_assoc, mul_comm a, ← mul_sub] using dvd_mul_of_dvd_right (dv τ) _
  intro τ
  let t := t₀ + P.xi 0 * t₁
  have :=
    P.clear (v.jetsBranch 0 τ) (s.jetsHot v τ) (s.jetsCold v τ) x y hx' hy' hxy <| by
      simp [FinPlace.jetsBranch, ex, er]
  convert dvd_add (this.dvd_mul_of_dvd_right z) (dvd_mul_of_dvd_left (dv τ) t) using 1
  unfold t t₀ t₁ z FinPlace.jetsBranch
  ring
instance _root_.Jets.ample_neBot : Nat.Primes.ample p |>.NeBot :=
  Filter.comap_neBot fun _ h =>
    by
    exact (Filter.mem_atTop_sets.mp h).elim fun _ h =>
      (Jets.exists_budget ..).elim fun b hb => by use b, h.infer1 hb
abbrev _root_.Nat.Primes.Budget.alphabet {p} (b : Nat.Primes.Budget p) (K : Type)
    [Field K] :=
  Nat.ModO K <| p.val ^ b.n
def _root_.Spectral.Input.markerGroup (s : Spectral.Input K) (i : s.Rows) :=
  Finset.univ.filter (s.slot · = i)
variable (P₁ : v.resPrime.Prism K) (s)
def _root_.Spectral.Input.collisions i :=
  letI : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  P₁.contacts (s.markerGroup i) (v.jetsBranch 0)
def _root_.Spectral.Input.markerLoss :=
  Real.cyclicFreq.width * ∑ i, s.collisions P₁ i
theorem _root_.Jets.Marker.loss_nonneg : 0 ≤ s.markerLoss P₁ := by
  let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  exact
    Real.cyclicFreq.width_pos.le.mul_nonneg (Finset.sum_nonneg fun i _ => P₁.contacts_nonneg.infer2)
structure _root_.Spectral.Input.Active (s : Spectral.Input K) (P₁ : v.resPrime.Prism K)
    (j : ℕ) (g : b.Strip) (t x : ℝ) hx where
  flat : g.Flat (Real.cyclicFreq.scale x hx) t
  high : ∀ i, g.High (Real.cyclicFreq.scale x hx) <| j ^ 2 * s.collisions P₁ i
theorem _root_.Spectral.Input.eventually_active j x hx :
    ∀ᶠ t in Filter.atTop,
      ∀ᶠ b in v.resPrime.ample,
        Spectral.Input.Active s P₁ j (b.stripRect (Real.cyclicFreq.scale x hx) t) t x hx := by
  let D := Real.cyclicFreq.scale x hx
  have : ∀ᶠ t in Filter.atTop, ∀ i, j ^ 2 * s.collisions P₁ i / D.lo ≤ t :=
    Filter.eventually_all.mpr fun _ => Filter.eventually_ge_atTop.infer1
  filter_upwards [Filter.eventually_ge_atTop 0, this] with t ht this
  filter_upwards [Jets.ample_energy .. |>.mono fun _ => ht.rect_flat] with b hf
  use hf, fun i => .intro hf.onBand fun r hr => ?_
  simpa [hf.of_mem hr] using Trans.trans (D.pos.div_le_iff₀'.mp this.infer1)
      (hr.1.mul_le_mul_of_nonneg_right ht)
variable (T : L.Frame P b) {s}
def _root_.Ultrafilter.Series.Frame.entry (i : s.Rows) k :
    (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom.infer1 i)
def _root_.Ultrafilter.Series.Frame.mark (s : Spectral.Input K) I j g :=
  Finset.univ.sup fun τ => T.jet I (v.jetsBranch 0 τ) j g |>.pull (T.entry (s.slot τ))
theorem _root_.Ultrafilter.Series.Frame.cap_mark [IsGalois ℚ K] {j g t x hx}
    (a : s.Active P j g t x hx) I :
    1 ≤ j →
      j ≤ 2 →
        (T.mark s I j g).cap =
          j * Module.finrank ℚ K * Real.cyclicFreq.len * t - j ^ 2 / x * s.markerLoss P :=
              fun hj₀ hj => by
            let : LinearOrder Gal(K/ℚ) := IsWellOrder.linearOrder WellOrderingRel
            have : Function.Injective (v.jetsBranch 0) := fun _ _ h => v.emb_inj
                (congrArg Prod.snd h)
            have «cap» i := T.cap_joint I (fun _ _ => Nat.zero_le.infer1) this.injOn hj₀ hj
                <| a.high i
            have :
              T.mark s I j g =
                Finset.univ.sup fun i =>
                  T.joint I j (s.markerGroup i) (v.jetsBranch 0) g |>.pull T.lit |>.pull fun _ =>
                    Pi.evalAddMonoidHom.infer1 i
            exact eq_of_forall_ge_iff fun _ => by
              simp only [Ultrafilter.Series.Frame.mark, Ultrafilter.Series.BProbe.pull_pull,
                Ultrafilter.Series.Frame.joint, Ultrafilter.Series.BProbe.pull_finset_sup,
                Spectral.Input.markerGroup, Finset.sup_le_iff, Finset.mem_univ, true_implies,
                Finset.mem_filter, true_and]
              exact ⟨fun h _ τ e => e ▸ h τ, fun h τ => h _ τ rfl⟩
            simp_rw [this, Ultrafilter.Series.BProbe.cap_tuple,
              T.cap_lit
                  (by
                    apply a.flat.onBand.simple
                    change x * Real.cyclicFreq.hi ≤ _ * (x * Real.cyclicFreq.lo)
                    rw [mul_left_comm]
                    exact
                      mul_le_mul_of_nonneg_left
                        ((show Real.cyclicFreq.hi ≤ 2 * Real.cyclicFreq.lo by
                              norm_num [Real.cyclicFreq, q]).trans
                          (mul_le_mul_of_nonneg_right (mod_cast v.resPrime.prop.two_le)
                            Real.cyclicFreq.pos.le))
                        hx.le) <|
                T.joint_le.infer1 _ _ _ _,
              «cap», a.flat.area, Band.len_scale, Band.width_scale]
            rw [Finset.sum_sub_distrib, Finset.mul_sum.infer3.symm, Finset.sum_mul.infer3.symm,
              (by
                simpa [Spectral.Input.markerGroup, ← Nat.card_eq_fintype_card,
                  IsGalois.card_aut_eq_finrank] using Finset.univ.sum_fiberwise s.slot fun _ =>
                      (1 : ℝ) :
                ∑ i, ((Spectral.Input.markerGroup s i).card : ℝ) = Module.finrank ..),
              Finset.mul_sum.infer3.symm, Finset.mul_sum.infer3.symm, Spectral.Input.markerLoss]
            unfold Spectral.Input.collisions
            ring
end
variable {R : Type}
section
variable {P : v.resPrime.Prism K} {b : v.resPrime.Budget} (c : s.Clearing v P)
  (T : L.Frame P b) (I) {s}
def _root_.Ultrafilter.Series.Frame.envelope g :=
  T.C.star c.a <| T.joint I 2 Finset.univ (fun σ => (0, σ)) g
theorem _root_.Ultrafilter.Series.Frame.le_envelope g σ :
    T.C.star c.a (T.jet I (0, σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono.infer1 <| Finset.le_sup (f := fun σ => T.jet ..) Finset.mem_univ.infer1
variable {I} {Y : TyOn ι} [AddCommGroup.Each Y] [Finite.Each Y] {X} [CommRing.Each X]
  [CommRing R] (C : u.Coeff R X) (f g : ∀ i, Y i →+ X i)
def _root_.Ultrafilter.Coeff.row x y i :=
  (C.act x i).comp (f i) + (C.act y i).comp (g i)
variable [Finite.Each X] (Q : L.BProbe I X) (T : L.Frame P b)
theorem _root_.Ultrafilter.Coeff.row_le x y :
    Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_add_le
theorem _root_.Ultrafilter.Coeff.row_star x y a :
    (C.star a Q).pull ((C.row f g x) y) = Q.pull (C.row f g (a * x) (a * y)) := by
  rw [Ultrafilter.Coeff.star, Ultrafilter.Series.BProbe.pull_pull]
  apply Ultrafilter.Series.BProbe.pull_congr
  filter_upwards [C.mul a x, C.mul a y]
  simp_all [Ultrafilter.Coeff.act_apply, Ultrafilter.Coeff.row]
  grind
theorem _root_.Ultrafilter.Coeff.row_mod {x y x' y' a} :
    C.star a Q = ⊥ →
      a ∣ x - x' → a ∣ y - y' → Q.pull ((C.row f g x) y) ≤ Q.pull (C.row f g x' y') := by
  intro h hx hy
  have := C.row_le f g Q (x - x') (y - y')
  rw [C.kill_dvd h hx, C.kill_dvd h hy] at this
  apply
    Trans.trans (Ultrafilter.Series.BProbe.pull_congr _ _)
      (Trans.trans Ultrafilter.Series.BProbe.pull_add_le.infer3 (sup_le this.trans.infer1 le_rfl))
  filter_upwards [C.add (x - x') x', C.add (y - y') y']
  simp [Ultrafilter.Coeff.row, Ultrafilter.Coeff.act_apply]
  grind
  simp_all
variable {g₁} (α β : ∀ i, Y i →+ T.X i) (c : s.Clearing v P) (I)
theorem _root_.Ultrafilter.Series.Frame.ceil_block m j {t} (h : g₁.Ceil t) :
    T.block I m j g₁ |>.Ceil t :=
  T.ceil_F I g₁ h |>.of_le (T.block_le.infer2 _ _)
def _root_.Ultrafilter.Series.Frame.requests I s D U :=
  Finset.univ.sup fun τ =>
    (T.jet I (v.jetsBranch 0 τ) 2 (b.stripRect D U)).pull
      (T.C.row α β (P.of (s.jetsHot v τ)) (P.of (Spectral.Input.jetsCold s v τ)))
def _root_.Ultrafilter.Series.Frame.common :=
  T.C.row α β c.z <| c.t₀ + P.xi 0 * c.t₁
variable (s) {I}
def _root_.Ultrafilter.Series.Frame.Covers (G : L.BProbe I Y) t :=
  ∀ Q : Ultrafilter.Series.BProbe .., Q.Ceil t → Q.pull α ≤ G
def _root_.Spectral.Input.remainder A U D :=
  Module.finrank ℚ K * (2 * (U - A) * D.len - (s.flag v₁).psi D - 2 * s.δ v₁ * D.width) +
    2 * Real.log (v₁.abv (discr K)) * D.width
def _root_.Spectral.Input.Priced (P : v₁.resPrime.Prism K) b A U D :=
  ∀ {ι u} {L : Ultrafilter.Series u} (T : L.Frame P b) {I} {Y : TyOn ι}
    [AddCommGroup.Each Y] [Finite.Each Y] {α β} {G : L.BProbe I Y},
    T.Covers α G (A + (s.flag v₁).w / 2) →
      T.Covers β G (A - (s.flag v₁).w / 2) →
        (T.requests α β I s D U).defect G ≤ s.remainder v₁ A U D
variable (b)
abbrev _root_.Spectral.Input.flagOverlapCoord :=
  s.overlapCoords → b.alphabet K
variable {s b}
def _root_.Jets.FlagOverlap.entry : s.Rows → s.flagOverlapCoord b →+ b.alphabet K := fun r =>
  Pi.evalAddMonoidHom.infer1 <| .inl r
def _root_.Jets.FlagOverlap.rows : s.flagOverlapCoord b →+ s.Rows → b.alphabet K :=
  AddMonoidHom.pi Jets.FlagOverlap.entry
def _root_.Sum.flagOverlapCipher (r : s.Rows) : s.flagOverlapCoord b →+ b.alphabet K
    where
  toFun x := x (.inl r) - ∑ i, Nat.modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x
    y := by
    simp [mul_add]
    abel
def _root_.Jets.FlagOverlap.flag (f : Fin 2 → ℤ) : s.flagOverlapCoord b →+ b.alphabet K
    where
  toFun x := ∑ i, f i * x (.inr i)
  map_zero' := by simp
  map_add' x
    y := by
    simp [mul_add]
    abel
variable (s b)
abbrev _root_.Spectral.Input.flagOverlapAlpha : s.flagOverlapCoord b →+ b.alphabet K :=
  Jets.FlagOverlap.flag (s.flag v).α
abbrev _root_.Spectral.Input.flagOverlapBeta : s.flagOverlapCoord b →+ b.alphabet K :=
  Jets.FlagOverlap.flag (s.flag v).β
variable {s b}
def _root_.Real.flagOverlapListen (t : ℝ) (f : (s.flagOverlapCoord b →+ b.alphabet K)) :
    L.BProbe I (s.flagOverlapCoord b) := t.bProbeTap.pull fun _ => f
def _root_.Real.flagOverlapTaps (A U : ℝ) : L.BProbe I (s.flagOverlapCoord b) :=
  (Finset.univ.sup fun xc => U.flagOverlapListen (Sum.flagOverlapCipher xc)) ⊔
    (Real.flagOverlapListen (A + (s.flag v).w / 2) (Spectral.Input.flagOverlapAlpha ..) ⊔
      Real.flagOverlapListen (A - (s.flag v).w / 2) (Spectral.Input.flagOverlapBeta ..))
def _root_.Ultrafilter.Series.Frame.flagOverlapLit (f : s.flagOverlapCoord b →+ b.alphabet K)
    i :=
  T.lit i |>.comp f
theorem _root_.Ultrafilter.Series.Frame.flagOverlapCovers
    {Q : L.BProbe I (s.flagOverlapCoord b)} f {t} :
    0 ≤ t → t.flagOverlapListen f ≤ Q → T.Covers (T.flagOverlapLit f) Q t := fun ht h R hr => by
      unfold Ultrafilter.Series.Frame.flagOverlapLit
      simpa [Ultrafilter.Series.BProbe.pull_pull.infer3.symm] using Trans.trans
          (LE.le.bProbePull_mono.infer1 (ht.le_tap.mpr (hr.pull ht _))) h
def _root_.Ultrafilter.Series.Frame.want I U τ :=
  T.jet I (v.jetsBranch 0 τ) 2 (b.stripRect Real.cyclicFreq U) |>.pull
    (T.flagOverlapLit (Jets.FlagOverlap.entry (s.slot τ)))
def _root_.Ultrafilter.Series.Frame.flagOverlapMarker s I U :=
  Finset.univ.sup <| T.want (s := s) I U
def _root_.Ultrafilter.Series.Frame.meet s I A U :=
  T.flagOverlapMarker s I U ⊓ Real.flagOverlapTaps A U
variable (s)
def _root_.Spectral.Input.flagOverlapGain A loss :=
  Module.finrank ℚ K *
        (2 * Real.cyclicFreq.len * A + (s.flag v₁).psi Real.cyclicFreq +
          2 * Real.cyclicFreq.width * s.δ v₁) -
      2 * Real.cyclicFreq.width * Real.log (v₁.abv (discr K)) -
    4 * loss
variable {n n' s}
def _root_.Dvd.dvd.flagOverlapLower : n ∣ n' → ι → (R → n'.ModO K) →+ R → Nat.ModO K n :=
  fun h i => AddMonoidHom.pi fun k => (h.jetsDown i).comp <| Pi.evalAddMonoidHom _ k
def _root_.Jets.FlagOverlap.mulAll : ℕ → ι → s.flagOverlapCoord b →+ s.flagOverlapCoord b :=
  fun n i =>
  AddMonoidHom.pi fun k =>
    (NumberField.RingOfIntegers.mulBy n i).comp (Pi.evalAddMonoidHom.infer1 k)
end
section
variable (F : Nat.Primes.Fontaine p) {K₁ p} [Field K₁] [NumberField K₁] [IsGalois ℚ K₁]
def _root_.Nat.Primes.Fontaine.eta s :=
  F.factor K₁ s |>.choose
variable (K₁) in
lemma _root_.Nat.Primes.Fontaine.xi_eq s : F.xi K₁ s = ∏ σ, F.eta s σ :=
  F.factor .. |>.choose_spec.1
lemma _root_.Nat.Primes.Fontaine.eta_dvd s σ : F.eta s σ ∣ F.xi K₁ s := by
  simp_all [F.xi_eq, Finset.dvd_prod_of_mem]
section
variable (s₁) (σ : p.Branch K₁)
lemma _root_.Nat.Primes.Fontaine.ev_eta : F.ev s₁ σ (F.eta s₁ σ) = 0 :=
  F.factor .. |>.choose_spec.2 σ
lemma _root_.Nat.Primes.Fontaine.kernel x : F.ev s₁ σ x = 0 ↔ F.eta s₁ σ ∣ x := by
  constructor
  intro
  let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s₁ τ
  have hc : F.xi .. = _ * c
  simpa [F.xi_eq] using ((Finset.mul_prod_erase _ _) (Finset.mem_univ σ)).symm
  have : F.xi K₁ s₁ ∈ nonZeroDivisors.infer1
  rw [mem_nonZeroDivisors_iff_left, Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.incl]
  intro x hx
  rw [_root_.Algebra.smul_def.infer2.symm, smul_eq_zero] at hx
  exact hx.resolve_left F.ξ_ne.infer1
  rw [hc, mul_mem_nonZeroDivisors] at this
  have h τ : F.ev s₁ τ (x * c) = 0
  by_cases h : τ = σ
  simp_all
  rw [map_mul, map_prod]
  exact mul_eq_zero_of_right.infer1 <| Finset.prod_eq_zero
      (Finset.mem_erase.mpr <| .intro h Finset.mem_univ.infer1) F.ev_eta.infer2
  let ⟨y, hy⟩ := F.xi_dvd s₁ _ h
  use y, mul_cancel_right_mem_nonZeroDivisors this.2 <| by rw [hy, hc, mul_right_comm]
  rintro ⟨_, rfl⟩
  simp [F.ev_eta]
lemma _root_.Nat.Primes.Fontaine.test_dvd x : F.eta s₁ σ ∣ F.test s₁ σ x :=
  (F.kernel ..).mp <| by simp [Nat.Primes.Fontaine.ev_test]
end
lemma _root_.Nat.Primes.Fontaine.ev_eta_ne {s t} {σ τ : p.Branch K₁} :
    (s, σ) ≠ (t, τ) → F.ev s σ (F.eta t τ) ≠ 0 := fun hne h => by
      have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0
      obtain ⟨⟩ := hx
      simp_all
      by_cases hs : s = t
      subst t
      exact hne <| Prod.ext rfl <| IsFractionRing.ringHom_ext fun x : 𝓞 K₁ => sub_eq_zero.mp
          (by simpa [F.ev_test] using vanish F.test_dvd.infer3)
      have := vanish F.eta_dvd.infer2
      rw [Nat.Primes.Fontaine.xi, F.ev_incl] at this
      exact F.atShift_ξ_ne hs this
lemma _root_.Nat.Primes.Fontaine.contact_unram (hd : ‖(discr K₁ : ℂ_[p])‖ = 1) s
    {σ τ : p.Branch K₁} : σ ≠ τ → ‖F.ev s σ (F.eta s τ)‖ = 1 := by
  refine fun hne => F.norm_ev_le.infer3 |>.eq_or_lt.resolve_right fun h => hne
      (hd.unram_ext fun x => ?_)
  rw [← F.ev_test]
  exact h.lt_of_le_of_lt (F.norm_ev_le_of_dvd.infer2 (F.test_dvd ..))
def _root_.Nat.Primes.Fontaine.dualEv : ℕ → p.Branch K₁ → F.R K₁ →+* DualNumber ℂ_[p] :=
  fun s σ =>
  RingHom.overPair (F.dual.comp (F.frob s).toRingHom) <|
    Algebra.algebraMap .. |>.comp σ.restriction
section
variable (s₁ σ)
lemma _root_.Nat.Primes.Fontaine.dualEv_incl x :
    F.dualEv s₁ σ (F.incl K₁ x) = F.dual (F.frob s₁ x) :=
  Jets.Over.pair_l ..
lemma _root_.Nat.Primes.Fontaine.dualEv_const x : F.dualEv s₁ σ (F.const K₁ x) = ⟨σ x, 0⟩ :=
  Jets.Over.pair_r ..
variable (K₁) in
def _root_.Nat.Primes.Fontaine.teich x :=
  F.incl K₁ <| F.br s₁ x
end
variable (K₁)
def _root_.Nat.Primes.Fontaine.prism : p.Prism K₁ :=
  .mk _ _ _ (fun i => F.ev_const i.1 i.2) (fun i => F.norm_ev_le i.1 i.2) (F.T.map _)
    (by
    rintro _ ⟨y, hy, rfl⟩ hn i
    simpa using
      (fun hx hne => by simpa only [F.atShift_T _ hx] using pow_ne_zero _ (hne.mt
          (F.T_zero_of hx)) :
          y ∈ F.T → y ≠ 0 → F.atShift _ y ≠ 0) hy fun h => by simp_all)
    (by simp_all [F.atShift_add_T]) (F.teich K₁) (fun s x =>
    ⟨_, F.br_mem .., rfl⟩) (fun s σ x hx => Trans.trans (F.ev_incl ..) (F.br_spec s hx)) _
    (fun s => by
    rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.ξ, map_sub]
    rfl) (fun i => F.eta i.1 i.2) (F.xi_eq K₁) (fun i => F.kernel i.1 i.2) F.ev_eta_ne
    F.D F.D_add F.D_mul (fun i a b x z hx hz h he =>
    by
    have ht {x} (hx) : F.dualEv i.1 i.2 (F.teich K₁ i.1 x) = ⟨x, F.D x⟩
    rw [Nat.Primes.Fontaine.teich, Nat.Primes.Fontaine.dualEv_incl, F.frob_br]
    exact TrivSqZeroExt.ext ((F.fst_dual _).trans (F.bracket_spec hx)) <| F.D_of hx
    have hf x : TrivSqZeroExt.fst (F.dualEv i.1 i.2 x) = F.ev i.1 i.2 x
    induction x using TensorProduct.induction_on
    simp
    simp [Nat.Primes.Fontaine.dualEv, Nat.Primes.Fontaine.ev, RingHom.overPair,
        Nat.Primes.Fontaine.atShift]
    tauto
    simp_all
    have eq : F.dualEv i.1 i.2 (F.xi K₁ i.1) = ⟨0, -1⟩
    rw [Nat.Primes.Fontaine.xi, Nat.Primes.Fontaine.dualEv_incl]
    ext <;> simp
    suffices ∀ y, F.dualEv i.1 i.2 y = 0 → F.eta i.1 i.2 ^ 2 ∣ y
      by
      apply this
      simp
      ext <;>
            simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_add,
              TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul] <;>
          simp [ht hz, ht hx, ht h, Nat.Primes.Fontaine.dualEv_const, eq, he] <;>
        ring
    intro y hh
    obtain ⟨y, rfl⟩ := F.kernel i.1 i.2 y <| by simp [← hf, hh]
    let ⟨_, hz⟩ := F.eta_dvd i.1 i.2
    have : TrivSqZeroExt.snd (F.dualEv i.1 i.2 (F.xi K₁ i.1 * y)) = 0 := by simp
        [hz, mul_right_comm, hh]
    rw [map_mul, DualNumber.snd_mul, eq, hf] at this
    rw [sq]
    exact mul_dvd_mul_left.infer1 (F.kernel.infer3 (by simpa))) (fun s =>
    by
    let T (σ : p.Branch K₁) := Finset.univ.filter (· < σ)
    let x σ := ∏ τ ∈ T σ, F.eta s τ
    let M := Matrix.of fun σ τ => F.ev s σ (x τ)
    have hm σ : ‖M σ σ‖ = ∏ τ ∈ T σ, ‖F.ev s σ (F.eta s τ)‖
    rw [norm_prod.infer2.symm, map_prod.infer3.symm]
    rfl
    have hp σ τ (h : τ ∈ T σ) : 0 < ‖F.ev s σ (F.eta s τ)‖
    exact
      norm_pos_iff.mpr
        (F.ev_eta_ne fun e => Finset.mem_filter.mp h |>.2.ne' (congrArg Prod.snd e))
    have hdiag σ := (hm σ).symm ▸ Finset.prod_pos <| hp σ
    have : ‖M.det‖ ^ 2 ≤ ‖(discr K₁ : ℂ_[p])‖
    let E := p.evaluation K₁
    rw [(by
        ext σ τ
        exact ((F.ev_repr ..) σ).symm : M = E * (F.atShift s).mapMatrix (Matrix.of _)),
      Matrix.det_mul, RingHom.map_det.infer2.symm, norm_mul, mul_pow, ← norm_pow E.det,
      Nat.Primes.Fontaine.branch_det]
    exact
      mul_le_of_le_one_right norm_nonneg.infer1
        (pow_le_one₀ norm_nonneg.infer1 F.norm_atShift_le.infer2)
    rw [M.det_of_isLowerTriangular <| fun σ τ this => by
      dsimp [M, x]
      rw [map_prod]
      exact Finset.prod_eq_zero (by simpa [T]) F.ev_eta.infer2,
      norm_prod] at this
    refine le_trans (le_of_eq ?_)
      (this.log_le_log (pow_pos (Finset.prod_pos (by solve_by_elim)) _))
    rw [Real.log_pow, Real.log_prod fun σ _ => hdiag σ]
    congr 2 with σ
    rw [hm, Real.log_prod fun τ this => hp σ τ this]) F.contact_unram fun hd s σ τ hm =>
    by
    apply le_antisymm
    have := F.kernel_prod_bound (F.ev_eta s σ)
    rwa [Finset.prod_eq_single_of_mem τ Finset.mem_univ.infer1 ..] at this
    intro υ _ hne
    exact
      F.norm_ev_le.infer3 |>.eq_or_lt.resolve_right fun this =>
        hne
          (hd.unram_ext
            (((by intro
                  simpa [F.ev_succ_test s] using
                    this.lt_of_le_of_lt (F.norm_ev_le_of_dvd _ _ F.test_dvd.infer3) :
                  Nat.Primes.Branch.Match.infer2)).overlap hm))
    simpa [← F.norm_ev_xi_succ s τ] using F.norm_ev_le_of_dvd _ _ F.eta_dvd.infer2
lemma _root_.Nat.Primes.Fontaine.lifts : F.prism K₁ |>.Lifts
    where
  lift m A B _ _ hp c o
    f := by
    let ⟨g, hg⟩ := F.lift m hp c
    use RingHom.overPair (f.comp g) o, Jets.Over.pair_r.infer2
    rintro _ ⟨y, hy, rfl⟩
    let ⟨z, hz, hθ⟩ := hg y hy
    use z, Trans.trans Jets.Over.pair_l.infer3 (congrArg.infer1 hz), fun σ =>
      Trans.trans F.ev_incl.infer3 ?_
    simp [F.atShift_T.infer1 hy, hθ]
  hom_ext hp f g ho
    ht :=
    Algebra.TensorProduct.ringHom_ext
        (F.hom_ext hp f.comp.infer1 g.comp.infer1 fun x hx => ht.infer1 ⟨x, hx, rfl⟩) <|
      RingHom.ext ho
end
section
variable [Field ι] [NumberField ι] [IsGalois ℚ ι] {v₂ : FinPlace ι}
  (Z : v₂.ScaledModel κ) [Z.WindowLaws]
  (hκ b)
def _root_.FinPlace.buildReindex (v : FinPlace ι) :=
  Equiv.ofBijective _ <| .intro v.emb_inj v.emb_surj
def _root_.Jets.Build.ghost (s : v₂.resPrime.jetsSlot ι) I g :=
  if hs : s.1 ≤ b.shifts then
    Z.buildHigh hκ b hs |>.heights I g |>.pull
      (Z.buildListen b s.1 ((FinPlace.buildReindex v₂).symm s.2) · |>.toAddMonoidHom)
  else ⊥
variable {Z hκ b} {P : v₂.resPrime.Prism ι} {C : Z.U.Coeff P.R (Z.buildX b)}
variable {s₁} in
lemma _root_.LE.le.ghost_tracks (hs : s₁.1 ≤ b.shifts) I :
    Jets.Build.Tracks <| Jets.Build.ghost Z hκ b s₁ I := by
  unfold Jets.Build.ghost
  simpa [hs] using Z.buildHigh hκ b hs |>.tracks I |>.pull _
variable (hC : Z.Placed b C) (hκ)
def _root_.LT.lt.buildAssemble : Z.series.Frame P b
    where
  X := _
  literal := Z.buildLit b
  C := C
  compatible := hC.compatibility
  F := Z.mainProbe hκ b
  cap_F I
    g := by
    let Q :=
      Finset.univ.sup fun i : Jets.Over.Ix ι =>
        (FinPlace.ScaledModel.buildBase Z hκ b I g).pull fun j => Pi.evalAddMonoidHom _ i
    rw [(by
        rw [Ultrafilter.Series.BProbe.pull_finset_sup]
        simp_rw [Ultrafilter.Series.BProbe.pull_pull]
        rfl : Z.mainProbe hκ b I g = Q.pull _),
      Ultrafilter.Series.BProbe.cap_pull.infer2 <|
        Filter.Eventually.of_forall fun _ => Jets.Over.equiv.surjective]
    simp [Q, Ultrafilter.Series.BProbe.cap_tuple, FinPlace.ScaledModel.Project.cap,
      mul_left_comm]
  ceil_F _ _ := Jets.Build.tracks_main.ceil
  sup_F _ := Jets.Build.tracks_main.sup
  cool_F _ := Jets.Build.tracks_main.cool
  interp_F _ := Jets.Build.tracks_main.curved
  saturate I g _ a₁ hD
    hg := by
    refine
      le_antisymm (hg.1.le_tap.mpr ((Jets.Build.tracks_main.ceil hg.ceil).pull hg.1 _))
        (Ultrafilter.Series.BProbe.le_iff.mpr fun W z hz => ?_)
    let ⟨ht, hz'⟩ := Ultrafilter.Series.BProbe.has_pull.mp hz
    have tz := (Ultrafilter.Series.World.has_tap.mp ht).1
    rw [hg.1.raw_tap, Ultrafilter.Series.World.has_tap]
    let := Nat.modOEquiv (Jets.Over.basis ι) (v₂.resPrime.val ^ b.n)
    have hm : W.At a₁.coneUp fun j ω => this (z j ω) := by
      let c j := ZMod.castHom (ringChar.dvd Jets.Build.t_cast.infer3) (Z.buildT b.n j)
      refine Ultrafilter.Series.World.known_pi.mpr fun i => ?_
      let f z := this z i |>.val
      let x := fun j ω => f (z j ω)
      have H {k} hk
        (hx :
          W.Has ((Z.deep hκ b hk).heights I g).raw fun j ω => (x j ω : Z.buildT k j)) :
        W.At a₁.coneUp fun j ω => x j ω % v₂.resPrime.val ^ k
      induction k
      simpa [Nat.mod_one] using W.at_const.infer2
      rename_i k ih
      let M := Z.deep hκ b hk
      have hy :=
        ih (by omega) <|
          by
          let ⟨y, hy, he⟩ := Ultrafilter.Series.World.has_push M.surj hx
          rw [Z.view_full.symm] at hy
          have := hy.mono (Z.view_pull_trunc_le (M.pos.radial_strip g) k.le_succ)
          have := Ultrafilter.Series.World.has_pull.mp this |>.2
          rw [Z.view_full] at this
          refine
            Ultrafilter.Series.World.has_push (Z.deep hκ b (by omega)).surj |>.mpr
              ⟨_, this, funext fun j => funext fun ω => ?_⟩
          exact Trans.trans (congrArg k.le_succ.wTrunc (he.congrFun j ω)) map_natCast.infer2
      let d m := ((m / v₂.resPrime.val ^ k :) : ZMod v₂.resPrime.val)
      have he m :
        m % v₂.resPrime.val ^ (k + 1) =
          m % v₂.resPrime.val ^ k + v₂.resPrime.val ^ k * (d m).val
      simp [pow_succ, Nat.mod_mul, d]
      simp_rw [he]
      apply hy.map₂ _ fun _ m z => m + v₂.resPrime.val ^ k * (z : ZMod v₂.resPrime.val).val
      apply
        Z.digit b hD hg (mul_pos ((pow_pos (NumberTheory.prime_pos v₂.resPrime)) _) M.pos) _
      have :=
        Z.view_pull_final (p := v₂.resPrime.val) (c := I.cutFull) (n := k)
          (M.pos.radial_strip g)
      simp [← div_eq_inv_mul, div_div, Z.view_full] at this
      rw [this.symm, ← M.pull]
      have := ht.tap_map fun j m => ((d (f m)).val : Z.R j)
      refine
        Ultrafilter.Series.World.has_pull.mpr
          ⟨this, Ultrafilter.Series.BProbe.has_pull.mpr <| .intro this.tap_map.infer1 ?_⟩
      apply
        (hx.sub
            ((Ultrafilter.Series.World.has_tap.mpr
                  ⟨(tz.map fun _ m => f m % v₂.resPrime.val ^ k).map _, hy.map _⟩).mono
              ((M.tracks I).ceil hg.ceil))).congr
      refine Filter.Eventually.of_forall fun j => funext fun ω => ?_
      have := by
        simpa [Jets.Build.t_cast ..] using
          congrArg (Nat.cast (R := Z.buildT (k + 1) j))
            (Nat.mod_add_div (x j ω) (v₂.resPrime.val ^ (k + 1)))
      rw [he] at this
      push_cast at this
      refine Trans.trans (sub_eq_iff_eq_add'.mpr this.symm) (Eq.symm ?_)
      rw [show (v₂.resPrime.val : Z.buildT (k + 1) j) ^ k = Nat.wittW.final 1 from
          TruncatedWittVector.ext Nat.Red.cast_self.slot_p_pow.infer1,
        mul_comm]
      simpa [d] using
        map_nsmul Nat.wittW.final (d (x j ω)).val (1 : Nat.Red.infer2)
      have :=
        H le_rfl
          (by
            refine
              ((Jets.Build.has_main.mp hz').2 i).congr
                (Filter.Eventually.of_forall fun j => funext fun ω => ?_)
            let ⟨w, hw⟩ := Nat.ModO.modO_surjective (z j ω)
            unfold x f
            erw [hw.symm]
            change (Jets.Over.basis ι |>.baseChange _).repr (1 ⊗ₜ[ℤ] w) i = _
            simp [← map_natCast (c j), this])
      exact (this.map fun _ m => (m : ZMod.infer1)).congr (by simp [x, f])
    exact
      .intro tz
        <| hm.map.infer1 |>.congr
          (Filter.Eventually.of_forall fun _ => funext fun _ => this.symm_apply_apply.infer1)
  stable I g
    z := fun _ _ hx =>
    Ultrafilter.Series.BProbe.has_pull.mpr
      ⟨hx.mono (Z.mainProbe hκ b I g).floor, hx.has_main_mul z⟩
  teich I c s f g hc hne
    hg := by
    let ⟨z, hz, ⟨hn, hw, he⟩⟩ := hC.teich hc hne
    rw [hw s] at hg
    rw [FinPlace.ScaledModel.mainProbe, Ultrafilter.Series.BProbe.pull_finset_sup]
    refine rfl.sup_congr fun i _ => ?_
    rw [←
      (by
        let M := Z.deep hκ b le_rfl
        apply Ultrafilter.Series.BProbe.pull_inj _ (Filter.Eventually.of_forall M.surj)
        rw [Ultrafilter.Series.BProbe.pull_pull]
        refine
          Trans.trans (Ultrafilter.Series.BProbe.pull_congr _ ?_)
            (Ultrafilter.Series.BProbe.pull_pull (FinPlace.ScaledModel.buildBase ..)
                (fun _ => (Nat.wittW.map (Nat.redMk v₂.resPrime.val)).toAddMonoidHom)
                (fun ξ₁ => .mulLeft (Nat.wittW.teich (Z.sec b.n z ξ₁))) |>.symm.trans
              ?_)
        simp
        apply Eq.raw_injective
        rw [Ultrafilter.Series.BProbe.raw_pull, M.pull, M.pull, Z.view_full.symm]
        have := M.pos.radial_strip f
        refine Cone.up_zero.symm ▸ (FinPlace.ScaledModel.view_pull_scale this
            (Z.val_sec b.n hz hn)).trans ?_
        rw [Z.view_full]
        apply
          Z.win_congr
            (this.tilt (hκ.le.mul_nonneg (neg_nonneg.mpr (Real.log_nonpos norm_nonneg.infer1 hz))))
            (M.pos.radial_strip g)
        refine fun r hr => hg _ (hr.div_pos M.pos) ▸ ?_
        congr 2
        have := NumberTheory.prime_pos v₂.resPrime
        field_simp :
        (FinPlace.ScaledModel.buildBase Z hκ b I f).pull
            (fun ξ₁ =>
              .mulLeft (Nat.wittW.teich (Nat.redMk v₂.resPrime.val (Z.sec b.n z ξ₁)))) =
          FinPlace.ScaledModel.buildBase Z hκ b I g),
      Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_pull]
    exact Ultrafilter.Series.BProbe.pull_congr.infer1 <| he.mono fun j hj x => (by simp
        [hj, Jets.Over.proj_l_mul] : i.overProj (C.rep c j * x) = _)
  gate a f g h _ x y he hx
    hy := by
    refine a.mid_le.has_focus_main.mpr <| .intro ?_ fun i => ?_
    let ⟨tx, ax⟩ := Ultrafilter.Series.World.has_tap.mp (Jets.Build.has_main.mp hx).1
    let ⟨ty, ay⟩ := Ultrafilter.Series.World.has_tap.mp (Jets.Build.has_main.mp hy).1
    exact
      Ultrafilter.Series.World.has_tap.mpr
        ⟨(tx.mono a.left_le).mul (ty.mono a.right_le), ax.mul ay⟩
    refine
      (Ultrafilter.Series.World.has_sum (d := Finset.univ) (x := fun k =>
            (fun j ω => i.overProj <| Jets.Over.r (Jets.Over.basis ι k) * x j ω) * fun j ω =>
              k.overProj (y j ω))
            fun k _ => ?_).congr
        (Filter.Eventually.of_forall fun j => funext fun ω => ?_)
    let P := Z.deep hκ b le_rfl
    let ⟨β, hβ⟩ := P.mul
    let ⟨x', hx', ex⟩ :=
      Ultrafilter.Series.World.has_push P.surj
        ((Jets.Build.has_main.mp
              (hx.has_main_mul fun _ => Jets.Over.r <| Jets.Over.basis ι k)).2
          i)
    let ⟨y', hy', ey⟩ :=
      Ultrafilter.Series.World.has_push P.surj ((Jets.Build.has_main.mp hy).2 k)
    rw [ex.symm, ey.symm]
    have :=
      Z.has_view_bilin_mixed (D := .mk a.all a.mid a.mid_le) (P.pos.radial_strip f)
        (P.pos.radial_strip g) (P.pos.radial_strip h) le_rfl le_rfl a.left_le a.right_le
        (by
          simpa [div_eq_inv_mul] using
            (by intro s hs t ht u hu _ _ _ _ _ hr ha hv
                let := a.radii hs ht hu hr.le ha hv
                exact he hr ha this.1 this.2 : Cone.Sector.EnergyLe ..).dilate <| inv_pos.mpr P.pos)
        β hx' hy'
    rw [FinPlace.ScaledModel.view, Cone.up_zero, P.pull.infer2.symm,
        Ultrafilter.Series.BProbe.raw_pull, ←
      Cone.Sector.Probe.pull_focus _ _ _ a.mid_le, Ultrafilter.Series.World.has_pull] at this
    exact this.2.congr (Filter.Eventually.of_forall fun _ => funext fun _ => hβ.infer3)
    rw [Pi.mul_apply, Pi.mul_apply, Jets.Over.proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    congr with i
    simp
    ring
  ghost := Jets.Build.ghost Z hκ b
  ghost_le {s} hs I
    g := by
    refine Ultrafilter.Series.BProbe.le_iff.mpr fun W x hx => ?_
    let ⟨ht, hb⟩ := Jets.Build.has_main.mp hx
    rw [Jets.Build.ghost, dite_eq_left hs, Ultrafilter.Series.BProbe.has_pull]
    let τ := v₂.buildReindex.symm s.2
    refine
      .intro ht
        <| (Ultrafilter.Series.World.has_sum (d := Finset.univ) fun i _ =>
              Z.buildHigh hκ b hs |>.has_mul
                  (FinPlace.ScaledModel.buildBranch Z b τ · (Jets.Over.basis ι i)) <|
                Z.has_late hκ b hs g (hb i)).congr
          (Filter.Eventually.of_forall fun j => funext fun ω => ?_)
    change _ = (Z.buildListen b) _ _ _ _
    rw [Finset.sum_apply]
    conv_rhs => rw [← (x j ω).sum]
    simp
    exact rfl.sum_congr fun _ _ => mul_comm.infer2
  ghost_killed {s} hs I
    g := by
    rw [Jets.Build.ghost, dite_eq_left hs, Ultrafilter.Series.BProbe.pull_pull]
    let τ := v₂.buildReindex.symm s.2
    have he : v₂.jetsEmb τ = s.2 := v₂.buildReindex.apply_symm_apply.infer1
    have := hC.eta s.1 τ
    rw [he] at this
    refine
      Trans.trans (Ultrafilter.Series.BProbe.pull_congr _ (this.mono fun j hj x => ?_))
        Ultrafilter.Series.BProbe.pull_zero.infer1
    change Z.buildListen b s.1 τ j (C.rep _ j * x) = 0
    simp_all
  sup_ghost hs I := (hs.ghost_tracks I).sup
  interp_ghost hs I := (hs.ghost_tracks I).curved
  cap_ghost_le hs I
    g := by
    rw [Jets.Build.ghost, dite_eq_left hs]
    apply Ultrafilter.Series.BProbe.cap_pull_le.infer2.trans
    simp [FinPlace.ScaledModel.Project.cap]
  le_cap_ghost {s} hs I g D t hD
    hg := by
    rw [Jets.Build.ghost, dite_eq_left hs, ←
      (by rw [hg.1.cap_tap, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm] :
        (Real.bProbeTap t :
              Ultrafilter.Series.BProbe Z.series I fun _ => ZMod v₂.resPrime.val).cap =
          g.area),
      Ultrafilter.Series.BProbe.scale_le.infer2.symm,
          Ultrafilter.Series.BProbe.cost_read_id.infer1.symm]
    refine
      Trans.trans (LE.le.cost_mono ?_)
        (Ultrafilter.Series.BProbe.cost_read_le (fun j z => z.val) _)
    intro W x
    rw [Ultrafilter.Series.BProbe.read, Ultrafilter.Series.BProbe.read, Beal.etype.worldSees_read,
      Beal.etype.worldSees_read]
    intro ⟨hw, hx⟩
    let ⟨ht, ha⟩ := Ultrafilter.Series.World.assigns_atom.mp hw
    use hw
    let := Z.buildHigh hκ b hs
    rw [hg.1.raw_tap, Ultrafilter.Series.World.has_tap]
    refine .intro ht <| Z.digit b hD hg this.pos (I := I) x ?_
    rw [this.pull.infer2.symm, Ultrafilter.Series.BProbe.has_pull]
    use
      Ultrafilter.Series.World.has_tap.mpr
        ⟨ht.map fun j z => (z.val : Z.R j), ha.map fun j z => (z.val : Z.R j)⟩
    exact
      Ultrafilter.Series.BProbe.has_pull.mp hx |>.2.congr
        (Filter.Eventually.of_forall fun j =>
          funext fun ω => map_natCast (Z.buildListen b s.1 (v₂.buildReindex.symm s.2) j) _)
lemma _root_.LT.lt.buildRealized :
    Ultrafilter.Series.Frame.Realized <| LT.lt.buildAssemble hκ hC := by
  intro n hn τ g W c x ht ha
  let l j z := Z.buildLit b j (Nat.modO _ z)
  let := τ⁻¹ • x
  let z := fun j ω => Z.glob j <| this j ω
  change W.Has ((Jets.Build.ghost Z hκ b _ ..).raw.focus ..) (fun j ω => l ..) ↔ _
  have ty : W.Typed c.I this := ht.map fun _ => (τ⁻¹ • ·)
  have ay := ha.map fun _ => (τ⁻¹ • ·)
  have : v₂.buildReindex.symm (FinPlace.jetsEmb ..) = τ := v₂.buildReindex.symm_apply_apply τ
  rw [Jets.Build.ghost, dite_eq_left (by omega), this, Ultrafilter.Series.BProbe.raw_pull, ←
    Cone.Sector.Probe.pull_focus.infer2.infer1 c.le, Ultrafilter.Series.World.has_pull,
    and_iff_right <| Ultrafilter.Series.World.has_tap.mpr ⟨ht.map l, ha.map l⟩]
  let := Z.buildHigh hκ b hn
  have :
    W.Has (Z.view c .id 0 _) z ↔
      W.Has (this.heights c.J g |>.raw.focus c.I 0) fun j ω =>
        Nat.redMk.infer1.toAddMonoidHom (z ..)
  rw [FinPlace.ScaledModel.view, Cone.up_zero, ← this.pull, Ultrafilter.Series.BProbe.raw_pull, ←
    (Cone.Sector.Probe.pull_focus _ _) _ c.le, Ultrafilter.Series.World.has_pull,
    and_iff_right <| Ultrafilter.Series.World.has_tap.mpr ⟨ty.map _, ay.map _⟩]
  rw [(by
      funext
      change
        ((FinPlace.ScaledModel.buildListen _ _) _ _) _ ((FinPlace.ScaledModel.buildLit _ _) _ _) =
          _
      rw [Jets.Build.lit_modO, Jets.Build.listen_r]
      rfl :
      fun j ω => FinPlace.ScaledModel.buildListen .. |>.toAddMonoidHom _ = fun j ω =>
        Nat.redMk.infer1.toAddMonoidHom z.infer2),
    this.symm]
  use .mk ty ay, fun h => h.has
end
variable {c : Beal.Cut} {d}
section
variable {W : L.World} {X Y : TyOn ι} [FiniteGroups X] [FiniteGroups Y] {P Q}
  {G : L.BProbe c.J Y} {x : W.Val X} {x₁ : R → W.Val (𝓞 K)}
def _root_.Ultrafilter.Series.World.Gets (W : L.World) (c : Beal.Cut) d
    (P : L.BProbe c.J X) x :=
  W.Has ((P.raw.shift (Real.coneUp d)).focus c.I 0) x
def _root_.Ultrafilter.Series.World.Gets.mono (hx : W.Gets c d P x) (h : Q ≤ P) :=
  Ultrafilter.Series.World.Has.mono hx
    (c.le.focus_mono (Cone.Sector.Probe.shift_le_shift_iff.mpr h))
theorem _root_.Jets.FlagOverlap.gets_sup :
    W.Gets c d (P ⊔ Q) x ↔ W.Gets c d P x ∧ W.Gets c d Q x := by
  simp [Ultrafilter.Series.World.Gets, Cone.Sector.Probe.shift_sup,
      Cone.Sector.Probe.focus_sup.infer3 c.le]
theorem _root_.Jets.FlagOverlap.gets_bot :
    W.Gets c d ⊥ x ↔ W.Has (Plane.probeMask c.J d.coneUp : c.I.Probe L X) x := by
  simp [Ultrafilter.Series.World.Gets, Cone.Sector.Probe.shift_tap]; rfl
theorem _root_.Jets.FlagOverlap.gets_all {α} {S : Finset α} {f} :
    W.Gets c d ⊥ x → (∀ i ∈ S, (W.Gets c d) (f i) x) → W.Gets c d (S.sup f) x := by
  induction S using Finset.induction_on
  simpa
  grind [Jets.FlagOverlap.gets_sup]
theorem _root_.LE.le.gets_pull (hd : 0 ≤ d) {f} (hx : W.Gets c d ⊥ x) :
    W.Gets c d (G.pull f) x ↔ W.Gets c d G fun i w => f i <| x i w := by
  have : ∀ r ∈ c.J, r.temp 0 ≤ r.temp d.coneUp := by simp_all
  rw [Jets.FlagOverlap.gets_bot] at hx
  simp [Ultrafilter.Series.World.Gets, Ultrafilter.Series.BProbe.raw_pull,
      Cone.Sector.Probe.shift_pull,
    Cone.Sector.Probe.pull_raise _ _ this, Cone.Sector.Probe.focus_sup.infer2.infer1 c.le,
    ← Cone.Sector.Probe.pull_focus.infer2.infer1 c.le, Ultrafilter.Series.World.has_pull]
  have :=
    hx.mono <| c.le.focus_tap.infer1 |>.ge.trans (c.le.focus_mono (Cone.Sector.Probe.tap_mono this))
  tauto
theorem _root_.LE.le.gets_cool (hd : 0 ≤ d) (hx : W.Gets c d ⊥ x) (hp : W.SuppliesAtCut c P x) :
    W.Gets c d (P.cool d) x := by
      simp [Ultrafilter.Series.World.Gets, P.shift_cool hd, Cone.Sector.Probe.focus_sup.infer3 c.le]
      use hp, Jets.FlagOverlap.gets_bot.mp hx
def _root_.Ultrafilter.Series.World.reduceTuple n (W : L.World) : (R → W.Val fun _ => 𝓞 K) →
    W.Val fun _ => R → Nat.ModO K n :=
  fun x i w j =>
  n.modO (x j i w)
variable [Finite R]
theorem _root_.Nat.flagOverlapBasal (hx : ∀ i, W.HasTapMod c d 0 <| x₁ i) n [NeZero n] :
    W.Gets c d ⊥ (W.reduceTuple n x₁) :=
  Jets.FlagOverlap.gets_bot.mpr
    (c.le.has_mask_pi.infer1.mpr fun i => (hx i).send_exact fun _ => n.modO.toAddMonoidHom)
end
variable (K)
theorem _root_.Jets.jets [Profiles] [IsGalois ℚ K] : JetAPI K := by
  have hzero {n} : 0 ≤ n := Nat.zero_le.infer1
  have hj2 : 1 ≤ 2 := of_decide_eq_true rfl
  have lo : Jets.Lower K
  refine fun v => ⟨v.resPrime.wittBuildModel.prism K, ?_⟩
  intro κ Z hκ b
  let ⟨_, hC⟩ := Z.buildPlace b (v.resPrime.wittBuildModel.lifts K)
  exact .intro _ <| hκ.buildRealized hC
  refine .mk ?_ ?_ ?_ (fun hk hu _ hw hl _ => lo.realizesProfile_frob_iff hk hu hw hl) ?_ ?_
  intro v κ L hk hu a D simple H pos low N _ dvd
  let ⟨P, av⟩ := lo v
  let ⟨T, h⟩ :=
    av L hk
      ⟨Real.log v.resPrime.val, Nat.prime_log_pos _, 0, 2, le_rfl, 1, by decide, by simp, ⟩
  exact
    ⟨Ultrafilter.Series.Frame.Taper.pack
        <| .mk (.mk hk h)
          (.mk hk simple pos.le <| by
            rwa [Real.need, mul_assoc, hk.inv_mul_le_iff₀, mul_comm D.hi])
          le_rfl dvd hu⟩
  intro v κ L hk hu c B simple H pos
  let ⟨P, av⟩ := lo v
  obtain ⟨b, T, h, room, _, _⟩ := L.jetsAvailable av hk _ 0 0
  exact ⟨T.sweepPack (.mk hk simple pos.le room) c h hu⟩
  · intro s v A hA
    refine (lo v).elim fun P hp => ⟨Spectral.Input.markerLoss s P, Jets.Marker.loss_nonneg.infer2,
        .intro ?_ ?_⟩
    filter_upwards [Spectral.Input.eventually_active s P 1 (1 / 2) <| by norm_num] with t ht
    let ⟨b, hb⟩ := ht.exists
    intro κ L hk I
    let ⟨T, hr⟩ := hp L hk b
    have h : Ultrafilter.Series.Frame.Ready T := .mk hk hr
    let g := b.stripRect (Real.cyclicFreq.scale (1 / 2) (by norm_num)) t
    let M := T.mark s I 1 g
    refine .intro <| .mk _ M.raw M.floor ?_ ?_
    rw [Cone.Sector.Probe.cap_zero, M.scale_cap.symm, T.cap_mark hb I le_rfl hj2]
    norm_num [mul_sub]
    rfl
    intro W x ht hf hp τ
    let D := Real.cyclicFreq.scale (κ / 2) <| h.pos.div_pos <| by norm_num
    refine
      h.realizesProfile_iff (g := g) hzero τ D.window_up.infer2 ?_ |>.mpr
        ⟨ht.infer1, hf.infer1, Ultrafilter.Series.World.supplies_full.mpr ?_⟩
    intro r hr
    rw [hb.flat.2 r hr, Jets.freq_zero]
    have := h.pos
    simp [Band.up, Real.rise, D, Band.mem_scale]
    grind
    exact
      (Ultrafilter.Series.BProbe.has_pull.mp
          (hp.mono
            (Ultrafilter.Series.BProbe.raw_mono
              (Finset.le_sup (f := fun σ => T.jet .. |>.pull _) (Finset.mem_univ τ))))).2
    let D := Real.cyclicFreq
    have price :
      ∀ᶠ U in Filter.atTop, ∀ᶠ b in v.resPrime.ample, Spectral.Input.Priced s v P b A U D
    obtain ⟨c⟩ := s.exists_clearing v P
    let := ∑ σ, P.coeta (0, σ) ^ 2 * c.a
    have hx σ : P.ev (0, σ) this ≠ 0
    rw [map_sum, Finset.sum_eq_single_of_mem σ Finset.mem_univ.infer1]
    simp [c.a_ne, Nat.Primes.Prism.coeta, Finset.prod_ne_zero_iff]
    exact fun τ hτ => P.ev_eta_ne fun h => by simp_all
    rintro τ _ h
    have : P.ev (0, σ) (P.coeta (0, τ)) = 0
    rw [P.ker]
    exact Finset.dvd_prod_of_mem.infer1 <| by simp [h.symm]
    simp_all
    let ⟨z, x, ⟨hz, ⟨hn, _, hd⟩⟩⟩ := P.common_teich Finset.univ _ 2 this fun σ _ => hx σ
    rw [P.xi_eq_prod.infer1.symm, Finset.sum_mul] at hd
    let : LinearOrder <| K →+* ℂ_[v.resPrime] := IsWellOrder.linearOrder WellOrderingRel
    let e (σ : v.resPrime.Branch K) := (0, σ)
    let H := 2 ^ 2 * P.contacts Finset.univ e + P.charge 2 Finset.univ e c.a
    filter_upwards [v.resPrime.designEventually D _ hA c.nonneg c.shift H
        (P.w_nonneg (v.jetsBranch 0 1) z)] with
      U h
    filter_upwards [h] with b hd2
    obtain ⟨R⟩ := hd2
    intro ι u L T I Y _ _ α β G ha hb
    let g := R.g
    have h : T.block I 0 2 (g.tilt (P.w (v.jetsBranch 0 1) z)) ≤ T.envelope c I g
    rw [← T.block_teich I _ _ _ hz hn,
      T.C.star_congr <| T.C.kill_dvd (T.kill_block I hzero le_rfl g) hd]
    refine Trans.trans T.C.star_sum.infer3 (Finset.sup_le fun σ _ => ?_)
    apply le_trans.infer1 <| T.le_envelope c I g σ
    rw [Ultrafilter.Series.Frame.jet, ← Ultrafilter.Coeff.star_mul]
    exact T.C.star_anti (T.stable_block I 0 2 g) dvd_mul_right.infer2
    have hj : 1 ≤ b.n
    have := b.big; omega
    let := (T.block I 0 1 R.extra).pull β ⊔ G
    refine
      Trans.trans (Ultrafilter.Series.BProbe.defect_triangle _ this _)
        (add_le_add
            (Trans.trans
              (LE.le.bProbeDefect_mono
                (Finset.sup_le fun τ _ => by
                  refine
                    Trans.trans
                      (LE.le.bProbePull_mono _
                        (by
                          rw [T.jet_teich I _ _ (c.teich.pow_mem _) <|
                              @fun he => by
                              simpa [P.teich_ne c.teich c.ne] using
                                congrArg (P.ev (v.jetsBranch 0 τ)) he,
                            Nat.Primes.Prism.w_pow, c.w]
                          exact T.jet_mono I _ _ R.target : T.jet .. ≤ T.C.star ..))
                      (le_trans ?_ <|
                        LE.le.bProbePull_mono.infer1 <| T.le_envelope c I _ (v.jetsEmb τ))
                  rw [Ultrafilter.Series.Frame.common, Ultrafilter.Coeff.row_star,
                    Ultrafilter.Coeff.row_star]
                  exact
                    T.C.row_mod α β _ (T.kill_jet I hzero le_rfl _) (c.alpha τ) (c.beta τ) :
                  T.requests α β I s D U ≤ (T.envelope c I R.g).pull (T.common α β c))
                (by
                  have auxLemma m j g {x} {t} (h : P.AtLeast x t) :
                    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t)
                  by_cases hx : x = 0
                  simp_all
                  rw [T.block_teich I _ _ (v.jetsBranch m 1) h.1 hx]
                  exact T.block_mono.infer3 <| Nat.Primes.Budget.Strip.le_of_pos fun r hr => by
                    simp only [Nat.Primes.Budget.Strip.tilt, Nat.Primes.Budget.Strip.lower]
                    gcongr
                    exact h.2 hx _
                  refine Trans.trans (T.C.row_le.infer2 _ _ _) (sup_le ?_ ?_)
                  refine le_sup_of_le_right <| ha _ ?_
                  refine
                    (T.ceil_block I 0 2 R.alpha |>.of_le
                          (auxLemma _ _ _ <| .intro c.teich fun _ i => c.w i)).of_le
                      (T.C.star_mono _ ?_)
                  exact sup_le T.block_one_le_two.infer3 ((T.block_mono I) _ _ R.order)
                  apply LE.le.bProbePull_mono _ T.C.star_add.infer3 |>.trans
                  have := T.kill_block I hzero hj2 R.h₁
                  simp at this
                  rw [Ultrafilter.Series.BProbe.pull_sup, Ultrafilter.Coeff.star_mul,
                    Ultrafilter.Coeff.star_sup.infer1 <| P.xi 0, this, bot_sup_eq, T.cancel_block]
                  apply
                    sup_le.infer1 <|
                      le_sup_of_le_left <|
                        LE.le.bProbePull_mono.infer1 <|
                          Trans.trans (auxLemma _ _ _ c.deriv) (T.block_mono I _ _ R.deriv)
                  rw [Ultrafilter.Coeff.star_sup, Ultrafilter.Series.BProbe.pull_sup]
                  refine sup_le_sup (by
                    exact
                    LE.le.bProbePull_mono.infer1 <|
                      Trans.trans (auxLemma _ _ _ c.value) (T.block_mono I _ _ R.beta₁)) ?_
                  exact
                    hb _
                      (((T.ceil_block I) _ _ R.beta₂).of_le (auxLemma.infer1 _ _ c.value)) :
                  (T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂).pull (T.common α β c) ≤
                    this))
              Ultrafilter.Series.BProbe.defect_pull_le.infer3)
            le_rfl |>.trans
          ?_)
    rw [LE.le.bProbeDefect_of_ge le_sup_right]
    refine
      (add_le_add le_rfl <|
            Trans.trans (le_rfl.bProbeDefect_mono (hb _ (T.ceil_block I 0 1 R.cold)))
              Ultrafilter.Series.BProbe.defect_pull_le.infer3).trans
        ?_
    have := T.block_eq_ker I hzero hj R.h₁
    simp at this
    rw [LE.le.bProbeDefect_of_ge,
      T.C.cap_ker_sup this <| Trans.trans (T.block_le _ _ _ _) (T.F_mono I R.order),
      Ultrafilter.Series.Frame.cancel_block,
      LE.le.bProbeDefect_of_ge <| T.block_mono I _ _ R.free_le]
    swap
    exact Trans.trans (sup_le (Trans.trans T.block_one_le_two.infer3
        (T.block_mono I _ _ R.shorter)) (T.block_mono I _ _ <| R.order.trans R.shorter)) h
    have hg := R.high
    have hs : ∀ i ∈ Finset.univ, (e i).fst ≤ b.shifts := by tauto
    have inj : Set.InjOn e ↑(Finset.univ : Finset (v.resPrime.Branch K)) :=
        fun _ _ _ _ => congrArg Prod.snd
    rw [Ultrafilter.Series.Frame.envelope, Ultrafilter.Coeff.cap_star,
      T.loss_joint_of I hs hj2 le_rfl (mul_nonneg sq_nonneg.infer1 P.contacts_nonneg.infer2)
        (fun _ => T.cap_joint I hs inj hj2 le_rfl) (fun _ _ => c.a_ne.infer1) hg,
      T.cap_joint I hs inj hj2 le_rfl (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..)))]
    unfold e
    simp [Nat.Primes.Prism.charge, c.a_w, Embeddings.card, T.cap_block I hzero hj]
    have disc : -Real.log (v.abv (discr K)) ≤ 2 * P.contacts Finset.univ fun σ => (0, σ)
    rw [v.discr_norm.symm, Nat.Primes.Prism.contacts]
    simp [Nat.Primes.Prism.w]
    exact P.contact_discr 0
    rw [Spectral.Input.remainder]
    have := D.width_pos
    linear_combination Module.finrank ℚ K * R.net + 2 * D.width * disc
    filter_upwards [Filter.eventually_ge_atTop 0, price, s.eventually_active P 2 1 one_pos] with
      U hu hg ha
    let ⟨e, he⟩ := exists_nat_gt <| Real.cyclicFreq.hi * U / Real.log v.resPrime.val
    rw [div_lt_iff₀ Nat.prime_log_pos.infer1] at he
    use v.resPrime.val ^ (e * 2), pow_pos v.resPrime.prop.pos _
    intro κ L hk N _ dvd c d hd
    obtain ⟨b, active, price, size, big⟩ :=
      (ha.and <|
          hg.and <|
            show ∀ᶠ b in v.resPrime.ample, _ ∧ e * 2 ≤ b.n from
              ⟨_, Filter.eventually_ge_atTop (Real.cyclicFreq.hi * (d + U), 0, e * 2), fun _ h =>
                ⟨(hd.add_nonneg hu).rect_flat h.1, h.2.2⟩⟩).exists
    let ⟨T, hr⟩ := hp L hk b
    have bd := pow_dvd_pow v.resPrime.val big
    obtain ⟨Q, hq, ceil⟩ :
      ∃ Q :
        Ultrafilter.Series.BProbe L.series c.J fun _ =>
          Spectral.Input.overlapCoords s → Nat.ModO K (v.resPrime.val ^ (e * 2)),
        Q.pull bd.flagOverlapLower = T.meet s c.J A U ∧ Q.Ceil U := by
      apply
        Ultrafilter.Series.BProbe.exists_descend
          ((hu.ceil_finset_sup fun _ _ =>
                  T.ceil_jet c.J _ 2 (hu.le_rect.mp le_rfl).2 |>.pull hu _ :
                Ultrafilter.Series.Frame.flagOverlapMarker .. |>.Ceil U).of_le
            inf_le_left)
          _ (fun _ => bd.surj_reduce.comp_left) (Jets.FlagOverlap.mulAll _)
      swap
      intro i x hx
      have aux j :
        ∃ z, NumberField.RingOfIntegers.mulBy (↑(v.resPrime.val ^ (e * 2) : ℕ)) i z = x j
      have hh : bd.jetsDown i (x j) = 0 := congrFun hx j
      generalize x j = z at *
      obtain ⟨z, rfl⟩ := z.modO_surjective
      rw [Jets.down_modO, Beal.modO_eq_zero] at hh
      obtain ⟨y, rfl⟩ := hh
      exact ⟨Nat.modO _ y, rfl⟩
      choose y hy using aux
      use y, funext hy
      refine le_bot_iff.mp (inf_le_left.bProbePull_mono.infer1.trans ?_)
      rw [Ultrafilter.Series.BProbe.pull_finset_sup]
      exact Finset.sup_le fun τ _ => by
        let := v.jetsBranch 0 τ
        have :=
          congrArg (fun q => q.pull fun _ => Jets.FlagOverlap.entry <| s.slot τ)
            (by
              rw [T.lit_mulBy, map_natCast,
                (by
                  rw [Nat.cast_pow, pow_mul,
                    T.C.star_congr <|
                      T.C.kill_dvd
                          (T.C.kill_down (T.jet_le c.J this 2 _)
                            (T.kill_teich_p_pow c.J _ _ <|
                              by
                              obtain ⟨onD, hc⟩ := hu.le_rect.mp le_rfl
                              apply onD.low hc |>.mono
                              rw [Jets.threshold_zero]
                              exact he.le)) <|
                        Trans.trans (dvd_of_eq sub_sub_cancel.infer2.symm)
                          sub_dvd_pow_sub_pow.infer3]
                  exact
                    T.C.kill_dvd (T.kill_jet c.J hzero le_rfl _)
                      (pow_dvd_pow_of_dvd
                        ((P.xi_def this.1 ▸ P.eta_dvd_xi this).trans sub_dvd_pow_sub_pow.infer3)
                        2) :
                  T.C.star _ .. = ⊥),
                Ultrafilter.Series.BProbe.pull_bot] :
              (T.jet c.J .. |>.pull T.lit).pull _ = ⊥)
        simp only [Ultrafilter.Series.BProbe.pull_pull, Ultrafilter.Series.BProbe.pull_bot] at this
        rw [Ultrafilter.Series.Frame.want, Ultrafilter.Series.BProbe.pull_pull]
        exact this.le
    let R := Q.pull <| Dvd.dvd.flagOverlapLower dvd
    have : Spectral.Input.flagOverlapGain s v A (s.markerLoss P) ≤ R.cap
    rw [Ultrafilter.Series.BProbe.cap_pull.infer2 <|
        Filter.Eventually.of_forall fun _ => dvd.surj_reduce.comp_left,
      ←
      Ultrafilter.Series.BProbe.cap_pull (Dvd.dvd.flagOverlapLower bd) Q <|
        Filter.Eventually.of_forall fun _ => bd.surj_reduce.comp_left,
      hq]
    simp at active
    have :
      (T.flagOverlapMarker s c.J U).defect (A.flagOverlapTaps U) ≤
        s.remainder v A U Real.cyclicFreq
    let := s.flag v
    apply
      (LE.le.bProbeDefect_mono
          (by
            have auxLemma τ x :
              Jets.FlagOverlap.entry (s.slot τ) x =
                Sum.flagOverlapCipher (s.slot τ) x +
                  (Nat.modO _ (s.jetsHot v τ) * s.flagOverlapAlpha b x +
                    Nat.modO _ (s.jetsCold v τ) * s.flagOverlapBeta b x)
            have he i : s.L .. = s.jetsHot .. * this.α i + s.jetsCold v τ * this.β i :=
              Spectral.Flag.coords ..
            change
              x _ =
                x _ - ∑ i, Nat.modO _ _ * x _ +
                  (_ * ∑ i, this.α i * x _ + _ * ∑ i, this.β i * x _)
            simp [he, add_mul, mul_assoc, mul_add]
            ring
            apply Finset.sup_le
            intro τ _
            let j := s.slot τ
            let f := T.flagOverlapLit j.flagOverlapCipher
            let :=
              T.C.row (T.flagOverlapLit (Spectral.Input.flagOverlapAlpha ..))
                (T.flagOverlapLit (s.flagOverlapBeta b)) (P.of (s.jetsHot v τ))
                (P.of (s.jetsCold v τ))
            refine
              Trans.trans
                (Ultrafilter.Series.BProbe.pull_congr _
                  (by
                    filter_upwards [T.compatible (s.jetsHot v τ),
                      T.compatible (s.jetsCold v τ)] with i h1 h2 x
                    have lp a : T.flagOverlapLit a i x = T.literal i _ := rfl
                    simp [f, this, lp, j, Ultrafilter.Coeff.row, Ultrafilter.Coeff.act_apply,
                      auxLemma, h1, h2] :
                    ∀ᶠ i in L.U,
                      ∀ x, Ultrafilter.Series.Frame.flagOverlapLit T _ i x = (f + this) i x))
                (Trans.trans (Ultrafilter.Series.BProbe.pull_add_le.infer2 _) (sup_le_sup ?_ ?_))
            apply T.flagOverlapCovers _ hu
            exact le_sup_of_le_left (le_rfl.le_sup_of_le (Finset.mem_univ j))
            exact T.ceil_jet _ _ _ (hu.le_rect.mp le_rfl).2
            exact le_rfl.le_sup_of_le (Finset.mem_univ τ) :
            Finset.univ.sup.infer1 ≤
              Real.flagOverlapTaps A U ⊔
                T.requests
                  (Ultrafilter.Series.Frame.flagOverlapLit T
                    (Spectral.Input.flagOverlapAlpha ..))
                  ..)
          le_rfl).trans
    rw [sup_comm, Ultrafilter.Series.BProbe.defect, sup_right_idem]
    exact price T (Ultrafilter.Series.Frame.flagOverlapCovers _ _ (by linarith
        [this.w_nonneg]) le_sup_left.le_sup_of_le_right) <| T.flagOverlapCovers _
        (sub_nonneg.mpr hA) le_sup_right.le_sup_of_le_right
    have hm :
      (T.flagOverlapMarker s c.J U).cap = (T.mark s c.J 2 (b.stripRect Real.cyclicFreq U)).cap
    rw [←
      Ultrafilter.Series.BProbe.cap_pull (Function.const _ Jets.FlagOverlap.rows) _ <|
        Filter.Eventually.of_forall fun _ x =>
          ⟨Sum.elim x 0, rfl⟩]
    simp [Ultrafilter.Series.Frame.mark, Ultrafilter.Series.BProbe.pull_finset_sup,
      Ultrafilter.Series.BProbe.pull_pull]
    rfl
    rw [Ultrafilter.Series.BProbe.defect_inf, hm, T.cap_mark active c.J hj2 le_rfl,
      Spectral.Input.remainder] at this
    rw [Spectral.Input.flagOverlapGain, Ultrafilter.Series.Frame.meet]
    linarith
    have via {W x} (hx : ∀ i, W.HasTapMod c d 0 <| x i) :
      Ultrafilter.Series.World.Gets W c d R .. ↔
        Ultrafilter.Series.World.Gets W c d (Ultrafilter.Series.Frame.meet T s c.J A U)
          (Ultrafilter.Series.World.reduceTuple _ W x)
    rw [← hq, hd.gets_pull (Nat.flagOverlapBasal hx _), hd.gets_pull (Nat.flagOverlapBasal hx _)]
    rfl
    refine .intro <| .mk (R.raw.shift <| Real.coneUp d) ?_ ?_ ?_ ?_ ?_
    simpa [Cone.Sector.Probe.shift_tap] using
      Cone.Sector.Probe.shift_le_shift_iff.mpr R.floor
    rw [add_comm.infer2, Cone.up_add, Cone.Sector.Probe.shift_tap.infer2.symm]
    exact Cone.Sector.Probe.shift_le_shift_iff.mpr <| ceil.pull hu _
    rw [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_shift, add_sub_cancel_right, R.scale_cap.symm]
    exact Ultrafilter.Series.BProbe.scale_le.infer2 |>.mpr this
    intro W x hx hf
    apply via hx |>.mpr
    have h : Ultrafilter.Series.Frame.Ready T := .mk hk hr
    apply Ultrafilter.Series.World.Gets.mono _ inf_le_left
    exact (Jets.FlagOverlap.gets_all <| Nat.flagOverlapBasal hx _) fun τ _ => by
      rw [Ultrafilter.Series.Frame.want, hd.gets_pull (Nat.flagOverlapBasal hx _)]
      apply
        (hd.gets_cool
            (Jets.FlagOverlap.gets_bot.mpr (hx.infer1.send_exact (T.global · |>.toAddMonoidHom)))
            (h.feeds hzero (hf τ) <| .intro size.ceil fun r _ hr => size.onBand (by simp_all))).mono
      rw [(T.jet_cool _ _) _ _ hd]
      obtain ⟨ho, hc⟩ := hu.le_rect.mp le_rfl
      refine (T.jet_mono _ _) _ <| ho.le fun r hr => (hc r (Real.cyclicFreq.mem_pos hr)).trans ?_
      simp [Nat.Primes.Budget.Strip.cool_apply, hd, size.of_mem, hr]
    intro W x hx hc ha hb
    apply via hx |>.mpr
    have auxLemma {t} (ht : 0 ≤ t) (f : Spectral.Input.flagOverlapCoord .. →+ b.alphabet K) {y}
      (hy : W.HasTapMod c (d + t) 0 y)
      (he : ∀ i w, f (W.reduceTuple _ x i w) = Nat.modO _ (y i w)) :
      Ultrafilter.Series.World.Gets W c d (t.flagOverlapListen f) (W.reduceTuple _ x)
    rw [Real.flagOverlapListen, hd.gets_pull (Nat.flagOverlapBasal hx _),
      Ultrafilter.Series.World.Gets, ht.raw_tap, Cone.Sector.Probe.shift_tap, add_comm,
      Cone.up_add.infer2.symm]
    simp_rw [he]
    exact hy.send_exact fun _ => Nat.modO.infer1 |>.toAddMonoidHom
    apply Ultrafilter.Series.World.Gets.mono _ inf_le_right
    rw [Real.flagOverlapTaps, Jets.FlagOverlap.gets_sup, Jets.FlagOverlap.gets_sup]
    refine
      ⟨?_, auxLemma (by linarith [s.flag v |>.w_nonneg]) _ ha ?_,
        auxLemma (sub_nonneg.mpr hA) _ hb ?_⟩
    refine
      Jets.FlagOverlap.gets_all (Nat.flagOverlapBasal hx _) fun i _ => auxLemma hu _ (hc i) ?_
    all_goals
      simp [Sum.flagOverlapCipher, Jets.FlagOverlap.flag, Ultrafilter.Series.World.reduceTuple]
  intro v κ L hk hu f hf s a t ha ht low le W c x hx basal
  let ⟨P, av⟩ := lo v
  let ⟨b, T, ⟨g, ⟨h, hs, hg⟩⟩⟩ := FinPlace.ScaledModel.frame_one av L hk hf
  have gl r hr : g r ≤ s.band.up ..
  simpa [hg r hr, ← Jets.freq_step] using le _ <| mul_pos hk hr
  let D := s.band.scale.infer1 <| inv_pos.mpr hk
  have d r : r ∈ D ↔ κ * r ∈ s.band := by rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  simp [Band.up, Real.rise, ← d, max_eq_right ht] at gl
  erw [← mul_smul v.bealFrob s.σ⁻¹ x,
    show FinPlace.bealFrob v * s.σ⁻¹ = (FinPlace.jetsTwist v s.σ)⁻¹ by simp [FinPlace.jetsTwist],
    h.realizesProfile_iff hs _ hf hg]
  use basal.typed, basal.floor,
    LE.le.supply_of_cool ha basal
      (h.feeds hzero hx <| by
        simp
        refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D <| by simp_all⟩
        have := gl r hr
        simp [Nat.Primes.Budget.Strip.cut, Nat.Primes.Budget.Strip.lower, Set.indicator]
        grind)
      ?_
  rw [(T.jet_cool _ _) _ _ ha, (T.jet_cool _ _) _ _ ha,
    (Function.ext_pos fun r hr => by
      have := gl r hr
      simp [Nat.Primes.Budget.Strip.cool_apply, ha, Nat.Primes.Budget.Strip.cut,
        Nat.Primes.Budget.Strip.lower, Set.indicator]
      grind : (g.cut D).cool a = g.cool a)]
  exact T.jet_twist hu hs _ _ le_rfl fun r hr => by
    rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, MulZeroClass.mul_zero]
    apply max_le (mul_pos (by norm_num) Nat.Primes.jetsThreshold_pos.infer2).le
    rw [hg _ hr, Nat.Primes.jetsThreshold, pow_one, mul_div_assoc.infer3.symm]
    exact hk.step_threshold <| low.infer1 <| mul_pos hk.freq_pos hr
  intro v κ L hk hu ι _ D t ht cover low W I x hx
  have := cover 1 one_pos |>.nonempty
  let := Fintype.ofFinite ι
  let ⟨a, _, ha⟩ := Finset.univ.exists_min_image (D · |>.lo) Finset.univ_nonempty
  let ⟨z, _, hz⟩ := Finset.univ.exists_max_image (D · |>.hi) Finset.univ_nonempty
  have hp := Nat.prime_one_lt v.resPrime
  have pp := one_pos.trans hp
  let localVal := D a
  let R := Nat.Primes.period v.resPrime _ <| div_pos localVal.pos pp
  have : R.hi = localVal.lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt _ hp
  rw [div_lt_iff₀ R.pos] at hN
  have le : t * R.hi ≤ κ * Real.log v.resPrime.val
  simpa [this] using mul_le_mul_of_nonneg_left localVal.lt.le ht |>.trans <| low a
  have hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W I.cutFull (R.up 0 t) <| σ • x
  intro σ
  let f (j : ι × Fin (N + 1)) r := D j.1 |>.up 0 t <| v.resPrime.val ^ j.2.val * r
  have hf j : Function.Window 0 <| f j := D j.1 |>.window_up .. |>.dilate <| pow_pos pp _
  refine
    FinPlace.ScaledModel.RealizesProfile.of_cover (s := Finset.univ) ?_
      (fun j _ => hf j |>.toRadial) (R.window_up ..).toRadial ?_
  rintro ⟨i, n⟩ _
  have hw := D i |>.window_up 0 t
  dsimp [f]
  generalize n.val = m
  induction m generalizing σ
  simp_all
  rename_i m ih
  simp_rw [pow_succ, mul_assoc]
  have := pow_pos pp m
  apply lo.realizesProfile_frob_iff hk hu (hw.dilate this) .. |>.mpr
  erw [← mul_smul v.bealFrob σ x]
  exact ih.infer1
  refine fun r hr => Function.comp_apply ▸ ?_
  apply
    le_trans <|
      mul_le_mul_of_nonneg_right (hr.le.le_mul_of_one_le_left hp.le.one_le_pow₀)
        (hw.le (this.mul_pos hr))
  by_cases hd : v.resPrime.val ^ m * r ∈ D i
  rw [((D i).up_of_mem _ _) hd, max_eq_right ht, mul_comm]
  exact mul_le_mul_of_nonneg_left hd.2.le ht |>.trans <| low i
  simpa [(D i).up_of_notMem _ _ hd] using by positivity
  intro r hr
  by_cases hr' : r ∈ R
  let ⟨i, n, hn⟩ := cover r hr
  obtain ⟨n, rfl⟩ :=
    Int.eq_ofNat_of_zero_le <| by
      by_contra! h
      exact
        ((hr'.2.trans_eq this).trans_le (ha i Finset.mem_univ.infer1)).not_ge
          (hn.1.trans (mul_le_of_le_one_left hr.le (zpow_le_one_of_nonpos₀ hp.le h.le)))
  use
    ⟨i, n,
      (Nat.lt_succ_of_lt <| by
        by_contra! ge
        exact
          hN.not_ge
            ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le <| by simp).trans
              (hn.2.le.trans (hz i Finset.mem_univ.infer1))))⟩
  simpa [R.up_of_mem _ _ hr'] using ((D i).up_of_mem _ _ hn).ge
  use (a, 0), Finset.mem_univ.infer1, R.up_of_notMem _ _ hr' |>.trans_le <| hf.infer1 |>.le hr
  let D := R
  have hd : Nat.Primes.Period v.resPrime D := rfl
  let ⟨P, av⟩ := lo v
  obtain ⟨b, T, h, he, _, hb⟩ := L.jetsAvailable av hk _ 0 1
  let R := D.scale.infer1 <| inv_pos.mpr hk
  have hr : Nat.Primes.Period v.resPrime R := by rw
      [Nat.Primes.Period, Band.scale_hi, Band.scale_lo, hd, mul_left_comm]
  have : R.hi * t ≤ Real.log v.resPrime.val
  rwa [Band.scale_hi, mul_assoc, mul_comm D.hi, hk.inv_mul_le_iff₀]
  have hf := ht.rect_flat (this.trans he)
  have hw r hr : b.stripRect R t r ≤ D.up 0 t (v.jetsFreq κ 0 * r)
  rw [Jets.freq_zero, hf.2 r hr]
  simp [Band.up, Real.rise, R, Band.mem_scale, mul_comm]
  have one τ := h.of_realizesProfile hzero (hx τ⁻¹) D.window_up.infer2 hw
  have := by simpa [one_smul Gal(K/ℚ) x] using hx 1
  have : W.Has (T.block .. |>.pull T.lit).raw _ :=
    Ultrafilter.Series.World.supplies_full.mp <|
      this.typed.supply_lit this.floor <|
        by
        rw [← T.joint_unram (v.discr_norm.trans hu) hzero le_rfl <| of_decide_eq_true rfl]
        apply
          (Ultrafilter.Series.World.SuppliesAtCut.supplies_finset_sup ((one 1).mono bot_le)).mpr
        intro σ _
        obtain ⟨τ, rfl⟩ := v.emb_surj σ
        exact one τ
  rw [T.lit_block I hr hf (hf.onBand.low hf.ceil |>.mono <| by simp_all) hb,
    Ultrafilter.Series.BProbe.has_pull, ht.raw_tap] at this
  have := Ultrafilter.Series.World.has_tap.mp this.2 |>.2
  simp at this
  rwa [pow_one] at this
