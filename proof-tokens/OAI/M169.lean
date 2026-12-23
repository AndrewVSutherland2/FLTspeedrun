import OAI.M168
import OAI.NumberTheory.Beal.JetBounds.Taper
import OAI.NumberTheory.Beal.Spectral.Basic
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
namespace OAI.NumberTheory.Beal.Jets
namespace WittBuild
open OAI.NumberTheory.Transcendence.Arith.Local
variable («p» : Nat.Primes)
local instance : Fact ¬IsUnit T p.val F OC «p» := ⟨P p_mem_maximalIdeal⟩
abbrev «B» := PreTilt F OC «p» «p»
abbrev «W» := WittVector «p» <| «B» «p»
local instance : IsDomain <| «B» «p» := P PreTilt.isDomain _ valuation_integers _
open Perfection
def seq : «B» «p» ≃* Perfection F OC «p» «p» := quotientMulEquiv .. |>.symm
variable {«p»}

lemma seq_zero x : P coeffMonoidHom 0 G seq «p» x = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

lemma seq_dvd {x y : Perfection F OC «p» «p»} : ‖P coeffMonoidHom 0 y‖ ≤ ‖P coeffMonoidHom 0 x‖ →
    x ∣ y :=
  by
  intro h
  let := coeffMonoidHom F OC «p» «p»
  have hi i : this i x ∣ this i y
  apply dvd_iff_norm_le.mpr
  apply le_of_pow_le_pow_left₀ G pow_ne_zero i p.prop.ne_zero <| norm_nonneg _
  rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  choose z hz using hi
  have pow i : this i x ^ p.val ^ i = this 0 x := coeffMonoidHom_pow_p_pow_self ..
  by_cases hx : this 0 x = 0
  use 1, extMonoid ν i J
  rw [mul_one, hz, eq_zero_of_pow_eq_zero <| pow i |>.trans hx, zero_mul]
  use mk z ν i J, extMonoid hz
  apply mul_left_cancel₀ (a := this i x) ν e by
    apply hx
    rw [← pow i, e, zero_pow <| pow_ne_zero _ p.prop.ne_zero]
  rw [← hz, ← coeffMonoidHom_pow_p' .., ← mul_pow, ← hz, coeffMonoidHom_pow_p']

lemma dvd_of_untilt {x y : «B» «p»} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  simpa using map_dvd V seq «p» symm (seq_dvd <|
      by rwa [seq_zero, seq_zero] : seq «p» x ∣ seq «p» y)

lemma surj_untilt z : ∃ x : «B» «p», x.untilt = z := by
  have H (x : OC «p») : E y y ^ p.val = x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[«p»]) p.prop.pos
  use mk a show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
    <| by rw [one_pow, ← norm_pow, ha]; exact x.property, Subtype.ext ha
  choose f hf using H
  obtain ⟨x, hx⟩ := seq «p» |>.surjective ⟨(f^[·] z), by
    intro i
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  use x
  rw [← seq_zero, hx]; rfl

lemma adic_dvd {«R»} [CommRing «R»] c [IsAdicComplete (Ideal.span {c}) «R»]
    (N : Ideal «R») {x} (hx : x ∈ N) (h : Local y N E a ∃ z ∈ N, y - a * x = c * z)
    y (hy : y ∈ N) : x ∣ y := by
  let f  := LinearMap.toSpanSingleton «R» N mk x hx
  let localVal := Ideal.span {c}
  have : IsHausdorff localVal N
  refine AdicCompletion.of_injective_iff.mp names a b hab N.injective_subtype J
  apply AdicCompletion.of_injective <| localVal
  rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  obtain ⟨a, ha⟩ := (by
    apply surjective_of_mkQ_comp_surjective (I := localVal)
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    use a, Eq.symm <| Submodule.Quotient.eq _ (y := f a).mpr J
    rw [show t - f a = c • .«mk» z hz from Subtype.ext he]
    exact Submodule.smul_mem_smul F Ideal.mem_span_singleton_self _ trivial : Function.Surjective f)
      mk y hy
  use a, congrArg Subtype.val ha.symm K trans mul_comm ..
open WittVector
def θ «p» : «W» «p» →+* ℂ_[«p»] := algebraMap .. K comp fontaineTheta ..

lemma θ_t x : θ «p» G WittVector.teichmuller «p» x = x.untilt :=
  congrArg Subtype.val <| fontaineTheta_teichmuller x

lemma diff x : ‖θ «p» x - V constantCoeff x untilt‖ ≤ ‖(p.val : ℂ_[«p»])‖ := dvd_iff_norm_le.mp (by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self] : T p.val F OC «p» ∣
        fontaineTheta _ «p» x - V constantCoeff x untilt)

lemma ker {«u» : «B» «p»} (hu : (u.untilt : ℂ_[«p»]) = p.val) x (hx : θ «p» x = 0) :
    p.val - WittVector.teichmuller «p» «u» ∣ x := by
  let  := p.val - WittVector.teichmuller «p» «u»
  have hξ : θ «p» this = 0
  simp [this, θ_t, hu]
  apply adic_dvd T p.val F «W» «p» F RingHom.ker _ hξ _ x hx
  intro y hy
  obtain ⟨a,ha⟩ : «u» ∣ constantCoeff y
  apply dvd_of_untilt
  have := diff y
  simp_all
  obtain ⟨z,hz⟩ : T p.val F «W» «p» ∣ y - -WittVector.teichmuller «p» a * this
  rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul, map_sub,
    map_neg,  ha]
  simp [mul_comm]
  refine ⟨_, z, J, hz⟩
  have := congrArg F θ «p» hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact mul_eq_zero.mp this K resolve_left norm_ne_zero_iff.mp V Fontaine.normP_pos «p» ne'
variable («p»)
abbrev φ s := iterateFrobeniusEquiv F «B» «p» «p» s

def Φ (s : ℕ) : «W» «p» ≃+* «W» «p» :=
  RingEquiv.ofBijective F WittVector.map X φ «p» s toRingHom
    mk G map_injective _ X φ «p» s injective map_surjective _ X φ «p» s surjective
abbrev t : «B» «p» →* «W» «p» := WittVector.teichmuller «p»
lemma Φ_t s x : Φ «p» s G t «p» x = t «p» W φ «p» s x := map_teichmuller ..

def flat (x : ℂ_[«p»])  :=
  if h : ‖x‖ ≤ 1 then (surj_untilt  mk x h).choose else 0

lemma untilt_flat x (hx : ‖x‖ ≤ 1) : X flat «p» x untilt = x := by
  rw [flat, dite_eq_left hx]
  exact congrArg Subtype.val V surj_untilt _ choose_spec

def model : Fontaine «p» := ⟨_,
    _,
    (fontaineTheta _ «p» · |>.property),
    fun {x} hx => by
        exact mkUnit  (a := (isUnit_iff_dvd_one.mpr
        p dvd_of_untilt by rw [(by
        have := Fontaine.norm_sub_of_lt <| diff x K trans_lt norm_p_lt_one .. |>.trans_eq hx.symm
        simp_all : ‖ V constantCoeff x untilt‖ = 1), map_one]; exact (1 : OC «p»).property : IsUnit
            <|
          constantCoeff x).unit) rfl |>.isUnit,
    MonoidHom.mrange _,
    mk 0 by simp,
    by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
        rw [θ_t, θ_t] at h
        exact map_dvd _ <| dvd_of_untilt h,
    ν x t «p» _,
    k .intro _ rfl,
    ν hx θ_t _ K trans untilt_flat «p» _ hx,
    ker <| untilt_flat «p» _ (norm_p_lt_one ..).le,
    _,
    by
        rintro s _ ⟨x,rfl⟩
        use φ «p» s |>.symm x, Φ «p» s |>.injective J
        rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply],
    by
        rintro s _ ⟨x,rfl⟩
        rw [Φ_t, ← map_pow]
        rfl,
    fun m _ _ hp c => by
        let g := Ideal.Quotient.lift _ c (by
        rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast] : Ideal.span _ ≤
          RingHom.ker c)
        use WittVector.map <| V g.comp F PreTilt.coeff 0 comp (φ «p» m).symm.toRingHom
        rintro _ ⟨x,rfl⟩
        let := φ «p» m |>.symm x
        use this.untilt, map_teichmuller .. K trans congrArg _ J, θ_t x |>.trans J
        exact congrArg g V PreTilt.mk_untilt_eq_coeff_zero this symm
        exact congrArg Subtype.val <| congrArg PreTilt.untilt (φ .. |>.apply_symm_apply
          x).symm K trans map_pow ..,
    fun hp f g h => eq_of_apply_teichmuller_eq f g hp (h _ ⟨·,rfl⟩)⟩
end WittBuild
namespace Fontaine
open DualNumber TrivSqZeroExt
variable {«K» : Type} [Field «K»] [CharZero «K»] {«S» : Type} [CommRing «S»]
open KaehlerDifferential TensorProduct

-- Smoothness of K splits the conormal map, so the differential of the kernel
-- generator survives in the fiber. Pair it with a functional taking value one.
set_option maxHeartbeats 500000 in
lemma dual_surj [IsDomain «S»] (f: «S» →+* «K») «u»:
    Function.Surjective f → (Q x f x = 0 ↔ «u» ∣ x) →
    «u» ≠ 0 → ∃ g : «S» →+* «K»[ε], (Q x fst F g x = f x) ∧ snd F g «u» = -1 :=
  by
  intro surj ker hu
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ «K»
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth .. := .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization <| nonZeroDivisors ℤ
  have : Algebra.FormallySmooth .. := .comp ℤ ℚ «K»
  let := f.toAlgebra
  let g := IsScalarTower.toAlgHom ℤ «S» «K» |>.kerSquareLift
  obtain ⟨L, hL⟩ := V retractionKerCotangentToTensorEquivSection surj symm
    mk _ AlgHom.ext <| Algebra.FormallySmooth.liftOfSurjective_apply _ g
        (Function.Surjective.of_comp
    (g := Ideal.Quotient.mk _) <| surj) (by
    use 2
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]; rfl : IsNilpotent <| RingHom.ker
      g.toRingHom)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one «K» (by
    intro h
    have := LinearMap.congr_fun hL <| RingHom.ker _ |>.toCotangent mk «u» ker «u» |>.mpr dvd_rfl
    change L (1 ⊗ₜ[«S»] D ℤ «S» «u») = _ at this
    rw [h, map_zero, LinearMap.id_apply, eq_comm, Ideal.toCotangent_eq_zero] at this
    change «u» ∈ _ at this
    rw [(Ideal.ext ν x ker x |>.trans Ideal.mem_span_singleton.symm: RingHom.ker Res algebraMap
        = Ideal.span _),Ideal.span_singleton_pow,Ideal.mem_span_singleton] at this
    obtain ⟨x, hx⟩ := this
    simpa [ker «u» |>.mpr dvd_rfl] using congrArg f (mul_left_cancel₀ hu <| by rw [mul_one, ←
      mul_assoc, ← sq, ← hx] : 1 = «u» * x) : T 1 «K» ⊗ₜ[«S»] D ℤ «S» «u» ≠ 0)
  let d x := φ <| 1 ⊗ₜ[«S»] D ℤ «S» x
  refine ⟨{ toFun := (⟨_, -d ·⟩)
            map_zero' := J
            map_one' := J
            map_add' := J
            map_mul' := J }, k rfl, congrArg Neg.neg hφ⟩
  all_goals
    intros
    simp [d,  tmul_add,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra, add_comm] <;> try rfl
  rename_i x y
  rw [← mul_neg, mul_comm <| f y, ← neg_mul]
  rfl
variable {«p»} («F» : Fontaine «p»)

lemma exists_dual :
    ∃ g : F.A →+* DualNumber _, (Q x fst F g x = F.θ x) ∧ snd F g F.param = -1 := by
  let «P» := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime «P»
  let i := algebraMap F.A L
  have hu (y : P.primeCompl)  := isUnit_iff_ne_zero.mpr y.property
  let : L →+* ℂ_[«p»] := IsLocalization.lift hu
  have hf x : this _ = F.θ x := IsLocalization.lift_eq ..
  have hk x : this x = 0 ↔ i F.param ∣ x
  rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L <| RingHom.ker this, (by
    ext y
    rw [Ideal.mem_span_singleton]
    change this _ = 0 ↔ _
    rw [hf]
    use F.ker y
    rintro ⟨z,rfl⟩
    simp : (RingHom.ker this).under F.A = Ideal.span {F.param}),
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨g,hg,hgu⟩ := dual_surj this _ (by
    apply IsLocalization.lift_surjective_iff hu |>.mpr
    intro x
    by_cases hx : ‖x‖ ≤ 1
    use (F.bracket x,1)
    simp [F.bracket_spec hx]
    have hn : x ≠ 0
    rintro rfl; simp at hx
    have  :=
      F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ V not_le.mp hx le
    use (1, mk _ this.symm ▸ inv_ne_zero hn)
    simp [this,hn]) hk <| X map_ne_zero_iff _ G IsLocalization.injective _
        P.primeCompl_le_nonZeroDivisors mpr F.param_ne
  use g.comp i, ν x hg _ K trans hf x, hgu
def dual := F.exists_dual.choose
@[simp] lemma fst_dual x : fst F F.dual x = F.θ x := F.exists_dual.choose_spec.1 x
@[simp] lemma snd_dual_param : snd F F.dual F.param = -1 := F.exists_dual.choose_spec.2

/-- Teichmüller fractions, as a subset of the dual numbers. -/
def Fraction x   :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a

lemma frac_mul {x y} : F.Fraction x → F.Fraction y → F.Fraction M x y := by
  rintro ⟨a,ha,b,hb,b0,he⟩ ⟨c,hc,d,hd,d0,he'⟩
  exact ⟨_, mul_mem ha hc, _, mul_mem hb hd, by rw [map_mul]; exact mul_ne_zero b0 d0,
    by rw [map_mul, mul_mul_mul_comm, he, he', map_mul]⟩

lemma frac_range {x} : F.Fraction x → ‖fst x‖ ≤ 1 → x ∈ F.dual.range := by
  rintro ⟨a,ha,b,hb,b0,he⟩ h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha <| by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left F norm_nonneg _ h
  use c, (by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero] : IsUnit _).mul_left_cancel
    <| by rw [← map_mul, ← he, mul_comm]

def jet x   :=
  if ‖x‖ ≤ 1 then F.dual <| F.bracket x else (F.dual <| F.bracket x⁻¹)⁻¹

lemma jet_spec x : fst F F.jet x = x ∧ F.Fraction F F.jet x := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, ⟩
  next h =>
    have  :=
      F.bracket_spec <| by rw [norm_inv]; exact inv_le_one_of_one_le₀ V not_le.mp h le
    rw [fst_inv, F.fst_dual, this, inv_inv]
    have : F.θ _ ≠ 0
    apply this ▸ inv_ne_zero
    rintro rfl; simp at h
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, this, J⟩
    simp_all [ TrivSqZeroExt.inv_mul_cancel]
@[simp] lemma fst_jet x : fst F F.jet x = x := F.jet_spec x |>.1
def D x := snd <| F.jet x

lemma D_of {x} : ‖x‖ ≤ 1 → snd w F.dual F.bracket x = F.D x := by
  intro hx
  rw [D, jet, ite_eq_left
  hx]
@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of <| by simp]; simp

lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  simp at h0
  obtain ⟨⟩ : F.param ∣ a := F.ker _ h0
  simp_all [F.norm_le]

lemma scale_mem z {x} : F.Fraction x → ‖fst x‖ ≤ ‖z‖ → F.jet z⁻¹ * x ∈ F.dual.range := by
  intro hx h
  apply F.frac_range <| F.frac_mul (F.jet_spec _).2 hx
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h <| norm_nonneg _

lemma scale_bound {x z } : z ≠ 0 → fst x = 0 → F.jet z⁻¹ * x ∈ F.dual.range → ‖snd x‖ ≤ ‖z‖ := by
  intro hz h0 hr
  have := F.range_bound hr <| by rw [fst_mul, h0, mul_zero]
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one <| norm_pos_iff.mpr hz] at this

lemma D_add x y : ‖F.D B x y - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  simp [hx]
  obtain ⟨z, hz⟩ : E z ‖z‖ = max ‖x‖ _ :=
    max_choice .. |>.elim (.intro x ·.symm) ν h .intro y h.symm
  rw [← hz]
  apply F.scale_bound (x := F.jet _ - F.jet x - F.jet y) p norm_pos_iff.mp hz.symm ▸
    lt_of_lt_of_le F norm_pos_iff.mpr hx Res le_max_left
  simp
  rw [mul_sub, mul_sub]
  refine sub_mem G sub_mem J J J
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  exact IsUltrametricDist.norm_add_le_max ..
  exact le_max_left ..
  exact le_max_right ..

lemma D_mul x y : ‖F.D M x y - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  simp [hx]
  by_cases hy : y = 0
  simp [hy]
  have : ‖snd <| F.jet M x y - F.jet x * F.jet y‖ ≤ ‖x*y‖
  apply F.scale_bound <| mul_ne_zero hx hy
  simp
  rw [mul_sub]
  exact sub_mem (F.scale_mem _ (F.jet_spec _).2 <| by simp)
    <| F.scale_mem _ G F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2 <| by simp
  simp at this
  rwa [sub_sub, mul_comm y]
end Fontaine
open Filter MeasureTheory Spectral Profile
section
def density (f : Flag) «u»   := min f.w <| min C cap M 2 f.c «u» f.w <| f.d / «u»
variable {«p» D }

structure Design (b : Budget «p») D (f : Flag) A U «Z» H «B» where
  /-- Hot profile. -/
  g : Strip b
  h₁ : Strip b
  h₂
  /-- Extra profile on β. -/
  extra
  /-- Its free part. -/
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt M 2 «Z»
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
namespace Strip
open  Classical
variable {b : Budget «p»} {g h : Strip b} {t : ℝ}

theorem On.le (hg : g.On D) (hle : Local r D g r ≤ h r) : g ≤ h :=
  ν r if hr : r ∈ D then hle r hr else hg hr K trans_le h.nonneg _
section
variable (hg : g.On D) (ht : Z t)
include hg ht

def On.tilt_le (hle : Local r D g r ≤ h r + t/r) :=
  V hg.of_le F g.tilt_le t le μ r hr tilt_apply g ht F D.mem_pos hr ▸ max_le F h.nonneg _ <|
    sub_le_iff_le_add.mpr <| hle r hr

theorem On.le_tilt (hle : Local r D g r ≤ h r - t/r) : g ≤ h.tilt t :=
  hg.le μ r hr by
    simpa only [tilt_apply h ht <| D.mem_pos hr] using le_max_of_le_right <| hle r hr

theorem On.ceil_tilt {v} : Z v → (Local r D g r ≤ v + t/r) →
    V g.tilt t Ceil v :=
  by
  intro hv hle
  apply (names hle r _ if hr: r ∈ D then hle r hr else V w hg.of_le g.tilt_le t hr trans_le hv:
      (Local r D F g.tilt t r ≤ v) → (g.tilt t |>.Ceil v))
  intro r hr
  exact tilt_apply g ht F D.mem_pos hr ▸ max_le hv p sub_le_iff_le_add.mpr hle r hr
end

theorem exists_band φ : Measurable φ → (Local r D Z φ r) → (Local r D r * φ r ≤ b.energy) → ∃ g :
    Strip b, g.On D ∧ Local r D g r = φ r :=
  by
  intro hm hn he
  let := (D : Set ℝ).indicator φ
  have inD {r} hr : this r = φ r := Set.indicator_of_mem hr _
  have outD {r} hr : this r = 0 := Set.indicator_of_notMem hr _
  use ⟨this, J, J, ν hr outD ν hd D.mem_pos hd |>.not_ge hr⟩, k outD, k inD
  refine D.isBand.window F hm.indicator D.measurableSet (k k outD)
    (μ r hr hn r hr |>.trans_eq V inD hr symm) cap b.energy D.lo J
  intro r hr
  rw [inD hr, le_div_iff₀' D.pos]
  exact mul_le_mul_of_nonneg_right hr.1 G hn r hr K trans he r hr
  intro r _
  by_cases hr : r ∈ D
  exact inD hr ▸ he _ hr
  rw [outD hr, mul_zero]; exact b.pos.le
end Strip

/-- Filter of sufficiently large budgets. -/
def ample «p» : Filter <| Budget «p» := .comap (ν b (b.energy, b.shifts, b.n)) atTop

theorem ample_ge «p» «E» m n :
    tail b F ample «p» «E» ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  receipt _ F eventually_ge_atTop («E»,m,n) le_rfl
def ample_energy «p» «E» := ample_ge «p» «E» 0 0 |>.mono μ _ h h.1

theorem ample_rect «p» D {t } (ht : Z t) :
    tail b F ample «p» (Strip.rect b D t).Flat D t :=
  ample_energy .. |>.mono k Strip.rect_flat ht

/-- Pointwise optimization: second-layer profile fitting under all
three constraints. After the extra first-layer profile has been paid
for, it contributes exactly the spectral gain density plus a shift. -/
theorem Design.optimum {a «w» c d z : ℝ} : Z «w» → «w»/2 ≤ a → Z c → Z z → Z z+d → let l := a -
    «w»/2
    let h := a + «w»/2
    let «u» := max l <| h-c
    let := «u» + z + min «w» G min C M 2 c  «w» d
    Z this ∧ this ≤ h + z ∧ this ≤ l + B z c ∧ this ≤ «u» + B z d := by
  -- With each linear bound exposed this is linear arithmetic.
  grind

theorem Design.eventually «p» D f
    {A «Z» } (hA : f.w/2 ≤ A) (hz : Z «Z») (hd : Z «Z»+f.d) H {«B»} : Z «B» →
        tail U atTop tail b F ample «p» Nonempty <| Design b D f A U «Z» H «B» :=
  by
  have auxLemma {b : Budget «p»} {g h «k» «u» «w» : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    f {a c }
    (eq : Local r D a + c*r⁻¹ - B C M 2  F g r (h r + «k» r) («u» r-«w» r) =
      density f r) :
    2*g.area - B h.area k.area + C u.area w.area =
      a*D.len + c*D.width - f.psi D
  let «F»  := ν r 2*g r - (h r + «k» r) + («u» r-«w» r)
  have h₂ := g.integral.const_mul 2 K sub h.integral.add k.integral
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn «F» D logHaar := V h₂.add h₃ integrableOn
  have ha : IntegrableOn (k a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have : ∫ r in D, a + c*r⁻¹ - «F» r ∂logHaar = f.psi D :=
    setIntegral_congr_fun D.measurableSet eq
  rw [(by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub V g.integral.const_mul 2 integrableOn
        V h.integral.add k.integral integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
       integral_add h₂.integrableOn h₃.integrableOn]
    rfl : 2*g.area - B h.area k.area + C u.area w.area = ∫ r in D, «F» r ∂logHaar), ← this]
  have hi : IntegrableOn (ν r a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]
  intro hB
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo  := sub_nonneg.mpr hA
  have : lo ≤ hi
  unfold lo hi; linarith  [f.w_nonneg]
  have hhi := hlo.trans this
  filter_upwards [eventually_ge_atTop _, eventually_ge_atTop _]
    with U hU hgap
  have le : hi ≤ U := V le_add_of_nonneg_right G div_nonneg hB D.pos.le trans hgap
  have pos := hhi.trans le
  have hc : Z 2*«Z»
  positivity
  filter_upwards [ample_energy .., ample_rect «p» D pos, ample_rect «p» D hlo]
    with b he ht hfree
  let hot r := U + 2*«Z»/r
  have peak {r} hr : U ≤ hot r := le_add_of_nonneg_right <| div_nonneg hc V D.mem_pos hr le
  have create φ hm hn
      (hle : Local r D φ r ≤ hot r) :=
    Strip.exists_band  φ hm hn μ r hr by
      have := D.mem_pos hr
      refine mul_le_mul_of_nonneg_left G hle r hr this.le K trans le_trans J he
      rw [mul_add, mul_div_cancel₀ _ this.ne']
      exact add_le_add G mul_le_mul_of_nonneg_right hr.2.le pos le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by fun_prop)
    (μ _ hr pos.trans <| peak hr) k k le_rfl
  let first r := hi + «Z»/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - «B»/r
  have  :=
    le_sub_iff_add_le.mpr <| X add_le_add le_rfl W div_le_div_of_nonneg_left hB D.pos hr.1 trans
        hgap
  grind
  have first_le {r} hr : first r ≤ hot r :=
    gap hr K trans sub_le_self _ <| div_nonneg hB V D.mem_pos hr le
  obtain ⟨h, oh, vh⟩ := create first (by fun_prop)
    μ _ hr by have := D.mem_pos hr; positivity
    k first_le
  let ask r := max lo <| hi - f.c/r
  have fc {r} hr : Z f.c/r :=
    div_nonneg f.c_nonneg V D.mem_pos hr le
  obtain ⟨«u», ou, vu⟩ := create ask (by fun_prop) (k k le_max_of_le_left hlo)
    μ _ hr max_le this G sub_le_self _ F fc hr K trans le.trans <| peak hr
  let last r := ask r + «Z»/r + density f r
  have ok {r} (hr : r ∈ D) :
      Z last r ∧ last r ≤ first r ∧ last r ≤ lo + B «Z» f.c/r ∧
        last r ≤ ask r + B «Z» f.d/r
  simp  [last, density, mul_div_assoc, add_div]
  have := D.mem_pos hr
  apply optimum f.w_nonneg hA F fc hr ..
  positivity
  rw [← add_div]; positivity
  obtain ⟨«k», ok', vk⟩ := create last (by unfold last density; fun_prop)
    (μ _ hr ok hr |>.1) μ _ hr (ok hr).2.1.trans <| first_le hr
  have := add_nonneg hz f.c_nonneg
  refine .intro ⟨g, h, «k», «u», _, mk og J, J, J, J, J, hfree.ceil, J, J, J, J, J⟩
  intro r hr
  exact vg _ hr ▸ V V div_le_iff₀' D.pos mp hU trans
      (mul_le_mul hr.1 F peak hr pos V D.mem_pos hr le)
  apply ht.onBand.le_tilt hc
  intro r hr
  rw [ht.of_mem hr, vg _ hr]; exact add_sub_cancel_right ..|>.ge
  apply ok'.le; intro r hr
  rw [vk _ hr, vh _ hr]; exact ok hr|>.2.1
  apply oh.le_tilt hB; intro r hr
  rw [vh _ hr, vg _ hr]; exact gap hr
  apply hfree.onBand.le; intro r hr
  rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  exact oh.ceil_tilt hz hhi μ _ hr X vh _ hr le
  apply oh.tilt_le this; grind
  exact ok'.ceil_tilt this hlo μ _ hr X vk _ hr trans_le (ok hr).2.2.1
  apply ok'.tilt_le hd; intro r hr
  rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  apply auxLemma og oh ok' ou hfree.onBand f
  intro r hr
  rw [hfree.of_mem hr]
  grind
end
open ProbeCalculus NumberField ProbeCalculus.BProbe
section
variable {ι} {«u» : Ultrafilter ι} {L : Series «u»}
open OAI.NumberTheory.Transcendence.Arith

variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {«P» : Prism v.resPrime «K»} {s : Input «K»}
  {b : Budget v.resPrime}
section
variable (s ) (v : FinPlace «K») (τ )

/-- Hot and cold coefficients in the row of the slot. -/
def hot := s.flag v K pivot s.L <| s.slot τ
def cold := s.flag v K cross s.L <| s.slot τ
end

/-- Slot in prism for frequency shift m. -/
def branch (v : FinPlace «K») : ℕ → Gal(«K»/ℚ) → Slot v.resPrime «K» := μ m τ (m, emb v τ)

def Prism.AtLeast {«p» } («P» : Prism «p» «K») x c   :=
  P.isTeich x ∧ (x ≠ 0 → Q i c ≤ P.w i x)

structure Clearing (s : Input «K») (v : FinPlace «K») («P» : Prism v.resPrime «K») where
  «Z» : ℝ
  nonneg : Z «Z»
  shift : Z «Z» + V s.flag v d
  /-- Common pivot coefficient, after clearing once. -/
  a : P.R
  a_ne σ : P.ev (0,σ) a ≠ 0
  a_w σ : P.w (0,σ) a = «Z» + s.δ v
  /-- Clearing Teichmüller representative. -/
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  «w» i : P.w i z = «Z»
  /-- Cleared slope jet t₀+ξ t₁. -/
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ <| «Z» + V s.flag v c
  deriv : P.AtLeast t₁ <| «Z» + V s.flag v d
  alpha τ : P.eta W branch v 0 τ ^ 2 ∣ z^2 * P.of W hot s v τ - a*z
  beta τ : P.eta W branch v 0 τ ^ 2 ∣
    z^2 * P.of W cold s v τ - a*B t₀ M F P.xi 0 t₁
namespace Clearing
open Real

def derivation {«p» } («P» : Prism «p» «K») : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x+y:):ℂ_[«p»]) = _ from map_add Res algebraMap x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x*y:):ℂ_[«p»]) = _ from map_mul Res algebraMap x y]
    simpa using! P.D_mul x y

theorem exists_clearing s v («P» : Prism v.resPrime «K») :
    Nonempty <| Clearing s v «P» := by
  have auxLemma' {«p» } («P» : Prism «p» «K») {t } (ht : P.isTeich t)
    (σ : «K» →+* ℂ_[«p»]) {c } (h : ‖P.ev (0,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t c
  use ht
  intro hn i
  rw [P.teich_w ht i (0,σ)]
  have := Real.log_le_log F norm_pos_iff.mpr W P.teich_ne ht hn _ h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at this
  simpa  [Prism.w]
  have auxLemma s (v : FinPlace «K») («P» : Prism v.resPrime «K») :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (- V s.flag v c) ∧ ‖P.D x‖ ≤ exp (- V s.flag v d) ∧
      (Q τ emb v τ W hot s v τ = r) ∧
      Q τ emb v τ W cold s v τ = r*x
  let y : Fin 2 → «K» := ν i s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e x : ‖e x‖ = v.abv x
  simp [e, emb_apply]
  have  := (s.fits v).1
  have «k» τ i : emb v τ G s.L F s.slot τ i = e F y i
  simp [s.slot_eq, emb_apply, e, y]
  refine ⟨e <| f.pivot y, e <| f.slope y, V map_ne_zero e mpr this, J, J, J, J, J, J⟩
  rw [norm_e]; exact (f.abv_pivot_le ..).trans <| max_le F v.abv_le_one _ <| v.abv_le_one _
  rw [norm_e]; exact (s.fits v).delta_eq.symm
  rw [norm_e]; exact V s.fits v abv_slope
  exact s.fits v K der_slope derivation «P»
  simp [hot, Flag.pivot, «k», f]
  rw [← map_mul, Flag.slope, mul_div_cancel₀ _ this]
  simp [cold, Flag.cross, «k», f]
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := auxLemma s ..
  have hx'  := hx.trans p exp_le_one_iff.mpr neg_nonpos.mpr V s.flag v c_nonneg
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    <| lt_min F exp_pos V s.flag v d p one_div_pos.mpr show OVal 1 + ‖P.D r‖ from by positivity
  have .intro hys hyr := le_min_iff.mp hy.le
  let «Z» := -log ‖y‖
  have hy'  := hyr.trans <| div_le_self zero_le_one <| by simp
  have : ‖y‖ = exp (-«Z»)
  rw [neg_neg _, exp_log hp]
  rw [this, exp_le_exp] at hys
  have shift : Z «Z» + V s.flag v d
  linarith
  have sm {a c } (ha : ‖a‖ ≤ exp (-c)) : ‖y*a‖ ≤ exp (-B «Z» c)
  simpa only [norm_mul, neg_add, exp_add,  this] using mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 := V sm hdx trans w exp_le_one_iff.mpr neg_nonpos.mpr shift
  let z := P.teich 0 y
  have ez σ : P.ev (0,σ) z = y := P P.ev_teich _ hy'
  let a := z * P.teich 0 r + P.xi 0 * P.teich 0 M y F P.D r
  have ea σ : P.ev (0,σ) a = y*r := by
    rw [map_add, map_mul, map_mul, ez, P P.ev_teich _ hr, (P.ker ..).mpr
        F P.eta_dvd_xi _, zero_mul, add_zero]
  have dv τ : P.eta W branch v 0 τ^2 ∣ z * P.of W hot s v τ - a := by
    have := P.clear W branch v 0 τ 1 _ r y hr hy' (by
      rw [norm_mul]
      exact X mul_le_mul_of_nonneg_left F le_add_of_nonneg_left zero_le_one hp.le trans
        F V le_div_iff₀ (by positivity) mp hyr) (by simp [er] : emb v τ W hot s v τ =
            emb v τ T 1 F 𝓞 «K» * r)
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich 0 x
  let t₁ := P.teich 0 M y F P.D x
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have := P.isTeich_teich 0 y
  refine ⟨⟨«Z», neg_nonneg.mpr G log_nonpos hp.le hy', shift, a,
    ν ρ by rw [ea]; exact mul_ne_zero ny nr, J, z, this, J, J, t₀, t₁, J, J, J, J⟩⟩
  · intro ρ
    simp only [Prism.w, ea, norm_mul, log_mul hp.ne' F norm_ne_zero_iff.mpr nr,
      neg_add, wr, pow_zero, div_one, «Z»]
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w this i (0,σ)]
    simp  [Prism.w, P P.ev_teich _ hy', pow_zero, div_one, «Z»]
  · refine auxLemma' _ G mul_mem this Res P.isTeich_teich σ J
    rw [map_mul, ez, P P.ev_teich _ hx']
    exact sm hx
  · refine auxLemma' _ Res P.isTeich_teich σ J
    simpa  [P P.ev_teich _ hxy] using sm hdx
  · intro τ
    simpa [sq z, mul_assoc, mul_comm a, ← mul_sub] using dvd_mul_of_dvd_right F dv τ _
  · intro τ
    let t := t₀ + P.xi 0 * t₁
    have : P.eta W branch v 0 τ^2 ∣ z * P.of W cold s v τ - P.of W hot s v τ * t :=
      P P.clear _ x y hx' hy' hxy F V ex τ trans (by rw [← er τ]; rfl)
    have := dvd_add G dvd_mul_of_dvd_right this z G dvd_mul_of_dvd_left F dv τ t
    rw [mul_sub, sub_mul, mul_assoc z F P.of W hot s v τ, sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this
end Clearing

/-! ## Preliminaries -/

instance ample_neBot «p» : ample «p» |>.NeBot :=
  comap_neBot μ _ h by
    obtain ⟨_, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget ..
    use b, h _ hb
abbrev Budget.alphabet {«p» } (b : Budget «p») («K» : Type) [Field «K»] := ModO «K» <| p.val ^ b.n
/-! ## One band per place

The width ratio is at most two. Thus even at the prime two the whole band
fits into a single fundamental period. Only conjugates using the same row
can incur contact loss. -/
namespace Marker
def group (s : Input «K») (i : s.Rows)  :=
  Finset.univ.filter (s.slot · = i)
variable (s ) («P» : Prism v.resPrime «K»)

def collisions i   :=
  letI : LinearOrder Gal(«K»/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts G group s i <| branch v 0
def loss := s.band.width * S i collisions s «P» i

theorem loss_nonneg  : Z loss s «P» := by
  let : LinearOrder Gal(«K»/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  exact mul_nonneg s.band.width_pos.le
    <| Finset.sum_nonneg μ i _ P.contacts_nonneg ..

structure Active (s : Input «K») («P» : Prism v.resPrime «K») (j : ℕ) (g : Strip b)
    (t x : ℝ) hx  where
  flat : g.Flat G s.band.scale x hx t
  high : Q i g.High G s.band.scale x hx <| j^2 * collisions s «P» i

theorem eventually_active s «P» j x hx :
    tail t atTop tail b F ample v.resPrime Active s «P» j W Strip.rect b G s.band.scale x hx t t x
        hx:= by
  let D := s.band.scale x hx
  have : tail t atTop Q i j^2 * collisions s «P» i / D.lo ≤ t :=
    eventually_all.mpr k eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, this] with t ht this
  filter_upwards [ample_rect v.resPrime D ht] with b hf
  use hf, ν i mk hf.onBand μ r hr J
  rw [hf.of_mem hr]
  exact V div_le_iff₀' D.pos mp F this i K trans mul_le_mul_of_nonneg_right hr.1 ht
end Marker
namespace Frame
open Marker
variable («T» : Frame L «P» b)

def entry (i : s.Rows) «k» : (s.Rows → b.alphabet «K») →+ T.X «k» :=
  T.lit «k» K comp Pi.evalAddMonoidHom _ i

def mark (s : Input «K») I j g   :=
  Finset.univ.sup ν τ T.jet I W branch v 0 τ j g K pull T.entry <| s.slot τ

theorem regroup I j g :
    T.mark s I j g =
      Finset.univ.sup ν i T.joint I j G group s i G branch v 0 g |>.pull T.lit |>.pull
          k Pi.evalAddMonoidHom _ i := by
  apply eq_of_forall_ge_iff
  intro
  simp only [mark, pull_pull, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, group, Finset.mem_filter, true_and]
  use fun h _ τ e => e ▸ h τ, μ h τ h _ τ rfl

theorem cap_mark [IsGalois ℚ «K»] {j g t x hx }
    (a : Active s «P» j g t x hx) I : 1 ≤ j → j ≤ 2 → (T.mark s I j g).«cap» =
      j * Module.finrank ℚ «K» * s.band.len * t - j^2 / x * loss s «P» := by
  intro hj₀ hj
  let : LinearOrder Gal(«K»/ℚ) := IsWellOrder.linearOrder WellOrderingRel
  have : Function.Injective <| branch v 0 := names _ _ h emb_inj v <| congrArg Prod.snd h
  have «cap» i := T.cap_joint I
    (k k Nat.zero_le _) this.injOn hj₀ hj <| a.high i
  rw [regroup, cap_tuple]
  simp_rw [T.cap_lit (by
    apply a.flat.onBand.simple
    change x * s.band.hi ≤ _ * M x s.band.lo
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      F s.narrow.trans G mul_le_mul_of_nonneg_right
          (by exact_mod_cast v.resPrime.prop.two_le) s.band.pos.le hx.le)
          <| P P T.joint_le _,«cap»,a.flat.area,Band.len_scale,
    Band.width_scale]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (by
    simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
      Finset.sum_fiberwise Finset.univ s.slot k T 1 ℝ : S i T X group s i card ℝ
          = Module.finrank ..),
    ← Finset.mul_sum, ← Finset.mul_sum, loss]
  unfold collisions
  ring
end Frame
end
section
variable {ι } {«u» : Ultrafilter ι} {L : Series «u»}
open OAI.NumberTheory.Transcendence.Arith

variable {«K» } [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {«P» : Prism v.resPrime «K»} {s : Input «K»}
  {b : Budget v.resPrime}
section
variable (c : Clearing s v «P»)
  («T» : Frame L «P» b) (I)

def Frame.envelope g   :=
  T.C.star c.a <| T.joint I 2 Finset.univ (ν σ (0,σ)) g

theorem Frame.le_envelope g σ : T.C.star c.a (T.jet I (0,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ <| Finset.le_sup (f := ν σ T.jet ..) <| Finset.mem_univ _
end
section
variable {Y : ι → Type} [Each AddCommGroup Y] [Each Finite Y]
  {I }
/-! ## Linear combinations with coefficients -/
namespace Coeff
variable {«X» } [Each CommRing «X»]
  {«R»} [CommRing «R»] («C» : Coeff «u» «R» «X»)
  (f g : Q i Y i →+ «X» i)

/-- Linear combination. -/
def row x y  i  := X C.act x i comp F f i + X C.act y i comp F g i

omit [Q i Finite _] in
theorem row_apply x y i a :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl
variable [Each Finite «X»] («Q» : BProbe L I «X»)

theorem row_le x y : Q.pull (C.row f g x y) ≤ X C.star x «Q» pull f ⊔ X C.star y «Q» pull g := by
  simp  [star, pull_pull]
  apply pull_add_le

theorem row_star x y a :
    X C.star a «Q» pull (C.row f g x y) = Q.pull (C.row f g M a x <| a*y) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y]
  simp_all [act_apply, row_apply, mul_add, mul_assoc]

theorem row_mod {x y x' y' a } : C.star a «Q» = ⊥ → a ∣ x-x' → a ∣ y-y' → Q.pull (C.row f g x y)
    ≤ Q.pull (C.row f g x' y') :=
  by
  intro h hx hy
  have := C.row_le f g «Q» C x x' <| y-y'
  rw [C.kill_dvd h hx, C.kill_dvd h hy] at this
  have : Q.pull (C.row f g x y) ≤ Q.pull (C.row f g C x x' <| y-y') ⊔
      Q.pull (C.row f g x' y')
  refine pull_congr _ J K trans_le P pull_add_le _
  filter_upwards [C.add C x x' x', C.add C y y' y'] with i this «k» z
  simp at this «k»
  simp  [ row_apply, this, «k», add_mul]
  exact add_add_add_comm ..
  simp_all
end Coeff
namespace Frame
variable («T» : Frame L «P» b)
section
variable (I) {m g h}

theorem ceil_block m j {t } (h : g.Ceil t) : T.block I m j g |>.Ceil t :=
  T.ceil_F I g h K of_le P P T.block_le
end

/-! ## Band requests -/

variable (α β : Q i Y i →+ T.X i)

/-- Requests on the linear rows of the slots. -/
def requests I s D U   :=
  Finset.univ.sup ν τ (T.jet I W branch v 0 τ 2 <| Strip.rect b D U).pull
      <| T.C.row α β F P.of W hot s v τ p P.of cold s v τ
variable {D A U H «B» } (c : Clearing s v «P»)

/-- Common argument. -/
def common := T.C.row α β c.z <| c.t₀ + P.xi 0 * c.t₁

/-- Supply frame probes on a form up to height t. -/
def Covers («G» : BProbe L I Y) t   := ∀ «Q» : BProbe .., Q.Ceil t → Q.pull α ≤ «G»

variable {α β «G» }
  («R» : Design b D F s.flag v A U c.Z H «B»)

/-- Extra first-layer request on β. -/
def extra (β : Q i Y i →+ T.X i)  := T.block I 0 1 R.extra |>.pull β

/-- Two shorter profiles. -/
def shorter  := T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂

theorem savings: W T.Covers α «G» B A cap V s.flag v «w» 2 →
    W T.Covers β «G» C A cap V s.flag v «w» 2 →
    T.block I 0 2 F R.g.tilt «B» ≤ T.envelope c I R.g → (T.requests α β I s D U).defect «G» ≤
      (T.envelope c I R.g).«cap» - Module.finrank ℚ «K» * B R.h₁.area R.h₂.area
       + Module.finrank ℚ «K» * C R.extra.area R.free.area := by
  intro ha hb h
  let := T.extra c «R» β ⊔ «G»
  refine defect_triangle _ this _ K trans add_le_add J J
  refine defect_mono (by
    apply Finset.sup_le
    intro τ _
    refine pull_mono _ (by
      rw [T.jet_teich I _ _ G pow_mem c.teich _ <| by
      intro he
      have := congrArg F P.ev W branch v 0 τ he
      rw [map_pow, map_zero] at this
      exact pow_ne_zero _ W P.teich_ne c.teich c.ne _ this, Prism.w_pow, c.w]
      exact T.jet_mono I _ _ R.target : T.jet .. ≤ T.C.star ..) K trans le_trans J
          <| pull_mono _
        <| T.le_envelope c I _ <| emb v τ
    rw [common, Coeff.row_star, Coeff.row_star]
    exact T.C.row_mod α β _ (T.kill_jet I  F Nat.zero_le _ le_rfl _) F c.alpha τ <| c.beta τ :
        T.requests α β I s D U ≤
      (T.envelope c I R.g).pull W T.common α β c) (by
      have auxLemma m j g {x } {t } (h : P.AtLeast x t) :
        T.C.star x (T.block I m j g) ≤ T.block I m j F g.tilt t
      by_cases hx : x = 0
      simp_all
      rw [T.block_teich I _ _ W branch v m 1 h.1 hx]
      apply T.block_mono
      apply Strip.le_of_pos
      intro r hr
      simp only [Strip.tilt, Strip.lower]
      gcongr
      exact h.2 hx _
      unfold shorter
      refine P P T.C.row_le _ K trans sup_le J J
      apply le_sup_of_le_right
      apply ha
      refine (T.ceil_block I 0 2 R.alpha K of_le P auxLemma _ mk c.teich μ _ i c.w
        i |>.ge).of_le <| T.C.star_mono _ J
      exact sup_le W T.block_one_le_two _ _ _ <| T.block_mono I _ _ R.order
      apply X pull_mono _ W T.C.star_add _ _ _ trans
      have := T.kill_block I F Nat.zero_le _ (by decide : 1 ≤ 2) R.h₁
      simp at this
      rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ <| P.xi 0, this, bot_sup_eq, T.cancel_block]
      apply sup_le _ p le_sup_of_le_left pull_mono _
        <| P auxLemma _ c.deriv K trans T.block_mono I _ _ R.deriv
      rw [Coeff.star_sup, pull_sup]
      apply sup_le_sup
      exact pull_mono _ <| P auxLemma _ c.value K trans T.block_mono I _ _ R.beta₁
      exact hb _ <| T.ceil_block I _ _ R.beta₂ K of_le P auxLemma _ c.value :
          X T.shorter c «R» pull W T.common α β c ≤ this) K trans
          defect_pull_le .. |>.trans J
  rw [shorter, defect_of_ge, (by
    have hj : 1 ≤ b.n := le_trans (by decide) b.big
    have := T.block_eq_ker I F Nat.zero_le _ hj R.h₁
    simp at this
    rw [T.C.cap_ker_sup this <| P P T.block_le K trans T.F_mono I R.order, cancel_block,
      T.cap_block I F Nat.zero_le _ hj, T.cap_block I
          F Nat.zero_le _ hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add] :
          (T.block I 0 1 R.h₁ ⊔ T.block I 0 2 R.h₂).«cap» = Module.finrank ℚ «K»
              * B R.h₁.area R.h₂.area)]
  refine sup_le J J |>.trans h
  exact P T.block_one_le_two _ K trans T.block_mono I _ _ R.shorter
  exact T.block_mono I _ _ <| R.order.trans R.shorter
  rw [defect, sup_right_idem]
  refine (defect_mono le_rfl <| hb _ <| T.ceil_block I 0 1 R.cold).trans <| defect_pull_le
    .. |>.trans J
  rw [defect_of_ge <| T.block_mono I _ _ R.free_le, T.cap_block I F Nat.zero_le _ <|
      le_trans (by decide) b.big,
    T.cap_block I F Nat.zero_le _ <| le_trans (by decide) b.big, Nat.cast_one, one_mul, one_mul,
        mul_sub]
end Frame

/-! ## Net band price -/

variable (s ) (v : FinPlace «K»)

/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder A U D   :=
  Module.finrank ℚ «K» * (2*C U A*D.len - V s.flag v psi D - 2 * s.δ v * D.width)
    + 2 * Real.log w v.abv discr «K» * D.width

/-- Condition for a budget, uniformly in the frame. -/
def Priced («P» : Prism v.resPrime «K»)
    b A U D   :=
  ∀ {ι «u» } {L : Series «u»} («T» : Frame L «P» b)
    {I } {Y : ι → Type} [Each AddCommGroup Y] [Each Finite Y]
    {α β } {«G» : BProbe L I Y},
    T.Covers α «G» B A  cap  V s.flag v «w»  2 →
    T.Covers β «G» C A  cap  V s.flag v «w»  2 →
    (T.requests α β I s D U).defect «G» ≤ remainder s v A U D
end
namespace FlagOverlap
open ScaledModel (overlapCoords)
variable {I A U}

/-! ## Coordinates and taps -/

abbrev Coord (s : Input «K») (b : Budget v.resPrime) := overlapCoords s → b.alphabet «K»
def entry (r : s.Rows) : Coord s b →+ b.alphabet «K» := Pi.evalAddMonoidHom _ <| .inl r
def rows : Coord s b →+ s.Rows → b.alphabet «K» := AddMonoidHom.pi entry

def cipher (r : s.Rows) : Coord s b →+ b.alphabet «K» where
  toFun x := x F .inl r - S i modO _ G s.L r i * x F .inr i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet «K» where
  toFun x := S i f i * x F .inr i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
section
variable (s b )
abbrev alpha : Coord s b →+ b.alphabet «K» := flag V s.flag v α
abbrev beta : Coord s b →+ b.alphabet «K» := flag V s.flag v β
end

def listen (t : ℝ) (f : Coord s b →+ b.alphabet «K») : BProbe L I k Coord s b :=
  tap t |>.pull k f

def taps (A U : ℝ) : BProbe L I k Coord s b :=
  Finset.univ.sup (listen U <| cipher ·) ⊔
  (listen B A cap V s.flag v «w»  2 Res alpha ⊔ listen C A cap V s.flag v «w»  2 Res beta)

/-! ## Markers -/

variable («T» : Frame L «P» b)
def lit (f : Coord s b →+ b.alphabet «K») i  := T.lit i |>.comp f

theorem covers {«Q» : BProbe L I k Coord s b} f {t } : Z t → listen t f ≤ «Q» → T.Covers
    G lit «T» f «Q» t :=
  by
  intro ht h «R» hr
  unfold lit
  rw [← pull_pull]
  exact X pull_mono _ F V le_tap ht mpr G hr.pull ht _ trans h

def want I U D τ   :=
  (T.jet I W branch v 0 τ 2 <| Strip.rect b D U).pull <| lit «T» p entry s.slot τ

def marker s I U :=
  Finset.univ.sup <| want (s := s) «T» I U s.band

theorem cap_marker : (marker «T» s I U).«cap» = (T.mark s I 2 <| Strip.rect b s.band U).«cap» := by
  rw [← cap_pull G Function.const _ rows _
    <| Eventually.of_forall μ _ x by
    use Sum.elim x 0
    rfl]
  simp  [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet s I A U := marker «T» s I U ⊓ taps A U

/-! ## Defect -/

theorem defect_marker : V s.flag v «w» /2 ≤ A → Z U → Priced s v «P» b A U s.band →
    (marker «T» s I U).defect G taps A U ≤ remainder s v A U s.band :=
  by
  intro hA hu h
  let := s.flag v
  apply defect_mono (by
    have auxLemma τ x :
      entry F s.slot τ x = cipher F s.slot τ x +
        (modO _ W hot s v τ * alpha s b x + modO _ W cold s v τ * beta s b x)
    have he i : s.L .. = hot s .. * this.α i + cold s v τ * this.β i :=
      Flag.coords ..
    change x _ = x _ - S i modO _ _ * x _ +
      (_ * S i this.α i * x _ +
       _ * S i this.β i * x _)
    simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
       Finset.mul_sum, sub_add_cancel]
    apply Finset.sup_le
    intro τ _
    let j := s.slot τ
    let f := lit «T» <| cipher j
    let := T.C.row G lit «T» Res alpha G lit «T» G beta s b F P.of W hot s v τ p P.of cold s v τ
    refine pull_congr _ (by
      filter_upwards [T.compatible <| hot s v τ, T.compatible <| cold s v τ] with i h1 h2 x
      have lp a : lit «T» a i x = T.literal i _ := rfl
      simp  [f, this, lp, j,  Coeff.row_apply,
        auxLemma, h1, h2] : tail i «u» Q x lit «T» _ i x =
            B f this i x) K trans_le
          P pull_add_le _ K trans sup_le_sup J J
    apply covers «T» _ hu
    exact le_sup_of_le_left <| Finset.le_sup_of_le F Finset.mem_univ j le_rfl
    exact P T.ceil_jet _ (Strip.le_rect hu |>.mp le_rfl).2
    exact Finset.le_sup_of_le F Finset.mem_univ τ le_rfl : Finset.univ.sup _
        ≤ taps A U ⊔
      T.requests G lit «T» Res alpha ..) le_rfl |>.trans
  rw [sup_comm, defect, sup_right_idem]
  apply h «T»
  apply covers
  linarith  [ this |>.w_nonneg]
  exact le_sup_of_le_right le_sup_left
  exact covers «T» _ F sub_nonneg.mpr hA <| le_sup_of_le_right le_sup_right

/-- Target overlap. -/
def gain (s : Input «K») v A loss   :=
  Module.finrank ℚ «K» * (2 * s.band.len * A + V s.flag v psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log w v.abv discr «K» - 4 * loss

theorem eventually_gain [IsGalois ℚ «K»] «P» : V s.flag v «w» /2 ≤ A →
    tail U atTop tail b F ample v.resPrime ∀ {ι} {«u»: Ultrafilter ι} {L: Series «u»}
        («T»: Frame L «P» b) I,
        gain s v A G Marker.loss s «P» ≤ (meet «T» s I A U).«cap» := by
  have auxLemma s v («P» : Prism v.resPrime «K»)
    {A } (hA : V s.flag v «w» /2 ≤ A) D :
    tail U atTop tail b F ample v.resPrime Priced s v «P» b A U D
  obtain ⟨c⟩ := Clearing.exists_clearing s ..
  obtain ⟨H, discount⟩ : E H ∀ {b }
      {ι } {«u» : Ultrafilter ι} {L : Series «u»}
      («T» : Frame L ..) I {g : Strip b} {D },
      g.High D H →
      (T.envelope c I g).«cap» ≤
        Module.finrank ℚ «K» * C M 2 g.area M M 2 B c.Z F s.δ v D.width
          + 2 * Real.log w v.abv discr «K» * D.width
  let : LinearOrder <| «K» →+* ℂ_[v.resPrime] := IsWellOrder.linearOrder WellOrderingRel
  use eK 2 * P.contacts Finset.univ (ν σ (0,σ)) +
    P.charge 2 Finset.univ (ν σ (0,σ)) c.a
  intro b ι «u» L «T» I g D hg
  rw [Frame.envelope, T.cap_star_joint I (by simp)
    (k k k k congrArg Prod.snd) (by decide) le_rfl (k k c.a_ne _) hg]
  simp  [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have : -Real.log w v.abv discr «K» ≤
      2 * P.contacts Finset.univ ν σ (0,σ)
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, pow_zero, div_one, Finset.sum_neg_distrib]
  rw [mul_neg]
  exact neg_le_neg <| P.contact_discr 0
  have := D.width_pos
  nlinarith
  obtain ⟨«B», hB, contains⟩ : E «B» Z «B» ∧
    ∀ {b }
      {ι } {«u» : Ultrafilter ι} {L : Series «u»} («T» : Frame L ..) I (g : Strip b),
      T.block I 0 2 F g.tilt «B» ≤ T.envelope c I g
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout 0 c.a c.a_ne 2 <| by decide
  use P.w W branch v 0 1 z, P.w_nonneg ..
  intro b ι «u» L «T» I g
  rw [← T.block_teich I _ _ _ hz hn,
    T.C.star_congr <| T.C.kill_dvd (T.kill_block I F Nat.zero_le _ le_rfl g) hd]
  refine P T.C.star_sum _ K trans Finset.sup_le μ σ _ J
  apply le_trans _ <| T.le_envelope c I g σ
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I 0 2 g) <| dvd_mul_right ..
  filter_upwards [Design.eventually v.resPrime D _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h] with b hd
  obtain ⟨«R»⟩ := hd
  intro ι «u» L «T» I Y _ _ α β «G» ha hb
  apply (T.savings c «R» ha hb <| contains «T» I R.g).trans
  apply add_le_add G sub_le_sub_right W discount «T» I R.high _ le_rfl |>.trans_eq
  rw [remainder]
  linear_combination Module.finrank ℚ «K» * R.net
  intro hA
  filter_upwards [auxLemma s v «P» hA s.band, Marker.eventually_active s «P» 2 1 one_pos]
    with U hp ha
  filter_upwards [hp, ha] with b price active
  simp at active
  intro ι «u» L «T» I
  have := defect_marker «T» (I := I) hA active.flat.1 price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder] at this
  rw [gain, meet]
  linear_combination this
section
omit [NumberField «K»]
variable {n n' }

def lower {α : Type} : n ∣ n' → ι → (α → ModO «K» n') →+ α → ModO «K» n :=
  μ h i AddMonoidHom.pi ν «k» down h i K comp Pi.evalAddMonoidHom _ «k»

theorem surj_lower α (h : n ∣ n') :
    ∀ᶠ i : ι in «u», Function.Surjective <| lower («K» := «K») (α := α) h i :=
  Eventually.of_forall k surj_reduce h |>.comp_left

theorem lower_modO {α } (h : n ∣ n') (i : ι) (x : α → 𝓞 «K») :
    lower h i (modO _ <| x ·) = (modO _ <| x ·) := rfl
end

def mulAll : ℕ → ι → Coord s b →+ Coord s b :=
  μ n i AddMonoidHom.pi ν «k» mulBy n i K comp Pi.evalAddMonoidHom _ «k»

/-- Descend to precision fixed from U. -/
theorem descend (hu : Z U)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ M e 2 ∣ v.resPrime.val ^ b.n) :
    ∃ «Q» : BProbe L I k overlapCoords s → ModO «K» (v.resPrime.val ^ M e 2),
      Q.pull F lower hd = meet «T» s I A U ∧ Q.Ceil U := by
  apply exists_descend F (ceil_finset_sup hu k k T.ceil_jet I _ 2
      (Strip.le_rect hu |>.mp le_rfl).2 |>.pull hu _: marker .. |>.Ceil U).of_le inf_le_left _
      (k surj_reduce hd |>.comp_left) <| mulAll _
  swap
  intro i x hx
  choose y hy using (down_ker hd i _ <| congrFun hx ·)
  use y, funext hy
  refine le_bot_iff.mp <| pull_mono _ inf_le_left |>.trans J
  simp only [ pull_finset_sup]
  apply Finset.sup_le
  intro τ _
  let := branch v 0 τ
  have := congrArg (ν q q.pull k entry <| s.slot τ) (by
    rw [T.lit_mulBy, map_natCast, (by
      rw [Nat.cast_pow, pow_mul, T.C.star_congr <|
          T.C.kill_dvd (T.C.kill_down (T.jet_le I this 2 _) <|
        T.kill_teich_p_pow I _ _ (by
        obtain ⟨onD, hc⟩ := Strip.le_rect   hu |>.mp le_rfl
        apply onD.low hc |>.mono
        rwa [threshold_zero] )) <| dvd_of_eq
            (sub_sub_cancel ..).symm K trans
          sub_dvd_pow_sub_pow ..]
      exact T.C.kill_dvd (T.kill_jet I F Nat.zero_le _ le_rfl _) <| pow_dvd_pow_of_dvd
          (P.xi_def this.1 ▸ P.eta_dvd_xi
        this K trans sub_dvd_pow_sub_pow ..) 2 : T.C.star _
 .. = ⊥), pull_bot] : (T.jet I
      .. |>.pull T.lit).pull _ = ⊥)
  simp only [pull_pull, pull_bot] at this
  rw [want, pull_pull]
  exact this.le
end FlagOverlap
end
namespace Fontaine
variable {«p» } («F» : Fontaine «p»)
  {«K»} [Field «K»] [NumberField «K»] [IsGalois ℚ «K»]
def eta s   := F.factor «K» s |>.choose

variable («K») in
lemma xi_eq s : F.xi «K» s = ∏ σ, F.eta s σ := F.factor ..|>.choose_spec.1

lemma eta_dvd s σ : F.eta s σ ∣ F.xi «K» s := by
  simp_all [F.xi_eq, Finset.dvd_prod_of_mem]
section
variable (s) (σ : Branch «p» «K»)
lemma ev_eta : F.ev s σ G F.eta s σ = 0 := F.factor ..|>.choose_spec.2 σ

lemma kernel x : F.ev s σ x = 0 ↔ F.eta s σ ∣ x := by
  classical
  constructor
  intro
  let c := ∏ τ ∈ Finset.univ.erase σ, F.eta s τ
  have hc : F.xi .. = F.eta .. * c
  simpa  [F.xi_eq] using (P Finset.mul_prod_erase <| Finset.mem_univ σ).symm
  have := F.xi_regular «K» s
  rw [hc, mul_mem_nonZeroDivisors] at this
  have h τ : F.ev s τ M x c = 0
  simp
  by_cases h : τ = σ
  apply Or.inl
  rwa [h]
  right
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr mk h Finset.mem_univ _) <| F.ev_eta ..
  obtain ⟨y,hy⟩ := F.xi_dvd s _ h
  use y, mul_cancel_right_mem_nonZeroDivisors this.2 K mp by rw [hy, hc, mul_right_comm]
  rintro ⟨_,rfl⟩
  rw [map_mul, F.ev_eta, zero_mul]

lemma test_dvd x : F.eta s σ ∣ F.test s σ x :=
  F.kernel .. K mp F.ev_test_self ..
end

lemma ev_eta_ne {s t} {σ τ : Branch «p» «K»} : (s,σ) ≠ (t,τ) → F.ev s σ G F.eta t τ ≠ 0 := by
  intro hne h
  have vanish {x} (hx : F.eta t τ ∣ x) : F.ev s σ x = 0
  obtain ⟨_,rfl⟩ := hx
  rw [map_mul, h, zero_mul]
  by_cases hs : s = t
  subst t
  refine hne <| Prod.ext rfl <| branch_ext ν x sub_eq_zero.mp J
  simpa  [ F.ev_test s] using vanish <| F.test_dvd ..
  have := vanish <| F.eta_dvd ..
  rw [xi, F.ev_incl] at this
  exact F.atShift_ξ_ne hs this

lemma contact_unram (hd : ‖(discr «K» : ℂ_[«p»])‖ = 1)
    s {σ τ : Branch «p» «K»} : σ ≠ τ → ‖F.ev s σ <| F.eta s τ‖ = 1 := by
  intro hne
  apply F.norm_ev_le .. |>.eq_or_lt.resolve_right
  intro h
  refine hne <| unram_ext hd ν x J
  rw [← F.ev_test s]
  exact lt_of_le_of_lt W F.norm_ev_le_of_dvd _ _ Res F.test_dvd h

/-! ## First-order formula -/

open  TrivSqZeroExt

omit [NumberField «K»] [IsGalois ℚ «K»] in
def dualEv : ℕ → Branch «p» «K» → F.R «K» →+* DualNumber ℂ_[«p»] :=
  μ s σ Over.pair F F.dual.comp V F.frob s toRingHom
    <| algebraMap .. K comp restriction σ
section
omit [NumberField «K»]

 
variable (s σ)

lemma dualEv_incl x :
    F.dualEv s σ G F.incl «K» x = F.dual G F.frob s x := Over.pair_l ..

lemma dualEv_const x :
    F.dualEv s σ G F.const «K» x = mk F σ x 0 := Over.pair_r ..

lemma fst_dualEv s (σ : Branch «p» «K») x : fst W F.dualEv s σ x = F.ev s σ x := by
  let := ℂ_[«p»]
  exact RingHom.congr_fun (by
    apply F.pair_ext <;> intro
    rw [RingHom.comp_apply, dualEv_incl, ev_incl]
    exact F.fst_dual _
    rw [RingHom.comp_apply, dualEv_const,
        ev_const]; rfl : (fstHom this this this |>.toRingHom).comp _ = F.ev ..) x

lemma dualEv_xi : F.dualEv s σ G F.xi «K» s = mk 0 -1 := by
  rw [xi, dualEv_incl]
  ext <;> simp

variable («K») in
def teich s x := F.incl «K» <| F.br s x

lemma dualEv_teich {x} : ‖x‖ ≤ 1 → F.dualEv s σ W F.teich «K» s x = mk x F.D x := by
  intro hx
  rw [teich, dualEv_incl, F.frob_br]
  exact TrivSqZeroExt.ext w V F.fst_dual _ trans F.bracket_spec hx <| F.D_of hx
end

lemma dualSq s (σ : Branch «p» «K») x : F.dualEv s σ x = 0 → F.eta s σ ^ 2 ∣ x := by
  intro h
  obtain ⟨y,rfl⟩ := F.kernel s σ x K mp by rw [← fst_dualEv, h]; rfl
  obtain ⟨z,hz⟩ := F.eta_dvd s σ
  have : snd W F.dualEv s σ M G F.xi «K» s y = 0
  simp [hz, mul_right_comm,  h]
  rw [map_mul, DualNumber.snd_mul, dualEv_xi, fst_dualEv] at this
  rw [sq]
  exact mul_dvd_mul_left _ <| F.kernel .. K mp by simpa

/-! ## Prism -/

variable («K»)

def prism : Prism «p» «K» := ⟨_,
    _,
    _,
    ν i F.ev_const i.1 i.2,
    ν i F.norm_ev_le i.1 i.2,
    F.T.map _,
    by
        rintro _ ⟨y,hy,rfl⟩ hn i
        simpa  using F.atShift_T_ne _ hy ν h by
          apply hn
          rw [h, map_zero],
    by
        simp_all [ev_incl, F.atShift_add_T],
    F.teich «K»,
    μ s x receipt _ Res F.br_mem rfl,
    fun s σ x hx => F.ev_incl .. K trans F.br_spec s hx,
    _,
    ν s by rw [xi, ξ, map_sub]; rfl,
    ν i F.eta i.1 i.2,
    F.xi_eq «K»,
    ν i F.kernel i.1 i.2,
    F.ev_eta_ne,
    F.D,
    F.D_add,
    F.D_mul,
    fun i a b x z hx hz h he => by
        apply F.dualSq
        simp
        apply TrivSqZeroExt.ext <;>
        simp only [fst_sub, snd_sub, fst_add, snd_add, fst_mul, DualNumber.snd_mul] <;>
        simp [P dualEv_teich _ hz, P dualEv_teich _ hx, P dualEv_teich _ h,
        dualEv_const, dualEv_xi, he] <;> ring,
    ν s by
      let «T» (σ : Branch «p» «K») := Finset.univ.filter (· < σ)
      let x σ := ∏ τ ∈ «T» σ, F.eta s τ
      let «M» := Matrix.of μ σ τ F.ev s σ <| x τ
      have hm σ : ‖«M» σ σ‖ = ∏ τ ∈ «T» σ, ‖F.ev s σ <| F.eta s τ‖
      rw [← norm_prod, ← map_prod]
      rfl
      have hp σ τ (h : τ ∈ «T» σ) : OVal ‖F.ev s σ <| F.eta s τ‖
      exact norm_pos_iff.mpr <| F.ev_eta_ne ν e (Finset.mem_filter.mp h).2.ne'
          <| congrArg Prod.snd
        e
      have hdiag σ  := V hm σ symm ▸ Finset.prod_pos <| hp σ
      have  := (by
        let «E» := evaluation «p» «K»
        rw [(by
          ext σ τ
          exact congrFun Res F.ev_repr σ |>.symm: Matrix.of _ = «E»
              * V F.atShift s mapMatrix F Matrix.of _),Matrix.det_mul,←
              RingHom.map_det,norm_mul,mul_pow,← norm_pow E.det,branch_det]
        exact mul_le_of_le_one_right F norm_nonneg _ <| pow_le_one₀ F norm_nonneg _ <|
            F.norm_atShift_le
          .. : ‖(Matrix.of μ σ τ F.ev s σ <| x τ).det‖ ^ 2 ≤ ‖(discr «K» : ℂ_[«p»])‖)
      rw [M.det_of_isLowerTriangular <| by
        intro σ τ this
        change F.ev s σ _ = 0
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr mk F Finset.mem_univ σ this) <|
            F.ev_eta ..,
          norm_prod] at this
      refine le_trans F le_of_eq J <| Real.log_le_log
        G pow_pos (Finset.prod_pos μ σ _ hdiag σ) _ this
      rw [Real.log_pow, Real.log_prod μ σ _ hdiag σ |>.ne']
      refine congrArg _ <| Finset.sum_congr rfl μ σ _ J
      rw [hm, Real.log_prod μ τ this hp σ τ this |>.ne'],
    F.contact_unram,
    fun hd s σ τ hm => by
      apply le_antisymm
      have := F.kernel_prod_bound <| F.ev_eta s σ
      rwa [Finset.prod_eq_single_of_mem τ F Finset.mem_univ _ ..] at this
      intro υ _ hne
      apply F.norm_ev_le .. |>.eq_or_lt.resolve_right
      intro this
      exact hne <| unram_ext hd <| (by
        intro
        simpa [ F.ev_succ_test s] using lt_of_le_of_lt W F.norm_ev_le_of_dvd _ _ Res F.test_dvd
            this :
          Match ..).overlap hm
      simpa [← F.norm_ev_xi_succ s τ] using F.norm_ev_le_of_dvd _ _ <| F.eta_dvd ..⟩

lemma lifts : F.prism «K» |>.Lifts where
  lift m A «B» _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    use Over.pair F f.comp g o, P Over.pair_r
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    use z, Over.pair_l .. K trans congrArg f hz, ν σ F.ev_incl .. |>.trans J
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht:= F.pair_ext (RingHom.congr_fun
      <| F.hom_ext hp F f.comp _ F g.comp _ μ x hx ht _ receipt x hx rfl) ho
end Fontaine

/-- The coefficient prisms for the local jet construction. -/
theorem prisms «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] : Prisms «K» := by
  intro «p»
  obtain ⟨«F»⟩ := (⟨WittBuild.model «p»⟩ : Nonempty <| Fontaine «p»)
  exact mk _ F.lifts «K»
open OAI.NumberTheory.Transcendence.Arith Build
namespace Build
variable {«K» } [Field «K»] [NumberField «K»] [IsGalois ℚ «K»]
  {v : FinPlace «K»} {κ }

def reindex (v : FinPlace «K»)  :=
  Equiv.ofBijective _ mk F emb_inj v emb_surj v
variable («Z» : ScaledModel v κ) [Z.WindowLaws] (hκ b)

def ghost (s : Slot v.resPrime «K») I g   :=
  if hs : s.1 ≤ b.shifts then
    high «Z» hκ b hs |>.heights I g|>.pull
      (listen «Z» b s.1 F V reindex v symm s.2 · |>.toAddMonoidHom)
  else ⊥
variable {«Z» hκ b s }
local notation "L" => ghost «Z» hκ b

lemma ghost_tracks (hs : s.1 ≤ b.shifts) I : Tracks <| L s I := by
  unfold ghost
  simpa only [dite_eq_left hs] using high «Z» hκ b hs |>.tracks I |>.pull _

variable {«P» : Prism v.resPrime «K»} {«C» : Coeff Z.U P.R G «X» «Z» b}
  (hκ)

def assemble (hC : Placed «Z» b «C») : Frame Z.series «P» b where
  «X» := «X» «Z» b
  literal := lit «Z» b
  «C» := «C»
  compatible := hC.compatibility
  «F» := mainProbe «Z» hκ b
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := L
  ghost_le {s} hs I g := by
    refine BProbe.le_iff.mpr names «W» x hx J
    obtain ⟨ht,hb⟩ := has_main.mp hx
    rw [ghost, dite_eq_left hs, BProbe.has_pull]
    let τ := reindex v |>.symm s.2
    refine ⟨ht,World.has_sum (d:= Finset.univ) (μ i _ high «Z» hκ b hs |>.has_mul
        (branch «Z» b τ · G Over.basis «K» i)
        (has_late «Z» hκ b hs g F hb i)) |>.congr
      (Eventually.of_forall ν j funext ν ω J)⟩
    change _ = P P G listen «Z» b
    rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
    exact Finset.sum_congr rfl k k mul_comm ..
  ghost_killed {s} hs I g := by
    rw [ghost, dite_eq_left hs, BProbe.pull_pull]
    let τ := reindex v |>.symm s.2
    have he : emb v τ = s.2 := reindex v |>.apply_symm_apply _
    have := hC.eta s.1 τ
    rw [he] at this
    refine BProbe.pull_congr _ (this.mono names j hj x J) |>.trans F BProbe.pull_zero _
    change listen «Z» b s.1 τ j M G C.rep _ j x = 0
    rw [map_mul, hj, zero_mul]
  sup_ghost hs I := ghost_tracks hs I |>.sup
  interp_ghost hs I := ghost_tracks hs I |>.curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply BProbe.cap_pull_le .. |>.trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg := by
    simpa [ghost, dite_eq_left hs] using le_cap_high «Z» hκ b hs I hD hg _

lemma realized (hC : Placed «Z» b «C») : Realized <| assemble hκ hC := by
  intro n hn τ g «W» c x ht ha
  let l j z := lit «Z» b j <| modO _ z
  let := τ⁻¹ • x
  let z  := μ j ω Z.glob j <| this j ω
  change W.Has (L _ .. |>.raw.focus ..) (μ j ω l ..) ↔ _
  have ty : W.Typed c.I this := ht.map k (τ⁻¹ • ·)
  have ay  := ha.map k (τ⁻¹ • ·)
  have : V reindex v symm Res emb = τ := reindex v |>.symm_apply_apply τ
  rw [ghost, dite_eq_left <| by omega, this, BProbe.raw_pull,
      ← P Probe.pull_focus _ c.le, World.has_pull,
      and_iff_right <| World.has_tap.mpr mk F ht.map l ha.map l]
  have := high «Z» hκ b hn |>.has_focus c g z
  rw [and_iff_right <| World.has_tap.mpr mk F ty.map _ ay.map _] at this
  rw [(by
    funext
    change P P listen _ (P P lit) = _
    rw [lit_modO, listen_r]
    rfl : μ j ω listen .. |>.toAddMonoidHom _ =
      μ j ω Red.mk _ K toAddMonoidHom z ..), ← this]
  use .«mk» ty ay, ν h h.has
end Build

/-- The lower jet theorem. The hypotheses are two other components:
the profile laws, and the arithmetic prisms. -/
theorem lower [Profiles] «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] :
    Prisms «K» → Lower «K» := by
  intro h v
  obtain ⟨«P»,hP⟩ := h v.resPrime
  use «P»
  intro κ «Z» hκ b
  obtain ⟨_,hC⟩ := place «Z» b hP
  exact mk _ realized hκ hC
section
namespace FlagOverlap
open Cone
variable {c : Cut} {d}
/-! ## Supply above the basal height -/
section
variable {ι «u» } {L : Series «u»} {«W» : World L}
  {«X» Y : ι → Type} [Each Finite «X»] [Each AddCommGroup «X»]
  [Each Finite Y] [Each AddCommGroup Y]
  {«P» «Q»} {«G» : BProbe L c.J Y} {x : W.Val «X»}

def Gets («W» : World L) (c : Cut) d  («P» : BProbe L c.J «X») x   :=
  W.Has G V P.raw.shift F up d focus c.I 0 x

def Gets.mono (hx : Gets «W» c d «P» x) (h : «Q» ≤ «P») :=
  World.Has.mono hx <| Probe.focus_mono c.le <| Probe.shift_le_shift_iff.mpr h

theorem gets_sup : Gets «W» c d («P» ⊔ «Q») x ↔ Gets «W» c d «P» x ∧ Gets «W» c d «Q» x := by
  unfold Gets
  rw [raw_sup, Probe.shift_sup, P Probe.focus_sup _ c.le, World.has_sup]

theorem gets_bot : Gets «W» c d ⊥ x ↔ W.Has (Probe.mask c.J 0 <| up d : Probe L c.I «X») x := by
  rw [Gets, raw_bot, Probe.shift_tap, zero_add]; rfl

theorem gets_all {α } {«S»: Finset α} {f } : Gets «W» c d ⊥ x → (Local i «S» Gets «W» c d F f i x) →
    Gets «W» c d F S.sup f x :=
  by
  classical
  induction «S» using Finset.induction_on with
  | empty => simpa
  | insert  =>
    rw [Finset.sup_insert, gets_sup]
    grind

theorem gets_pull (hd : Z d) {f } (hx : Gets «W» c d ⊥ x) :
    Gets «W» c d F G.pull f x ↔ Gets «W» c d «G» μ i «w» f i <| x i «w» := by
  have : Local r c.J temp r 0 ≤ temp r F up d
  intro _ _
  simpa
  rw [gets_bot] at hx
  unfold Gets
  rw [raw_pull, Probe.shift_pull, zero_add, P Probe.pull_raise this, P Probe.focus_sup _ c.le,
    ← P Probe.pull_focus _ c.le, World.has_sup, World.has_pull]
  use ν hh hh.1.2, (.intro ⟨hx.mono <| Probe.tap_le_mask c.le this, ·⟩ hx)

theorem gets_cool: Z d → Gets «W» c d ⊥ x → W.SuppliesAtCut c «P» x → Gets «W» c d F P.cool d x:= by
  intro hd hx hp
  rw [Gets, shift_cool «P» hd, P Probe.focus_sup _ c.le, World.has_sup]
  use hp, gets_bot.mp hx

variable {«K»} [Field «K»] [NumberField «K»]
  {α : Type} {x : α → W.Val (k 𝓞 «K»)}

def reduceTuple n («W» : World L) (x : α → W.Val k 𝓞 «K») :
    W.Val k α → ModO «K» n := names i «w» j modO n <| x j i «w»
variable [Finite α]

theorem basal (hx : Q i W.HasTapMod c d 0 <| x i) n [NeZero n] :
    Gets «W» c d ⊥ <| reduceTuple n «W» x :=
  gets_bot.mpr <| World.has_mask_pi  c.le _ |>.mpr ν i hx i |>.send_exact k modO n |>.toAddMonoidHom

theorem gets_lower {n m } [NeZero m] [NeZero n]
    {«P» }
    (hd : Z d) (hx : Q i W.HasTapMod c d 0 <| x i) h :
    Gets «W» c d w P.pull lower h W reduceTuple n «W» x
        ↔ Gets «W» c d «P» W reduceTuple m «W» x:= by
  rw [gets_pull hd <| basal hx n]
  exact iff_of_eq <| congrArg _
    <| funext ν i funext ν «w» lower_modO ..
end

 
variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ} {L : ScaledModel v κ} {«W»}
  {«P» : Prism v.resPrime «K»} {b}
  {«T» : Frame L.series «P» b}
  {s A U x}

/-! ## Taps -/

theorem by_taps : Z d → Z U → V s.flag v «w» /2 ≤ A → (Q i W.HasTapMod c d 0 <| x i) →
    (Q i W.HasTapMod c B d U 0 <| x F .inl i - S j s.L i j • x F .inr j) →
        (W.HasTapMod c B d B A cap V s.flag v «w» 2 0 <| S j V s.flag v α j • x F .inr j) →
        (W.HasTapMod c B d C A cap V s.flag v «w» 2 0 <| S j V s.flag v β j • x F .inr j) →
        Gets «W» c d (meet «T» s c.J A U)
    W reduceTuple _ «W» x :=
  by
  have auxLemma (hd : Z d) (hx : Q i W.HasTapMod c d 0 <| x i) {t } (ht : Z t)
    (f : Coord .. →+ b.alphabet «K») {y} (hy : W.HasTapMod c B d t 0 y)
    (he : R i «w» f (reduceTuple _ «W» x i «w») = modO _ G y i «w») :
    Gets «W» c d G listen t f <| reduceTuple _ «W» x
  rw [listen, gets_pull hd <| basal hx _, Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact k modO _ |>.toAddMonoidHom
  intro hd hu hA hx hc ha hb
  apply Gets.mono _ inf_le_right
  rw [taps, gets_sup, gets_sup]
  refine receipt J (auxLemma hd hx (by linarith [s.flag v |>.w_nonneg]) _ ha J) auxLemma hd hx
      (sub_nonneg.mpr hA) _ hb J
  refine gets_all G basal hx _ μ i _ auxLemma hd hx hu _ F hc i k k J
  simp [cipher]
  all_goals simp [flag, reduceTuple]

/-! ## Markers -/

theorem by_marker [Profiles] (h : Ready «T») : Z d → Z U → G (Strip.rect b s.band
    <| d+U).Flat s.band B d U → (Q i W.HasTapMod c d 0 <| x i) →
    (Q τ L.Feeds «W» c ⟨τ, s.band.scale κ h.pos⟩ B d U <| x p .inl s.slot τ) → Gets «W» c d
    (meet «T» s c.J A U) W reduceTuple _ «W» x :=
  by
  intro hd hu hs hx hf
  apply Gets.mono _ inf_le_left
  apply gets_all <| basal hx _
  intro τ _
  rw [want, gets_pull hd <| basal hx _]
  apply (gets_cool hd (gets_bot.mpr <| hx _ |>.send_exact (T.global · |>.toAddMonoidHom)) <|
    h.feeds F Nat.zero_le _ F hf τ mk hs.ceil names r _ hr hs.onBand ν hmem by
    apply hr
    rwa [freq_zero, Band.mul_mem_scale]).mono
  rw [P P T.jet_cool hd]
  obtain ⟨ho,hc⟩ := Strip.le_rect   hu |>.mp le_rfl
  refine P T.jet_mono _ <| ho.le μ r hr X hc r F s.band.mem_pos hr trans J
  simp [Strip.cool_apply, hd, hs.of_mem, hr]
end FlagOverlap
open Cone

 
variable {«K»} [Field «K»] [NumberField «K»]
  {v : FinPlace «K»} {κ} {L : ScaledModel v κ} 
  {«P» : Prism v.resPrime «K»} {b}
  {«T» : Frame L.series «P» b}
section
variable [Profiles] {s}

set_option maxHeartbeats 800000 in
theorem Ready.leafPack [IsGalois ℚ «K»] {g : Strip b} {t }
    (h : Ready «T») (a : Marker.Active s «P» 1 g t cap 1 2 <| by norm_num) I :
    Nonempty <| L.LeafPack h.pos s I t <| Marker.loss s «P» := by
  let «M» := T.mark s I 1 g
  refine .intro ⟨_, M.raw, M.floor, J, J⟩
  rw [Probe.cap_zero, M.len_raw, T.cap_mark a I le_rfl <| by decide]
  norm_num
  intro «W» x ht hf hp τ
  let D := s.band.scale cap κ 2 <| div_pos h.pos <| by norm_num
  refine h.realizesProfile_iff (g := g)  F Nat.zero_le _ τ
    Res D.window_up J |>.mpr receipt F ht _ F hf _ World.supplies_full.mpr J
  intro r hr
  rw [a.flat.2 r hr, freq_zero]
  have : r ∈ s.band.scale cap 1 2 (by norm_num) ↔ κ*r ∈ D
  rw [Band.mem_scale, Band.mem_scale]
  have := h.pos
  rw [show κ*r / cap κ 2 = r / cap 1 2 by field_simp]
  by_cases hm : κ*r ∈ D
  rw [P D.up_of_mem hm, P Band.up_of_mem _ <| this.mpr hm]
  rw [P D.up_of_notMem hm, P Band.up_of_notMem _ <| mt this.mp hm]
  exact (has_pull.mp <| hp.mono p raw_mono Finset.le_sup (f := ν σ T.jet .. |>.pull
    _) <| Finset.mem_univ τ).2
end
variable [Profiles]

 
open FlagOverlap

theorem flagOverlap [IsGalois ℚ «K»] (lower : Lower «K»)
    s (v : FinPlace «K») A : V s.flag v «w» /2 ≤ A → E loss Z loss ∧
    (tail t atTop ∀ {κ } (L : ScaledModel v κ) hk I,
      Nonempty <| L.LeafPack hk s I t loss) ∧
    tail U atTop E q OVal q ∧
      ∀ {κ } (L : ScaledModel v κ) hk
        N [NeZero N] (_ : q ∣ N) c d (_ : Z d),
        Nonempty <| L.FlagOverlap hk s c d A U loss N := by
  intro hA
  obtain ⟨«P», hp⟩ := lower v
  use Marker.loss s «P», Marker.loss_nonneg ..
  constructor
  filter_upwards [Marker.eventually_active s ..] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨«T», hr⟩ := hp L hk b
  exact Ready.leafPack  ⟨hk, hr⟩ hb I
  filter_upwards [eventually_ge_atTop 0, eventually_gain «P» hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt <| s.band.hi * U / Real.log v.resPrime.val
  rw [div_lt_iff₀ <| prime_log_pos _] at he
  use v.resPrime.val ^ M e 2, pow_pos v.resPrime.prop.pos _
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ := (hg.and <| (ample_rect v.resPrime s.band <| add_nonneg hd
    hu).and <| ample_ge _ 0 0 _).exists
  obtain ⟨«T», hr⟩ := hp L hk b
  -- Descend the marker/tap meet to the fixed precision, then raise the floor.
  have bd := pow_dvd_pow v.resPrime.val big
  obtain ⟨«Q», hq, ceil⟩ := descend  (I := c.J) «T» hu he.le bd
  let «R» := Q.pull <| FlagOverlap.lower dvd
  have : gain s v A .. ≤ R.cap
  rw [P cap_pull <| surj_lower .., ← cap_pull F FlagOverlap.lower bd «Q» <| surj_lower .., hq]
  exact price ..
  have via {«W» x }
      (hx : Q i W.HasTapMod c d 0 <| x i) :
      Gets «W» c d «R» .. ↔
      Gets «W» c d (meet «T» s c.J A U) W reduceTuple _ «W» x
  simpa  [← hq, gets_lower hd hx bd] using gets_lower hd hx dvd
  refine .intro ⟨R.raw.shift <| up d, J, J, J, J, J⟩
  simpa  [Probe.shift_tap] using Probe.shift_le_shift_iff (a := up d).mpr R.floor
  rw [add_comm .., up_add, ← Probe.shift_tap]
  exact Probe.shift_le_shift_iff.mpr <| ceil.pull hu _
  rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
  exact scale_le .. |>.mpr this
  intro «W» x hx hf
  exact via hx K mpr by_marker  ⟨hk, hr⟩ hd hu size hx hf
  intro «W» x hx this ha hb
  exact via hx K mpr by_taps hd hu hA hx this ha hb
end

theorem jets [Profiles] «K» [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] : JetAPI «K» := by
  have := lower «K» <| prisms «K»
  use taper this, sweep this, flagOverlap this,
      fun hk hu _ hw hl   => realizesProfile_frob_iff this hk hu
    hw hl |>.mp, fun hk hu _ hw _ _ _ ha ht hl le   => feeds_frob this hk hu hw ha ht hl le, fun hk
      hu _ _ _ _ ht hc hl   => covers this hk hu ht hc hl
