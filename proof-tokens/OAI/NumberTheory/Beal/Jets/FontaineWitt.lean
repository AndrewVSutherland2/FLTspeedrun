-- Revised for ShortFLT9, adapted from OpenAI.

/-
This construction uses Jiedong Jiang's implementation of Fontaine's theta map in Mathlib.
-/

import OAI.NumberTheory.Beal.Jets.FontaineBase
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
