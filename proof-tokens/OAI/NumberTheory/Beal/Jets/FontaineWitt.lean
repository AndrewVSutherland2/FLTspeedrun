-- Revised for ShortFLT9, adapted from OpenAI.

/-
This construction uses Jiedong Jiang's implementation of Fontaine's theta map in Mathlib.
-/

import OAI.NumberTheory.Beal.Jets.FontaineBase
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
namespace WittBuild
open OAI.NumberTheory.Transcendence.Arith.Local
variable (p : Nat.Primes)
local instance : Fact ¬IsUnit (p.val : OC p) := ⟨p_mem_maximalIdeal _ _⟩
abbrev B := PreTilt (OC p) p
abbrev W := WittVector p <| B p
local instance : IsDomain <| B p := PreTilt.isDomain _ _ _ valuation_integers _

open Perfection
def seq : B p ≃* Perfection (OC p) p := (quotientMulEquiv ..).symm

variable {p}
lemma seq_zero x : coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _
lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let c := coeffMonoidHom (OC p) p
  have hi i : c i x ∣ c i y
  apply dvd_iff_norm_le.mpr
  apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) <| norm_nonneg _
  rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  choose z hz using hi
  have pow i : c i x ^ p.val ^ i = c 0 x := coeffMonoidHom_pow_p_pow_self ..
  by_cases hx : c 0 x = 0
  use 1, extMonoid fun i => ?_
  rw [mul_one, hz, eq_zero_of_pow_eq_zero <| (pow i).trans hx, zero_mul]
  use ⟨z, fun i => ?_⟩, extMonoid hz
  apply mul_left_cancel₀ (a := c i x) fun e => by
    apply hx
    rw [← pow i, e, zero_pow <| pow_ne_zero _ p.prop.ne_zero]
  rw [← hz, ← coeffMonoidHom_pow_p' .., ← mul_pow, ← hz, coeffMonoidHom_pow_p']

lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  simpa using map_dvd (seq p).symm (seq_dvd <| by rwa [seq_zero, seq_zero] : seq p x ∣ seq p y)

lemma surj_untilt z : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
  use ⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
    <| by rw [one_pow, ← norm_pow, ha]; exact x.property⟩, Subtype.ext ha
  choose f hf using H
  obtain ⟨x, hx⟩ := (seq p).surjective ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  use x
  rw [← seq_zero, hx]; rfl

lemma adic_dvd {R} [CommRing R] c [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (hx : x ∈ N) (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    y (hy : y ∈ N) : x ∣ y := by
  let f  := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N
  refine AdicCompletion.of_injective_iff.mp fun a b hab => N.injective_subtype ?_
  apply AdicCompletion.of_injective <| Ideal.span {c}
  rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  obtain ⟨a, ha⟩ := (by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    use a, Eq.symm <| Submodule.Quotient.eq _ (y := f a).mpr ?_
    rw [show t - f a = c • .mk z hz from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial : Function.Surjective f)
      ⟨y, hy⟩
  use a, (congrArg Subtype.val ha.symm).trans <| mul_comm ..

open WittVector
def θ p : W p →+* ℂ_[p] := (algebraMap ..).comp <| fontaineTheta ..
lemma θ_t x : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val <| fontaineTheta_teichmuller x
lemma diff x : ‖θ p x - (constantCoeff x).untilt‖ ≤ ‖(p.val : ℂ_[p])‖ := dvd_iff_norm_le.mp (by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self] : (p.val : OC p) ∣
        fontaineTheta _ p x - (constantCoeff x).untilt)

lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val) x (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ  := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0
  simp [ξ, θ_t, hu]
  apply adic_dvd (p.val : W p) (RingHom.ker _) hξ _ x hx
  intro y hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y
  apply dvd_of_untilt
  have := diff y
  simp_all
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -WittVector.teichmuller p a * ξ
  rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul, map_sub,
    map_neg, map_natCast, ha]
  simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left <| norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne'

variable (p)
abbrev φ s := iterateFrobeniusEquiv (B p) p s
def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩

abbrev t : B p →* W p := WittVector.teichmuller p
lemma Φ_t s x : Φ p s (t p x) = t p (φ p s x) := map_teichmuller ..
def flat (x : ℂ_[p])  :=
  if h : ‖x‖ ≤ 1 then (surj_untilt  ⟨x,h⟩).choose else 0
lemma untilt_flat x (hx : ‖x‖ ≤ 1) : (flat p x).untilt = x := by
  rw [flat, dite_eq_left hx]
  exact congrArg Subtype.val (surj_untilt _).choose_spec

def model : Fontaine p := ⟨_,
    _,
    fun x => (fontaineTheta _ p x).property,
    fun {x} hx => by
        exact (mkUnit  (a := (isUnit_iff_dvd_one.mpr
        <| dvd_of_untilt <| by rw [(by
        have := Fontaine.norm_sub_of_lt <| (diff x).trans_lt <| (norm_p_lt_one ..).trans_eq hx.symm
        simp_all : ‖(constantCoeff x).untilt‖ = 1), map_one]; exact (1 : OC p).property : IsUnit <|
          constantCoeff x).unit) rfl).isUnit,
    MonoidHom.mrange _,
    ⟨0, by simp ⟩,
    by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
        rw [θ_t, θ_t] at h
        exact map_dvd _ <| dvd_of_untilt h,
    fun x => t p _,
    fun _ => .intro _ rfl,
    fun hx => (θ_t _).trans <| untilt_flat p _ hx,
    ker <| untilt_flat p _ (norm_p_lt_one ..).le,
    _,
    by
        rintro s _ ⟨x,rfl⟩
        use (φ p s).symm x, (Φ p s).injective ?_
        rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply],
    by
        rintro s _ ⟨x,rfl⟩
        rw [Φ_t, ← map_pow]
        rfl,
    fun m _ _ hp c => by
        let g := Ideal.Quotient.lift _ c (by
        rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast] : Ideal.span _ ≤
          RingHom.ker c)
        use WittVector.map <| (g.comp <| PreTilt.coeff 0).comp (φ p m).symm.toRingHom
        rintro _ ⟨x,rfl⟩
        let y := (φ p m).symm x
        use y.untilt, (map_teichmuller ..).trans <| congrArg _ ?_, (θ_t x).trans ?_
        exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
        exact congrArg Subtype.val <| (congrArg PreTilt.untilt ((φ ..).apply_symm_apply
          x).symm).trans <| map_pow ..,
    fun hp f g h => eq_of_apply_teichmuller_eq f g hp fun x => h _ ⟨x,rfl⟩⟩
end WittBuild

theorem nonempty_fontaine p : Nonempty <| Fontaine p := ⟨WittBuild.model p⟩
end OAI.NumberTheory.Beal.Jets
