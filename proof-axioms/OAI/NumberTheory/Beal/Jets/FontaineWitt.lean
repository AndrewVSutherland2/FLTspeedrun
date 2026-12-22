module -- Revised for ShortFLT9, adapted from OpenAI.

/-
This construction uses Jiedong Jiang's implementation of Fontaine's theta map in Mathlib.
-/

public import OAI.NumberTheory.Beal.Jets.FontaineBase
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.AdicCompletion.Basic

noncomputable section
namespace OAI.NumberTheory.Beal.Jets

namespace WittBuild

open OAI.NumberTheory.Transcendence.Arith.Local

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) := ⟨p_mem_maximalIdeal _ _⟩

abbrev B := PreTilt (OC p) p
abbrev W := WittVector p (B p)

open Perfection

def seq : B p ≃* Perfection (OC p) p := (quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm

variable {p}

lemma seq_zero (x : B p) : coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let c := coeffMonoidHom (OC p) p
  have hi i : c i x ∣ c i y := by
    apply dvd_iff_norm_le.mpr
    apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
    rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  choose z hz using hi
  have pow i : c i x ^ (p.val ^ i) = c 0 x := coeffMonoidHom_pow_p_pow_self ..
  by_cases hx : c 0 x = 0
  · refine ⟨1, extMonoid fun i => ?_⟩
    have he := eq_zero_of_pow_eq_zero ((pow i).trans hx)
    change c i y = c i (x * 1)
    rw [mul_one, hz, he, zero_mul]
  refine ⟨⟨z, fun i => ?_⟩, extMonoid (fun i => hz i)⟩
  apply mul_left_cancel₀ (a := c i x) (fun e => hx (by
    rw [← pow i, e, zero_pow (pow_ne_zero _ p.prop.ne_zero)]))
  rw [← hz, ← coeffMonoidHom_pow_p' x i, ← mul_pow, ← hz, coeffMonoidHom_pow_p']

lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  have h' : seq p x ∣ seq p y := seq_dvd (by rwa [seq_zero, seq_zero])
  simpa using map_dvd (seq p).symm h'

lemma untilt_zero : (0 : B p).untilt = 0 := by
  have h := WittVector.fontaineTheta_teichmuller (0 : B p)
  rwa [WittVector.teichmuller_zero, map_zero, eq_comm] at h

local instance : IsDomain (B p) :=
  have hz {x : B p} (h : x.untilt = 0) : x = 0 :=
    zero_dvd_iff.mp (dvd_of_untilt (by rw [h, untilt_zero]))
  have : NoZeroDivisors (B p) := ⟨fun {x y} h => by
    have := congrArg PreTilt.untilt h
    rw [map_mul, untilt_zero, mul_eq_zero] at this
    exact this.imp hz hz⟩
  have : Nontrivial (B p) := ⟨1, 0, fun h => one_ne_zero (α := OC p) (by
    rw [← untilt_zero, ← h, map_one])⟩
  NoZeroDivisors.to_isDomain _

lemma surj_untilt (z : OC p) : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  obtain ⟨x, hx⟩ := (seq p).surjective y
  exact ⟨x, by rw [← seq_zero, hx]; rfl⟩

lemma adic_dvd {R} [CommRing R] (c : R) [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    (y) (hy : y ∈ N) : x ∣ y := by
  -- Divide repeatedly, and sum the quotients.
  choose! a z hz e using h
  let u (n : ℕ) := z^[n] y
  have hu (n) : u n ∈ N := by
    induction n with
    | zero => exact hy
    | succ n ih => simpa only [u, Function.iterate_succ_apply'] using hz _ ih
  let A (n : ℕ) := ∑ i ∈ Finset.range n, c ^ i * a (u i)
  have hA (n) : y - A n * x = c ^ n * u n := by
    induction n with
    | zero => simp [A, u]
    | succ n ih =>
      have := e _ (hu n)
      rw [show z (u n) = u (n + 1) from (Function.iterate_succ_apply' z n y).symm] at this
      simp only [A, Finset.sum_range_succ] at ih ⊢
      rw [pow_succ, mul_assoc, ← this, add_mul, ← sub_sub, ih]
      ring
  have hm (n : ℕ) (r s : R) : r ≡ s [SMOD (Ideal.span {c} ^ n • ⊤ : Ideal R)] ↔ c ^ n ∣ r - s := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {c}) A fun {m n} hmn => by
    have hs : _ = A n - A m := eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico _ hmn)
    rw [hm, ← dvd_neg, neg_sub, ← hs]
    exact Finset.dvd_sum fun i hi => (pow_dvd_pow c (Finset.mem_Ico.mp hi).1).mul_right _
  refine ⟨L, sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {c}) _ fun n => ?_)⟩
  rw [hm, sub_zero, show y - x * L = (y - A n * x) + (A n - L) * x by ring, hA]
  exact dvd_add (dvd_mul_right _ _) (((hm ..).mp (hL n)).mul_right x)

open WittVector

def θ (p : Nat.Primes) : W p →+* ℂ_[p] := (algebraMap (OC p) _).comp (fontaineTheta (OC p) p)

lemma θ_t (x : B p) : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val (fontaineTheta_teichmuller x)

lemma diff (x : W p) : ‖θ p x - ((constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣ fontaineTheta (OC p) p x - (constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self]
  exact dvd_iff_norm_le.mp h

lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val) (x : W p) (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ : W p := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0 := by simp [ξ, θ_t, hu]
  refine adic_dvd (p.val : W p) (RingHom.ker (θ p)) ?_ x hx
  intro y hy
  change θ p y = 0 at hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y := by
    apply dvd_of_untilt
    have := diff y
    simp_all
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')

variable (p)

abbrev φ (s) := iterateFrobeniusEquiv (B p) p s

def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩

abbrev t : B p →* W p := WittVector.teichmuller p

lemma Φ_t (s) (x) : Φ p s (t p x) = t p (φ p s x) := map_teichmuller p (φ p s).toRingHom x

def flat (x : ℂ_[p]) : B p := Classical.epsilon fun y => (y.untilt : ℂ_[p]) = x

lemma untilt_flat (x) (hx : ‖x‖ ≤ 1) : ((flat p x).untilt : ℂ_[p]) = x :=
  Classical.epsilon_spec ((surj_untilt ⟨x,hx⟩).imp fun _ => congrArg Subtype.val)

public theorem _root_.OAI.NumberTheory.Beal.Jets.nonempty_fontaine (p : Nat.Primes) :
    Nonempty (Fontaine p) := ⟨{
  A := W p
  θ := θ p
  norm_le x := (fontaineTheta (OC p) p x).property
  unit {x} hx := by
    have h : ‖(constantCoeff x).untilt‖ = 1 := by
      have hd := (diff x).trans_lt ((norm_p_lt_one _ _).trans_eq hx.symm)
      have := Fontaine.norm_sub_of_lt hd
      simp_all
    have h₀ : IsUnit (constantCoeff x) := isUnit_iff_dvd_one.mpr
      (dvd_of_untilt (by rw [h, map_one]; exact (1 : OC p).property))
    -- An inverse modulo p is enough, as W is complete.
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h₀
    have hm : x * t p b - 1 ∈ Ideal.span {(p.val : W p)} := by
      rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul, map_one,
        constantCoeff_apply (t p b), teichmuller_coeff_zero, hb, sub_self]
    have hu := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ hm) 1
    rw [mul_one, sub_add_cancel] at hu
    exact isUnit_of_mul_isUnit_left hu
  T := MonoidHom.mrange (t p)
  T_zero := ⟨0, by simp [t]⟩
  T_dvd := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    unfold t at h
    rw [θ_t, θ_t] at h
    exact map_dvd (t p) (dvd_of_untilt h)
  bracket x := t p (flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (θ_t _).trans (untilt_flat p _ hx)
  ker := ker (untilt_flat p _ (norm_p_lt_one _ _).le)
  frob := Φ p
  frob_mem := by
    rintro s _ ⟨x,rfl⟩
    refine ⟨(φ p s).symm x, (Φ p s).injective ?_⟩
    rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  frob_teich := by
    rintro s _ ⟨x,rfl⟩
    rw [Φ_t, ← map_pow]
    rfl
  lift m _ _ hp c := by
    have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
      rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    let g := Ideal.Quotient.lift _ c hc
    let j := (g.comp (PreTilt.coeff 0)).comp (φ p m).symm.toRingHom
    refine ⟨WittVector.map j, ?_⟩
    rintro _ ⟨x,rfl⟩
    let y := (φ p m).symm x
    refine ⟨y.untilt, (map_teichmuller p j x).trans (congrArg _ ?_), (θ_t x).trans ?_⟩
    · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
    · exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
        (congrArg PreTilt.untilt ((φ p m).apply_symm_apply x).symm).trans (map_pow _ y _))
  hom_ext hp f g h := by
    obtain ⟨n, hn⟩ := hp
    -- Split off the first Teichmüller representative n times.
    have H (n : ℕ) (x) : ∃ y, f x - g x = p.val ^ n * (f y - g y) := by
      induction n with
      | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, hz⟩ : (p.val : W p) ∣ y - t p (constantCoeff y) := by
          rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub,
            constantCoeff_apply (t p _), teichmuller_coeff_zero, sub_self]
        refine ⟨z, ?_⟩
        rw [sub_eq_iff_eq_add] at hz
        rw [hy, hz, map_add, map_add, h _ ⟨_, rfl⟩, add_sub_add_right_eq_sub, map_mul, map_mul,
          map_natCast, map_natCast, ← mul_sub, pow_succ, mul_assoc]
    refine RingHom.ext fun x => sub_eq_zero.mp ?_
    obtain ⟨y, hy⟩ := H n x
    rw [hy, hn, zero_mul] }⟩

end WittBuild


end OAI.NumberTheory.Beal.Jets
