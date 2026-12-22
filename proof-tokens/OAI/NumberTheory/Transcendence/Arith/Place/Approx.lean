-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-! # Approximation and fractional ideals

* Strong approximation at finite places after clearing denominators.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
-/

noncomputable section

open NumberField Function Filter IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace FinPlace
lemma exists_small_step (v : FinPlace K) {r } (hr : 0 < r) : ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr <| inv_lt_one_of_one_lt₀ v.one_lt_step

lemma crt {s : Set _} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv (b - a v) < ε v := by
  choose! n hn using fun v hv => exists_small_step v <| hε v hv
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal 
    _ n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h <| HeightOneSpectrum.ext e) fun v => a v
  use b
  intro v hv
  exact ((v.mem_pow_iff ..).mp <| hb v <| hs.mem_toFinset.mpr hv).trans_lt <| hn v hv

/-- Approximate a finitely supported family at every finite place. Clear a
common denominator and apply the Chinese remainder theorem once. -/
lemma strong_approx (a : FinPlace K → K) (ha : ∀ᶠ v in cofinite, a v = 0)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x , ∀ v , v.abv (x - a v) ≤ R v := by
  have hs := eventually_cofinite.mp ha
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ hs.toFinset a
  have hd0 : (d.val : K) ≠ 0
  simp
  have den v : ∃ z : 𝓞 K, z = d.val * a v
  by_cases h : a v = 0
  use 0
  simp [h]
  exact hd v <| hs.mem_toFinset.mpr h
  choose z hz using den
  obtain ⟨b,hb⟩ := crt (eventually_cofinite.mp (by
    filter_upwards [hR', Place.eventually_iff_fin.mp <| Place.eventually_one hd0] with v hr hv
    rwa [show v.abv _ = 1 from hv, mul_one] : ∀ᶠ v  in cofinite, 1 ≤ R v * v.abv _)) z fun v _ =>
      mul_pos (hR v) <| v.abv.pos hd0
  use b / d.val
  intro v
  rw [show b / d.val - a v = (b - z v) / d.val by
        rw [hz, sub_div, mul_div_cancel_left₀ _ hd0],
      map_div₀, div_le_iff₀ <| v.abv.pos hd0]
  by_cases h : 1 ≤ R v * v.abv d.val
  exact (v.abv_le_one <| b - z v).trans h
  grind
end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal
-- Name with no local notation involving section variables.
abbrev FracIdeal K [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

namespace FinPlace
open Real
/-- The principal fractional ideal records the absolute value through its local exponent. -/
lemma abv_principal (v : FinPlace K) {x } (hx : x ≠ 0) :
    v.abv x = v.step ^ (-count K v (spanSingleton _ x)) := by
  have aux a (ha : a ≠ 0) :
      v.abv _ =
        v.step ^ (-count K v (spanSingleton _ <| algebraMap (𝓞 K) K a))
  rw [← coeIdeal_span_singleton, count_coe K v <| by simpa, abv_eq_val,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg ha, valToReal_exp]
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap _ K b ≠ 0
  grind
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul, ← e, aux a <| by grind, aux b <| by grind, e, ← spanSingleton_mul_spanSingleton,
    count_mul K v (spanSingleton_ne_zero_iff.mpr hx) <| spanSingleton_ne_zero_iff.mpr hb',
    neg_add, zpow_add₀ v.step_pos.ne']

/-- At exact radii, take the product of the prime powers with the prescribed
exponents. Membership and norm follow directly from factorization. -/
lemma exists_fracIdeal {R } (hR : HasFiniteSupport R)
    (hex : ∀ w , ∃ x, w.abv x = exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w , w.abv x ≤ exp (R w)) ∧
      log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  have choose_power v : ∃ n : ℤ, v.step ^ (-n) = exp (R v)
  obtain ⟨x,hx⟩ := hex v
  have h := v.abv_eq_step <| v.abv.pos_iff.mp <| (exp_pos _).trans_eq hx.symm
  use -WithZero.log (v.valuation K x)
  grind
  choose n hn using choose_power
  have hf : ∀ᶠ v in cofinite, n v = 0
  filter_upwards [hR] with v hv
  have h := hn v
  rw [hv, exp_zero, ← zpow_zero v.step,
    (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_eq_zero] at h
  assumption
  let f v := (v.asIdeal : FracIdeal K) ^ n v
  let I := ∏ᶠ v, f v
  use Units.mk0 I <| finprod_ne_zero fun w => zpow_ne_zero _ <| coeIdeal_ne_zero.mpr w.ne_bot
  constructor
  intro x hx v
  rcases eq_or_ne x 0 with rfl|hx'
  simpa using by positivity
  have h := count_mono K v (J := I) (spanSingleton_ne_zero_iff.mpr hx')
    <| spanSingleton_le_iff_mem.mpr hx
  rw [count_finprod K v n hf] at h
  simpa only [v.abv_principal hx',  hn] using zpow_right_mono₀ v.one_lt_step.le <| neg_le_neg h
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  have hg v : g (f v) = (exp <| R v)⁻¹ ^ v.deg
  change (absNorm _ : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← v.step_pow_deg,
    ← hn, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm ..,
    zpow_mul, zpow_natCast]
  change log (g <| ∏ᶠ v, f v) = _
  rw [map_finprod g <| hf.mono fun v hv => by simp [f,hv], finprod_congr hg, log_finprod fun v => by
    positivity]
  simp
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
