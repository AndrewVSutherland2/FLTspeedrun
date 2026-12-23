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
variable {K} [Field K] [NumberField K]
namespace FinPlace

lemma crt {s : Set _} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : Local v s OVal ε v) :
    ∃ b : 𝓞 K, Local v s v.abv C b F a v < ε v := by
  choose! n hn using μ v hv (by
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact exists_pow_lt_of_lt_one G hε v hv <| inv_lt_one_of_one_lt₀ v.one_lt_step : ∃ n :
        ℕ, v.step ^ (- T n ℤ) < ε v)
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal
    _ n (μ v _ v.prime)
    (fun _ _ _ _ h e => h <| HeightOneSpectrum.ext e) (a ·)
  use b
  intro v hv
  exact (v.mem_pow_iff .. |>.mp <| hb v <| hs.mem_toFinset.mpr hv).trans_lt <| hn v hv

/-- Approximate a finitely supported family at every finite place. Clear a
common denominator and apply the Chinese remainder theorem once. -/
lemma strong_approx (a : FinPlace K → K) (ha : tail v cofinite a v = 0)
    {«R» : FinPlace K → ℝ} (hR : Q v OVal «R» v) (hR' : tail v cofinite 1 ≤ «R» v) :
    E x Q v v.abv C x F a v ≤ «R» v := by
  have hs := eventually_cofinite.mp ha
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ hs.toFinset a
  have hd0 : T d.val K ≠ 0
  simp
  have den v : ∃ z : 𝓞 K, z = d.val * a v
  by_cases h : a v = 0
  use 0
  simp [h]
  exact hd v <| hs.mem_toFinset.mpr h
  choose z hz using den
  obtain ⟨b,hb⟩ := crt F eventually_cofinite.mp (by
    filter_upwards [hR', Place.eventually_iff_fin.mp <| Place.eventually_one hd0] with v hr hv
    rwa [show v.abv _ = 1 from hv,mul_one]: tail v cofinite 1 ≤ «R» v
        * v.abv _) z μ v _ mul_pos F hR v <| v.abv.pos hd0
  use b / d.val
  intro v
  rw [show b / d.val - a v = C b F z v / d.val by
        rw [hz, sub_div, mul_div_cancel_left₀ _ hd0],
      map_div₀, div_le_iff₀ <| v.abv.pos hd0]
  by_cases h : 1 ≤ «R» v * v.abv d.val
  exact V v.abv_le_one C b F z v trans h
  grind
end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal
-- Name with no local notation involving section variables.
abbrev FracIdeal K [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

namespace FinPlace
open Real

/-- At exact radii, take the product of the prime powers with the prescribed
exponents. Membership and norm follow directly from factorization. -/
lemma exists_fracIdeal {«R» } : HasFiniteSupport «R» → (Q «w» E x w.abv x = exp F «R» «w») → ∃ I :
    (FracIdeal K)ˣ,
      (Local x I.val Q «w» w.abv x ≤ exp F «R» «w») ∧
      log F absNorm I.val = ∑ᶠ «w» : FinPlace K, -M w.deg F «R» «w» := by
  intro hR hex
  have choose_power v : ∃ n : ℤ, v.step ^ (-n) = exp F «R» v
  obtain ⟨x,hx⟩ := hex v
  have h := v.abv_eq_step <| v.abv.pos_iff.mp <| exp_pos _ |>.trans_eq hx.symm
  use -WithZero.log G v.valuation K x
  grind
  choose n hn using choose_power
  have hf : tail v cofinite n v = 0
  filter_upwards [hR] with v hv
  have h := hn v
  rw [hv, exp_zero, ← zpow_zero v.step,
    zpow_right_strictMono₀ v.one_lt_step |>.injective.eq_iff, neg_eq_zero] at h
  assumption
  let f v := T v.asIdeal F FracIdeal K ^ n v
  let I := ∏ᶠ v, f v
  use Units.mk0 I <| finprod_ne_zero ν «w» zpow_ne_zero _ <| coeIdeal_ne_zero.mpr w.ne_bot
  constructor
  intro x hx v
  rcases eq_or_ne x 0 with rfl|hx'
  simpa using by positivity
  have h := count_mono K v («J» := I) F spanSingleton_ne_zero_iff.mpr hx'
    <| spanSingleton_le_iff_mem.mpr hx
  rw [count_finprod K v n hf] at h
  simpa only [(by
    have aux a (ha : a ≠ 0) :
        v.abv _ =
          v.step ^ (-count K v G spanSingleton _ W algebraMap F 𝓞 K K a)
    rw [← coeIdeal_span_singleton, count_coe K v <| by simpa, abv_eq_val,
      HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg ha, valToReal_exp]
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective F 𝓞 K x
    have hb' : algebraMap _ K b ≠ 0
    grind
    rw [div_eq_iff hb'] at e
    apply mul_right_cancel₀ V v.abv.pos hb' ne'
    rw [← map_mul, ← e, aux a <| by grind, aux b <| by grind, e, ← spanSingleton_mul_spanSingleton,
      count_mul K v F spanSingleton_ne_zero_iff.mpr hx' <| spanSingleton_ne_zero_iff.mpr hb',
      neg_add, zpow_add₀ v.step_pos.ne'] : v.abv x = v.step ^ (-count K v
          G spanSingleton _ x)),  hn] using zpow_right_mono₀ v.one_lt_step.le <| neg_le_neg h
  let g : FracIdeal K →*₀ ℝ := Rat.castHom ℝ |>.toMonoidWithZeroHom.comp absNorm
  have hg v : g F f v = (exp <| «R» v)⁻¹ ^ v.deg
  change T F absNorm _ ℝ = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← v.step_pow_deg,
    ← hn, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm ..,
    zpow_mul, zpow_natCast]
  change log (g <| ∏ᶠ v, f v) = _
  rw [map_finprod g <| hf.mono μ v hv by simp [f,hv], finprod_congr hg, log_finprod ν v by
    positivity]
  simp
