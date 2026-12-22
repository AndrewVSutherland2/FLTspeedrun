module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Strong approximation at finite places after clearing denominators -/

@[expose] public noncomputable section


open NumberField Function Filter IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

/-- Approximate a finitely supported family at every finite place. Clear a
common denominator and apply the Chinese remainder theorem once. -/
lemma strong_approx (a : FinPlace K → K) (ha : ∀ᶠ v in cofinite, a v = 0)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v : FinPlace K, v.abv (x - a v) ≤ R v := by
  have hs := eventually_cofinite.mp ha
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ hs.toFinset a
  have hd0 : (d.val : K) ≠ 0 := by simp
  have den (v : FinPlace K) : ∃ z : 𝓞 K, (z : K) = (d.val : K) * a v := by
    by_cases h : a v = 0
    · exact ⟨0, by simp [h]⟩
    exact hd v (hs.mem_toFinset.mpr h)
  choose z hz using den
  have he : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ R v * v.abv (d.val : K) := by
    filter_upwards [hR', Place.eventually_iff_fin.mp (Place.eventually_one hd0)] with v hr hv
    rwa [show v.abv (d.val : K) = 1 from hv, mul_one]
  obtain ⟨b,hb⟩ := crt (eventually_cofinite.mp he) z (fun v _ => mul_pos (hR v) (v.abv.pos hd0))
  refine ⟨(b : K) / d.val, fun v => ?_⟩
  rw [show (b : K) / d.val - a v = (b - (z v : K)) / (d.val : K) by
        rw [hz, sub_div, mul_div_cancel_left₀ _ hd0],
      map_div₀, div_le_iff₀ (v.abv.pos hd0)]
  by_cases h : 1 ≤ R v * v.abv (d.val : K)
  · exact (v.abv_le_one (b - z v)).trans h
  · exact (hb v h).le

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
