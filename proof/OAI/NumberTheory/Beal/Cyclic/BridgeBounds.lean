module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Cyclic.Directions
public import OAI.NumberTheory.Beal.WeightedSum
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real Shape
open scoped ComplexConjugate Matrix BigOperators
variable {K : Type} [Field K] [NumberField K]

section

def size (σ : K →+* ℂ) (y : Fin 2 → K) : ℝ := Q (fun i ↦ σ (y i))

omit [NumberField K] in
lemma size_pos (σ : K →+* ℂ) {y : Fin 2 → K} (hy : y ≠ 0) : 0 < size σ y := by
  apply Q_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

omit [NumberField K] in
lemma size_smul (σ : K →+* ℂ) (a : K) (y : Fin 2 → K) : size σ (a • y) = ‖σ a‖^2 * size σ y := by
  simp only [size, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Q_smul _ _

/-- Double logarithmic height with chosen metric. -/
def ht (y : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, log (size σ y)) - 2 * wsum (fun v ↦ delta v y)

lemma ht_smul {a : K} (ha : a ≠ 0) {y : Fin 2 → K} (hy : y ≠ 0) :
    ht (a • y) = ht y := by
  have he (σ : K →+* ℂ) : log (size σ (a • y)) =
      2 * log ‖σ a‖ + log (size σ y) := by
    rw [size_smul, log_mul (by simp [ha]) (size_pos σ hy).ne', log_pow]
    norm_num
  have hd := (total_log a).neg.add (total_wsum (finite_delta y))
  rw [neg_neg] at hd
  unfold ht
  rw [(hd.congr (fun v ↦ (delta_smul v hy ha).symm)).eq]
  simp only [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  rw [mul_add, add_sub_add_left_eq_sub]

open scoped nonZeroDivisors

/-- For rational fourth powers, all the possible conjugates have the same norm. -/
structure Framed (y : Fin 2 → K) (L : ℝ) : Prop where
  ne_zero : y ≠ 0
  factor : L = 4.001
  data : ∃ w z : K, Root w ∧ y = row w z ∧
    ∀ τ : Gal(K/ℚ), (τ z)^4 = z^4

variable {ι : Type} [Fintype ι]

private def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K := fun i ↦ x i

private def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι) : Prop :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, (v j k : K) = τ (v i k)

private theorem clear_denoms {κ : Type} [Finite κ] (u : κ → K)
    {P : Prop} (use : ∀ d : ℤ, d ≠ 0 → ∀ v : κ → 𝓞 K, (∀ i, v i = d * u i) → P) : P := by
  obtain ⟨⟨b, d, hd, hb⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) u
  subst b
  choose v hv using hi
  refine use d (nonZeroDivisors.ne_zero hd) v fun i ↦ ?_
  simpa [Algebra.smul_def] using hv i

private def outer (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2) : ℂ := conj (σ (y r)) * σ (y t)

private def gram (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.of (fun r t ↦ ∑ j, outer σ (lift (v j)) r t)

private abbrev J := Bool × Bool × Bool

-- Enumerate the rotation of z first, then the sign of z, then the sign of w.
-- This order makes the cancellations in sum_rows occur in consecutive pairs.
private def rows (w z : K) (j : J) :=
  let a := bif j.1 then w*z else z
  row (bif j.2.2 then -w else w) (bif j.2.1 then -a else a)

private def base : J := (false, false, false)

private lemma closed {w z : K} (hw : Root w) (hz : ∀ τ : Gal(K/ℚ), (τ z)^4 = z^4) (τ : Gal(K/ℚ)) :
    ∃ j, ∀ k, rows w z j k = τ (row w z k) := by
  have sign (x t : K) (h : x^2 = t^2) : ∃ b : Bool, (bif b then -x else x) = t :=
    Bool.exists_bool.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp h).imp_right neg_eq_iff_eq_neg.mpr)
  have hw' : w^2 = -1 := hw
  obtain ⟨b,hb⟩ := sign w (τ w) (by rw [← map_pow, hw', map_neg, map_one])
  have h := hz τ
  rw [show 4 = 2*2 by decide, pow_mul, pow_mul, sq_eq_sq_iff_eq_or_eq_neg] at h
  obtain ⟨c,hc⟩ : ∃ c : Bool, (bif c then w*z else z)^2 = (τ z)^2 :=
    Bool.exists_bool.mpr (h.imp Eq.symm fun he ↦ by simp [mul_pow, hw', he])
  obtain ⟨d,hd⟩ := sign _ _ hc
  exact ⟨(c,d,b), fun k ↦ by simp only [rows, hb, hd]; exact (map_row τ.toRingHom _ _ _).symm⟩

omit [NumberField K] in
private lemma sum_rows (σ : K →+* ℂ) {w : K} (hw : Root w) (z : K) (r t : Fin 2) :
    ∑ j, outer σ (rows w z j) r t =
      4 * (size σ (row w z) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r t := by
  have hw' : ‖σ w‖^2 = 1 := by
    rw [← norm_pow, show σ w ^ 2 = -1 from hw.map σ, norm_neg, norm_one]

  -- Changing the sign of w negates exactly one coordinate. Thus the two
  -- outer products cancel off the diagonal and add on it.
  have signs (x : K) (i j : Fin 2) :
      outer σ (row (-w) x) i j + outer σ (row w x) i j =
      (if i = j then 2 * ((‖σ (row w x i)‖^2 : ℝ) : ℂ) else 0) := by
    have first : row (-w) x 0 = row w x 0 := rfl
    have second : row (-w) x 1 = -row w x 1 := by simp [row, add_comm]
    revert i j
    simp [Fin.forall_fin_two, outer, first, second, Complex.conj_mul', two_mul]

  -- Changing the sign of x swaps the squared coordinate norms.
  have diag (x : K) (i : Fin 2) :
      ‖σ (row w (-x) i)‖^2 + ‖σ (row w x i)‖^2 = size σ (row w x) := by
    have swap (y : K) : ‖σ (row w y 1)‖^2 = ‖σ (row w (-y) 0)‖^2 := by
      simp only [row_one, row_zero, ← mul_one_add, map_mul, norm_mul, mul_pow,
        hw', one_mul, sub_neg_eq_add]
    revert i
    rw [Fin.forall_fin_two, size, Q, swap x, swap (-x), neg_neg]
    exact ⟨add_comm _ _, rfl⟩

  -- A block of four sign choices gives the same scalar diagonal for either rotation.
  have block (x : K) :
      (∑ b : Bool × Bool,
        outer σ (row (bif b.2 then -w else w) (bif b.1 then -x else x)) r t) =
      (if r = t then 2 * (size σ (row w x) : ℂ) else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    change outer σ (row (-w) (-x)) r t + outer σ (row w (-x)) r t +
      (outer σ (row (-w) x) r t + outer σ (row w x) r t) = _
    rw [signs, signs]
    split
    · rw [← mul_add, ← Complex.ofReal_add, diag]
    · exact add_zero _

  have rot : size σ (row w (w*z)) = size σ (row w z) := by
    simp only [size, map_row, Q_row (hw.map σ), map_mul, norm_mul, mul_pow, hw', one_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  apply (congrArg₂ (· + ·) (block (w*z)) (block z)).trans
  rw [rot, Matrix.one_apply]
  split
  · rw [mul_one, ← add_mul, show (2:ℂ) + 2 = 4 by norm_num]
  · rw [mul_zero, add_zero]

/-- A single common denominator preserves the exact Gram identity. -/
private lemma frame {w : K} (hw : Root w) (z : K) (hz : ∀ τ : Gal(K/ℚ), (τ z)^4 = z^4)
    {P : Prop} (use : ∀ u : J → Fin 2 → 𝓞 K, orbit u base →
      ∀ a : K, a ≠ 0 → lift (u base) = a • row w z →
      (∀ σ : K →+* ℂ, let H := size σ (lift (u base))
                      1000 ≤ H ∧ gram σ u = ((1 + 4*H : ℝ) : ℂ) • 1) → P) : P := by
  refine clear_denoms (K := K) (fun i : J × Fin 2 ↦ rows w z i.1 i.2) fun d hd v hv ↦ ?_
  let a := 32 * (d:K)
  let u (j : J) (k : Fin 2) : 𝓞 K := 32 * v (j,k)
  have hu (j : J) (k : Fin 2) : (u j k : K) = a * rows w z j k := by
    simp [u, hv, a, mul_assoc, map_ofNat]
  have hb : lift (u base) = a • row w z := funext (hu base)
  refine use u ?_ a (by simp [a,hd]) hb fun σ ↦ ?_
  · intro τ
    obtain ⟨j,hj⟩ := closed hw hz τ
    exact ⟨j, fun k ↦ by rw [hu, hu, hj, map_mul]; simp [a, map_ofNat, rows, base]⟩
  dsimp only
  rw [hb, size_smul]
  constructor
  · simp only [a, size, map_row, Q_row (hw.map σ), map_mul, map_intCast,
      map_ofNat, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, mul_pow]
    have hd' : (1 : ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs hd
    -- The factor 32 alone more than covers the required norm threshold.
    refine (show (1000:ℝ) ≤ 32^2 * 1 * (2 * (1 + 0)) by norm_num).trans ?_
    gcongr
    · exact one_le_pow₀ hd'
    · exact sq_nonneg _
  · ext r t
    have h (j : J) : outer σ (lift (u j)) r t = (‖σ a‖:ℂ)^2 * outer σ (rows w z j) r t := by
      rw [← Complex.conj_mul']
      simp only [outer, lift, hu, map_mul]
      exact mul_mul_mul_comm _ _ _ _
    simp only [gram, Matrix.add_apply, Matrix.of_apply, h, ← Finset.mul_sum,
      sum_rows σ hw, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [add_mul, one_mul, mul_assoc (4:ℂ), mul_left_comm _ 4, mul_assoc, mul_assoc]

private def rebate (y : Fin 2 → K) (σ : K →+* ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  log ‖M.det‖ / 2 - log (size σ y)

private def charge (band : Band) (F : Flag) (c : ℝ) : ℝ := F.psi band - F.w * c

private lemma input_le (b : Input K) (hb : b.Bound) :
    wsum (fun v ↦ charge b.band (b.flag v) (b.S v)) ≤
      b.band.width * (ht (lift b.x) + (𝔼 σ, rebate (lift b.x) σ (b.Xi σ))
        + 2 * b.band.len + 4 * theta b.band) := by
  have hc := total_wsum (f := fun v ↦ charge b.band (b.flag v) (b.S v))
    (b.finite_psi.sub (b.finite_w.mul_left b.S))
  have h := hc.add ((total_wsum b.finite_δ).mul (2 * b.band.width))
  have he (v) : charge b.band (b.flag v) (b.S v) + 2 * b.band.width * b.δ v =
      (b.flag v).psi b.band + 2 * b.band.width * b.δ v - (b.flag v).w * b.S v := by
    exact sub_add_eq_add_sub _ _ _
  have he' := (h.congr he).eq
  rw [wsum] at he'
  rw [Input.Bound, he'] at hb
  unfold rebate ht
  rw [Finset.expect_sub_distrib]
  change _ + 2 * b.band.width * wsum (fun v ↦ delta v (lift b.x)) ≤ _ at hb
  rw [add_comm (_ - _) (_ - _), sub_add_sub_cancel, sub_add_eq_add_sub,
    sub_add_eq_add_sub, mul_sub, ← mul_assoc, mul_comm _ 2]
  exact le_sub_iff_add_le.mpr hb

private lemma padded_le [IsGalois ℚ K] (hsi : SpectralInequality)
    (band : Band) (narrow : band.hi ≤ 2 * band.lo) (F : FinPlace K → Flag)
    (u : ι → Fin 2 → 𝓞 K) (i : ι)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null) (hor : orbit u i)
    (hu : lift (u i) ≠ 0) (hfits : ∀ v, (F v).Fits v (lift (u i))) :
    wsum (fun v ↦ charge band (F v) (𝔼 σ, (F v).fee (gram σ u))) ≤
      band.width * (ht (lift (u i)) + (𝔼 σ, rebate (lift (u i)) σ (gram σ u))
        + 2 * band.len + 4 * theta band) := by
  choose j hj using hor
  let e := Fintype.equivFin ι
  let L := Matrix.of (Sum.elim (u ∘ ⇑e.symm) (fun _ : Fin 2 ↦ 0))
  let b : Input K := {
    band
    narrow
    x := u i
    x_ne_zero := fun h ↦ hu (by rw [h]; rfl)
    flag := F
    fits := hfits
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L
    slot := fun τ ↦ .inl (e (j τ))
    slot_eq := fun τ k ↦ by simpa [L] using hj τ k
    Ldummy := fun _ _ ↦ rfl
  }
  have hXi (σ) : b.Xi σ = gram σ u := by
    unfold Input.Xi gram
    dsimp only
    congr 1
    ext r t
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [b, L, outer, lift] using e.symm.sum_comp (fun i ↦ outer σ (lift (u i)) r t)
  simpa only [Input.S, hXi] using input_le b (hsi b)

/-- Stable frame bound. -/
theorem stable_le [IsGalois ℚ K] (hsi : SpectralInequality)
    (band : Band) (narrow : band.hi ≤ 2 * band.lo) (F : FinPlace K → Flag)
    {y : Fin 2 → K} {L : ℝ} (hy : Framed y L)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null) (hfits : ∀ v, (F v).Fits v y) :
    wsum (fun v ↦ (F v).psi band - (F v).w * penalty (F v)) ≤
      band.width * (ht y + log L + 2 * band.len + 4 * theta band) := by

  obtain ⟨hne,rfl,w,z,hw,rfl,hz⟩ := hy
  refine frame hw z hz fun u ho a ha hu hg ↦ ?_
  have hn : lift (u base) ≠ 0 := by rw [hu]; exact smul_ne_zero ha hne
  have h := padded_le hsi band narrow F u base hstable hf ho hn (by
    rw [hu]; exact fun v ↦ (hfits v).smul ha)
  have fee (v : FinPlace K) (σ : K →+* ℂ) : (F v).fee (gram σ u) = penalty (F v) := by
    have hp := size_pos σ hn
    rw [(hg σ).2, scalar_fee _ (by positivity)]
  simp only [fee, Finset.expect_const Finset.univ_nonempty, hu, ht_smul ha hne] at h
  apply h.trans
  have hb := band.width_pos
  have hreb : (𝔼 σ, rebate (a • row w z) σ (gram σ u)) ≤ log 4.001 := by
    refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
    let H := size σ (lift (u base))
    have hH : 1000 ≤ H := (hg σ).1
    have hp : 0 < H := size_pos σ hn
    have hp' : 0 < 1 + 4*H := by positivity
    rw [rebate, ← hu, (hg σ).2, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow,
      log_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp', Fintype.card_fin]
    change (↑(2:ℕ) : ℝ) * log (1+4*H) / 2 - log H ≤ _
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0), ← log_div hp'.ne' hp.ne']
    exact log_le_log (by positivity) ((div_le_iff₀ hp).mpr (by linarith_grobner))
  gcongr

end

section

private lemma log_lower : 3.65 ≤ 2 * log (2 * π) := by
  have cmp := log_le_sub_one_of_pos (show (0:ℝ) < 2^5 / (2*π)^2 by positivity)
  have bound : (2:ℝ)^5 / (2*π)^2 ≤ 0.812 := by
    rw [div_le_iff₀ (by positivity)]
    refine (show (2:ℝ)^5 ≤ 0.812 * (2 * 3.14)^2 by norm_num).trans ?_
    gcongr
    exact pi_gt_d2.le
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at cmp
  have hl : (3.65 - 1 + 0.812) / 5 ≤ log 2 :=
    le_trans (by norm_num) log_two_gt_d9.le
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at cmp
  linear_combination (norm := grind only) cmp + bound + 5 * hl

private lemma budget_lower {q : ℝ} (hq : 1 < q) :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith_grobner only [log_lower, one_half_lt_eulerMascheroniConstant]

private lemma width_eq {q : ℝ} (hq : 1 < q) : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

private def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

variable {y : Fin 2 → K}

private lemma total_depth (A : Flag) (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht y / 2 + penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size σ y) / 2 + penalty A := by
    have hw : ‖σ (A.cross y)‖^2 ≤ Q (fun k ↦ A.α k) * size σ y := by
      rw [A.map_cross]
      exact wedge_le (fun i ↦ A.α i) (fun i ↦ σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (Q_pos A.α_ne_zero).ne' (size_pos σ hy).ne'] at hl
    rw [Nat.cast_ofNat] at hl
    rw [penalty_eq, ← add_div, le_div_iff₀ zero_lt_two, mul_comm, add_comm]
    exact hl
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ ↦ h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  rw [ht, neg_neg, sub_div, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    sub_add_eq_add_sub]
  exact sub_le_sub_right he _

private lemma depth_ge (A B : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    (v : FinPlace K) (hf : B.Fits v y) : B.c ≤ depth A y v := by
  let a : Fin 2 → K := fun i ↦ A.α i
  have hz' : z = A.pivot z • a := funext fun i ↦ by
    simpa only [ha, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, a] using A.coords z i
  have hp : A.pivot z ≠ 0 := fun he ↦ hz (by rw [hz', he, zero_smul])
  rw [hz', B.cross_smul] at hb
  have hu (i) : (A.α i : K) = B.pivot a * B.α i := by
    simpa only [show B.cross a = 0 from (mul_eq_zero.mp hb).resolve_left hp,
      zero_mul, add_zero] using B.coords a i
  have he : A.cross y = B.pivot a * B.cross y := by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross]
  have hx : v.abv (A.cross y) ≤ v.abv (B.cross y) := by
    have hc (i) : v.abv (a i) ≤ 1 :=
      (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)
    rw [he, map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _) ((B.abv_pivot_le ..).trans (max_le (hc _) (hc _)))
  have hl := log_le_log (v.abv.pos hA) (hx.trans hf.abv_cross)
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  rw [depth, hf.delta_eq, neg_sub_neg, le_sub_comm]
  rwa [neg_add_eq_sub] at hl

structure Admissible (q : ℝ) (hq : 1 < q)
    (y : Fin 2 → K) (F : FinPlace K → Flag) (g : FinPlace K → ℝ) : Prop where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (penalty (F v)) q hq (g v)
  finite : ∀ᶠ v in cofinite, (F v).Null

namespace Admissible

variable {q : ℝ} {hq : 1 < q} {F : FinPlace K → Flag} {g : FinPlace K → ℝ}

private lemma exp_factor {H σ : ℝ} (hH : 8 ≤ H) (hσ : 0 ≤ σ) :
    exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
  have hH' : 4 ≤ H := le_trans (by norm_num) hH
  have hH'' : 0 ≤ H := le_trans (by norm_num) hH
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linear_combination (norm := grind only) (σ / 4) * hH' + (H / 2) * add_one_le_exp (σ / 2)

open scoped Classical

private lemma line_le (h : Admissible q hq y F g) (hy : y ≠ 0) {H : ℝ} (hH : 8 ≤ H) (hh : ht y ≤ H)
    (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ l ≤ sqrt q * (H / 2), Weighted.Total
      (fun v ↦ if (F v).cross z = 0 then (F v).w else 0) l := by
  let f v := if (F v).cross z = 0 then (F v).w else 0
  have ht : Weighted.Total f (wsum f) := total_wsum' (by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1])
  refine ⟨_, ?_, ht⟩
  let S : Set (FinPlace K) := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
  have ho (v) (hv : v ∉ S) : f v ≤ 0 := by
    unfold f
    split
    · exact le_of_not_gt fun h ↦ hv ⟨by assumption, h⟩
    · exact le_rfl
  by_cases hem : ¬S.Nonempty
  · have hH' : 0 ≤ H := le_trans (by norm_num) hH
    exact (ht.le total_zero (fun v ↦ ho v (fun hv ↦ hem ⟨v, hv⟩))).trans (by positivity)
  have hf : S.Finite := (eventually_cofinite.mp h.finite).subset (fun v hv hn ↦ hv.2.ne' hn.1)
  obtain ⟨w, ⟨hw, hp⟩, hw'⟩ := Set.exists_min_image S (fun v ↦ penalty (F v)) hf (not_not.mp hem)
  obtain ⟨D, hD, hle⟩ := total_depth (F w) (h.cross w hp) hy
  refine (ht.le (hD.mul (sqrt q * exp (-penalty (F w) / 2))) ?_).trans ?_
  · intro v
    have hd : 0 ≤ depth (F w) y v := sub_nonneg.mpr (neg_le_neg
      (log_le_log (v.abv.pos (h.cross w hp)) ((F w).abv_cross_le ..)))
    by_cases hv : v ∈ S
    · simp only [f, ite_eq_left hv.1]
      refine (h.credible v).bound_w.trans ?_
      have := (F v).c_nonneg
      gcongr
      · exact hw' v hv
      · exact depth_ge _ _ (h.cross w hp) hz hw hv.1 v (h.fits v)
    exact (ho v hv).trans (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply le_trans _ (exp_factor hH ((h.credible w).nonneg hp))
    exact mul_le_mul_of_nonneg_left (hle.trans (by gcongr)) (exp_pos _).le

private lemma stable_of_large (h : Admissible q hq y F g) (hy : y ≠ 0)
    {H W : ℝ} (hH : 8 ≤ H) (hh : ht y ≤ H) (hw : Weighted.Total (fun v ↦ (F v).w) W)
    (hl : sqrt q * H + 2 * (q - 1) < W) : Stable (freq q hq) F := by
  refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz ↦ ?_⟩
  · rw [width_eq, ← mul_div_assoc, ← sub_div, gt_iff_lt,
      lt_div_iff₀ (show (0:ℝ) < 2 by norm_num), lt_sub_iff_add_lt,
      mul_comm (q - 1), add_comm]
    exact hl
  obtain ⟨l, hle, ht⟩ := h.line_le hy hH hh z hz
  apply (sub_le_sub_left hle (W / 2)).trans
  apply le_of_eq
  rw [← ((hw.div 2).sub ht).eq]
  apply finsum_congr
  intro v
  dsimp only
  split
  · rw [neg_div, half_sub]
  · rw [sub_zero]

private lemma small_bound {q H W : ℝ} (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) : 2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r : ℝ, r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr (by simpa using hq),
      (sq_sqrt (zero_le_one.trans hq.le)).symm⟩
  have hr0 : 0 < r := zero_lt_one.trans hr'
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  have : 0 < r - 1 := sub_pos.mpr hr'
  linear_combination (norm := grind only)
    2 * (r - 1) * hW + (r - 1)^2 * r * hH + 4 * (r - 1)^2 * hr'.le

/-- Global bound for admissible frame data with no stability hypothesis. -/
theorem bound [IsGalois ℚ K]
    (h : Admissible q hq y F g) (hsi : SpectralInequality) (htop : q ≤ 2)
    {H L G : ℝ} (hy : Framed y L) (hH : 8 ≤ H) (hh : ht y ≤ H) (hg : Weighted.Total g G) :
    G ≤ H + max 0 (log L + budget q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  let W := wsum (fun v ↦ (F v).w)
  have hw : Weighted.Total (fun v ↦ (F v).w) W := total_wsum' (h.finite.mono fun v hv ↦ hv.1)
  rcases le_or_gt W (sqrt q * H + 2 * (q - 1)) with hW | hW
  · apply le_trans _ (le_add_of_nonneg_right (le_max_left ..))
    exact le_of_mul_le_mul_left
      (((hg.mul _).le (hw.mul _) (fun v ↦ (h.credible v).bound_g)).trans
        (small_bound hq hH hW)) hq'
  have hn : (freq q hq).hi ≤ 2 * (freq q hq).lo := by
    change 1 ≤ 2 * q⁻¹
    rw [← div_eq_mul_inv, one_le_div (zero_lt_one.trans hq)]
    exact htop
  have hu := stable_le hsi (freq q hq) hn F hy
    (h.stable_of_large hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine (((hg.mul _).le (total_wsum' ?_) (fun v ↦ (h.credible v).gain)).trans hu).trans ?_
  · filter_upwards [h.finite] with v hv
    simp [hv.1, hv.psi_eq_zero]
  · apply mul_le_mul_of_nonneg_left _ hq'.le
    rw [add_assoc (ht y + log L), add_assoc]
    exact add_le_add hh ((add_le_add le_rfl (budget_lower hq)).trans (le_max_right ..))

end Admissible

end

private def lp (v : FinPlace K) := log v.resPrime.val

private lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

private lemma total_primes (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p ↦ log p.val))

variable {w z : K} {X Y : ℤ} {A q : ℝ}

private def corr (w z : K) (v : FinPlace K) : ℝ := Shape.corr (v.embedding w) (v.embedding z)

/-- For the primitive pair X,Y, the height correction at every finite place
is determined by the single denominator Y. -/
private lemma finite_eq (hy : Y ≠ 0) (hz : z^4 * Y = (X:K))
    (v : FinPlace K) (hp : max ‖v.embedding X‖ ‖v.embedding Y‖ = 1) :
    2 * delta v (row w z) - log (v.abv Y) / 2 = 2 * corr w z v := by
  rw [v.norm_embedding, v.norm_embedding, ← hz, map_mul, map_pow] at hp
  have he : (max 1 (v.abv z))^4 * v.abv Y = 1 := by
    have mono : MonotoneOn (fun x : ℝ ↦ x^4) (Set.Ici 0) :=
      fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h _
    rw [mono.map_max zero_le_one (v.abv.nonneg _), one_pow, max_comm,
      max_mul_of_nonneg _ _ (v.abv.nonneg _), one_mul]
    exact hp
  have hl := congrArg log he
  rw [log_mul (by positivity) (v.abv.pos (by exact_mod_cast hy)).ne', log_pow,
    log_one, Nat.cast_ofNat] at hl
  rw [corr, Shape.corr, ← map_row, ← map_row]
  simp only [v.norm_embedding, Spectral.delta]
  rw [eq_neg_of_add_eq_zero_right hl, neg_div, sub_neg_eq_add,
    show (4:ℝ) = 2 * 2 by norm_num, mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    ← mul_add, add_comm, sub_eq_add_neg]

private lemma total_correction (hw : Root w) (hy : Y ≠ 0) (hz : z^4 * Y = (X:K))
    (hp : ∀ v : FinPlace K, max ‖v.embedding X‖ ‖v.embedding Y‖ = 1)
    (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A)
    {P : Prop} (use : ∀ C, Weighted.Total (fun v ↦ 2 * corr w z v) C →
      ht (row w z) ≤ A + log 2 - C → P) : P := by
  have hd := (total_wsum (finite_delta (row w z))).mul 2
  refine use _ ((hd.sub ((total_log (Y:K)).div 2)).congr (fun v ↦ finite_eq hy hz v (hp v))) ?_
  have he (σ : K →+* ℂ) : log (size σ (row w z)) + log ‖σ Y‖ / 2 ≤ log 2 + A := by
    have h : ‖(X:ℂ)‖ = ‖σ z‖^4 * ‖(Y:ℂ)‖ := by simpa using congrArg (fun x ↦ ‖σ x‖) hz.symm
    refine le_trans ?_ (add_le_add le_rfl hA)
    have hp' : 0 < ‖(Y:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hy)
    simp only [size, map_row]
    rw [h, sqrt_mul (by positivity), show 4 = 2*2 by decide, pow_mul, sqrt_sq (by positivity),
      ← add_one_mul, Q_row (hw.map σ),
      map_intCast, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_sqrt hp'.le, add_comm (‖σ z‖^2), add_assoc]
  have h := Finset.expect_le Finset.univ_nonempty (fun σ _ ↦ he σ)
  rw [Finset.expect_add_distrib, ← Finset.expect_div] at h
  rw [ht, neg_div, sub_neg_eq_add, ← sub_sub, sub_right_comm (A + _),
    sub_le_sub_iff_right, le_sub_iff_add_le, add_comm A]
  exact h

private lemma eventually_norm (x : K) (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp (Place.eventually_one hx)

/-- Assemble local witnesses into flags. Away from finitely many places
both local tests are trivial, so the gains have finite support. -/
private lemma assemble (hq : 1 < q) {d : FinPlace K → ℝ}
    (h₁ : z^2 ≠ 1 ∧ z^2 ≠ -1)
    (hh : ∀ v : FinPlace K, Witness hq (v.embedding w) (v.embedding z) (d v))
    {P : Prop} (use : ∀ F, Admissible q hq (row w z) F (fun v ↦ d v * lp v - 2 * corr w z v) →
      (∀ᶠ v in cofinite, d v = 0) → P) : P := by
  -- Choose a flag at each place, retaining the four conclusions of the local bridge.
  let F v := (hh v).2.choose
  have flags (v) := (hh v).2.choose_spec
  have hf : ∀ᶠ v in cofinite, d v = 0 ∧ (F v).Null := by
    have ht : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
    filter_upwards [ht, eventually_norm (z^2 - 1) (sub_ne_zero.mpr h₁.1),
      eventually_norm (z^2 + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using h₁.2)] with v hv ha hb
    exact (flags v).2.2.2 hv (by simpa using ha) (by simpa using hb)
  refine use F ?_ (hf.mono fun _ h ↦ h.1)
  refine ⟨?_, ?_, fun v ↦ (flags v).2.1, hf.mono fun _ h ↦ h.2⟩
  · intro v
    rw [Flag.fits_iff]
    simpa only [map_row v.embedding, F] using (flags v).1
  · intro v hv h
    apply (flags v).2.2.1 hv
    simpa only [Flag.map_cross, map_row v.embedding, map_zero] using congrArg v.embedding h

private lemma single_bound [IsGalois ℚ K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : X ≠ Y) (hw : Root w) (hz : z^4 * Y = (X:K))
    (hp : ∀ v : FinPlace K, max ‖v.embedding X‖ ‖v.embedding Y‖ = 1)
    (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A) (hbig : 9 ≤ A) {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, Local v.resPrime q (v.embedding (z^2)) (d v))
    {P : Prop} (use : ∀ D, Weighted.Total (fun v ↦ d v * lp v) D →
      D ≤ A + log 2 + max 0 (log 4.001 + budget q) → P) : P := by
  have hz4 : (z^2)^2 = (X:K) / Y := by
    rw [← pow_mul]; exact (eq_div_iff (by exact_mod_cast hy)).mpr hz
  have h₁ : z^2 ≠ 1 ∧ z^2 ≠ -1 := by
    have h : (X:K) / Y ≠ 1 :=
      mt (div_eq_one_iff_eq (by exact_mod_cast hy)).mp (by exact_mod_cast hne)
    constructor <;> intro e <;> apply h <;> simp [← hz4, e]
  have hh (v : FinPlace K) :=
    hlb v.resPrime q hq (v.embedding w) (v.embedding z) (v.embedding (z^2)) (d v)
      (hw.map _) (by rw [map_pow])
      (by simpa using v.embedding.injective.ne h₁.1)
      (by simpa using v.embedding.injective.ne h₁.2) (hd v)
  refine assemble hq h₁ hh fun F hF he' ↦ ?_
  have hfr : Framed (row w z) 4.001 := by
    refine ⟨?_, rfl, w, z, hw, rfl, ?_⟩
    · exact Function.ne_iff.mpr ⟨0, sub_ne_zero.mpr fun h ↦ h₁.1 (by rw [← h, one_pow])⟩
    · rw [← pow_mul] at hz4
      intro τ
      rw [← map_pow, show z^4 = (X:K) / Y from hz4, map_div₀, map_intCast, map_intCast]
  refine total_correction hw hy hz hp hA fun C hC hht ↦ ?_
  have hcle := hC.le ((total_primes K HasPrimeSum.two.fin).mul 2) fun v ↦
    mul_le_mul_of_nonneg_left (hh v).1 (by norm_num)
  rw [HasPrimeSum.two.eq] at hcle
  -- At most twice log 2 is deducted, leaving at least 9 - log 2.
  have hH : 8 ≤ A + log 2 - C := by
    have hlog : log 2 ≤ 1 := log_two_lt_d9.le.trans (by norm_num)
    refine le_trans ?_ (sub_le_sub (add_le_add_left hbig _) hcle)
    rw [two_mul, ← sub_sub, add_sub_cancel_right]
    exact (show (8:ℝ) ≤ 9 - 1 by norm_num).trans (sub_le_sub_left hlog _)
  have hG := total_wsum' (f := fun v ↦ d v * lp v) (he'.mono fun v h ↦ by rw [h,zero_mul])
  refine use _ hG ?_
  have hbound := hF.bound hsi htop hfr hH hht (hG.sub hC)
  rw [sub_add_eq_add_sub] at hbound
  exact (sub_le_sub_iff_right C).mp hbound

/-- A single fourth root and its rotation supply the two local tests. -/
theorem field_bound [IsGalois ℚ K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : X ≠ Y) (hw : Root w) (hz : z^4 * Y = (X:K))
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A)
    (hl : ∀ (p : Nat.Primes), max ‖(X : PadicAlgCl p.val)‖ ‖(Y : PadicAlgCl p.val)‖ = 1 ∧
      ∀ r : PadicAlgCl p.val, r^2 = X / Y →
        ∃ a b, Local p q r a ∧ Local p q (-r) b ∧ 2 * g p ≤ a + b)
    (hbig : 9 ≤ A) : primeSum g ≤ A + log 2 + max 0 (log 4.001 + budget q) := by
  have hp (v : FinPlace K) : max ‖v.embedding X‖ ‖v.embedding Y‖ = 1 := by
    rw [map_intCast, map_intCast]; exact (hl v.resPrime).1
  have hr (v : FinPlace K) : (v.embedding (z^2))^2 = (X : PadicAlgCl v.resPrime.val) / Y := by
    rw [← map_pow, ← pow_mul, show z^(2*2) = (X:K) / Y from
      (eq_div_iff (by exact_mod_cast hy)).mpr hz, map_div₀, map_intCast, map_intCast]
  -- Use a single pair of witnesses from the local test at every place.
  let pair (v : FinPlace K) := (hl v.resPrime).2 _ (hr v)
  let a v := (pair v).choose
  let b v := (pair v).choose_spec.choose
  have tests (v) := (pair v).choose_spec.choose_spec
  have hw' : w^2 = -1 := hw
  have hz' : (w*z)^4 * Y = (X:K) := by
    rw [mul_pow, show w^4 = 1 by rw [show 4 = 2*2 by decide, pow_mul, hw']; norm_num, one_mul, hz]
  refine single_bound hsi hlb hq htop hy hne hw hz hp hA hbig (d := a)
    (fun v ↦ (tests v).1) fun _ h₁ ha ↦ ?_
  refine single_bound hsi hlb hq htop hy hne hw hz' hp hA hbig
    (d := b) (fun v ↦ by rw [mul_pow, hw', neg_one_mul, map_neg]; exact (tests v).2.1)
    fun _ h₂ hb ↦ ?_
  have ht := ((total_primes K hg).mul 2).le (h₁.add h₂)
    (fun v ↦ by
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tests v).2.2 (lp_pos v).le)
  apply le_of_mul_le_mul_left _ (zero_lt_two : (0 : ℝ) < 2)
  rw [two_mul (A + _ + _)]
  exact ht.trans (add_le_add ha hb)

end OAI.NumberTheory.Beal.Cyclic.Bridge
