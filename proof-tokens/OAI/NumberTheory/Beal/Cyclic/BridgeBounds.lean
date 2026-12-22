-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cyclic.Directions
import OAI.NumberTheory.Beal.WeightedSum
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge
open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real Shape
open scoped ComplexConjugate Matrix BigOperators
variable {K : Type} [Field K] [NumberField K]
section
def size (σ : K →+* ℂ) (y : Fin 2 → K)  := Q fun i ↦ σ <| y i

omit [NumberField K] in
lemma size_pos σ {y : Fin 2 → K} (hy : y ≠ 0) : 0 < size σ y := by
  apply Q_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

omit [NumberField K] in
lemma size_smul σ a (y : Fin 2 → K) : size σ (a • y) = ‖σ a‖^2 * size σ y := by
  simp  [size, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Q_smul ..

/-- Double logarithmic height with chosen metric. -/
def ht (y : Fin 2 → K)  :=
  𝔼 σ , log (size σ y) - 2 * wsum fun v ↦ delta v y
lemma ht_smul {a : K} (ha : a ≠ 0) {y : Fin 2 → K} (hy : y ≠ 0) :
    ht (a • y) = ht y := by
  have he σ : log (size σ <| a • y) =
      2 * log ‖σ a‖ + log (size σ y)
  rw [size_smul, log_mul (by simp [ha]) (size_pos σ hy).ne']
  norm_num
  unfold ht
  rw [(((total_log a).neg.add <| total_wsum <| finite_delta y).congr fun v ↦ (delta_smul v hy
    ha).symm).eq]
  simp only [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring

open scoped nonZeroDivisors
/-- For rational fourth powers, all the possible conjugates have the same norm. -/
structure Framed (y : Fin 2 → K) (L : ℝ)  where
  ne_zero : y ≠ 0
  factor : L = 4.001
  data : ∃ w z , Root w ∧ y = row w z ∧
    ∀ τ : Gal(K/ℚ), τ z^4 = z^4

variable {ι : Type} [Fintype ι]
def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K := fun i ↦ x i
def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι)  :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, v j k = τ (v i k)
theorem clear_denoms {κ : Type} [Finite κ] (u : κ → K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : κ → 𝓞 K, ∀ i, v i = d * u i := by
  obtain ⟨⟨b, d, hd, hb⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) u
  subst b
  choose v hv using hi
  use d, nonZeroDivisors.ne_zero hd, v
  intro i
  simpa [Algebra.smul_def] using hv i

def outer (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2)  := conj (σ <| y r) * σ (y t)
def gram (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K)  :=
  1 + Matrix.of fun r t ↦ ∑ j, outer σ (lift <| v j) r t
abbrev J := Bool × Bool × Bool
def rows (w z : K) (j : J) :=
  let a := bif j.2.2 then w*z else z
  row (bif j.1 then -w else w) <| bif j.2.1 then -a else a

def base : J := (false, false, false)
lemma closed {w z } (hw : Root w) (hz : ∀ τ : Gal(K/ℚ), τ z^4 = z^4) (τ : Gal(K/ℚ)) :
    ∃ j, ∀ k, rows w z j k = τ (row w z k) := by
  have sign (x t : K) (h : x^2 = t^2) : ∃ b , (bif b then -x else x) = t :=
    Bool.exists_bool.mpr <| (sq_eq_sq_iff_eq_or_eq_neg.mp h).imp_right neg_eq_iff_eq_neg.mpr
  have hw' : w^2 = -1 := hw
  obtain ⟨b,hb⟩ := sign w (τ w) <| by rw [← map_pow, hw', map_neg, map_one]
  have h := hz τ
  rw [show 4 = 2*2 by decide, pow_mul, pow_mul, sq_eq_sq_iff_eq_or_eq_neg] at h
  obtain ⟨c,hc⟩ : ∃ c , (bif c then w*z else z)^2 = τ z^2 :=
    Bool.exists_bool.mpr <| h.imp Eq.symm fun he ↦ by simp [mul_pow, hw', he]
  obtain ⟨d,hd⟩ := sign _ _ hc
  use (b,d,c)
  intro 
  simp only [rows, hb, hd]; exact (map_row τ.toRingHom ..).symm

omit [NumberField K] in
lemma sum_rows σ {w } (hw : Root w) (z : K) r t :
    ∑ j, outer σ (rows w z j) r t =
      4 * size σ (row w z) * (1 : Matrix ..) r t := by
  have he : σ w ^ 2 = -1 := hw.map σ
  simp only [size, map_row, Q_row <| hw.map σ, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    ← Complex.conj_mul', Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases r <;> fin_cases t <;>
    simp [outer, rows, row, (hw.map σ).conj] <;> ring_nf <;>
    simp [he, show σ w ^ 4 = 1 by linear_combination (σ w ^ 2 - 1) * he] <;> ring

/-- A single common denominator preserves the exact Gram identity. -/
lemma frame {w } (hw : Root w) z (hz : ∀ τ : Gal(K/ℚ), τ z^4 = z^4) :
    ∃ u , orbit u base ∧
      (∃ a : K, a ≠ 0 ∧ lift (u base) = a • row w z) ∧
      ∀ σ : K →+* ℂ, let H := size σ <| lift <| u base
                     1000 ≤ H ∧ gram σ u = ((1 + 4*H : ) : ℂ) • 1 := by
  obtain ⟨d,hd,v,hv⟩ := clear_denoms  fun i : J × Fin 2 ↦ rows w z i.1 i.2
  let a := 32 * (d:K)
  let u j k  := 32 * v (j,k)
  have hu j k : u j k = a * rows w z j k
  simp [u, hv, a, mul_assoc, map_ofNat]
  have hb : lift _ = a • row w z := funext <| hu base
  refine ⟨u, ?_, ⟨a, by simp [a,hd], hb⟩, fun σ ↦ ?_⟩
  intro τ
  obtain ⟨j,hj⟩ := closed hw hz τ
  use j
  intro 
  rw [hu, hu, hj]; simp [a, map_ofNat, rows, base]
  rw [hb, size_smul]
  constructor
  simp only [a, size, map_row, Q_row <| hw.map σ, map_mul, map_intCast,
    map_ofNat, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, mul_pow]
  have hd' : 1 ≤ |(d:ℝ)|
  exact_mod_cast Int.one_le_abs hd
  nlinarith 
  ext r t
  have h j : outer σ (lift <| u j) r t = ‖σ a‖^2 * outer σ (rows w z j) r t
  rw [← Complex.conj_mul']
  simp  [outer, lift, hu, map_mul]
  ring
  simp  [gram, Matrix.add_apply, Matrix.of_apply, h, ← Finset.mul_sum,
    sum_rows σ hw, Matrix.smul_apply, smul_eq_mul]
  ring

def rebate (y : Fin 2 → K) (σ : K →+* ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)  :=
  log ‖M.det‖ / 2 - log (size σ y)
def charge (band : Band) (F : Flag) (c : ℝ)  := F.psi band - F.w * c
lemma input_le (b : Input K) (hb : b.Bound) :
    wsum (fun v ↦ charge b.band (b.flag v) <| b.S v) ≤
      b.band.width * (ht (lift b.x) + 𝔼 σ, rebate (lift b.x) σ (b.Xi σ)
        + 2 * b.band.len + 4 * theta b.band) := by
  have he v : charge b.band (b.flag v) (b.S v) + 2 * b.band.width * b.δ v =
      (b.flag v).psi b.band + 2 * b.band.width * b.δ v - (b.flag v).w * b.S v
  unfold charge; ring
  have he' := (((total_wsum (f := fun v ↦ charge ..)
    <| b.finite_psi.sub <| b.finite_w.mul_left b.S).add <| (total_wsum b.finite_δ).mul _).congr
      he).eq
  rw [wsum] at he'
  rw [Input.Bound, he'] at hb
  unfold rebate ht
  rw [Finset.expect_sub_distrib]
  change _ + 2 * b.band.width * wsum (fun v ↦ delta v <| lift b.x) ≤ _ at hb
  grind [Input.j]

lemma padded_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    band (narrow : band.hi ≤ 2 * band.lo) F
    (u : ι → Fin 2 → 𝓞 K) i
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null) (hor : orbit u i)
    (hu : lift (u i) ≠ 0) (hfits : ∀ v, (F v).Fits v <| lift <| u i) :
    wsum (fun v ↦ charge band (F v) <| 𝔼 σ, (F v).fee (gram σ u)) ≤
      band.width * (ht (lift <| u i) + 𝔼 σ, rebate (lift <| u i) σ (gram σ u)
        + 2 * band.len + 4 * theta band) := by
  choose j hj using hor
  let e := Fintype.equivFin ι
  let L := Matrix.of <| Sum.elim (u ∘ ⇑e.symm) fun _ : Fin 2 ↦ 0
  let b : Input K := {
    band
    narrow
    x := u i
    x_ne_zero := fun h ↦ hu <| by rw [h]; rfl
    flag := F
    fits := hfits
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L
    slot := fun τ ↦ .inl <| e _
    slot_eq := fun τ k ↦ by simpa [L] using hj ..
    Ldummy := fun _ _ ↦ rfl
  }
  have hXi σ : b.Xi σ = gram σ u
  unfold Input.Xi 
  dsimp 
  congr 
  ext r t
  rw [Matrix.mul_apply]
  simpa [b, L, outer, lift] using e.symm.sum_comp fun i ↦ outer σ (lift _) ..
  simpa  [Input.S, hXi] using input_le b <| hsi b

/-- Stable frame bound. -/
theorem stable_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    band (narrow : band.hi ≤ 2 * band.lo) F
    {y : Fin 2 → K} {L } (hy : Framed y L)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null) (hfits : ∀ v, (F v).Fits v y) :
    wsum (fun v ↦ (F v).psi band - (F v).w * penalty (F v)) ≤
      band.width * (ht y + log L + 2 * band.len + 4 * theta band) := by

  obtain ⟨hne,rfl,w,z,hw,rfl,hz⟩ := hy
  obtain ⟨u,ho,⟨a,ha,hu⟩,hg⟩ := frame hw z hz
  have h := padded_le hsi band narrow F u base hstable hf ho (hu ▸ smul_ne_zero ha hne) <| hu ▸ fun
    v ↦ (hfits v).smul ha
  have fee v σ : (F v).fee (gram σ u) = penalty (F v)
  rw [(hg σ).2, scalar_fee _ <| by linarith  [(hg σ).1]]
  simp  [fee, Finset.expect_const Finset.univ_nonempty, hu, ht_smul ha hne] at h
  apply h.trans
  have hb := band.width_pos
  have hreb : 𝔼 σ, rebate (a • row w z) σ (gram σ u) ≤ log 4.001
  apply Finset.expect_le Finset.univ_nonempty
  intro σ _
  let H := size σ <| lift <| u base
  have hH  := (hg σ).1
  have hp : 0 < H
  linarith
  have hp' : 0 < 1 + 4*H
  positivity
  rw [rebate, ← hu, (hg σ).2, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow,
    log_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp']
  change ↑(2:) * log _ / 2 - log H ≤ _
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ <| by norm_num, ← log_div hp'.ne' hp.ne']
  apply log_le_log _ <| (div_le_iff₀ hp).mpr <| by linarith
  positivity
  gcongr
end

section
lemma log_lower : 3.65 ≤ 2 * log (2 * π) := by
  have cmp := log_le_sub_one_of_pos <| show 0 < 2^5 / (2*π)^2 by positivity
  rw [log_div (by positivity) <| by positivity, log_pow, log_pow] at cmp
  linarith  [cmp, (by
    rw [div_le_iff₀ <| by positivity]
    nlinarith [pi_gt_d2] : 2^5 / (2*π)^2 ≤ 0.812), log_two_gt_d9]

lemma budget_lower {q } hq :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) <| by positivity, log_exp]
  linarith  [log_lower, one_half_lt_eulerMascheroniConstant]

lemma width_eq {q } hq : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K)  :=
  -log (v.abv <| A.cross y) - delta v y

variable {y : Fin 2 → K}
lemma total_depth A (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht y / 2 + penalty A := by
  refine ⟨_, (total_log _).neg.sub <| total_wsum <| finite_delta y, ?_⟩
  have h σ : log ‖σ <| A.cross y‖ ≤ log (size σ y) / 2 + penalty A
  have hl := log_le_log (pow_pos (norm_pos_iff.mpr <| (map_ne_zero σ).mpr hA) 2) (by
    rw [A.map_cross]
    exact wedge_le (fun i ↦ A.α i) fun i ↦ σ _ : ‖σ _‖^2 ≤ Q _ * size ..)
  rw [log_pow, log_mul (Q_pos A.α_ne_zero).ne' (size_pos σ hy).ne'] at hl
  grind [penalty_eq, Nat.cast_ofNat]
  have he := Finset.expect_le_expect (s := Finset.univ) fun σ _ ↦ h σ
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith  

lemma depth_ge (A B : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    v (hf : B.Fits v y) : B.c ≤ depth A y v := by
  let a : Fin 2 → K := fun i ↦ A.α i
  have hz' : z = A.pivot z • a := funext fun i ↦ by
    simpa  [ha] using A.coords z i
  rw [hz', B.cross_smul] at hb
  have hu i : A.α i = B.pivot a * B.α i
  simpa  [(mul_eq_zero.mp hb).resolve_left fun he ↦ by
    apply hz
    rw [hz', he, zero_smul]] using B.coords a i
  have hl := log_le_log (v.abv.pos hA) <| (by
    have hc i : v.abv (a i) ≤ 1 :=
      v.isNonarchimedean.apply_intCast_le_one (map_zero_le ..) (map_one v.abv) v.abv.map_neg
    rw [(by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross] : A.cross y = B.pivot a *
      B.cross y), map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _) <| (B.abv_pivot_le ..).trans <| max_le (hc _) <| hc
      _ : v.abv _ ≤ v.abv _).trans hf.abv_cross
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  grind [depth, hf.delta_eq]

structure Admissible (q : ℝ) hq
    y (F : FinPlace K → Flag) (g : FinPlace K → ℝ)  where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (penalty <| F v) q hq <| g v
  finite : ∀ᶠ v in cofinite, (F v).Null

namespace Admissible
variable {q : ℝ} {hq : 1 < q} {F : FinPlace K → Flag} {g : FinPlace K → ℝ}
lemma exp_factor {H σ } (hH : 8 ≤ H) (hσ : 0 ≤ σ) :
    exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
  rw [neg_div, exp_neg, inv_mul_le_iff₀ <| exp_pos _]
  linear_combination σ / 4 * (by linarith : 4 ≤ H) + H / 2 * add_one_le_exp _

open scoped Classical
lemma line_le (h : Admissible q hq y F g) (hy : y ≠ 0) {H } (hH : 8 ≤ H) (hh : ht y ≤ H)
    (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ l ≤ sqrt q * (H / 2), Weighted.Total
      (fun v ↦ if (F v).cross z = 0 then (F v).w else 0) l := by
  let f v := if (F v).cross z = 0 then (F v).w else 0
  have ht : Weighted.Total f _ := total_wsum' <| by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1]
  refine ⟨_, ?_, ht⟩
  let S  := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
  have ho v (hv : v ∉ S) : f v ≤ 0
  grind
  by_cases hem : ¬S.Nonempty
  apply (ht.le total_zero fun v ↦ ho v fun hv ↦ hem ⟨v, hv⟩).trans
  positivity
  obtain ⟨w, ⟨hw, hp⟩, hw'⟩ := Set.exists_min_image S (fun v ↦ penalty _) ((eventually_cofinite.mp
    h.finite).subset fun v hv hn ↦ hv.2.ne' hn.1) <| not_not.mp hem
  obtain ⟨D, hD, hle⟩ := total_depth _ (h.cross w hp) hy
  refine (ht.le (hD.mul <| sqrt q * exp (-penalty (F w) / 2)) ?_).trans ?_
  intro v
  have hd  := sub_nonneg.mpr <| neg_le_neg
    <| log_le_log (v.abv.pos <| h.cross w hp) <| (F w).abv_cross_le ..
  by_cases hv : v ∈ S
  simp  [f, ite_eq_left hv.1]
  apply (h.credible v).bound_w.trans
  have := (F v).c_nonneg
  gcongr
  exact hw' v hv
  exact depth_ge _ _ (h.cross w hp) hz hw hv.1 v <| h.fits v
  apply (ho v hv).trans
  positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ <| sqrt_nonneg _
  apply le_trans _ <| exp_factor hH <| (h.credible w).nonneg hp
  exact mul_le_mul_of_nonneg_left (hle.trans <| by gcongr) (exp_pos _).le

lemma stable_of_large (h : Admissible q hq y F g) (hy : y ≠ 0)
    {H W } (hH : 8 ≤ H) (hh : ht y ≤ H) (hw : Weighted.Total (fun v ↦ (F v).w) W)
    (hl : sqrt q * H + 2 * (q - 1) < W) : Stable (freq q hq) F := by
  refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz ↦ ?_⟩
  rw [width_eq]; linarith  
  obtain ⟨l, hle, ht⟩ := h.line_le hy hH hh z hz
  apply (sub_le_sub_left hle _).trans
  apply le_of_eq
  exact ((hw.div 2).sub ht).eq ▸ finsum_congr fun v ↦ by dsimp ; split <;> ring

lemma small_bound {q H W } (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) : 2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r , r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr <| by linarith, (sq_sqrt <| by linarith).symm⟩
  have hr0 : 0 < r
  linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  linear_combination 2 * (r - 1) * hW + (r - 1)^2 * r * hH + 4 * (r - 1)^2 * hr'.le

/-- Global bound for admissible frame data with no stability hypothesis. -/
theorem bound [IsGalois ℚ K] [IsTotallyComplex K]
    (h : Admissible q hq y F g) (hsi : SpectralInequality) (htop : q ≤ 2)
    {H L G } (hy : Framed y L) (hH : 8 ≤ H) (hh : ht y ≤ H) (hg : Weighted.Total g G) :
    G ≤ H + max 0 (log L + budget q) := by
  have hq'  := sub_pos.mpr hq
  have hw  := total_wsum' <| h.finite.mono fun v hv ↦ hv.1
  rcases le_or_gt (wsum fun v ↦ (F v).w) _ with hW | hW
  apply le_trans _ <| le_add_of_nonneg_right <| le_max_left ..
  exact le_of_mul_le_mul_left
    (((hg.mul _).le (hw.mul _) fun v ↦ (h.credible v).bound_g).trans
      <| small_bound hq hH hW) hq'
  have hu := stable_le hsi _ (by
    change 1 ≤ 2 * q⁻¹
    rwa [← div_eq_mul_inv, one_le_div <| zero_lt_one.trans hq]) F hy
    (h.stable_of_large hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine (((hg.mul _).le (total_wsum' ?_) fun v ↦ (h.credible v).gain).trans hu).trans ?_
  filter_upwards [h.finite] with v hv
  simp [hv.1, hv.psi_eq_zero]
  apply mul_le_mul_of_nonneg_left _ hq'.le
  linear_combination hh + budget_lower hq + le_max_right 0 (log L + budget q)
end Admissible
end

def lp (v : FinPlace K) := log v.resPrime.val
lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  by
  apply log_pos
  exact_mod_cast v.resPrime.property.one_lt
lemma total_primes K [Field K] [NumberField K]
    {g } (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) <| primeSum g :=
  total_resPrime K <| hg.mul_left fun p ↦ log p.val

variable {w z : K} {X Y : ℤ} {A q : ℝ}
def corr (w z : K) (v : FinPlace K)  := Shape.corr (v.embedding w) <| v.embedding z

/-- For the primitive pair X,Y, the height correction at every finite place
is determined by the single denominator Y. -/
lemma finite_eq (hy : Y ≠ 0) (hz : z^4 * Y = X)
    v (hp : max ‖v.embedding X‖ ‖v.embedding Y‖ = 1) :
    2 * delta v (row w z) - log (v.abv Y) / 2 = 2 * corr w z v := by
  rw [v.norm_embedding, v.norm_embedding, ← hz, map_mul, map_pow] at hp
  have hl := congrArg log (by
    have mono : MonotoneOn (fun x : ℝ ↦ x^4) <| Set.Ici 0 :=
      fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h _
    rwa [mono.map_max (by simp) <| v.abv.nonneg _, one_pow, max_comm,
      max_mul_of_nonneg _ _ <| v.abv.nonneg _, one_mul] : max 1 _^4 * v.abv Y = 1)
  rw [log_mul (by positivity) (v.abv.pos <| by exact_mod_cast hy).ne', log_pow,
    log_one] at hl
  rw [corr, Shape.corr, ← map_row, ← map_row]
  simp only [v.norm_embedding, Spectral.delta]
  linear_combination -hl / 2

lemma total_correction (hw : Root w) (hy : Y ≠ 0) (hz : z^4 * Y = X)
    (hp : ∀ v : FinPlace K, max ‖v.embedding X‖ ‖v.embedding Y‖ = 1)
    (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A) :
    ∃ C, Weighted.Total (fun v ↦ 2 * corr w z v) C ∧
      ht (row w z) ≤ A + log 2 - C := by
  refine ⟨_, (((total_wsum <| finite_delta _).mul 2).sub <| (total_log _).div 2).congr fun v ↦
    finite_eq hy hz v <| hp v, ?_⟩
  have he σ : log (size σ <| row w z) + log ‖σ Y‖ / 2 ≤ log 2 + A
  have h : ‖(X:ℂ)‖ = ‖σ z‖^4 * ‖(Y:ℂ)‖
  simpa using congrArg (fun x ↦ ‖σ x‖) hz.symm
  apply le_trans _ <| add_le_add le_rfl hA
  have hp' : 0 < ‖(Y:ℂ)‖
  apply norm_pos_iff.mpr
  exact_mod_cast hy
  simp only [size, map_row]
  rw [h, sqrt_mul <| by positivity, show 4 = 2*2 by decide, pow_mul, sqrt_sq <| by positivity,
    ← add_one_mul, Q_row <| hw.map σ,
    map_intCast, log_mul (by norm_num) <| by positivity, log_mul (by positivity) <| by positivity,
    log_sqrt hp'.le, add_comm <| ‖σ z‖^2, add_assoc]
  have h := Finset.expect_le Finset.univ_nonempty fun σ _ ↦ he σ
  rw [Finset.expect_add_distrib, ← Finset.expect_div] at h
  unfold ht
  linear_combination h

lemma eventually_norm x (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp <| Place.eventually_one hx

lemma single_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : X ≠ Y) (hw : Root w) (hz : z^4 * Y = (X:K))
    (hp : ∀ v : FinPlace K, max ‖v.embedding X‖ ‖v.embedding Y‖ = 1)
    (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A) (hbig : 9 ≤ A) {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, Local v.resPrime q (v.embedding (z^2)) (d v)) :
    ∃ D, Weighted.Total (fun v ↦ d v * lp v) D ∧
      D ≤ A + log 2 + max 0 (log 4.001 + budget q) := by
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
  choose F hfits hc hn he using fun v ↦ (hh v).2
  have hf : ∀ᶠ v in cofinite, d v = 0 ∧ (F v).Null := by
    have ht : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
    filter_upwards [ht, eventually_norm (z^2 - 1) (sub_ne_zero.mpr h₁.1),
      eventually_norm (z^2 + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using h₁.2)] with v hv ha hb
    exact he v hv (by simpa using ha) (by simpa using hb)
  have he' := hf.mono (fun v h ↦ h.1)
  have hF : Admissible q hq (row w z) F (fun v ↦ d v * lp v - 2 * corr w z v) := by
    refine ⟨?_, ?_, hc, hf.mono fun _ h ↦ h.2⟩
    · intro v
      rw [Flag.fits_iff]
      simpa only [map_row v.embedding] using hfits v
    · intro v hv h
      apply hn v hv
      simpa only [Flag.map_cross, map_row v.embedding, map_zero] using congrArg v.embedding h
  have hfr : Framed (row w z) 4.001 := by
    refine ⟨?_, rfl, w, z, hw, rfl, ?_⟩
    · exact Function.ne_iff.mpr ⟨0, sub_ne_zero.mpr fun h ↦ h₁.1 (by rw [← h, one_pow])⟩
    · rw [← pow_mul] at hz4
      intro τ
      rw [← map_pow, show z^4 = (X:K) / Y from hz4, map_div₀, map_intCast, map_intCast]
  obtain ⟨C, hC, hht⟩ := total_correction hw hy hz hp hA
  have hcle := hC.le ((total_primes K HasPrimeSum.two.fin).mul 2) fun v ↦
    mul_le_mul_of_nonneg_left (hh v).1 (by norm_num)
  rw [HasPrimeSum.two.eq] at hcle
  have hH : 8 ≤ A + log 2 - C := by linarith only [hcle,hbig,log_two_lt_d9]
  have hG := total_wsum' (f := fun v ↦ d v * lp v) (he'.mono fun v h ↦ by rw [h,zero_mul])
  refine ⟨_, hG, ?_⟩
  linear_combination hF.bound hsi htop hfr hH hht (hG.sub hC)

/-- A single fourth root and its rotation supply the two local tests. -/
theorem field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : X ≠ Y) (hw : Root w) (hz : z^4 * Y = X)
    {g } (hg : g.HasFiniteSupport) (hA : log (√‖(X:ℂ)‖ + √‖(Y:ℂ)‖) ≤ A)
    (hl : ∀ (p : Nat.Primes), max ‖(X : PadicAlgCl p.val)‖ ‖(Y : PadicAlgCl p.val)‖ = 1 ∧
      ∀ r : PadicAlgCl p.val, r^2 = X / Y →
        ∃ a b, Local p q r a ∧ Local p q (-r) b ∧ 2 * g p ≤ a + b)
    (hbig : 9 ≤ A) : primeSum g ≤ A + log 2 + max 0 (log 4.001 + budget q) := by
  have hp (v : FinPlace K) : max ‖v.embedding X‖ ‖v.embedding Y‖ = 1
  simp; exact (hl v.resPrime).1
  have hr (v : FinPlace K) : v.embedding (z^2)^2 = X / Y
  rw [← map_pow, ← pow_mul, (eq_div_iff <| by exact_mod_cast hy).mpr hz, map_div₀, map_intCast,
    map_intCast]
  choose a b ha hb hs using fun v : FinPlace K ↦ (hl v.resPrime).2 _ <| hr v
  have hw'  := hw
  obtain ⟨_, h₁, ha⟩ := single_bound hsi hlb hq htop hy hne hw hz hp hA hbig ha
  obtain ⟨_, h₂, hb⟩ := single_bound hsi hlb hq htop hy hne hw (by
    rw [mul_pow, show w^4 = 1 by rw [show 4 = 2*2 by decide, pow_mul, hw']; norm_num, one_mul, hz] :
      (w*z)^4 * Y = X) hp hA hbig
     fun v ↦ by rw [mul_pow, hw', neg_one_mul, map_neg]; exact hb v
  linarith  [((total_primes K hg).mul 2).le (h₁.add h₂)
    fun v ↦ by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hs v) (lp_pos v).le,
      ha, hb]
end OAI.NumberTheory.Beal.Cyclic.Bridge
