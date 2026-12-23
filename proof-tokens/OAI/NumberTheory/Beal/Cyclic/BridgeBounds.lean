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
def size (σ : K →+* ℂ) (y : Fin 2 → K)  := «Q» (σ <| y ·)

omit [NumberField K] in
lemma size_pos σ {y : Fin 2 → K} : y ≠ 0 → OVal size σ y := by
  intro hy
  apply Q_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr mk i map_ne_zero σ |>.mpr hi

omit [NumberField K] in
lemma size_smul σ a (y : Fin 2 → K) : size σ (a • y) = ‖σ a‖^2 * size σ y := by
  simp  [size, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Q_smul ..

/-- Double logarithmic height with chosen metric. -/
def ht (y : Fin 2 → K)  :=
  𝔼 σ , log G size σ y - 2 * wsum (delta · y)
lemma ht_smul {a : K} (ha : a ≠ 0) {y : Fin 2 → K} : y ≠ 0 → ht (a • y) = ht y := by
  intro hy
  have he σ : log (size σ <| a • y) =
      2 * log ‖σ a‖ + log G size σ y
  rw [size_smul, log_mul (by simp [ha]) X size_pos σ hy ne']
  norm_num
  unfold ht
  rw [((total_log a |>.neg.add <| total_wsum <| finite_delta y).congr ν v delta_smul v hy
    ha |>.symm).eq]
  simp only [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring

open scoped nonZeroDivisors
/-- For rational fourth powers, all the possible conjugates have the same norm. -/
structure Framed (y : Fin 2 → K) (L : ℝ)  where
  ne_zero : y ≠ 0
  factor : L = 4.001
  data : ∃ «w» z , Root «w» ∧ y = row «w» z ∧
    ∀ τ : Gal(K/ℚ), τ z^4 = z^4

variable {ι : Type} [Fintype ι]
def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K := (x ·)
def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι)  :=
  ∀ τ : Gal(K/ℚ), E j Q «k» v j «k» = τ G v i «k»

section
variable (σ : K →+* ℂ)
def outer (y : Fin 2 → K) (r t : Fin 2)  := conj w σ y r * σ F y t
def gram (v : ι → Fin 2 → 𝓞 K)  :=
  1 + Matrix.of μ r t S j outer σ w lift v j r t
end
abbrev «J» := Bool × Bool × Bool
def rows («w» z : K) (j : «J») :=
  let a := bif j.2.2 then «w»*z else z
  row (bif j.1 then -«w» else «w») <| bif j.2.1 then -a else a

def base : «J» := (false, false, false)

omit [NumberField K] in
lemma sum_rows σ {«w» } (hw : Root «w») (z : K) r t :
    S j outer σ W rows «w» z j r t =
      4 * size σ G row «w» z * T 1 Res Matrix r t := by
  have he : σ «w» ^ 2 = -1 := hw.map σ
  simp only [size, map_row, Q_row <| hw.map σ, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow,
    ← Complex.conj_mul', Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases r <;> fin_cases t <;>
    simp [outer, rows, row, hw.map σ |>.conj] <;> ring_nf <;>
    simp [he, show σ «w» ^ 4 = 1 by linear_combination (σ «w» ^ 2 - 1) * he] <;> ring

def rebate (y : Fin 2 → K) (σ : K →+* ℂ) («M» : Matrix F Fin 2 F Fin 2 ℂ)  :=
  log ‖M.det‖ / 2 - log G size σ y
def charge (band : Band) («F» : Flag) (c : ℝ)  := F.psi band - F.w * c
lemma input_le (b : Input K) : b.Bound → wsum (ν v charge b.band F b.flag v <| b.S v) ≤
      b.band.width * (ht F lift b.x + 𝔼 σ, rebate F lift b.x σ F b.Xi σ
        + 2 * b.band.len + 4 * theta b.band) := by
  intro hb
  have he v : charge b.band F b.flag v F b.S v + 2 * b.band.width * b.δ v =
      V b.flag v psi b.band + 2 * b.band.width * b.δ v - V b.flag v «w» * b.S v
  unfold charge; ring
  have he' := ((total_wsum (f := ν v charge ..)
    <| b.finite_psi.sub <| b.finite_w.mul_left b.S).add <| total_wsum b.finite_δ |>.mul _).congr
      he |>.eq
  rw [wsum] at he'
  rw [Input.Bound, he'] at hb
  unfold rebate ht
  rw [Finset.expect_sub_distrib]
  change _ + 2 * b.band.width * wsum (delta · <| lift b.x) ≤ _ at hb
  grind [Input.j]

variable [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
include hsi
lemma padded_le band (narrow : band.hi ≤ 2 * band.lo) «F»
    («u»: ι → Fin 2 → 𝓞 K) i : Stable band «F» → (tail v cofinite V «F» v Null) → orbit «u» i → lift
        F «u» i ≠ 0 → (Q v «F» v |>.Fits v <| lift <| «u» i) → wsum (ν v charge band F «F» v <| 𝔼 σ,
        V «F» v «fee» G gram σ «u») ≤
      band.width * (ht w lift «u» i + 𝔼 σ, rebate w lift «u» i σ G gram σ «u»
        + 2 * band.len + 4 * theta band) := by
  intro hstable hf hor hu hfits
  choose j hj using hor
  let e := Fintype.equivFin ι
  let L := Matrix.of <| Sum.elim («u» ∘ ⇑e.symm) fun _ : Fin 2 ↦ 0
  let b : Input K := {
    band
    narrow
    x := «u» i
    x_ne_zero := ν h hu <| by rw [h]; rfl
    flag := «F»
    fits := hfits
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L
    slot := ν τ .inl <| e _
    slot_eq := μ τ «k» by simpa [L] using hj ..
    Ldummy := μ _ _ rfl
  }
  have hXi σ : b.Xi σ = gram σ «u»
  unfold Input.Xi
  dsimp
  congr
  ext r t
  rw [Matrix.mul_apply]
  simpa [b, L, outer, lift] using e.symm.sum_comp ν i outer σ F lift _ ..
  simpa  [Input.S, hXi] using input_le b <| hsi b

/-- Stable frame bound. -/
theorem stable_le band (narrow : band.hi ≤ 2 * band.lo) «F»
    {y: Fin 2 → K} {L}: Framed y L → Stable band «F» → (tail v cofinite V «F» v Null) →
        (Q v «F» v |>.Fits v y) → wsum (ν v V «F» v psi band - V «F» v «w» * penalty F «F» v) ≤
      band.width * (ht y + log L + 2 * band.len + 4 * theta band) := by
  rintro ⟨hne,rfl,«w»,z,hw,rfl,hz⟩ hstable hf hfits
  obtain ⟨«u»,ho,⟨a,ha,hu⟩,hg⟩ : E «u» orbit «u» base ∧
    (∃ a : K, a ≠ 0 ∧ lift F «u» base = a • row «w» z) ∧
    ∀ σ : K →+* ℂ, let H := size σ <| lift <| «u» base
                   1000 ≤ H ∧ gram σ «u» = T (1 + 4*H : ) ℂ • 1
  obtain ⟨d,hd,v,hv⟩ : ∃ d : ℤ, d ≠ 0 ∧ ∃ v : _ → 𝓞 K, Q i v i = d * (fun i :
      «J» × Fin 2 ↦ rows «w» z i.1 i.2) i
  obtain ⟨⟨b, d, hd, hb⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid F 𝓞 K ℤ⁰) (fun i : «J» × Fin 2 ↦ rows «w» z i.1 i.2)
  subst b
  choose v hv using hi
  use d, nonZeroDivisors.ne_zero hd, v
  intro i
  simpa [Algebra.smul_def] using hv i
  let a := 32 * T d K
  let «u» j «k»  := 32 * v (j,«k»)
  have hu j «k» : «u» j «k» = a * rows «w» z j «k»
  simp [«u», hv, a, mul_assoc, map_ofNat]
  have hb : lift _ = a • row «w» z := funext <| hu base
  refine ⟨«u», J, receipt a (by simp [a,hd]) hb, ν σ J⟩
  intro τ
  obtain ⟨j,hj⟩ : E j Q «k» rows «w» z j «k» = τ W row «w» z «k»
  have sign (x t : K) (h : x^2 = t^2) : E b (bif b then -x else x) = t :=
    Bool.exists_bool.mpr <| sq_eq_sq_iff_eq_or_eq_neg.mp h |>.imp_right neg_eq_iff_eq_neg.mpr
  have hw' : «w»^2 = -1 := hw
  obtain ⟨b,hb⟩ := sign «w» F τ «w» <| by rw [← map_pow, hw', map_neg, map_one]
  have h := hz τ
  rw [show 4 = 2*2 by decide, pow_mul, pow_mul, sq_eq_sq_iff_eq_or_eq_neg] at h
  obtain ⟨c,hc⟩ : E c (bif c then «w»*z else z)^2 = τ z^2 :=
    Bool.exists_bool.mpr <| h.imp Eq.symm ν he by simp [mul_pow, hw', he]
  obtain ⟨d,hd⟩ := sign _ _ hc
  use (b,d,c)
  intro
  simp only [rows, hb, hd]; exact map_row τ.toRingHom .. |>.symm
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
  have h j : outer σ w lift «u» j r t = ‖σ a‖^2 * outer σ W rows «w» z j r t
  rw [← Complex.conj_mul']
  simp  [outer, lift, hu, map_mul]
  ring
  simp  [gram, Matrix.add_apply, Matrix.of_apply, h, ← Finset.mul_sum,
    sum_rows σ hw, Matrix.smul_apply, smul_eq_mul]
  ring
  have h:= padded_le hsi band narrow «F» «u» base hstable hf ho (hu ▸ smul_ne_zero ha hne)
      <| hu ▸ ν v hfits v |>.smul ha
  have «fee» v σ : V «F» v «fee» G gram σ «u» = penalty F «F» v
  rw [hg σ |>.2, scalar_fee _ <| by linarith  [hg σ |>.1]]
  simp  [«fee», Finset.expect_const Finset.univ_nonempty, hu, ht_smul ha hne] at h
  apply h.trans
  have hb := band.width_pos
  have hreb : 𝔼 σ, rebate (a • row «w» z) σ G gram σ «u» ≤ log 4.001
  apply Finset.expect_le Finset.univ_nonempty
  intro σ _
  let H := size σ <| lift <| «u» base
  have hH  := hg σ |>.1
  have hp : OVal H
  linarith
  have hp' : OVal 1 + 4*H
  positivity
  rw [rebate, ← hu, hg σ |>.2, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow,
    log_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp']
  change ↑(2:) * log _ / 2 - log H ≤ _
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ <| by norm_num, ← log_div hp'.ne' hp.ne']
  apply log_le_log _ <| div_le_iff₀ hp |>.mpr <| by linarith
  positivity
  gcongr
end

section

lemma budget_lower {q } hq :
    2 * X freq q hq len + 4 * theta G freq q hq ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) <| by positivity, log_exp]
  linarith  [(by
    let localVal := M 2 π^2
    have cmp := log_le_sub_one_of_pos <| show OVal eK 5 / localVal by positivity
    rw [log_div (by positivity) <| by positivity, log_pow, log_pow] at cmp
    linarith  [cmp, (by
      rw [div_le_iff₀ <| by positivity]
      nlinarith [pi_gt_d2]: eK 5 / localVal ≤ 0.812),log_two_gt_d9]: 3.65 ≤ 2
          * log M 2 π),one_half_lt_eulerMascheroniConstant]

lemma width_eq {q } hq : X freq q hq width = q - 1 := by
  simp [freq, Band.width]

def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K)  :=
  -log w v.abv A.cross y - delta v y

variable {y : Fin 2 → K}
lemma total_depth A : A.cross y ≠ 0 → y ≠ 0 → E D Weighted.Total G depth A y D ∧ D ≤ ht y / 2
    + penalty A :=
  by
  intro hA hy
  refine receipt _ (total_log _ |>.neg.sub <| total_wsum <| finite_delta y) J
  have h σ : log ‖σ <| A.cross y‖ ≤ log G size σ y / 2 + penalty A
  have hl := log_le_log G pow_pos (norm_pos_iff.mpr <| map_ne_zero σ |>.mpr hA) 2 (by
    rw [A.map_cross]
    exact wedge_le (A.α ·) ν i σ _ : ‖σ _‖^2 ≤ «Q» _ * size ..)
  rw [log_pow, log_mul V Q_pos A.α_ne_zero ne' X size_pos σ hy ne'] at hl
  grind [penalty_eq, Nat.cast_ofNat]
  have he := Finset.expect_le_expect (s := Finset.univ) μ σ _ h σ
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith

lemma depth_ge (A «B» : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    v : B.Fits v y → B.c ≤ depth A y v := by
  intro hf
  let a : Fin 2 → K := (A.α ·)
  have hz' : z = A.pivot z • a := funext ν i by
    simpa  [ha] using A.coords z i
  rw [hz', B.cross_smul] at hb
  have hu i : A.α i = B.pivot a * B.α i
  simpa  [mul_eq_zero.mp hb |>.resolve_left ν he by
    apply hz
    rw [hz', he, zero_smul]] using B.coords a i
  have hl := log_le_log F v.abv.pos hA <| (by
    have hc i : v.abv F a i ≤ 1 :=
      v.isNonarchimedean.apply_intCast_le_one Res map_zero_le F map_one v.abv v.abv.map_neg
    rw [(by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross] : A.cross y = B.pivot a *
      B.cross y), map_mul]
    exact mul_le_of_le_one_left F v.abv.nonneg _ <| B.abv_pivot_le .. |>.trans <| max_le F hc _
        <| hc
      _ : v.abv _ ≤ v.abv _).trans hf.abv_cross
  rw [log_mul (by positivity) V v.abv.pos hf.1 ne', log_exp] at hl
  grind [depth, hf.delta_eq]

structure Admissible (q : ℝ) hq
    y («F» : FinPlace K → Flag) (g : FinPlace K → ℝ)  where
  fits : Q v «F» v |>.Fits v y
  cross : Q v OVal V «F» v «w» → V «F» v cross y ≠ 0
  credible : Q v Credible F «F» v w penalty «F» v q hq <| g v
  finite : tail v cofinite V «F» v Null

namespace Admissible
variable {q hq «F» g}
lemma exp_factor {H σ } : 8 ≤ H → Z σ → exp (-σ / 2) * B cap H 2 σ ≤ H / 2 := by
  intro hH hσ
  rw [neg_div, exp_neg, inv_mul_le_iff₀ <| exp_pos _]
  linear_combination σ / 4 * (by linarith : 4 ≤ H) + H / 2 * add_one_le_exp _

open scoped Classical

lemma small_bound {q H «W» } : 1 < q → 8 ≤ H → «W» ≤ sqrt q * H + 2 * C q 1 → 2 * C 1 cap 1 F sqrt q
    * «W» ≤ C q 1 * H :=
  by
  intro hq hH hW
  obtain ⟨r, hr, hr', hrq⟩ : E r r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, lt_sqrt zero_le_one |>.mpr <| by linarith, (sq_sqrt <| by linarith).symm⟩
  have hr0 : OVal r
  linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  let localVal := r - 1
  linear_combination 2 * localVal * hW + localVal^2 * r * hH + 4 * localVal^2 * hr'.le

/-- Global bound for admissible frame data with no stability hypothesis. -/
theorem bound [IsGalois ℚ K] [IsTotallyComplex K]
    (h : Admissible q hq y «F» g) (hsi : SpectralInequality) (htop : q ≤ 2)
    {H L «G» } (hy : Framed y L) (hH : 8 ≤ H) (hh : ht y ≤ H) (hg : Weighted.Total g «G») :
    «G» ≤ H + max 0 (log L + budget q) := by
  have auxLemma (h : Admissible q hq y «F» g) (hy : y ≠ 0)
    {H «W» } : 8 ≤ H → ht y ≤ H → (Weighted.Total («F» · |>.«w») «W») → sqrt q * H + 2 * C q 1
        < «W» → Stable G freq q hq «F»
  intro hH hh hw hl
  refine receipt C cap «W» 2 M F sqrt q cap H 2 J μ z hz J
  rw [width_eq]; linarith
  obtain ⟨l, hle, ht⟩ : ∃ l ≤ sqrt q * cap H 2, Weighted.Total
    (ν v if V «F» v cross z = 0 then «F» v |>.«w» else 0) l
  let f v := if V «F» v cross z = 0 then «F» v |>.«w» else 0
  have ht : Weighted.Total f _ := total_wsum' <| by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1]
  refine receipt _ J ht
  let «S»  := {v | V «F» v cross z = 0 ∧ OVal V «F» v «w»}
  have ho v (hv : v ∉ «S») : f v ≤ 0
  grind
  by_cases hem : ¬S.Nonempty
  apply (ht.le total_zero ν v ho v (hem ⟨v, ·⟩)).trans
  positivity
  obtain ⟨«w», ⟨hw, hp⟩, hw'⟩ := Set.exists_min_image «S» (ν v penalty _) (eventually_cofinite.mp
    h.finite |>.subset names v hv hn hv.2.ne' hn.1) <| not_not.mp hem
  let localVal := h.cross «w» hp
  obtain ⟨D, hD, hle⟩ := total_depth _ localVal hy
  refine ht.le (hD.mul <| sqrt q * exp (-penalty F «F» «w» / 2)) J |>.trans J
  intro v
  have hd  := sub_nonneg.mpr <| neg_le_neg
    <| log_le_log F v.abv.pos localVal <| «F» «w» |>.abv_cross_le ..
  by_cases hv : v ∈ «S»
  simp  [f, ite_eq_left hv.1]
  apply h.credible v |>.bound_w.trans
  have := «F» v |>.c_nonneg
  gcongr
  exact hw' v hv
  exact depth_ge _ _ localVal hz hw hv.1 v <| h.fits v
  apply ho v hv |>.trans
  positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ <| sqrt_nonneg _
  apply le_trans _ <| exp_factor hH <| h.credible «w» |>.nonneg hp
  exact mul_le_mul_of_nonneg_left (hle.trans <| by gcongr) V exp_pos _ le
  apply sub_le_sub_left hle _ |>.trans
  apply le_of_eq
  exact (hw.div 2 |>.sub ht).eq ▸ finsum_congr ν v by dsimp ; split <;> ring
  have hq'  := sub_pos.mpr hq
  have hw  := total_wsum' <| h.finite.mono μ v hv hv.1
  rcases le_or_gt (wsum («F» · |>.«w»)) _ with hW | hW
  apply le_trans _ <| le_add_of_nonneg_right <| le_max_left ..
  exact le_of_mul_le_mul_left
    (hg.mul _ |>.le F hw.mul _ (h.credible · |>.bound_g) |>.trans
      <| small_bound hq hH hW) hq'
  have hu := stable_le hsi _ (by
    change 1 ≤ 2 * q⁻¹
    rwa [← div_eq_mul_inv, one_le_div <| zero_lt_one.trans hq]) «F» hy
    (auxLemma h hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine hg.mul _ |>.le F total_wsum' J (h.credible · |>.gain) |>.trans hu |>.trans J
  filter_upwards [h.finite] with v hv
  simp [hv.1, hv.psi_eq_zero]
  apply mul_le_mul_of_nonneg_left _ hq'.le
  linear_combination hh + budget_lower hq + le_max_right 0 (log L + budget q)
end Admissible
end

def lp (v : FinPlace K) := log v.resPrime.val

lemma total_primes K [Field K] [NumberField K]
    {g } (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) <| primeSum g :=
  total_resPrime K <| hg.mul_left ν p log p.val

variable {«w» z : K} {«X» Y : ℤ} {A q}
def corr («w» z : K) (v : FinPlace K)  := Shape.corr F v.embedding «w» <| v.embedding z

/-- For the primitive pair X,Y, the height correction at every finite place
is determined by the single denominator Y. -/
lemma finite_eq (hy : Y ≠ 0) (hz : z^4 * Y = «X»)
    v : max ‖v.embedding «X»‖ ‖v.embedding Y‖ = 1 → 2 * delta v G row «w» z - log F v.abv Y / 2 = 2
        * corr «w» z v :=
  by
  intro hp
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

lemma single_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : «X» ≠ Y) (hw : Root «w») (hz : z^4 * Y = T «X» K)
    (hp : ∀ v : FinPlace K, max ‖v.embedding «X»‖ ‖v.embedding Y‖ = 1)
    (hA : log (√‖ T «X» ℂ‖ + √‖ T Y ℂ‖) ≤ A) (hbig : 9 ≤ A) {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, «Local» v.resPrime q F v.embedding (z^2) F d v) :
    E D Weighted.Total (ν v d v * lp v) D ∧
      D ≤ A + log 2 + max 0 (log 4.001 + budget q) := by
  have auxLemma x (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1
  simpa using Place.eventually_iff_fin.mp <| Place.eventually_one hx
  let localVal := T «X» K / Y
  have hz4 : (z^2)^2 = localVal := by
    rw [← pow_mul]; exact eq_div_iff (by exact_mod_cast hy) |>.mpr hz
  have h₁ : z^2 ≠ 1 ∧ z^2 ≠ -1 := by
    have h : localVal ≠ 1 :=
      mt V div_eq_one_iff_eq (by exact_mod_cast hy) mp (by exact_mod_cast hne)
    constructor <;> intro e <;> apply h <;> simp [← hz4, e]
  have hh (v : FinPlace K) :=
    hlb v.resPrime q hq F v.embedding «w» F v.embedding z F v.embedding (z^2) F d v
      F hw.map _ (by rw [map_pow])
      (by simpa using v.embedding.injective.ne h₁.1)
      (by simpa using v.embedding.injective.ne h₁.2) F hd v
  choose «F» hfits hc hn he using (hh · |>.2)
  have hf : tail v cofinite d v = 0 ∧ V «F» v Null := by
    have ht : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
    filter_upwards [ht, auxLemma (z^2 - 1) F sub_ne_zero.mpr h₁.1,
      auxLemma u (z^2) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using h₁.2)] with v hv ha hb
    exact he v hv (by simpa using ha) (by simpa using hb)

  have hF : Admissible q hq G row «w» z «F» (ν v d v * lp v - 2 * corr «w» z v) := by
    refine ⟨J, J, hc, hf.mono μ _ h h.2⟩
    · intro v
      rw [Flag.fits_iff]
      simpa only [map_row v.embedding] using hfits v
    · intro v hv h
      apply hn v hv
      simpa only [Flag.map_cross, map_row v.embedding, map_zero] using congrArg v.embedding h

  obtain ⟨«C», hC, hht⟩ : E «C» Weighted.Total (2 * corr «w» z ·) «C» ∧
    ht G row «w» z ≤ A + log 2 - «C»
  refine receipt _ ((V total_wsum F finite_delta _ mul 2 |>.sub
      <| total_log _ |>.div 2).congr ν v finite_eq hy hz v <| hp v) J
  have he σ : log G size σ G row «w» z + log ‖σ Y‖ / 2 ≤ log 2 + A
  have h : ‖ T «X» ℂ‖ = ‖σ z‖^4 * ‖ T Y ℂ‖
  simpa using congrArg (‖σ ·‖) hz.symm
  apply le_trans _ <| add_le_add le_rfl hA
  have hp' : OVal ‖ T Y ℂ‖
  apply norm_pos_iff.mpr
  exact_mod_cast hy
  simp only [size, map_row]
  rw [h, sqrt_mul <| by positivity, show 4 = 2*2 by decide, pow_mul, sqrt_sq <| by positivity,
    ← add_one_mul, Q_row <| hw.map σ,
    map_intCast, log_mul (by norm_num) <| by positivity, log_mul (by positivity) <| by positivity,
    log_sqrt hp'.le, add_comm <| ‖σ z‖^2, add_assoc]
  have h := Finset.expect_le Finset.univ_nonempty μ σ _ he σ
  rw [Finset.expect_add_distrib, ← Finset.expect_div] at h
  unfold ht
  linear_combination h
  have hcle:= hC.le (total_primes K HasPrimeSum.two.fin |>.mul 2) ν v mul_le_mul_of_nonneg_left
      (hh v).1 (by norm_num)
  rw [HasPrimeSum.two.eq] at hcle

  have hG := total_wsum' (f := ν v d v * lp v) (V hf.mono (μ v h h.1) mono μ v h by rw
      [h,zero_mul])
  refine receipt _ hG J
  linear_combination hF.bound hsi htop (by
    refine ⟨J, rfl, «w», z, hw, rfl, J⟩
    · exact Function.ne_iff.mpr mk 0 sub_ne_zero.mpr ν h h₁.1 (by rw [← h, one_pow])
    · rw [← pow_mul] at hz4
      intro τ
      rw [← map_pow, show z^4 = localVal from hz4, map_div₀, map_intCast, map_intCast])
          (by linarith only [hcle,hbig,log_two_lt_d9]) hht F hG.sub hC

/-- A single fourth root and its rotation supply the two local tests. -/
theorem field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) (hq : 1 < q) (htop : q ≤ 2)
    (hy : Y ≠ 0) (hne : «X» ≠ Y) (hw : Root «w») (hz : z^4 * Y = «X»)
    {g}: g.HasFiniteSupport → log (√‖ T «X» ℂ‖ + √‖ T Y ℂ‖) ≤ A → (∀
        (p: Nat.Primes),max ‖ T «X» F PadicAlgCl p.val‖ ‖ T Y F PadicAlgCl p.val‖ = 1 ∧
      ∀ r : PadicAlgCl p.val, r^2 = «X» / Y →
        ∃ a b, «Local» p q r a ∧ «Local» p q (-r) b ∧ 2 * g p ≤ a + b) → 9 ≤ A → primeSum g ≤ A
            + log 2 + max 0 (log 4.001 + budget q) :=
  by
  intro hg hA hl hbig
  have hp (v : FinPlace K) : max ‖v.embedding «X»‖ ‖v.embedding Y‖ = 1
  simp; exact hl v.resPrime |>.1
  have hr (v : FinPlace K) : v.embedding (z^2)^2 = «X» / Y
  rw [← map_pow, ← pow_mul, (eq_div_iff <| by exact_mod_cast hy).mpr hz, map_div₀, map_intCast,
    map_intCast]
  choose a b ha hb hs using fun v : FinPlace K ↦ hl v.resPrime |>.2 _ <| hr v
  have hw'  := hw
  obtain ⟨_, h₁, ha⟩ := single_bound hsi hlb hq htop hy hne hw hz hp hA hbig ha
  obtain ⟨_, h₂, hb⟩ := single_bound hsi hlb hq htop hy hne hw (by
    rw [mul_pow,show «w»^4 = 1 by rw [show 4 = 2*2 by decide,pow_mul, hw']; norm_num, one_mul, hz] :
      M «w» z^4 * Y = «X») hp hA hbig
     ν v by rw [mul_pow, hw', neg_one_mul, map_neg]; exact hb v
  linarith  [total_primes K hg |>.mul 2 |>.le F h₁.add h₂
    ν v by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right F hs v (by
      apply log_pos
      exact_mod_cast v.resPrime.property.one_lt : OVal lp v).le,
      ha, hb]
