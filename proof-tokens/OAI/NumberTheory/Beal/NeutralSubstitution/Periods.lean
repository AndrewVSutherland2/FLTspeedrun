-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology
section
/-- Denominator primes. -/
def denominators (I D : Band)  :=
  PrimeEstimate.primes (log <| D.lo / I.lo) \ PrimeEstimate.primes (log <| D.hi / I.hi)

/-- Sum of logs of denominator primes. -/
def denLog (I D : Band)  := ∑ p ∈ denominators I D, log p.val

variable {I D : Band} {p : Nat.Primes}
lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans <| prime_one_lt p
lemma prime_log_pos (p : Nat.Primes) : 0 < log p.val := log_pos <| prime_one_lt p
lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) <| div_pos D.pos I.pos,
    log_le_log_iff (prime_pos _) <| div_pos D.hi_pos I.hi_pos,
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩
lemma denominators_anti I : Antitone <| denominators I := fun D D' h p hp => mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩

lemma denominators_large I A :
    ∃ B , ∀ D , B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨_, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩

variable (h : PrimeEstimate.Result)
include h
lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes <| log x, log p.val) / x) atTop <| 𝓝 1 := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp _) .. :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc <| tendsto_sqrt_atTop.comp tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rwa [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm]

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨_, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) <| one_lt_exp_iff.mpr hg⟩

omit h in
@[simp] lemma logBand_lo {g } (hg : 0 < g) t : (logBand hg t).lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g } (hg : 0 < g) t : (logBand hg t).hi = exp g * exp t := rfl
lemma scale_limit {a } (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes <| log <| a * exp t, log p.val) / exp t)
      atTop <| 𝓝 a := by
  have hh := ((theta_limit h).comp <| Tendsto.const_mul_atTop ha tendsto_exp_atTop).mul_const a
  grind 

lemma denLog_limit I {g } (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop <| 𝓝 <| 1 / I.lo - exp g / I.hi := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    <| (scale_limit h <| one_div_pos.mpr I.pos).sub
      <| scale_limit h <| div_pos (exp_pos g) I.hi_pos
  dsimp 
  rw [denLog, denominators, logBand_lo, logBand_hi,
      (one_div_mul_eq_div I.lo <| exp t).symm,
      mul_div_right_comm _, Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans <| log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) <| exp_pos t)
    <| mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le) (exp_pos t).le

lemma denominators_sum_bound I :
    ∃ C > 0, ∃ B , ∀ D , B ≤ D.lo →
      ∑ p ∈ denominators I D, log p.val / p.val ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 <| (theta_limit h).eventually_le_const one_lt_two
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, fun D hD => ?_⟩
  apply le_of_mul_le_mul_right _ <| div_pos D.pos I.hi_pos
  calc
    _ ≤ ∑ p ∈ denominators .., log p.val := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      rw [div_mul_eq_mul_div, div_le_iff₀ <| prime_pos p]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun p _ _ => (prime_log_pos p).le).trans <| (div_le_iff₀ <| div_pos D.pos I.pos).mp <| hB _
          <| (le_div_iff₀ I.pos).mpr hD
    _ = _ := by field_simp
end

/-! ### Periods and coverings -/

/-- Two phases agree to within `δ`, modulo `L`. -/
def Close (δ L x y : ℝ)  := ∃ n : ℤ, |x - y - n * L| ≤ δ
lemma add_period (hpnt : PrimeEstimate.Result) {δ } (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) d R :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have hfact i : Fact _ := ⟨hL i⟩
  let a i : AddCircle <| L i := (1 : ℝ)
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (((mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    <| continuous_norm.continuousAt.eventually <| gt_mem_nhds <| by simpa ).and_eventually
    <| tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d).eventually
      <| hc'.and <| (by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const <| half_pos hδ : ∀ᶠ x  in atTop, exp (-c * √x) ≤ δ / 2).and <|
        eventually_ge_atTop R).exists
  use p, hR.trans hp.le
  intro i
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  use round <| (L i)⁻¹ * n, abs_le.mpr <| by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2]

lemma mesh {x d } (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le <| div_nonneg hx hd.le
  exact ⟨_, hlo, abs_le.mpr <| by
    constructor
    linarith [(div_lt_iff₀ hd).mp <| Nat.lt_floor_add_one <| x/d]
    linarith [(le_div_iff₀ hd).mp hlo]⟩

lemma tune {d δ L y t x D } {n : ℕ} (hx : Close d L x <| y - t) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) : Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  use k + n * m
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by ring
    _ ≤ |x - (y-t) - k*L| + |n * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le ..).trans <| add_le_add_left (abs_add_le ..) _
    _ ≤ _ := by
      simp
      linarith [mul_le_mul_of_nonneg_left hm <| Nat.cast_nonneg  n]

lemma approx_crt (hpnt : PrimeEstimate.Result) R N {ε } (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ 0, ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x <| y i := by
  induction N generalizing ε with
  | zero =>
      use Fin.elim0, fun i => Fin.elim0 i, 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d
    positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) ..
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + T/d*D, by positivity, ?_⟩
    simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD ..).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    obtain ⟨x, hx, hxy⟩ := hc _
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans <| div_le_div_of_nonneg_right hx.2 hd.le
    use t + n * D, ⟨add_nonneg hk.1 <| by positivity,
      add_le_add hk.2.le <| mul_le_mul_of_nonneg_right hnT hD.le⟩
    simp  [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    use k + n
    dsimp [t, D]
    push_cast
    ring_nf
    simpa using hε.le
    intro i
    simpa  [show ε = 3 * d by ring] using tune (hxy i) (hq' i) (by
    rw [← mul_div_assoc, div_le_iff₀ <| by positivity, mul_comm ..]
    exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le) hn'

/-- If finitely many translates cover a tail, we can find a period
(log of a large prime) for which every phase is approximated arbitrarily far out. -/
lemma dense_period (hpnt : PrimeEstimate.Result) R {N } (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A <| t + f i) {ε } (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y , ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R N hε
  by_contra! hbad
  choose B y hy using fun i => hbad _ <| hP i
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i
  rw [eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop _] with t ht
  exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp <| h.and ht
  obtain ⟨x, hx, hxy⟩ := hc _
  obtain ⟨⟨i, hi⟩, hb⟩ := ht _ <| le_add_of_nonneg_right hx.1
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  use k
  rwa [show t+x+f i-y i = x - (y i - f i - t) by ring]

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band)  :=
  ∀ u , 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i
lemma Covers.scale {p } {ι } {D : ι → Band}
    (h : Covers p D) {c } hc : Covers p fun i => (D i).scale c hc := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h _ <| div_pos hu hc
  use i, n
  simpa [Band.mem_scale, mul_div_assoc] 

/-- Given a band predicate satisfied syndetically at infinity, for bands
of constant log-frequency width, select a cover by controlled number of
such bands. Their frequencies may be shifted above arbitrary thresholds,
even depending on the prime. -/
lemma covering (hpnt : PrimeEstimate.Result) {N } (f : Fin N → ℝ)
    {g } (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A <| t + f i) :
    ∃ C > 0, ∀ R , ∃ p , R ≤ log p.val ∧
      ∃ m : ℕ, m ≤ C * log p.val ∧
      ∀ B , ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p fun i => logBand hg <| t i := by
  let d := g / 8
  have hd : 0 < d
  positivity
  use 1/d + 1
  constructor
  positivity
  intro R
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max ..) f A h hd
  have hL  := le_trans (le_max_right ..) hp
  have hL'  := zero_lt_one.trans_le hL
  let m := ⌊log p.val / d⌋₊ + 1
  use p, le_trans (le_max_left ..) hp, m
  constructor
  rw [add_mul, one_div_mul_eq_div]
  simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht ha ht' using fun i : Fin m => hc B <| i.val * d - g/2
  use t, fun i => ⟨ht i, ha i⟩
  intro u hu
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  simp at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr <| Nat.le_floor <| hn.trans
    <| div_le_div_of_nonneg_right hk.2.le hd.le⟩
  obtain ⟨j, hj⟩ := ht' i
  use i, k + j
  have hpos := mul_pos (zpow_pos (prime_pos p) <| k+j) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow]
  grind
end OAI.NumberTheory.Beal.NeutralSubstitution
