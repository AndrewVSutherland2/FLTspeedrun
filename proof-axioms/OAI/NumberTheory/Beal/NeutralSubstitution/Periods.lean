module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real Filter
open scoped Topology

section

/-- Denominator primes. -/
def denominators (I D : Band) : Finset Nat.Primes :=
  PrimeEstimate.primes (log (D.lo / I.lo)) \ PrimeEstimate.primes (log (D.hi / I.hi))

/-- Sum of logs of denominator primes. -/
def denLog (I D : Band) : ℝ := ∑ p ∈ denominators I D, log p.val

variable {I D : Band} {p : Nat.Primes}

lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_one_lt p)

lemma prime_log_pos (p : Nat.Primes) : 0 < log p.val := log_pos (prime_one_lt p)

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩

lemma denominators_anti (I : Band) : Antitone (denominators I) := by
  intro D D' h p hp
  exact mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩

lemma denominators_large (I : Band) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨A * I.hi, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩

variable (h : PrimeEstimate.Result)
include h

private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), log p.val) / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨exp t, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) (one_lt_exp_iff.mpr hg)⟩

omit h in
@[simp] lemma logBand_lo {g : ℝ} (hg : 0 < g) (t : ℝ) : (logBand hg t).lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g : ℝ} (hg : 0 < g) (t : ℝ) : (logBand hg t).hi = exp g * exp t := rfl

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (a * exp t)), log p.val) / exp t)
      atTop (𝓝 a) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  simpa only [Function.comp_def, one_mul, mul_comm a (exp _), ← div_div,
    div_mul_cancel₀ _ ha.ne'] using hh

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop (𝓝 (1 / I.lo - exp g / I.hi)) := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denLog, denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

lemma denominators_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ denominators I D, log p.val / p.val) ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((theta_limit h).eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, fun D hD => ?_⟩
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    _ ≤ ∑ p ∈ denominators I D, log p.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos p)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ => (prime_log_pos p).le)).trans h'
    _ = _ := by field_simp

end

/-! ### Periods and coverings -/

/-- Two phases agree to within `δ`, modulo `L`. -/
private def Close (δ L x y : ℝ) : Prop := ∃ n : ℤ, |x - y - n * L| ≤ δ

private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.mertens
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) < δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_lt_const (half_pos hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))
  -- By the pigeonhole principle some multiple of `M + 1` is close to all the lattices.
  obtain ⟨n, hn, hMn⟩ : ∃ n : ℕ, (∀ i, ∃ z : ℤ, |(n : ℝ) - z * L i| ≤ δ/2) ∧ M ≤ n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, L i / (δ/2))
    have hN0 : (0:ℝ) < N :=
      (Finset.sum_nonneg fun i _ => (div_pos (hL i) (half_pos hδ)).le).trans_lt hN
    let y (k : ℕ) (i : ι) : ℝ := (k * (M + 1) : ℕ) / L i
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite
      fun (k : ℕ) (i : ι) => (⟨⌊Int.fract (y k i) * N⌋₊, by
        refine (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hN0.le)).2 ?_
        exact mul_lt_of_lt_one_left hN0 (Int.fract_lt_one _)⟩ : Fin N)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm h.symm (hab.lt_or_gt.resolve_left hlt)
    refine ⟨(b - a) * (M + 1), fun i => ⟨⌊y b i⌋ - ⌊y a i⌋, ?_⟩,
      (Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hlt))⟩
    have h1 : ⌊Int.fract (y a i) * N⌋₊ = ⌊Int.fract (y b i) * N⌋₊ :=
      congrArg Fin.val (congrFun h i)
    have hp (k) : 0 ≤ Int.fract (y k i) * N := mul_nonneg (Int.fract_nonneg _) hN0.le
    have h2 := (Nat.floor_eq_iff (hp a)).1 h1
    have h3 := (Nat.floor_eq_iff (hp b)).1 rfl
    have hi : L i / (δ/2) < N := (Finset.single_le_sum
      (fun i _ => (div_pos (hL i) (half_pos hδ)).le) (Finset.mem_univ i)).trans_lt hN
    have h4 : |(Int.fract (y b i) - Int.fract (y a i)) * N| ≤ 1 :=
      abs_le.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
    rw [abs_mul, abs_of_pos hN0, ← le_div_iff₀ hN0] at h4
    have e : (((b - a) * (M + 1) : ℕ) : ℝ) - ((⌊y b i⌋ - ⌊y a i⌋ : ℤ) : ℝ) * L i =
        (Int.fract (y b i) - Int.fract (y a i)) * L i := by
      simp only [Int.fract, y]
      push_cast [Nat.cast_sub hlt.le]
      field_simp [(hL i).ne']
      ring
    rw [e, abs_mul, abs_of_pos (hL i)]
    rw [div_lt_iff₀ (half_pos hδ)] at hi
    refine (mul_le_mul_of_nonneg_right h4 (hL i).le).trans ?_
    rw [one_div, inv_mul_le_iff₀ hN0]
    exact hi.le
  obtain ⟨h, he, hR⟩ := hM n hMn
  -- The interval has more length than the Mertens error, so it contains a prime.
  let x := (n : ℝ) + d
  obtain ⟨p,hp,hp'⟩ : ∃ p : Nat.Primes, x < log p.val ∧ log p.val < x + δ/2 := by
    by_contra! empty
    have bound := h (x + δ/2) (le_add_of_nonneg_right (half_pos hδ).le) ∅
      (fun p lo hi => (hi.not_ge (empty p lo)).elim) (by simp)
    rw [Finset.sum_empty, zero_sub, add_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)] at bound
    exact he.not_ge bound
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  -- Split the error equally between the prime interval and the recurrence.
  obtain ⟨z, hi⟩ := hn i
  refine ⟨z, ?_⟩
  have err : |log p.val - (n + d)| ≤ δ/2 := by
    rw [abs_of_pos (sub_pos.mpr hp), sub_le_iff_le_add']
    exact hp'.le
  rw [← sub_add_sub_cancel (log p.val - d) (n : ℝ), sub_sub, add_comm d]
  exact (abs_add_le _ _).trans ((add_le_add err hi).trans_eq (add_halves _))

private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  refine ⟨_, hlo, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd).mp hlo)),
    sub_le_iff_le_add']
  simpa only [add_mul, one_mul] using ((div_lt_iff₀ hd).mp hhi).le

private lemma tune {d δ L y t x D : ℝ} {n : ℕ} (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) : Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; grobner
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      rw [show (3 : ℝ) = 2 + 1 by norm_num, add_mul, one_mul, two_mul]
      exact add_le_add (add_le_add hk
        ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)).trans hδ)) hn

private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    refine (ih hd).elim fun P family => family.2.elim fun T fixed => ?_
    have hP := family.1
    have hT := fixed.1
    have hc := fixed.2
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    refine (hc (fun i => y i.succ - t)).elim fun x bounds => ?_
    have hx := bounds.1
    have hxy := bounds.2
    refine (mesh hx.1 hd).elim fun n step => ?_
    have hn := step.1
    have hn' := step.2
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      add_le_add hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      rw [add_mul, add_assoc, add_sub_cancel_left, sub_self, abs_zero]
      exact hε.le
    · intro i
      have hε' : 3 * d = ε := mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)
      simpa only [hε'] using tune (hxy i) (hq' i) hδ hn'

/-- If finitely many translates cover a tail, we can find a period
(log of a large prime) for which every phase is approximated arbitrarily far out. -/
private lemma dense_period (hpnt : PrimeEstimate.Result) (R : ℝ) {N : ℕ} (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y : ℝ, ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  refine (approx_crt hpnt R N hε).elim fun P family => family.2.elim fun T fixed => ?_
  have hP := family.1
  have hc := fixed.2
  by_contra! hbad
  choose B y hy using (fun i => hbad _ (hP i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and ht)
  refine (hc (fun i => y i - f i - t)).elim fun x bounds => ?_
  have hx := bounds.1
  have hxy := bounds.2
  have atShift := ht (t + x) (le_add_of_nonneg_right hx.1)
  have hb := atShift.2
  obtain ⟨i, hi⟩ := atShift.1
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  refine ⟨k, ?_⟩
  rw [add_comm t x, ← sub_sub_eq_add_sub (x+t) (y i), ← sub_sub_eq_add_sub x _ t]
  exact hk

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i

lemma Covers.scale {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : Covers p D) {c : ℝ} (hc : 0 < c) : Covers p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

/-- Given a band predicate satisfied syndetically at infinity, for bands
of constant log-frequency width, select a cover by controlled number of
such bands. Their frequencies may be shifted above arbitrary thresholds,
even depending on the prime. -/
lemma covering (hpnt : PrimeEstimate.Result) {N : ℕ} (f : Fin N → ℝ)
    {g : ℝ} (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p (fun i => logBand hg (t i)) := by
  let d := g / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max R 1) f A h hd
  let L := log p.val
  have hL : 1 ≤ L := le_trans (le_max_right ..) hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht using (fun i : Fin m => hc B ((i.val : ℝ) * d - g/2))
  refine ⟨t, fun i => ⟨(ht i).1, (ht i).2.1⟩, fun u hu => ?_⟩
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j, hj⟩ := (ht i).2.2
  refine ⟨i, k + j, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) (k+j)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_add]
  -- Each approximation contributes at most g/8, leaving a strict margin.
  change |t i - (n * d - g/2) - j * L| ≤ d at hj
  rw [add_mul]
  obtain ⟨ha, hb⟩ := abs_le.mp hj
  obtain ⟨hc, hd⟩ := abs_le.mp hn'
  change t i ≤ k * L + j * L + log u ∧ k * L + j * L + log u < g + t i
  unfold d at *
  constructor
  · linarith_grobner only [hb, hd, hg]
  · linarith_grobner only [ha, hc, hg]

end OAI.NumberTheory.Beal.NeutralSubstitution
