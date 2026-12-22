module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski
public import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget

import Mathlib.Algebra.FiniteSupport.Basic
import OAI.Arithmetic
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.WeightedSum
import OAI.NumberTheory.Transcendence.Arith.Place.Product

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

section

/-! ### Local conditions on rows -/

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

section mean

/-- A function supported at finite places in `S`. -/
def finitePart (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0

lemma finitePart_mean (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) :
    HasMean (finitePart S f) (∑ v ∈ S, v.place.weight * f v) := by
  have hl : Light (finitePart S f) := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  refine ⟨hl, ?_⟩
  have hs : Function.HasFiniteSupport (fun v => v.weight * finitePart S f v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp only [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · exact fun v hv => by_contra fun h => hv (by simp [show v ∉ S from h])

/-- A function supported over `P`. -/
def primePart (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0

variable (K) in
lemma primePart_mean (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    HasMean (primePart (K := K) P f) (∑ p ∈ P, f p) := by
  rw [← Weighted.sum_overPrimes K P f]
  convert finitePart_mean (Weighted.overPrimes K P) (fun v => f v.resPrime) using 1
  funext v
  cases v <;> simp [finitePart, primePart]

/-- Large denominator places avoid any exceptional set. -/
lemma denominators_eventually (I : Band) {Q : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v, v.resPrime ∈ denominators I D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp h).image (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := denominators_large I (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))

end mean

/-- Flag coefficient budgets (in log units). -/
def flagRate (F : Flag) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

def flagBox (F : Flag) (D : Band) : Box K := ⟨fun i j => (F.mat i j : K), flagRate F D⟩

omit [NumberField K] in
lemma flagBox_det (F : Flag) (D : Band) : (flagBox (K := K) F D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast (R := K)) F.det

lemma flagBox_unit (F : Flag) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

omit [NumberField K] in
lemma flagBox_vol (F : Flag) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : Flag} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) : (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) : v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) : v.abv (F.cross x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.cross x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    -- The first row pairs to zero with itself, and the second pairs to det F.
    rw [mul_add, mul_add, add_sub_add_comm, mul_left_comm _ (c 0), mul_left_comm _ (c 0),
      mul_comm _ (F.mat 0 0 : K), sub_self, zero_add, mul_left_comm _ (c 1),
      mul_left_comm _ (c 1), ← mul_sub, hd, mul_one]
  rw [this]
  exact hc 1

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))

/-- Local permitted row at a denominator place. -/
def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.L (s.slot (φ v)) i + b i

lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) : Loose s φ v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩

lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Input K} {φ} (hx : Loose s φ v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  refine hx.elim fun a err => err.elim fun b bounds => ?_
  have ha := bounds.1
  have hb := bounds.2.1
  rw [bounds.2.2 i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · simpa [map_mul] using (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos _).le)

lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s φ v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ, v.abv (s.L (s.slot τ) i) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one (by rw [s.slot_eq]; exact (map_ne_zero _).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => (s.L (s.slot (φ v)) j : K), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (φ v)
  · refine Fin.forall_fin_two.mpr
      ⟨⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩, ⟨1, by simp [B]⟩⟩
    simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]

variable (S : Finset (FinPlace K)) (D : Band)

/-- The local requirements on an auxiliary row at a finite place. -/
structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ denominators s.band D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s φ v x

/-- The requirements, with discount `d` at infinity. -/
structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x

variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (denominators_anti _ hD he))
    loose := (h.fin v).loose }

def denRate : Place K → ℝ := primePart (denominators s.band D) (fun p => 2 * log p.val)

lemma denRate_mean : HasMean (denRate s D) (2 * denLog s.band D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _

lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos _).le
  · exact le_rfl

variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · simpa [exp_zero] using h.integral hv ‹_› _

def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)

def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)

lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _

lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog s.band D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.band (hns.and (eventually_loose_box s φ))
  refine ⟨C, B, fun D hD d hd => ?_⟩
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ denominators s.band D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ denominators s.band D
    · have data := hB D hD v hp
      have hn : v ∉ S := data.1
      refine data.2.elim fun F box => ?_
      have hu := box.1
      have he := box.2.1
      have hv := box.2.2.1
      have hl := box.2.2.2
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox (s.flag v) D, flagBox_unit .., by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ _ hi⟩
  -- One choice of boxes has all five properties, including finite support.
  choose F specs using h
  have hu v := (specs v).1
  have he v := (specs v).2.1
  have hv v := (specs v).2.2.1
  have hs v := (specs v).2.2.2.1
  have hl v := (specs v).2.2.2.2
  obtain ⟨x, row⟩ := hC F
    ((hns.and ((Weighted.finite_preimage _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, row.1, fun v i => (row.2.2 v i).trans (exp_le_exp.mpr hd),
    fun v => hl v _ (row.2.1 v)⟩

open scoped Topology

/-- For any discount strictly below the width, we get an auxiliary row on
every sufficiently narrow and high band. -/
lemma admits_one (hpnt : PrimeEstimate.Result) {d : ℝ} (hd : d < s.band.width) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * (1 / s.band.lo - exp g / s.band.hi) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa [Band.width, neg_mul, mul_div_cancel_left₀] using neg_lt_neg hd
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.band.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit hpnt s.band hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  -- Normalize the bound by the lower endpoint. The flag cost depends only on g.
  rw [← div_le_div_iff_of_pos_right (exp_pos t), logBand_lo, logBand_hi, sub_div,
    div_right_comm _ 2, add_div, mul_div_assoc, mul_div_right_comm (_ - _), sub_div,
    div_self (exp_pos t).ne', mul_div_cancel_right₀ _ (exp_pos t).ne', neg_mul, neg_div,
    mul_div_right_comm _ d, mul_div_cancel_right₀ _ (exp_pos t).ne', ← neg_mul]
  exact ht

end

section

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology

/-- The projective row height is the weighted sum of local log sup norms. -/
def rowHeight (x : Row K) : ℝ := mean fun v : Place K => log (v.abvMax x)

private lemma rowMean {x : Row K} (hx : x ≠ 0) :
    HasMean (fun v : Place K => log (v.abvMax x)) (rowHeight x) := by
  refine ⟨light_iff_eventually.mpr ?_, rfl⟩
  filter_upwards [Place.eventually_abvMax (Set.finite_range _) hx] with v hv
  rw [hv, log_one]

private lemma rowHeight_nonneg {x : Row K} (hx : x ≠ 0) : 0 ≤ rowHeight x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (hasMean_log (x i)).le (rowMean hx) fun v =>
    log_le_log (v.abv.pos hi) (v.le_abvMax (Set.finite_range x) i)

private lemma rowHeight_smul {a : K} {x : Row K} (ha : a ≠ 0) (hx : x ≠ 0) :
    rowHeight (a • x) = rowHeight x := by
  rw [← zero_add (rowHeight x), ← ((hasMean_log a).add (rowMean hx)).eq, rowHeight, mean, mean]
  refine finsum_congr fun v => congrArg (v.weight * ·) ?_
  rw [← log_mul (v.abv.pos ha).ne' (v.abvMax_pos (Set.finite_range _) hx).ne']
  simp only [Place.abvMax, Pi.smul_apply, smul_eq_mul, map_mul,
    Real.mul_iSup_of_nonneg (v.abv.nonneg a)]

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {D : Band} {x : Row K}

/-- Combining bounds at flagged places with the other row bounds. -/
lemma Admits.height_estimate (hx : Admits s φ S d D x)
    (f : FinPlace K → ℝ) (hf : ∀ v ∈ S, log (v.place.abvMax x) ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.band D + ∑ v ∈ S, v.place.weight * f v := by
  refine (rowMean hx.ne).le (((hasMean_arch _).add (denRate_mean s D)).add (finitePart_mean S f)) ?_
  rintro (v | v)
  · simp only [arch, denRate, primePart, finitePart, Place.isInf_inf, ↓reduceIte, add_zero]
    exact (log_le_iff_le_exp (Place.abvMax_pos _ (Set.finite_range _) hx.ne)).mpr
      (Place.abvMax_le _ (exp_pos _).le (hx.small v))
  · rw [arch_eq_zero (by simp), zero_add, finitePart]
    split
    · exact (hf _ ‹_›).trans (le_add_of_nonneg_left (denRate_nonneg s D v))
    · rw [add_zero]
      exact (log_le_iff_le_exp (Place.abvMax_pos _ (Set.finite_range _) hx.ne)).mpr
        (Place.abvMax_le _ (exp_pos _).le ((hx.fin v).bound ‹_›))

lemma Admits.flag_sup (hx : Admits s φ S d D x) (v) (hv : v ∈ S) :
    log (v.place.abvMax x) ≤ D.lo * ((s.flag v).w / 2) :=
  (log_le_iff_le_exp (Place.abvMax_pos _ (Set.finite_range _) hx.ne)).mpr
    (Place.abvMax_le _ (exp_pos _).le (flagBox_bound ((hx.fin v).flag hv)))

lemma Admits.rowHeight_upper (hx : Admits s φ S d D x) (hd : 0 ≤ d)
    (hden : denLog s.band D ≤ D.lo * s.band.width) :
    rowHeight x ≤ D.lo * (2 * s.band.width + flagTotal s S) := by
  refine (hx.height_estimate _ hx.flag_sup).trans ?_
  rw [mul_add, flagTotal, Finset.mul_sum]
  apply add_le_add
  · rw [mul_left_comm D.lo]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr D.hi_pos.le) hd)).trans (mul_le_mul_of_nonneg_left hden zero_le_two)
  · exact Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le

/-- The height controls local proximity to any fixed flag not on the row's line. -/
lemma height_controls_cross (F : Flag) (v : FinPlace K) :
    ∃ C ≥ 0, ∀ x : Row K, F.cross x ≠ 0 →
      log (v.place.abvMax x) ≤
        log (v.abv (F.cross x)) + (rowHeight x + C) / v.place.weight := by
  let C := log (‖F.α 0‖ + ‖F.α 1‖)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hne : x ≠ 0 := by rintro rfl; simp [Flag.cross] at hx
  let g (w : Place K) := log (w.abvMax x) + arch w C - log (w.abv (F.cross x))
  have hg : HasMean g (rowHeight x + C - 0) :=
    ((rowMean hne).add (hasMean_arch C)).sub (hasMean_log _)
  have h : v.place.weight * g v.place ≤ rowHeight x + C - 0 := by
    rw [← hg.eq, mean_place]
    refine single_le_finsum _ (hg.light.hasFiniteSupport.mul_right _) fun w =>
      mul_nonneg w.weight_pos.le (sub_nonneg.mpr ?_)
    rw [log_le_iff_le_exp (w.abv.pos hx), exp_add, exp_log (w.abvMax_pos (Set.finite_range _) hne)]
    have hb (i : Fin 2) := w.le_abvMax (Set.finite_range x) i
    cases w with
    | fin u =>
      rw [arch_eq_zero (by simp), exp_zero, mul_one]
      exact (F.abv_cross_le u x).trans (max_le (hb 0) (hb 1))
    | inf u =>
      rw [arch_eq (by simp), mul_comm _ (exp C), Flag.cross, sub_eq_add_neg]
      refine ((Place.inf u).abv.add_le ..).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log (‖F.α 0‖ + ‖F.α 1‖))
          ((Place.inf u).abvMax_pos (Set.finite_range _) hne).le))
      rw [map_neg_eq_map, map_mul, map_mul, add_mul]
      have hi (i : Fin 2) : (Place.inf u).abv (F.α i : K) = ‖F.α i‖ := u.map_intCast _
      rw [hi, hi]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb 1) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hb 0) (norm_nonneg _))
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  simpa [g, arch, mul_comm]
    using h.trans (by rw [sub_zero]; exact add_le_add le_rfl (le_max_left C 0))

private def signed (F : Flag) (x : Row K) : ℝ :=
  if F.cross x = 0 then -F.w/2 else F.w/2

variable (s φ S)

/-- Stability gives coercivity of the height. -/
lemma rowHeight_lower (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∃ ρ > s.band.width, ∃ C : ℝ, ∀ {d : ℝ} {D : Band} {x}, Admits s φ S d D x →
      0 ≤ d → denLog s.band D ≤ D.lo * s.band.width →
      D.lo * (ρ + d - 2 * s.band.width) ≤ S.card * rowHeight x + C := by
  obtain ⟨ρ, stability⟩ := s.stable
  have hr := stability.1
  have hr' := stability.2
  choose C hc hc' using (fun v => height_controls_cross (s.flag v) v)
  refine ⟨ρ, hr, ∑ v ∈ S, C v, ?_⟩
  intro d D x hx hd hden
  have hrx : ρ ≤ ∑ v ∈ S, v.place.weight * signed (s.flag v) x := by
    refine (hr' x hx.ne).trans ?_
    refine (finsum_eq_sum_of_support_subset (fun v => v.place.weight * signed (s.flag v) x) ?_).le
    exact fun v hv => by_contra fun h => hv (by simp [signed, hS v h])
  let f (v : FinPlace K) := -D.lo * signed (s.flag v) x + (rowHeight x + C v) / v.place.weight
  have hn := rowHeight_nonneg hx.ne
  have hh := hx.height_estimate f (by
    intro v hv
    dsimp only [f, signed]
    split
    · rw [neg_div, neg_mul_neg]
      refine (hx.flag_sup v hv).trans (le_add_of_nonneg_right ?_)
      exact div_nonneg (add_nonneg hn (hc v)) v.place.weight_pos.le
    · rename_i hne
      refine (hc' v x hne).trans (add_le_add_left ?_ _)
      refine ((log_le_iff_le_exp (v.abv.pos hne)).mpr (flagBox_cross ((hx.fin v).flag hv))).trans ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le)
        (div_nonneg (s.flag v).w_nonneg zero_le_two))
  have hfv (v : FinPlace K) :
      v.place.weight * f v =
        -D.lo * (v.place.weight * signed (s.flag v) x) + (rowHeight x + C v) := by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ v.place.weight_pos.ne', mul_left_comm]
  simp only [hfv, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  linarith_grobner only [hh, hn, hden, mul_le_mul_of_nonneg_left hrx D.pos.le,
    mul_le_mul_of_nonneg_right D.lt.le hd]

/-- A good band: there is a basis of admissible rows. -/
def HasBasis (d : ℝ) (D : Band) : Prop :=
  ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, Admits s φ S d D (b i)

variable {s φ S} in
lemma hasBasis_of_ne {y : Row K} (hx : Admits s φ S d D x) (hy : Admits s φ S d D y)
    (hne : rowHeight x ≠ rowHeight y) : HasBasis s φ S d D := by
  have h : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact hne (rowHeight_smul ha hx.ne).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [Row]), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact Fin.forall_fin_two.mpr ⟨hx, hy⟩

variable {s φ S} in
private lemma overlap {y : Row K} (hd : 0 ≤ d) {g : ℝ} (hg : 0 < g) {b : ℝ} (hb : 0 < b)
    (hbg : g + g = b) {t : ℝ} (hx : Admits s φ S d (logBand hb t) x)
    (hy : Admits s φ S d (logBand hb (t+g)) y) (hne : rowHeight x ≠ rowHeight y) :
    HasBasis s φ S d (logBand hg (t+g)) := by
  apply hasBasis_of_ne (hx.restrict hd _) (hy.restrict hd _) hne
  all_goals
    simp only [Band.le_iff, logBand_lo, logBand_hi, ← exp_add, exp_le_exp]
  · refine ⟨le_add_of_nonneg_right hg.le, ?_⟩
    rw [add_left_comm g t, hbg, add_comm]
  · exact ⟨le_rfl, add_le_add_left ((le_add_of_nonneg_right hg.le).trans_eq hbg) _⟩

lemma hasBasis_often (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ (g : ℝ) (hg : 0 < g), ∃ (N : ℕ) (offset : Fin N → ℝ),
        ∀ᶠ t in atTop, ∃ i, HasBasis s φ S d (logBand hg (t + offset i)) := by
  obtain ⟨ρ, hr, C, hL⟩ := rowHeight_lower s φ S hS
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show 2 * s.band.width - ρ < s.band.width by
        rw [sub_lt_iff_lt_add, two_mul]
        exact add_lt_add_right hr _))]
    with d hd hd₀ hd'
  change 0 < d at hd₀
  change 2 * s.band.width - ρ < d at hd'
  let a := ρ + d - 2 * s.band.width
  have ha : 0 < a := sub_pos.mpr (sub_lt_iff_lt_add'.mp hd')
  obtain ⟨b, hb, hb', had⟩ : ∃ b : ℝ, ∃ hb : 0 < b, b < s.band.len ∧
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hb t) x := by
    obtain ⟨b, hb, hb'⟩ := ((admits_one s φ S hpnt hd).and
      (show ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Set.Ioo 0 s.band.len from
        Ioo_mem_nhdsGT s.band.len_pos)).exists
    exact ⟨b, hb'.1, hb'.2, hb _⟩
  let g := b / 2
  have hg : 0 < g := half_pos hb
  have hden : ∀ᶠ t in atTop, denLog s.band (logBand hb t) ≤ (logBand hb t).lo * s.band.width := by
    have hlt : 1 / s.band.lo - exp b / s.band.hi < s.band.width := by
      simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
      exact one_lt_exp_iff.mpr hb
    filter_upwards [(denLog_limit hpnt s.band hb hb').eventually_le_const hlt] with t ht
    exact (div_le_iff₀' (exp_pos _)).mp ht
  let U := S.card * (2 * s.band.width + flagTotal s S) + |C|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U < exp (N * g) * a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop U)).exists
  refine ⟨g, hg, N, fun i => i.val * g + g, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (had.and hden)
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht ht'
  let t' (n : ℕ) := t + n * g
  have ht₁ n := ht₀ (t' n) (ht.trans (le_add_of_nonneg_right (by positivity)))
  choose x hx using (fun n => (ht₁ n).1)
  by_contra! hbad
  -- If every overlap failed, adjacent rows would all have equal height.
  have heq (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (Nat.le_of_succ_le hn)).trans
      by_contra hne
      have hn' : t' (n+1) = t' n + g := by simp [t', add_mul, add_assoc]
      have hy := hx (n+1)
      rw [hn'] at hy
      apply hbad ⟨n, hn⟩
      simpa only [t', add_assoc] using overlap hd₀.le hg hb (add_halves _) (hx n) hy hne
  -- Compare the first upper bound with the exponentially growing lower bound.
  have hhi := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
  apply (mul_lt_mul_of_pos_left hN (exp_pos t)).not_ge
  calc
    _ = (logBand hb (t' N)).lo * a := by rw [← mul_assoc, ← exp_add]; rfl
    _ ≤ S.card * rowHeight (x N) + C := hL (hx N) hd₀.le (ht₁ N).2
    _ ≤ S.card * ((logBand hb (t' 0)).lo * (2 * s.band.width + flagTotal s S)) +
        exp t * |C| := by
      rw [← heq N le_rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity))
        ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht')))
    _ = exp t * U := by simp [U, t', mul_add, mul_left_comm]

end

/-! ### Choosing auxiliary bands -/

open Spectral
open scoped Topology

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- Auxiliary bands and rows for discount `d`, covering a period. -/
structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Fin m → Band
  cover : Covers p D
  χ : Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ i j, Admits s φ S d (D i) (χ i j)

theorem auxiliary (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.band.width, ∃ z : ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s φ S d p m,
          (∀ i, B ≤ (a.D i).lo) ∧ (∀ i, (a.D i).lo / (a.D i).hi = z) := by
  filter_upwards [hasBasis_often s φ S hpnt hS] with d hd
  refine hd.elim fun g good => good.elim fun hg windows => ?_
  refine windows.elim fun N shifts => shifts.elim fun f hf => ?_
  refine (covering hpnt f hg (fun t => HasBasis s φ S d (logBand hg t)) hf).elim
    fun C cover => ?_
  refine ⟨(exp g)⁻¹, C, cover.1, fun R => ?_⟩
  refine (cover.2 R).elim fun p family => family.2.elim fun m slots => ?_
  refine ⟨p, family.1, m, slots.1, fun B => ?_⟩
  refine (slots.2 B).elim fun t bands => ?_
  have ht := bands.1
  have hc := bands.2
  choose χ hχ using (fun i => (ht i).2)
  refine ⟨⟨_, hc, χ, hχ⟩, fun i => (ht i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)), fun i => ?_⟩
  change exp _ / (exp g * exp (t i)) = _
  rw [← div_div, div_right_comm, div_self (exp_pos _).ne', one_div]

end OAI.NumberTheory.Beal.NeutralSubstitution
