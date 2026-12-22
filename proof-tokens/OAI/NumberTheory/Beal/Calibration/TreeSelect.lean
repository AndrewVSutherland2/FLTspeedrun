-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Calibration.TaperThermal
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Calibration.MoveCosts
import OAI.NumberTheory.Beal.Calibration.TreeValidity
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Spectral WindowPrice NumberField Filter
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K]
/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def Taper (s : Input K)
    (cost : ∀ {X } [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ)  :=
  ∃ m , m ≠ 0 ∧
  ∀ᶠ g  in atTop, ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q } {A } [Fintype A] [Nonempty A] (S : State s q A)
      {ε U t }, ε ≤ 1 → S.Regular g ε → (∃ n , (D : 𝓞 K) ∣ S.P.stage.δ ^ n) →
      0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + 2 * Module.finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom
end OAI.NumberTheory.Beal.Calibration
end

noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ) {N } [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  have hp := O.pf_single v hk <| (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  rw [(by
    simp  [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero] : R.fee =
      S.oldMarks.fee)] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc _, div_mul_cancel₀ _ p.ne']
  linear_combination hp + ((O.W_transfer v hk).le (.cost R) (.add (.cost _) <| .const _)
      fun L => thermal S L h hq hm hv hδ hN hd) + O.dom v hk ((Test.all_add ..).mpr ⟨S.marks_pure,
        (S.taps_taps a).pure⟩)
end Taper

open Taper
theorem taper s : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := exists_aux s
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n <| Module.finrank ℚ K, Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero <| D^2 := ⟨pow_ne_zero _ hD⟩
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have hi : a.h i ∈ Set.Icc 0 _ :=
    Set.Icc_subset_Icc le_rfl hU <| Act.pure_h_mem s ht htU i
  constructor <;> rates [hr.d_bounds x]
  have est := cold O S (g.r_pos _) hr.q_pos hr.top_pos.le hv (by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ <| (Nat.cast_dvd_cast hp).trans hn) (pow_dvd_pow_of_dvd hp 2) hd
  dsimp  [gain] at est
  linear_combination est + (by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta, hold S hr hε] : waste S.P.angle s.band (Module.finrank ℚ K) H
      S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000))
end OAI.NumberTheory.Beal.Calibration

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
section
variable {A : Type}
open Filter OAI.NumberTheory.Transcendence.Arith
/-- Sharp selection target. -/
def Selection (s : Input K) (C : TestPrice K)  :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ ε, 0 < ε →
    ∀ᶠ g  in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base

variable {U t : ℝ}
def gap (s : Input K) (t : ℝ) (v : FinPlace K)  :=
  finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v)

section Algebra
variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}
/-- Rebate-adjusted cost of new markers. -/
def markers (S : State s q A) (t : ℝ)  :=
  2 * finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - t)

/-- Predicted increment for the pure move. -/
def target (S : State s q A) (U t : ℝ)  :=
  S.b * (Fintype.card (XCoord s.m) * U + 2 * t) +
  (U-t) * finrank ℚ K * s.j + markers S t

theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) T m (hD : D^2 ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol <| -2 * log D)
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7) (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  unfold target
  linear_combination 2*h.lower + pol S U t T m _ _ ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd + hn + hp + htaper + 4*he +
      (g.r_strictMono.monotone <| by decide : g.r (-10000) ≤ g.r (-1500))

theorem pure_charge htu (V : (Act.pure s U t).Vol <| -2 * log D)
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) : (Move.pure htu V).charge S = target S U t := by
  simp only [target, markers, Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) (he : g.r (-1500) ≤ ε / 7)
    w ht (V : (Act.pure s U <| t - w).Vol <| -2 * log D)
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j) (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U <| t - w) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest ..) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination hh + hl + 2*he + (g.r_pos _).le

theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) htu
    (V : (Act.pure s U t).Vol <| -2 * log D) (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g) (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps <| .pure s U t) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps <| .pure ..) ≤ _ at hh
  linear_combination hh + hl + hg

theorem idle (h : Sharp S C D g ε base) (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  rw [(by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, Act.idle_pred]
    simp [Act.idle] : (Move.idle ..).charge S = 0)] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination hh + hl + 7*he + 5*(g.r_pos _).le

theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) (he : g.r (-1500) ≤ ε / 7)
    v ht htu
    (V : (Act.mix s U t v).Vol <| -2 * log D)
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g) (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps <| .mix s U t v) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7
  simp only [target, markers, gap, Move.charge, Move.mix, Act.mix_h_sum, ite_true]
  linear_combination hp
  constructor
  have hh := h.upper _ hm
  change S.cost C (S.mixTest ..) ≤ _ at hh
  linear_combination hh + hv + hl + he
  have hh := h.bare _ hm rfl
  change S.cost C (S.taps <| .mix ..) ≤ _ at hh
  linear_combination hh + hv + hl + hg
end Algebra

theorem multiple {P : ℕ → Prop} {m } (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    <| (eventually_gt_atTop 1).and <| ((tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually <| eventually_ge_atTop 1).and h
  use m*d
  constructor
  exact dvd_mul_right ..
  exact hd _ <| Nat.le_mul_of_pos_left _ hm

theorem calibration_of_selection (sel : Selection s C) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht  := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r <| -500
  have he : 0 < ε / 7
  positivity
  -- Choose a negative move and a taper modulus; then the width step.
  obtain ⟨T,hT⟩ := GS.exists_neg s U t _ htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      (Nat.mul_pos hM <| Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos)
      <| eventually_all.mpr fun v : ↥small => GS.eventually_mix s v U t _ (h₁ v) (h₂ v) he
  choose V hV using hMix
  obtain ⟨N,hN⟩ := hT _
  obtain ⟨P,hP⟩ := GS.exists_pure s U t htu.le _
  obtain ⟨B,hB⟩ := GS.exists_pure s U _ hw _
  -- All required moves are fixed before g.
  filter_upwards [sel D hD1 hDl ε <| r.r_pos _, htap, Rate.small he, Rate.big_r U,
    (Move.idle s D).small_eventually, (Move.neg N).small_eventually,
    (Move.pure htu.le P).small_eventually, (Move.pure hw B).small_eventually,
    Rate.big_r <| 5 * (ε / 7),
    eventually_all.mpr fun v : ↥small =>
      (Move.mix _ _ <| V v).small_eventually.and
       <| Rate.big_r <| gap s t v + 6 * (ε / 7)]
    with g hs htap' he' hU i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone <| by decide).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd  := (dvd_mul_left ..).trans hD
  obtain ⟨q,A,f,ne,S,base,h⟩ := hs
  use q, A, f, ne, S, D^2, hpos, dvd_pow ((dvd_mul_right ..).trans hD) <| by decide
  -- Match the polar lower bound with markers using tapering.
  have hl := lower h pol T _ hpos.ne' (dvd_pow hdvd <| by decide) ht htu.le (by rates)
    (htap' p hp dvd_rfl S (r.r_zero ▸ r.r_strictMono.monotone (by decide)) h.toRegular
      (h.dvd_pow.imp fun _ => (Nat.cast_dvd_cast <| dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _
        <| by decide) _) hdvd).trans) ht htu.le
      <| hU.trans <| g.r_strictMono.monotone <| by decide)
    N hN n herr
  have hm := fun v : ↥small =>
    by
    apply mixed h hl herr v (h₁ v) (h₂ v) _ (hV v) (m v).1
    rates [(m v).2]
  use h.toRegular, minus h hl herr _ hw B hB b, fun v hv => (hm ⟨v,hv⟩).1, pureBare h hl htu.le P hP
    p' <| by rates, fun v hv => (hm ⟨v,hv⟩).2, idle h herr i
end

variable {A J : Type} {l : ℕ}
namespace Run
section Estimates
variable {x y : ℝ}
lemma level_r (hl : l ≤ g.n 10000) : l ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq <| g.cast_n _
lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  rw [show x = x - g.r _ + g.r 11000 by ring]
  constructor <;> rates

lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) : x ∈ Set.Icc 0 (g.r 600000) := by
  rw [show x = x - 2*y + 2*y by ring]
  constructor <;> rates

variable (r : Run s C D g ε)
lemma width_bounds {n } (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  have hn' := Nat.cast_le (α := ℝ) |>.mpr hn.2
  simp at hn'
  constructor <;> rates [Leaf.width_nonneg <| r.fam.leaf 0, r.good.width_zero,
    r.bounds.step, r.log_one]

lemma log_freq {a } (ha : 0 < a) :
    log (freq g l * a) = (g.r 10000 - l) * g.r 50000 + log a := by
  rw [freq, log_mul (exp_pos _).ne' ha.ne', log_exp]

include r
lemma band_lo (hl : l ≤ g.n 10000) : exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.pos]
  rates [r.bounds.band_lo]

lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band ..).hi_pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos]
  rates [r.bounds.band_hi]

omit r in
lemma separation {t } (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  linear_combination g.r 50000 * (by exact_mod_cast ht : (t:ℝ) + 1 ≤ l)

lemma band_apart {t } (ht : t < l) : (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band ..).hi_pos (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos, log_freq s.band.pos]
  have h : s.band.len ≤ g.r 50000
  rates [r.bounds.band_len]
  rw [s.band.len_eq] at h
  linear_combination h + separation  ht

lemma freq_bounds {t } (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp <| g.r 49000) (exp <| g.r 70000) := by
  constructor
  rw [freq, le_div_iff₀ <| exp_pos _, ← exp_add, ← le_log_iff_exp_le (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.pos]
  linear_combination separation  ht + (by rates : g.r 49000 + g.r 1 ≤ g.r 50000) + (abs_le.mp
    r.bounds.band_lo).1
  exact (div_le_self (band ..).pos.le <| one_le_exp <| mul_nonneg (sub_nonneg.mpr <| level_r hl)
    (g.r_pos _).le).trans <| (band ..).lt.le.trans r.band_hi
end Estimates

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]
lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  obtain ⟨tag,h,hi⟩ := hx.tags
  apply (Fintype.card_le_of_injective (fun j => (⟨_, (h j).1⟩, (x.f.reb j).slot.σ) : J → Fin l ×
    Gal(K/ℚ)) fun _ _ e =>
    hi <| congrArg (fun p  => ((p.1:ℕ),p.2)) e).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (mul_le_mul (level_r hx.level) r.bounds.degree (by positivity) <| by positivity).trans
  rates

variable [Nonempty A]
/-- Sweep hypotheses. -/
theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level <| hx.ix i
  base := by
    constructor
    exact sub_nonneg.mpr <| Finset.le_expect Finset.univ_nonempty
      fun i _ => (depth hx.level <| hx.h i).1
    exact (sub_le_self _ (g.r_pos _).le).trans <| Finset.expect_le Finset.univ_nonempty
      fun i _ => (depth hx.level <| hx.h i).2
  depth i := (depth hx.level <| hx.h i).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_lo <| ht.le.trans hx.level
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_hi 
  apart j k hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp  [data, (h j).2, (h k).2]
    rcases lt_trichotomy _ <| tag k with h | h | h
    exact .inr <| .inr <| r.band_apart h
    exact .inl ⟨congrArg _ h, fun e => hjk <| hi <| Prod.ext h e⟩
    exact .inr <| .inl <| r.band_apart h
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by simpa  [data,  hx.scale]
    using hx.sound.norm_sq ..
  total σ := by simpa  [data,  hx.scale] using hx.sound.total σ
  len σ i := length hx.level (hx.len ..)
    <| r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right ..⟩
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment

theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have .intro h h' := depth hx.level <| hx.h i
    use (g.r_pos _).le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room <| ix_step (hx.ix i.1) i.2).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    exact h ▸ r.freq_bounds ht hx.level

theorem Chosen.sharp (hx : r.Chosen l x) : Sharp (r.snap l x) C D g ε <| r.refPrice x where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    apply le_trans _ <| r.idle_lower x l hx.sound fun i => by rates [(depth hx.level <| hx.h i).2]
    apply sub_le_sub_left
    rates [r.bounds.letters]
  upper a ha := by
    apply (upper_exact a hx <| hx.toValid.child hx.room ha).trans
    apply add_le_add le_rfl
    rates [r.bounds.letters]
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    apply (bare_exact a hx hm hy hy.erase fun j i => (depth hy.level <| hy.rebate ..).2).trans
    have hh : (r.snap ..).h ≤ g.r _ :=
      Finset.expect_le Finset.univ_nonempty
        fun i _ => (Nat.cast_le.mpr <| hx.regular.count i).trans_eq <| g.cast_n _
    apply add_le_add le_rfl
    rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree]

theorem bottleneck (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s <| l+1, y ≤ x + τ := by
  by_contra! 
  have go l (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x
  induction l with
  | zero 
  | succ  => grind
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'

theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := bottleneck _ _ _ _ (⟨_,
    ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩ : ∃ y ∈ r.heights 0, -g.r _ ≤ y) (by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    apply hx.gap_le.trans_lt
    rates : ∀ y ∈ r.heights _, y < -g.r _ + g.n 10000 * g.r (-2000))
  exact ⟨_,A,f,ne,_,_,(.mk hx hl h : r.Chosen ..).sharp⟩
end Run

open Filter
theorem eventual_bounds (s : Input K) D : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r _, Rate.big_r _,
    Rate.big_r _, Rate.big_r _,
    Rate.big_r s.band.len, Rate.big_r _] with g a b c d e f
  use a, b, c, d, e

theorem selection [IsGalois ℚ K] s (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) : Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩
end OAI.NumberTheory.Beal.Calibration.Tree
