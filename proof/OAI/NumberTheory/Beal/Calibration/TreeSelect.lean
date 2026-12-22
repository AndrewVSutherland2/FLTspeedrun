module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.TreeDefinitions
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.WindowPrice.Recession

import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Calibration.MoveCosts
import OAI.NumberTheory.Beal.Calibration.TaperThermal
import OAI.NumberTheory.Beal.Calibration.TreePrice
import OAI.NumberTheory.Beal.Calibration.TreeValidity
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.Rate.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open Spectral WindowPrice NumberField Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def Taper (s : Input K)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧
  ∀ᶠ g : Rate in atTop, ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A)
      {ε U t : ℝ}, ε ≤ 1 → S.Regular g ε → (∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n) →
      0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + (2:ℝ) * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom

end OAI.NumberTheory.Beal.Calibration
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

private theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ) {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  let W := O.W v (H * S.κ)
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  let M := S.marks + S.taps a
  have hR : R.Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  have hM : M.Pure := (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps a).pure⟩
  have hf : R.fee = S.oldMarks.fee := by
    simp only [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero]
  have hw : W.cost R ≤ W.cost M + S.denom * (S.resCost a N H - gain S H t) := by
    exact (O.W_transfer v hk).le (.cost R) (.add (.cost M) (.const _))
      (fun L => thermal S L h hq hm hv hδ hN hd)
  have hp := O.pf_single v hk hR
  rw [hf] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc (H / _), div_mul_cancel₀ _ p.ne']
  linear_combination (norm := grind only) hp + hw + O.dom v hk hM

end Taper

open Taper

theorem taper (s : Input K) : Taper s O.C.cost := by
  refine (exists_aux s).elim fun v aux => aux.elim fun y hv => ?_
  refine ⟨v.resPrime.val, v.resPrime.property.ne_zero, ?_⟩
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (Module.finrank ℚ K), Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero (D^2) := ⟨pow_ne_zero _ hD⟩
  have hpδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    exact hδ.elim fun n hn => hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (x : A) (i) : S.d x + a.h i ∈ Set.Icc 0 H := by
    have hi : a.h i ∈ Set.Icc 0 (g.r 12000) :=
      Set.Icc_subset_Icc le_rfl hU (Act.pure_h_mem s ht htU i)
    constructor <;> rates [hr.d_bounds x]
  have err : waste S.P.angle s.band (Module.finrank ℚ K) H S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000) := by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta, hold S hr hε]
  have est := cold O S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hpδ (pow_dvd_pow_of_dvd hp 2) hd
  dsimp only [gain] at est
  linear_combination (norm := grind only) est + err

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
@[expose] def Selection (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ g : Rate in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base

variable {U t : ℝ}

private def gap (s : Input K) (t : ℝ) (v : FinPlace K) : ℝ :=
  finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v)

section Algebra

variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}

/-- Rebate-adjusted cost of new markers. -/
private def markers (S : State s q A) (t : ℝ) : ℝ :=
  2 * finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)

/-- Predicted increment for the pure move. -/
private def target (S : State s q A) (U t : ℝ) : ℝ :=
  S.b * (Fintype.card XCoord * U + 2 * t) +
  (U-t) * finrank ℚ K * s.j + markers S t

/-- The negative move and the idle lower estimate turn polarity into a lower
bound for the pure move. Attaching the markers costs the taper error. -/
private theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) (T : Trans s) (m : ℕ) (hD : (D^2) ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7) (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hpol := pol S U t T m (D^2) (g.r 500000) ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  have e : g.r (-10000) ≤ g.r (-1500) := g.r_strictMono.monotone (by decide)
  unfold target
  linear_combination (norm := grind only)
    2 * h.lower + hpol + hn + hp + htaper + 4 * he + e

private theorem pure_charge (htu : t ≤ U) (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) : (Move.pure htu V).charge S = target S U t := by
  simp only [target, markers, Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

private theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) (he : g.r (-1500) ≤ ε / 7)
    (w : ℝ) (ht : t - w ≤ U) (V : (Act.pure s U (t - w)).Vol (-2 * log D))
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j) (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U (t - w)) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest U (t - w)) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination (norm := grind only) hh + hl + 2 * he + (g.r_pos (-1500)).le

private theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D)) (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g) (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps (.pure s U t)) ≤ _ at hh
  linear_combination (norm := grind only) hh + hl + hg

private theorem idle (h : Sharp S C D g ε base) (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  have hid : (Move.idle s D).charge S = 0 := by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, Act.idle_pred]
    simp [Act.idle]
  rw [hid] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination (norm := grind only) hh + hl + 7 * he + 5 * (g.r_pos (-1500)).le

private theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)) (he : g.r (-1500) ≤ ε / 7)
    (v : FinPlace K) (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g) (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps (.mix s U t v)) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7 := by
    simp only [target, markers, gap, Move.charge, Move.mix, Act.mix_h_sum, ite_true]
    linear_combination (norm := grind only) hp
  constructor
  · have hh := h.upper _ hm
    change S.cost C (S.mixTest U t v) ≤ _ at hh
    linear_combination (norm := grind only) hh + hv + hl + he
  · have hh := h.bare _ hm rfl
    change S.cost C (S.taps (.mix s U t v)) ≤ _ at hh
    linear_combination (norm := grind only) hh + hv + hl + hg

end Algebra

private theorem multiple {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩

/-- Open the selected state and all its witnesses together. -/
private lemma use_selection {P : Prop}
    (h : ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base)
    (k : ∀ (q : ℕ) (A : Type) [Fintype A] [Nonempty A]
      (S : State s q A) (base : ℝ), Sharp S C D g ε base → P) : P := by
  obtain ⟨q,A,f,ne,S,base,h⟩ := h
  exact k q A S base h

/-- Calibrate all the requested places at one state. First choose the common
modulus and the moves, then take the rate large enough for all of them. -/
theorem calibration_of_selection (sel : Selection s C) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht : 0 ≤ t := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have hε : 0 < ε := r.r_pos _
  have hε' : ε ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  have he : 0 < ε / 7 := by positivity
  -- Choose a negative move and a taper modulus, then the width step.
  refine (GS.exists_neg s U t _ htu.le he).elim fun T hT => ?_
  refine Exists.elim tap fun p hp' => ?_
  have hp := hp'.1
  have htap := hp'.2
  have modulus := multiple
      (Nat.mul_pos hM (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos))
      (eventually_all.mpr (fun v : ↥small => GS.eventually_mix s v U t _ (h₁ v) (h₂ v) he))
  refine modulus.elim fun D h => ?_
  have hD := h.1
  have hD1 := h.2.1
  have hDl := h.2.2.1
  choose V hV using h.2.2.2
  refine (hT (-2 * log D)).elim fun N hN => ?_
  refine (GS.exists_pure s U t htu.le (-2 * log D)).elim fun P hP => ?_
  refine (GS.exists_pure s U _ hw (-2 * log D)).elim fun B hB => ?_
  -- The mixed moves range over the finite set of requested places.
  have mixedReady := eventually_all.mpr (fun v : ↥small =>
    ((Move.mix (h₁ v) (h₂ v) (V v)).small_eventually).and
      (Rate.big_r (gap s t v + 6 * (ε / 7))))
  have fixedMoves := (Move.idle s D).small_eventually.and (Move.neg N).small_eventually
  have pureMoves := (Move.pure htu.le P).small_eventually.and (Move.pure hw B).small_eventually
  have bounds := ((Rate.small he).and (Rate.big_r U)).and (Rate.big_r (5 * (ε / 7)))
  filter_upwards [sel D hD1 hDl ε hε, htap, bounds, fixedMoves, pureMoves, mixedReady]
    with g hs htap' hb fixed pureSmall m
  have he' := hb.1.1
  have hU := hb.1.2
  have hbig := hb.2
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone (by decide)).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd : p^2 * T.N ∣ D := (dvd_mul_left ..).trans hD
  have hdvdp : p ∣ D := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hdvd
  refine use_selection hs fun q A f ne S base h => ?_
  refine ⟨q,A,f,ne,S,D^2,hpos,dvd_pow ((dvd_mul_right ..).trans hD) (by decide),?_⟩
  -- Match the polar lower bound with markers using tapering.
  have hδ : ∃ n : ℕ, (p : 𝓞 K) ∣ S.P.stage.δ ^ n :=
    h.dvd_pow.imp fun _ hk => (Nat.cast_dvd_cast hdvdp).trans hk
  have hl := lower h pol T (p^2) hpos.ne' (dvd_pow hdvd (by decide)) ht htu.le (by rates)
    (htap' p hp dvd_rfl S hε' h.toRegular hδ ht htu.le
      (hU.trans (g.r_strictMono.monotone (by decide))))
    N hN fixed.2 herr
  have hm := fun v : ↥small =>
    mixed h hl herr v (h₁ v) (h₂ v) (V v) (hV v) (m v).1 (by rates [(m v).2])
  exact ⟨h.toRegular, minus h hl herr _ hw B hB pureSmall.2, fun v hv => (hm ⟨v,hv⟩).1,
    pureBare h hl htu.le P hP pureSmall.1 (by rates), fun v hv => (hm ⟨v,hv⟩).2,
    idle h herr fixed.1⟩

end

variable {A J : Type} {l : ℕ}

namespace Run

section Estimates

variable {x y : ℝ}

private lemma level_r (hl : l ≤ g.n 10000) : (l:ℝ) ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq (g.cast_n _)

private lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  rw [show x = x - g.r 11000 + g.r 11000 from (sub_add_cancel ..).symm]
  constructor <;> rates

private lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) : x ∈ Set.Icc 0 (g.r 600000) := by
  rw [show x = x - 2*y + 2*y from (sub_add_cancel ..).symm]
  constructor <;> rates

variable (r : Run s C D g ε)

private lemma width_bounds {n : ℕ} (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  have hn' := Nat.cast_le (α := ℝ) |>.mpr hn.2
  rw [Nat.cast_add, g.cast_n, Nat.cast_mul, Nat.cast_ofNat] at hn'
  constructor <;> rates [Leaf.width_nonneg (r.fam.leaf 0), r.good.width_zero,
    r.bounds.step, r.log_one]

private lemma log_freq {a : ℝ} (ha : 0 < a) :
    log (freq g l * a) = (g.r 10000 - l) * g.r 50000 + log a := by
  rw [freq, log_mul (exp_pos _).ne' ha.ne', log_exp]

include r

private lemma band_lo (hl : l ≤ g.n 10000) : exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band s g l).pos]
  simp only [band, Band.scale, log_freq s.band.pos]
  rates [r.bounds.band_lo]

private lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band s g l).hi_pos]
  simp only [band, Band.scale, log_freq s.band.hi_pos]
  rates [r.bounds.band_hi]

omit r in
private lemma separation {t : ℕ} (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  have h : (t:ℝ) + 1 ≤ l := by exact_mod_cast ht
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (g.r_pos _).le
  rw [← le_sub_iff_add_le, sub_sub]
  exact sub_le_sub_left h _


private lemma band_apart {t : ℕ} (ht : t < l) : (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band s g l).hi_pos (band s g t).pos]
  simp only [band, Band.scale, log_freq s.band.hi_pos, log_freq s.band.pos]
  have h : s.band.len ≤ g.r 50000 := by rates [r.bounds.band_len]
  rw [s.band.len_eq] at h
  have hi := sub_le_iff_le_add.mp h
  exact (add_le_add le_rfl hi).trans (by
    rw [← add_assoc]
    exact add_le_add (separation (g := g) ht) le_rfl)

private lemma freq_bounds {t : ℕ} (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) := by
  constructor
  · rw [freq, le_div_iff₀ (exp_pos _), ← exp_add, ← le_log_iff_exp_le (band s g t).pos]
    simp only [band, Band.scale, log_freq s.band.pos]
    have h : g.r 49000 + g.r 1 ≤ g.r 50000 := by rates
    linear_combination (norm := grind only)
      separation (g := g) ht + h + (abs_le.mp r.bounds.band_lo).1
  · have hp : 1 ≤ freq g l := one_le_exp (mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le)
    exact (div_le_self (band s g t).pos.le hp).trans ((band s g t).lt.le.trans (r.band_hi))

end Estimates

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]

private lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  refine hx.tags.elim fun tag htag => ?_
  have h := htag.1
  have hi := htag.2
  let f : J → Fin l × Gal(K/ℚ) := fun j => (⟨tag j, (h j).1⟩, (x.f.reb j).slot.σ)
  have hf : Function.Injective f := fun _ _ e =>
    hi (congrArg (fun p : Fin l × Gal(K/ℚ) => ((p.1:ℕ),p.2)) e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul, g.cast_n]
  exact (mul_le_mul (level_r hx.level) r.bounds.degree (by positivity) (by positivity)).trans
    (by rates)

variable [Nonempty A]

/-- Sweep hypotheses. -/
private theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level (hx.ix i)
  base := by
    change (𝔼 i, x.f.h i) - g.r 6000 ∈ _
    constructor
    · exact sub_nonneg.mpr (Finset.le_expect Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).1))
    · exact (sub_le_self _ (g.r_pos _).le).trans (Finset.expect_le Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).2))
  depth i := (depth hx.level (hx.h i)).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    refine (hx.band_of_label j).elim fun t h => ?_
    simpa only [data, h.2] using r.band_lo (h.1.le.trans hx.level)
  freq_hi j := by
    refine (hx.band_of_label j).elim fun t h => ?_
    simpa only [data, h.2] using r.band_hi (l := t)
  apart j k hjk := by
    refine hx.tags.elim fun tag htag => ?_
    have h := htag.1
    have hi := htag.2
    simp only [data, (h j).2, (h k).2]
    rcases lt_trichotomy (tag j) (tag k) with h | h | h
    · exact .inr (.inr (r.band_apart h))
    · exact .inl ⟨congrArg _ h, fun e => hjk (hi (Prod.ext h e))⟩
    · exact .inr (.inl (r.band_apart h))
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by simpa only [data, Width.Family.packet_leaf, ← hx.scale]
    using hx.sound.norm_sq σ i
  total σ := by simpa only [data, Width.Family.packet_leaf, ← hx.scale] using hx.sound.total σ
  len σ i := length hx.level (hx.len σ i)
    (r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right _ _⟩)
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment

private theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
private theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have ⟨h,h'⟩ := depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room (ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    refine (hx.toValid.band_of_label j).elim fun t h => ?_
    rw [h.2]
    exact r.freq_bounds h.1 hx.level

private theorem Chosen.sharp (hx : r.Chosen l x) : Sharp (r.snap l x) C D g ε (r.refPrice x) where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    refine le_trans ?_ (r.idle_lower x l hx.sound (fun i => by rates [(depth hx.level (hx.h i)).2]))
    exact sub_le_sub_left (by rates [r.bounds.letters]) _
  upper a ha := by
    refine (upper_exact a hx (hx.toValid.child hx.room ha)).trans ?_
    exact add_le_add le_rfl (by rates [r.bounds.letters])
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    refine (bare_exact a hx hm hy hy.erase (fun j i => (depth hy.level (hy.rebate j i)).2)).trans ?_
    have hh : (r.snap l x).h ≤ g.r 12000 :=
      Finset.expect_le Finset.univ_nonempty
        (fun i _ => (Nat.cast_le.mpr (hx.regular.count i)).trans_eq (g.cast_n _))
    exact add_le_add le_rfl (by
      rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree])

/-- If every point admitted a step gaining more than τ, iteration would
reach level n above the prescribed upper bound. -/
private theorem bottleneck (s : ℕ → Set ℝ) (b τ : ℝ) (n : ℕ) (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l+1), y ≤ x + τ := by
  by_contra! h
  have go (l : ℕ) (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x := by
    induction l with
    | zero => simpa using h₀
    | succ l ih =>
      obtain ⟨x,hx,hb⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨y,hy,hs⟩ := h l hl x hx
      refine ⟨y,hy,?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add hb le_rfl).trans hs.le
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'

omit [IsGalois ℚ K] in
/-- A point in the set of heights comes from a valid node. -/
private lemma use_height {P : Prop} {y : ℝ} (hy : y ∈ r.heights l)
    (k : ∀ (A J : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
      (x : Node K A J), r.Valid l x → y = r.gap x → P) : P := by
  obtain ⟨A,J,_,_,_,_,x,hx,e⟩ := hy
  exact k A J x hx e

private theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000), y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    intro y hy
    refine use_height hy fun A J f d ne fj x hx e => ?_
    rw [e]
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    rates
  refine (bottleneck _ _ _ _ h₀ hn).elim fun l hl => ?_
  refine hl.2.elim fun y hy => ?_
  have h := hy.2
  refine use_height hy.1 fun A J f d ne fj x hx e => ?_
  rw [e] at h
  have hc : r.Chosen l x := ⟨hx,hl.1,h⟩
  exact ⟨_,A,f,ne,_,_,hc.sharp⟩

end Run

open Filter

private theorem eventual_bounds (s : Input K) (D : ℕ) : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r (Fintype.card Letter), Rate.big_r (finrank ℚ K),
    Rate.big_r |log s.band.lo|, Rate.big_r |log s.band.hi|,
    Rate.big_r s.band.len, Rate.big_r (log D)] with g a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem selection [IsGalois ℚ K] (s : Input K) (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) : Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩

end OAI.NumberTheory.Beal.Calibration.Tree
