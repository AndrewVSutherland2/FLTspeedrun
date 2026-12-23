-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Calibration.TaperThermal
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Calibration.MoveCosts
import OAI.NumberTheory.Beal.Calibration.TreeValidity

namespace OAI.NumberTheory.Beal.Calibration
open Spectral WindowPrice NumberField Filter
  BigOperators
variable {«K»} [Field «K»] [NumberField «K»]
/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def Taper s 
    (cost : ∀ {«X» } [Finite «X»] [Nonempty «X»] {e : Cone.Env «X»}, Test «K» e → ℝ)  :=
  E m m ≠ 0 ∧
  tail g atTop ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q A } [Fintype A] [Nonempty A] («S» : State s q A)
      {ε U t }, ε ≤ 1 → S.Regular g ε → (E n T D F 𝓞 «K» ∣ S.P.stage.δ ^ n) →
      Z t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) this) / S.denom
        - S.resCost a (D^2) this
        + 2 * Module.finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - t)
        - g.r (-10000)
      ≤ cost B S.marks F S.taps a / S.denom
end OAI.NumberTheory.Beal.Calibration

noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open NumberField   Spectral WindowPrice
variable {«K»} [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] [Profiles] [JetAPI «K»]
  (O : WindowPrice.System «K»)

namespace Taper
variable {s : Input «K»} {q A} [Fintype A] [Nonempty A]
    («S» : State s q A) {v y U t H}

theorem cold (h : OVal H) (hq : OVal q) (hm : Z S.top) (hv : Aux s v y)
    (hδ : T v.resPrime.val F 𝓞 «K» ∣ S.P.stage.δ) {N } [NeZero N] : v.resPrime.val ^ 2 ∣ N →
        (R x i S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) → let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost B S.marks F S.taps a / S.denom
      + (S.resCost a N H - gain «S» H t)
      + H / v.place.weight * cap M S.κ S.oldMarks.fee S.denom := by
  intro hN hd a
  have hk := mul_pos h S.κ_pos
  let «R» := S.oldMarks + S.taps a + S.reserve a N H
  have hp := O.pf_single v hk <| Test.all_add .. |>.mpr
    ⟨Test.all_add .. |>.mpr mk S.oldMarks_pure S.taps_taps a |>.pure,
      S.reserve_taps a N H |>.pure⟩
  rw [(by
    simp  [«R»,  S.taps_taps a |>.«fee», S.reserve_taps a N H |>.«fee»] : R.fee =
      S.oldMarks.fee)] at hp
  have := S.denom_pos hq
  rw [div_le_iff₀ this, add_mul, add_mul, div_mul_cancel₀ _ this.ne',
    mul_assoc , div_mul_cancel₀ _ this.ne']
  linear_combination hp + (O.W_transfer v hk |>.le F .cost «R» G .add F .cost _ F .const _
      (thermal «S» · h hq hm hv hδ hN hd)) + O.dom v hk
          (Test.all_add .. |>.mpr mk S.marks_pure S.taps_taps a |>.pure)
end Taper

open Taper
open OAI.NumberTheory.Beal.Calibration.Taper Filter OAI.NumberTheory.Transcendence.Arith in
theorem taper s : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := (by
    obtain ⟨y⟩ := Function.ne_iff.mp s.x_ne_zero
    obtain ⟨b,hb⟩:= (V eventually_cofinite.mp w V Place.eventually_iff_fin.mp w Place.eventually_one
        Int.cast_ne_zero.mpr F discr_ne_zero «K» and Place.eventually_iff_fin.mp
            (Place.eventually_one
        (x:= T F s.x y «K») <| by simp_all) image ν v T v.resPrime.val ℝ).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt <| max b _
    obtain ⟨«p»,hp,hp'⟩ := Nat.exists_infinite_primes N
    let := Fact.mk hp'
    obtain ⟨v⟩ := T Classical.ofNonempty G PPlace «K» «p»
    have h := hN.trans_le <| show T N ℝ ≤ v.resPrime.val by simp_all
    rw [max_lt_iff, max_lt_iff] at h
    have  :=
      of_not_not (h.1.not_ge <| hb ⟨v,·,rfl⟩)
    use v,y,this.1,div_le_iff₀ s.band.pos |>.mp h.2.1.le,V Real.le_log_iff_exp_le G lt_trans F
        Real.exp_pos _ h.2.2 mpr h.2.2.le,this.2 : ∃ v y, Aux ..)
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n <| Module.finrank ℚ «K», Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ «S» ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero <| D^2 := ⟨pow_ne_zero _ hD⟩
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have : a.h i ∈  _ :=
    Set.Icc_subset_Icc le_rfl hU <| Act.pure_h_mem s ht htU i
  constructor <;> rates [hr.d_bounds x]
  have := cold O «S» F g.r_pos _ hr.q_pos hr.top_pos.le hv (by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ <| Nat.cast_dvd_cast hp |>.trans hn) G pow_dvd_pow_of_dvd hp 2 hd
  dsimp  [gain] at this
  linear_combination this + (by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta,
        hold «S» hr hε] : waste S.P.angle s.band G Module.finrank ℚ «K» H
      S.top q
      + H / v.place.weight * cap M S.κ S.oldMarks.fee S.denom
      ≤ g.r (-10000))
end OAI.NumberTheory.Beal.Calibration

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real  Module Spectral WindowPrice
open scoped BigOperators 
variable {«K»} [Field «K»] [NumberField «K»]
  {s : Input «K»} {«C»} {D : ℕ} {g : Rate} {ε}
section
variable {A}
open Filter OAI.NumberTheory.Transcendence.Arith
/-- Sharp selection target. -/
def Selection (s : Input «K») «C»   :=
  ∀ D : ℕ, 1 < D → 1 ≤ log D → Q ε OVal ε →
    tail g atTop ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : State s q A) (base : ℝ), Sharp «S» «C» D g ε base

variable {U t}
def gap (s : Input «K») t v   :=
  finrank ℚ «K» * B M M 2 s.band.len t M V s.flag v «w» F s.S v
variable {q} [Fintype A] {«S» : State s q A} {base}
section
variable («S» )
/-- Rebate-adjusted cost of new markers. -/
def markers t   :=
  2 * finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - t)

/-- Predicted increment for the pure move. -/
def target U t   :=
  S.b * B M w Fintype.card XCoord s.m U M 2 t +
  C U t * finrank ℚ «K» * s.j + markers «S» t
end

theorem lower [Nonempty A] (h : Sharp «S» «C» D g ε base)
    (pol : Polar s «C») «T» m (hD : D^2 ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : Z t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet «C» W .pure s U t m F g.r 500000 + markers «S» t - g.r (-10000) ≤
        S.cost «C» G S.pureTest U t)
    («V»: Act.neg s U t «T» K Vol -2 * log D): V.pred ≤ C U t * finrank ℚ «K»
        * C M 2 F log T.N s.j + ε / 7 → V Move.neg «V» Small g → g.r (-1500) ≤ ε / 7 → base
        + target «S» U t ≤ S.cost «C» G S.pureTest U t + 5 * cap ε 7 :=
  by
  intro hp hm he
  have : NeZero q := ⟨g.n_pos _ |>.trans_le h.q_lo |>.ne'⟩
  have := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at this
  unfold target
  linear_combination 2*h.lower + pol «S» U t «T» m _ _ ht htu
    (ν a add_le_add_left (h.d_bounds a).2 U |>.trans hU) hD hdvd + this + hp + htaper + 4*he +
      (g.r_strictMono.monotone <| by decide : g.r (-10000) ≤ g.r (-1500))

theorem pure_charge htu («V» : Act.pure s U t K Vol -2 * log D) : V.pred = C U t * finrank ℚ «K»
    * s.j → Move.charge «S» G Move.pure htu «V» = target «S» U t :=
  by
  intro hp
  simp only [target, markers, Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

theorem pureBare (h : Sharp «S» «C» D g ε base)
    (hl : base + target «S» U t ≤ S.cost «C» G S.pureTest U t + 5 * cap ε 7) htu
    («V» : Act.pure s U t K Vol -2 * log D) : V.pred = C U t * finrank ℚ «K» * s.j →
        X Move.pure htu «V» Small g → g.r 30000 + 5 * cap ε 7 ≤ g.r 40000 →
            S.cost «C» F S.taps W .pure s U t ≤
      S.cost «C» G S.pureTest U t - S.budget + g.r 40000 := by
  intro hp hm 
  have := h.bare _ hm rfl
  rw [pure_charge _ «V» hp] at this
  change S.cost «C» F S.taps Res .pure ≤ _ at this
  grind

theorem multiple {«P» : ℕ → Prop} {m } : OVal m → (tail d atTop «P» d) → ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1
    ≤ log D ∧ «P» D :=
  by
  intro hm h
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    <| eventually_gt_atTop 1 K and V V tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
         eventually_ge_atTop 1 and h
  use m*d
  constructor
  exact dvd_mul_right ..
  exact hd _ <| Nat.le_mul_of_pos_left _ hm

theorem calibration_of_selection: Selection s «C» → Polar s «C» → Taper s C.cost →
    Calibrated s «C»:= by
  intro sel pol tap U t hwt htu hv hva small «M» hM
  have ht  := s.band.width_pos.trans hwt |>.le
  have hw := sub_le_self t s.band.width_pos.le |>.trans htu.le
  have h₁ := ν v sub_nonneg.mpr V hv v le
  have h₂ := (hva · |>.le)
  refine .of_forall ν r J
  let ε := r.r <| -500
  have : OVal ε / 7
  positivity
  -- Choose a negative move and a taper modulus; then the width step.
  obtain ⟨«T»,hT⟩ := GS.exists_neg s U t _ htu.le this
  obtain ⟨«p»,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      G Nat.mul_pos hM G Nat.mul_pos G pow_pos F Nat.pos_of_ne_zero hp 2 T.pos
      <| eventually_all.mpr fun v : ↥small => GS.eventually_mix s v U t _ F h₁ v F h₂ v this
  choose «V» hV using hMix
  obtain ⟨N,hN⟩ := hT _
  obtain ⟨«P»,hP⟩ := GS.exists_pure s U t htu.le _
  obtain ⟨«B»,hB⟩ := GS.exists_pure s U _ hw _
  -- All required moves are fixed before g.
  let localVal' := 6 * cap ε 7
  filter_upwards [sel D hD1 hDl ε <| r.r_pos _, htap, Rate.small this, Rate.big_r U,
    Move.idle s D |>.small_eventually, Move.neg N |>.small_eventually,
    Move.pure htu.le «P» |>.small_eventually, Move.pure hw «B» |>.small_eventually,
    Rate.big_r <| 5 * cap ε 7,
    eventually_all.mpr fun v : ↥small =>
      (P Move.mix <| «V» v).small_eventually.and
       p Rate.big_r gap s t v + localVal']
    with g hs htap' he' hU i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone <| by decide).trans he'
  have hpos : OVal D^2 := pow_pos F Nat.zero_lt_one.trans hD1 _
  have  := dvd_mul_left .. |>.trans hD
  obtain ⟨q,A,f,ne,«S»,base,h⟩ := hs
  use q, A, f, ne, «S», D^2, hpos, dvd_pow (dvd_mul_right .. |>.trans hD) <| by decide
  -- Match the polar lower bound with markers using tapering.
  have hl := lower h pol «T» _ hpos.ne' p F dvd_pow this by decide ht htu.le (by rates)
    (htap' «p» hp dvd_rfl «S» (r.r_zero ▸ r.r_strictMono.monotone (by decide)) h.toRegular
      (h.dvd_pow.imp k V Nat.cast_dvd_cast G dvd_trans G dvd_mul_of_dvd_left p F dvd_pow_self _
          by decide _ this trans) ht htu.le
      <| hU.trans p g.r_strictMono.monotone by decide)
    N hN n herr
  have := fun v : ↥small =>
    by
    let := S.pureTest U t
    apply (ν hg by
      have hv : (Move.mix F h₁ v F h₂ v <| «V» v).charge «S» ≤ target «S» U t + gap s t v + ε / 7
      simp only [target, markers, gap, Move.charge, Move.mix, Act.mix_h_sum, ite_true]
      linear_combination F hV v
      constructor
      have := h.upper _ (m v |>.1)
      change S.cost «C» Res S.mixTest ≤ _ at this
      linear_combination this + hv + hl + herr
      have := h.bare _ (m v |>.1) rfl
      change S.cost «C» F S.taps Res .mix ≤ _ at this
      linear_combination this + hv + hl + hg : g.r 30000 + B W gap s t v localVal' ≤ g.r 40000 →
          S.cost «C» W S.mixTest U t v ≤ S.cost «C» this + gap .. + ε ∧
        S.cost «C» (S.taps <| .mix ..) ≤ S.cost «C» this - S.budget + g.r 40000)
    rates [m v |>.2]
  use h.toRegular, by
    have := h.upper _ b
    rw [pure_charge _ «B» hB] at this
    change S.cost «C» Res S.pureTest ≤ _ at this
    unfold target markers at this hl
    linear_combination this + hl + 2*herr
        + V g.r_pos _ le,μ v hv this ⟨v,hv⟩ |>.1,pureBare h hl htu.le «P» hP
    p' <| by rates, μ v hv this ⟨v,hv⟩ |>.2, by
      have hl := h.lower
      have := h.upper _ i
      rw [(by
        simp  [Move.charge, Move.idle, Act.idle_pred]
        simp [Act.idle] : (Move.idle ..).charge «S» = 0)] at this
      change S.cost «C» B S.oldMarks F S.taps .idle ≤ _ at this
      unfold State.resNet at hl
      linear_combination this + hl + 7*herr + 5* V g.r_pos _ le
end

variable {A «J»} {l : ℕ}
namespace Run
section Estimates
variable {x y}
section
variable (hl : l ≤ g.n 10000)
include hl
def level_r := Nat.cast_le.mpr hl K trans_eq g.cast_n _
lemma depth (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc F g.r 6000 F g.r 12000 := by
  rw [show x = x - g.r _ + g.r 11000 by ring]
  constructor <;> rates

lemma length (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc F g.r 490000 F g.r 510000) : x ∈ Set.Icc 0 F g.r 600000 := by
  rw [show x = x - 2*y + 2*y by ring]
  constructor <;> rates
end

variable (r : Run s «C» D g ε)
lemma width_bounds {n } : l ≤ g.n 10000 → n ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l →
    V r.fam.leaf n width ∈ Set.Icc F g.r 490000 F g.r 510000 :=
  by
  intro hl hn
  rw [r.good.width_eq]
  have := Nat.cast_le (α := ℝ) |>.mpr hn.2
  simp at this
  constructor <;> rates [Leaf.width_nonneg <| r.fam.leaf 0, r.good.width_zero,
    r.bounds.step, r.log_one]

lemma log_freq {a } : OVal a → log M G freq g l a = C F g.r 10000 l * g.r 50000 + log a := by
  intro ha
  rw [freq, log_mul V exp_pos _ ne' ha.ne', log_exp]

include r
lemma band_lo : l ≤ g.n 10000 → exp (-g.r 70000) ≤ (band s g l).lo := by
  intro 
  rw [← le_log_iff_exp_le (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.pos]
  rates [r.bounds.band_lo]

lemma band_hi : (band s g l).hi ≤ exp F g.r 70000 := by
  rw [← log_le_iff_le_exp (band ..).hi_pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos]
  rates [r.bounds.band_hi]

variable {t } (ht : t < l)
include ht
omit r in
lemma separation :
    C F g.r 10000 l * g.r 50000 + g.r 50000 ≤ C F g.r 10000 t * g.r 50000 := by
  linear_combination g.r 50000 * (by exact_mod_cast ht : u T t ℝ ≤ l)

lemma band_apart : (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band ..).hi_pos (band ..).pos]
  simp  [band, Band.scale, log_freq s.band.hi_pos, log_freq s.band.pos]
  have : s.band.len ≤ g.r 50000
  rates [r.bounds.band_len]
  rw [s.band.len_eq] at this
  linear_combination this + separation  ht

end Estimates

variable {r : Run s «C» D g ε} {x : Node «K» A «J»}
  [Fintype A] [DecidableEq A] [Fintype «J»] [IsGalois ℚ «K»]
lemma Valid.count : r.Valid l x → Fintype.card «J» ≤ g.n 12000 := by
  intro hx
  obtain ⟨tag,h,hi⟩ := hx.tags
  apply (Fintype.card_le_of_injective (ν j (mk _ h j |>.1, x.f.reb j |>.slot.σ) : «J» → Fin l ×
    Gal(«K»/ℚ)) names _ _ e hi <| congrArg (ν «p» (T «p».1 ℕ,«p».2)) e).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (mul_le_mul F level_r hx.level r.bounds.degree (by positivity) <| by positivity).trans
  rates

variable [Nonempty A]
/-- Sweep hypotheses. -/
theorem Valid.data_valid (hx : r.Valid l x) : r.data x |>.Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level <| hx.ix i
  base := by
    constructor
    exact sub_nonneg.mpr <| Finset.le_expect Finset.univ_nonempty
      μ i _ (depth hx.level <| hx.h i).1
    exact sub_le_self _ V g.r_pos _ le K trans Finset.expect_le Finset.univ_nonempty
      μ i _ (depth hx.level <| hx.h i).2
  depth i := (depth hx.level <| hx.h i).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_lo <| ht.le.trans hx.level
  freq_hi j := by
    obtain ⟨t,h⟩ := hx.band_of_label j
    simpa  [data, h] using r.band_hi
  apart j «k» hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp  [data, h ]
    rcases lt_trichotomy _ <| tag «k» with h | h | h
    exact .inr p .inr r.band_apart h
    exact .inl ⟨congrArg _ h, (hjk p hi Prod.ext h ·)⟩
    exact .inr p .inl r.band_apart h
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by simpa  [data,  hx.scale]
    using hx.sound.norm_sq ..
  total σ := by simpa  [data,  hx.scale] using hx.sound.total σ
  len σ i := length hx.level Res hx.len
    <| r.width_bounds hx.level mk le_rfl Nat.le_add_right ..
  mean := by simp [data]
  «tail» := mgf_tail F level_r hx.level hx.moment

theorem Valid.gap_le : r.Valid l x → r.gap x ≤ g.r 7500 := by
  intro hx
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
theorem Chosen.regular (hx : r.Chosen l x) : r.snap l x |>.Regular g ε where
  d_bounds i := by
    have .intro h h' := depth hx.level <| hx.h i
    use g.r_pos _ |>.le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room <| ix_step F hx.ix i.1 i.2).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := x.f.card_slots_le i |>.trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    exact h ▸ (by
      constructor
      rw [freq, le_div_iff₀ <| exp_pos _, ← exp_add, ← le_log_iff_exp_le (band ..).pos]
      simp  [band, Band.scale, log_freq s.band.pos]
      linear_combination separation  ht + (by rates : g.r 49000 + g.r 1 ≤ g.r 50000) + (abs_le.mp
        r.bounds.band_lo).1
      exact X div_le_self (band ..).pos.le F one_le_exp G mul_nonneg w sub_nonneg.mpr level_r
          hx.level V g.r_pos _ le trans <| band .. |>.lt.le.trans r.band_hi :
            (band ..).lo / freq .. ∈ Set.Icc w exp g.r 49000 w exp g.r 70000)

theorem Chosen.sharp (hx : r.Chosen l x) : Sharp G r.snap l x «C» D g ε <| r.refPrice x where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    apply le_trans _ <| r.idle_lower x l hx.sound ν i by rates [(depth hx.level <| hx.h i)]
    apply sub_le_sub_left
    rates [r.bounds.letters]
  upper a ha := by
    apply ((by
      intro hx hy
      rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      have := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy,
          rfl⟩
      grind [gap] : r.Chosen .. →  r.Valid u l W r.child l x a → (r.snap ..).cost «C»     F
          a.test G r.snap l x ≤       r.refPrice x + a.charge .. +         Fintype.card F
              Letter s.m * g.r (-2000)) hx <| hx.toValid.child hx.room ha).trans
    apply add_le_add le_rfl
    rates [r.bounds.letters]
  bare a ha hm := by
    have := hx.toValid.child hx.room ha
    apply (bare_exact a hx hm this this.erase μ j i (depth this.level <| this.rebate ..).2).trans
    have : (r.snap ..).h ≤  _ :=
      Finset.expect_le Finset.univ_nonempty
        μ i _ Nat.cast_le.mpr F hx.regular.count i K trans_eq g.cast_n _
    apply add_le_add le_rfl
    rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree]

theorem exists_sharp : Run s «C» D g ε → ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : State s q A) (base : ℝ), Sharp «S» «C» D g ε base := by
  have auxLemma (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : Local x F s n x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, Local y F s u l y ≤ x + τ
  by_contra!
  have go l (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x
  induction l with
  | zero
  | succ  => grind
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact hn x hx |>.not_ge hx'
  intro r
  obtain ⟨l,hl,_,⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩,h⟩ := P P auxLemma (⟨_,
    ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, (by
        rw [gap, le_sub_iff_add_le, price, le_div_iff₀ <| r.denom_pos Unit, SweepData.test, (by rfl
            :
          V r.data r.root slots = 0), Packet.markers_zero, zero_add]
        apply Eq.trans_le _ <| r.good.launch _
          p g.n_strictMono.monotone by decide _ (by positivity)
          p g.r_strictMono.monotone by decide
        simp  [root, Frame.pred_root, denom]
        ring : -g.r (-10000) ≤ r.gap r.root)⟩ : ∃ y ∈ r.heights 0,  _ ≤ y) (by
    rintro _ ⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩
    apply hx.gap_le.trans_lt
    rates : Local y  _ y <  _ + g.n 10000 * g.r (-2000))
  exact ⟨_,A,f,ne,_,_,(.«mk» hx hl h : r.Chosen ..).sharp⟩
end Run

open Filter

theorem selection [IsGalois ℚ «K»] s : Width.API C.cost → (tail g atTop SweepUpper «K» g C.cost) →
    Selection s «C» :=
  by
  intro width sweep D hD hL ε hε
  filter_upwards [(by
    filter_upwards [Rate.big_r _, Rate.big_r _,
      Rate.big_r _, Rate.big_r _,
      Rate.big_r s.band.len, Rate.big_r _] with g a b c d e f
    use a, b, c, d, e : tail g atTop Bounds ..), sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨«F»,hF⟩ := f
  exact Run.exists_sharp ⟨«F»,hF,hD,hL,b,width,sw⟩
