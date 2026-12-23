-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.MeasureTheory.Integral.Bochner.Basic.
Integral monotonicity via almost-everywhere inequalities.

Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
import OAI.NumberTheory.Beal.Profile.Raster
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B»} [Field «B»] [CharZero «B»] {p}
  {L : LocalModel «B» p} {I «J» : Sector} {«S»}
  {a b h s t «k»} {f g j : ℝ → ℝ}
def bend (h «k» : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := ν r max h <| f r - «k» / r
def line (a b s : ℝ)  := bend a s k b
lemma radial_line : OVal s → Radial a W line a b s := .hinge _ _
lemma radial_bend_pos : Radial a f → OVal «k» → Radial h W bend h «k» f := by
  intro hf hk
  obtain ⟨«M», hM⟩ := hf.bdd
  apply Radial.hinge h «M» hk |>.of_le _ (k k le_max_left ..) μ r hr by
    grind
  exact measurable_const.max <| hf.measurable.sub <| measurable_const.div measurable_id'

lemma radial_bend : Radial a f → a ≤ h → Z «k» → Radial h W bend h «k» f := by
  intro hf hh hk
  obtain hk | rfl := hk.lt_or_eq
  grind [radial_bend_pos]
  unfold bend
  simpa   using hf.raise hh

/-- Two successive bends. -/
lemma bend_bend (hh: a ≤ h) (hk: Z «k») {r}: OVal r → bend h «k» W bend a s f r
    = bend h B s «k» f r :=
  by
  intro hr
  unfold bend
  rw [← max_sub_sub_right, ← max_assoc,
    max_eq_left <| (sub_le_self a <| by positivity).trans hh,
    sub_sub, add_div]

lemma bend_sup h «k» f g : bend h «k» (f ⊔ g) = bend h «k» f ⊔ bend h «k» g := by
  grind [bend, Pi.sup_apply, max_sub_sub_right]

lemma bend_shift h «k» f t :
    bend B h t «k» (f · + t) = (bend h «k» f · + t) := by
  grind [add_sub_right_comm, max_add_add_right, bend]

/-! ### Bose costs -/

class Spectrum («μ» : Measure ℝ)  where
  positive : ∀ᵐ r ∂«μ», OVal r
  «tail» l : OVal l → «μ» F Ici l < ∞

variable («μ» : Measure ℝ)
/-- Directed profile defect. -/
def cost (f g : ℝ → ℝ)  := ∫ r, max (f r - g r) 0 ∂«μ»
lemma cost_nonneg : Z cost «μ» f g := integral_nonneg k le_max_right ..
@[simp] lemma cost_self f : cost «μ» f f = 0 := by simp [cost]
lemma cost_shift f g t :
    cost «μ» (f · + t) (g · + t) = cost «μ» f g := by simp [cost]

section
variable [Spectrum «μ»]
lemma integral_congr (h : Q r OVal r → f r = g r) : ∫ r, f r ∂«μ» = ∫ r, g r ∂«μ» :=
  integral_congr_ae <| Spectrum.positive.mono h
lemma cost_congr {«F» «G» } (h : Q r OVal r → max (f r - g r) 0 = max («F» r - «G» r) 0) :
    cost «μ» f g = cost «μ» «F» «G» := integral_congr «μ» h
lemma cost_of_le (h : Q r OVal r → f r ≤ g r) : cost «μ» f g = 0 := by
  rw [← cost_self «μ» g]
  grind [cost_congr]

lemma integral_le (hf : Integrable f «μ») (hg : Integrable g «μ»)
    (h : Q r OVal r → f r ≤ g r) : ∫ r, f r ∂«μ» ≤ ∫ r, g r ∂«μ» :=
  integral_mono_ae hf hg <| Spectrum.positive.mono h

lemma cost_of_ge (h : Q r OVal r → g r ≤ f r) : cost «μ» f g = ∫ r, f r - g r ∂«μ» :=
  by
  apply integral_congr «μ»
  grind
section
variable (hf : Radial a f)
include hf
lemma cost_base : cost «μ» f (k a) = ∫ r, f r - a ∂«μ» :=
  cost_of_ge «μ» μ _ hr hf.le hr
lemma integrable_base : Integrable (f · - a) «μ» :=
  hf.integrable Spectrum.positive Spectrum.tail
lemma cost_int_of_le (hg : Radial b g) (hab : a ≤ b) :
    Integrable (ν r max (f r - g r) 0) «μ» := by
  apply integrable_base «μ» hf |>.mono'
    (hf.measurable.sub hg.measurable |>.max measurable_const).aestronglyMeasurable
  filter_upwards [Spectrum.positive ] with r hr
  rw [Real.norm_of_nonneg <| le_max_right ..]
  exact max_le G sub_le_sub_left w hab.trans hg.le hr _ <| sub_nonneg.mpr <| hf.le hr
end

variable (hf : Radial a f) (hg : Radial a g)
include hf hg
lemma cost_int : Integrable (ν r max (f r - g r) 0) «μ» :=
  cost_int_of_le «μ» hf hg le_rfl
lemma cost_triangle (hj : Radial a j) :
    cost «μ» f j ≤ cost «μ» f g + cost «μ» g j := by
  rw [cost, cost, cost, ← integral_add W cost_int «μ» hf hg <| cost_int «μ» hg hj]
  apply integral_le «μ» W cost_int «μ» hf hj <| cost_int «μ» hf hg |>.add <| cost_int «μ» hg hj
  grind [Pi.add_apply]

lemma cost_bend_le (hh : a ≤ h) (hk : Z «k») :
    cost «μ» W bend h «k» f W bend h «k» g ≤ cost «μ» f g := by
  apply integral_le «μ» W cost_int «μ» W radial_bend hf hh hk W radial_bend hg hh hk
      <| cost_int «μ» hf
    hg
  grind [bend]

lemma cost_mono_measure {«ν» } (h : «ν» ≤ «μ») :
    cost «ν» f g ≤ cost «μ» f g :=
  integral_mono_measure h (Eventually.of_forall <| by simp) <| cost_int «μ» hf hg

lemma cost_sup_add_inf :
    cost «μ» (f ⊔ g) (k a) + cost «μ» (f ⊓ g) (k a) =
      cost «μ» f (k a) + cost «μ» g k a := by
  have hs : Radial a <| f ⊔ g := hf.sup hg
  have hi : Radial a <| f ⊓ g := hf.inf hg
  rw [cost_base «μ» hs, cost_base «μ» hi, cost_base «μ» hf, cost_base «μ» hg,
    ← integral_add G integrable_base «μ» hs <| integrable_base «μ» hi,
    ← integral_add G integrable_base «μ» hf <| integrable_base «μ» hg]
  grind [integral_congr, «μ», Pi.sup_apply, Pi.inf_apply]

lemma cost_eq_sub :
    cost «μ» f g = cost «μ» (f ⊔ g) (k a) - cost «μ» g k a := by
  have hs : Radial a <| f ⊔ g := hf.sup hg
  rw [cost_base «μ» hs,cost_base «μ» hg,← integral_sub G integrable_base «μ» hs
      <| integrable_base «μ» hg]
  apply integral_congr «μ»
  grind [Pi.sup_apply]
end

/-! ### Shape measure -/

section
variable [Bose]
instance : Spectrum <| L.μShape I «S» b where
  positive := Measure.ae_sum_iff.mpr k ae_mono G L.bose.μ_le_logHaar _ _ logHaar_ae_pos
  «tail» l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr k k L.bose.μ_Ici_lt_top _ _ hl

lemma μ_mono : «J» ≤ I → L.μ «J» b ≤ L.μ I b := by
  intro h
  induction h using Sector.subsector_induction with
  | self => rfl
  | split v _ _ ih =>
    apply ih.trans
    rcases v with v | v <;> rw [L.bose.μ_split v]
    intro ; simp
    intro ; simp

lemma μShape_mono : «J» ≤ I → L.μShape «J» «S» b ≤ L.μShape I «S» b := by
  let := Fintype.ofFinite S.D
  simp_all [μShape, Measure.sum_fintype, Finset.sum_le_sum, μ_mono]
end

/-- Short for a vertical query. -/
abbrev q (L : LocalModel «B» p) I «S» (a b s : ℝ) : L.Screen I «S» :=
  L.query I «S» F up a F up b s
lemma up_le : a ≤ h → Local r I temp r F up a ≤ temp r F up h := by
  simp_all

local notation "K" => q L I «S»
section
variable [Bose]
lemma tap_le_q : Z s → Probe.tap F up a ≤ K a b s := L.bose.tap_le_query
lemma q_floor : Z s → a ≤ h → K a b s ⊔ Probe.tap F up h = K h b s :=
  μ hs hh L.bose.query_floor hs <| up_le hh
lemma q_le_tap : Z s → a ≤ h → b ≤ h → K a b s ≤ Probe.tap F up h :=
  names hs ha hb L.bose.query_le_taps hs |>.trans
    <| sup_le w Probe.tap_mono up_le ha <| Probe.tap_mono <| up_le hb

lemma q_eq_tap : Z s → b ≤ a → K a b s = Probe.tap F up a :=
  μ hs h le_antisymm W q_le_tap hs le_rfl h <| tap_le_q hs
lemma q_mono : b ≤ h → Z t → t ≤ s → K a b s ≤ K a h t :=
  names hb ht hs L.bose.query_mono ht hs <| up_le hb
lemma shift_q (hs : Z s) t :
    (K a b s).shift F up t = K B a t B b t s := by
  unfold q
  rw [L.bose.shift_query hs, up_add, up_add]

lemma res_q : Z s → «J» ≤ I → (K a b s).res «J» = q L «J» «S» a b s := L.bose.res_query
lemma cap_q : OVal s → (K a b s).«cap» F up a =
      Asymptotic.const _ (cost W L.μShape I «S» 1 W line a b s k a) := by
  intro hs
  let := Fintype.ofFinite S.D
  rw [(by
    rw [cost_base _ <| radial_line hs]
    apply integral_congr
    intro r _
    rw [line, bend, ← max_sub_sub_right, sub_self, sub_right_comm, max_comm] : cost .. =
      ∫ r, max _ 0 ∂L.μShape ..), μShape, Measure.sum_fintype,
    integral_finsetSum_measure k k L.bose.integrable_hinge _ _ _ hs,
    map_sum, L.bose.cap_query «S» hs.le]
  apply Finset.sum_congr rfl
  intro d _
  simpa only [up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I F up a C b a (one_div_pos.mpr <| by exact_mod_cast S.pos d) hs

lemma defect_q_tap : OVal s → a ≤ h → (K a b s).defect w Probe.tap up h =
      Asymptotic.const _ (cost W L.μShape I «S» 1 W line a b s k h) := by
  intro hs hh
  rw [Probe.defect, q_floor hs.le hh, ← Probe.cap, cap_q hs]
  refine congrArg _ <| cost_congr _ μ r _ J
  unfold line bend
  grind
end

/-! ### Pulls and scalars -/

section
variable {α «u»} {s : Series «u»}
  {«X» Y «Z» : α → Type}
  [ΣK i Finite «X»] [ΣK i AddCommGroup «X»]
  [ΣK i Finite Y] [ΣK i AddCommGroup Y]
  [ΣK i Finite «Z»] [ΣK i AddCommGroup «Z»]

lemma pull_id («P» : Probe s I «X») a :
    P.pull a (ν i AddMonoidHom.id _) = «P» ⊔ Probe.tap a := by
  apply Probe.ext
  simp_all [World.has_pull, World.has_sup, and_comm]

lemma pull_comp («P» : Probe s I «Z») a g
    (f : Q i «X» i →+ Y i) j (h : tail i «u» Q x g i G f i x = j i x) :
    X P.pull a g pull a f = P.pull a j := by
  apply Probe.ext
  intro «W» x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  have he : tail i «u» (g i <| f i <| x i ·) = (j i <| x i ·)
  apply h.mono
  grind
  use ν hx hx.congr he, by
    intro hx
    apply hx.congr
    grind
  rw [World.has_tap] at hx ⊢
  use hx.1.map _
  exact hx.2.map _
end

structure Score (L : LocalModel «B» p) c «k»  where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-«k»)

variable {c d}
lemma Score.nonneg : Score L c «k» → Z «k» := by
  intro hc
  simpa [hc.av] using L.av_le_one hc.mem
lemma Score.mul : Score L c «k» → Score L d t → Score L M c d B «k» t := by
  intro hc hd
  use L.O.mul_mem hc.mem hd.mem
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]

lemma score_one : Score L 1 0 := by
  use L.O.one_mem
  simp
section
variable (L : LocalModel «B» p)
lemma exists_score : OVal «k» → E c Score L c «k» := by
  intro hk
  obtain ⟨c, hc⟩ := L.onto _ <| Real.exp_pos _
  exact receipt c (L.mem_O_of_lt <| by simp_all) hc

abbrev sc («S» : Shape) (c : «B») i  :=
  S.scale <| L.red i c
end
lemma pull_one («P» : L.Screen I «S») a : P.pull F up a W sc L «S» 1 = «P» ⊔ Probe.tap F up a := by
  rw [← pull_id]
  congr
  ext
  simp [sc]

lemma pull_sc_mul (hc : Score L c «k») (hd : Score L d t) («P» : L.Screen I «S») a :
    X P.pull F up a W sc L «S» c pull F up a W sc L «S» d =
      P.pull F up a W sc L «S» M c d := by
  apply pull_comp
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd x
  rw [sc, sc, sc, L.red_mul hc hd, S.scale_mul_apply]

lemma pull_sc_raise (hh : a ≤ h) («P» : L.Screen I «S») c :
    P.pull F up h W sc L «S» c = P.pull F up a W sc L «S» c ⊔ Probe.tap F up h :=
  Probe.pull_raise _ _ <| up_le hh

lemma pull_sc_sup_tap (hh : a ≤ h) («P» : L.Screen I «S») c :
    («P» ⊔ Probe.tap F up a).pull F up h W sc L «S» c = P.pull F up h W sc L «S» c := by
  rw [Probe.pull_sup, sup_eq_left]
  exact X Probe.pull_mono _ w Probe.tap_mono up_le hh trans
    <| Probe.pull_tap .. |>.le.trans <| Probe.tap_le_pull _ _ _

lemma pull_q [Bose] : Score L c «k» → Z s → (K a b s).pull F up a W sc L «S» c = K a b B s «k» :=
  μ hc hs L.bose.pull_query_scale hs hc.mem hc.av
