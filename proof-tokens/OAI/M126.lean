import OAI.NumberTheory.Beal.Profile.Raster
-- From OAI/NumberTheory/Beal/Profile/RasterBasic.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.MeasureTheory.Integral.Bochner.Basic.
Integral monotonicity via almost-everywhere inequalities.

Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
-- From OAI/NumberTheory/Beal/Profile/RasterExpression.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Profile/RasterDensity.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Profile/RasterComplete.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set ENNReal
section

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {L : LocalModel «B» «p»} {I «J» : Sector} {«S» a b h s t «k»} {f g j : ℝ → ℝ}
def bend (h «k» : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := ν r max h <| f r - «k» / r
def line a b s   := bend a s k b
lemma radial_line : OVal s → Radial a W line a b s := P .hinge

lemma radial_bend_pos : Radial a f → OVal «k» → Radial h W bend h «k» f := by
  intro hf hk
  obtain ⟨«M», hM⟩ := hf.bdd
  apply Radial.hinge h «M» hk |>.of_le _ (k k le_max_left ..) μ r hr by
    grind
  exact measurable_const.max p hf.measurable.sub measurable_const.div measurable_id'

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
  grind [bend, Pi.sup_apply]

lemma bend_shift h «k» f t :
    bend B h t «k» (f · + t) = (bend h «k» f · + t) := by
  grind [ bend]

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
  exact max_le G sub_le_sub_left w hab.trans hg.le hr _ p sub_nonneg.mpr hf.le hr
variable (hf : Radial a f) (hg : Radial a g)
include hf hg

lemma cost_int : Integrable (ν r max (f r - g r) 0) «μ» :=
  cost_int_of_le «μ» hf hg le_rfl

lemma cost_triangle (hj : Radial a j) :
    cost «μ» f j ≤ cost «μ» f g + cost «μ» g j := by
  rw [cost, cost, cost, ← integral_add W cost_int «μ» hf hg <| cost_int «μ» hg hj]
  apply integral_le «μ» W cost_int «μ» hf hj <| cost_int «μ» hf hg K add cost_int «μ» hg hj
  grind [Pi.add_apply]

lemma cost_bend_le (hh : a ≤ h) (hk : Z «k») :
    cost «μ» W bend h «k» f W bend h «k» g ≤ cost «μ» f g := by
  apply integral_le «μ» W cost_int «μ» W radial_bend hf hh hk W radial_bend hg hh hk
      <| cost_int «μ» hf
    hg
  grind [bend]

lemma cost_sup_add_inf :
    cost «μ» (f ⊔ g) (k a) + cost «μ» (f ⊓ g) (k a) =
      cost «μ» f (k a) + cost «μ» g k a := by
  have hs : Radial a <| f ⊔ g := hf.sup hg
  have : Radial a <| f ⊓ g := hf.inf hg
  rw [cost_base «μ» hs, cost_base «μ» this, cost_base «μ» hf, cost_base «μ» hg,
    ← integral_add G integrable_base «μ» hs <| integrable_base «μ» this,
    ← integral_add G integrable_base «μ» hf <| integrable_base «μ» hg]
  grind [ Pi.sup_apply, Pi.inf_apply]

lemma cost_eq_sub :
    cost «μ» f g = cost «μ» (f ⊔ g) (k a) - cost «μ» g k a := by
  have : Radial a <| f ⊔ g := hf.sup hg
  rw [cost_base «μ» this,cost_base «μ» hg,← integral_sub G integrable_base «μ» this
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
    exact ENNReal.sum_lt_top.mpr k k P L.bose.μ_Ici_lt_top hl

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
  simp_all [μShape,  Finset.sum_le_sum, μ_mono]
end

/-- Short for a vertical query. -/
abbrev q (L : LocalModel «B» «p») I «S» (a b s : ℝ) : L.Screen I «S» :=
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
    <| sup_le w Probe.tap_mono up_le ha p Probe.tap_mono up_le hb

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
    integral_finsetSum_measure k k P L.bose.integrable_hinge _ hs,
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
  [Each Finite «X»] [Each AddCommGroup «X»]
  [Each Finite Y] [Each AddCommGroup Y]
  [Each Finite «Z»] [Each AddCommGroup «Z»]

lemma pull_id («P» : Probe s I «X») a :
    P.pull a (ν i AddMonoidHom.id _) = «P» ⊔ Probe.tap a := by
  apply Probe.ext
  simp_all [World.has_pull,  and_comm]

lemma pull_comp («P» : Probe s I «Z») a g
    (f : Q i «X» i →+ Y i) j (h : tail i «u» Q x g i G f i x = j i x) :
    X P.pull a g pull a f = P.pull a j := by
  apply Probe.ext
  intro «W» x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  have : tail i «u» (g i <| f i <| x i ·) = (j i <| x i ·)
  apply h.mono
  grind
  use ν hx hx.congr this, by
    intro hx
    apply hx.congr
    grind
  rw [World.has_tap] at hx ⊢
  use hx.1.map _
  exact hx.2.map _
end

structure Score (L : LocalModel «B» «p») c «k»  where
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
variable (L : LocalModel «B» «p»)

lemma exists_score : OVal «k» → E c Score L c «k» := by
  intro hk
  obtain ⟨c, hc⟩ := L.onto _ <| Real.exp_pos _
  exact receipt c p L.mem_O_of_lt by simp_all hc

abbrev sc («S» : Shape) c  i  :=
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
  P Probe.pull_raise <| up_le hh

lemma pull_sc_sup_tap (hh : a ≤ h) («P» : L.Screen I «S») c :
    («P» ⊔ Probe.tap F up a).pull F up h W sc L «S» c = P.pull F up h W sc L «S» c := by
  rw [Probe.pull_sup, sup_eq_left]
  exact X Probe.pull_mono _ w Probe.tap_mono up_le hh trans
    <| Probe.pull_tap .. |>.le.trans <| P Probe.tap_le_pull _

lemma pull_q [Bose] : Score L c «k» → Z s → (K a b s).pull F up a W sc L «S» c = K a b B s «k» :=
  μ hc hs L.bose.pull_query_scale hs hc.mem hc.av
end
open scoped Topology
section

 
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s  : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "ΣK" => q «L» I «S»
local notation "L" => Asymptotic.const (U «B»)
local notation "K" => L.μShape I «S» 1

lemma le_const_of_tendsto {α β } {«u» : Ultrafilter α} {x }
    {l : Filter β} [l.NeBot] {y } (hy : Tendsto y l <| 𝓝 a)
    (h : tail i l x ≤ Asymptotic.const «u» F y i) : x ≤ Asymptotic.const «u» a := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨i, hi, hy⟩ := (h.and <| hy.eventually p ge_mem_nhds lt_add_of_pos_right a hε).exists
  rw [← map_add]
  exact hi.trans <| Asymptotic.const_le.mpr hy

lemma tendsto_cost «μ» [Spectrum «μ»]
    {α } {l : Filter α} [l.IsCountablyGenerated] {j : α → ℝ → ℝ}
    (hf : Radial a f) (hj : tail i l Measurable F j i ∧ Q r OVal r → a ≤ j i r)
    (h : Q r OVal r → Tendsto (ν i max (f r - j i r) 0) l F 𝓝 G max (f r - g r) 0) :
    Tendsto (cost «μ» f <| j ·) l p 𝓝 cost «μ» f g := by
  apply P tendsto_integral_filter_of_dominated_convergence _ G integrable_base «μ» hf <|
    Spectrum.positive.mono h
  exact hj.mono μ i hi hf.measurable.sub hi.1 |>.max measurable_const |>.aestronglyMeasurable
  refine hj.mono μ i hi Spectrum.positive.mono μ r hr J
  rw [Real.norm_of_nonneg <| le_max_right ..]
  exact max_le G sub_le_sub_left G hi.2 r hr _ p sub_nonneg.mpr hf.le hr

/-- Expressions built by joining or meeting vertical queries. The first
index (raw temperature) is given on the whole line in inverse-frequency
coordinates; we can use negative arguments when finding an intersection. -/
inductive Span a : (ℝ → ℝ) → L.Screen .. → Prop
  | atom {b s : ℝ} (hs : OVal s) : Span a (b - s * ·) <| ΣK a b s
  | hi {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊔ g) («P» ⊔ «R»)
  | lo {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊓ g) («P» ⊓ «R»)
def clip : ℝ → (ℝ → ℝ) → ℝ → ℝ := names a f r max a <| f r⁻¹

lemma clip_hi : clip a (f ⊔ g) = clip a f ⊔ clip a g := by
  funext ; simp  [Pi.sup_apply, clip]; ac_rfl
lemma clip_lo : clip a (f ⊓ g) = clip a f ⊓ clip a g :=  sup_inf_left ..
namespace Span
section
variable (hf : Span a f «P»)
include hf

lemma radial : Radial h <| clip h f := by
  induction hf with
  | atom hs => exact radial_line hs
  | hi _ _ x y => exact clip_hi ▸ x.sup y
  | lo _ _ x y => exact clip_lo ▸ x.inf y

lemma anti : Antitone f := by
  induction hf with
  | atom hs => exact names _ _ h sub_le_sub_left G mul_le_mul_of_nonneg_left h hs.le _
  | hi _ _ x y => exact x.max y
  | lo _ _ x y => exact x.min y

lemma cross h : E «u» f «u» = h := by
  induction hf with
  | @atom b s  =>
    use C b h / s
    grind
  | hi hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total y x with h | h
    use x, max_eq_left <| hg.anti h |>.trans_eq hy
    use y, (max_eq_right <| hf.anti h |>.trans_eq hy.symm).trans hy
  | lo hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total x y with h | h
    use x, min_eq_left p hy.ge.trans hg.anti h
    use y, V min_eq_right w hy.le.trans hf.anti h trans hy

lemma lipschitz : tail s atTop Monotone ν «u» f «u» + s * «u» := by
  induction hf with
  | @atom b t  =>
    filter_upwards [eventually_ge_atTop t] with s hs x y h
    nlinarith
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa  [Pi.sup_apply,  max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa  [  min_add_add_right] using x.min y
end
variable [Bose]
variable (hf : Span a f «P»)

include hf in
lemma res (h : «J» ≤ I) : Span a f <| P.res «J» := by
  induction hf with
  | atom hs => rw [res_q hs.le h]; exact atom hs
  | hi _ _ x y => rw [P Probe.res_sup h]; exact hi x y
  | lo _ _ x y => rw [P Probe.res_inf h]; exact lo x y

include hf in
omit [Bose] in
def adjust (h : Q r f r = g r) := funext h ▸ hf

include hf in
lemma shift t : Span B a t (f · + t) p P.shift up t := by
  induction hf with
  | atom hs => simpa [shift_q hs.le] using atom hs |>.adjust ν «u» add_sub_right_comm ..
  | hi _ _ x y => simpa [Probe.shift_sup] using hi x y |>.adjust k max_add_add_right ..
  | lo _ _ x y => simpa [Probe.shift_inf] using lo x y |>.adjust k min_add_add_right ..

include hf in
lemma majorant (hh : a ≤ h) {«u» } : f «u» ≤ h → tail s atTop «P» ≤ ΣK h B h M s «u» s :=
  by
  intro hu
  induction hf with
  | hi _ _ x y =>
    obtain ⟨x', y'⟩ := max_le_iff.mp hu
    filter_upwards [x x', y y'] with s x y using sup_le x y
  | lo _ _ x y =>
    rcases min_le_iff.mp hu with h | h
    exact x h |>.mono k inf_le_left.trans
    exact y h |>.mono k inf_le_right.trans
  | @atom b t ht =>
    filter_upwards [eventually_ge_atTop t] with s hts
    have hs := ht.trans_le hts
    calc
      _ ≤ ΣK h .. := le_sup_left.trans_eq <| q_floor ht.le hh
      _ ≤ ΣK h .. := q_mono F sub_le_iff_le_add.mp hu ht.le le_rfl
      _ ≤ ΣK h .. ⊔ ΣK h .. := by
        let localVal := h + s * «u»
        have := L.bose.query_interp (I := I) («S» := «S») (a := up h)
          (c := up h) (d := up  localVal) le_rfl hs.le mk X div_pos ht hs le div_le_one hs |>.mpr
            hts
        rwa [← up_mul, ← up_mul, ← up_add, (by grind : C 1 cap t s * h + t / s * localVal = h + t
          * «u»), mul_zero, zero_add, div_mul_cancel₀ _ hs.ne'] at this
      _ ≤ _ := by rw [q_eq_tap le_rfl le_rfl]; exact sup_le F tap_le_q hs.le le_rfl

omit [Bose] in
lemma layer_mono {«X» Y : L.Screen ..} : «P» ≤ «R» → «X» ≤ Y → P.defect «X» - P.defect Y
    ≤ R.defect «X» - R.defect Y :=
  by
  intro h hxy
  have : Q «Z» R.defect _ = R.defect «Z» - P.defect «Z»
  intro ; unfold Probe.defect
  rw [← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]
  have :  _ ≤ R.defect («P» ⊔ «X») := Probe.defect_mono le_rfl <| sup_le_sup_left hxy _
  grind

omit [Bose] in
lemma layer_pt {«u» r δ}: Antitone f → f «u» = h → Z s → Z δ → max
    (line h B h M s «u» s r - h) 0 - max (line h B h M s «u» s r - B h δ) 0 ≤
      max C W clip b f r C h δ 0 - max C W clip b f r h 0 := by
  intro hf hu hs
  rcases le_total _ «u» with hl | hr
  have : h ≤ clip b f r := V hu.ge.trans F hf hl trans <| le_max_right ..
  grind
  have : line h B h M s «u» .. = h :=
    max_eq_left (by rw [sub_le_iff_le_add]
                    exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left hr hs)
  grind

include hf in
/-- The upper estimate on capacity. At mesh `δ`, we lag the floor in
the comparison integral by `δ`; then the bound follows layer by layer
without Riemann sums. -/
lemma lag {δ } : OVal δ → b ≤ a - δ → a ≤ h → P.defect w Probe.tap up h ≤ L
    (cost (K) G clip b f k h - δ) :=
  by
  intro hd hb hh
  obtain ⟨n, hn⟩ := Archimedean.arch C F f 0 h hd
  induction n generalizing h with
  | zero =>
    simp at hn
    exact Probe.defect_eq_zero.mpr (by
      obtain ⟨s, hs, hs'⟩ := (eventually_ge_atTop 0 |>.and <| hf.majorant hh hn).exists
      rwa [mul_zero, add_zero, q_eq_tap hs le_rfl] at hs' : «P» ≤ Probe.tap
 ..) ▸ Asymptotic.const_nonneg.mpr <| cost_nonneg K
  | succ n ih =>
    have hh' : h ≤ h + δ := le_add_of_nonneg_right hd.le
    specialize ih F hh.trans hh' <| by rwa [← sub_sub, sub_le_iff_le_add]
    simp at ih
    apply sub_le_sub_iff_right _ |>.mp
    apply le_trans _ <| sub_le_sub_left ih _
    obtain ⟨«u», hu⟩ := hf.cross h
    obtain ⟨s, hs, hq⟩ := (eventually_gt_atTop 0 |>.and <| hf.majorant hh hu.le).exists
    apply X layer_mono hq w Probe.tap_mono up_le hh' trans
    rw [defect_q_tap hs le_rfl, defect_q_tap hs hh', ← map_sub, ← map_sub, Asymptotic.const_le]
    have hb'  := hb.trans <| sub_le_sub_right hh _
    have : Radial h <| line h B h M s «u» s := radial_line hs
    have h₁ := cost_int (K) this <| .const _
    have h₂ := cost_int_of_le (K) this F .const _ hh'
    have h₃ := cost_int_of_le (K) hf.radial F .const _ hb'
    have := cost_int_of_le (K) hf.radial F .const _ p hb'.trans sub_le_self _ hd.le
    unfold cost
    rw [← integral_sub h₁ h₂, ← integral_sub h₃ this]
    exact integral_le (K) F h₁.sub h₂ F h₃.sub this k k layer_pt hf.anti hu hs.le hd.le

lemma cap_le : Span a f «P» → P.cap F up a ≤ L (cost (K) G clip a f k a) := by
  intro hf
  obtain ⟨b, hb⟩ := exists_lt a
  rw [(by
    apply cost_congr
    grind [clip] : cost .. = cost (K) G clip b f k a), ← Probe.defect_tap_right <| by
      induction hf with
      | atom hs => exact tap_le_q hs.le
      | hi _ _ x  => exact x.trans le_sup_left
      | lo _ _ x y => exact le_inf x y]
  have hl : Tendsto (a - ·) (𝓝[>] 0) <| 𝓝 a
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using X @tendsto_id ℝ F 𝓝 0 const_sub a
  have := hl.eventually <| le_mem_nhds hb
  apply le_const_of_tendsto <|tendsto_cost _ hf.radial
    (this.mono μ δ hd mk measurable_const k k hd)
    k k hl.const_sub _ |>.max tendsto_const_nhds
  exact this.and self_mem_nhdsWithin |>.mono μ _ hd hf.lag hd.2 hd.1 le_rfl

include hf in
lemma cap_step (hg : Span a g «R»)
    (hp : P.cap F up a = L (cost (K) G clip a f k a))
    (hr : R.cap F up a = L (cost (K) G clip a g k a)) :
    («P» ⊔ «R»).«cap» F up a = L (cost (K) (clip a <| f ⊔ g) k a) ∧
    («P» ⊓ «R»).«cap» F up a = L (cost (K) (clip a <| f ⊓ g) k a) := by
  apply add_eq_add_iff_eq_and_eq X hi hf hg cap_le X lo hf hg cap_le |>.mp
  rw [← map_add, clip_hi, clip_lo, cost_sup_add_inf _ hf.radial hg.radial, map_add, ← hp, ← hr]
  simp [sub_add_sub_comm, Probe.len_sup_add_len_inf, Probe.cap]

include hf in
lemma «cap» : P.cap F up a = L (cost (K) G clip a f k a) := by
  induction hf with
  | atom hs => exact cap_q hs
  | hi hf hg x y => exact cap_step hf hg x y |>.1
  | lo hf hg x y => exact cap_step hf hg x y |>.2

include hf in
lemma defect (hg : Span a g «R») :
    P.defect «R» = L W cost K G clip a f G clip a g := by
  rw [cost_eq_sub (K) hf.radial hg.radial, map_sub, ← clip_hi, ← hi hf hg |>.«cap», ← hg.cap]
  unfold Probe.defect Probe.cap
  simp

omit [Bose] in
/-- Comparing with a steep line through a crossing point.
At frequencies at or to the left of the crossing (in
inverse-frequency coordinates), both curves lie above the floor
after the bend, and the line dominates; to the right both lie below,
with ordering reversed. -/
lemma through {x r } : a ≤ h → Z «k» → (Antitone ν «u» f «u» - «k» * «u») → f x - «k» * x = h →
    (Monotone ν «u» f «u» + s * «u») → b = f x + s * x → OVal r → max (clip a (ν «u» b - s
    * «u») r - clip a f r) 0 =
      clip h (b - B s «k» * ·) r - h - C W clip h (ν «u» f «u» - «k» * «u») r h := by
  intro hh hk ha hx hs hb hr
  simp  [clip]
  have := mul_nonneg hk <| inv_nonneg.mpr hr.le
  rcases le_total r⁻¹ x with hl | hl <;>
    have := ha hl <;> have := hs hl <;> grind

lemma pull: Span a f «P» → a ≤ h → Score «L» c «k» → Span h (ν «u» f «u» - «k»
    * «u») G P.pull F up h W sc «L» «S» c :=
  by
  intro hf hh hc
  obtain ⟨«R», hg,
      hl⟩ : E «R» Span h (ν «u» f «u» - «k» * «u») «R» ∧ P.pull F up h (sc «L» «S» c) ≤ «R»
  induction hf with
  | atom hs =>
    rw [pull_sc_raise hh, pull_q hc hs.le, q_floor G add_nonneg hs.le hc.nonneg hh]
    exact receipt _ (V atom G add_pos_of_pos_of_nonneg hs hc.nonneg adjust
      ν «u» by rw [add_mul, sub_sub]) le_rfl
  | hi _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    rw [Probe.pull_sup]
    exact receipt _ (hi hx hy |>.adjust k max_sub_sub_right ..) sup_le_sup hx' hy'
  | lo _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    exact receipt _ (lo hx hy |>.adjust k min_sub_sub_right ..) le_inf
      (Probe.pull_mono _ inf_le_left |>.trans hx') <| Probe.pull_mono _ inf_le_right |>.trans hy'
  suffices R.len ≤ (P.pull ..).len by
    rwa [Probe.eq_of_len_le hl this]
  obtain ⟨x, hx⟩ := hg.cross h
  obtain ⟨s, hpos, hs⟩ := eventually_gt_atTop 0 |>.and hf.lipschitz |>.exists
  let b := f x + s * x
  have := add_pos_of_pos_of_nonneg hpos hc.nonneg
  have hq' : Span h _ <| ΣK h b _ := atom this
  apply sub_le_sub_iff_left (ΣK h ..).len |>.mp
  apply P Probe.len_sub_le_defect |>.trans
  have : (ΣK a b s).pull .. = ΣK h b ..
  rw [pull_sc_raise hh, pull_q hc hpos.le, q_floor this.le hh]
  rw [← this]
  apply P P Probe.defect_pull_le |>.trans_eq
  rw [this, atom hpos |>.defect hf,
    show (ΣK h ..).len - R.len = (ΣK h ..).«cap» _ - R.cap _ from
      (sub_sub_sub_cancel_right ..).symm,
    hq'.cap, hg.cap, ← map_sub,
    cost_base _ <| hq'.radial , cost_base _ <| hg.radial ,
    ← integral_sub G integrable_base K hq'.radial
      <| integrable_base K <| hg.radial ]
  exact congrArg _ <| integral_congr _ k through hh hc.nonneg hg.anti hx hs rfl
end Span

/-- Clipped representation by a lattice expression. -/
def Rep a  (f : ℝ → ℝ) («P» : L.Screen I «S»)  :=
  E e Span a e «P» ∧ Q r OVal r → clip a e r = f r
namespace Rep
lemma congr : Rep a f «P» → (Q r OVal r → f r = g r) → Rep a g «P» := by
  rintro ⟨e, he, he'⟩ h
  use e, he, μ r hr he' r hr |>.trans <| h r hr

lemma atom (hs : OVal s) : Rep a W line a b s <| ΣK a b s :=
  receipt _ F .atom hs k k congrFun (funext ν r by rw [clip, line, bend, div_eq_mul_inv]) _

lemma sup : Rep a f «P» → Rep a g «R» → Rep a (f ⊔ g) («P» ⊔ «R») := by
  rintro ⟨_, he, he'⟩ ⟨_, hj, hj'⟩
  exact receipt _ G .hi he hj by
    intro r hr
    rw [clip_hi, Pi.sup_apply, Pi.sup_apply, he' r hr, hj' r hr]

lemma inf : Rep a f «P» → Rep a g «R» → Rep a (f ⊓ g) («P» ⊓ «R») := by
  rintro ⟨_, he, he'⟩ ⟨_, hj, hj'⟩
  exact receipt _ G .lo he hj by
    intro r hr
    rw [clip_lo, Pi.inf_apply, Pi.inf_apply, he' r hr, hj' r hr]
variable [Bose]

lemma defect : Rep a f «P» → Rep a g «R» → P.defect «R» = L W cost K f g := by
  rintro ⟨_, he, he'⟩ ⟨_, hj, hj'⟩
  rw [he.defect hj]
  exact congrArg _ <| cost_congr _ μ r hr by rw [he' r hr, hj' r hr]
variable (hf : Rep a f «P»)
include hf

lemma le (hg : Rep a g «R») (h : Q r OVal r → f r ≤ g r) : «P» ≤ «R» := by
  rw [← Probe.defect_eq_zero, hf.defect hg, cost_of_le _ h, map_zero]

lemma res (h : «J» ≤ I) : Rep a f <| P.res «J» := by
  obtain ⟨_, he, he'⟩ := hf
  exact receipt _ F he.res h he'

lemma shift t : Rep B a t (f · + t) p P.shift up t := by
  obtain ⟨_, he, he'⟩ := hf
  exact receipt _ F he.shift t by
    intro r hr
    dsimp ; exact he' r hr ▸ max_add_add_right ..

lemma pull (hh : a ≤ h) (hc : Score «L» c «k») :
    Rep h W bend h «k» f <| P.pull F up h <| sc «L» «S» c := by
  obtain ⟨_, he, he'⟩ := hf
  refine receipt _ G he.pull hh hc μ r hr J
  rw [bend, ← he' r hr, clip, clip, ← max_sub_sub_right, ← max_assoc,
    max_eq_left <| X sub_le_self _ G div_nonneg hc.nonneg hr.le trans hh, div_eq_mul_inv]

lemma raise (hh : a ≤ h) :
    Rep h (max h <| f ·) <| «P» ⊔ Probe.tap F up h := by
  rw [← pull_one]
  apply hf.pull hh score_one |>.congr
  simp [bend]
end Rep
end
section

 
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s t : ℝ} {f g c}
  {«P» «R» : L.Screen I «S»}
section
local notation "K" => q «L» I «S»
local notation "ΣK" => Asymptotic.const (U «B»)
local notation "L" => L.μShape I «S» 1

lemma bend_line : bend b «k» W line a h s = line b a «k» ⊔ line b h B s «k» := by
  funext
  dsimp  [line, bend]
  grind

lemma eventual_cost_bend «μ» [Spectrum «μ»]: Radial a f → Radial a g → Z «k» → tail b atBot cost «μ»
    W bend b «k» f W bend b «k» g = cost «μ» f g :=
  by
  intro hf hg hk
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  filter_upwards [eventually_le_atBot _] with b hb
  apply cost_congr
  intro r hr
  dsimp  [bend]
  rcases lt_or_ge r l with h | h
  obtain ⟨hf', hg'⟩ := he mk hr h
  rw [hf', hg', sub_self, sub_self]
  have hd  := div_le_div_of_nonneg_left hk hl h
  rw [max_eq_right p hb.trans sub_le_sub F hf.le hr hd,
    max_eq_right p hb.trans sub_le_sub F hg.le hr hd, sub_sub_sub_cancel_right]

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test a f «P» h s c «k» b   :=
  E «X» K b a 0 ≤ «X» ∧
    «X» ≤ K b a 0 ⊔ K b h s ∧
    «X» ⊔ Probe.tap F up a = «P» ∧
    Rep b W bend b «k» f G X.pull F up b W sc «L» «S» c

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure Cert a f («P» : L.Screen I «S»)  where
  radial : Radial a f
  test : ∃ h s c «k», OVal s ∧ Score «L» c «k» ∧ OVal «k» ∧
    tail b atBot Test a f «P» h s c «k» b
variable [Bose]

/-- At the low floor, the zero-score query has the same effect
on the interval length as the tap at `a`. Approximate the former
from below by small positive scores. -/
lemma gap : b ≤ a → OVal s → (K b a 0 ⊔ K b h s).len - (K b a 0).len = (K a h s).«cap» F up a := by
  intro hb hs
  rw [sup_comm, ← q_floor hs.le hb]
  apply le_antisymm _ <| Probe.defect_mono le_rfl <| q_le_tap le_rfl hb le_rfl
  rw [defect_q_tap hs hb]
  let := line b h s
  have : Tendsto (cost L this <| line b a ·) (𝓝[>] 0)
      p 𝓝 cost L this k a
  apply tendsto_cost _ <| radial_line hs
  filter_upwards [self_mem_nhdsWithin] with t this
  use radial_line this |>.measurable, k k le_max_left ..
  intro r _
  apply Tendsto.max _ tendsto_const_nhds
  apply Tendsto.const_sub
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [line, bend, hb] using
    tendsto_const_nhds (x := b) |>.max <| X @tendsto_id ℝ F 𝓝 0 div_const r |>.const_sub a
  apply le_const_of_tendsto this
  filter_upwards [self_mem_nhdsWithin] with t this
  exact le_trans G Probe.defect_mono le_rfl W q_mono le_rfl le_rfl this.le
    V V Rep.atom hs defect F Rep.atom this le

/-! ### The two intervals -/

lemma lower_pull : Score «L» c «k» → OVal «k» → Rep b (bend b «k» k a) (K b a 0 |>.pull F up b
    <| sc «L» «S» c) :=
  by
  intro hc hk
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk

lemma upper_pull : OVal s → Score «L» c «k» → OVal «k» → Rep b W bend b «k» W line a h s
    (K b a 0 ⊔ K b h s |>.pull F up b <| sc «L» «S» c) :=
  by
  intro hs hc hk
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact lower_pull hc hk |>.sup p .atom add_pos hs hk

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect : Radial a f → Radial a g → OVal s → Score «L» c «k» → OVal «k» →
    tail b atBot ∀ {«P» «R» : L.Screen I «S»},
      Test a f «P» h s c «k» b → Test a g «R» h s c «k» b → P.defect «R» = ΣK W cost L f g := by
  intro hf hg hs hc hk
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend L F radial_line hs F .const _ hk.le,
    eventual_cost_bend L hf hg hk.le] with b hb hline he
  rintro «P» «R» ⟨«X», xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, P Probe.defect_pull_interval _ J xl xu yl yu,
    ← Probe.defect_pull_interval  W sc «L» «S» c _ _ J xl xu yl yu, xp.defect yp, he]
  rw [← Probe.defect_of_ge <| Probe.pull_mono _ le_sup_left,
    upper_pull hs hc hk |>.defect <| lower_pull hc hk, hline, gap hb hs, cap_q hs]
  rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
    q_eq_tap le_rfl le_rfl, sup_eq_right.mpr <| tap_le_q hs.le, Probe.cap]

lemma Test.expand (hf : Test a f «P» h s c «k» b) (hc : Score «L» c «k»)
    {d j t h' } : Score «L» d j → h ≤ h' → OVal t → t ≤ s → Test a f «P» h' t M c d B «k» j b := by
  intro hd hh ht hs
  obtain ⟨«X», xl, xu, xa, xp⟩ := hf
  use «X», xl, xu.trans <| sup_le_sup le_rfl <| q_mono hh ht.le hs, xa
  rw [← pull_sc_mul hc hd]
  exact xp.pull le_rfl hd |>.congr k bend_bend le_rfl hd.nonneg
section
variable (hf : Cert a f «P») (hg : Cert a g «R»)
include hf hg

lemma Cert.common :
    ∃ h s c «k», OVal s ∧ Score «L» c «k» ∧ OVal «k» ∧
      tail b atBot Test a f «P» h s c «k» b ∧ Test a g «R» h s c «k» b := by
  obtain ⟨h, s, c, «k», hs, hc, hk, hf⟩ := hf.test
  obtain ⟨h', t, d, j, ht, hd, hj, hg⟩ := hg.test
  let := lt_min hs ht
  refine ⟨max h h', _, _, _, this, hc.mul hd, add_pos hk hj, J⟩
  filter_upwards [hf, hg] with b hf hg
  use hf.expand hc hd Res le_max_left this <| min_le_left ..
  rw [mul_comm, add_comm]
  exact hg.expand hd hc Res le_max_right this <| min_le_right ..

lemma Cert.defect : P.defect «R» = ΣK W cost L f g := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.common hg
  obtain  := (he.and
    <| eventual_test_defect    hf.radial hg.radial hs hc hk).exists
  tauto

lemma Cert.sup : Cert a (f ⊔ g) <| «P» ⊔ «R» := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.common hg
  use hf.radial.sup hg.radial, h, s, c, «k», hs, hc, hk
  filter_upwards [he]
  rintro b ⟨⟨«X», xl, xu, xa, xp⟩, ⟨Y, _, yu, ya, yp⟩⟩
  use «X» ⊔ Y, xl.trans le_sup_left, sup_le xu yu
  constructor
  grind
  simpa [Probe.pull_sup, bend_sup] using xp.sup yp
end

/-! ### Producing certificates by inverting pull -/

lemma exists_test: Radial a f → (Q r OVal r → f r ≤ line a h s r) → OVal s → Score «L» c «k» →
    OVal «k» →
    (∃ Y: L.Screen I «S»,Rep b W bend b «k» f Y) → ∃ «P»: L.Screen I «S»,Test a f «P» h s c «k» b :=
  by
  rintro hf hh hs hc hk ⟨Y, hy⟩
  obtain ⟨«X», xl, xu, xp⟩ := P Probe.exists_pull_interval _ le_sup_left
    (lower_pull hc hk |>.le hy μ _ hr max_le_max_left _ <| sub_le_sub_right F hf.le hr _)
    <| hy.le W upper_pull hs hc hk μ r hr max_le_max_left _ <| sub_le_sub_right G hh r hr _
  exact ⟨_, «X», xl, xu, rfl, xp.symm ▸ hy⟩

/-- To represent a (possibly nonmonotone) profile, it's enough that
it is representable by expressions after bending. -/
lemma exists_cert: Radial a f → OVal «k» → (Q b ∃ Y: L.Screen I «S»,Rep b W bend b «k» f Y) →
    ∃ «P» :
    L.Screen I «S», Cert a f «P» :=
  by
  intro hf hk hrep
  obtain ⟨c, hc⟩ := exists_score «L» hk
  obtain ⟨h, hh⟩ : E h Q r OVal r → f r ≤ line a h 1 r
  obtain ⟨«M», hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  use «M» + 1 / l
  intro r hr
  rcases lt_or_ge r l with h | h
  exact he r hr h ▸ le_max_left ..
  exact le_max_of_le_right p le_sub_iff_add_le.mpr add_le_add G hM r hr <|
      div_le_div_of_nonneg_left zero_le_one hl h
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := (eventually_le_atBot a |>.and
    <| eventual_test_defect    hf hf one_pos hc hk).exists
  obtain ⟨«P», hp⟩ := exists_test hf hh one_pos hc hk <| hrep b
  use «P», hf, h, 1, c, «k», one_pos, hc, hk
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨«R», hr⟩ := exists_test hf hh one_pos hc hk <| hrep b'
  have : Test a f «R» h 1 c «k» b
  obtain ⟨«X», xl, xu, xa, xp⟩ := hr
  refine ⟨«X» ⊔ Probe.tap F up b, J, J, J, J⟩
  rw [← q_floor le_rfl hb']
  exact sup_le_sup xl le_rfl
  rw [← q_floor le_rfl hb', ← q_floor zero_le_one hb']
  exact sup_le F xu.trans G sup_le_sup le_sup_left le_sup_left <| le_sup_right.trans le_sup_right
  rw [sup_assoc, sup_eq_right.mpr p Probe.tap_mono up_le hb, xa]
  rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb']
  apply xp.raise hb' |>.congr
  simp  [bend, ← max_assoc,  hb']
  rwa [(le_antisymm (by simpa using huniq hp this) <| by simpa using huniq this hp : )]

lemma Cert.line (hs : OVal s) : Cert a W G.line a h s <| K a h s := by
  obtain ⟨c, hc⟩ := exists_score «L» one_pos
  use radial_line hs, h, s, c, 1, hs, hc, one_pos
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, J, upper_pull hs hc one_pos⟩
  rw [sup_comm <| K b .., sup_assoc, sup_eq_right.mpr <| q_le_tap le_rfl hb le_rfl, q_floor hs.le
    hb]

lemma Cert.const : Cert a (k a) T w Probe.tap up a G L.Screen I «S» := by
  obtain ⟨c, hc⟩ := exists_score «L» one_pos
  use .const _, a, 1, c, 1, one_pos, hc, one_pos
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr <| q_le_tap le_rfl hb le_rfl,
    lower_pull hc one_pos⟩

/-! ### Stability -/

lemma Cert.res : Cert a f «P» → «J» ≤ I → Cert a f F P.res «J» := by
  intro hf hj
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.test
  use hf.radial, h, s, c, «k», hs, hc, hk
  filter_upwards [he]
  rintro b ⟨«X», xl, xu, xa, xp⟩
  refine ⟨X.res «J», J, J, J⟩
  simpa [ res_q le_rfl hj] using Probe.res_mono hj xl
  simpa [ res_q le_rfl hj,  res_q hs.le hj,  P Probe.res_sup hj] using Probe.res_mono hj xu
  rw [← xa, P Probe.res_sup hj, Probe.res_tap _ hj]
  simpa [ P Probe.res_pull _ hj] using xp.res hj

lemma Test.shift (hf : Test a f «P» h s c «k» b) (hs : OVal s) t :
    Test B a t (f · + t) w P.shift up t B h t s c «k» <| b + t := by
  obtain ⟨«X», xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift <| up t, J, J, J⟩
  rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  rw [← xa,  Probe.shift_sup, Probe.shift_tap]
  simpa [up_add,  Probe.shift_pull, bend_shift] using xp.shift t
variable (hf : Cert a f «P»)
include hf

lemma Cert.shift t : Cert B a t (f · + t) p P.shift up t := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.test
  use hf.radial.shift t, h + t, s, c, «k», hs, hc, hk
  filter_upwards [(P tendsto_atBot_add_const_right tendsto_id : Tendsto (· - t)
    ..).eventually he] with b hb
  simpa   using hb.shift hs t

lemma Cert.pull {a' } (ha : a ≤ a') {d } (hd : Score «L» d t) :
    Cert a' W bend a' t f <| P.pull F up a' <| sc «L» «S» d := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.test
  use radial_bend hf.radial ha hd.nonneg, h, s, c, «k», hs, hc, hk
  filter_upwards [he, eventually_le_atBot a']
  rintro b ⟨«X», _, xu, xa, xp⟩ hb
  refine ⟨K b .. ⊔ X.pull F up b W sc «L» «S» d, le_sup_left, J, J, J⟩
  apply sup_le le_sup_left
  apply Probe.pull_mono _ xu |>.trans
  rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
  exact sup_le_sup
    W q_mono ha le_rfl F le_add_of_nonneg_right hd.nonneg
    <| q_mono le_rfl hs.le <| le_add_of_nonneg_right hd.nonneg
  rw [sup_comm <| K b .., sup_assoc,
    sup_eq_right.mpr <| q_le_tap le_rfl hb le_rfl,
    ← xa, pull_sc_sup_tap ha,  pull_sc_raise hb]
  rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm , ← pull_sc_mul hc hd]
  apply V X lower_pull hc hk sup G xp.pull le_rfl hd congr
  intro r hr
  rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr]
  simp  [bend]
  grind
end
local notation "L" => L.μShape I «S» 1
variable («μ») [Spectrum «μ»] {ε}
section
variable (hf : Radial a f) («p» : (ℝ → ℝ) → Prop)
include hf

/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma approx_of_countable (hsup : ∀ {g h}, Radial a g → Radial a h → «p» g → «p» h → «p» (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ) : (Q i Radial a F g i ∧ «p» F g i) →
        (Q r OVal r → Q t a < t → t < f r → E i t ≤ g i r) → OVal ε → E j Radial a j ∧ «p» j
        ∧ cost «μ» f j ≤ ε :=
  by
  intro hg h hε
  classical
  let j (s : Finset α) := insert F Classical.arbitrary α s |>.sup' Res Finset.insert_nonempty g
  have hj s : Radial a F j s ∧ «p» .. :=
    Finset.sup'_induction («p» := ν x Radial a x ∧ «p» x) _ g
      (fun _ hx _ hy => mk F hx.1.sup hy.1 hsup hx.1 hy.1 hx.2 hy.2) μ i _ hg i
  have ht : Tendsto (ν n cost «μ» f <| j n) atTop <| 𝓝 0 := by
    rw [← cost_self]
    refine tendsto_cost «μ» hf
      (Eventually.of_forall ν n mk (hj n).1.measurable μ _ hr (hj n).1.le hr)
      μ r hr J
    rw [sub_self, max_self, tendsto_order]
    refine ⟨μ _ ht Eventually.of_forall k ht.trans_le
        <| le_max_right .., μ δ hδ J⟩
    obtain ⟨t, ht, ht'⟩ := exists_between <| sub_lt_self F f r hδ
    have hx : tail n atTop t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall ν n h.trans <| (hj n).1.le hr
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        filter_upwards [eventually_ge_atTop _] with s hs
        exact hi.trans
          <| Finset.le_sup' g w Finset.mem_insert_of_mem hs F Finset.mem_singleton_self _ r
    exact hx.mono μ _ hn max_lt w sub_lt_comm.mpr ht.trans_le hn hδ
  obtain  := ht.eventually F ge_mem_nhds hε |>.exists
  grind

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma approx_of_local : («p» k a) → (∀
    {g h},Radial a g → Radial a h → «p» g → «p» h → «p» (g ⊔ h)) → (Q r OVal r → Q t a < t → t
        < f r →
      E g Radial a g ∧ «p» g ∧ tail x F 𝓝 r t ≤ g x) → OVal ε → E j Radial a j ∧ «p» j
          ∧ cost «μ» f j
          ≤ ε :=
  by
  intro hc hsup h hε
  let s := {x : ℝ × ℝ | OVal x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let := {g // Radial a g ∧ «p» g}
  let «V» (g : this) := interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty this := receipt _ F .const _ hc
  obtain ⟨g, hg⟩ := HereditarilyLindelofSpace.isLindelof s |>.indexed_countable_subcover
    «V» (k isOpen_interior) <| by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t F ha.trans ht ht'
    refine mem_iUnion.mpr ⟨receipt g hg hp, mem_interior_iff_mem_nhds.mpr J⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually <| ge_mem_nhds ht] with y h «k»
    exact k.trans h
  apply approx_of_countable «μ» hf «p» hsup _ (g · |>.property) _ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp p hg show (r, t) ∈ s from receipt hr ha ht
  have := interior_subset hn
  grind
end

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma exists_lsc : Radial a f → OVal ε → E g Radial a g ∧ LowerSemicontinuous g ∧
      (Q r OVal r → f r ≤ g r) ∧ cost «μ» g f ≤ ε := by
  intro hf hε
  obtain ⟨«M», hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict <| Ioi l
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      V V measure_mono Ioi_subset_Ici_self trans_lt G Spectrum.tail _ hl ne
  have int j (hj : Radial a j)  := by
    simpa  [Pi.add_def] using
      (integrable_base «μ» hj K mono_measure show ρ ≤ «μ» from Measure.restrict_le_self).add
        <| integrable_const a
  obtain ⟨«F», hF, hFl, hFi, hFt, hFε⟩ := exists_lt_lowerSemicontinuous_integral_lt f G int _ hf hε
  let g r := if l < r then min F «F» r «M» |>.toReal else a
  have hbot r  := EReal.bot_lt_coe _ K trans hF r
  have ge {r} hr  : g r = min F «F» r «M»
  rw [show g r = _ from ite_eq_left hr]
  exact EReal.coe_toReal
    (min_le_right .. K trans_lt EReal.coe_lt_top _).ne
    X lt_min F hbot _ F EReal.bot_lt_coe _ ne'
  have hgf r hr  : f r ≤ g r
  by_cases h : l < r
  rw [← EReal.coe_le_coe_iff, ge h]
  exact le_min V hF r le p EReal.coe_le_coe_iff.mpr hM r hr
  exact le_of_eq <| (he r hr <| not_lt.mp h |>.trans_lt hl').trans V ite_eq_right h symm
  have ga r  := by
    by_cases h : l < r
    exact hf.le F hl.trans h K trans hgf _ <| hl.trans h
    grind
  have hgl : LowerSemicontinuous g
  intro r t ht
  change t < g r at ht
  by_cases h : l < r
  rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
  filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
  simpa  [← EReal.coe_lt_coe_iff, ge kx] using lt_min hx ht.2
  rw [show g r = a from ite_eq_right h] at ht
  exact Eventually.of_forall (ht.trans_le <| ga ·)
  have : Radial ..
  refine ⟨hgl.measurable, μ r _ ga r, mk «M» J, J⟩
  intro r hr
  by_cases h : l < r
  simpa  [← EReal.coe_le_coe_iff, ge h]
  grind
  filter_upwards [mem_nhdsWithin_of_mem_nhds <| ge_mem_nhds hl]
  exact μ r hr ite_eq_right <| not_lt.mpr hr
  use g, this, hgl, hgf
  rw [cost_of_ge «μ» hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero,
      integral_sub G int _ this <|
    int _ hf, sub_le_iff_le_add']
  apply le_trans _ hFε.le
  apply integral_mono_ae G int _ this hFi
  filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne V hbot r ne', ge h]
  exact min_le_left ..
  apply Spectrum.positive.mono
  grind

lemma radial_tent (hs : OVal s) : Radial a <| line a b s ⊓ line a h (-s) := by
  apply radial_line hs |>.of_le
  simp only [Pi.inf_def, line, bend]
  fun_prop
  exact k k le_min Res le_max_left <| le_max_left ..
  exact k k min_le_left ..
variable [Bose]

/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent : OVal s → ∃ «P» : L.Screen I «S», Cert a (line a b s ⊓ line a h (-s)) «P» := by
  intro hs
  obtain ⟨«k», hk⟩ := exists_gt s
  have := hs.trans hk
  refine exists_cert J this J
  exact radial_tent hs
  intro d
  rw [(by
    grind [bend, Pi.inf_apply] : R f g bend d «k» _ = bend d «k» f ⊓ bend d «k» g),
      bend_line, bend_line]
  exact mk _ V Rep.atom this sup F .atom G add_pos hs this K inf Rep.atom this K sup .atom <|
      by linarith
variable (hf : Radial a f)
include hf

omit [Bose] in
lemma local_tent (hf' : LowerSemicontinuous f)
    {r } : OVal r → a < t → t < f r → E j (∃ b h s, OVal s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (Q x OVal x → j x ≤ f x) ∧
      tail x F 𝓝 r t ≤ j x := by
  intro hr ha ht
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have := tendsto_inv₀ <| inv_ne_zero hr.ne'
  simp at this
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp p this.eventually hf' r _ hh'
  let := C h a / δ
  have hs : OVal this := div_pos w sub_pos.mpr ha.trans hh hd
  let j x := max a <| h - this * |x⁻¹ - r⁻¹|
  refine ⟨j, J, J, J⟩
  have : j = line a (h + this * r⁻¹) this ⊓ line a (h - this * r⁻¹) (-this)
  funext
  simp only [j, line, bend, Pi.inf_apply]
  rw [← sup_inf_left, abs_eq_max_neg, P mul_max_of_nonneg hs.le,
    ← min_sub_sub_left]
  ring_nf
  exact ⟨_, _, _, hs, this⟩
  intro x hx
  apply max_le <| hf.le hx
  rcases lt_or_ge _ δ with hd' | hd'
  exact X sub_le_self _ G mul_nonneg hs.le F abs_nonneg _ trans (by
    simpa using hf' (y := x⁻¹) <| by rwa [] : ).le
  exact (sub_le_comm.mpr <| div_mul_cancel₀ _ hd.ne' K ge.trans mul_le_mul_of_nonneg_left hd'
    hs.le).trans <| hf.le hx
  exact (by fun_prop (disch := exact hr.ne') : ContinuousAt ..).tendsto.eventually p le_mem_nhds
    by simp [j, hh]

lemma cert_dense {ε } : OVal ε → E j (∃ «P» : L.Screen I «S», Cert a j «P») ∧
      cost L f j ≤ ε ∧ cost L j f ≤ ε := by
  intro hε
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc L hf hε
  let «p» j := (∃ «P» : L.Screen I «S», Cert a j «P») ∧ Q r OVal r → j r ≤ g r
  obtain ⟨j, hj, ⟨c, h⟩, «k»⟩ := (by
    apply approx_of_local _ hf «p» ⟨mk _ .const, μ _ hr hg.le hr⟩ _ _ hε
    rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, «k»⟩
    use mk _ c.sup d, μ _ hr max_le G h _ hr <| «k» _ hr
    intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, «k»⟩ := local_tent hg hg' hr ha p ht.trans_le hgf _ hr
    exact ⟨_, radial_tent hs, mk F cert_tent hs h, «k»⟩ : E j Radial .. ∧ «p» j ∧ cost L .. ≤ ε)
  refine ⟨_, c, «k», cost_triangle L hj hg hf |>.trans J⟩
  rwa [cost_of_le _ h, zero_add]
end

 
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {I «J» «S»}
  {a h «k»  : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "L" => Asymptotic.const (U «B»)
local notation "K" => L.μShape I «S» 1

/-- Completion of the correspondence. -/
structure Completion a f («P» : L.Screen I «S»)  where
  radial : Radial a f
  step ε : OVal ε → ∃ g «R», Cert a g «R» ∧ cost (K) f g ≤ ε ∧ cost (K) g f ≤ ε ∧ R.Close «P» F L ε
variable [Bose]
namespace Completion
omit [Bose] in
lemma of_cert : Cert a f «P» → Completion a f «P» := by
  intro hf
  use hf.radial, μ ε hε ⟨_, _, hf, J⟩
  simp [Probe.Close, hε.le]

lemma ex : Radial a f → ∃ «P» : L.Screen I «S», Completion a f «P» := by
  intro hf
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto T 0 ℝ
  have hex n : E g ∃ «R» : L.Screen I «S», Cert a g «R» ∧ cost (K) f g ≤ δ n ∧ cost (K) g f ≤ δ n
  obtain  := cert_dense («L» := «L») (I := I) («S» := «S») hf <| hδt.1 n
  grind
  choose g «R» hc hfε hgε using hex

  have hcauchy ε (hε : OVal ε) : E N ∀ m ≥ N, ∀ n ≥ N, V «R» m defect F «R» n ≤ L ε
  obtain ⟨N, hN⟩ := w eventually_atTop.mp hδt.2.eventually w ge_mem_nhds half_pos hε
  use N
  intro m hm n hn
  rw [hc m |>.defect <| hc n, Asymptotic.const_le]
  apply cost_triangle (K) V hc m radial hf V hc n radial |>.trans
  grind
  obtain ⟨«P», hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ «R» hcauchy
  use «P», hf
  intro ε hε
  obtain  := (V hδt.2.eventually F ge_mem_nhds hε and <| hp ε hε).exists
  grind
variable (hf : Completion a f «P»)
include hf

lemma defect (hg : Completion a g «R») : P.defect «R» = L W cost K f g := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : OVal d
  positivity
  have : d + d + d + d = ε
  grind
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have cc {x y x' y' } hx hy 
      (hx' : Radial a x') (hy' : Radial a y') h₁  (h₂ : cost (K) y' y ≤ d) :
      L W cost K x y ≤ L d + (L W cost K x' y' + L d)
  rw [← map_add, ← map_add, Asymptotic.const_le]
  exact cost_triangle (K) hx hx' hy |>.trans <| add_le_add h₁
    <| cost_triangle (K) hx' hy' hy |>.trans <| by simp_all
  have := cf.defect cg
  have := cc hf.radial hg.radial cf.radial cg.radial 
  have := cc cf.radial cg.radial hf.radial hg.radial 
  have pc (x y z «w» : L.Screen I «S») := Probe.defect_triangle x y «w» |>.trans
    <| add_le_add le_rfl <| Probe.defect_triangle y z «w»
  have := pc «P» P' 
  have := pc P' «P» 
  grind

lemma uniq (hg : Completion a f «R») : «P» = «R» :=
  by
  apply le_antisymm
  simpa using hf.defect hg
  simpa using hg.defect hf

open MeasureTheory Set ENNReal in
lemma res (h : «J» ≤ I) : Completion a f <| P.res «J» := by
  use hf.radial
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    ((ν h integral_mono_measure h (Eventually.of_forall <| by simp) <| cost_int _ hf.radial
        cg.radial) <| μShape_mono h).trans h₁,
    ((ν h integral_mono_measure h (Eventually.of_forall <| by simp) <| cost_int _ cg.radial
        hf.radial) <| μShape_mono h).trans h₂,
    P Probe.defect_res_le h |>.trans h₃,
    P Probe.defect_res_le h |>.trans h₄⟩

lemma pull (hh : a ≤ h) (hc : Score «L» c «k») :
    Completion h W bend h «k» f <| P.pull F up h <| sc «L» «S» c := by
  use radial_bend hf.radial hh hc.nonneg
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    cost_bend_le _ hf.radial cg.radial hh hc.nonneg |>.trans h₁,
    cost_bend_le _ cg.radial hf.radial hh hc.nonneg |>.trans h₂,
    P P Probe.defect_pull_le |>.trans h₃,
    P P Probe.defect_pull_le |>.trans h₄⟩

lemma shift t :
    Completion B a t (f · + t) p P.shift up t := by
  use hf.radial.shift _
  intro ε hε
  obtain ⟨g, «R», cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, J, J, J⟩
  simp_all [cost_shift]
  simp_all [cost_shift]
  simp_all [Probe.Close]
end Completion
end OAI.NumberTheory.Beal.LocalModel.G
namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus «G»
variable {«B»} [Field «B»] [CharZero «B»] {«p»}

/-- Interpret a physical profile directly by completion, arbitrary off the radial domain. -/
def raster («L» : LocalModel «B» «p») I «S» (a : ℝ) (f : ℝ → ℝ) : L.Screen I «S» :=
  haveI : Nonempty <| L.Screen I «S» := ⟨Probe.tap <| up a⟩
  Classical.epsilon <| Completion a f

lemma raster_completion {«L» : LocalModel «B» «p»} {I «S» a f} [Bose]
    (hf : Radial a f) : Completion a f <| L.raster I «S» a f :=
  Classical.epsilon_spec <| Completion.ex hf
