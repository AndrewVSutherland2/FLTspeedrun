-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.RasterExpression
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s t : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
section
local notation "K" => q «L» I «S»
local notation "p" => Asymptotic.const (U «B»)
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
  rw [max_eq_right <| hb.trans <| sub_le_sub F hf.le hr hd,
    max_eq_right <| hb.trans <| sub_le_sub F hg.le hr hd, sub_sub_sub_cancel_right]

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test (a : ℝ) (f : ℝ → ℝ) («P» : L.Screen I «S») (h s : ℝ) (c : «B») («k» b : ℝ)  :=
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
  let localVal := line b h s
  have ht : Tendsto (cost L localVal <| line b a ·) (𝓝[>] 0)
      <| 𝓝 <| cost L localVal k a
  apply tendsto_cost _ <| radial_line hs
  filter_upwards [self_mem_nhdsWithin] with t ht
  use radial_line ht |>.measurable, μ _ _ le_max_left ..
  intro r _
  apply Tendsto.max _ tendsto_const_nhds
  apply Tendsto.const_sub
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [line, bend, hb] using
    tendsto_const_nhds (x := b) |>.max <| X @tendsto_id ℝ F 𝓝 0 div_const r |>.const_sub a
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_trans G Probe.defect_mono le_rfl W q_mono le_rfl le_rfl ht.le
    V V Rep.atom hs defect F Rep.atom ht le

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
  exact lower_pull hc hk |>.sup <| .atom <| add_pos hs hk

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect : Radial a f → Radial a g → OVal s → Score «L» c «k» → OVal «k» →
    tail b atBot ∀ {«P» «R» : L.Screen I «S»},
      Test a f «P» h s c «k» b → Test a g «R» h s c «k» b → P.defect «R» = p W cost L f g := by
  intro hf hg hs hc hk
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend L F radial_line hs F .const _ hk.le,
    eventual_cost_bend L hf hg hk.le] with b hb hline he
  rintro «P» «R» ⟨«X», xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ J xl xu yl yu,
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
  let localVal := lt_min hs ht
  refine ⟨max h h', _, _, _, localVal, hc.mul hd, add_pos hk hj, J⟩
  filter_upwards [hf, hg] with b hf hg
  use hf.expand hc hd Res le_max_left localVal <| min_le_left ..
  rw [mul_comm, add_comm]
  exact hg.expand hd hc Res le_max_right localVal <| min_le_right ..

lemma Cert.defect : P.defect «R» = p W cost L f g := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    <| eventual_test_defect    hf.radial hg.radial hs hc hk).exists
  exact hd hx hy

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
  obtain ⟨«X», xl, xu, xp⟩ := Probe.exists_pull_interval _
    _ _ le_sup_left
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
  exact le_max_of_le_right <| le_sub_iff_add_le.mpr
    <| add_le_add G hM r hr <| div_le_div_of_nonneg_left zero_le_one hl h
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := (eventually_le_atBot a |>.and
    <| eventual_test_defect    hf hf one_pos hc hk).exists
  obtain ⟨«P», hp⟩ := exists_test hf hh one_pos hc hk <| hrep b
  use «P», hf, h, 1, c, «k», one_pos, hc, hk
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨«R», hr⟩ := exists_test hf hh one_pos hc hk <| hrep b'
  have hr' : Test a f «R» h 1 c «k» b
  obtain ⟨«X», xl, xu, xa, xp⟩ := hr
  refine ⟨«X» ⊔ Probe.tap F up b, J, J, J, J⟩
  rw [← q_floor le_rfl hb']
  exact sup_le_sup xl le_rfl
  rw [← q_floor le_rfl hb', ← q_floor zero_le_one hb']
  exact sup_le F xu.trans G sup_le_sup le_sup_left le_sup_left <| le_sup_right.trans le_sup_right
  rw [sup_assoc, sup_eq_right.mpr <| Probe.tap_mono <| up_le hb, xa]
  rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb']
  apply xp.raise hb' |>.congr
  intro r _
  simp only [bend, ← max_assoc, max_eq_left hb']
  rwa [(le_antisymm (by simpa using huniq hp hr') <| by simpa using huniq hr' hp : )]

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
  refine ⟨X.res «J», J, J, J, J⟩
  simpa [ res_q le_rfl hj] using Probe.res_mono hj xl
  simpa [← res_q le_rfl hj, ← res_q hs.le hj,  Probe.res_sup _ _ hj] using Probe.res_mono hj xu
  rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  simpa [ Probe.res_pull _ _ _ hj] using xp.res hj

lemma Test.shift (hf : Test a f «P» h s c «k» b) (hs : OVal s) t :
    Test B a t (f · + t) w P.shift up t B h t s c «k» <| b + t := by
  obtain ⟨«X», xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift <| up t, J, J, J, J⟩
  rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  simpa [up_add,  Probe.shift_pull, bend_shift] using xp.shift t

variable (hf : Cert a f «P»)
include hf
lemma Cert.shift t : Cert B a t (f · + t) <| P.shift <| up t := by
  obtain ⟨h, s, c, «k», hs, hc, hk, he⟩ := hf.test
  use hf.radial.shift t, h + t, s, c, «k», hs, hc, hk
  filter_upwards [(tendsto_atBot_add_const_right _ _ tendsto_id : Tendsto (· - t)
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
  rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm .., ← pull_sc_mul hc hd]
  apply V X lower_pull hc hk sup G xp.pull le_rfl hd congr
  intro r hr
  rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr]
  simp only [bend, add_div]
  grind
end

local notation "L" => L.μShape I «S» 1
section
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
  have hj (s) : Radial a F j s ∧ «p» F j s :=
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
        filter_upwards [eventually_ge_atTop ({i} : Finset α)] with s hs
        exact hi.trans
          <| Finset.le_sup' g w Finset.mem_insert_of_mem hs F Finset.mem_singleton_self _ r
    exact hx.mono μ _ hn max_lt w sub_lt_comm.mpr ht.trans_le hn hδ
  obtain ⟨n, hn⟩ := ht.eventually F ge_mem_nhds hε |>.exists
  exact ⟨_, hj n |>.1, hj n |>.2, hn⟩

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
  let localVal := {g // Radial a g ∧ «p» g}
  let «V» (g : localVal) := interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty localVal := receipt _ F .const _ hc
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
  obtain ⟨n, hn⟩ := mem_iUnion.mp <| hg <| show (r, t) ∈ s from receipt hr ha ht
  have hx := interior_subset hn
  use n, hx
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
      (integrable_base «μ» hj |>.mono_measure <| show ρ ≤ «μ» from Measure.restrict_le_self).add
        <| integrable_const a
  obtain ⟨«F», hF, hFl, hFi, hFt, hFε⟩ := exists_lt_lowerSemicontinuous_integral_lt f G int _ hf hε
  let g r := if l < r then min F «F» r «M» |>.toReal else a
  have hbot r  := EReal.bot_lt_coe _ |>.trans <| hF r
  have ge {r} (hr : l < r) : g r = min F «F» r «M»
  rw [show g r = _ from ite_eq_left hr]
  exact EReal.coe_toReal
    (min_le_right .. |>.trans_lt <| EReal.coe_lt_top _).ne
    X lt_min F hbot _ F EReal.bot_lt_coe _ ne'
  have hgf r (hr : OVal r) : f r ≤ g r
  by_cases h : l < r
  rw [← EReal.coe_le_coe_iff, ge h]
  exact le_min V hF r le <| EReal.coe_le_coe_iff.mpr <| hM r hr
  exact le_of_eq <| (he r hr <| not_lt.mp h |>.trans_lt hl').trans V ite_eq_right h symm
  have ga r  := by
    by_cases h : l < r
    exact V hf.le F hl.trans h trans <| hgf _ <| hl.trans h
    exact ite_eq_right h |>.ge
  have hgl : LowerSemicontinuous g
  intro r t ht
  change t < g r at ht
  by_cases h : l < r
  rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
  filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
  simpa  [← EReal.coe_lt_coe_iff, ge kx] using lt_min hx ht.2
  rw [show g r = a from ite_eq_right h] at ht
  exact Eventually.of_forall (ht.trans_le <| ga ·)
  have hg : Radial a g
  refine ⟨hgl.measurable, μ r _ ga r, mk «M» J, J⟩
  intro r hr
  by_cases h : l < r
  simpa  [← EReal.coe_le_coe_iff, ge h]
  grind
  filter_upwards [mem_nhdsWithin_of_mem_nhds <| ge_mem_nhds hl]
  exact μ r hr ite_eq_right <| not_lt.mpr hr
  use g, hg, hgl, hgf
  rw [cost_of_ge «μ» hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero, integral_sub G int _ hg <|
    int _ hf, sub_le_iff_le_add']
  apply le_trans _ hFε.le
  apply integral_mono_ae G int _ hg hFi
  filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne V hbot r ne', ge h]
  exact min_le_left ..
  apply Spectrum.positive.mono
  intro r hr hlo
  rw [show g r = a from ite_eq_right hlo, he r hr <| not_lt.mp hlo |>.trans_lt hl', sub_self]
end

lemma radial_tent (hs : OVal s) : Radial a <| line a b s ⊓ line a h (-s) := by
  apply radial_line hs |>.of_le
  simp only [Pi.inf_def, line, bend]
  fun_prop
  exact μ _ _ le_min Res le_max_left <| le_max_left ..
  exact μ _ _ min_le_left ..

variable [Bose]
/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent : OVal s → ∃ «P» : L.Screen I «S», Cert a (line a b s ⊓ line a h (-s)) «P» := by
  intro hs
  obtain ⟨«k», hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert J hk' J
  exact radial_tent hs
  intro d
  rw [(by
    grind [bend, Pi.inf_apply, sup_inf_left] : R f g bend d «k» _ = bend d «k» f ⊓ bend d «k» g),
      bend_line, bend_line]
  exact mk _ V V Rep.atom hk' sup F .atom G add_pos hs hk' inf
    <| Rep.atom hk' |>.sup <| .atom <| by linarith

variable (hf : Radial a f)
include hf
omit [Bose] in
lemma local_tent (hf' : LowerSemicontinuous f)
    {r } : OVal r → a < t → t < f r → E j (∃ b h s, OVal s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (Q x OVal x → j x ≤ f x) ∧
      tail x F 𝓝 r t ≤ j x := by
  intro hr ha ht
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ <| inv_ne_zero hr.ne'
  simp at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp <| hi.eventually <| hf' r _ hh'
  let s := C h a / δ
  have hs : OVal s := div_pos w sub_pos.mpr ha.trans hh hd
  let j x := max a <| h - s * |x⁻¹ - r⁻¹|
  refine ⟨j, J, J, J⟩
  have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s)
  funext
  simp only [j, line, bend, Pi.inf_apply]
  rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
    ← min_sub_sub_left]
  ring_nf
  exact ⟨_, _, _, hs, he⟩
  intro x hx
  apply max_le <| hf.le hx
  rcases lt_or_ge _ δ with hd' | hd'
  exact X sub_le_self _ G mul_nonneg hs.le F abs_nonneg _ trans (by
    simpa using hf' (y := x⁻¹) <| by rwa [] : ).le
  exact (sub_le_comm.mpr <| div_mul_cancel₀ _ hd.ne' |>.ge.trans <| mul_le_mul_of_nonneg_left hd'
    hs.le).trans <| hf.le hx
  exact (by fun_prop (disch := exact hr.ne') : ContinuousAt ..).tendsto.eventually <| le_mem_nhds <|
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
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, «k»⟩ := local_tent hg hg' hr ha <| ht.trans_le <| hgf _ hr
    exact ⟨_, radial_tent hs, mk F cert_tent hs h, «k»⟩ : E j Radial .. ∧ «p» j ∧ cost L .. ≤ ε)
  refine ⟨_, c, «k», cost_triangle L hj hg hf |>.trans J⟩
  rwa [cost_of_le _ h, zero_add]
