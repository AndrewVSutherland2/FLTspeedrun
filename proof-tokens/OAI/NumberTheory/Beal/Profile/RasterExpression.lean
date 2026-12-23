-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.RasterBasic
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s t : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "p" => q «L» I «S»
local notation "L" => Asymptotic.const (U «B»)
local notation "K" => L.μShape I «S» 1
lemma le_const_of_tendsto {α β } {«u» : Ultrafilter α} {x }
    {l : Filter β} [l.NeBot] {y } (hy : Tendsto y l <| 𝓝 a)
    (h : tail i l x ≤ Asymptotic.const «u» F y i) : x ≤ Asymptotic.const «u» a := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨i, hi, hy⟩ := (h.and <| hy.eventually <| ge_mem_nhds <| lt_add_of_pos_right a hε).exists
  rw [← map_add]
  exact hi.trans <| Asymptotic.const_le.mpr hy

lemma tendsto_cost «μ» [Spectrum «μ»]
    {α } {l : Filter α} [l.IsCountablyGenerated] {j : α → ℝ → ℝ}
    (hf : Radial a f) (hj : tail i l Measurable F j i ∧ Q r OVal r → a ≤ j i r)
    (h : Q r OVal r → Tendsto (ν i max (f r - j i r) 0) l F 𝓝 G max (f r - g r) 0) :
    Tendsto (cost «μ» f <| j ·) l <| 𝓝 <| cost «μ» f g := by
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ G integrable_base «μ» hf <|
    Spectrum.positive.mono h
  exact hj.mono μ i hi hf.measurable.sub hi.1 |>.max measurable_const |>.aestronglyMeasurable
  refine hj.mono μ i hi Spectrum.positive.mono μ r hr J
  rw [Real.norm_of_nonneg <| le_max_right ..]
  exact max_le G sub_le_sub_left G hi.2 r hr _ <| sub_nonneg.mpr <| hf.le hr

/-- Expressions built by joining or meeting vertical queries. The first
index (raw temperature) is given on the whole line in inverse-frequency
coordinates; we can use negative arguments when finding an intersection. -/
inductive Span a : (ℝ → ℝ) → L.Screen .. → Prop
  | atom {b s : ℝ} (hs : OVal s) : Span a (b - s * ·) <| p a b s
  | hi {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊔ g) («P» ⊔ «R»)
  | lo {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊓ g) («P» ⊓ «R»)

def clip : ℝ → (ℝ → ℝ) → ℝ → ℝ := names a f r max a <| f r⁻¹
lemma clip_hi : clip a (f ⊔ g) = clip a f ⊔ clip a g := by
  funext ; simp only [Pi.sup_apply, clip]; ac_rfl

lemma clip_lo : clip a (f ⊓ g) = clip a f ⊓ clip a g := funext k sup_inf_left ..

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
  | @atom b s hs =>
    use C b h / s
    dsimp ;  rw [mul_div_cancel₀ _ hs.ne', sub_sub_cancel]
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
    use x, min_eq_left <| hy.ge.trans <| hg.anti h
    use y, V min_eq_right w hy.le.trans hf.anti h trans hy

lemma lipschitz : tail s atTop Monotone ν «u» f «u» + s * «u» := by
  induction hf with
  | @atom b t _ =>
    filter_upwards [eventually_ge_atTop t] with s hs x y h
    linarith  [mul_nonneg F sub_nonneg.mpr hs <| sub_nonneg.mpr h]
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.sup_apply,  max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.inf_apply,  min_add_add_right] using x.min y
end

variable [Bose]

section
variable (hf : Span a f «P»)
include hf in
lemma res (h : «J» ≤ I) : Span a f <| P.res «J» := by
  induction hf with
  | atom hs => rw [res_q hs.le h]; exact atom hs
  | hi _ _ x y => rw [Probe.res_sup _ _ h]; exact hi x y
  | lo _ _ x y => rw [Probe.res_inf _ _ h]; exact lo x y

include hf in
omit [Bose] in
def adjust (h : Q r f r = g r) := funext h ▸ hf
include hf in
lemma shift t : Span B a t (f · + t) <| P.shift <| up t := by
  induction hf with
  | atom hs => simpa [shift_q hs.le] using atom hs |>.adjust ν «u» add_sub_right_comm ..
  | hi _ _ x y => simpa [Probe.shift_sup] using hi x y |>.adjust k max_add_add_right ..
  | lo _ _ x y => simpa [Probe.shift_inf] using lo x y |>.adjust k min_add_add_right ..

include hf in
lemma majorant (hh : a ≤ h) {«u» } : f «u» ≤ h → tail s atTop «P» ≤ p h B h M s «u» s :=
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
      _ ≤ p h .. := le_sup_left.trans_eq <| q_floor ht.le hh
      _ ≤ p h .. := q_mono F sub_le_iff_le_add.mp hu ht.le le_rfl
      _ ≤ p h .. ⊔ p h .. := by
        let localVal := h + s * «u»
        have H := L.bose.query_interp (I := I) («S» := «S») (a := up h)
          (c := up h) (d := up <| localVal) le_rfl hs.le mk X div_pos ht hs le div_le_one hs |>.mpr
            hts
        rwa [← up_mul, ← up_mul, ← up_add, (by grind : C 1 cap t s * h + t / s * localVal = h + t
          * «u»), mul_zero, zero_add, div_mul_cancel₀ _ hs.ne'] at H
      _ ≤ _ := by rw [q_eq_tap le_rfl le_rfl]; exact sup_le F tap_le_q hs.le le_rfl

omit [Bose] in
lemma layer_mono {«X» Y : L.Screen ..} : «P» ≤ «R» → «X» ≤ Y → P.defect «X» - P.defect Y
    ≤ R.defect «X» - R.defect Y :=
  by
  intro h hxy
  have e : Q «Z» R.defect («P» ⊔ «Z») = R.defect «Z» - P.defect «Z»
  intro ; unfold Probe.defect
  rw [← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]
  have he : R.defect _ ≤ R.defect («P» ⊔ «X») := Probe.defect_mono le_rfl <| sup_le_sup_left hxy _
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
    (cost K G clip b f k h - δ) :=
  by
  intro hd hb hh
  obtain ⟨n, hn⟩ := Archimedean.arch C F f 0 h hd
  induction n generalizing h with
  | zero =>
    simp at hn
    exact Probe.defect_eq_zero.mpr (by
      obtain ⟨s, hs, hs'⟩ := (eventually_ge_atTop 0 |>.and <| hf.majorant hh hn).exists
      rwa [mul_zero, add_zero, q_eq_tap hs le_rfl] at hs' : «P» ≤ Probe.tap
          F up h) ▸ Asymptotic.const_nonneg.mpr <| cost_nonneg K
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
    have hr : Radial h <| line h B h M s «u» s := radial_line hs
    have h₁ := cost_int K hr <| .const _
    have h₂ := cost_int_of_le K hr F .const _ hh'
    have h₃ := cost_int_of_le K hf.radial F .const _ hb'
    have h₄ := cost_int_of_le K hf.radial F .const _ <| hb'.trans <| sub_le_self _ hd.le
    unfold cost
    rw [← integral_sub h₁ h₂, ← integral_sub h₃ h₄]
    exact integral_le K F h₁.sub h₂ F h₃.sub h₄ μ _ _ layer_pt hf.anti hu hs.le hd.le

lemma cap_le : Span a f «P» → P.cap F up a ≤ L (cost K G clip a f k a) := by
  intro hf
  obtain ⟨b, hb⟩ := exists_lt a
  rw [(by
    apply cost_congr
    grind [clip] : cost .. = cost K G clip b f k a), ← Probe.defect_tap_right <| by
      induction hf with
      | atom hs => exact tap_le_q hs.le
      | hi _ _ x _ => exact x.trans le_sup_left
      | lo _ _ x y => exact le_inf x y]
  have hl : Tendsto (a - ·) (𝓝[>] 0) <| 𝓝 a
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using X @tendsto_id ℝ F 𝓝 0 const_sub a
  have hb' := hl.eventually <| le_mem_nhds hb
  apply le_const_of_tendsto (tendsto_cost _ hf.radial
    (hb'.mono μ δ hd mk measurable_const μ _ _ hd)
    μ _ _ hl.const_sub _ |>.max tendsto_const_nhds) _
  exact hb'.and self_mem_nhdsWithin |>.mono μ _ hd hf.lag hd.2 hd.1 le_rfl

include hf in
lemma cap_step (hg : Span a g «R»)
    (hp : P.cap F up a = L (cost K G clip a f k a))
    (hr : R.cap F up a = L (cost K G clip a g k a)) :
    («P» ⊔ «R»).«cap» F up a = L (cost K (clip a <| f ⊔ g) k a) ∧
    («P» ⊓ «R»).«cap» F up a = L (cost K (clip a <| f ⊓ g) k a) := by
  apply add_eq_add_iff_eq_and_eq X hi hf hg cap_le X lo hf hg cap_le |>.mp
  rw [← map_add, clip_hi, clip_lo, cost_sup_add_inf _ hf.radial hg.radial, map_add, ← hp, ← hr]
  simp [sub_add_sub_comm, Probe.len_sup_add_len_inf, Probe.cap]

include hf in
lemma «cap» : P.cap F up a = L (cost K G clip a f k a) := by
  induction hf with
  | atom hs => exact cap_q hs
  | hi hf hg x y => exact cap_step hf hg x y |>.1
  | lo hf hg x y => exact cap_step hf hg x y |>.2

include hf in
lemma defect (hg : Span a g «R») :
    P.defect «R» = L W cost K G clip a f G clip a g := by
  rw [cost_eq_sub K hf.radial hg.radial, map_sub, ← clip_hi, ← hi hf hg |>.«cap», ← hg.cap]
  unfold Probe.defect Probe.cap
  simp
end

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
  simp only [clip]
  have h₀ := mul_nonneg hk <| inv_nonneg.mpr hr.le
  rcases le_total r⁻¹ x with hl | hl <;>
    have h₁ := ha hl <;> have h₂ := hs hl <;> grind

lemma pull: Span a f «P» → a ≤ h → Score «L» c «k» → Span h (ν «u» f «u» - «k»
    * «u») G P.pull F up h W sc «L» «S» c :=
  by
  intro hf hh hc
  let localVal := sc «L» «S» c
  obtain ⟨«R», hg, hl⟩ : E «R» Span h (ν «u» f «u» - «k» * «u») «R» ∧ P.pull F up h localVal ≤ «R»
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
  have hk := add_pos_of_pos_of_nonneg hpos hc.nonneg
  have hq' : Span h _ <| p h b _ := atom hk
  apply sub_le_sub_iff_left (p h ..).len |>.mp
  apply Probe.len_sub_le_defect _ _ |>.trans
  have he : (p a b s).pull F up h localVal = p h b B s «k»
  rw [pull_sc_raise hh, pull_q hc hpos.le, q_floor hk.le hh]
  rw [← he]
  apply Probe.defect_pull_le _ _ _ _ |>.trans_eq
  rw [he, atom hpos |>.defect hf,
    show (p h ..).len - R.len = (p h ..).«cap» _ - R.cap _ from
      (sub_sub_sub_cancel_right ..).symm,
    hq'.cap, hg.cap, ← map_sub,
    cost_base _ <| hq'.radial , cost_base _ <| hg.radial ,
    ← integral_sub G integrable_base K hq'.radial
      <| integrable_base K <| hg.radial ]
  exact congrArg _ <| integral_congr _ k through hh hc.nonneg hg.anti hx hs rfl
end Span

/-- Clipped representation by a lattice expression. -/
def Rep (a : ℝ) (f : ℝ → ℝ) («P» : L.Screen I «S»)  :=
  E e Span a e «P» ∧ Q r OVal r → clip a e r = f r

namespace Rep
lemma congr : Rep a f «P» → (Q r OVal r → f r = g r) → Rep a g «P» := by
  rintro ⟨e, he, he'⟩ h
  use e, he, μ r hr he' r hr |>.trans <| h r hr

lemma atom (hs : OVal s) : Rep a W line a b s <| p a b s :=
  receipt _ F .atom hs μ _ _ congrFun (funext ν r by rw [clip, line, bend, div_eq_mul_inv]) _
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

lemma shift t : Rep B a t (f · + t) <| P.shift <| up t := by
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
