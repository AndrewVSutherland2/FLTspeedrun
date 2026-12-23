-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Profile.RasterComplete
import OAI.NumberTheory.Beal.Cut
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
section
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B» : Type} [Field «B»] [CharZero «B»] {«p» : Nat.Primes}
variable {«L» : LocalModel «B» «p»} {I «J» : Sector} {«S» : Shape}
open «G»
section
abbrev layer («L» : LocalModel «B» «p») (D : Cut) «S» (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I «S» :=
  L.raster D.J «S» a f |>.focus D.I <| up a

variable {a b «k» s t : ℝ} {f g : ℝ → ℝ} {c : «B»} {D : Cut} [Bose]
local notation "K" => L.raster I «S»
local notation "ΣK" "ν" => L.μShape I «S» 1
local notation "p" => L.layer D «S»
lemma raster_const : K a (k a) = Probe.tap F up a :=
  V raster_completion F .const _ uniq <| .of_cert .const
lemma raster_line (hs : OVal s) : K a W line a b s = q «L» I «S» a b s :=
  V raster_completion F radial_line hs uniq <| .of_cert <| .line hs
section
variable (hf : Radial a f)
include hf
lemma raster_defect (hg : Radial a g) :
    X K a f defect G K a g = Asymptotic.const _ W cost ΣK ν f g :=
  raster_completion hf |>.defect <| raster_completion hg

lemma raster_pull (hab : a ≤ b) (hc : Score «L» c «k») :
    X K a f pull F up b W sc «L» «S» c = K b W bend b «k» f :=
  raster_completion hf |>.pull hab hc |>.uniq <| raster_completion <| radial_bend hf hab hc.nonneg

lemma raster_res (h : «J» ≤ I) : X K a f res «J» = L.raster «J» «S» a f :=
  raster_completion hf |>.res h |>.uniq <| raster_completion hf
lemma raster_shift t :
    X K a f shift F up t = K B a t (f · + t) :=
  raster_completion hf |>.shift t |>.uniq <| raster_completion <| hf.shift _

lemma raster_raise (hab : a ≤ b) :
    K a f ⊔ Probe.tap F up b = K b (max b <| f ·) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp

lemma raster_mono_ae (hg : Radial b g) (hab : a ≤ b) (h : ∀ᵐ r ∂ΣK ν, f r ≤ g r) :
    K a f ≤ K b g := by
  apply le_sup_left (b := Probe.tap _).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect F hf.raise hab hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right <| sub_nonpos.mpr <| max_le F hg.le hr h

omit [Bose] in
lemma floor_le (hg : Radial b g) (h : Q r OVal r → f r ≤ g r) : a ≤ b := by
  obtain ⟨r, e, hr⟩ := hg.near.and self_mem_nhdsWithin |>.exists
  exact hf.le hr |>.trans <| h r hr |>.trans_eq e

lemma raster_mono (hg : Radial b g) (h : Q r OVal r → f r ≤ g r) :
    K a f ≤ K b g := raster_mono_ae hf hg W floor_le hf hg h <| Spectrum.positive.mono h
lemma raster_congr (hg : Radial b g) (h : Q r OVal r → f r = g r) :
    K a f = K b g :=
  le_antisymm (raster_mono hf hg μ _ hr h _ hr |>.le)
    <| raster_mono hg hf μ _ hr h _ hr |>.ge

lemma tap_le_raster : Probe.tap F up a ≤ K a f := by
  rw [← raster_const]
  exact raster_mono F .const _ hf μ _ hr hf.le hr

lemma raster_le_tap (h : Q r OVal r → f r ≤ b) : K a f ≤ Probe.tap F up b := by
  rw [← raster_const]
  exact raster_mono hf F .const _ h

lemma raster_cap' :
    X K a f «cap» F up a = Asymptotic.const _ (cost ΣK ν f k a) := by
  rw [← Probe.defect_tap_right <| tap_le_raster hf, ← raster_const, raster_defect hf <| .const _]

lemma raster_cap :
    X K a f «cap» F up a = Asymptotic.const _ (∫ r, f r - a ∂ΣK ν) := by
  rw [raster_cap' hf, cost_base ΣK ν hf]

lemma raster_sup (hg : Radial a g) : K a f ⊔ K a g = K a (f ⊔ g) := by
  have hs : Radial a <| f ⊔ g := hf.sup hg
  apply Probe.eq_of_len <| sup_le
    (raster_mono hf hs μ _ _ le_max_left ..)
    <| raster_mono hg hs μ _ _ le_max_right ..
  apply sub_left_inj  |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub ΣK ν hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]

lemma raster_inf (hg : Radial a g) : K a f ⊓ K a g = K a (f ⊓ g) := by
  have hs  := hf.inf hg
  have hl : K a _ ≤ K a f := raster_mono hs hf μ _ _ min_le_left ..
  symm
  apply Probe.eq_of_len <| le_inf hl <| raster_mono hs hg μ _ _ min_le_right ..
  apply sub_right_inj (a := K a f |>.len).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ μ _ _ by
    grind [Pi.inf_apply, sub_self, max_assoc, max_self]
end

lemma layer_const : p a (k a) = Probe.tap F up a := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]

variable (hf : Radial a f)
include hf
lemma layer_shift t :
    X p a f shift F up t = p B a t (f · + t) := by
  rw [Probe.shift_focus _ _ _ D.le, raster_shift hf, ← up_add]

lemma layer_raise (hab : a ≤ b) :
    p a f ⊔ Probe.tap F up b = p b (max b <| f ·) := by
  rw [Probe.focus_raise _ D.le <| up_le hab, raster_raise hf hab]

lemma layer_mono (hg : Radial b g) (h : Q r OVal r → f r ≤ g r) :
    p a f ≤ p b g := by
  have hab := floor_le hf hg h
  apply le_sup_left (b := Probe.tap _).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le <| raster_mono F hf.raise hab hg μ r hr max_le F hg.le hr <| h r
    hr

lemma layer_sup (hg : Radial a g) : p a f ⊔ p a g = p a (f ⊔ g) := by
  rw [← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]

lemma layer_defect (hg : Radial a g) :
    X p a f defect G p a g = Asymptotic.const _ W cost W L.μShape D.J «S» 1 f g := by
  rw [Probe.defect_focus _ _ _ D.le, raster_defect hf hg]

lemma layer_pull (hab : a ≤ b) (hc : Score «L» c «k») :
    X p a f pull F up b W sc «L» «S» c = p b W bend b «k» f := by
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le <| up_le hab,
    ← pull_sc_raise hab, raster_pull hf hab hc]
end

variable [Bose]
lemma interp_layer {D a b m f g h t }
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : Q r OVal r → h r ≤ C 1 t * f r + t * g r)
    {«X» : ι «B» → Type} [Q i Finite <| «X» i] [Q i Nonempty <| «X» i]
    {A } {x : Q i «X» i → S.X _} (hx : tail i F U «B» V A i Typed D.I <| x i) :
    Read.Interp t (L.layer D «S» a f |>.read x : Read L.series A)
      (L.layer D «S» b g |>.read x) <| L.layer D «S» m h |>.read x := by
  let «p» («P» : L.Screen D.I «S») :=
    Read.Interp t (L.layer D «S» a f |>.read x : Read L.series A)
      (L.layer D «S» b g |>.read x) <| P.read x
  have psup {«P» «R»} (hp : «p» «P») (hr : «p» «R») : «p» <| «P» ⊔ «R»
  unfold «p»
  rw [Probe.read_sup hx]
  simpa   using hp.sup hr
  -- Suffices that two balanced shifts fit under the endpoints.
  let localVal := t - 1
  have fit {n j} (hj : Radial n j) d
      (h₀ : Q r OVal r → j r ≤ f r + t * d) (h₁ : Q r OVal r → j r ≤ g r + localVal * d)  := by
    have h := Read.interp_read_shift hx (L.layer D «S» n j) <| by
      rw [← up_mul, ← up_mul, ← up_add,
        show C 1 t * -M t d + t * -M localVal d = 0 by ring, up_zero]
    rw [Probe.shift_zero, layer_shift hj, layer_shift hj] at h
    exact h.mono
      (Probe.read_mono hx <| layer_mono F hj.shift _ hf μ r hr sub_le_iff_le_add.mpr <| h₀ r
        hr)
      (Probe.read_mono hx <| layer_mono F hj.shift _ hg μ r hr sub_le_iff_le_add.mpr <| h₁ r
        hr)
      le_rfl
  -- This gives the tap, since m is also bounded by the combination.
  let j d r := min F h r <| min B F f r M t d <| g r + localVal * d
  let j' d r := max m <| j d r
  have hj d : Radial m F j' d ∧ «p» (L.layer D «S» m <| j' d)
  have hj : Radial _ <| j d :=
    hh.inf₂ <| hf.shift _ |>.inf₂ <| hg.shift _
  use hj.raise <| min_le_left ..
  rw [← layer_raise hj <| min_le_left ..]
  apply psup <| fit hj d
    (μ _ _ min_le_right .. |>.trans <| min_le_left ..)
    μ _ _ min_le_right .. |>.trans <| min_le_right ..
  obtain ⟨r, ea, eb, em, hr⟩ :=
    (hf.near.and <| hg.near.and <| hh.near.and self_mem_nhdsWithin).exists
  have hm := hle r hr
  rw [ea, eb, em] at hm
  exact layer_const («L» := «L») .. ▸ fit F .const _ C b a μ r hr by linarith  [hf.le hr, hm]
    μ r hr by linarith  [hg.le hr, hm]
  -- Rationals suffice to cover the desired profile.
  have hcov r (hr : OVal r) y (_ : m < y) (hy : y < h r) : ∃ d : ℚ, y ≤ j' d r
  obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt continuous_const <| by fun_prop :
    IsOpen {d | y < j' ..})
    ⟨g r - f r, lt_max_of_lt_right <| lt_min hy <| lt_min
      (by linarith  [hy, hle r hr]) <| by linarith  [hy, hle r hr]⟩
  use d, le_of_lt hd

  apply Read.interp_of_approx
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ := approx_of_countable Res L.μShape hh
    (ν j «p» _)
    (by
      intro f g hf hg p₁ p₂
      rw [← layer_sup hf hg]
      exact psup p₁ p₂)
    (fun d : ℚ => j' d) (hj ·) hcov hε
  have he' : Z Asymptotic.const F U «B» ε := Asymptotic.const_nonneg.mpr hε.le
  refine ⟨_, _, _, hp, Read.ub_refl _ |>.weaken he', Read.ub_refl _ |>.weaken he',
    Probe.read_ub hx .. |>.weaken J⟩
  rwa [layer_defect hh hj, Asymptotic.const_le]
end

open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B» : Type} [Field «B»] [CharZero «B»] {«p» : Nat.Primes}
variable {«L» : LocalModel «B» «p»} {I «J» : Sector} {«S» : Shape}
variable {a b h «k» s t : ℝ} {c : «B»} {f g : ℝ → ℝ} [Bose]
namespace H
def transferred «k» (f g : ℝ → ℝ) r := min F f r <| g r + «k» / r

omit [Bose] in
lemma radial_transferred (hk : Z «k») (hf : Radial a f) (hg : Radial a g) :
    Radial a <| transferred «k» f g :=
  hf.of_le w hf.measurable.min hg.measurable.add F measurable_const.div measurable_id'
    (μ _ hr le_min F hf.le hr
      <| hg.le hr |>.trans <| le_add_of_nonneg_right <| div_nonneg hk hr.le)
    μ _ _ min_le_left ..
end H
open H
local notation "K" => L.raster I «S»

lemma eventual_transfer : Score «L» c «k» → OVal s → Measurable f → (Q b Radial b <| bend b «k» f) →
    tail b atBot X K b W line b h s transfer W sc «L» «S» c G K b W bend b «k» f ⊔ Probe.tap F up
        a =
        K a (line a h s ⊓ (max a <| f ·)) := by
  intro hc hs hm hf
  have hd : Radial a <| line a h s := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot _] with b ha hb
  have he' : Radial b <| line b h s := radial_line hs
  let localVal := hf b
  have ht := radial_transferred hc.nonneg he' <| localVal
  rw [(by
    have h := radial_transferred hc.nonneg he' localVal
    have hl : K _ _ ≤ K _ _ := raster_mono h he' μ _ _ min_le_left ..
    symm
    apply Probe.eq_of_len
    rw [Probe.le_transfer_iff _ _ _ <| tap_le_raster localVal, raster_pull h le_rfl hc]
    use hl, raster_mono W radial_bend h le_rfl hc.nonneg localVal
      μ _ hr max_le (localVal |>.le hr) <| sub_le_iff_le_add.mpr <| min_le_right ..
    rw [Probe.len_transfer _ _ <| tap_le_raster localVal, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull he' le_rfl hc, raster_defect he' h,
        raster_defect W radial_bend he' le_rfl hc.nonneg localVal]
    refine congrArg _ <| cost_congr _ μ r hr J
    unfold bend transferred
    have := localVal |>.le hr
    grind : X K _ _ transfer W sc «L» «S» c G K _ _ = K _ W transferred «k» _ _),raster_raise ht ha]
  apply raster_congr F ht.raise ha <| hd.of_le w hd.measurable.min measurable_const.max hm
      (μ _ hp le_min F hd.le hp <| le_max_left ..) μ _ _ min_le_left ..
  intro r hp
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc .., max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  have : max .. = a := he r hp hlt
  rw [this, min_eq_left <| le_max_left .., min_eq_left <| le_max_left ..]
  rw [← max_assoc,max_eq_left <| X add_le_add le_rfl W div_le_div_of_nonneg_left hc.nonneg hl hrl
      trans
    <| le_sub_iff_add_le.mp hb]

lemma eventual_transfer_le: Radial a f → Score «L» c «k» → OVal «k» → OVal s →
    tail b atBot X K b W line b h s transfer W sc «L» «S» c G K b W bend b «k» f ≤ K a f :=
  by
  intro hf hc hk hs
  filter_upwards [eventual_transfer   (a := a)
    hc hs hf.measurable k radial_bend_pos hf hk] with b hb
  refine le_sup_left.trans_eq hb |>.trans <| raster_mono J hf J
  exact radial_line hs |>.inf <| hf.raise le_rfl
  exact μ _ hr min_le_right .. |>.trans <| max_le F hf.le hr le_rfl

lemma eventual_transfer_lines (hc : Score «L» c «k») (hs : OVal s) (ht : OVal t + «k») {j } :
    tail b atBot X K b W line b h s transfer W sc «L» «S» c G K b W line b j B t «k» ⊔ Probe.tap F
        up a =
        K a (line a h s ⊓ line a j t) := by
  let f := (j - t / ·)
  have he : Q b bend b «k» f = line b j B t «k»
  intro ; funext
  dsimp  [f, bend, line]
  rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer     (f := f) hc hs (by fun_prop)
      ν b V he b symm ▸ radial_line ht
end OAI.NumberTheory.Beal.LocalModel

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {«B» : Type} [Field «B»] [CharZero «B»] {«p» : Nat.Primes}
variable {«L» : LocalModel «B» «p»} {I «J» : Sector} {«S» : Shape}
variable {«T» : Shape} {a d : ℝ} {f : ℝ → ℝ}
def re d (f : ℝ → ℝ) r := f <| d * r
lemma re_line a b s d : re d W line a b s = line a b cap s d := by
  funext
  simp only [re, line, bend, div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : Q i S.X F L.R i →+ T.X F L.R i)
local notation "K" => L.raster I «S»
local notation "L" => L.raster I «T»
/-- Rescale degree `d`. -/
structure Law I (d : ℝ) (φ : Q i S.X F L.R i →+ T.X F L.R i)  where
  pos : OVal d
  pull {a b s } : OVal s → (q «L» I «T» a b s).pull F up a φ ≤ q «L» I «S» a b cap s d
  homogeneous {«k» } : OVal «k» → ∃ c c', Score «L» c «k» ∧ Score «L» c' cap «k» d ∧
      tail i F U «B» Q x φ i (sc «L» «S» c' i x) = sc «L» «T» c i G φ i x

variable {φ} [Bose]
namespace Law
variable (law : Law I d φ)
include law
lemma has_line {s b } (hs : OVal s) {«W» : World L.series} {x}
    (hx : W.Has G K a W line a b cap s d x) :
    W.Has G L a W line a b s μ i «w» φ i <| x i «w» := by
  rw [raster_line hs]
  rw [raster_line <| div_pos hs law.pos] at hx
  exact (World.has_pull.mp <| hx.mono <| law.pull hs).2

lemma lsc_le : Radial a f → LowerSemicontinuous f → X L a f pull F up a φ ≤ K a G re d f := by
  have auxLemma {s b h } (hs : OVal s) :
    (L a <| line a b s ⊓ line a h (-s)).pull F up a φ ≤
      K a (re d <| line a b s ⊓ line a h (-s))
  change _ ≤ K a (re d W line a b s ⊓ re d W line a h _)
  rw [re_line, re_line]
  obtain ⟨«k», hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous <| hs.trans hk
  have hk : OVal -s + «k»
  linarith
  obtain ⟨e, h₁, h₂⟩ :=
    (eventual_transfer_lines      hc hs hk |>.and
     <| eventual_transfer_lines
       hc' G div_pos hs law.pos <| by rw [← add_div]; exact div_pos hk law.pos).exists
  rw [← h₁, ← h₂, ← add_div]
  intro «W» x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, receipt _ G law.has_line hk hy law.has_line hs hx |>.congr J, ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext
  rw [map_sub, hi]
  intro hf hf' «W» x hx
  have hf₂  := hf.dilate law.pos
  have ht := hx.mono <| tap_le_raster hf₂
  rw [World.has_pull]
  use ht, World.has_of_approx F hx.typed.map _ μ ε hε J
  let «p» j := W.Has G L a j μ i «w» φ i <| x i «w»
  suffices E j Radial .. ∧ «p» j ∧ cost .. ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine receipt _ hj' J
    rwa [raster_defect hf hj, Asymptotic.const_le]
  apply approx_of_local _ hf «p» _ _ _ hε
  unfold «p»; rw [raster_const, World.has_tap]
  use hx.typed.map _
  exact (World.has_tap.mp ht).2.map _
  intro _ _ hg hj pg pj
  unfold «p»; rw [← raster_sup hg hj, World.has_sup]
  use pg
  intro r hr t ha ht
  obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, «k»⟩ := local_tent hf hf' hr ha ht
  exact ⟨_, radial_tent hs, (World.has_pull.mp <| hx.mono
    <| auxLemma hs |>.trans <| raster_mono (radial_tent hs |>.dilate law.pos) hf₂
       μ _ hr hle _ <| mul_pos law.pos hr).2, «k»⟩

variable (hf : Radial a f)
include hf
lemma le : X L a f pull F up a φ ≤ K a G re d f := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const μ ε hε J) <| Probe.defect_nonneg _
    _
  have hf' : Radial a <| re d f := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc Res L.μShape hf' hε
  apply le_trans <| Probe.defect_mono  J le_rfl
  rwa [raster_defect hg hf', zero_add, Asymptotic.const_le]
  have hd := inv_pos.mpr law.pos
  rw [← (funext k by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne'] : re d G re _ g = g)]
  have hg₂  := hg.dilate hd
  refine X Probe.pull_mono φ W raster_mono hf hg₂ J trans
    <| law.lsc_le hg₂ <| hg'.comp <| continuous_const.mul continuous_id'
  intro r hr
  simpa  [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ <| mul_pos hd hr

open Classical in
/-- An exact pull remains exact on any measurable subset of frequencies.
Complementary pieces intersect only in the floor tap, so modularity
recovers each piece from their supremum. -/
lemma cut {s } : MeasurableSet s → X L a f pull F up a φ = K a G re d f →
    let g := s.piecewise f k a
    Radial a g ∧ X L a g pull F up a φ = K a G re d g := by
  intro hs he
  let g («u» : Set ℝ) := u.piecewise f k a
  have lo «u» r (hr : OVal r) : g «u» r ≤ f r
  by_cases h : r ∈ «u» <;> simp [g, h, hf.le hr]
  have rad «u» hu  :=
    hf.of_le G hf.measurable.piecewise hu measurable_const
      (μ _ hr iteInduction (k hf.le hr) k le_rfl) <| lo «u»
  have hg := rad s hs
  have hh := rad _ hs.compl
  have part x (hx : OVal x) : max G g s x (g sᶜ x) = f x ∧ min G g s x (g sᶜ x) = a
  by_cases h : x ∈ s <;> simp [g, h, hf.le hx]
  let localVal := hg.dilate law.pos
  have hl : K a G re d F g s ≤ K a G re d f :=
    raster_mono localVal F hf.dilate law.pos μ _ hr lo s _ <| mul_pos law.pos hr
  rw [← he, ← (by
    rw [raster_sup hg hh]
    exact raster_congr F hg.sup hh hf μ _ hx part _ hx |>.1 : L a _ ⊔ L a _ = L a f),
      Probe.pull_sup] at hl
  have hm := Probe.modular (K a <| re d <| g sᶜ) <| law.le hg
  rw [inf_comm, (by
    unfold re
    rw [raster_inf localVal <| hh.dilate law.pos, ← raster_const]
    exact raster_congr (localVal |>.inf <| hh.dilate law.pos) F .const _
      μ _ hx (part _ <| mul_pos law.pos hx).2 : K a _ ⊓ K a _ = Probe.tap _), sup_eq_left.mpr
        <| Probe.tap_le_pull _ _ _,
    inf_of_le_right <| hl.trans <| sup_le_sup le_rfl <| law.le hh] at hm
  use hg

lemma eq (ex : Q b (q «L» I «T» a b 1).pull F up a φ = q «L» I «S» a b cap 1 d) :
    X L a f pull F up a φ = K a G re d f := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := s b |>.piecewise F line' b k a
  apply le_antisymm <| law.le hf
  rw [← Probe.defect_le_zero]
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let «p» j := K a j ≤ X L a f pull F up a φ
  have hf' : Radial a <| re d f := hf.dilate law.pos
  suffices E j Radial .. ∧ «p» j ∧ cost .. ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans <| Probe.defect_mono le_rfl hj'
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  apply approx_of_countable _ hf' «p» _ (re d <| g ·) _ _ hε
  intro _ _ hi hj pi pj
  unfold «p»; rw [← raster_sup hi hj]
  exact sup_le pi pj
  intro b
  have hl : Radial a <| line' b := radial_line one_pos
  have hs : MeasurableSet <| s b := measurableSet_le hl.measurable hf.measurable
  obtain ⟨hg, hk⟩ := law.cut hl hs <| by
    rw [re_line, raster_line one_pos, raster_line <| one_div_pos.mpr law.pos, ex]
  use hg.dilate law.pos, hk.ge.trans <| Probe.pull_mono _ <| raster_mono hg hf J
  intro r hr
  by_cases h : r ∈ s b
  simpa  [piecewise_eq_of_mem _ _ _ h]
  simpa  [piecewise_eq_of_notMem _ _ _ h] using hf.le hr
  intro r hr t _ ht
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn <| add_lt_add_left ht _
  have hx : d * r ∈ s b := max_le F hf.le G mul_pos law.pos hr <| sub_le_iff_le_add.mpr hb'.le
  use b
  unfold re g
  exact piecewise_eq_of_mem _ _ _ hx ▸ V le_sub_iff_add_le.mpr hb.le trans Res le_max_right
end Law

variable {m n : ℕ} (hm : OVal m) (hn : OVal n)
omit [Bose] in
lemma score_pow {c «k» } (hc : Score «L» c «k») (n : ℕ) : Score «L» (c ^ n) <| n * «k» :=
  by
  constructor
  exact L.O.pow_mem hc.mem _
  rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]

omit [Bose] in
lemma rescale (m n s : ℝ) : s / cap n m = m * cap s n := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n «S» «T») : Law («L» := «L») I cap n m k g.f where
  pos := by positivity
  pull {a b s} hs := by
    have hn : T 0 ℝ < n
    exact_mod_cast hn
    simpa  [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le    g X div_pos hs hn le
  homogeneous {«k»} hk := by
    have hn : T 0 ℝ < n
    exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score «L» <| div_pos hk hn
    rw [rescale]
    refine ⟨c ^ n, _, J, score_pow hc m, J⟩
    simpa  [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    filter_upwards [L.eventually_mem_S hc.mem] with i hi x
    rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

section
variable (hf : Radial a f) (g : Shape.Unary m n ..)
include hf
include hm hn in
lemma raster_pull_unary_le :
    X L a f pull F up a (k g.f) ≤ K a (f <| n / m * ·) :=
  unary_law hm hn g |>.le hf

include hm hn in
lemma raster_pull_unary : g.Reflects → X L a f pull
    F up a (k g.f) = K a (f <| n / m * ·) :=
  by
  intro hg
  apply unary_law hm hn g |>.eq hf
  intro b
  have hn : T 0 ℝ < n
  exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary    hg V one_div_pos.mpr hn le
end

lemma raster_pull_bilin_le {«V» } (hf : Radial a f) (g : Shape.Bilin «V» ..)
    (c : Q i V.X _) : X L a f pull F up a (g.f <| c ·) ≤ K a f := by
  suffices Law I 1 _ by
    simpa  [show re 1 f = f by funext ; simp [re]] using this.le hf
  constructor
  exact one_pos
  intro a b s hs
  simp
  intro «W» x hx
  refine World.has_pull.mpr mk w hx.mono tap_le_q hs.le J
  simpa   using L.bose.has_query_bilin g le_rfl hs.le Res W.has_const hx
  intro «k» hk
  obtain ⟨_, h⟩ := exists_score «L» hk
  rw [div_one]
  exact ⟨_, _, h, h, Eventually.of_forall μ _ _ g.scale_r ..⟩
