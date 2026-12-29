module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Profile.RasterComplete
public import OAI.NumberTheory.Beal.Cut
@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
section
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G
section
abbrev layer (L : LocalModel B p) (D : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I S :=
  (L.raster D.J S a f).focus D.I (up a)

variable {a b k s t : ℝ} {f g : ℝ → ℝ} {c : B} {D : Cut} [Bose]
lemma raster_const : L.raster I S a (fun _ => a) = Probe.tap (up a) :=
  (raster_completion (.const _)).uniq (.of_cert .const)
lemma raster_line (hs : 0 < s) : L.raster I S a (line a b s) = q L I S a b s :=
  (raster_completion (radial_line hs)).uniq (.of_cert (.line hs))
lemma raster_defect (hf : Radial a f) (hg : Radial a g) :
    (L.raster I S a f).defect (L.raster I S a g) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) f g) :=
  (raster_completion hf).defect (raster_completion hg)

lemma raster_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (L.raster I S a f).pull (up b) (sc L S c) = L.raster I S b (bend b k f) :=
  ((raster_completion hf).pull hab hc).uniq (raster_completion (radial_bend hf hab hc.nonneg))

lemma raster_res (hf : Radial a f) (h : J ≤ I) : (L.raster I S a f).res J = L.raster J S a f :=
  ((raster_completion hf).res h).uniq (raster_completion hf)
lemma raster_shift (hf : Radial a f) (t : ℝ) :
    (L.raster I S a f).shift (up t) = L.raster I S (a + t) (fun r => f r + t) :=
  ((raster_completion hf).shift t).uniq (raster_completion (hf.shift _))

lemma raster_raise (hf : Radial a f) (hab : a ≤ b) :
    L.raster I S a f ⊔ Probe.tap (up b) = L.raster I S b (fun r => max b (f r)) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp

lemma raster_mono_ae (hf : Radial a f) (hg : Radial b g) (hab : a ≤
    b) (h : ∀ᵐ r ∂L.μShape I S 1, f r ≤ g r) :
    L.raster I S a f ≤ L.raster I S b g := by
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect (hf.raise hab) hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right (sub_nonpos.mpr (max_le (hg.le hr) h))

omit [Bose] in
lemma floor_le (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) : a ≤ b := by
  obtain ⟨r, e, hr⟩ := (hg.near.and self_mem_nhdsWithin).exists
  exact (hf.le hr).trans ((h r hr).trans_eq e)

lemma raster_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    L.raster I S a f ≤ L.raster I S b g :=
      raster_mono_ae hf hg (floor_le hf hg h) (Spectrum.positive.mono h)
lemma raster_congr (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r = g r) :
    L.raster I S a f = L.raster I S b g :=
  le_antisymm (raster_mono hf hg fun _ hr => (h _ hr).le)
    (raster_mono hg hf fun _ hr => (h _ hr).ge)

lemma tap_le_raster (hf : Radial a f) : Probe.tap (up a) ≤ L.raster I S a f := by
  rw [← raster_const]
  exact raster_mono (.const _) hf (fun _ hr => hf.le hr)

lemma raster_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ b) :
    L.raster I S a f ≤ Probe.tap (up b) := by
  rw [← raster_const]
  exact raster_mono hf (.const _) h

lemma raster_cap' (hf : Radial a f) :
    (L.raster I S a f).cap (up a) = Asymptotic.const (U B) (cost (L.μShape I S 1) f (fun _ => a)) :=
      by
  rw [← Probe.defect_tap_right (tap_le_raster hf), ← raster_const, raster_defect hf (.const _)]

lemma raster_cap (hf : Radial a f) :
    (L.raster I S a f).cap (up a) = Asymptotic.const (U B) (∫ r, f r - a ∂L.μShape I S 1) := by
  rw [raster_cap' hf, cost_base (L.μShape I S 1) hf]

lemma raster_sup (hf : Radial a f) (hg : Radial a g) : L.raster I S a f ⊔ L.raster I S a g =
    L.raster I S a (f ⊔ g) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  apply Probe.eq_of_len (sup_le
    (raster_mono hf hs fun _ _ => le_max_left ..)
    (raster_mono hg hs fun _ _ => le_max_right ..))
  apply sub_left_inj (a := (L.raster I S a g).len) |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub (L.μShape I S 1) hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]

lemma raster_inf (hf : Radial a f) (hg : Radial a g) : L.raster I S a f ⊓ L.raster I S a g =
    L.raster I S a (f ⊓ g) := by
  have hs : Radial a (f ⊓ g) := hf.inf hg
  have hl : L.raster I S a (f ⊓ g) ≤ L.raster I S a f := raster_mono hs hf fun _ _ => min_le_left ..
  symm
  apply Probe.eq_of_len (le_inf hl (raster_mono hs hg fun _ _ => min_le_right ..))
  apply (sub_right_inj (a := (L.raster I S a f).len)).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ fun _ _ => by
    grind [Pi.inf_apply, sub_self, max_assoc, max_self]

lemma layer_const : L.layer D S a (fun _ => a) = Probe.tap (up a) := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]

lemma layer_shift (hf : Radial a f) (t : ℝ) :
    (L.layer D S a f).shift (up t) = L.layer D S (a + t) (fun r => f r + t) := by
  rw [layer, Probe.shift_focus _ _ _ D.le, raster_shift hf, ← up_add]

lemma layer_raise (hf : Radial a f) (hab : a ≤ b) :
    L.layer D S a f ⊔ Probe.tap (up b) = L.layer D S b (fun r => max b (f r)) := by
  rw [layer, Probe.focus_raise _ D.le (up_le hab), raster_raise hf hab]

lemma layer_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    L.layer D S a f ≤ L.layer D S b g := by
  have hab := floor_le hf hg h
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le (raster_mono (hf.raise hab) hg fun r hr => max_le (hg.le hr) (h r hr))

lemma layer_sup (hf : Radial a f) (hg : Radial a g) : L.layer D S a f ⊔ L.layer D S a g =
    L.layer D S a (f ⊔ g) := by
  rw [layer, ← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]

lemma layer_defect (hf : Radial a f) (hg : Radial a g) :
    (L.layer D S a f).defect (L.layer D S a g) =
      Asymptotic.const (U B) (cost (L.μShape D.J S 1) f g) := by
  rw [layer, Probe.defect_focus _ _ _ D.le, raster_defect hf hg]

lemma layer_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (L.layer D S a f).pull (up b) (sc L S c) = L.layer D S b (bend b k f) := by
  unfold layer
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le (up_le hab),
    ← pull_sc_raise hab, raster_pull hf hab hc]
end

variable [Bose]
lemma interp_layer {D : Cut} {a b m : ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} (hx : ∀ᶠ i in U B, (A i).Typed D.I (x i)) :
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) ((L.layer D S m h).read x) := by
  let p (P : L.Screen D.I S) :=
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) (P.read x)
  have psup {P R} (hp : p P) (hr : p R) : p (P ⊔ R) := by
    unfold p at *
    rw [Probe.read_sup hx]
    simpa only [sup_idem] using hp.sup hr
  -- Suffices that two balanced shifts fit under the endpoints.
  have fit {n j} (hj : Radial n j) (d : ℝ)
      (h₀ : ∀ r, 0 < r → j r ≤ f r + t * d) (h₁ : ∀ r, 0 < r → j r ≤ g r + (t - 1) * d) :
      p (L.layer D S n j) := by
    have e : (0 : Plane) =
        (1 - t) • Cone.up (-(t * d)) + t • Cone.up (-((t - 1) * d)) := by
      rw [← Cone.up_mul, ← Cone.up_mul, ← up_add,
        show (1 - t) * (-(t * d)) + t * (-((t - 1) * d)) = 0 by ring, up_zero]
    have h := Read.interp_read_shift hx (L.layer D S n j) e
    rw [Probe.shift_zero, layer_shift hj, layer_shift hj] at h
    exact h.mono
      (Probe.read_mono hx (layer_mono (hj.shift _) hf fun r hr => sub_le_iff_le_add.mpr (h₀ r hr)))
      (Probe.read_mono hx (layer_mono (hj.shift _) hg fun r hr => sub_le_iff_le_add.mpr (h₁ r hr)))
      le_rfl
  -- This gives the tap, since m is also bounded by the combination.
  have tap : p (Probe.tap (up m)) := by
    obtain ⟨r, ea, eb, em, hr⟩ :=
      (hf.near.and (hg.near.and (hh.near.and self_mem_nhdsWithin))).exists
    have hm := hle r hr
    rw [ea, eb, em] at hm
    rw [← layer_const (L := L) (D := D) (S := S)]
    exact fit (.const _) (b - a) (fun r hr => by linarith only [hf.le hr, hm])
      (fun r hr => by linarith only [hg.le hr, hm])
  -- Place a profile under the endpoints for any prescribed shift difference.
  let j (d r : ℝ) := min (h r) (min (f r + t * d) (g r + (t - 1) * d))
  let j' d r := max m (j d r)
  have hj (d : ℝ) : Radial m (j' d) ∧ p (L.layer D S m (j' d)) := by
    have hj : Radial (min m (min (a + t * d) (b + (t - 1) * d))) (j d) :=
      hh.inf₂ ((hf.shift _).inf₂ (hg.shift _))
    refine ⟨hj.raise (min_le_left ..), ?_⟩
    unfold j'
    rw [← layer_raise hj (min_le_left ..)]
    exact psup (fit hj d
      (fun _ _ => (min_le_right ..).trans (min_le_left ..))
      (fun _ _ => (min_le_right ..).trans (min_le_right ..))) tap
  -- Rationals suffice to cover the desired profile.
  have hcov (r) (hr : 0 < r) (y) (_ : m < y) (hy : y < h r) : ∃ d : ℚ, y ≤ j' d r := by
    have hs : IsOpen {d | y < j' d r} := isOpen_lt continuous_const (by unfold j' j; fun_prop)
    obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open hs
      ⟨g r - f r, lt_max_of_lt_right <| lt_min hy (lt_min
        (by linarith only [hy, hle r hr]) (by linarith only [hy, hle r hr]))⟩
    exact ⟨d, le_of_lt hd⟩

  refine Read.interp_of_approx fun ε hε => ?_
  obtain ⟨j, hj, hp, he⟩ := approx_of_countable (L.μShape D.J S 1) hh
    (fun j => p (L.layer D S m j))
    (by
      intro f g hf hg p₁ p₂
      rw [← layer_sup hf hg]
      exact psup p₁ p₂)
    (fun d : ℚ => j' d) (fun d => hj d) hcov hε
  have he' : 0 ≤ Asymptotic.const (U B) ε := Asymptotic.const_nonneg.mpr hε.le
  refine ⟨_, _, _, hp, (Read.ub_refl _).weaken he', (Read.ub_refl _).weaken he',
    (Probe.read_ub hx ..).weaken ?_⟩
  rwa [layer_defect hh hj, Asymptotic.const_le]
end

open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ} [Bose]
namespace H
def transferred (k : ℝ) (f g : ℝ → ℝ) (r : ℝ) := min (f r) (g r + k / r)

omit [Bose] in
lemma radial_transferred (hk : 0 ≤ k) (hf : Radial a f) (hg : Radial a g) :
    Radial a (transferred k f g) :=
  hf.of_le (hf.measurable.min (hg.measurable.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr)
      ((hg.le hr).trans (le_add_of_nonneg_right (div_nonneg hk hr.le))))
    (fun _ _ => min_le_left ..)
end H
open H
/-- Profile formula for transfer. -/
lemma raster_transfer (hf : Radial a f) (hg : Radial a g) (hc : Score L c k) :
    (L.raster I S a f).transfer (sc L S c) (L.raster I S a g) =
      L.raster I S a (transferred k f g) := by
  have h := radial_transferred hc.nonneg hf hg
  have hl : L.raster I S a (transferred k f g) ≤ L.raster I S a f :=
      raster_mono h hf (fun _ _ => min_le_left ..)
  symm
  apply Probe.eq_of_len
  · rw [Probe.le_transfer_iff _ _ _ (tap_le_raster hg), raster_pull h le_rfl hc]
    exact ⟨hl, raster_mono (radial_bend h le_rfl hc.nonneg) hg
      (fun _ hr => max_le (hg.le hr) (sub_le_iff_le_add.mpr (min_le_right ..)))⟩
  · rw [Probe.len_transfer _ _ (tap_le_raster hg), eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull hf le_rfl hc, raster_defect hf h,
        raster_defect (radial_bend hf le_rfl hc.nonneg) hg]
    refine congrArg _ <| cost_congr _ fun r hr => ?_
    unfold bend transferred
    have := hg.le hr
    grind

lemma eventual_transfer (hc : Score L c k) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ b, Radial b (bend b k f)) :
    ∀ᶠ b in atBot,
      (L.raster I S b (line b h s)).transfer (sc L S c) (L.raster I S b (bend b k f)) ⊔
        Probe.tap (up a) =
        L.raster I S a (line a h s ⊓ fun r => max a (f r)) := by
  have hd : Radial a (line a h s) := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot (a - k / l)] with b ha hb
  have he' : Radial b (line b h s) := radial_line hs
  have hr : Radial a (line a h s ⊓ fun r => max a (f r)) :=
    hd.of_le (hd.measurable.min (measurable_const.max hm))
      (fun _ hp => le_min (hd.le hp) (le_max_left ..)) (fun _ _ => min_le_left ..)
  have ht := radial_transferred hc.nonneg he' (hf b)
  rw [raster_transfer he' (hf b) hc, raster_raise ht ha]
  refine raster_congr (ht.raise ha) hr fun r hp => ?_
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc a b, max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  · have : max a (h - s / r) = a := he r hp hlt
    rw [this, min_eq_left (le_max_left ..), min_eq_left (le_max_left ..)]
  · have : b + k / r ≤ a := (add_le_add le_rfl (div_le_div_of_nonneg_left hc.nonneg hl hrl)).trans
      (le_sub_iff_add_le.mp hb)
    rw [← max_assoc, max_eq_left this]

lemma eventual_transfer_le (hf : Radial a f) (hc : Score L c k) (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ b in atBot, (L.raster I S b (line b h s)).transfer (sc L S c) (L.raster I S b (bend b k f)) ≤
      L.raster I S a f := by
  filter_upwards [eventual_transfer (I := I) (S := S) (a := a) (h := h)
    hc hs hf.measurable (fun _ => radial_bend_pos hf hk)] with b hb
  refine (le_sup_left.trans_eq hb).trans (raster_mono ?_ hf ?_)
  · exact (radial_line hs).inf (hf.raise le_rfl)
  · exact fun _ hr => (min_le_right ..).trans (max_le (hf.le hr) le_rfl)

lemma eventual_transfer_lines (hc : Score L c k) (hs : 0 < s) (ht : 0 < t + k) {j : ℝ} :
    ∀ᶠ b in atBot,
      (L.raster I S b (line b h s)).transfer (sc L S c) (L.raster I S b (line b j (t + k))) ⊔
        Probe.tap (up a) =
        L.raster I S a (line a h s ⊓ line a j t) := by
  let f := fun r => j - t / r
  have he : ∀ b, bend b k f = line b j (t + k) := by
    intro b; funext r
    dsimp only [f, bend, line]
    rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer (I := I) (S := S) (a := a) (h := h) (f := f) hc hs (by fun_prop)
      (fun b => (he b).symm ▸ radial_line ht)
end OAI.NumberTheory.Beal.LocalModel

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}
def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)
lemma re_line (a b s d : ℝ) : re d (line a b s) = line a b (s / d) := by
  funext r
  simp only [re, line, bend, div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))
/-- Rescale degree `d`. -/
structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)

variable {φ} [Bose]
namespace Law
variable (law : Law I d φ)
include law
lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has (L.raster I S a (line a b (s / d))) x) :
    W.Has (L.raster I T a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2

lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    (L.raster I T a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      L.raster I S a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ L.raster I S a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩, ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]

lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    (L.raster I T a f).pull (up a) φ ≤ L.raster I S a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has (L.raster I T a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rwa [raster_defect hf hj, Asymptotic.const_le]
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩

lemma le (hf : Radial a f) : (L.raster I T a f).pull (up a) φ ≤ L.raster I S a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg _ _)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := L.raster I S a g) ?_ le_rfl)
  · rwa [raster_defect hg hf', zero_add, Asymptotic.const_le]
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g :=
    funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)

open Classical in
/-- An exact pull remains exact on any measurable subset of frequencies.
Complementary pieces intersect only in the floor tap, so modularity
recovers each piece from their supremum. -/
lemma cut (hf : Radial a f) {s : Set ℝ} (hs : MeasurableSet s)
    (he : (L.raster I T a f).pull (up a) φ = L.raster I S a (re d f)) :
    let g := s.piecewise f (fun _ => a)
    Radial a g ∧ (L.raster I T a g).pull (up a) φ = L.raster I S a (re d g) := by
  let g (u : Set ℝ) := u.piecewise f (fun _ => a)
  have lo (u : Set ℝ) (r) (hr : 0 < r) : g u r ≤ f r := by
    by_cases h : r ∈ u <;> simp [g, h, hf.le hr]
  have rad (u : Set ℝ) (hu : MeasurableSet u) : Radial a (g u) :=
    hf.of_le (hf.measurable.piecewise hu measurable_const)
      (fun _ hr => iteInduction (fun _ => hf.le hr) (fun _ => le_rfl)) (lo u)
  have hg := rad s hs
  have hh := rad sᶜ hs.compl
  have part (x) (hx : 0 < x) : max (g s x) (g sᶜ x) = f x ∧ min (g s x) (g sᶜ x) = a := by
    by_cases h : x ∈ s <;> simp [g, h, hf.le hx]
  have hs' : L.raster I T a (g s) ⊔ L.raster I T a (g sᶜ) = L.raster I T a f := by
    rw [raster_sup hg hh]
    exact raster_congr (hg.sup hh) hf fun _ hx => (part _ hx).1
  have hd : L.raster I S a (re d (g s)) ⊓ L.raster I S a (re d (g sᶜ)) = Probe.tap (up a) := by
    unfold re
    rw [raster_inf (hg.dilate law.pos) (hh.dilate law.pos), ← raster_const]
    exact raster_congr ((hg.dilate law.pos).inf (hh.dilate law.pos)) (.const _)
      fun _ hx => (part _ (mul_pos law.pos hx)).2
  have hl : L.raster I S a (re d (g s)) ≤ L.raster I S a (re d f) :=
    raster_mono (hg.dilate law.pos) (hf.dilate law.pos) (fun _ hr => lo s _ (mul_pos law.pos hr))
  rw [← he, ← hs', Probe.pull_sup] at hl
  have hm := Probe.modular (L.raster I S a (re d (g sᶜ))) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull _ _ _),
    inf_of_le_right (hl.trans (sup_le_sup le_rfl (law.le hh)))] at hm
  exact ⟨hg, le_antisymm (law.le hg) hm.ge⟩

lemma eq (hf : Radial a f) (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    (L.raster I T a f).pull (up a) φ = L.raster I S a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := L.raster I S a j ≤ (L.raster I T a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have he : (L.raster I T a (line' b)).pull (up a) φ = L.raster I S a (re d (line' b)) := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    obtain ⟨hg, hk⟩ := law.cut hl hs he
    refine ⟨hg.dilate law.pos, hk.ge.trans (Probe.pull_mono _ (raster_mono hg hf ?_))⟩
    intro r hr
    by_cases h : r ∈ s b
    · simpa only [piecewise_eq_of_mem _ _ _ h] using (show line' b r ≤ f r from h)
    · simpa only [piecewise_eq_of_notMem _ _ _ h] using hf.le hr
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b := max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)
end Law

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) : Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩

omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n S T) : Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    (L.raster I T a f).pull (up a) (fun _ => g.f) ≤ L.raster I S a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf

include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    (L.raster I T a f).pull (up a) (fun _ => g.f) = L.raster I S a (fun r => f ((n : ℝ) / m * r)) :=
      by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le

lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) : (L.raster I T a f).pull (up a) (fun i => g.f (c i)) ≤
      L.raster I S a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩
end OAI.NumberTheory.Beal.LocalModel.H
