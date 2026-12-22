module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Width.Gradient
public import OAI.NumberTheory.Beal.WindowPrice.Standard

import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.SectorTap.Interpolation

noncomputable section
namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  -- Use the two barycentric coordinates of the middle slope.
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one
    (by rw [← add_div, sub_add_sub_cancel, div_self hxy.ne'])
    (by rw [one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hxy.ne']
        grobner)
  simpa only [mul_one] using And.intro e.1.1 e.2.1

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    grind only
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    exact (add_le_of_nonpos_right <| mul_nonpos_of_nonneg_of_nonpos hwt <|
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le).trans <|
        mul_le_of_le_one_right hws ((div_le_one hx).mpr (sub_le_sub_left hr.1 _))
  · rw [e]
    exact (add_le_of_nonpos_left <| mul_nonpos_of_nonneg_of_nonpos hws <|
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le).trans <|
        mul_le_of_le_one_right hwt ((div_le_one hy).mpr (sub_le_sub_right hr.2 _))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    -- Both coordinates carry at least (1 − η)/2 of the widened height.
    rw [mul_div_assoc', mul_div_assoc', ← add_div, le_div_iff₀' two_pos,
      mul_comm _ (1 - g.η), mul_comm _ (1 - g.η)]
    exact hh.trans (add_le_add (widen_compensates g hs) (widen_compensates g ht))

section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

/-- Side value tapped at widened height. -/
structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ) (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x

namespace Side

variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem floor (hx : Side W g b s x) : W.At 0 x :=
  hx.high.cool (by simpa using hx.nonneg.trans (le_widen g hx.nonneg))

theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)

theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

open NumberField

theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))

end Side

variable {W : World L}

theorem up_mid {a b c : ℝ} (h : a + b = 2 * c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul, ← up_mul, ← up_add, sub_half, ← mul_add, h, ← mul_assoc,
    div_mul_cancel₀ _ two_ne_zero, one_mul]

namespace Pure

variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]

abbrev Reading := Read L (fun _ => Segre.env g n F)

/-- Read the input digits. -/
def digits (h : Fin n → ℝ) : Reading L g n F :=
  Finset.univ.sup fun i : Bool × Fin n =>
    Read.tap (up (h i.2)) fun _ x => x i

/-- Read the inputs and the convolution outputs. -/
def pair (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) : Reading L g n F :=
  digits L g n F h ⊔
  Finset.univ.sup fun r =>
    (Probe.mask (I := g.all) g.mid 0 (up (k r))).read fun _ x => Segre.coeff x r

variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}

theorem sees_digits (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (digits L g n F h) x ↔ ∀ i : Bool × Fin n,
      W.At (up (h i.2)) (fun j w => x j w i) := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (pair L g n F h k) x ↔
      (∀ i : Bool × Fin n, W.At (up (h i.2)) (fun j w => x j w i)) ∧
      ∀ r, W.Has (Probe.mask (I := g.all) g.mid 0 (up (k r)))
        (fun j w => Segre.coeff (x j w) r) := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read (Segre.typed_output _), hx, true_and]

variable (L g n F)

theorem cost_digits (hh : ∀ i, 0 ≤ h i) :
    (digits L g n F h).cost =
      Asymptotic.const u (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log (Nat.card F)) := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom (g.side i.1) F
  let d (i) : Read L (A i) := Read.tap (up (h i.2)) (fun _ => id)
  have he : digits L g n F h = Read.pi d := by
    refine Read.ext fun W x hx => ?_
    have hx' := World.assigns_pi.mp hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, hx', true_and, id_eq]
  rw [he, Read.pi_cost, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d A
  rw [Read.cost_tap_id_atom_up (hh i.2), Angle.mass_side, mul_comm g.ω]

/-- A pair of constant heights supplies raised taps. -/
private theorem raise_le (c H : ℝ) (hc : 0 ≤ c) :
    (Segre.taps L g n F H).raise c ≤ pair L g n F (fun _ => c) (fun _ => c + H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hi, ho⟩ := (sees_pair hx.assigns).mp hx
  have hs : (W.shift (-up c)).Assigns (fun _ => Segre.env g n F) x := by
    rwa [World.assigns_shift_iff hx.assigns, neg_neg, World.at_pi]
  rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
  refine ⟨hs, fun r => ?_⟩
  have hr := (World.has_shift (a := -up c)).mpr (ho r)
  rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm (up c), add_neg_cancel_right] at hr
  exact hr.change_focus g.mid_le (hs.zero.map fun _ y => Segre.coeff y r)

/-- Reversing both inputs. -/
private theorem cost_rev_le (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) :
    (pair L g n F (fun i => h i.rev) (fun r => k r.rev)).cost ≤
      (pair L g n F h k).cost := by
  let f : (Bool × Fin n → F) → (Bool × Fin n → F) := fun x i => x (i.1, i.2.rev)
  have inv : Function.Involutive f := fun x => funext fun i => by simp [f]
  let A (_ : ι) := Segre.env g n F
  have he (j) : (A j).Local (A j) f := fun _ _ _ h i => h (i.1, i.2.rev)
  have hi (j) : (A j).IsIso (A j) inv.toPerm := Env.isIso_iff.mpr ⟨he j,he j⟩
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (Eventually.of_forall hi) (pair L g n F h k)).le
  refine Read.le_iff.mpr fun W x hx => (sees_pair hx.assigns).mpr ?_
  have hx' := ((World.sees_comap (Eventually.of_forall he)).mp hx).2
  obtain ⟨hi, ho⟩ := (sees_pair hx'.assigns).mp hx'
  exact ⟨fun i => by simpa [f] using hi (i.1, i.2.rev),
    fun r => by simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev⟩

/-- Pure (digit, convolution) gradients on both sides. -/
def plus (H : ℝ) : Reading L g n F := pair L g n F (fun i => ig n H i) (fun r => og n H H r)

theorem val_le (sat : Segre.Saturated L) {H : ℝ} (hH : 0 ≤ H) :
    Asymptotic.const u (val g n H (Real.log (Nat.card F))) ≤ (plus L g n F H).cost := by
  let p (i : Fin n) := ig n H i
  let t (r : Fin (2*n-1)) := og n H H r
  let hi := plus L g n F H
  let rev := pair L g n F (fun i => p i.rev) (fun r => t r.rev)
  let c := center n H
  let mid := pair L g n F (fun _ => c) (fun _ => c + H)
  have hc : 0 ≤ c := center_nonneg hH n
  have interp : Read.Interp (1/2) hi rev mid :=
    (Read.interp_finset_sup fun i _ => Read.interp_tap _ (up_mid (ig_rev H i.2))).sup <|
    Read.interp_finset_sup fun r _ =>
      Read.interp_read_mask (Segre.typed_output _) g.mid_le (up_mid (og_rev H H r))
  have hcost : mid.cost ≤ hi.cost := by
    have k := (interp.cost ⟨by norm_num, by norm_num⟩).trans (add_le_add le_rfl
      (smul_le_smul_of_nonneg_left (cost_rev_le L g n F p t) (by norm_num)))
    simpa only [hi, plus, p, t, ← add_smul, sub_add_cancel, one_smul] using k
  refine le_trans ?_ ((Read.cost_mono (raise_le L g n F c H hc)).trans hcost)
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n F H hH) (le_of_eq ?_)
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  grind

end Pure

end

section
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

namespace Setup
variable (P)

abbrev CO (i : P.L.ι) := Fin (2 * P.N i - 1)

def inp (s : ℝ) (i : P.L.ι) (j : Fin (P.N i)) := widen P.angle (ig (P.N i) s j)

def bump (H : ℝ) (i : P.L.ι) (j : Fin (P.N i)) := cap P.angle (P.N i) H j

end Setup

namespace Run

/-- Unexpanded part of the assignment. -/
def ori (z : r.large.Assign) : r.old.Assign := fun a b => (z a b).1

/-- New digits at one prime. -/
def digits (a : A) (i : P.L.ι) (z : r.large.Assign) (j : Bool × Fin (P.N i)) : P.L.k i :=
  (z a j.1).2 i j.2

/-- Actual prefix on one packet. -/
def pfx (a : A) (i : P.L.ι) (k : P.CO i) (z : r.large.Assign) :=
  P.L.clip i (k.val / P.q) (r.large.out a (P.slot k) z)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

def mask {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (s : ℝ) (i : P.L.ι) (k : P.CO i) : Probe L P.angle.all G :=
  Probe.mask P.angle.mid 0 (up (og (P.N i) s r.H k))

variable (W : World L) (x : W.Val (fun _ => r.large.Assign))

def Given (h : ∀ i, Fin (P.N i) → ℝ) : Prop :=
  ∀ a i (j : Bool × Fin (P.N i)),
    W.At (up (h i j.2)) (fun z w => r.digits a i (x z w) j)

def Prefixes (s : ℝ) : Prop := ∀ a i k, W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w))

structure Loaded (s : ℝ) : Prop where
  ax : W.Assigns (fun _ => r.large.env) x
  high : r.H ≤ s
  given : r.Given W x (P.inp s)

variable {r W x} {s : ℝ}

private theorem typed (hx : W.Assigns (fun _ => r.large.env) x)
    (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    W.Typed (P.angle.side b) (fun z w => f (x z w a b)) :=
  hx.typed (.of_forall fun _ => (r.large.typed_proj a b).post f)

private theorem has_sum {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)} {J : Type} [Fintype J] {f : J → W.Val (fun _ => Y)}
    (hf : ∀ j, W.Has T (f j)) : W.Has T (fun i w => ∑ j, f j i w) := by
  simpa only [← Finset.sum_apply] using World.has_sum (d := Finset.univ) fun j _ => hf j

private theorem has_iff_of_sub {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)} {f g : W.Val (fun _ => Y)} (h : W.Has T (f - g)) :
    W.Has T f ↔ W.Has T g := ⟨fun hf => by simpa using hf.sub h, fun hg => by simpa using h.add hg⟩

namespace Loaded
variable (h : r.Loaded W x s)
include h

theorem nonneg : 0 ≤ s := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem bottom (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    Side W P.angle b 0 (fun z w => f (x z w a b)) where
  nonneg := le_rfl
  typed := typed h.ax a b f
  high := by rw [widen_zero, up_zero]; exact h.ax.zero.map (fun _ y => f (y a b))

/-- The low part is tapped through height 2H. -/
theorem low (a : A) (b : Bool) {Y : Type} (f : P.L.Digits P.q → Y) :
    Side W P.angle b (2 * r.H) (fun z w => f (x z w a b).2) where
  nonneg := mul_nonneg two_pos.le r.nonneg
  typed := typed h.ax a b (fun y => f y.2)
  high := by
    have hw : W.At (up (widen P.angle (2 * r.H))) (fun z w => (x z w a b).2) := by
      refine World.at_pi.mpr fun i => World.at_pi.mpr fun j => (h.given a i (b, j)).cool ?_
      simp only [temp_up]
      exact fun _ => widen_mono _ ((by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
        (ig_lb h.nonneg j))
    exact hw.map (fun _ => f)

private theorem part (a : A) (i : P.L.ι) (b : Bool) (d : P.Idx i) :
    Side W P.angle b (ig (P.N i) s (P.deg d)) (fun z w =>
      P.term i ((r.l a).sig (x z w a b).1) (x z w a b).2 d) := by
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high (Nat.le_add_right ..)]
    exact h.bottom a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inr j))
  | inl j =>
    exact ⟨ig_nonneg h.nonneg ..,
      typed h.ax a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)),
      (h.given a i (b, j)).map (fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)⟩

/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem prefix_iff (a : A) (i : P.L.ι) (k : P.CO i) :
    W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w)) ↔
      W.Has (r.mask s i k) (fun z w => Segre.coeff (r.digits a i (x z w)) k) := by
  let ins := P.L.insertLast i (k.val / P.q)
  refine Iff.trans (b := W.Has (r.mask s i k)
    (fun z w => ins (Segre.coeff (r.digits a i (x z w)) k))) (has_iff_of_sub ?_)
    ⟨World.has_mask_of_injective P.angle.mid_le (fun _ => ins)
        (.of_forall fun _ => P.L.insertLast_inj ..), fun hy =>
      hy.mask_map P.angle.mid_le (fun _ => ins)⟩
  let X z w b := (r.l a).sig (x z w a b).1
  let Z z w b := (x z w a b).2
  let c (d e : P.Idx i) z w :=
    if 2 * wo (P.N i) k < wi (P.N i) (P.deg d) + wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) (P.contrib i (X z w false) (X z w true)
        (Z z w false) (Z z w true) k d e)
    else 0
  suffices W.Has (r.mask s i k) (fun z w => ∑ d, ∑ e, c d e z w) by
    refine this.congr (.of_forall fun z => funext fun w => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact (P.carry i (X z w) (Z z w) k k.isLt).symm
  refine has_sum fun d => has_sum fun e => ?_
  unfold c
  split
  · rename_i hh
    exact (h.part a i false d).combine (h.part a i true e)
      (correction_le h.nonneg h.high hh)
      (fun _ u v => P.L.clip _ _ (twist P.stage (P.slot k) (P.slot (P.deg d))
        (P.slot (P.deg e)) * (u * v)))
  · exact World.has_zero

end Loaded

theorem of_bump (hx : W.Assigns (fun _ => r.large.env) x) (hb : r.Given W x (P.bump r.H)) :
    r.Loaded W x (2 * r.H) ∧ r.Prefixes W x (2 * r.H) := by
  have hl : r.Loaded W x (2 * r.H) := by
    refine ⟨hx, le_mul_of_one_le_left r.nonneg one_le_two,
      fun a i j => (hb a i j).cool fun _ => ?_⟩
    rw [temp_up, temp_up]
    exact le_cap _ r.nonneg ..
  refine ⟨hl, fun a i k => (hl.prefix_iff ..).mpr ?_⟩
  have side (b) (j : Fin (P.N i)) :
      Side W P.angle b (ig (P.N i) (2 * r.H) j + r.H)
        (fun z w => r.digits a i (x z w) (b, j)) :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b (fun y => y.2 i j), hb a i (b, j)⟩
  unfold Segre.coeff
  refine has_sum fun d => has_sum fun e => ?_
  split
  · rename_i he
    exact (side false d).combine (side true e) (by rw [← he, leading_eq]) (fun _ => (· * ·))
  · exact World.has_zero

end Run

end

namespace Run

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}

section
variable {r L}

/-- Reserve taps supply prefixes at the flat gradient. -/
theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2) (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)

include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)

namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h

/-- The cross terms are tapped by the input gradients. -/
private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t)
    (by rw [zero_add]; exact mul_le_mul_of_nonneg_left ht two_pos.le)
    (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t)
    (by rw [add_zero]; exact mul_le_mul_of_nonneg_left ht two_pos.le)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm

private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_sub, mul_left_comm _ d]
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub hs, fun hq => by simpa using hs.add hq⟩

variable [L.WindowLaws]

set_option maxHeartbeats 800000 in
private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K) (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact (c := c) (d := r.top) ?_ I
    refine World.hasTapMod_of_at (W := W) (c := c) (a := up (widen P.angle (2 * r.H)))
      hl.typed hl.floor hl.high (fun _ _ => ?_)
    rw [temp_up]
    exact (r.top_le.trans (le_mul_of_one_le_left r.nonneg one_le_two)).trans
      (le_widen _ (mul_nonneg two_pos.le r.nonneg))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    unfold f Band.up Profile.rise
    split <;> simp
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  simp [y, ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P)), nn]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j

end Loaded

end

abbrev Request := Read L.series (fun _ => r.large.env)

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun j : Bool × Fin (P.N i) =>
        Read.tap (up (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
    (Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun k => (r.mask s i k).read (fun _ => r.pfx a i k)))

theorem pfx_typed (a i k) : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all (r.pfx a i k) :=
  .of_forall fun _ => r.large.typed _

theorem interp_path : Read.Interp (1/2) (r.path L 0) (r.path L (2 * r.H)) (r.path L r.H) := by
  refine (Read.interp_refl _ _).sup (.sup ?_ ?_)
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_tap _
        (up_mid (by rw [Setup.inp, ig_zero, widen_zero, zero_add]
                    unfold Setup.inp widen ig
                    rw [mul_assoc 2, mul_left_comm]))
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_read_mask (r.pfx_typed L ..)
        P.angle.mid_le (up_mid (by
          rw [og_zero, og, og, mul_add, two_mul r.H]
          rw [mul_assoc 2, add_left_comm]))

theorem sees_path {s : ℝ} (hx : W.Assigns (fun _ => r.large.env) x) :
    W.Sees (r.path L s) x ↔ W.Sees (r.core.read L) x ∧
      r.Given W x (P.inp s) ∧ r.Prefixes W x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read (r.pfx_typed L ..), hx, true_and]
  rfl

/-! ### Separating the letters -/

def separate : r.large.Assign ≃ r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i) where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 a b, fun i j => x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sepEnv := r.old.env.prod (Env.pi fun _ : A =>
  Env.pi fun i => Segre.env P.angle (P.N i) (P.L.k i))

theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  refine ⟨fun h => ⟨fun a b hr => congrArg Prod.fst (h a b hr),
    fun a i j hr => congrArg (fun z => z.2 i j.2) (h a j.1 hr)⟩, ?_⟩
  exact fun h a b hr => Prod.ext (h.1 a b hr) (funext fun i => funext fun j => h.2 a i (b, j) hr)

theorem assigns_digits (hx : W.Assigns (fun _ => r.large.env) x) (a i) :
    W.Assigns (fun _ => Segre.env P.angle (P.N i) (P.L.k i))
      (fun z w => r.digits a i (x z w)) :=
  hx.map (.of_forall fun _ _ _ _ h => (r.iso.local h).2 a i)

/-- Read base together with independent digit tests on all fresh variables. -/
def independent (T : ∀ i, Pure.Reading L.series P.angle (P.N i) (P.L.k i)) : r.Request L :=
  ((r.base.read L).prod (Read.pi fun _ : A => Read.pi T)).comap (fun _ => r.separate)

theorem cost_independent (T) :
    (r.independent L T).cost =
      (r.base.read L).cost + ∑ _a : A, ∑ i, (T i).cost := by
  rw [independent, Read.cost_comap (.of_forall fun _ => r.iso), Read.prod_cost, Read.pi_cost]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Read.pi_cost T)

theorem sees_independent (hx : W.Assigns (fun _ => r.large.env) x) (T) :
    W.Sees (r.independent L T) x ↔
      W.Sees (r.base.read L) (fun z w => r.ori (x z w)) ∧
      ∀ a i, W.Sees (T i) (fun z w => r.digits a i (x z w)) := by
  rw [independent, World.sees_comap (.of_forall fun _ => r.iso.local),
    and_iff_right hx, World.sees_prod, World.sees_pi]
  simp only [World.sees_pi]
  rfl

/-! ### Left, middle, right -/

theorem left : r.path L 0 ≤ (r.core + r.reserve).read L := by
  rw [Test.read_add]
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := World.sees_sup.mp hx
  refine (r.sees_path L hx.assigns).mpr ⟨h.1, fun a i j => ?_, prefixes_zero h.2⟩
  rw [Setup.inp, ig_zero, widen_zero, up_zero]
  exact hx.assigns.zero.map (fun _ x => r.digits a i x j)

variable [L.WindowLaws]

theorem middle : r.independent L (fun _ => Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hc, hd, hp⟩ := (r.sees_path L hxa).mp hx
  have h : r.Loaded W x r.H := ⟨hxa, le_rfl, hd⟩
  refine (r.sees_independent L hxa _).mpr ⟨h.core_iff.mp hc,
    fun a i => (Pure.sees_pair (r.assigns_digits L hxa a i)).mpr
      ⟨fun j => ?_, fun k => (h.prefix_iff a i k).mp (hp a i k)⟩⟩
  exact (hd a i j).cool fun _ => by
    rw [temp_up, temp_up]
    exact le_widen _ (ig_nonneg r.nonneg ..)

theorem right :
    r.path L (2 * r.H) ≤
      r.independent L (fun i => Pure.digits L.series _ _ _ (P.bump r.H i)) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hb, ht⟩ := (r.sees_independent L hxa _).mp hx
  obtain ⟨h, hp⟩ := of_bump hxa
    (fun a i => (Pure.sees_digits (r.assigns_digits L hxa a i)).mp (ht a i))
  exact (r.sees_path L hxa).mpr ⟨h.core_iff.mpr hb, h.given, hp⟩

omit [L.WindowLaws] in
private theorem twice {x y z : Asymptotic L.U} (h : y ≤ (1 - (1:ℝ)/2) • x + ((1:ℝ)/2) • z) :
    y + y - z ≤ x := by
  rw [sub_le_iff_le_add]
  refine (add_le_add h h).trans_eq ?_
  norm_num [add_add_add_comm, ← add_smul, ← add_smul]

/-- Price bound for the width step in one laboratory. -/
public theorem step (sat : Segre.Saturated L.series) :
    (r.base.read L).cost + Asymptotic.const L.U (Fintype.card A * P.totalGain r.H) ≤
      ((r.core + r.reserve).read L).cost := by
  have h := twice L (((r.interp_path L).mono (r.left L) (r.right L) (r.middle L)).cost
    ⟨by norm_num, by norm_num⟩)
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at h
  refine le_trans (add_le_add le_rfl ?_) h
  rw [show Fintype.card A * P.totalGain r.H = ∑ _a : A, ∑ i,
    gain P.angle (P.N i) r.H (Real.log (Nat.card (P.L.k i))) by simp [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle (P.N i) (P.L.k i) sat r.nonneg
  exact sub_le_sub (add_le_add hp hp) (Pure.cost_digits _ _ _ _
    (h := P.bump r.H i) (fun j => cap_nonneg _ r.nonneg _ j)).le

end Run

end OAI.NumberTheory.Beal.Width
