-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Sensor.Multiplexing
import OAI.NumberTheory.Beal.ProbeCalculus.Partition
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
import OAI.NumberTheory.Beal.Bose.SeedBasic

/-!
# Sending the multiplexed windows

This file defines the power sensors, i.e. the `Rig` including the signal
and noise coefficients, and the weights for the formal variables.

-/

noncomputable section
/-! Bare vertical taps as views. -/

namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
variable {X Y Z : Type}
def pull (f : Y → X) : TapList X →+ TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }
@[simp] theorem pull_ask (f : Y → X) (g : X → Z) h :
    (ask g h).pull f = ask (g ∘ f) h := by simp [pull, ask]
def shift (a : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }
@[simp] theorem shift_ask a (f : X → Y) h :
    (ask f h).shift a = ask f (h+a) := by simp [shift, ask]

/-- Raise all taps by a constant, and include a full tap at that height. -/
def raise (t : TapList X) (a : ℝ)  := ask id a + t.shift a
theorem scale_shift (t : TapList X) a g : (t.shift a).scale g = (t.scale g).shift (g*a) := by
  induction t using induct <;> simp_all [mul_add]

theorem scale_raise (t : TapList X) a g :
    (t.raise a).scale g = (t.scale g).raise (g*a) := by simp [raise, scale_shift]
theorem scale_pull (t : TapList X) (f : Y → X) g :
    (t.pull f).scale g = (t.scale g).pull f := by
  induction t using induct <;> simp_all

def view (t : TapList X)  := (t.map fun b => View.copy (up b.h) b.f).sup
@[simp] theorem view_zero : (0 : TapList X).view = ⊥ := by simp [view]
@[simp] theorem view_add (s t : TapList X) : (s+t).view = s.view ⊔ t.view := by simp [view]
@[simp] theorem view_ask (f : X → Y) h :
    (ask f h).view = View.copy (up h) f := by simp [view, ask]
theorem view_scale (t : TapList X) g : (t.scale g).view = t.view.map (g • ·) := by
  induction t using induct <;> simp_all [View.map_sup, View.map_copy, up_mul]
end OAI.NumberTheory.Beal.WindowPrice.TapList

/-!
# Partition associated to a cut

For reading on the subsector `J` of `I`, use the partition containing
`J` and the (up to two) complementary pieces.

-/

namespace OAI.NumberTheory.Beal.Cut
open scoped Classical
open Cone
def cell (a b : ℝ) : Finset Sector :=
  if h : a < b then {.mk a b h} else ∅
def parts (c : Cut)  := insert c.J <| cell c.I.lo c.J.lo ∪ cell c.J.hi c.I.hi
theorem mem_cell {S } {a b } : S ∈ cell a b ↔ S.lo = a ∧ S.hi = b := by
  have := S.lt
  unfold cell
  split <;> simp [Sector.ext_iff]
  grind

variable (c : Cut)
theorem mem_parts_iff {S } : S ∈ c.parts ↔
    S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi := by
  simp  [parts, Finset.mem_insert, Finset.mem_union, mem_cell]

theorem mem_parts : c.J ∈ c.parts := c.mem_parts_iff.mpr <| .inl rfl
theorem partition_parts : c.I.Partition c.parts := by
  obtain  := Sector.le_iff.mp c.le
  have hm := c.J.lt
  constructor
  grind  [mem_parts_iff, Sector.le_iff]
  grind  [mem_parts_iff, Sector.Apart, Sector.ext_iff]
  rintro r ⟨hrl, hrr⟩
  rcases lt_or_ge r c.J.lo with h|h
  use .mk _ _ <| hrl.trans_lt h, c.mem_parts_iff.mpr <| .inr <| .inl ⟨rfl,rfl⟩, hrl, h.le
  rcases lt_or_ge c.J.hi r with g|g
  use .mk _ _ <| g.trans_le hrr, c.mem_parts_iff.mpr <| .inr <| .inr ⟨rfl,rfl⟩, g.le
  exact ⟨_, c.mem_parts, h, g⟩

theorem cell_card_le a b : (cell a b).card ≤ 1 := by grind [cell]
theorem card_parts_le_three : c.parts.card ≤ 3 :=
  (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_union_le ..).trans <| Nat.add_le_add (cell_card_le ..) <| cell_card_le ..

theorem parts_self (h : c.J = c.I) : c.parts = {c.I} := by simp [parts, h, cell]
end OAI.NumberTheory.Beal.Cut

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor NumberField
open scoped Classical
variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- The sector for each sensor. -/
def sector (i : D)  := (P.win i).cut.I

/-- Pieces of the sector. -/
abbrev Piece (i : D)  := ↥(P.win i).cut.parts

/-- One signal and one noise per piece (signal shared across pieces), in
each slot (including terminal). -/
abbrev Term (i : D)  := Fin (N+1) × Option (P.Piece i)

/-- Noise variables, across all sensors. -/
abbrev Noise  := Σ i , Fin (N+1) × P.Piece i

/-- Assignments. `b` is the scale for seeds. -/
abbrev Assign (b : ℝ)  := (J → X) × (P.Noise → Seed b)

/-- Tap height for the noise symbol. -/
def level (h T : ℝ) (u : P.Noise)  :=
  let i := u.1
  let j := u.2.1
  let a := u.2.2
  if a.val = (P.win i).cut.J then
    (P.start i - j.val) * (h*T) + Fin.lastCases 0 (P.top i) j
  else (N - j.val) * (h*T)

/-- Common sensor height. -/
def height (h T : ℝ)  := h*T^2

/-- Isolate a common factor of this score (valuation times zoom). -/
def floorScore (h T : ℝ) (i : D)  := height h T * (P.base i).lo

/-- Score increment in a slot before the bounded perturbations. -/
def coeffScore (h T : ℝ) (i : D) (j : Fin <| N+1)  :=
  (bandAt (P.base i) j.val).lo / (1 - ratio (P.base i)) * (h*T)

/-- Full scores. Shift `δ` controls window tops; `β` controls baseline correction. -/
def score (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) i (t : P.Term i)  :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)

/-- Signal, disabled in a blank comparison. -/
def carrier (live : Bool) (i : D) (j : Fin <| N+1) (x : J → X) : 𝓞 K :=
  if live then Fin.lastCases 0 (fun k => (P.win i).x <| x <| P.page i k) j else 0

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
/-- Coefficient of a term over the algebraic closure. -/
def coefficient (live : Bool) b i (t : P.Term i) (x : P.Assign b)  :=
  match t.2 with
  | none => e <| P.carrier live i t.1 x.1
  | some a => e (P.win i).d * Seed.value F (x.2 ⟨i, t.1, a⟩)

section Rig
variable [Fintype J] [Fintype D]
def rigEnv b : Env <| P.Assign b :=
  (Env.pi fun _ => A).prod <| Env.pi fun u => Env.atom u.2.2.val _

/-- Taps for shifted sheets and noise symbols, plus base at zero. -/
def rigTap (h T : ℝ) (live : Bool) b : TapList <| P.Assign b :=
  TapList.ask id 0 +
    (∑ s, ((if live then P.tap s else 0).raise <| P.off s * (h*T)).pull (fun x => x.1 s) +
     ∑ u, TapList.ask (fun x => x.2 u) (P.level h T u))

/-- Realize as raw sensors; sites scaled by `h`; large parameter `T`; `live`
toggles the sheets' taps and signals; `b` determines seed alphabets. -/
def rig (h T : ℝ) (live : Bool) b : PowerPrice.Rig F (P.Assign b) P.Term := ⟨P.rigEnv b,
    (P.rigTap h T live b).view,
    fun _ => height h T,
    P.coefficient e live b,
    by
        rw [rigTap, TapList.view_add, TapList.view_ask, up_zero]
        exact fun _ _ h => h.1 rfl,
    by
        have he (x : 𝓞 K)  := x.prop.map e.toIntAlgHom
        rintro i ⟨j, _|a⟩ x
        exact he _
        exact (he _).mul <| Seed.value_integral ..⟩

theorem rig_typed h T live b : (P.rig e h T live b).Typed P.sector := by
  rintro i ⟨j, _|a⟩ x y hxy
  suffices hh : P.carrier .. = P.carrier .. from
    congrArg (fun z : 𝓞 K => e z) hh
  cases j using Fin.lastCases with
  | last => simp [carrier]
  | cast k => simp [carrier, (P.win i).typed <| hxy.1 _]
  exact congrArg (fun z => e _ * Seed.value F z) <| hxy.2 _ <| (P.win i).cut.partition_parts.le
    a.property
end Rig

section Scale
variable (g d : ℝ) (hd : 0 < d) (h T : ℝ)
theorem height_scale : height (g*h) T = g * height h T := mul_assoc ..
theorem score_scale δ β i (t : P.Term i) :
    (P.scale g d hd).score (g*h) T ((g*d) • δ) ((g*d) • β) i t =
      g*d * P.score h T δ β i t := by
  simp only [score, coeffScore, floorScore, height_scale, base_scale, bandAt_scale,
    Band.lo_scale, ratio_scale, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem level_scale (u : P.Noise) : (P.scale g d hd).level (g*h) T u = g * P.level h T u := by
  rcases u with ⟨i, j, a⟩
  cases j using Fin.lastCases <;> simp [level] <;> split <;> ring

variable [Fintype J] [Fintype D] (live : Bool) (b : ℝ)
theorem rigTap_scale : (P.scale g d hd).rigTap (g*h) T live b = (P.rigTap h T live b).scale g := by
  simp only [rigTap, tap_scale, off_scale, map_add, map_sum, TapList.scale_ask, mul_zero,
    TapList.scale_pull, TapList.scale_raise, level_scale]
  cases live <;> simp [mul_assoc, mul_left_comm] <;> rfl

theorem rig_scale : (P.scale g d hd).rig e (g*h) T live b = (P.rig e h T live b).scale g := by
  apply PowerPrice.Rig.ext
  rfl
  simp_all [rig, PowerPrice.Rig.scale, rigTap_scale, TapList.view_scale]
  exact funext fun _ => height_scale ..
  funext i t x
  rcases t with ⟨j, _|a⟩ <;> rfl
end Scale

open Filter Topology
theorem tends_log_card [Finite X] [Nonempty X] [Finite J] [Finite D] :
    Tendsto (fun b => Real.log (Nat.card <| P.Assign b) / b) atTop <| 𝓝 0 := by
  simp only [Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    <| Nat.cast_ne_zero.mpr Nat.card_pos.ne']
  simp only [Nat.card_fun (α := P.Noise), Nat.cast_pow, Real.log_pow, add_div, mul_div_assoc]
  simpa using (tendsto_const_nhds  |>.div_atTop tendsto_id).add
    <| Seed.tends_log_card.const_mul _

theorem height_pos {h T } (hh : 0 < h) (hT : 0 < T) : 0 < height h T := mul_pos hh <| pow_pos hT 2
theorem floorScore_pos {h T } (hh : 0 < h) (hT : 0 < T) i : 0 < P.floorScore h T i :=
  mul_pos (height_pos hh hT) (P.base i).pos
theorem tendsto_coeffScore {h } (hh : 0 < h) i j :
    Tendsto (fun T => P.coeffScore h T i j) atTop atTop :=
  (tendsto_id.const_mul_atTop hh).const_mul_atTop
    <| div_pos (bandAt ..).pos <| sub_pos.mpr <| ratio_lt _

theorem eventually_floorScore_lt [Finite D] {h } (hh : 0 < h)
    δ β :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i < P.score h T δ β i t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  filter_upwards [(P.tendsto_coeffScore hh i t.1).eventually
    <| eventually_gt_atTop <| (if t.2.isSome then 0 else δ i) - β i t.1] 
  grind [score]
end OAI.NumberTheory.Beal.WindowPrice.Mux
