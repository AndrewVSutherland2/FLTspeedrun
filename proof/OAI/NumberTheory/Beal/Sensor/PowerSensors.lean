module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.ProbeCalculus.Partition
public import OAI.NumberTheory.Beal.Sensor.Multiplexing

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Sending the multiplexed windows

This file defines the power sensors, i.e. the `Rig` including the signal
and noise coefficients, and the weights for the formal variables.

-/

@[expose] public noncomputable section

/-! Bare vertical taps as views. -/

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X Y Z : Type}

def pull (f : Y → X) : TapList X →+ TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }

@[simp] theorem pull_ask (f : Y → X) (g : X → Z) (h : ℝ) :
    (ask g h).pull f = ask (g ∘ f) h := by simp [pull, ask]

def shift (a : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }

@[simp] theorem shift_ask (a : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).shift a = ask f (h+a) := by simp [shift, ask]

/-- Raise all taps by a constant, and include a full tap at that height. -/
def raise (t : TapList X) (a : ℝ) : TapList X := ask id a + t.shift a

theorem scale_shift (t : TapList X) (a g : ℝ) : (t.shift a).scale g = (t.scale g).shift (g*a) := by
  induction t using induct <;> simp_all [mul_add]

theorem scale_raise (t : TapList X) (a g : ℝ) :
    (t.raise a).scale g = (t.scale g).raise (g*a) := by simp [raise, scale_shift]

theorem scale_pull (t : TapList X) (f : Y → X) (g : ℝ) :
    (t.pull f).scale g = (t.scale g).pull f := by
  induction t using induct <;> simp_all

def view (t : TapList X) : View Plane X := (t.map fun b => View.copy (up b.h) b.f).sup

@[simp] theorem view_zero : (0 : TapList X).view = ⊥ := by simp [view]

@[simp] theorem view_add (s t : TapList X) : (s+t).view = s.view ⊔ t.view := by simp [view]

@[simp] theorem view_ask (f : X → Y) (h : ℝ) :
    (ask f h).view = View.copy (up h) f := by simp [view, ask]

theorem view_scale (t : TapList X) (g : ℝ) : (t.scale g).view = t.view.map (g • ·) := by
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
  if h : a < b then {⟨a,b,h⟩} else ∅

def parts (c : Cut) : Finset Sector := insert c.J (cell c.I.lo c.J.lo ∪ cell c.J.hi c.I.hi)

theorem mem_cell {S : Sector} {a b : ℝ} : S ∈ cell a b ↔ S.lo = a ∧ S.hi = b := by
  have := S.lt
  unfold cell
  split <;> simp [Sector.ext_iff]
  exact fun l r => ‹¬ a < b› (l ▸ r ▸ S.lt)

variable (c : Cut)

theorem mem_parts_iff {S : Sector} : S ∈ c.parts ↔
    S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi := by
  simp only [parts, Finset.mem_insert, Finset.mem_union, mem_cell]

theorem mem_parts : c.J ∈ c.parts := (c.mem_parts_iff).mpr (.inl rfl)

theorem partition_parts : c.I.Partition c.parts := by
  obtain ⟨hl, hr⟩ := Sector.le_iff.mp c.le
  have hm := c.J.lt.le
  constructor
  · intro S h
    rcases c.mem_parts_iff.mp h with rfl | ⟨l,r⟩ | ⟨l,r⟩
    · exact c.le
    · exact Sector.le_iff.mpr ⟨l.ge, r.le.trans (hm.trans hr)⟩
    · exact Sector.le_iff.mpr ⟨(hl.trans hm).trans l.ge, r.le⟩
  · intro S h T g ne
    -- The three possible pieces are the core, its left flank and its right flank.
    rcases c.mem_parts_iff.mp h with h | h | h <;>
      rcases c.mem_parts_iff.mp g with g | g | g
    · exact (ne (h.trans g.symm)).elim
    · subst S; exact Or.inr g.2.le
    · subst S; exact Or.inl g.1.ge
    · subst T; exact Or.inl h.2.le
    · exact (ne (Sector.ext_iff.mpr ⟨h.1.trans g.1.symm, h.2.trans g.2.symm⟩)).elim
    · exact Or.inl (h.2.le.trans (hm.trans g.1.ge))
    · subst T; exact Or.inr h.1.ge
    · exact Or.inr (g.2.le.trans (hm.trans h.1.ge))
    · exact (ne (Sector.ext_iff.mpr ⟨h.1.trans g.1.symm, h.2.trans g.2.symm⟩)).elim
  · rintro r ⟨hrl, hrr⟩
    rcases lt_or_ge r c.J.lo with h|h
    · exact ⟨⟨_, _, hrl.trans_lt h⟩, c.mem_parts_iff.mpr (.inr (.inl ⟨rfl,rfl⟩)), hrl, h.le⟩
    rcases lt_or_ge c.J.hi r with g|g
    · exact ⟨⟨_, _, g.trans_le hrr⟩, c.mem_parts_iff.mpr (.inr (.inr ⟨rfl,rfl⟩)), g.le, hrr⟩
    · exact ⟨_, c.mem_parts, h, g⟩

theorem cell_card_le (a b : ℝ) : (cell a b).card ≤ 1 := by
  unfold cell
  split <;> simp

theorem card_parts_le_three : c.parts.card ≤ 3 :=
  (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_union_le ..).trans <| Nat.add_le_add (cell_card_le ..) (cell_card_le ..)

theorem parts_self (h : c.J = c.I) : c.parts = {c.I} := by simp [parts, h, cell]

end OAI.NumberTheory.Beal.Cut

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor NumberField
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- The sector for each sensor. -/
def sector (i : D) : Sector := (P.win i).cut.I

/-- Pieces of the sector. -/
abbrev Piece (i : D) : Type := ↥(P.win i).cut.parts

/-- One signal and one noise per piece (signal shared across pieces), in
each slot (including terminal). -/
abbrev Term (i : D) : Type := Fin (N+1) × Option (P.Piece i)

/-- Noise variables, across all sensors. -/
abbrev Noise : Type := Σ i : D, Fin (N+1) × P.Piece i

/-- Assignments. `b` is the scale for seeds. -/
abbrev Assign (b : ℝ) : Type := (J → X) × (P.Noise → Seed b)

/-- Tap height for the noise symbol. -/
def level (h T : ℝ) (u : P.Noise) : ℝ :=
  let i := u.1
  let j := u.2.1
  let a := u.2.2
  if a.val = (P.win i).cut.J then
    (P.start i - j.val) * (h*T) + Fin.lastCases 0 (P.top i) j
  else ((N:ℝ) - j.val) * (h*T)

/-- Common sensor height. -/
def height (h T : ℝ) : ℝ := h*T^2

/-- Isolate a common factor of this score (valuation times zoom). -/
def floorScore (h T : ℝ) (i : D) : ℝ := height h T * (P.base i).lo

/-- Score increment in a slot before the bounded perturbations. -/
def coeffScore (h T : ℝ) (i : D) (j : Fin (N+1)) : ℝ :=
  (bandAt (P.base i) j.val).lo / (1 - ratio (P.base i)) * (h*T)

/-- Full scores. Shift `δ` controls window tops; `β` controls baseline correction. -/
def score (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) : ℝ :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)

/-- Signal, disabled in a blank comparison. -/
def carrier (live : Bool) (i : D) (j : Fin (N+1)) (x : J → X) : 𝓞 K :=
  if live then Fin.lastCases 0 (fun k => (P.win i).x (x (P.page i k))) j else 0

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)

/-- Coefficient of a term over the algebraic closure. -/
def coefficient (live : Bool) (b : ℝ) (i : D) (t : P.Term i) (x : P.Assign b) : F :=
  match t.2 with
  | none => e (P.carrier live i t.1 x.1)
  | some a => e (P.win i).d * Seed.value F (x.2 ⟨i, t.1, a⟩)

section Rig

variable [Fintype J] [Fintype D]

def rigEnv (b : ℝ) : Env (P.Assign b) :=
  (Env.pi (fun _ => A)).prod (Env.pi (fun u => Env.atom u.2.2.val (Seed b)))

/-- Taps for shifted sheets and noise symbols, plus base at zero. -/
def rigTap (h T : ℝ) (live : Bool) (b : ℝ) : TapList (P.Assign b) :=
  TapList.ask id 0 +
    ((∑ s, ((if live then P.tap s else 0).raise (P.off s * (h*T))).pull (fun x => x.1 s)) +
     (∑ u, TapList.ask (fun x => x.2 u) (P.level h T u)))

/-- Realize as raw sensors; sites scaled by `h`; large parameter `T`; `live`
toggles the sheets' taps and signals; `b` determines seed alphabets. -/
def rig (h T : ℝ) (live : Bool) (b : ℝ) : PowerPrice.Rig F (P.Assign b) P.Term where
  env := P.rigEnv b
  tap := (P.rigTap h T live b).view
  top _ := height h T
  coeff := P.coefficient e live b
  tap_zero := by
    rw [rigTap, TapList.view_add, TapList.view_ask, up_zero]
    exact fun _ _ h => h.1 rfl
  integral := by
    have he (x : 𝓞 K) : IsIntegral ℤ (e (x : K)) := x.prop.map e.toIntAlgHom
    rintro i ⟨j, _|a⟩ x
    · exact he _
    · exact (he _).mul (Seed.value_integral ..)

theorem rig_typed (h T : ℝ) (live : Bool) (b : ℝ) : (P.rig e h T live b).Typed P.sector := by
  rintro i ⟨j, _|a⟩ x y hxy
  · suffices hh : P.carrier live i j x.1 = P.carrier live i j y.1 from
      congrArg (fun z : 𝓞 K => e z) hh
    cases j using Fin.lastCases with
    | last => simp [carrier]
    | cast k => simp [carrier, (P.win i).typed (hxy.1 (P.page i k))]
  · let u : P.Noise := ⟨i, j, a⟩
    have hh : x.2 u = y.2 u := hxy.2 u ((P.win i).cut.partition_parts.le a.property)
    exact congrArg (fun z => e (P.win i).d * Seed.value F z) hh

end Rig

section Scale
variable (g d : ℝ) (hd : 0 < d) (h T : ℝ)

theorem height_scale : height (g*h) T = g * height h T := mul_assoc ..

theorem score_scale (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    (P.scale g d hd).score (g*h) T ((g*d) • δ) ((g*d) • β) i t =
      (g*d) * P.score h T δ β i t := by
  simp only [score, coeffScore, floorScore, height_scale, base_scale, bandAt_scale,
    Band.lo_scale, ratio_scale, Pi.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_ite, mul_zero, mul_add, mul_sub, mul_assoc, mul_left_comm,
    mul_comm]

theorem level_scale (u : P.Noise) : (P.scale g d hd).level (g*h) T u = g * P.level h T u := by
  rcases u with ⟨i, j, a⟩
  cases j using Fin.lastCases <;> simp [level, mul_ite, mul_add, mul_assoc, mul_left_comm]

variable [Fintype J] [Fintype D] (live : Bool) (b : ℝ)

theorem rigTap_scale : (P.scale g d hd).rigTap (g*h) T live b = (P.rigTap h T live b).scale g := by
  simp only [rigTap, tap_scale, off_scale, map_add, map_sum, TapList.scale_ask, mul_zero,
    TapList.scale_pull, TapList.scale_raise, level_scale]
  cases live <;> simp [mul_assoc, mul_left_comm] <;> rfl

theorem rig_scale : (P.scale g d hd).rig e (g*h) T live b = (P.rig e h T live b).scale g := by
  apply PowerPrice.Rig.ext
  · rfl
  · simp_all [rig, PowerPrice.Rig.scale, rigTap_scale, TapList.view_scale]
  · exact funext fun _ => height_scale ..
  · funext i t x
    rcases t with ⟨j, _|a⟩ <;> rfl

end Scale

open Filter Topology

theorem tends_log_card [Finite X] [Nonempty X] [Finite J] [Finite D] :
    Tendsto (fun b => Real.log (Nat.card (P.Assign b)) / b) atTop (𝓝 0) := by
  unfold Assign
  simp only [Nat.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  simp only [Nat.card_fun (α := P.Noise), Nat.cast_pow, Real.log_pow, add_div, mul_div_assoc]
  simpa using (tendsto_const_nhds (x := Real.log (Nat.card (J → X))) |>.div_atTop tendsto_id).add
    (Seed.tends_log_card.const_mul (Nat.card P.Noise : ℝ))

theorem height_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) : 0 < height h T := mul_pos hh (pow_pos hT 2)

theorem floorScore_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (i : D) : 0 < P.floorScore h T i :=
  mul_pos (height_pos hh hT) (P.base i).pos

theorem tendsto_coeffScore {h : ℝ} (hh : 0 < h) (i : D) (j : Fin (N+1)) :
    Tendsto (fun T => P.coeffScore h T i j) atTop atTop :=
  (tendsto_id.const_mul_atTop hh).const_mul_atTop
    (div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _)))

theorem eventually_floorScore_lt [Finite D] {h : ℝ} (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i < P.score h T δ β i t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  filter_upwards [(P.tendsto_coeffScore hh i t.1).eventually
    (eventually_gt_atTop ((if t.2.isSome then 0 else δ i) - β i t.1))] with T hT
  exact lt_add_of_pos_right _ (sub_pos.mpr ((sub_lt_iff_lt_add).mp hT))

end OAI.NumberTheory.Beal.WindowPrice.Mux
