module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Profile.Covers
public import OAI.NumberTheory.Beal.WindowPrice.Test
import OAI.Arithmetic

@[expose] public noncomputable section

/-!
# Successive bands for multiplexing

 A sensor multiplexes successive dilates of a
base band `B`, each shifted by `B.len` in log frequency.
-/

namespace OAI.NumberTheory.Beal.Sensor

section

/-- Ratio below one. -/
def ratio (B : Band) : ℝ := B.lo / B.hi

theorem ratio_pos (B : Band) : 0 < ratio B := div_pos B.pos B.hi_pos
theorem ratio_lt (B : Band) : ratio B < 1 := (div_lt_one B.hi_pos).mpr B.lt

/-- Band in slot number `j`. -/
def bandAt (B : Band) (j : ℕ) : Band :=
  B.scale ((ratio B)^j)⁻¹ (inv_pos.mpr (pow_pos (ratio_pos _) _))

theorem bandAt_lo (B : Band) (j : ℕ) :
    (bandAt B j).lo = B.lo / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]

theorem bandAt_hi (B : Band) (j : ℕ) :
    (bandAt B j).hi = B.hi / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]

@[simp] theorem bandAt_zero (B : Band) : bandAt B 0 = B := by
  ext <;> simp [bandAt]

@[simp] theorem ratio_scale (B : Band) (d : ℝ) (hd : 0 < d) : ratio (B.scale d hd) = ratio B := by
  simp [ratio, mul_div_mul_left _ _ hd.ne']

@[simp] theorem bandAt_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    bandAt (B.scale d hd) j = (bandAt B j).scale d hd := by
  ext <;> simp [bandAt, mul_left_comm]

@[simp] theorem ratio_bandAt (B : Band) (j : ℕ) : ratio (bandAt B j) = ratio B := ratio_scale ..

variable {N : ℕ}

/-- Truncated geometric law (terminal slot gets entire tail). -/
def prob (B : Band) (j : Fin (N+1)) : ℝ :=
  ratio B ^ j.val * (if j = Fin.last N then 1 else 1 - ratio B)

theorem prob_pos (B : Band) (j : Fin (N+1)) : 0 < prob B j := by
  exact mul_pos (pow_pos (ratio_pos B) _)
    (by split; exact zero_lt_one; exact sub_pos.mpr (ratio_lt B))

theorem prob_zero (B : Band) : prob B (0 : Fin (N+2)) = 1 - ratio B := by simp [prob]

theorem prob_succ (B : Band) (j : Fin (N+1)) : prob B j.succ = ratio B * prob B j := by
  simp [prob, pow_succ', ← Fin.succ_last, mul_assoc]

theorem sum_prob (B : Band) (N : ℕ) : ∑ j : Fin (N+1), prob B j = 1 := by
  induction N with
  | zero => simp [prob]
  | succ N ih => simp [Fin.sum_univ_succ, prob_zero, prob_succ, ← Finset.mul_sum, ih]

end

/-!
# Noise envelope

Per sensor and sector piece, the power leg sends up to some frequency
profile `full`. There is noise at certain levels with certain slopes; the
sensor will pick out the lower envelope.

-/

/-- Noise parameters per piece. -/
structure Curve (N : ℕ) where
  H : ℝ
  Q : ℝ
  level : Fin (N+1) → ℝ
  slope : Fin (N+1) → ℝ

namespace Curve

variable {N : ℕ} (c : Curve N)

/-- Full sensor profile. -/
def full (r : ℝ) : ℝ := max 0 (c.H - c.Q / r)

/-- One noise line. -/
def line (j : Fin (N+1)) (r : ℝ) : ℝ := c.level j + c.slope j / r

/-- Lower envelope. -/
def lid (r : ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => c.line j r)

/-- Capped profile. -/
def cap (r : ℝ) : ℝ := min (c.full r) (c.lid r)

/-- Residual profile (part above the cap). -/
def resid (r : ℝ) : ℝ := c.full r - c.cap r

structure Valid : Prop where
  Q : 0 < c.Q
  level (j : Fin (N+1)) : 0 ≤ c.level j
  slope (j : Fin (N+1)) : 0 ≤ c.slope j

end Curve

open Profile MeasureTheory

/-!
# Profiles for peeling the sensor noise

 Besides the full profile and the capped
profile we will want a partition by active noise index (with ties
broken), to calculate the cost of the part above the cap.
-/

/-- How far above floor `a` we need the input, to hear the profile `f`
on an output after scaling of valuation `d`. -/
def listen (a d : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := max 0 (f r - (a + d / r))

section

variable {a d : ℝ} {f : ℝ → ℝ} {r : ℝ}

theorem listen_eq_zero : listen a d f r = 0 ↔ f r ≤ a + d / r := by simp [listen]

theorem radial_listen (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : Radial 0 f) : Radial 0 (listen a d f) :=
  hf.of_le
    (measurable_const.max
      (hf.measurable.sub (measurable_const.add (measurable_const.div measurable_id'))))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr)
      (sub_le_self _ (add_nonneg ha (div_nonneg hd hr.le))))

/-- Keeping either part of a measurable split preserves radial bounds. -/
private theorem radial_split (hf : Radial 0 f) {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {r | p r}) : Radial 0 (fun r => if p r then f r else 0) :=
  hf.of_le (Measurable.ite hp hf.measurable measurable_const)
    (fun _ hr => ite_nonneg (hf.le hr) le_rfl)
      (fun _ hr => by split <;> first | exact le_rfl | exact hf.le hr)

end

namespace Curve

variable {N : ℕ} (c : Curve N)

section

variable (r : ℝ) (j : Fin (N+1))

theorem full_nonneg : 0 ≤ c.full r := le_max_left ..

theorem lid_le_line : c.lid r ≤ c.line j r :=
  Finset.inf'_le (fun k => c.line k r) (Finset.mem_univ j)

theorem cap_le_full : c.cap r ≤ c.full r := min_le_left ..

theorem cap_le_line : c.cap r ≤ c.line j r := (min_le_right _ _).trans (c.lid_le_line r j)

theorem listen_cap : listen (c.level j) (c.slope j) c.cap r = 0 :=
  listen_eq_zero.mpr (c.cap_le_line r j)

theorem measurable_full : Measurable c.full :=
  measurable_const.max (measurable_const.sub (measurable_const.div measurable_id'))

theorem measurable_line : Measurable (c.line j) :=
  measurable_const.add (measurable_const.div measurable_id')

theorem measurable_lid : Measurable c.lid := by
  unfold lid
  simpa [Finset.inf'_univ_eq_ciInf] using Measurable.iInf c.measurable_line

theorem measurable_cap : Measurable c.cap := c.measurable_full.min c.measurable_lid

theorem measurable_resid : Measurable c.resid := c.measurable_full.sub c.measurable_cap

end

theorem le_lid {r y : ℝ} (h : ∀ j, y ≤ c.line j r) : y ≤ c.lid r :=
  Finset.le_inf' _ _ (fun j _ => h j)

private theorem pivot_aux (r : ℝ) : ∃ n : ℕ, c.lid r = c.line (Fin.ofNat (N+1) n) r := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => c.line j r)
  have e : Fin.ofNat (N+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact ⟨j.val, by rw [e]; exact hj⟩

/-- A measurable pivot. -/
@[no_expose] def pivot (r : ℝ) : Fin (N+1) := Fin.ofNat (N+1) (Nat.find (c.pivot_aux r))

theorem lid_eq (r : ℝ) : c.lid r = c.line (c.pivot r) r := Nat.find_spec (c.pivot_aux r)

theorem measurable_pivot : Measurable c.pivot :=
  (measurable_of_countable (Fin.ofNat (N+1))).comp
    (measurable_find c.pivot_aux
      (fun _ => measurableSet_eq_fun c.measurable_lid (c.measurable_line _)))

/-- Profile where the indicated slot pays. -/
def pay (j : Fin (N+1)) (r : ℝ) : ℝ :=
  if c.pivot r = j then c.full r else 0

/-- Complementary profile. -/
def comp (j : Fin (N+1)) (r : ℝ) : ℝ :=
  if c.pivot r = j then 0 else c.full r

theorem pay_le_full (j : Fin (N+1)) (r : ℝ) : c.pay j r ≤ c.full r := by
  unfold pay; split; exact le_rfl; exact c.full_nonneg r

theorem pay_le_comp {j k : Fin (N+1)} (h : j ≠ k) (r : ℝ) : c.pay j r ≤ c.comp k r := by
  by_cases e : c.pivot r = k
  · simp only [pay, comp, e, ite_eq_left, ite_eq_right h.symm, le_refl]
  · rw [comp, ite_eq_right e]
    exact c.pay_le_full j r

theorem max_pay_comp (j : Fin (N+1)) (r : ℝ) : max (c.pay j r) (c.comp j r) = c.full r := by
  unfold pay comp
  split
  · exact max_eq_left (c.full_nonneg r)
  · exact max_eq_right (c.full_nonneg r)

namespace Valid
variable {c} (h : c.Valid) {r : ℝ}
include h

theorem line_nonneg (hr : 0 < r) (j : Fin (N+1)) : 0 ≤ c.line j r :=
  add_nonneg (h.level j) (div_nonneg (h.slope j) hr.le)

theorem radial_full : Radial 0 c.full := Radial.hinge _ _ h.Q

theorem radial_cap : Radial 0 c.cap :=
  h.radial_full.of_le c.measurable_cap
    (fun r hr => le_min (c.full_nonneg r) (c.le_lid (h.line_nonneg hr)))
    (fun r _ => c.cap_le_full r)

theorem radial_resid : Radial 0 c.resid :=
  h.radial_full.of_le c.measurable_resid (fun r _ => sub_nonneg.mpr (c.cap_le_full r))
    (fun _ hr => sub_le_self _ (h.radial_cap.le hr))

/-- Listening to the full profile gives another hinge. -/
theorem listen_full (hr : 0 < r) (j : Fin (N+1)) :
    listen (c.level j) (c.slope j) c.full r =
      max 0 (c.H - c.level j - (c.Q + c.slope j) / r) := by
  have hl : 0 ≤ c.level j + c.slope j / r := h.line_nonneg hr j
  -- The zero branch still contributes at most zero after subtracting the line.
  rw [listen, full, ← max_sub_sub_right, ← max_assoc, max_eq_left (sub_nonpos.mpr hl),
    sub_add_eq_sub_sub, sub_right_comm c.H, ← sub_add_eq_sub_sub, add_div]

theorem radial_pay (j : Fin (N+1)) : Radial 0 (c.pay j) := by
  exact radial_split h.radial_full (measurableSet_eq_fun c.measurable_pivot measurable_const)

theorem radial_comp (j : Fin (N+1)) : Radial 0 (c.comp j) := by
  unfold comp
  simpa only [ite_not] using radial_split h.radial_full
    (p := fun r => ¬ c.pivot r = j)
    (measurableSet_eq_fun c.measurable_pivot measurable_const).compl

/-- Total savings when we withhold, for each noise, the part where that
noise pays. -/
theorem sum_savings (hr : 0 < r) :
    ∑ j, (listen (c.level j) (c.slope j) c.full r -
      listen (c.level j) (c.slope j) (c.comp j) r) = c.resid r := by
  rw [Finset.sum_eq_single_of_mem (c.pivot r) (Finset.mem_univ _)]
  · have hl := h.line_nonneg hr (c.pivot r)
    rw [resid, cap, ← max_sub_sub_left, sub_self, lid_eq]
    have hoff : c.comp (c.pivot r) r = 0 := ite_eq_left rfl
    rw [listen_eq_zero.mpr (show c.comp (c.pivot r) r ≤
      c.level (c.pivot r) + c.slope (c.pivot r) / r from hoff.le.trans hl), sub_zero]
    rfl
  · intro j _ hj
    -- Away from the pivot, removing the paying frequencies changes nothing.
    simp only [listen, comp, ite_eq_right (Ne.symm hj), sub_self]

end Valid

end Curve

/-!
# Signal profiles

-/

/-- Input levels and slope costs for the signal slots. -/
structure Port (N : ℕ) where
  level : Fin N → ℝ
  slope : Fin N → ℝ

namespace Port

variable {N : ℕ} (p : Port N) (c : Curve N)

def line (j : Fin N) (r : ℝ) : ℝ := p.level j + p.slope j / r

open Classical in
/-- Part of the cap profile dedicated to this slot. Either the whole
cap (for upper bounds), or restricted to frequencies where we have to
listen to no other slot (for lower bounds). -/
def channel (lower : Bool) (j : Fin N) (r : ℝ) : ℝ :=
  if lower → ∀ k ≠ j, c.cap r ≤ p.line k r then c.cap r else 0

/-- Depth at the input. -/
def depth (lower : Bool) (j : Fin N) : ℝ → ℝ := listen (p.level j) (p.slope j) (p.channel c lower j)

structure Valid : Prop where
  level (j : Fin N) : 0 ≤ p.level j
  slope (j : Fin N) : 0 ≤ p.slope j

variable (lower : Bool) (j : Fin N) {r : ℝ}

theorem channel_eq_cap (h : ∀ k ≠ j, c.cap r ≤ p.line k r) : p.channel c lower j r = c.cap r :=
  ite_eq_left (fun _ => h)

theorem channel_upper : p.channel c false j = c.cap := by
  ext r; simp [channel]

variable {c}

theorem channel_le (hc : c.Valid) (hr : 0 < r) : p.channel c lower j r ≤ c.cap r := by
  unfold channel; split; exact le_rfl; exact hc.radial_cap.le hr

theorem radial_channel (hc : c.Valid) : Radial 0 (p.channel c lower j) := by
  refine radial_split hc.radial_cap ?_
  simp_rw [Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun k => .iInter fun _ =>
    measurableSet_le c.measurable_cap (measurable_const.add (measurable_const.div measurable_id'))

theorem depth_le (hc : c.Valid) (hr : 0 < r) : p.depth c lower j r ≤ max 0 (c.cap r - p.line j r) :=
  max_le_max_left _ (sub_le_sub_right (p.channel_le lower j hc hr) _)

theorem depth_zero (hc : c.Valid) (hr : 0 < r) (h : c.cap r ≤ p.line j r) :
    p.depth c lower j r = 0 := listen_eq_zero.mpr ((p.channel_le lower j hc hr).trans h)

variable {p}

theorem Valid.radial_depth (hp : p.Valid) (hc : c.Valid) : Radial 0 (p.depth c lower j) :=
  radial_listen (hp.level j) (hp.slope j) (p.radial_channel lower j hc)

theorem Valid.line_nonneg (hp : p.Valid) (hr : 0 < r) : 0 ≤ p.line j r :=
  add_nonneg (hp.level j) (div_nonneg (hp.slope j) hr.le)

theorem Valid.listen_other (hp : p.Valid) {k : Fin N} (hne : k ≠ j) (hr : 0 < r) :
    listen (p.level k) (p.slope k) (p.channel c true j) r = 0 := by
  apply listen_eq_zero.mpr
  unfold channel
  split
  · rename_i h; exact h rfl k hne
  · exact hp.line_nonneg k hr

end Port

end OAI.NumberTheory.Beal.Sensor

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone

/-- A tap at a vertical site, without masks or cost adjustments. -/
structure BareTap (X : Type) where
  Y : Type
  f : X → Y
  h : ℝ

abbrev TapList (X : Type) := Multiset (BareTap X)

namespace TapList
variable {X Y : Type}

def ask (f : X → Y) (h : ℝ) : TapList X := {⟨Y, f, h⟩}

def scale (g : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }

@[simp] theorem scale_ask (g : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).scale g = ask f (g*h) := by simp [ask, scale]

@[elab_as_elim]
theorem induct {P : TapList X → Prop} (t : TapList X) (zero : P 0)
    (ask : ∀ {Y : Type} (f : X → Y) (h : ℝ), P (ask f h))
    (add : ∀ s t, P s → P t → P (s+t)) : P t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons b t ih => exact add _ _ (ask b.f b.h) ih

end TapList

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure Mux (K : Type) [Field K] {X : Type} (A : Env X) (J D : Type) (N : ℕ) where
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  tap : J → TapList X
  win : D → Win K A
  base : D → Band
  start : D → ℝ
  start_gt : ∀ i, (N:ℝ) < start i
  page : D → Fin N → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  top : D → Fin N → ℝ

namespace Mux

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- Band for the given slot. -/
def band (i : D) (j : Fin N) : Band := Sensor.bandAt (P.base i) j.val

/-- Fee factor for a sensor. -/
def weight (i : D) : ℝ := (P.win i).cut.I.mass / (P.base i).lo

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def scale (g d : ℝ) (hd : 0 < d) : Mux K A J D N :=
  { P with tap := fun s => (P.tap s).scale g
           base := fun i => (P.base i).scale d hd
           top := fun i j => g * P.top i j }

variable (g d : ℝ) (hd : 0 < d)

@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale (s : J) : (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale (i : D) : (P.scale g d hd).base i = (P.base i).scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale (i : D) (j : Fin N) : (P.scale g d hd).top i j = g * P.top i j := rfl

end Mux

end OAI.NumberTheory.Beal.WindowPrice
