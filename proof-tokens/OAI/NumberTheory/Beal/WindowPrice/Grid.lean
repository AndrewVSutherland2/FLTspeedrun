-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Reduce
import OAI.NumberTheory.Beal.WindowProtocol.Fee
import OAI.NumberTheory.Beal.Sensor.Read
import OAI.NumberTheory.Beal.WindowPrice.Factors
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus
variable {K : Type} [Field K] {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)
section
variable [NumberField K]
section
variable [Fintype D]
def windows (g d : ℝ)  :=
  ∑ i, Test.win (P.win i) (P.base i)
    (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))

variable [Finite X] [Nonempty X]
/-- Solo protocol realizing a test (with scaled heights and discounts). -/
structure Match (t : Test K A)  where
  win : ∀ p, t.All p → ∀ i, p <| P.win i
  fee : ∑ i, (Cmd.win (P.win i) <| P.base i).fee = t.fee
  read {v } {κ} (L : ScaledModel v κ) g d :
    ((t.discount d).scale g).read L =
      ((P.tap ()).scale g).read .. ⊔ (P.windows g d).read L
end
def solo (tap : TapList X) (win : D → Win K A) (base : D → Band) (top : D → ℝ) :
    Mux K A Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win 
  base 
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off _ j := by simp
  top i _ := top i

variable [Finite X] [Nonempty X]
theorem exists_match t (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1), P.Match t := by
  induction t using Test.induct2 with
  | zero =>
    use Empty, inferInstance, solo 0 Empty.elim Empty.elim Empty.elim
    constructor <;> simp [windows, solo]
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h <| by simp [Test.tap, Test.run]
    have : NeZero a.m := .mk hm
    use Empty, inferInstance, solo (TapList.ask (fun x => modO a.m <| a.x x) h) Empty.elim
      Empty.elim Empty.elim
    constructor
    simp
    simp
    intro v κ L g d
    simp [windows, solo, Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post _) _
  | win w B h =>
    use Unit, inferInstance, solo 0 (fun _ => w) (fun _ => B) fun _ => h
    constructor <;> simp [windows, solo]
  | add t t' ih ih' =>
    obtain ⟨D, _, P, hP⟩ := ih fun a d h => by
      apply ht a d
      simp [h]
    obtain ⟨D', _, Q, hQ⟩ := ih' fun a d h => by
      apply ht a d
      simp [h]
    let R := solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      <| Sum.elim (fun i => P.top i 0) fun i => Q.top i 0
    use D ⊕ D', inferInstance, R
    constructor
    intro p hp
    obtain ⟨hp, hq⟩ := (Test.all_add ..).mp hp
    exact Sum.rec (hP.win p hp) <| hQ.win p hq
    rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
    rfl
    intro v κ L g d
    have e : R.windows .. = P.windows .. + Q.windows g d := Fintype.sum_sum_type _
    rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
      show R.tap _ = _ + _ from rfl, map_add, TapList.read_add]
    exact sup_sup_sup_comm ..

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_one : P.scale 1 1 one_pos = P := by
  have tx (t : TapList X) : t.scale 1 = t
  induction t using TapList.induct <;> simp_all
  simp [scale, tx]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_comm g h d hd :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : TapList X) : (t.scale h).scale g = (t.scale g).scale h
  induction t using TapList.induct <;> simp_all [mul_left_comm]
  simp [scale, tx, mul_left_comm]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_empty (he : D → False) g d hd :
    P.scale g d hd = P.scale g 1 one_pos := by
  have : IsEmpty D := .mk he
  simp [scale, funext_iff]

variable [Fintype D] {v : FinPlace K} {κ} (L : ScaledModel v κ)
theorem solo_read δ :
    P.read L δ () =
      (P.tap ()).read .. ⊔
        Finset.univ.sup fun i =>
          (P.win i).read L (P.base i) (P.top i 0) <| δ i + (P.win i).slope v κ := by
  simp [read, slot, band]

theorem solo_cost δ : P.cost L δ = Asymptotic.st (P.read L δ ()).cost := by simp [cost]

namespace Match
variable {P} {t : Test K A} (h : P.Match t)
include h
lemma scaled g : (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost (t.scale g) := by
  have e : t.discount 0 = t
  clear h
  induction t using Test.induct <;> simp_all
  have hm := h.read L g 0
  rw [e] at hm
  simp [solo_cost, ScaledModel.testPrice, hm, solo_read, windows]

lemma cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa  [solo_scale_one] using h.scaled L 1

lemma discount_le [Profiles] {d } (hd : 0 ≤ d) :
    P.cost L (P.discount d) ≤ L.testPrice.cost (t.discount d) := by
  rw [solo_cost]
  suffices le : (P.read ..).cost ≤
        Asymptotic.const L.U _ by
    rwa [← Asymptotic.const_le , Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
  rw [L.const_testPrice]
  apply Read.cost_mono
  rw [← Test.scale_one <| t.discount d, h.read]
  conv_lhs => arg 1; rw [← solo_scale_one P]
  simp only [solo_read, tap_scale, windows, Test.read_sum, Test.read_win, one_mul,
    win_scale, base_scale, Band.scale_one, top_scale]
  refine sup_le_sup le_rfl <| Finset.sup_mono_fun fun i _ => Win.read_mono_top L _ fun r hr => ?_
  rw [add_div, ← add_assoc]
  apply add_le_add _ le_rfl
  rw [discount, neg_mul, neg_div, mul_div_assoc]
  exact sub_le_sub le_rfl <| mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (P.win i).nonneg ((P.base i).mem_pos hr) hr.2.le) hd
end Match
end

open Filter Topology Sensor
open scoped Classical
variable {n : ℕ}
abbrev WindowProtocol (D : Type) n := D → Fin (n+1)
abbrev Fiber n i := WindowProtocol {i' : D // i' ≠ i} n

variable [DecidableEq D]
def line (i : D) : Fin (n+1) × Fiber n i ≃ WindowProtocol D n :=
  (Equiv.piSplitAt i fun _ => Fin _).symm
lemma coord (i : D) f (j : Fin <| n+1) : line i (j, f) i = j := by simp [line]
lemma other i f (j : Fin <| n+1) (k : {k : D // k ≠ i}) :
    line i (j, f) k = f k := by simp [line, k.property]

variable [Fintype D]
def gridOffset (s : WindowProtocol D n)  :=
  (n + 1 : ) + 1 + ∑ i , (((n + 1 : ) : ℝ) - (s i).val)

omit [DecidableEq D] in
lemma lt_gridOffset (s : WindowProtocol D n) : (n + 1 : ) < gridOffset s :=
  lt_add_of_lt_of_nonneg (lt_add_one _) <| Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr <| Nat.cast_le.mpr (s i).isLt.le

lemma gridOffset_line (i : D) f (j : Fin <| n+1) :
    gridOffset (line i (j, f)) = gridOffset (line i (0, f)) - j.val := by
  simp only [gridOffset, Fintype.sum_eq_add_sum_subtype_ne _ i, coord, other, Fin.val_zero,
    Nat.cast_zero]
  ring

variable (g : Factor)
def ratioProd (s : WindowProtocol D n) : Factor :=
  ⟨∏ i, ratio (P.base i) ^ (s i).val, Finset.prod_pos fun _ _ => pow_pos (ratio_pos _) _⟩

/-- Scale of solo on sheet s. -/
def factor (s : WindowProtocol D n)  := g * P.ratioProd s
lemma factor_line i f (j : Fin <| n+1) :
    (P.factor g <| line i (j, f)).val =
      (P.factor g <| line i (0, f)).val * ratio (P.base i) ^ j.val := by
  simp only [factor, Positive.val_mul, ratioProd, Fintype.prod_eq_mul_prod_subtype_ne _ i,
    coord, other, Fin.val_zero, pow_zero, one_mul]
  ring

/-- Dilated solo (also stretches bands inversely). -/
def stretch  := P.scale g.val g.val⁻¹ <| inv_pos.mpr g.property

/-- Multiplex the entire grid. -/
def grid n : Mux K A (WindowProtocol D n) (Σ i : D, Fiber n i) <| n+1 where
  off := gridOffset
  off_pos s := lt_trans (by positivity) <| lt_gridOffset s
  tap s := (P.stretch <| P.factor g s).tap ()
  win F := P.win F.1
  base F := (P.stretch <| P.factor g <| line F.1 (0, F.2)).base F.1
  start F := gridOffset _
  start_gt F := lt_gridOffset _
  page F j := line F.1 (j, F.2)
  page_off F j := gridOffset_line ..
  top F j := (P.stretch <| P.factor g <| line F.1 (j, F.2)).top F.1 0

lemma band_grid F j :
    (P.grid g n).band F j =
      (P.stretch <| P.factor g <| line F.1 (j, F.2)).base F.1 := by
  ext <;> simp [band, bandAt, grid, stretch, factor_line _ _ _ _ j, mul_assoc]

variable [NumberField K] [Finite X]
lemma cost_grid [Nonempty X] {v } {κ} (L : ScaledModel v κ) δ n :
    (P.grid g n).cost L (fun F => δ F.1) =
      ∑ s : WindowProtocol D n, (P.stretch <| P.factor g s).cost L δ := by
  apply Finset.sum_congr rfl
  intro s _
  rw [solo_cost]
  congr 2
  rw [solo_read]
  refine congrArg (_ ⊔ ·) <| le_antisymm (Finset.sup_le fun F _ =>
    Finset.sup_le fun j _ => ?_) <| Finset.sup_le fun i _ => ?_
  split
  next  =>
    subst s
    rw [slot, band_grid]
    exact Finset.le_sup_of_le (Finset.mem_univ F.1) le_rfl
  exact bot_le
  obtain ⟨⟨j,f⟩, rfl⟩ := (line i).surjective s
  refine Finset.le_sup_of_le (Finset.mem_univ ⟨i,f⟩)
    <| Finset.le_sup_of_le (Finset.mem_univ j) ?_
  rw [ite_eq_left <| by rfl, slot, band_grid]
  rfl

/-- Fee per scaled sheet for the grid with n+1 slots, after division
by that sheet's scale factor. -/
def gridFee (n : ℕ)  :=
  ∑ i, P.weight i * (psi (ratio <| P.base i) + (P.win i).rms) /
    ∑ j : Fin <| n+1, ratio (P.base i) ^ j.val

lemma fee_grid n :
    (P.grid g n).fee =
      (∑ s : WindowProtocol D n, (P.factor g s).val) * P.gridFee n := by
  rw [fee, Fintype.sum_sigma, gridFee, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (line i).sum_comp _, Fintype.sum_prod_type_right,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_congr  rfl fun j _ => P.factor_line .., ← Finset.mul_sum, mul_assoc,
    mul_div_cancel₀ _ (Finset.sum_pos (fun _ _ => pow_pos (ratio_pos _) _)
      Finset.univ_nonempty).ne']
  simp [grid, stretch, weight, div_eq_mul_inv]
  ring

omit [DecidableEq D] in
lemma Match.limit_gridFee [Nonempty X] {t } (hm : P.Match t) :
    Tendsto P.gridFee atTop <| 𝓝 t.fee := by
  rw [← hm.fee]
  apply tendsto_finsetSum
  intro i _
  let q := ratio <| P.base i
  exact show (Cmd.win _ <| P.base i).fee =
      P.weight i * (psi q + (P.win i).rms) / (1-q)⁻¹ by
        simp  [Cmd.fee, (by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm _, div_self (P.base i).pos.ne'] : (P.base i).width = (1-q) / (P.base i).lo),
        weight, div_inv_eq_mul, q, ratio]; ring ▸ tendsto_const_nhds.div (by
    simp  [Fin.sum_univ_eq_sum_range _]
    exact (hasSum_geometric_of_lt_one (ratio_pos _).le
      <| ratio_lt _).tendsto_sum_nat.comp <| tendsto_add_atTop_nat 1) <| inv_ne_zero (sub_pos.mpr <|
        ratio_lt _).ne'
end OAI.NumberTheory.Beal.WindowPrice.Mux
