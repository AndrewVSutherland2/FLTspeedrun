module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Calibration.Polar
public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import OAI.NumberTheory.Beal.Width.Laws

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker
variable {K : Type} [Field K] [NumberField K]

section

variable {A A' J J' : Type}

/-- A matrix, increments in depth and log-scale, residual length
certificates, and marker rebates. -/
structure Frame (K : Type) [Field K] [NumberField K] (A J : Type) where
  mat : Matrix A A (𝓞 K)
  h : A → ℝ
  /-- Column log-scales. In the full frame, twice packet widths. -/
  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J → Rebate K A

namespace Frame

variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')

/-- Purely algebraic/archimedean certificate. -/
structure Sound : Prop where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(x.lo σ * x.mat.map (fun w => σ w)) a b‖ ^ 2 * exp (2 * x.scale b) ≤
      exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, (x.reb j).Valid x.mat x.h

/-- A slot propagated through the other factor on a tensor step is
witnessed by tensoring with this "passive" rebate, active everywhere. -/
def passive (z : Slot K) : Rebate K A where
  slot := z
  active := .univ
  f := x.h
  F := 1
  C := x.mat
  D := x.mat⁻¹

def tensorReb (l : Rebate K A) (r : Rebate K A') : Rebate K (A × A') where
  slot := l.slot -- always the common slot
  active := l.active ×ˢ r.active
  f a := l.f a.1 + r.f a.2
  F := l.F ⊗ₖ r.F
  C := l.C ⊗ₖ r.C
  D := l.D ⊗ₖ r.D

/-- Tensor step, retaining the slot labels from both factors. -/
def tensor : Frame K (A × A') (J ⊕ J') where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (fun j => tensorReb (x.reb j) (y.passive (x.reb j).slot))
    (fun j => tensorReb (x.passive (y.reb j).slot) (y.reb j))

variable {x y}

private theorem valid_passive (hx : x.Sound) (z : Slot K) : (x.passive z).Valid x.mat x.h where
  factor := one_mul _
  inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.unit)
  active_C := fun _ _ _ _ => Finset.mem_univ _
  active_D := fun _ _ _ _ => Finset.mem_univ _
  tri := by simp [passive, Matrix.one_apply]

private theorem valid_tensorReb {l : Rebate K A} {r : Rebate K A'}
    (hl : l.Valid x.mat x.h) (hr : r.Valid y.mat y.h) :
    (tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h := by
  constructor
  · simp only [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  · simp only [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv, Matrix.one_kronecker_one]
  all_goals
    rintro ⟨a,a'⟩ ha ⟨b,b'⟩ hab
    simp only [tensorReb, Matrix.kronecker_apply, mul_ne_zero_iff] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  · exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  · exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  · exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)

theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : (x.tensor y).Sound where
  unit := by
    simp only [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, Matrix.kronecker_apply, hx.diag, hy.diag, mul_one]
  tri := by
    rintro σ ⟨a,a'⟩ ⟨b,b'⟩ h
    simp only [tensor, Matrix.kronecker_apply, mul_ne_zero_iff] at h ⊢
    -- Each moving coordinate strictly lowers the rank and never lowers depth.
    rcases hx.tri _ _ _ h.1 with rfl | ⟨hl, dl⟩
    · rcases hy.tri _ _ _ h.2 with rfl | ⟨hr, dr⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨add_lt_add_right hr _, add_le_add le_rfl dr⟩
    · rcases hy.tri _ _ _ h.2 with rfl | ⟨hr, dr⟩
      · exact Or.inr ⟨add_lt_add_left hl _, add_le_add dl le_rfl⟩
      · exact Or.inr ⟨add_lt_add hl hr, add_le_add dl dr⟩
  total := by
    intro σ
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    · exact valid_tensorReb (hx.rebate j) (valid_passive hy _)
    · exact valid_tensorReb (valid_passive hx _) (hy.rebate j)
  norm_sq := by
    rintro σ ⟨a,a'⟩
    have hmap :
        (x.mat ⊗ₖ y.mat).map (fun w => σ w) =
        x.mat.map (fun w => σ w) ⊗ₖ y.mat.map (fun w => σ w) := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      simp
    simp only [tensor, hmap, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hx.norm_sq σ a) (hy.norm_sq σ a')
      (by positivity) (exp_pos _).le)
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable (x y) [Fintype J] [Fintype J']

/-- Marker slots on a packet. -/
def slots (a : A) : Multiset (Slot K) := ∑ j, if a ∈ (x.reb j).active then {(x.reb j).slot} else 0

theorem slots_tensor (a : A × A') : (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]

omit [Fintype A] in
theorem card_slots (a : A) : (x.slots a).card = ∑ j, if a ∈ (x.reb j).active then 1 else 0 := by
  simp [slots, Multiset.card_sum, apply_ite]

omit [Fintype A] in
theorem card_slots_le (a : A) : (x.slots a).card ≤ Fintype.card J := by
  rw [x.card_slots, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_filter_le ..

omit [Fintype A] in
theorem of_mem_slots {a : A} {z : Slot K} (hz : z ∈ x.slots a) : ∃ j, z = (x.reb j).slot := by
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  exact ⟨j, by split at h <;> simp_all⟩

def row (top : ℝ) (a : A) : ℝ :=
  x.h a * (∑ σ, x.len σ a) +
  ∑ j, if a ∈ (x.reb j).active then
    2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0

/-- Per-row effective length after active slot correction. -/
def slope (a : A) : ℝ :=
  (∑ σ, x.len σ a) -
  ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0

def pred (top : ℝ) : ℝ := 𝔼 a, x.row top a

/-- Adding depths and lengths produces two cross terms. For each active
marker, the depth of the other factor reduces the rebate by a linear term.
The two effective slopes account for these corrections. -/
theorem row_tensor (top : ℝ) (a : A × A') :
    (x.tensor y).row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have shift (p : Prop) [Decidable p] (b f h : ℝ) :
      (if p then b * (top - (f + h)) else 0) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * h := by
    split
    · rw [← sub_sub, mul_sub]
    · rw [zero_mul, sub_zero]
  simp only [add_comm (x.h a.1), shift, Finset.sum_sub_distrib, ← Finset.sum_mul]
  grobner

theorem pred_tensor [Nonempty A] (top : ℝ) :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      (∑ i, y.row top i)
      + (𝔼 a, x.slope a) * (∑ i, y.h i)
      + (𝔼 a, x.h a) * (∑ i, y.slope i) := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [row_tensor, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.expect_add_distrib]
  rw [Fintype.expect_const]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  rw [add_assoc, add_sub_cancel_left, add_assoc]

omit [Fintype A] in
theorem active_const (a : A) (c : ℝ) :
    (∑ j, if a ∈ (x.reb j).active then c else 0) = c * (x.slots a).card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp [mul_ite]

theorem mean_slope (hx : x.Sound) (B : ℝ) (hb : ∀ j, (x.reb j).slot.band.len = B) :
    (𝔼 a, x.slope a) = Module.finrank ℚ K * (𝔼 a, x.scale a)
      - 2 * B * (𝔼 a, ((x.slots a).card : ℝ)) := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  apply congrArg (· - _)
  rw [Finset.expect_sum_comm]
  have hm (σ) : (𝔼 a, x.len σ a) = 𝔼 a, x.scale a := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]

/-- Delete all marker slots. -/
def erase : Frame K A Empty := { x with reb := Empty.elim }

omit [Fintype A] [Fintype J] in
@[simp] theorem slots_erase (a : A) : x.erase.slots a = 0 := by simp [slots]

omit [Fintype J] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := fun j => Empty.elim j

theorem pred_erase (top B H : ℝ) (hB : 0 ≤ B) (hb : ∀ j, (x.reb j).slot.band.len = B)
    (hh : ∀ j a, (x.reb j).f a ≤ H) :
    x.erase.pred top ≤ x.pred top -
      2 * B * (top - H) * (𝔼 a, ((x.slots a).card : ℝ)) := by
  rw [pred, le_sub_iff_add_le, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  simp only [← x.active_const, row, Fintype.sum_empty, add_zero, erase]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [hb]
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hh j a) _) (mul_nonneg two_pos.le hB)
  · exact le_rfl

/-- Scalar frame, to start the process. -/
def root (H w : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := w
  len _ _ := w
  lo _ := 1
  rank _ := 0
  reb := Empty.elim

theorem sound_root (H w : ℝ) : (root (K := K) H w).Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl (Subsingleton.elim ..)
  total _ := rfl
  norm_sq σ a := by simp [root]
  rebate := fun j => Empty.elim j

theorem pred_root (top H w : ℝ) : (root (K := K) H w).pred top = H * (Module.finrank ℚ K * w) := by
  simp [pred, row, root, Embeddings.card]

end Frame

end

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/

section

open Spectral Filter

/-- Width increment: X packets expand twice, Z packets once. -/
def inc : Letter → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

/-- Corresponding increment of output scale. -/
def shift (D : ℕ) (i : Letter) : ℝ := 2 * (inc i * log D)

theorem shift_eq (D : ℕ) (i : Letter) : shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> grobner

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure Move (s : Input K) (D : ℕ) where
  act : Act K
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : Gal(K/ℚ)) : Finset Letter :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def frame : Frame K Letter Gal(K/ℚ) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by simp [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark <;> simp [active, h] at hi
      subst i
      apply a.cover h
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_left_comm ..)

theorem slots (i : Letter) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois ℚ K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank ℚ K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    rw [mul_add, mul_comm ((a.act.h) i) _]
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then 2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank ℚ K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

/-- Size invariant for appending a move. -/
structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

/-- Idle move. -/
def idle (s : Input K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := fun h => Bool.noConfusion h

/-- Negative (opposite) move. -/
def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) : Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := fun h => Bool.noConfusion h

/-- Pure move, including markers. -/
def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) : Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

/-- Mixed move. Uses the coarse rebate floor 0. -/
def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end

open Spectral WindowPrice

/-- Bounds for data fixed while choosing `g`. -/
structure Bounds (s : Input K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card Letter : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1

/-- Inputs to the selection procedure. -/
structure Run (s : Input K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

/-- One node. -/
structure Node (K : Type) [Field K] [NumberField K] (A J : Type) where
  f : Frame K A J
  ix : A → ℕ

variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}

variable {A J : Type}

def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩

/-- Band multiplier at a level. -/
def freq (g : Rate) (l : ℕ) : ℝ := exp ((g.r 10000 - l) * g.r 50000)

def band (s : Input K) (g : Rate) (l : ℕ) : Band := s.band.scale (freq g l) (exp_pos _)

def mgf (g : Rate) [Fintype A] (h : A → ℝ) : ℝ := 𝔼 i, exp (g.r (-5200) * ((𝔼 j, h j) - h i))

namespace Run

variable (r : Run s C D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root (g.r 11000) (2 * (r.fam.leaf (g.n 500000)).width)

variable (l : ℕ) [Fintype A] [DecidableEq A] [Fintype J]
variable (x : Node K A J)

/-- Test priced at a node. Levels don't enter directly here.
Slots and widths have already been chosen. -/
def data : SweepData K r.fam.q A J where
  P := r.fam.packet x.ix
  B := x.f.mat
  h := x.f.h
  top := g.r 200000
  slots := x.f.slots
  reb := x.f.reb
  len := x.f.len
  lo := x.f.lo
  rank := x.f.rank
  base := (𝔼 a, x.f.h a) - g.r 6000

def denom (A : Type) [Fintype A] : ℝ := r.fam.angle.ω * r.fam.q * Fintype.card A

def price : ℝ := C.cost (r.data x).test / r.denom A

def gap : ℝ := r.price x - x.f.pred (g.r 200000)

/-- Invariant. `tags` witnesses each label is for a particular band
and conjugation, with no such pair used twice. -/
structure Valid : Prop where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix (a) : x.ix a ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)
  scale (a) : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags : ∃ tag : J → ℕ, (∀ j, tag j < l ∧ (x.f.reb j).slot.band = band s g (tag j)) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))

/-- Snapshot for pricing moves. Packet width indices increment by
1 or 2. -/
def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq g l
  κ_pos := exp_pos _
  top := g.r 200000

/-- Child for one move (accepts non-bounded moves too, which needn't
give valid children). -/
def child (a : Move s D) : Node K (A × Letter) (J ⊕ Gal(K/ℚ)) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor (a.frame (r.snap l x).band)

/-- Baseline price to use on snapshot: parent price with a simple
width adjustment, using the deepened packet family. -/
def refPrice : ℝ :=
  Fintype.card Letter * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * (∑ i : Letter, shift D i)

def heights : Set ℝ :=
  {y | ∃ (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J)
      (x : Node K A J), r.Valid l x ∧ y = r.gap x}

structure Chosen : Prop extends r.Valid l x where
  room : l < g.n 10000
  next (y : ℝ) : y ∈ r.heights (l+1) → y ≤ r.gap x + g.r (-2000)

end Run

/-! Selection target, without parent-node data. -/

variable [Fintype A] {q : ℕ} (S : State s q A)

def Move.test (a : Move s D) : Test K S.P.env :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

/-- Additional predicted price for one move. -/
def Move.charge (a : Move s D) : ℝ :=
  S.b * (∑ i, a.act.h i) + a.vol.pred +
  if a.mark then 2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0

/-- Snapshot and price certificate. -/
structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000

end OAI.NumberTheory.Beal.Calibration.Tree
