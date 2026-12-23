import OAI.M126
import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
import OAI.NumberTheory.Beal.Width.Laws
import OAI.NumberTheory.Beal.Rate.Tactic
-- From OAI/NumberTheory/Beal/Calibration/TreeDefinitions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreePrice.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreeValidity.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-
The one-letter increment uses Mathlib's quadratic estimate for the exponential.
-/
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField BigOperators Kronecker
section
variable {K } [Field K] [NumberField K]
variable {A A' «J» J' }

/-- A matrix, increments in depth and log-scale, residual length
certificates, and marker rebates. -/
structure Frame K [Field K] [NumberField K] (A «J» : Type) where
  mat : Matrix A A <| 𝓞 K
  h : A → ℝ
  /-- Column log-scales. In the full frame, twice packet widths. -/
  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : «J» → Rebate K A
namespace Frame
variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
  (x : Frame K A «J») (y : Frame K A' J')

/-- Purely algebraic/archimedean certificate. -/
structure Sound  where
  unit : IsUnit x.mat
  diag : R σ a x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : R σ a S b ‖(x.lo σ * x.mat.map (σ ·)) a b‖ ^ 2 * exp M 2 F x.scale b ≤
      exp M 2 G x.len σ a
  total : Q σ S a x.len σ a = S a x.scale a
  rebate : Q j x.reb j |>.Valid x.mat x.h

/-- A slot propagated through the other factor on a tensor step is
witnessed by tensoring with this "passive" rebate, active everywhere. -/
def passive (z : Slot K) : Rebate K A := .«mk» z .univ x.h 1 x.mat x.mat⁻¹

def tensorReb : Rebate K A → Rebate K A' → Rebate K (A × A') := μ l r ⟨l.slot,
    l.active ×ˢ r.active,
    ν a l.f a.1 + r.f a.2,
    l.F ⊗ₖ r.F,
    l.C ⊗ₖ r.C,
    l.D ⊗ₖ r.D⟩

/-- Tensor step, retaining the slot labels from both factors. -/
def tensor : Frame K (A × A') <| «J» ⊕ J' where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (ν j tensorReb F x.reb j <| y.passive V x.reb j slot)
    ν j tensorReb F x.passive V y.reb j slot <| y.reb j
variable {x y}

theorem valid_passive (hx : x.Sound) z : x.passive z |>.Valid x.mat x.h := by
  use one_mul _, Matrix.nonsing_inv_mul _ <| Matrix.isUnit_iff_isUnit_det _ |>.mp hx.unit, fun _ _ _
    _ => Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _
  simp [passive, Matrix.one_apply]

theorem valid_tensorReb {l r } : l.Valid x.mat x.h → r.Valid y.mat y.h → X tensorReb l r Valid
    V x.tensor y mat V x.tensor y h :=
  by
  intro hl hr
  constructor
  simp  [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  simp  [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv]
  all_goals
    rintro ⟨⟩ ha ⟨⟩ hab
    simp  [tensorReb] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  exact add_le_add (hl.tri _ ha₁ _ hab.1) <| hr.tri _ ha₂ _ hab.2

theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : x.tensor y |>.Sound where
  unit := by
    simp  [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact Matrix.isUnit_iff_isUnit_det _ |>.mp hx.unit |>.pow _ |>.mul
      <| Matrix.isUnit_iff_isUnit_det _ |>.mp hy.unit |>.pow _
  diag := by
    simp  [tensor,  hx.diag, hy.diag]
  tri := by
    rintro σ ⟨⟩ ⟨⟩ h
    simp  [tensor, Matrix.kronecker_apply] at h ⊢
    have := hx.tri 
    have := hy.tri 
    grind
  total := by
    intro
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    exact valid_tensorReb F hx.rebate j <| valid_passive hy _
    exact valid_tensorReb G valid_passive hx _ <| hy.rebate j
  norm_sq := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, (by
      ext
      simp :
        (x.mat ⊗ₖ y.mat).map (σ ·) =
        x.mat.map (σ ·) ⊗ₖ y.mat.map (σ ·)), ← Matrix.mul_kronecker_mul,
          Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans F le_of_eq J <| mul_le_mul Res hx.norm_sq Res hy.norm_sq
      (by positivity) V exp_pos _ le
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl μ _ _ Finset.sum_congr rfl μ _ _ mul_mul_mul_comm ..
variable (x y) [Fintype «J»] [Fintype J']

/-- Marker slots on a packet. -/
def slots (a : A) : Multiset <| Slot K := S j if a ∈ V x.reb j active then {x.reb j |>.slot} else 0

theorem slots_tensor a : V x.tensor y slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]

omit [Fintype A] in
theorem card_slots a : V x.slots a card = S j if a ∈ V x.reb j active then 1 else 0 := by
  simp [slots,  apply_ite]

omit [Fintype A] in
theorem card_slots_le a : V x.slots a card ≤ Fintype.card «J» := by
  rw [x.card_slots, Finset.sum_boole]
  exact Finset.card_filter_le ..

omit [Fintype A] in
theorem of_mem_slots {a z } : z ∈ x.slots a → E j z = V x.reb j slot := by
  intro hz
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  use j
  split at h <;> simp_all
variable (top )

def row a   :=
  x.h a * S σ x.len σ a +
  S j if a ∈ V x.reb j active then
    2 * (x.reb j).slot.band.len * C top F V x.reb j f a else 0

/-- Per-row effective length after active slot correction. -/
def slope a   :=
  S σ x.len σ a -
  S j if a ∈ V x.reb j active then 2 * (x.reb j).slot.band.len else 0
def pred := 𝔼 a, x.row top a

theorem row_tensor top a :
    V x.tensor y row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have shift p [Decidable p] b f h :
      (if p then b * C top B f h else 0) =
      (if p then b * C top f else 0) - (if p then b else 0) * h
  split <;> ring
  simp only [add_comm <| x.h a.1, shift, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem pred_tensor [Nonempty A] top :
    Fintype.card A' * (V x.tensor y pred top - x.pred top) =
      S i y.row top i
      + (𝔼 a, x.slope a) * S i y.h i
      + (𝔼 a, x.h a) * S i y.slope i := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp
  simp only [row_tensor, Finset.sum_add_distrib,  ← Finset.mul_sum, Finset.expect_add_distrib]
  simp  [ Finset.mul_expect,  Finset.expect_mul]
  ring

omit [Fintype A] in
theorem active_const a (c : ℝ) :
    (S j if a ∈ V x.reb j active then c else 0) = c * V x.slots a card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp

theorem mean_slope (hx : x.Sound) «B» (hb : Q j (x.reb j).slot.band.len = «B») :
    𝔼 a, x.slope a = Module.finrank ℚ K * 𝔼 a, x.scale a
      - 2 * «B» * 𝔼 a, T V x.slots a card ℝ := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  rw [Finset.expect_sum_comm]
  have hm σ : 𝔼 a, x.len σ a = 𝔼 a, x.scale a
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp  [hm,  Embeddings.card]

/-- Delete all marker slots. -/
def erase  := { x with reb := Empty.elim }

omit [Fintype «J»] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := (Empty.elim ·)

theorem pred_erase top «B» H : Z «B» → (Q j (x.reb j).slot.band.len = «B») → (R j a V x.reb j f a
    ≤ H) → x.erase.pred top ≤ x.pred top -
      2 * «B» * C top H * 𝔼 a, T V x.slots a card ℝ := by
  intro hB hb hh
  rw [pred, le_sub_iff_add_le, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro 
  simp  [← x.active_const, row, Fintype.sum_empty]
  refine add_le_add le_rfl <| Finset.sum_le_sum μ j _ J
  grind [mul_le_mul_of_nonneg_left]

/-- Scalar frame, to start the process. -/
def root (H «w» : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := «w»
  len _ _ := «w»
  lo _ := 1
  rank _ := 0
  reb := Empty.elim

theorem sound_root H «w» : root (K := K) H «w» |>.Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl <| Subsingleton.elim ..
  total _ := rfl
  norm_sq  := by simp [root]
  rebate := (Empty.elim ·)

theorem pred_root top H «w» : (root (K := K) H «w»).pred top = H * M G Module.finrank ℚ K «w» := by
  simp [pred, row, root, Embeddings.card]
end Frame

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/
open Spectral Filter
variable {m}

/-- Width increment: X packets expand twice, Z packets once. -/
def inc : Letter m → ℕ := Sum.elim (k 2) k 1

/-- Corresponding increment of output scale. -/
def shift (D : ℕ) (i : Letter m)  := 2 * (inc i * log D)

theorem shift_eq D (i : Letter m) : shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp  [shift, inc, Act.logScale] <;> ring

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure Move (s : Input K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol <| -2 * log D
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → R i j act.mat⁻¹ F .inl i j ≠ 0 → t ≤ act.h j
namespace Move
variable {s : Input K} {D}
  (a : Move s D) (b)

def active (τ : Gal(K/ℚ)) : Finset <| Letter s.m :=
  if a.mark then {.inl <| .inl <| s.slot τ} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def frame : Frame K F Letter s.m Gal(K/ℚ) := .«mk» a.act.mat a.act.h F shift D (μ σ i 4 * log D +
  a.vol.len σ i) a.vol.lo a.vol.rank ν τ ⟨.«mk» τ b,
      a.active τ,
      k a.t,
      a.act.mat⁻¹,
      1,
      1⟩

theorem sound : a.frame b |>.Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by simp [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro
    simp  [frame]
    constructor
    exact Matrix.nonsing_inv_mul _ <| Matrix.isUnit_iff_isUnit_det _ |>.mp a.unit
    exact one_mul _
    simp [Matrix.one_apply]
    simp [Matrix.one_apply]
    intro i hi
    by_cases h : a.mark <;> simp [active, h] at hi
    subst i
    apply a.cover h
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans F le_of_eq J <| mul_le_mul_of_nonneg_left Res a.vol.norm_sq V exp_pos _ le
    grind [Finset.mul_sum]

theorem slots i :
    V a.frame b slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  simp  [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
  rw [← Finset.sum_filter]
  apply Eq.trans _ <| Multiset.sum_map_singleton _
  simp
  rfl
  simp [Frame.slots, frame, active, h]
section
variable [IsGalois ℚ K]

theorem count :
    S i (a.frame b |>.slots i).card =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [frame, active, h, Nat.card_eq_fintype_card.symm.trans <|
    IsGalois.card_aut_eq_finrank ..]

theorem sum_row top :
    S i V a.frame b row top i =
      Module.finrank ℚ K * M 4 F log D * S i a.act.h i + a.vol.pred
        + if a.mark then 2 * b.len * C top a.t * Module.finrank ℚ K else 0 := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr
  rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro 
  simp  [frame, Finset.sum_add_distrib,
    Embeddings.card]
  ring
  change (S i S j if i ∈ (a.frame b |>.reb j).active then 2 * b.len * C top a.t else 0) = _
  simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
  simp

theorem sum_slope :
    S i V a.frame b slope i =
      Module.finrank ℚ K * ∑ i : Letter s.m, shift D i
        - if a.mark then 2 * b.len * Module.finrank ℚ K else 0 := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ F a.sound b b.len k rfl,
    mul_sub, mul_left_comm .., mul_left_comm _ <| 2 * b.len]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame]
end

/-- Size invariant for appending a move. -/
structure Small (g : Rate)  where
  h i : |a.act.h i| ≤ g.r 1
  len σ i : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : tail g atTop a.Small g := by
  filter_upwards [eventually_all.mpr (Rate.big_r |a.act.h ·|),
    eventually_all.mpr ν σ eventually_all.mpr (Rate.big_r |4 * log D
        + a.vol.len σ ·|), Rate.big_r _] with g h l r
  use h

/-- Idle move. -/
def idle (s : Input K) D : Move s D := by
  use .idle, Act.idleVol _, false, 0, Act.idle_unit
  simp

/-- Negative (opposite) move. -/
def neg {U t «T» } (v : Act.neg s U t «T» |>.Vol <| -2 * log D) : Move s D := by
  use .neg s U t «T», v, false, 0, Act.neg_unit ..
  simp

/-- Pure move, including markers. -/
def pure {U t } (htu : t ≤ U) (v : Act.pure s U t |>.Vol <| -2 * log D) : Move s D where
  act := .pure ..
  vol := v
  mark := true
  t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    assumption
    rfl
    exfalso; apply h
    simpa [Matrix.mul_apply, Act.pure, Act.xOnly, Matrix.one_apply] using congrArg (ν «M» «M»
      F Sum.inl i <| Sum.inr j)
      <| Matrix.nonsing_inv_mul _ <| Matrix.isUnit_iff_isUnit_det _ |>.mp <| Act.pure_unit s U t

/-- Mixed move. Uses the coarse rebate floor 0. -/
def mix {U t v } : Z t - V s.flag v «w» / 2 → t + V s.flag v «w» / 2 ≤ U →
    (Act.mix s U t v |>.Vol <| -2 * log D) → Move s D :=
  names ht htu «V» .«mk» _ «V» true 0 Res Act.mix_unit fun _ _
      j _ => Act.mix_h_mem s v ht htu j |>.1
end Move
open WindowPrice

/-- Bounds for data fixed while choosing `g`. -/
structure Bounds (s : Input K) (D : ℕ) (g : Rate)  where
  letters : Fintype.card F Letter s.m ≤ g.r 1
  degree : Module.finrank ℚ K ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1

/-- Inputs to the selection procedure. -/
structure Run (s : Input K) («C» : TestPrice K) D g ε where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

/-- One node. -/
structure Node K [Field K] [NumberField K] A «J» where
  f : Frame K A «J»
  ix : A → ℕ

variable {s : Input K} {«C» D g ε}
  {A «J» : Type}
def Node.erase (x : Node K A «J») : Node K A Empty := .«mk» x.f.erase x.ix
section
variable (g : Rate)

/-- Band multiplier at a level. -/
def freq (l : ℕ)  := exp <| C F g.r 10000 l * g.r 50000
def band (s : Input K) g l   := s.band.scale G freq g l <| exp_pos _
def mgf [Fintype A] (h : A → ℝ)  := 𝔼 i, exp M F g.r (-5200) (𝔼 j, h j - h i)
end
namespace Run
variable (r : Run s «C» D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root F g.r 11000 <| 2 * V r.fam.leaf F g.n 500000 width

variable (l) [Fintype A] [DecidableEq A] [Fintype «J»]
  (x : Node K A «J»)

/-- Test priced at a node. Levels don't enter directly here.
Slots and widths have already been chosen. -/
def data: SweepData K r.fam.q A «J»:= .«mk» F r.fam.packet x.ix x.f.mat x.f.h F g.r 200000 x.f.slots
  x.f.reb x.f.len x.f.lo x.f.rank <| 𝔼 a, x.f.h a - g.r 6000
def denom (A : Type) [Fintype A]  := r.fam.angle.ω * r.fam.q * Fintype.card A
def price  := C.cost V r.data x test / r.denom A
def gap  := r.price x - x.f.pred F g.r 200000

/-- Invariant. `tags` witnesses each label is for a particular band
and conjugation, with no such pair used twice. -/
structure Valid  where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix a : x.ix a ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l
  scale a : x.f.scale a = 2 * V r.fam.leaf F x.ix a width
  tags : ∃ tag : «J» → ℕ, (Q j tag j < l ∧ (x.f.reb j).slot.band = band s g F tag j) ∧
    Function.Injective ν j (tag j, x.f.reb j |>.slot.σ)
  len σ a : |x.f.len σ a - 2 * V r.fam.leaf F g.n 500000 width| ≤ l * g.r 1
  h a : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate j a : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp M l F g.r (-10100)

/-- Snapshot for pricing moves. Packet width indices increment by
1 or 2. -/
def snap : State s r.fam.q A := ⟨r.fam.packet ν i x.ix i.1 + inc i.2,
    x.f.mat,
    x.f.h,
    x.f.slots,
    freq g l,
    exp_pos _,
    g.r 200000⟩

/-- Child for one move (accepts non-bounded moves too, which needn't
give valid children). -/
def child (a : Move s D) : Node K (A × Letter s.m) <| «J» ⊕ Gal(K/ℚ) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor <| a.frame X r.snap l x band

/-- Baseline price to use on snapshot: parent price with a simple
width adjustment, using the deepened packet family. -/
def refPrice  :=
  Fintype.card F Letter s.m * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * ∑ i : Letter s.m, shift D i

def heights  :=
  {y | ∃ (A «J» : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype «J»)
      (x : Node K A «J»), r.Valid l x ∧ y = r.gap x}

structure Chosen  extends r.Valid l x where
  room : l < g.n 10000
  next y : y ∈ r.heights u l → y ≤ r.gap x + g.r (-2000)
end Run

/-! Selection target, without parent-node data. -/

variable [Fintype A] {q} («S» : State s q A)
variable (a : Move s D)

def Move.test :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

/-- Additional predicted price for one move. -/
def Move.charge :=
  S.b * S i a.act.h i + a.vol.pred +
  if a.mark then 2 * Module.finrank ℚ K * s.band.len * (S.top - 𝔼 x, S.d x - a.t)
  else 0

/-- Snapshot and price certificate. -/
structure Sharp «C» (D : ℕ) g ε base  extends S.Regular g ε where
  dvd_pow : E n T D F 𝓞 K ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet «C» .idle (D^2) F g.r 500000
  upper (a : Move s D) : a.Small g → S.cost «C» F a.test «S» ≤ base + a.charge «S» + g.r (-1500)
  bare (a : Move s D) : a.Small g → a.mark = true → S.cost «C» F S.taps a.act ≤ base
      + a.charge «S» - S.budget + g.r 30000
end
open Module WindowPrice
section

 
variable {K } [Field K] [NumberField K]
  {s } {«C» : TestPrice K} {D g ε A «J» } {l : ℕ}
namespace Run
variable (r : Run s «C» D g ε)
lemma q_pos : OVal r.fam.q := lt_of_lt_of_le F g.n_pos _ r.good.q_lo

lemma denom_pos A [Fintype A] [Nonempty A] : OVal r.denom A :=
  by
  apply mul_pos <| mul_pos r.fam.angle.omega_pos <| Nat.cast_pos.mpr r.q_pos
  positivity

lemma width_add n «k» : V r.fam.leaf B n «k» width = V r.fam.leaf n width + «k» * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring
variable [Fintype A] [DecidableEq A] [Fintype «J»]
/-! ### Across one width step -/
section
variable (x : Node K A «J»)
variable («w» )

def basic :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h) / r.denom A

def net :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (k g.r 500000) (D^2)) / r.denom A -
    𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ))

lemma div_transfer {a b c d : ℝ} : OVal d → a + d * c ≤ b → a / d + c ≤ b / d := by
  intro hd h
  simpa  [add_div, mul_div_cancel_left₀ _ hd.ne'] using div_le_div_of_nonneg_right h hd.le
variable [Nonempty A]

lemma div_transfer' {a b c d : ℝ} : OVal d → a ≤ b + d * c → a / d - c ≤ b / d := by
  intro hd h
  simpa  [add_div, mul_div_cancel_left₀ _ hd.ne'] using div_le_div_of_nonneg_right h hd.le

lemma idle_lower l : x.f.Sound → (Q i x.f.h i ≤ g.r 500000) → r.refPrice x - Fintype.card
    F Letter s.m * M 2 F g.r (-10000) ≤
      X r.snap l x resNet «C» .idle (D^2) F g.r 500000 := by
  let localVal := -10000
  have auxLemma hx hh  (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r localVal) ≤
      r.net x (x.ix · + inc i)
  have auxLemma «w» (hx : x.f.Sound) hh  :
    r.basic x «w» + (𝔼 i, x.f.h i) * finrank ℚ K * M 2 F log D - g.r localVal ≤
      r.net x _
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const]
  apply Eq.trans_le _ <| div_transfer F r.denom_pos A
    <| r.good.step «w» _ hx.unit x.f.slots _ (g.r_strictMono.monotone <| by decide) _ hh
  rw [basic, Nat.cast_pow, log_pow]
  ring
  change r.basic .. + _ ≤ _
  have h₁ := auxLemma x.ix hx hh
  cases i with
  | inl  =>
    apply le_trans _ <| auxLemma _ hx hh
    simp  [shift, inc]
    linear_combination h₁.trans <| (by
      have hD  := Nat.zero_lt_one.trans r.one |>.ne'
      apply div_transfer' <| r.denom_pos A
      rw [denom, mul_assoc .., Fintype.card_mul_expect]
      apply r.width.reserve <;> simp_all : r.net .. ≤ r.basic x
 ..)
  | inr  =>
    apply le_trans _ h₁
    simp  [shift, inc]
    linear_combination g.r_pos _
  intro hx hh
  have h := Finset.sum_le_sum (s := Finset.univ) μ i _ auxLemma hx hh i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans <| le_of_eq J
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost, Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm, ← Finset.sum_sub_distrib]
  rfl
end

/-! ### Prediction along an edge -/

variable {r} {x : Node K A «J»}
section
variable (hx : r.Valid l x)
include hx

omit [Fintype «J»] in
lemma Valid.band_of_label j :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain  := hx.tags
  tauto

omit [Fintype «J»] in
lemma Valid.band_len j : (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  exact h ▸ Band.len_scale ..
end

variable [Nonempty A]
  (a : Move s D)

theorem pred_bridge [IsGalois ℚ K] : r.Valid l x → Fintype.card F Letter s.m *
      B w (r.child l x a).f.pred g.r 200000 F r.gap x =
    r.refPrice x + a.charge G r.snap l x := by
  intro hx
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * (V x.f.tensor _ pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, (by
    rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
    simp  [snap,  inc, r.width_add,
      Finset.expect_add_distrib,  hx.scale, ← Finset.mul_expect]
    ring: 𝔼 i,x.f.slope i = X r.snap l x b - finrank ..
        * M 4 F log D),a.sum_row,a.sum_slope,refPrice,Move.charge,State.band,
    Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring
variable (r l x)

omit [Nonempty A] [DecidableEq A] in
lemma price_scale_aux z :
    z / r.denom A = Fintype.card F Letter s.m * cap z F r.denom (A × Letter s.m) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ T w Fintype.card Letter s.m ℝ, mul_div_cancel₀ _ <| by positivity]

omit [Nonempty A] in
lemma price_child :
    (r.snap ..).cost «C» F a.test G r.snap l x =
      Fintype.card F Letter s.m * r.price W r.child l x a := by
  let «S» := r.snap l x
  rw [price, (by
    rw [SweepData.test, Move.test, (by
    funext i
    change V x.f.tensor _ slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    rfl
    abel : V r.data _ slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots)]
    split
    rw [Packet.markers_add]; rfl
    rfl : V r.data W r.child l x a test = a.test «S»)]
  exact r.price_scale_aux _

omit [Nonempty A] in
lemma price_child_erase :
    (r.snap ..).cost «C» (r.snap l x |>.taps a.act) =
      Fintype.card F Letter s.m * r.price (r.child l x a).erase := by
  rw [price, SweepData.test, (by
    rfl : V r.data _ slots = 0), Packet.markers_zero, zero_add]
  exact r.price_scale_aux _
variable {r l x} [IsGalois ℚ K]

theorem bare_exact : r.Chosen l x → a.mark = true → G r.Valid u l W r.child l x a → r.Valid
    u l (r.child l x a).erase → (R j i (r.child l x a |>.f.reb j).f i ≤ g.r 12000) →
    (r.snap ..).cost «C» (r.snap l x |>.taps a.act) ≤
      r.refPrice x + a.charge G r.snap l x - X r.snap l x budget +
        (Fintype.card F Letter s.m * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           B M w Fintype.card Letter s.m X r.snap l x h G finrank ℚ K) := by
  intro hx hm hy hy' hreb
  let y := r.child l x a
  have h  :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← (by
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
    simp only [Fintype.card_mul_expect]
    simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
      ← Nat.cast_sum, a.count, hm,  Finset.expect_add_distrib, Fintype.expect_const,
        Nat.cast_mul,  Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_expect]
    rfl : Fintype.card F Letter s.m *
        𝔼 i, (r.child l x a |>.f.slots i |>.card : ℝ) =
      Fintype.card .. * X r.snap l x h + finrank ..)]
  apply le_trans <| mul_le_mul_of_nonneg_left F h.trans G add_le_add (y.f.pred_erase _ _ _
    s.band.len_pos.le hy.band_len hreb) le_rfl <| by positivity
  apply le_of_eq
  rw [show (r.snap ..).top = g.r _ from rfl]
  ring
end Run
end

 
variable {K} [Field K] [NumberField K]
  {s} {«C» : TestPrice K} {D} {g : Rate} {ε A «J»} {l : ℕ}
section
variable {A'} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

theorem mgf_product f h :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp  [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
      add_sub_add_comm _, mul_add, exp_add, ← Finset.mul_expect,
      Finset.expect_mul]

theorem mgf_point {x y } : |x| ≤ g.r 1 → |y| ≤ g.r 1 → exp M F g.r (-5200) C x y ≤ g.r (-10100)
    + 1 + g.r (-5200) * C x y :=
  by
  intro hx hy
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply (abs_le.mp <| abs_exp_sub_one_sub_id_le  <| by rates).2.trans
  rates

omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} : l ≤ g.r 10000 → mgf g f ≤ exp M l F g.r (-10100) → 𝔼 i, max
    (𝔼 j, f j - g.r 6000 - f i) 0 ≤ g.r (-9000000) :=
  by
  intro hl h
  apply le_of_mul_le_mul_left _ <| g.r_pos <| -5200
  have hpt x y : g.r (-5200) * max C C x F g.r 6000 y 0 ≤
      exp _ * exp ..
  rw [← exp_add, mul_max_of_nonneg _ _ V g.r_pos _ le, mul_zero, sub_right_comm,
    mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
  exact max_le G le_trans F le_add_of_nonneg_right zero_le_one F add_one_le_exp _ V exp_pos _ le
  rw [Finset.mul_expect]
  apply le_trans <| Finset.expect_le_expect μ i _ hpt ..
  rw [← Finset.mul_expect]
  apply le_trans <| mul_le_mul_of_nonneg_left h V exp_pos _ le
  rw [← exp_add]
  apply (g.exp_le_r <| by rates).trans
  rates
end
namespace Run
theorem valid_root (r : Run s «C» D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := .intro le_rfl le_rfl
  scale _ := rfl
  tags := ⟨Empty.elim, (Empty.elim ·), fun {j} => Empty.elim j⟩
  len  := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf]

theorem deviation {x y b } : |x - b| ≤ l * g.r 1 → |y| ≤ g.r 1 → |x + y - b| ≤ ↑ u l * g.r 1 :=
  by grind

lemma ix_step {n } (hn : n ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l) {m } (i : Letter m) :
    n + inc i ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 u l := by
  have : inc i ≤ 2
  cases i <;> simp [inc]
  grind
variable {r : Run s «C» D g ε} {x : Node K A «J»} [Fintype A] [DecidableEq A]

theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, (Empty.elim ·), fun {j} => Empty.elim j⟩
  rebate := (Empty.elim ·) }

theorem Valid.child [Fintype «J»] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a } (ha : a.Small g) :
    r.Valid u l <| r.child l x a where
  level := hl
  sound := Frame.sound_tensor hx.sound <| a.sound _
  ix i := ix_step F hx.ix i.1 i.2
  scale i := by
    change x.f.scale i.1 + shift .. = 2 * (r.fam.leaf <| x.ix i.1 + inc i.2).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation Res hx.len <| ha.len ..
  h i := deviation F hx.h i.1 <| ha.h i.2
  rebate := by
    rintro (j|j) i
    exact deviation Res hx.rebate <| ha.h i.2
    exact deviation F hx.h i.1 ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (by
      apply le_trans <| Finset.expect_le_expect μ i _ mgf_point
          (Finset.abs_expect_le .. |>.trans
        <| Finset.expect_le Finset.univ_nonempty μ i _ ha.h i) <| ha.h i
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
        Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
      exact add_one_le_exp _)
      (Finset.expect_nonneg μ _ _ exp_pos _ |>.le) V exp_pos _ le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    use Sum.elim tag k l
    constructor
    rintro (j|j)
    use (hb j).1.trans <| Nat.lt_succ_self _, hb j |>.2
    use Nat.lt_succ_self _
    rfl
    rintro (j|j) («k»|«k») h
    exact congrArg Sum.inl <| hi h
    exact V (hb j).1.ne G congrArg Prod.fst h elim
    exact V (hb «k»).1.ne G congrArg Prod.fst h.symm elim
    exact congrArg Sum.inr <| congrArg Prod.snd h
