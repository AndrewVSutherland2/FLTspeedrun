import OAI.M147
noncomputable section
section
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

open NumberField BigOperators Kronecker
section
variable {«K» } [Field «K»] [NumberField «K»]
variable {A A' «J» J' }

/-- A matrix, increments in depth and log-scale, residual length
certificates, and marker rebates. -/
structure _root_.Calibration.Tree.Frame «K» [Field «K»] [NumberField «K»] (A «J» : Type) where
  mat : Matrix A A <| 𝓞 «K»
  (h scale : A → ℝ)
  len : («K» →+* ℂ) → A → ℝ
  lo : («K» →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : «J» → Calibration.Rebate «K» A
section
variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
  (x : Calibration.Tree.Frame «K» A «J») (y : Calibration.Tree.Frame «K» A' J')

/-- Purely algebraic/archimedean certificate. -/
structure _root_.Calibration.Tree.Frame.Sound  where
  unit : IsUnit x.mat
  diag : Q σ Q a x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : Q σ Q a S b ‖(x.lo σ * x.mat.map (σ ·)) a b‖ ^ 2 * Real.exp M 2 F x.scale b ≤
      Real.exp M 2 G x.len σ a
  total : Q σ S a x.len σ a = S a x.scale a
  rebate : Q j x.reb j |>.Valid x.mat x.h

/-- A slot propagated through the other factor on a tensor step is
witnessed by tensoring with this "passive" rebate, active everywhere. -/
def _root_.Calibration.Tree.Frame.passive : Slot «K» → Calibration.Rebate «K» A := ν z .«mk» z .univ
    x.h 1 x.mat x.mat⁻¹

def _root_.Calibration.Tree.Frame.tensorReb : Calibration.Rebate «K» A → Calibration.Rebate «K» A' →
    Calibration.Rebate «K» (A × A') := μ l r ⟨l.slot,
    l.active ×ˢ r.active,
    ν a l.f a.1 + r.f a.2,
    l.F ⊗ₖ r.F,
    l.C ⊗ₖ r.C,
    l.D ⊗ₖ r.D⟩

/-- Tensor step, retaining the slot labels from both factors. -/
def _root_.Calibration.Tree.Frame.tensor : Calibration.Tree.Frame «K» (A × A') <| «J» ⊕ J' := ⟨x.mat
    ⊗ₖ y.mat, ν a x.h a.1 + y.h a.2, ν a x.scale a.1 + y.scale a.2, μ σ a x.len σ a.1 + y.len σ
    a.2, ν σ x.lo σ ⊗ₖ y.lo σ, ν a x.rank a.1 + y.rank a.2, Sum.elim
    (ν j Calibration.Tree.Frame.tensorReb F x.reb j <| y.passive V x.reb j slot)
    ν j Calibration.Tree.Frame.tensorReb F x.passive V y.reb j slot <| y.reb j⟩
variable {x y}

theorem _root_.Calibration.Tree.Frame.Sound.sound_tensor (hx : x.Sound) (hy :
    y.Sound) : x.tensor y |>.Sound := by
  constructor
  simp  [Calibration.Tree.Frame.tensor]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
  exact Matrix.isUnit_iff_isUnit_det _ hx.unit |>.pow _ |>.mul <| Matrix.isUnit_iff_isUnit_det _
      hy.unit |>.pow _
  simp [Calibration.Tree.Frame.tensor,hx.diag,hy.diag]
  rintro σ ⟨⟩ ⟨⟩ h
  simp [Calibration.Tree.Frame.tensor] at h ⊢
  have := hx.tri
  have := hy.tri
  grind
  intro σ mk a a'
  simp only [Calibration.Tree.Frame.tensor, (by
    ext
    simp :
      (x.mat ⊗ₖ y.mat).map (σ ·) =
      x.mat.map (σ ·) ⊗ₖ y.mat.map (σ ·)), ← Matrix.mul_kronecker_mul,
        Fintype.sum_prod_type,
    Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, Real.exp_add]
  refine le_trans F le_of_eq J <| mul_le_mul Res hx.norm_sq Res hy.norm_sq
    (by positivity) V Real.exp_pos _ le
  rw [Finset.sum_mul_sum]
  grind

  intro
  simp only [Calibration.Tree.Frame.tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
    Finset.sum_const, ← Finset.smul_sum, hx.total]
  have v {l r } : l.Valid x.mat x.h → r.Valid y.mat y.h → X Calibration.Tree.Frame.tensorReb l r
      Valid
      V x.tensor y mat V x.tensor y h := by
    intro hl hr
    constructor
    simp  [Calibration.Tree.Frame.tensor, Calibration.Tree.Frame.tensorReb, ←
        Matrix.mul_kronecker_mul, hl.factor, hr.factor]
    simp  [Calibration.Tree.Frame.tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv]
    all_goals
      rintro ⟨⟩ ha ⟨⟩ hab
      simp [Calibration.Tree.Frame.tensorReb] at hab ⊢
      let mk ha₁ ha₂ := Finset.mem_product.mp ha
    exact ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
    exact ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
    exact add_le_add (hl.tri _ ha₁ _ hab.1) <| hr.tri _ ha₂ _ hab.2
  rintro (j|j) <;> first | refine v F hx.rebate j J | refine v (J) F hy.rebate j
  all_goals
    constructor
    exact one_mul _
    apply Matrix.nonsing_inv_mul
    rw [← Matrix.isUnit_iff_isUnit_det]
    first | exact hx.unit | exact hy.unit
    all_goals simp [Calibration.Tree.Frame.passive, Matrix.one_apply]
variable (x y) [Fintype «J»] [Fintype J']

/-- Marker slots on a packet. -/
def _root_.Calibration.Tree.Frame.slots (a : A) : Multiset <| Slot «K» :=
    S j if a ∈ V x.reb j active
    then {x.reb j |>.slot} else 0

theorem _root_.Calibration.Tree.Frame.slots_tensor a : V x.tensor y slots a = x.slots a.1 + y.slots
    a.2 := by
  simp [Calibration.Tree.Frame.slots, Calibration.Tree.Frame.tensor, Fintype.sum_sum_type,
      Calibration.Tree.Frame.tensorReb, Calibration.Tree.Frame.passive]

def _root_.Calibration.Tree.Frame.card_slots_le a : V x.slots a card ≤ Fintype.card «J» := by
  simp [Calibration.Tree.Frame.slots, apply_ite]
  grind

variable (top )

def _root_.Calibration.Tree.Frame.row a   :=
  x.h a * S σ x.len σ a +
  S j if a ∈ V x.reb j active then
    2 * V x.reb j slot.band.len * C top F V x.reb j f a else 0

/-- Per-row effective length after active slot correction. -/
def _root_.Calibration.Tree.Frame.slope a   :=
  S σ x.len σ a -
  S j if a ∈ V x.reb j active then 2 * V x.reb j slot.band.len else 0
def _root_.Calibration.Tree.Frame.pred := 𝔼 a, x.row top a

theorem _root_.Calibration.Tree.Frame.pred_tensor [Nonempty A] top :
    Fintype.card A' * (V x.tensor y pred top - x.pred top) =
      S i y.row top i
      + (𝔼 a, x.slope a) * S i y.h i
      + (𝔼 a, x.h a) * S i y.slope i := by
  have rt a : V x.tensor y row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2)
  simp [Calibration.Tree.Frame.row, Calibration.Tree.Frame.slope, Calibration.Tree.Frame.tensor,
      Fintype.sum_sum_type, Finset.sum_add_distrib, Calibration.Tree.Frame.tensorReb,
      Calibration.Tree.Frame.passive]
  have shift «p» [Decidable «p»] b f h :
      (if «p» then b * C top B f h else 0) =
      (if «p» then b * C top f else 0) - (if «p» then b else 0) * h
  grind
  simp only [add_comm <| x.h a.1, shift, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring
  unfold Calibration.Tree.Frame.pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp
  simp [rt, Finset.sum_add_distrib,  ← Finset.mul_sum, Finset.expect_add_distrib,
      Finset.mul_expect,  Finset.expect_mul]
  ring

def _root_.Calibration.Tree.Frame.active_const a (c : ℝ) :
    (S j if a ∈ V x.reb j active then c else 0) = c * V x.slots a card := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite, Multiset.card_singleton,
      Multiset.card_zero,
      Nat.cast_sum, Finset.mul_sum]
  simp

theorem _root_.Calibration.Tree.Frame.mean_slope (hx : x.Sound) «B»
    (hb : Q j V x.reb j slot.band.len = «B») :
    𝔼 a, x.slope a = Module.finrank ℚ «K» * 𝔼 a, x.scale a
      - 2 * «B» * 𝔼 a, T V x.slots a card ℝ := by
  simp only [Calibration.Tree.Frame.slope, hb, x.active_const, Finset.expect_sub_distrib, ←
      Finset.mul_expect]
  simp [Finset.expect_sum_comm, Fintype.expect_eq_sum_div_card, hx.total, Embeddings.card]

/-- Delete all marker slots. -/
def _root_.Calibration.Tree.Frame.erase  := { x with reb := Empty.elim }

def _root_.Calibration.Tree.Frame.sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := (Empty.elim ·)

/-- Scalar frame, to start the process. -/
def _root_.Real.frameRoot (H «w» : ℝ) : Calibration.Tree.Frame «K» Unit Empty := ⟨1, k H, k «w», cap
    «w», k 1, k 0, Empty.elim⟩

theorem _root_.Calibration.Tree.Frame.sound_root H «w» :
    Real.frameRoot («K» := «K») H «w» |>.Sound :=
    ⟨isUnit_one, cap Matrix.one_apply_eq _, k by tauto, by
      simp [Real.frameRoot], k rfl, (Empty.elim ·)⟩

end

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/

variable {m}

/-- Width increment: X packets expand twice, Z packets once. -/
def _root_.Nat.calibrationLetter.treeInc : Nat.calibrationLetter m → ℕ := Sum.elim J k 2 k 1

/-- Corresponding increment of output scale. -/
def _root_.Nat.calibrationLetter.treeShift (D : ℕ) (i : Nat.calibrationLetter m)  := 2 * (i.treeInc
    * Real.log D)

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure _root_.Spectral.Input.Move (s : Spectral.Input «K») (D : ℕ) where
  act : s.m.Act «K»
  vol : act.Vol <| -2 * Real.log D
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark → Q i Q j act.mat⁻¹ F .inl i j ≠ 0 → t ≤ act.h j
section
variable {s : Spectral.Input «K»} {D}
  (a : s.Move D) (b)

def _root_.Spectral.Input.Move.active : Gal(«K»/ℚ) → Finset s.m.calibrationLetter :=
    ν τ if a.mark then {.inl w .inl s.slot τ} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def _root_.Spectral.Input.Move.frame : Calibration.Tree.Frame «K» s.m.calibrationLetter <|
    Gal(«K» / ℚ)
    := .«mk» a.act.mat a.act.h F
    Nat.calibrationLetter.treeShift D (μ σ i 4 * Real.log D +
  a.vol.len σ i) a.vol.lo a.vol.rank ν τ ⟨.«mk» τ b,
      a.active τ,
      a.t,
      a.act.mat⁻¹,
      1,
      1⟩

theorem _root_.Spectral.Input.Move.sound : a.frame b |>.Sound  := by
  have sh (i : s.m.calibrationLetter) : i.treeShift D = 4 * Real.log D + Real.logScale (-2 *
      Real.log D) i
  cases i <;> simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc, Real.logScale]
      <;> ring
  refine ⟨a.unit,a.vol.diag,a.vol.tri,J,J,J⟩
  intro σ i
  simp only [Spectral.Input.Move.frame, sh, mul_add, Real.exp_add]
  refine le_trans (J) G mul_le_mul_of_nonneg_left Res a.vol.norm_sq V Real.exp_pos _ le
  grind [Finset.mul_sum]
  simp [Spectral.Input.Move.frame, sh, Finset.sum_add_distrib, a.vol.total]
  intro
  simp  [Spectral.Input.Move.frame]
  constructor
  exact Matrix.nonsing_inv_mul _ G Matrix.isUnit_iff_isUnit_det _ a.unit
  grind
  iterate 2 simp [Matrix.one_apply]
  intro i hi
  by_cases h : a.mark <;> simp [Spectral.Input.Move.active, h] at hi
  subst i
  apply a.cover h

theorem _root_.Spectral.Input.Move.slots i :
    V a.frame b slots i = if a.mark then s.currentSlots b i else 0 := by
  by_cases h : a.mark <;> simp [Calibration.Tree.Frame.slots, Spectral.Input.Move.frame,
      Spectral.Input.Move.active, h, Spectral.Input.currentSlots]
  rw [← Finset.sum_filter]
  apply Eq.trans _ <| Multiset.sum_map_singleton _
  simp
  rfl
section
variable [IsGalois ℚ «K»]

theorem _root_.Spectral.Input.Move.count :
    S i V V a.frame b slots i card =
      if a.mark then Module.finrank ℚ «K» else 0 := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite, Multiset.card_singleton,
      Multiset.card_zero]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [Spectral.Input.Move.frame, Spectral.Input.Move.active, h,
      Nat.card_eq_fintype_card.symm.trans Res
      IsGalois.card_aut_eq_finrank]

theorem _root_.Spectral.Input.Move.sum_slope :
    S i V a.frame b slope i =
      Module.finrank ℚ «K» * ∑ i : s.m.calibrationLetter, i.treeShift D
        - if a.mark then 2 * b.len * Module.finrank ℚ «K» else 0 := by
  rw [← Fintype.card_mul_expect, Calibration.Tree.Frame.mean_slope _ F a.sound b b.len k rfl,
    mul_sub, mul_left_comm .., mul_left_comm _ <| 2 * b.len]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [Spectral.Input.Move.frame]
end

/-- Size invariant for appending a move. -/
structure _root_.Spectral.Input.Move.Small (g : OAI.NumberTheory.Beal.Rate)  where
  h i : |a.act.h i| ≤ g.r 1
  len σ i : |4 * Real.log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem _root_.Spectral.Input.Move.small_eventually : tail g Filter.atTop a.Small g := by
  filter_upwards [Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |a.act.h ·|),
    Filter.eventually_all.mpr ν σ Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |4 *
        Real.log D
        + a.vol.len σ ·|), OAI.NumberTheory.Beal.Rate.big_r _] with g h l r
  use h

/-- Idle move. -/
def _root_.Spectral.Input.moveIdle (s : Spectral.Input «K») D : s.Move D := by
  use .idle, Real.idleVol _, Bool.false, 0, Nat.Act.idle_unit
  simp

/-- Negative (opposite) move. -/
def _root_.Nat.Act.Vol.moveNeg {U t «T» } (v : s.actNeg U t «T»
    K Vol -2 * Real.log D) : s.Move D := by
  refine .«mk» _ v Bool.false 0 Res Spectral.Input.neg_unit J
  simp

/-- Pure move, including markers. -/
def _root_.LE.le.movePure {U t } : t ≤ U → (s.actPure U t K Vol -2 * Real.log D) → s.Move D :=
    μ htu v ⟨Spectral.Input.actPure .., v, Bool.true, t, Spectral.Input.pure_unit .., by
    rintro _ i ((j|j)|j) h
    assumption
    rfl
    exfalso; apply h
    simpa [Matrix.mul_apply, Spectral.Input.actPure, Matrix.xOnly, Matrix.one_apply] using congrArg
        (ν «M»
        «M»
      F Sum.inl i <| Sum.inr j) G Matrix.nonsing_inv_mul _ G Matrix.isUnit_iff_isUnit_det _ G
          s.pure_unit U t⟩

/-- Mixed move. Uses the coarse rebate floor 0. -/
def _root_.Spectral.Input.Move.mix {U t v } : Z t - V s.flag v «w» / 2 → t + V s.flag v «w» / 2 ≤ U
    →
    (s.actMix U t v).Vol (-2 * Real.log D) → s.Move D :=
  names ht htu «V» .«mk» _ «V» Bool.true 0 Res Nat.Act.mix_unit cap ν j k s.mix_h_mem v ht htu j
      |>.1
end

/-- Bounds for data fixed while choosing `g`. -/
structure _root_.Spectral.Input.Bounds (s : Spectral.Input «K») (D : ℕ) (g :
    OAI.NumberTheory.Beal.Rate)  where
  letters : Fintype.card s.m.calibrationLetter ≤ g.r 1
  degree : Module.finrank ℚ «K» ≤ g.r 1
  band_lo : |s.band.lo.log| ≤ g.r 1
  band_hi : |s.band.hi.log| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : Real.log D ≤ g.r 1

/-- Inputs to the selection procedure. -/
structure _root_.Spectral.Input.Run (s : Spectral.Input «K») («C» : WindowPrice.TestPrice «K») D g ε
    where
  fam : Width.Family «K»
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ Real.log D
  bounds : s.Bounds D g
  width : Function.API C.cost
  sweep : g.SweepUpper «K» C.cost

/-- One node. -/
structure _root_.Calibration.Tree.Node «K» [Field «K»] [NumberField «K»] A «J» where
  f : Calibration.Tree.Frame «K» A «J»
  ix : A → ℕ

variable {s : Spectral.Input «K»} {«C» D g ε}
  {A «J» : Type}
def _root_.Calibration.Tree.Node.erase : Calibration.Tree.Node «K» A «J» → Calibration.Tree.Node
    «K» A Empty := ν x .«mk» x.f.erase x.ix
section
variable (g : OAI.NumberTheory.Beal.Rate)

/-- Band multiplier at a level. -/
def _root_.OAI.NumberTheory.Beal.Rate.treeFreq (l : ℕ)  := Real.exp <| C F g.r 10000 l * g.r 50000
def _root_.Spectral.Input.treeBand (s : Spectral.Input «K») g l   := s.band.scale G
    OAI.NumberTheory.Beal.Rate.treeFreq g l <| Real.exp_pos _
def _root_.OAI.NumberTheory.Beal.Rate.mgf [Fintype A] (h : FnR A)  := 𝔼 i, Real.exp M F g.r J M 5200
    (𝔼 j, h j - h i)
end
section
variable (r : s.Run «C» D g ε)

def _root_.Spectral.Input.Run.root : Calibration.Tree.Node «K» Unit Empty := ⟨Real.frameRoot F g.r
    11000 <| 2 * V r.fam.leaf F g.n 500000 width, k g.n 500000⟩

variable (l) [Fintype A] [DecidableEq A] [Fintype «J»]
  (x : Calibration.Tree.Node «K» A «J»)

/-- Test priced at a node. Levels don't enter directly here.
Slots and widths have already been chosen. -/
def _root_.Spectral.Input.Run.data: r.fam.q.SweepData «K» A «J»:= .«mk» F r.fam.packet x.ix x.f.mat
    x.f.h F g.r 200000 x.f.slots
  x.f.reb x.f.len x.f.lo x.f.rank <| 𝔼 a, x.f.h a - g.r 6000
def _root_.Spectral.Input.Run.denom (A : Type) [Fintype A]  := r.fam.angle.ω * r.fam.q *
    Fintype.card A
def _root_.Spectral.Input.Run.price  := C.cost V r.data x test / r.denom A
def _root_.Spectral.Input.Run.gap  := r.price x - x.f.pred F g.r 200000

/-- Invariant. `tags` witnesses each label is for a particular band
and conjugation, with no such pair used twice. -/
structure _root_.Spectral.Input.Run.Valid  where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix a : x.ix a ∈ Set.Icc F g.n 500000 B F g.n 500000 M 2 l
  scale a : x.f.scale a = 2 * V r.fam.leaf F x.ix a width
  tags : ∃ tag : «J» → ℕ, (Q j tag j < l ∧ (x.f.reb j).slot.band = s.treeBand g F tag j) ∧
    Function.Injective ν j (tag j, x.f.reb j |>.slot.σ)
  len σ a : |x.f.len σ a - 2 * V r.fam.leaf F g.n 500000 width| ≤ l * g.r 1
  h a : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate j a : |V x.f.reb j f a - g.r 11000| ≤ l * g.r 1
  moment : g.mgf x.f.h ≤ Real.exp M l F g.r (-10100)

/-- Snapshot for pricing moves. Packet width indices increment by
1 or 2. -/
def _root_.Spectral.Input.Run.snap : s.State r.fam.q A := ⟨r.fam.packet ν i x.ix i.1 + i.2.treeInc,
    x.f.mat,
    x.f.h,
    x.f.slots,
    g.treeFreq l,
    Real.exp_pos _,
    g.r 200000⟩

/-- Child for one move (accepts non-bounded moves too, which needn't
give valid children). -/
def _root_.Spectral.Input.Run.child (a : s.Move D) : Calibration.Tree.Node «K» (A ×
    s.m.calibrationLetter) <| «J» ⊕ Gal(«K» / ℚ) where
  ix i := x.ix i.1 + i.2.treeInc
  f := x.f.tensor <| a.frame X r.snap l x band

/-- Baseline price to use on snapshot: parent price with a simple
width adjustment, using the deepened packet family. -/
def _root_.Spectral.Input.Run.refPrice  :=
  Fintype.card s.m.calibrationLetter * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ «K» * ∑ i : s.m.calibrationLetter, i.treeShift D

def _root_.Spectral.Input.Run.heights  :=
  {y | E A E «J» ∃ (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype «J»)
      (x : Calibration.Tree.Node «K» A «J»), r.Valid l x ∧ y = r.gap x}

structure _root_.Spectral.Input.Run.Chosen  extends r.Valid l x where
  room : l < g.n 10000
  next y : y ∈ r.heights u l → y ≤ r.gap x + g.r (-2000)
end

/-! Selection target, without parent-node data. -/

variable [Fintype A] {q} («S» : s.State q A)
variable (a : s.Move D)

def _root_.Spectral.Input.Move.test :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

/-- Additional predicted price for one move. -/
def _root_.Spectral.Input.Move.charge :=
  S.b * S i a.act.h i + a.vol.pred +
  if a.mark then 2 * Module.finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - a.t)
  else 0

/-- Snapshot and price certificate. -/
structure _root_.WindowPrice.TestPrice.Sharp «C» (D : ℕ) g ε base  extends S.Regular g ε where
  dvd_pow : E n T D F 𝓞 «K» ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet «C» .idle (D^2) F g.r 500000
  upper (a : s.Move D) : a.Small g → S.cost «C» F a.test «S» ≤ base + a.charge «S» + g.r (-1500)
  bare (a : s.Move D) : a.Small g → a.mark → S.cost «C» F S.taps a.act ≤ base
      + a.charge «S» - S.budget + g.r 30000
end

section

variable {«K» } [Field «K»] [NumberField «K»]
  {s } {«C» : WindowPrice.TestPrice «K»} {D g ε A «J» } {l : ℕ}
section
variable (r : Spectral.Input.Run s «C» D g ε)
def _root_.Spectral.Input.Run.q_pos := r.good.q_lo.lt_of_lt_of_le eK g.n_pos

lemma _root_.Spectral.Input.Run.denom_pos A [Fintype A] [Nonempty A] : OVal r.denom A :=
  by
  apply mul_pos w r.fam.angle.omega_pos.mul_pos Nat.cast_pos.mpr r.q_pos
  positivity

lemma _root_.Spectral.Input.Run.width_add n «k» : V r.fam.leaf B n «k» width = V r.fam.leaf n width
    + «k» * Real.log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring
variable [Fintype A] [DecidableEq A] [Fintype «J»]
/-! ### Across one width step -/
section
variable (x : Calibration.Tree.Node «K» A «J»)
variable («w» )

def _root_.Spectral.Input.Run.basic :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h) / r.denom A

def _root_.Spectral.Input.Run.net :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g.r 200000 + P.taps x.f.mat x.f.h +
      P.taps x.f.mat F g.r 500000 J G D 2) / r.denom A -
    𝔼 a, (g.r 500000 - x.f.h a) * (Module.finrank ℚ «K» * Real.log (D^2 : ))

variable [Nonempty A]

end

/-! ### Prediction along an edge -/

variable {r} {x : Calibration.Tree.Node «K» A «J»}
section
variable (hx : r.Valid l x)
include hx

def _root_.Spectral.Input.Run.Valid.band_len j : V x.f.reb j slot.band.len = s.band.len := by
  let receipt _ h _ := hx.tags
  exact J receipt h j ▸ Band.len_scale ..
end

variable [Nonempty A]
  (a : s.Move D)

variable (r l x)

variable {r l x} [IsGalois ℚ «K»]

end
end

variable {«K»} [Field «K»] [NumberField «K»]
  {s} {«C» : WindowPrice.TestPrice «K»} {D} {g : OAI.NumberTheory.Beal.Rate} {ε A «J»} {l : ℕ}
section
variable {A'} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

end

theorem _root_.Spectral.Input.Run.valid_root (r : Spectral.Input.Run s «C» D g ε) : r.Valid 0
    r.root := ⟨Nat.zero_le _, Calibration.Tree.Frame.sound_root .., k .intro le_rfl le_rfl, k rfl,
    mk Empty.elim by tauto, by
      simp [Spectral.Input.Run.root, Real.frameRoot], by
          intro _; simp [Spectral.Input.Run.root, Real.frameRoot], ν j j.elim, by
              simp [OAI.NumberTheory.Beal.Rate.mgf]⟩

variable {r : Spectral.Input.Run s «C» D g ε} {x : Calibration.Tree.Node «K» A «J»} [Fintype A]
    [DecidableEq A]

theorem _root_.Spectral.Input.Run.Valid.erase : r.Valid l x → r.Valid l x.erase := ν hx {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := mk Empty.elim by tauto
  rebate := (Empty.elim ·) }

theorem _root_.Spectral.Input.Run.Valid.child [Fintype «J»] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a } (ha : a.Small g) :
    r.Valid u l <| r.child l x a  := by
  have dv {x y b } : |x - b| ≤ l * g.r 1 → |y| ≤ g.r 1 → |x + y - b| ≤ ↑ u l * g.r 1
  grind
  refine ⟨hl,hx.sound.sound_tensor eK a.sound,ν i by
    have := hx.ix i.1
    have : i.2.treeInc ≤ 2 := by cases i.2 <;> simp [Nat.calibrationLetter.treeInc]
    grind [Spectral.Input.Run.child],J,J,μ σ i dv Res hx.len
      Res ha.len,ν i dv F hx.h i.1 F ha.h i.2,J,J⟩
  intro i
  simp [Spectral.Input.Run.child, Calibration.Tree.Frame.tensor, Spectral.Input.Move.frame,
      hx.scale, r.width_add, mul_add]
  rfl
  ·
    let receipt tag hb hi := hx.tags
    use Sum.elim tag l
    constructor
    rintro (j|j)
    exact mk (by grind) hb j |>.2
    tauto
    rintro (j|j) (i|i) h
    tauto
    all_goals simp at h; first | grind | tauto
  rintro (j|j) i
  exact dv Res hx.rebate <| ha.h i.2
  exact dv F hx.h i.1 ha.rebate
  simp only [Spectral.Input.Run.child, Calibration.Tree.Frame.tensor, Spectral.Input.Move.frame]
  erw [(by
    unfold OAI.NumberTheory.Beal.Rate.mgf
    simp [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
      add_sub_add_comm _, mul_add, Real.exp_add, ← Finset.mul_expect, Finset.expect_mul] : g.mgf _ =
          g.mgf x.f.h * g.mgf a.act.h), Nat.cast_add_one, add_mul, one_mul, Real.exp_add]
  exact hx.moment.mul_le_mul (by
    have pt {x y} : |x| ≤ g.r 1 → |y| ≤ g.r 1 → Real.exp M F g.r J M 5200 C x y ≤ g.r J M 10100 +
        1 +
        g.r J M 5200 * C x y
    intro h h
    rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply (abs_le.mp p Real.abs_exp_sub_one_sub_id_le by rates).2.trans
    rates
    apply le_trans F Finset.expect_le_expect Local i pt (Finset.abs_expect_le .. R
        Finset.univ_nonempty.expect_le Local i ha.h i) F ha.h i
    simp [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib]
    exact Real.add_one_le_exp _) (Finset.expect_nonneg cap Real.exp_pos _ |>.le) V Real.exp_pos _ le
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
end

-- From OAI/NumberTheory/Beal/Calibration/MoveCosts.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreeSelect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
section
section
open Matrix NumberField Module Topology ComplexOrder ComplexConjugate
variable {«K» : Type} [Field «K»] [NumberField «K»] {m }
section
/-!
## Orthogonalization with a given order of rows
-/
section
variable {i j : Type*} [Fintype i] [Fintype j]
variable (A : Matrix i j ℂ)

/-- Row Gram matrix. -/
def _root_.Matrix.gSGram := A * Aᴴ

/-- Log covolume (over ℂ). -/
def _root_.Matrix.gSVol [DecidableEq i] (A : Matrix i j ℂ)  := Real.log ‖ A.gSGram.det‖ / 2

lemma _root_.Matrix.gram_mul {«k» } (L : Matrix «k» i ℂ) (A : Matrix i j ℂ) :
    Matrix.gSGram M L A = L * A.gSGram * Lᴴ := by simp [Matrix.gSGram, Matrix.mul_assoc]

lemma _root_.Eq.vol_zero [DecidableEq i] {A : Matrix i ..} : A.det = 1 → A.gSVol = 0 := by
  intro h
  simp [Matrix.gSVol, Matrix.gSGram, h]

/-- Eliminate below the diagonal, using rows in order of increasing rank. -/
structure _root_.Function.Embedding.Orth (r : i ↪ ℕ) (A : Matrix i j ℂ) where
  pos : A.gSGram.PosDef
  L : Matrix i i ℂ
  diag x : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → Matrix.gSGram M L A x y = 0

lemma _root_.Calibration.GS.orth_exists {r } {A : Matrix i j ℂ} : A.gSGram.PosDef → Nonempty G
    Function.Embedding.Orth r A := by
  intro ha
  let := LinearOrder.lift' r r.injective
  let : LocallyFiniteOrderBot i := ⟨({y | y < ·}), ({y | y ≤ ·}), by simp, by simp⟩
  refine ⟨ha, LDL.lowerInv ha, J, (LDL.isLowerTriangular_lowerInv ha ·), J⟩
  intro x
  let «S» := A.gSGramᵀ
  let := S.toNormedAddCommGroup ha.transpose
  let := S.toInnerProductSpace ha.transpose.posSemidef
  have := InnerProductSpace.gramSchmidt_def'' ℂ G Pi.basisFun ℂ i x x
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero] at this
  simpa [LDL.lowerInv] using this.symm
  intro y hy
  exact mul_eq_zero_of_right _
    <| LDL.isLowerTriangular_lowerInv ha <| by simp_all
  intro x y this
  simp [Matrix.gram_mul, ← LDL.diag_eq_lowerInv_conj, LDL.diag, this]
section
variable {r} {A : Matrix i j ℂ} (O : Function.Embedding.Orth r A)

/-- Log lengths after elimination. -/
def _root_.Function.Embedding.Orth.len x   := Real.log ‖Matrix.gSGram M O.L A x x‖ / 2

lemma _root_.Function.Embedding.Orth.det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular _ cap O.tri]
  simp [O.diag]

lemma _root_.Function.Embedding.Orth.nz x : OVal ‖Matrix.gSGram M O.L A x x‖ := by
  classical
  rw [Matrix.gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same p vecMul_injective_of_isUnit by
     simp
      [isUnit_iff_isUnit_det, O.det]).diag_pos.ne'

lemma _root_.Function.Embedding.Orth.total [DecidableEq i] : S x O.len x = A.gSVol := by
  simp_rw [Function.Embedding.Orth.len]
  rw [← Finset.sum_div, Matrix.gSVol, ← (by simp [Matrix.gram_mul,
      O.det] : V Matrix.gSGram M O.L A det = A.gSGram.det)]
  let := LinearOrder.lift' r r.injective
  rw [det_of_isLowerTriangular eK Matrix.gSGram J P h O.off <| ne_of_lt h, norm_prod,
    Real.log_prod Local x O.nz x]

/-- Sum of lengths over an initial segment. -/
lemma _root_.Function.Embedding.Orth.initial {«k» } [Fintype «k»] [DecidableEq «k»] (f : «k» → i) :
    f.Injective →
    (Q x Q y y ∉ Set.range f → r F f x < r y) → S x O.len F f x = Matrix.gSVol G A.submatrix f id :=
  by
  intro hf h
  have : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id
  ext x z
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine P hf.sum_of_injective _ (J) k rfl
  intro y hy
  rw [O.tri <| h x y hy, MulZeroClass.zero_mul]
  let «W» : Function.Embedding.Orth ⟨_, r.injective.comp hf⟩ <| A.submatrix f id
  use O.pos.submatrix hf, O.L.submatrix f f, k O.diag _, O.tri
  exact ν hxy this ▸ O.off F hf.ne hxy
  simp [← W.total, Function.Embedding.Orth.len, «W», this]
  rfl
end
end
/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section
variable {r } {A : Matrix m.calibrationCoord F Nat.calibrationCoord m ℂ}
variable («w» c)

/-- Log-length increment from replicating a row on Z columns with factor c. -/
def _root_.Real.gSToll  := Real.log (1 + c ^ 2 * Real.exp M 2 «w») / 2
@[simp] lemma _root_.Calibration.GS.toll_zero : Real.gSToll «w» 0 = 0 := by simp [Real.gSToll]
def _root_.Real.gSCorr  := -M c F Real.exp M 2 «w» / (1 + c ^ 2 * Real.exp M 2 «w»)

variable (O : Function.Embedding.Orth r A)
def _root_.Real.liftedL : Matrix m.calibrationLetter m.calibrationLetter ℂ := .fromBlocks O.L 0
    (Real.gSCorr «w» c • A⁻¹) 1
def _root_.Real.lengths : FnR m.calibrationLetter := Sum.elim (O.len · + «w».gSToll c) k «w» -
    «w».gSToll c
section
variable (ha : A.det = 1)
include ha

end
def _root_.Function.Embedding.liftedRank (r : m.calibrationCoord ↪ ℕ) : FnN m.calibrationLetter :=
    Sum.elim r k Finset.univ.sup r + 1

lemma _root_.Real.exists_lift (a : Nat.Act «K» m) «w» c h r
    («M» : («K» →+* ℂ) → Matrix ..) («P» : FnR _)
    (hmat : Q σ a.mat.map (σ ·) =
      fromBlocks F «M» σ (c • «M» σ) 0 1)
    (hdet : Q σ V «M» σ det = 1) (hh : a.h = Sum.elim h k 0) (hc : c ≠ 0 → Q j Z h j)
    (hr : Q i Q j r j < r i → h i ≤ h j) (hpred : ∀ σ (O : Function.Embedding.Orth r <| «M» σ), S i
        h i * O.len i = «P»
        σ)
      :
    ∃ «V» : a.Vol «w», V.pred = S σ «P» σ + Module.finrank ℚ «K» * (S i h i) * «w».gSToll c := by
  let O σ : Function.Embedding.Orth r <| «M» σ :=
    (Calibration.GS.orth_exists <| by
        simpa [Matrix.gSGram] using PosDef.one.mul_mul_conjTranspose_same p
            vecMul_injective_of_isUnit isUnit_iff_isUnit_det _ K mpr V hdet σ symm ▸
        isUnit_one).some
  let : a.Vol «w» := ⟨ν σ «w».lengths c F O σ, ν σ «w».liftedL c F O σ, r.liftedRank, by
      intro σ i; cases i <;> simp [Real.liftedL, O σ |>.diag], by
      intro σ i j hne
      rw [hh]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Real.liftedL, Function.Embedding.liftedRank, Matrix.one_apply] at hne ⊢
      have := (O σ).tri (x := i) (y := j)
      grind
      use Finset.le_sup  <| Finset.mem_univ j, hc J j
      intro hz
      simp [Real.gSCorr, hz] at hne
      assumption, by
      intro σ i
      rw [hmat]
      apply le_of_eq
      have ha := hdet σ
      have : Real.exp M 2 F «w».gSToll c = 1 + c ^ 2 * Real.exp M 2 «w»
      rw [Real.gSToll, mul_div_cancel₀ _ <| by norm_num, Real.exp_log]
      positivity
      simp only [Real.liftedL, fromBlocks_multiply, nonsing_inv_mul _ <| ha.symm ▸ isUnit_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
            add_zero, SemigroupAction.mul_smul]
      rw [Fintype.sum_sum_type]
      cases i
      simp [Real.logScale, Real.lengths, mul_pow, -Fintype.sum_sum_type]
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_add, Real.exp_add, Function.Embedding.Orth.len,
          mul_div_cancel₀ _
          (by norm_num), Real.exp_log eK V O σ nz, this]
      rename_i i
      generalize V O σ L * «M» σ = A
      rw [(by simp [Matrix.gSGram, Matrix.mul_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq] : Matrix.gSGram .. = Complex.ofReal S y ‖ A i y‖ ^ 2),
          Complex.norm_real, Real.norm_of_nonneg <| by positivity]
      ring
      rw [← SemigroupAction.mul_smul, show M c F «w».gSCorr c • (1 : Matrix m.calibrationCoord
          m.calibrationCoord
          ℂ) + 1 = u M c F «w».gSCorr c • 1 by simp [add_smul]]
      simp [Real.logScale, Real.lengths, Matrix.one_apply, -Complex.ofReal_add, apply_ite]
      rw [mul_sub, Real.exp_sub, this, Real.gSCorr]
      field_simp
      ring, by
      intro σ
      simp [Real.logScale, Real.lengths, Finset.sum_add_distrib, V O σ total, V hdet σ vol_zero]⟩
  use this
  rw [Nat.Act.Vol.pred, Fintype.sum_sum_type, hh]
  simp [Finset.mul_sum, -Fintype.sum_sum_type]
  rw [Finset.sum_comm]
  simp only [this, Real.lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ←
      Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,  Finset.mul_sum]

/-- A rank function with the first block up front. -/
def _root_.Calibration.GS.front : m.calibrationCoord ↪ ℕ :=
  X Equiv.sumCongr eK Fintype.equivFin eK Equiv.refl trans finSumFinEquiv |>.toEmbedding.trans
    Fin.valEmbedding
variable (i : m.XCoord)

lemma _root_.Calibration.GS.front_lt j : Calibration.GS.front F .inl i < Calibration.GS.front (m :=
    m) F .inr j :=
  lt_of_lt_of_le X Fintype.equivFin _ i isLt Res Nat.le_add_right

/-- With second block up front. -/
def _root_.Calibration.GS.back : m.calibrationCoord ↪ ℕ :=
  Equiv.sumComm .. |>.trans F X Equiv.sumCongr eK Equiv.refl eK Fintype.equivFin trans
      finSumFinEquiv |>.toEmbedding.trans Fin.valEmbedding

def _root_.RingHom.gSEmb (σ : «K» →+* ℂ)  := σ.comp <| Algebra.algebraMap F 𝓞 «K» «K»

end
/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section
variable (s : Spectral.Input «K») (σ)
def _root_.Spectral.Input.linear : Matrix s.m.XCoord F Fin 2 ℂ := s.L.map <|
    RingHom.gSEmb σ
def _root_.Spectral.Input.localJ  := Real.log ‖ V s.Xi σ det‖ / 2

lemma _root_.Calibration.GS.sum_localJ : S σ s.localJ σ = Module.finrank ℚ «K» * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl

lemma _root_.Spectral.Input.xi_pos : s.Xi σ |>.PosDef :=
  .add_posSemidef .one <| posSemidef_conjTranspose_mul_self _
def _root_.Spectral.Input.xi_ne := s.xi_pos σ |>.det_pos.ne'
def _root_.Spectral.Input.gSC : Matrix s.m.XCoord s.m.calibrationCoord ℂ := fromCols 1 <| -s.linear
    σ
def _root_.Spectral.Input.gSY : Matrix F Fin 2 s.m.calibrationCoord ℂ :=
    fromCols 0 1
def _root_.Spectral.Input.gSH  := (s.Xi σ)⁻¹ * (Spectral.Input.linear s σ)ᴴ

/-- Orthogonal residual of Y after eliminating C. -/
def _root_.Spectral.Input.gSProj  := s.gSY + s.gSH σ * s.gSC σ

lemma _root_.Calibration.GS.det_gram_C : V Matrix.gSGram F s.gSC σ det = V s.Xi σ det := by
  simp [Spectral.Input.gSC, Matrix.gSGram, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows]
  exact det_one_add_mul_comm ..
lemma _root_.Calibration.GS.vol_C : Matrix.gSVol F s.gSC σ = s.localJ σ := by
    rw [Matrix.gSVol, Calibration.GS.det_gram_C]; rfl

lemma _root_.Calibration.GS.rows_cipher : s.calibrationCipher.map σ.gSEmb = fromRows F s.gSC σ
    s.gSY := by
  ext (i | i) (j | j) <;> simp [Spectral.Input.calibrationCipher, Spectral.Input.gSC,
      Spectral.Input.gSY, Spectral.Input.linear,
      Matrix.one_apply]

lemma _root_.Calibration.GS.proj_eq : Spectral.Input.gSProj s σ = fromCols G Spectral.Input.gSH s σ
    (s.Xi σ)⁻¹ := by
  rw [← (by
    rw [Spectral.Input.gSH, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ]
    erw [nonsing_inv_mul _ p isUnit_iff_ne_zero.mpr Spectral.Input.xi_ne s σ] : 1 -
        Spectral.Input.gSH s σ *
        Spectral.Input.linear s σ =
        (s.Xi σ)⁻¹)]
  ext i (j | j) <;> simp [Spectral.Input.gSProj, Spectral.Input.gSY, Spectral.Input.gSC,
      sub_eq_add_neg]

lemma _root_.Calibration.GS.gram_proj : Matrix.gSGram G Spectral.Input.gSProj s σ = (s.Xi σ)⁻¹ := by
  rw [Matrix.gSGram]
  nth_rw 2 [Spectral.Input.gSProj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc ..,
    Matrix.mul_assoc]
  simp [Calibration.GS.proj_eq, Spectral.Input.gSC, Spectral.Input.gSH, Matrix.mul_assoc,
      Spectral.Input.gSY,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
lemma _root_.Calibration.GS.vol_proj : Matrix.gSVol F s.gSProj σ = -s.localJ σ := by
    simp [Matrix.gSVol, Calibration.GS.gram_proj,
    Spectral.Input.localJ, neg_div]

end
/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section
variable (s : Spectral.Input «K»)

lemma _root_.Spectral.Input.head_len σ {A }
    (O: Calibration.GS.front.Orth A) : A.submatrix Sum.inl id = s.gSC σ → S i O.len F .inl i =
        s.localJ σ := by
  intro h
  rw [O.initial Sum.inl Sum.inl_injective, h, Calibration.GS.vol_C]
  rintro i (j | j) hj
  tauto
  exact Calibration.GS.front_lt ..

variable (v σ)
def _root_.Spectral.Input.basisA  := V s.cipherFlag v map F RingHom.gSEmb σ
lemma _root_.Spectral.Input.basisA_det : X s.basisA v σ det = 1 := by erw [←
    RingHom.map_det, Calibration.cipherFlag_det, map_one]

def _root_.Calibration.GS.seg : m.XCoord ⊕ Unit → Nat.calibrationCoord m := Sum.map id k 0

theorem _root_.Calibration.GS.seg_injective : Function.Injective <| @Calibration.GS.seg m :=
  Function.injective_id.sumMap <| Function.injective_of_subsingleton _
def _root_.Spectral.Input.gS_α : Fin 2 → ℂ := ν i s.flag v |>.α i
def _root_.Spectral.Input.flg : Matrix Unit F Fin 2 ℂ := .of k s.gS_α v

variable (U t)

/-- Archimedean cost of the mixed move for sufficiently large width steps. -/
lemma _root_.Spectral.Input.eventually_mix ε : Z t - V s.flag v «w» / 2 → t +
    V s.flag v «w» / 2 ≤ U → OVal ε → ∀ᶠ D :
    ℕ in Filter.atTop, ∃ «V» : s.actMix U t v K Vol -2 * Real.log D,
      V.pred ≤ C U t * Module.finrank ℚ «K» * s.j + Module.finrank ℚ «K» * V s.flag v «w» * s.S v +
          ε
          := by
  intro ht hu he
  filter_upwards [(by
    simpa [Real.gSToll] using ((Real.tendsto_exp_atBot.comp <|
        (V Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop const_mul_atTop_of_neg <| show
        -2 < 0 by
        norm_num).const_mul_atBot <| by norm_num).const_add 1 K log by simp).div_const 2 :
            Filter.Tendsto (fun D : ℕ => Real.gSToll (-2 * Real.log D) 1) Filter.atTop <| 𝓝
                0).const_mul
      (Module.finrank ℚ «K» * (S i s.flagH U t v i)) K eventually ge_mem_nhds  <|
          by simpa ] with D hD
  let «w» := -2 * Real.log D
  refine Exists.imp (μ _ h Eq.trans_le h <| add_le_add le_rfl hD) J
  let := s.flag v
  rw [mul_assoc _, mul_comm _ this.w, mul_assoc _, ← (by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl : S σ this.fee F s.Xi σ = Module.finrank ..
      * s.S v),
    ← Calibration.GS.sum_localJ, Finset.mul_sum, Finset.mul_sum ,
    ← Finset.sum_add_distrib]
  apply «w».exists_lift _ 1 _ Calibration.GS.front _ _ _ F s.basisA_det v rfl _ _ _
  intro σ
  ext (i | i) (j | j) <;> simp [Spectral.Input.actMix, Spectral.Input.basisA, Matrix.one_apply] <;>
      rfl
  exact μ _ i s.mix_h_mem v ht hu F .inl i |>.1
  have := this.w_nonneg
  rintro (i|i) (j|j) hij
  rfl
  exact Calibration.GS.front_lt ..|>.not_gt hij |>.elim
  fin_cases i <;> simp [Spectral.Input.flagH] <;> linarith
  have := Nat.lt_of_add_lt_add_left hij
  fin_cases i <;> fin_cases j <;> simp_all [Spectral.Input.flagH]
  linarith
  intro σ O
  have head : X s.basisA v σ submatrix Sum.inl id = Spectral.Input.gSC s σ
  ext i (j | j) <;> simp [Spectral.Input.basisA, Spectral.Input.cipherFlag, Spectral.Input.gSC,
      Spectral.Input.linear, Matrix.one_apply]
  have det : (Matrix.gSGram <| Spectral.Input.basisA s v σ |>.submatrix Calibration.GS.seg id).det =
      V s.Xi σ det * s.gS_α v ᵥ* (s.Xi σ)⁻¹ ⬝ᵥ s.gS_α v
  rw [(by
    ext (i | _) j
    exact G congrFun head i j
    obtain j | j := j <;>
      simp [Spectral.Input.basisA, Spectral.Input.cipherFlag, Calibration.GS.seg,
          Spectral.Input.gSY, Spectral.Input.flg, Spectral.Input.gS_α] : X s.basisA v σ
          submatrix Calibration.GS.seg id = fromRows G Spectral.Input.gSC s σ (s.flg v * s.gSY))]
  let L : Matrix (Nat.XCoord s.m ⊕ Unit) (Nat.XCoord s.m ⊕ Unit) ℂ := fromBlocks 1 0 M F s.flg v G
        Spectral.Input.gSH s σ 1
  have := congrArg Matrix.det <| Matrix.gram_mul L <| fromRows G Spectral.Input.gSC s σ (s.flg v
      * s.gSY)
  simp [L, fromBlocks_mul_fromRows, Matrix.mul_assoc, ← Matrix.mul_add] at this
  rw [add_comm, ← Spectral.Input.gSProj] at this
  rw [← this, Matrix.gSGram,
          conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, show F s.flg v * Spectral.Input.gSProj s σ * (Spectral.Input.gSC s σ)ᴴ
          = 0 by
        simp [Matrix.mul_assoc, Calibration.GS.proj_eq, Spectral.Input.gSC,
            conjTranspose_fromCols_eq_fromRows_conjTranspose,
            fromCols_mul_fromRows, Spectral.Input.gSH],
      det_fromBlocks_zero₂₁, ← Matrix.gSGram, Calibration.GS.det_gram_C, ← Matrix.gSGram,
          Matrix.gram_mul, Calibration.GS.gram_proj,
          det_unique (n := Unit)]
  simp [Spectral.Input.flg, Spectral.Input.gS_α, Matrix.mul_apply, vecMul, dotProduct]
  have hlen := O.initial Calibration.GS.seg Calibration.GS.seg_injective μ i j by
    intro h
    obtain j | j := j
    tauto
    obtain i | i := i
    exact Calibration.GS.front_lt ..
    fin_cases j
    exact h ⟨.inr (), rfl⟩ |>.elim
    tauto
  rw [Fintype.sum_sum_type, Fintype.sum_unique fun i : Unit => _, Matrix.gSVol, det] at hlen
  have := O.pos.submatrix Calibration.GS.seg_injective |>.det_pos.ne'
  erw [det, mul_ne_zero_iff] at this
  rw [norm_mul, Real.log_mul F norm_ne_zero_iff.mpr this.1 <| norm_ne_zero_iff.mpr this.2] at hlen
  have := s.head_len σ O head
  have := O.total
  rw [Eq.vol_zero Res Spectral.Input.basisA_det, Fintype.sum_sum_type, Fin.sum_univ_two] at this
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Spectral.Input.flagH, ← Finset.mul_sum, -Fintype.sum_sum_type]
  dsimp [Calibration.GS.seg] at hlen
  unfold Spectral.Input.gS_α at hlen
  grind [Spectral.Input.localJ, Spectral.Flag.fee]
end

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/
variable (s : Spectral.Input «K»)
def _root_.Spectral.Input.shearCol : ℕ → Matrix s.m.XCoord F Fin 2 F 𝓞 «K» :=
    ν n fromRows 0 <| T C n 1 F 𝓞 «K» • 1
variable (n «B»)

def _root_.Spectral.Input.backward : Matrix s.m.calibrationCoord
    s.m.calibrationCoord F 𝓞 «K» :=
  fromBlocks 1 F s.shearCol n G fromCols «B» 1 (T n F 𝓞 «K» • 1) * s.calibrationCipher

lemma _root_.Calibration.GS.backward_det : X s.backward n «B» det = 1 := by
  simp [Spectral.Input.backward, Spectral.Input.shearCol, fromCols_mul_fromRows, sub_smul,
      Spectral.Input.cipher_det]

def _root_.Spectral.Input.negativeMove : OVal n → s.Trans := ν hn ⟨n,
    hn,
    «B».fromCols 1,
    s.backward n «B»,
    by rw [isUnit_iff_isUnit_det, Calibration.GS.backward_det]; simp,
    ν i by
        funext
        simp [Spectral.Input.backward, Matrix.mul_apply,  add_comm, Matrix.one_apply]⟩
variable (σ)

/-- Last two rows. -/
def _root_.Spectral.Input.gSSent  := V X s.backward n «B» map F RingHom.gSEmb
    σ submatrix Sum.inr id

lemma _root_.Calibration.GS.sent_pos : V Matrix.gSGram W s.gSSent n «B» σ PosDef := by
  rw [Spectral.Input.gSSent]
  have : IsUnit F X s.backward n «B» map σ.gSEmb
  erw [isUnit_iff_isUnit_det, ← RingHom.map_det, Calibration.GS.backward_det, map_one]
  simp
  simpa using! V PosDef.one.mul_mul_conjTranspose_same F vecMul_injective_of_isUnit this submatrix
      Sum.inr_injective

variable {i j } [Fintype i] [Fintype j] [DecidableEq i] {A : Matrix i j ℂ}

lemma _root_.Calibration.GS.continuousAt_vol : A.gSGram.det ≠ 0 → ContinuousAt Matrix.gSVol A := ν h
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose |>.matrix_det.norm.continuousAt.log
    F norm_ne_zero_iff.mpr h |>.div_const _

end
end
open NumberField BigOperators
section
variable {«K»} [Field «K»] [NumberField «K»]

/-- Marker-attachment inequality. Here the unmarked+reserve test and the marked test
both keep any *old* markers; only today's markers are toggled. -/
def _root_.Spectral.Input.Taper s
    (cost : ∀ {«X» } [Finite «X»] [Nonempty «X»] {e : Cone.Env «X»}, e.Test «K» → ℝ)  :=
  E m m ≠ 0 ∧
  tail g Filter.atTop ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q A } [Fintype A] [Nonempty A] («S» : Spectral.Input.State s q A)
      {ε U t }, ε ≤ 1 → S.Regular g ε → (E n T D F 𝓞 «K» ∣ S.P.stage.δ ^ n) →
      Z t → t ≤ U → U ≤ g.r 12000 →
      let a := s.actPure U t
      let := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a J G D 2 this) / S.denom
        - S.resCost a J G D 2 this
        + 2 * Module.finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - t)
        - g.r J M 10000
      ≤ cost B S.marks F S.taps a / S.denom
end

variable {«K»} [Field «K»] [NumberField «K»] [IsGalois ℚ «K»] [Profiles] [JetAPI «K»]
  (O : WindowPrice.System «K»)
section
variable {s : Spectral.Input «K»} {q A} [Fintype A] [Nonempty A]
    («S» : s.State q A) {v y U t H}

end

set_option maxHeartbeats 400000 in
theorem _root_.Calibration.taper s : Spectral.Input.Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := (by
    let mk y hy := Function.ne_iff.mp s.x_ne_zero
    let mk b hb:= (V Filter.eventually_cofinite.mp w V Place.eventually_iff_fin.mp w
        Not.eventually_one
        Int.cast_ne_zero.mpr F discr_ne_zero «K» and Place.eventually_iff_fin.mp (Not.eventually_one
        (x:= T F s.x y «K») <| by simp_all) image ν v T v.resPrime.val ℝ).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt <| Max.max b _
    let receipt «p» hp hp' := N.exists_infinite_primes
    let := Fact.mk hp'
    let mk v hv := T Classical.ofNonempty G Nat.PPlace «K» «p»
    have h := hN.trans_le <| show T N ℝ ≤ v.resPrime.val by simp_all
    rw [max_lt_iff, max_lt_iff] at h
    have  :=
      of_not_not (h.1.not_ge <| hb ⟨v,·,rfl⟩)
    use v,y,this.1,s.band.pos.div_le_iff₀.mp h.2.1.le,V Real.le_log_iff_exp_le G lt_trans eK
        Real.exp_pos h.2.2 mpr h.2.2.le,this.2 : ∃ v y, Spectral.Input.taperAux ..)
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [s.eventually_old_fee, OAI.NumberTheory.Beal.Rate.small v.place.weight_pos,
    OAI.NumberTheory.Beal.Rate.big_n <| Module.finrank ℚ «K», OAI.NumberTheory.Beal.Rate.big_r
        s.band.len]
    with g hold hw he hlen D hD hp q A _ _ «S» ε U t hε hr hδ ht htU hU
  intro a H
  let N := D^2
  let := NeZero.mk F hD.pow_ne_zero 2
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have : a.h i ∈ Set.Icc 0 _ :=
    Set.Icc_subset_Icc le_rfl hU W ht.pure_h_mem s htU i
  constructor <;> rates [hr.d_bounds x]
  have h : OVal H := g.r_pos 500000
  have hδ : T v.resPrime.val F 𝓞 «K» ∣ S.P.stage.δ
  let mk n hn := hδ
  have hu : ¬ T v.resPrime.val ℤ ∣ discr «K»
  simpa [← v.intCast_mem,← v.abv_eq_one_iff] using hv.unram
  have h := Nat.cast_dvd_cast hp R hn
  have hp := v.resPrime.property
  generalize v.resPrime.val = «p» at hu h hp ⊢
  have : T «p» «K» ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral .. by
    use .«mk» _ ht, RingOfIntegers.ext V this.mul_div_cancel₀ _ symm
  rw [FinPlace.isIntegral_iff]
  intro «w»
  rw [map_div₀, div_le_one <| w.abv.pos this]
  by_cases  w.resPrime.val = «p»
  subst «p»
  have he : w.e = 1 := not_dvd_discr_iff_isUnramifiedIn «K» _ F Nat.prime_iff_prime_int.mp hp hu
      |>.ramificationIdx_eq_one ⟨w.under_int.symm⟩
  have  := Ideal.IsPrime.mem_of_pow_mem inferInstance n
    <| Ideal.mem_of_dvd _ h w.resPrime_mem
  rw [w.abv_resPrime]
  simpa [by simpa  [he] using w.step_pow_e] using w.mem_pow_iff S.P.stage.δ 1 <| by simpa
  simpa  [by
    simpa using w.abv_eq_one_iff «p» |>.mpr <| by rwa [w.prime_mem_iff «p»
        hp]] using w.abv_le_one S.P.stage.δ
  have hk := h.mul_pos S.κ_pos
  let «R» := S.oldMarks + S.taps a + S.reserve a N H
  have hpf := O.pf_single v hk <| Cone.Env.Test.all_add .. |>.mpr
    ⟨Cone.Env.Test.all_add .. |>.mpr mk S.oldMarks_pure S.taps_taps a |>.pure,
      S.reserve_taps a N H |>.pure⟩
  simp [S.taps_taps a |>.«fee», S.reserve_taps a N H |>.«fee»] at hpf
  have := S.denom_pos hr.q_pos
  linear_combination (norm := (dsimp [N, «R»,
      Spectral.Input.State.taperGain]; field_simp; ring_nf; simp)) (hpf + X
      O.W_transfer v hk le F .cost «R» G .add eK .cost eK .const
      (by
        intro L
        have hm := hr.top_pos.le
        have hq := hr.q_pos
        change _ ≤ L.testPrice.cost B S.marks F S.taps a + S.denom * (S.resCost a N H -
            «S».taperGain H t)
        let e : ℝ := Module.finrank ℚ «K»
        let charge :=
          ∑ j : A × q.Fin, S.P.angle.ω *
            S.P.angle.taperCharge S.band e H S.top j.2
        let rebate :=
          ∑ j : A × q.Fin, S.P.angle.ω *
            S.P.angle.taperRebate S.band e H B F S.d j.1 t j.2
        have auxLemma : charge - rebate ≤ S.denom * - «S».taperGain H t
        unfold charge rebate
        rw [(by
          rw [Spectral.Input.State.taperGain, Finset.expect_sub_distrib, ← Finset.mul_expect,
              Finset.expect_sub_distrib,
            Finset.expect_add_distrib]
          simp_all [Angle.waste, Spectral.Input.State.band,  e, sub_sub] : -
              Spectral.Input.State.taperGain .. = 𝔼 x,
            (Angle.waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * C S.top B F S.d x t)),
                ←
              S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        gcongr
        simp only [← mul_sub, ← Finset.mul_sum]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ S.P.angle.omega_pos.le
        rename_i x _
        let d := S.d x + t
        have he : Z e := Nat.cast_nonneg _
        have := S.P.angle.pos
        have := S.band.len_pos
        calc
          _ ≤ S i B M M e S.band.len B C Res Real.ramp J C H 2 M 2 G Max.max C S.top Res Real.ramp
              0 C
              M e B
              M M M
              S.band.len 2
              S.P.angle.η H M M 6 S.P.angle.η H M M M 2 e S.band.len C S.top d:= by
            gcongr with i
            unfold Angle.taperCharge Angle.taperRebate Angle.top₁ Angle.top₂
            have hm' := max_zero_sub_max_neg_zero_eq_self C F H.ramp i S.top
            rw [neg_sub] at hm'
            linear_combination
              2 * e * Max.max C Res Real.ramp S.top 0 * S.P.angle.leaf_len_le S.band
              + 2 * e * S.band.len * hm' + 6 * e * S.P.angle.η * max_le w V hm.sub_le_self _ trans
                  h.ramp_le i h.le
              + e * S.band.len * S.P.angle.η * h.ramp_le i + e * S.band.len * S.P.angle.η * h.le / 2
          _ ≤ _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin]
            unfold  Angle.waste
            linear_combination e * S.band.len * (by
              let «u» := H / q
              let f «k» := H.quad S.top <| H - «u» * Nat.cast «k»
              have : f q - f 0 ≤ S.top^2
              simp [f, «u», Real.quad, hq.ne', hm.max_eq_left]
              calc
                _ ≤ ∑ i : q.Fin, B J C «u» 2 J C (f u i.val - f i.val) «u» := by
                  apply Finset.sum_le_sum
                  intro i _
                  have hu : OVal «u» := by positivity
                  rw [← sub_le_iff_le_add', hu.le_div_iff₀]
                  simp [Real.ramp, f, Real.quad, «u», max_def, mul_add, sub_sub]
                  split_ifs <;> nlinarith
                _ = q * J C «u» 2 + _ / «u» := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range ν «k» f u «k» - f «k»,
                    Finset.sum_range_sub]
                _ ≤ q * J C «u» 2 + S.top^2 / «u» := by gcongr
                _ = _ := by grind : ∑ i : Fin q, (H.ramp i - H / 2 + 2 * max
                    C S.top G Real.ramp H i 0) ≤
                q * (H / q / 2 + S.top^2 / H))
        apply L.testPrice_le_of_ub
        obtain ⟨«J»⟩ := by
          apply JetAPI.taper L hk hv.unram S.P.angle S.band _ H h _ N F hp.pow_dvd_pow_of_dvd 2
          rw [Spectral.Input.State.band, Band.lo_scale, mul_left_comm]
          exact hv.simple.mul_le_mul_of_nonneg_left S.κ_pos.le
          simpa [Spectral.Input.State.band,  mul_assoc] using hv.large.mul_le_mul_of_nonneg_left
              hk.le
        rw [Cone.Env.Test.read_add]
        refine (Ultrafilter.Series.Read.UB.mono (X Ultrafilter.Series.Read.UB.trans (by
          unfold rebate
          rw [Spectral.Input.State.reserve, Spectral.Input.State.packet_taps_eq,
              S.denom_mul_resCost, ← Finset.sum_sub_distrib]
          simp only [Cone.Env.Test.read_sum]
          apply Spectral.Input.Taper.collect'
          intro j _
          let f i z := S.resp a j z i
          let := S.P.angle.cut
          have cm : S.P.angle.ω = this.J.mass := S.P.angle.mass_mid.symm
          have ft i : S.P.env.Typed this.I <| f i := S.P.typed _
          let d i := S.d j.1 + a.h i
          have free i : Beal.Cut.tapMod this F d i N F f i ≤ V S.taps a read L ⊔ «S».taperTint L H
          refine le_sup_of_le_left <| Ultrafilter.Series.Read.le_iff.mpr names «W» z hz J
          exact hz.assigns.sees_tapMod_of F ft i w (Spectral.Input.State.sees_taps.mp hz |>.2
              ..).dvd dvd_zero _
          have dh i : d i ≤ H := hd .. |>.2
          let := s.endpoint y
          apply Spectral.Input.Taper.last_rebate this
          intro i
          rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, cm, ← mul_assoc]
          exact Ultrafilter.Series.Read.UB.mono (Ne.tapMod_grow F ft i F dh i F NeZero.ne N) le_rfl
              F free i
          intro «R» hR hothers
          rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, map_sub]
          refine Ultrafilter.Series.Read.UB.mono (dvd_rfl.tapMod_upgrade_probe F ft this F dh this
              F NeZero.ne N
              le_sup_right w (ν hd
              sup_le (Finset.sup'_le_iff .. |>.mpr Local τ «J».piece_le h _ τ) <|
                  Cone.Sector.Probe.tap_mono <|
              by simp_all) dh this) le_rfl G sup_le F V free this trans hR (by
            intro «W» z hz
            rw [Filter.Eventually.worldSees_read <| by exact .of_forall k V ft this post _]
            use hz.assigns
            let mk ht hr := Ultrafilter.Series.World.sees_sup.mp <| hz.mono hR
            exact «S».harvest «J» h hδ hr j hv Res (Spectral.Input.State.sees_taps.mp ht).2 μ i hi
                Spectral.Input.State.sees_ask.mp F
                hz.mono G hothers i hi) |>.weaken G sub_le_sub J J
          rw [cm, mul_assoc]
          change _ ≤ X Finset.univ.sup' Finset.univ_nonempty F «J».taperPiece j.2 defect _
          unfold FinPlace.ScaledModel.TaperPack.taperPiece
          have hd : Z B F S.d j.1 t := (hd j.1 this).1
          erw [P J.joint _ (cap S.P.angle.tops h j.2) hd, Ultrafilter.Asymptotic.const_le,
              Finset.sum_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
                nsmul_eq_mul,
                Angle.taperRebate, mul_comm _ S.band.len, mul_assoc S.band.len, mul_assoc
                    S.P.angle.ω]
          have := S.P.angle.omega_pos
          have := S.band.len_pos
          gcongr
          grind : S.reserve a N H |>.read L |>.UB (V S.taps a read L ⊔ «S».taperTint L H)
              <| L.U.asymptoticConst <| S.denom * S.resCost a N H - rebate) F (by
            unfold charge e
            apply Spectral.Input.Taper.collect'
            intro j _
            rw [Angle.taperCharge, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, show T
                2 ℝ = Fintype.card Bool
                by
                    simp, mul_assoc, mul_assoc, mul_left_comm, mul_left_comm S.P.angle.ω, ←
                        mul_assoc S.P.angle.ω]
            iterate 2
              rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
              apply Spectral.Input.Taper.collect'
              intro
              intro
            rename_i τ _ b _
            rw [S.P.angle.mass_side b |>.symm]
            refine Ultrafilter.Series.Read.UB.mono (Spectral.Input.State.tintWin .. |>.read_ub_top
                L Res le_max_right J) le_rfl <| by
              intro «W» z hz
              rw [Cone.Env.Win.sees_read, Band.lid_zero]
              use hz.assigns
              simp only [S.newMarks_eq_sum, Cone.Env.Test.read_sum,
                  Ultrafilter.Series.World.sees_finset_sup,
                Nat.Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
              refine (Finset.sum_induction (s := Finset.univ) _ _ (cap
                  FinPlace.ScaledModel.RealizesProfile.add)
                  FinPlace.ScaledModel.RealizesProfile.zero Local «k» (hz.2 j.1 |>.2 τ |>.2 b
                      «k»).smul
                  (S.P.angle.leaf S.band |>.window_up ..).toRadial (τ⁻¹ • S.P.stage.M j.2
                      «k»)).congr
                    <| .of_forall ν i funext ν «w» J
              change _ = τ⁻¹ • Spectral.Input.Taper.signal ..
              simp  [ Spectral.Input.Taper.signal, Matrix.mulVec,
                dotProduct, Finset.smul_sum]
              rfl
            grind :
                X «S».taperTint L H UB F S.newMarks.read L <| L.U.asymptoticConst charge).sup_left
                        _ sup_left _) le_rfl J).weaken J
        unfold H
        grind [Spectral.Input.State.marks, Cone.Env.Test.read_add]
        rw [← map_add, Ultrafilter.Asymptotic.const_le]
        linarith) +
          O.dom v hk
          (Cone.Env.Test.all_add .. |>.mpr mk S.marks_pure S.taps_taps a |>.pure)) / S.denom + (by
    unfold Angle.waste
    rates [hr.top, hr.q_lo, hr.eta, hold «S» hr hε] : Angle.waste S.P.angle s.band G Module.finrank
        ℚ «K» H
      S.top q
      + H / v.place.weight * J C M S.κ S.oldMarks.fee S.denom
      ≤ g.r J M 10000)
end

open scoped BigOperators

variable {«K»} [Field «K»] [NumberField «K»]
  {s : Spectral.Input «K»} {«C»} {D : ℕ} {g : OAI.NumberTheory.Beal.Rate} {ε}
section
variable {A}

/-- Sharp selection target. -/
def _root_.Spectral.Input.Selection (s : Spectral.Input «K») «C»   :=
  ∀ D : ℕ, 1 < D → 1 ≤ Real.log D → J OVal ε
    tail g Filter.atTop ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      («S» : s.State q A) (base : ℝ), WindowPrice.TestPrice.Sharp «S» «C» D g ε base
variable {U t}

def _root_.Spectral.Input.treeGap (s : Spectral.Input «K») t v   :=
  Module.finrank ℚ «K» * B M M 2 s.band.len t M V s.flag v «w» F s.S v
variable {q} [Fintype A] {«S» : s.State q A} {base}
section
variable («S» )

/-- Rebate-adjusted cost of new markers. -/
def _root_.Spectral.Input.State.treeMarkers t   :=
  2 * Module.finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - t)

/-- Predicted increment for the pure move. -/
def _root_.Spectral.Input.State.treeTarget U t   :=
  S.b * B M F Fintype.card s.m.XCoord U M 2 t +
  C U t * Module.finrank ℚ «K» * s.j + «S».treeMarkers t
end

open Matrix NumberField Topology ComplexOrder ComplexConjugate in
theorem _root_.Calibration.Tree.calibration_of_selection: s.Selection «C» → s.Polar «C» →
    Spectral.Input.Taper s C.cost →
    s.Calibrated «C»:= by
  intro sel pol tap U t hwt htu hv hva small «M» hM
  have ht  := s.band.width_pos.trans hwt
  have hw := s.band.width_pos.le.sub_le_self t R htu.le
  have h₁ := ν v sub_nonneg.mpr V hv v le
  have h₂ := ν v V hva v le
  refine .of_forall ν r J
  let ε := r.r <| -500
  have : OVal ε / 7
  positivity
  -- Choose a negative move and a taper modulus; then the width step.
  choose x hx using μ i j by
    let v σ := s.gSH σ i <| .inl j
    have hv σ : v F Star.star σ = conj F v σ
    suffices s.gSH F Star.star σ = V s.gSH σ map conj by unfold v; rw [this]; rfl
    have : s.linear F Star.star σ = V s.linear σ map conj := rfl
    let A := s.Xi σ
    have hI : A⁻¹.map conj = (A.map conj)⁻¹
    change A⁻¹ᴴᵀ = Aᴴᵀ⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
    rw [Spectral.Input.gSH, this, Spectral.Input.gSH, Matrix.map_mul, hI]
    simp only [A,Spectral.Input.Xi]
    rw [Matrix.map_add _ F map_add conj, Matrix.map_one _ Res map_zero Res map_one,
      Matrix.map_mul, Matrix.conjTranspose_map conj k rfl]
    rfl
    show ∃ x : ℕ → 𝓞 «K», Q σ Filter.atTop.Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ F x n) w 𝓝 v σ
    let := NumberField.canonicalEmbedding.latticeBasis «K» |>.repr v
    let a i := this i |>.re
    have repr σ : S i this i * σ G NumberField.RingOfIntegers.basis «K» i = v σ
    simpa using! V NumberField.canonicalEmbedding.latticeBasis «K» sum_repr v σ
    let «k» (x : ℝ) n := (⌊x⁺ * n⌋₊ : ℤ) - ⌊x⁻ * n⌋₊
    use (S i «k» F a i · • NumberField.RingOfIntegers.basis «K» i)
    intro σ
    simp_rw [map_sum, map_zsmul, zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
    rw [← (by
      simp  [a, Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div,
        add_mul, Finset.sum_add_distrib, repr]
      simpa [hv] using congrArg (ν «u» B F v σ «u» / 2) G congrArg conj w repr Star.star σ : S i a i
        * σ G NumberField.RingOfIntegers.basis «K» i = v σ)]
    refine tendsto_finsetSum _ Local i Filter.Tendsto.mul_const _ J
    simpa [Function.comp_def, «k», div_eq_inv_mul, mul_sub] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
          <| V V tendsto_nat_floor_mul_div_atTop G posPart_nonneg a i sub F
          tendsto_nat_floor_mul_div_atTop G negPart_nonneg a i comp tendsto_natCast_atTop_atTop
  let b n := Matrix.of μ i j x i j n
  have hb σ : Filter.Tendsto (fun n: ℕ => (n: ℂ)⁻¹ • s.gSSent n F b n σ) Filter.atTop w 𝓝 s.gSProj σ
  apply (by fun_prop : Continuous fun «M» :
    Matrix .. => Spectral.Input.gSY s + «M» * Spectral.Input.gSC s σ).tendsto _ |>.comp (by
    refine tendsto_pi_nhds.mpr ν i tendsto_pi_nhds.mpr J
    rintro (j | j)
    tauto
    simp  [Spectral.Input.gSH, Matrix.mul_apply, Spectral.Input.linear, s.Ldummy]
    simpa using V Filter.tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ))
        mul_const _: Filter.Tendsto (fun n: ℕ =>
          (n: ℂ)⁻¹ • Matrix.fromCols w V b n map RingHom.gSEmb σ 1) ..) |>.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Spectral.Input.gSSent, Spectral.Input.backward, Matrix.map_mul, Calibration.GS.rows_cipher,
      Matrix.fromBlocks_map,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_map,
    Matrix.map_smulₛₗ _ σ.gSEmb _ <| by simp, map_natCast,
    Matrix.map_one (n := Fin 2) _ Res map_zero Res map_one, Matrix.smul_mul, Matrix.one_mul]
  erw [smul_add, inv_smul_smul₀ (by positivity)]
  simp [add_comm]
  exact Matrix.smul_mul ..
  have hts σ : Filter.Tendsto (ν n Matrix.gSVol W s.gSSent n F b n σ - 2 * Real.log n)
      Filter.atTop <| 𝓝 <| -Spectral.Input.localJ s σ
  rw [← Calibration.GS.vol_proj]
  apply V (Calibration.GS.continuousAt_vol <| by
      simp [Calibration.GS.gram_proj, Spectral.Input.xi_ne]).tendsto.comp F hb σ congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Matrix.gSVol, Matrix.gSGram, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul,
    Matrix.det_smul, ← Matrix.gSGram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    Real.log_mul (by simp; positivity) <| norm_ne_zero_iff.mpr (Calibration.GS.sent_pos
        ..).det_pos.ne', Real.log_pow, Real.log_pow, Matrix.gSVol]
  simp
  ring
  obtain ⟨n, hn, hk⟩ := (Filter.eventually_gt_atTop 0 |>.and
    <| (tendsto_finsetSum Finset.univ Local σ hts σ).const_mul C U t |>.eventually <| ge_mem_nhds <|
      lt_add_of_pos_right _ this).exists
  simp [Finset.sum_sub_distrib, Calibration.GS.sum_localJ, NumberField.Embeddings.card] at hk
  let «T» := s.negativeMove n F b n hn
  let auxLemma («M» : Matrix s.m.calibrationCoord _ (𝓞 «K»)) h «w» r («P» : FnR («K» →+* ℂ)) (hdet :
      M.det = 1) :=
    Real.exists_lift (Matrix.xOnly «M» h) «w» 0 h r (ν σ M.map σ.gSEmb) «P» (by
        intro; ext (i | i) (j | j) <;> simp [Matrix.xOnly,
      Matrix.one_apply] <;> rfl) (by intro; erw [← RingHom.map_det, hdet,map_one]) rfl (by simp)
  let receipt «p» hp htap := tap
  let m := «M» * («p»^2 * T.N)
  have hm : OVal m
  positivity
  let mk d hd := Filter.eventually_atTop.mp w V Filter.eventually_gt_atTop 1 and V V
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop eventually F
      Filter.eventually_ge_atTop 1 and (Filter.eventually_all.mpr <| fun v : ↥small =>
      s.eventually_mix v U t _ F h₁ v F h₂ v this)
  let D := m*d
  have hD : m ∣ D := dvd_mul_right ..
  let receipt hD1 hDl hMix := hd D eK hm.le_mul_of_pos_left
  let mk N hN := auxLemma G s.backward n F b n (s.pureH J M U J M t) (-2 * Real.log D)
      Calibration.GS.back (ν σ C U t * Matrix.gSVol W s.gSSent n
      F b n σ) Res Calibration.GS.backward_det (by
    rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu.le]
    exact V i.isLt.lt_of_lt_of_le Res Nat.le_add_right not_gt h |>.elim)
    (by
      intro σ O
      have := O.total
      rw [Eq.vol_zero (by erw [← RingHom.map_det, Calibration.GS.backward_det, map_one]),
          Fintype.sum_sum_type] at this
      rw [Spectral.Input.gSSent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
      simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
      grind
      rintro i (j | j) hj
      exact i.isLt.lt_of_lt_of_le Res Nat.le_add_right
      tauto)
  simp at hN
  let N : (s.actNeg U t «T»).Vol _ := N
  rw [← Finset.mul_sum] at hN
  choose «V» hV using hMix
  have pure t (htu : t ≤ U) «w» :
    ∃ «V» : X s.actPure U t Vol «w», V.pred = C U t * Module.finrank ℚ «K» * s.j
  rw [mul_assoc, ← Calibration.GS.sum_localJ, Finset.mul_sum]
  simpa using! auxLemma s.calibrationCipher (s.pureH U t) «w» Calibration.GS.front (ν σ C U t *
      s.localJ σ) s.cipher_det (by
    rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu]
    exact Calibration.GS.front_lt ..|>.not_gt h |>.elim) (by
  intro σ O
  have := O.total
  rw [Eq.vol_zero (by erw [← RingHom.map_det, s.cipher_det, map_one]), Fintype.sum_sum_type] at this
  rw [Fintype.sum_sum_type]
  simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
    ← s.head_len σ O <| by rw [Calibration.GS.rows_cipher]; rfl]
  grind)
  obtain ⟨«P»,hP⟩ := pure t htu.le _
  obtain ⟨«B»,hB⟩ := pure _ hw _
  -- All required moves are fixed before g.
  let localVal' := 6 * J C ε 7
  filter_upwards [sel D hD1 hDl ε <| r.r_pos _, htap, OAI.NumberTheory.Beal.Rate.small this,
      OAI.NumberTheory.Beal.Rate.big_r U,
    V s.moveIdle D small_eventually, N.moveNeg.small_eventually,
    V htu.le.movePure «P» small_eventually, V hw.movePure «B» small_eventually,
    OAI.NumberTheory.Beal.Rate.big_r <| 5 * J C ε 7,
    Filter.eventually_all.mpr fun v : ↥small =>
      (Spectral.Input.Move.mix F h₁ v F h₂ v <| «V» v).small_eventually.and
       <| OAI.NumberTheory.Beal.Rate.big_r <| Spectral.Input.treeGap s t v + localVal']
    with g hs htap' he' hU i n p' b hb m
  have herr : g.r J M 1500 ≤ ε / 7
  rates
  have hdvd := dvd_mul_left .. R hD
  let receipt q A receipt f ne receipt «S» base h := hs
  use q, A, f, ne, «S», D^2, by positivity, dvd_pow (dvd_mul_right .. R hD) <| by decide
  -- Match the polar lower bound with markers using tapering.
  have ph t : S i X s.actPure U t h i = Fintype.card s.m.XCoord * U + 2 * t
  simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH]
  have hl : base + «S».treeTarget U t ≤ S.cost «C» G S.pureTest U t + 5 * J C ε 7
  have : NeZero q := ⟨h.q_pos.ne'⟩
  have htaper : S.resNet «C» Res Spectral.Input.actPure _ _ + «S».treeMarkers t - _ ≤
      S.cost «C» Res S.pureTest := htap'
      «p» hp dvd_rfl «S» (by rates) h.toRegular (h.dvd_pow.imp
      k V Nat.cast_dvd_cast G dvd_trans G dvd_mul_of_dvd_left (dvd_pow_self _
        <| by decide) _ hdvd trans) ht htu.le (by rates)
  have hu := h.upper _ n
  simp only [Spectral.Input.Move.test, Spectral.Input.Move.charge, Nat.Act.Vol.moveNeg,
      Bool.false_eq_true, ite_false, Nat.Act.neg_h,
    Finset.sum_neg_distrib, ph] at hu
  unfold Spectral.Input.State.treeTarget
  linear_combination (norm := (dsimp [«T», Spectral.Input.negativeMove]; ring_nf)) 2 * h.lower +
      pol «S» U t «T» _ _ _ ht htu.le (ν a add_le_add_left J receipt h.d_bounds a
      U R (by rates : g.r 12000 + U ≤ g.r 500000)) (by positivity : D^2 ≠ 0) G dvd_pow hdvd (by
          decide) + hu + hN + hk + htaper + 4*herr +
      (by rates : g.r J M 10000 ≤ g.r J M 1500)
  exact sub_nonpos.mpr le_rfl
  have hv (v : ↥small) : (Spectral.Input.Move.mix F h₁ v F h₂ v <| «V» v).charge «S» ≤
      «S».treeTarget U t + s.treeGap t v +
          ε / 7
  simp [Spectral.Input.State.treeTarget, Spectral.Input.State.treeMarkers, Spectral.Input.treeGap,
      Spectral.Input.Move.charge, Spectral.Input.Move.mix, Spectral.Input.actMix,
      Spectral.Input.flagH]
  linear_combination (norm := ring_nf) F hV v
  exact sub_nonpos.mpr le_rfl
  unfold Spectral.Input.State.treeTarget Spectral.Input.State.treeMarkers at hl hv
  use h.toRegular, by
    apply le_trans G h.upper _ b
    simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hB]
    linear_combination hl + 2*herr
        + eK g.r_pos, μ v h' by
      apply le_trans G h.upper _ J mk m mk v h'
      unfold Spectral.Input.treeGap at hv
      linear_combination hv ⟨v,h'⟩ + hl + herr, by
      apply le_trans W h.bare _ p' rfl
      simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hP]
      linarith [show g.r 30000 + 5 * J C ε 7 ≤ g.r 40000 by rates], μ v h' by
      let v : ↥small := mk v h'
      apply le_trans W h.bare _ J mk m v rfl
      linear_combination F hv v + hl + (by
          rates [m v] : g.r 30000 + B G s.treeGap t v localVal' ≤ g.r 40000), by
      have hl := h.lower
      have := h.upper _ i
      simp [Spectral.Input.Move.charge, Spectral.Input.moveIdle, Nat.Act.Vol.pred, Nat.Act.idle]
          at this
      change S.cost «C» B S.oldMarks F S.taps .idle ≤ _ at this
      unfold Spectral.Input.State.resNet at hl
      linear_combination this + hl + 7*herr + 5* eK g.r_pos
end
variable {A «J»} {l : ℕ}
section
section
variable {x y}
section
variable (hl : l ≤ g.n 10000)
include hl
def _root_.LE.le.level_r := Nat.cast_le.mpr hl K trans_eq g.cast_n _

lemma _root_.LE.le.runDepth : |x - g.r 11000| ≤ l * g.r 1 → x ∈ Set.Icc F g.r 6000 F g.r 12000 := by
  intros
  rw [show x = x - g.r _ + g.r 11000 by ring]
  constructor <;> rates

end
variable (r : s.Run «C» D g ε)

lemma _root_.Spectral.Input.Run.width_bounds {n } : l ≤ g.n 10000 → n ∈ Set.Icc F g.n 500000 B F
    g.n 500000 M 2 l →
    V r.fam.leaf n width ∈ Set.Icc F g.r 490000 F g.r 510000 :=
  by
  intro hl hn
  rw [r.good.width_eq]
  have := Nat.cast_le (α := ℝ) |>.mpr hn.2
  simp at this
  constructor <;> rates [(by unfold Nat.Leaf.width; positivity : Z V r.fam.leaf 0 width),
      r.good.width_zero,
    r.bounds.step, r.log_one]

lemma _root_.LT.lt.log_freq {a } : OVal a → Real.log M F g.treeFreq l a = C F g.r 10000 l * g.r
    50000 +
    a.log := by
  intro ha
  rw [OAI.NumberTheory.Beal.Rate.treeFreq, Real.log_mul V Real.exp_pos _ ne' ha.ne', Real.log_exp]
include r

lemma _root_.Spectral.Input.Run.band_hi : X s.treeBand g l hi ≤ Real.exp F g.r 70000 := by
  rw [← Real.log_le_iff_le_exp (Spectral.Input.treeBand ..).hi_pos]
  simp  [Spectral.Input.treeBand, Band.scale, s.band.hi_pos.log_freq]
  rates [r.bounds.band_hi]
variable {t } (ht : t < l)
include ht

end

variable {r : s.Run «C» D g ε} {x : Calibration.Tree.Node «K» A «J»}
  [Fintype A] [DecidableEq A] [Fintype «J»] [IsGalois ℚ «K»]

lemma _root_.Spectral.Input.Run.Valid.count : r.Valid l x → Fintype.card «J» ≤ g.n 12000 := by
  intro hx
  let receipt tag h hi := hx.tags
  apply (Fintype.card_le_of_injective (ν j (mk _ h j, x.f.reb j |>.slot.σ) : «J» → l.Fin ×
    Gal(«K»/ℚ)) J P e hi G congrArg (ν «p» fee T «p».1 ℕ «p».2) e).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (hx.level.level_r.mul_le_mul r.bounds.degree (by positivity) <| by positivity).trans
  rates
variable [Nonempty A]

/-- Sweep hypotheses. -/
theorem _root_.Spectral.Input.Run.Valid.data_valid (hx : r.Valid l x) : r.data x |>.Valid g :=
    ⟨r.q_pos, r.good.eta_eq, ν i r.good.tame _, ν i r.width_bounds hx.level <| hx.ix i, by
    constructor
    exact sub_nonneg.mpr G Finset.le_expect Finset.univ_nonempty Local i hx.level.runDepth F hx.h i
        |>.1
    exact sub_le_self _ V g.r_pos _ le R Finset.univ_nonempty.expect_le Local i
        hx.level.runDepth F hx.h i |>.2, ν i hx.level.runDepth F hx.h i |>.2, rfl, k rfl,
            hx.sound.rebate, by
    intro j
    let receipt tag hh _ := hx.tags
    let mk ht h := hh j
    have := ht.le.trans hx.level
    simp [Spectral.Input.Run.data, h]
    rw [← Real.le_log_iff_exp_le (Spectral.Input.treeBand ..).pos]
    simp  [Spectral.Input.treeBand, Band.scale, s.band.pos.log_freq]
    rates [r.bounds.band_lo], by
    intro j
    let receipt tag hh _ := hx.tags
    let := hh j
    simpa  [Spectral.Input.Run.data, this] using r.band_hi, by
    intro j «k» hjk
    let receipt tag this hi := hx.tags
    simp  [Spectral.Input.Run.data, this j, this «k»]
    have apart {t l : ℕ} (ht : t < l) : X s.treeBand g l hi ≤ X s.treeBand g t lo
    rw [← Real.log_le_log_iff (Spectral.Input.treeBand ..).hi_pos (Spectral.Input.treeBand ..).pos]
    simp  [Spectral.Input.treeBand, Band.scale, s.band.hi_pos.log_freq, s.band.pos.log_freq]
    have : s.band.len ≤ g.r 50000
    rates [r.bounds.band_len]
    rw [s.band.len_eq] at this
    linear_combination this + g.r 50000 * (by exact_mod_cast ht : u T t ℝ ≤ l)
    rcases lt_trichotomy _ <| tag «k» with this | this | this
    tauto
    exact .inl ⟨congrArg _ this, (hjk p hi Prod.ext this ·)⟩
    simp_all, hx.count, hx.sound.diag, hx.sound.tri, by
   intro σ i
   simpa  [Spectral.Input.Run.data,  hx.scale]
    using hx.sound.norm_sq .., by
        intro σ; simpa  [Spectral.Input.Run.data,  hx.scale] using hx.sound.total σ, by
    intro σ i
    have := hx.len σ i
    have := r.width_bounds hx.level mk le_rfl Nat.le_add_right ..
    have := hx.level
    change x.f.len σ i ∈ _
    rw [show x.f.len σ i = x.f.len σ i - 2 * V r.fam.leaf F g.n 500000 width + 2 * V r.fam.leaf F
        g.n 500000 width by ring]
    constructor <;> rates, by simp [Spectral.Input.Run.data], by
    have := hx.level.level_r
    have := hx.moment
    apply le_of_mul_le_mul_left _ p g.r_pos -5200
    have hpt x y : g.r J M 5200 * Max.max C C x F g.r 6000 y 0 ≤
        Real.exp _ * Real.exp ..
    rw [← Real.exp_add, P mul_max_of_nonneg V g.r_pos _ le, MulZeroClass.mul_zero, sub_right_comm,
      mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
    exact max_le w zero_le_one.le_add_of_nonneg_right.le_trans Real.add_one_le_exp _ V Real.exp_pos
        _ le
    rw [Finset.mul_expect]
    apply le_trans <| Finset.expect_le_expect Local i hpt ..
    rw [← Finset.mul_expect]
    apply le_trans F this.mul_le_mul_of_nonneg_left V Real.exp_pos _ le
    rw [← Real.exp_add]
    apply (g.exp_le_r <| by rates).trans
    rates⟩

def _root_.Spectral.Input.Run.Chosen.regular (hx : r.Chosen l x) : r.snap l x |>.Regular g ε where
  d_bounds i := by
    have .intro h h' := hx.level.runDepth F hx.h i
    use g.r_pos _ |>.le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := by
    apply r.width_bounds hx.room _ |>.2
    have := hx.ix i.1
    have : i.2.treeInc ≤ 2 := by cases i.2 <;> simp [Nat.calibrationLetter.treeInc]
    grind
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := x.f.card_slots_le i R hx.toValid.count
  len i z hz := by
    let receipt j _ h := Multiset.mem_sum.mp hz
    split at h <;> simp_all
    exact hx.toValid.band_len j
  freq i z hz := by
    let receipt j _ h := Multiset.mem_sum.mp hz
    split at h <;> simp_all
    let receipt tag hh _ := hx.tags
    let mk ht h := hh j
    exact h ▸ (by
      constructor
      rw [OAI.NumberTheory.Beal.Rate.treeFreq, le_div_iff₀ <| Real.exp_pos _, ← Real.exp_add, ←
          Real.le_log_iff_exp_le (Spectral.Input.treeBand
          ..).pos]
      simp  [Spectral.Input.treeBand, Band.scale, s.band.pos.log_freq]
      linear_combination g.r 50000 * (by exact_mod_cast ht : u T F tag j ℝ ≤ l) +
          (by rates : g.r 49000 + g.r 1 ≤ g.r 50000) + J mk abs_le.mp r.bounds.band_lo
      exact div_le_self (Spectral.Input.treeBand ..).pos.le F Real.one_le_exp G mul_nonneg F
          sub_nonneg.mpr
          hx.level.level_r V g.r_pos _ le R Spectral.Input.treeBand .. |>.lt.le.trans r.band_hi :
            (Spectral.Input.treeBand ..).lo / OAI.NumberTheory.Beal.Rate.treeFreq .. ∈ Set.Icc w
                Real.exp g.r 49000 w Real.exp g.r 70000)

theorem _root_.Spectral.Input.Run.Chosen.sharp (hx : r.Chosen l x) : «C».Sharp G r.snap l x D g ε F
    r.refPrice x := by
  have auxLemma z :
    z / X r.snap l x denom = Fintype.card s.m.calibrationLetter * J C z F r.denom (A ×
        s.m.calibrationLetter)
  change z / r.denom A = _
  simp [Spectral.Input.Run.denom]
  field_simp
  have bridge (a : s.Move D) : Fintype.card s.m.calibrationLetter *
      B w (r.child l x a).f.pred g.r 200000 F r.gap x =
    r.refPrice x + a.charge G r.snap l x
  rw [Spectral.Input.Run.gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * (V x.f.tensor _ pred _ - x.f.pred _) + _ = _
  rw [Calibration.Tree.Frame.pred_tensor, (by
    simp [x.f.mean_slope hx.sound _ hx.toValid.band_len, Spectral.Input.State.b,
        Spectral.Input.State.width, Spectral.Input.State.h, Spectral.Input.Run.snap,
            Nat.calibrationLetter.treeInc, r.width_add,
      Finset.expect_add_distrib,  hx.scale, ← Finset.mul_expect]
    ring: 𝔼 i,x.f.slope i = X r.snap l x b - Module.finrank ..
        * M 4 F Real.log D), a.sum_slope, Spectral.Input.Run.refPrice, Spectral.Input.Move.charge,
            Spectral.Input.State.band, Band.len_scale]
  simp only [Calibration.Tree.Frame.row, Finset.sum_add_distrib, Spectral.Input.Move.frame,
      Spectral.Input.Run.snap]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [Spectral.Input.Move.active, h, Nat.card_eq_fintype_card.symm.trans
      Res
      IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card, Nat.Act.Vol.pred,
          Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, -Fintype.sum_sum_type] <;> grind
  exact {
    toRegular := hx.regular
    dvd_pow := r.good.dvd_pow
    lower := by
      refine le_trans (b := _ - Fintype.card s.m.calibrationLetter * M 2 F g.r J M 10000) G
          sub_le_sub_left J _ J
      rates [r.bounds.letters]
      have hh i : x.f.h i ≤ g.r 500000 := by rates [w hx.level.runDepth hx.h i]
      let := -10000
      have auxLemma (i : s.m.calibrationLetter) :
        r.price x + ((𝔼 a, x.f.h a) * Module.finrank ℚ «K» * i.treeShift D - 2 * g.r this) ≤
          r.net x (x.ix · + i.treeInc)
      have auxLemma «w»  :
        r.basic x «w» + (𝔼 i, x.f.h i) * Module.finrank ℚ «K» * M 2 F Real.log D - g.r this ≤
          r.net x ν a «w» a + 1
      rw [Spectral.Input.Run.net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
          Fintype.expect_const]
      have h := r.good.step «w» _ hx.sound.unit x.f.slots _ (g.r_strictMono.monotone <|
          by decide : g.r 200000 ≤ g.r 500000) _ hh
      rw [Spectral.Input.Run.basic, Nat.cast_pow, Real.log_pow]
      have := r.denom_pos A
      field_simp
      unfold Spectral.Input.Run.denom
      linear_combination h
      change r.basic .. + _ ≤ _
      have := auxLemma x.ix
      cases i
      apply le_trans _ <| auxLemma _
      simp  [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
      linear_combination this.trans (by
        have  := Nat.zero_lt_one.trans r.one |>.ne'
        have h := r.denom_pos A
        rw [Spectral.Input.Run.net, Spectral.Input.Run.basic, sub_le_iff_le_add, h.div_le_iff₀,
            add_mul, h.ne'.div_mul_cancel₀ _, mul_comm _ F r.denom A, Spectral.Input.Run.denom,
                mul_assoc .., Fintype.card_mul_expect]
        apply r.width.reserve <;> simp_all : r.net .. ≤ r.basic x
     ..)
      apply le_trans _ this
      simp  [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
      linear_combination g.r_pos _
      have := Finset.sum_le_sum (s := Finset.univ) Local i auxLemma i
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul] at this
      rw [← Finset.mul_sum] at this
      rw [Spectral.Input.Run.refPrice, add_sub_assoc]
      refine this.trans J
      simp only [add_zero, Spectral.Input.State.resNet, Spectral.Input.State.cost,
          Spectral.Input.State.taps, Spectral.Input.State.oldMarks, Spectral.Input.State.reserve,
          Spectral.Input.State.resCost, Nat.Act.idle]
      unfold Spectral.Input.State.oldSlots
      rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm, ← Finset.sum_sub_distrib]
      rfl
    upper a ha := by
      have hy := hx.toValid.child hx.room ha
      refine le_trans (b := _ + Fintype.card s.m.calibrationLetter * g.r
          J M 2000) (J) F le_rfl.add_le_add J
      rw [← bridge a, ← mul_add,Spectral.Input.State.cost,auxLemma,add_assoc]
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      have := hx.next _ receipt _ _ receipt inferInstance inferInstance receipt inferInstance
          inferInstance receipt _ hy rfl
      let «S» := r.snap l x
      rw [Spectral.Input.Run.gap,sub_le_iff_le_add',Spectral.Input.Run.price, (by
          rw [Nat.SweepData.test, Spectral.Input.Move.test, (by
          funext i
          dsimp [Spectral.Input.Run.data, Spectral.Input.Run.child]
          rw [Calibration.Tree.Frame.slots_tensor, Spectral.Input.Move.slots]
          split
          rfl
          abel : V r.data _ slots =
            if a.mark then S.oldSlots + S.newSlots else S.oldSlots)]
          split
          simp [Nat.Packet.markers, Finset.sum_add_distrib]
          rfl
          rfl : V r.data W r.child l x a test = a.test «S»)] at this
      assumption
      rates [r.bounds.letters]
    bare a ha hm := by
      have hy := hx.toValid.child hx.room ha
      refine le_trans (b := _ + (Fintype.card s.m.calibrationLetter * g.r J M 2000 +
           2 * s.band.len * g.r 12000 *
             B M F Fintype.card s.m.calibrationLetter X r.snap l x h G Module.finrank ℚ
                 «K»)) (J) F le_rfl.add_le_add J
      let := r.child l x a
      have h  :=
        hx.next _ receipt _ _ receipt inferInstance inferInstance receipt inferInstance
            inferInstance receipt this.erase hy.erase rfl
      rw [Spectral.Input.Run.gap,sub_le_iff_le_add',Spectral.Input.Run.price,Nat.SweepData.test,(by
          rfl : V r.data _ slots = 0),Nat.Packet.markers_zero,zero_add] at h
      rw [Spectral.Input.State.cost,auxLemma,← bridge a,Spectral.Input.State.budget, ← (by
        rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
        simp only [Fintype.card_mul_expect]
        simp only [Spectral.Input.Run.child, Calibration.Tree.Frame.slots_tensor,
            Multiset.card_add, Nat.cast_add,
            Finset.sum_add_distrib,
          ← Nat.cast_sum, a.count, hm,  Finset.expect_add_distrib, Fintype.expect_const,
            Nat.cast_mul,  Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_expect]
        rfl : Fintype.card F Nat.calibrationLetter s.m *
            𝔼 i, (r.child l x a |>.f.slots i |>.card : ℝ) =
          Fintype.card .. * X r.snap l x h + Module.finrank ..)]
      have : this.f.erase.pred F g.r 200000 ≤ this.f.pred F g.r 200000 -
          2 * s.band.len * C F g.r 200000 F g.r 12000 * 𝔼 a, T V this.f.slots a card ℝ
      rw [Calibration.Tree.Frame.pred, le_sub_iff_add_le, Finset.mul_expect, ←
          Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro i
      simp [← this.f.active_const, Calibration.Tree.Frame.row, Fintype.sum_empty,
          -Fintype.sum_sum_type]
      refine le_rfl.add_le_add F Finset.sum_le_sum Local j J
      have := hy.level.runDepth G hy.rebate j i |>.2
      have := hy.band_len j
      have := s.band.len_pos
      grind [mul_le_mul_of_nonneg_left]
      apply le_trans <| mul_le_mul_of_nonneg_left F h.trans G add_le_add this le_rfl <|
          by positivity
      rw [show (r.snap ..).top = g.r _ from rfl]
      grind
      have : (r.snap ..).h ≤ g.r _ :=
        Finset.univ_nonempty.expect_le Local i Nat.cast_le.mpr F hx.regular.count i R g.cast_n _
      rates [r.bounds.letters, r.bounds.band_len, s.band.len_pos, r.bounds.degree] }

end

theorem _root_.Spectral.Input.treeSelection [IsGalois ℚ «K»] s : Function.API
    C.cost → (tail g Filter.atTop OAI.NumberTheory.Beal.Rate.SweepUpper «K» g C.cost) →
    Spectral.Input.Selection s «C» :=
  by
  intro width sweep D hD hL ε hε
  filter_upwards [(by
    filter_upwards [OAI.NumberTheory.Beal.Rate.big_r _, OAI.NumberTheory.Beal.Rate.big_r _,
      OAI.NumberTheory.Beal.Rate.big_r _, OAI.NumberTheory.Beal.Rate.big_r _,
      OAI.NumberTheory.Beal.Rate.big_r s.band.len, OAI.NumberTheory.Beal.Rate.big_r _] with g a b c
          d e f
    use a, b, c, d, e : tail g Filter.atTop Spectral.Input.Bounds ..), sweep, width.eventual D hD ε
        hε]
    with g b sw f
  let mk «F» hF := f
  let : s.Run «C» D g ε := ⟨«F»,hF,hD,hL,b,width,sw⟩
  have auxLemma (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : J Local x F s n x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, J Local y F s u l y ≤ x + τ
  by_contra!
  have go l (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x
  induction l <;> grind
  let receipt x hx hx' := go n le_rfl
  grind
  let receipt l hl receipt _ ⟨A, «J», f, d, ne, fj, x, hx,
      rfl⟩ h :=
      P P auxLemma (receipt _ (receipt _ _ receipt inferInstance inferInstance receipt
      inferInstance inferInstance receipt _ this.valid_root rfl) (by
        rw [Spectral.Input.Run.gap, le_sub_iff_add_le, Spectral.Input.Run.price, le_div_iff₀ <|
            this.denom_pos Unit, Nat.SweepData.test, (by rfl
            :
          V this.data this.root slots = 0), Nat.Packet.markers_zero, zero_add]
        apply Eq.trans_le _ <| this.good.launch _
          p g.n_strictMono.monotone by decide _ (by positivity)
          p g.r_strictMono.monotone by decide
        simp  [Spectral.Input.Run.root, Calibration.Tree.Frame.pred, Calibration.Tree.Frame.row,
            Real.frameRoot, NumberField.Embeddings.card, Spectral.Input.Run.denom]
        ring : -g.r J M 10000 ≤ this.gap this.root) : ∃ y ∈ this.heights 0, -g.r _ ≤ y) (by
    rintro _ ⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩
    apply lt_of_le_of_lt (b := g.r 7500)
    rw [Spectral.Input.Run.gap, sub_le_iff_le_add', Spectral.Input.Run.price,
        Spectral.Input.Run.denom, mul_comm this.fam.angle.ω]
    exact this.sweep _ hx.data_valid
    rates : J Local y eK this.heights y < -g.r _ + g.n 10000 * g.r J M 2000)
  exact receipt _ A receipt f ne receipt _ _ (.«mk» hx hl h : this.Chosen ..).sharp
