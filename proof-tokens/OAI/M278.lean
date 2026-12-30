import OAI.M147
noncomputable section
variable {m : ℕ} {g₁ : OAI.NumberTheory.Beal.Rate} {A₁ K₂ K₁ : Type}
section
-- From OAI/NumberTheory/Beal/Calibration/TreeDefinitions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreePrice.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreeValidity.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField BigOperators Kronecker
section
variable {«K»} [NFld «K»] {A A' J₁ J'}
structure _root_.Calibration.Tree.Frame «K» [NFld «K»] (A J₁ : Type) where
  mat : Matrix A A <| 𝓞 «K»
  (h scale : FnR A)
  len : («K» →+* ℂ) → A → ℝ
  lo : («K» →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J₁ → Calibration.Rebate «K» A
local notation "μ" => Module.finrank ℚ «K»
section
variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A'] (x : Calibration.Tree.Frame «K»
    A J₁) (y : Calibration.Tree.Frame «K» A' J')
structure _root_.Calibration.Tree.Frame.Sound where
  unit : IsUnit x.mat
  diag : R σ a x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : R σ a S b ‖(x.lo σ * x.mat.map (σ ·)) a b‖ ^ 2 * Real.exp M 2 F x.scale b ≤
      Real.exp M 2 G x.len σ a
  total : Q σ S a x.len σ a = S a x.scale a
  rebate : Q j x.reb j |>.Valid x.mat x.h
def _root_.Calibration.Tree.Frame.passive : Slot «K» → Calibration.Rebate «K» A := ν z .«mk» z .univ
    x.h 1 x.mat x.mat⁻¹
def _root_.Calibration.Tree.Frame.tensorReb : Calibration.Rebate «K» A → Calibration.Rebate «K» A' →
    Calibration.Rebate «K» (A × A') := μ l r ⟨l.slot, l.active ×ˢ r.active, ν a l.f a.1 + r.f a.2,
    l.F ⊗ₖ r.F, l.C ⊗ₖ r.C, l.D ⊗ₖ r.D⟩
def _root_.Calibration.Tree.Frame.tensor : Calibration.Tree.Frame «K» (A × A') <| J₁ ⊕ J' := ⟨x.mat
    ⊗ₖ y.mat, ν a x.h a.1 + y.h a.2, ν a x.scale a.1 + y.scale a.2, μ σ a x.len σ a.1 + y.len σ
    a.2, ν σ x.lo σ ⊗ₖ y.lo σ, ν a x.rank a.1 + y.rank a.2, Sum.elim
    (ν j Calibration.Tree.Frame.tensorReb F x.reb j <| y.passive V x.reb j slot)
    ν j Calibration.Tree.Frame.tensorReb F x.passive V y.reb j slot <| y.reb j⟩
variable {x y}
theorem _root_.Calibration.Tree.Frame.Sound.sound_tensor (hx : x.Sound) (hy : y.Sound) : x.tensor y
    |>.Sound := by
  constructor
  exact Matrix.IsUnit.kronecker hx.unit hy.unit
  simp [Calibration.Tree.Frame.tensor,hx.diag,hy.diag]
  rintro σ _ _ h
  simp [Calibration.Tree.Frame.tensor] at h ⊢
  have := hx.tri
  have := hy.tri
  grind
  intro σ mk a a'
  simp [Calibration.Tree.Frame.tensor, (by
    ext
    simp : (x.mat ⊗ₖ y.mat).map (σ ·) = x.mat.map (σ ·) ⊗ₖ y.mat.map (σ ·)), ←
      Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
    Matrix.kronecker_apply, norm_mul,  mul_add, Real.exp_add]
  refine le_trans F le_of_eq J <| mul_le_mul Res hx.norm_sq Res hy.norm_sq
    By.positivity Real.exp_pos.infer1.le
  rw [Finset.sum_mul_sum]
  grind
  intro
  simp only [Calibration.Tree.Frame.tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
    Finset.sum_const, Finset.smul_sum.symm, hx.total]
  have v {l r} : l.Valid x.mat x.h → r.Valid y.mat y.h → X Calibration.Tree.Frame.tensorReb l r
      Valid V x.tensor y mat V x.tensor y h := by
    intro hl hr
    constructor
    simp [Calibration.Tree.Frame.tensor, Calibration.Tree.Frame.tensorReb, ←
        Matrix.mul_kronecker_mul, hl.factor, hr.factor]
    simp [Calibration.Tree.Frame.tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv]
    all_goals
      rintro _ ha _ hab
      simp [Calibration.Tree.Frame.tensorReb] at hab ⊢
      let mk ha₁ ha₂ := Finset.mem_product.mp ha
    use hl.active_C.infer1 ha₁ _ hab.1, hr.active_C.infer1 ha₂ _ hab.2
    use hl.active_D.infer1 ha₁ _ hab.1, hr.active_D.infer1 ha₂ _ hab.2
    exact add_le_add W hl.tri.infer1 ha₁ _ hab.1 W hr.tri.infer1 ha₂ _ hab.2
  rintro (j|j) <;> first | refine v F hx.rebate j J | refine v ?_ F hy.rebate j
  all_goals
    constructor
    exact one_mul.infer1
    apply Matrix.nonsing_inv_mul
    rw [Matrix.isUnit_iff_isUnit_det.infer1.symm]
    first | exact hx.unit | exact hy.unit
    all_goals simp [Calibration.Tree.Frame.passive, Matrix.one_apply]
variable [Fintype J₁] [Fintype J'] (x y)
def _root_.Calibration.Tree.Frame.slots (a : A) : Multiset <| Slot «K» :=
    S j μ (a ∈ V x.reb j active) {x.reb j |>.slot}
theorem _root_.Calibration.Tree.Frame.slots_tensor a : V x.tensor y slots a = x.slots a.1 + y.slots
    a.2 := by
  simp [Calibration.Tree.Frame.slots, Calibration.Tree.Frame.tensor,
      Calibration.Tree.Frame.tensorReb, Calibration.Tree.Frame.passive]
def _root_.Calibration.Tree.Frame.card_slots_le a : V x.slots a card ≤ Fintype.card J₁ := by
  simp [Calibration.Tree.Frame.slots, apply_ite]
  grind
variable (top)
def _root_.Calibration.Tree.Frame.row a := x.h a * S σ x.len σ a + S j if a ∈ V x.reb j active then
    ν V x.reb j slot.band.len * C top F V x.reb j f a else 0
def _root_.Calibration.Tree.Frame.slope := S σ x.len σ top - S
  j μ (top ∈ V x.reb j active) ν V x.reb j slot.band.len
def _root_.Calibration.Tree.Frame.pred := 𝔼 a, x.row top a
theorem _root_.Calibration.Tree.Frame.pred_tensor [Nonempty A] : Fintype.card A' * (V x.tensor y
    pred top - x.pred top) = S i y.row top i + (𝔼 a, x.slope a) * S i y.h i + (𝔼 a, x.h a) * S i
    y.slope i := by
  have rt a : V x.tensor y row top a = x.row.infer2 + y.row.infer2 +
      x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2
  simp [Calibration.Tree.Frame.row, Calibration.Tree.Frame.slope, Calibration.Tree.Frame.tensor,
  Finset.sum_add_distrib, Calibration.Tree.Frame.tensorReb, Calibration.Tree.Frame.passive]
  have shift «p» [Decidable «p»] b f h : (if «p» then b * C top B f h else 0) =
      (if «p» then b * C top f else 0) - (if «p» then b else 0) * h
  grind
  simp only [add_comm <| x.h a.1, shift, Finset.sum_sub_distrib, Finset.sum_mul.infer3.symm]
  ring
  unfold Calibration.Tree.Frame.pred
  rw [Finset.univ_product_univ.symm, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp
  simp [rt, Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, Finset.expect_add_distrib,
      Finset.mul_expect, Finset.expect_mul]
  ring
def _root_.Calibration.Tree.Frame.active_const (c : ℝ) :
    S j μ (top ∈ V x.reb j active) c = c * V x.slots top card := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite,
      Multiset.card_zero, Nat.cast_sum, Finset.mul_sum]
  simp
theorem _root_.Calibration.Tree.Frame.mean_slope (hx : x.Sound) «B» (hb : Q j V x.reb j
    slot.band.len = «B») : 𝔼 a, x.slope a = μ * 𝔼 a, x.scale a - ν «B» * 𝔼 a, T V x.slots a
    card ℝ := by
  simp [Calibration.Tree.Frame.slope, hb, x.active_const, Finset.expect_sub_distrib, ←
      Finset.mul_expect, Finset.expect_sum_comm, Fintype.expect_eq_sum_div_card, hx.total,
          Embeddings.card]
def _root_.Calibration.Tree.Frame.erase := {x with reb := Empty.elim}
def _root_.Real.frameRoot (H «w» : ℝ) : Calibration.Tree.Frame «K» Unit Empty := ⟨1, H, «w»,
    «w», k 1, k 0, Empty.elim⟩
theorem _root_.Calibration.Tree.Frame.sound_root «w» : Real.frameRoot («K» := «K») top «w»
    |>.Sound := ⟨isUnit_one, cap Matrix.one_apply_eq.infer1, By.tauto, by
      simp [Real.frameRoot], k rfl, (Empty.elim ·)⟩
end
def _root_.Nat.calibrationLetter.treeInc : Nat.calibrationLetter m → ℕ := Sum.elim J k 2 k 1
lemma _root_.Nat.calibrationLetter.inc_le (i : m.calibrationLetter) : i.treeInc ≤ 2 := by
  cases i <;> simp [Nat.calibrationLetter.treeInc]
def _root_.Nat.calibrationLetter.treeShift (D : ℕ) (i : Nat.calibrationLetter m) := ν M i.treeInc F
    Real.log D
structure _root_.Spectral.Input.Move (s : Spectral.Input «K») (D : ℕ) where
  act : s.m.Act «K»
  vol : act.Vol <| -2 * Real.log D
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark → R i j act.mat⁻¹ F .inl i j ≠ 0 → t ≤ act.h j
variable {s₁ : Spectral.Input «K»} (s₂ : Spectral.Input «K»)
section
variable (a : s₁.Move m) (b)
def _root_.Spectral.Input.Move.active : Gal(«K»/ℚ) → Finset s₁.m.calibrationLetter :=
    ν τ if a.mark then {.inl w .inl s₁.slot τ} else ∅
def _root_.Spectral.Input.Move.frame : Calibration.Tree.Frame «K» s₁.m.calibrationLetter Gal(«K» /
    ℚ) := .«mk» a.act.mat a.act.h F Nat.calibrationLetter.treeShift m (μ σ i 4 * Real.log m +
    a.vol.len σ i) a.vol.lo a.vol.rank ν τ ⟨.«mk» τ b, a.active τ, a.t, a.act.mat⁻¹, 1, 1⟩
local notation "names" => -2 * Real.log m
theorem _root_.Spectral.Input.Move.sound : a.frame b |>.Sound := by
  have sh (i : s₁.m.calibrationLetter) : i.treeShift m = 4 * _ + Real.logScale (names) i
  cases i <;> simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc, Real.logScale]
      <;> ring
  use a.unit,a.vol.diag,a.vol.tri
  intro σ i
  simp only [Spectral.Input.Move.frame, sh, mul_add, Real.exp_add]
  refine le_trans ?_ G mul_le_mul_of_nonneg_left Res a.vol.norm_sq Real.exp_pos.infer1.le
  grind [Finset.mul_sum]
  simp [Spectral.Input.Move.frame, sh, Finset.sum_add_distrib, a.vol.total]
  intro
  simp [Spectral.Input.Move.frame]
  constructor
  exact Matrix.nonsing_inv_mul.infer1 G Matrix.isUnit_iff_isUnit_det _ a.unit
  grind
  iterate 2 simp [Matrix.one_apply]
  intro i hi
  by_cases h : a.mark <;> simp [Spectral.Input.Move.active, h] at hi
  subst i
  apply a.cover h
theorem _root_.Spectral.Input.Move.slots i :
    V a.frame b slots i = μ a.mark G s₁.currentSlots b i := by
  by_cases h : a.mark <;> simp [Calibration.Tree.Frame.slots, Spectral.Input.Move.frame,
      Spectral.Input.Move.active, h, Spectral.Input.currentSlots]
  rw [Finset.sum_filter.infer3.symm]
  apply Eq.trans.infer1 Multiset.sum_map_singleton.infer1
  simp
  rfl
section
variable [IsGalois ℚ «K»]
theorem _root_.Spectral.Input.Move.count : S i V V a.frame b slots i card = μ a.mark μ := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [Spectral.Input.Move.frame, Spectral.Input.Move.active, h,
      Nat.card_eq_fintype_card.symm.trans IsGalois.card_aut_eq_finrank.infer1.infer1]
theorem _root_.Spectral.Input.Move.sum_slope : S i V a.frame b slope i = μ * ∑ i :
    s₁.m.calibrationLetter, i.treeShift m - μ a.mark M M 2 b.len μ := by
  rw [Fintype.card_mul_expect.infer1.symm,
      Calibration.Tree.Frame.mean_slope.infer1 a.sound.infer1 b.len k rfl,
    mul_sub, mul_left_comm , mul_left_comm.infer1 ν b.len]
  simp only [Fintype.card_mul_expect, Nat.cast_sum.infer2.symm, a.count]
  simp [Spectral.Input.Move.frame]
end
structure _root_.Spectral.Input.Move.Small (g : OAI.NumberTheory.Beal.Rate) where
  h i : |a.act.h i| ≤ g.r 1
  len σ i : |4 * Real.log m + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1
theorem _root_.Spectral.Input.Move.small_eventually : tail g Filter.atTop a.Small g := by
  filter_upwards [Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |a.act.h ·|),
    Filter.eventually_all.mpr ν σ Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |_
        + a.vol.len σ ·|), OAI.NumberTheory.Beal.Rate.big_r.infer1]
  tauto
def _root_.Spectral.Input.moveIdle : s₂.Move b := by
  use .idle, Real.idleVol.infer1, Bool.false, 0, Nat.Act.idle_unit
  simp
def _root_.Nat.Act.Vol.moveNeg {U t «T»} (v : s₁.actNeg U t «T» K Vol names) : s₁.Move m := by
  refine .«mk» _ v Bool.false 0 Res Spectral.Input.neg_unit J
  simp
def _root_.LE.le.movePure {U t} : t ≤ U → (s₁.actPure U t K Vol names) → s₁.Move m :=
    μ htu v ⟨_, v, Bool.true, t, Spectral.Input.pure_unit .., by
    rintro _ i ((j|j)|j) h
    assumption
    rfl
    exfalso
    apply h
    simpa [Matrix.mul_apply, Spectral.Input.actPure, Matrix.xOnly, Matrix.one_apply] using congrArg
        J Z «M» w «M» Sum.inl i F Sum.inr j F Matrix.nonsing_inv_mul.infer1 p eK
            Matrix.isUnit_iff_isUnit_det s₁.pure_unit U t⟩
def _root_.Spectral.Input.Move.mix {U t v} : Z t - names V s₁.flag v «w» → t + names V s₁.flag v
    «w» ≤
    U →
    (s₁.actMix U t v).Vol names → s₁.Move m := names ht htu «V» .«mk» _ «V» Bool.true 0 Res
    Nat.Act.mix_unit cap ν j s₁.mix_h_mem v ht htu j |>.1
end
structure _root_.Spectral.Input.Bounds (s : Spectral.Input «K») (D : ℕ) (g :
    OAI.NumberTheory.Beal.Rate) where
  letters : Fintype.card s.m.calibrationLetter ≤ g.r 1
  degree : μ ≤ g.r 1
  band_lo : |Real.cyclicFreq.lo.log| ≤ g.r 1
  band_hi : |Real.cyclicFreq.hi.log| ≤ g.r 1
  band_len : Real.cyclicFreq.len ≤ g.r 1
  step : Real.log D ≤ g.r 1
structure _root_.Spectral.Input.Run (s : Spectral.Input «K») («C» : WindowPrice.TestPrice «K») D g ε
    where
  fam : Width.Family «K»
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ Real.log D
  bounds : s.Bounds D g
  width : Function.API C.cost
  sweep : g.SweepUpper «K» C.cost
structure _root_.Calibration.Tree.Node «K» [NFld «K»] A J₁ where
  f : Calibration.Tree.Frame «K» A J₁
  ix : A → ℕ
variable {C₁ ε₁} (g₂ : OAI.NumberTheory.Beal.Rate)
def _root_.Calibration.Tree.Node.erase : Calibration.Tree.Node «K» A₁ K₂ → Calibration.Tree.Node
    «K» A₁ Empty := ν x .«mk» x.f.erase x.ix
def _root_.OAI.NumberTheory.Beal.Rate.treeFreq (l : ℕ) := Real.exp <| C F g₂.r 10000 l * g₂.r 50000
def _root_.Spectral.Input.treeBand l := Real.cyclicFreq.scale G
    OAI.NumberTheory.Beal.Rate.treeFreq g₂ l Real.exp_pos.infer1
def _root_.OAI.NumberTheory.Beal.Rate.mgf [Fintype A₁] (h : FnR A₁) := 𝔼 i, p Real.exp g₂.r L 5200
    * (𝔼
    j, h j - h i)
variable [Fintype A₁]
section
variable (r : s₁.Run C₁ m g₁ ε₁) (l) [DecidableEq A₁] [Fintype K₂] (x : Calibration.Tree.Node «K»
    A₁ K₂)
local notation "k" => g₁.n 500000
def _root_.Spectral.Input.Run.root : Calibration.Tree.Node «K» Unit Empty := ⟨Real.frameRoot F g₁.r
    11000 ν (r.fam.leaf k).width, k k⟩
def _root_.Spectral.Input.Run.data : r.fam.q.SweepData «K» A₁ K₂:= .«mk» F r.fam.packet x.ix x.f.mat
    x.f.h F g₁.r 200000 x.f.slots x.f.reb x.f.len x.f.lo x.f.rank <| 𝔼 a, x.f.h a - g₁.r 6000
def _root_.Spectral.Input.Run.denom (A : Type) [Fintype A] := r.fam.angle.ω * r.fam.q *
    Fintype.card A
def _root_.Spectral.Input.Run.price := C₁.cost V r.data x test / r.denom A₁
def _root_.Spectral.Input.Run.gap := r.price x - x.f.pred F g₁.r 200000
structure _root_.Spectral.Input.Run.Valid where
  level : l ≤ g₁.n 10000
  sound : x.f.Sound
  ix a : x.ix a ∈ Set.Icc (k) B (k) M 2 l
  scale a : x.f.scale a = 2 * V r.fam.leaf F x.ix a width
  tags : (∃ tag : FnN K₂, (Q j tag j < l ∧ V x.f.reb j slot.band =
      Spectral.Input.treeBand g₁ F tag j) ∧
      Function.Injective J tail j tag x.f.reb j |>.slot.σ)
  len σ a : |x.f.len σ a - ν (r.fam.leaf k).width| ≤ l * g₁.r 1
  h a : |x.f.h a - g₁.r 11000| ≤ l * g₁.r 1
  rebate j a : |V x.f.reb j f a - g₁.r 11000| ≤ l * g₁.r 1
  moment : g₁.mgf x.f.h ≤ Real.exp M l tail g₁.r 10100
def _root_.Spectral.Input.Run.snap : s₁.State r.fam.q A₁ := ⟨r.fam.packet ν i x.ix i.1 +
    i.2.treeInc,
    x.f.mat, x.f.h, x.f.slots, g₁.treeFreq l, Real.exp_pos.infer1, g₁.r 200000⟩
def _root_.Spectral.Input.Run.child (a : s₁.Move m) : Calibration.Tree.Node «K» (A₁ ×
    s₁.m.calibrationLetter) <| K₂ ⊕ Gal(«K» / ℚ) where
  ix i := x.ix i.1 + i.2.treeInc
  f := x.f.tensor <| a.frame X r.snap l x band
def _root_.Spectral.Input.Run.refPrice := Fintype.card s₁.m.calibrationLetter * r.price x + (𝔼 j,
  x.f.h j) * μ * ∑ i : s₁.m.calibrationLetter, i.treeShift m
def _root_.Spectral.Input.Run.heights :=
  {y | E A E «J» ∃ (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype «J»)
      (x : Calibration.Tree.Node «K» A «J»), r.Valid l x ∧ y = r.gap x}
structure _root_.Spectral.Input.Run.Chosen extends r.Valid l x where
  room : l < g₁.n 10000
  next y : y ∈ r.heights u l → y ≤ r.gap x + g₁.r L 2000
end
variable {q} («S» : s₁.State q A₁) (a₁ : s₁.Move m)
def _root_.Spectral.Input.Move.test := (if a₁.mark then S.marks else S.oldMarks) + S.taps a₁.act
def _root_.Spectral.Input.Move.charge := S.b * S i a₁.act.h i + a₁.vol.pred + μ a₁.mark M M (ν μ)
    Real.cyclicFreq.len C C S.top (𝔼 x, S.d x) a₁.t
structure _root_.WindowPrice.TestPrice.Sharp «C» (D : ℕ) g ε base extends S.Regular g ε where
  dvd_pow : E n T D F 𝓞 «K» ∣ S.P.stage.δ ^ n
  lower : (base - g.r L 1500 ≤ S.resNet «C» .idle J G D 2 F g.r 500000)
  upper (a : s₁.Move D) : a.Small g → S.cost «C» F a.test «S» ≤ base + a.charge «S» + g.r (-1500)
  bare (a : s₁.Move D) : a.Small g → a.mark → S.cost «C» F S.taps a.act ≤ base
      + a.charge «S» - S.budget + g.r 30000
end
variable {«K»} [NFld «K»] {s} {«C» : WindowPrice.TestPrice «K»} {ε A «J» l} (r : Spectral.Input.Run
    s «C» m g₁ ε) [Fintype A] [DecidableEq A] [Fintype «J»] (x : Calibration.Tree.Node «K» A «J»)
def _root_.Spectral.Input.Run.q_pos := r.good.q_lo.lt_of_lt_of_le g₁.n_pos.infer1
lemma _root_.Spectral.Input.Run.denom_pos A [Fintype A] [Nonempty A] : OVal r.denom A := by
  apply mul_pos w r.fam.angle.omega_pos.mul_pos Nat.cast_pos.mpr r.q_pos
  positivity
lemma _root_.Spectral.Input.Run.width_add n «k» : V r.fam.leaf B n «k» width = V r.fam.leaf n width
    + «k» * Real.log m := by
  grind [r.good.width_eq]
section
variable («w»)
def _root_.Spectral.Input.Run.basic :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g₁.r 200000 + P.taps x.f.mat x.f.h) / r.denom A
def _root_.Spectral.Input.Run.net :=
  let «P» := r.fam.packet «w»
  C.cost (P.markers x.f.slots F g₁.r 200000 + P.taps x.f.mat x.f.h +
      P.taps x.f.mat F g₁.r 500000 μ m) / r.denom A -
    𝔼 a, C F g₁.r 500000 F x.f.h a * M G Module.finrank ℚ «K» F Real.log (μ m :)
end
section
variable (hx : r.Valid l x) {r x}
include hx
def _root_.Spectral.Input.Run.Valid.band_len j : V x.f.reb j slot.band.len =
    Real.cyclicFreq.len := by
  let G h _ := hx.tags
  exact J receipt h j ▸ Band.len_scale ..
end
variable {x₁ : Calibration.Tree.Node «K» A K₁} {r}
theorem _root_.Spectral.Input.Run.Valid.erase : r.Valid l x₁ → r.Valid l x₁.erase := ν hx {
  hx with
  sound := ⟨hx.sound.unit, hx.sound.diag, hx.sound.tri, hx.sound.norm_sq, hx.sound.total,
    (Empty.elim ·)⟩
  tags := mk Empty.elim By.tauto
  rebate := (Empty.elim ·)}
theorem _root_.Spectral.Input.Run.Valid.child [Fintype K₁] [Nonempty A] (hx : r.Valid l x₁) (hl : l
    < g₁.n 10000) {a} (ha : a.Small g₁) : r.Valid u l <| r.child l x₁ a := by
  have dv {x₁ y b} : |x₁ - b| ≤ l * g₁.r 1 → |y| ≤ g₁.r 1 → |x₁ + y - b| ≤ ↑ u l * g₁.r 1
  grind
  refine ⟨hl,hx.sound.sound_tensor a.sound.infer1,ν i by
    have := hx.ix i.1
    grind [Spectral.Input.Run.child, Nat.calibrationLetter.inc_le],J,J,μ σ i dv Res hx.len
      Res ha.len,ν i dv F hx.h i.1 F ha.h i.2,J,J⟩
  intro i
  simp [Spectral.Input.Run.child, Calibration.Tree.Frame.tensor,
      hx.scale, r.width_add, mul_add]
  rfl
  ·
    let receipt tag hb hi := hx.tags
    use Sum.elim tag l
    constructor
    rintro (j|j)
    exact mk By.grind hb.infer1.2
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
      add_sub_add_comm.infer1, mul_add, Real.exp_add, ← Finset.mul_expect,
          Finset.expect_mul] : g₁.mgf _
          =
          g₁.mgf x₁.f.h * g₁.mgf a.act.h), Nat.cast_add_one, add_mul,  Real.exp_add]
  exact hx.moment.mul_le_mul (by
    have pt {x₁ y} : (|x₁| ≤ g₁.r 1 → |y| ≤ g₁.r 1 → Real.exp M F g₁.r J M 5200 C x₁ y ≤ u tail
        g₁.r 10100
        + g₁.r L 5200 * C x₁ y)
    intro hx hy
    rw [add_right_comm, sub_le_iff_le_add.symm, sub_le_iff_le_add.symm]
    have ha : |g₁.r (-5200) * (x₁-y)| ≤ g₁.r (-5100) := by
      rw [abs_mul, abs_of_pos g₁.r_pos.infer1]
      exact (le_rfl.rm (abs_sub.infer2 R hx.ra hy)).rf
    apply (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ha.rf R g₁.r_zero))).2.trans
    rw [sq_abs.infer1.symm]
    apply le_trans (pow_le_pow_left₀ abs_nonneg.infer1 ha 2)
    rw [g₁.r_pow]
    exact g₁.r_strictMono.monotone By.decide
    apply le_trans F Finset.expect_le_expect Local i pt (Finset.abs_expect_le.infer2 R
        Finset.univ_nonempty.expect_le Local i ha.h i) F ha.h i
    simp [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib]
    exact Real.add_one_le_exp.infer1) (Finset.expect_nonneg cap Real.exp_pos.infer1.le)
        Real.exp_pos.infer1.le
end
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/MoveCosts.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TreeSelect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
variable {l : ℕ}
section
section
open Matrix NumberField Module Topology ComplexOrder ComplexConjugate
variable [NFld K₁]
section
variable {i j : Type*} [Fintype i] [Fintype j] (A₂ : Matrix i j ℂ)
def _root_.Matrix.gSGram := A₂ * A₂ᴴ
local notation "Q" => Matrix i j ℂ
def _root_.Matrix.gSVol [DecidableEq i] (A : Q) := Real.log S A.gSGram.det / 2
lemma _root_.Matrix.gram_mul {«k»} («L» : Matrix «k» i ℂ) (A : Q) :
    Matrix.gSGram M «L» A = «L» * A.gSGram * «L»ᴴ := by simp [Matrix.gSGram, Matrix.mul_assoc]
lemma _root_.Eq.vol_zero [DecidableEq i] {A : Matrix i ..} : G A.det → K A.gSVol := by
  intro h
  simp [Matrix.gSVol, Matrix.gSGram, h]
structure _root_.Function.Embedding.Orth (r : i ↪ ℕ) (A : Q) where
  pos : A.gSGram.PosDef
  «L» : Matrix i i ℂ
  diag x : «L» x x = 1
  tri {x y} : r x < r y → «L» x y = 0
  off {x y} : x ≠ y → K Matrix.gSGram M «L» A x y
lemma _root_.Calibration.GS.orth_exists {r} {A : Q} : A.gSGram.PosDef → Nonempty G
    Function.Embedding.Orth r A := by
  intro ha
  let := LinearOrder.lift' r r.injective
  let : LocallyFiniteOrderBot i := L ({y | y < ·}) ({y | y ≤ ·}) By.simp By.simp
  use ha, LDL.lowerInv ha, J, (LDL.isLowerTriangular_lowerInv ha ·), J
  intro x
  let «S» := A.gSGramᵀ
  let := S.toNormedAddCommGroup ha.transpose
  let := S.toInnerProductSpace ha.transpose.posSemidef
  have := InnerProductSpace.gramSchmidt_def'' ℂ G Pi.basisFun ℂ i x x
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero] at this
  simpa [LDL.lowerInv] using this.symm
  intro y hy
  exact mul_eq_zero_of_right.infer1 <| LDL.isLowerTriangular_lowerInv ha By.simp_all
  intro x y this
  simp [Matrix.gram_mul, ← LDL.diag_eq_lowerInv_conj, LDL.diag, this]
variable {r} {A : Matrix i j ℂ} (O : Function.Embedding.Orth r A)
def _root_.Function.Embedding.Orth.len x := Real.log ‖Matrix.gSGram M O.L A x x‖ / 2
lemma _root_.Function.Embedding.Orth.det [DecidableEq i] : G O.L.det := by
  let := LinearOrder.lift'.infer1 r.injective
  rw [det_of_isLowerTriangular.infer1 cap O.tri]
  simp [O.diag]
lemma _root_.Function.Embedding.Orth.nz x : OVal ‖Matrix.gSGram M O.L A x x‖ := by
  classical
  rw [Matrix.gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same p vecMul_injective_of_isUnit by
     simp [isUnit_iff_isUnit_det, O.det]).diag_pos.ne'
lemma _root_.Function.Embedding.Orth.total [DecidableEq i] : S x O.len x = A.gSVol := by
  simp_rw [Function.Embedding.Orth.len, Finset.sum_div.infer3.symm, Matrix.gSVol, ←
      (by simp [Matrix.gram_mul,
      O.det] : V Matrix.gSGram M O.L A det = A.gSGram.det)]
  let := LinearOrder.lift'.infer1 r.injective
  rw [det_of_isLowerTriangular Matrix.gSGram.infer1 cap names h O.off ne_of_lt, norm_prod,
    Real.log_prod Local x O.nz x]
lemma _root_.Function.Embedding.Orth.initial {«k»} [Fintype «k»] [DecidableEq «k»] (f : «k» → i) :
    f.Injective → (R x y y ∉ Set.range f → r F f x < r y) → S x O.len F f x = Matrix.gSVol G
    A.submatrix f id := by
  intro hf h
  have : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id
  ext x

  refine P hf.sum_of_injective _ (J) k rfl
  intro y hy
  simp [O.tri <| h x y hy]
  let «W» : Function.Embedding.Orth V F r.injective.comp hf <| A.submatrix f id
  use O.pos.submatrix hf, O.L.submatrix f f, receipt O.diag, O.tri
  exact ν hxy this ▸ O.off F hf.ne hxy
  simp [W.total.symm, Function.Embedding.Orth.len, «W», this]
  rfl
end
section
variable {r} {A : Matrix l.calibrationCoord F Nat.calibrationCoord l ℂ} («w» c) (O :
    Function.Embedding.Orth r A)
local notation "E" => 1 + μ c * Real.exp ν «w»
def _root_.Real.gSToll := Real.log E / 2
@[simp] lemma _root_.Calibration.GS.toll_zero : K Real.gSToll «w» 0 := by simp [Real.gSToll]
def _root_.Real.gSCorr := -M c F Real.exp ν «w» / E
def _root_.Real.liftedL : Matrix l.calibrationLetter l.calibrationLetter ℂ := .fromBlocks O.L 0
    (Real.gSCorr «w» c • A⁻¹) 1
def _root_.Real.lengths : FnR l.calibrationLetter := Sum.elim (O.len · + «w».gSToll c) k «w» -
    «w».gSToll c
variable (i : l.XCoord) (r)
def _root_.Function.Embedding.liftedRank : FnN l.calibrationLetter :=
    Sum.elim r k Finset.univ.sup r + 1
lemma _root_.Real.exists_lift (a : Nat.Act K₁ l) «w» c h r («M» : (K₁ →+* ℂ) → _) («P» :
    FnR.infer1) (hmat : Q σ a.mat.map (σ ·) =
    fromBlocks F «M» σ (c • «M» σ) 0 1) (hdet : Q σ V «M» σ det = 1) (hh : a.h = Sum.elim h k 0)
        (hc : tail c → Q j Z h j) (hr : R i j r j < r i → h i ≤ h j) (hpred : ∀ σ (O :
            Function.Embedding.Orth r <| «M» σ), S i
    h i * O.len i = «P» σ) :
    ∃ «V» : a.Vol «w», V.pred = S σ «P» σ + Module.finrank ℚ K₁ * (S i h i) * «w».gSToll c := by
  let O σ : Function.Embedding.Orth r <| «M» σ := (Calibration.GS.orth_exists <| by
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
      use Finset.le_sup <| Finset.mem_univ j, hc J j
      intro hz
      simp [Real.gSCorr, hz] at hne
      assumption, by
      intro σ i
      rw [hmat]
      apply le_of_eq
      have ha := hdet σ
      have : (Real.exp ν F «w».gSToll c = 1 + μ c * Real.exp ν «w»)
      rw [Real.gSToll, mul_div_cancel₀.infer1 By.norm_num, Real.exp_log]
      positivity
      simp only [Real.liftedL, fromBlocks_multiply, nonsing_inv_mul.infer1 <| ha.symm ▸ isUnit_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
            add_zero]
      rw [Fintype.sum_sum_type]
      cases i
      simp [Real.logScale, Real.lengths, mul_pow, -Fintype.sum_sum_type]
      rw [Finset.sum_mul.infer3.symm, Finset.mul_sum.infer3.symm, mul_add, Real.exp_add,
          Function.Embedding.Orth.len,
          mul_div_cancel₀.infer1
          By.norm_num, Real.exp_log O.infer1.nz.infer1, this]
      rename_i i
      generalize V O σ «L» * «M» σ = A
      rw [(by simp [Matrix.gSGram, Matrix.mul_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq] : Matrix.gSGram .. = Complex.ofReal S y ‖ A i y‖ ^ 2),
          Complex.norm_real, Real.norm_of_nonneg By.positivity]
      ring
      rw [SemigroupAction.mul_smul.infer3.symm,
          show M c F «w».gSCorr c • (1 : Matrix l.calibrationCoord
          l.calibrationCoord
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
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, Finset.mul_sum]
def _root_.Calibration.GS.front : l.calibrationCoord ↪ ℕ := X Equiv.sumCongr Fintype.equivFin.infer1
    eK
  Equiv.refl trans finSumFinEquiv |>.toEmbedding.trans Fin.valEmbedding
lemma _root_.Calibration.GS.front_lt j : Calibration.GS.front F .inl i < Calibration.GS.front (l :=
    l) F .inr j := lt_of_lt_of_le X Fintype.equivFin _ i isLt Nat.le_add_right.infer2
def _root_.RingHom.gSEmb (σ : K₁ →+* ℂ) := σ.comp <| Algebra.algebraMap F 𝓞 K₁ K₁
end
variable (s : Spectral.Input K₁)
section
variable («σ»)
def _root_.Spectral.Input.linear : Matrix s.m.XCoord F Fin 2 ℂ := s.L.map <| RingHom.gSEmb σ
def _root_.Spectral.Input.localJ := Real.log S V s.Xi σ det / 2
lemma _root_.Calibration.GS.sum_localJ : S σ s.localJ σ = Module.finrank ℚ K₁ * s.j := by
  rw [Fintype.card_mul_expect.infer1.symm, Embeddings.card]
  rfl
lemma _root_.Spectral.Input.xi_pos : s.Xi σ |>.PosDef :=
  .add_posSemidef .one posSemidef_conjTranspose_mul_self.infer1
def _root_.Spectral.Input.xi_ne := s.xi_pos σ |>.det_pos.ne'
def _root_.Spectral.Input.gSC : Matrix s.m.XCoord s.m.calibrationCoord ℂ := fromCols 1 <| -s.linear
    σ
def _root_.Spectral.Input.gSY : Matrix F Fin 2 s.m.calibrationCoord ℂ := fromCols 0 1
def _root_.Spectral.Input.gSH := (s.Xi σ)⁻¹ * (Spectral.Input.linear s σ)ᴴ
def _root_.Spectral.Input.gSProj := s.gSY + s.gSH σ * s.gSC σ
lemma _root_.Calibration.GS.det_gram_C : V Matrix.gSGram F s.gSC σ det = V s.Xi σ det := by
  simp [Spectral.Input.gSC, Matrix.gSGram, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows]
  exact det_one_add_mul_comm ..
lemma _root_.Calibration.GS.rows_cipher : s.calibrationCipher.map σ.gSEmb = fromRows F s.gSC σ
    s.gSY := by
  ext (i | i) (j | j) <;> simp [Spectral.Input.calibrationCipher, Spectral.Input.gSC,
      Spectral.Input.gSY, Spectral.Input.linear, Matrix.one_apply]
lemma _root_.Calibration.GS.proj_eq : Spectral.Input.gSProj s σ = fromCols G Spectral.Input.gSH s σ
    (s.Xi σ)⁻¹ := by
  rw [← (by
    rw [Spectral.Input.gSH, Matrix.mul_assoc, sub_eq_iff_eq_add, mul_one_add.infer2.symm
      ]
    erw [nonsing_inv_mul.infer1 p isUnit_iff_ne_zero.mpr Spectral.Input.xi_ne.infer2] : 1 -
        Spectral.Input.gSH s σ * Spectral.Input.linear s σ = _⁻¹)]
  ext i (j | j) <;> simp [Spectral.Input.gSProj, Spectral.Input.gSY, Spectral.Input.gSC,
      sub_eq_add_neg]
lemma _root_.Calibration.GS.gram_proj : Matrix.gSGram G Spectral.Input.gSProj s σ = (s.Xi σ)⁻¹ := by
  rw [Matrix.gSGram]
  nth_rw 2 [Spectral.Input.gSProj]
  simp [ Matrix.mul_add, Calibration.GS.proj_eq, Spectral.Input.gSC, Spectral.Input.gSH,
      Matrix.mul_assoc,
      Spectral.Input.gSY, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
lemma _root_.Calibration.GS.vol_proj : Matrix.gSVol F s.gSProj σ = -s.localJ σ := by
    simp [Matrix.gSVol, Calibration.GS.gram_proj,
    Spectral.Input.localJ, neg_div]
end
section
lemma _root_.Spectral.Input.head_len σ {A} (O : Calibration.GS.front.Orth A) : A.submatrix Sum.inl
    id
    = s.gSC σ → S i O.len F .inl i = s.localJ σ := by
  simp_all [O.initial Sum.inl Sum.inl_injective, Matrix.gSVol, Calibration.GS.det_gram_C,
    Spectral.Input.localJ, Calibration.GS.front_lt]
variable (v U t)
def _root_.Spectral.Input.basisA := V s.cipherFlag v map F RingHom.gSEmb U
lemma _root_.Spectral.Input.basisA_det : G X s.basisA v U det := by erw [←
    RingHom.map_det, Calibration.cipherFlag_det, map_one]
def _root_.Calibration.GS.seg : l.XCoord ⊕ Unit → Nat.calibrationCoord l := Sum.map id k 0
theorem _root_.Calibration.GS.seg_injective : Function.Injective <| @Calibration.GS.seg l :=
  Function.injective_id.sumMap Function.injective_of_subsingleton.infer1
def _root_.Spectral.Input.gS_α : Fin 2 → ℂ := ν i s.flag v |>.α i
def _root_.Spectral.Input.flg : Matrix Unit F Fin 2 ℂ := .of k s.gS_α v
lemma _root_.Spectral.Input.eventually_mix ε : Z C t names V s.flag v «w» → B t names V s.flag v «w»
    ≤ U
    → OVal ε → ∀ᶠ D : ℕ in Filter.atTop, ∃ «V» : s.actMix U t v K Vol -2 * Real.log D, V.pred ≤ C U
    t * Module.finrank ℚ K₁ * s.j + Module.finrank ℚ K₁ * V s.flag v «w» * s.S v + ε := by
  intro ht hu he
  filter_upwards [(by
    simpa [Real.gSToll] using ((Real.tendsto_exp_atBot.comp <|
        (V Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop const_mul_atTop_of_neg <| show
        -2 < 0 by
        norm_num).const_mul_atBot <| By.norm_num).const_add 1 K log By.simp).div_const 2 :
            Filter.Tendsto (fun D : ℕ => Real.gSToll (-2 * Real.log D) 1) Filter.atTop <| 𝓝
                0).const_mul
      _ K eventually ge_mem_nhds By.simpa] with D hD
  let «w» := -2 * Real.log D
  refine w L Exists.imp ν h Eq.trans_le h G add_le_add le_rfl hD
  let := s.flag v
  rw [mul_assoc.infer1, mul_comm.infer1 this.w, mul_assoc.infer1, ← (by
    rw [Fintype.card_mul_expect.infer1.symm, Embeddings.card]
    rfl : S σ this.fee F s.Xi σ = Module.finrank ..
      * s.S v),
    ← Calibration.GS.sum_localJ, Finset.mul_sum, Finset.mul_sum ,
    Finset.sum_add_distrib.symm]
  have h i := s.mix_h_mem v ht hu (.inl i)
  apply «w».exists_lift.infer1 1 _ Calibration.GS.front _ _ _ F s.basisA_det v rfl ..
  intro σ
  simp [Spectral.Input.actMix, fromBlocks_map]
  rfl
  exact μ _ i (h i).1
  rintro i (j|j) hij
  exact (h i).2
  obtain i | i := i
  exact Calibration.GS.front_lt ..|>.not_gt hij |>.elim
  have := this.w_nonneg
  have := Nat.lt_of_add_lt_add_left hij
  fin_cases i <;> fin_cases j <;> simp [Spectral.Input.flagH] at this ⊢
  linarith
  intro σ O
  have : X s.basisA v σ submatrix Calibration.GS.seg id =
      fromRows G Spectral.Input.gSC s σ (s.flg v * s.gSY)
  ext (i | _) (j | j) <;>
    simp [Spectral.Input.basisA, Spectral.Input.cipherFlag, Calibration.GS.seg,
      Spectral.Input.gSC, Spectral.Input.linear, Matrix.one_apply, Spectral.Input.gSY,
      Spectral.Input.flg, Spectral.Input.gS_α]
  have head :=
    congrArg Matrix.toRows₁ this
  have det : (Matrix.gSGram <| Spectral.Input.basisA s v σ |>.submatrix Calibration.GS.seg id).det =
      V s.Xi σ det * s.gS_α v ᵥ* (s.Xi σ)⁻¹ ⬝ᵥ s.gS_α v
  rw [this]
  let «L» : Matrix (Nat.XCoord s.m ⊕ Unit) (Nat.XCoord s.m ⊕ Unit) ℂ := fromBlocks 1 0 M F s.flg v G
        Spectral.Input.gSH s σ 1
  have := congrArg Matrix.det G Matrix.gram_mul «L» G fromRows G Spectral.Input.gSC s σ M F s.flg v
      s.gSY
  simp [«L», fromBlocks_mul_fromRows, Matrix.mul_assoc, ← Matrix.mul_add] at this
  rw [add_comm, ← Spectral.Input.gSProj] at this
  rw [this.symm, Matrix.gSGram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, show F s.flg v * Spectral.Input.gSProj s σ * (Spectral.Input.gSC s σ)ᴴ
          = 0 by
        simp [Matrix.mul_assoc, Calibration.GS.proj_eq, Spectral.Input.gSC,
            conjTranspose_fromCols_eq_fromRows_conjTranspose,
            fromCols_mul_fromRows, Spectral.Input.gSH],
      det_fromBlocks_zero₂₁, ← Matrix.gSGram, Calibration.GS.det_gram_C, ← Matrix.gSGram,
          Matrix.gram_mul, Calibration.GS.gram_proj]
  simp [Spectral.Input.flg, Spectral.Input.gS_α, Matrix.mul_apply, vecMul]
  have hlen := O.initial Calibration.GS.seg Calibration.GS.seg_injective μ i j by
    intro h
    obtain j | j := j
    tauto
    obtain i | i := i
    exact Calibration.GS.front_lt ..
    fin_cases j
    exact h ⟨.inr (), rfl⟩ |>.elim
    tauto
  rw [Fintype.sum_sum_type, Fintype.sum_unique J S i Unit _, Matrix.gSVol, det] at hlen
  have := O.pos.submatrix Calibration.GS.seg_injective |>.det_pos.ne'
  erw [det, mul_ne_zero_iff] at this
  rw [norm_mul, Real.log_mul F norm_ne_zero_iff.mpr this.1 <| norm_ne_zero_iff.mpr this.2] at hlen
  have := s.head_len σ O head
  have := O.total
  rw [Eq.vol_zero Res Spectral.Input.basisA_det, Fintype.sum_sum_type, Fin.sum_univ_two] at this
  rw [Fintype.sum_sum_type]
  simp [Spectral.Input.flagH, ← Finset.mul_sum, -Fintype.sum_sum_type]
  dsimp [Calibration.GS.seg] at hlen
  unfold Spectral.Input.gS_α at hlen
  grind [Spectral.Input.localJ, Spectral.Flag.fee]
end
def _root_.Spectral.Input.shearCol : ℕ → Matrix s.m.XCoord F Fin 2 F 𝓞 K₁ :=
    ν n fromRows 0 <| T C n 1 F 𝓞 K₁ • 1
variable (n «B»)
def _root_.Spectral.Input.backward : Matrix s.m.calibrationCoord s.m.calibrationCoord F 𝓞 K₁ :=
    fromBlocks 1 F s.shearCol n G fromCols «B» 1 (T n F 𝓞 K₁ • 1) * s.calibrationCipher
lemma _root_.Calibration.GS.backward_det : G X s.backward n «B» det := by
  simp [Spectral.Input.backward, Spectral.Input.shearCol, fromCols_mul_fromRows, sub_smul,
      Spectral.Input.cipher_det]
def _root_.Spectral.Input.negativeMove : OVal n → s.Trans := ν hn ⟨n,
    hn, «B».fromCols 1, s.backward n «B»,
    by simp [isUnit_iff_isUnit_det, Calibration.GS.backward_det], ν i by
        funext
        simp [Spectral.Input.backward, Matrix.mul_apply, add_comm, Matrix.one_apply]⟩
variable («σ») {i j} [Fintype i] [Fintype j] [DecidableEq i] {A : Matrix i j ℂ}
def _root_.Spectral.Input.gSSent := V X s.backward n «B» map F RingHom.gSEmb σ submatrix Sum.inr id

end
open NumberField BigOperators
variable [NFld A₁]
def _root_.Spectral.Input.Taper s (cost : ∀ {«X»} [FiniteNE «X»] {e : Cone.Env «X»},
    e.Test A₁ → ℝ) :=
  E m tail m ∧ tail g Filter.atTop ∀ D : ℕ, tail D → m ∣ D →
    ∀ {q A} [Fintype A] [Nonempty A] («S» : Spectral.Input.State s q A)
      {ε U t}, ε ≤ 1 → S.Regular g ε → (E n T D F 𝓞 A₁ ∣ S.P.stage.δ ^ n) →
      Z t → t ≤ U → U ≤ g.r 12000 →
      let a := s.actPure U t
      let := g.r 500000
      cost B B S.oldMarks F S.taps a F (S.reserve a μ D) this / S.denom - S.resCost a J G D 2 this
        + 2 * Module.finrank ℚ A₁ * Real.cyclicFreq.len * C C S.top (𝔼 x, S.d x) t - g.r L 10000
      ≤ cost B S.marks F S.taps a / S.denom
variable [IsGalois ℚ A₁] [Profiles] [JetAPI A₁] (O : WindowPrice.System A₁)
set_option maxHeartbeats 400000 in
theorem _root_.Calibration.taper s : Spectral.Input.Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := (by
    let mk y hy := Function.ne_iff.mp s.x_ne_zero
    let mk b hb:= ((Filter.eventually_cofinite.mp F V Place.eventually_iff_fin.mp F
        Not.eventually_one w Int.cast_ne_zero.mpr discr_ne_zero A₁ and p
            Place.eventually_iff_fin.mp Not.eventually_one (x := T F s.x y A₁) By.simp_all).image ν
                v T v.resPrime.val ℝ).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt <| Max.max b _
    let receipt «p» hp hp' := N.exists_infinite_primes
    let := Fact.mk hp'
    let mk v hv := T Classical.ofNonempty G Nat.PPlace A₁ «p»
    have h := hN.trans_le <| show T N ℝ ≤ v.resPrime.val by simp_all
    rw [max_lt_iff, max_lt_iff] at h
    have := of_not_not (h.1.not_ge <| hb receipt v · rfl)
    use v,y,this.1,Real.cyclicFreq.pos.div_le_iff₀.mp h.2.1.le,V Real.le_log_iff_exp_le G
        lt_trans eK
        Real.exp_pos h.2.2 mpr h.2.2.le,this.2 : ∃ v y, Spectral.Input.taperAux ..)
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [s.eventually_old_fee, OAI.NumberTheory.Beal.Rate.small v.place.weight_pos,
    OAI.NumberTheory.Beal.Rate.big_n <| Module.finrank ℚ A₁, OAI.NumberTheory.Beal.Rate.big_r
    Real.cyclicFreq.len] with g hold hw he hlen D hD hp q A _ _ «S» ε U t hε hr hδ ht htU hU
  intro a H
  let N := μ D
  let := NeZero.mk F hD.pow_ne_zero 2
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have : a.h i ∈ Set.Icc 0 _ := Set.Icc_subset_Icc le_rfl hU W ht.pure_h_mem s htU i
  exact ⟨add_nonneg (hr.d_bounds x).1 this.1, ((hr.d_bounds x).2.ra this.2).rf⟩
  have h : OVal H := g.r_pos 500000
  have hδ : T v.resPrime.val F 𝓞 A₁ ∣ S.P.stage.δ
  let mk n hn := hδ
  have hu : ¬ T v.resPrime.val ℤ ∣ discr A₁
  simpa [← v.intCast_mem,← v.abv_eq_one_iff] using hv.unram
  have h := Nat.cast_dvd_cast hp R hn
  have hp := v.resPrime.property
  generalize v.resPrime.val = «p» at hu h hp ⊢
  have : T «p» A₁ ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral .. by
    use .«mk» _ ht, RingOfIntegers.ext V this.mul_div_cancel₀ _ symm
  rw [FinPlace.isIntegral_iff]
  intro «w»
  rw [map_div₀, div_le_one <| w.abv.pos this]
  by_cases w.resPrime.val = «p»
  subst «p»
  have he : w.e = 1 := not_dvd_discr_iff_isUnramifiedIn A₁ _ F Nat.prime_iff_prime_int.mp hp hu
      |>.ramificationIdx_eq_one ⟨w.under_int.symm⟩
  have := Ideal.IsPrime.mem_of_pow_mem inferInstance n <| Ideal.mem_of_dvd.infer1 h w.resPrime_mem
  rw [w.abv_resPrime]
  simpa [by simpa [he] using w.step_pow_e] using w.mem_pow_iff S.P.stage.δ 1 By.simpa
  simpa [by
    simpa using w.abv_eq_one_iff «p» K mpr by rwa [w.prime_mem_iff «p»
        hp]] using w.abv_le_one S.P.stage.δ
  have hk := h.mul_pos S.κ_pos
  let «R» := S.oldMarks + S.taps a + S.reserve a N H
  have hpf := O.pf_single v hk <| Cone.Env.Test.all_add.infer3 |>.mpr
    ⟨Cone.Env.Test.all_add.infer3 |>.mpr mk S.oldMarks_pure S.taps_taps a |>.pure,
      S.reserve_taps a N H |>.pure⟩
  simp [S.taps_taps a |>.«fee», S.reserve_taps a N H |>.«fee»] at hpf
  have := S.denom_pos hr.q_pos
  linear_combination (norm := (dsimp [N, «R»,
      Spectral.Input.State.taperGain]; field_simp; ring_nf; simp)) (hpf + X
      O.W_transfer v hk le F .cost «R» G .add eK .cost eK .const
      (by
        intro «L»
        have hm := hr.top_pos.le
        have hq := hr.q_pos
        change _ ≤ «L».testPrice.cost B S.marks F S.taps a + S.denom * (S.resCost a N H -
            «S».taperGain H t)
        let e : ℝ := Module.finrank ℚ A₁
        let charge := ∑ j : A × q.Fin, S.P.angle.ω * S.P.angle.taperCharge S.band e H S.top j.2
        let rebate := ∑ j : A × q.Fin, S.P.angle.ω *
          S.P.angle.taperRebate S.band e H B F S.d j.1 t j.2
        have : charge - rebate ≤ S.denom * - «S».taperGain H t
        unfold charge rebate
        rw [(by
          rw [Spectral.Input.State.taperGain, Finset.expect_sub_distrib,
              Finset.mul_expect.infer3.symm,
              Finset.expect_sub_distrib, Finset.expect_add_distrib]
          simp_all [Angle.waste, Spectral.Input.State.band, e, sub_sub] : -
              Spectral.Input.State.taperGain .. = 𝔼 x,
            (Angle.waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * C S.top B F S.d x t)),
                ←
              S.sum_eq_denom, Finset.sum_sub_distrib.infer2.symm, Fintype.sum_prod_type]
        gcongr
        simp only [mul_sub.infer3.symm, Finset.mul_sum.infer3.symm]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left.infer1 S.P.angle.omega_pos.le
        rename_i x _
        let d := S.d x + t
        have he : Z e := Nat.cast_nonneg.infer1
        have := S.P.angle.pos
        have := S.band.len_pos
        calc
          _ ≤ S i B M M e S.band.len B C Res Real.ramp J C H 2 M 2 G Max.max C S.top Res Real.ramp 0
              C M e B M M M S.band.len 2 S.P.angle.η H M M 6 S.P.angle.η H M M M 2 e S.band.len C
              S.top d:= by
            gcongr with i
            unfold Angle.taperCharge Angle.taperRebate Angle.top₁ Angle.top₂
            have hm' := max_zero_sub_max_neg_zero_eq_self C F H.ramp i S.top
            rw [neg_sub] at hm'
            linear_combination 2 * e * Max.max C Res Real.ramp S.top 0 * S.P.angle.leaf_len_le
              S.band + 2 * e * S.band.len * hm' + 6 * e * S.P.angle.η * max_le w V hm.sub_le_self _
              trans h.ramp_le i h.le + e * S.band.len * S.P.angle.η * h.ramp_le i + e * S.band.len *
              S.P.angle.η * h.le / 2
          _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, Finset.sum_const,
                Finset.card_univ,
              Fintype.card_fin]
            unfold Angle.waste
            linear_combination e * S.band.len * (by
              let «u» := H / q
              let f «k» := H.quad S.top <| H - «u» * Nat.cast «k»
              have : f q - f 0 ≤ S.top^2
              simp [f, «u», Real.quad, hq.ne', hm.max_eq_left]
              calc
                _ ≤ ∑ i : q.Fin, B J C «u» 2 J C (f u i.val - f i.val) «u» := by
                  apply Finset.sum_le_sum
                  intro i _
                  have hu : OVal «u» := By.positivity
                  rw [sub_le_iff_le_add'.symm, hu.le_div_iff₀]
                  simp [Real.ramp, f, Real.quad, «u», max_def, mul_add, sub_sub]
                  split_ifs <;> nlinarith
                _ = q * names «u» + _ / «u» := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, Finset.sum_div.infer3.symm,
                        Fin.sum_univ_eq_sum_range ν «k» f u «k» - f «k»,
                    Finset.sum_range_sub]
                _ ≤ q * names «u» + μ S.top / «u» := by gcongr
                _ = _ := By.grind : ∑ i : Fin q, (H.ramp i - H / 2 + 2 * max
                    C S.top G Real.ramp H i 0) ≤
                q * (H / q / 2 + S.top^2 / H))
        apply «L».testPrice_le_of_ub
        obtain ⟨«J»⟩ := by
          apply JetAPI.taper «L» hk hv.unram S.P.angle S.band _ H h _ N F hp.pow_dvd_pow_of_dvd 2
          rw [Spectral.Input.State.band, Band.scale_lo, mul_left_comm]
          exact hv.simple.mul_le_mul_of_nonneg_left S.κ_pos.le
          simpa [Spectral.Input.State.band, mul_assoc] using hv.large.mul_le_mul_of_nonneg_left
              hk.le
        rw [Cone.Env.Test.read_add]
        refine (Ultrafilter.Series.Read.UB.mono (X Ultrafilter.Series.Read.UB.trans (by
          unfold rebate
          rw [Spectral.Input.State.reserve, Spectral.Input.State.packet_taps_eq,
              S.denom_mul_resCost, Finset.sum_sub_distrib.infer2.symm]
          simp only [Cone.Env.Test.read_sum]
          apply Spectral.Input.Taper.collect'
          intro j _
          let f i z := S.resp a j z i
          let := S.P.angle.cut
          have cm : S.P.angle.ω = this.J.mass := S.P.angle.mass_mid.symm
          have ft i : S.P.env.Typed this.I <| f i := S.P.typed.infer1
          let d i := S.d j.1 + a.h i
          have free i : Beal.Cut.tapMod this F d i N F f i ≤ V S.taps a read «L» ⊔ «S».taperTint «L»
              H
          refine le_sup_of_le_left <| Ultrafilter.Series.Read.le_iff.mpr names «W» z hz J
          exact hz.assigns.sees_tapMod_of F ft i w (Spectral.Input.State.sees_taps.mp hz |>.2
              ..).dvd dvd_zero _
          have dh i : d i ≤ H := hd .. |>.2
          let := s.endpoint y
          apply Spectral.Input.Taper.last_rebate this
          intro i
          rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, cm, mul_assoc.infer3.symm]
          exact Ultrafilter.Series.Read.UB.mono w w w Ne.tapMod_grow ft i dh i NeZero.ne N le_rfl
              F free i
          intro «R» hR hothers
          rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, map_sub]
          refine Ultrafilter.Series.Read.UB.mono (dvd_rfl.tapMod_upgrade_probe F ft this F dh this F
              NeZero.ne N le_sup_right w (ν hd sup_le (Finset.sup'_le_iff.infer2.mpr Local τ
              «J».piece_le h _ τ) <| Cone.Sector.Probe.tap_mono <|
              By.simp_all) dh this) le_rfl G sup_le F V free this trans hR (by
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
          erw [J.joint.infer2 _ (cap S.P.angle.tops h j.2) hd, Ultrafilter.Asymptotic.const_le,
              Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card.symm,
              IsGalois.card_aut_eq_finrank, nsmul_eq_mul, Angle.taperRebate,
                  mul_comm.infer1 S.band.len,
              mul_assoc S.band.len, mul_assoc S.P.angle.ω]
          have := S.P.angle.omega_pos
          have := S.band.len_pos
          gcongr
          grind : S.reserve a N H |>.read «L» |>.UB (V S.taps a read «L» ⊔ «S».taperTint «L» H)
              p «L».U.asymptoticConst S.denom * S.resCost a N H - rebate) F (by
            unfold charge e
            apply Spectral.Input.Taper.collect'
            intro j _
            rw [Angle.taperCharge, IsGalois.card_aut_eq_finrank.infer1.infer1.symm,
                Nat.card_eq_fintype_card, show T
                2 ℝ = Fintype.card Bool by
                    simp, mul_assoc, mul_assoc, mul_left_comm, mul_left_comm S.P.angle.ω, ←
                        mul_assoc S.P.angle.ω]
            iterate 2
              rw [nsmul_eq_mul.infer2.symm, Finset.card_univ.symm, Finset.sum_const.infer1.symm]
              apply Spectral.Input.Taper.collect'
              intro
              intro
            rename_i τ _ b _
            rw [S.P.angle.mass_side b |>.symm]
            refine Ultrafilter.Series.Read.UB.mono (Spectral.Input.State.tintWin .. |>.read_ub_top
                «L» le_max_right.infer2 J) le_rfl <| by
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
                      «k»)).congr <| .of_forall ν i funext ν «w» J
              change _ = τ⁻¹ • Spectral.Input.Taper.signal ..
              simp [Spectral.Input.Taper.signal, Matrix.mulVec, dotProduct, Finset.smul_sum]
              rfl
            grind :
                «S».taperTint.infer2.UB F S.newMarks.read «L» <| «L».U.asymptoticConst
                    charge).sup_left
                        _ sup_left _) le_rfl J).weaken J
        unfold H
        grind [Spectral.Input.State.marks, Cone.Env.Test.read_add]
        rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
        linarith) +
          O.dom v hk
          (Cone.Env.Test.all_add.infer3.mpr mk S.marks_pure S.taps_taps a |>.pure)) / S.denom + (by
    unfold Angle.waste
    have hq : g.r 10000000 ≤ (q : ℝ) :=
      (g.cast_n 10000000).ge.trans (Nat.cast_le.mpr hr.q_lo)
    have := g.r_pos.infer1 R hq
    have := Real.cyclicFreq.len_pos
    have := v.place.weight_pos
    have hu := le_refl (g.r 500000)
    have h₁ := (div_le_self (show 0 ≤ H / (q : ℝ) by positivity) one_le_two).trans
      (by rw [div_eq_mul_inv]; exact hu.rm hq.ri : H / (q : ℝ) ≤ g.r (500000 + -10000000))
    have h₂ := (g.rc 2).rm (le_refl (g.r (-1000000000)))
    have := (g.rc 6).rm (le_refl (g.r (-1000000000)))
    rw [hr.top, hr.eta, g.r_pow, div_eq_mul_inv (g.r.infer1) H, div_eq_mul_inv H v.place.weight]
    exact ((he.rn.rm ((hlen.rm ((h₁.ra (le_rfl.rm hu.ri)).ra (h₂.rm hu))).ra
      (this.rm hu))).ra ((hu.rm hw.ri).rm (hold «S» hr hε))).rf :
        Angle.waste S.P.angle Real.cyclicFreq G Module.finrank
        ℚ A₁ H S.top q + H / v.place.weight * J C M S.κ S.oldMarks.fee S.denom ≤ g.r J M 10000)
end
open scoped BigOperators
variable [NFld K₂] {s : Spectral.Input K₂} {«C» ε} [Fintype K₁]
local notation "S" => Module.finrank ℚ K₂
section
variable («S» : s.State m K₁) (s₁ : Spectral.Input K₂)
def _root_.Spectral.Input.Selection «C» := ∀ D : ℕ, 1 < D → 1 ≤ Real.log D
  → J OVal ε tail g Filter.atTop ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A) («S» :
  s₁.State q A) (base : ℝ), WindowPrice.TestPrice.Sharp «S» «C» D g ε base
def _root_.Spectral.Input.treeGap t v :=
  S * B M M 2 Real.cyclicFreq.len t M V s₁.flag v «w» F s₁.S v
def _root_.Spectral.Input.State.treeMarkers t := ν S * Real.cyclicFreq.len *
    C C S.top (𝔼 x, S.d x) t
def _root_.Spectral.Input.State.treeTarget U t := S.b * B M F Fintype.card s.m.XCoord U ν t + C U
  t * S * s.j + «S».treeMarkers t
open Matrix NumberField Topology ComplexOrder ComplexConjugate in
theorem _root_.Calibration.Tree.calibration_of_selection : s.Selection «C» → s.Polar «C» →
    Spectral.Input.Taper s C.cost → s.Calibrated «C»:= by
  intro sel pol (receipt «p» hp htap) U t hwt htu hv hva small «M» hM
  have ht := Real.cyclicFreq.width_pos.trans hwt
  have hw := Real.cyclicFreq.width_pos.le.sub_le_self t R htu.le
  have h₁ := ν v sub_nonneg.mpr V hv v le
  have h₂ := ν v V hva v le
  refine .of_forall ν r J
  let ε := r.r L 500
  have : OVal ε / 7
  positivity
  choose x hx using μ i j by
    let v σ := s.gSH σ i <| .inl j
    have hv σ : v F Star.star σ = conj F v σ
    suffices s.gSH F Star.star σ = V s.gSH σ map conj by
      unfold v
      rw [this]
      rfl
    have : s.linear F Star.star σ = V s.linear σ map conj := rfl
    let A := s.Xi σ
    have hI : A⁻¹.map conj = (A.map conj)⁻¹
    change A⁻¹ᴴᵀ = Aᴴᵀ⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
    rw [Spectral.Input.gSH, this, Spectral.Input.gSH, Matrix.map_mul, hI]
    simp only [A,Spectral.Input.Xi]
    rw [Matrix.map_add.infer1 F map_add conj, Matrix.map_one.infer1 map_zero.infer1 map_one.infer1,
      Matrix.map_mul, Matrix.conjTranspose_map conj k rfl]
    rfl
    show ∃ x : ℕ → 𝓞 K₂, Q σ Filter.atTop.Tendsto J S n ℕ M (n : ℂ)⁻¹ w σ x n w 𝓝 v σ
    let := NumberField.canonicalEmbedding.latticeBasis K₂ |>.repr v
    let a i := this i |>.re
    have repr σ : S i this i * σ G NumberField.RingOfIntegers.basis K₂ i = v σ
    simpa using! V NumberField.canonicalEmbedding.latticeBasis K₂ sum_repr v σ
    let «k» (x : ℝ) n := C T ⌊x⁺ * n⌋₊ ℤ ⌊x⁻ * n⌋₊
    use (S i «k» F a i · • NumberField.RingOfIntegers.basis K₂ i)
    intro σ
    simp_rw [map_sum, map_zsmul, zsmul_eq_mul, Finset.mul_sum, mul_assoc.infer3.symm]
    rw [← (by
      simp [a, Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div,
        add_mul, Finset.sum_add_distrib, repr]
      simpa [hv] using congrArg (ν «u» names B F v σ «u») G congrArg conj w repr Star.star σ : S i a
          i
        * σ G NumberField.RingOfIntegers.basis K₂ i = v σ)]
    refine tendsto_finsetSum.infer1 Local i Filter.Tendsto.mul_const _ J
    simpa [Function.comp_def, «k», div_eq_inv_mul, mul_sub] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
          <| V V tendsto_nat_floor_mul_div_atTop G posPart_nonneg a i sub F
          tendsto_nat_floor_mul_div_atTop G negPart_nonneg a i comp tendsto_natCast_atTop_atTop
  let b n := Matrix.of μ i j x i j n
  have hb σ : Filter.Tendsto J S n ℕ ((n : ℂ)⁻¹ • s.gSSent n F b n σ) Filter.atTop w 𝓝 s.gSProj σ
  apply (By.fun_prop : Continuous fun «M» :
    Matrix .. => Spectral.Input.gSY s + «M» * Spectral.Input.gSC s σ).tendsto _ |>.comp (by
    refine tendsto_pi_nhds.mpr ν i tendsto_pi_nhds.mpr J
    rintro (j | j)
    tauto
    simp [Spectral.Input.gSH, Matrix.mul_apply, Spectral.Input.linear, s.Ldummy]
    simpa using V Filter.tendsto_inv₀_cobounded.comp (tendsto_natCast_atTop_cobounded (α := ℂ))
        mul_const _: Filter.Tendsto (fun n: ℕ =>
          (n: ℂ)⁻¹ • Matrix.fromCols w V b n map RingHom.gSEmb σ 1) ..) |>.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Spectral.Input.gSSent, Spectral.Input.backward, Matrix.map_mul, Calibration.GS.rows_cipher,
      Matrix.fromBlocks_map, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_map,
    Matrix.map_smulₛₗ.infer1 σ.gSEmb _ By.simp, map_natCast,
    Matrix.map_one (n := Fin 2) _ map_zero.infer1 map_one.infer1, Matrix.smul_mul, Matrix.one_mul]
  erw [smul_add, inv_smul_smul₀ By.positivity]
  simp [add_comm]
  exact Matrix.smul_mul.infer3
  have hts σ : Filter.Tendsto (ν n Matrix.gSVol W s.gSSent n F b n σ - 2 * Real.log n)
      Filter.atTop p 𝓝 -Spectral.Input.localJ s σ
  rw [← Calibration.GS.vol_proj]
  have hdet : ‖V s.gSProj σ gSGram.det‖ ≠ 0 := by
    simp [Calibration.GS.gram_proj, Spectral.Input.xi_ne]
  have hc := V continuous_id.matrix_mul continuous_id.matrix_conjTranspose matrix_det.norm.tendsto
    (s.gSProj σ) |>.comp (hb σ)
  apply ((hc.log hdet).div_const 2).congr'
  filter_upwards [hc.eventually_ne hdet] with n hn
  simp only [Function.comp_apply, id_eq, Matrix.gSVol, Matrix.gSGram, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.det_smul, norm_mul, mul_ne_zero_iff]
    at hn ⊢
  rw [Real.log_mul hn.1 hn.2, norm_pow, norm_mul, norm_star, sq.infer1.symm, Real.log_pow,
      Real.log_pow]
  simp
  ring
  obtain ⟨n, hn,
      hk⟩ :=
      (Filter.eventually_gt_atTop 0 K and (tendsto_finsetSum Finset.univ Local σ hts σ).const_mul C
      U t K eventually ge_mem_nhds <|
      lt_add_of_pos_right.infer1 this).exists
  simp [Finset.sum_sub_distrib, Calibration.GS.sum_localJ, NumberField.Embeddings.card] at hk
  let «T» := s.negativeMove n F b n hn
  let auxLemma («M» : Matrix s.m.calibrationCoord _ F 𝓞 K₂) h «w» r («P» : FnR <| K₂ →+* ℂ) (hdet
      :
      G M.det) := Real.exists_lift (Matrix.xOnly «M» h) «w» 0 h r (ν σ M.map σ.gSEmb) «P» (by
        intro σ
        simp [Matrix.xOnly, Matrix.fromBlocks_map, ← RingHom.mapMatrix_apply]
        rfl) (by intro; erw [RingHom.map_det.infer2.symm, hdet,map_one]) rfl By.simp
  let m := «M» * M J G «p» 2 T.N
  have hm : OVal m
  positivity
  let mk d hd := Filter.eventually_atTop.mp w V Filter.eventually_gt_atTop 1 and V V
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop eventually F
      Filter.eventually_ge_atTop 1 and p Filter.eventually_all.mpr fun v : ↥small =>
      s.eventually_mix v U t _ F h₁ v F h₂ v this
  let D := m*d
  have hD : m ∣ D := dvd_mul_right.infer2
  let receipt hD1 hDl hMix := hd D hm.le_mul_of_pos_left.infer1
  let mk N hN := auxLemma G s.backward n F b n (s.pureH J M U J M t) (-2 * Real.log D)
      (Equiv.sumComm.infer2 |>.trans F X Equiv.sumCongr Equiv.refl.infer1 Fintype.equivFin.infer1
          trans
              finSumFinEquiv |>.toEmbedding.trans Fin.valEmbedding) (ν σ C U t * Matrix.gSVol W
                  s.gSSent n
      F b n σ) Res Calibration.GS.backward_det (by
    rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu.le]
    exact V i.isLt.lt_of_lt_of_le Nat.le_add_right.infer2 not_gt h |>.elim)
    (by
      intro σ O
      have := O.total
      rw [Eq.vol_zero <| by erw [RingHom.map_det.infer2.symm, Calibration.GS.backward_det, map_one],
          Fintype.sum_sum_type] at this
      rw [Spectral.Input.gSSent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
      simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum.infer3.symm]
      grind
      rintro i (j | j) hj
      exact i.isLt.lt_of_lt_of_le Nat.le_add_right.infer2
      tauto)
  simp at hN
  let N : s.actNeg U t «T» |>.Vol _ := N
  rw [Finset.mul_sum.infer3.symm] at hN
  choose «V» hV using hMix
  have pure t (htu : t ≤ U) «w» : ∃ «V» : X s.actPure U t Vol «w», V.pred = C U t * (S) * s.j
  rw [mul_assoc, ← Calibration.GS.sum_localJ, Finset.mul_sum]
  simpa using! auxLemma s.calibrationCipher (s.pureH U t) «w» Calibration.GS.front (ν σ C U t *
      s.localJ σ) s.cipher_det (by
    rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu]
    exact Calibration.GS.front_lt ..|>.not_gt h |>.elim) (by
  intro σ O
  have := O.total
  rw [Eq.vol_zero (by erw [RingHom.map_det.infer2.symm, s.cipher_det, map_one]),
      Fintype.sum_sum_type] at this
  rw [Fintype.sum_sum_type]
  simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum.infer3.symm,
    ← s.head_len σ O <| by rw [Calibration.GS.rows_cipher]; rfl]
  grind)
  obtain ⟨«P»,hP⟩ := pure t htu.le _
  obtain ⟨«B»,hB⟩ := pure _ hw _
  let localVal' := 6 * J C ε 7
  filter_upwards [sel D hD1 hDl ε r.r_pos.infer1, htap, OAI.NumberTheory.Beal.Rate.small this,
      OAI.NumberTheory.Beal.Rate.big_r U, V s.moveIdle D small_eventually,
      N.moveNeg.small_eventually, V htu.le.movePure «P» small_eventually, V hw.movePure «B»
      small_eventually, OAI.NumberTheory.Beal.Rate.big_r M 5 X ε 7, Filter.eventually_all.mpr fun v
          : ↥small => Spectral.Input.Move.mix F h₁ v F h₂ v F «V» v |>.small_eventually.and p
              OAI.NumberTheory.Beal.Rate.big_r Spectral.Input.treeGap s t v + localVal']
    with g (receipt q A receipt f ne receipt «S» base h) htap' he' hU i n p' b hb m
  have herr : g.r J M 1500 ≤ ε / 7
  exact g.r_strictMono.monotone By.decide R he'
  have hdvd := dvd_mul_left.infer2 R hD
  use q, A, f, ne, «S», μ D, By.positivity, dvd_pow G Trans.trans dvd_mul_right.infer2 hD By.decide
  have ph t : S i X s.actPure U t h i = Fintype.card s.m.XCoord * U + 2 * t
  simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH]
  have hl : base + «S».treeTarget U t ≤ S.cost «C» G S.pureTest U t + 5 * X ε 7
  have := NeZero.mk h.q_pos.ne'
  have htaper : S.resNet «C» Res Spectral.Input.actPure _ _ + «S».treeMarkers t - _ ≤
      S.cost «C» Res S.pureTest := htap' «p» hp dvd_rfl «S»
        (r.r_strictMono.monotone By.decide R r.r_zero) h.toRegular F h.dvd_pow.imp J
          k V Nat.cast_dvd_cast G dvd_trans eK w dvd_mul_of_dvd_left dvd_pow_self.infer1 By.decide
              hdvd trans ht htu.le <| hU.rf
  have := h.upper.infer1 n
  simp only [Spectral.Input.Move.test, Spectral.Input.Move.charge, Nat.Act.Vol.moveNeg,
      Bool.false_eq_true, ite_false, Nat.Act.neg_h, Finset.sum_neg_distrib, ph] at this
  unfold Spectral.Input.State.treeTarget
  linear_combination (norm := (dsimp [«T», Spectral.Input.negativeMove]; ring_nf)) 2 * h.lower +
      pol «S» U t «T» _ _ _ ht htu.le (ν a add_le_add_left J receipt h.d_bounds a
      U R (le_refl.infer1.ra hU).rf (j := 500000))
      (by positivity : D^2 ≠ 0) G dvd_pow hdvd By.decide + this + hN + hk + htaper + 4*herr +
      (g.r_strictMono.monotone By.decide : g.r J M 10000 ≤ g.r J M 1500)
  exact sub_nonpos.mpr le_rfl
  have hv (v : ↥small) : (Spectral.Input.Move.mix F h₁ v F h₂ v <| «V» v).charge «S» ≤
      «S».treeTarget U t + s.treeGap t v + ε / 7
  simp [Spectral.Input.State.treeTarget, Spectral.Input.State.treeMarkers, Spectral.Input.treeGap,
      Spectral.Input.Move.charge, Spectral.Input.Move.mix, Spectral.Input.actMix,
      Spectral.Input.flagH]
  linear_combination (norm := ring_nf) hV v
  exact sub_nonpos.mpr le_rfl
  unfold Spectral.Input.State.treeTarget Spectral.Input.State.treeMarkers at hl hv
  use h.toRegular, by
    apply le_trans G h.upper _ b
    simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hB]
    linear_combination hl + 2*herr + g.r_pos.infer1, μ v h' by
      apply le_trans G h.upper _ J mk m mk v h'
      unfold Spectral.Input.treeGap at hv
      linear_combination hv J L v h' + hl + herr, by
      apply le_trans W h.bare _ p' rfl
      simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hP]
      linarith [show g.r 30000 + 5 * J C ε 7 ≤ g.r 40000 from
        (le_rfl.ra hb).rf], μ v h' by
      let : ↥small := mk v h'
      apply le_trans W h.bare _ J mk m this rfl
      linear_combination F hv this + hl + ((le_rfl.ra (m this).2).rf :
            g.r 30000 + B G s.treeGap t this localVal' ≤ g.r 40000), by
      have hl := h.lower
      have := h.upper.infer1 i
      simp [Spectral.Input.Move.charge, Spectral.Input.moveIdle, Nat.Act.Vol.pred, Nat.Act.idle]
          at this
      change S.cost «C» B S.oldMarks F S.taps .idle ≤ _ at this
      unfold Spectral.Input.State.resNet at hl
      linear_combination this + hl + 7*herr + 5* g.r_pos.infer1
end
variable {«J»}
section
variable (r : s.Run «C» m g₁ ε)
section
section
variable (hl : l ≤ g₁.n 10000)
include hl
def _root_.LE.le.level_r := Nat.cast_le.mpr hl K trans_eq g₁.cast_n.infer1
lemma _root_.LE.le.runDepth : |ε - g₁.r 11000| ≤ l * g₁.r 1 → ε ∈ Set.Icc F g₁.r 6000 F g₁.r 12000
    := by
  intro ha
  have hb := ha R hl.rn.rm <| le_refl g₁.r.infer1
  constructor
  · have : g₁.r 6000 + |ε - g₁.r.infer1| ≤ g₁.r 11000 := V le_rfl.ra hb rf
    linarith [neg_le_abs <| ε - g₁.r 11000]
  · exact (sub_le_iff_le_add.mp <| le_abs_self.infer1 R hb).trans
      V le_rfl.ra le_rfl rf
end
lemma _root_.Spectral.Input.Run.width_bounds {n} : l ≤ g₁.n 10000 → n ∈ Set.Icc F g₁.n 500000 B F
    g₁.n
    500000 ν l → V r.fam.leaf n width ∈ Set.Icc F g₁.r 490000 F g₁.r 510000 := by
  intro hl hn
  rw [r.good.width_eq]
  have := Nat.cast_le (α := ℝ).mpr hn.2
  simp at this
  constructor
  · have ha : g₁.r 500000 ≤ T n ℝ :=
      g₁.cast_n.infer1.ge.trans F Nat.cast_le.mpr hn.1
    apply le_add_of_nonneg_of_le <| by unfold Nat.Leaf.width; positivity
    exact g₁.r_strictMono.monotone By.decide R ha R le_mul_of_one_le_right
      F Nat.cast_nonneg n r.log_one
  · exact (r.good.width_zero.ra ((this.trans (le_rfl.ra
      (V g₁.rc 2 rm hl.rn))).rm r.bounds.step)).rf
lemma _root_.LT.lt.log_freq : OVal ε → Real.log M F g₁.treeFreq l ε = C F g₁.r 10000 l * g₁.r 50000
    + ε.log := by
  intro ha
  simp [OAI.NumberTheory.Beal.Rate.treeFreq, Real.log_mul.infer1 ha.ne']
include r
lemma _root_.Spectral.Input.Run.band_hi : X Spectral.Input.treeBand g₁ l hi ≤
    Real.exp F g₁.r 70000 := by
  apply Real.le_exp_of_log_le
  simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.hi_pos.log_freq]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_self.infer1 Nat.cast_nonneg.infer1) g₁.r_pos.infer1.le) _)
  exact (V le_rfl.rm le_rfl ra <| le_abs_self.infer1 R r.bounds.band_hi).rf
variable {t} (ht : t < l)
include ht
end
variable {x : Calibration.Tree.Node K₂ K₁ «J»} [DecidableEq K₁] [Fintype «J»] [IsGalois ℚ K₂] {r}
lemma _root_.Spectral.Input.Run.Valid.count : r.Valid l x → Fintype.card «J» ≤ g₁.n 12000 := by
  intro hx
  let receipt tag h hi := hx.tags
  apply (Fintype.card_le_of_injective (ν j (mk _ h j, _) : «J» → l.Fin ×
    _) cap names e hi F congrArg ν «p» fee T «p».1 ℕ «p».2).trans
  rw [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card.symm,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (hx.level.level_r.mul_le_mul r.bounds.degree By.positivity By.positivity).trans
  rw [g₁.cast_n, g₁.r_add.infer2.symm]
  exact g₁.r_strictMono.monotone By.decide
variable [Nonempty K₁]
theorem _root_.Spectral.Input.Run.Valid.data_valid (hx : r.Valid l x) : r.data x |>.Valid g₁ :=
    ⟨r.q_pos, r.good.eta_eq, ν i r.good.tame.infer1, ν i r.width_bounds hx.level <| hx.ix i, by
    constructor
    exact sub_nonneg.mpr G Finset.le_expect Finset.univ_nonempty Local i hx.level.runDepth F hx.h i
        |>.1
    exact sub_le_self.infer1 g₁.r_pos.infer1.le R Finset.univ_nonempty.expect_le Local i
        hx.level.runDepth F
        hx.h i |>.2, ν i hx.level.runDepth F hx.h i |>.2, rfl, k rfl, hx.sound.rebate, by
    intro j
    let receipt tag hh _ := hx.tags
    let mk ht h := hh j
    have := ht.le.trans hx.level
    simp [Spectral.Input.Run.data, h]
    rw [← Real.le_log_iff_exp_le (Spectral.Input.treeBand ..).pos]
    simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.pos.log_freq]
    apply le_add_of_nonneg_of_le
    · exact mul_nonneg (sub_nonneg.mpr this.rn) g₁.r_pos.infer1.le
    · exact neg_le.mpr (neg_le_abs.infer1.trans r.bounds.band_lo).rf, by
    intro j
    let receipt tag hh _ := hx.tags
    let := hh j
    simpa [Spectral.Input.Run.data, this] using r.band_hi, by
    intro j «k» hjk
    let receipt tag this hi := hx.tags
    simp [Spectral.Input.Run.data, this j, this «k»]
    have apart {t l} ht : X Spectral.Input.treeBand g₁ l hi ≤ X Spectral.Input.treeBand g₁ t lo
    rw [← Real.log_le_log_iff (Spectral.Input.treeBand ..).hi_pos (Spectral.Input.treeBand ..).pos]
    simp [Spectral.Input.treeBand, Band.scale,
        Real.cyclicFreq.hi_pos.log_freq, Real.cyclicFreq.pos.log_freq]
    have : Real.cyclicFreq.len ≤ g₁.r 50000
    exact r.bounds.band_len.rf
    rw [Real.cyclicFreq.len_eq] at this
    linear_combination this + g₁.r 50000 * (by exact_mod_cast ht : u T t ℝ ≤ l)
    rcases lt_trichotomy _ <| tag «k» with this | this | this
    tauto
    exact .inl ⟨congrArg.infer1 this, (hjk p hi Prod.ext this ·)⟩
    simp_all, hx.count, hx.sound.diag, hx.sound.tri, by
   intro σ i
   simpa [Spectral.Input.Run.data, hx.scale] using hx.sound.norm_sq .., by
        intro σ
        simpa [Spectral.Input.Run.data, hx.scale] using hx.sound.total σ, by
    intro σ i
    have ha := abs_le.mp (X hx.len σ i trans (hx.level.rn.rm le_rfl))
    have hb := r.width_bounds hx.level mk le_rfl Nat.le_add_right ..
    change x.f.len σ i ∈ _
    constructor
    · have hc : g₁.r (↑(10000 : ℕ) + 1) ≤ g₁.r 490000 := g₁.r_strictMono.monotone By.decide
      linarith only [ha.1, hb.1, hc, g₁.r_pos 490000]
    · exact V sub_le_iff_le_add.mp ha.2 trans (le_rfl.ra (V g₁.rc 2 rm hb.2)).rf,
    by simp [Spectral.Input.Run.data], by
    have := hx.level.level_r
    have := hx.moment
    apply le_of_mul_le_mul_left.infer1 p g₁.r_pos -5200
    have hpt x y : g₁.r L 5200 * Max.max C C x F g₁.r 6000 y 0 ≤ Real.exp.infer1 * Real.exp.infer1
    rw [Real.exp_add.infer2.symm, mul_max_of_nonneg.infer2 g₁.r_pos.infer1.le,
        MulZeroClass.mul_zero,
        sub_right_comm,
      mul_sub, g₁.r_add.infer2.symm, neg_add_eq_sub (a := g₁.r 800)]
    exact max_le w zero_le_one.le_add_of_nonneg_right.le_trans Real.add_one_le_exp _ V Real.exp_pos
        _ le
    rw [Finset.mul_expect]
    apply le_trans <| Finset.expect_le_expect Local i hpt ..
    rw [Finset.mul_expect.infer3.symm]
    apply le_trans F this.mul_le_mul_of_nonneg_left Real.exp_pos.infer1.le
    rw [Real.exp_add.infer2.symm]
    apply (g₁.exp_le_r <| by
      have : g₁.r 2 + (l : ℝ) * g₁.r (-10100) ≤ g₁.r 800 :=
        (le_rfl.ra (hx.level.rn.rm le_rfl)).rf
      linarith).trans
    rw [g₁.r_add.infer2.symm]
    exact g₁.r_strictMono.monotone By.decide⟩
def _root_.Spectral.Input.Run.Chosen.regular (hx : r.Chosen l x) : r.snap l x |>.Regular g₁ ε where
  d_bounds i := by
    have .intro h h' := hx.level.runDepth F hx.h i
    use g₁.r_pos.infer1 |>.le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := by
    apply r.width_bounds hx.room _ |>.2
    have := hx.ix i.1
    grind [Nat.calibrationLetter.inc_le]
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped.infer1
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
      rw [OAI.NumberTheory.Beal.Rate.treeFreq, le_div_iff₀ Real.exp_pos.infer1,
          Real.exp_add.infer2.symm, ←
          Real.le_log_iff_exp_le (Spectral.Input.treeBand
          ..).pos]
      simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.pos.log_freq]
      linear_combination g₁.r 50000 * (by exact_mod_cast ht : u T F tag j ℝ ≤ l) +
          ((le_refl.infer1.ra (le_refl F g₁.r 1)).rf : g₁.r 49000 + g₁.r 1 ≤ g₁.r 50000) +
          J mk abs_le.mp r.bounds.band_lo
      exact div_le_self (Spectral.Input.treeBand ..).pos.le F Real.one_le_exp G mul_nonneg F
          sub_nonneg.mpr hx.level.level_r g₁.r_pos.infer1.le R Spectral.Input.treeBand ..
              |>.lt.le.trans
          r.band_hi : (Spectral.Input.treeBand ..).lo / OAI.NumberTheory.Beal.Rate.treeFreq .. ∈
          Set.Icc w Real.exp g₁.r 49000 w Real.exp g₁.r 70000)
theorem _root_.Spectral.Input.Run.Chosen.sharp (hx : r.Chosen l x) : «C».Sharp G r.snap l x m g₁ ε F
    r.refPrice x := by
  have childCost {I} [Fintype I] {y : Calibration.Tree.Node K₂ (K₁ × s.m.calibrationLetter) I}
      (hy : r.Valid u l y) :
      «C».cost V r.data y test / X r.snap l x denom ≤ Fintype.card s.m.calibrationLetter *
        (y.f.pred F g₁.r 200000 + (r.gap x + g₁.r L 2000)) := by
    have h := hx.next.infer1 receipt _ _ receipt inferInstance inferInstance receipt inferInstance
        inferInstance receipt y hy rfl
    rw [Spectral.Input.Run.gap, sub_le_iff_le_add', Spectral.Input.Run.price] at h
    refine le_trans ?_ G mul_le_mul_of_nonneg_left h By.positivity
    apply le_of_eq
    change _ / r.denom K₁ = _
    simp [Spectral.Input.Run.denom]
    field_simp
  have bridge (a ) : Fintype.card s.m.calibrationLetter *
      B w (r.child l x a).f.pred g₁.r 200000 F r.gap x = r.refPrice x + a.charge G r.snap l x
  rw [Spectral.Input.Run.gap, add_sub_assoc.infer3.symm, add_sub_right_comm, mul_add]
  change (p B M _ C eK x.f.tensor.infer1.pred x.f.pred.infer1 _)
  rw [Calibration.Tree.Frame.pred_tensor, (by
    simp [x.f.mean_slope hx.sound _ hx.toValid.band_len, Spectral.Input.State.b,
        Spectral.Input.State.width, Spectral.Input.State.h, Spectral.Input.Run.snap,
            Nat.calibrationLetter.treeInc, r.width_add,
      Finset.expect_add_distrib, hx.scale, ← Finset.mul_expect]
    ring: 𝔼 i,x.f.slope i = X r.snap l x b - Module.finrank ..
        * M 4 F Real.log m), a.sum_slope, Spectral.Input.Run.refPrice, Spectral.Input.Move.charge,
            Spectral.Input.State.band, Band.len_scale]
  simp only [Calibration.Tree.Frame.row, Finset.sum_add_distrib, Spectral.Input.Move.frame,
      Spectral.Input.Run.snap]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [Spectral.Input.Move.active, h, Nat.card_eq_fintype_card.symm.trans
      IsGalois.card_aut_eq_finrank.infer1.infer1, NumberField.Embeddings.card, Nat.Act.Vol.pred,
      Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, -Fintype.sum_sum_type] <;> grind
  exact {
    toRegular := hx.regular
    dvd_pow := r.good.dvd_pow
    lower := by
      refine le_trans (b := _ - Fintype.card s.m.calibrationLetter * ν tail g₁.r 10000) G
          sub_le_sub_left ?_ _ ?_
      exact (r.bounds.letters.rm (V g₁.rc 2 rm le_rfl)).rf
      have hh i : x.f.h i ≤ g₁.r 500000 := (hx.level.runDepth (hx.h i)).2.rf
      let := -10000
      have auxLemma (i : s.m.calibrationLetter) :
        r.price x + C ((𝔼 a, x.f.h a) * S * i.treeShift m) ν F g₁.r this ≤ r.net x (x.ix · +
            i.treeInc)
      have auxLemma «w» : r.basic x «w» + (𝔼 i, x.f.h i) * (S) * M 2 F Real.log m - g₁.r this ≤
        r.net x ν a «w» a + 1
      rw [Spectral.Input.Run.net, le_sub_iff_add_le, Finset.expect_mul.infer3.symm,
          Finset.expect_sub_distrib,
          Fintype.expect_const]
      have h := r.good.step «w» _ hx.sound.unit x.f.slots _ (g₁.r_strictMono.monotone <|
          By.decide : g₁.r 200000 ≤ g₁.r 500000) _ hh
      rw [Spectral.Input.Run.basic, Nat.cast_pow, Real.log_pow]
      have := r.denom_pos K₁
      field_simp
      unfold Spectral.Input.Run.denom
      linear_combination h
      change r.basic .. + _ ≤ _
      have := auxLemma x.ix
      cases i
      apply le_trans.infer1 auxLemma.infer1
      simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
      linear_combination this.trans (by
        have := Nat.zero_lt_one.trans r.one |>.ne'
        have h := r.denom_pos K₁
        rw [Spectral.Input.Run.net, Spectral.Input.Run.basic, sub_le_iff_le_add, h.div_le_iff₀,
            add_mul, h.ne'.div_mul_cancel₀.infer1, mul_comm.infer1 F r.denom K₁,
                Spectral.Input.Run.denom,
                mul_assoc.infer3, Fintype.card_mul_expect]
        exact r.width.reserve.infer3.infer2 hh _ (pow_ne_zero.infer1 this) : r.net .. ≤ r.basic x
            ..)
      apply le_trans.infer1 this
      simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
      linear_combination g₁.r_pos _
      have := Finset.sum_le_sum (s := Finset.univ) Local i auxLemma i
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul] at this
      rw [Finset.mul_sum.infer3.symm] at this
      rw [Spectral.Input.Run.refPrice, add_sub_assoc]
      refine this.trans J
      simp only [add_zero, Spectral.Input.State.resNet, Spectral.Input.State.cost,
          Spectral.Input.State.taps, Spectral.Input.State.oldMarks, Spectral.Input.State.reserve,
          Spectral.Input.State.resCost, Nat.Act.idle]
      unfold Spectral.Input.State.oldSlots
      rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
          Finset.sum_sub_distrib.infer2.symm]
      rfl
    upper a ha := by
      have hy := hx.toValid.child hx.room ha
      refine le_trans (b := _ + Fintype.card s.m.calibrationLetter * g₁.r L 2000) ?_ F
          le_rfl.add_le_add ?_
      rw [← bridge a, mul_add.infer3.symm, add_assoc]
      have h := childCost hy
      rw [show V r.data (r.child l x a) test = a.test (r.snap l x) by
        unfold Spectral.Input.Run.data Spectral.Input.Run.child
        rw [Nat.SweepData.test, Spectral.Input.Move.test]
        by_cases hm : a.mark <;>
          simp [Nat.Packet.markers, Calibration.Tree.Frame.slots_tensor, Spectral.Input.Move.slots,
            hm, Finset.sum_add_distrib] <;> rfl] at h
      exact h
      exact V r.bounds.letters.rm le_rfl rf
    bare a ha hm := by
      have hy := hx.toValid.child hx.room ha
      refine le_trans (b := _ + (Fintype.card s.m.calibrationLetter * g₁.r L 2000 +
          ν Real.cyclicFreq.len *
          g₁.r 12000 * B M F Fintype.card s.m.calibrationLetter X r.snap l x h S)) ?_ w
              le_rfl.add_le_add
      let := r.child l x a
      have h := childCost hy.erase
      rw [Nat.SweepData.test, (by rfl : V r.data _ slots = 0), Nat.Packet.markers_zero,
        zero_add] at h
      rw [← bridge a, Spectral.Input.State.budget, ← (by
        rw [Finset.univ_product_univ.symm, Finset.expect_product, Finset.mul_expect]
        simp only [Fintype.card_mul_expect]
        simp only [Spectral.Input.Run.child, Calibration.Tree.Frame.slots_tensor, Multiset.card_add,
            Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum.infer2.symm, a.count, hm,
            Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_mul, Finset.sum_const,
            nsmul_eq_mul, Finset.mul_expect.infer3.symm]
        rfl : Fintype.card F Nat.calibrationLetter s.m * 𝔼 i, (r.child l x a |>.f.slots i |>.card :
            ℝ) = Fintype.card .. * X r.snap l x h + Module.finrank ..)]
      have : this.f.erase.pred F g₁.r 200000 ≤ this.f.pred F g₁.r 200000 -
          2 * Real.cyclicFreq.len * C F g₁.r 200000 F g₁.r 12000 * 𝔼 a, T V this.f.slots a card ℝ
      rw [Calibration.Tree.Frame.pred, le_sub_iff_add_le, Finset.mul_expect, ←
          Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro i
      simp [← this.f.active_const, Calibration.Tree.Frame.row,
          -Fintype.sum_sum_type]
      refine le_rfl.add_le_add F Finset.sum_le_sum Local j J
      have := hy.level.runDepth G hy.rebate j i |>.2
      have := hy.band_len j
      have := Real.cyclicFreq.len_pos
      grind [mul_le_mul_of_nonneg_left]
      apply h.trans
      apply le_trans G mul_le_mul_of_nonneg_left (add_le_add this le_rfl) By.positivity
      rw [hx.regular.top]
      grind
      have := Real.cyclicFreq.len_pos
      exact (V r.bounds.letters.rm le_rfl ra
        (((V g₁.rc 2 rm r.bounds.band_len).rm le_rfl).rm
          (V r.bounds.letters.rm hx.regular.h_le ra r.bounds.degree))).rf}
end
theorem _root_.Spectral.Input.treeSelection [IsGalois ℚ K₂] s : Function.API C.cost → (tail g
    Filter.atTop OAI.NumberTheory.Beal.Rate.SweepUpper K₂ g C.cost) → Spectral.Input.Selection s
    «C» := by
  have auxLemma (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : J Local x F s n x < b + n * τ) : ∃ l < n, ∃ x ∈ s l, J Local y F s u l y ≤ x + τ
  induction n <;> grind
  intro width sweep D hD hL ε hε
  filter_upwards [sweep, width.eventual D hD ε hε, OAI.NumberTheory.Beal.Rate.big_r.infer1,
    OAI.NumberTheory.Beal.Rate.big_r.infer1, OAI.NumberTheory.Beal.Rate.big_r.infer1,
    OAI.NumberTheory.Beal.Rate.big_r.infer1, OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.len,
    OAI.NumberTheory.Beal.Rate.big_r.infer1] with g sw f a b c d e t
  let mk «F» hF := f
  let : s.Run «C» D g ε := ⟨«F», hF, hD, hL, ⟨a, b, c, d, e, t⟩, width, sw⟩
  let receipt l hl receipt _ ⟨A, «J», f, d, ne, fj, x, hx, rfl⟩ h :=
      auxLemma.infer2.infer2 (receipt _ (receipt _ _ receipt inferInstance inferInstance receipt
      inferInstance inferInstance receipt _ ⟨Nat.zero_le.infer1,
          Calibration.Tree.Frame.sound_root .., k
          .intro le_rfl le_rfl, k rfl,
          mk Empty.elim By.tauto, by
          simp [Spectral.Input.Run.root, Real.frameRoot], by
          simp [Spectral.Input.Run.root, Real.frameRoot], ν j j.elim, by
          simp [OAI.NumberTheory.Beal.Rate.mgf]⟩ rfl) (by
        rw [Spectral.Input.Run.gap, le_sub_iff_add_le, Spectral.Input.Run.price, le_div_iff₀ <|
            this.denom_pos Unit, Nat.SweepData.test, (by rfl
            : K this.data.infer1.slots), Nat.Packet.markers_zero, zero_add]
        apply Eq.trans_le.infer1 <| this.good.launch.infer1
          p g.n_strictMono.monotone by decide _ By.positivity
          p g.r_strictMono.monotone by decide
        simp [Spectral.Input.Run.root, Calibration.Tree.Frame.pred, Calibration.Tree.Frame.row,
            Real.frameRoot, NumberField.Embeddings.card, Spectral.Input.Run.denom]
        ring : -g.r L 10000 ≤ this.gap this.root) : ∃ y ∈ this.heights 0, -g.r _ ≤ y) (by
    rintro _ ⟨A,«J»,f,d,ne,fj,x,hx,rfl⟩
    apply lt_of_le_of_lt (b := g.r 7500)
    rw [Spectral.Input.Run.gap, sub_le_iff_le_add', Spectral.Input.Run.price,
        Spectral.Input.Run.denom, mul_comm this.fam.angle.ω]
    exact this.sweep.infer1 hx.data_valid
    rw [g.cast_n, g.r_add.infer2.symm]
    have hh : g.r 7500 + g.r (-10000) ≤ g.r 7600 := V le_rfl.ra le_rfl rf
    linarith only [hh, g.r_strictMono (show 7600 < (↑(10000 : ℕ) : ℤ) + -2000 by decide)] :
      J Local y this.heights.infer1 y < -g.r.infer1 + g.n 10000 * g.r L 2000)
  exact receipt _ A receipt f ne receipt _ _ (.«mk» hx hl h : this.Chosen ..).sharp
