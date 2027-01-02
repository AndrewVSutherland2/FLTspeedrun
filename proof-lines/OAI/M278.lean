-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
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
variable {K} [Field K] [NumberField K] {A A' J₁ J'}
structure _root_.Calibration.Tree.Frame K [Field K] [NumberField K] (A J₁ : Type) where
  mat : Matrix A A <| 𝓞 K
  (h scale : FnR A)
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J₁ → Calibration.Rebate K A
section
variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
  (x : Calibration.Tree.Frame K A J₁) (y : Calibration.Tree.Frame K A' J')
structure _root_.Calibration.Tree.Frame.Sound where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq :
    ∀ σ a,
        ∑ b, ‖(x.lo σ * x.mat.map (σ ·)) a b‖ ^ 2 * Real.exp (2 * x.scale b) ≤
          Real.exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, x.reb j |>.Valid x.mat x.h
def _root_.Calibration.Tree.Frame.passive : Slot K → Calibration.Rebate K A := fun z =>
  .mk z .univ x.h 1 x.mat x.mat⁻¹
def _root_.Calibration.Tree.Frame.tensorReb :
    Calibration.Rebate K A → Calibration.Rebate K A' → Calibration.Rebate K (A × A') :=
  fun l r =>
  .mk l.slot (l.active ×ˢ r.active) (fun a => l.f a.1 + r.f a.2) (l.F ⊗ₖ r.F) (l.C ⊗ₖ r.C)
      <| l.D ⊗ₖ r.D
def _root_.Calibration.Tree.Frame.tensor : Calibration.Tree.Frame K (A × A') <| J₁ ⊕ J' :=
  ⟨x.mat ⊗ₖ y.mat, fun a => x.h a.1 + y.h a.2, fun a => x.scale a.1 + y.scale a.2, fun σ a =>
    x.len σ a.1 + y.len σ a.2, fun σ => x.lo σ ⊗ₖ y.lo σ, fun a => x.rank a.1 + y.rank a.2,
    Sum.elim (fun j => Calibration.Tree.Frame.tensorReb (x.reb j) <| y.passive (x.reb j).slot)
      fun j => Calibration.Tree.Frame.tensorReb (x.passive (y.reb j).slot) <| y.reb j⟩
variable {x y}
theorem _root_.Calibration.Tree.Frame.Sound.sound_tensor (hx : x.Sound) (hy : y.Sound) :
    x.tensor y |>.Sound := by
  constructor
  exact Matrix.IsUnit.kronecker hx.unit hy.unit
  simp [Calibration.Tree.Frame.tensor, hx.diag, hy.diag]
  rintro σ _ _ h
  simp [Calibration.Tree.Frame.tensor] at h ⊢
  have := hx.tri
  have := hy.tri
  grind
  intro σ ⟨a, a'⟩
  simp [Calibration.Tree.Frame.tensor,
    (by ext
        simp : (x.mat ⊗ₖ y.mat).map (σ ·) = x.mat.map (σ ·) ⊗ₖ y.mat.map (σ ·)),
    ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type, mul_add,
    Real.exp_add]
  refine
    le_trans (le_of_eq ?_) <|
      mul_le_mul hx.norm_sq.infer2 hy.norm_sq.infer2 (by positivity) Real.exp_pos.infer1.le
  rw [Finset.sum_mul_sum]
  grind
  exact fun _ => by
    simp only [Calibration.Tree.Frame.tensor, Fintype.sum_prod_type, Finset.sum_add_distrib,
    hy.total, Finset.sum_const, Finset.smul_sum.symm, hx.total]
  have v {l r} :
    l.Valid x.mat x.h →
      r.Valid y.mat y.h →
        (Calibration.Tree.Frame.tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h :=
            fun hl hr => by
          constructor
          simp [Calibration.Tree.Frame.tensor, Calibration.Tree.Frame.tensorReb,
            ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
          simp [Calibration.Tree.Frame.tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv]
          all_goals
            rintro _ ha _ hab
            simp [Calibration.Tree.Frame.tensorReb] at hab ⊢
            let ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
          use hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2
          use hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2
          exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)
  rintro (j | j) <;>
    first
    | refine v (hx.rebate j) ?_
    | refine v ?_ (hy.rebate j)
  all_goals
    constructor
    exact one_mul.infer1
    apply Matrix.nonsing_inv_mul
    rw [Matrix.isUnit_iff_isUnit_det.infer1.symm]
    first
    | exact hx.unit
    | exact hy.unit
    all_goals simp [Calibration.Tree.Frame.passive, Matrix.one_apply]
variable [Fintype J₁] [Fintype J'] (x y)
def _root_.Calibration.Tree.Frame.slots (a : A) : Multiset <| Slot K :=
  ∑ j, if a ∈ (x.reb j).active then {x.reb j |>.slot} else 0
theorem _root_.Calibration.Tree.Frame.slots_tensor a :
    (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp [Calibration.Tree.Frame.slots, Calibration.Tree.Frame.tensor,
    Calibration.Tree.Frame.tensorReb, Calibration.Tree.Frame.passive]
variable (top)
def _root_.Calibration.Tree.Frame.row a :=
  x.h a * ∑ σ, x.len σ a +
    ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0
def _root_.Calibration.Tree.Frame.slope :=
  ∑ σ, x.len σ top - ∑ j, if top ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0
def _root_.Calibration.Tree.Frame.pred :=
  𝔼 a, x.row top a
theorem _root_.Calibration.Tree.Frame.pred_tensor [Nonempty A] :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      ∑ i, y.row top i + (𝔼 a, x.slope a) * ∑ i, y.h i + (𝔼 a, x.h a) * ∑ i, y.slope i := by
  have rt a :
    (x.tensor y).row top a =
      x.row.infer2 + y.row.infer2 + x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2
  simp [Calibration.Tree.Frame.row, Calibration.Tree.Frame.slope, Calibration.Tree.Frame.tensor,
    Finset.sum_add_distrib, Calibration.Tree.Frame.tensorReb, Calibration.Tree.Frame.passive]
  have shift p [Decidable p] b f h :
    (if p then b * (top - (f + h)) else 0) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * h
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
    (∑ j, if (top ∈ (x.reb j).active) then c else 0) = c * (x.slots top).card := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite, Multiset.card_zero,
    Nat.cast_sum, Finset.mul_sum]
  simp
theorem _root_.Calibration.Tree.Frame.mean_slope (hx : x.Sound) B
    (hb : ∀ j, (x.reb j).slot.band.len = B) :
    𝔼 a, x.slope a =
      Module.finrank ℚ K * 𝔼 a, x.scale a - 2 * B * 𝔼 a, ((x.slots a).card : ℝ) := by
  simp [Calibration.Tree.Frame.slope, hb, x.active_const, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Finset.expect_sum_comm, Fintype.expect_eq_sum_div_card, hx.total,
    Embeddings.card]
def _root_.Calibration.Tree.Frame.erase :=
  { x with reb := Empty.elim }
def _root_.Real.frameRoot (H w : ℝ) : Calibration.Tree.Frame K Unit Empty :=
  .mk 1 H w w (fun _ => 1) (fun _ => 0) Empty.elim
end
def _root_.Nat.calibrationLetter.treeInc : Nat.calibrationLetter m → ℕ :=
  Sum.elim (fun _ => 2) fun _ => 1
lemma _root_.Nat.calibrationLetter.inc_le (i : m.calibrationLetter) : i.treeInc ≤ 2 := by
  cases i <;> simp [Nat.calibrationLetter.treeInc]
def _root_.Nat.calibrationLetter.treeShift (D : ℕ) (i : Nat.calibrationLetter m) :=
  2 * (i.treeInc * Real.log D)
structure _root_.Spectral.Input.Move (s : Spectral.Input K) (D : ℕ) where
  act : s.m.Act K
  vol : act.Vol <| -2 * Real.log D
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j
variable {s₁ : Spectral.Input K} (s₂ : Spectral.Input K)
section
variable (a : s₁.Move m) (b)
def _root_.Spectral.Input.Move.active : Gal(K/ℚ) → Finset s₁.m.calibrationLetter := fun τ =>
  if a.mark then {.inl (.inl (s₁.slot τ))} else ∅
def _root_.Spectral.Input.Move.frame :
    Calibration.Tree.Frame K s₁.m.calibrationLetter Gal(K/ℚ) :=
  .mk a.act.mat a.act.h (Nat.calibrationLetter.treeShift m)
    (fun σ i => 4 * Real.log m + a.vol.len σ i) a.vol.lo a.vol.rank fun τ =>
    ⟨.mk τ b, a.active τ, a.t, a.act.mat⁻¹, 1, 1⟩
theorem _root_.Spectral.Input.Move.sound : a.frame b |>.Sound := by
  have sh (i : s₁.m.calibrationLetter) : i.treeShift m = 4 * _ + Real.logScale (-2 * Real.log m) i
  cases i <;>
      simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc, Real.logScale] <;>
    ring
  use a.unit, a.vol.diag, a.vol.tri
  intro σ i
  simpa only [Spectral.Input.Move.frame, sh, mul_add, Real.exp_add] using le_trans (by grind
      [Finset.mul_sum]) (mul_le_mul_of_nonneg_left
      a.vol.norm_sq.infer2 Real.exp_pos.infer1.le)
  simp [Spectral.Input.Move.frame, sh, Finset.sum_add_distrib, a.vol.total]
  intro
  simp [Spectral.Input.Move.frame]
  constructor
  exact Matrix.nonsing_inv_mul.infer1 (Matrix.isUnit_iff_isUnit_det _ a.unit)
  grind
  iterate 2 simp [Matrix.one_apply]
  intro i hi
  by_cases h : a.mark <;> simp [Spectral.Input.Move.active, h] at hi
  subst i
  apply a.cover h
theorem _root_.Spectral.Input.Move.slots i :
    (a.frame b).slots i = if a.mark then s₁.currentSlots b i else 0 := by
  by_cases h : a.mark <;>
    simp [Calibration.Tree.Frame.slots, Spectral.Input.Move.frame, Spectral.Input.Move.active, h,
      Spectral.Input.currentSlots]
  rw [Finset.sum_filter.infer3.symm]
  apply Eq.trans.infer1 Multiset.sum_map_singleton.infer1
  simp
  rfl
section
variable [IsGalois ℚ K]
theorem _root_.Spectral.Input.Move.count :
    ∑ i, ((a.frame b).slots i).card = if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Calibration.Tree.Frame.slots, Multiset.card_sum, apply_ite]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;>
    simp [Spectral.Input.Move.frame, Spectral.Input.Move.active, h,
      Nat.card_eq_fintype_card.symm.trans IsGalois.card_aut_eq_finrank.infer3]
end
structure _root_.Spectral.Input.Move.Small (g : OAI.NumberTheory.Beal.Rate) where
  h i : |a.act.h i| ≤ g.r 1
  len σ i : |4 * Real.log m + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1
theorem _root_.Spectral.Input.Move.small_eventually : ∀ᶠ g in Filter.atTop, a.Small g := by
  filter_upwards [Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |a.act.h ·|),
    Filter.eventually_all.mpr fun σ =>
      Filter.eventually_all.mpr (OAI.NumberTheory.Beal.Rate.big_r |_ + a.vol.len σ ·|),
    OAI.NumberTheory.Beal.Rate.big_r.infer1]
  tauto
def _root_.Spectral.Input.moveIdle : s₂.Move b :=
    ⟨.idle, Real.idleVol.infer1, Bool.false, 0, isUnit_one, by simp⟩
def _root_.Nat.Act.Vol.moveNeg {U t T} (v : (s₁.actNeg U t T).Vol (-2 * Real.log m)) :
    s₁.Move m := .mk _ v Bool.false 0 (Spectral.Input.neg_unit ..) (by simp)
def _root_.LE.le.movePure {U t} : t ≤ U → (s₁.actPure U t).Vol (-2 * Real.log m) → s₁.Move m :=
  fun htu v =>
  ⟨_, v, Bool.true, t, Spectral.Input.pure_unit ..,
    by
    rintro _ i ((j | j) | j) h
    assumption
    rfl
    refine False.elim <| h ?_
    simpa [Matrix.mul_apply, Spectral.Input.actPure, Matrix.xOnly, Matrix.one_apply] using
      congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul.infer1 (Matrix.isUnit_iff_isUnit_det _ (s₁.pure_unit U t)))⟩
def _root_.Spectral.Input.Move.mix {U t v} :
    0 ≤ t - (s₁.flag v).w / 2 →
      t + (s₁.flag v).w / 2 ≤ U → (s₁.actMix U t v).Vol (-2 * Real.log m) → s₁.Move m :=
  fun ht htu V =>
  .mk _ V Bool.true 0 (Nat.Act.mix_unit ..) fun _ _ j => s₁.mix_h_mem v ht htu j |>.1
end
structure _root_.Spectral.Input.Bounds (s : Spectral.Input K) (D : ℕ)
    (g : OAI.NumberTheory.Beal.Rate) where
  letters : Fintype.card s.m.calibrationLetter ≤ g.r 1
  degree : Module.finrank ℚ K ≤ g.r 1
  band_lo : |Real.cyclicFreq.lo.log| ≤ g.r 1
  band_hi : |Real.cyclicFreq.hi.log| ≤ g.r 1
  band_len : Real.cyclicFreq.len ≤ g.r 1
  step : Real.log D ≤ g.r 1
structure _root_.Spectral.Input.Run (s : Spectral.Input K) (C : WindowPrice.TestPrice K) D g
    ε where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ Real.log D
  bounds : s.Bounds D g
  width : Function.API C.cost
  sweep : g.SweepUpper K C.cost
  plan : FnN ℕ
def _root_.Spectral.Input.Run.replan {s : Spectral.Input K} {C : WindowPrice.TestPrice K} {D g ε}
    (r : s.Run C D g ε) (c : FnN ℕ) : s.Run C D g ε :=
  { r with plan := c }
structure _root_.Calibration.Tree.Node K [Field K] [NumberField K] A J₁ where
  f : Calibration.Tree.Frame K A J₁
  ix : A → ℕ
variable {C₁ ε₁} (g₂ : OAI.NumberTheory.Beal.Rate)
def _root_.Calibration.Tree.Node.erase :
    Calibration.Tree.Node K A₁ K₂ → Calibration.Tree.Node K A₁ Empty := fun x =>
  .mk x.f.erase x.ix
-- The plan of scales (`plan`, `treeOff`, `replan`) follows lean/ChoiceData.lean and
-- lean/ChoiceSelect.lean of FLT Short, edition Tuned; see the notice in OAI/M151.lean.
def _root_.OAI.NumberTheory.Beal.Rate.treeOff (c : FnN ℕ) (l : ℕ) :=
  g₂.r 16000 - (min (c l) (g₂.n 16000) : ℕ) * Real.log 2
lemma _root_.OAI.NumberTheory.Beal.Rate.treeOff_mem (c : FnN ℕ) (l : ℕ) :
    g₂.treeOff c l ∈ Set.Icc 0 (g₂.r 16000) := by
  have h : ((min (c l) (g₂.n 16000) : ℕ) : ℝ) ≤ g₂.r 16000 :=
    (Nat.cast_le.mpr (min_le_right ..)).trans_eq (g₂.cast_n _)
  have ht : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold OAI.NumberTheory.Beal.Rate.treeOff
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity) ht).trans h),
    sub_le_self _ (by positivity)⟩
def _root_.OAI.NumberTheory.Beal.Rate.treeFreq (c : FnN ℕ) (l : ℕ) :=
  Real.exp <| (g₂.r 10000 - l) * g₂.r 50000 + g₂.treeOff c l
def _root_.Spectral.Input.treeBand c l :=
  Real.cyclicFreq.scale (OAI.NumberTheory.Beal.Rate.treeFreq g₂ c l) Real.exp_pos.infer1
def _root_.OAI.NumberTheory.Beal.Rate.mgf [Fintype A₁] (h : FnR A₁) :=
  𝔼 i, Real.exp (g₂.r (-5200) * (𝔼 j, h j - h i))
variable [Fintype A₁]
section
variable (r : s₁.Run C₁ m g₁ ε₁) (l) [DecidableEq A₁] [Fintype K₂]
  (x : Calibration.Tree.Node K A₁ K₂)
def _root_.Spectral.Input.Run.root : Calibration.Tree.Node K Unit Empty :=
  ⟨Real.frameRoot (g₁.r 11000) (2 * (r.fam.leaf (g₁.n 500000)).width), fun _ => g₁.n 500000⟩
def _root_.Spectral.Input.Run.data : r.fam.q.SweepData K A₁ K₂ :=
  .mk (r.fam.packet x.ix) x.f.mat x.f.h (g₁.r 200000) x.f.slots x.f.reb x.f.len x.f.lo x.f.rank <|
    𝔼 a, x.f.h a - g₁.r 6000
def _root_.Spectral.Input.Run.denom (A : Type) [Fintype A] :=
  r.fam.angle.ω * r.fam.q * Fintype.card A
def _root_.Spectral.Input.Run.price :=
  C₁.cost (r.data x).test / r.denom A₁
def _root_.Spectral.Input.Run.gap :=
  r.price x - x.f.pred (g₁.r 200000)
structure _root_.Spectral.Input.Run.Valid where
  level : l ≤ g₁.n 10000
  sound : x.f.Sound
  ix a : x.ix a ∈ Set.Icc (g₁.n 500000) ((g₁.n 500000) + 2 * l)
  scale a : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags :
    ∃ tag : FnN K₂,
      (∀ j, tag j < l ∧ (x.f.reb j).slot.band = Spectral.Input.treeBand g₁ r.plan (tag j)) ∧
        Function.Injective fun j => (tag j, x.f.reb j |>.slot.σ)
  len σ a : |x.f.len σ a - 2 * (r.fam.leaf (g₁.n 500000)).width| ≤ l * g₁.r 1
  h a : |x.f.h a - g₁.r 11000| ≤ l * g₁.r 1
  rebate j a : |(x.f.reb j).f a - g₁.r 11000| ≤ l * g₁.r 1
  moment : g₁.mgf x.f.h ≤ Real.exp (l * (g₁.r <| -10100))
def _root_.Spectral.Input.Run.snap : s₁.State r.fam.q A₁ :=
  .mk (r.fam.packet fun i => x.ix i.1 + i.2.treeInc) x.f.mat x.f.h x.f.slots (g₁.treeFreq r.plan l)
    Real.exp_pos.infer1 <| g₁.r 200000
def _root_.Spectral.Input.Run.child (a : s₁.Move m) :
    Calibration.Tree.Node K (A₁ × s₁.m.calibrationLetter) <| K₂ ⊕ Gal(K/ℚ)
    where
  ix i := x.ix i.1 + i.2.treeInc
  f := x.f.tensor <| a.frame (r.snap l x).band
def _root_.Spectral.Input.Run.refPrice :=
  Fintype.card s₁.m.calibrationLetter * r.price x +
    (𝔼 j, x.f.h j) * Module.finrank ℚ K * ∑ i : s₁.m.calibrationLetter, i.treeShift m
def _root_.Spectral.Input.Run.heights :=
  {y |
    ∃ c A J,
        ∃ (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J) (x :
          Calibration.Tree.Node K A J), (r.replan c).Valid l x ∧ y = r.gap x}
structure _root_.Spectral.Input.Run.Chosen extends r.Valid l x where
  room : l < g₁.n 10000
  next y : y ∈ r.heights (l + 1) → y ≤ r.gap x + g₁.r (-2000)
end
variable {q} (S : s₁.State q A₁) (a₁ : s₁.Move m)
def _root_.Spectral.Input.Move.test :=
  (if a₁.mark then S.marks else S.oldMarks) + S.taps a₁.act
def _root_.Spectral.Input.Move.charge :=
  S.b * ∑ i, a₁.act.h i + a₁.vol.pred +
    if a₁.mark then
      2 * Module.finrank ℚ K * Real.cyclicFreq.len * (S.top - (𝔼 x, S.d x) - a₁.t)
    else 0
structure _root_.WindowPrice.TestPrice.Sharp C (D : ℕ) g ε base extends S.Regular g ε where
  dvd_pow : ∃ n, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D ^ 2) (g.r 500000)
  upper (a : s₁.Move D) :
    a.Small g → S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : s₁.Move D) :
    a.Small g →
      a.mark → S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000
end
variable {K} [Field K] [NumberField K] {s} {C : WindowPrice.TestPrice K} {ε A J l}
  (r : Spectral.Input.Run s C m g₁ ε) [Fintype A] [DecidableEq A] [Fintype J]
  (x : Calibration.Tree.Node K A J)
def _root_.Spectral.Input.Run.q_pos :=
  r.good.q_lo.lt_of_lt_of_le g₁.n_pos.infer1
lemma _root_.Spectral.Input.Run.denom_pos A [Fintype A] [Nonempty A] : 0 < r.denom A := mul_pos
    (r.fam.angle.omega_pos.mul_pos (Nat.cast_pos.mpr r.q_pos)) <| by positivity
lemma _root_.Spectral.Input.Run.width_add n k :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * Real.log m := by
  grind [r.good.width_eq]
section
variable (w)
def _root_.Spectral.Input.Run.basic :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g₁.r 200000) + P.taps x.f.mat x.f.h) / r.denom A
def _root_.Spectral.Input.Run.net :=
  let P := r.fam.packet w
  C.cost
        (P.markers x.f.slots (g₁.r 200000) + P.taps x.f.mat x.f.h +
          P.taps x.f.mat (g₁.r 500000) (m ^ 2)) /
      r.denom A -
    𝔼 a, (g₁.r 500000 - x.f.h a) * (Module.finrank ℚ K * Real.log (m ^ 2 :))
end
section
variable (hx : r.Valid l x) {r x}
def _root_.Spectral.Input.Run.Valid.band_len j :
    (x.f.reb j).slot.band.len = Real.cyclicFreq.len := by
  exact hx.tags.elim fun _ ⟨h, _⟩ =>
    (h j).2 ▸ Band.len_scale.infer3
end
variable {x₁ : Calibration.Tree.Node K A K₁} {r}
theorem _root_.Spectral.Input.Run.Valid.erase : r.Valid l x₁ → r.Valid l x₁.erase := fun hx =>
  {
    hx with
    sound :=
      .mk hx.sound.unit hx.sound.diag hx.sound.tri hx.sound.norm_sq hx.sound.total
        (Empty.elim ·)
    tags := ⟨Empty.elim, (Empty.elim ·), Function.injective_of_subsingleton.infer1⟩
    rebate := (Empty.elim ·) }
theorem _root_.Spectral.Input.Run.Valid.child [Fintype K₁] [Nonempty A] (hx : r.Valid l x₁)
    (hl : l < g₁.n 10000) {a} (ha : a.Small g₁) : r.Valid (l + 1) <| r.child l x₁ a := by
  have dv {x₁ y b} : |x₁ - b| ≤ l * g₁.r 1 → |y| ≤ g₁.r 1 → |x₁ + y - b| ≤ ↑(l + 1) * g₁.r 1
  grind
  refine
    .mk hl (hx.sound.sound_tensor a.sound.infer1) (fun i =>
      by
      have := hx.ix i.1
      grind [Spectral.Input.Run.child, Nat.calibrationLetter.inc_le]) ?_ ?_ (fun σ i =>
      dv hx.len.infer2 ha.len.infer2) (fun i => dv (hx.h i.1) (ha.h i.2)) ?_ ?_
  intro i
  simp [Spectral.Input.Run.child, Calibration.Tree.Frame.tensor, hx.scale, r.width_add, mul_add]
  rfl
  · let ⟨tag, hb, hi⟩ := hx.tags
    use Sum.elim tag l
    constructor
    rintro (j | j)
    exact ⟨by grind, hb.infer1.2⟩
    tauto
    rintro (j | j) (i | i) h
    tauto
    all_goals
      simp at h
      first
      | grind
      | tauto
  rintro (j | j) i
  exact dv hx.rebate.infer2 <| ha.h i.2
  exact dv (hx.h i.1) ha.rebate
  simp only [Spectral.Input.Run.child, Calibration.Tree.Frame.tensor, Spectral.Input.Move.frame]
  erw [(by
      unfold OAI.NumberTheory.Beal.Rate.mgf
      simp [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
        add_sub_add_comm.infer1, mul_add, Real.exp_add, ← Finset.mul_expect, Finset.expect_mul] :
      g₁.mgf _ = g₁.mgf x₁.f.h * g₁.mgf a.act.h),
    Nat.cast_add_one, add_mul, Real.exp_add]
  exact
    hx.moment.mul_le_mul
      (by
        have pt {x₁ y} :
          |x₁| ≤ g₁.r 1 →
            |y| ≤ g₁.r 1 →
              Real.exp (g₁.r (-5200) * (x₁ - y)) ≤ (g₁.r <| -10100) + 1 + g₁.r (-5200) * (x₁ - y)
        intro hx hy
        rw [add_right_comm, sub_le_iff_le_add.symm, sub_le_iff_le_add.symm]
        have ha : |g₁.r (-5200) * (x₁ - y)| ≤ g₁.r (-5100) := by
          rw [abs_mul, abs_of_pos g₁.r_pos.infer1]
          exact (le_rfl.rm g₁.r_pos.infer1.le (abs_sub.infer2 |>.trans (hx.ra hy))).rf' rfl
        apply (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
          (Trans.trans (ha.rf' rfl) g₁.r_zero))).2.trans
        rw [sq_abs.infer1.symm]
        apply le_trans (pow_le_pow_left₀ abs_nonneg.infer1 ha 2)
        rw [g₁.r_pow]
        exact g₁.rle rfl
        apply
          le_trans
            (Finset.expect_le_expect fun i _ =>
              pt
                (Trans.trans Finset.abs_expect_le.infer2
                  (Finset.univ_nonempty.expect_le fun i _ => ha.h i))
                (ha.h i))
        simp [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib]
        exact Real.add_one_le_exp.infer1)
      (Finset.expect_nonneg fun _ _ => Real.exp_pos.infer1 |>.le) Real.exp_pos.infer1.le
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
variable [Field K₁] [NumberField K₁] (s : Spectral.Input K₁)
section
variable {i j : Type*} [Fintype i] [Fintype j] (A₂ : Matrix i j ℂ)
def _root_.Matrix.gSGram :=
  A₂ * A₂ᴴ
def _root_.Matrix.gSVol [DecidableEq i] (A : Matrix i j ℂ) :=
  Real.log ‖A.gSGram.det‖ / 2
lemma _root_.Matrix.gram_mul {k} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    Matrix.gSGram (L * A) = L * A.gSGram * Lᴴ := by simp [Matrix.gSGram, Matrix.mul_assoc]
lemma _root_.Eq.vol_zero [DecidableEq i] {A : Matrix i ..} : A.det = 1 → A.gSVol = 0 :=
    fun h => by simp [Matrix.gSVol, Matrix.gSGram, h]
structure _root_.Function.Embedding.Orth (r : i ↪ ℕ) (A : Matrix i j ℂ) where
  pos : A.gSGram.PosDef
  L : Matrix i i ℂ
  diag x : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → Matrix.gSGram (L * A) x y = 0
lemma _root_.Calibration.GS.orth_exists {r} {A : Matrix i j ℂ} :
    A.gSGram.PosDef → Nonempty (Function.Embedding.Orth r A) := fun ha => by
      let := LinearOrder.lift' r r.injective
      let : LocallyFiniteOrderBot i := ⟨({y | y < ·}), ({y | y ≤ ·}), by simp, by simp⟩
      use ha, LDL.lowerInv ha, ?_, (LDL.isLowerTriangular_lowerInv ha ·), ?_
      intro x

      let := A.gSGramᵀ.toNormedAddCommGroup ha.transpose
      let := A.gSGramᵀ.toInnerProductSpace ha.transpose.posSemidef
      have := InnerProductSpace.gramSchmidt_def'' ℂ (Pi.basisFun ℂ i) x x
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero] at this
      simpa [LDL.lowerInv] using this.symm
      exact fun y hy => mul_eq_zero_of_right.infer1 <| LDL.isLowerTriangular_lowerInv ha
          (by simp_all)
      intro x y this
      simp [Matrix.gram_mul, ← LDL.diag_eq_lowerInv_conj, LDL.diag, this]
variable {r} {A : Matrix i j ℂ} (O : Function.Embedding.Orth r A)
def _root_.Function.Embedding.Orth.len x :=
  Real.log ‖Matrix.gSGram (O.L * A) x x‖ / 2
lemma _root_.Function.Embedding.Orth.det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift'.infer1 r.injective
  rw [det_of_isLowerTriangular.infer1 fun _ _ => O.tri]
  simp [O.diag]
lemma _root_.Function.Embedding.Orth.nz x : 0 < ‖Matrix.gSGram (O.L * A) x x‖ := by
  classical
  rw [Matrix.gram_mul]
  exact
    norm_pos_iff.mpr
      (O.pos.mul_mul_conjTranspose_same
          (vecMul_injective_of_isUnit (by simp [isUnit_iff_isUnit_det, O.det]))).diag_pos.ne'
lemma _root_.Function.Embedding.Orth.total [DecidableEq i] : ∑ x, O.len x = A.gSVol := by
  simp_rw [Function.Embedding.Orth.len, Finset.sum_div.infer3.symm, Matrix.gSVol, ←
    (by simp [Matrix.gram_mul, O.det] : (Matrix.gSGram (O.L * A)).det = A.gSGram.det)]
  let := LinearOrder.lift'.infer1 r.injective
  rw [det_of_isLowerTriangular Matrix.gSGram.infer1 fun _ _ h => O.off <| ne_of_lt h,
    norm_prod, Real.log_prod fun x _ => O.nz x]
lemma _root_.Function.Embedding.Orth.initial {k} [Fintype k] [DecidableEq k] (f : k → i) :
    f.Injective →
      (∀ x y, y ∉ Set.range f → r (f x) < r y) →
        ∑ x, O.len (f x) = Matrix.gSVol (A.submatrix f id) := fun hf h => by
          have : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id
          ext x
          exact hf.sum_of_injective _ _ _ fun y hy => by simp [O.tri <| h x y hy] fun _ => rfl
          let W : Function.Embedding.Orth ⟨_, r.injective.comp hf⟩ <| A.submatrix f id
          exact ⟨O.pos.submatrix hf, O.L.submatrix f f, fun _ => O.diag.infer1, O.tri, fun hxy =>
              this
              ▸ O.off
              (hf.ne hxy)⟩
          simp [W.total.symm, Function.Embedding.Orth.len, W, this]
          rfl
end
section
variable {r} {A : Matrix l.calibrationCoord (Nat.calibrationCoord l) ℂ} (w c)
  (O : Function.Embedding.Orth r A)
def _root_.Real.gSToll :=
  Real.log (1 + c ^ 2 * Real.exp (2 * w)) / 2
@[simp]
lemma _root_.Calibration.GS.toll_zero : Real.gSToll w 0 = 0 := by simp [Real.gSToll]
def _root_.Real.gSCorr :=
  -(c * Real.exp (2 * w)) / (1 + c ^ 2 * Real.exp (2 * w))
def _root_.Real.liftedL : Matrix l.calibrationLetter l.calibrationLetter ℂ :=
  .fromBlocks O.L 0 (Real.gSCorr w c • A⁻¹) 1
def _root_.Real.lengths : FnR l.calibrationLetter :=
  Sum.elim (O.len · + w.gSToll c) fun _ => w - w.gSToll c
variable (i : l.XCoord) (r)
def _root_.Function.Embedding.liftedRank : FnN l.calibrationLetter :=
  Sum.elim r fun _ => Finset.univ.sup r + 1
lemma _root_.Real.exists_lift (a : Nat.Act K₁ l) w c h r (M : (K₁ →+* ℂ) → _) (P : FnR _)
    (hmat : ∀ σ, a.mat.map (σ ·) = fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1) (hh : a.h = Sum.elim h fun _ => 0) (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Function.Embedding.Orth r <| M σ), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = ∑ σ, P σ + Module.finrank ℚ K₁ * (∑ i, h i) * w.gSToll c := by
  let O σ : Function.Embedding.Orth r <| M σ :=
    (Calibration.GS.orth_exists <| by
        simpa [Matrix.gSGram] using
          PosDef.one.mul_mul_conjTranspose_same
            (vecMul_injective_of_isUnit
              (isUnit_iff_isUnit_det.infer1.mpr ((hdet σ).symm ▸ isUnit_one)))).some
  let : a.Vol w :=
    ⟨fun σ => w.lengths c (O σ), fun σ => w.liftedL c
        (O σ), r.liftedRank, fun σ i => by cases i <;> simp [Real.liftedL, O σ |>.diag],
      by
      refine fun σ i j hne => hh ▸ ?_
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Real.liftedL, Function.Embedding.liftedRank, Matrix.one_apply] at hne ⊢
      have := (O σ).tri (x := i) (y := j)
      grind
      use Finset.le_sup <| Finset.mem_univ j, hc ?_ j
      exact fun hz => by simp [Real.gSCorr, hz] at hne
      assumption, fun σ i => by
        rw [hmat]
        apply le_of_eq
        have ha := hdet σ
        have : Real.exp (2 * w.gSToll c) = 1 + c ^ 2 * Real.exp (2 * w)
        rw [Real.gSToll, mul_div_cancel₀.infer1 two_ne_zero, Real.exp_log]
        positivity
        simp only [Real.liftedL, fromBlocks_multiply, nonsing_inv_mul.infer1
            <| ha.symm ▸ isUnit_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul, Matrix.one_mul,
          add_zero]
        rw [Fintype.sum_sum_type]
        cases i
        simp [Real.logScale, Real.lengths, mul_pow, -Fintype.sum_sum_type]
        rw [Finset.sum_mul.infer3.symm, Finset.mul_sum.infer3.symm, mul_add, Real.exp_add,
          Function.Embedding.Orth.len, mul_div_cancel₀ _ two_ne_zero,
          Real.exp_log O.infer1.nz.infer1, this]
        rename_i i
        generalize (O σ).L * M σ = A
        rw [(by
            simp [Matrix.gSGram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] :
            Matrix.gSGram .. = Complex.ofReal (∑ y, ‖A i y‖ ^ 2)),
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
        rw [SemigroupAction.mul_smul.infer3.symm,
          show
            (c * w.gSCorr c) • (1 : Matrix l.calibrationCoord l.calibrationCoord ℂ) + 1 =
              (c * w.gSCorr c + 1) • 1
            by simp [add_smul]]
        simp [Real.logScale, Real.lengths, Matrix.one_apply, -Complex.ofReal_add, apply_ite]
        rw [mul_sub, Real.exp_sub, this, Real.gSCorr]
        field_simp
        ring, fun σ => by simp [Real.logScale, Real.lengths, Finset.sum_add_distrib, (O σ).total,
            (hdet σ).vol_zero]⟩
  use this
  rw [Nat.Act.Vol.pred, Fintype.sum_sum_type, hh]
  simp [Finset.mul_sum, -Fintype.sum_sum_type]
  rw [Finset.sum_comm]
  simp only [this, Real.lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred,
    ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, Finset.mul_sum]
def _root_.Calibration.GS.front : l.calibrationCoord ↪ ℕ :=
  (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans finSumFinEquiv |>.toEmbedding.trans
    Fin.valEmbedding
lemma _root_.Calibration.GS.front_lt j :
    Calibration.GS.front (.inl i) < Calibration.GS.front (l := l) (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt Nat.le_add_right.infer2
def _root_.RingHom.gSEmb (σ : K₁ →+* ℂ) :=
  σ.comp <| Algebra.algebraMap (𝓞 K₁) K₁
end
section
variable (σ)
def _root_.Spectral.Input.linear : Matrix s.m.XCoord (Fin 2) ℂ :=
  s.L.map <| RingHom.gSEmb σ
def _root_.Spectral.Input.localJ :=
  Real.log ‖(s.Xi σ).det‖ / 2
lemma _root_.Calibration.GS.sum_localJ : ∑ σ, s.localJ σ = Module.finrank ℚ K₁ * s.j := by
  rw [Fintype.card_mul_expect.infer1.symm, Embeddings.card]
  rfl
theorem _root_.Spectral.Input.xi_ne : (s.Xi σ).det ≠ 0 :=
  (PosDef.add_posSemidef .one
    posSemidef_conjTranspose_mul_self.infer1 : (s.Xi σ).PosDef).det_pos.ne'
def _root_.Spectral.Input.gSC : Matrix s.m.XCoord s.m.calibrationCoord ℂ :=
  fromCols 1 <| -s.linear σ
def _root_.Spectral.Input.gSY : Matrix (Fin 2) s.m.calibrationCoord ℂ :=
  fromCols 0 1
def _root_.Spectral.Input.gSH :=
  (s.Xi σ)⁻¹ * (Spectral.Input.linear s σ)ᴴ
def _root_.Spectral.Input.gSProj :=
  s.gSY + s.gSH σ * s.gSC σ
lemma _root_.Calibration.GS.det_gram_C : (Matrix.gSGram (s.gSC σ)).det = (s.Xi σ).det := by
  simp [Spectral.Input.gSC, Matrix.gSGram, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows]
  exact det_one_add_mul_comm.infer2
lemma _root_.Calibration.GS.rows_cipher :
    s.calibrationCipher.map σ.gSEmb = fromRows (s.gSC σ) s.gSY := by
  ext (i | i) (j | j) <;>
    simp [Spectral.Input.calibrationCipher, Spectral.Input.gSC, Spectral.Input.gSY,
      Spectral.Input.linear, Matrix.one_apply]
lemma _root_.Calibration.GS.proj_eq :
    Spectral.Input.gSProj s σ = fromCols (Spectral.Input.gSH s σ) (s.Xi σ)⁻¹ := by
  rw [←
    (by
      rw [Spectral.Input.gSH, Matrix.mul_assoc, sub_eq_iff_eq_add, mul_one_add.infer2.symm]
      erw [nonsing_inv_mul.infer1 (isUnit_iff_ne_zero.mpr Spectral.Input.xi_ne.infer2)] :
      1 - Spectral.Input.gSH s σ * Spectral.Input.linear s σ = _⁻¹)]
  ext i (j | j) <;>
    simp [Spectral.Input.gSProj, Spectral.Input.gSY, Spectral.Input.gSC, sub_eq_add_neg]
lemma _root_.Calibration.GS.gram_proj : Matrix.gSGram (Spectral.Input.gSProj s σ) = (s.Xi σ)⁻¹ := by
  rw [Matrix.gSGram]
  nth_rw 2 [Spectral.Input.gSProj]
  simp [Matrix.mul_add, Calibration.GS.proj_eq, Spectral.Input.gSC, Spectral.Input.gSH,
    Matrix.mul_assoc, Spectral.Input.gSY, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromCols_mul_fromRows]
end
section
lemma _root_.Spectral.Input.head_len σ {A} (O : Calibration.GS.front.Orth A) :
    A.submatrix Sum.inl id = s.gSC σ → ∑ i, O.len (.inl i) = s.localJ σ := by
  simp_all [O.initial Sum.inl Sum.inl_injective, Matrix.gSVol, Calibration.GS.det_gram_C,
    Spectral.Input.localJ, Calibration.GS.front_lt]
variable (v U t)
def _root_.Spectral.Input.basisA :=
  (s.cipherFlag v).map (RingHom.gSEmb U)
lemma _root_.Spectral.Input.basisA_det : (s.basisA v U).det = 1 := by
  erw [RingHom.map_det.infer2.symm, Calibration.cipherFlag_det, map_one]
def _root_.Calibration.GS.seg : l.XCoord ⊕ Unit → Nat.calibrationCoord l :=
  Sum.map id fun _ => 0
theorem _root_.Calibration.GS.seg_injective : Function.Injective <| @Calibration.GS.seg l :=
  Function.injective_id.sumMap Function.injective_of_subsingleton.infer1
def _root_.Spectral.Input.gS_α : Fin 2 → ℂ := fun i => s.flag v |>.α i
def _root_.Spectral.Input.flg : Matrix Unit (Fin 2) ℂ :=
  .of fun _ => s.gS_α v
lemma _root_.Spectral.Input.eventually_mix ε :
    0 ≤ t - (s.flag v).w / 2 →
      t + (s.flag v).w / 2 ≤ U →
        0 < ε →
          ∀ᶠ D : ℕ in Filter.atTop,
            ∃ V : (s.actMix U t v).Vol (-2 * Real.log D),
              V.pred ≤
                (U - t) * Module.finrank ℚ K₁ * s.j + Module.finrank ℚ K₁ * (s.flag v).w * s.S v +
                  ε := fun ht hu he => by
  filter_upwards [((by
              simpa [Real.gSToll] using
                (((Real.tendsto_exp_atBot.comp <|
                              ((Real.tendsto_log_atTop.comp
                                        tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg <|
                                    show (-2 : ℝ) < 0 by norm_num).const_mul_atBot <|
                                by norm_num).const_add
                          1).log
                      (by simp)).div_const
                  2 :
              Filter.Tendsto (fun D : ℕ => Real.gSToll (-2 * Real.log D) 1) Filter.atTop <|
                𝓝 0).const_mul
          _).eventually
      (ge_mem_nhds (by simpa))] with
    D hD
  let w := -2 * Real.log D
  refine (Exists.imp fun _ h => Eq.trans_le h (add_le_add le_rfl hD)) ?_
  let := s.flag v
  rw [mul_assoc.infer1, mul_comm.infer1 this.w, mul_assoc.infer1, ←
    (by
      rw [Fintype.card_mul_expect.infer1.symm, Embeddings.card]
      rfl : ∑ σ, this.fee (s.Xi σ) = Module.finrank .. * s.S v),
    ← Calibration.GS.sum_localJ, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib.symm]
  have h i := s.mix_h_mem v ht hu (.inl i)
  apply w.exists_lift _ 1 _ Calibration.GS.front _ _ _ (s.basisA_det v) rfl ..
  intro σ
  simp [Spectral.Input.actMix, fromBlocks_map]
  rfl
  exact fun _ i => (h i).1
  rintro i (j | j) hij
  exact (h i).2
  obtain i | i := i
  exact Calibration.GS.front_lt.infer2 |>.not_gt hij |>.elim
  have := this.w_nonneg
  have := Nat.lt_of_add_lt_add_left hij
  fin_cases i <;> fin_cases j <;> simp [Spectral.Input.flagH] at this ⊢
  linarith
  intro σ O
  have :
    (s.basisA v σ).submatrix Calibration.GS.seg id =
      fromRows (Spectral.Input.gSC s σ) (s.flg v * s.gSY)
  ext (i | _) (j | j) <;>
    simp [Spectral.Input.basisA, Spectral.Input.cipherFlag, Calibration.GS.seg,
      Spectral.Input.gSC, Spectral.Input.linear, Matrix.one_apply, Spectral.Input.gSY,
      Spectral.Input.flg, Spectral.Input.gS_α]
  have head := congrArg Matrix.toRows₁ this
  have det :
    (Matrix.gSGram <| Spectral.Input.basisA s v σ |>.submatrix Calibration.GS.seg id).det =
      (s.Xi σ).det * s.gS_α v ᵥ* (s.Xi σ)⁻¹ ⬝ᵥ s.gS_α v
  rw [this]
  let L : Matrix (Nat.XCoord s.m ⊕ Unit) (Nat.XCoord s.m ⊕ Unit) ℂ :=
    fromBlocks 1 0 (s.flg v * Spectral.Input.gSH s σ) 1
  have :=
    congrArg Matrix.det
      (Matrix.gram_mul L (fromRows (Spectral.Input.gSC s σ) (s.flg v * s.gSY)))
  simp [L, fromBlocks_mul_fromRows, Matrix.mul_assoc, ← Matrix.mul_add] at this
  rw [add_comm, ← Spectral.Input.gSProj] at this
  rw [this.symm, Matrix.gSGram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols,
    show s.flg v * Spectral.Input.gSProj s σ * (Spectral.Input.gSC s σ)ᴴ = 0 by
      simp [Matrix.mul_assoc, Calibration.GS.proj_eq, Spectral.Input.gSC,
        conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
        Spectral.Input.gSH],
    det_fromBlocks_zero₂₁, ← Matrix.gSGram, Calibration.GS.det_gram_C, ← Matrix.gSGram,
    Matrix.gram_mul, Calibration.GS.gram_proj]
  simp [Spectral.Input.flg, Spectral.Input.gS_α, Matrix.mul_apply, vecMul]
  have hlen :=
    O.initial Calibration.GS.seg Calibration.GS.seg_injective fun i j h => by
        obtain j | j := j
        tauto
        obtain i | i := i
        exact Calibration.GS.front_lt.infer2
        fin_cases j
        exact h ⟨.inr (), rfl⟩ |>.elim
        tauto
  rw [Fintype.sum_sum_type, Fintype.sum_unique fun i : Unit => _, Matrix.gSVol, det] at hlen
  have := O.pos.submatrix Calibration.GS.seg_injective |>.det_pos.ne'
  erw [det, mul_ne_zero_iff] at this
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr this.1) <| norm_ne_zero_iff.mpr this.2] at hlen
  have := s.head_len σ O head
  have := O.total
  rw [Eq.vol_zero Spectral.Input.basisA_det.infer3, Fintype.sum_sum_type, Fin.sum_univ_two] at this
  rw [Fintype.sum_sum_type]
  simp [Spectral.Input.flagH, ← Finset.mul_sum, -Fintype.sum_sum_type]
  dsimp [Calibration.GS.seg] at hlen
  unfold Spectral.Input.gS_α at hlen
  grind [Spectral.Input.localJ, Spectral.Flag.fee]
end
def _root_.Spectral.Input.shearCol : ℕ → Matrix s.m.XCoord (Fin 2) (𝓞 K₁) := fun n =>
  fromRows 0 <| (n - 1 : 𝓞 K₁) • 1
variable (n B)
def _root_.Spectral.Input.backward : Matrix s.m.calibrationCoord s.m.calibrationCoord (𝓞 K₁) :=
  fromBlocks 1 (s.shearCol n) (fromCols B 1) ((n : 𝓞 K₁) • 1) * s.calibrationCipher
lemma _root_.Calibration.GS.backward_det : (s.backward n B).det = 1 := by
  simp [Spectral.Input.backward, Spectral.Input.shearCol, fromCols_mul_fromRows, sub_smul,
    Spectral.Input.cipher_det]
def _root_.Spectral.Input.negativeMove : 0 < n → s.Trans := fun hn =>
  .mk n hn (B.fromCols 1) (s.backward n B) (by
    simp [isUnit_iff_isUnit_det, Calibration.GS.backward_det]) fun i =>
    funext fun _ => by simp [Spectral.Input.backward, Matrix.mul_apply, add_comm, Matrix.one_apply]
variable (σ) {i j} [Fintype i] [Fintype j] [DecidableEq i] {A : Matrix i j ℂ}
def _root_.Spectral.Input.gSSent :=
  ((s.backward n B).map (RingHom.gSEmb σ)).submatrix Sum.inr id
end
open NumberField BigOperators
variable [Field A₁] [NumberField A₁]
def _root_.Spectral.Input.Taper s
    (cost : ∀ {X} [FiniteNE X] {e : Cone.Env X}, e.Test A₁ → ℝ) :=
  ∃ m,
    m ≠ 0 ∧
      ∀ᶠ g in Filter.atTop,
        ∀ D : ℕ,
          D ≠ 0 →
            m ∣ D →
              ∀ {q A} [Fintype A] [Nonempty A] (S : Spectral.Input.State s q A) {ε U t},
                ε ≤ 1 →
                  S.Regular g ε →
                    (∃ n, (D : 𝓞 A₁) ∣ S.P.stage.δ ^ n) →
                      0 ≤ t →
                        t ≤ U →
                          U ≤ g.r 12000 →
                            let a := s.actPure U t
                            let := g.r 500000
                            cost (S.oldMarks + S.taps a + (S.reserve a (D ^ 2)) this) /
                                      S.denom -
                                    S.resCost a (D ^ 2) this +
                                  2 * Module.finrank ℚ A₁ * Real.cyclicFreq.len *
                                    (S.top - (𝔼 x, S.d x) - t) -
                                g.r (-10000) ≤
                              cost (S.marks + S.taps a) / S.denom
variable [IsGalois ℚ A₁] [Profiles] [JetAPI A₁] (O : WindowPrice.System A₁)
theorem _root_.Calibration.taper s : Spectral.Input.Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ :=
    (by
      let ⟨y, hy⟩ := Function.ne_iff.mp s.x_ne_zero
      let ⟨b, hb⟩ :=
        ((Filter.eventually_cofinite.mp
                ((Place.eventually_iff_fin.mp
                      (Not.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero A₁)))).and
                  (Place.eventually_iff_fin.mp
                    (Not.eventually_one (x := (s.x y : A₁)) (by simp_all))))).image
            fun v => (v.resPrime.val : ℝ)).bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt <| Max.max b _
      let ⟨p, hp, hp'⟩ := N.exists_infinite_primes
      let := Fact.mk hp'
      let ⟨v, hv⟩ := (Classical.ofNonempty : Nat.PPlace A₁ p)
      have h := hN.trans_le <| show (N : ℝ) ≤ v.resPrime.val by simp_all
      rw [max_lt_iff, max_lt_iff] at h
      have := of_not_not (fun ξ₁ => h.1.not_ge <| hb ⟨v, ξ₁, rfl⟩)
      use v, y, this.1, Real.cyclicFreq.pos.div_le_iff₀.mp h.2.1.le,
        (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos _) h.2.2)).mpr h.2.2.le, this.2 :
      ∃ v y, Spectral.Input.taperAux ..)
  use v.resPrime.val, v.resPrime.property.ne_zero
  filter_upwards [s.eventually_old_fee, OAI.NumberTheory.Beal.Rate.small v.place.weight_pos,
    OAI.NumberTheory.Beal.Rate.big_n <| Module.finrank ℚ A₁,
    OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.len] with g hold hw he hlen D hD hp q A _ _
    S ε U t hε hr hδ ht htU hU
  intro a H
  let N := D ^ 2
  let := NeZero.mk (hD.pow_ne_zero 2)
  have hd x i : S.d x + a.h i ∈ Set.Icc 0 H
  have : a.h i ∈ Set.Icc 0 _ := Set.Icc_subset_Icc le_rfl hU (ht.pure_h_mem s htU i)
  exact ⟨add_nonneg (hr.d_bounds x).1 this.1, ((hr.d_bounds x).2.ra this.2).rf' rfl⟩
  have h : 0 < H := g.r_pos 500000
  have hδ : (v.resPrime.val : 𝓞 A₁) ∣ S.P.stage.δ
  let ⟨n, hn⟩ := hδ
  have hu : ¬(v.resPrime.val : ℤ) ∣ discr A₁ := by simpa
      [← v.intCast_mem, ← v.abv_eq_one_iff] using hv.unram
  have h := Trans.trans (Nat.cast_dvd_cast hp) hn
  have hp := v.resPrime.property
  generalize v.resPrime.val = p at hu h hp ⊢
  have : (p : A₁) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral .. by use .mk _ ht, RingOfIntegers.ext (this.mul_div_cancel₀ _).symm
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one <| w.abv.pos this]
  by_cases w.resPrime.val = p
  subst p
  have he : w.e = 1 :=
    not_dvd_discr_iff_isUnramifiedIn A₁ _ (Nat.prime_iff_prime_int.mp hp)
        hu |>.ramificationIdx_eq_one
      ⟨w.under_int.symm⟩
  have :=
    Ideal.IsPrime.mem_of_pow_mem inferInstance n <| Ideal.mem_of_dvd.infer1 h w.resPrime_mem
  rw [w.abv_resPrime]
  simpa [by simpa [he] using w.step_pow_e] using w.mem_pow_iff S.P.stage.δ 1 (by simpa)
  simpa [by simpa using (w.abv_eq_one_iff p).mpr (by rwa [w.prime_mem_iff p hp])] using
    w.abv_le_one S.P.stage.δ
  have hk := h.mul_pos S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  have hpf :=
    O.pf_single v hk <|
      Cone.Env.Test.all_add.infer3 |>.mpr
        ⟨Cone.Env.Test.all_add.infer3 |>.mpr ⟨S.oldMarks_pure, S.taps_taps a |>.pure⟩,
          S.reserve_taps a N H |>.pure⟩
  simp [S.taps_taps a |>.fee, S.reserve_taps a N H |>.fee] at hpf
  have := S.denom_pos hr.q_pos
  linear_combination (norm :=
    (dsimp [N, R, Spectral.Input.State.taperGain]; field_simp; ring_nf; simp))
    (hpf +
            (O.W_transfer v hk).le (.cost R) (.add (.cost _) (.const _))
              (fun L => by
                have hm := hr.top_pos.le
                have hq := hr.q_pos
                change
                  _ ≤
                    L.testPrice.cost (S.marks + S.taps a) +
                      S.denom * (S.resCost a N H - S.taperGain H t)
                let e : ℝ := Module.finrank ℚ A₁
                let charge :=
                  ∑ j : A × q.Fin,
                    S.P.angle.ω * S.P.angle.taperCharge S.band e H S.top j.2
                let rebate :=
                  ∑ j : A × q.Fin,
                    S.P.angle.ω * S.P.angle.taperRebate S.band e H (S.d j.1 + t) j.2
                have : charge - rebate ≤ S.denom * -S.taperGain H t
                unfold charge rebate
                rw [(by
                    rw [Spectral.Input.State.taperGain, Finset.expect_sub_distrib,
                      Finset.mul_expect.infer3.symm, Finset.expect_sub_distrib,
                      Finset.expect_add_distrib]
                    simp_all [Angle.waste, Spectral.Input.State.band, e, sub_sub] :
                    -Spectral.Input.State.taperGain .. =
                      𝔼 x,
                        (Angle.waste S.P.angle S.band e H S.top q -
                          2 * e * S.band.len * (S.top - (S.d x + t)))),
                  S.sum_eq_denom.infer1.symm, Finset.sum_sub_distrib.infer2.symm,
                      Fintype.sum_prod_type]
                gcongr
                simp only [mul_sub.infer3.symm, Finset.mul_sum.infer3.symm]
                rw [mul_assoc]
                apply mul_le_mul_of_nonneg_left _ S.P.angle.omega_pos.le
                rename_i x _
                have he : 0 ≤ e := Nat.cast_nonneg.infer1
                have := S.P.angle.pos
                have := S.band.len_pos
                calc
                  _ ≤
                      ∑ i,
                        (e * S.band.len *
                            (Real.ramp.infer2 - H / 2 + 2 * Max.max (S.top - Real.ramp.infer2) 0) +
                          (e * (S.band.len * 2 * S.P.angle.η * H + 6 * S.P.angle.η * H) -
                            2 * e * S.band.len * (S.top - (S.d x + t)))) := by
                    gcongr with i
                    unfold Angle.taperCharge Angle.taperRebate Angle.top₁ Angle.top₂
                    have hm' := max_zero_sub_max_neg_zero_eq_self (H.ramp i - S.top)
                    rw [neg_sub] at hm'
                    linear_combination
                      2 * e * Max.max (Real.ramp .. - S.top) 0 *
                                S.P.angle.leaf_len_le S.band +
                              2 * e * S.band.len * hm' +
                            6 * e * S.P.angle.η *
                              max_le ((hm.sub_le_self _).trans (h.ramp_le i)) h.le +
                          e * S.band.len * S.P.angle.η * h.ramp_le i +
                        e * S.band.len * S.P.angle.η * h.le / 2
                  _ ≤ _ := by
                    rw [Finset.sum_add_distrib, Finset.mul_sum.infer3.symm, Finset.sum_const,
                      Finset.card_univ, Fintype.card_fin]
                    unfold Angle.waste
                    linear_combination
                      e * S.band.len *
                        (by
                          let u := H / q
                          let f k := H.quad S.top <| H - u * Nat.cast k
                          have : f q - f 0 ≤ S.top ^ 2
                          simp [f, u, Real.quad, hq.ne', hm.max_eq_left]
                          calc
                            _ ≤ ∑ i : q.Fin, (u / 2 + (f (i.val + 1) - f i.val) / u) := by
                              refine Finset.sum_le_sum fun i _ => ?_
                              have hu : 0 < u := by positivity
                              rw [sub_le_iff_le_add'.symm, hu.le_div_iff₀]
                              simp [Real.ramp, f, Real.quad, u, max_def, mul_add, sub_sub]
                              split_ifs <;> nlinarith
                            _ = q * (u / 2) + _ / u := by
                              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                                Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
                                Fin.sum_univ_eq_sum_range fun k => f (k + 1) - f k,
                                Finset.sum_range_sub]
                            _ ≤ q * (u / 2) + S.top ^ 2 / u := by gcongr
                            _ = _ := by grind :
                          ∑ i : Fin q, (H.ramp i - H / 2 + 2 * max (S.top - Real.ramp H i) 0) ≤
                            q * (H / q / 2 + S.top ^ 2 / H))
                apply L.testPrice_le_of_ub
                obtain ⟨J⟩ := by
                  apply
                    JetAPI.taper L hk hv.unram S.P.angle S.band _ H h _ N
                      (hp.pow_dvd_pow_of_dvd 2)
                  rw [Spectral.Input.State.band, Band.scale_lo, mul_left_comm]
                  exact hv.simple.mul_le_mul_of_nonneg_left S.κ_pos.le
                  simpa [Spectral.Input.State.band, mul_assoc] using
                    hv.large.mul_le_mul_of_nonneg_left hk.le
                rw [Cone.Env.Test.read_add]
                refine
                  (Ultrafilter.Series.Read.UB.mono
                        ((Ultrafilter.Series.Read.UB.trans
                              (by
                                unfold rebate
                                rw [Spectral.Input.State.reserve,
                                  Spectral.Input.State.packet_taps_eq, S.denom_mul_resCost,
                                  Finset.sum_sub_distrib.infer2.symm]
                                simp only [Cone.Env.Test.read_sum]
                                exact Spectral.Input.Taper.collect' fun j _ => by
                                  let f i z := S.resp a j z i
                                  let := S.P.angle.cut
                                  have cm : S.P.angle.ω = this.J.mass := S.P.angle.mass_mid.symm
                                  have ft i : S.P.env.Typed this.I <| f i := S.P.typed.infer1
                                  let d i := S.d j.1 + a.h i
                                  have free i :
                                    Beal.Cut.tapMod this (d i) N (f i) ≤
                                      (S.taps a).read L ⊔ S.taperTint L H
                                  refine
                                    le_sup_of_le_left <|
                                      Ultrafilter.Series.Read.le_iff.mpr fun W z hz => ?_
                                  exact
                                    hz.assigns.sees_tapMod_of (ft i)
                                      ((Spectral.Input.State.sees_taps.mp hz |>.2 ..).dvd
                                        dvd_zero.infer1)
                                  have dh i : d i ≤ H := hd.infer2 |>.2
                                  let := s.endpoint y
                                  apply Spectral.Input.Taper.last_rebate this
                                  intro i
                                  rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, cm,
                                    mul_assoc.infer3.symm]
                                  exact
                                    Ultrafilter.Series.Read.UB.mono
                                      ((Ne.tapMod_grow (ft i)) (dh i) (NeZero.ne N)) le_rfl
                                      (free i)
                                  intro R hR hothers
                                  rw [Spectral.Input.State.ask, Cone.Env.Test.read_tap, map_sub]
                                  refine
                                    Ultrafilter.Series.Read.UB.mono
                                        (dvd_rfl.tapMod_upgrade_probe (ft this) (dh this)
                                          (NeZero.ne N) le_sup_right
                                          (fun hd =>
                                              sup_le
                                                  (Finset.sup'_le_iff .. |>.mpr fun τ _ =>
                                                    J.piece_le h _ τ) <|
                                                Cone.Sector.Probe.tap_mono <| by simp_all
                                            (dh this)))
                                        le_rfl
                                        (sup_le ((free this).trans hR)
                                          (fun W z hz => by
                                            rw [Filter.Eventually.worldSees_read <| by
                                                exact .of_forall fun _ => (ft this).post _]
                                            use hz.assigns
                                            let ⟨ht, hr⟩ :=
                                              Ultrafilter.Series.World.sees_sup.mp <| hz.mono hR
                                            exact
                                              S.harvest J h hδ hr j hv
                                                ((Spectral.Input.State.sees_taps.mp ht).2 ..)
                                                fun i hi =>
                                                Spectral.Input.State.sees_ask.mp
                                                  (hz.mono (hothers i hi)))) |>.weaken
                                      (sub_le_sub ?_ ?_)
                                  rw [cm, mul_assoc]
                                  change
                                    _ ≤
                                      (Finset.univ.sup' Finset.univ_nonempty
                                            (J.taperPiece j.2)).defect
                                        _
                                  unfold FinPlace.ScaledModel.TaperPack.taperPiece
                                  have hd : 0 ≤ S.d j.1 + t := (hd j.1 this).1
                                  erw [J.joint _ _ _ (fun _ _ => S.P.angle.tops h j.2) hd,
                                    Ultrafilter.Asymptotic.const_le, Finset.sum_const,
                                    Finset.card_univ, Nat.card_eq_fintype_card.symm,
                                    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, Angle.taperRebate,
                                    mul_comm _ S.band.len, mul_assoc S.band.len,
                                    mul_assoc S.P.angle.ω]
                                  have := S.P.angle.omega_pos
                                  have := S.band.len_pos
                                  gcongr
                                  grind :
                                S.reserve a N H |>.read L |>.UB
                                  ((S.taps a).read L ⊔ S.taperTint L H)
                                  (L.U.asymptoticConst
                                    (S.denom * S.resCost a N H - rebate)))
                              ((by  unfold charge e
                                    exact Spectral.Input.Taper.collect' fun j _ => by
                                      rw [Angle.taperCharge,
                                          IsGalois.card_aut_eq_finrank.infer3.symm,
                                        Nat.card_eq_fintype_card,
                                        show (2 : ℝ) = Fintype.card Bool by simp, mul_assoc,
                                        mul_assoc, mul_left_comm, mul_left_comm S.P.angle.ω, ←
                                        mul_assoc S.P.angle.ω]
                                      iterate 2
                                        rw [nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
                                          Finset.sum_const.infer1.symm]
                                        apply Spectral.Input.Taper.collect'
                                        intro _ _
                                      rename_i τ _ b _
                                      rw [S.P.angle.mass_side b |>.symm]
                                      refine
                                        Ultrafilter.Series.Read.UB.mono
                                            (Spectral.Input.State.tintWin .. |>.read_ub_top L
                                              le_max_right.infer2 ?_)
                                            le_rfl <|
                                          fun W z hz => by
                                          rw [Cone.Env.Win.sees_read, Band.lid_zero]
                                          use hz.assigns
                                          simp only [S.newMarks_eq_sum, Cone.Env.Test.read_sum,
                                            Ultrafilter.Series.World.sees_finset_sup,
                                            Nat.Packet.sees_marker, Finset.mem_univ,
                                            forall_true_left] at hz
                                          refine
                                            (Finset.sum_induction (s := Finset.univ) _ _
                                                  (fun _ _ =>
                                                    FinPlace.ScaledModel.RealizesProfile.add)
                                                  FinPlace.ScaledModel.RealizesProfile.zero
                                                  fun k _ =>
                                                  (hz.2 j.1 |>.2 τ |>.2 b k).smul
                                                    (S.P.angle.leaf S.band |>.window_up
                                                        ..).toRadial
                                                    (τ⁻¹ • S.P.stage.M j.2 k)).congr <|
                                              .of_forall fun i => funext fun w => ?_
                                          change _ = τ⁻¹ • Spectral.Input.Taper.signal ..
                                          simp [Spectral.Input.Taper.signal, Matrix.mulVec,
                                            dotProduct]
                                          refine Eq.trans ?_ (Finset.smul_sum (r := τ⁻¹)
                                            (N := 𝓞 A₁)).symm
                                          exact Finset.sum_congr rfl fun _ _ =>
                                            (smul_mul' τ⁻¹ _ _).symm
                                      grind :
                                    S.taperTint.infer2.UB (S.newMarks.read L) <|
                                      L.U.asymptoticConst charge).sup_left
                                _)).sup_left
                          _)
                        le_rfl ?_).weaken
                    ?_
                unfold H
                grind [Spectral.Input.State.marks, Cone.Env.Test.read_add]
                rw [map_add.infer3.symm, Ultrafilter.Asymptotic.const_le]
                linarith) +
          O.dom v hk
            (Cone.Env.Test.all_add.infer3 |>.mpr ⟨S.marks_pure, S.taps_taps a |>.pure⟩)) /
        S.denom +
      (by
        unfold Angle.waste
        have hq : g.r 10000000 ≤ q := (g.cast_n 10000000).ge.trans (Nat.cast_le.mpr hr.q_lo)
        have := Trans.trans g.r_pos.infer1 hq
        have := Real.cyclicFreq.len_pos
        have := v.place.weight_pos
        have hu := le_refl g.r 500000
        have h₁ :=
          (div_le_self (show 0 ≤ H / q by positivity) one_le_two).trans
            (by rw [div_eq_mul_inv]; exact hu.rm g.r_pos.infer1.le hq.ri :
              H / q ≤ g.r (500000 + -10000000))
        have h₂ := (le_refl g.r (-1000000000)).rcm 2 rfl
        have hn := g.r_pos (-1000000000)
        have h₃ := (le_refl g.r (-1000000000)).rcm 6 rfl
        rw [hr.top, hr.eta, g.r_pow, div_eq_mul_inv (g.r _) H, div_eq_mul_inv H v.place.weight]
        exact
          ((he.rnm ((hlen.rm (by positivity)
            ((h₁.ra (le_rfl.rm g.r_pos.infer1.le hu.ri)).ra (h₂.rm (by positivity) hu))).ra
            (h₃.rm (by positivity) hu))).ra
              ((hu.rm (by positivity) hw.ri).rm (by positivity) (hold S hr hε))).rf' rfl :
        Angle.waste S.P.angle Real.cyclicFreq (Module.finrank ℚ A₁) H S.top q +
            H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) ≤
          g.r (-10000))
end
open scoped BigOperators
variable [Field K₂] [NumberField K₂] {s : Spectral.Input K₂} {C ε} [Fintype K₁] {J}
section
variable (S : s.State m K₁) (s₁ : Spectral.Input K₂)
def _root_.Spectral.Input.Selection C :=
  ∀ D : ℕ,
    1 < D →
      1 ≤ Real.log D →
        ∀ ε,
          0 < ε →
            ∀ᶠ g in Filter.atTop,
              ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A) (S : s₁.State q A) (base :
                ℝ), WindowPrice.TestPrice.Sharp S C D g ε base ∧ DyadicPay.Paid S g ε
def _root_.Spectral.Input.treeGap t v :=
  Module.finrank ℚ K₂ * (2 * Real.cyclicFreq.len * t + (s₁.flag v).w * s₁.S v)
def _root_.Spectral.Input.State.treeMarkers t :=
  2 * Module.finrank ℚ K₂ * Real.cyclicFreq.len * (S.top - (𝔼 x, S.d x) - t)
def _root_.Spectral.Input.State.treeTarget U t :=
  S.b * (Fintype.card s.m.XCoord * U + 2 * t) + (U - t) * Module.finrank ℚ K₂ * s.j +
    S.treeMarkers t
open Matrix NumberField Topology ComplexOrder ComplexConjugate
theorem _root_.Calibration.Tree.calibration_of_selection :
    s.Selection C → s.Polar C → Spectral.Input.Taper s C.cost → s.Calibrated C := by
  intro sel pol ⟨p, hp, htap⟩ U t hwt htu hv hva small M hM
  have ht := Real.cyclicFreq.width_pos.trans hwt
  have hw := Trans.trans (Real.cyclicFreq.width_pos.le.sub_le_self t) htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have : 0 < ε / 7 := r.r_pos.infer1.div_pos (by norm_num)
  choose x hx using fun i j => by
    let v σ := s.gSH σ i <| .inl j
    have hv σ : v (Star.star σ) = conj (v σ)
    suffices s.gSH (Star.star σ) = (s.gSH σ).map conj
      by
      unfold v
      rw [this]
      rfl
    have : s.linear (Star.star σ) = (s.linear σ).map conj := rfl
    let A := s.Xi σ
    have hI : A⁻¹.map conj = (A.map conj)⁻¹ := (by rw
        [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv] : A⁻¹ᴴᵀ = Aᴴᵀ⁻¹)
    rw [Spectral.Input.gSH, this, Spectral.Input.gSH, Matrix.map_mul, hI]
    simp only [A, Spectral.Input.Xi]
    rw [Matrix.map_add.infer1 (map_add conj), Matrix.map_one _ map_zero.infer1 map_one.infer1,
      Matrix.map_mul, Matrix.conjTranspose_map conj fun _ => rfl]
    rfl
    show ∃ x : ℕ → 𝓞 K₂, ∀ σ, Filter.atTop.Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) (𝓝 (v σ))
    let := NumberField.canonicalEmbedding.latticeBasis K₂ |>.repr v
    let a i := this i |>.re
    have repr σ : ∑ i, this i * σ (NumberField.RingOfIntegers.basis K₂ i) = v σ
    simpa using! (NumberField.canonicalEmbedding.latticeBasis K₂).sum_repr v σ
    let k (x : ℝ) n := (⌊x⁺ * n⌋₊ : ℤ) - ⌊x⁻ * n⌋₊
    refine ⟨fun ξ₁ => ∑ i, k (a i) ξ₁ • NumberField.RingOfIntegers.basis K₂ i, fun σ => ?_⟩
    simp_rw [map_sum, map_zsmul, zsmul_eq_mul, Finset.mul_sum, mul_assoc.infer3.symm]
    rw [←
      (by
        simp [a, Complex.re_eq_add_conj, div_mul_eq_mul_div, ← Finset.sum_div, add_mul,
          Finset.sum_add_distrib, repr]
        simpa [hv] using
          congrArg (fun u => (v σ + u) / 2) (congrArg conj (repr (Star.star σ))) :
        ∑ i, a i * σ (NumberField.RingOfIntegers.basis K₂ i) = v σ)]
    refine tendsto_finsetSum.infer1 fun i _ => Filter.Tendsto.mul_const _ ?_
    simpa [Function.comp_def, k, div_eq_inv_mul, mul_sub] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp <|
        ((tendsto_nat_floor_mul_div_atTop (posPart_nonneg a i)).sub
              (tendsto_nat_floor_mul_div_atTop (negPart_nonneg a i))).comp
          tendsto_natCast_atTop_atTop
  let b n := Matrix.of fun i j => x i j n
  have hb σ :
    Filter.Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • s.gSSent n (b n) σ) Filter.atTop (𝓝 (s.gSProj σ))
  apply
    (by fun_prop :
              Continuous fun M : Matrix.infer3 =>
                Spectral.Input.gSY s + M * Spectral.Input.gSC s σ).tendsto
          _ |>.comp
        (by
          refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr ?_
          rintro (j | j)
          tauto
          simp [Spectral.Input.gSH, Matrix.mul_apply, Spectral.Input.linear, s.Ldummy]
          simpa using
            (Filter.tendsto_inv₀_cobounded.comp
                  (tendsto_natCast_atTop_cobounded (α := ℂ))).mul_const
              _ :
          Filter.Tendsto
            (fun n : ℕ => (n : ℂ)⁻¹ • Matrix.fromCols ((b n).map (RingHom.gSEmb σ)) 1)
            ..) |>.congr'
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Spectral.Input.gSSent, Spectral.Input.backward, Matrix.map_mul, Calibration.GS.rows_cipher,
    Matrix.fromBlocks_map, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_map,
    Matrix.map_smulₛₗ.infer1 σ.gSEmb _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ map_zero.infer1 map_one.infer1, Matrix.smul_mul, Matrix.one_mul]
  erw [smul_add, inv_smul_smul₀ (by positivity)]
  simp [add_comm]
  exact Matrix.smul_mul.infer3
  have hts σ :
    Filter.Tendsto (fun n => Matrix.gSVol (s.gSSent n (b n) σ) - 2 * Real.log n) Filter.atTop
      (𝓝 (-Spectral.Input.localJ s σ))
  rw [show -s.localJ σ = Matrix.gSVol (s.gSProj σ) by
    simp [Matrix.gSVol, Calibration.GS.gram_proj, Spectral.Input.localJ, neg_div]]
  have hdet : ‖(s.gSProj σ).gSGram.det‖ ≠ 0 := by
    simp [Calibration.GS.gram_proj, Spectral.Input.xi_ne]
  have hc :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm.tendsto
        (s.gSProj σ) |>.comp
      (hb σ)
  exact ((hc.log hdet).div_const 2).congr' <| (hc.eventually_ne hdet).mono fun n hn => by
    simp only [Function.comp_apply, id_eq, Matrix.gSVol, Matrix.gSGram, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.det_smul, norm_mul,
      mul_ne_zero_iff] at hn ⊢
    rw [Real.log_mul hn.1 hn.2, norm_pow, norm_mul, norm_star, sq.infer1.symm, Real.log_pow,
        Real.log_pow]
    simp
    ring
  obtain ⟨n, hn, hk⟩ :=
    ((Filter.eventually_gt_atTop 0).and
        (((tendsto_finsetSum Finset.univ fun σ _ => hts σ).const_mul (U - t)).eventually
          (ge_mem_nhds <| lt_add_of_pos_right _ this))).exists
  simp [Calibration.GS.sum_localJ, NumberField.Embeddings.card] at hk
  let T := s.negativeMove n (b n) hn
  let auxLemma (M : Matrix s.m.calibrationCoord _ (𝓞 K₂)) h w r (P : FnR <| K₂ →+* ℂ)
    (hdet : M.det = 1) :=
    Real.exists_lift (Matrix.xOnly M h) w 0 h r (fun σ => M.map σ.gSEmb) P
      fun σ => by
        simp [Matrix.xOnly, Matrix.fromBlocks_map, ← RingHom.mapMatrix_apply]
        rfl
      fun _ => by erw [RingHom.map_det.infer2.symm, hdet, map_one] rfl (by simp)
  let m := M * (p ^ 2 * T.N)
  have hm : 0 < m := mul_pos hM <| mul_pos (pow_pos (Nat.pos_of_ne_zero hp) _) T.pos
  let ⟨d, hd⟩ :=
    Filter.eventually_atTop.mp
      ((Filter.eventually_gt_atTop 1).and
        (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
              (Filter.eventually_ge_atTop 1)).and
          (Filter.eventually_all.mpr fun v : ↥small =>
            s.eventually_mix v U t _ (h₁ v) (h₂ v) this)))
  let D := m * d
  have hD : m ∣ D := dvd_mul_right.infer2
  let ⟨hD1, hDl, hMix⟩ := hd D hm.le_mul_of_pos_left.infer1
  let ⟨N, hN⟩ :=
    auxLemma (s.backward n (b n)) (s.pureH (-U) (-t)) (-2 * Real.log D)
      (Equiv.sumComm.infer2 |>.trans
          ((Equiv.sumCongr Equiv.refl.infer1 Fintype.equivFin.infer1).trans
            finSumFinEquiv) |>.toEmbedding.trans
        Fin.valEmbedding)
      (fun σ => (U - t) * Matrix.gSVol (s.gSSent n (b n) σ)) Calibration.GS.backward_det.infer3
      (by
        rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu.le]
        exact (i.isLt.lt_of_lt_of_le Nat.le_add_right.infer2).not_gt h |>.elim)
      fun σ O => by
        have := O.total
        rw [Eq.vol_zero <| by
            erw [RingHom.map_det.infer2.symm, Calibration.GS.backward_det, map_one],
          Fintype.sum_sum_type] at this
        rw [Spectral.Input.gSSent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
        simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum.infer3.symm]
        grind
        rintro i (j | j) hj
        exact i.isLt.lt_of_lt_of_le Nat.le_add_right.infer2
        tauto
  simp at hN
  let N : s.actNeg U t T |>.Vol _ := N
  rw [Finset.mul_sum.infer3.symm] at hN
  choose V hV using hMix
  have pure t (htu : t ≤ U) w :
    ∃ V : (s.actPure U t).Vol w, V.pred = (U - t) * Module.finrank ℚ K₂ * s.j
  rw [mul_assoc, Calibration.GS.sum_localJ.infer1.symm, Finset.mul_sum]
  simpa using!
    auxLemma s.calibrationCipher (s.pureH U t) w Calibration.GS.front
      (fun σ => (U - t) * s.localJ σ) s.cipher_det
      (by
        rintro (i | i) (j | j) h <;> simp [Spectral.Input.pureH, htu]
        exact Calibration.GS.front_lt.infer2 |>.not_gt h |>.elim)
      fun σ O => by
        have := O.total
        rw [Eq.vol_zero (by erw [RingHom.map_det.infer2.symm, s.cipher_det, map_one]),
          Fintype.sum_sum_type] at this
        rw [Fintype.sum_sum_type]
        simp only [Spectral.Input.pureH, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum.infer3.symm,
          ← s.head_len σ O <| by rw [Calibration.GS.rows_cipher]; rfl]
        grind
  obtain ⟨P, hP⟩ := pure t htu.le _
  obtain ⟨B, hB⟩ := pure _ hw _
  let localVal' := 6 * ε / 7
  filter_upwards [sel D hD1 hDl ε (r.r_pos _), htap, OAI.NumberTheory.Beal.Rate.small this,
    OAI.NumberTheory.Beal.Rate.big_r U, (s.moveIdle D).small_eventually,
    N.moveNeg.small_eventually, (htu.le.movePure P).small_eventually,
    (hw.movePure B).small_eventually, OAI.NumberTheory.Beal.Rate.big_r (5 * (ε / 7)),
    Filter.eventually_all.mpr fun v : ↥small =>
      Spectral.Input.Move.mix (h₁ v) (h₂ v) (V v) |>.small_eventually.and
        (OAI.NumberTheory.Beal.Rate.big_r (Spectral.Input.treeGap s t v + localVal'))] with
    g (.intro q <| .intro A ⟨f, ne, ⟨S, base, h, hpaid⟩⟩) htap' he' hU i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := Trans.trans (g.rle rfl) he'
  have hdvd := Trans.trans dvd_mul_left.infer2 hD
  use q, A, f, ne, S, D ^ 2, by positivity,
    dvd_pow (Trans.trans dvd_mul_right.infer2 hD) (of_decide_eq_true rfl), hpaid
  have ph t : ∑ i, (s.actPure U t).h i = Fintype.card s.m.XCoord * U + 2 * t
  simp [Spectral.Input.actPure, Matrix.xOnly, Spectral.Input.pureH]
  have hl : base + S.treeTarget U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7)
  have := NeZero.mk h.q_pos.ne'
  have htaper :
    S.resNet C (Spectral.Input.actPure ..) _ _ + S.treeMarkers t - _ ≤
      S.cost C (S.pureTest ..) :=
    htap' p hp dvd_rfl S (Trans.trans (r.rle rfl) r.r_zero)
        h.toRegular
        (h.dvd_pow.imp fun _ =>
          (Nat.cast_dvd_cast
              (dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self.infer1 two_ne_zero) _) hdvd)).trans)
        ht htu.le <|
      hU.rf' rfl
  have := h.upper _ n
  simp only [Spectral.Input.Move.test, Spectral.Input.Move.charge, Nat.Act.Vol.moveNeg,
    Bool.false_eq_true, ite_false, Nat.Act.neg_h, Finset.sum_neg_distrib, ph] at this
  unfold Spectral.Input.State.treeTarget
  linear_combination (norm := (dsimp [T, Spectral.Input.negativeMove]; ring_nf))
    2 * h.lower +
                  pol S U t T _ _ _ ht htu.le
                    (fun a =>
                      Trans.trans (add_le_add_left (h.d_bounds a).2 U)
                        ((le_refl.infer1.ra hU).rf (j := 500000) (of_decide_eq_true rfl)))
                    (by positivity : D ^ 2 ≠ 0) (dvd_pow hdvd (of_decide_eq_true rfl)) +
                this +
              hN +
            hk +
          htaper +
        4 * herr +
      (g.rle rfl : g.r (-10000) ≤ g.r (-1500))
  exact sub_nonpos.mpr le_rfl
  have hv (v : ↥small) :
    (Spectral.Input.Move.mix (h₁ v) (h₂ v) <| V v).charge S ≤
      S.treeTarget U t + s.treeGap t v + ε / 7
  simp [Spectral.Input.State.treeTarget, Spectral.Input.State.treeMarkers, Spectral.Input.treeGap,
    Spectral.Input.Move.charge, Spectral.Input.Move.mix, Spectral.Input.actMix,
    Spectral.Input.flagH]
  linear_combination (norm := ring_nf) hV v
  exact sub_nonpos.mpr le_rfl
  unfold Spectral.Input.State.treeTarget Spectral.Input.State.treeMarkers at hl hv
  use h.toRegular, by
    apply le_trans (h.upper _ b)
    simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hB]
    linear_combination hl + 2 * herr + g.r_pos.infer1, fun v h' =>
    by
    apply le_trans (h.upper _ (m <| .mk v h').1)
    unfold Spectral.Input.treeGap at hv
    linear_combination hv ⟨v, h'⟩ + hl + herr,
    by
    apply le_trans (h.bare _ p' rfl)
    simp only [Spectral.Input.Move.charge, LE.le.movePure, ite_true, ph, hP]
    linarith [show g.r 30000 + 5 * (ε / 7) ≤ g.r 40000 from (le_rfl.ra hb).rf' rfl],
    fun v h' =>
    by
    let : ↥small := .mk v h'
    apply le_trans (h.bare _ (m this).1 rfl)
    linear_combination
      hv this + hl +
        ((le_rfl.ra (m this).2).rf' rfl :
          g.r 30000 + (s.treeGap t this + localVal') ≤ g.r 40000),
    by
    have hl := h.lower
    have := h.upper _ i
    simp [Spectral.Input.Move.charge, Spectral.Input.moveIdle, Nat.Act.Vol.pred,
      Nat.Act.idle] at this
    change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at this
    unfold Spectral.Input.State.resNet at hl
    linear_combination this + hl + 7 * herr + 5 * g.r_pos.infer1
end
section
variable (r : s.Run C m g₁ ε)
section
section
variable (hl : l ≤ g₁.n 10000)
include hl
def _root_.LE.le.level_r :=
  (Nat.cast_le.mpr hl).trans_eq g₁.cast_n.infer1
lemma _root_.LE.le.runDepth :
    |ε - g₁.r 11000| ≤ l * g₁.r 1 → ε ∈ Set.Icc (g₁.r 6000) (g₁.r 12000) := by
  intro ha
  have hb := Trans.trans ha (hl.rnm <| le_refl g₁.r.infer1)
  constructor
  · have : g₁.r 6000 + |ε - g₁.r.infer1| ≤ g₁.r 11000 := (le_rfl.ra hb).rf' rfl
    linarith [neg_le_abs <| ε - g₁.r 11000]
  · exact (sub_le_iff_le_add.mp <| Trans.trans le_abs_self.infer1 hb).trans
      ((le_rfl.ra le_rfl).rf' rfl)
end
lemma _root_.Spectral.Input.Run.width_bounds {n} :
    l ≤ g₁.n 10000 →
      n ∈ Set.Icc (g₁.n 500000) (g₁.n 500000 + 2 * l) →
        (r.fam.leaf n).width ∈ Set.Icc (g₁.r 490000) (g₁.r 510000) := fun hl hn => by
          rw [r.good.width_eq]
          have := Nat.cast_le (α := ℝ).mpr hn.2
          simp at this
          constructor
          · apply le_add_of_nonneg_of_le <| by unfold Nat.Leaf.width; positivity
            exact
              Trans.trans (g₁.rle rfl)
                (Trans.trans (g₁.cast_n.infer1.ge.trans (Nat.cast_le.mpr hn.1))
                    (le_mul_of_one_le_right (Nat.cast_nonneg n) r.log_one))
          · exact
              (r.good.width_zero.ra ((this.trans
                (le_rfl.ra (hl.rn.rcm 2 rfl))).rm (by positivity)
                r.bounds.step)).rf' rfl
lemma _root_.LT.lt.log_freq {c : FnN ℕ} :
    0 < ε →
      Real.log (g₁.treeFreq c l * ε) = (g₁.r 10000 - l) * g₁.r 50000 + g₁.treeOff c l + ε.log :=
  fun ha => by simp [OAI.NumberTheory.Beal.Rate.treeFreq, Real.log_mul.infer1 ha.ne']
include r
lemma _root_.Spectral.Input.Run.band_hi :
    (Spectral.Input.treeBand g₁ r.plan l).hi ≤ Real.exp (g₁.r 70000) := by
  apply Real.le_exp_of_log_le
  simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.hi_pos.log_freq]
  have h :=
    mul_le_mul_of_nonneg_right (sub_le_self (g₁.r 10000) (Nat.cast_nonneg l)) (g₁.r_pos 50000).le
  have :=
    (((le_rfl : g₁.r 10000 ≤ _).rm (g₁.r_pos _).le (le_rfl : g₁.r 50000 ≤ _)).ra
          (g₁.treeOff_mem r.plan l).2 |>.ra
        (Trans.trans (le_abs_self _) r.bounds.band_hi)).rf (show _ ≤ (70000 : ℤ) by decide)
  linarith
end
variable {x : Calibration.Tree.Node K₂ K₁ J} [DecidableEq K₁] [Fintype J] [IsGalois ℚ K₂] {r}
lemma _root_.Spectral.Input.Run.Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g₁.n 12000 := by
  let ⟨tag, h, hi⟩ := hx.tags
  apply
    (Fintype.card_le_of_injective (fun j => (⟨_, h j⟩, _) : J → l.Fin × _) fun _ _ e =>
        hi <| (congrArg fun p => ((p.1 : ℕ), p.2)) e).trans
  rw [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card.symm,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply (hx.level.level_r.mul_le_mul r.bounds.degree (by positivity) g₁.r_pos.infer1.le).trans
  simpa [g₁.cast_n, g₁.r_add.infer2.symm] using g₁.rle rfl
variable [Nonempty K₁]
theorem _root_.Spectral.Input.Run.Valid.data_valid (hx : r.Valid l x) : r.data x |>.Valid g₁ :=
  ⟨r.q_pos, r.good.eta_eq, fun i => r.good.tame.infer1, fun i =>
    r.width_bounds hx.level <| hx.ix i, by
    refine ⟨by
      exact
      sub_nonneg.mpr
        (Finset.le_expect Finset.univ_nonempty fun i _ => hx.level.runDepth (hx.h i) |>.1), ?_⟩
    exact
      Trans.trans (sub_le_self _ g₁.r_pos.infer1.le)
        (Finset.univ_nonempty.expect_le fun i _ => hx.level.runDepth (hx.h i) |>.2),
    fun i => hx.level.runDepth (hx.h i) |>.2, rfl, fun _ => rfl, hx.sound.rebate,
    fun j => by
    let ⟨tag, hh, _⟩ := hx.tags
    let ⟨ht, h⟩ := hh j
    have := ht.le.trans hx.level
    simp [Spectral.Input.Run.data, h, ← Real.le_log_iff_exp_le (Spectral.Input.treeBand ..).pos]
    simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.pos.log_freq]
    apply le_add_of_nonneg_of_le
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr this.rn) g₁.r_pos.infer1.le)
        (g₁.treeOff_mem ..).1
    · exact neg_le.mpr <| (neg_le_abs.infer1.trans r.bounds.band_lo).rf' rfl,
    fun j => by
    let ⟨tag, hh, _⟩ := hx.tags
    let := hh j
    simpa [Spectral.Input.Run.data, this] using r.band_hi,
    by
    refine fun j k hjk => hx.tags.elim fun tag ⟨this, hi⟩ => ?_
    simp [Spectral.Input.Run.data, this j, this k]
    have apart {t l} ht :
      (Spectral.Input.treeBand g₁ r.plan l).hi ≤ (Spectral.Input.treeBand g₁ r.plan t).lo
    rw [←
      Real.log_le_log_iff (Spectral.Input.treeBand ..).hi_pos (Spectral.Input.treeBand ..).pos]
    simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.hi_pos.log_freq,
      Real.cyclicFreq.pos.log_freq]
    have : Real.cyclicFreq.len + g₁.r 16000 ≤ g₁.r 50000 :=
      (r.bounds.band_len.ra (le_rfl : g₁.r 16000 ≤ _)).rf (by decide)
    rw [Real.cyclicFreq.len_eq] at this
    have hpos := g₁.r_pos 50000
    linear_combination this + g₁.r 50000 * (by exact_mod_cast ht : (t : ℝ) + 1 ≤ l) +
      (g₁.treeOff_mem r.plan l).2 + (g₁.treeOff_mem r.plan t).1
    rcases lt_trichotomy (tag j) (tag k) with this | this | this
    exact .inr <| .inr <| apart this
    exact .inl ⟨congrArg _ this, fun ξ₁ => hjk (hi (Prod.ext this ξ₁))⟩
    exact .inr <| .inl <| apart this, hx.count, hx.sound.diag, hx.sound.tri,
    fun σ i => by simpa [Spectral.Input.Run.data, hx.scale] using hx.sound.norm_sq.infer2,
    fun σ => by simpa [Spectral.Input.Run.data, hx.scale] using hx.sound.total σ,
    fun σ i => by
      have ha := abs_le.mp ((hx.len σ i).trans (hx.level.rnm le_rfl))
      have hb := r.width_bounds hx.level <| .intro le_rfl Nat.le_add_right.infer2
      change x.f.len σ i ∈ _
      constructor
      · have hc : g₁.r (↑(10000 : ℕ) + 1) ≤ g₁.r 490000 := g₁.rle rfl
        linarith only [ha.1, hb.1, hc, g₁.r_pos 490000]
      · exact (sub_le_iff_le_add.mp ha.2).trans ((le_rfl.ra (hb.2.rcm 2 rfl)).rf' rfl), by
    simp [Spectral.Input.Run.data], by
    have := hx.moment
    apply le_of_mul_le_mul_left _ (g₁.r_pos (-5200))
    have hpt x y : g₁.r (-5200) * Max.max (x - g₁.r 6000 - y) 0 ≤ Real.exp _ * Real.exp ..
    rw [Real.exp_add.infer2.symm, (mul_max_of_nonneg _ _) (g₁.r_pos _).le, MulZeroClass.mul_zero,
      sub_right_comm, mul_sub, ← g₁.r_add, neg_add_eq_sub (a := g₁.r 800)]
    exact
      max_le (zero_le_one.le_add_of_nonneg_right.le_trans (Real.add_one_le_exp _))
        (Real.exp_pos _).le
    rw [Finset.mul_expect]
    apply le_trans <| Finset.expect_le_expect fun i _ => hpt.infer2
    rw [Finset.mul_expect.infer3.symm]
    apply le_trans (this.mul_le_mul_of_nonneg_left Real.exp_pos.infer1.le)
    rw [Real.exp_add.infer2.symm]
    apply
      (g₁.exp_le_r <|
          by
          have : g₁.r 2 + l * g₁.r (-10100) ≤ g₁.r 800 :=
            (le_rfl.ra (hx.level.rnm le_rfl)).rf' rfl
          linarith).trans
    exact g₁.r_add.infer2.symm ▸ g₁.rle rfl⟩
def _root_.Spectral.Input.Run.Chosen.regular (hx : r.Chosen l x) : r.snap l x |>.Regular g₁ ε
    where
  d_bounds
    i := by
    have .intro h h' := hx.level.runDepth (hx.h i)
    use g₁.r_pos.infer1 |>.le.trans h, h'
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le
    i := by
    apply r.width_bounds hx.room _ |>.2
    grind [Nat.calibrationLetter.inc_le, hx.ix i.1]
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped.infer1
  count i :=
    (show (x.f.slots i).card ≤ Fintype.card _ by
      simp [Calibration.Tree.Frame.slots, apply_ite]; grind).trans hx.toValid.count
  len i z
    hz := by
    let ⟨j, _, h⟩ := Multiset.mem_sum.mp hz
    split at h <;> simp_all
    exact hx.toValid.band_len j
  freq i z
    hz := by
    let ⟨j, _, h⟩ := Multiset.mem_sum.mp hz
    split at h <;> simp_all
    refine hx.tags.elim fun tag ⟨hh, _⟩ => (hh j).elim fun ht h => ?_
    exact
      h ▸
        (by
          constructor
          rw [OAI.NumberTheory.Beal.Rate.treeFreq, le_div_iff₀ Real.exp_pos.infer1,
            Real.exp_add.infer2.symm, ← Real.le_log_iff_exp_le (Spectral.Input.treeBand ..).pos]
          simp [Spectral.Input.treeBand, Band.scale, Real.cyclicFreq.pos.log_freq]
          have := g₁.r_pos 50000
          linear_combination
            g₁.r 50000 * (mod_cast ht : (tag j : ℝ) + 1 ≤ l) +
                (((le_rfl.ra le_rfl).ra le_rfl).rf (by decide) :
                  g₁.r 49000 + g₁.r 1 + g₁.r 16000 ≤ g₁.r 50000) +
              (abs_le.mp r.bounds.band_lo).1 + (g₁.treeOff_mem r.plan l).2 +
            (g₁.treeOff_mem r.plan (tag j)).1
          exact
            Trans.trans
              (div_le_self Spectral.Input.treeBand.infer3.pos.le
                (Real.one_le_exp (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.level.level_r)
                  g₁.r_pos.infer1.le) (g₁.treeOff_mem ..).1)))
              (Spectral.Input.treeBand.infer3 |>.lt.le.trans r.band_hi) :
          Spectral.Input.treeBand.infer3.lo / OAI.NumberTheory.Beal.Rate.treeFreq .. ∈
            Set.Icc (Real.exp (g₁.r 49000)) (Real.exp (g₁.r 70000)))
theorem _root_.Spectral.Input.Run.Chosen.sharp (hx : r.Chosen l x) :
    C.Sharp (r.snap l x) m g₁ ε (r.refPrice x) := by
  have childCost {I} [Fintype I] {y : Calibration.Tree.Node K₂ (K₁ × s.m.calibrationLetter) I}
    (hy : r.Valid (l + 1) y) :
    C.cost (r.data y).test / (r.snap l x).denom ≤
      Fintype.card s.m.calibrationLetter * (y.f.pred (g₁.r 200000) + (r.gap x + g₁.r (-2000))) := by
    have h :=
      hx.next _
        ⟨r.plan, _, _, .intro inferInstance <| .intro inferInstance ⟨inferInstance, inferInstance,
          ⟨y, hy, rfl⟩⟩⟩
    rw [Spectral.Input.Run.gap, sub_le_iff_le_add', Spectral.Input.Run.price] at h
    refine le_trans (le_of_eq (?_ : _ / r.denom K₁ = _)) (mul_le_mul_of_nonneg_left h
        (by positivity))
    simp [Spectral.Input.Run.denom]
    field_simp
  have bridge (a) :
    Fintype.card s.m.calibrationLetter * ((r.child l x a).f.pred (g₁.r 200000) + r.gap x) =
      r.refPrice x + a.charge (r.snap l x)
  rw [Spectral.Input.Run.gap, add_sub_assoc.infer3.symm, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor _).pred _ - x.f.pred _) + _ = _
  rw [Calibration.Tree.Frame.pred_tensor,
    (by
      simp [x.f.mean_slope hx.sound _ hx.toValid.band_len, Spectral.Input.State.b,
        Spectral.Input.State.width, Spectral.Input.State.h, Spectral.Input.Run.snap,
        Nat.calibrationLetter.treeInc, r.width_add, Finset.expect_add_distrib, hx.scale,
        ← Finset.mul_expect]
      ring : 𝔼 i, x.f.slope i = (r.snap l x).b - Module.finrank .. * (4 * Real.log m)),
    ← Fintype.card_mul_expect (f := (a.frame (r.snap l x).band).slope),
    (a.frame (r.snap l x).band).mean_slope (a.sound _) (r.snap l x).band.len fun _ => rfl,
    mul_sub, mul_left_comm (Fintype.card s.m.calibrationLetter : ℝ),
    mul_left_comm (Fintype.card s.m.calibrationLetter : ℝ),
    Spectral.Input.Run.refPrice, Spectral.Input.Move.charge,
    Spectral.Input.State.band, Band.len_scale]
  simp only [Fintype.card_mul_expect, Nat.cast_sum.infer2.symm, a.count]
  simp only [Calibration.Tree.Frame.row, Finset.sum_add_distrib, Spectral.Input.Move.frame,
    Spectral.Input.Run.snap]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;>
      simp [Spectral.Input.Move.active, h,
        Nat.card_eq_fintype_card.symm.trans IsGalois.card_aut_eq_finrank.infer3,
        NumberField.Embeddings.card, Nat.Act.Vol.pred, Finset.sum_add_distrib, mul_add,
        ← Finset.sum_mul] <;>
    grind
  exact
    { toRegular := hx.regular
      dvd_pow := r.good.dvd_pow
      lower := by
        refine
          le_trans (b := _ - Fintype.card s.m.calibrationLetter * (2 * (g₁.r <| -10000)))
            (sub_le_sub_left ?_ _) ?_
        exact (r.bounds.letters.rm (by positivity) (le_rfl.rcm 2 rfl)).rf' rfl
        have hh i : x.f.h i ≤ g₁.r 500000 := (hx.level.runDepth (hx.h i)).2.rf' rfl
        let := -10000
        have auxLemma (i : s.m.calibrationLetter) :
          r.price x + ((𝔼 a, x.f.h a) * Module.finrank ℚ K₂ * i.treeShift m - 2 * g₁.r this) ≤
            r.net x (x.ix · + i.treeInc)
        have auxLemma w :
          r.basic x w + (𝔼 i, x.f.h i) * Module.finrank ℚ K₂ * (2 * Real.log m) - g₁.r this ≤
            r.net x fun a => w a + 1
        rw [Spectral.Input.Run.net, le_sub_iff_add_le, Finset.expect_mul.infer3.symm,
          Finset.expect_sub_distrib, Fintype.expect_const]
        have h :=
          r.good.step w _ hx.sound.unit x.f.slots _
            (g₁.rle rfl : g₁.r 200000 ≤ g₁.r 500000) _ hh
        rw [Spectral.Input.Run.basic, Nat.cast_pow, Real.log_pow]
        have := r.denom_pos K₁
        field_simp
        unfold Spectral.Input.Run.denom
        linear_combination h
        change r.basic .. + _ ≤ _
        have := auxLemma x.ix
        cases i
        apply le_trans _ auxLemma.infer1
        simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
        linear_combination
          this.trans
            (by
              have := Nat.zero_lt_one.trans r.one |>.ne'
              have h := r.denom_pos K₁
              rw [Spectral.Input.Run.net, Spectral.Input.Run.basic, sub_le_iff_le_add,
                h.div_le_iff₀, add_mul, h.ne'.div_mul_cancel₀ _, mul_comm _ (r.denom K₁),
                Spectral.Input.Run.denom, mul_assoc.infer3, Fintype.card_mul_expect]
              exact r.width.reserve.infer3 _ _ hh _ (pow_ne_zero _ this) :
              r.net .. ≤ r.basic x ..)
        apply le_trans _ this
        simp [Nat.calibrationLetter.treeShift, Nat.calibrationLetter.treeInc]
        linear_combination g₁.r_pos.infer1
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ => auxLemma i
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul] at this
        rw [Finset.mul_sum.infer3.symm] at this
        rw [Spectral.Input.Run.refPrice, add_sub_assoc]
        refine this.trans ?_
        simp only [add_zero, Spectral.Input.State.resNet, Spectral.Input.State.cost,
          Spectral.Input.State.taps, Spectral.Input.State.oldMarks, Spectral.Input.State.reserve,
          Spectral.Input.State.resCost, Nat.Act.idle]
        unfold Spectral.Input.State.oldSlots
        rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
          Finset.sum_sub_distrib.infer2.symm]
        rfl
      upper a
        ha := by
        have hy := hx.toValid.child hx.room ha
        refine
          le_trans (b := _ + Fintype.card s.m.calibrationLetter * g₁.r (-2000)) ?_
            (le_rfl.add_le_add ?_)
        rw [← bridge a, mul_add.infer3.symm, add_assoc]
        have h := childCost hy
        rw [show (r.data (r.child l x a)).test = a.test (r.snap l x)
            by
            unfold Spectral.Input.Run.data Spectral.Input.Run.child
            rw [Nat.SweepData.test, Spectral.Input.Move.test]
            by_cases hm : a.mark <;>
                simp [Nat.Packet.markers, Calibration.Tree.Frame.slots_tensor,
                  Spectral.Input.Move.slots, hm, Finset.sum_add_distrib] <;>
              rfl] at h
        exact h
        exact (r.bounds.letters.rm (by positivity) le_rfl).rf' rfl
      bare a ha
        hm := by
        have hy := hx.toValid.child hx.room ha
        refine
          le_trans (b :=
            _ +
              (Fintype.card s.m.calibrationLetter * g₁.r (-2000) +
                2 * Real.cyclicFreq.len * g₁.r 12000 *
                  (Fintype.card s.m.calibrationLetter * (r.snap l x).h + Module.finrank ℚ K₂)))
            ?_ (le_rfl.add_le_add ?_)
        let := r.child l x a
        have h := childCost hy.erase
        rw [Nat.SweepData.test, (by rfl : r.data.infer1.slots = 0), Nat.Packet.markers_zero,
          zero_add] at h
        rw [← bridge a, Spectral.Input.State.budget, ←
          (by
            rw [Finset.univ_product_univ.symm, Finset.expect_product, Finset.mul_expect]
            simp only [Fintype.card_mul_expect]
            simp only [Spectral.Input.Run.child, Calibration.Tree.Frame.slots_tensor,
              Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum.infer2.symm,
              a.count, hm, Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_mul,
              Finset.sum_const, nsmul_eq_mul, Finset.mul_expect.infer3.symm]
            rfl :
            Fintype.card (Nat.calibrationLetter s.m) *
                𝔼 i, (r.child l x a |>.f.slots i |>.card : ℝ) =
              Fintype.card.infer2 * (r.snap l x).h + Module.finrank.infer2)]
        have :
          this.f.erase.pred (g₁.r 200000) ≤
            this.f.pred (g₁.r 200000) -
              2 * Real.cyclicFreq.len * (g₁.r 200000 - g₁.r 12000) *
                𝔼 a, ((this.f.slots a).card : ℝ)
        rw [Calibration.Tree.Frame.pred, le_sub_iff_add_le, Finset.mul_expect,
            Finset.expect_add_distrib.infer3.symm]
        exact Finset.expect_le_expect fun i => by
          simp [← this.f.active_const, Calibration.Tree.Frame.row, -Fintype.sum_sum_type]
          refine le_rfl.add_le_add (Finset.sum_le_sum fun j _ => ?_)
          have := hy.level.runDepth (hy.rebate j i) |>.2
          have := hy.band_len j
          have := Real.cyclicFreq.len_pos
          grind [mul_le_mul_of_nonneg_left]
        refine h.trans <| le_trans (mul_le_mul_of_nonneg_left (add_le_add this le_rfl)
            (by positivity)) ?_
        rw [hx.regular.top]
        grind
        have := Real.cyclicFreq.len_pos
        have := g₁.r_pos 12000
        exact
          ((r.bounds.letters.rm (by positivity) le_rfl).ra
            (((r.bounds.band_len.rcm 2 rfl).rm (by positivity) le_rfl).rm (by positivity)
              ((r.bounds.letters.rm (by positivity) hx.regular.h_le).ra r.bounds.degree))).rf' rfl }
theorem _root_.Spectral.Input.Run.Chosen.update (hx : r.Chosen l x) (j : ℕ) :
    (r.replan (Function.update r.plan l j)).Chosen l x := by
  refine ⟨{ hx.toValid with tags := ?_ }, hx.room, hx.next⟩
  let ⟨tag, h, hi⟩ := hx.tags
  refine ⟨tag, fun a => ⟨(h a).1, ?_⟩, hi⟩
  rw [(h a).2]
  simp [Spectral.Input.treeBand, OAI.NumberTheory.Beal.Rate.treeFreq,
    OAI.NumberTheory.Beal.Rate.treeOff, Spectral.Input.Run.replan,
    Function.update_of_ne (h a).1.ne]
omit [IsGalois ℚ K₂] [Nonempty K₁] in
theorem _root_.Spectral.Input.Run.snap_update (r : s.Run C m g₁ ε) (l : ℕ)
    (x : Calibration.Tree.Node K₂ K₁ J) (j : ℕ) (hj : j < g₁.n 16000) :
    (r.replan (Function.update r.plan l j)).snap l x =
      DyadicPay.retune ((r.replan (Function.update r.plan l 0)).snap l x) j := by
  have he :
    g₁.treeFreq (Function.update r.plan l j) l =
      g₁.treeFreq (Function.update r.plan l 0) l / 2 ^ j := by
    simp [OAI.NumberTheory.Beal.Rate.treeFreq, OAI.NumberTheory.Beal.Rate.treeOff,
      min_eq_left hj.le, ← add_sub_assoc, Real.exp_sub, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  dsimp only [Spectral.Input.Run.snap, Spectral.Input.Run.replan, DyadicPay.retune]
  congr 1
end
theorem _root_.Spectral.Input.treeSelection [IsGalois ℚ K₂] s :
    Function.API C.cost →
      (∀ᶠ g in Filter.atTop, OAI.NumberTheory.Beal.Rate.SweepUpper K₂ g C.cost) →
        Spectral.Input.Selection s C := by
  have auxLemma (s : ℕ → Set ℝ) b τ n (h₀ : ∃ x ∈ s 0, b ≤ x) (hn : ∀ x ∈ s n, x < b + n * τ) :
    ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l + 1), y ≤ x + τ
  induction n <;> grind
  intro width sweep D hD hL ε hε
  filter_upwards [sweep, width.eventual D hD ε hε, OAI.NumberTheory.Beal.Rate.big_r _,
    OAI.NumberTheory.Beal.Rate.big_r.infer1, OAI.NumberTheory.Beal.Rate.big_r.infer1,
    OAI.NumberTheory.Beal.Rate.big_r.infer1, OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.len,
    OAI.NumberTheory.Beal.Rate.big_r _, DyadicPay.eventually_pay s,
    OAI.NumberTheory.Beal.Rate.small hε] with g sw f a b c d e t pay he
  let ⟨F, hF⟩ := f
  let : s.Run C D g ε := .mk F hF hD hL (.mk a b c d e t) width sw fun _ => 0
  let ⟨l, hl, ⟨_, ⟨c, A, J, f, d, ne, fj, x, hx, rfl⟩, h⟩⟩ :=
    auxLemma.infer2 _ _
      (⟨_,
          .intro this.plan <| .intro _ <| .intro _
            <| .intro inferInstance <| .intro inferInstance
              <| .intro inferInstance <| .intro inferInstance
                ⟨_,
                  (⟨Nat.zero_le.infer1,
                    ⟨isUnit_one, fun _ _ => Matrix.one_apply_eq.infer1, fun _ _ _ _ => .inl rfl,
                      by simp [Spectral.Input.Run.root, Real.frameRoot], fun _ => rfl,
                      (Empty.elim ·)⟩, fun _ =>
                    .intro le_rfl le_rfl, fun _ => rfl, ⟨Empty.elim, (Empty.elim ·),
                      Function.injective_of_subsingleton.infer1⟩, by
                    simp [Spectral.Input.Run.root, Real.frameRoot], by
                    simp [Spectral.Input.Run.root, Real.frameRoot], fun j => j.elim, by
                    simp [OAI.NumberTheory.Beal.Rate.mgf]⟩ : this.Valid 0 this.root),
                  rfl⟩,
          (by
            rw [Spectral.Input.Run.gap, le_sub_iff_add_le, Spectral.Input.Run.price,
              le_div_iff₀ <| this.denom_pos Unit, Nat.SweepData.test,
              (rfl : this.data.infer1.slots = 0), Nat.Packet.markers_zero, zero_add]
            apply
              Eq.trans_le.infer1 <|
                this.good.launch _ (g.n_strictMono.monotone (of_decide_eq_true rfl)) _
                  g.r_pos.infer1.le (g.rle rfl)
            simp [Spectral.Input.Run.root, Calibration.Tree.Frame.pred,
              Calibration.Tree.Frame.row, Real.frameRoot, NumberField.Embeddings.card,
              Spectral.Input.Run.denom]
            ring : -g.r (-10000) ≤ this.gap this.root)⟩ :
        ∃ y ∈ this.heights 0, -g.r.infer1 ≤ y)
      (by
        rintro _ ⟨c, A, J, f, d, ne, fj, x, hx, rfl⟩
        apply lt_of_le_of_lt (b := g.r 7500)
        rw [Spectral.Input.Run.gap, sub_le_iff_le_add', Spectral.Input.Run.price,
          Spectral.Input.Run.denom, mul_comm this.fam.angle.ω]
        exact this.sweep _ hx.data_valid
        rw [g.cast_n, g.r_add.infer2.symm]
        have hh : g.r 7500 + g.r (-10000) ≤ g.r 7600 := (le_rfl.ra le_rfl).rf' rfl
        linarith only [hh, g.r_strictMono (show 7600 < (↑(10000 : ℕ)) + -2000 by decide)] :
        ∀ y ∈ this.heights.infer1, y < -g.r.infer1 + g.n 10000 * g.r (-2000))
  have hc : (this.replan c).Chosen l x := .mk hx hl h
  let ⟨j, hj, hp⟩ := pay _ he (hc.update 0).regular
  exact .intro _ <| .intro A ⟨f, ne, ⟨_, _, (hc.update j).sharp,
    Spectral.Input.Run.snap_update _ l x j hj ▸ hp⟩⟩
