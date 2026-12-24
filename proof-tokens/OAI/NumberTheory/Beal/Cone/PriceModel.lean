import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Beal.Mean.Refine
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

variable («K») [Field «K»]
structure _root_.Cone.PriceAt where
  av : AbsoluteValue «K» ℝ
  price : av.PlanePrice
  onto : Q x OVal x → E a av a = x

structure _root_.Cone.PriceModel where
  «K» : Type
  [field : Field «K»]
  core : Cone.PriceAt «K»

attribute [instance] Cone.PriceModel.field

variable {«K»} («p» : Cone.PriceAt «K»)
def _root_.Cone.PriceAt.ultra := p.price.ultra

/-- The subring of integers. -/
def _root_.Cone.PriceAt.int : Subring «K» where
  carrier := {a | p.av a ≤ 1}
  one_mem' := map_one p.av |>.le
  mul_mem'  ha hb :=
    map_mul .. K le.trans mul_le_of_le_one_left eK p.av.nonneg ha R hb
  zero_mem' := by simp
  add_mem'  ha hb := p.ultra .. |>.trans F ha.max_le hb
  neg_mem' {a} ha := by simp_all

theorem _root_.Cone.PriceAt.mem_int {a } : a ∈ p.int ↔ p.av a ≤ 1 := Iff.rfl

abbrev _root_.Cone.PriceAt.lab : Cone.PriceModel := .«mk» «K» «p»

variable («L» : Cone.PriceModel)
abbrev _root_.Cone.PriceModel.av  := L.core.av

abbrev _root_.Cone.PriceModel.price : L.av.PlanePrice := L.core.price

abbrev _root_.Cone.PriceModel.int  := L.core.int
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width
    should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

/-! ## Exponential -/

@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_bot : WithBot.expBot ⊥ = 0 := rfl

@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_coe (x : ℝ) : WithBot.expBot x = x.exp := rfl

@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_zero : WithBot.expBot 0 = 1 := Real.exp_zero

lemma _root_.ExtendedRiemannHypothesis.expBot_add x y : WithBot.expBot B x y = x.expBot * y.expBot
    := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma _root_.ExtendedRiemannHypothesis.expBot_strictMono : StrictMono WithBot.expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

def _root_.ExtendedRiemannHypothesis.expBot_injective :=
    ExtendedRiemannHypothesis.expBot_strictMono.injective

variable {x y}
@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_le_expBot : x.expBot ≤ WithBot.expBot y ↔ x ≤
    y := ExtendedRiemannHypothesis.expBot_strictMono.le_iff_le

@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_eq_expBot : x.expBot = WithBot.expBot y ↔ x =
    y := ExtendedRiemannHypothesis.expBot_injective.eq_iff

@[simp] lemma _root_.WithBot.expBot_nonneg x : Z WithBot.expBot x :=
    ExtendedRiemannHypothesis.expBot_le_expBot.mpr bot_le

@[simp] lemma _root_.ExtendedRiemannHypothesis.expBot_eq_zero : WithBot.expBot x = 0 ↔ x = ⊥ := by
    rw [← ExtendedRiemannHypothesis.expBot_bot, ExtendedRiemannHypothesis.expBot_eq_expBot]

/-! ## Logarithm -/

@[simp] lemma _root_.ExtendedRiemannHypothesis.logBot_zero : Real.logBot 0 = ⊥ := by
    simp [Real.logBot]

variable {a : ℝ}
lemma _root_.Ne.logBot_of_ne_zero : a ≠ 0 → a.logBot = a.log := ν ha ha.ite_eq_right

@[simp] lemma _root_.ExtendedRiemannHypothesis.logBot_eq_bot : a.logBot = ⊥ ↔ a = 0 := by
    simp [Real.logBot]

@[simp] lemma _root_.ExtendedRiemannHypothesis.logBot_one : Real.logBot 1 = 0 := by
    simp [Real.logBot]

@[simp] lemma _root_.ExtendedRiemannHypothesis.logBot_exp a : Real.logBot F Real.exp a = a := by
    simp [Real.logBot]

@[simp] lemma _root_.WithBot.logBot_expBot x : Real.logBot x.expBot = x := by induction x <;> simp

section
variable {b : ℝ} (ha : Z a)
include ha
lemma _root_.LE.le.expBot_logBot : a.logBot.expBot = a := by
  rcases ha.eq_or_lt with h | h
  simp [← h]
  rw [h.ne'.logBot_of_ne_zero, ExtendedRiemannHypothesis.expBot_coe, h.exp_log]

lemma _root_.ExtendedRiemannHypothesis.logBot_le_logBot (hb : Z b) : a.logBot ≤ b.logBot ↔ a ≤ b :=
    by
  rw [← ExtendedRiemannHypothesis.expBot_le_expBot, ha.expBot_logBot, hb.expBot_logBot]

def _root_.LE.le.logBot_mono (hab : a ≤ b) :=
  X ExtendedRiemannHypothesis.logBot_le_logBot ha F ha.trans hab mpr hab

end
lemma _root_.ExtendedRiemannHypothesis.logBot_mul a b : Real.logBot M a b = a.logBot + b.logBot :=
    by
  simp [Real.logBot,mul_eq_zero]
  split_ifs <;> simp_all [Real.log_mul]

/-! ## Scaling -/

@[simp] lemma _root_.ExtendedRiemannHypothesis.scaleBot_bot a : Real.scaleBot a ⊥ = ⊥ := rfl

/-- Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma _root_.Real.scaleBot_coe (a b : ℝ) : a.scaleBot b = ↑ M a b := rfl

section

attribute [local simp] Real.scaleBot_coe

@[simp] lemma _root_.ExtendedRiemannHypothesis.scaleBot_eq_bot : a.scaleBot x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma _root_.ExtendedRiemannHypothesis.scaleBot_one x : Real.scaleBot 1 x = x := by
    induction x <;> simp

@[simp] lemma _root_.ExtendedRiemannHypothesis.scaleBot_zero a : Real.scaleBot a 0 = 0 := by
    simpa using a.scaleBot_coe 0

lemma _root_.ExtendedRiemannHypothesis.scaleBot_add a x y : a.scaleBot B x y = a.scaleBot x +
    Real.scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma _root_.ExtendedRiemannHypothesis.scaleBot_scaleBot a b x : a.scaleBot F b.scaleBot x =
    Real.scaleBot M a b x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma _root_.Ne.scaleBot_injective : a ≠ 0 → a.scaleBot.Injective :=
    ν ha WithBot.map_injective ha.mul_right_injective₀

lemma _root_.LE.le.scaleBot_mono : Z a → Monotone a.scaleBot := by
  intro ha x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact J F mul_le_mul_of_nonneg_left ha

def _root_.LT.lt.scaleBot_strictMono (ha : OVal a) :=
  ha.le.scaleBot_mono.strictMono_of_injective ha.ne'.scaleBot_injective

/-! ## Basic soft maximum identities -/

variable {I : Type*} [Fintype I]
lemma _root_.ExtendedRiemannHypothesis.soft_zero (c : I → WithBot ℝ) : Real.soft 0 c =
    Finset.univ.sup c := ite_eq_left rfl

variable {«w» : ℝ}
/-- Exponential transform of a soft maximum at nonzero width. -/
lemma _root_.Not.expBot_soft (hw : «w» ≠ 0) (c : I → WithBot ℝ) :
    WithBot.expBot (Real.scaleBot «w»⁻¹ <| Real.soft «w» c) = S i WithBot.expBot (Real.scaleBot
        «w»⁻¹ <| c i) := by
  simp_all [Real.soft, ExtendedRiemannHypothesis.scaleBot_scaleBot,  LE.le.expBot_logBot,
      Finset.sum_nonneg]

@[simp] lemma _root_.ExtendedRiemannHypothesis.soft_eq_bot {c : I → WithBot ℝ} : «w».soft c = ⊥ ↔ Q
    i c i = ⊥ := by
  by_cases h : «w» = 0
  simp [h,ExtendedRiemannHypothesis.soft_zero]
  simp [Real.soft,h,Finset.sum_eq_zero_iff_of_nonneg cap WithBot.expBot_nonneg _]

@[simp] lemma _root_.ExtendedRiemannHypothesis.soft_empty [IsEmpty I] «w» (c : I → WithBot ℝ) :
    Real.soft «w» c = ⊥ := by simp

/-- Cost of soft maximum on identical entries. -/
lemma _root_.ExtendedRiemannHypothesis.soft_const [Nonempty I] «w» x :
    Real.soft «w» (fun _ : I => x) = x + ↑ M «w» w Real.log Fintype.card I := by
  by_cases h : «w» = 0
  simp [h,ExtendedRiemannHypothesis.soft_zero, Finset.sup_const Finset.univ_nonempty]
  refine h.inv_ne_zero.scaleBot_injective F ExtendedRiemannHypothesis.expBot_injective J
  rw [h.expBot_soft, Finset.sum_const, Finset.card_univ, ExtendedRiemannHypothesis.scaleBot_add,
      ExtendedRiemannHypothesis.expBot_add,
      Real.scaleBot_coe, h.inv_mul_cancel_left₀, ExtendedRiemannHypothesis.expBot_coe, Real.exp_log
          <| by positivity,
      nsmul_eq_mul, mul_comm]

section
variable (hw : Z «w»)
include hw
lemma _root_.LE.le.soft_mono {c d : I → WithBot ℝ} (h : Q i c i ≤ d i) : «w».soft c ≤ «w».soft d :=
    by
  rcases hw.eq_or_lt with hz | hp
  rw [← hz, ExtendedRiemannHypothesis.soft_zero, ExtendedRiemannHypothesis.soft_zero]
  grind
  rw [← inv_pos.mpr hp |>.scaleBot_strictMono.le_iff_le, ←
      ExtendedRiemannHypothesis.expBot_le_expBot, hp.ne'.expBot_soft,
      hp.ne'.expBot_soft]
  apply Finset.sum_le_sum
  simp [LE.le.scaleBot_mono F inv_nonneg.mpr hw eK h]

lemma _root_.LE.le.le_soft c (i : I) : c i ≤ «w».soft c := by
  rcases hw.eq_or_lt with hz | hp
  simpa [← hz, ExtendedRiemannHypothesis.soft_zero] using Finset.le_sup <| Finset.mem_univ i
  rw [← inv_pos.mpr hp |>.scaleBot_strictMono.le_iff_le, ←
      ExtendedRiemannHypothesis.expBot_le_expBot, hp.ne'.expBot_soft]
  apply Finset.single_le_sum _ F Finset.mem_univ i
  simp

lemma _root_.LE.le.soft_le_add_log_card {c : I → WithBot ℝ} (h : Q i c i ≤ x) :
    «w».soft c ≤ x + ↑ M «w» w Real.log Fintype.card I := by
  cases isEmpty_or_nonempty I
  simp
  simpa [ExtendedRiemannHypothesis.soft_const] using hw.soft_mono h

/-! ## Iterated soft maximum -/

/-! ## Continuity -/

end
noncomputable def _root_.ExtendedRiemannHypothesis.expIso : WithBot ℝ ≃o NNReal where
  toFun x := mk _ x.expBot_nonneg
  invFun a := Real.logBot a
  left_inv x := x.logBot_expBot
  right_inv a := NNReal.eq a.2.expBot_logBot
  map_rel_iff' := ExtendedRiemannHypothesis.expBot_le_expBot

@[fun_prop] lemma _root_.ExtendedRiemannHypothesis.continuous_expBot : Continuous WithBot.expBot :=
  NNReal.continuous_coe.comp ExtendedRiemannHypothesis.expIso.continuous

@[fun_prop] lemma _root_.ExtendedRiemannHypothesis.continuous_logBot : Continuous Real.logBot := by
  apply ExtendedRiemannHypothesis.expIso.symm.continuous.comp (continuous_id.abs.subtype_mk _ :
      Continuous ν x ⟨|x|,
    abs_nonneg _⟩) |>.congr
  intro x
  change Real.logBot |x| = x.logBot
  simp [Real.logBot]

lemma _root_.LT.lt.continuous_scaleBot : OVal a → Continuous a.scaleBot := by
  intro ha
  let : WithBot ℝ ≃o WithBot ℝ :=
    {
      toFun := a.scaleBot
      invFun := Real.scaleBot a⁻¹
      left_inv := by
          grind [ExtendedRiemannHypothesis.scaleBot_scaleBot,
              ExtendedRiemannHypothesis.scaleBot_one]
      right_inv := by
          grind [ExtendedRiemannHypothesis.scaleBot_scaleBot,
              ExtendedRiemannHypothesis.scaleBot_one]
      map_rel_iff' := ha.scaleBot_strictMono.le_iff_le }
  exact this.continuous

instance : ContinuousAdd <| WithBot ℝ where
  continuous_add := by
    simpa [← ExtendedRiemannHypothesis.expBot_add] using (by
      fun_prop : Continuous fun «p» : WithBot ℝ × WithBot ℝ => Real.logBot <| WithBot.expBot «p».1 *
          WithBot.expBot «p».2)

/-- Continuity of the soft maximum in all entries, at fixed nonnegative width. -/
lemma _root_.LE.le.continuous_soft (hw : Z «w») : Continuous <| «w».soft (I := I) := by
  rcases hw.eq_or_lt with hz | hp
  subst «w»
  unfold Real.soft
  simp
  fun_prop
  unfold Real.soft
  simp  [hp.ne'.ite_eq_right]
  have := hp.continuous_scaleBot
  have := LT.lt.continuous_scaleBot F inv_pos.mpr hp
  fun_prop

end
end

section
open RealInnerProductSpace

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» : Type} [Field «K»] (v : AbsoluteValue «K» ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha :
    OVal a)
def _root_.AbsoluteValue.ultraPow : IsNonarchimedean (v · ^ a) := μ x y Real.rpow_max eK v.nonneg
  eK v.nonneg ha.le ▸ Real.rpow_le_rpow eK v.nonneg Res hv ha.le

/-- Real power of an ultrametric absolute value. -/
def _root_.IsNonarchimedean.powAbs  : AbsoluteValue «K» ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow eK v.nonneg <| v.nonneg _]
  nonneg' x := by positivity
  eq_zero' x := Real.rpow_eq_zero eK v.nonneg ha.ne' R v.eq_zero
  add_le' x y := v.ultraPow hv ha .. R by apply max_le <;> simp <;> positivity

theorem _root_.Beal.powAbs_ultra : IsNonarchimedean G hv.powAbs v ha := v.ultraPow hv ha

theorem _root_.LE.le.bealWidth_scale [DecidableEq Plane] s {g } (hg : Z g) :
    Finset.flatWidth F s.image (g • ·) = g * Finset.flatWidth s := by
  by_cases hs : s.Nonempty
  simp [Finset.flatWidth, hs, hs.image, mul_left_comm g, ←
      MeasureTheory.integral_const_mul, Finset.sup'_image, Function.comp_def,
          real_inner_smul_right, hg.mul₀_sup']
  simp [Finset.flatWidth, hs]

variable {v}
def _root_.AbsoluteValue.PlanePrice.priceScale («P» : v.PlanePrice) {g : ℝ}
    (hg : OVal g) :
    AbsoluteValue.PlanePrice G P.ultra.powAbs v F inv_pos.mpr hg where
  val L «T» := Real.scaleBot g⁻¹ <| P.val (L.map (g • ·)) «T»
  ultra := P Beal.powAbs_ultra _
  val_eq_bot := by intros; rw [ExtendedRiemannHypothesis.scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L «M» «T» U := by
      rw [Layout.map_prod, P.val_tmul, ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L c «T» := by
    simp only [P.val_smul, IsNonarchimedean.powAbs, ExtendedRiemannHypothesis.scaleBot_add]
    rcases v.nonneg c |>.eq_or_lt with hx | hx
    simp [← hx, Real.zero_rpow V inv_pos.mpr hg ne']
    simp  [Real.logBot, hx.ne'.ite_eq_right, ite_eq_right V hx.rpow_pos_of_pos _ ne',
      Real.log_rpow hx, Real.scaleBot_coe]
  mono_kernel hf hi h := by
    apply LE.le.scaleBot_mono <| inv_nonneg.mpr hg.le
    apply P P.mono_kernel h
    simpa   using hf.map _
    intro i
    apply Real.rpow_le_rpow_iff eK v.nonneg zero_le_one F inv_pos.mpr hg |>.mp
    simpa  [IsNonarchimedean.powAbs] using hi i
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {«X» I} _ _ {s L «T»} hs hL hT := by
    rw [P.direct eK hs.image _, hg.le.bealWidth_scale]
    by_cases hw : s.flatWidth = 0
    rw [hw, MulZeroClass.mul_zero, ExtendedRiemannHypothesis.soft_zero,
        ExtendedRiemannHypothesis.soft_zero]
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ V inv_nonneg.mpr hg.le scaleBot_mono rfl
    simp [Real.soft, hw, hg.ne', ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_rev, mul_comm]
    intro a ha i j x y hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact hT b hb i j x y <| hr b rfl
    simpa   using hL.image_mono

variable («p» : Cone.PriceAt «K») {g : ℝ} (hg : OVal g)
/-- Use bigger units for both valuation and price. -/
def _root_.Cone.PriceAt.scale  : Cone.PriceAt «K» :=
    ⟨p.ultra.powAbs p.av _, p.price.priceScale hg, by
    intro x hx
    let mk «u» hu := p.onto _ F hx.rpow_pos_of_pos g
    use «u»
    change p.av «u» ^ g⁻¹ = _
    simp [hu, ← Real.rpow_mul hx.le, hg.ne']⟩

theorem _root_.Cone.PriceAt.scale_real {«X»} [Finite «X»] «L» («T» : «X» → «K») :
    V p.scale hg price.real L «T» = g⁻¹ * p.price.real F L.map (g • ·) «T» := by
  simp  [AbsoluteValue.FlexPrice.real, Cone.PriceAt.scale, AbsoluteValue.PlanePrice.priceScale]
  cases p.price.val _ «T» <;> simp [Real.scaleBot_coe]
end

section
open Topology

-- Revised for ShortFLT9, adapted from OpenAI.

variable (A «B» : Type) [Field A] [Field «B»]
/-- Ambient field with many generic variables indexed by value and label. -/
structure _root_.Gauss.Arena where
  emb : A →+* «B»
  var : ℝ → ℕ → «B»

variable {A «B»} (a : Gauss.Arena A «B»)
def _root_.Gauss.Arena.scale : ℝ → Gauss.Arena A «B» := ν g mk a.emb (a.var <| g*·)

variable («ν» : Type) [Finite «ν»]
/-- Choose distinct labels for a variable type. -/
def _root_.Gauss.Arena.num : «ν» ↪ ℕ := mk _ Countable.exists_injective_nat «ν» |>.choose_spec

variable {«ν»} («w» : «ν» → ℝ)
def _root_.Gauss.Arena.x j := a.var F «w» j <| Gauss.Arena.num «ν» j

def _root_.Gauss.Arena.eval := a.emb.eval₂Hom F a.x «w»

def _root_.Gauss.Arena.Generic («p» : Cone.PriceAt «B») := Q r Q n p.av G a.var r n = Real.exp J M r

section
variable {a : Gauss.Arena A «B»} {«p»} (h : a.Generic «p»)
include h
theorem _root_.Gauss.Arena.Generic.av_x «w» (j : «ν») : p.av G a.x «w» j = Real.exp (-«w» j) := h ..

theorem _root_.Gauss.Arena.Generic.scale {g } (hg : OVal g) : a.scale g K Generic p.scale hg :=
    by
  intro r n
  unfold Gauss.Arena.scale
  change p.av _ ^ g⁻¹ = _
  rw [h, ← Real.exp_mul]
  grind

end
variable {«K» A : Type} [Field «K»] [NumberField «K»] [Field A] (i : «K» →+* A)
/-- A common Gauss arena, one cold price, and a thermal law over every finite place
and temperature. Only positive temperatures are used. -/
structure _root_.RingHom.System where
  «B» : Type
  [field : Field «B»] [charZero : CharZero «B»]
  arena : Gauss.Arena A «B»
  cold : Cone.PriceAt «B»
  Ω : FinPlace «K» → ℝ → Type
  lab : ∀ {v t}, Ω v t → Cone.PriceAt «B»
  mean : Q v Q t Mean <| Ω v t
  av_base {v t } (ht : OVal t) (s : Ω v t) x :
    V lab s av w arena.emb i x = v.abv x ^ t
  generic_lab {v t} (s : Ω v t) : arena.Generic <| lab s

attribute [instance] RingHom.System.field RingHom.System.charZero

variable {i}
/-- A simultaneous zoom: outer ultrafilter, chosen vanishing-temperature samples,
and mean spaces of thermal sample sequences. -/
structure _root_.RingHom.System.Zoom («S» : i.System) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos j : OVal b j
  tendsto_b : Filter.Tendsto b U Filter.atTop
  /-- Simulating cold by vanishing temperatures. -/
  t : I → ℝ
  t_pos j : OVal t j
  tendsto_t : Filter.Tendsto (ν j b j * t j) U <| 𝓝 0
  cold : Q v Q j S.Ω ..
  calm_cold {v } (f : _ → Q r _ → _)
     : (Q n OVal n → Q r OVal r → Function.Bdd G f n r) → (Q n OVal n → Q r OVal r → Q s Z f n r s)
         →
         (Q n OVal n → Filter.Tendsto (ν r S.mean v r <| f n r) (𝓝[>] 0) F 𝓝 0) →
          Filter.Tendsto (ν j f F b j F t j <| cold v j) U F 𝓝 0
  /-- Thermal zoom at parameter κ. -/
  «Z» : FinPlace «K» → ℝ → Type
  pr : ∀ {v κ}, «Z» .. → Q j S.Ω v <| κ / b j
  mean : Q v Q κ Mean _
  fatou {v κ} (f : Q j S.Ω v J C κ F b j → ℝ)
      (hb : Q j Function.Bdd <| f j) (h0 : Q j Q s Z f j s) {g : «Z» v κ → ℝ} : g.Bdd →
          (Q z Q ε OVal ε → tail j U g z ≤ f j G pr z j + ε) → Q ε OVal ε →
          tail j U mean v κ g ≤ S.mean v _ F f j + ε
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
## Monomials
-/

variable {«ν» A «B» : Type}
/-- Pairing of an exponent vector with weights or log radii. -/
def _root_.Finsupp.gaussWt (d : «ν» →₀ ℕ) : (FnR «ν») →ₗ[ℝ] ℝ where
  toFun «w» := d.sum μ j n n * «w» j
  map_add'  := by simp [ mul_add]
  map_smul'  := by
    simp [ Finsupp.sum, Finset.mul_sum, mul_left_comm]

section
variable [CommMonoid A]
def _root_.Finsupp.gaussMon (d : «ν» →₀ ℕ) (x : «ν» → A)  := d.prod μ j n x j ^ n

theorem _root_.Finsupp.mon_radius {«F» } [FunLike «F» ..] [MonoidHomClass «F» ..]
    {f : «F»} {x : «ν» → A} {«w» } (h : Q j f F x j = Real.exp F «w» j) d :
    f F d.gaussMon x = Real.exp G Finsupp.gaussWt d «w» := by
  simp_all [Finsupp.gaussMon, Finsupp.prod, Finsupp.gaussWt, Finsupp.sum,  Real.exp_sum,
      Real.exp_nat_mul]
end

variable [CommSemiring A] [CommSemiring «B»]
theorem _root_.LE.le.gaussExpand {«P» } {D : Finset _}
    (h : P.support ⊆ D) (f : A →+* «B») (x : «ν» → «B») :
    f.eval₂Hom x «P» = ∑ d : D, d.val.gaussMon x * f F P.coeff d.val := by
  change MvPolynomial.eval₂ .. = _
  rw [MvPolynomial.eval₂_eq, h.sum_subset _, ← Finset.sum_attach]
  exact rfl.sum_congr cap mul_comm ..
  grind

section

variable {A «B» : Type} [Field A] [Field «B»]
  {«ν» «X» : Type}
def _root_.Finsupp.gaussCoeff («P» : «X» → MvPolynomial «ν» A) (d : «ν» →₀ ℕ) : «X» → A := ν x «P»
    x |>.coeff d

/-- A price on the arena is good if variables have the desired valuations
and coefficient extraction from a polynomial tensor is cheap. -/
structure _root_.Gauss.Arena.Good (a : Gauss.Arena A «B») «p»  where
  inj {«ν» : Type} [Finite «ν»] («w» : «ν» → ℝ) : Function.Injective <| a.eval «w»
  generic : a.Generic «p»
  lower {«ν» «X» : Type} [Finite «ν»] [Finite «X»]
    «w» {L : Layout ..} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {«P» : «X» → MvPolynomial ..} {D : Finset <| «ν» →₀ ℕ}
    (hD : Q x V «P» x support ⊆ D) {d} : d.gaussCoeff «P» ≠ 0 → p.price.real L (a.emb ∘
        d.gaussCoeff «P») - Finsupp.gaussWt d «w» ≤
      p.price.real L (a.eval «w» ∘ «P») + s.flatWidth * Real.log D.card

theorem _root_.Ne.eval_ne {a : Gauss.Arena A «B»} [Finite «ν»] {«w» } (h : Function.Injective <|
    a.eval
    «w»)
    {«P» : «X» → MvPolynomial «ν» A} : «P» ≠ 0 → a.eval «w» ∘ «P» ≠ 0 := by
  intro hP
  let mk x hx := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr <| by tauto

/-- Ability to extend prices while preserving boundedness of sets of absolute values. -/
def _root_.Gauss.Arena.Extending a   :=
  ∀ f : FnR A, ∃ g : FnR «B»,
    ∀ v («P» : AbsoluteValue.PlanePrice v),
      (Q x v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log <| v x) →
      E «p» Gauss.Arena.Good a «p» ∧
        (Q y p.av y ≤ g y) ∧
        (Q x p.av F a.emb x = v x) ∧
        ∀ {«X» } [Finite «X»] L («T» : «X» → A),
          p.price.real L J W a.emb «T» = P.real L «T»
end

/-!
## Intermediate product formula apparatus

A Gauss system satisfying the product formula inequality for constant tensors.
-/

variable {A «B» «K» : Type} [Field A] [Field «B»] [Field «K»] [NumberField «K»]
/-- ℓ¹ archimedean bound for an ordinary tensor. -/
def _root_.RingHom.gaussArch {«X» : Type} [Fintype «X»] i («T» : «X» → A) («M» : FnR («K» →+* ℂ)) :=
  ∀ σ : A →+* ℂ, S x ‖σ <| «T» x‖ ≤ Real.exp w «M» σ.comp i

/-- Comparison on integral constant tensors. -/
def _root_.Gauss.Arena.Dominates (a : Gauss.Arena A «B») («p» : Cone.PriceAt «B») (b : Gauss.Arena A
    «B») (q : Cone.PriceAt «B») :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → A},
    (Q x IsIntegral ℤ <| «T» x) →
    q.price.real L J W b.emb «T» ≤ p.price.real L J W a.emb «T»

open  BigOperators
structure _root_.RingHom.System.Core {i : «K» →+* A} («S» : i.System)  where
  cold_good : S.arena.Good S.cold
  good {v t} (s : S.Ω v t) : S.arena.Good F S.lab s
  dom {v t} (s : S.Ω v t) : S.arena.Dominates S.cold S.arena F S.lab s
  hom {«X» } [Finite «X»] L {«T» : «X» → A}
      (h : Q x IsIntegral ℤ <| «T» x) {g } (hg : OVal g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ «T») =
    S.cold.price.real L (S.arena.emb ∘ «T»)
  regular v t : ∃ _ : TopologicalSpace <| S.Ω v t, CompactSpace G S.Ω v t ∧
    X S.mean v t Regular ∧
    ∀ {«X» } [Finite «X»] (L : Layout Plane «X») «T»,
      Continuous fun s : S.Ω v t => S.lab s |>.price.real L «T»
  pf {«X» } [Fintype «X»] L {«T» : «X» → A}
     (hn : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x) {«M»} (h : i.gaussArch «T» «M»)
     «V» {t}: OVal t → ∑ v ∈ «V», v.place.weight * S.mean v t (ν s S.cold.price.real L
         (S.arena.emb ∘ «T») - (S.lab s).price.real L (S.arena.emb ∘ «T»)) ≤
      t * 𝔼 σ, «M» σ
end

section
open Classical Topology

-- Omitted unused declarations for ShortFLT, adapted from OpenAI.

variable («B» : Type)
/-- Inner stage; the finite set will allow approximation sequences, not just constants. -/
def _root_.Nat.Primes.LocalModel.ι := ℕ × Finset (ℕ → «B»)

/-- Exhaustion ultrafilter. -/
def _root_.Nat.Primes.LocalModel.U : Ultrafilter <| Nat.Primes.LocalModel.ι «B» := (Ultrafilter.of
    Filter.atTop : Ultrafilter <| ℕ × Finset (ℕ → «B»))

section
variable {«B»}
def _root_.Nat.Primes.LocalModel.ι.prec (i : Nat.Primes.LocalModel.ι «B»)  := u i.1

theorem _root_.Nat.eventually_ge_mem «k» (s : Finset <| ℕ → «B») : tail i F Nat.Primes.LocalModel.U
    «B» «k» ≤ Nat.Primes.LocalModel.ι.prec i ∧
    s ⊆ i.2 := by
  filter_upwards [Ultrafilter.of_le (Filter.atTop : Filter <| ℕ × Finset _) F
      Filter.eventually_ge_atTop fee «k» s]
    with i hi
  use hi.1.le_trans Res Nat.le_add_right, hi.2

theorem _root_.Nat.Primes.LocalModel.tendsto_prec : Filter.Tendsto Nat.Primes.LocalModel.ι.prec V
    Nat.Primes.LocalModel.U «B» toFilter Filter.atTop :=
  Filter.tendsto_atTop.2 ν «k» V «k».eventually_ge_mem ∅ mono μ _ hi hi.1

end
variable [Field «B»] [CharZero «B»] («p» : Nat.Primes)
/-- Data needed for an inner lab. -/
structure _root_.Nat.Primes.LocalModel extends Cone.PriceAt «B» where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty <| AlgebraicClosure ℚ →+* «B»
  /-- Lab scalars (includes strict integers and all algebraic local integers). -/
  O : Subring «B»
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  /-- Stage subrings included in the lab scalars; exhaustion even for sequences indexed
  by precision. -/
  «S» : Nat.Primes.LocalModel.ι «B» → Subring «B»
  S_le_O : Q i «S» i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → «B»), (Q n x n ∈ O) →
    tail i F Nat.Primes.LocalModel.U «B» x i.prec ∈ «S» i
  /-- Finite ring at this precision. -/
  «R» : Nat.Primes.LocalModel.ι «B» → Type
  [commRing : CommRing.Each «R»] [finite : Finite.Each «R»]
  π : Q i «S» i →+* «R» i
  π_surj : Q i Function.Surjective <| π i
  π_eq_zero : ∀ {i} x, π i x = 0 ↔ av x ≤ av p.val ^ i.prec

attribute [instance] Nat.Primes.LocalModel.commRing Nat.Primes.LocalModel.finite

variable {«B» «p»} («L» : Nat.Primes.LocalModel «B» «p») {i x y}
theorem _root_.Nat.Primes.LocalModel.mem_O_of_isIntegral : IsIntegral ℤ x → x ∈ L.O := ν hx
    L.mem_O_of_alg F
    L.ultra.abv_le_one_of_isIntegral hx hx.tower_top.isAlgebraic

def _root_.Nat.Primes.LocalModel.av_le_one (hx : x ∈ L.O) := L.mem_int.mp <| L.O_le_int hx

variable (hx : x ∈ L.S i)
def _root_.Nat.Primes.LocalModel.av_le_one_of_mem := L.av_le_one <| L.S_le_O i hx

def _root_.Nat.Primes.LocalModel.eventually_mem_S (hx : x ∈ L.O) :=
  L.eventually_mem_S_seq _ k hx

def _root_.Nat.Primes.LocalModel.av_p_pos := L.av.pos <| Nat.cast_ne_zero.mpr p.property.ne_zero

def _root_.Nat.Primes.LocalModel.threshold (i : Nat.Primes.LocalModel.ι «B»)  := L.av p.val ^ i.prec

theorem _root_.Nat.Primes.LocalModel.threshold_pos i : OVal L.threshold i := L.av_p_pos.pow_pos _

theorem _root_.Nat.Primes.LocalModel.threshold_lt i : L.threshold i < 1 :=
  L.av_p_lt.pow_lt_one₀ eK L.av.nonneg V Nat.succ_pos _ ne'

theorem _root_.Nat.Primes.LocalModel.tendsto_threshold : Filter.Tendsto L.threshold F
    Nat.Primes.LocalModel.U «B» <| 𝓝 0 :=
  tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt |>.comp
      Nat.Primes.LocalModel.tendsto_prec

instance (i ) : Nontrivial <| L.R i :=
  nontrivial_of_ne G L.π i 1 0 ν h by
  apply L.threshold_lt i |>.not_ge
  simpa [Nat.Primes.LocalModel.threshold] using L.π_eq_zero _ h

/-- Reduction of general elements, outside `S` dummy. -/
def _root_.Nat.Primes.LocalModel.red i (x : «B»)  :=
  if h : x ∈ L.S i then L.π i mk x h else 0

theorem _root_.Nat.Primes.LocalModel.red_of_mem : L.red i x = L.π i mk x hx := dite_eq_left hx

@[simp] theorem _root_.Nat.Primes.LocalModel.red_coe (x : L.S i) : L.red i x = L.π i x :=
    L.red_of_mem x.property

variable (hy : y ∈ L.S i)
def _root_.Nat.Primes.LocalModel.red_eq_iff :
    L.red i x = L.red i y ↔ L.av C x y ≤ L.threshold i := by
  simpa only [L.red_of_mem hx, L.red_of_mem hy] using by
    rw [← sub_eq_zero, ← map_sub]
    exact L.π_eq_zero _

@[simp] theorem _root_.Nat.Primes.LocalModel.red_zero i : L.red i 0 = 0 :=
  L.red_of_mem _ R map_zero _

@[simp] theorem _root_.Nat.Primes.LocalModel.red_one i : L.red i 1 = 1 :=
  L.red_of_mem _ R map_one _

def _root_.Nat.Primes.LocalModel.red_add : L.red i B x y = L.red i x + L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_add F L.π i ⟨x, hx⟩ mk y hy

def _root_.Nat.Primes.LocalModel.red_mul : L.red i M x y = L.red i x * L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_mul F L.π i ⟨x, hx⟩ mk y hy

def _root_.Nat.Primes.LocalModel.red_sub : L.red i C x y = L.red i x - L.red i y := by
  rw [L.red_of_mem _, L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub F L.π i ⟨x, hx⟩ mk y hy

section
include hx
theorem _root_.Nat.Primes.LocalModel.red_pow n : L.red i J G x n = L.red i x ^ n := by
  rw [L.red_of_mem hx, ← map_pow]
  exact L.red_of_mem _

end
@[simp] theorem _root_.Nat.Primes.LocalModel.red_natCast i (n : ℕ) : L.red i n = n := by
  simpa using V L.red_coe _ trans Res map_natCast

theorem _root_.Nat.Primes.LocalModel.lift_aux i x : ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) :=
    by
  by_cases hx : x = 0
  simp_all
  let mk y hy := L.π_surj i x
  use y, y.property, L.red_coe y R hy, by tauto

/-- Chosen lift to the lab integers. -/
def _root_.Nat.Primes.LocalModel.lift i x   := L.lift_aux i x |>.choose

theorem _root_.Nat.Primes.LocalModel.lift_mem x : L.lift i x ∈ L.S i := L.lift_aux
    ..|>.choose_spec.1

theorem _root_.Nat.Primes.LocalModel.lift_av x : L.av G L.lift i x ≤ 1 := L.av_le_one_of_mem <|
    L.lift_mem x

@[simp] theorem _root_.Nat.Primes.LocalModel.red_lift x : L.red i G L.lift i x = x := L.lift_aux
    ..|>.choose_spec.2.1

def _root_.Nat.Primes.LocalModel.lift_red_sub :=
  L.red_eq_iff eK L.lift_mem hx eK L.red_lift
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

abbrev _root_.Nat.Primes.Modp («p» : Nat.Primes) («R» : Type) [CommRing «R»] := «R» ⧸ Ideal.span {T
    p.val «R»}

abbrev _root_.Nat.Primes.modp «p» {«R» } [CommRing «R»] : «R» →+* Nat.Primes.Modp «p» «R» :=
    Ideal.Quotient.mk _

/-- Residue labels in lab `L`, whose reductions eventually give a ring
homomorphism modulo p. -/
lemma _root_.Segre.labels {«B»} [Field «B»] [CharZero «B»] {«p»} («L» : Nat.Primes.LocalModel «B»
    «p») («F» : Type) [Field «F»] [Finite «F»] [p.val.CharP «F»] :
    ∃ l : «F» → «B»,
      ((Q x l x ∈ L.O) ∧
       (Q x L.av (l x ^ Nat.card «F» - l x) < 1) ∧
       Q x Q y x ≠ y → L.av (l x - l y) = 1) ∧
      tail i F Nat.Primes.LocalModel.U «B» ∃ φ : «F» →+* Nat.Primes.Modp .., Q x p.modp G L.red i F
          l x = φ x
          := by
  let := ZMod.castHom F dvd_refl p.val «F» |>.toAlgebra
  let localVal := p.val.ZMod
  let pb := Field.powerBasisOfFiniteOfSeparable localVal «F»
  have : Function.Surjective G Algebra.algebraMap ℤ localVal := ZMod.intCast_surjective
  let mk g receipt hg hd hm := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts _ |>.mpr k this _) <| minpoly.monic pb.isIntegral_gen
  have hrep y : E f Polynomial.aeval pb.gen G Polynomial.map G Algebra.algebraMap ℤ localVal f = y
  obtain ⟨r,-,hr⟩ := pb.exists_eq_aeval y
  obtain ⟨f,rfl⟩ := r.map_surjective _ this
  simp_all
  choose s hs using hrep
  obtain ⟨e⟩ := L.hasQbar
  let mk y hy :=
      IsAlgClosed.exists_aeval_eq_zero F AlgebraicClosure ℚ g p
      Polynomial.natDegree_pos_iff_degree_pos.mp hd.symm ▸ minpoly.natDegree_pos
      pb.isIntegral_gen
  let x := e y
  have eval {A «R» } [CommRing A] [CommRing «R»] (f : A →+* «R») x g :=
      Polynomial.aeval_algHom_apply f.toIntAlgHom x g |>.symm
  have hx : Polynomial.aeval x g = 0
  erw [← eval, hy, map_zero]
  have  := L.mem_O_of_isIntegral receipt g hm hx
  let l y := Polynomial.aeval x <| s y
  have special (A : Subring «B») hxA {«R»} [CommRing «R»] (f : A →+* «R») :
      ∃ (r : «F» → A) (φ : «F» →+* Nat.Primes.Modp ..),
        (Q y l y = r y) ∧ Q y p.modp w f r y = φ y
  let : A := .«mk» x hxA
  let «G» := p.modp.comp f
  let alg := X ZMod.castHom w ringChar.dvd (map_natCast ..).symm.trans F (P
      Ideal.Quotient.eq_zero_iff_dvd).mpr dvd_rfl F p.Modp «R» toAlgebra
  have h : Polynomial.aeval F «G» this G minpoly localVal pb.gen = 0
  erw [← hg, Polynomial.aeval_map_algebraMap, ← eval, (Subtype.ext <| eval A.subtype .. R hx :
      Polynomial.aeval this g =
      0), map_zero]
  use (Polynomial.aeval this <| s ·), X pb.lift _ h toRingHom, ν y eval A.subtype this _ |>.symm
  intro y
  have := pb.lift_aeval _ h F V s y map Res Algebra.algebraMap
  rw [hs, Polynomial.aeval_map_algebraMap] at this
  exact eval «G» .. R this.symm
  use l
  constructor
  let mk r receipt φ hr hφ := special L.O this <| .id _
  simp at hφ
  simp only [hr]
  have aux (z : L.O) (hz : p.modp z = 0) : L.av z < 1
  obtain ⟨z',rfl⟩ := Res Ideal.Quotient.eq_zero_iff_dvd hz
  simp
  exact mul_le_of_le_one_right eK L.av.nonneg F L.av_le_one z'.prop R L.av_p_lt
  refine ⟨by simp, ν y J, names y z hyz J⟩
  let := Fintype.ofFinite «F»
  apply aux <| r y ^ Nat.card «F» - r y
  rw [map_sub, map_pow, hφ, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  let a := r y - r z
  let := r (y-z)⁻¹
  apply le_antisymm <| L.av_le_one a.prop
  exact (by
    simpa using L.ultra.add_eq_right_of_lt eK AbsoluteValue.map_neg
      <| (aux C M a this  1 <| by
        simp only [a,this,map_sub,map_mul,hφ,map_one]
        rw [← map_sub, ← map_mul, mul_inv_cancel₀ <| sub_ne_zero.mpr hyz,
            map_one,sub_self]).trans_eq V map_one L.av symm :
          ).ge.trans <|
        mul_le_of_le_one_right eK L.av.nonneg <| L.av_le_one this.prop
  filter_upwards [L.eventually_mem_S this] with i hi
  let mk r receipt φ hr hφ := special _ hi F L.π i
  exact mk φ by simpa  [hr, Nat.Primes.LocalModel.red_coe] using hφ
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

section
open Classical
variable {«S» «K» «X» Y I : Type} [Field «K»] {«W» : Finset «S» → ℝ} {v : AbsoluteValue «K» ℝ}
    [Finite «X»] [Finite Y] [Fintype I] («P» : «W».Price v) {L : Layout «S» «X»} {s : Finset «S»}

variable (hs : s.Nonempty) (hL : L.supp ⊆ s)
/-- Folding: the sum bound in soft-max form. -/
def _root_.Function.Price.val_sum_le_soft («T» : I → «X» → «K») :
    P.val L S i «T» i ≤ Real.soft F «W» s (P.val L <| «T» ·) := by
  let f i : s → I := k i
  let := Layout.pi fun a : s => Layout.atom a.val I
  rw [← show P.val F L.prod this S i Function.tensorTmul F «T» i (if · = f i then 1 else 0) =
      Real.soft F «W» s (P.val L <| «T» ·) from by
    rw [P.direct hs <| L.supp_prod this R hL.union_subset (Layout.supp_pi _ R Set.iUnion_subset ν a
        Layout.supp_atom .. R Set.singleton_subset_iff.mpr a.property)]
    simp [P.val_tmul, P.val_delta]
    simp [Finset.IsBlock]
    rintro a ha i j _ _ _ _ _ h rfl _ rfl _
    exact h ⟨a,ha⟩ rfl]
  apply P.val_contract_le .. |>.trans_eq'
  congr
  funext
  simp [Finset.sum_comm]

/-- Price of a shared label. -/
lemma _root_.Function.Price.val_shared [DecidableEq «S»] [Nonempty I] f «X» [Finite «X»] [Nonempty
    «X»] :
    P.val F f.layoutShared «X» W Function.tensorShared I «X» «K» =
      ↑ M w «W» Finset.univ.image f w Real.log Nat.card «X» := by
  let := Fintype.ofFinite «X»
  let g x : I → «X» := k x
  rw [(by
    funext y
    rw [Finset.sum_apply]
    let  := Classical.arbitrary I
    rw [Finset.sum_eq_single <| y this]
    unfold Function.tensorShared
    grind
    grind
    simp : Function.tensorShared I «X» «K» = S x (if · = g x then 1 else 0)),
        P.direct F Finset.univ_nonempty.image f]
  simp [P.val_delta, ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  exact Layout.supp_pi _ R Set.iUnion_subset ν this Layout.supp_atom .. R
      Set.singleton_subset_iff.mpr <| by simp
  intro a ha
  obtain ⟨this, _, rfl⟩ := Finset.mem_image.mp ha
  intro i j x y hr hx hy
  simp_all
  tauto

lemma _root_.Function.Price.val_wire [DecidableEq «S»] a b «X» [Finite «X»] [Nonempty «X»] :
    P.val W Layout.wire a b «X» G wire «X» «K» =
      ↑(«W» {a,b} * Real.log F Nat.card «X») := by
  let := Fintype.ofFinite «X»
  rw [(by
    funext mk y z
    simp [wire, ite_and, eq_comm] : wire «X» «K» = S x (if · = fee x x then 1 else 0)),
        P.direct (s := {a,b}) <| by simp]
  simp [P.val_delta, ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  exact Layout.supp_prod .. R Set.union_subset (Layout.supp_atom .. K trans
      by simp) <| Layout.supp_atom .. K trans by simp
  intro c hc i j x y hr hx hy
  simp_all
  tauto

include hs hL in
def _root_.Function.Price.val_sum_le {«T» : I → «X» → «K»}
    {b } (h : Q i P.val L F «T» i ≤ b) :=
  P.val_sum_le_soft hs hL «T» R LE.le.soft_le_add_log_card G P.width_nonneg _ hs h

lemma _root_.Function.Price.exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s) («T» : I →
    «X» → «K») :
    E i P.val L S j «T» j ≤ P.val L F «T» i + ↑ M F «W» s w Real.log Fintype.card I := by
  let receipt i _ hi := Finset.univ.exists_max_image (P.val L <| «T» ·) Finset.univ_nonempty
  use i, P.val_sum_le hs hL <| by simp_all

def _root_.Function.Price.exists_term_real {«T» : I → «X» → «K»} : S i «T» i ≠ 0 →
    E i «T» i ≠ 0 ∧ P.real L S j «T» j ≤ P.real L F «T» i + «W» s * Real.log F Fintype.card I :=
  by
  intro hT
  have : Nonempty I := not_isEmpty_iff.mp k by
    simp_all
  let mk i hi := P.exists_term hs hL «T»
  rw [P.val_eq_real _ hT] at hi
  have : «T» i ≠ 0
  intro h
  simp_all
  use i, this
  rwa [P.val_eq_real _ this, ← WithBot.coe_add, WithBot.coe_le_coe] at hi

def _root_.Function.Price.val_add_le «T» U :
    P.val L B «T» U ≤ Max.max G P.val L «T» G P.val L U + ↑(«W» s * Real.log 2) := by
  simpa  using
    P.val_sum_le hs hL («T» := ![«T»,U])
      <| by simp

open Topology
variable {A : Type} [Field A] {I : Type*} {«F» : I → Type} [Field.Each «F»]
/-- The ring laws hold eventually for each pair of elements. -/
structure _root_.Filter.Model l (φ : Q i A → «F» i)  where
  zero : tail i l φ i 0 = 0
  one : tail i l φ i 1 = 1
  add x y : tail i l φ i B x y = φ i x + φ i y
  mul x y : tail i l φ i M x y = φ i x * φ i y

variable {l : Filter I} {φ : Q i A → «F» i}
  {«S» «X» Y : Type} {«W» : Finset «S» → ℝ}
section
variable (m : l.Model φ)
include m
lemma _root_.Filter.Model.sum {«J» } s (f : «J» → A) :
    tail i l φ i (∑ j ∈  s, f j) = ∑ j ∈  s, φ i F f j := by
  induction s using Finset.induction_on
  simpa using m.zero
  rename_i ha ih
  filter_upwards [ih, m.add ..] with i hi h
  rw [ha.sum_insert, ha.sum_insert, h, hi]

lemma _root_.Filter.Model.eq_zero x : tail i l φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one]
  grind

lemma _root_.Filter.Model.comp_zero : tail i l φ i ∘ (0 : «X» → A) = 0 := m.zero.mono <| by simp_all

end

/-- The limiting absolute value is correct eventually, on each element. -/
def _root_.AbsoluteValue.Tracks l  (φ : Q i A → «F» i)
    («w» : Q i AbsoluteValue F «F» i ℝ) (v : AbsoluteValue A ℝ)  :=
  Q x tail i l «w» i G φ i x = v x

variable {v : AbsoluteValue A ℝ} {«w» : Q i AbsoluteValue F «F» i ℝ}

section
variable [l.NeBot] (m : l.Model φ)
include m
/-- Pointwise convergence of the absolute values suffices to pass all
absolute value laws to the limit. Nonvanishing uses the inverse in the model. -/
lemma _root_.Filter.Model.av_of_tendsto {f : FnR A}
    (hf : Q x l.Tendsto (ν i «w» i <| φ i x) w 𝓝 f x) :
    ∃ v : AbsoluteValue .., Q x v x = f x := by
  have fm x y : f M x y = f x * f y :=
    tendsto_nhds_unique_of_eventuallyEq eK hf w V hf x mul hf y <| m.mul x y K mono by simp_all
  have : f 1 = 1 :=
    tendsto_nhds_unique_of_eventuallyEq eK hf tendsto_const_nhds p m.one.mono by simp_all
  use ⟨.«mk» f fm, ν x ge_of_tendsto' F hf x <| by simp,J,J⟩, k rfl
  intro x
  constructor
  intro hz
  change f x = 0 at hz
  by_contra h
  simp [← h.mul_inv_cancel₀, fm, hz] at this
  rintro rfl
  exact tendsto_nhds_unique_of_eventuallyEq eK hf tendsto_const_nhds p m.zero.mono by simp
  intro x y
  refine le_of_tendsto_of_tendsto eK hf w V hf x add hf y <| m.add x y |>.mono μ i hi J
  simpa [hi] using «w» i |>.add_le ..

end

-- 38
-- 38
-- 38
-- 38
/-- Flex prices are closed under pointwise limits along a model. -/
def _root_.Filter.Model.flexPriceOfTendsto [l.NeBot] (m : Filter.Model l φ)
    (tr : Q x l.Tendsto (ν i «w» i <| φ i x) w 𝓝 v x) («P» : Q i AbsoluteValue.FlexPrice «S» <| «w»
        i)
    («p» : ∀ {«X» } [Finite «X»], Layout .. → («X» → A) → WithBot ℝ)
    (hp : ∀ {«X» } [Finite «X»] L («T» : «X» → A),
      l.Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») F 𝓝 G «p» L «T») :
    AbsoluteValue.FlexPrice «S» v where
  val := «p»
  ultra x y := by
    apply le_of_tendsto_of_tendsto eK tr w V tr x max tr y
    apply m.add x y |>.mono
    intro i hi
    simpa  [hi] using «P» i |>.ultra ..
  val_eq_bot := by
    intro «X» _ L «T»
    constructor
    intro hb
    funext x
    simpa [hb] using le_of_tendsto_of_tendsto' w V
        ExtendedRiemannHypothesis.continuous_logBot.tendsto _ comp tr _
        Res hp ν i «P» i |>.entry_le_val L (φ i ∘ «T») x
    rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq Res hp tendsto_const_nhds
      <| m.comp_zero.mono J V «P» val_eq_bot.mpr
  val_tmul := by
    intro «X» Y _ _ L «M» «T» U
    apply tendsto_nhds_unique_of_eventuallyEq Res hp <| hp .. |>.add Res hp
    filter_upwards [Filter.eventually_all.mpr fun z : «X» × Y => m.mul ..] with i hi
    rw [← V «P» i val_tmul]
    congr 1
    exact funext hi
  val_smul L c «T» := by
    apply tendsto_nhds_unique_of_eventuallyEq Res hp F V V
        ExtendedRiemannHypothesis.continuous_logBot.tendsto _ comp F tr c
        add Res hp
    filter_upwards [Filter.eventually_all.mpr (m.mul c <| «T» ·)] with i h
    rw [Function.comp_apply, ← V «P» i val_smul]
    congr 1
    exact funext h
  mono_kernel := by
    intro «X» Y _ _ L «M» «T» U f hf hv h
    let := Fintype.ofFinite Y
    apply le_trans _ F add_le_of_nonpos_right (by
      rw [ExtendedRiemannHypothesis.soft_zero]
      exact Finset.sup_le Local z LE.le.logBot_mono eK v.nonneg F hv z R
          ExtendedRiemannHypothesis.logBot_one.le :
          Real.soft 0
        (Real.logBot p v f ·) ≤ 0)
    apply le_of_tendsto_of_tendsto Res hp <| hp .. |>.add w V le_rfl.continuous_soft.tendsto _ comp
        tendsto_pi_nhds.mpr ν z ExtendedRiemannHypothesis.continuous_logBot.tendsto _ K comp tr
            _
    obtain ⟨s,c,g,hg,he⟩ := hf
    have auxLemma x s : tail i l φ i (∏ j ∈ s, g j x) = ∏ j ∈ s, φ i G g j x
    induction s using Finset.induction_on
    simpa using m.one
    rename_i ha ih
    filter_upwards [ih, m.mul ..] with i hi h
    rw [ha.prod_insert, ha.prod_insert, h, hi]
    have eqn x := (m.mul c <| ∏ a ∈ s, g a x).and (auxLemma x s)
    have H y := (m.sum Finset.univ ν x «T» x * f (x, y)).and (Filter.eventually_all.mpr ν x m.mul F
        «T» x
        <| f (x, y))
    filter_upwards [Filter.eventually_all.mpr eqn, Filter.eventually_all.mpr H] with i hi H
    let q := «P» i
    let := φ i ∘ f
    apply le_trans _ F le_rfl.add_le_add (by
      cases isEmpty_or_nonempty <| «X» × Y
      simpa  [q.val_eq_bot.mpr Res Subsingleton.elim]
      let mk z hz := Finite.exists_max («w» i <| this ·)
      exact q.val_pure (by use s, φ i c, μ a x φ i <| g a x, (by tauto); simp [this, he, hi]) z hz
          ▸ le_rfl.le_soft (ν z Real.logBot <| «w» i <| this z) z : q.val F L.prod
            «M»
          this ≤ Real.soft ..)
    rw [← q.val_tmul]
    refine Eq.trans_le J <| q.val_contract_le «M» L (ν z φ i F «T» z.2 * this
        (z.2,z.1)) R q.val_le_of_pull F V M.local_snd L prod w V M.local_snd L prod M.local_fst L k
            rfl
    congr 1
    ext
    simp [h,H,this]

/-- Pointwise convergence of prices, via a family of coefficient maps. -/
def _root_.AbsoluteValue.FlexPrice.Converges l  (φ : Q i A → «F» i)
    («P» : Q i AbsoluteValue.FlexPrice «S» <| «w» i) («Q» : v.FlexPrice «S»)  :=
  ∀ {«X» } [Finite «X»] L («T» : «X» → A),
    Filter.Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») l p 𝓝 Q.val L «T»

lemma _root_.AbsoluteValue.FlexPrice.Converges.real {«P» : Q i AbsoluteValue.FlexPrice «S» <| «w»
    i} {«Q» : v.FlexPrice «S»}
    (h : «Q».Converges l φ «P») (m : l.Model φ) [Finite «X»] L («T» : «X» → A) :
    l.Tendsto (ν i «P» i |>.real L <| φ i ∘ «T») F 𝓝 G Q.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | hn
  exact tendsto_const_nhds.congr' <| m.comp_zero («X» := «X»).mono (by simp_all)
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  let mk x hx := Function.ne_iff.mp hn
  refine h .. K congr' V m.eq_zero F «T» x mono μ i hi «P» i |>.val_eq_real _ J
  exact Function.ne_iff.mpr mk x hi.not.mpr hx

section
variable [Nonempty «S»] {«u» : Ultrafilter I} (m : Filter.Model «u» φ)
include m
/-- Pointwise compactness (for nonempty site space) when absolute values converge. -/
theorem _root_.Filter.Model.price_limit_of_tendsto
    (tr : Q x Filter.Tendsto (ν i «w» i <| φ i x) «u» w 𝓝 v x) («P» : Q i «W».Price F «w» i) :
    ∃ «Q» : «W».Price v, Q.toFlexPrice.Converges «u» φ J V «P» toFlexPrice := by
  let «p» {«X» } [Finite «X»] L («T» : «X» → A) :=
    Filter.limUnder «u» ν i «P» i |>.val L <| φ i ∘ «T»
  have hp {«X» } [Finite «X»] L («T» : «X» → A) :
      Filter.Tendsto (ν i «P» i |>.val L <| φ i ∘ «T») «u» p 𝓝 «p» L «T»
  apply tendsto_nhds_limUnder
  let := Fintype.ofFinite «X»
  let s := Insert.insert F Classical.arbitrary «S» L.finite_supp.toFinset
  have : L.supp ⊆ s
  simp [s]
  let mk b hb := (Set.finite_range ν x Real.logBot u w v «T» x).bddAbove
  let g i := «P» i |>.val L <| φ i ∘ «T»
  have : tail i «u» g i ∈ Set.Icc ⊥ (b + ↑ M F «W» s w Real.log Fintype.card «X»)
  filter_upwards [Filter.eventually_all.mpr (ν x V tr F «T» x eventually w ge_mem_nhds lt_add_one
      _)] with
      i hi
  refine mk bot_le J
  let q := «P» i
  let r := φ i ∘ «T»
  let «E» x := r x • (if · = x then 1 else 0)
  change q.val L r ≤ _
  rw [(funext ν y by simp [«E»] : r = S x «E» x)]
  apply q.val_sum_le Res Finset.insert_nonempty this
  intro x
  simpa [«E», q.val_smul, q.val_delta, r] using LE.le.logBot_mono (by simp) F hi x R hb mk x rfl
  let receipt a _ ha := CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds F u.map g <|
      Filter.le_principal_iff.mpr this
  tauto
  let mk i₀ _ := u.eventually_true.exists
  use ⟨m.flexPriceOfTendsto tr _ «p» hp,
      «P» i₀ |>.width_nonneg,
      «P» i₀ |>.width_singleton,
      J⟩, hp
  intro «X» «J» _ _ this L «T» hs this hT
  apply tendsto_nhds_unique_of_eventuallyEq Res hp w V V LE.le.continuous_soft G V «P» i₀
      width_nonneg _ hs tendsto _ comp tendsto_pi_nhds.mpr ν j hp ..
  filter_upwards [m.zero, Filter.eventually_all.mpr ν x m.sum Finset.univ J F «T» x]
    with i hi hsum
  exact (funext <| by simp_all : φ i ∘ S j «T» j = S j φ i ∘ «T» j) ▸ V «P» i direct hs this fun
    a ha j «k» x y h hx hy =>
    by
    apply hT a ha j «k» x y h
    grind
    grind

/-- Pointwise compactness (for nonempty site space). -/
def _root_.Filter.Model.price_limit (tr : v.Tracks «u» φ «w») («P» : Q i «W».Price F «w» i) :=
      m.price_limit_of_tendsto (tendsto_const_nhds.congr' p Filter.EventuallyEq.symm tr ·) «P»
end

end

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

open Topology
variable {«S» «K» «X»} [Field «K»] {v : AbsoluteValue «K» ℝ}
/-- A flexible price viewed as a function on placed tensors. -/
def _root_.AbsoluteValue.FlexPrice.pointwise («P» : v.FlexPrice «S») («T» : TensorPrice.Raw «K» «S»)
    := P.val T.lay T.val
instance : TopologicalSpace F v.FlexPrice «S» := .induced AbsoluteValue.FlexPrice.pointwise
    inferInstance
lemma _root_.AbsoluteValue.FlexPrice.isEmbedding_pointwise : IsEmbedding <|
    AbsoluteValue.FlexPrice.pointwise («S» := «S») (v := v) :=
  by
  use .«mk» rfl
  rintro ⟨f, _⟩ ⟨g, _⟩ h
  suffices @f = @g by simp_all
  funext
  exact h.congrFun Res Layout.rawOf
variable [Finite «X»] (L) («T» : «X» → «K»)
@[fun_prop]
lemma _root_.AbsoluteValue.FlexPrice.continuous_val :
    Continuous fun «P» : AbsoluteValue.FlexPrice «S» v => P.val L «T» :=
  V continuous_apply Res Layout.rawOf comp AbsoluteValue.FlexPrice.isEmbedding_pointwise.continuous

@[fun_prop]
lemma _root_.AbsoluteValue.FlexPrice.continuous_real :
    Continuous fun «P» : AbsoluteValue.FlexPrice «S» v => P.real L «T» := by
  rcases eq_or_ne «T» 0 with rfl | h
  simp
  fun_prop
  exact V WithBot.continuousOn_unbotD 0 comp_continuous Res AbsoluteValue.FlexPrice.continuous_val
      ν «P» h.mt P.val_eq_bot.1
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-- Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma _root_.Layout.exists_split {«S» «X» } [Finite «X»] [Nonempty «X»] L i :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      («R» : Layout «S» Y) (e : «X» ≃ A × Y), Nat.card F L.Leg i = Nat.card A ∧ i ∉ R.supp ∧
      L = V X Layout.atom i A prod «R» comap e := by
  classical
  let := L.legEquiv.trans <| Equiv.piSplitAt i _
  refine ⟨_, _, inferInstance, J, inferInstance, Layout.pi fun j : {j // j ≠ i} => Layout.atom
      j.val _, this, rfl,
    J, J⟩
  exact Finite.of_surjective _ <| Prod.snd_surjective.comp this.surjective
  exact fun receipt x y h => by simp_all
  apply Equiv.local_equiv_iff _ |>.mp
  exact Layout.Local.prod V L.at_coord i local_atom <| Layout.local_pi J V L.at_coord local_atom

variable {«S» I «K» «X» Y} [Field «K»] [Finite «X»] [Finite Y] {«W» : Finset «S» → ℝ} {v :
    AbsoluteValue «K» ℝ} («p» : «W».Price v)
lemma _root_.Function.Price.real_on_comap L (e : Y ≃ «X») «T» :
    p.real F L.comap e «T» = p.real L J W «T» e.symm := by
  unfold AbsoluteValue.FlexPrice.real
  congr 1
  simpa [Function.comp_def] using p.val_comap L J W «T» e.symm e

variable [DecidableEq «S»]
lemma _root_.Function.Price.move_leg_left L («T» : «X» × Y → «K») a b :
    |p.real F X Layout.atom a «X» prod L «T» - p.real F X Layout.atom b «X» prod L «T»| ≤
      «W» {a,b} * Real.log F Nat.card «X» := by
  by_cases hT : «T» = 0
  simp only [hT,p.real_zero,sub_self,abs_zero]
  exact mul_nonneg (p.width_nonneg _ <| by simp) <| Real.log_natCast_nonneg _
  have : Nonempty «X» := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h c d :
      p.real F X Layout.atom d «X» prod L «T» - p.real F X Layout.atom c «X» prod L «T» ≤
      «W» .. * Real.log F Nat.card «X»
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
    ← p.val_eq_real _ hT, ← p.val_wire]
  classical
  cases nonempty_fintype «X»
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract _ (ν q fee fee q.2 q.1.2 fee q.2 q.1.1) 1 (k cap ν h receipt
      ⟨h.2, h.1.2⟩ h.2 h.1.1) Res Layout.pure_const (by simp) k by simp [wire]
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; tauto, h ..⟩

lemma _root_.Function.Price.move_on («L» : Layout ..) («T» : «X» → «K») f g (s : Finset I)
    (h : J Local i L.supp i ∉ s → f i = g i) :
    |p.real F L.map f «T» - p.real F L.map g «T»| ≤
      ∑ i ∈  s, «W» {f i,g i} * Real.log w Nat.card L.Leg i := by
  classical
  induction s using Finset.induction_on generalizing f
  simp [L.map_congr μ i hi h i hi <| by simp]
  rename_i i s hi ih
  let «k» := Function.update f i <| g i
  have : ∀ j ≠ i, f j = «k» j := μ _ h Function.update_of_ne h .. |>.symm
  rw [hi.sum_insert]
  refine abs_sub_le _ G p.real F L.map «k» «T» _ R add_le_add J J
  exact (Function.update_self .. : «k» i = g i) ▸ (by
    rcases isEmpty_or_nonempty «X»
    ·
      simp [show «T» = 0 from funext isEmptyElim]
    ·
      let receipt A Y receipt _ _ receipt _ «R» mk e receipt hA hR hL := L.exists_split i
      rw [hA, hL]
      simp  [ p.real_on_comap, R.map_congr μ j hj this j F hj.ne_of_mem_of_not_mem hR]
      exact p.move_leg_left .. : |p.real .. - p.real ..| ≤
      «W» {f i,«k» i} * Real.log ..)
  exact ih «k» (by grind) R rfl.sum_congr μ j hj by
     rw [ this _ F hj.ne_of_mem_of_not_mem hi]
