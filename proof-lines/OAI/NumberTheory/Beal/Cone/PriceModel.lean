-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Beal.Mean.Refine
noncomputable section
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (K₁) [Field K₁]
structure _root_.Cone.PriceAt where
  av : AbsoluteValue K₁ ℝ
  price : av.PlanePrice
  onto : ∀ x, 0 < x → ∃ a, av a = x
structure _root_.Cone.PriceModel where
  K : Type
  [field : Field K]
  core : Cone.PriceAt K
attribute [instance] Cone.PriceModel.field
variable (p : Cone.PriceAt K₁) (L : Cone.PriceModel) {K₁}
def _root_.Cone.PriceAt.ultra :=
  p.price.ultra
def _root_.Cone.PriceAt.int : Subring K₁
    where
  carrier := {a | p.av a ≤ 1}
  one_mem' := map_one p.av |>.le
  mul_mem' ha
    hb := (map_mul.infer3).le.trans ((mul_le_of_le_one_left p.av.nonneg.infer1 ha).trans hb)
  zero_mem' := by simp
  add_mem' ha hb := p.ultra .. |>.trans (ha.max_le hb)
  neg_mem' := by simp_all
theorem _root_.Cone.PriceAt.mem_int {a} : a ∈ p.int ↔ p.av a ≤ 1 :=
  Iff.rfl
abbrev _root_.Cone.PriceAt.lab : Cone.PriceModel :=
  .mk K₁ p
abbrev _root_.Cone.PriceModel.av :=
  L.core.av
abbrev _root_.Cone.PriceModel.price : L.av.PlanePrice :=
  L.core.price
abbrev _root_.Cone.PriceModel.int :=
  L.core.int
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.ExtendedRiemannHypothesis.expBot_bot : WithBot.expBot ⊥ = 0 :=
  rfl
lemma _root_.ExtendedRiemannHypothesis.expBot_coe (x : ℝ) : WithBot.expBot x = x.exp :=
  rfl
lemma _root_.ExtendedRiemannHypothesis.expBot_zero : WithBot.expBot 0 = 1 :=
  Real.exp_zero
attribute [simp] ExtendedRiemannHypothesis.expBot_bot ExtendedRiemannHypothesis.expBot_coe
  ExtendedRiemannHypothesis.expBot_zero
lemma _root_.ExtendedRiemannHypothesis.expBot_add x y :
    WithBot.expBot (x + y) = x.expBot * y.expBot := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma _root_.ExtendedRiemannHypothesis.expBot_strictMono : StrictMono WithBot.expBot :=
    fun x y => by induction x <;> induction y <;> simp [Real.exp_pos]
def _root_.ExtendedRiemannHypothesis.expBot_injective :=
  ExtendedRiemannHypothesis.expBot_strictMono.injective
variable {x y} {a : ℝ}
lemma _root_.ExtendedRiemannHypothesis.expBot_le_expBot : x.expBot ≤ WithBot.expBot y ↔ x ≤ y :=
  ExtendedRiemannHypothesis.expBot_strictMono.le_iff_le
lemma _root_.WithBot.expBot_nonneg x : 0 ≤ WithBot.expBot x :=
  ExtendedRiemannHypothesis.expBot_le_expBot.mpr bot_le
lemma _root_.ExtendedRiemannHypothesis.expBot_eq_zero : WithBot.expBot x = 0 ↔ x = ⊥ := by
  rw [ExtendedRiemannHypothesis.expBot_bot.symm,
    ExtendedRiemannHypothesis.expBot_injective.eq_iff]
lemma _root_.ExtendedRiemannHypothesis.logBot_zero : Real.logBot 0 = ⊥ := by simp [Real.logBot]
lemma _root_.Ne.logBot_of_ne_zero : a ≠ 0 → a.logBot = a.log := fun ha => ha.ite_eq_right
lemma _root_.ExtendedRiemannHypothesis.logBot_eq_bot : a.logBot = ⊥ ↔ a = 0 := by
  simp [Real.logBot]
lemma _root_.ExtendedRiemannHypothesis.logBot_one : Real.logBot 1 = 0 := by simp [Real.logBot]
lemma _root_.ExtendedRiemannHypothesis.logBot_exp a : Real.logBot (Real.exp a) = a := by
  simp [Real.logBot]
attribute [simp] ExtendedRiemannHypothesis.expBot_le_expBot WithBot.expBot_nonneg
  ExtendedRiemannHypothesis.expBot_eq_zero ExtendedRiemannHypothesis.logBot_zero
  ExtendedRiemannHypothesis.logBot_eq_bot ExtendedRiemannHypothesis.logBot_one
  ExtendedRiemannHypothesis.logBot_exp
@[simp]
lemma _root_.WithBot.logBot_expBot x : Real.logBot x.expBot = x := by induction x <;> simp
section
variable (ha : 0 ≤ a)
include ha
lemma _root_.LE.le.expBot_logBot : a.logBot.expBot = a := by
  rcases ha.eq_or_lt with h | h
  simp [h.symm]
  simp [h.ne'.logBot_of_ne_zero, h.exp_log]
lemma _root_.ExtendedRiemannHypothesis.logBot_le_logBot (hb : 0 ≤ x) :
    a.logBot ≤ x.logBot ↔ a ≤ x := by
  rw [ExtendedRiemannHypothesis.expBot_le_expBot.symm, ha.expBot_logBot, hb.expBot_logBot]
def _root_.LE.le.logBot_mono (hab : a ≤ x) :=
  (ExtendedRiemannHypothesis.logBot_le_logBot ha (ha.trans hab)).mpr hab
end
lemma _root_.ExtendedRiemannHypothesis.logBot_mul a b :
    Real.logBot (a * b) = a.logBot + b.logBot := by
  simp [Real.logBot]
  split_ifs <;> simp_all [Real.log_mul]
@[simp]
lemma _root_.ExtendedRiemannHypothesis.scaleBot_bot a : Real.scaleBot a ⊥ = ⊥ :=
  rfl
lemma _root_.Real.scaleBot_coe (a b : ℝ) : a.scaleBot b = ↑(a * b) :=
  rfl
attribute [local simp] Real.scaleBot_coe
lemma _root_.ExtendedRiemannHypothesis.scaleBot_eq_bot : a.scaleBot x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
lemma _root_.ExtendedRiemannHypothesis.scaleBot_one x : Real.scaleBot 1 x = x := by
  induction x <;> simp
lemma _root_.ExtendedRiemannHypothesis.scaleBot_zero a : Real.scaleBot a 0 = 0 := by
  simpa using a.scaleBot_coe 0
lemma _root_.ExtendedRiemannHypothesis.scaleBot_add a x y :
    a.scaleBot (x + y) = a.scaleBot x + Real.scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma _root_.ExtendedRiemannHypothesis.scaleBot_scaleBot a b x :
    a.scaleBot (b.scaleBot x) = Real.scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma _root_.Ne.scaleBot_injective : a ≠ 0 → a.scaleBot.Injective := fun ha =>
  WithBot.map_injective ha.mul_right_injective₀
lemma _root_.LE.le.scaleBot_mono : 0 ≤ a → Monotone a.scaleBot := fun ha x y => by
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun xc => mul_le_mul_of_nonneg_left xc ha
def _root_.LT.lt.scaleBot_strictMono (ha : 0 < a) :=
  ha.le.scaleBot_mono.strictMono_of_injective ha.ne'.scaleBot_injective
variable {I : Type*} [Fintype I]
lemma _root_.ExtendedRiemannHypothesis.soft_zero (c : I → WithBot ℝ) :
    Real.soft 0 c = Finset.univ.sup c :=
  ite_eq_left rfl
attribute [simp] ExtendedRiemannHypothesis.scaleBot_eq_bot ExtendedRiemannHypothesis.scaleBot_one
  ExtendedRiemannHypothesis.scaleBot_zero
lemma _root_.Not.expBot_soft (hw : a ≠ 0) (c : I → WithBot ℝ) :
    WithBot.expBot (Real.scaleBot a⁻¹ (Real.soft a c)) =
      ∑ i, WithBot.expBot (Real.scaleBot a⁻¹ (c i)) := by
  simp_all [Real.soft, ExtendedRiemannHypothesis.scaleBot_scaleBot, LE.le.expBot_logBot,
    Finset.sum_nonneg]
@[simp]
lemma _root_.ExtendedRiemannHypothesis.soft_eq_bot {c : I → WithBot ℝ} :
    a.soft c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : a = 0
  simp [h, ExtendedRiemannHypothesis.soft_zero]
  simp [Real.soft, h, Finset.sum_eq_zero_iff_of_nonneg]
@[simp]
lemma _root_.ExtendedRiemannHypothesis.soft_empty [IsEmpty I] w (c : I → WithBot ℝ) :
    Real.soft w c = ⊥ :=
  by simp
lemma _root_.ExtendedRiemannHypothesis.soft_const [Nonempty I] w x :
    (Real.soft w fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  simp [h, ExtendedRiemannHypothesis.soft_zero, Finset.sup_const]
  refine h.inv_ne_zero.scaleBot_injective (ExtendedRiemannHypothesis.expBot_injective ?_)
  rw [h.expBot_soft, Finset.sum_const, Finset.card_univ, ExtendedRiemannHypothesis.scaleBot_add,
    ExtendedRiemannHypothesis.expBot_add, Real.scaleBot_coe, h.inv_mul_cancel_left₀,
    ExtendedRiemannHypothesis.expBot_coe, Real.exp_log (by positivity), nsmul_eq_mul, mul_comm]
section
variable (hw : 0 ≤ a)
include hw
lemma _root_.LE.le.soft_mono {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) : a.soft c ≤ a.soft d := by
  rcases hw.eq_or_lt with hz | hp
  rw [hz.symm, ExtendedRiemannHypothesis.soft_zero, ExtendedRiemannHypothesis.soft_zero]
  grind
  rw [← inv_pos.mpr hp |>.scaleBot_strictMono.le_iff_le,
      ExtendedRiemannHypothesis.expBot_le_expBot.symm, hp.ne'.expBot_soft, hp.ne'.expBot_soft]
  exact Finset.sum_le_sum <| by simp [LE.le.scaleBot_mono (inv_nonneg.mpr hw) h.infer1]
lemma _root_.LE.le.le_soft c (i : I) : c i ≤ a.soft c := by
  rcases hw.eq_or_lt with hz | hp
  simpa [hz.symm, ExtendedRiemannHypothesis.soft_zero] using Finset.le_sup <| Finset.mem_univ i
  rw [← inv_pos.mpr hp |>.scaleBot_strictMono.le_iff_le,
      ExtendedRiemannHypothesis.expBot_le_expBot.symm, hp.ne'.expBot_soft]
  apply Finset.single_le_sum.infer1 (Finset.mem_univ i)
  simp
lemma _root_.LE.le.soft_le_add_log_card {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    a.soft c ≤ x + ↑(a * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  simp
  simpa [ExtendedRiemannHypothesis.soft_const] using hw.soft_mono h
end
noncomputable def _root_.ExtendedRiemannHypothesis.expIso : WithBot ℝ ≃o NNReal
    where
  toFun x := ⟨_, x.expBot_nonneg⟩
  invFun a := Real.logBot a
  left_inv x := x.logBot_expBot
  right_inv a := NNReal.eq a.2.expBot_logBot
  map_rel_iff' := ExtendedRiemannHypothesis.expBot_le_expBot
@[fun_prop]
lemma _root_.ExtendedRiemannHypothesis.continuous_expBot : Continuous WithBot.expBot :=
  NNReal.continuous_coe.comp ExtendedRiemannHypothesis.expIso.continuous
@[fun_prop]
lemma _root_.ExtendedRiemannHypothesis.continuous_logBot : Continuous Real.logBot := by
  apply
    (ExtendedRiemannHypothesis.expIso.symm.continuous.comp
        (show Continuous fun x : ℝ => ⟨|x|, abs_nonneg x⟩
          from continuous_id.abs.nnRealMk.infer1)).congr
  exact fun x => (by simp [Real.logBot] : Real.logBot |x| = x.logBot)
lemma _root_.LT.lt.continuous_scaleBot : 0 < a → Continuous a.scaleBot := fun ha => by
  let : _ ≃o _ :=
    { toFun := a.scaleBot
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
    simpa [← ExtendedRiemannHypothesis.expBot_add] using
      (by fun_prop :
        Continuous fun p : _ × _ => Real.logBot <| WithBot.expBot p.1 * WithBot.expBot p.2)
lemma _root_.LE.le.continuous_soft (hw : 0 ≤ a) : Continuous <| a.soft (I := I) := by
  rcases hw.eq_or_lt with hz | hp
  subst a
  unfold Real.soft
  simp
  fun_prop
  unfold Real.soft
  simp [hp.ne'.ite_eq_right]
  have := hp.continuous_scaleBot
  have := LT.lt.continuous_scaleBot (inv_pos.mpr hp)
  fun_prop
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ}
  (ha : 0 < a)
def _root_.AbsoluteValue.ultraPow : IsNonarchimedean (v · ^ a) := fun x y =>
  Real.rpow_max v.nonneg.infer1 v.nonneg.infer1 ha.le ▸ Real.rpow_le_rpow v.nonneg.infer1
      (hv ..) ha.le
def _root_.IsNonarchimedean.powAbs : AbsoluteValue K ℝ
    where
  toFun x := _
  map_mul' x y := by simp [Real.mul_rpow]
  nonneg' x := by positivity
  eq_zero' x := Trans.trans (Real.rpow_eq_zero v.nonneg.infer1 ha.ne') v.eq_zero
  add_le' x y := Trans.trans (v.ultraPow hv ha ..) (by apply max_le <;> simp <;> positivity)
theorem _root_.Beal.powAbs_ultra : IsNonarchimedean (hv.powAbs v ha) :=
  v.ultraPow hv ha
theorem _root_.LE.le.bealWidth_scale [DecidableEq Plane] s {g} : 0 ≤ g → Finset.flatWidth (s.image
    (g • ·)) = g * Finset.flatWidth s :=
  by
  intro hg
  by_cases s.Nonempty
  simp [Finset.flatWidth, mul_left_comm g, ← MeasureTheory.integral_const_mul,
    real_inner_smul_right, hg.mul₀_sup']
  grind [Finset.flatWidth]
variable (p : Cone.PriceAt K) {g : ℝ} (hg : 0 < g) {v}
def _root_.AbsoluteValue.PlanePrice.priceScale (P : v.PlanePrice) {g : ℝ} (hg : 0 < g) :
    AbsoluteValue.PlanePrice (P.ultra.powAbs v (inv_pos.mpr hg))
    where
  val L T := Real.scaleBot g⁻¹ ((P.val (L.map (g • ·))) T)
  ultra := Beal.powAbs_ultra.infer1 _ _
  val_eq_bot := by
    simp [P.val_eq_bot]
  val_tmul L M T U := by simp [P.val_tmul, ExtendedRiemannHypothesis.scaleBot_add]
  val_smul L
    c := by
    simp [P.val_smul, IsNonarchimedean.powAbs, ExtendedRiemannHypothesis.scaleBot_add]
    rcases v.nonneg c |>.eq_or_lt with hx | hx
    simp [hx.symm, (inv_pos.mpr hg).ne']
    simp [Real.logBot, hx.ne'.ite_eq_right, hx.rpow_pos_of_pos.infer1.ne', Real.log_rpow hx,
      Real.scaleBot_coe]
  mono_kernel hf hi
    h := by
    apply LE.le.scaleBot_mono <| inv_nonneg.mpr hg.le
    apply P.mono_kernel _ _ h
    simpa using hf.map.infer1
    exact fun i => Real.rpow_le_rpow_iff v.nonneg.infer1 zero_le_one (inv_pos.mpr hg) |>.mp
        (by simpa [IsNonarchimedean.powAbs] using hi i)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {X I} _ _ {s L T} hs hL
    hT := by
    rw [P.direct hs.image.infer1 _, hg.le.bealWidth_scale]
    by_cases hw : s.flatWidth = 0
    rw [hw, MulZeroClass.mul_zero, ExtendedRiemannHypothesis.soft_zero,
      ExtendedRiemannHypothesis.soft_zero]
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ (inv_nonneg.mpr hg.le).scaleBot_mono rfl
    simp [Real.soft, hw, hg.ne', ExtendedRiemannHypothesis.scaleBot_scaleBot]
    intro a ha i j x y hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hT b hb i j x y <| hr b rfl
    simpa using hL.image_mono
def _root_.Cone.PriceAt.scale : Cone.PriceAt K :=
  ⟨p.ultra.powAbs p.av _, p.price.priceScale hg,
    fun x hx => by
      let ⟨u, hu⟩ := p.onto.infer1 (hx.rpow_pos_of_pos g)
      use u
      change p.av u ^ g⁻¹ = _
      simp [hu, hx.le, hg.ne']⟩
theorem _root_.Cone.PriceAt.scale_real {X} [Finite X] L (T : X → K) :
    (p.scale hg).price.real L T = g⁻¹ * p.price.real (L.map (g • ·)) T := by
  simp [AbsoluteValue.FlexPrice.real, Cone.PriceAt.scale, AbsoluteValue.PlanePrice.priceScale]
  cases p.price.val _ T <;> simp [Real.scaleBot_coe]
end
open Classical
section
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (A₁ B₁ : Type) [Field A₁] [Field B₁]
structure _root_.Gauss.Arena where
  emb : A₁ →+* B₁
  var : ℝ → ℕ → B₁
variable (a : Gauss.Arena A₁ B₁) (ν : Type) [Finite ν] {A₁ B₁}
def _root_.Gauss.Arena.scale : ℝ → Gauss.Arena A₁ B₁ := fun g => .mk a.emb fun y => a.var (g * y)
def _root_.Gauss.Arena.num : ν ↪ ℕ :=
  .mk _ (Countable.exists_injective_nat ν).choose_spec
variable (w : FnR ν) {ν}
def _root_.Gauss.Arena.x j :=
  a.var (w j) <| Gauss.Arena.num ν j
def _root_.Gauss.Arena.eval :=
  a.emb.eval₂Hom (a.x w)
def _root_.Gauss.Arena.Generic (p : Cone.PriceAt B₁) :=
  ∀ r n, p.av (a.var r n) = Real.exp (-r)
variable {p a} (h : a.Generic p)
include h
theorem _root_.Gauss.Arena.Generic.av_x w (j : ν) : p.av (a.x w j) = Real.exp (-w j) :=
  h ..
theorem _root_.Gauss.Arena.Generic.scale {g} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) :=
    fun r n => by
  unfold Gauss.Arena.scale
  change p.av _ ^ g⁻¹ = _
  rw [h, Real.exp_mul.infer2.symm]
  grind
variable {K A : Type} [Field K] [NumberField K] [Field A] (i : K →+* A)
structure _root_.RingHom.System where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  arena : Gauss.Arena A B
  cold : Cone.PriceAt B
  Ω : FinPlace K → ℝ → Type
  lab : ∀ {v t}, Ω v t → Cone.PriceAt B
  mean : ∀ v t, Mean <| Ω v t
  av_base {v t} (ht : 0 < t) (s : Ω v t) x : (lab s).av (arena.emb (i x)) = v.abv x ^ t
  generic_lab {v t} (s : Ω v t) : arena.Generic <| lab s
attribute [instance] RingHom.System.field RingHom.System.charZero
variable {i}
structure _root_.RingHom.System.Zoom (S : i.System) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos j : 0 < b j
  tendsto_b : Filter.Tendsto b U Filter.atTop
  t : I → ℝ
  t_pos j : 0 < t j
  tendsto_t : Filter.Tendsto (fun j => b j * t j) U <| 𝓝 0
  cold : ∀ v j, S.Ω ..
  calm_cold {v} (f : _ → ∀ r, _ → _) :
    (∀ n, 0 < n → ∀ r, 0 < r → Function.Bdd (f n r)) →
      (∀ n, 0 < n → ∀ r, 0 < r → ∀ s, 0 ≤ f n r s) →
        (∀ n, 0 < n → Filter.Tendsto (fun r => S.mean v r <| f n r) (𝓝[>] 0) (𝓝 0)) →
          Filter.Tendsto (fun j => f (b j) (t j) <| cold v j) U (𝓝 0)
  Z : FinPlace K → ℝ → Type
  pr : ∀ {v κ}, Z .. → ∀ j, S.Ω v <| κ / b j
  mean : ∀ v κ, Mean _
  fatou {v κ} (f : ∀ j, S.Ω v (κ / b j) → ℝ) (hb : ∀ j, Function.Bdd <| f j)
    (h0 : ∀ j s, 0 ≤ f j s) {g : Z v κ → ℝ} :
    g.Bdd →
      (∀ z ε, 0 < ε → ∀ᶠ j in U, g z ≤ f j (pr z j) + ε) →
        ∀ ε, 0 < ε → ∀ᶠ j in U, mean v κ g ≤ S.mean v _ (f j) + ε
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {A A₁ B₁ : Type}
def _root_.Finsupp.gaussWt (d : A →₀ ℕ) : FnR A →ₗ[ℝ] ℝ
    where
  toFun w := d.sum fun j n => n * w j
  map_add' := by simp [mul_add]
  map_smul' := by simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
section
variable [CommMonoid A₁]
def _root_.Finsupp.gaussMon (d : A →₀ ℕ) (x : A → A₁) :=
  d.prod fun j n => x j ^ n
theorem _root_.Finsupp.mon_radius {F} [FunLike F ..] [MonoidHomClass F ..] {f : F}
    {x : A → A₁} {w} (h : ∀ j, f (x j) = Real.exp (w j)) d :
    f (d.gaussMon x) = Real.exp (Finsupp.gaussWt d w) := by
  simp_all [Finsupp.gaussMon, Finsupp.prod, Finsupp.gaussWt, Finsupp.sum, Real.exp_sum,
    Real.exp_nat_mul]
end
variable [CommSemiring A₁] [CommSemiring B₁]
theorem _root_.LE.le.gaussExpand {P} {D : Finset _} (h : P.support ⊆ D) (f : A₁ →+* B₁)
    (x : A → B₁) : f.eval₂Hom x P = ∑ d : D, d.val.gaussMon x * f (P.coeff d.val) := by
  change MvPolynomial.eval₂ .. = _
  rw [MvPolynomial.eval₂_eq, h.sum_subset, Finset.sum_attach.infer2.symm]
  exact rfl.sum_congr fun _ _ => mul_comm.infer2
  grind
variable {B : Type} [Field A] [Field B] {K X₁ : Type}
def _root_.Finsupp.gaussCoeff (P : X₁ → MvPolynomial K A) d := fun x => P x |>.coeff d
structure _root_.Gauss.Arena.Good (a : Gauss.Arena A B) p where
  inj {ν : Type} [Finite ν] (w : FnR ν) : Function.Injective <| a.eval w
  generic : a.Generic p
  lower {ν X : Type} [Finite ν] [Finite X] w {L : Layout ..} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {P : X → MvPolynomial ..} {D : Finset <| ν →₀ ℕ}
    (hD : ∀ x, (P x).support ⊆ D) {d} :
    d.gaussCoeff P ≠ 0 →
      p.price.real L (a.emb ∘ d.gaussCoeff P) - Finsupp.gaussWt d w ≤
        p.price.real L (a.eval w ∘ P) + s.flatWidth * Real.log D.card
theorem _root_.Ne.eval_ne {a : Gauss.Arena A B} [Finite K] {w}
    (h : Function.Injective <| a.eval w) {P : X₁ → MvPolynomial K A} :
    P ≠ 0 → a.eval w ∘ P ≠ 0 := fun hP =>
        (Function.ne_iff.mp hP).elim fun x hx => Function.ne_iff.mpr <| .intro x fun hh => hx (h
            (hh.trans
        map_zero.infer1.symm))
def _root_.Gauss.Arena.Extending a :=
  ∀ f : FnR A,
    ∃ g : FnR B,
      ∀ v (P : AbsoluteValue.PlanePrice v),
        (∀ x, v x ≤ f x) →
          DenseRange (fun x : Aˣ => Real.log <| v x) →
            ∃ p,
              Gauss.Arena.Good a p ∧
                (∀ y, p.av y ≤ g y) ∧
                  (∀ x, p.av (a.emb x) = v x) ∧
                    ∀ {X} [Finite X] L (T : X → A),
                      p.price.real L (a.emb ∘ T) = P.real L T
variable [Field K] [NumberField K]
def _root_.RingHom.gaussArch [Fintype X₁] i (T : X₁ → A) (M : FnR <| K →+* ℂ) :=
  ∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))
def _root_.Gauss.Arena.Dominates (a : Gauss.Arena A B) (p : Cone.PriceAt B)
    (b : Gauss.Arena A B) (q : Cone.PriceAt B) :=
  ∀ {X} [Finite X] L {T : X → A},
    (∀ x, IsIntegral ℤ <| T x) →
      q.price.real L (b.emb ∘ T) ≤ p.price.real L (a.emb ∘ T)
open BigOperators
structure _root_.RingHom.System.Core {i : K →+* A} (S : i.System) where
  cold_good : S.arena.Good S.cold
  good {v t} (s : S.Ω v t) : S.arena.Good (S.lab s)
  dom {v t} (s : S.Ω v t) : S.arena.Dominates S.cold S.arena (S.lab s)
  hom {X} [Finite X] L {T : X → A} (h : ∀ x, IsIntegral ℤ <| T x) {g} (hg : 0 < g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ T) =
      S.cold.price.real L (S.arena.emb ∘ T)
  regular v t :
    ∃ _ : TopologicalSpace <| S.Ω v t,
      CompactSpace (S.Ω v t) ∧
        (S.mean v t).Regular ∧
          ∀ {X} [Finite X] (L : Layout Plane X) T,
            Continuous fun s : S.Ω v t => S.lab s |>.price.real L T
  pf {X} [Fintype X] L {T : X → A} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ <| T x)
    {M} (h : i.gaussArch T M) V {t} :
    0 < t →
      ∑ v ∈ V,
          v.place.weight *
            (S.mean v t fun s =>
              S.cold.price.real L (S.arena.emb ∘ T) -
                (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
        t * 𝔼 σ, M σ
end
section
open Classical Topology
  -- Omitted unused declarations for ShortFLT, adapted from OpenAI.
variable (B : Type)
def _root_.Nat.Primes.LocalModel.ι :=
  ℕ × Finset (ℕ → B)
def _root_.Nat.Primes.LocalModel.U : Ultrafilter <| Nat.Primes.LocalModel.ι B :=
  (Ultrafilter.of Filter.atTop : Ultrafilter (ℕ × _))
variable {B}
def _root_.Nat.Primes.LocalModel.ι.prec (i : Nat.Primes.LocalModel.ι B) :=
  i.1 + 1
theorem _root_.Nat.eventually_ge_mem k (s : Finset (ℕ → B)) :
    ∀ᶠ i in Nat.Primes.LocalModel.U B, k ≤ Nat.Primes.LocalModel.ι.prec i ∧ s ⊆ i.2 := by
  filter_upwards [Ultrafilter.of_le (Filter.atTop : Filter <| ℕ × _)
      (Filter.eventually_ge_atTop (k, s))] with
    i hi
  use hi.1.le_trans Nat.le_add_right.infer2, hi.2
theorem _root_.Nat.Primes.LocalModel.tendsto_prec :
    Filter.Tendsto Nat.Primes.LocalModel.ι.prec (Nat.Primes.LocalModel.U B).toFilter
      Filter.atTop :=
  Filter.tendsto_atTop.2 fun k => (k.eventually_ge_mem ∅).mono fun _ hi => hi.1
variable [Field B] [CharZero B] (p : Nat.Primes) (B)
structure _root_.Nat.Primes.LocalModel extends Cone.PriceAt B where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty <| AlgebraicClosure ℚ →+* B
  O : Subring B
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  S : Nat.Primes.LocalModel.ι B → Subring B
  S_le_O : ∀ i, S i ≤ O
  eventually_mem_S_seq :
    ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in Nat.Primes.LocalModel.U B, x i.prec ∈ S i
  R : Nat.Primes.LocalModel.ι B → Type
  [commRing : CommRing.Each R]
  [finite : Finite.Each R]
  π : ∀ i, S i →+* R i
  π_surj : ∀ i, Function.Surjective <| π i
  π_eq_zero : ∀ {i} x, π i x = 0 ↔ av x ≤ av p.val ^ i.prec
attribute [instance] Nat.Primes.LocalModel.commRing Nat.Primes.LocalModel.finite
variable (L : Nat.Primes.LocalModel B p) {i x y B p} (hx : x ∈ L.S i)
  (hy : y ∈ L.S i)
def _root_.Nat.Primes.LocalModel.mem_O_of_isIntegral (hx : IsIntegral ℤ x) := L.mem_O_of_alg
    (L.ultra.abv_le_one_of_isIntegral hx) hx.tower_top.isAlgebraic
def _root_.Nat.Primes.LocalModel.av_le_one (hx : x ∈ L.O) :=
  L.mem_int.mp <| L.O_le_int hx
def _root_.Nat.Primes.LocalModel.av_le_one_of_mem :=
  L.av_le_one <| L.S_le_O i hx
def _root_.Nat.Primes.LocalModel.eventually_mem_S (hx : x ∈ L.O) :=
  L.eventually_mem_S_seq _ fun _ => hx
def _root_.Nat.Primes.LocalModel.av_p_pos :=
  L.av.pos <| Nat.cast_ne_zero.mpr p.property.ne_zero
def _root_.Nat.Primes.LocalModel.threshold (i : Nat.Primes.LocalModel.ι B) :=
  L.av p.val ^ i.prec
theorem _root_.Nat.Primes.LocalModel.threshold_pos i : 0 < L.threshold i :=
  L.av_p_pos.pow_pos.infer1
theorem _root_.Nat.Primes.LocalModel.threshold_lt i : L.threshold i < 1 :=
  L.av_p_lt.pow_lt_one₀ L.av.nonneg.infer1 Nat.succ_pos.infer1.ne'
theorem _root_.Nat.Primes.LocalModel.tendsto_threshold :
    Filter.Tendsto L.threshold (Nat.Primes.LocalModel.U B) (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt |>.comp
    Nat.Primes.LocalModel.tendsto_prec
instance (i) : Nontrivial <| L.R i :=
  nontrivial_of_ne (L.π i 1) 0 fun h =>
    L.threshold_lt i |>.not_ge <| by simpa
        [Nat.Primes.LocalModel.threshold] using L.π_eq_zero.infer1 h
def _root_.Nat.Primes.LocalModel.red i x :=
  if h : x ∈ _ then L.π i ⟨x, h⟩ else 0
theorem _root_.Nat.Primes.LocalModel.red_of_mem : L.red i x = L.π i ⟨x, hx⟩ :=
  dite_eq_left hx
theorem _root_.Nat.Primes.LocalModel.red_coe (x : L.S i) : L.red i x = L.π i x :=
  L.red_of_mem x.property
def _root_.Nat.Primes.LocalModel.red_eq_iff :
    L.red i x = L.red i y ↔ L.av (x - y) ≤ L.threshold i := by
  simpa [L.red_of_mem hx, L.red_of_mem hy] using
    by
    rw [sub_eq_zero.symm, map_sub.infer3.symm]
    exact L.π_eq_zero.infer1
theorem _root_.Nat.Primes.LocalModel.red_zero i : L.red i 0 = 0 :=
  Trans.trans L.red_of_mem.infer1 map_zero.infer1
theorem _root_.Nat.Primes.LocalModel.red_one i : L.red i 1 = 1 :=
  Trans.trans L.red_of_mem.infer1 map_one.infer1
def _root_.Nat.Primes.LocalModel.red_add : L.red i (x + y) = L.red i x + L.red i y := by
  rw [L.red_of_mem, L.red_of_mem, L.red_of_mem]
  exact map_add L.π.infer1 ⟨x, hx⟩ <| .mk y hy
def _root_.Nat.Primes.LocalModel.red_mul : L.red i (x * y) = L.red i x * L.red i y := by
  rw [L.red_of_mem, L.red_of_mem, L.red_of_mem]
  exact map_mul L.π.infer1 ⟨x, hx⟩ <| .mk y hy
def _root_.Nat.Primes.LocalModel.red_sub : L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem, L.red_of_mem, L.red_of_mem]
  exact map_sub L.π.infer1 ⟨x, hx⟩ <| .mk y hy
include hx in
theorem _root_.Nat.Primes.LocalModel.red_pow n : L.red i (x ^ n) = L.red i x ^ n := by
  simpa [L.red_of_mem hx, map_pow.infer3.symm] using L.red_of_mem.infer1
theorem _root_.Nat.Primes.LocalModel.red_natCast i (n : ℕ) : L.red i n = n :=
  L.red_coe.infer1.trans map_natCast.infer2
attribute [simp] Nat.Primes.LocalModel.red_coe Nat.Primes.LocalModel.red_zero
  Nat.Primes.LocalModel.red_one Nat.Primes.LocalModel.red_natCast
theorem _root_.Nat.Primes.LocalModel.lift_aux i x :
    ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases x = 0
  simp_all
  let ⟨y, hy⟩ := L.π_surj i x
  use y, y.property, Trans.trans (L.red_coe y) hy, by grind
def _root_.Nat.Primes.LocalModel.lift i x :=
  L.lift_aux i x |>.choose
theorem _root_.Nat.Primes.LocalModel.lift_mem x : L.lift i x ∈ L.S i :=
  L.lift_aux .. |>.choose_spec.1
theorem _root_.Nat.Primes.LocalModel.lift_av x : L.av (L.lift i x) ≤ 1 :=
  L.av_le_one_of_mem <| L.lift_mem x
@[simp]
theorem _root_.Nat.Primes.LocalModel.red_lift x : L.red i (L.lift i x) = x :=
  L.lift_aux .. |>.choose_spec.2.1
def _root_.Nat.Primes.LocalModel.lift_red_sub :=
  L.red_eq_iff L.lift_mem.infer1 hx L.red_lift.infer1
end
  -- Revised for ShortFLT9, adapted from OpenAI.
abbrev _root_.Nat.Primes.Modp (p : Nat.Primes) R [CommRing R] :=
  R ⧸ Ideal.span {(p.val : R)}
abbrev _root_.Nat.Primes.modp p {R} [CommRing R] : R →+* Nat.Primes.Modp p R :=
  Ideal.Quotient.mk.infer1
lemma _root_.Segre.labels {B} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p)
    (F : Type) [Field F] [Finite F] [p.val.CharP F] :
    ∃ l : F → B,
      ∀ᶠ i in Nat.Primes.LocalModel.U B,
        ∃ φ : F →+* _, ∀ x, p.modp (L.red i (l x)) = φ x := by
  let := ZMod.castHom (dvd_refl p.val) F |>.toAlgebra
  let localVal := p.val.ZMod
  let pb := Field.powerBasisOfFiniteOfSeparable localVal F
  have : Function.Surjective (Algebra.algebraMap ℤ localVal) := ZMod.intCast_surjective
  let ⟨g, hg, hd, hm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic
        (Polynomial.lifts_iff_coeff_lifts.infer1.mpr fun _ => this.infer1) <|
      minpoly.monic pb.isIntegral_gen
  have hrep y :
    ∃ f, Polynomial.aeval pb.gen (Polynomial.map (Algebra.algebraMap ℤ localVal) f) = y
  obtain ⟨r, hr⟩ := pb.exists_eq_aeval y
  obtain ⟨f, rfl⟩ := r.map_surjective.infer1 this
  simp_all
  choose s hs using hrep
  obtain ⟨e⟩ := L.hasQbar
  let ⟨y, hy⟩ :=
    IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) g
      (Polynomial.natDegree_pos_iff_degree_pos.mp
        (hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen))
  let x := e y
  have eval {A R} [CommRing A] [CommRing R] (f : A →+* R) x g :=
    Polynomial.aeval_algHom_apply f.toIntAlgHom x g |>.symm
  have hx : Polynomial.aeval x g = 0
  erw [← eval, hy, map_zero]
  have := L.mem_O_of_isIntegral ⟨g, hm, hx⟩
  let l y := Polynomial.aeval x <| s y
  have special (A : Subring B) hxA {R} [CommRing R] (f : A →+* R) :
    ∃ (r : F → A) (φ : F →+* Nat.Primes.Modp ..),
      (∀ y, l y = r y) ∧ ∀ y, p.modp (f (r y)) = φ y
  let : A := .mk x hxA
  let G := p.modp.comp f
  let alg :=
    (ZMod.castHom
        (ringChar.dvd
          (map_natCast.infer2.symm.trans ((Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl)))
        (p.Modp R)).toAlgebra
  have h : Polynomial.aeval (G this) (minpoly localVal pb.gen) = 0
  erw [← hg, Polynomial.aeval_map_algebraMap, ← eval,
    (Subtype.ext <| Trans.trans (eval A.subtype ..) hx : Polynomial.aeval this g = 0), map_zero]
  use (Polynomial.aeval this <| s ·), (pb.lift _ h).toRingHom, fun y =>
    eval A.subtype this _ |>.symm
  intro y
  have := pb.lift_aeval _ h ((s y).map (Algebra.algebraMap ..))
  rw [hs, Polynomial.aeval_map_algebraMap] at this
  exact Trans.trans (eval G ..) this.symm
  refine .intro l <| (L.eventually_mem_S this).mono fun i hi => ?_
  exact (special _ hi (L.π i)).elim fun r ⟨φ, hr, hφ⟩ =>
    ⟨φ, by simp_all⟩
section
variable {S K X₁ I₁ : Type} [Field K] {W : Finset S → ℝ} {v₁ : AbsoluteValue K ℝ}
  [Finite X₁] [Fintype I₁] (P : W.Price v₁) {L : Layout S X₁} {s : Finset S}
  (hs : s.Nonempty) (hL : L.supp ⊆ s)
def _root_.Function.Price.val_sum_le_soft (T : I₁ → X₁ → K) :
    P.val L (∑ i, T i) ≤ Real.soft (W s) (P.val L <| T ·) := by
  let f i : s → I₁ := fun _ => i
  let := Layout.pi fun a : s => Layout.atom a.val I₁
  rw [←
    show
      P.val (L.prod this) (∑ i, Function.tensorTmul (T i) (if · = f i then 1 else 0)) =
        Real.soft (W s) _
      from
      by
      rw [P.direct hs <|
          Trans.trans (L.supp_prod this)
            (hL.union_subset <|
              Trans.trans Layout.supp_pi.infer1
                (Set.iUnion_subset fun a =>
                  Trans.trans Layout.supp_atom.infer2 (Set.singleton_subset_iff.mpr a.property)))]
      simp [P.val_tmul, P.val_delta]
      simpa [Finset.IsBlock] using fun a ha i j _ _ _ h _ _ => h ⟨a, ha⟩ rfl]
  apply P.val_contract_le.infer3 |>.trans_eq'
  congr
  exact funext fun _ => by simp [Finset.sum_comm]
lemma _root_.Function.Price.val_diag [DecidableEq S] a b (d : I₁ → K) :
    P.val (Layout.wire a b I₁) (fun v => if v.1 = v.2 then d v.1 else 0) =
      Real.soft (W { a, b }) fun i => Real.logBot (v₁ (d i)) := by
  rw [(funext fun ⟨x, y⟩ => by simp [ite_and, eq_comm] :
      (fun v => if v.1 = v.2 then d v.1 else 0) = ∑ i, d i • (if · = (i, i) then 1 else 0)),
    P.direct (s := { a, b }) (by simp)]
  simp [P.val_smul, P.val_delta]
  exact
    Trans.trans Layout.supp_prod.infer2
      (Set.union_subset ((Layout.supp_atom.infer2).trans (by simp)) <|
        (Layout.supp_atom.infer2).trans (by simp))
  intro c hc i j v w
  simp
  grind
variable [Nonempty I₁]
section
variable [DecidableEq S]
lemma _root_.Function.Price.val_shared f X [FiniteNE X] :
    P.val (f.layoutShared X) (Function.tensorShared I₁ X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let g x : I₁ → X := fun _ => x
  rw [(funext fun y => by
    rw [Finset.sum_apply]
    let := Classical.arbitrary I₁
    rw [Finset.sum_eq_single <| y this]
    unfold Function.tensorShared
    grind
    grind
    simp : Function.tensorShared I₁ X K = ∑ x, (if · = g x then 1 else 0)),
    P.direct (Finset.univ_nonempty.image f)]
  simp [P.val_delta, ExtendedRiemannHypothesis.soft_const]
  exact
    Trans.trans Layout.supp_pi.infer1
      (Set.iUnion_subset fun this =>
        Trans.trans Layout.supp_atom.infer2 (Set.singleton_subset_iff.mpr <| by simp))
  intro a ha i j x y hr hx hy
  simp_all
  tauto
lemma _root_.Function.Price.val_wire a b X [FiniteNE X] :
    P.val (Layout.wire a b X) (wire X K) = ↑(W { a, b } * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  unfold wire
  simpa [ExtendedRiemannHypothesis.soft_const] using
    P.val_diag a b (fun _ => 1 : X → K)
end
def _root_.Function.Price.val_sum_le {T : I₁ → X₁ → K} {b} (h : ∀ i, P.val L _ ≤ b) :=
  Trans.trans (P.val_sum_le_soft hs hL T)
    (LE.le.soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma _root_.Function.Price.exists_term (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I₁ → X₁ → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I₁)) := by
  let ⟨i, _, hi⟩ := Finset.univ.exists_max_image (P.val L <| T ·) Finset.univ_nonempty
  use i, P.val_sum_le hs hL (by simp_all)
def _root_.Function.Price.exists_term_real {T : I₁ → X₁ → K} (hT : ∑ i, T i ≠ 0) : ∃ i,
        T i ≠ 0 ∧
          P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I₁) := by
  have : Nonempty I₁ := not_isEmpty_iff.mp fun _ => by simp_all
  let ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real.infer1 hT] at hi
  have : T i ≠ 0 := fun _ => by simp_all
  exact ⟨i, this, by rwa [P.val_eq_real.infer1 this, WithBot.coe_add.infer2.symm,
      WithBot.coe_le_coe] at hi⟩
def _root_.Function.Price.val_add_le T U :
    P.val L (T + U) ≤ Max.max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) :=
  by simpa using P.val_sum_le hs hL (T := ![T, U]) (by simp)
open Topology
variable {A : Type} [Field A] {I : Type*} {F : TyOn I} [Field.Each F]
structure _root_.Filter.Model l (φ : ∀ i, A → F i) where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add x y : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul x y : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y
variable {l : Filter I} {φ : ∀ i, A → F i} {X : Type}
section
variable (m : l.Model φ)
include m
lemma _root_.Filter.Model.sum {J} s (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  induction s using Finset.induction_on
  exact m.zero
  rename_i ha ih
  filter_upwards [ih, m.add ..] with i hi h
  rw [ha.sum_insert, ha.sum_insert, h, hi]
lemma _root_.Filter.Model.eq_zero x : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one]
  grind
lemma _root_.Filter.Model.comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono (by simp_all)
end
def _root_.AbsoluteValue.Tracks l (φ : ∀ i, A → _) (w : ∀ i, AbsoluteValue (F i) ℝ)
    (v : AbsoluteValue A ℝ) :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
lemma _root_.Filter.Model.av_of_tendsto [l.NeBot] (m : l.Model φ) {f : FnR A} : (∀ x, l.Tendsto
    (fun i => w i <| φ i x) (𝓝 (f x))) → ∃ v : AbsoluteValue .., ∀ x, v x = f x :=
  fun hf => by
    have fm x y : f (x * y) = _ :=
      tendsto_nhds_unique_of_eventuallyEq hf.infer1 ((hf x).mul (hf y)) <| (m.mul x y).mono
          (by grind)
    have : f 1 = 1 :=
      tendsto_nhds_unique_of_eventuallyEq hf.infer1 tendsto_const_nhds (m.one.mono (by simp_all))
    use ⟨.mk f fm, fun x => ge_of_tendsto' (hf x) (by simp), ?_, ?_⟩, fun _ => rfl
    intro x
    constructor
    intro hz
    change f x = 0 at hz
    by_contra h
    simp [← h.mul_inv_cancel₀, fm, hz] at this
    rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq hf.infer1 tendsto_const_nhds (m.zero.mono (by simp))
    intro x y
    refine
      le_of_tendsto_of_tendsto hf.infer1 (hf.infer1.add (hf y)) <| m.add x y |>.mono fun i hi => ?_
    simpa [hi] using w i |>.add_le ..
def _root_.Filter.Model.flexPriceOfTendsto [l.NeBot] (m : Filter.Model l φ)
    (tr : ∀ x, l.Tendsto (fun i => w i <| φ i x) (𝓝 (v x)))
    (P : ∀ i, AbsoluteValue.FlexPrice S <| w i)
    (p : ∀ {X} [Finite X], Layout .. → (X → A) → WithBot ℝ)
    (hp :
      ∀ {X} [Finite X] L (T : X → A),
        l.Tendsto (fun i => (P i).val L <| φ i ∘ T) (𝓝 (p L T))) :
    AbsoluteValue.FlexPrice S v where
  val := p
  ultra x
    y := le_of_tendsto_of_tendsto tr.infer1 ((tr x).max (tr y)) <|
        m.add x y |>.mono fun i hi => by simpa [hi] using P i |>.ultra ..
  val_eq_bot := by
    intro X _ L T
    constructor
    refine fun hb => funext fun x => ?_
    simpa [hb] using
      le_of_tendsto_of_tendsto'
        (ExtendedRiemannHypothesis.continuous_logBot.tendsto.infer1.comp tr.infer1) hp.infer2 fun
            i =>
        P i |>.entry_le_val L (φ i ∘ T) x
    rintro rfl
    exact
      tendsto_nhds_unique_of_eventuallyEq hp.infer2 tendsto_const_nhds <|
        m.comp_zero.mono (P · |>.val_eq_bot.mpr)
  val_tmul := by
    intro X Y _ _ L M T U
    apply tendsto_nhds_unique_of_eventuallyEq hp.infer2 <| hp.infer2 |>.add hp.infer2
    filter_upwards [Filter.eventually_all.mpr fun z : X × Y => m.mul ..] with i hi
    rw [← (P i).val_tmul]
    congr 1
    exact funext hi
  val_smul L c
    T := by
    apply
      tendsto_nhds_unique_of_eventuallyEq hp.infer2
        ((ExtendedRiemannHypothesis.continuous_logBot.tendsto.infer1.comp (tr c)).add hp.infer2)
    filter_upwards [Filter.eventually_all.mpr (m.mul c <| T ·)] with i h
    rw [Function.comp_apply, ← (P i).val_smul]
    congr 1
    exact funext h
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    let := Fintype.ofFinite Y
    apply
      le_trans _
        (add_le_of_nonpos_right
          (by
            rw [ExtendedRiemannHypothesis.soft_zero]
            exact
              Finset.sup_le fun z _ =>
                Trans.trans (LE.le.logBot_mono v.nonneg.infer1 (hv z))
                  ExtendedRiemannHypothesis.logBot_one.le :
            Real.soft 0 (fun y => Real.logBot (v (f y))) ≤ 0))
    apply
      le_of_tendsto_of_tendsto hp.infer2 <|
        hp.infer2 |>.add
          (le_rfl.continuous_soft.tendsto.infer1.comp
            (tendsto_pi_nhds.mpr fun z =>
              ExtendedRiemannHypothesis.continuous_logBot.tendsto.infer1.comp tr.infer1))
    let ⟨s, c, g, he⟩ := hf
    have auxLemma x s : ∀ᶠ i in l, φ i (∏ j ∈ s, g j x) = ∏ j ∈ s, φ i (g j x)
    induction s using Finset.induction_on
    simpa using m.one
    rename_i ha ih
    filter_upwards [ih, m.mul ..] with i hi h
    rw [ha.prod_insert, ha.prod_insert, h, hi]
    have eqn x := (m.mul c <| ∏ a ∈ s, g a x).and (auxLemma x s)
    have H y :=
      (m.sum Finset.univ fun x => T x * f (x, y)).and
        (Filter.eventually_all.mpr fun x => m.mul (T x) (f (x, y)))
    filter_upwards [Filter.eventually_all.mpr eqn, Filter.eventually_all.mpr H] with i hi H
    let q := P i
    let := φ i ∘ f
    apply
      le_trans _
        (le_rfl.add_le_add
          (by
            cases isEmpty_or_nonempty <| X × Y
            simpa [q.val_eq_bot.mpr Subsingleton.elim.infer2]
            let ⟨z, hz⟩ := Finite.exists_max (w i <| this ·)
            exact
              q.val_pure
                  (by use s, φ i c, fun a x => φ i <| g a x,
                      (fun a x y h => congrArg (φ i) (he.1 a x y h)); simp [this, he, hi]) z
                  hz ▸
                le_rfl.le_soft (fun z => Real.logBot (w i (this z))) z :
            q.val (L.prod M) this ≤ Real.soft.infer2))
    rw [← q.val_tmul]
    refine
      Eq.trans_le ?_ <|
        Trans.trans (q.val_contract_le M L _)
          (q.val_le_of_pull
            ((M.local_snd L).prod ((M.local_snd L).prod (M.local_fst L))) fun _ =>
            rfl)
    congr 1
    exact funext fun _ => by simp [h, H, this]
def _root_.AbsoluteValue.FlexPrice.Converges l (φ : ∀ i, _)
    (P : ∀ i, AbsoluteValue.FlexPrice S <| w i) (Q : v.FlexPrice S) :=
  ∀ {X} [Finite X] L (T : X → A),
    Filter.Tendsto (fun i => P i |>.val L <| φ i ∘ T) l (𝓝 (Q.val L T))
lemma _root_.AbsoluteValue.FlexPrice.Converges.real
    {P : ∀ i, AbsoluteValue.FlexPrice S <| w i} {Q : v.FlexPrice S}
    (h : Q.Converges l φ P) (m : l.Model φ) [Finite X] L (T : X → A) :
    l.Tendsto (fun i => (P i).real L <| φ i ∘ T) (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  exact tendsto_const_nhds.congr' <| m.comp_zero (X := X).mono <| by simp_all
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real.infer1 hn]
  let ⟨x, hx⟩ := Function.ne_iff.mp hn
  exact h.infer2.congr' ((m.eq_zero (T x)).mono fun i hi => P.infer1.val_eq_real _
      (Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩))
variable [Nonempty S] {u : Ultrafilter I} (m : Filter.Model u φ)
include m
theorem _root_.Filter.Model.price_limit_of_tendsto
    (tr : ∀ x, Filter.Tendsto (fun i => w i <| φ i x) u (𝓝 (v x)))
    (P : ∀ i, W.Price <| w i) :
    ∃ Q : W.Price v, Q.toFlexPrice.Converges u φ (P · |>.toFlexPrice) := by
  let p {X} [Finite X] L (T : X → A) :=
    Filter.limUnder u fun i => P.infer1.val L <| φ i ∘ T
  have hp {X} [Finite X] L (T : X → A) : Filter.Tendsto.infer2 (𝓝 (p L T))
  apply tendsto_nhds_limUnder
  let := Fintype.ofFinite
  let s := Insert.insert (Classical.arbitrary S) L.finite_supp.toFinset
  have : L.supp ⊆ s := by simp [s]
  let ⟨b, hb⟩ := (Set.finite_range fun x => Real.logBot (v (T x) + 1)).bddAbove
  let g i := P.infer1.val L <| φ i ∘ T
  have : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ (b + W s * Real.log (Fintype.card X))
  filter_upwards [Filter.eventually_all.mpr fun x =>
      (tr (T x)).eventually (ge_mem_nhds lt_add_one.infer1)] with
    i hi
  refine .intro bot_le ?_
  let q := P i
  let r := φ i ∘ T
  let E x := r x • (if · = x then 1 else 0)
  apply
    (funext fun y => by simp [E] : r = ∑ x, E x) ▸
      q.val_sum_le Finset.insert_nonempty.infer2 this
  intro x
  simpa [E, q.val_smul, q.val_delta, r] using
    Trans.trans (LE.le.logBot_mono (by simp) (hi x)) (hb <| .intro x rfl)
  let :=
    CompactIccSpace.isCompact_Icc.ultrafilter_le_nhds (u.map g) <|
      Filter.le_principal_iff.mpr this
  tauto
  let ⟨i₀, _⟩ := u.eventually_true.exists
  use ⟨m.flexPriceOfTendsto tr _ p hp, (P i₀).width_nonneg, (P i₀).width_singleton, ?_⟩,
    hp
  intro X J _ _ this L T hs this hT
  apply
    tendsto_nhds_unique_of_eventuallyEq hp.infer2
      (((LE.le.continuous_soft ((P i₀).width_nonneg _ hs)).tendsto _).comp
        (tendsto_pi_nhds.mpr fun j => hp.infer2))
  filter_upwards [m.zero,
    Filter.eventually_all.mpr fun x => m.sum Finset.univ fun xc => T xc x] with i hi hsum
  exact
    (funext <| by simp_all : φ i ∘ ∑ j, T j = ∑ j, φ i ∘ T j) ▸
      (P i).direct hs this fun a this j k x y h hx hy =>
        hT a this j k x y h (by grind) (by grind)
def _root_.Filter.Model.price_limit (tr : v.Tracks u φ w) (P : ∀ i, W.Price <| w i) :=
  m.price_limit_of_tendsto (fun a => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (tr a))) P
end
variable {S K X} [Field K] {v : AbsoluteValue K ℝ} [Finite X] (L) (T : X → K)
def _root_.AbsoluteValue.FlexPrice.pointwise (P : v.FlexPrice S)
    (T : TensorPrice.Raw K S) :=
  P.val T.lay T.val
instance : TopologicalSpace (v.FlexPrice S) :=
  .induced AbsoluteValue.FlexPrice.pointwise inferInstance
lemma _root_.AbsoluteValue.FlexPrice.isEmbedding_pointwise :
    Topology.IsEmbedding <| AbsoluteValue.FlexPrice.pointwise (S := S) (v := v) := by
  use .mk rfl
  rintro ⟨f⟩ ⟨g⟩ h
  suffices @f = @g by simp_all
  funext
  exact h.congrFun Layout.rawOf.infer2
@[fun_prop]
lemma _root_.AbsoluteValue.FlexPrice.continuous_val :
    Continuous fun P : AbsoluteValue.FlexPrice S v => P.val L T :=
  (continuous_apply (Layout.rawOf ..)).comp
    AbsoluteValue.FlexPrice.isEmbedding_pointwise.continuous
@[fun_prop]
lemma _root_.AbsoluteValue.FlexPrice.continuous_real :
    Continuous fun P : AbsoluteValue.FlexPrice S v => P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  simp
  fun_prop
  exact
    (WithBot.continuousOn_unbotD 0).comp_continuous AbsoluteValue.FlexPrice.continuous_val.infer2
      fun P =>
      h.mt
        P.val_eq_bot.1
          -- Revised for ShortFLT9, adapted from OpenAI.
lemma _root_.Layout.exists_split {S X} [FiniteNE X] L i :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A) (R : Layout S Y) (e :
      X ≃ _),
      Nat.card (L.Leg i) = Nat.card A ∧
        i ∉ R.supp ∧ L = ((Layout.atom i A).prod R).comap e := by
  let := L.legEquiv.trans <| Equiv.piSplitAt i _
  refine
    ⟨_, _, inferInstance, ?_, inferInstance, Layout.pi fun j => Layout.atom j.val _, this, rfl,
      ?_, ?_⟩
  exact Finite.of_surjective.infer1 <| Prod.snd_surjective.comp this.surjective
  exact fun ⟨x, y, h⟩ => by simp_all
  apply Equiv.eq_comap_of_local.infer1
  exact
    Layout.Local.prod (L.at_coord i).local_atom <|
      Layout.local_pi (L.at_coord · |>.local_atom)
variable {I Y} [Finite Y] {W : Finset S → ℝ} (p : W.Price v)
lemma _root_.Function.Price.real_on_comap L (e : Y ≃ X) T :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  unfold AbsoluteValue.FlexPrice.real
  congr 1
  simpa [Function.comp_def] using p.val_comap L (T ∘ e.symm) e
variable [DecidableEq S]
lemma _root_.Function.Price.move_leg_left L (T : X × Y → K) a b :
    |p.real ((Layout.atom a X).prod L) T - p.real ((Layout.atom b X).prod L) T| ≤
      W { a, b } * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  simpa [hT] using mul_nonneg (p.width_nonneg _ (by simp)) Real.log_natCast_nonneg.infer1
  have : Nonempty X := ⟨Function.ne_iff.mp hT |>.choose.1⟩
  have h c d :
    p.real ((Layout.atom d X).prod L) T - p.real ((Layout.atom c X).prod L) T ≤
      _ * Real.log (Nat.card X)
  rw [sub_le_iff_le_add', WithBot.coe_le_coe.symm, WithBot.coe_add, ← p.val_eq_real.infer1 hT, ←
    p.val_eq_real.infer1 hT, ← p.val_wire]
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact
    p.val_le_of_pull_contract.infer1 (fun q => ((q.2, q.1.2), (q.2, q.1.1))) 1
      (fun _ => fun _ _ => fun h => ⟨.intro h.2 h.1.2, h.2, h.1.1⟩) Layout.pure_const.infer2
          (by simp)
      fun _ => by simp [wire]
  exact
    abs_sub_le_iff.mpr
      <| .intro (by
        simp [Finset.pair_comm, h.infer2]) h.infer2
lemma _root_.Function.Price.move_on (L : Layout ..) (T : X → K) f g (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i, g i} * Real.log (Nat.card (L.Leg i)) := by
  induction s using Finset.induction_on generalizing f
  simp [L.map_congr fun i hi => h i hi (by simp)]
  rename_i i s hi ih
  let k := Function.update f i <| g i
  have : ∀ j i, f j = k j := fun _ h => Function.update_of_ne h .. |>.symm
  rw [hi.sum_insert]
  refine Trans.trans (abs_sub_le.infer1 (p.real (L.map k) T) _) (add_le_add ?_ ?_)
  exact
    (Function.update_self.infer3 : k i = g i) ▸
      (by
        rcases isEmpty_or_nonempty X
        · simp [show T = 0 from funext isEmptyElim]
        · let ⟨A, Y, ⟨_, _, ⟨_, R, ⟨e, ⟨hA, hR, hL⟩⟩⟩⟩⟩ := L.exists_split i
          rw [hA, hL]
          simpa [p.real_on_comap, R.map_congr fun j hj => this j
              (hj.ne_of_mem_of_not_mem hR)] using p.move_leg_left .. :
        |p.real.infer2 - p.real.infer2| ≤ W {f i, k i} * Real.log.infer1)
  exact Trans.trans (ih k (by grind)) (rfl.sum_congr fun j hj => by grind)
