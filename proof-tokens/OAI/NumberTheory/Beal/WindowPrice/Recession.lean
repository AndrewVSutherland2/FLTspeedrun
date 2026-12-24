import OAI.NumberTheory.Beal.SectorTap.Sweep
import OAI.NumberTheory.Beal.PowerPrice.Zoom
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! Protocol price. -/

/-! Interpretation of bare taps. -/

section

variable {ι} {«u» : Ultrafilter ι} (L : «u».Series) {«X»} [Finite «X»] [Nonempty «X»]
  (A : Cone.Env «X»)

/-- Joint reading of all taps. -/
def _root_.WindowPrice.TapList.read : WindowPrice.TapList «X» → L.Read k A :=
    ν t (t.map ν b b.h.coneUp.readTap k b.f).sup
@[simp] theorem _root_.WindowPrice.TapList.read_zero : (0 : WindowPrice.TapList «X»).read L A = ⊥
    := rfl
@[simp] theorem _root_.WindowPrice.TapList.read_ask {Y } (f : «X» → Y) h :
    WindowPrice.TapList.read L A F f.tapListAsk h = h.coneUp.readTap k f := by
        simp [WindowPrice.TapList.read, Function.tapListAsk]
@[simp] theorem _root_.WindowPrice.TapList.read_add (s t : WindowPrice.TapList «X») :
    (s + t).read .. = s.read .. ⊔ t.read L A := by simp [WindowPrice.TapList.read]
end

open Classical
variable {«K»} [Field «K»] [NumberField «K»] {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
  {«J» D N} («P» : A.Mux «K» «J» D N)
  {v : FinPlace «K»} {κ} (L : v.ScaledModel κ) (δ : D → ℝ)

/-- One requested window within the protocol. The shift `δ` is added to
the slope (determined by denominator, place and temperature). -/
def _root_.Cone.Env.Mux.slot i j   :=
  P.win i |>.read L G P.band i j G P.top i j <| δ i + V P.win i slope v κ

variable [Fintype D]
/-- What is read on one sheet. -/
def _root_.Cone.Env.Mux.read (s : «J»)  :=
  (P.tap s).read .. ⊔
    Finset.univ.sup ν i Finset.univ.sup ν j if P.page i j = s then P.slot L δ i j else ⊥

/-- Total price of the protocol. -/
def _root_.Cone.Env.Mux.cost [Fintype «J»]  := S s Ultrafilter.Asymptotic.st (P.read L δ s).cost
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Bracket estimate (internal interface)

 Here `T` remains finite. Our proof splits
into the bracket estimate and analytic estimates on profiles as
`T → ∞`.
-/

variable {«K»} [Field «K»] [NumberField «K»] {«X»} {A : Cone.Env «X»} {«J» D N} [Fintype «J»]
    [Fintype
    D] [Finite «X»] [Nonempty «X»] («P» : A.Mux «K» «J» D N)
def _root_.Cone.Env.Mux.curve (h «T» : ℝ) (γ : Fin u N → ℝ) i : P.Piece i → N.Curve :=
    ν a ⟨h.muxHeight «T», P.floorScore h «T» i, ν j P.level h «T» receipt i j a, ν j P.coeffScore h
    «T»
    i j + γ j⟩

/-- Stage baseline. Depends on seed parameter and radial measures. -/
def _root_.Cone.Env.Mux.baseCost h «T» b  (γ : _ → _) («μ» : _ → _)  :=
  S s A.drift F Real.coneUp M F P.off s M h «T» +
  S «u» X Cone.Sector.atom «u».2.2.val F Real.Seed b drift F Real.coneUp W P.level h «T» «u» +
  S i S a ∫ r, (P.curve h «T» F γ i i a).resid r ∂ «μ» a.val

variable {v : FinPlace «K»} {κ}
/-- Baseline, possibly unbounded through zoom. -/
def _root_.Cone.Env.Mux.baseline h «T»  (L : v.ScaledModel κ) (b : FnR L.I)  :=
  L.u.asymptoticMk ν «k» P.baseCost h «T» F b «k» 0 ν I L.lab «k» |>.«μ» I <| L.b «k»

/-- The amount subtracted from (baseline plus protocol price). Per
sensor this is proportional to the slope plus a geometrically weighted average. -/
def _root_.Cone.Env.Mux.correction v κ  (β : D → Fin u N → ℝ)  :=
  S i P.weight i * (S j j.prob F P.base i * β i j + V P.win i slope v κ)

/-- Quote in a lab using a coefficient map and the seed zoom b. -/
def _root_.Cone.Env.Mux.bid {«F» } [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
    h δ β live
    (e : «K» →+* «F») (L : v.ScaledModel κ) a
    (b : FnR L.I) «T»   :=
  L.u.asymptoticMk ν i P.rig e h «T» live F b i |>.bid a V L.lab i toPriceAt G Real.powerPriceWt
      (P.score h «T» δ β) F L.b i

def _root_.Cone.Env.Mux.core i : P.Piece i := mk _ P.win i |>.cut.mem_parts

structure _root_.Cone.Env.Mux.Schedule («P» : A.Mux «K» «J» D N) (v : FinPlace «K») (κ : ℝ) where
  h : ℝ
  pos : OVal h
  δ : D → ℝ
  β : D → Fin u N → ℝ

variable {«P»} («S» : «P».Schedule v κ)
def _root_.Cone.Env.Mux.Schedule.γ i j := S.β i j + V P.win i slope v κ

def _root_.Cone.Env.Mux.Schedule.η i (j : N.Fin) := S.β i j.castSucc - S.δ i

def _root_.Cone.Env.Mux.Schedule.target i j := P.band i j |>.lid 0 G P.top i j <| S.δ i + V P.win i
    slope v κ

variable («T» : ℝ)
def _root_.Cone.Env.Mux.Schedule.raiseBy s := P.off s * M S.h «T»

def _root_.Cone.Env.Mux.Schedule.port (i : D) : N.Port where
  level j := C F P.start i j.val * M S.h «T»
  slope j := P.coeffScore S.h «T» i j.castSucc + S.η i j

abbrev _root_.Cone.Env.Mux.Schedule.curve i (a : P.Piece i)  := P.curve S.h «T» F S.γ i i a

def _root_.Cone.Env.Mux.Schedule.depth lower i j := S.port «T» i |>.depth W S.curve «T» i F P.core
    i lower j

/-- Bookkeeping conditions ensured by taking `T` sufficiently large. -/
structure _root_.Cone.Env.Mux.Schedule.OK  where
  t_pos : OVal «T»
  score_gt i t : P.floorScore S.h «T» i < P.score S.h «T» S.δ S.β i t
  curve i a : S.curve «T» i a |>.Valid
  nominal i a : P.curve S.h «T» 0 i a |>.Valid
  port i : S.port «T» i |>.Valid
  window lower i j : Function.Window 0 <| S.depth «T» lower i j
  exterior i j {a} : a ≠ P.core i → Q r OVal r →
    (S.curve «T» i a).«cap» r ≤ X S.port «T» i line j r

def _root_.Cone.Env.Mux.Schedule.slotErr lower i j   :=
  V P.win i cut.J.mass * ∫ r, |S.depth «T» lower i j r - S.target i j r| ∂Profile.logHaar

variable [Fintype D] [Fintype «J»]
def _root_.Cone.Env.Mux.Schedule.error lower   := ∑ _s : «J», S i S j S.slotErr «T» lower i j

/-- A concrete sensor realization. -/
structure _root_.Cone.Env.Mux.Schedule.Run (L : v.ScaledModel κ) where
  ok : S.OK «T»
  live : Bool
  b : L.I → ℝ
  scale : ∃ g > 0, Q «k» L.b «k» = g * b «k»
  «F» : Type
  [field : Field «F»] [charZero : CharZero «F»] [isAlgClosed : IsAlgClosed «F»]
  e : «K» →+* «F»
  σ : «F» →+* L.B
  emb : σ.comp e = L.emb
  z : L.I → Q i P.Term i → L.B
  av «k» i t : V L.lab «k» av W z «k» i t = Real.exp (-(P.score S.h «T» S.δ S.β i t / L.b «k»))

attribute [instance] Cone.Env.Mux.Schedule.Run.field Cone.Env.Mux.Schedule.Run.charZero
    Cone.Env.Mux.Schedule.Run.isAlgClosed

variable {«S» «T»} {«L»} («R» : S.Run «T» L) [Finite «X»] [Nonempty «X»]
def _root_.Cone.Env.Mux.Schedule.Run.raw  :=
  L.u.asymptoticMk ν «k» P.rig R.e S.h «T» R.live F R.b «k» |>.cost V L.lab «k» toPriceAt R.σ F R.z
      «k»

def _root_.Cone.Env.Mux.Schedule.Run.protocol  := if R.live then P.cost L S.δ else 0

/-- Like the baseline, but with actual rather than nominal residual. -/
def _root_.Cone.Env.Mux.Schedule.Run.backing  :=
  L.u.asymptoticMk ν «k» P.baseCost S.h «T» F R.b «k» S.γ ν I L.lab «k» |>.«μ» I <| L.b «k»

/-- Bracket the raw cost using slot errors. -/
def _root_.Cone.Env.Mux.Schedule.Run.Bracket  :=
  R.raw - R.backing - L.u.asymptoticConst R.protocol ∈
    Set.Icc (-L.u.asymptoticConst G S.error «T» Bool.true) F L.u.asymptoticConst G S.error «T»
        Bool.false
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Scale averaging

We need a mean on positive factors with the property that, to prove the
mean of f is ≤ c, we can show that f ≤ c in weighted average on every
dilate of a finite template (multiset). Weight is the factor itself.

An invariant mean would do. For convenience we construct an appropriate
mean directly. Indeed, two templates have a joint refinement (all pairwise
products). We use general results on means rather than introducing another
ultrafilter limit.
-/

abbrev _root_.WindowPrice.Factor := {x : ℝ // OVal x}
def _root_.WindowPrice.targets  :=
  {f | Function.Bdd f ∧ ∃ («J» : Type) (_ : Fintype «J») (_ : Nonempty «J») («w» : «J» →
      WindowPrice.Factor),
    Q g Z S j (g * «w» j).val * f M g F «w» j}

lemma _root_.WindowPrice.exists_targets : ∃ m : Mean WindowPrice.Factor, J Local f
    WindowPrice.targets Z m f := by
  refine Set.meanSolve _ ⟨Real.bddConst 0, Unit, inferInstance, inferInstance, Function.const _ 1,
      by simp⟩
    (fun _ hf _ hh => receipt _ (by
      let receipt bf I mk _ receipt _ «u» hf := hf
      let receipt bh «J» mk _ receipt _ v hh := hh
      use bf.add bh, I × «J», inferInstance, inferInstance, ν «p» «u» «p».1 * v «p».2
      intro g
      simp only [ mul_add, Finset.sum_add_distrib]
      apply add_nonneg
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_nonneg
      intro j _
      simpa only [mul_comm _ <| v j, ← mul_assoc] using hf _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_nonneg
      intro i _
      simpa only [mul_assoc] using hh <| g * «u» i) k le_rfl) J μ _ h h.1
  rintro f ⟨-, «J», _, _, «w», hf⟩ ε hε
  by_contra! bad
  refine V hf 1 not_gt F Finset.univ_nonempty.sum_neg Local j J
  exact mul_neg_of_pos_of_neg (by grind) <| by grind

def _root_.WindowPrice.factorMean  := WindowPrice.exists_targets.choose
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section

/-- Affine simulation by labs at a given place and temperature. -/
abbrev _root_.WindowPrice.TestPrice.At {«K» } [Field «K»] [NumberField «K»]
    (b : WindowPrice.TestPrice «K»)
    v κ   := b.Transfer fun L : FinPlace.ScaledModel v κ => L.testPrice

/-- Our pricing system. -/
structure _root_.WindowPrice.System «K» [Field «K»] [NumberField «K»] where
  /-- Cold prices -/
  «C» : WindowPrice.TestPrice «K»
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  «W» v κ : WindowPrice.TestPrice «K»
  /-- Base place -/
  v₀
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    fun L : {L : FinPlace.ScaledModel v₀ 0 // L.testPrice.SameTaps «C»} => L.val.testPrice
  /-- Warm simulation -/
  W_transfer v {κ} (h : OVal κ) : «W» v κ |>.At v κ
  /-- Positive homogeneity -/
  C_scale {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {g }
      (hg : OVal g) (t : A.Test «K») :
    C.cost F t.scale g = g * C.cost t
  /-- Domination -/
  dom {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} v
      {κ} (h : OVal κ) {t : A.Test «K»} : t.Pure → X «W» v κ cost t ≤ C.cost t
  /-- Product formula -/
  pf {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {κ} (h : OVal κ)
      {s } {t : A.Test «K»} : t.Covered s → ∑ v ∈ s,
          v.place.weight * (C.cost t - X «W» v κ cost t) ≤
      C.cost F t.discount κ - C.cost t + κ * t.fee

variable {«K»} [Field «K»] [NumberField «K»] {κ}
theorem _root_.FinPlace.ScaledModel.testPrice_at {v : FinPlace «K»}
    (L : v.ScaledModel κ) : L.testPrice.At v κ :=
  rfl.transfer_of_eq L

section
variable («P» : WindowPrice.System «K») {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {t :
    A.Test «K»}
theorem _root_.WindowPrice.System.C_transfer : P.C.At P.v₀ 0 := P.C_transfer'.trans ν i
    rfl.transfer_of_eq i.val
-- 9
theorem _root_.WindowPrice.System.pf_pure (h : OVal κ) s : t.Pure → ∑ v ∈  s, v.place.weight *
    (P.C.cost t -
    X P.W v κ cost t) ≤ κ * t.fee :=
  by
  intro ht
  have : t.Covered s
  intro «w» D h hmem
  simp [ht «w» D h hmem]
  simpa [ht.discount] using P.pf h this

theorem _root_.WindowPrice.System.pf_single v : OVal κ → t.Pure → P.C.cost t - X P.W v κ cost t ≤ κ
    *
    J C t.fee v.place.weight :=
  by
  intro h ht
  rw [← mul_div_assoc, v.place.weight_pos.le_div_iff₀']
  simpa using P.pf_pure h {v} ht

end

open Topology
/-- Candidate data for constructing a system. -/
structure _root_.WindowPrice.Frame «K» [Field «K»] [NumberField «K»] where
  «C» : WindowPrice.TestPrice «K»
  «W» : FinPlace «K» → ℝ → WindowPrice.TestPrice «K»
  v₀ : FinPlace «K»
  ι : Type
  lab : ι → v₀.ScaledModel 0
  ice : C.Transfer (lab · |>.testPrice)
  warm v {κ} (hk : OVal κ) : «W» v κ |>.At v κ

section
variable («F» : WindowPrice.Frame «K»)
def _root_.WindowPrice.Frame.cold := F.ice.trans ν i rfl.transfer_of_eq F F.lab i

/-- The system properties at a single test. -/
structure _root_.WindowPrice.Frame.OK {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} (t :
    A.Test «K»)  where
  same i : t.Taps → (F.lab i).testPrice.cost t = F.C.cost t
  hom {g } : OVal g → F.C.cost F t.scale g = g * F.C.cost t
  dom v {κ} : OVal κ → t.Pure → X F.W v κ cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : OVal κ) {s } : t.Covered s → ∑ v ∈ s, v.place.weight * (F.C.cost t -
      X F.W v κ cost t) ≤
      F.C.cost F t.discount κ - F.C.cost t + κ * t.fee

variable {«X» Y} [Finite «X»] [Nonempty «X»] [Finite Y] [Nonempty Y] {A : Cone.Env «X»} {«E» :
    Cone.Env Y}
  (t : A.Test «K»)
def _root_.WindowPrice.Frame.discount_zero : t.discount 0 = t := by
  induction t using Cone.Env.Test.induct <;> simp_all

lemma _root_.WindowPrice.Frame.ok_limit (t' : ℕ → Cone.Env.Test «K» «E»)
    (h : Function.Each F.OK t') τ
    (htaps : Q n t.Taps → V t' n Taps) (hpure : Q n t.Pure → V t' n Pure)
    (hcov : Q n J Q s t.Covered V t' n Covered s) (hfee : Q n V t' n «fee» = t.fee)
    (lim : ∀ {b : WindowPrice.TestPrice «K»} {v κ}, b.At v κ → ∀ d {g }, OVal g →
      Filter.Tendsto (ν n b.cost <| t' n |>.discount d |>.scale g) Filter.atTop
        F 𝓝 B F b.cost (t.discount d |>.scale g) M g τ) :
    F.OK t := by
  have price {b : WindowPrice.TestPrice «K»} {v κ} (hb : b.At v κ)  := by
    simpa [WindowPrice.Frame.discount_zero] using lim hb 0 one_pos
  constructor
  intro i ht
  simpa using tendsto_nhds_unique_of_eventuallyEq
    F price V F.lab i testPrice_at F price F.cold
    <| .of_forall ν n h n |>.same i <| htaps n ht
  intro g hg
  have := lim F.cold 0 hg
  simp  [WindowPrice.Frame.discount_zero] at this
  simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq this
    F V price F.cold const_mul g <| .of_forall ν n h n |>.hom hg
  intro v κ hk ht
  simpa using le_of_tendsto_of_tendsto' F price G F.warm v hk F price F.cold
    ν n h n |>.dom v hk <| hpure n ht
  intro κ hk s ht
  simpa using le_of_tendsto_of_tendsto'
      (tendsto_finsetSum s Local v V V price F.cold sub F price G F.warm v hk const_mul
      v.place.weight)
    F (lim F.cold κ one_pos K sub price F.cold).add_const _ ν n by
      simpa  [ hfee n] using h n |>.pf hk <| hcov n s ht
end
end

variable {«K» } [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ } (L : v.ScaledModel κ)

variable {«X» } {A : Cone.Env «X»}
section
variable [Finite «X»] [Nonempty «X»] {b : WindowPrice.TestPrice «K»} (hb : b.At v κ)
include hb
def _root_.WindowPrice.TestPrice.At.cost_congr {t t' : A.Test «K»}
    (h : ∀ L : v.ScaledModel κ, t.read
    L = t'.read L) := hb.eq F .cost
    t F .cost t' ν L congrArg (ν r Ultrafilter.Asymptotic.st _) <| h L

variable [pr : Profiles]
variable {t t' : A.Test «K»}
def _root_.WindowPrice.TestPrice.At.cost_le (h : ∀ L : v.ScaledModel κ, t.read L ≤ t'.read L) :=
    hb.le F .cost t F .cost t' ν L
    L.testPrice_le <| h L
def _root_.WindowPrice.TestPrice.At.cost_le_of_ub {c }
    (h : ∀ L : v.ScaledModel κ, V t.read L UB F t'.read L F L.U.asymptoticConst c) := hb.le F .cost
        t G .add F .cost t' F .const c ν L
        L.testPrice_le_of_ub <| h L

theorem _root_.WindowPrice.TestPrice.At.cost_zero : b.cost T 0 F A.Test «K» = 0 := by
  apply hb.eq eK .cost <| .const 0
  intro L
  simp [← Ultrafilter.Asymptotic.const_inj («u» := L.U), L.const_testPrice]

theorem _root_.WindowPrice.TestPrice.At.cost_nonneg (t : A.Test «K») : Z b.cost t := hb.cost_zero (A
    := A) ▸ hb.cost_le (by simp)

theorem _root_.WindowPrice.TestPrice.At.cost_interp {t₀ t₁ t : A.Test «K»} {s } : s ∈ Set.Icc 0 1 →
    (∀ L :
    v.ScaledModel κ, Ultrafilter.Series.Read.Interp s F t₀.read L F t₁.read L <| t.read L) → b.cost
        t ≤
    C 1 s*b.cost t₀ + s*b.cost t₁ :=
  by
  intro hs h
  apply hb.le F .cost t <| .add G .const_mul _ F .cost t₀ <| .const_mul s <| .cost t₁
  intro L
  rw [← Ultrafilter.Asymptotic.const_le , map_add, Ultrafilter.Asymptotic.const_mul,
      Ultrafilter.Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice]
  exact h L |>.cost hs

variable {Y} [Finite Y] [Nonempty Y] {«E» : Cone.Env Y}
end

/-- Keep commands and combine tops (or lower the tops).

Typically `a` and `b` are weights summing to one, for convexity.
Or both are one, for recession.
-/
inductive _root_.Cone.Env.Test.Mix a b : A.Test «K» → A.Test «K» → A.Test «K» → Prop
  | zero : Mix a b 0 0 0
  | run {c h h' H } (hle : H ≤ a*h + b*h') :
      Mix a b F c.testRun h F c.testRun h' G Cone.Env.Cmd.testRun c H
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b B x x' B y y' B z z'

section
omit [NumberField «K»]
variable {a b}

variable (x : A.Test «K»)
theorem _root_.Cone.Env.Test.mixScale {r s t } : t = a*r + b*s → Cone.Env.Test.Mix a b F
    x.scale r F x.scale s F x.scale t := by
  intro h
  induction x using Cone.Env.Test.induct
  tauto
  simp  [ h]
  exact .run p le_of_eq by ring
  rename_i hx hy
  simpa using hx.add hy

theorem _root_.Cone.Env.Test.Mix.refl s : x.Mix C 1 s s x x := by
  simpa using x.mixScale (r := 1) (s := 1) (t := 1) <| by ring

theorem _root_.Cone.Env.Test.pad_left : Cone.Env.Test.Mix 1 1 F x.scale 0 x x := by
  simpa using x.mixScale (s := 1) (t := 1) <| by ring
end

variable [Finite «X»] [Nonempty «X»] {x y z : A.Test «K»} {a s : ℝ}

section
variable [Profiles] {b : WindowPrice.TestPrice «K»} (hb : b.At v κ)
include hb
def _root_.WindowPrice.TestPrice.At.mix hs  (h : x.Mix C 1 s s y z) :=
  hb.cost_interp hs ν L (by
    induction h
    exact P Real.interp_refl
    rename_i c _ _ _ h
    cases c
    simpa using Cone.Env.Tap.interp_read L _ h
    simpa using Cone.Env.Win.interp_read_top L _ hs k by grind
    rename_i hx hy
    simpa using hx.sup hy : Ultrafilter.Series.Read.Interp s F x.read L F y.read L <| z.read L)
end

theorem _root_.FinPlace.ScaledModel.read_scale_zero_of [L.WindowLaws] : (x.All ν «w» w.slope v κ =
    0) →
    Cone.Env.Test.read L F x.scale 0 = ⊥ :=
  by
  induction x using Cone.Env.Test.induct2 <;> simp_all

def _root_.Cone.Env.Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) :=
  L.read_scale_zero_of k cap ν h Eq.slope_one G P hx _ h

variable [Profiles] («P» : WindowPrice.System «K»)
theorem _root_.WindowPrice.System.C_scale_nonneg (ha : Z a) (x : A.Test «K») :
    P.C.cost F x.scale a =
    a * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  simp
  apply Eq.trans _ <| P.C_transfer.cost_zero (A := A)
  apply P.C_transfer.cost_congr
  intro L
  rw [L.read_scale_zero_of (x := x) k by simp, Cone.Env.Test.read_zero]
  exact P.C_scale h x

variable (v)

  (hκ : OVal κ)
include hκ
open scoped Topology in
theorem _root_.WindowPrice.System.recession {x y z : A.Test «K»} :
    x.Mix 1 1 y z → X P.W v κ cost z ≤
    X P.W v κ cost x
    + P.C.cost y :=
  by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : Cone.Env.Test .., J Local t G Set.Ioc 0 1 ∃ r : Cone.Env.Test .., r.Pure ∧
    (∀ L : v.ScaledModel κ, Ultrafilter.Series.Read.Interp t F x.read L F r.read L <| z.read L) ∧
    ∀ L : P.v₀.ScaledModel 0,
      Ultrafilter.Series.Read.Interp J C 1 2 F m.read L F (y.scale <| 2 * t⁻¹).read L <| r.read L
  induction h
  use 0, cap ⟨0, by simp, k P Real.interp_refl,
    k P Real.interp_refl⟩
  rename_i c a b _ _
  cases c
  rename_i «u»
  use Real.testTap «u» <| 2*a, μ t ht ⟨Real.testTap «u» <| a+t⁻¹*b, by simp, J, J⟩
  intro
  simp
  apply u.interp_read
  rw [mul_add, ht.1.ne'.mul_inv_cancel_left₀]
  grind
  intro L
  simp
  apply u.interp_read L
  grind
  rename_i «w» D
  let «u» := {«w» with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl}
  let := a + w.slope v κ / D.lo
  use Real.testWin «u» D <| 2*this, μ t ht ⟨Real.testWin «u» D <| this+t⁻¹*b,
      by simp [«u»], J, J⟩
  intro L
  simp  [ rfl.slope_one («w» := «u»)]
  apply w.interp_read_top L mk ht.1.le ht.2
  intro r hr
  rw [zero_div, add_zero, mul_add t, ht.1.ne'.mul_inv_cancel_left₀]
  linarith [mul_le_mul_of_nonneg_left (D.pos.div_le_div_of_nonneg_left V L.val_glob w.ne nonneg
      hr.1 : w.slope .. / r ≤ w.slope .. / D.lo) ht.1.le]
  intro L
  simp
  apply w.interp_read_top L
  norm_num
  grind
  rename_i i j
  let mk m h := i
  let mk n «k» := j
  use m+n
  intro t ht
  let mk r receipt hr fr gr := h t ht
  let mk s receipt hs fs gs := «k» t ht
  use r+s, Cone.Env.Test.all_add .. |>.mpr mk hr hs
  constructor <;> intro L
  simpa using fr L K sup fs L
  simpa using gr L K sup gs L
  let f t := C 1 t* X P.W v κ cost x + P.C.cost y + t* P.C.cost m/2
  rw [← show f 0 = (P.W ..).cost x + P.C.cost y by grind]
  apply ge_of_tendsto <| (by fun_prop : Continuous f).continuousAt.tendsto.mono_left <|
    nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with t ht
  let mk r receipt hr hw hc := hm t ht
  have := ht.1
  have := P.dom v hκ hr R P.C_transfer.cost_interp (by norm_num) hc
  rw [P.C_scale <| by positivity] at this
  apply P.W_transfer v hκ |>.cost_interp ⟨ht.1.le, ht.2⟩ hw |>.trans
  apply X add_le_add_right F this.mul_le_mul_of_nonneg_left ht.1.le _ trans_eq
  grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {ι} {«u» : Ultrafilter ι} {L : «u».Series}
  {«X»} [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»} {«G»} [AddCommGroup «G»] [Finite «G»]
  {I «J» J' «T»}
  («R» : L.Read k A) {f } (hf : A.Typed I f)
include hf
lemma _root_.LE.le.windowPriceFresh
    (h: «T» ≤ I) {«P» «Q»: Cone.Sector.Probe L I _}: «P» ≤ «Q» → P.res «T» =
        Plane.probeTap 0 → Q.defect «P»
        = V Q.res «T» defect
        F Plane.probeTap 0 → (R.left (k Cone.Sector.atom «T» «G») ⊔ Q.read μ _ z f z.1
            + z.2).cost =
      («R» ⊔ P.read k f).cost + Q.defect «P» := by
  intro hle hfresh hdef
  let «B» := Cone.Sector.atom «T» «G»
  let g (z : «X» × «G») := f z.1 + z.2
  have hg : tail _ u.toFilter V A.prod «B» Typed I g := .of_forall k cap ν e congrArg₂ _
    F hf e.1 <| e.2 h
  have hfst : tail _ u.toFilter (A.prod «B»).«Local» .. := .of_forall k Cone.Env.local_fst
  -- The old probe is invariant under noise.
  have : (P.read ..).left _ =
      P.read k g
  apply Ultrafilter.Series.Read.ext
  intro «W» z hz
  rw [Filter.Eventually.sees_comap hfst, Filter.Eventually.worldSees_read (.of_forall k hf),
      Filter.Eventually.worldSees_read hg]
  have hy  :=
    (LE.le.has_res h K mp by
      rw [hfresh, Ultrafilter.Series.World.has_tap]
      exact Ultrafilter.Series.World.assigns_atom.mp J receipt
          Ultrafilter.Series.World.assigns_prod.mp hz).2
  use fun receipt _ _ hx => mk hz hx.add hy,fun mk _ hx => receipt hz
      J mk Ultrafilter.Series.World.assigns_prod.mp hz hx.sub hy K congr .of_forall k by
          ext; simp [g]
  unfold Ultrafilter.Series.Read.left at this
  apply le_antisymm
  rw [← Ultrafilter.Series.Read.cost_left J k «B» <| «R» ⊔ _]
  unfold Ultrafilter.Series.Read.left
  rw [Filter.Eventually.comap_sup hfst, this]
  exact Filter.Eventually.probeRead_ub hg .. |>.sup_left _ |>.cost
  rw [hdef, ← Cone.Sector.Probe.cost_read_id]
  refine LE.le.cost_decouple' J (Q.read k f) J
  rw [Ultrafilter.Series.Read.left, Filter.Eventually.comap_sup hfst, this]
  exact sup_le_sup_left G Filter.Eventually.read_mono hg hle _
  -- The new probe, if available also on x, recovers its restriction on y.
  intro «W» z hz
  rw [Filter.Eventually.sees_comap <| .of_forall k Cone.Env.local_snd,
    Filter.Eventually.worldSees_read <| .of_forall k Cone.Env.typed_atom,
    LE.le.has_res h]
  have hy := Ultrafilter.Series.World.assigns_prod.mp hz.assigns |>.2
  let := Ultrafilter.Series.World.sees_sup.mp hz
  use hz.assigns, hy, Ultrafilter.Series.World.assigns_atom.mp hy |>.1,
      (Filter.Eventually.worldSees_read hg |>.mp
      J receipt Ultrafilter.Series.World.sees_sup.mp this.1).2.sub
          (Filter.Eventually.worldSees_read (by simp_all) |>.mp
    (Filter.Eventually.sees_comap hfst |>.mp this.2).2).2 K congr .of_forall k by
      ext; simp [g]

end

/-!
# Reducing the tests needed to construct a system

In order to construct a pricing system (`WindowPrice.System`), given a
candidate (`WindowPrice.Frame`), we only have to check the properties on
tests with **literal** taps: ordinary (finite residue) taps, without
sector masking.

We grow the mask of a residue tap with `WindowPrice.Unmask` and pay an exact
surcharge, and approximate exact taps by residue ones via the shadow
results.
-/

open Classical
variable {«K»} [Field «K»] [NumberField «K»] {«X»} {A : Cone.Env «X»}
def _root_.Cone.Env.Tap.Literal (a : A.Tap «K»)  := a.m ≠ 0 ∧ a.cut.J = a.cut.I
def _root_.Cone.Env.Test.Literal (t : A.Test «K»)  := Q a Q h fee F .tap a h ∈ t → a.Literal
variable {J' «T» : Cone.Sector} (a : A.Tap «K») (s : J'.Bisect a.cut.J «T») (hi)
/-- Add a new noise atom to the value. -/
def _root_.Cone.Env.Tap.grow : Cone.Env.Tap «K» F A.prod w «T».atom a.m.ModO «K» :=
  ⟨.«mk» a.cut.I J' hi, ν z V Nat.ModO.modO_surjective B w a.m.modO a.x z.1 z.2 choose,
    by
      intro x y e
      dsimp
      rw [a.typed e.1, e.2 <| s.right_le.trans hi],
    a.m⟩

section Pull
variable {Y} {«E» : Cone.Env Y} (t : A.Test «K»)
variable {f} (hf : E.Local A f)
def _root_.WindowPrice.all_pull «p» :
    V t.pull hf All «p» ↔ t.All ν «w» «p» <| w.pull hf := by
  induction t using Cone.Env.Test.induct2 <;> simp_all

def _root_.WindowPrice.discount_pull d :
    (t.pull hf).discount d = (t.discount d).pull hf := by
  induction t using Cone.Env.Test.induct2 <;> simp_all

variable [Finite «X»] [Finite Y] [Nonempty Y]

lemma _root_.WindowPrice.fee_left : (t.pull <| Cone.Env.local_fst («B» := «E»)).«fee» = t.fee := by
  have auxLemma («w» : A.Win «K») : (w.pull <| Cone.Env.local_fst («B» := «E»)).rms = w.rms
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp only [Cone.Env.Win.rms, (by grind : @Finset.univ _ eK Fintype.ofFinite =
      T Finset.univ F Finset «X» ×ˢ T Finset.univ F Finset Y), Finset.expect_product]
  simp
  induction t using Cone.Env.Test.induct2 <;> simp_all
end Pull

section Steps
variable [Profiles] [Finite «X»] [Nonempty «X»] («F» : WindowPrice.Frame «K»)
  (t) (a : A.Tap «K»)

end Steps

def _root_.Cone.Sector.gaps (I «J» : Cone.Sector)  := (if J.lo = I.lo then 0 else 1) + if J.hi =
    I.hi then 0 else 1

def _root_.Cone.Env.Cmd.windowPriceWeight : A.Cmd «K» → ℕ
  | .win .. => 0
  | .tap a => a.cut.I.gaps a.cut.J + if a.m = 0 then 1 else 0

def _root_.WindowPrice.fuel : A.Test «K» →+ ℕ :=
  Multiset.sumAddMonoidHom.comp F Multiset.mapAddMonoidHom ν ch ch.1.windowPriceWeight

def _root_.WindowPrice.fuel_run (c : A.Cmd «K») h : WindowPrice.fuel F c.testRun h =
    c.windowPriceWeight := rfl

def _root_.WindowPrice.fuel_pull (t : A.Test «K») {Y } {«E» : Cone.Env Y} {f} (hf : E.Local A f) :
    WindowPrice.fuel F t.pull hf = WindowPrice.fuel t := by
  induction t using Cone.Env.Test.induct2 <;> simp_all [WindowPrice.fuel_run,
      Cone.Env.Cmd.windowPriceWeight]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] {«X»} {A : Cone.Env «X»} {D } («P» : A.Mux «K» Unit D 1)
section
variable [NumberField «K»]
section
variable [Fintype D]
def _root_.Cone.Env.Mux.windows g d   :=
  S i Real.testWin F P.win i F P.base i
    M g C G P.top i 0 M d J C V P.win i tau V P.base i hi

variable [Finite «X»] [Nonempty «X»]
/-- Solo protocol realizing a test (with scaled heights and discounts). -/
structure _root_.Cone.Env.Mux.Match (t : Cone.Env.Test «K» A)  where
  win : Q «p» t.All «p» → Q i «p» <| P.win i
  «fee» : S i X Cone.Env.Cmd.win F P.win i F P.base i «fee» = t.fee
  read {v κ} (L : FinPlace.ScaledModel v κ) g d :
    (t.discount d |>.scale g).read L =
      (P.tap () |>.scale g).read .. ⊔ Cone.Env.Test.read L G P.windows g d
end
def _root_.Function.muxSolo (tap : WindowPrice.TapList «X») (win : D → A.Win «K») (base : D → Band)
    (top : FnR D) :
    A.Mux «K» Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win
  base
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off  := by simp
  top i _ := top i

variable [Finite «X»] [Nonempty «X»]

def _root_.Cone.Env.Mux.solo_scale_one : P.scale 1 1 one_pos = «P» := by
  have tx (t : WindowPrice.TapList «X») : t.scale 1 = t
  induction t using WindowPrice.TapList.induct <;> simp_all
  simp [Cone.Env.Mux.scale, tx]

def _root_.Cone.Env.Mux.solo_scale_comm g h d hd :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : WindowPrice.TapList «X») : (t.scale h).scale g = (t.scale g).scale h
  induction t using WindowPrice.TapList.induct <;> simp_all [mul_left_comm]
  simp [Cone.Env.Mux.scale, tx, mul_left_comm]

def _root_.Cone.Env.Mux.solo_scale_empty (he : D → False) g d hd :
    P.scale g d hd = P.scale g 1 one_pos := by
  have : IsEmpty D := .«mk» he
  simp [Cone.Env.Mux.scale, funext_iff]

variable [Fintype D] {v : FinPlace «K»} {κ} (L : v.ScaledModel κ)

section
variable {«P» t} (h : P.Match t)
include h
lemma _root_.Cone.Env.Mux.Match.scaled g : (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost F
    t.scale g := by
  have e : t.discount 0 = t
  clear h
  induction t using Cone.Env.Test.induct <;> simp_all
  have := h.read L g 0
  rw [e] at this
  simp [Cone.Env.Mux.cost, FinPlace.ScaledModel.testPrice, this, Cone.Env.Mux.read,
      Cone.Env.Mux.slot, Cone.Env.Mux.band, Cone.Env.Mux.windows]

lemma _root_.Cone.Env.Mux.Match.cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa  [Cone.Env.Mux.solo_scale_one] using h.scaled L 1

end
end

open Topology
variable {n }
abbrev _root_.Nat.WindowProtocol (D : Type) n := D → Fin u n
abbrev _root_.Nat.muxFiber n i := Nat.WindowProtocol {i' : D // i' ≠ i} n

variable [DecidableEq D]
variable (i : D)
def _root_.Cone.Env.Mux.line : Fin u n × n.muxFiber i ≃ n.WindowProtocol D :=
  X Equiv.piSplitAt i eK Fin symm

variable [Fintype D]
variable (s : Nat.WindowProtocol D n)
def _root_.Nat.WindowProtocol.gridOffset :=
  u (u n : ) + S i C T (u n : ) ℝ F s i

def _root_.Nat.WindowProtocol.lt_gridOffset : (u n : ) < s.gridOffset :=
  lt_add_of_lt_of_nonneg eK lt_add_one F Finset.sum_nonneg Local i sub_nonneg.mpr p Nat.cast_le.mpr
      by omega

variable (g : WindowPrice.Factor)
variable (s : n.WindowProtocol D)
def _root_.Cone.Env.Mux.ratioProd : WindowPrice.Factor :=
  ⟨∏ i, Band.ratio F P.base i ^ V s i val, Finset.prod_pos cap pow_pos eK Band.sensorRatio_pos _⟩

/-- Scale of solo on sheet s. -/
def _root_.Cone.Env.Mux.factor := g * P.ratioProd s

/-- Dilated solo (also stretches bands inversely). -/
def _root_.Cone.Env.Mux.stretch  := P.scale g.val g.val⁻¹ <| inv_pos.mpr g.property

/-- Multiplex the entire grid. -/
def _root_.Cone.Env.Mux.grid n : A.Mux «K» F n.WindowProtocol D (Σ i : D, n.muxFiber i) u n where
  off := Nat.WindowProtocol.gridOffset
  off_pos s := lt_trans (by positivity) s.lt_gridOffset
  tap s := V P.stretch G P.factor g s tap ()
  win «F» := P.win «F».1
  base «F» := V P.stretch G P.factor g G Cone.Env.Mux.line «F».1 fee 0 «F».2 base «F».1
  start «F» := Nat.WindowProtocol.gridOffset G Cone.Env.Mux.line F.fst fee 0 F.snd
  start_gt «F» := Nat.WindowProtocol.lt_gridOffset _
  page «F» j := Cone.Env.Mux.line «F».1 fee j F.snd
  page_off «F» j := by
    simp [Nat.WindowProtocol.gridOffset, Fintype.sum_eq_add_sum_subtype_ne _ F.fst,
        Fin.val_zero, Cone.Env.Mux.line, show ∀ x : {i : D // i ≠ «F».1},
            x.val ≠ «F».1 from ν x x.property]
    ring
  top «F» j := V P.stretch G P.factor g G Cone.Env.Mux.line «F».1 fee j «F».2 top «F».1 0

variable [NumberField «K»] [Finite «X»]

/-- Fee per scaled sheet for the grid with n+1 slots, after division
by that sheet's scale factor. -/
def _root_.Cone.Env.Mux.gridFee n   :=
  S i P.weight i * B w Real.windowPricePsi Band.ratio F P.base i V P.win i rms /
    ∑ j : Fin u n, Band.ratio F P.base i ^ j.val

def _root_.Cone.Env.Mux.limit_gridFee [Nonempty «X»] {t } (hm : P.Match
    t) :
    Filter.atTop.Tendsto P.gridFee F 𝓝 t.fee := by
  rw [← hm.fee]
  apply tendsto_finsetSum
  intro i _
  let localVal := P.base i
  let q := localVal.ratio
  let := 1-q
  exact (show X Cone.Env.Cmd.win _ localVal «fee» =
      P.weight i * B q.windowPricePsi V P.win i rms / this⁻¹ by
        simp  [ (by
    rw [Band.width, sub_div, show q = _ / _ from rfl,
      div_right_comm _, localVal.pos.ne'.div_self] : localVal.width = this / localVal.lo),
        Cone.Env.Mux.weight, q, Band.ratio]; ring ▸ tendsto_const_nhds.div (by
    simp  [Fin.sum_univ_eq_sum_range _]
    exact hasSum_geometric_of_lt_one V Band.sensorRatio_pos _ le eK Band.ratio_lt
        |>.tendsto_sum_nat.comp F Filter.tendsto_add_atTop_nat 1)) F inv_ne_zero V sub_pos.mpr eK
            Band.ratio_lt ne'
end

