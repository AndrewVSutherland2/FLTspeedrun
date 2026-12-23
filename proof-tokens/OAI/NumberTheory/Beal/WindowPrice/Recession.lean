-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Standard
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith
/-- Affine simulation by labs at a given place and temperature. -/
abbrev TestPrice.At {K } [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ)  := b.Transfer fun L : ScaledModel v κ => L.testPrice

/-- Our pricing system. -/
structure System K [Field K] [NumberField K] where
  /-- Cold prices -/
  «C» : TestPrice K
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  «W» v κ : TestPrice K
  /-- Base place -/
  v₀
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps «C»} => L.val.testPrice
  /-- Warm simulation -/
  W_transfer v {κ} (h : OVal κ) : «W» v κ |>.At v κ
  /-- Positive homogeneity -/
  C_scale {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} {g }
      (hg : OVal g) (t : Test K A) :
    C.cost F t.scale g = g * C.cost t
  /-- Domination -/
  dom {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} v
      {κ} (h : OVal κ) {t : Test K A} : t.Pure → X «W» v κ cost t ≤ C.cost t
  /-- Product formula -/
  pf {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} {κ} (h : OVal κ)
      {s } {t : Test K A} : t.Covered s → ∑ v ∈ s, v.place.weight * (C.cost t - X «W» v κ cost t) ≤
      C.cost F t.discount κ - C.cost t + κ * t.fee

variable {K} [Field K] [NumberField K] {κ}
theorem _root_.OAI.NumberTheory.Beal.ScaledModel.testPrice_at {v : FinPlace K}
    (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

namespace System
variable («P» : System K) {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»} {t : Test K A}
theorem C_transfer : P.C.At P.v₀ 0 := P.C_transfer'.reindex Subtype.val k rfl
theorem pf_pure (h : OVal κ) s : t.Pure → ∑ v ∈ s, v.place.weight * (P.C.cost t -
    X P.W v κ cost t) ≤ κ * t.fee :=
  by
  intro ht
  simpa [ht.discount] using P.pf h <| ht.covered s

theorem pf_single v : OVal κ → t.Pure → P.C.cost t - X P.W v κ cost t ≤ κ *
    cap t.fee v.place.weight :=
  by
  intro h ht
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  simpa using P.pf_pure h {v} ht

theorem taps v : OVal κ → t.Taps → X P.W v κ cost t = P.C.cost t := by
  intro h ht
  apply le_antisymm <| P.dom v h ht.pure
  simpa [ht.fee] using P.pf_single v h ht.pure
end System

open Filter Topology
/-- Candidate data for constructing a system. -/
structure Frame K [Field K] [NumberField K] where
  «C» : TestPrice K
  «W» : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer (lab · |>.testPrice)
  warm v {κ} (hk : OVal κ) : «W» v κ |>.At v κ

namespace Frame
variable («F» : Frame K)
def cold := F.ice.reindex F.lab k rfl

/-- The system properties at a single test. -/
structure OK {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»} (t : Test K A)  where
  same i : t.Taps → (F.lab i).testPrice.cost t = F.C.cost t
  hom {g } : OVal g → F.C.cost F t.scale g = g * F.C.cost t
  dom v {κ} : OVal κ → t.Pure → X F.W v κ cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : OVal κ) {s } : t.Covered s → ∑ v ∈ s, v.place.weight * (F.C.cost t -
      X F.W v κ cost t) ≤
      F.C.cost F t.discount κ - F.C.cost t + κ * t.fee

lemma assemble (h : ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
    (t : Test K A), F.OK t) : Nonempty <| System K :=
  ⟨F.C,
    F.W,
    F.v₀,
    F.ice.reindex (ν i mk _ h _ |>.same i) k rfl,
    F.warm,
    μ hg t h t |>.hom hg,
    fun v _ hk _ => h _ |>.dom v hk,
    names hk _ _ h _ |>.pf hk⟩

variable {«X» Y} [Finite «X»] [Nonempty «X»] [Finite Y] [Nonempty Y] {A : Env «X»} {«E» : Env Y}
variable (t : Test K A)
omit [NumberField K] [Finite «X»] [Nonempty «X»] in
lemma discount_zero : t.discount 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit (t' : ℕ → Test K «E») (h : Q n F.OK <| t' n) τ
    (htaps : Q n t.Taps → V t' n Taps) (hpure : Q n t.Pure → V t' n Pure)
    (hcov : R n s t.Covered s → V t' n Covered s) (hfee : Q n V t' n «fee» = t.fee)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ d {g }, OVal g →
      Tendsto (ν n b.cost <| t' n |>.discount d |>.scale g) atTop
        F 𝓝 B F b.cost (t.discount d |>.scale g) M g τ) :
    F.OK t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ)  := by
    simpa [discount_zero] using lim hb 0 one_pos
  constructor
  intro i ht
  simpa using tendsto_nhds_unique_of_eventuallyEq
    F price V F.lab i testPrice_at F price F.cold
    <| .of_forall ν n h n |>.same i <| htaps n ht
  intro g hg
  have hx := lim F.cold 0 hg
  simp  [discount_zero] at hx
  simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq hx
    (price F.cold |>.const_mul g) <| .of_forall ν n h n |>.hom hg
  intro v κ hk ht
  simpa using le_of_tendsto_of_tendsto' F price G F.warm v hk F price F.cold
    ν n h n |>.dom v hk <| hpure n ht
  intro κ hk s ht
  simpa using le_of_tendsto_of_tendsto'
      (tendsto_finsetSum s μ v _ V V price F.cold sub F price G F.warm v hk const_mul
      v.place.weight)
    F (lim F.cold κ one_pos |>.sub <| price F.cold).add_const _ ν n by
      simpa  [ hfee n] using h n |>.pf hk <| hcov n s ht
end Frame
end OAI.NumberTheory.Beal.WindowPrice

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter
variable {«X» : Type} {A : Env «X»}
namespace TestPrice.At
variable [Finite «X»] [Nonempty «X»] {b : TestPrice K} (hb : b.At v κ)
include hb
theorem cost_congr {t t' : Test K A} (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := hb.eq F .cost t F .cost t' ν L L.testPrice_congr <| h L

variable [pr : Profiles]
include pr
section
variable {t t' : Test K A}
theorem cost_le (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := hb.le F .cost t F .cost t' ν L L.testPrice_le <| h L
theorem cost_le_of_ub {c }
    (h : ∀ L : ScaledModel v κ, t.read L |>.UB F t'.read L <| Asymptotic.const L.U c) :
    b.cost t ≤ b.cost t' + c:= hb.le F .cost t G .add F .cost t' F .const c ν L
        L.testPrice_le_of_ub <| h L

theorem cost_zero : b.cost T 0 G Test K A = 0 := by
  apply hb.eq F .cost _ <| .const 0
  intro L
  simp [← Asymptotic.const_inj («u» := L.U), L.const_testPrice]

theorem cost_nonneg (t : Test K A) : Z b.cost t := hb.cost_zero (A := A) ▸ hb.cost_le (by simp)
theorem cost_mono : t ≤ t' → b.cost t ≤ b.cost t' := by
  intro h
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  apply hb.cost_le
  simp
end

theorem cost_interp {t₀ t₁ t : Test K A} {s } : s ∈ Set.Icc 0 1 → (∀ L :
    ScaledModel v κ, Read.Interp s F t₀.read L F t₁.read L <| t.read L) → b.cost t ≤
    C 1 s*b.cost t₀ + s*b.cost t₁ :=
  by
  intro hs h
  apply hb.le F .cost t <| .add G .const_mul _ F .cost t₀ <| .const_mul s <| .cost t₁
  intro L
  rw [← Asymptotic.const_le , map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice]
  exact h L |>.cost hs

theorem cost_pi {ι } [Fintype ι] {«X» : ι → Type}
    [Q i Finite <| «X» i] [Q i Nonempty <| «X» i] {A : Q i Env <| «X» i} (t : Q i Test ..) :
    b.cost (S i (t i).pull (show Env.pi A |>.«Local» .. from
        fun _ _ _ h => h i)) = S i b.cost F t i := by
  apply hb.eq F .cost _ <| .sum Finset.univ μ i _ .cost _
  intro L
  rw [← Asymptotic.const_inj («u» := L.U)]
  simp_all [map_sum, L.const_testPrice, Test.read_sum, Test.read_pull, Read.cost_pi]

variable {Y} [Finite Y] [Nonempty Y] {«E» : Env Y}
theorem cost_iso {f } (hf : E.IsIso A f) t :
    b.cost F t.pull hf.local = b.cost t := by
  apply hb.eq F .cost _ <| .cost t
  intro L
  rw [← Asymptotic.const_inj , L.const_testPrice, L.const_testPrice, Test.read_pull]
  exact Read.cost_comap (.of_forall k hf) _
end TestPrice.At

namespace Test
/-- Keep commands and combine tops (or lower the tops).

Typically `a` and `b` are weights summing to one, for convexity.
Or both are one, for recession.
-/
inductive Mix a b : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c h h' H } (hle : H ≤ a*h + b*h') :
      Mix a b G run c h G run c h' <| run c H
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b B x x' B y y' B z z'

namespace Mix
omit [NumberField K]
variable {a b}
theorem sum {ι s } {x y z : ι → Test K A}
    (h : Local i s Mix a b F x i F y i <| z i) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) <| ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    simpa  [Finset.sum_insert hi] using (h i <| by simp).add <| ih μ j hj by
      apply h
      simp [hj]

variable (x : Test K A)
theorem scale {r s t } (h : t = a*r + b*s) :
    Mix a b F x.scale r F x.scale s <| x.scale t := by
  induction x using Test.induct with
  | zero => simpa using Mix.zero ..
  | run =>
    simp  [scale_run, h]
    exact .run <| le_of_eq <| by ring
  | add x y hx hy => simpa using hx.add hy

theorem refl s : Mix C 1 s s x x x := by
  simpa using scale   (r := 1) (s := 1) (t := 1) x <| by ring

theorem pad_left : Mix 1 1 F x.scale 0 x x := by
  simpa using scale    (s := 1) (t := 1) x <| by ring
end Mix
end Test

variable [Finite «X»] [Nonempty «X»] {x y z : Test K A} {a s : ℝ}

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb
def mix (hs : s ∈ Set.Icc 0 1) (h : Test.Mix C 1 s s x y z) :=
  hb.cost_interp hs ν L (by
    induction h with
    | zero => exact Read.interp_refl _ _
    | run h => simpa  using Cmd.interp_read L _ hs h
    | add _ _ hx hy => simpa using hx.sup hy : Read.Interp s F x.read L F y.read L <| z.read L)
theorem continuous_cost {t : ℝ → Test K A} (ht : ∀ x y s, s ∈ Set.Icc 0 1 →
      Test.Mix C 1 s s F t x F t y F t B M C 1 s x M s y) :
    Continuous (b.cost <| t ·) := by
  suffices h : ConvexOn .. from
    continuousOn_univ.mp <| h.continuousOn isOpen_univ
  use convex_univ
  intro x _ y _ a s ha hs h
  have hs' : s ∈ Set.Icc _ 1 := mk hs by linarith
  obtain rfl : a = 1-s
  linarith
  exact hb.mix hs' <| ht x y s hs'
end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws] : (x.All ν «w» w.slope v κ = 0) →
    Test.read L F x.scale 0 = ⊥ :=
  by
  induction x using Test.induct2 <;> simp_all

theorem Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) : Test.read L F x.scale 0 = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ h => Win.slope_one (hx _ _ _ h).1
theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    Test.read L F x.scale 0 = ⊥ := Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _

namespace System
variable [Profiles] («P» : System K)
theorem C_scale_nonneg (ha : Z a) (x : Test K A) : P.C.cost F x.scale a = a * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  simp
  apply Eq.trans _ <| P.C_transfer.cost_zero (A := A)
  apply P.C_transfer.cost_congr
  intro
  rw [x.read_scale_zero, Test.read_zero]
  exact P.C_scale h x

variable (v)

  (hκ : OVal κ)
include hκ
open scoped Topology in
theorem recession {x y z : Test K A} : Test.Mix 1 1 x y z → X P.W v κ cost z ≤ X P.W v κ cost x
    + P.C.cost y :=
  by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : Test .., Local t G Set.Ioc 0 1 ∃ r : Test K A, r.Pure ∧
    (∀ L : ScaledModel v κ, Read.Interp t F x.read L F r.read L <| z.read L) ∧
    ∀ L : ScaledModel P.v₀ 0,
      Read.Interp cap 1 2 F m.read L F (y.scale <| 2 * t⁻¹).read L <| r.read L
  induction h with
  | zero =>
    use 0, μ _ _ ⟨0, by simp, k Read.interp_refl _ _,
      k Read.interp_refl _ _⟩
  | @run c a b H hab =>
    cases c with
    | tap «u» =>
      use Test.tap «u» <| 2*a, μ t ht ⟨Test.tap «u» <| a+t⁻¹*b, by simp, J, J⟩
      intro
      simp
      apply u.interp_read
      rw [mul_add, mul_inv_cancel_left₀ ht.1.ne']
      linarith
      intro L
      simp
      apply u.interp_read L
      linarith
    | win «w» D =>
      let «u» := {«w» with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl}
      let q := a + w.slope v κ / D.lo
      use Test.win «u» D <| 2*q, μ t ht ⟨Test.win «u» D <| q+t⁻¹*b, by simp [«u»], J, J⟩
      intro L
      simp  [Test.win, Test.read_run, Cmd.read, Win.slope_one («w» := «u») rfl]
      apply w.interp_read_top L mk ht.1.le ht.2
      intro r hr
      rw [zero_div, add_zero, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
      linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left V L.val_glob w.ne nonneg D.pos
        hr.1 : w.slope .. / r ≤ w.slope .. / D.lo) ht.1.le]
      intro L
      simp
      apply w.interp_read L
      norm_num
      linarith
  | add _ _ i j =>
    obtain ⟨m, h⟩ := i
    obtain ⟨n, «k»⟩ := j
    use m+n
    intro t ht
    obtain ⟨r, hr, fr, gr⟩ := h t ht
    obtain ⟨s, hs, fs, gs⟩ := «k» t ht
    use r+s, Test.all_add .. |>.mpr mk hr hs
    constructor
    intro L
    simpa using fr L |>.sup <| fs L
    intro L
    simpa using gr L |>.sup <| gs L
  let f t := C 1 t* X P.W v κ cost x + P.C.cost y + t* P.C.cost m/2
  rw [← show f 0 = (P.W ..).cost x + P.C.cost y by simp [f]]
  apply ge_of_tendsto <| (by fun_prop : Continuous f).continuousAt.tendsto.mono_left <|
    nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [Ioc_mem_nhdsGT <| zero_lt_one] with t ht
  obtain ⟨r, hr, hw, hc⟩ := hm t ht
  have ht' := ht.1
  have h' := P.dom v hκ hr |>.trans <| P.C_transfer.cost_interp (by norm_num) hc
  rw [P.C_scale <| by positivity] at h'
  apply P.W_transfer v hκ |>.cost_interp ⟨ht.1.le, ht.2⟩ hw |>.trans
  apply add_le_add_right G mul_le_mul_of_nonneg_left h' ht.1.le _ |>.trans_eq
  grind

theorem recession_scale {s } (hs : s ≤ 1) (t : Test K A) :
    X P.W v κ cost t ≤ X P.W v κ cost F t.scale s + C 1 s*P.C.cost t := by
  rw [← P.C_scale_nonneg <| sub_nonneg.mpr hs]
  apply P.recession v hκ
  simpa using Test.Mix.scale   (t := 1)   t <| by ring

/-- Retain smaller tops on one part of the test (e.g. markers).
Only need purity on the other part. -/
theorem recession_add {s } (hs : s ∈ Set.Icc 0 1) {t } (ht : t.Pure)
    (m : Test K A) :
    X P.W v κ cost B t m ≤
      X P.W v κ cost F m.scale s + C 1 s*P.C.cost B t m + s*P.C.cost t := by
  apply (P.recession v hκ <| Test.Mix.pad_left t |>.add <| by
    simpa using Test.Mix.scale  (s := 1-s) (t := 1)   m <| by ring).trans
  rw [(P.W_transfer v hκ |>.cost_congr ν L by
      rw [Test.read_add,ht.read_scale_zero,bot_sup_eq]: (P.W ..).cost _ =
          (P.W ..).cost F m.scale s),add_assoc]
  apply add_le_add_right
  rw [← (by
    apply P.C_transfer.cost_congr
    intro ; rw [Test.read_add, m.read_scale_zero, sup_bot_eq] : P.C.cost B t F m.scale 0
        = P.C.cost t)]
  apply P.C_transfer.mix hs
  apply Test.Mix.refl .. |>.add
  simpa using Test.Mix.scale (r := 1)     m <| by ring
