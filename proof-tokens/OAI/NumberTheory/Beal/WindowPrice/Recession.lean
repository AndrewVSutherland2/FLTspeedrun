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
  C : TestPrice K
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  W v κ : TestPrice K
  /-- Base place -/
  v₀ 
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps C} => L.val.testPrice
  /-- Warm simulation -/
  W_transfer v {κ} (h : 0 < κ) : (W v κ).At v κ
  /-- Positive homogeneity -/
  C_scale {X } [Finite X] [Nonempty X] {A : Env X} {g }
      (hg : 0 < g) (t : Test K A) :
    C.cost (t.scale g) = g * C.cost t
  /-- Domination -/
  dom {X } [Finite X] [Nonempty X] {A : Env X} v
      {κ} (h : 0 < κ) {t : Test K A} (ht : t.Pure) :
    (W v κ).cost t ≤ C.cost t
  /-- Product formula -/
  pf {X } [Finite X] [Nonempty X] {A : Env X} {κ} (h : 0 < κ)
      {s } {t : Test K A} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
      C.cost (t.discount κ) - C.cost t + κ * t.fee

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}
theorem _root_.OAI.NumberTheory.Beal.ScaledModel.testPrice_at {v : FinPlace K}
    (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

namespace System
variable (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}
theorem C_transfer : P.C.At P.v₀ 0 := P.C_transfer'.reindex Subtype.val fun _ => rfl
theorem pf_pure (h : 0 < κ) s (ht : t.Pure) :
    ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤ κ * t.fee := by
  simpa [ht.discount] using P.pf h <| ht.covered s

theorem pf_single v (h : 0 < κ) (ht : t.Pure) :
    P.C.cost t - (P.W v κ).cost t ≤ κ * (t.fee / v.place.weight) := by
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  simpa using P.pf_pure h {v} ht

theorem taps v (h : 0 < κ) (ht : t.Taps) : (P.W v κ).cost t = P.C.cost t := by
  apply le_antisymm <| P.dom v h ht.pure
  simpa [ht.fee] using P.pf_single v h ht.pure
end System

open Filter Topology
/-- Candidate data for constructing a system. -/
structure Frame K [Field K] [NumberField K] where
  C : TestPrice K
  W : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer fun i => (lab i).testPrice
  warm v {κ} (hk : 0 < κ) : (W v κ).At v κ

namespace Frame
variable (F : Frame K)
lemma cold : F.C.At F.v₀ 0 := F.ice.reindex F.lab fun _ => rfl

/-- The system properties at a single test. -/
structure OK {X } [Finite X] [Nonempty X] {A : Env X} (t : Test K A)  where
  same i (ht : t.Taps) : (F.lab i).testPrice.cost t = F.C.cost t
  hom {g } (hg : 0 < g) : F.C.cost (t.scale g) = g * F.C.cost t
  dom v {κ} (hk : 0 < κ) (ht : t.Pure) :
    (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s } (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee

lemma assemble (h : ∀ {X } [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), F.OK t) : Nonempty <| System K :=
  ⟨F.C,
    F.W,
    F.v₀,
    F.ice.reindex (fun i => ⟨_, (h _).same i⟩) fun _ => rfl,
    F.warm,
    fun hg t => (h t).hom hg,
    fun v _ hk _ => (h _).dom v hk,
    fun hk _ _ => (h _).pf hk⟩

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {E : Env Y}
omit [NumberField K] [Finite X] [Nonempty X] in
lemma discount_zero (t : Test K A) : t.discount 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit (t : Test K A) (t' : ℕ → Test K E) (h : ∀ n, F.OK <| t' n) τ
    (htaps : ∀ n, t.Taps → (t' n).Taps) (hpure : ∀ n, t.Pure → (t' n).Pure)
    (hcov : ∀ n s, t.Covered s → (t' n).Covered s) (hfee : ∀ n, (t' n).fee = t.fee)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ d {g }, 0 < g →
      Tendsto (fun n => b.cost <| ((t' n).discount d).scale g) atTop
        (𝓝 <| b.cost ((t.discount d).scale g) + g * τ)) :
    F.OK t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ)  := by
    simpa [discount_zero] using lim hb 0 one_pos
  constructor
  intro i ht
  simpa using tendsto_nhds_unique_of_eventuallyEq
    (price (F.lab i).testPrice_at) (price F.cold)
    <| .of_forall fun n => (h n).same i <| htaps n ht
  intro g hg
  have hx := lim F.cold 0 hg
  simp  [discount_zero] at hx
  simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq hx
    ((price F.cold).const_mul g) <| .of_forall fun n => (h n).hom hg
  intro v κ hk ht
  simpa using le_of_tendsto_of_tendsto' (price <| F.warm v hk) (price F.cold)
    fun n => (h n).dom v hk <| hpure n ht
  intro κ hk s ht
  simpa using le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun v _ =>
    ((price F.cold).sub <| price <| F.warm v hk).const_mul v.place.weight)
    (((lim F.cold κ one_pos).sub <| price F.cold).add_const _) fun n => by
      simpa  [ hfee n] using (h n).pf hk <| hcov n s ht
end Frame
end OAI.NumberTheory.Beal.WindowPrice

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter
variable {X : Type} {A : Env X}
namespace TestPrice.At
variable [Finite X] [Nonempty X] {b : TestPrice K} (hb : b.At v κ)
include hb
theorem cost_congr {t t' : Test K A} (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := hb.eq (.cost t) (.cost t') fun L => L.testPrice_congr <| h L

variable [pr : Profiles]
include pr
theorem cost_le {t t' : Test K A} (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := hb.le (.cost t) (.cost t') fun L => L.testPrice_le <| h L
theorem cost_le_of_ub {t t' : Test K A} {c }
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) <| Asymptotic.const L.U c) :
    b.cost t ≤ b.cost t' + c := hb.le (.cost t) (.add (.cost t') <| .const c) fun L =>
      L.testPrice_le_of_ub <| h L

theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  apply hb.eq (.cost _) <| .const 0
  intro L
  simp [← Asymptotic.const_inj (u := L.U), L.const_testPrice]

theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t := hb.cost_zero (A := A) ▸ hb.cost_le (by simp)
theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  apply hb.cost_le
  simp

theorem cost_interp {t₀ t₁ t : Test K A} {s } (hs : s ∈ Set.Icc 0 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) <| t.read L) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  apply hb.le (.cost t) <| .add (.const_mul _ <| .cost t₀) <| .const_mul s <| .cost t₁
  intro L
  rw [← Asymptotic.const_le , map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice]
  exact (h L).cost hs

theorem cost_pi {ι } [Fintype ι] {X : ι → Type}
    [∀ i, Finite <| X i] [∀ i, Nonempty <| X i] {A : ∀ i, Env <| X i} (t : ∀ i, Test ..) :
    b.cost (∑ i, (t i).pull (show (Env.pi A).Local .. from
        fun _ _ _ h => h i)) = ∑ i, b.cost (t i) := by
  apply hb.eq (.cost _) <| .sum Finset.univ fun i _ => .cost _
  intro L
  rw [← Asymptotic.const_inj (u := L.U)]
  simp_all [map_sum, L.const_testPrice, Test.read_sum, Test.read_pull, Read.cost_pi]

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}
theorem cost_iso {f } (hf : E.IsIso A f) t :
    b.cost (t.pull hf.local) = b.cost t := by
  apply hb.eq (.cost _) <| .cost t
  intro L
  rw [← Asymptotic.const_inj , L.const_testPrice, L.const_testPrice, Test.read_pull]
  exact Read.cost_comap (.of_forall fun _ => hf) _
end TestPrice.At

namespace Test
/-- Keep commands and combine tops (or lower the tops).

Typically `a` and `b` are weights summing to one, for convexity.
Or both are one, for recession.
-/
inductive Mix a b : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c } {h h' H } (hle : H ≤ a*h + b*h') :
      Mix a b (run c h) (run c h') <| run c H
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b (x+x') (y+y') (z+z')

namespace Mix
omit [NumberField K]
variable {a b : ℝ}
theorem sum {ι } {s } {x y z : ι → Test K A}
    (h : ∀ i ∈ s, Mix a b (x i) (y i) <| z i) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) <| ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    simpa  [Finset.sum_insert hi] using (h i <| by simp).add <| ih fun j hj => by
      apply h
      simp [hj]

theorem scale (x : Test K A) {r s t } (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) <| x.scale t := by
  induction x using Test.induct with
  | zero => simpa using Mix.zero ..
  | run =>
    simp  [scale_run, h]
    exact .run <| le_of_eq <| by ring
  | add x y hx hy => simpa using hx.add hy

theorem refl (x : Test K A) s : Mix (1-s) s x x x := by
  simpa using scale   (r := 1) (s := 1) (t := 1) x <| by ring

theorem pad_left (x : Test K A) : Mix 1 1 (x.scale 0) x x := by
  simpa using scale    (s := 1) (t := 1) x <| by ring
end Mix
end Test

variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}
theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z) (hs : s ∈ Set.Icc 0 1) :
    Read.Interp s (x.read L) (y.read L) <| z.read L := by
  induction h with
  | zero => exact Read.interp_refl _ _
  | run h => simpa  using Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb
theorem mix (hs : s ∈ Set.Icc 0 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y := hb.cost_interp hs fun L => h.interp L hs
theorem continuous_cost {t : ℝ → Test K A} (ht : ∀ x y s, s ∈ Set.Icc 0 1 →
      Test.Mix (1-s) s (t x) (t y) (t <| (1-s)*x + s*y)) :
    Continuous fun x => b.cost <| t x := by
  suffices h : ConvexOn .. from
    continuousOn_univ.mp <| h.continuousOn isOpen_univ
  use convex_univ
  intro x _ y _ a s ha hs h
  have hs' : s ∈ Set.Icc _ 1 := ⟨hs, by linarith⟩
  obtain rfl : a = 1-s
  linarith
  exact hb.mix hs' <| ht x y s hs'
end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws] (hx : x.All fun w => w.slope v κ = 0) :
    (x.scale 0).read L = ⊥ := by
  induction x using Test.induct2 <;> simp_all

theorem Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) : (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ h => Win.slope_one (hx _ _ _ h).1
theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    (x.scale 0).read L = ⊥ := Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _

namespace System
variable [Profiles] (P : System K)
theorem C_scale_nonneg (ha : 0 ≤ a) (x : Test K A) : P.C.cost (x.scale a) = a * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  simp
  apply Eq.trans _ <| P.C_transfer.cost_zero (A := A)
  apply P.C_transfer.cost_congr
  intro 
  rw [x.read_scale_zero, Test.read_zero]
  exact P.C_scale h x

theorem C_add_scale_zero (x y : Test K A) : P.C.cost (x + y.scale 0) = P.C.cost x :=
  by
  apply P.C_transfer.cost_congr
  intro ; rw [Test.read_add, y.read_scale_zero, sup_bot_eq]

variable (v)
/-- Extrapolate with a pure test by absorbing the entire slope into the
top at the lower end of each band. The fixed additional height vanishes
after multiplication by the interpolation weight. -/
theorem extrapolate {x y z } (h : Test.Mix 1 1 x y z) κ :
    ∃ m : Test .., ∀ t ∈ Set.Ioc 0 1, ∃ r : Test K A, r.Pure ∧
      (∀ L : ScaledModel v κ, Read.Interp t (x.read L) (r.read L) <| z.read L) ∧
      ∀ L : ScaledModel P.v₀ 0,
        Read.Interp (1 / 2) (m.read L) ((y.scale <| 2 * t⁻¹).read L) <| r.read L := by
  induction h with
  | zero =>
    use 0, fun _ _ => ⟨0, by simp, fun _ => Read.interp_refl _ _,
      fun _ => Read.interp_refl _ _⟩
  | @run c a b H hab =>
    cases c with
    | tap u =>
      use Test.tap u <| 2*a, fun t ht => ⟨Test.tap u <| a+t⁻¹*b, by simp, ?_, ?_⟩
      intro 
      simp
      apply u.interp_read
      rw [mul_add, mul_inv_cancel_left₀ ht.1.ne']
      linarith
      intro L
      simp
      apply u.interp_read L
      linarith
    | win w D =>
      let u := {w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl}
      let q := a + w.slope v κ / D.lo
      use Test.win u D <| 2*q, fun t ht =>
        ⟨Test.win u D <| q+t⁻¹*b, by simp [u], ?_, ?_⟩
      intro L
      simp  [Test.win, Test.read_run, Cmd.read, Win.slope_one (w := u) rfl]
      apply w.interp_read_top L ⟨ht.1.le, ht.2⟩
      intro r hr
      rw [zero_div, add_zero, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
      linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (L.val_glob w.ne).nonneg D.pos
        hr.1 : w.slope .. / r ≤ w.slope .. / D.lo) ht.1.le]
      intro L
      simp
      apply w.interp_read L
      norm_num
      linarith
  | add _ _ i j =>
    obtain ⟨m, h⟩ := i
    obtain ⟨n, k⟩ := j
    use m+n
    intro t ht
    obtain ⟨r, hr, fr, gr⟩ := h t ht
    obtain ⟨s, hs, fs, gs⟩ := k t ht
    use r+s, (Test.all_add ..).mpr ⟨hr, hs⟩
    constructor
    intro L
    simpa using (fr L).sup <| fs L
    intro L
    simpa using (gr L).sup <| gs L

variable (hκ : 0 < κ)
include hκ
open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  obtain ⟨m, hm⟩ := P.extrapolate v h κ
  let f t := (1-t)*(P.W v κ).cost x + P.C.cost y + t* P.C.cost m/2
  rw [← show f 0 = (P.W ..).cost x + P.C.cost y by simp [f]]
  apply ge_of_tendsto <| (by fun_prop : Continuous f).continuousAt.tendsto.mono_left <|
    nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [Ioc_mem_nhdsGT <| zero_lt_one] with t ht
  obtain ⟨r, hr, hw, hc⟩ := hm t ht
  have ht' := ht.1
  have h' := (P.dom v hκ hr).trans <| P.C_transfer.cost_interp (by norm_num) hc
  rw [P.C_scale <| by positivity] at h'
  apply ((P.W_transfer v hκ).cost_interp ⟨ht.1.le, ht.2⟩ hw).trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left h' ht.1.le) _).trans_eq
  grind

theorem recession_scale {s } (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg <| sub_nonneg.mpr hs]
  apply P.recession v hκ
  simpa using Test.Mix.scale   (t := 1)   t <| by ring

/-- Retain smaller tops on one part of the test (e.g. markers).
Only need purity on the other part. -/
theorem recession_add {s } (hs : s ∈ Set.Icc 0 1) {t } (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  apply (P.recession v hκ <| (Test.Mix.pad_left t).add <| by
    simpa using Test.Mix.scale  (s := 1-s) (t := 1)   m <| by ring).trans
  rw [((P.W_transfer v hκ).cost_congr fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq] : (P.W ..).cost _ = (P.W ..).cost (m.scale
        s)), add_assoc]
  apply add_le_add_right
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer.mix hs
  apply (Test.Mix.refl ..).add
  simpa using Test.Mix.scale (r := 1)     m <| by ring
end System
end WindowPrice
end OAI.NumberTheory.Beal
