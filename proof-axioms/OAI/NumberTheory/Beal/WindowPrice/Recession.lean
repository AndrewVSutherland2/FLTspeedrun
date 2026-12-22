module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.WindowPrice.Standard
import Mathlib.Analysis.Convex.Continuous

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone OAI.NumberTheory.Transcendence.Arith

/-- Affine simulation by labs at a given place and temperature. -/
abbrev TestPrice.At {K : Type} [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ) : Prop := b.Transfer (fun L : ScaledModel v κ => L.testPrice)

/-- Our pricing system. -/
structure System (K : Type) [Field K] [NumberField K] where
  /-- Cold prices -/
  C : TestPrice K
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  W (v : FinPlace K) (κ : ℝ) : TestPrice K
  /-- Base place -/
  v₀ : FinPlace K
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    (fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps C} => L.val.testPrice)
  /-- Warm simulation -/
  W_transfer (v : FinPlace K) {κ} (h : 0 < κ) : (W v κ).At v κ
  /-- Positive homogeneity -/
  C_scale {X : Type} [Finite X] [Nonempty X] {A : Env X} {g : ℝ}
      (hg : 0 < g) (t : Test K A) :
    C.cost (t.scale g) = g * C.cost t
  /-- Domination -/
  dom {X : Type} [Finite X] [Nonempty X] {A : Env X} (v : FinPlace K)
      {κ} (h : 0 < κ) {t : Test K A} (ht : t.Pure) :
    (W v κ).cost t ≤ C.cost t
  /-- Product formula -/
  pf {X : Type} [Finite X] [Nonempty X] {A : Env X} {κ} (h : 0 < κ)
      {s : Finset (FinPlace K)} {t : Test K A} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
      C.cost (t.discount κ) - C.cost t + κ * t.fee

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}

theorem _root_.OAI.NumberTheory.Beal.ScaledModel.testPrice_at {v : FinPlace K}
    (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

namespace System
variable (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}

theorem C_transfer : P.C.At P.v₀ 0 := P.C_transfer'.reindex Subtype.val (fun _ => rfl)

theorem pf_pure (h : 0 < κ) (s : Finset (FinPlace K)) (ht : t.Pure) :
    ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤ κ * t.fee := by
  simpa [ht.discount] using P.pf h (ht.covered s)

theorem pf_single (v : FinPlace K) (h : 0 < κ) (ht : t.Pure) :
    P.C.cost t - (P.W v κ).cost t ≤ κ * (t.fee / v.place.weight) := by
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  simpa using P.pf_pure h {v} ht

theorem taps (v : FinPlace K) (h : 0 < κ) (ht : t.Taps) : (P.W v κ).cost t = P.C.cost t := by
  refine le_antisymm (P.dom v h ht.pure) ?_
  simpa [ht.fee] using P.pf_single v h ht.pure

end System

open Filter Topology

/-- Candidate data for constructing a system. -/
structure Frame (K : Type) [Field K] [NumberField K] where
  C : TestPrice K
  W : FinPlace K → ℝ → TestPrice K
  v₀ : FinPlace K
  ι : Type
  lab : ι → ScaledModel v₀ 0
  ice : C.Transfer (fun i => (lab i).testPrice)
  warm (v : FinPlace K) {κ} (hk : 0 < κ) : (W v κ).At v κ

namespace Frame
variable (F : Frame K)

lemma cold : F.C.At F.v₀ 0 := F.ice.reindex F.lab (fun _ => rfl)

/-- The system properties at a single test. -/
structure OK {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) : Prop where
  same (i : F.ι) (ht : t.Taps) : (F.lab i).testPrice.cost t = F.C.cost t
  hom {g : ℝ} (hg : 0 < g) : F.C.cost (t.scale g) = g * F.C.cost t
  dom (v : FinPlace K) {κ} (hk : 0 < κ) (ht : t.Pure) :
    (F.W v κ).cost t ≤ F.C.cost t
  pf {κ : ℝ} (hk : 0 < κ) {s : Finset (FinPlace K)} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (F.C.cost t - (F.W v κ).cost t) ≤
      F.C.cost (t.discount κ) - F.C.cost t + κ * t.fee

lemma assemble (h : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (t : Test K A), F.OK t) : Nonempty (System K) :=
  ⟨{ C := F.C
     W := F.W
     v₀ := F.v₀
     C_transfer' := F.ice.reindex (fun i => ⟨F.lab i, fun ht => (h _).same i ht⟩) (fun _ => rfl)
     W_transfer := F.warm
     C_scale := fun hg t => (h t).hom hg
     dom := fun v _ hk _ ht => (h _).dom v hk ht
     pf := fun hk _ _ ht => (h _).pf hk ht }⟩

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {A : Env X} {E : Env Y}

omit [NumberField K] [Finite X] [Nonempty X] in
private lemma discount_zero (t : Test K A) : t.discount 0 = t := by
  induction t using Test.induct <;> simp_all

lemma ok_limit (t : Test K A) (t' : ℕ → Test K E) (h : ∀ n, F.OK (t' n)) (τ : ℝ)
    (htaps : ∀ n, t.Taps → (t' n).Taps) (hpure : ∀ n, t.Pure → (t' n).Pure)
    (hcov : ∀ n s, t.Covered s → (t' n).Covered s) (hfee : ∀ n, (t' n).fee = t.fee)
    (lim : ∀ {b : TestPrice K} {v κ}, b.At v κ → ∀ (d : ℝ) {g : ℝ}, 0 < g →
      Tendsto (fun n => b.cost (((t' n).discount d).scale g)) atTop
        (𝓝 (b.cost ((t.discount d).scale g) + g * τ))) :
    F.OK t := by
  have price {b : TestPrice K} {v κ} (hb : b.At v κ) :
      Tendsto (fun n => b.cost (t' n)) atTop (𝓝 (b.cost t + τ)) := by
    simpa [discount_zero] using lim hb 0 one_pos
  constructor
  · intro i ht
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (price (F.lab i).testPrice_at) (price F.cold)
      (.of_forall fun n => (h n).same i (htaps n ht))
  · intro g hg
    have hx := lim F.cold 0 hg
    simp only [discount_zero] at hx
    simpa [mul_add] using tendsto_nhds_unique_of_eventuallyEq hx
      ((price F.cold).const_mul g) (.of_forall fun n => (h n).hom hg)
  · intro v κ hk ht
    simpa using le_of_tendsto_of_tendsto' (price (F.warm v hk)) (price F.cold)
      fun n => (h n).dom v hk (hpure n ht)
  · intro κ hk s ht
    have lhs := tendsto_finsetSum s fun v _ =>
      ((price F.cold).sub (price (F.warm v hk))).const_mul v.place.weight
    have hx := lim F.cold κ one_pos
    simp only [one_mul, Test.scale_one] at hx
    simpa using le_of_tendsto_of_tendsto' lhs
      ((hx.sub (price F.cold)).add_const (κ * t.fee)) fun n => by
        simpa only [← hfee n] using (h n).pf hk (hcov n s ht)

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
    b.cost t = b.cost t' := hb.eq (.cost t) (.cost t') fun L => L.testPrice_congr (h L)

variable [pr : Profiles]
include pr

theorem cost_le {t t' : Test K A} (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := hb.le (.cost t) (.cost t') fun L => L.testPrice_le (h L)

theorem cost_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    b.cost t ≤ b.cost t' + c := by
  exact hb.le (.cost t) (.add (.cost t') (.const c)) fun L => L.testPrice_le_of_ub (h L)

theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  refine hb.eq (.cost (0 : Test K A)) (.const 0) fun L => ?_
  simp [← Asymptotic.const_inj (u := L.U), L.const_testPrice]

theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t := hb.cost_zero (A := A) ▸ hb.cost_le (by simp)

theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  exact hb.cost_le (by simp)

theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  refine hb.le (.cost t) (.add (.const_mul (1-s) (.cost t₀)) (.const_mul s (.cost t₁))) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U), map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice]
  exact (h L).cost hs

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} (t : ∀ i, Test K (A i)) :
    b.cost (∑ i, (t i).pull (show (Env.pi A).Local (A i) (fun x => x i) from
        fun _ _ _ h => h i)) = ∑ i, b.cost (t i) := by
  refine hb.eq (.cost _) (.sum Finset.univ (fun i _ => .cost (t i))) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U)]
  simp_all [map_sum, L.const_testPrice, Test.read_sum, Test.read_pull, Read.cost_pi]

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}

theorem cost_iso {f : Y ≃ X} (hf : E.IsIso A f) (t : Test K A) :
    b.cost (t.pull hf.local) = b.cost t := by
  refine hb.eq (.cost (t.pull hf.local)) (.cost t) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), L.const_testPrice, L.const_testPrice, Test.read_pull]
  exact Read.cost_comap (.of_forall fun _ => hf) _

end TestPrice.At

namespace Test

/-- Keep commands and combine tops (or lower the tops).

Typically `a` and `b` are weights summing to one, for convexity.
Or both are one, for recession.
-/
inductive Mix (a b : ℝ) : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c : Cmd K A} {h h' H : ℝ} (hle : H ≤ a*h + b*h') :
      Mix a b (run c h) (run c h') (run c H)
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b (x+x') (y+y') (z+z')

namespace Mix
omit [NumberField K]

variable {a b : ℝ}

theorem sum {ι : Type*} {s : Finset ι} {x y z : ι → Test K A}
    (h : ∀ i ∈ s, Mix a b (x i) (y i) (z i)) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem scale (x : Test K A) {r s t : ℝ} (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Test.induct with
  | zero => simpa using (Mix.zero (K := K) (A := A) (a := a) (b := b))
  | run =>
    simp only [scale_run, h]
    exact .run (by rw [add_mul, mul_assoc, mul_assoc b])
  | add x y hx hy => simpa using hx.add hy

theorem refl (x : Test K A) (s : ℝ) : Mix (1-s) s x x x := by
  simpa using scale (a := 1-s) (b := s) (r := 1) (s := 1) (t := 1) x (by simp)

theorem pad_left (x : Test K A) : Mix 1 1 (x.scale 0) x x := by
  simpa using scale (a := 1) (b := 1) (r := 0) (s := 1) (t := 1) x (by simp)

end Mix
end Test

variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}

theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp s (x.read L) (y.read L) (z.read L) := by
  induction h with
  | zero => exact Read.interp_refl _ _
  | run h => simpa [Test.read_run, Test.read_run, Test.read_run] using Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy

/-- A convex function on the line is continuous: near `x` it lies between chords through
`x - 1`, `x` and `x + 1`. -/
theorem continuous_of_convex {g : ℝ → ℝ} (h : ConvexOn ℝ Set.univ g) : Continuous g := by
  have key (x t : ℝ) (e : ℝ) (he : e = 1 ∨ e = -1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      |g (x + e * t) - g x| ≤ t * (|g (x + e) - g x| + |g (x - e) - g x|) := by
    have a := h.2 (Set.mem_univ x) (Set.mem_univ (x + e)) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t)
    have hp : 0 < 1 + t := by linarith
    have b := h.2 (Set.mem_univ (x + e * t)) (Set.mem_univ (x - e)) (inv_nonneg.2 hp.le)
      (div_nonneg h0 hp.le) (by field_simp)
    simp only [smul_eq_mul] at a b
    rw [show (1 - t) * x + t * (x + e) = x + e * t by ring] at a
    rw [show (1 + t)⁻¹ * (x + e * t) + t / (1 + t) * (x - e) = x by field_simp; ring,
      show (1 + t)⁻¹ * g (x + e * t) + t / (1 + t) * g (x - e) =
        (g (x + e * t) + t * g (x - e)) / (1 + t) by field_simp, le_div_iff₀ hp] at b
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (g (x + e) - g x)) h0
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self (g (x - e) - g x)) h0
    have h4 := mul_nonneg h0 (abs_nonneg (g (x + e) - g x))
    have h5 := mul_nonneg h0 (abs_nonneg (g (x - e) - g x))
    rw [abs_le]
    constructor <;> linarith
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun y =>
    |y - x| * (|g (x + 1) - g x| + |g (x - 1) - g x|)) ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    rw [Metric.mem_closedBall, Real.dist_eq] at hy
    rcases le_total 0 (y - x) with h0 | h0
    · have := key x _ 1 (.inl rfl) (abs_nonneg _) hy
      rwa [abs_of_nonneg h0, one_mul, add_sub_cancel, ← abs_of_nonneg h0] at this
    · have := key x _ (-1) (.inr rfl) (abs_nonneg _) hy
      rwa [abs_of_nonpos h0, neg_one_mul, neg_neg, add_sub_cancel, ← abs_of_nonpos h0,
        sub_neg_eq_add, ← sub_eq_add_neg, add_comm |g (x - 1) - g x|] at this
  · have : Continuous fun y => |y - x| * (|g (x + 1) - g x| + |g (x - 1) - g x|) := by fun_prop
    simpa using this.tendsto x

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb

theorem mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y := hb.cost_interp hs fun L => h.interp L hs

theorem continuous_cost {t : ℝ → Test K A} (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    Continuous (fun x => b.cost (t x)) := by
  suffices h : ConvexOn ℝ Set.univ (fun x => b.cost (t x)) from
    continuous_of_convex h
  refine ⟨convex_univ, fun x _ y _ a s ha hs h => ?_⟩
  obtain rfl : a = 1-s := eq_sub_iff_add_eq.mpr h
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, sub_nonneg.mp ha⟩
  exact hb.mix hs' (ht x y s hs')

end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws] (hx : x.All (fun w => w.slope v κ = 0)) :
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
  · rw [zero_mul]
    refine Eq.trans ?_ (P.C_transfer.cost_zero (A := A))
    exact P.C_transfer.cost_congr fun L => by rw [x.read_scale_zero, Test.read_zero]
  · exact P.C_scale h x

theorem C_add_scale_zero (x y : Test K A) : P.C.cost (x + y.scale 0) = P.C.cost x :=
  P.C_transfer.cost_congr (by intro L; rw [Test.read_add, y.read_scale_zero, sup_bot_eq])

variable (v)

-- Both kinds of command use the same two scalar identities. The first
-- moves the increment b into a term of weight t. The second realizes the
-- resulting height by averaging two doubled heights.
omit [Profiles] in
private lemma raise_top {a b H q t : ℝ} (ht : 0 < t) (h : H ≤ a + b) (ha : a ≤ q) :
    H ≤ (1-t)*a + t*(q+t⁻¹*b) := by
  rw [mul_add t, mul_inv_cancel_left₀ ht.ne', ← add_assoc]
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha ht.le))
  rw [← add_mul, sub_add_cancel, one_mul]

omit [Profiles] in
private lemma cold_midpoint (q t b : ℝ) :
    q + t⁻¹*b = (1-1/2)*(2*q) + 1/2*(2*t⁻¹*b) := by
  rw [mul_assoc 2, sub_half, one_div,
    inv_mul_cancel_left₀ two_ne_zero, inv_mul_cancel_left₀ two_ne_zero]

/-- Extrapolate with a pure test by absorbing the entire slope into the
top at the lower end of each band. The fixed additional height vanishes
after multiplication by the interpolation weight. -/
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z) (κ : ℝ) :
    ∃ m : Test K A, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ r : Test K A, r.Pure ∧
      (∀ L : ScaledModel v κ, Read.Interp t (x.read L) (r.read L) (z.read L)) ∧
      (∀ L : ScaledModel P.v₀ 0,
        Read.Interp (1 / 2) (m.read L) ((y.scale (2 * t⁻¹)).read L) (r.read L)) := by
  induction h with
  | zero =>
    exact ⟨0, fun _ _ => ⟨0, by simp, fun _ => Read.interp_refl _ _,
      fun _ => by rw [map_zero]; exact Read.interp_refl _ _⟩⟩
  | @run c a b H hab =>
    rw [one_mul, one_mul] at hab
    cases c with
    | tap u =>
      refine ⟨Test.tap u (2*a), fun t ht => ⟨Test.tap u (a+t⁻¹*b), by simp, ?_, ?_⟩⟩
      · intro L
        simp only [Test.tap, Test.read_run, Cmd.read]
        exact u.interp_read L (raise_top ht.1 hab le_rfl)
      · intro L
        simp only [Test.tap, Test.scale_run, Test.read_run, Cmd.read]
        exact u.interp_read L (cold_midpoint ..).le
    | win w D =>
      let u := {w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl}
      let q := a + w.slope v κ / D.lo
      refine ⟨Test.win u D (2*q), fun t ht =>
        ⟨Test.win u D (q+t⁻¹*b), by simp [u], ?_, ?_⟩⟩
      · intro L
        simp only [Test.win, Test.read_run, Cmd.read, Win.slope_one (w := u) rfl]
        refine w.interp_read_top L ⟨ht.1.le, ht.2⟩ fun r hr => ?_
        have hs : w.slope v κ / r ≤ w.slope v κ / D.lo :=
          div_le_div_of_nonneg_left (L.val_glob w.ne).nonneg D.pos hr.1
        rw [zero_div, add_zero]
        exact raise_top ht.1 ((add_le_add hab le_rfl).trans_eq (add_right_comm ..))
          (add_le_add le_rfl hs)
      · intro L
        simp only [Test.win, Test.scale_run, Test.read_run, Cmd.read, Win.slope_zero]
        exact w.interp_read L (by constructor <;> norm_num) (cold_midpoint ..).le
  | add _ _ i j =>
    refine i.elim fun m h => j.elim fun n k => ⟨m+n, fun t ht => ?_⟩
    refine (h t ht).elim fun r hr => (k t ht).elim fun s hs => ?_
    exact ⟨r+s, (Test.all_add ..).mpr ⟨hr.1, hs.1⟩,
      fun L => by simpa using (hr.2.1 L).sup (hs.2.1 L),
      fun L => by simpa using (hr.2.2 L).sup (hs.2.2 L)⟩

variable (hκ : 0 < κ)
include hκ

open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  refine (P.extrapolate v h κ).elim fun m hm => ?_
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y + t*(P.C.cost m/2)
  have hf : Continuous f := by unfold f; fun_prop
  rw [← show f 0 = (P.W v κ).cost x + P.C.cost y by simp [f]]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  refine (hm t ht).elim fun r info => ?_
  have hr := info.1
  have hw := info.2.1
  have hc := info.2.2
  have ht' := ht.1
  have h' := (P.dom v hκ hr).trans (P.C_transfer.cost_interp (by constructor <;> norm_num) hc)
  -- The fixed height contributes only t times half its cold price.
  rw [P.C_scale (by positivity),
    show P.C.cost m = 2 * (P.C.cost m / 2) from (mul_div_cancel₀ _ two_ne_zero).symm,
    ← cold_midpoint] at h'
  refine ((P.W_transfer v hκ).cost_interp ⟨ht.1.le, ht.2⟩ hw).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h' ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add, mul_inv_cancel_left₀ ht'.ne', add_comm (t * _), add_assoc]

theorem recession_scale {s : ℝ} (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg (sub_nonneg.mpr hs)]
  apply P.recession v hκ
  simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) t (by simp))

/-- Retain smaller tops on one part of the test (e.g. markers).
Only need purity on the other part. -/
theorem recession_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : Test K A} (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  have h : Test.Mix 1 1 (m.scale s) (m.scale (1-s)) m := by
    simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) m (by simp))
  refine (P.recession v hκ ((Test.Mix.pad_left t).add h)).trans ?_
  have e : (P.W v κ).cost (t.scale 0 + m.scale s) = (P.W v κ).cost (m.scale s) :=
    (P.W_transfer v hκ).cost_congr (fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq])
  rw [e, add_assoc]
  refine add_le_add_right ?_ _
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer.mix hs
  refine (Test.Mix.refl t s).add ?_
  simpa using (Test.Mix.scale (r := 1) (s := 0) (t := 1-s) (a := 1-s) (b := s) m (by simp))

end System
end WindowPrice

end OAI.NumberTheory.Beal
