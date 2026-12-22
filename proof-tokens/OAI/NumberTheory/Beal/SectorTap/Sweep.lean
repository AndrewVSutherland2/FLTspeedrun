-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SectorTap
import OAI.NumberTheory.Beal.Residue.Norm
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Cone Filter NumberField Real
/-- A residual length certificate. -/
structure Residual {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    (B : Matrix A A <| 𝓞 K) (h w : A → ℝ) (len : (K →+* ℂ) → A → ℝ) where
  /-- Specifies the earlier rows. -/
  rank : A → ℕ
  /-- Lower-triangular operations furnishing small residuals. -/
  lo : (K →+* ℂ) → Matrix A A ℂ
  diag : ∀ σ a, lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : ∀ σ a, 0 ≤ len σ a
  norm_sq : ∀ σ a,
    ∑ b, ‖(lo σ * B.map fun x => σ x) a b‖ ^ 2 * exp (2 * w b) ≤ exp (2 * len σ a)

/-- Sweep entropy bound with slack parameter `d` (sufficiently large depending
only on the number field). `w` are input log-widths, `len` are residual
log-length bounds for extracting rows at each embedding after seeing earlier
rows.

The cost bound has the main term predicted by residual lengths,
plus `d^2` per row per unit of raising and an exponentially small fee. -/
def SweepEntropy K [Field K] [NumberField K] (d : ℝ)  :=
  ∀ {ι } {u : Ultrafilter ι} [Fact ¬ CountableInterFilter u.toFilter] L
    {A } [Fintype A] {B } {h w } {len },
    Residual B h w len →
    ∀ {c } {t H R }, c.I.hi - c.I.lo ≤ 2 → 0 ≤ t → t ≤ H →
    (∀ a, h a ∈ Set.Icc t H) → d ≤ R → (∀ a, w a ∈ Set.Icc 0 R) →
    ∀ {X } [Finite X] [Nonempty X] {E } (f : A → X → 𝓞 K),
    (∀ a, E.Typed c.I <| f a) → (∀ (σ : K →+* ℂ) a x, ‖σ <| f a x‖ ≤ exp (w a + d)) →
    (Finset.univ.sup fun a => Read.tapMod c (h a) 0 fun x => ∑ b, B a b * f b x :
      Read L fun _ => E).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 <| f a)
      (Asymptotic.const u <| c.J.mass * ∑ a, (h a - t) * (∑ σ, len σ a + d^2)
        + Fintype.card A * (d * H * R * exp (-d/4)))

open scoped BigOperators Matrix
section
/-
Compare Mathlib.NumberTheory.NumberField.House.
The simp only proof fragment.

Copyright (c) 2024 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
open Module
variable (K : Type) [Field K] [NumberField K]
/-- For large enough `d`, switching between sup norm on embeddings and
sup norm on integral coordinates costs at most `exp d`. -/
theorem sweep_basis : ∀ᶠ d in atTop, ∃ b : Basis (K →+* ℂ) ℤ _,
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ x r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  obtain ⟨c,hc⟩ : ∃ c, ∀ x i, |(b.equivFun x i : ℝ)| ≤ c * house (x : K)
  have h := house.basis_repr_norm_le_const_mul_house K
  simp at h
  exact .intro _ h
  filter_upwards [tendsto_exp_atTop.eventually <| eventually_ge_atTop c,
    tendsto_exp_atTop.eventually <| eventually_ge_atTop _] with d hd hd'
  refine ⟨b,fun x r h i => ?_, fun x r h σ => ?_⟩
  rw [add_comm, exp_add]
  exact (hc ..).trans <| mul_le_mul hd ((pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr h)
    (house_nonneg _) (exp_pos _).le
  rw [add_comm, exp_add]
  exact (ModO.norm_le b x σ (exp_pos _).le h).trans
    <| mul_le_mul_of_nonneg_right hd' (exp_pos _).le
end

section
/-- Pair the two integers k and −(k+1) at each distance from the central cut. -/
def bin : ℤ → ℕ := Int.rec id id
def charge (s : ℝ) (n : ℤ)  := s + log 2 + (bin n + 1) * exp (-s)
theorem charge_kraft s t : ∑ n ∈ t, exp (-charge s n) ≤ 1 := by
  let E := exp <| -s
  let q := exp <| -E
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr <| neg_neg_of_pos <| exp_pos _
  have hs := (hasSum_geometric_of_lt_one hq hq').mul_right <| q * E / 2
  apply (sum_le_hasSum t (by intros; positivity) <| by
    convert hs.int_rec hs using 1
    funext n
    rw [show -charge .. = bin n * -E + (-E + -s - log 2) by unfold charge ; ring,
      exp_add, exp_nat_mul, exp_sub, exp_log two_pos, exp_add]
    cases n <;> rfl).trans
  rw [← mul_add, add_halves, inv_mul_le_iff₀ <| sub_pos.mpr hq', mul_one,
    le_sub_iff_add_le, ← mul_add_one]
  apply (mul_le_mul_of_nonneg_left (add_one_le_exp E) hq).trans_eq
  simp [q, ← exp_add]

theorem charge_le {s } (hs : 0 ≤ s) (z : ℂ) :
    charge s ⌊z.re + z.im⌋ ≤ s + 5 + ‖z‖^2 * (2 * exp (-s)^2) := by
  have hb n : bin n ≤ |(n : ℝ)|
  cases n <;> simp [bin, Int.negSucc_eq]
  grind 
  have he  := exp_le_one_iff.mpr <| neg_nonpos.mpr hs
  unfold charge
  grw [hb, (by
    have hr := abs_le.mp <| Complex.abs_re_le_norm z
    have hi := abs_le.mp <| Complex.abs_im_le_norm z
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one <| z.re + z.im],
      by linarith [Int.floor_le <| z.re + z.im]⟩ : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1), (by
        linarith [log_le_sub_one_of_pos two_pos] : log 2 ≤ 1)]
  nlinarith [sq_nonneg <| ‖z‖ * exp (-s) - 1]

theorem tap_floor_bound {ι } {u } L
    {X } [Fintype X] [Nonempty X] {E } {J }
    {a b s } (hab : a ≤ b) (hs : 0 ≤ s) (z : X → ℂ)
    (ht : E.Typed J z) (hm : 𝔼 x, ‖z x‖^2 ≤ exp s ^ 2) :
    let f : ι → X → ℤ := fun _ x => ⌊(z x).re + (z x).im⌋
    (Read.tap (up b) f : Read L fun _ => E).Bound (Read.tap (up a) f)
      <| Asymptotic.const u <| J.mass * (b - a) * (s + 7) := by
  apply (Read.tap_bound _ _ (.of_forall fun _ => ht.post fun v => ⌊v.re + v.im⌋)
    _ <| .of_forall fun _ t _ => charge_kraft s t).weaken
  simp only [temp_up, max_eq_left <| sub_nonneg.mpr hab, Sector.width_const, tsum_fintype,
    Nat.card_eq_fintype_card, Asymptotic.mk_const, Asymptotic.const_le]
  apply mul_le_mul_of_nonneg_left _ <| mul_nonneg J.mass_pos.le <| sub_nonneg.mpr hab
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  apply (Finset.expect_le_expect fun x _ => charge_le hs _).trans
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero]
  linarith
end

namespace Residual
variable {X A : Type}
section Moment
variable [Fintype X]
open scoped RealInnerProductSpace in
/-- Flipping one summand cancels each off-diagonal expectation in the square. -/
theorem flip_sum (f : X → A → ℂ) (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      ∀ x b, b ≠ a → f (e x) b = f x b) s :
    𝔼 x, ‖∑ a ∈ s, f x a‖^2 = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_eq_single_of_mem a ha fun b _ hba => ?_
  obtain ⟨e, he, h⟩ := hf a
  let g x := ⟪f x a, f x b⟫
  have hz : 𝔼 x, g x = -𝔼 x, g x
  rw [← Finset.expect_neg_distrib]
  apply Fintype.expect_equiv e
  intro x
  simp only [g, he, h x b hba, inner_neg_left, neg_neg]
  linarith
end Moment

variable {K : Type} [Field K] [NumberField K] [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)
/-- Residual value. -/
def value (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K)  := ∑ b, r.lo σ a b * σ ((B *ᵥ y) b)
theorem value_eq_sum a σ y :
    r.value a σ y = ∑ b, (r.lo σ * B.map fun x => σ x) a b * σ (y b) := by
  simp [value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

/-- Integer sent at each embedding. -/
def code (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K)  := ⌊(r.value a σ y).re + (r.value a σ y).im⌋
theorem lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) : x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hn := abs_lt.mp <| hx <| (starRingEnd ℂ).comp σ
  simp at hn
  apply (hσ.trans <| Complex.norm_le_abs_re_add_abs_im _).not_gt
  grind

theorem inject {y z } {d }
    (hc : ∀ a, d ≤ h a → ∀ σ, r.code a σ y = r.code a σ z) a (ha : d ≤ h a) :
    (B *ᵥ y) a = (B *ᵥ z) a := by
  induction a using (measure r.rank).wf.induction with
  | h a ih =>
    refine sub_eq_zero.mp <| lattice fun σ => ?_
    rw [← (by
      rw [value, value, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem a <| Finset.mem_univ
        a]
      simp [r.diag]
      intro b _ hba
      by_cases hn : r.lo σ a b = 0
      simp [hn]
      obtain ⟨hlt,hle⟩ := (r.tri σ a b hn).resolve_left <| Ne.symm hba
      rw [ih b hlt <| ha.trans hle, sub_self] : r.value a σ y - r.value a σ z = σ _),
        Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor <| hc a ha σ

/-- Literal taps on codes recover literal taps on rows, at the same depths. -/
theorem recover {ι } {u : Ultrafilter ι} {L : Series u}
    {W : World L} {y : W.Val _}
    (hc : ∀ a σ, W.At (up <| h a) fun i v => r.code a σ <| y i v) a :
    W.At (up <| h a) fun i v => (B *ᵥ y i v) a := (World.at_pi.mpr fun b => World.at_pi.mpr fun σ =>
      by
    apply (hc ..).cool
    simpa using b.property : W.At _ fun i v (b : {b // h a ≤ h b}) σ => r.code b.val σ _).of_factors
      <| .of_forall fun _ _ _ he =>
    r.inject (fun b hb => congrFun <| congrFun he ⟨b,hb⟩) a le_rfl

variable [Nonempty X]
theorem moment [Fintype X] (y : X → A → 𝓞 K) q
    (hy : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      ∀ x b, b ≠ a → y (e x) b = y x b)
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ <| y x a‖ ≤ exp (w a + q)) a σ :
    𝔼 x, ‖r.value a σ <| y x‖^2 ≤ exp (len σ a + q)^2 := by
  simp_rw [value_eq_sum]
  rw [flip_sum, ← exp_nat_mul, Nat.cast_ofNat, mul_add, exp_add]
  grw [← r.norm_sq ..]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  rw [mul_assoc, ← exp_add, ← mul_add, two_mul, exp_add, ← pow_two]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn ..) 2) <| sq_nonneg _
  intro b
  obtain ⟨e,h₁,h₂⟩ := hy b
  use e
  constructor
  simp [h₁]
  intro x c h
  rw [h₂ x c h]

variable {ι : Type} {u : Ultrafilter ι} [Finite X]
include r
/-- Sweep cost bound for literal taps on sign-symmetric input. -/
theorem literal_bound L {E } {J }
    {t q } (ht : ∀ a, t ≤ h a) (hq : 0 ≤ q) {y : X → A → 𝓞 K} (hy : E.Typed J y)
    (hflip : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      ∀ x b, b ≠ a → y (e x) b = y x b)
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ <| y x a‖ ≤ exp (w a + q)) :
    (Finset.univ.sup fun a => Read.tap (up <| h a) fun _ x => (B *ᵥ y x) a :
      Read L fun _ => E).Bound (Read.tap (up t) fun _ => y)
      <| Asymptotic.const u <| J.mass * ∑ a, (h a - t) *
        (∑ σ, len σ a + Module.finrank ℚ K * (q + 7)) := by
  let := Fintype.ofFinite X
  let p a σ := J.mass * (h a - t) * (len σ a + q + 7)
  let R d a σ : Read L fun _ => E :=
    Read.tap (up d) fun _ x => r.code a σ <| y x
  have hb :
      (Finset.univ.sup fun a => Finset.univ.sup <| R _ a).Bound
        (Finset.univ.sup fun a => Finset.univ.sup <| R t a)
        _ :=
    Read.bound_finset_sup fun a _ => Read.bound_finset_sup fun σ _ =>
      tap_floor_bound L (ht a) (add_nonneg (r.nonneg ..) hq) _
        (hy.post <| r.value a σ) <| r.moment y q hflip hn ..
  rw [← (by
    simp only [p, ← Finset.mul_sum, mul_assoc, add_assoc, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card,  mul_add] : ∑ a, ∑ σ, p a σ
        =
      J.mass * ∑ a, (h a - t) * (∑ σ, len .. + Module.finrank .. * (q + 7)))]
  simp only [← map_sum] at hb
  refine hb.mono (Read.le_iff.mpr fun W x => ?_) ?_
  simp only [R, World.sees_finset_sup, Finset.mem_univ, forall_true_left, World.sees_tap]
  exact fun ⟨hx,hc⟩ => ⟨hx,fun a => ⟨hx, r.recover (fun b σ => ((hc b).2 σ).2) a⟩⟩
  refine Finset.sup_le fun a _ => Finset.sup_le fun σ _ =>
    Read.le_iff.mpr fun W x => ?_
  simpa only [R, World.sees_tap] using fun ⟨hx,hy⟩ => ⟨hx, hy.map _⟩
end Residual

section
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h : A → ℝ}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {c : Cut} {t H δ : ℝ} {E : Env X} {F : Env Y}
theorem transfer {f : A → X → 𝓞 K} {proj } {y : Y → A → 𝓞 K}
    {e : Read L fun _ => F} {p } (ht : t ≤ H) (hh : ∀ a, h a ≤ H)
    (hf : ∀ a, E.Typed c.I <| f a) (hy : F.Typed c.J y) (k : Extension E proj e δ)
    (hs : ∀ (W : World L) z, W.Sees e z → ∀ a, W.HasTapMod c H 0
      fun i v => f a (proj <| z i v) - y (z i v) a)
    (hb : (Finset.univ.sup fun a => Read.tap (up <| h a) fun _ x => (B *ᵥ y x) a :
      Read L fun _ => F).Bound (Read.tap (up t) fun _ => y) <| Asymptotic.const u p) :
    (Finset.univ.sup fun a => Read.tapMod c (h a) 0 fun x => ∑ b, B a b * f b x :
      Read L fun _ => E).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 <| f a)
      <| Asymptotic.const u <| p + δ := by
  rw [map_add]
  refine k.bound <| (hb.sup_right e).mono (Read.le_iff.mpr fun W z => ?_)
    <| Read.le_iff.mpr fun W z => ?_
  rw [World.sees_sup, k.sees, World.sees_finset_sup, World.sees_finset_sup]
  rintro ⟨⟨hz,hr⟩,he⟩
  have hp := hz.map k.loc_ev
  use hz, hp
  intro a ha
  apply World.sees_tapMod_of (fun _ _ hx =>
    Finset.sum_congr rfl fun b _ => by rw [hf b hx]) hp
  refine ((World.hasTapMod_pointwise_sum (s := Finset.univ) fun b _ =>
    ((hs W z he b).mono <| hh a).mul_left <| B a b).add <| (World.hasTapMod_iff_at
      (hz.typed <| .of_forall fun _ => hy.post fun v => (B *ᵥ v) a)
      <| hz.zero.map _).mpr (World.sees_tap.mp <| hr a ha).2).congr <| .of_forall fun _ => funext
        fun _ => ?_
  simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [k.sees_sup, World.sees_sup, World.sees_tap, World.sees_finset_sup]
  rintro ⟨⟨-,hr⟩,he⟩
  use ⟨he.assigns, World.at_pi.mpr fun a => ?_⟩
  exact ((((World.sees_tapMod <| hf a).mp <| hr a <| Finset.mem_univ a).2.sub <| (hs W z he a).mono
    ht).congr <| .of_forall fun _ => funext fun _ => by simp).at_exact <| he.assigns.typed <|
      .of_forall fun _ => hy.post fun v => v a
end

theorem fee_small {d R H n m } (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hR : d ≤ R) (hH : 0 ≤ H)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m) : 2 * fee (n * m) H 2 (3 * R) d ≤ n * (d * H * R * exp (-d/4)) := by
  have hR0 : 0 ≤ R
  linarith
  unfold fee
  linear_combination 2 * H * n * m * exp _ * (by linarith : 3*R + 14 + 4*2 ≤ 4*R) + n * H * R * exp
    _ * hm

theorem overhead {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hm0 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  linear_combination m * (by linarith : 5*d + 7 ≤ 8*d) + d * hm

/-- Sweep entropy bound for sufficiently large slack. -/
theorem sweep_entropy K [Field K] [NumberField K] : ∀ᶠ d in atTop, SweepEntropy K d := by
  filter_upwards [sweep_basis K, eventually_ge_atTop 50,
    eventually_ge_atTop _] with d hb hd hm
  obtain ⟨b,hbin,hbout⟩ := hb
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ _ E f hf hn
  have hH := ht.trans htH
  have hR0 := hd0.trans hR
  -- Cast shadows: two expansions of log-radius by d.
  let rad a := w a + d + d
  have hr a  := add_nonneg (add_nonneg (hw a).1 hd0) hd0
  have hr' a : rad a ≤ 3 * R
  grind
  obtain ⟨Y,_,_,G,e,proj,k,hs⟩ := exists_cast L b hc hH (by positivity) hd0 (fun _ _ hx => funext
    fun a => hf a hx) hr hr'
    fun x a => hbin _ _ fun σ => hn ..
  let Z := Box (K →+* ℂ) fun a => rad a + d + d
  let y (x : Y × Z) := Box.val b x.2
  have hy : (G.prod _).Typed c.J y :=
    (Env.local_atom.mp Env.local_snd).post <| Box.val b
  -- Symmetry and size of shadows.
  have hflip a : ∃ g : Y × Z ≃ Y × Z, (∀ x, y (g x) a = -y x a) ∧
      ∀ x b, b ≠ a → y (g x) b = y x b
  obtain ⟨g,hg,hg'⟩ := Box.exists_flip  b a
  use (Equiv.refl Y).prodCongr g, fun x => hg x.2, fun x => hg' x.2
  have hyn x (σ : K →+* ℂ) a : ‖σ <| y x a‖ ≤ exp (w a + 5*d)
  exact show w a + 5*d = rad a + d + d + d by ring ▸ hbout _ _ (Box.val_bound b x.2 a) σ
  -- Literal bound and transfer.
  refine (transfer htH (fun a => (hh a).2) hf hy k hs <| r.literal_bound L (fun a => (hh a).1) (by
    positivity) hy hflip hyn).weaken
    <| Asymptotic.const_le.mpr <| add_le_add ?_ ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (add_le_add le_rfl <| overhead hd hm <| by positivity)
      <| sub_nonneg.mpr (hh a).1) c.J.mass_pos.le
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
  apply fee_small hd hm hR hH
  positivity
  positivity
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
