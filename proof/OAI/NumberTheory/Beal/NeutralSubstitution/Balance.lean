module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary
public import OAI.NumberTheory.Beal.WindowPrice.Recession

import OAI.Arithmetic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

section

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

def Large : Prop := (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

@[simps] def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

@[simps] def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

/-- The exact taps, lowered by a common offset `d`. -/
def taps (d : ℝ) : Test K A := ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

/-- The flagged exact taps. -/
def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

end Signals

end

section

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice ProbeCalculus Filter

variable {K : Type} [Field K] [NumberField K]

def Supply (s : Spectral.Input K) {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j τ, L.Feeds W Y.cut ⟨τ, s.band.scale κ hk⟩ (a * (Y.t j + δ))
      (fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k)

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule (P : System K) (s : Spectral.Input K) : Prop :=
  ∀ {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) (T : Test K A),
  Y.Large s → T.Pure →
  ∀ {κ : ℝ} (hk : 0 < κ) {δ : ℝ}, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ (S H : Finset (FinPlace K)), (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.flagTaps (s.flag v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
    P.C.cost (T + Y.taps s.band.width) - P.C.cost (T + Y.taps 0) + κ * T.fee

end

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section

open Spectral Gauge

/-- Scale if the prime occurs as denominator. -/
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ := (2 / (I.lo * δ)) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos _) (prime_pos _))

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by
      unfold cooling
      rw [← div_div, mul_comm (2 / _), mul_assoc, ← div_div, div_mul_cancel₀ _ hδ.ne',
        ← mul_div_assoc, mul_comm _ 2, ← mul_div_assoc]

private lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · exact ite_nonneg (cooling_pos hδ).le le_rfl
  · unfold cooling
    simpa only [← Finset.mul_sum] using mul_le_mul_of_nonneg_left (h D hD) ha.le

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop) {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  -- The same lower bound on each band handles both requirements.
  have large (i) : max A R ≤ (D i).lo := (le_max_right ..).trans (hD i)
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · next hv =>
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i) ((le_max_right ..).trans (large i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · exact fun v i hi => ⟨hA (D i) ((le_max_left ..).trans (large i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    have e := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      hB (D i) ((le_max_left ..).trans (hD i)) V
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) e
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    split
    · next hv =>
      obtain ⟨i, hi⟩ := hv
      exact le_trans (by rw [ite_eq_left hi]) (Finset.single_le_sum
        (fun _ _ => ite_nonneg (cooling_pos hδ).le le_rfl) (Finset.mem_univ i))
    · exact Finset.sum_nonneg fun _ _ => ite_nonneg (cooling_pos hδ).le le_rfl

end

/-! ### Auxiliary signals -/

section

open Cone WindowPrice Spectral

/-- Clearing denominators. -/
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row (𝓞 K)
  eqn (i) : (num i : K) = d * x i

lemma cleared_nonempty (x : Row K) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩

def clearRow (x : Row K) : Cleared x := Classical.choice (cleared_nonempty x)

namespace Signals

variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) : Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ

lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : Fin 2), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, fun j σ χ τ hτ hχ => ?_⟩
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  iterate 2
    rw [Finset.mul_expect]
    refine Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  rename_i v _ a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hC (Set.mem_range_self (j, a, σ, v))) (exp_pos _).le))
  unfold f
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ} (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ i k) ((a.D i).hi * d) (mul_nonneg (a.D i).hi_pos.le hd)

variable [Fintype J]

/-- The readings on auxiliary rows. -/
def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)

lemma star_discount (hκ : 0 < κ) :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j - d) := by
  -- Each individual discount recovers d by cancellation of both scale factors.
  simp only [star, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Test.win, Test.discount_run]
  have h : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d := by
    rw [mul_comm κ (a.D i).hi, mul_div_mul_left _ _ (a.D i).hi_pos.ne',
      mul_div_cancel₀ _ hκ.ne']
  exact congrArg (fun x => Test.win (Y.auxWin a hd i k j σ)
    ((a.D i).scale κ hκ) (Y.t j - x)) h

variable (s φ S p m)
open scoped Topology

/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s φ S d p m, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, fun a ha hz => ?_⟩
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass := Y.cut.I.mass_pos.le
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits i k).small)
  have hw : (a.D i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha i
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          rw [← mul_assoc, mul_left_comm κ, mul_div_cancel₀ _ hκ.ne',
            mul_comm _ (a.D i).width, mul_assoc]
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by rw [mul_comm, div_eq_mul_inv]

end Signals

end

/-! ### Selection and cost balance -/

open Cone Spectral WindowPrice
open scoped Topology

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)
  (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

/-- The choice of a family of bands can accommodate a number of
requirements simultaneously. -/
lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ hd : 0 ≤ d, ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
        ∃ p : Nat.Primes, R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ S d p m),
            κ * (Y.star a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.band δ G a.D (C * log p.val)) := by
  obtain ⟨c, hc, B, hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ S hpnt hS,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.band.width_pos)] with d h hd'
  have hd := (show 0 < d from hd').le
  obtain ⟨z, C, bound⟩ := h
  refine ⟨hd, c * C, mul_pos hc bound.1, fun ε hε R => ?_⟩
  obtain ⟨p, hp, m, bands⟩ := bound.2 R
  have hm := bands.1
  have ha := bands.2
  obtain ⟨B', hB'⟩ := Y.star_fee s φ S p m hd hκ z hε
  obtain ⟨a, rate⟩ := ha (max B B')
  have hlo := rate.1
  have hz := rate.2
  obtain ⟨P⟩ := hB m a.D (fun i => (le_max_left ..).trans (hlo i))
  refine ⟨p, hp, m, a, hB' a (fun i => (le_max_right ..).trans (hlo i)) hz,
    ⟨{ P with cost := fun V => (P.cost V).trans ?_ }⟩⟩
  rw [mul_comm _ c, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm hc.le

section

variable {ι : Type} (n : ι → ℝ)

/-- Error factor including the cooling expense coefficient `C`. -/
def charge (S H : Finset ι) (C : ℝ) : ℝ := 2 + (∑ v ∈ S, n v) + (∑ v ∈ H, n v) + C

lemma charge_pos (hn : ∀ v, 0 ≤ n v) (S H : Finset ι) {C : ℝ} (hC : 0 ≤ C) :
    0 < charge n S H C := by
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_two (S.sum_nonneg fun v _ => hn v))
    (H.sum_nonneg fun v _ => hn v)) hC

/-- The summation step in neutral substitution. `c` is cold cost, `w`
thermal cost; unadorned letters refer to the auxiliary test; `0` suffix
to the neutral taps; `cdisc` to discounted taps; `wf` to flagged taps.
Cooling scales `r` may be zero off the denominators. -/
lemma balance (hn : ∀ v, 0 ≤ n v) {S H V : Finset ι}
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V) {c c0 cdisc fee C L ε : ℝ} {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε) (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v) (hr : ∀ v, 0 ≤ r v) (hC : ∀ W : Finset ι, ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    (∑ v ∈ S, n v * (c0 - wf v)) + (∑ v ∈ H, n v * (c0 - w0 v)) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hδ := (le_div_iff₀ (zero_lt_one.trans_le hL)).mpr hgap
  have hδ' := hδ.trans (div_le_self hε.le hL)
  let g v := n v * (c - w v)
  have inside (A : Finset ι) (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold g
    rw [← mul_add, sub_add_eq_add_sub]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_iff_le_add'.mp hδ') (hf v hv)) (hn _)
  let W := V \ (S ∪ H)
  have outside : -(∑ v ∈ W, g v) ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have h := Finset.mem_sdiff.mp hv
      have hv' := hout v (fun e => h.2 (Finset.mem_union_left _ e))
        (fun e => h.2 (Finset.mem_union_right _ e))
      unfold g
      rw [← mul_neg, mul_assoc, neg_sub]
      refine mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left hδ (hr v))) (hn v)
      rw [sub_le_iff_le_add, mul_sub, sub_add_eq_add_sub, add_sub_assoc]
      simpa only [sub_mul, one_mul] using hv'
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) (by positivity)
    _ = C * ε := by
      rw [mul_assoc, mul_div_cancel₀ _ (zero_lt_one.trans_le hL).ne']
  change ∑ v ∈ V, g v ≤ _ at hpf
  rw [← Finset.sum_sdiff (Finset.union_subset hSV hHV), Finset.sum_union hSH] at hpf
  unfold charge
  linarith_grobner only [inside S wf hS, inside H w0 hH, hpf, hδ', outside]

end

end OAI.NumberTheory.Beal.NeutralSubstitution
