-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
section
open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals K [Field K] [NumberField K] {X } (A : Env X) (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I <| y j
  t : J → ℝ

namespace Signals
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

def Large  := (∀ j, s.band.width ≤ Y.t j) ∧ ∀ j v, (s.flag v).w / 2 ≤ Y.t j
@[simps] def arg (j : J) (i : Fin 2) : Tap K A := ⟨Y.cut,
    fun a => Y.y ..,
    (Y.typed j).post fun v => v i,
    0⟩

@[simps] def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A := ⟨Y.cut,
    fun a => ∑ k, F.mat .. * Y.y ..,
    (Y.typed j).post fun v => ∑ k, F.mat i k * v k,
    0⟩

variable [Fintype J]
/-- The exact taps, lowered by a common offset `d`. -/
def taps (d : ℝ)  := ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

/-- The flagged exact taps. -/
def flagTaps (F : Spectral.Flag)  :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps d : (Y.taps d).Taps := by simp [Test.Taps, taps]
end Signals
end

section
open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice ProbeCalculus Filter
variable {K : Type} [Field K] [NumberField K]
def Supply (s : Spectral.Input K) {X J } [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K)  :=
  ∀ a, 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) W x,
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j τ, L.Feeds W Y.cut ⟨τ, s.band.scale κ hk⟩ (a * (Y.t j + δ))
      fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule (P : System K) (s : Spectral.Input K)  :=
  ∀ {X J } [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) T,
  Y.Large s → T.Pure →
  ∀ {κ } (hk : 0 < κ) {δ }, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ S H, (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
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
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes)  := 2 / (I.lo * δ) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}
lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two <| mul_pos I.pos hδ)
    <| div_pos (prime_log_pos _) <| prime_pos _

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u } (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (by positivity)
        (by positivity) <| (mem_denominators.mp hp).1.trans hu.1
    _ = _ := by unfold cooling; field_simp

lemma cooling_sum_band (hpnt : PrimeEstimate.Result) I (hδ : 0 < δ) :
    ∃ C > 0, ∃ B , ∀ D , B ≤ D.lo →
      ∀ V : Finset <| FinPlace K,
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha  := div_pos zero_lt_two <| mul_pos I.pos hδ
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean ..).le (primePart_mean K (denominators I D) <| cooling I δ) ?_).trans ?_
  rintro (v | v)
  rfl
  grind [finitePart, primePart, le_rfl, cooling_pos]
  unfold cooling
  simpa only [← Finset.mul_sum] using by simp_all

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan I δ (G : FinPlace K → Prop) {m } (D : Fin m → Band) M where
  scale : FinPlace K → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost V : ∑ v ∈ V, v.place.weight * scale v ≤ M

lemma cooling_plan (hpnt : PrimeEstimate.Result) I (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > 0, ∃ B , ∀ m (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D <| m * C) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    <| (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _).eventually_le_const
      <| show 2 / (I.lo * δ) * 0 < 1 by simp
  obtain ⟨R, hR⟩ := denominators_large I pmin
  use C, hC, max B <| max A R
  intro m D hD
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine .intro ⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩
  intro 
  split
  · next hv =>
    use (cooling_pos hδ).le, hpmin _ <| by grind
  simp
  intro v i hi
  constructor
  grind
  apply ite_eq_left
  grind
  intro V
  have e := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    hB (D i) (by grind) V
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) e
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  split
  · next hv =>
    obtain ⟨i, hi⟩ := hv
    apply le_trans _ <| Finset.single_le_sum
      (fun _ _ => ite_nonneg (cooling_pos hδ).le le_rfl) <| Finset.mem_univ i
    grind
  grind [Finset.sum_nonneg]
end

/-! ### Auxiliary signals -/

section
open Cone WindowPrice Spectral
/-- Clearing denominators. -/
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row <| 𝓞 K
  eqn i : num i = d * x i

lemma cleared_nonempty (x : Row K) : Nonempty <| Cleared x := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors <| 𝓞 K) x
  choose n hn using hd
  exact .intro ⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩

def clearRow (x : Row K)  := Classical.choice <| cleared_nonempty x

namespace Signals
variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)
/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) : Win K A := .mk Y.cut (fun a =>
  ∑ i, (clearRow χ).num i * σ • Y.y ..) ((Y.typed j).post fun v => ∑ i, (clearRow χ).num i * σ • v
    i) _ (clearRow χ).ne τ hτ

lemma rowWin_value j σ χ τ hτ a :
    (Y.rowWin j σ χ τ hτ).x a / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : ) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  simp [rowWin, Cleared.eqn, mul_assoc]
  exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C , ∀ j σ χ τ hτ,
      (∀ (v : InfinitePlace K) i, v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ))  :=
    ∑ i, ‖p.2.2.2 <| p.2.2.1 • Y.y p.1 p.2.1 i‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  use (3 + C^2) / 2
  intro j σ χ τ hτ hχ
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  positivity
  apply add_le_add <| by grind
  change exp (2*τ) * _ ≤ C^2
  iterate 
    rw [Finset.mul_expect]
    apply Finset.expect_le Finset.univ_nonempty
    intro _ _
  rename_i v _ a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ <| by positivity
  rw [← le_inv_mul_iff₀ <| exp_pos τ, ← exp_neg, rowWin_value, map_sum]
  refine (norm_sum_le ..).trans <| le_trans ?_
    <| mul_le_mul_of_nonneg_left (hC <| Set.mem_range_self (j, a, σ, v)) <| by positivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) <| norm_nonneg _

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ} (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ))  :=
  Y.rowWin j σ (a.χ i k) ((a.D i).hi * d) <| mul_nonneg (a.D i).hi_pos.le hd

variable [Fintype J]
/-- The readings on auxiliary rows. -/
def star (hd : 0 ≤ d) (hκ : 0 < κ)  :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)

lemma star_discount hκ :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j - d) := by
  have h i : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d
  have := (a.D i).hi_pos
  field_simp
  simp [star, Test.win, auxWin, rowWin, h]

variable (s φ S p m)
open scoped Topology
/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) z {ε } (hε : 0 < ε) :
    ∃ B , ∀ a : Aux s φ S d p m, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and <| (by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) ..).eventually_le_const
        hε).exists
  use B
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass := Y.cut.I.mass_pos.le
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C
  apply hC
  simpa   using (a.admits ..).small
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin ..).rms)) := by
          rw [show (Y.auxWin ..).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by grind) hmass) (a.D i).width_pos.le
      |>.trans <| mul_le_mul_of_nonneg_right (calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ <| one_div_nonneg.mpr (a.D i).hi_pos.le
    _ ≤ B⁻¹ := by simp; gcongr; grind) <| by positivity
    _ = M / B := by ring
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
    {κ δ } (hκ : 0 < κ) (hδ : 0 < δ) {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ hd , ∃ C > 0, ∀ ε , 0 < ε → ∀ R ,
        ∃ p , R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ S d p m),
            κ * (Y.star a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.band δ G a.D <| C * log p.val) := by
  obtain ⟨c, hc, B, hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ S hpnt hS,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds s.band.width_pos] with d h hd'
  have hd := hd'.le
  obtain ⟨z, C, hC, h⟩ := h
  use hd, c * C, mul_pos hc hC
  intro ε hε R
  obtain ⟨p, hp, m, hm, ha⟩ := h R
  obtain ⟨B', hB'⟩ := Y.star_fee s φ S p m hd hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha _
  obtain ⟨P⟩ := hB m a.D fun i => (le_max_left ..).trans <| hlo i
  refine ⟨p, hp, m, a, hB' a (fun i => (le_max_right ..).trans <| hlo i) hz,
    ⟨{ P with cost := fun V => (P.cost V).trans ?_ }⟩⟩
  nlinarith

section
variable {ι : Type} (n : ι → ℝ)
/-- Error factor including the cooling expense coefficient `C`. -/
def charge (S H : Finset ι) (C : ℝ)  := 2 + ∑ v ∈ S, n v + ∑ v ∈ H, n v + C
lemma charge_pos (hn : ∀ v, 0 ≤ n v) S H {C } (hC : 0 ≤ C) :
    0 < charge n S H C := by
  unfold charge
  linarith [S.sum_nonneg fun v _ => hn v, H.sum_nonneg fun v _ => hn v]

/-- The summation step in neutral substitution. `c` is cold cost, `w`
thermal cost; unadorned letters refer to the auxiliary test; `0` suffix
to the neutral taps; `cdisc` to discounted taps; `wf` to flagged taps.
Cooling scales `r` may be zero off the denominators. -/
lemma balance (hn : ∀ v, 0 ≤ n v) {S H V }
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V) {c c0 cdisc fee C L ε } {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε) (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v) (hr : ∀ v, 0 ≤ r v) (hC : ∀ W , ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    ∑ v ∈ S, n v * (c0 - wf v) + ∑ v ∈ H, n v * (c0 - w0 v) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hδ := (le_div_iff₀ <| zero_lt_one.trans_le hL).mpr hgap
  have hδ' := hδ.trans <| div_le_self hε.le hL
  let g v := n v * (c - w v)
  have inside A (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ ∑ v ∈ A, g v + (∑ v ∈ A, n v) * ε
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  simpa only [g, ← mul_add] using mul_le_mul_of_nonneg_left (by grind) <| hn _
  let W := V \ (S ∪ H)
  have outside : -∑ v ∈ W, g v ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v hv
      have hout' := hout v (by grind) <| by grind
      rw [← mul_neg, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ <| hn _
      linarith [mul_le_mul_of_nonneg_left hδ <| hr v]
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) <| by positivity
    _ = C * ε := by field_simp
  rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside S wf hS, inside H w0 hH]
end
end OAI.NumberTheory.Beal.NeutralSubstitution
