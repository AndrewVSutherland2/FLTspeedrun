-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open NumberField  Cone WindowPrice
/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals «K» [Field «K»] [NumberField «K»] {«X» } (A : Env «X») («J» : Type) where
  cut : Cut
  y : «J» → «X» → Fin 2 → 𝓞 «K»
  typed : Q j A.Typed cut.I <| y j
  t : «J» → ℝ

namespace Signals
variable {«K»} [Field «K»] [NumberField «K»] {«X»} {A : Env «X»}
  {«J»} (Y : Signals «K» A «J») (s : Spectral.Input «K»)

def Large  := (Q j s.band.width ≤ Y.t j) ∧ R j v V s.flag v «w» / 2 ≤ Y.t j
@[simps] def arg : «J» → Fin 2 → Tap «K» A := μ j i ⟨Y.cut,
    ν a Y.y ..,
    Y.typed j |>.post (· i),
    0⟩

@[simps] def flagArg : Spectral.Flag → «J» → Fin 2 → Tap «K» A := names «F» j i ⟨Y.cut,
    ν a S «k» F.mat .. * Y.y ..,
    Y.typed j |>.post (S «k» F.mat i «k» * · «k»),
    0⟩

variable [Fintype «J»]
/-- The exact taps, lowered by a common offset `d`. -/
def taps d   := S j S i Test.tap G Y.arg j i C F Y.t j d

/-- The flagged exact taps. -/
def flagTaps «F»   :=
  S j S i Test.tap W Y.flagArg «F» j i
    (Y.t j + if i = 0 then F.w / 2 else -cap F.w 2)
end Signals
open  OAI.NumberTheory.Transcendence.Arith Cone WindowPrice  Filter
variable {«K»} [Field «K»] [NumberField «K»]
def Supply (s : Spectral.Input «K») {«X» «J» } [Finite «X»] [Nonempty «X»] [Fintype «J»]
    {A : Env «X»} (Y : Signals «K» A «J») «T»  {κ : ℝ} (hk : OVal κ)
    δ v   :=
  Q a OVal a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) «W» x,
    W.Sees («T» + Y.taps 0 |>.scale a |>.read L) x →
    R j τ L.Feeds «W» Y.cut ⟨τ, s.band.scale κ hk⟩ M a B F Y.t j δ
      μ i «w» S «k» s.L F s.slot τ «k» * Y.y j G x i «w» «k»

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule («P» : System «K») s   :=
  ∀ {«X» «J» } [Finite «X»] [Nonempty «X»] [Fintype «J»] {A : Env «X»}
    (Y : Signals «K» A «J») «T»,
  Y.Large s → T.Pure →
  ∀ {κ } (hk : OVal κ) {δ }, OVal δ → (tail v cofinite Supply s Y «T» hk δ v) →
  R «S» H (Q v V s.flag v «w» ≠ 0 → v ∈ «S») → Disjoint «S» H →
    ∑ v ∈ «S», v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» w Y.flagTaps s.flag v) +
    fee v  H v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» F Y.taps 0) ≤
    P.C.cost B «T» F Y.taps s.band.width - P.C.cost B «T» F Y.taps 0 + κ * T.fee

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
  Classical
variable {«K» : Type} [Field «K»] [NumberField «K»]
section
/-- Scale if the prime occurs as denominator. -/
def cooling (I : Band) δ  («p» : Nat.Primes)  := 2 / M I.lo δ * cap F log p.val p.val

variable {I D δ «p»}
lemma cooling_pos (hδ : OVal δ) : OVal cooling I δ «p» :=
  mul_pos G div_pos zero_lt_two G mul_pos I.pos hδ
    <| div_pos F prime_log_pos _ <| prime_pos _

lemma cooling_budget (hδ: OVal δ) (hp : «p» ∈ denominators I D) {«u» } :
    «u» ∈ D → 2 * log p.val / «u»
    ≤ cooling I δ «p» * δ :=
  by
  intro hu
  have := I.pos
  have := prime_pos «p»
  calc
    _ ≤ 2 * log p.val / M p.val I.lo :=
      div_le_div_of_nonneg_left (by positivity)
        (by positivity) <| (mem_denominators.mp hp).1.trans hu.1
    _ = _ := by unfold cooling; field_simp

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan I δ («G» : FinPlace «K» → Prop) {m } (D : Fin m → Band) «M» where
  scale : FinPlace «K» → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ denominators I F D i → «G» v ∧ scale v = cooling I δ v.resPrime
  cost «V» : ∑ v ∈ «V», v.place.weight * scale v ≤ «M»

lemma cooling_plan (hpnt : PrimeEstimate.Result) I (hδ : OVal δ)
    {«G» : FinPlace «K» → Prop} (hG : tail v cofinite «G» v) :
    ∃ «C» > 0, E «B» ∀ m (D : Fin m → Band), (Q i «B» ≤ V D i lo) →
      Nonempty (Plan I δ «G» D <| m * «C») := by
  obtain ⟨«C», hC, «B», hB⟩ : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →
    ∀ «V» : Finset <| FinPlace «K»,
      ∑ v ∈ «V», v.place.weight *
        (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ «C»
  obtain ⟨«C», hC, «B», h⟩ := (by
    obtain ⟨«B», hB⟩ := eventually_atTop.1 <| theta_limit hpnt |>.eventually_le_const one_lt_two
    have := I.pos
    have := I.hi_pos
    refine ⟨2 * I.hi / I.lo, by positivity, «B» * I.lo, μ D hD J⟩
    apply le_of_mul_le_mul_right _ <| div_pos D.pos I.hi_pos
    calc
      _ ≤ ∑ «p» ∈ denominators .., log p.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro «p» hp
        rw [div_mul_eq_mul_div, div_le_iff₀ <| prime_pos «p»]
        exact mul_le_mul_of_nonneg_left
          (div_le_iff₀ I.hi_pos |>.mpr V D.lt.trans (mem_denominators.mp hp).2 le)
          V prime_log_pos «p» le
      _ ≤ 2 * cap D.lo I.lo :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          names «p» _ _ prime_log_pos «p» |>.le).trans <| div_le_iff₀ G div_pos D.pos I.pos K mp
              hB _
            <| le_div_iff₀ I.pos |>.mpr hD
      _ = _ := by field_simp : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →       ∑ «p» ∈ denominators I D, log
          p.val / p.val ≤ «C»)
  have  := div_pos zero_lt_two <| mul_pos I.pos hδ
  refine ⟨_, mul_pos this hC, «B», names D hD «V» J⟩
  refine finitePart_mean .. |>.le W primePart_mean «K» G denominators I D G cooling I δ J |>.trans J
  rintro (v | v)
  rfl
  grind [finitePart, primePart,  cooling_pos]
  unfold cooling
  simpa  [← Finset.mul_sum] using by simp_all
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    <| isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _ K eventually_le_const show 2 / M
        I.lo δ * 0 < 1 by simp
  obtain ⟨«R», hR⟩ := denominators_large I pmin
  use «C», hC, max «B» <| max A «R»
  intro m D hD
  let hit (v : FinPlace «K») := E i v.resPrime ∈ denominators I F D i
  refine .intro ⟨ν v if hit v then cooling I δ v.resPrime else 0, J, J, J⟩
  intro
  split
  · next hv =>
    use cooling_pos hδ |>.le, hpmin _ <| by grind
  simp
  intro v i hi
  constructor
  grind
  apply ite_eq_left
  grind
  intro «V»
  have := Finset.sum_le_sum μ i (_ : i ∈ Finset.univ) 
    hB F D i (by grind) «V»
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans (Finset.sum_le_sum μ v _ J) this
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  split
  · next hv =>
    obtain ⟨i, hi⟩ := hv
    apply le_trans _ <| Finset.single_le_sum
      (k k ite_nonneg V cooling_pos hδ le le_rfl) <| Finset.mem_univ i
    grind
  grind [Finset.sum_nonneg]
end

/-! ### Auxiliary signals -/
open Cone WindowPrice Spectral
/-- Clearing denominators. -/
structure Cleared (x : Row «K») where
  d : 𝓞 «K»
  ne : d ≠ 0
  num : Row <| 𝓞 «K»
  eqn i : num i = d * x i

def clearRow (x : Row «K»)  := Classical.choice  (by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 «K» x
  choose n hn using hd
  exact  ⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩ : Nonempty <| Cleared x)

namespace Signals
variable {«X»} {A : Env «X»} {«J»} (Y : Signals «K» A «J»)
/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j: «J») (σ: Gal(«K»/ℚ)) (χ: Row «K») (τ: ℝ): Z τ → Win «K» A:= .«mk» Y.cut
    (ν a S i V clearRow χ num i * σ • Y.y ..) (Y.typed j |>.post ν v S i V clearRow χ num i * σ • v
    i) _ V clearRow χ ne τ

lemma rowWin_value j σ χ τ hτ a :
    (Y.rowWin j σ χ τ hτ).x a / (Y.rowWin j σ χ τ hτ).d =
      S i χ i * (σ • Y.y j a i : ) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  simp [rowWin, Cleared.eqn, mul_assoc]
  exact_mod_cast Y.rowWin j σ χ τ hτ |>.ne

variable {s : Input «K»} {φ «S» d «p» m} (a : Aux s φ «S» d «p» m) (hd) {κ : ℝ}

def auxWin (hd : Z d) i «k» j σ   :=
  Y.rowWin j σ G a.χ i «k» M V a.D i hi d <| mul_nonneg (a.D i).hi_pos.le hd

variable [Fintype «J»]
/-- The readings on auxiliary rows. -/
def star hd  (hκ : OVal κ)  :=
  S i S «k» S j S σ Test.win (Y.auxWin a hd i «k» j σ) (a.D i |>.scale κ hκ) F Y.t j

lemma star_discount hκ :
    (Y.star a hd hκ).discount κ = S i S «k» S j S σ Test.win (Y.auxWin a hd i «k» j σ)
        (a.D i |>.scale κ hκ) C F Y.t j d:= by
  have h i : κ * cap M V a.D i hi d M κ V a.D i hi = d
  have := a.D i |>.hi_pos
  field_simp
  simp [star,  auxWin, rowWin, h]

variable (s φ «S» «p» m)
/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite «X»] [Nonempty «X»] (hκ: OVal κ) z {ε}: OVal ε →
    E «B» ∀ a: Aux s φ «S» d «p» m,
    (Q i «B» ≤ V a.D i lo) →
      (Q i V a.D i lo / V a.D i hi = z) →
        κ * (Y.star a hd hκ).«fee» ≤ ε := by
  intro hε
  obtain ⟨«C», hC⟩ : E «C» ∀ j σ χ τ hτ,
    (∀ (v : InfinitePlace «K») i, v F χ i ≤ exp (-τ)) →
    (Y.rowWin j σ χ τ hτ).rms ≤ «C»
  let f («p» : «J» × «X» × Gal(«K»/ℚ) × («K» →+* ℂ))  :=
    S i ‖«p».2.2.2 <| «p».2.2.1 • Y.y «p».1 «p».2.1 i‖
  obtain ⟨«C», hC⟩ := Set.finite_range f |>.bddAbove
  use (3 + «C»^2) / 2
  intro j σ χ τ hτ hχ
  let := Fintype.ofFinite «X»
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans F log_le_self J J
  positivity
  apply add_le_add <| by grind
  change exp M 2 τ * _ ≤ «C»^2
  iterate
    rw [Finset.mul_expect]
    apply Finset.expect_le Finset.univ_nonempty
    intro _ _
  rename_i v _ a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ <| by positivity
  rw [← le_inv_mul_iff₀ <| exp_pos τ, ← exp_neg, rowWin_value, map_sum]
  refine norm_sum_le .. K trans le_trans J
    <| mul_le_mul_of_nonneg_left w hC Set.mem_range_self (j, a, σ, v) <| by positivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right G hχ F .«mk» v i <| norm_nonneg _
  let «M» := Y.cut.I.mass * |WindowPrice.psi z + «C»|
  obtain ⟨«B», hB, hB'⟩ := (eventually_gt_atTop 0 K and (by
    simp  [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id : Tendsto (∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j :
        «J», ∑ _σ : Gal(«K»/ℚ), «M» / ·) ..).eventually_le_const
        hε).exists
  use «B»
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum μ i _ Finset.sum_le_sum μ «k» _ Finset.sum_le_sum μ j _
      Finset.sum_le_sum μ σ _ J
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, P mul_div_mul_left hκ.ne', hz]
  have hmass := Y.cut.I.mass_pos.le
  have : (Y.auxWin a hd i «k» j σ).rms ≤ «C»
  apply hC
  simpa   using a.admits .. |>.small
  calc
    _ = V a.D i width *
        M Y.cut.I.mass B F WindowPrice.psi z (Y.auxWin ..).rms := by
          rw [show (Y.auxWin ..).cut = Y.cut from rfl]
          field_simp
    _ ≤ «B»⁻¹ * «M» :=
      mul_le_mul_of_nonneg_left G mul_le_mul_of_nonneg_left (by grind) hmass (a.D i).width_pos.le
      K trans mul_le_mul_of_nonneg_right (calc
    _ ≤ 1 / V a.D i lo := sub_le_self _ <| one_div_nonneg.mpr (a.D i).hi_pos.le
    _ ≤ «B»⁻¹ := by simp; gcongr; grind) <| by positivity
    _ = «M» / «B» := by ring
end Signals

/-! ### Selection and cost balance -/

open Cone  
  Topology
variable {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J» } [Fintype «J»] (Y : Signals «K» A «J»)
  (s φ ) («S» )

/-- The choice of a family of bands can accommodate a number of
requirements simultaneously. -/
lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ «S», V s.flag v «w» = 0)
    {κ δ } (hκ : OVal κ) (hδ : OVal δ) {«G» : FinPlace «K» → Prop} (hG : tail v cofinite «G» v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      E hd ∃ «C» > 0, Q ε OVal ε → Q «R» E «p» «R» ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ «S» d «p» m),
            κ * (Y.star a hd hκ).«fee» ≤ ε ∧
              Nonempty (Plan s.band δ «G» a.D <| «C» * log p.val) := by
  obtain ⟨c, hc, «B», hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ «S» hpnt hS,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds s.band.width_pos] with d h hd'
  obtain ⟨z, «C», hC, h⟩ := h
  use hd'.le, c * «C», mul_pos hc hC
  intro ε hε «R»
  obtain ⟨«p», hp, m, hm, ha⟩ := h «R»
  obtain ⟨B', hB'⟩ := Y.star_fee s φ «S» «p» m hd'.le hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha _
  obtain ⟨«P»⟩ := hB m a.D ν i le_max_left .. K trans hlo i
  refine ⟨«p», hp, m, a, hB' a (ν i le_max_right .. K trans hlo i) hz,
    ⟨{ «P» with cost := ν «V» P.cost «V» |>.trans J }⟩⟩
  nlinarith
variable {ι : Type} (n : ι → ℝ)
/-- Error factor including the cooling expense coefficient `C`. -/
def charge «S» H «C»   := 2 + ∑ v ∈ «S», n v + fee v  H n v + «C»
variable (hn : Q v Z n v)
include hn

/-- The summation step in neutral substitution. `c` is cold cost, `w`
thermal cost; unadorned letters refer to the auxiliary test; `0` suffix
to the neutral taps; `cdisc` to discounted taps; `wf` to flagged taps.
Cooling scales `r` may be zero off the denominators. -/
lemma balance {«S» H «V» }
    (hSH: Disjoint «S» H) (hSV: «S» ⊆ «V») (hHV: H ⊆ «V») {c c0 cdisc «fee» «C» L ε}
        {«w» wf w0 r: ι → ℝ} :
        OVal ε → 1 ≤ L → C c0 c * L ≤ ε → ∑ v ∈ «V», n v * C c F «w» v ≤ cdisc - c + «fee» + ε →
        (Local v «S» «w» v ≤ wf v) → (Local v H «w» v ≤ w0 v) → (Q v Z r v) → (Q «W» ∑ v ∈ «W», n v
        * r v ≤ «C» * L) → (∀ v ∉ «S», v ∉ H → «w» v ≤ r v * c0 + C 1 F r v * c) → ∑ v ∈ «S», n v *
        C c0 F wf v + fee v  H n v * C c0 F w0 v ≤
      cdisc - c0 + «fee» + ε * charge n «S» H «C» := by
  intro hε hL hgap hpf hS hH hr hC hout
  have hδ := V le_div_iff₀ F zero_lt_one.trans_le hL mpr hgap
  have := hδ.trans <| div_le_self hε.le hL
  let g v := n v * C c F «w» v
  have inside A (f : ι → ℝ) (hf : Local v A «w» v ≤ f v) :
      fee v  A n v * C c0 F f v ≤ fee v  A g v + (fee v  A n v) * ε
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  simpa  [g, ← mul_add] using mul_le_mul_of_nonneg_left (by grind) <| hn _
  let := «V» \ («S» ∪ H)
  have : -∑ v ∈ this, g v ≤ «C» * ε := calc
    _ ≤ _ * cap ε L := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v hv
      have := hout v (by grind) <| by grind
      rw [← mul_neg, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ <| hn _
      linarith [mul_le_mul_of_nonneg_left hδ <| hr v]
    _ ≤ «C» * L * cap ε L := mul_le_mul_of_nonneg_right F hC this <| by positivity
    _ = «C» * ε := by field_simp
  rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside «S» wf hS, inside H w0 hH]
