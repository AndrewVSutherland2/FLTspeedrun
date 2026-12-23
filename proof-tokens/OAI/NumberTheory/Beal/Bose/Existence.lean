-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.Measure
import OAI.NumberTheory.Beal.Bose.Universality

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
section
open Cone ProbeCalculus Profile Filter
variable {«B»} [Field «B»] [CharZero «B»] {p}
open Seed Real Topology
variable [Costs] (L : LocalModel «B» p) (I : Sector) {m : ℕ} {h s : ℝ}
/-- Elementary branch fee: Vandermonde. -/
theorem testPrice_vandermonde [NeZero m] (hh : OVal h) (hs : OVal s) {f : Q i Fin m → L.R i}
    (hf : tail i F U «B» Pairwise μ j «k» L.av (L.lift i G f i j - L.lift i G f i «k») = 1) :
    I.mass*h*log m - C m 1*s ≤ testPrice L I f h s := by
  have he := (ub_tap_read_ask etype hf hs.le : (Read.tap _ k id).UB (request L I f h s)
      _).cost
  rwa [Read.cost_tap_id_atom_up hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le,
      Nat.card_fin,
    ← sub_le_iff_le_add] at he

theorem ratio_lower : OVal h → OVal s → OVal m → L.av m = 1 → I.mass*h*log m - C m 1*s
    ≤ L.pot I h s - L.pot I h M m s :=
  by
  intro hh hs hm ha
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add <| tends_slot L I emb hh <| by positivity)
    ν n by
      have : NeZero m := .«mk» hm.ne'
      obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
      choose y hy using ν «k» IsAlgClosed.exists_pow_nat_eq G slot F AlgebraicClosure ℚ «k» hm
      have hyo «k»  :=
        (isOfFinOrder_pow.mp <| show IsOfFinOrder <| y «k» ^ m by
          rw [hy]; exact slot_finOrder F AlgebraicClosure ℚ «k»).resolve_right hm.ne'

      let g i (z : Fin m × Fin _) := L.red i F x z.1 * L.red i w emb y z.2
      apply le_trans <| add_le_add
        (testPrice_vandermonde L I hh hs  <| eventually_sep L hx hxs)
        le_rfl
      refine le_trans J <| testPrice_le L I g h hs
      refine testPrice_joint hs (by positivity) J (μ i «k» L.red i <| emb (y «k»)⁻¹) J
      simpa [request_congr (by
      apply eventually_all.mpr
      intro z
      filter_upwards [L.eventually_mem_S <| hx z.1, eventually_root L emb <| hyo z.2] with i hx' hy'
      rw [mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy', ← map_pow, hy] :
          tail i F U «B» Q z slotLabel .. = g i z ^ m)] using request_pow g hs.le m
      apply eventually_all.mpr
      intro z
      filter_upwards [eventually_root L emb <| hyo z.2,
        eventually_root L emb <| inv_finOrder <| hyo z.2] with i h₁ h₂
      rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
        map_one, red_one, mul_one]

omit [Costs] in
theorem good_int «k» : L.av (u M p.val «k»  : ) = 1 := by
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    L.ultra.add_eq_right_of_lt <| AbsoluteValue.map_neg _, map_one]
  simp
  exact lt_of_le_of_lt G mul_le_of_le_one_right F L.av.nonneg _ F L.av_le_one Res natCast_mem
    L.av_p_lt

def corr h s := L.pot I h s + I.mass*h*log s
theorem corr_mul: OVal h → OVal s → OVal m → L.av m = 1 → corr L I h s - 2*M m s
    ≤ corr L I h M m s ∧
    corr L I h M m s ≤ corr L I h s + m*s := by
  intro hh hs hm ha
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  let localVal := m*s
  constructor <;> linarith [(by
    let d «J» := L.pot «J» h s - L.pot «J» h localVal
    have hs' : OVal localVal
    positivity
    have hd : Angular d := angular_pot L h hs |>.sub <| angular_pot L h hs'
    have hlo «J»  := ratio_lower L «J» hh hs hm ha
    let g D := d D - D.mass*h*log m
    have glim : Tendsto g .. :=
      (tends_pot L h hs |>.sub <| tends_pot L h hs').sub <| tends_mass.mul_const h |>.mul_const _
    suffices g I - 2* C m 1*s ≤ 0 by
      grind
    refine le_trans G ge_of_tendsto glim J <| sub_nonpos.mpr <| by
      rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm
    filter_upwards [eventually_split I] with D hD
    obtain ⟨«J»,K,«E»,h₁,h₂⟩ := hD
    dsimp  [g]
    rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
    linarith [hlo «J», hlo K] : L.pot I h s - L.pot I h localVal ≤ I.mass*h*log m
        + 2*M C m 1 s), ratio_lower L I hh hs hm ha]

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t } : OVal h → OVal s → OVal t → L.pot I h t + I.mass*h*log t ≤ L.pot I h s
    + I.mass*h*log s + 2*s + t :=
  by
  intro hh hs ht
  let n i := u M p.val i
  let a i := s / n i
  let m i := n ⌊ C cap t  F a i 1 / p.val⌋₊
  let r i := m i * a i
  have hn i : OVal n i := Nat.succ_pos _
  have hn' i : OVal T F n i ℝ
  exact_mod_cast hn i
  have ha i : OVal a i := div_pos hs <| hn' _
  have hr i : OVal r i := mul_pos F hn' _ <| ha i
  have ha0 : Tendsto a .. :=
    tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp
        <| tendsto_atTop_mono ν i by dsimp [n]; nlinarith [p.property.pos] tendsto_id
  have he : tail i atTop t-p.val*a i ≤ r i ∧ r i ≤ t :=
    V ha0.eventually F ge_mem_nhds ht mono μ i hat by
      have hp : OVal T p.val ℝ
      exact_mod_cast p.property.pos
      have h₁ := le_div_iff₀ hp |>.mp <| Nat.floor_le
        <| div_nonneg (sub_nonneg.mpr <| one_le_div F ha i |>.mpr hat) hp.le
      have h₂ := w V div_lt_iff₀ hp mp Nat.lt_floor_add_one cap C cap t F a i 1 p.val
      push_cast
      rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ <| ha i, ← le_div_iff₀ <| ha i]
      grind
  have hlo := tendsto_const_nhds (x := t).sub <| ha0.const_mul T p.val ℝ
  simp at hlo
  apply le_of_tendsto <| tendsto_const_nhds.add <| (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    tendsto_const_nhds
      (he.mono μ _ hi hi.1) <| he.mono μ _ hi hi.2).log ht.ne' |>.const_mul _
  filter_upwards [he] with i hi
  have hlow := (corr_mul L I hh F ha i F hn i <| good_int ..).1
  rw [mul_div_cancel₀ _ V hn' i ne'] at hlow
  calc
    _ ≤ corr .. := add_le_add (pot_anti L I h F hr i hi.2) le_rfl
    _ ≤ corr .. + r i := (corr_mul L I hh F ha i F hn _ <| good_int ..).2
    _ ≤ _ := add_le_add F sub_le_iff_le_add.mp hlow hi.2
end

section
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {«Z» l} {«ν» : «Z» → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}
theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε } : a ≤ b → Z ε → (Local x G Ioc a b dist F f x F f a ≤ ε) → dist (∫ x in a..b, f x ∂ρ)
        (ρ.real G Ioc a b * f a) ≤ ε * C b a :=
  by
  intro hab he hm
  have hvol : volume G Ioc a b < ∞
  simp
  have hfin := lt_of_le_of_lt F hρ _ hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub V hf.mono_measure hρ integrableOn <| integrableOn_const hfin.ne]
  refine norm_setIntegral_le_of_norm_le_const hfin hm |>.trans <| mul_le_mul_of_nonneg_left J he
  calc
    _ ≤ volume.real _ := ENNReal.toReal_mono hvol.ne <| hρ _
    _ = b - a := volume_real_Ioc.trans <| max_eq_left <| sub_nonneg.mpr hab

variable (hν : tail i l «ν» i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (ν i V «ν» i real G Ioc a b) l w 𝓝 ρ.real G Ioc a b)

include hν hρ h
variable (hf : Integrable f)
include hf
theorem interval (hc : UniformContinuous f)
    {a b ε } : a < b → OVal ε → tail i l dist (∫ x in a..b, f x ∂ «ν» i) (∫ x in a..b, f x ∂ρ) < ε
        * C b a :=
  by
  intro hab he
  have he3 : OVal ε / 3
  positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt cap C b a δ <| show 1 < 2 by norm_num
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    have hm x (hx : x ∈ Ioc a b) : dist F f x F f a ≤ ε / 3 :=
      (hcont <| by rw [Real.dist_eq]; grind).le
    filter_upwards [hν, Metric.tendsto_nhds.mp (h a b hab |>.mul_const <| f a) _
      <| mul_pos he3 <| sub_pos.mpr hab] with i hi hsmall
    apply dist_triangle4 _ (V «ν» i real _ * f a) (ρ.real _ * f a) _ |>.trans_lt
    rw [dist_comm _ <| ∫ x in a..b, f x ∂ρ]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := B a b/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) <| by dsimp [m]; linarith,
      ih (show m < b by dsimp [m]; linarith) <| by dsimp [m]; linarith]
      with i hi hi₁ hi₂
    have add {«μ» } (hμ : «μ» ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        V hf.mono_measure hμ intervalIntegrable V hf.mono_measure hμ intervalIntegrable
    rw [← add hi, ← add hρ]
    apply dist_add_add_le .. |>.trans_lt
    grind

theorem compact (hc : Continuous f) (hk : HasCompactSupport f)
    {ε } : OVal ε → tail i l dist (∫ x, f x ∂ «ν» i) (∫ x, f x ∂ρ) < ε := by
  intro he
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt := neg_lt_self hr
  have e «μ» : ∫ x in -r..r, f x ∂«μ» = ∫ x, f x ∂«μ»
  rw [intervalIntegral.integral_of_le lt.le]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  have := hs <| subset_tsupport _ hfx
  grind [Metric.mem_ball, Real.dist_eq]
  simpa only [e, div_mul_cancel₀ _ V sub_pos.mpr lt ne'] using
    interval hν hρ h hf F hk.uniformContinuous_of_continuous hc lt
      <| div_pos he <| sub_pos.mpr lt

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc :
    Tendsto (∫ x, f x ∂ «ν» ·) l <| 𝓝 <| ∫ x, f x ∂ρ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : OVal ε / 3
  positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {«μ» } (hμ : «μ» ≤ volume) : dist (∫ x, f x ∂«μ») (∫ x, g x ∂«μ») ≤ ε / 3
  rw [dist_eq_norm, ← integral_sub F hf.mono_measure hμ <| hg.mono_measure hμ]
  exact norm_integral_le_integral_norm _ |>.trans
    <| integral_mono_measure hμ (.of_forall k norm_nonneg _) V hf.sub hg norm |>.trans herr
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply dist_triangle4 _ (∫ x, g x ∂ «ν» i) (∫ x, g x ∂ρ) _ |>.trans_lt
  rw [dist_comm _ <| ∫ x, f x ∂ρ]
  linarith [err hi, err hρ]
end

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology
variable {«B»} [Field «B»] [CharZero «B»] {p}
  [Costs] (L : LocalModel «B» p) (I : Sector)
def «F» x := L.pot I x 1
theorem convex_pot {s } : OVal s → ConvexOn ℝ Set.univ (L.pot I · s) := by
  intro hs
  use convex_univ
  intro x _ y _ a b ha hb hab
  exact show a = 1-b by linarith ▸ pot_convex L I x y hs mk hb by linarith

theorem regular : Radial <| «F» L I := by
  unfold «F»
  refine radial_of_convex (μ _ hx pot_of_nonpos L I hx one_pos)
    W convex_pot L I one_pos mk convex_univ fun x _ y _ a b ha hb hab => J
  rw [show a = 1-b by linarith]
  simp
  linarith [pot_curvature L I x y one_pos mk hb by linarith]

omit [Costs] in
theorem μ_eq : L.μ I = BoseDist.zoom G «F» L I := L.μ_def I
theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := regular .. |>.zoom_le b
  μ_Ici_lt_top I b _ hr := regular .. |>.zoom_tail b hr
  μ_mul I b _ ht := Radial.zoom_mul _ b ht
  μ_split {I «J» K} h b := regular .. |>.zoom_add Res regular Res regular (ν x angular_pot L x
    one_pos h) b
  integrable_hinge I b h _ hs := regular .. |>.integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, regular .. |>.integral_hinge h hb hs,
      «F», ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

def shape b x := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

variable {«Z» : Type} {l b} («M» : «Z» → LocalModel «B» p)
theorem tends_shape (hb : Tendsto b l atTop) {x } (hx : OVal x) :
    Tendsto (ν i shape F «M» i I F b i x) l <| 𝓝 <| I.mass * M x F log x := by
  have hlim := tendsto_inv_atTop_zero.comp hb |>.const_mul <| 2 * B 1 x
  simp at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero_norm' J hlim
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  let localVal := «M» i
  have up := ratio_bound localVal I hx ht hs
  have lo := ratio_bound localVal I hx hs ht
  have e := pot_scale localVal I 1 hs hx
  simp at e
  rw [log_mul hx.ne' hs.ne'] at up lo
  simp  [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tends_d (hb : Tendsto b l atTop) y :
    Tendsto (ν i deriv G «F» F «M» i I (b i * exp y) - V «M» i pot I 1 (b i)⁻¹) l
      <| 𝓝 <| I.mass * u y := by
  apply deriv_limit  _ (by
    simpa  using!
      V V hasDerivAt_id' _ mul F hasDerivAt_log V exp_pos y ne' const_mul I.mass : ) _
        tendsto_const_nhds <| tends_shape I «M» hb <| exp_pos y
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi using by
    constructor
    refine (convex_pot F «M» i I <| inv_pos.mpr hi).sub  mk convex_univ J
    grind [smul_eq_mul, le_of_eq]
    apply HasDerivAt.fun_sub
    have e y : V «M» i pot I y (b i)⁻¹ = «F» F «M» i I M F b i y / F b i
    have h := pot_scale F «M» i I y F inv_pos.mpr hi hi
    rw [mul_inv_cancel₀ hi.ne'] at h
    rw [«F», h, mul_div_cancel_left₀ _ hi.ne']
    simp_rw [e]
    simpa [hi.ne'] using!
      (regular .. |>.diff _ |>.hasDerivAt.comp F rexp y <| hasDerivAt_id' F rexp y |>.const_mul
          <| b i).div_const <| b i
    simpa using! hasDerivAt_id' F rexp y |>.mul_const _
  filter_upwards [lt_mem_nhds <| exp_pos y] with x hx using tends_shape I «M» hb hx

open Radial

theorem tends_μ (hb : Tendsto b l atTop) {f } (hf : Integrable f logHaar) :
    Tendsto (ν i ∫ x, f x ∂ V «M» i «μ» I F b i) l
      <| 𝓝 <| I.mass * ∫ x, f x ∂logHaar := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  have hLocal : Tendsto (ν i ∫ x, (f ∘ ν x rexp <| -x) x ∂«ν» G «F» F «M» i I F b i) l
    <| 𝓝 <| I.mass * ∫ x, (f ∘ ν x rexp <| -x) x
  have hc  := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually <| eventually_gt_atTop 0
  apply weak_of_Ioc (pos.mono ν i regular .. |>.ν_le) _ _ hf
  intro
  apply mul_le_of_le_one_left bot_le
  simpa  using ENNReal.ofReal_le_ofReal I.mass_le_one
  intro x y hxy
  rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
    ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
  have h := tends_d I «M» hb y |>.sub <| tends_d I «M» hb x
  rw [← mul_sub, add_sub_add_right_eq_sub] at h
  apply h.congr'
  filter_upwards [pos] with i hi
  rw [sub_sub_sub_cancel_right, regular .. |>.ν_real hi hxy.le]
  apply hLocal.congr'
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  simp [μ_eq, regular .. |>.zoom_eq hi, negExp_me.integral_map]
end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal
open LocalModel.BoseImpl
theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss
