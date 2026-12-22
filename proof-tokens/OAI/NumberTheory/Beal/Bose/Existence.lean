-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.Measure
import OAI.NumberTheory.Beal.Bose.Universality

noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
section
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
open Seed Real Topology
variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}
/-- Elementary branch fee: Vandermonde. -/
theorem testPrice_vandermonde [NeZero m] (hh : 0 < h) (hs : 0 < s) {f : ∀ i, Fin m → L.R i}
    (hf : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (f i j) - L.lift i (f i k)) = 1) :
    I.mass*h*log m - (m-1)*s ≤ testPrice L I f h s := by
  have he := (ub_tap_read_ask etype hf hs.le : (Read.tap _ fun _ => id).UB (request L I f h s)
      _).cost
  rwa [cost_tap _ hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le, Nat.card_fin,
    ← sub_le_iff_le_add] at he

theorem pot_ge_testPrice_add {A } [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) n (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1)*s +
      testPrice L I (slotLabel L emb n) h (m*s) ≤ L.pot I h s := by
  have : NeZero m := .mk hm.ne'
  obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
  choose y hy using fun k  => IsAlgClosed.exists_pow_nat_eq (slot A k) hm
  have hyo k  :=
    (isOfFinOrder_pow.mp <| show IsOfFinOrder <| y k ^ m by
      rw [hy]; exact slot_finOrder A k).resolve_right hm.ne'

  let g i (z : Fin m × Fin _) := L.red i (x z.1) * L.red i (emb <| y z.2)
  apply le_trans <| add_le_add
    (testPrice_vandermonde L I hh hs  <| eventually_sep L hx hxs)
    le_rfl
  refine le_trans ?_ <| testPrice_le L I g h hs
  refine testPrice_joint hs (by positivity) ?_ (fun i k => L.red i <| emb (y k)⁻¹) ?_
  simpa [request_congr (by
  apply eventually_all.mpr
  intro z
  filter_upwards [L.eventually_mem_S <| hx z.1, eventually_root L emb <| hyo z.2] with i hx' hy'
  rw [mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy', ← map_pow, hy] : ∀ᶠ i in U
    B, ∀ z, slotLabel .. = g i z ^ m)] using request_pow g hs.le m
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb <| hyo z.2,
    eventually_root L emb <| inv_finOrder <| hyo z.2] with i h₁ h₂
  rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
    map_one, red_one, mul_one]

theorem ratio_lower (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1)*s ≤ L.pot I h s - L.pot I h (m*s) := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add <| tends_slot L I emb hh <| by positivity)
    fun n => pot_ge_testPrice_add L I emb n hh hs hm ha

theorem ratio_upper (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    L.pot I h s - L.pot I h (m*s) ≤ I.mass*h*log m + 2*((m-1)*s) := by
  let d J := L.pot J h s - L.pot J h (m*s)
  have hs' : 0 < m*s
  positivity
  have hd : Angular d := (angular_pot L h hs).sub <| angular_pot L h hs'
  have hlo J  := ratio_lower L J hh hs hm ha
  let g D := d D - D.mass*h*log m
  have glim : Tendsto g .. :=
    ((tends_pot L h hs).sub <| tends_pot L h hs').sub <| (tends_mass.mul_const h).mul_const _
  suffices g I - 2* (m-1)*s ≤ 0 by
    grind
  refine le_trans (ge_of_tendsto glim ?_) <| sub_nonpos.mpr <| by
    rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  dsimp  [g]
  rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
  linarith [hlo J, hlo K]

omit [Costs] in
theorem good_int k : L.av (p.val*k+1 : ) = 1 := by
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    L.ultra.add_eq_right_of_lt <| AbsoluteValue.map_neg _, map_one]
  simp
  exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) <| L.av_le_one <| natCast_mem ..)
    L.av_p_lt

def corr h s := L.pot I h s + I.mass*h*log s
theorem corr_mul (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h s - 2*(m*s) ≤ corr L I h (m*s) ∧
    corr L I h (m*s) ≤ corr L I h s + m*s := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  constructor <;> linarith [ratio_upper L I hh hs hm ha, ratio_lower L I hh hs hm ha]

omit [Costs] in
theorem bounds (a t : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    let m := p.val* ⌊(t/a - 1) / p.val⌋₊ + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ)
  exact_mod_cast p.property.pos
  have h₁ := (le_div_iff₀ hp).mp <| Nat.floor_le 
    <| div_nonneg (sub_nonneg.mpr <| (one_le_div ha).mpr hat) hp.le
  have h₂ := (div_lt_iff₀ hp).mp <| Nat.lt_floor_add_one <| (t/a - 1) / p.val
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  grind

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t } (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) :
    L.pot I h t + I.mass*h*log t ≤ L.pot I h s + I.mass*h*log s + 2*s + t := by
  let n i := p.val*i + 1
  let a i := s / n i
  let m i := n ⌊(t/a i - 1) / p.val⌋₊
  let r i := m i * a i
  have hn i : 0 < n i := Nat.succ_pos _
  have hn' i : 0 < (n i : ℝ)
  exact_mod_cast hn i
  have ha i : 0 < a i := div_pos hs <| hn' _
  have hr i : 0 < r i := mul_pos (hn' _) <| ha i
  have ha0 : Tendsto a .. :=
    tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono  fun i =>
      by dsimp [n]; nlinarith [p.property.pos] tendsto_id
  have he : ∀ᶠ i in atTop, t-p.val*a i ≤ r i ∧ r i ≤ t :=
    (ha0.eventually <| ge_mem_nhds ht).mono fun i => bounds _ _ <| ha i
  have hlo := tendsto_const_nhds (x := t).sub <| ha0.const_mul (p.val : ℝ)
  simp at hlo
  apply le_of_tendsto <| tendsto_const_nhds.add <| ((tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    tendsto_const_nhds
      (he.mono fun _ hi => hi.1) <| he.mono fun _ hi => hi.2).log ht.ne').const_mul _
  filter_upwards [he] with i hi
  have hlow := (corr_mul L I hh (ha i) (hn i) <| good_int ..).1
  rw [mul_div_cancel₀ _ (hn' i).ne'] at hlow
  calc
    _ ≤ corr .. := add_le_add (pot_anti L I h (hr i) hi.2) le_rfl
    _ ≤ corr .. + r i := (corr_mul L I hh (ha i) (hn _) <| good_int ..).2
    _ ≤ _ := add_le_add (sub_le_iff_le_add.mp hlow) hi.2
end

section
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {Z : Type*} {l : Filter Z} {ν : Z → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}
theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε } (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have hvol : volume (Ioc a b) < ∞
  simp
  have hfin := lt_of_le_of_lt (hρ _) hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn <| integrableOn_const hfin.ne]
  refine (norm_setIntegral_le_of_norm_le_const hfin hm).trans <| mul_le_mul_of_nonneg_left ?_ he
  calc
    _ ≤ volume.real _ := ENNReal.toReal_mono hvol.ne <| hρ _
    _ = b - a := volume_real_Ioc.trans <| max_eq_left <| sub_nonneg.mpr hab

variable (hν : ∀ᶠ i in l, ν i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))

include hν hρ h
theorem interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε } (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂ ν i) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have he3 : 0 < ε / 3
  positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) <| show 1 < 2 by norm_num
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    have hm x (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 :=
      (hcont <| by rw [Real.dist_eq]; grind).le
    filter_upwards [hν, Metric.tendsto_nhds.mp ((h a b hab).mul_const <| f a) _
      <| mul_pos he3 <| sub_pos.mpr hab] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real _ * f a) (ρ.real _ * f a) _).trans_lt
    rw [dist_comm _ <| ∫ x in a..b, f x ∂ρ]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := (a+b)/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) <| by dsimp [m]; linarith,
      ih (show m < b by dsimp [m]; linarith) <| by dsimp [m]; linarith]
      with i hi hi₁ hi₂
    have add {μ } (hμ : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure hμ).intervalIntegrable (hf.mono_measure hμ).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    grind

theorem compact (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε } (he : 0 < ε) : ∀ᶠ i in l, dist (∫ x, f x ∂ ν i) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt := neg_lt_self hr
  have e μ : ∫ x in -r..r, f x ∂μ = ∫ x, f x ∂μ
  rw [intervalIntegral.integral_of_le lt.le]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hfx
  have := hs <| subset_tsupport _ hfx
  grind [Metric.mem_ball, Real.dist_eq]
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      <| div_pos he <| sub_pos.mpr lt

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ ν i) l <| 𝓝 <| ∫ x, f x ∂ρ := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : 0 < ε / 3
  positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {μ } (hμ : μ ≤ volume) : dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3
  rw [dist_eq_norm, ← integral_sub (hf.mono_measure hμ) <| hg.mono_measure hμ]
  exact (norm_integral_le_integral_norm _).trans
    <| (integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans herr
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂ ν i) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ <| ∫ x, f x ∂ρ]
  linarith [err hi, err hρ]
end

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable [Costs] (L : LocalModel B p) (I : Sector)
def F x := L.pot I x 1
theorem convex_pot {s } (hs : 0 < s) : ConvexOn ℝ Set.univ fun x => L.pot I x s := by
  use convex_univ
  intro x _ y _ a b ha hb hab
  exact show a = 1-b by linarith ▸ pot_convex L I x y hs ⟨hb, by linarith⟩

theorem regular : Radial <| F L I := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  simp
  linarith [pot_curvature L I x y one_pos ⟨hb, by linarith⟩]

omit [Costs] in
theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I
theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := (regular ..).zoom_le b
  μ_Ici_lt_top I b _ hr := (regular ..).zoom_tail b hr
  μ_mul I b _ ht := Radial.zoom_mul _ b ht
  μ_split {I J K} h b := (regular ..).zoom_add (regular ..) (regular ..) (fun x => angular_pot L x
    one_pos h) b
  integrable_hinge I b h _ hs := (regular ..).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular ..).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

def shape b x := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹
theorem shape_c1 {b } (hb : 0 < b) x :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  constructor
  refine (convex_pot L I <| inv_pos.mpr hb).sub  ⟨convex_univ, ?_⟩
  grind [smul_eq_mul, le_of_eq]
  apply HasDerivAt.fun_sub
  have e y : L.pot I y b⁻¹ = F L I (b*y) / b
  have h := pot_scale L I y (inv_pos.mpr hb) hb
  rw [mul_inv_cancel₀ hb.ne'] at h
  rw [F, h, mul_div_cancel_left₀ _ hb.ne']
  simp_rw [e]
  simpa [hb.ne'] using!
    (((regular ..).diff _).hasDerivAt.comp x <| (hasDerivAt_id' x).const_mul b).div_const b
  simpa using! (hasDerivAt_id' x).mul_const _

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)
theorem tends_shape (hb : Tendsto b l atTop) {x } (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l <| 𝓝 <| I.mass * (x * log x) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul <| 2 * (1+x)
  simp at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero_norm' ?_ hlim
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  simp at e
  rw [log_mul hx.ne' hs.ne'] at up lo
  simp  [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tends_d (hb : Tendsto b l atTop) y :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      <| 𝓝 <| I.mass * (y + 1) := by
  apply deriv_limit  _ (by
    simpa  using!
      ((hasDerivAt_id' _).mul <| hasDerivAt_log (exp_pos y).ne').const_mul I.mass : ) _
        tendsto_const_nhds <| tends_shape I M hb <| exp_pos y
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi using shape_c1 _ I hi _
  filter_upwards [lt_mem_nhds <| exp_pos y] with x hx using tends_shape I M hb hx

open Radial
theorem tends_log (hb : Tendsto b l atTop) {f } (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      <| 𝓝 <| I.mass * ∫ x, f x := by
  have hc  := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually <| eventually_gt_atTop 0
  apply weak_of_Ioc (pos.mono fun i => (regular ..).ν_le) _ _ hf
  intro 
  apply mul_le_of_le_one_left bot_le
  simpa  using ENNReal.ofReal_le_ofReal I.mass_le_one
  intro x y hxy
  rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
    ENNReal.toReal_ofReal <| sub_nonneg.mpr hxy.le]
  have h := (tends_d I M hb y).sub <| tends_d I M hb x
  rw [← mul_sub, add_sub_add_right_eq_sub] at h
  apply h.congr'
  filter_upwards [pos] with i hi
  rw [sub_sub_sub_cancel_right, (regular ..).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f } (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      <| 𝓝 <| I.mass * ∫ x, f x ∂logHaar := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually <| eventually_gt_atTop 0] with i hi
  simp [μ_eq, (regular ..).zoom_eq hi, negExp_me.integral_map]
end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal
open LocalModel.BoseImpl
theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss 

theorem univBose [Cone.Costs] : UnivBose := universality
end OAI.NumberTheory.Beal
