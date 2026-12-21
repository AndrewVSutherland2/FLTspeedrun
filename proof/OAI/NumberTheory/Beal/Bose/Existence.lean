module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Bose.SeedTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import OAI.NumberTheory.Beal.Bose.Measure
public import OAI.NumberTheory.Beal.Bose.Gauss
import OAI.NumberTheory.Beal.Bose.Universality
import OAI.Arithmetic

public noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

section

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology

variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}

/-- Elementary branch fee: Vandermonde. -/
private theorem testPrice_vandermonde [NeZero m] (hh : 0 < h) (hs : 0 < s) {f : ∀ i, Fin m → L.R i}
    (hf : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (f i j) - L.lift i (f i k)) = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ testPrice L I f h s := by
  have ht : (Read.tap (up h) (fun _ => id)).UB (request L I f h s)
      (Asymptotic.const (U B) (((Nat.card (Fin m) : ℝ) - 1) * s)) := ub_tap_read_ask etype hf hs.le
  have he := ht.cost
  rwa [cost_tap _ hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le, Nat.card_fin,
    ← sub_le_iff_le_add] at he

private theorem pot_ge_testPrice_add {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s +
      testPrice L I (slotLabel L emb n) h (m*s) ≤ L.pot I h s := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
  choose y hy using fun k : Fin (q p n) => IsAlgClosed.exists_pow_nat_eq (slot A k) hm
  have hyo k : IsOfFinOrder (y k) :=
    (isOfFinOrder_pow.mp (show IsOfFinOrder (y k ^ m) by
      rw [hy]; exact slot_finOrder A k)).resolve_right hm.ne'

  let g i (z : Fin m × Fin (q p n)) := L.red i (x z.1) * L.red i (emb (y z.2))
  have hg : ∀ᶠ i in U B, ∀ z, slotLabel L emb n i z.2 = g i z ^ m := by
    refine eventually_all.mpr fun z => ?_
    filter_upwards [L.eventually_mem_S (hx z.1), eventually_root L emb (hyo z.2)] with i hx' hy'
    unfold g
    rw [slotLabel, mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy', ← map_pow, hy]
  refine le_trans (add_le_add
    (testPrice_vandermonde L I hh hs (f := fun i j => L.red i (x j)) (eventually_sep L hx hxs))
    le_rfl) ?_
  refine le_trans ?_ (testPrice_le L I g h hs)
  refine testPrice_joint hs (by positivity) ?_ (fun i k => L.red i (emb (y k)⁻¹)) ?_
  · simpa [request_congr hg] using request_pow g hs.le m
  · refine eventually_all.mpr fun z => ?_
    filter_upwards [eventually_root L emb (hyo z.2),
      eventually_root L emb (inv_finOrder (hyo z.2))] with i h₁ h₂
    unfold g
    rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
      map_one, red_one, mul_one]

theorem ratio_lower (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ L.pot I h s - L.pot I h (m*s) := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add (tends_slot L I emb hh (by positivity)))
    (fun n => pot_ge_testPrice_add L I emb n hh hs hm ha)

theorem ratio_upper (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    L.pot I h s - L.pot I h (m*s) ≤ I.mass*h*log m + 2*((m-1 : ℝ)*s) := by
  let d J := L.pot J h s - L.pot J h (m*s)
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hd : Angular d := (angular_pot L h hs).sub (angular_pot L h hs')
  have hlo (J) : J.mass*h*log m - (m-1 : ℝ)*s ≤ d J := ratio_lower L J hh hs hm ha
  let g D := d D - D.mass*h*log m
  have glim : Tendsto g atTop (𝓝 (boseCost h s - boseCost h (m*s) - 1*h*log m)) :=
    ((tends_pot L h hs).sub (tends_pot L h hs')).sub ((tends_mass.mul_const h).mul_const _)
  suffices g I - 2*((m-1 : ℝ)*s) ≤ 0 from sub_le_iff_le_add'.mp (sub_nonpos.mp this)
  refine le_trans (ge_of_tendsto glim ?_) (sub_nonpos.mpr (by
    rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm))
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  -- Each complementary sector can contribute a deficit of at most (m-1)s.
  have hg : Angular g := hd.sub (g := fun A => A.mass*h*log m) (by
    intro X Y Z hSplit
    dsimp only
    rw [hSplit.mass, add_mul, add_mul])
  have low (A) : -((m-1 : ℝ)*s) ≤ g A := by
    unfold g
    rw [neg_le_sub_iff_le_add]
    simpa only [add_comm] using sub_le_iff_le_add.mp (hlo A)
  rw [hg h₁, hg h₂, two_mul, sub_eq_add_neg, neg_add, add_left_comm]
  exact add_le_add (low J) (add_le_add le_rfl (low K))

omit [Costs] in
private theorem good_int (k : ℕ) : L.av ((p.val*k+1 : ℕ) : B) = 1 := by
  have hk : L.av (k : B) ≤ 1 := L.av_le_one (natCast_mem L.O _)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _), map_one]
  rw [map_mul, map_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) hk) L.av_p_lt

private def corr (h s : ℝ) := L.pot I h s + I.mass*h*log s

private theorem corr_mul (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h s - 2*(m*s) ≤ corr L I h (m*s) ∧
    corr L I h (m*s) ≤ corr L I h s + m*s := by
  unfold corr
  have small : (m-1 : ℝ)*s ≤ m*s := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hs.le
  rw [log_mul (by positivity) hs.ne', mul_add, ← add_assoc]
  constructor
  · rw [add_sub_right_comm, add_le_add_iff_right, sub_le_iff_le_add, add_assoc,
      ← sub_le_iff_le_add']
    exact (ratio_upper L I hh hs hm ha).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left small zero_le_two))
  · rw [add_right_comm _ _ ((m : ℝ)*s), add_le_add_iff_right, ← sub_le_iff_le_add,
      add_sub_assoc, ← le_sub_iff_add_le']
    exact (sub_le_sub_left small _).trans (ratio_lower L I hh hs hm ha)

omit [Costs] in
private theorem bounds (a t : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    let m := p.val*(⌊(t/a - 1) / p.val⌋₊) + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let b := (t/a - 1) / p.val
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (a := b)
    (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr hat)) hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one b)
  dsimp only
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  -- Consecutive admissible multipliers differ by exactly p.
  rw [add_mul, one_mul, mul_comm] at h₂
  rw [mul_comm] at h₁
  exact ⟨(sub_lt_iff_lt_add.mp h₂).le.trans_eq (add_right_comm ..),
    (le_sub_iff_add_le.mp h₁)⟩

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t : ℝ} (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) :
    L.pot I h t + I.mass*h*log t ≤ L.pot I h s + I.mass*h*log s + 2*s + t := by
  let n (i : ℕ) := p.val*i + 1
  let a i := s / (n i : ℝ)
  let m i := n ⌊(t/a i - 1) / p.val⌋₊
  let r i := (m i : ℝ) * a i
  have hn (i) : 0 < n i := Nat.succ_pos _
  have hn' (i) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have ha (i) : 0 < a i := div_pos hs (hn' _)
  have hr (i) : 0 < r i := mul_pos (hn' _) (ha i)
  have hnTop : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i =>
       (Nat.le_mul_of_pos_left i p.property.pos).trans (Nat.le_succ _)) tendsto_id
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hnTop)
  have he : ∀ᶠ i in atTop, t-p.val*a i ≤ r i ∧ r i ≤ t :=
    (ha0.eventually (ge_mem_nhds ht)).mono fun i => bounds _ _ (ha i)
  have hlo := (tendsto_const_nhds (x := t)).sub (ha0.const_mul (p.val : ℝ))
  rw [mul_zero, sub_zero] at hlo
  have hlim : Tendsto r atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)
  refine le_of_tendsto (tendsto_const_nhds.add ((hlim.log ht.ne').const_mul _)) ?_
  filter_upwards [he] with i hi
  have hlow := (corr_mul L I hh (ha i) (hn i) (good_int L i)).1
  rw [show (n i : ℝ)*a i = s from mul_div_cancel₀ _ (hn' i).ne'] at hlow
  calc
    _ ≤ corr L I h (r i) := add_le_add (pot_anti L I h (hr i) hi.2) le_rfl
    _ ≤ corr L I h (a i) + r i := (corr_mul L I hh (ha i) (hn _) (good_int L _)).2
    _ ≤ _ := add_le_add (sub_le_iff_le_add.mp hlow) hi.2

end

section

open Set Filter Real
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} {l : Filter Z} {ν : Z → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}

private theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have hvol : volume (Ioc a b) < ∞ := by simp
  have hfin := lt_of_le_of_lt (hρ _) hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn (integrableOn_const hfin.ne)]
  simp only [dist_eq_norm] at hm
  refine (norm_setIntegral_le_of_norm_le_const hfin hm).trans (mul_le_mul_of_nonneg_left ?_ he)
  calc
    _ ≤ volume.real (Ioc a b) := ENNReal.toReal_mono hvol.ne (hρ _)
    _ = b - a := volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hab))

variable (hν : ∀ᶠ i in l, ν i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))

include hν hρ h

private theorem interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂(ν i)) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hm (x : ℝ) (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 :=
      (hcont (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        exact (sub_le_sub hx.2 le_rfl).trans_lt hn)).le
    filter_upwards [hν, (Metric.tendsto_nhds.mp ((h a b hab).mul_const (f a))) _
      (mul_pos he3 (sub_pos.mpr hab))] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real (Ioc a b) * f a) (ρ.real (Ioc a b) * f a) _).trans_lt
    rw [dist_comm _ (∫ x in a..b, f x ∂ρ)]
    refine (add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (cell hf hi hab.le he3.le hm) hsmall)
      (cell hf hρ hab.le he3.le hm)).trans_eq ?_
    rw [← add_mul, ← add_mul, add_thirds]
  | succ n ih =>
    let m := (a+b)/2
    -- Both subintervals have half the length.
    have hhalf : (b-a)/2 < 2^n * δ := by
      rwa [div_lt_iff₀ two_pos, mul_right_comm, ← pow_succ]
    have hl : m - a = (b-a)/2 := by
      rw [show m = (a+b)/2 from rfl, div_sub' two_ne_zero, two_mul, add_sub_add_left_eq_sub]
    have hr : b - m = (b-a)/2 := by
      rw [show m = (a+b)/2 from rfl, sub_div' two_ne_zero, mul_two, add_sub_add_right_eq_sub]
    filter_upwards [hν,
      ih (left_lt_add_div_two.mpr hab) (hl.trans_lt hhalf),
      ih (add_div_two_lt_right.mpr hab) (hr.trans_lt hhalf)] with i hi hi₁ hi₂
    have add {μ : Measure ℝ} (hμ : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure hμ).intervalIntegrable (hf.mono_measure hμ).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    exact (add_lt_add hi₁ hi₂).trans_eq (by rw [← mul_add, hl, hr, add_halves])

private theorem compact (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in l, dist (∫ x, f x ∂(ν i)) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt := neg_lt_self hr
  have e (μ : Measure ℝ) : (∫ x in (-r)..r, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [intervalIntegral.integral_of_le lt.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hfx
    have := hs (subset_tsupport _ hfx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    exact hx ⟨this.1, this.2.le⟩
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      (div_pos he (sub_pos.mpr lt))

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂(ν i)) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {μ : Measure ℝ} (hμ : μ ≤ volume) : dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure hμ) (hg.mono_measure hμ)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans herr)
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂(ν i)) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ (∫ x, f x ∂ρ)]
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (err hi) hsmall)
    (err hρ)).trans_eq (add_thirds ε)

end

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

private def F (x : ℝ) := L.pot I x 1

private theorem convex_pot {s : ℝ} (hs : 0 < s) : ConvexOn ℝ Set.univ (fun x => L.pot I x s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [eq_sub_iff_add_eq.mpr hab]
  exact pot_convex L I x y hs ⟨hb, (le_add_of_nonneg_left ha).trans_eq hab⟩

private theorem regular : Radial (F L I) := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [eq_sub_iff_add_eq.mpr hab]
  simp only [smul_eq_mul, mul_sub]
  rw [sub_add_sub_comm, ← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
  exact pot_curvature L I x y one_pos ⟨hb, (le_add_of_nonneg_left ha).trans_eq hab⟩

omit [Costs] in
private theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := by
    rw [μ_eq]; exact (regular L I).zoom_le b
  μ_Ici_lt_top I b _ hr := by
    rw [μ_eq]; exact (regular L I).zoom_tail b hr
  μ_mul I b _ ht := by
    rw [μ_eq]; exact Radial.zoom_mul _ b ht
  μ_split {I J K} h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_add (regular L J) (regular L K) (fun x => angular_pot L x one_pos h) b
  integrable_hinge I b h _ hs := by
    rw [μ_eq]; exact (regular L I).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular L I).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

private def shape (b x : ℝ) := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

private theorem shape_c1 {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  unfold shape
  constructor
  · refine (convex_pot L I (inv_pos.mpr hb)).sub (g := fun y => y * L.pot I 1 b⁻¹) ⟨convex_univ, ?_⟩
    intros
    simp only [smul_eq_mul, add_mul, mul_assoc, le_refl]
  · apply HasDerivAt.fun_sub
    · have e (y) : L.pot I y b⁻¹ = (F L I) (b*y) / b := by
        have h := pot_scale L I y (inv_pos.mpr hb) hb
        rw [mul_inv_cancel₀ hb.ne'] at h
        rw [F, h, mul_div_cancel_left₀ _ hb.ne']
      simp_rw [e]
      simpa [hb.ne'] using!
        (((regular L I).diff _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul b)).div_const b
    · simpa using! (hasDerivAt_id' x).mul_const (L.pot I 1 b⁻¹)

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)

private theorem tends_shape (hb : Tendsto b l atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l (𝓝 (I.mass * (x * log x))) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1+x))
  rw [mul_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  rw [mul_one] at e
  rw [e, log_mul hx.ne' hs.ne'] at up lo
  simp only [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  -- Cancel the common logarithm and bound the two one-sided errors separately.
  rw [mul_add, ← add_assoc, add_assoc _ (2 * _), add_right_comm _ _ (2 * _ + _),
    add_le_add_iff_right] at up lo
  rw [← mul_assoc I.mass, ← sub_add_eq_sub_sub, mul_assoc 2, add_mul, one_mul, mul_add]
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← neg_le_neg_iff, neg_sub, neg_neg]
    refine (sub_le_iff_le_add'.mpr lo).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    exact le_add_of_nonneg_right ht.le
  · rw [add_comm (2 * (b i)⁻¹)]
    refine (sub_le_iff_le_add'.mpr up).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    exact le_add_of_nonneg_right hs.le

private theorem tends_d (hb : Tendsto b l atTop) (y : ℝ) :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      (𝓝 (I.mass * (y + 1))) := by
  have hd : HasDerivAt (fun x => I.mass * (x * log x)) (I.mass * (y+1)) (exp y) := by
    simpa [(exp_pos y).ne'] using!
      ((hasDerivAt_id' _).mul (hasDerivAt_log (exp_pos y).ne')).const_mul I.mass
  refine deriv_limit (f := fun i => shape (M i) I (b i)) ?_ hd ?_ tendsto_const_nhds
    (tends_shape I M hb (exp_pos y))
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi using shape_c1 (M i) I hi _
  · filter_upwards [lt_mem_nhds (exp_pos y)] with x hx using tends_shape I M hb hx

open Radial

private theorem tends_log (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      (𝓝 (I.mass * ∫ x, f x)) := by
  let c := ENNReal.ofReal I.mass
  have hc : c.toReal = I.mass := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually (eventually_gt_atTop 0)
  refine weak_of_Ioc (pos.mono fun i hi => (regular (M i) I).ν_le hi) ?_ ?_ hf
  · intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (by simpa [c] using ENNReal.ofReal_le_ofReal I.mass_le_one)
  · intro x y hxy
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    have h := (tends_d I M hb y).sub (tends_d I M hb x)
    rw [← mul_sub, add_sub_add_right_eq_sub] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, (regular (M i) I).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      (𝓝 (I.mass * ∫ x, f x ∂logHaar)) := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  simp [μ_eq, (regular (M i) I).zoom_eq hi, negExp_me.integral_map]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

theorem univBose [Cone.Costs] : UnivBose := universality

end OAI.NumberTheory.Beal
