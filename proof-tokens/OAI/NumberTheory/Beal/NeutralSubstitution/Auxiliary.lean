-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
import OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Beal.WeightedSum
import OAI.NumberTheory.Beal.Spectral.Basic
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
section
/-! ### Local conditions on rows -/

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
section mean
/-- A function supported at finite places in `S`. -/
def finitePart («S» : Finset <| FinPlace K) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ «S» then f v else 0

lemma finitePart_mean «S» (f : FinPlace K → ℝ) :
    HasMean G finitePart «S» f <| ∑ v ∈ «S», v.place.weight * f v := by
  have hl : Light <| finitePart «S» f
  refine Place.eventually_iff_fin.mpr ?_
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  exact ite_eq_right hv
  use hl
  have hs : Function.HasFiniteSupport ν v v.weight * finitePart «S» f v :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp  [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset ..]
  apply Finset.sum_congr rfl
  intro v hv
  simp [hv]
  exact μ v hv by_contra ν h by
    apply hv
    simp [show v ∉ «S» from h]

/-- A function supported over `P`. -/
def primePart («P» : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ «P» then f v.resPrime else 0

variable (K) in
lemma primePart_mean «P» f :
    HasMean (primePart (K := K) «P» f) <| ∑ p ∈ «P», f p := by
  rw [← Weighted.sum_overPrimes K ..]
  convert finitePart_mean ..
  funext v
  simp [finitePart, primePart]

/-- Large denominator places avoid any exceptional set. -/
lemma denominators_eventually I {«Q» : FinPlace K → Prop} (h : tail v cofinite «Q» v) :
    E «B» Q D «B» ≤ D.lo → Q v v.resPrime ∈ denominators I D → «Q» v := by
  obtain ⟨a, ha⟩ := (eventually_cofinite.mp h |>.image ν v T v.resPrime.val ℝ).bddAbove
  obtain ⟨«B», hB⟩ := denominators_large ..
  use «B»
  intro D hD v hv
  by_contra hq
  exact hB D hD _ hv |>.not_gt <| ha ⟨v, hq, rfl⟩ |>.trans_lt <| lt_add_one _
end mean

section
variable («F» : Flag) (D : Band)
/-- Flag coefficient budgets (in log units). -/
def flagRate (i : Fin 2)  :=
  if i = 0 then D.lo * cap F.w 2 else -D.hi * cap F.w 2
def flagBox : Box K := ⟨μ i j F.mat i j, flagRate «F» D⟩
end

omit [NumberField K] in
lemma flagBox_det «F» D : (flagBox (K := K) «F» D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast («R» := K)) F.det

lemma flagBox_mono {«F» D D' v } {x : Row K} : X flagBox «F» D Contains v x → D' ≤ D →
    X flagBox «F» D' Contains v x :=
  by
  rintro ⟨c, hc, hx⟩ h
  use c, ν i hc i |>.trans <| exp_le_exp.mpr J, hx
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨⟩ := Band.le_iff.mp h
  simp  [flagBox, flagRate]
  split <;> gcongr

section
variable {«F» } {D } {v } {x : Row K} (hx : X flagBox «F» D Contains v x)
include hx
lemma flagBox_bound i : v.abv F x i ≤ exp M D.lo cap F.w 2 := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb j : v.abv (c j * F.mat j i) ≤ exp M D.lo cap F.w 2
  simp
  refine X mul_le_of_le_one_right F v.abv.nonneg _ F v.abv_le_one Res F.mat trans
    <| hc j |>.trans J
  apply exp_le_exp.mpr
  simp only [flagBox, flagRate]
  split
  rfl
  exact mul_le_mul_of_nonneg_right
    (neg_nonpos.mpr D.hi_pos.le |>.trans D.pos.le) <| div_nonneg F.w_nonneg zero_le_two
  rw [Fin.sum_univ_two]
  exact v.isNonarchimedean .. |>.trans <| max_le F hb 0 <| hb 1

lemma flagBox_cross : v.abv F F.cross x ≤ exp (-D.hi * cap F.w 2) := by
  obtain ⟨c, hc, hx⟩ := hx
  exact (by
    have hd := flagBox_det (K := K) «F» D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd : F.cross x = c 1) ▸ hc 1
end

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))
/-- Local permitted row at a denominator place. -/
def Loose (v : FinPlace K) (x : Row K)  :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp M 2 F log v.resPrime.val ∧
    (Q i v.abv F b i ≤ 1) ∧ Q i x i = a * s.L w s.slot φ v i + b i

lemma Loose.bound {v x } {s : Input K} {φ} (hx : Loose s φ v x) i :
    v.abv F x i ≤ exp M 2 F log v.resPrime.val := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine v.isNonarchimedean .. |>.trans <| max_le J <| hb i |>.trans J
  simpa  using X mul_le_of_le_one_right F v.abv.nonneg _ F v.abv_le_one _ trans ha
  exact one_le_exp_iff.mpr <| mul_nonneg zero_le_two V prime_log_pos _ le

lemma eventually_loose_box :
    tail v cofinite ∃ «B» : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ Q x B.Contains v x → Loose s φ v x := by
  obtain ⟨i, hi⟩ : E i T F s.x i K ≠ 0
  by_contra! h
  exact s.x_ne_zero <| funext (Subtype.ext <| h ·)
  filter_upwards [(eventually_all.mpr ν τ Place.eventually_iff_fin.mp
      <| Place.eventually_one <| by rw [s.slot_eq]; exact map_ne_zero _ |>.mpr hi : ∀ᶠ v :
          FinPlace K
        in cofinite, Q τ v.abv G s.L F s.slot τ i = 1)] with v hv
  let «B» : Box K :=
    ⟨![(s.L w s.slot φ v ·), Pi.single C 1 i 1],
      ![2 * log v.resPrime.val, 0]⟩
  refine ⟨«B», J, J, by simp [«B», Box.vol, Fin.sum_univ_two], J⟩
  fin_cases i <;> simpa [Box.UnitDet, Box.det, «B»] using hv _
  intro j
  fin_cases j
  use (v.resPrime.val : K)⁻¹^2
  simp [v.abv_resPrime, «B», two_mul, exp_add, sq, exp_log <| prime_pos _]
  use 1
  simp [«B»]
  rintro x ⟨c, hc, rfl⟩
  refine ⟨_, _, hc 0, J, ν j rfl⟩
  intro j
  by_cases hj : j = 1 - i
  simpa [«B», hj] using hc 1
  simp [«B», hj]

variable («S» : Finset F FinPlace K) (D : Band)
/-- The local requirements on an auxiliary row at a finite place. -/
structure «Local» v x  where
  flag : v ∈ «S» → X flagBox F s.flag v D Contains v x
  integral : v ∉ «S» → v.resPrime ∉ denominators s.band D → Q i v.abv F x i ≤ 1
  loose : v ∉ «S» → Loose s φ v x

/-- The requirements, with discount `d` at infinity. -/
structure Admits d (D : Band) (x : Row K)  where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v F x i ≤ exp (-D.hi * d)
  fin : Q v «Local» s φ «S» D v x

variable {s φ «S» D} in
lemma Admits.restrict {d D' x } (h : Admits s φ «S» d D x)
    (hd : Z d) (hD : D' ≤ D) : Admits s φ «S» d D' x where
  ne := h.ne
  small v i := h.small .. |>.trans <| exp_le_exp.mpr
    <| mul_le_mul_of_nonneg_right F neg_le_neg (Band.le_iff.mp hD).2 hd
  fin v := {
    flag hv := flagBox_mono (h.fin v |>.flag hv) hD
    integral hv hp := h.fin v |>.integral hv (hp <| denominators_anti _ hD ·)
    loose := h.fin v |>.loose }

def denRate : Place K → ℝ := primePart G denominators s.band D ν p 2 * log p.val
lemma denRate_mean : HasMean G denRate s D <| 2 * denLog s.band D := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean ..

def flagTotal  := ∑ v ∈ «S», v.place.weight * cap V s.flag v «w» 2
def flagPart  := finitePart «S» ν v V s.flag v «w» / 2

lemma one_box_bound :
    ∃ «C» «B» ,Q D «B»≤D.lo → Q d «C»-(2*denLog s.band D + C D.lo D.hi*flagTotal s «S»)/2≤-D.hi*d →
      E x Admits s φ «S» d D x := by
  have auxLemma «F» D :
    (flagBox (K := K) «F» D).vol = C D.lo D.hi * cap F.w 2
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]
  obtain ⟨«C», hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨«B», hB⟩ := denominators_eventually s.band <| hns.and <| eventually_loose_box ..
  use «C», «B»
  intro D hD d hd
  have h v :
      E «F» F.UnitDet v ∧ (v ∉ «S» → F.Exact v) ∧
        denRate s D F .fin v + C D.lo D.hi * flagPart s «S» F .fin v ≤ F.vol ∧
        (v ∉ «S» → v.resPrime ∉ denominators s.band D → «F» = Box.std) ∧
        Q x F.Contains v x → «Local» s φ «S» D v x
  simp only [denRate, primePart, flagPart, finitePart]
  by_cases hp : v.resPrime ∈ denominators s.band D
  obtain ⟨hn, «F», hu, he, hv, hl⟩ := hB D hD v hp
  change v ∉ «S» at hn
  use «F», hu, Function.const _ he
  constructor
  simp [hp, hn, hv]
  simp [hp]
  intro x hx
  use (hn · |>.elim), μ _ h h hp |>.elim, k hl _ hx
  by_cases hv : v ∈ «S»
  refine ⟨flagBox F s.flag v D, by simp [Box.UnitDet, flagBox_det], by simp [hv],
    by simp [hv, hp, auxLemma], by simp [hv], μ x hx J⟩
  use Function.const _ hx, (· hv |>.elim), (· hv |>.elim)
  refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, μ x hx J⟩
  have hi := Box.integral_std _ hx
  use (hv · |>.elim), μ _ _ hi, Function.const _ ⟨0, x, by simpa using
      V exp_pos _ le, hi, by simp⟩
  choose «F» hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC «F»
    (hns.and V Weighted.finite_preimage _ eventually_cofinite_notMem |>.mono
      μ v h hs v h.1 h.2)
    hu he (denRate_mean .. |>.add <| finitePart_mean .. |>.const_mul _) hv
    <| by simp [denRate, primePart, flagPart, finitePart]
  use x, hx, μ v i hi .. |>.trans <| exp_le_exp.mpr hd, ν v hl v _ <| hf v

end

section
open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open scoped Topology
/-- The projective row height is the weighted sum of local log sup norms. -/
def rowHeight (x : Row K)  := mean ν v log <| v.abvMax x
lemma rowMean {x : Row K} (hx : x ≠ 0) :
    HasMean (log <| ·.abvMax x) <| rowHeight x := by
  use J
  rfl
  filter_upwards [Place.eventually_abvMax F Set.finite_range _ hx] with v hv
  exact congrArg log hv |>.trans log_one

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {«S» : Finset F FinPlace K}
  {d : ℝ} {D : Band} {x : Row K}

section
variable (hx : Admits s φ «S» d D x)
include hx
/-- Combining bounds at flagged places with the other row bounds. -/
lemma Admits.height_estimate (f : FinPlace K → ℝ) (hf : Local v «S» log F v.place.abvMax x ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.band D + ∑ v ∈ «S», v.place.weight * f v := by
  apply w V rowMean hx.ne le V V hasMean_arch _ add Res denRate_mean add Res finitePart_mean
  rintro (v | v)
  simp only [arch, denRate, primePart, finitePart, Place.isInf_inf, reduceIte, add_zero]
  exact V log_le_iff_le_exp W Place.abvMax_pos _ F Set.finite_range _ hx.ne mpr
    <| Place.abvMax_le _ V exp_pos _ le <| hx.small v
  rw [arch_eq_zero <| by simp, zero_add, finitePart]
  split
  exact hf _ ‹_› |>.trans <| le_add_of_nonneg_left <| by
    rw [denRate, primePart]
    split
    exact mul_nonneg zero_le_two V prime_log_pos _ le
    rfl
  simp
  exact V log_le_iff_le_exp W Place.abvMax_pos _ F Set.finite_range _ hx.ne mpr
    <| Place.abvMax_le _ V exp_pos _ le <| ν i by
      rw [denRate, primePart]
      split
      exact hx.fin v |>.loose (‹_›) |>.bound _
      simpa  using hx.fin v |>.integral (‹_›) ‹_› _

lemma Admits.flag_sup v (hv : v ∈ «S») :
    log F v.place.abvMax x ≤ D.lo * cap V s.flag v «w» 2 :=
  V log_le_iff_le_exp W Place.abvMax_pos _ F Set.finite_range _ hx.ne mpr
    <| Place.abvMax_le _ V exp_pos _ le <| flagBox_bound <| hx.fin v |>.flag hv

lemma Admits.rowHeight_upper (hd : Z d)
    (hden : denLog s.band D ≤ D.lo * s.band.width) :
    rowHeight x ≤ D.lo * B M 2 s.band.width G flagTotal s «S» := by
  apply hx.height_estimate _ hx.flag_sup |>.trans
  rw [mul_add, flagTotal, Finset.mul_sum]
  apply add_le_add
  linarith [mul_nonneg D.hi_pos.le hd]
  exact Finset.sum_le_sum μ _ _ mul_left_comm .. |>.le
end

def signed («F» : Flag) (x : Row K)  :=
  if F.cross x = 0 then -F.w/2 else F.w/2

variable (s φ «S»)

/-- A good band: there is a basis of admissible rows. -/
def HasBasis (d : ℝ) (D : Band)  :=
  ∃ b : Module.Basis F Fin 2 K _, Q i Admits s φ «S» d D <| b i

variable {s φ «S»} in
lemma hasBasis_of_ne {y }: Admits s φ «S» d D x → Admits s φ «S» d D y → rowHeight x ≠ rowHeight y →
    HasBasis s φ «S» d D :=
  by
  intro hx hy hne
  use basisOfLinearIndependentOfCardEqFinrank (by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have hLocal : rowHeight (a • x) = rowHeight x
    rw [← zero_add <| rowHeight x,← V V hasMean_log a add F rowMean hx.ne eq, rowHeight, mean, mean]
    refine finsum_congr ν v congrArg _ J
    rw [← log_mul (v.abv.pos <|
        by rintro rfl; exact hy.ne <| zero_smul ..).ne' X v.abvMax_pos F Set.finite_range _ hx.ne
            ne']
    simp  [Place.abvMax, Pi.smul_apply, smul_eq_mul, map_mul,
      Real.mul_iSup_of_nonneg _]
    exact hne hLocal.symm :
      LinearIndependent K ![x, y]) <| by simp
  intro i
  simp
  fin_cases i
  assumption
  assumption

variable {s φ «S»} in
lemma overlap {y } (hd : Z d) {g } (hg : OVal g) {b } (hb : OVal b)
    (hbg: g+g=b) {t}: Admits s φ «S» d G logBand hb t x → Admits s φ «S» d G logBand hb B t g y →
        rowHeight x ≠ rowHeight y → HasBasis s φ «S» d G logBand hg B t g :=
  by
  intro hx hy hne
  apply hasBasis_of_ne G hx.restrict hd _ G hy.restrict hd _ hne
  all_goals
    simp only [Band.le_iff, logBand_lo, logBand_hi, ← exp_add, exp_le_exp]
    constructor <;> linarith

lemma hasBasis_often : PrimeEstimate.Result → (∀ v ∉ «S», V s.flag v «w» = 0) →
    ∀ᶠ d in 𝓝[<] s.band.width,
      ∃ (g : ℝ) (hg : OVal g) (N : ℕ) (offset : Fin N → ℝ),
        tail t atTop E i HasBasis s φ «S» d <| logBand hg <| t + offset i := by
  intro hpnt hS
  obtain ⟨ρ, hr, «C», hL⟩ : ∃ ρ > s.band.width, E «C» ∀ {d D x}, Admits s φ «S» d D x →
    Z d → denLog s.band D ≤ D.lo * s.band.width →
    D.lo * C B ρ d M 2 s.band.width ≤ S.card * rowHeight x + «C»
  have auxLemma («F» : Flag) (v : FinPlace K) :
    ∃ «C» ≥ 0, ∀ x : Row K, F.cross x ≠ 0 →
      log F v.place.abvMax x ≤
        log w v.abv F.cross x + B F rowHeight x «C» / v.place.weight
  let «C» := log <| ‖F.α 0‖ + ‖F.α 1‖
  use max «C» 0, le_max_right ..
  intro x hx
  have hne : x ≠ 0
  rintro rfl; simp [Flag.cross] at hx
  let g «w» := log F w.abvMax x + arch «w» «C» - log w w.abv F.cross x
  have hg : HasMean g _ :=
    V V rowMean hne add F hasMean_arch «C» sub <| hasMean_log _
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  simpa [g, arch, mul_comm]
    using (by
    rw [← hg.eq]
    refine single_le_finsum _ F hg.light.hasFiniteSupport.mul_right _ ν «w» mul_nonneg
        w.weight_pos.le <| sub_nonneg.mpr J
    rw [log_le_iff_le_exp <| w.abv.pos hx, exp_add, exp_log <| w.abvMax_pos F Set.finite_range _
      hne]
    have hb i := w.le_abvMax F Set.finite_range x i
    cases «w» with
    | fin «u» =>
      rw [arch_eq_zero <| by simp, exp_zero, mul_one]
      exact F.abv_cross_le .. |>.trans <| max_le F hb 0 <| hb 1
    | inf «u» =>
      rw [arch_eq <| by simp, mul_comm .., Flag.cross, sub_eq_add_neg]
      refine Place.inf «u» |>.abv.add_le .. |>.trans
        <| le_trans J <| mul_le_mul_of_nonneg_right F le_exp_log _
          (Place.inf «u» |>.abvMax_pos F Set.finite_range _ hne).le
      rw [map_neg_eq_map, map_mul, map_mul, add_mul]
      have hi i : V Place.inf «u» abv _ = ‖F.α i‖ := u.map_intCast _
      rw [hi, hi]
      exact add_le_add G mul_le_mul_of_nonneg_left F hb 1 F norm_nonneg _
        <| mul_le_mul_of_nonneg_left F hb 0 <| norm_nonneg _ : v.place.weight * g v.place ≤
          rowHeight x+«C» - 0).trans <| by rw [sub_zero]; exact add_le_add le_rfl <| le_max_left ..
  obtain ⟨ρ, hr, hr'⟩ := s.stable
  choose «C» hc hc' using ν v auxLemma F s.flag v v
  use ρ, hr, ∑ v ∈ «S», «C» v
  intro d D x hx hd hden
  let f v := -D.lo * signed F s.flag v x + (rowHeight x + «C» v) / v.place.weight
  have hn : Z rowHeight x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.ne
  exact hasMean_log _ |>.le F rowMean hx.ne ν v log_le_log F v.abv.pos hi
      <| v.le_abvMax F Set.finite_range x i
  have hh := hx.height_estimate f <| by
    intro v hv
    dsimp  [f, signed]
    split
    refine hx.flag_sup v hv |>.trans <| le_add_of_le_of_nonneg (by linarith) J
    exact div_nonneg G add_nonneg hn F hc v v.place.weight_pos.le
    rename_i hne
    refine hc' v x hne |>.trans <| add_le_add_left J _
    apply (V log_le_iff_le_exp F v.abv.pos hne mpr <| flagBox_cross <| hx.fin v |>.flag hv).trans
    exact mul_le_mul_of_nonneg_right F neg_le_neg D.lt.le
      <| div_nonneg V s.flag v w_nonneg zero_le_two
  have hfv v :
      v.place.weight * f v =
        -D.lo * M v.place.weight G signed F s.flag v x + (rowHeight x + «C» v)
  rw [mul_add, mul_div_cancel₀ _ v.place.weight_pos.ne', mul_left_comm]
  simp only [hfv, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left (by
    apply hr' x hx.ne |>.trans
    refine finsum_eq_sum_of_support_subset _ J |>.le
    exact μ v hv by_contra ν h by
      apply hv
      simp [signed, hS v h] : ρ ≤ ∑ v ∈ «S», v.place.weight * signed ..) D.pos.le,
        mul_le_mul_of_nonneg_right D.lt.le hd]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds s.band.width_pos,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds
      <| show 2 * s.band.width - ρ < s.band.width by linarith]
    with d hd hd₀ hd'
  let a := ρ + d - 2 * s.band.width
  obtain ⟨b, hb, hb', had⟩ : ∃ b hb , b < s.band.len ∧
      tail t atTop E x Admits s φ «S» d G logBand hb t x
  have hLocal : ∀ᶠ g in 𝓝[>] 0, ∀ hg : OVal g,
    tail t atTop E x Admits s φ «S» d G logBand hg t x
  obtain ⟨«C», «B», h⟩ := one_box_bound s ..
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    <| (by
    apply ContinuousAt.eventually_lt
    fun_prop
    fun_prop
    simp [Band.width] at hd ⊢
    linarith: tail g F 𝓝 _ 0-B M 2 C cap 1 s.band.lo cap F exp g s.band.hi M C 1 F exp g G
        flagTotal s «S»/2 < -exp g*d).and <| gt_mem_nhds s.band.len_pos]
    with g hg'
  intro hg
  filter_upwards [(tendsto_const_nhds (x := «C») |>.div_atTop tendsto_exp_atTop |>.sub
    <| denLog_limit hpnt s.band hg hg'.2 |>.const_mul 2 |>.add_const
      _ |>.div_const 2).eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually <| eventually_ge_atTop «B»] with t ht hB
  apply h _ hB
  simp
  field_simp at ht
  linarith
  obtain ⟨b, hb, hb'⟩ := (hLocal.and
    <| Ioo_mem_nhdsGT s.band.len_pos).exists
  use b, hb'.1, hb'.2, hb _
  let g := b / 2
  have hg  := half_pos hb
  let U := S.card * B M 2 s.band.width G flagTotal s «S» + |«C»|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U < exp _ * a :=
    (V tendsto_exp_atTop.comp F tendsto_natCast_atTop_atTop.atTop_mul_const hg atTop_mul_const (by
      linarith)
      |>.eventually <| eventually_gt_atTop U).exists
  use g, hg, N, ν i i.val * g + g
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 <| had.and <| by
    filter_upwards [denLog_limit hpnt s.band hb hb' |>.eventually_le_const (by
      simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
      exact one_lt_exp_iff.mpr hb : 1 / s.band.lo - exp b / s.band.hi < s.band.width)] with t ht
    exact V div_le_iff₀' F exp_pos _ mp ht
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht ht'
  let t' (n : ℕ) := t + n * g
  have ht₁ n := ht₀ F t' n <| ht.trans <| le_add_of_nonneg_right <| by positivity
  choose x hx using (ht₁ · |>.1)
  by_contra! hbad
  have heq n (hn : n ≤ N) : rowHeight F x 0 = rowHeight F x n
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (ih <| by omega).trans
    by_contra hne
    have hy := hx <| u n
    rw [(by simp [t', add_mul, add_assoc] : t' _ = t' n + g)] at hy
    apply hbad mk n hn
    simpa  [t', add_assoc] using overlap hd₀.le hg hb F add_halves _ F hx n hy hne
  apply X mul_lt_mul_of_pos_left hN F exp_pos t not_ge
  calc
    _ = (logBand ..).lo * a := by rw [← mul_assoc, ← exp_add]; rfl
    _ ≤ S.card * rowHeight _ + «C» := hL F hx N hd₀.le (ht₁ N).2
    _ ≤ S.card * M (logBand ..).lo B M 2 s.band.width Res flagTotal +
        exp t*|«C»|:= heq N le_rfl ▸ add_le_add (mul_le_mul_of_nonneg_left (hx 0 |>.rowHeight_upper
          hd₀.le (ht₁ 0).2) <| by positivity)
        <| le_abs_self _ |>.trans <| le_mul_of_one_le_left F abs_nonneg _ <| one_le_exp_iff.mpr ht'
    _ = exp t * U := by simp [U, t']; ring
end

/-! ### Choosing auxiliary bands -/

open Spectral
open scoped Topology
variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ)) («S» : Finset F FinPlace K)
/-- Auxiliary bands and rows for discount `d`, covering a period. -/
structure Aux d p m where
  D : Fin m → Band
  cover : Covers p D
  χ : Fin m → Module.Basis F Fin 2 K F Row K
  admits : R i j Admits s φ «S» d F D i <| χ i j

theorem auxiliary : PrimeEstimate.Result → (∀ v ∉ «S», V s.flag v «w» = 0) →
    ∀ᶠ d in 𝓝[<] s.band.width, E z ∃ «C» > 0,
      Q «R» E p «R» ≤ log p.val ∧ ∃ m : ℕ, m ≤ «C» * log p.val ∧
        Q «B» ∃ a : Aux s φ «S» d p m,
          (Q i «B» ≤ V a.D i lo) ∧ Q i V a.D i lo / V a.D i hi = z := by
  intro hpnt hS
  filter_upwards [hasBasis_often s φ «S» hpnt hS] with d hd
  obtain ⟨g, hg, N, f, hf⟩ := hd
  obtain ⟨«C», hC, h⟩ := covering hpnt f hg (ν t HasBasis ..) hf
  use (exp g)⁻¹, «C», hC
  intro «R»
  obtain ⟨p, hp, m, hm, h'⟩ := h «R»
  use p, hp, m, hm
  intro «B»
  obtain ⟨t, ht, hc⟩ := h' «B»
  choose χ hχ using (ht · |>.2)
  use .«mk» _ hc χ hχ, ν i (ht i).1.trans
    <| lt_add_one _ |>.le.trans <| add_one_le_exp _
  intro i
  change exp _ / (exp g * exp _) = _
  field_simp
