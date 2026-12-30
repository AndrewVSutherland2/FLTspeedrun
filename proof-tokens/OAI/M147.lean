import OAI.M151
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Beal.WindowPrice.Recession
section
open OAI.NumberTheory.Beal
variable {g : Rate} {i j : ℤ} {x y : ℝ}
theorem OAI.NumberTheory.Beal.Rate.rc (g : Rate) (x : ℝ) (h : x ≤ 10^30 := by norm_num) :
    x ≤ g.r 1 := h.trans g.big.le
theorem LE.le.rn {m n : ℕ} (h : m ≤ g.n n) : T m ℝ ≤ g.r n :=
  Nat.cast_le.mpr h R g.cast_n.infer1
theorem LE.le.rf (a : x ≤ g.r i) (h : i ≤ j := by decide) : x ≤ g.r j :=
  a R g.r_strictMono.monotone h
theorem LE.le.ra (a : x ≤ g.r i) (b : y ≤ g.r j) : x+y ≤ g.r (1 + max i j) := by
  rw [g.r_add]
  apply le_trans.infer1 <| mul_le_mul_of_nonneg_right F g.rc 2 By.positivity
  rw [two_mul]
  exact add_le_add (a.rf le_max_left.infer2) (b.rf le_max_right.infer2)
theorem LE.le.rm (a : x ≤ g.r i) (b : y ≤ g.r j) (h : 0 ≤ x := by positivity) :
    x*y ≤ g.r (i+j) := by
  rw [g.r_add]
  exact mul_le_mul_of_nonneg_left b h R mul_le_mul_of_nonneg_right a By.positivity
theorem LE.le.ri (a : g.r i ≤ x) : x⁻¹ ≤ g.r (-i) := by
  rw [g.r_neg]
  exact inv_anti₀ g.r_pos.infer1 a
end
-- Exponential comparisons adapted from OAI.NumberTheory.Beal.Rate.Tactic.
namespace OAI.NumberTheory.Beal.Rate
open Real
section
variable (g : Rate) {x : ℝ}
theorem r_le_exp (hx : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  rw [← log_le_log_iff g.r_pos.infer1 exp_pos.infer1, log_exp, g.log_r]
  apply le_trans.infer1 hx
  exact (V g.rc 10000000000 rm
    (log_le_sub_one_of_pos F g.r_pos 1 R sub_le_self.infer1 zero_le_one)).rf
theorem exp_le_r (hx : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  rw [g.r_neg, ← inv_inv F exp x, Real.exp_neg.infer1.symm]
  exact inv_anti₀ g.r_pos.infer1 <| g.r_le_exp F le_neg.mpr hx
end
end OAI.NumberTheory.Beal.Rate
noncomputable section
open Classical
variable {ι K₁ A₁ K₂ : Type}

local notation "B" => Fin 2
section
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Minkowski.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Auxiliary.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Balance.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
open Topology
section
variable (I D : Band)
def _root_.Band.denominators := Real.primeEstimatePrimes F Real.log J C D.lo I.lo \
  Real.primeEstimatePrimes F Real.log J C D.hi I.hi
def _root_.Band.denLog := ∑ «p» ∈ I.denominators D, Real.log p.val
variable {«p» I D} (h : PrimeEstimate.Result)
lemma _root_.NeutralSubstitution.mem_denominators : «p» ∈ I.denominators D ↔ p.val * I.lo ≤ D.lo ∧
    D.hi < p.val * I.hi := by
  simp [Band.denominators, PrimeEstimate.mem_primes, Real.log_le_log_iff eK NumberTheory.prime_pos F
      D.pos.div_pos I.pos, Real.log_le_log_iff eK NumberTheory.prime_pos F D.hi_pos.div_pos
      I.hi_pos, I.pos.le_div_iff₀, I.hi_pos.le_div_iff₀]
include h
lemma _root_.PrimeEstimate.Result.theta_limit :
    Filter.atTop.Tendsto (ν x L «p» x.log.primeEstimatePrimes F Real.log p.val / x) F 𝓝 1 := by
  let receipt c hc hc' := h.theta
  have : Filter.Tendsto (ν x Real.exp _) .. := Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
    Filter.Tendsto.const_mul_atTop hc <| Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply this.squeeze_zero' By.simp
  filter_upwards [Filter.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually hc'] with x hx h'
  rw [Real.exp_sub, hx.exp_log] at h'
  rwa [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, hx.abs_of_pos, Real.exp_neg, hx.div_le_iff₀,
    mul_comm]
lemma _root_.PrimeEstimate.Result.exists_prime {η} : OVal η → tail x Filter.atTop ∃ «p» :
    Nat.Primes,
    x < Real.log p.val ∧ Real.log p.val < x + η := by
  intro hη
  have := h.theta_limit.comp Real.tendsto_exp_atTop
  filter_upwards [(this.comp <| Filter.tendsto_atTop_add_const_left.infer1 J C η 2
      Filter.tendsto_id).const_mul
      (Real.exp J C η 2) |>.sub this |>.eventually <| lt_mem_nhds <| show 0 < _ * 1 - 1 by
        simp [hη]] with x hx
  by_contra! hn
  have : (B J C η 2 x).exp.log.primeEstimatePrimes = x.exp.log.primeEstimatePrimes
  ext «p»
  simp [PrimeEstimate.mem_primes]
  grind
  simp_all [Real.exp_add, mul_div_assoc', mul_div_mul_left]
omit h in
def _root_.LT.lt.logBand {g : ℝ} : OVal g → ℝ → Band := μ hg t L _ M g.exp t.exp Real.exp_pos.infer1
    G
    lt_mul_of_one_lt_left Real.exp_pos.infer1 F Real.one_lt_exp_iff.mpr hg

variable {g}
omit h in
@[simp] lemma _root_.NeutralSubstitution.logBand_lo (hg : OVal g) t : V hg.logBand t lo =
    t.exp := rfl
omit h in
@[simp] lemma _root_.NeutralSubstitution.logBand_hi (hg : OVal g) t : V hg.logBand t hi =
    g.exp * t.exp := rfl
end
def _root_.Real.neutralSubstitutionClose δ («L» : ℝ) x y := ∃ n : ℤ, |x - y - n * «L»| ≤ δ
def _root_.Nat.Primes.Covers («p» : Nat.Primes) {ι : Type} (D : ι → Band) :=
  J OVal «u» ∃ (i : ι) (n : ℤ), T p.val ℝ ^n * «u» ∈ D i
open NumberField Classical
section
variable [NFld ι]
abbrev _root_.NeutralSubstitution.Row («R» : Type*) := B → «R»
structure _root_.NeutralSubstitution.Box («K» : Type) where
  b : B → NeutralSubstitution.Row «K»
  «w» : B → ℝ
def _root_.NeutralSubstitution.Box.std : NeutralSubstitution.Box ι := mk Res Pi.basisFun 0
variable («B» : NeutralSubstitution.Box ι) (v : FinPlace ι)
def _root_.NeutralSubstitution.Box.det := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0
omit [_] in
def _root_.NeutralSubstitution.Box.vol := S i B.w i
def _root_.NeutralSubstitution.Box.UnitDet := v.abv B.det = 1
def _root_.NeutralSubstitution.Box.Exact := Q i E a v.abv a = Real.exp F B.w i
def _root_.NeutralSubstitution.Box.Contains x :=
  ∃ c : _ → ι, (Q i v.abv F c i ≤ Real.exp F B.w i) ∧ x = S i c i • B.b i
lemma _root_.NeutralSubstitution.Box.unitDet_std : NeutralSubstitution.Box.std.UnitDet
    v := by
      simp [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det,
          NeutralSubstitution.Box.std]
lemma _root_.NeutralSubstitution.Box.vol_std : K (NeutralSubstitution.Box.std :
    NeutralSubstitution.Box ι).vol := by
      simp [NeutralSubstitution.Box.std, NeutralSubstitution.Box.vol]
lemma _root_.NeutralSubstitution.Box.exact_std : NeutralSubstitution.Box.std.Exact v := by
  intro
  use 1
  simp [NeutralSubstitution.Box.std]

attribute [simp] NeutralSubstitution.Box.unitDet_std NeutralSubstitution.Box.vol_std
    NeutralSubstitution.Box.exact_std
lemma _root_.FinPlace.boxTriangle (hd: B.UnitDet v) {«E»}: «E» = v.step.log ∨ «E» = 0 ∧ B.Exact v →
    ∃ l t z, («E» = 0 → «B» = NeutralSubstitution.Box.std → l = 0 ∧ t = 0 ∧ K z) ∧ B.vol ≤ l + t + ν
        «E» ∧ (E a v.abv a = l.exp) ∧ (E a v.abv a = t.exp) ∧ Q x v.abv mk x ≤ l.exp → v.abv C F x 1
            M z mk x ≤ t.exp → B.Contains v x := by
  intro he
  by_cases hs : «E» = 0 ∧ «B» = NeutralSubstitution.Box.std
  obtain ⟨rfl, rfl⟩ := hs
  refine receipt 0 0 receipt 0 By.simp L By.simp mk 1
      by simp mk 1 by simp names x hx hy receipt x J J
  simp_all [NeutralSubstitution.Box.std]
  simpa [NeutralSubstitution.Box.std] using Pi.basisFun .. |>.sum_repr x |>.symm
  have round i : E a v.abv a ≤ Real.exp F B.w i ∧ Real.exp C F B.w i «E» ≤ v.abv a
  rcases he with rfl | ⟨rfl, h⟩
  let receipt n h₁ h₂ := exists_mem_Ico_zpow V B.w i exp_pos v.one_lt_step
  let mk a ha := v.valuation_surjective ι F WithZero.exp n
  rw [← v.abv_eq_step_zpow_iff] at ha
  rw [v.step_pos.ne'.zpow_add_one₀] at h₂
  use a, ha.trans_le h₁
  rw [ha, Real.exp_sub, v.step_pos.exp_log, v.step_pos.div_le_iff₀]
  linarith
  let mk a ha := h i
  grind
  choose «u» hu hl using round
  let a i := «u» i • B.b i
  let := a 0 0 * a 1 1 - a 0 1 * a 1 0
  have hD : Real.exp C B.vol M 2 «E» ≤ v.abv this
  rw [show this = «u» 0 * «u» 1 * B.det by
          simp [this, a, NeutralSubstitution.Box.det]
          ring, map_mul, map_mul, hd, mul_one,
              NeutralSubstitution.Box.vol, Fin.sum_univ_two]
  convert mul_le_mul F hl 0 F hl 1 Real.exp_pos.infer1.le v.abv.nonneg.infer1
  rw [Real.exp_add.infer2.symm]
  grind
  have lift c d (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v <| c • a 0 + d • a 1
  use ν i ![c,d] i * «u» i
  constructor
  intro i
  simp
  exact mul_le_of_le_one_left v.abv.nonneg.infer1 (by fin_cases i <;> assumption) R hu i
  simp [a, SemigroupAction.mul_smul]
  unfold this at hD
  generalize a 0 = x, a 1 = y at hD lift
  wlog hp : v.abv F y 0 ≤ v.abv F x 0 generalizing x y
  refine this y x J (by grind [add_comm]) hp.le_of_not_ge
  rwa [mul_comm mk y, mul_comm F y 1, ← neg_sub <| _ * y 1, AddGroupSeminormClass.map_neg_eq_map]
  have := v.abv.pos_iff.mp <| Real.exp_pos.infer1 R hD
  have h : x 0 ≠ 0
  intro h
  simp_all
  let z := x 1 / x 0
  let t := y 1 - z * y 0
  have : x 0 * t = x 0 * y 1 - x 1 * y 0
  grind
  rw [this.symm, map_mul] at hD
  have := pos_of_mul_pos_right G Trans.trans Real.exp_pos.infer1 hD v.abv.nonneg.infer1
  have hl := v.abv.pos h
  refine ⟨_, _, z, By.tauto, J, mk F x 0 hl.exp_log.symm, mk t this.exp_log.symm, J⟩
  rwa [sub_le_iff_le_add.symm, Real.exp_le_exp.symm, Real.exp_add, hl.exp_log, this.exp_log]
  rw [hl.exp_log, this.exp_log]
  intro r hx hy
  let d := C F r 1 M z mk r / t
  let c := C F r 0 M d mk y / x 0
  have hd' : v.abv d ≤ 1
  rwa [map_div₀, this.div_le_one]
  suffices r = c • x + d • y from this.symm ▸ lift c d (by
    rw [map_div₀, hl.div_le_one, sub_eq_add_neg]
    refine v.isNonarchimedean .. R hx.max_le J
    simpa using mul_le_of_le_one_left v.abv.nonneg.infer1 hd' R hp) hd'
  funext i
  fin_cases i <;> simp <;> grind
end
section
variable [NFld K₁] («F» : Spectral.Flag) (D₃ : Band) (s : Spectral.Input K₁) («φ» : FinPlace K₁ →
    Gal(K₁/ℚ)) («S» : Finset F FinPlace K₁) (D₂) {d₁ D₁ x₁} (x₂ : NeutralSubstitution.Row K₁)
local notation "μ" => FinPlace K₁
def _root_.Finset.finitePart  (f : μ → ℝ) : Place K₁ → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ «S» then f v else 0
lemma _root_.NeutralSubstitution.finitePart_mean  f :
    Real.HasMean F «S».finitePart f L v «S» M v.place.weight F f v := by
  have : Function.Light F «S».finitePart f := Place.eventually_iff_fin.mpr F
      S.finite_toSet.eventually_cofinite_notMem.mono μ _ h h.ite_eq_right
  use this
  have : Function.HasFiniteSupport ν v v.weight * «S».finitePart f v :=
    this.hasFiniteSupport.mul_right.infer1
  rw [Function.gaugeMean, Place.finsum_split this]
  simp [Finset.finitePart]
  rw [finsum_eq_sum_of_support_subset]
  apply rfl.sum_congr
  simp_all
  simp_all
def _root_.Finset.primePart («P» : Finset Nat.Primes) (f : FnR Nat.Primes) : Place K₁ → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ «P» then f v.resPrime else 0
variable (K₁) in
lemma _root_.NeutralSubstitution.primePart_mean «P» f :
    Real.HasMean («P».primePart (K₁ := K₁) f) L «p» «P» F f «p» := by
  rw [← Weighted.sum_overPrimes K₁]
  convert NeutralSubstitution.finitePart_mean ..
  ext
  simp [Finset.finitePart, Finset.primePart]
lemma _root_.Band.denominators_eventually I {«Q» : μ → Prop} (h : tail v Filter.cofinite «Q» v) :
    E «B» Q D «B» ≤ D.lo → Q v v.resPrime ∈ Band.denominators I D → «Q» v := by
  let mk a ha := (h.image ν v T v.resPrime.val ℝ).bddAbove
  use M u a I.hi
  intro D hD v hv
  by_contra
  exact I.hi_pos.le_of_mul_le_mul_right F hD.trans V D.lt.trans F
      NeutralSubstitution.mem_denominators.mp hv le K not_gt ha By.tauto R lt_add_one.infer1
def _root_.Spectral.Flag.flagRate (i : B) :=
  if K i then D₃.lo * names F.w else -D₃.hi * names F.w
def _root_.Band.flagBox : NeutralSubstitution.Box K₁ := ⟨μ i j F.mat i j, «F».flagRate D₃⟩
def _root_.Spectral.Input.Loose v (x : NeutralSubstitution.Row K₁) :=
  ∃ (a : K₁) (b : NeutralSubstitution.Row K₁), v.abv a ≤ Real.exp ν F Real.log v.resPrime.val ∧
    (Q i F w v.abv b i) ∧ Q i x i = a * s.L w s.slot φ v i + b i
structure _root_.Spectral.Input.neutralSubstitutionLocal v x where
  flag : v ∈ «S» → X Band.flagBox F s.flag v D₂ Contains v x
  integral : v ∉ «S» → v.resPrime ∉ Real.cyclicFreq.denominators D₂ → Q i v.abv F x i ≤ 1
  loose : v ∉ «S» → s.Loose φ v x
structure _root_.Spectral.Input.Admits d (D : Band) (x : NeutralSubstitution.Row K₁) where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K₁) i, v F x i ≤ Real.exp (-D.hi * d)
  fin : Q v s.neutralSubstitutionLocal φ «S» D v x
variable {s φ «S» D₂} in
lemma _root_.Spectral.Input.Admits.restrict {d D' x} (h : s.Admits φ «S» d D₂ x)
    (hd : Z d) (hD : D' ≤ D₂) : s.Admits φ «S» d D' x where
  ne := h.ne
  small v i := h.small .. R Real.exp_le_exp.mpr G mul_le_mul_of_nonneg_right w neg_le_neg
      Band.le_iff.mp hD hd
  fin v := {
    flag hv := by
      let receipt c hc hx := h.fin v |>.flag hv
      use c, ν i hc i R Real.exp_le_exp.mpr J, hx
      have := s.flag v |>.w_nonneg.div_nonneg zero_le_two
      obtain ⟨⟩ := Band.le_iff.mp hD
      simp [Band.flagBox, Spectral.Flag.flagRate]
      split <;> gcongr
    integral hv hp := h.fin v |>.integral hv (hp <| (fun D D' h «p» hp =>
        NeutralSubstitution.mem_denominators.mpr ⟨NeutralSubstitution.mem_denominators.mp
        hp |>.1.trans
        w Band.le_iff.mp h, Band.le_iff.mp
        h |>.2.trans_lt F NeutralSubstitution.mem_denominators.mp hp⟩ : Antitone <|
            Band.denominators.infer1) D' D₂ hD v.resPrime ·)
    loose := h.fin v |>.loose}
def _root_.Spectral.Input.denRate : Place K₁ → ℝ := Finset.primePart F
    Real.cyclicFreq.denominators D₂ ν «p» 2 * Real.log p.val
def _root_.Spectral.Input.flagTotal := L v «S» M v.place.weight names V s.flag v «w»
def _root_.Spectral.Input.flagPart := «S».finitePart ν v names V s.flag v «w»
def _root_.NeutralSubstitution.Row.rowHeight := Function.gaugeMean
    ν v Real.log <| v.abvMax x₂
lemma _root_.Ne.rowMean {x : NeutralSubstitution.Row K₁} : tail x → x.rowHeight.HasMean (Real.log <|
    ·.abvMax x) := by
  intro hx
  use J
  rfl
  let mk i hi := Function.ne_iff.mp hx
  filter_upwards [(Filter.eventually_all.mpr ν j by
    by_cases h : K x j
    simp_all
    exact h.eventually_one.mono W h h.le : ∀ᶠ v : Place K₁ in Filter.cofinite, Q j F w v.abv x j),
        hi.eventually_one] with v hv hv'
  have : v.abvMax x = 1 := v.abvMax_le zero_le_one hv K antisymm hv'.symm.le.trans <|
      v.le_abvMax eK Set.finite_range i
  change K _
  simp_all
section
variable (hx : Spectral.Input.Admits s «φ» «S» d₁ D₁ x₁) {s «φ» «S»}
include hx
local notation "names" => Real.log_le_iff_le_exp W Place.abvMax_pos _ eK Set.finite_range hx.ne
lemma _root_.Spectral.Input.Admits.height_estimate (f : μ → ℝ) (hf : J Local v «S» Real.log F
    v.place.abvMax x₁ ≤ f v) : x₁.rowHeight ≤ -D₁.hi * d₁ +
        2 * Real.cyclicFreq.denLog D₁ + L v «S» M
        v.place.weight F f v := by
  rw [Band.denLog, Finset.mul_sum]
  apply hx.ne.rowMean.le F V Real.hasMean_arch.infer1.add Res NeutralSubstitution.primePart_mean add
      Res NeutralSubstitution.finitePart_mean
  rintro (v | v)
  simp only [Place.gaugeArch, Finset.primePart, Finset.finitePart, Place.isInf_inf, add_zero]
  exact names K mpr Place.abvMax_le
      _ Real.exp_pos.infer1.le <| hx.small v
  rw [Real.arch_eq_zero By.simp, Finset.finitePart]
  split
  exact hf.infer1 ‹_› K trans le_add_of_nonneg_left <| by
    rw [Finset.primePart]
    positivity
  exact (names).mpr W Place.abvMax_le _ Real.exp_pos.infer1.le ν i by
      rw [Finset.primePart]
      split
      · let receipt a b receipt ha hb h := hx.fin v |>.loose ‹_›
        rw [h]
        refine v.isNonarchimedean .. R max_le (J) F V hb i trans J
        simp
        exact mul_le_of_le_one_right v.abv.nonneg.infer1 v.abv_le_one.infer1 R ha
        exact Real.one_le_exp_iff.mpr By.positivity
      simpa using hx.fin v |>.integral ‹_› ‹_› _
lemma _root_.Spectral.Input.Admits.flag_sup v : v ∈ «S» → Real.log F v.place.abvMax x₁ ≤ D₁.lo *
    names
    V
    s.flag v «w» := ν hv (names).mpr W Place.abvMax_le _ Real.exp_pos.infer1.le ν i by
  let «F» := s.flag v
  obtain ⟨c, hc, rfl⟩ := hx.fin v |>.flag hv
  have hb j : v.abv (_ * F.mat j i) ≤ _
  simp
  refine mul_le_of_le_one_right v.abv.nonneg.infer1 F v.abv_le_one Res F.mat R V hc j trans J
  apply Real.exp_le_exp.mpr
  simp only [Band.flagBox, Spectral.Flag.flagRate]
  split
  rfl
  exact mul_le_mul_of_nonneg_right F V neg_nonpos.mpr D₁.hi_pos.le trans D₁.pos.le F
      F.w_nonneg.div_nonneg zero_le_two
  rw [Fin.sum_univ_two]
  exact v.isNonarchimedean .. R max_le mk hb <| hb 1
lemma _root_.Spectral.Input.Admits.rowHeight_upper : Z d₁ →
    Real.cyclicFreq.denLog D₁ ≤ D₁.lo * Real.cyclicFreq.width
    →
    x₁.rowHeight ≤ D₁.lo * B M 2 Real.cyclicFreq.width F s.flagTotal «S» := by
  intro hd hden
  apply hx.height_estimate.infer1 hx.flag_sup |>.trans
  grind [Spectral.Input.flagTotal, Finset.mul_sum, D₁.hi_pos.le.mul_nonneg hd]
end
def _root_.NeutralSubstitution.Row.neutralSubstitutionSigned := if K F.cross x₂ then names L F.w
    else names F.w
local notation "k" => Spectral.Input.Admits s φ «S»
local notation "ΣK" => k
structure _root_.Spectral.Input.Aux d «p» m where
  D : Fin m → Band
  cover : Nat.Primes.Covers «p» D
  χ : m.Fin → Module.Basis F Fin 2 K₁ F NeutralSubstitution.Row K₁
  admits : R i j ΣK d F D i <| χ i j
set_option maxHeartbeats 400000 in
theorem _root_.Spectral.Input.neutralSubstitutionAuxiliary :
    PrimeEstimate.Result → (∀ v ∉ «S», K s.flag v |>.«w») →
    ∀ᶠ d in 𝓝[<] Real.cyclicFreq.width, E z ∃ «C» > 0,
      Q «R» E «p» «R» ≤ Real.log p.val ∧ ∃ m : ℕ, m ≤ «C» * Real.log p.val ∧
        Q «B» ∃ a : Spectral.Input.Aux s φ «S» d «p» m,
          (Q i «B» ≤ V a.D i lo) ∧ Q i V a.D i lo / V a.D i hi = z := by
  intro hpnt hS
  have det v D : (Band.flagBox (K₁ := K₁) F s.flag v D).det = 1
  simpa [Band.flagBox, NeutralSubstitution.Box.det, Matrix.det_fin_two] using congrArg (Int.cast
      («R» := K₁)) V s.flag v det
  have loose : tail v Filter.cofinite ∃ «B» : NeutralSubstitution.Box K₁, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * Real.log v.resPrime.val ∧ Q x B.Contains v x → Spectral.Input.Loose s φ v x
  obtain ⟨i, hi⟩ : E i T F s.x i K₁ ≠ 0
  by_contra! h
  exact s.x_ne_zero <| funext J w Subtype.ext h
  filter_upwards [(Filter.eventually_all.mpr ν τ Place.eventually_iff_fin.mp
      <| Not.eventually_one <| by rw [s.slot_eq]; simp_all : ∀ᶠ v :
          (μ)
        in Filter.cofinite, Q τ G w v.abv w s.L s.slot τ i)] with v hv
  let : NeutralSubstitution.Box K₁ := J L ![(s.L w s.slot φ v ·), Pi.single C 1 i 1] ![2 * Real.log
      v.resPrime.val, 0]
  refine ⟨this, J, J, by simp [this, NeutralSubstitution.Box.vol], J⟩
  fin_cases i <;> simpa [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det, this] using
      hv _
  intro j
  fin_cases j
  use (v.resPrime.val : K₁)⁻¹^2
  simp [v.abv_resPrime, this, two_mul, Real.exp_add, sq, Real.exp_log eK NumberTheory.prime_pos]
  use 1
  simp [this]
  rintro x ⟨c, hc, rfl⟩
  refine ⟨_, _, hc 0, J, ν j rfl⟩
  intro j
  simp [this, Pi.single_apply]
  split <;> simp_all [this]
  have mean x : Real.HasMean J S v F Place K₁ w Real.log v.abv x 0 :=
    mk F Place.hasFiniteSupport_log _ Place.product_formula _
  obtain ⟨ρ, hr, «C», hL⟩ : ∃ ρ > Real.cyclicFreq.width,
      E «C» ∀ {d D x}, ΣK d D x → Z d → Band.denLog
      Real.cyclicFreq D ≤ D.lo * Real.cyclicFreq.width →
          D.lo * C B ρ d ν Real.cyclicFreq.width ≤ S.card *
          NeutralSubstitution.Row.rowHeight x + «C»
  have auxLemma («F» : Spectral.Flag) (v : μ) :
    ∃ «C» ≥ 0, ∀ x : NeutralSubstitution.Row K₁, F.cross x ≠ 0 → Real.log F v.place.abvMax x ≤
    Real.log w v.abv F.cross x + B F NeutralSubstitution.Row.rowHeight x «C» / v.place.weight
  let «C» := Real.log B ‖F.α 0‖ ‖F.α 1‖
  use Max.max «C» 0, le_max_right.infer2
  intro x hx
  have hne : x ≠ 0
  rintro rfl
  simp [Spectral.Flag.cross] at hx
  let g «w» := Real.log F w.abvMax x + Place.gaugeArch «w» «C» - Real.log w w.abv F.cross x
  have hg : Real.HasMean g C B F NeutralSubstitution.Row.rowHeight x «C» 0
  apply V V Ne.rowMean hne add F Real.hasMean_arch «C» add
  have h := mean F F.cross x
  exact ⟨h.light.hasFiniteSupport.neg, by
    rw [← h.eq]
    simp [Function.gaugeMean, finsum_neg_distrib]⟩
  rw [sub_le_iff_le_add'.symm, le_div_iff₀ v.place.weight_pos]
  simpa [g, Place.gaugeArch, mul_comm] using (by
    rw [← hg.eq]
    refine single_le_finsum _ F hg.light.hasFiniteSupport.mul_right _ ν «w» mul_nonneg
        w.weight_pos.le <| sub_nonneg.mpr J
    rw [Real.log_le_iff_le_exp <| w.abv.pos hx, Real.exp_add, Real.exp_log G w.abvMax_pos eK
        Set.finite_range hne]
    have hb i := w.le_abvMax F Set.finite_range x i
    cases «w» with
    | fin «u» =>
      rw [Real.arch_eq_zero By.simp, Real.exp_zero, mul_one]
      exact F.abv_cross_le .. |>.trans By.simp_all
    | inf «u» =>
      rw [Place.gaugeArch, if_pos By.simp, mul_comm.infer2, Spectral.Flag.cross, sub_eq_add_neg]
      refine (Place.inf «u» |>.abv.add_le ..).trans G le_trans ?_ G mul_le_mul_of_nonneg_right eK
          Real.le_exp_log X V Place.inf «u» abvMax_pos eK Set.finite_range hne le
      rw [AddGroupSeminormClass.map_neg_eq_map, map_mul, map_mul, add_mul]
      have hi i : V Place.inf «u» abv _ = ‖F.α i‖ := u.map_intCast _
      rw [hi, hi]
      gcongr <;> apply hb : v.place.weight * g v.place ≤
          NeutralSubstitution.Row.rowHeight x+«C» - 0).trans <|
              By.simp
  let receipt ρ hr hr' := s.stable
  choose «C» hc hc' using ν v auxLemma F s.flag v v
  use ρ, hr, ∑ v ∈ «S», «C» v
  intro d D x hx hd hden
  let f v := -D.lo * NeutralSubstitution.Row.neutralSubstitutionSigned F s.flag v x +
      (NeutralSubstitution.Row.rowHeight x + «C» v) / v.place.weight
  have hn : Z x.rowHeight
  let mk i hi := Function.ne_iff.mp hx.ne
  exact mean _ |>.le F Ne.rowMean hx.ne ν v Real.log_le_log F v.abv.pos hi
      <| v.le_abvMax F Set.finite_range x i
  have := hx.height_estimate f <| by
    intro v hv
    dsimp [f, NeutralSubstitution.Row.neutralSubstitutionSigned]
    split
    refine hx.flag_sup v hv |>.trans <| le_add_of_le_of_nonneg By.linarith J
    exact div_nonneg G add_nonneg hn F hc v v.place.weight_pos.le
    rename_i hne
    refine hc' v x hne |>.trans eK w add_le_add_left
    let receipt c hc hx := hx.fin v |>.flag hv
    have he : V s.flag v cross x = c 1
    have := det v D
    simp_all [Spectral.Flag.cross, Band.flagBox, NeutralSubstitution.Box.det]
    grind
    apply (V Real.log_le_iff_le_exp F v.abv.pos hne mpr <| he ▸ hc 1).trans
    exact mul_le_mul_of_nonneg_right F neg_le_neg D.lt.le
      <| div_nonneg V s.flag v w_nonneg zero_le_two
  simp only [f,mul_add, mul_div_cancel₀ _ V Place.weight_pos _ ne',
      mul_left_comm.infer1 L D.lo] at this
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_left (by
    apply hr' x hx.ne |>.trans
    refine finsum_eq_sum_of_support_subset _ J |>.le
    exact μ v hv by_contra ν h by
      apply hv
      simp [hS v h] : ρ ≤ ∑ v ∈ «S», v.place.weight *
          NeutralSubstitution.Row.neutralSubstitutionSigned ..) D.pos.le,
        mul_le_mul_of_nonneg_right D.lt.le hd]
  let I := Real.cyclicFreq
  have den {g} (hg : OVal g) : g
    < I.len → Filter.atTop.Tendsto (ν t Band.denLog I F hg.logBand t / t.exp) F 𝓝 (1 / I.lo - g.exp
    / I.hi)
  intros
  let := g.exp_pos.div_pos I.hi_pos
  have scale {a} (ha : OVal a) : Filter.atTop.Tendsto (ν t L «p» w Real.primeEstimatePrimes Real.log
      M a t.exp F Real.log p.val / Real.exp t) F 𝓝 a
  have := V hpnt.theta_limit.comp F Real.tendsto_exp_atTop.const_mul_atTop ha mul_const a
  grind
  refine Filter.Tendsto.congr' (.of_forall E t) w V scale F one_div_pos.mpr I.pos sub scale this
  dsimp
  rw [Band.denLog, Band.denominators, LT.lt.logBand, X one_div_mul_eq_div I.lo t.exp symm,
      mul_div_right_comm.infer1, Finset.sum_sdiff_eq_sub, sub_div]
  intro «p» hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans G Real.log_le_log F this.mul_pos t.exp_pos G mul_le_mul_of_nonneg_right (by
    rw [I.hi_pos.div_le_div_iff₀ I.pos, one_mul, ← I.pos.le_div_iff₀, Band.exp_len.infer1.symm]
    gcongr) t.exp_pos.le
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds Real.cyclicFreq.width_pos,
    mem_nhdsWithin_of_mem_nhds p lt_mem_nhds show 2 * Real.cyclicFreq.width - ρ <
        Real.cyclicFreq.width by linarith]
    with d hd hd₀ hd'
  let a := ρ + d - 2 * Real.cyclicFreq.width
  have : ∀ᶠ g in 𝓝[>] 0, ∀ hg : OVal g, tail t Filter.atTop E x ΣK d G LT.lt.logBand hg t x
  have hA := S.finite_toSet
  let «E» v := if v ∈ T ↑«S» w Set FinPlace K₁ then v.step.log else 0
  let «C» := Real.log 2 + |Gauge.spanLoss K₁| + Gauge.fieldLoss K₁ +
      «E».away.gaugeMean
  let mk «B» hB := Real.cyclicFreq.denominators_eventually F
      S.finite_toSet.eventually_cofinite_notMem.and loose
  have h D (hD : «B» ≤ D.lo) (hd : «C» -
      names B M 2 F Real.cyclicFreq.denLog D M C D.lo D.hi F s.flagTotal
      «S» ≤ -D.hi * d) : E x ΣK d D x
  have h v : E «F» F.UnitDet v ∧ (v ∉ «S» → F.Exact v) ∧
      Spectral.Input.denRate D F .fin v + C D.lo D.hi * s.flagPart «S» F .fin v ≤ F.vol ∧
      (v ∉ «S» → v.resPrime ∉ Real.cyclicFreq.denominators D → «F» = NeutralSubstitution.Box.std) ∧
      Q x F.Contains v x → Spectral.Input.neutralSubstitutionLocal s ..
  simp [Spectral.Input.denRate, Finset.primePart, Spectral.Input.flagPart, Finset.finitePart]
  by_cases hp : v.resPrime ∈ Real.cyclicFreq.denominators D
  let receipt hn «F» mk hu receipt he hv hl := hB D hD v hp
  change v ∉ «S» at hn
  use «F»
  simp [hp, hn, hv, hu, he]
  intro x hx
  use By.tauto, By.tauto, k hl _ hx
  by_cases hv : v ∈ «S»
  use D.flagBox F s.flag v
  simp [NeutralSubstitution.Box.UnitDet, det, hv, hp]
  simp [NeutralSubstitution.Box.vol, Band.flagBox, Spectral.Flag.flagRate, sub_eq_add_neg, add_mul]
  intro x hx
  use Function.const _ hx, By.tauto, By.tauto
  use NeutralSubstitution.Box.std
  simp [hv, hp]
  intro x hx
  have this i : v.abv F x i ≤ 1
  obtain ⟨c, hc, rfl⟩ := hx
  simpa [NeutralSubstitution.Box.std, Pi.single_apply] using hc i
  use By.tauto, this, Function.const _ ⟨0, x, by
     simpa using V Real.exp_pos _ le, this, By.simp⟩
  choose «F» hu he hf hstd hlocal using h
  have hc : tail v Filter.cofinite «F» v = NeutralSubstitution.Box.std :=
    V S.finite_toSet.eventually_cofinite_notMem.and V Finset.finite_preimage _
    eventually_cofinite_notMem mono By.tauto
  rw [Band.denLog, Finset.mul_sum, Spectral.Input.flagTotal] at hd
  unfold «C» at hd
  choose l t z hs hv hl ht hbox using ν v by
    apply FinPlace.boxTriangle _ v F hu v («E» := «E» v)
    grind
  have h0 := hA.eventually_cofinite_notMem.mono W h h.ite_eq_right |>.and hc |>.mono μ v h hs v h.1
      h.2
  have hl0 := h0.mono W h h.1
  have ht0 := h0.mono W h h.2.1
  have := by
    apply V (NeutralSubstitution.primePart_mean K₁ F Real.cyclicFreq.denominators D ν «p» 2 *
        Real.log
        p.val).add eK (NeutralSubstitution.finitePart_mean ..).const_mul le w V
            hl0.light_away.hasMean.add ht0.light_away.hasMean add (Filter.Eventually.light_away F
                hA.eventually_cofinite_notMem.mono W h h.ite_eq_right).hasMean.const_mul 2
    rintro (v|v)
    simp [Function.away, Finset.primePart, Finset.finitePart]
    exact hf v R hv v
  let L b hb0 hb hb' := ht0.gaugeScaled ht
  by_cases l.away.gaugeMean ≤ t.away.gaugeMean
  use ![0,b], (hb0 <| congrFun · 1)
  swap
  · intro v
    apply hlocal
    apply hbox v
    simp [Real.exp_nonneg]
    simpa using hb v
  intro «w» i
  fin_cases i
  simp [Real.exp_nonneg]
  exact hb' «w» R Real.exp_le_exp.mpr <| by linarith [abs_nonneg <| Gauge.spanLoss K₁,
      one_lt_two.log_pos]
  let L a ha0 ha ha' := hl0.gaugeScaled hl
  let s := names C l.away.gaugeMean t.away.gaugeMean
  let mk c hc := (by
    let a v := z v * a / b
    have ha : tail v Filter.cofinite K a v := h0.mono μ v h By.grind
    have hs := Filter.eventually_cofinite.mp ha
    let mk d hd := IsLocalization.exist_integer_multiples w nonZeroDivisors 𝓞 K₁ hs.toFinset a
    have : T d.val K₁ ≠ 0
    simp
    have den v : ∃ z : 𝓞 K₁, z = d.val * a v
    by_cases h : a v = 0
    simp_all
    exact hd v <| hs.mem_toFinset.mpr h
    choose z hz using den
    have hs := Filter.eventually_cofinite.mp (by
      filter_upwards [Place.eventually_iff_fin.mp this.eventually_one] with v hv
      exact hv.ge : ∀ᶠ v : FinPlace K₁ in Filter.cofinite, 1 ≤ v.abv d.val)
    choose n hn using fun v : μ => exists_pow_lt_of_lt_one F v.abv.pos this
        v.one_lt_step.inv_lt_one_of_one_lt₀
    simp_rw [inv_pow, zpow_natCast.infer2.symm, zpow_neg.infer2.symm] at hn
    obtain ⟨b,hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal _ n (Local v v.prime) (k cap W h
        names e h IsDedekindDomain.HeightOneSpectrum.ext) (z ·)
    use b / d.val
    intro v
    rw [div_sub' this, ← hz, map_div₀, div_le_iff₀ <| v.abv.pos this,one_mul]
    by_cases h : 1 ≤ v.abv d.val
    exact v.abv_le_one C b F z v R h
    simpa using V Res v.mem_pow_iff G hb v F hs.mem_toFinset.mpr h trans_lt F hn v |>.le
    : E c ∀ v : FinPlace K₁, v.abv C c (z v * a / b) ≤ 1)
  let receipt x y receipt hx0 hx receipt hy hx' hy' := (by
    have hs : Z s
    unfold s
    linarith
    let b := integralBasis K₁
    let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 K₁
    let z («u» : FnZ I) := S i T F «u» i ℚ • b i
    have repr «u» i : b.repr F z «u» i = «u» i := b.repr_sum_self _ i
    have int «u» : IsIntegral ℤ <| z «u»
    apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    apply isIntegral_algebraMap.mul
    rw [integralBasis_apply ..]
    exact RingOfIntegers.basis K₁ i |>.prop
    have norm {x r} (h : Q i |_| ≤ r.exp) («w» : InfinitePlace K₁) :
        «w» x ≤ Real.exp B r F Gauge.spanLoss K₁
    rw [Real.exp_add, ← b.sum_repr x]
    apply le_trans (b := S i «w» _) Res «w».1.sum_le
    apply le_trans _ <| mul_le_mul_of_nonneg_left w X le_ciSup V Set.finite_range _ bddAbove «w»
        trans Real.le_exp_log _ V Real.exp_pos _ le
    rw [Finset.mul_sum]
    gcongr
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
    exact mul_le_mul_of_nonneg_right F h i eK «w».1.nonneg
    let := u ⌊s.exp⌋₊
    let v («u» : I → Fin u this) i : ℤ := «u» i
    let f «u» i : ℝ := b.repr M c w z v «u» i
    let g «u» i := Int.fract G f «u» i * this
    let bin «u» i : this.Fin := ⟨⌊g «u» i⌋₊, V Nat.floor_lt By.positivity mpr G
        mul_lt_of_lt_one_left By.positivity Int.fract_lt_one.infer1⟩
    obtain ⟨«u»,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin <| by
      simp
      exact Nat.pow_lt_pow_left this.lt_succ_self Fintype.card_pos.ne'
    refine ⟨z F v «u» - z F v t, z ν i ⌊f «u» i⌋ - ⌊f t i⌋, J, V int _ sub eK int, int _, norm J,
        norm J⟩
    intro h
    apply ne
    funext i
    simpa [repr, v, Fin.ext_iff] using congrArg J F b.repr i <| sub_eq_zero.mp h
    intro
    rw [map_sub, Finsupp.sub_apply, repr, repr]
    push_cast
    apply le_trans _ (by
    simp [this, Real.exp_add, zero_lt_two.exp_log]
    linarith [s.exp_pos.le.floor_le, Real.one_le_exp hs] : this ≤ Real.exp _)
    unfold v
    rw [abs_le]
    norm_cast
    rw [Int.subNatNat_eq_coe]
    omega
    intro i
    simp only [mul_sub, map_sub, Finsupp.sub_apply, repr]
    push_cast
    have h a := V Nat.floor_eq_iff (show Z g a i from By.positivity) mp rfl
    rw [Real.exp_neg, one_div.infer1.symm, s.exp_pos.le_div_iff₀]
    apply X mul_le_mul_of_nonneg_left (by
        simpa [this] using Nat.lt_floor_add_one.infer1 |>.le: Real.exp s
        ≤ this) F abs_nonneg _ trans
    rw [← abs_of_nonneg <| this.cast_nonneg (α := ℝ), abs_mul.infer2.symm]
    convert (by
      rw [abs_sub_le_iff]
      have := congrArg T Nat.cast F FnR ℕ G congrArg Fin.val F e.congrFun i
      constructor <;> linarith [h «u»,h t] : |g «u» i - g t i| ≤ 1)
    unfold g Int.fract
    ring
    : ∃ x y , x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ «w» : InfinitePlace K₁, «w» x ≤ Real.exp (s + Real.log 2 + Gauge.spanLoss K₁)) ∧
      ∀ «w» : InfinitePlace K₁, «w» C M c x y ≤ Real.exp (-s + Gauge.spanLoss K₁))
  let := c*x-y
  use ![a*x, b*this], (ha0.mul_ne_zero hx0 <| congrFun · 0)
  swap
  intro v
  apply hlocal
  have hx := FinPlace.isIntegral_iff.infer1 hx v
  apply hbox
  simp
  exact mul_le_of_le_one_right eK v.abv.nonneg hx R ha v
  let := b*this - z v*M a x
  change v.abv this ≤ _
  rw [show this = b*C M C c J C M F z v a b x y by
    field_simp
    ring, map_mul]
  refine (mul_le_of_le_one_right eK v.abv.nonneg J R hb v)
  rw [sub_eq_add_neg]
  refine v.isNonarchimedean .. R max_le J J
  rw [map_mul]
  exact mul_le_of_le_one_right F v.abv.nonneg _ hx R hc v
  simp
  exact FinPlace.isIntegral_iff y hy v
  · intro «w»
    refine Fin.forall_fin_two.mpr mk J J
    all_goals simp
    apply X w w mul_le_mul ha' «w» hx' «w» eK «w».1.nonneg V Real.exp_pos _ le trans
    swap
    apply X w w mul_le_mul hb' «w» hy' «w» eK «w».1.nonneg V Real.exp_pos _ le trans
    all_goals
      rw [Real.exp_add.infer2.symm, Real.exp_le_exp]
      unfold s
      linarith [le_abs_self <| Gauge.spanLoss K₁, one_lt_two.log_pos]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    <| (by
    apply ContinuousAt.eventually_lt
    fun_prop
    fun_prop
    simp [Band.width] at hd ⊢
    linarith: tail g F 𝓝 _ 0-B M 2 C J C 1 Real.cyclicFreq.lo J
        C F Real.exp g Real.cyclicFreq.hi M C 1 F Real.exp g G
        Spectral.Input.flagTotal s «S»/2 < -Real.exp g*d).and <|
            gt_mem_nhds Real.cyclicFreq.len_pos]
    with g hg'
  intro hg
  filter_upwards [tendsto_const_nhds (x := «C»).div_atTop Real.tendsto_exp_atTop |>.sub F V V X den
      hg hg'.2 const_mul 2 add_const
      _ div_const 2 |>.eventually_le_const hg'.1,
    Real.tendsto_exp_atTop.eventually <| Filter.eventually_ge_atTop «B»] with t ht hB
  apply h _ hB
  simp
  field_simp at ht
  linarith
  let L b had hb hb' := this.and F Ioo_mem_nhdsGT Real.cyclicFreq.len_pos |>.exists
  let g := names b
  have hg := half_pos hb
  let := S.card * B M 2 Real.cyclicFreq.width G Spectral.Input.flagTotal s «S» + |«C»|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, this < Real.exp _ * a :=
    (V Real.tendsto_exp_atTop.comp F tendsto_natCast_atTop_atTop.atTop_mul_const hg atTop_mul_const
        By.linarith
      |>.eventually <| Filter.eventually_gt_atTop this).exists
  let A t := ∃ b : Module.Basis F Fin 2 K₁ _, Q i Spectral.Input.Admits s φ «S» d (F hg.logBand t)
      <| b i
  let f (i : Fin N) := i.val * g + g
  have hf : tail t Filter.atTop E i A B t F f i := by
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 <| V had hb and <| by
      filter_upwards [den hb hb' |>.eventually_le_const (by
        simp only [Band.width, sub_lt_sub_iff_left,
            div_lt_div_iff_of_pos_right Real.cyclicFreq.hi_pos]
        simp_all : 1 / Real.cyclicFreq.lo -
            Real.exp b / Real.cyclicFreq.hi < Real.cyclicFreq.width)] with t ht
      exact V div_le_iff₀' Real.exp_pos.infer1 mp ht
    filter_upwards [Filter.eventually_ge_atTop t₀, Filter.eventually_ge_atTop 0] with t ht ht'
    let t' (n : ℕ) := t + n * g
    have ht₁ n := ht₀ F t' n w ht.trans le_add_of_nonneg_right By.positivity
    choose x hx using J T ht₁
    by_contra! hbad
    have heq n (hn : n ≤ N) : NeutralSubstitution.Row.rowHeight F x 0 =
        NeutralSubstitution.Row.rowHeight F x n
    induction n
    rfl
    rename_i n ih
    apply V ih By.omega trans
    by_contra hne
    apply hbad mk n hn
    · use basisOfLinearIndependentOfCardEqFinrank (by
        rw [LinearIndependent.pair_iff' V hx n ne]
        intro a ha
        apply hne
        rw [← ha]
        symm
        rw [← zero_add V x n rowHeight, ← V V mean a add V hx n ne.rowMean eq,
            NeutralSubstitution.Row.rowHeight, Function.gaugeMean, Function.gaugeMean]
        refine finsum_congr ν v congrArg _ J
        rw [← Real.log_mul V v.abv.pos (by
            rintro rfl; exact hx n.succ |>.ne <| by simpa using ha.symm)
            ne'
            G v.abvMax_pos F
            Set.finite_range _ V hx n ne]
        simp [Place.abvMax, Real.mul_iSup_of_nonneg _]
        : LinearIndependent K₁ ![x n, x n.succ]) <| By.simp
      simp
      constructor
      apply V hx n restrict hd₀.le
      swap
      apply V hx n.succ restrict hd₀.le
      all_goals
        simp [Band.le_iff, t', ← Real.exp_add, g, f]
        constructor <;> linarith
    apply X mul_lt_mul_of_pos_left hN F Real.exp_pos t not_ge
    have h := V hx 0 rowHeight_upper hd₀.le J receipt ht₁ 0
    rw [heq N le_rfl] at h
    have l := hL F hx N hd₀.le J receipt ht₁ N
    simp [t', Real.exp_add] at h l
    unfold this a
    nlinarith [Real.one_le_exp ht', le_abs_self «C», abs_nonneg «C», S.card.cast_nonneg (α := ℝ)]
  clear * - hf hpnt hg
  have mesh {x d} : Z x → OVal d → ∃ n : ℕ, T n ℝ ≤ x/d ∧ |n*d - x|
    ≤ d
  intro hx hd
  have h := V Nat.floor_eq_iff F hx.div_nonneg hd.le mp rfl
  refine receipt _ h.1 J
  rw [hd.le_div_iff₀, hd.div_lt_iff₀] at h
  grind [abs_le]
  have auxLemma «R» {ε} : OVal ε → ∃ «p» : Nat.Primes, «R» ≤ Real.log p.val ∧
        R «B» y ∃ t ≥ «B», A t ∧ Real.neutralSubstitutionClose ε F Real.log p.val t y
  have auxLemma N {ε} : OVal ε → ∃ «P» : Fin N → Nat.Primes, (Q i «R» ≤ Real.log V «P» i val) ∧
    ∃ «T» ≥ 0, ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 «T»,
    Q i Real.neutralSubstitutionClose ε F Real.log V «P» i val x <| y i
  intro hε
  induction N generalizing ε
  use Fin.elim0
  simp
  tauto
  rename_i ih
  let d := ε / 3
  have hd : OVal d
  positivity
  let receipt «P» hP receipt «T» hT hc := ih hd
  let δ := d / u X «T» d
  have hδ : OVal δ
  positivity
  let «L» i := Real.log V «P» i val
  obtain ⟨q, hq, hq'⟩ : ∃ «p» : Nat.Primes, «R» ≤ Real.log p.val ∧ Q i Real.neutralSubstitutionClose
      δ F «L» i F Real.log p.val d
  have hfact i : Fact OVal «L» i := ⟨Nat.prime_log_pos _⟩
  let a i : AddCircle <| «L» i := T 1 ℝ
  obtain ⟨n,hn,⟨«p»,hp,hp'⟩,hR⟩ := ((mapClusterPt_zero_atTop_nsmul a |>.frequently
    («p» := ν x ‖x‖ < δ / 2)
    <| continuous_norm.continuousAt.eventually <| gt_mem_nhds By.simpa).and_eventually
    <| tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := k d).eventually
      <| (hpnt.exists_prime F half_pos hδ).and <| Filter.eventually_ge_atTop «R»).exists
  use «p», hR.trans hp.le
  intro i
  have := norm_le_pi_norm.infer1 i |>.trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at this
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at this
  use round M («L» i)⁻¹ n, By.grind
  let D := Real.log q.val
  have hD : OVal D := Nat.prime_log_pos _
  refine ⟨Fin.cons q «P», J, D + «T»/d*D, By.positivity, J⟩
  simpa [Fin.forall_fin_succ] using And.intro hq hP
  intro y
  obtain ⟨«k», hk⟩ := existsUnique_add_zsmul_mem_Ico hD .. |>.exists
  rw [zsmul_eq_mul, zero_add] at hk
  let t := y 0 + «k» * D
  let receipt x hx hxy := hc ν i y i.succ - t
  let receipt n hn hn' := mesh hx.1 hd
  have := hn.trans <| div_le_div_of_nonneg_right hx.2 hd.le
  use t + n * D, ⟨add_nonneg hk.1 By.positivity,
    add_le_add hk.2.le <| mul_le_mul_of_nonneg_right this hD.le⟩
  simp [Fin.forall_fin_succ, Fin.cons_zero]
  constructor
  use «k» + n
  dsimp [t, D]
  push_cast
  ring_nf
  simpa using hε.le
  intro i
  obtain ⟨j,hj⟩ := hxy i
  obtain ⟨m,hm⟩ := hq' i
  have : n * δ ≤ d
  rw [mul_div_assoc.infer3.symm, div_le_iff₀ By.positivity]
  nlinarith
  use j + n * m
  push_cast
  simp only [abs_le] at hj hm hn' ⊢
  rw [show ε = 3*d by ring]
  constructor <;> nlinarith
  intro hε
  obtain ⟨«P», hP, «T», -, hc⟩ := auxLemma N hε
  by_contra! hbad
  choose «B» y hy using ν i hbad _ <| hP i
  have ht : tail t Filter.atTop Q i «B» i ≤ t + f i
  exact Filter.eventually_all.mpr ν i V Filter.eventually_ge_atTop _ mono μ _ h
      sub_le_iff_le_add.mp h
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp <| hf.and ht
  obtain ⟨x, hx, hxy⟩ := hc ν i y i - f i - t
  obtain ⟨⟨i, this⟩,hb⟩ := ht _ <| le_add_of_nonneg_right hx.1
  apply hy i _ F hb i this
  obtain ⟨«k», hk⟩ := hxy i
  use «k»
  grind only
  let d := g / 8
  have hd : OVal d
  positivity
  use (Real.exp g)⁻¹, u J C 1 d
  constructor
  positivity
  intro «R»
  obtain ⟨«p», hp, hc⟩ := auxLemma Res Max.max hd
  have hL := le_trans le_max_right.infer2 hp
  have hL' := zero_lt_one.trans_le hL
  let := u ⌊Real.log p.val / d⌋₊
  use «p», le_trans le_max_left.infer2 hp, this
  constructor
  rw [add_mul, one_div_mul_eq_div]
  simpa [this] using add_le_add F Nat.floor_le By.positivity hL
  intro «B»
  choose t ht ha ht' using fun i : Fin this => hc «B» <| i.val * d - g/2
  choose χ hχ using ha
  refine ⟨.«mk» (names i hg.logBand t) ?_ χ hχ, ν i ht i R Trans.trans V lt_add_one _ le eK
      Real.add_one_le_exp, J⟩
  swap
  intro i
  change Real.exp _ / (Real.exp g * Real.exp _) = _
  field_simp
  intro «u» hu
  let receipt «k» hk _ := existsUnique_add_zsmul_mem_Ico hL' F Real.log «u» 0
  simp at hk
  obtain ⟨n,hn,hn'⟩ := mesh hk.1 hd
  clear mesh
  let : Fin this := mk n Nat.lt_succ_iff.mpr <| Nat.le_floor <| hn.trans
    <| div_le_div_of_nonneg_right hk.2.le hd.le
  obtain ⟨j,hj⟩ := ht' this
  use this, «k» + j
  have := mul_pos G zpow_pos F NumberTheory.prime_pos «p» B «k» j hu
  simp only [Band.mem_iff, LT.lt.logBand]
  rw [Real.exp_add.infer2.symm, ← Real.le_log_iff_exp_le this, ← Real.log_lt_iff_lt_exp this,
      Real.log_mul X
    zpow_pos F NumberTheory.prime_pos «p» _ ne' hu.ne', Real.log_zpow]
  grind
end
structure _root_.Cone.Env.Signals «K» [NFld «K»] {«X»} (A : Cone.Env «X») («J» : Type) where
  cut : Beal.Cut
  y : «J» → «X» → B → 𝓞 «K»
  typed : Q j A.Typed cut.I <| y j
  t : «J» → ℝ
variable {A : Cone.Env K₁} {«K» : Type}
section
variable [NFld A₁] (Y : A.Signals A₁ «K») (s : Spectral.Input A₁)
def _root_.Cone.Env.Signals.Large := (Q j Real.cyclicFreq.width ≤ Y.t j) ∧
    R j v names V s.flag v «w» ≤ Y.t j
@[simps] def _root_.Cone.Env.Signals.arg : «K» → B → A.Tap A₁ := μ j i L Y.cut (ν a Y.y ..) F V
    Y.typed j post (· i) 0
@[simps] def _root_.Cone.Env.Signals.flagArg : Spectral.Flag → «K» → B → A.Tap A₁ := names «F»
    j i L Y.cut (ν a S «k» _) F V Y.typed j post (S «k» F.mat i «k» * · «k») 0
variable [Fintype «K»]
def _root_.Cone.Env.Signals.taps d := S j S i Real.testTap G Y.arg j i C F Y.t j d
def _root_.Cone.Env.Signals.flagTaps «F» := S j S i Real.testTap W Y.flagArg «F» j i (Y.t j
  + if K i
    then names F.w else -names F.w)
end
variable [NFld «K»]
def _root_.Spectral.Input.Supply (s : Spectral.Input «K») {«X» «J»} [FiniteNE «X»]
    [Fintype «J»] {A : Cone.Env «X»} (Y : A.Signals «K» «J») «T» {κ : ℝ} (hk : OVal κ) δ v := J OVal
    a F a → ∀ («L» : FinPlace.ScaledModel v κ) «W» x, W.Sees («T» + Y.taps 0 |>.scale a |>.read
        «L») x
    → R j τ «L».Feeds «W» Y.cut ⟨τ,
        Real.cyclicFreq.scale κ hk⟩ M a B F Y.t j δ μ i «w» S «k» s.L F s.slot τ
    «k» * Y.y j G x i «w» «k»
def _root_.WindowPrice.System.neutralSubstitutionRule («P» : WindowPrice.System «K») s := ∀ {«X»
  «J»} [FiniteNE «X»] [Fintype «J»] {A : Cone.Env «X»} (Y : A.Signals «K» «J») «T»,
  Y.Large s → T.Pure → ∀ {κ} (hk : OVal κ) {δ}, OVal δ → (tail v Filter.cofinite s.Supply Y «T» hk δ
  v) → R «S» H (Q v tail V s.flag v «w» → v ∈ «S») → Disjoint «S» H → L v «S» M v.place.weight
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» w Y.flagTaps s.flag v) + L v H M
          v.place.weight (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» F Y.taps 0) ≤ P.C.cost B
              «T» F Y.taps
  Real.cyclicFreq.width - P.C.cost B «T» F Y.taps 0 + κ * T.fee
section
def _root_.Band.cooling (I : Band) δ («p» : Nat.Primes) := 2 / M I.lo δ * X F Real.log p.val p.val
variable {I₁ δ₁ «p»}
lemma _root_.LT.lt.cooling_pos : OVal δ₁ → OVal Band.cooling I₁ δ₁ «p» := ν hδ mul_pos w
    zero_lt_two.div_pos I₁.pos.mul_pos hδ G div_pos eK Nat.prime_log_pos eK NumberTheory.prime_pos
structure _root_.Band.Plan I δ («G» : FinPlace «K» → Prop) {m} (D : Fin m → Band) «M» where
  scale : FinPlace «K» → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ I.denominators F D i → «G» v ∧ scale v = Band.cooling I δ v.resPrime
  cost «V» : ∑ v ∈ «V», v.place.weight * scale v ≤ «M»
lemma _root_.PrimeEstimate.Result.cooling_plan (hpnt : PrimeEstimate.Result)
    I (hδ : OVal δ₁) {«G» : FinPlace «K» → Prop} (hG : tail v Filter.cofinite «G» v) :
    ∃ «C» > 0, E «B» ∀ m (D : Fin m → Band), (Q i «B» ≤ V D i lo) → p Nonempty Band.Plan I δ₁ «G» D
        M
        m «C» := by
  obtain ⟨«C», hC, «B», hB⟩ : ∃ «C» rfl, E «B» Q D «B» ≤ D.lo → ∀ «V» : Finset F FinPlace «K», L v
      «V» M v.place.weight μ (v.resPrime ∈ I.denominators D) G I.cooling δ₁ v.resPrime ≤ «C»
  let L «C» hC «B» h := (by
    let mk «B» hB := Filter.eventually_atTop.1 F hpnt.theta_limit.eventually_le_const one_lt_two
    have := I.pos
    have := I.hi_pos
    refine L J C M 2 I.hi I.lo By.positivity M «B» I.lo J u D hD
    apply le_of_mul_le_mul_right.infer1 F D.pos.div_pos I.hi_pos
    calc
      _ ≤ L «p» Res Band.denominators F Real.log p.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro «p» hp
        rw [div_mul_eq_mul_div, div_le_iff₀ <| NumberTheory.prime_pos «p»]
        exact mul_le_mul_of_nonneg_left F I.hi_pos.div_le_iff₀.mpr V D.lt.trans F
            NeutralSubstitution.mem_denominators.mp hp le F Nat.prime_log_pos «p»
      _ ≤ _ := Trans.trans (Finset.sdiff_subset.sum_le_sum_of_subset_of_nonneg ν «p»
          cap Nat.prime_log_pos «p») F w div_le_iff₀ D.pos.div_pos I.pos w eK hB
              I.pos.le_div_iff₀.mpr hD
      p _ := by
          field_simp : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo → ∑ «p» ∈ Band.denominators I D, Real.log
          p.val / p.val ≤ «C»)
  have := zero_lt_two.div_pos F I.pos.mul_pos hδ
  refine receipt _ (this.mul_pos hC) mk «B» names D hD «V» J
  refine NeutralSubstitution.finitePart_mean .. |>.le W NeutralSubstitution.primePart_mean «K» F
      I.denominators D F I.cooling δ₁ J |>.trans J
  rintro (v | v)
  rfl
  grind [Finset.finitePart, Finset.primePart, LT.lt.cooling_pos]
  simp_all [Band.cooling, ← Finset.mul_sum]
  let mk A hA := I.denominators_eventually hG
  let mk pmin hpmin := Filter.eventually_atTop.mp
    <| Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _ K eventually_le_const show 2 /
        M I.lo δ₁ * 0 < 1 by simp
  use «C», hC, Max.max «B» <| Max.max A M pmin I.hi
  intro m D hD
  let hit (v : FinPlace «K») := E i v.resPrime ∈ I.denominators F D i
  refine .intro ⟨ν v μ F hit v G I.cooling δ₁ v.resPrime, J, J, J⟩
  intro
  split
  · next hv =>
    use hδ.cooling_pos.le, hpmin.infer1 <| by
      let mk i hi := hv
      exact I.hi_pos.le_of_mul_le_mul_right <|
          le_trans By.grind V V D i lt.trans F NeutralSubstitution.mem_denominators.mp hi le
  simp
  intro v i hi
  constructor
  grind
  apply ite_eq_left
  grind
  intro «V»
  have := Finset.sum_le_sum μ i (_ : i ∈ Finset.univ) hB F D i By.grind «V»
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans (Finset.sum_le_sum Local v J) this
  rw [Finset.mul_sum.infer3.symm]
  apply mul_le_mul_of_nonneg_left.infer1 v.place.weight_pos.le
  split
  · next hv =>
    let mk i hi := hv
    apply le_trans.infer1 w (Finset.single_le_sum cap ite_nonneg hδ.cooling_pos.le
        le_rfl)
        Finset.mem_univ i
    grind
  grind [Finset.sum_nonneg]
end
structure _root_.NeutralSubstitution.Cleared (x : NeutralSubstitution.Row «K») where
  d : 𝓞 «K»
  ne : d ≠ 0
  num : NeutralSubstitution.Row <| 𝓞 «K»
  eqn i : num i = d * x i
def _root_.NeutralSubstitution.Row.clearRow (x : NeutralSubstitution.Row «K») := Classical.choice
    (by
  let mk d hd := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 «K» x
  choose n hn using hd
  exact L d nonZeroDivisors.coe_ne_zero.infer1 n hn : Nonempty <| NeutralSubstitution.Cleared x)
variable (Y : A.Signals «K» K₂) {s : Spectral.Input «K»} {«φ» «S» d «p» m} (a : s.Aux «φ» «S» d «p»
    m) {κ : ℝ}
def _root_.Cone.Env.Signals.rowWin (j: K₂) (σ: Gal(«K» / ℚ)) (χ: NeutralSubstitution.Row «K») (τ:
    ℝ): Z τ → A.Win «K»:= .«mk» Y.cut (ν a S i _) (V Y.typed j post ν v
    S i χ.clearRow.num i * σ • v i) _ χ.clearRow.ne τ
def _root_.Cone.Env.Signals.auxWin (hd : Z d) i «k» j σ :=
  Y.rowWin j σ G a.χ i «k» M _ d <| mul_nonneg V a.D i hi_pos.le hd
variable [Fintype K₂] (n : FnR ι) (hn : Q v Z n v)
def _root_.Cone.Env.Signals.star hd (hκ : OVal κ) :=
  S i S «k» S j S σ Real.testWin (Y.auxWin a hd i «k» j σ) G V a.D i scale κ hκ F Y.t j
def _root_.Function.neutralSubstitutionCharge «S» H «C» := 2 + L v «S» F n v + L v H F n v + «C»
include hn
end
variable {q : ℕ}
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«K»} [NFld «K»] [Fintype ι] {v : FinPlace «K»} {κ} {«L» : v.ScaledModel κ} {«W» :
    «L».series.World} («P» : Nat.Packet «K» q ι) {x slots s h}
theorem _root_.Nat.Packet.sees_taps {x m «B» h} : W.Sees (P.taps «B» h m |>.read «L») x ↔
    W.Assigns
    P.env x ∧ R a i W.HasTapMod P.angle.cut F h a m μ «k» «w» P.row F «B» a i <| x «k» «w» := by
  simp +contextual [Nat.Packet.taps, Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.tap,
      Cone.Env.Tap.sees_read, Nat.Packet.rowTap]
theorem _root_.Nat.Packet.sees_markers_iff : W.Sees (P.markers slots h |>.read «L») x ↔ W.Assigns
    P.env x ∧ Q a J Local s F slots a W.Sees (P.marker a s h |>.read «L») x := by
  rw [Nat.Packet.markers, Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup]
  refine and_congr_right ν hx forall_congr' ν a J
  induction slots a using Multiset.induction_on <;> simp_all
theorem _root_.Nat.Packet.read_marker («L» : v.ScaledModel κ) a s h : (P.marker a s h).read «L» =
    Finset.univ.sup ν b Finset.univ.sup ν i P.markerWin a s b i |>.read «L» F P.angle.leaf s.band h
    0:= by
  simp [Nat.Packet.marker, rfl.slope_one («w»
      := P.markerWin ..)]
theorem _root_.Nat.Packet.sees_marker : W.Sees F (P.marker slots s h).read «L» x ↔ W.Assigns P.env
    x ∧ R
    b
    i «L».RealizesProfile «W» w Cone.Sector.cutFull P.angle.side b G V P.angle.leaf s.band up 0 h
    μ «k» «w» s.σ⁻¹ • P.sig slots b i G x «k» «w» := by
  rw [P.read_marker, Ultrafilter.Series.World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp [Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read, hx, Band.lid_zero]
  rfl
theorem _root_.Nat.Packet.sees_markers : W.Sees (P.markers slots h |>.read «L») x ↔ W.Assigns P.env
    x
    ∧ Q a J Local s F slots a Q b Q i «L».RealizesProfile «W» w Cone.Sector.cutFull P.angle.side b
    (P.angle.leaf s.band |>.up 0 h) μ «k» «w» s.σ⁻¹ • P.sig a b i G x «k» «w» := by
  simp +contextual [P.sees_markers_iff, P.sees_marker]
end
variable {«u» : Ultrafilter ι} {L₁ : «u».Series} [NFld K₂] {v₁ : FinPlace K₂} {s₁ : Spectral.Input
    K₂}
section
-- From OAI/NumberTheory/Beal/Calibration/TaperRamp.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperCollect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperThermal.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Real.ramp (H : ℝ) (i : Fin q) := H - H / q * i.val
variable (a₂ : Angle) (H) (i : Fin q)
def _root_.Angle.top₁ := names B a₂.η * B H F H.ramp i
def _root_.Angle.top₂ := names B a₂.η * Real.ramp H i
variable (a : Angle) (D : Band) {«X» : TyOn ι} [FiniteNE.Each «X»] {A :
    Cone.Env.Each «X»} {J₁ H} {«R» : J₁ → Ultrafilter.Series.Read L₁ A} {e : FnR J₁} {«T»}
def _root_.Angle.taperCharge e H «M» (i : q.Fin) :=
  e * 2 * V a.leaf D len * Max.max C G Real.ramp H i «M» 0
def _root_.Angle.taperRebate e H d (i : q.Fin) := e * D.len * C B G a.top₁ H i G a.top₂ H i ν d
def _root_.Angle.waste e H «M» (q : ℕ) :=
  e * B M D.len (names X H q + μ «M» / H + ν a.η * H) M M 6 a.η H
theorem _root_.LT.lt.ramp_le (h : OVal H) (i : q.Fin) : Real.ramp H i ≤ H := by
  apply sub_le_self
  positivity
theorem _root_.Angle.tops (h : OVal H) (i : q.Fin) :
    Z a.top₂ H i ∧ a.top₂ H i ≤ a.top₁ H i ∧ Angle.top₁ a H i ≤ H := by
  have : Z H.ramp i
  simp [Real.ramp]
  have := i.pos
  field_simp
  gcongr
  omega
  have := h.ramp_le i
  have := a.small
  have := a.pos
  unfold Angle.top₁ Angle.top₂
  constructor <;> [nlinarith;constructor <;> nlinarith]
def _root_.Real.quad (H : ℝ) «M» z := names M z C H z + Max.max C «M» z 0 ^ 2
theorem _root_.Spectral.Input.Taper.collect' {s : Finset J₁} (h : J Local j s V «R» j UB «T» w
    «u».asymptoticConst e j) :
    s.sup «R» |>.UB «T» <| Ultrafilter.asymptoticConst «u» <| s.sum e := by
  simpa using Ultrafilter.Series.Read.ub_finset_sup h |>.mono le_rfl <| Finset.sup_le cap le_rfl
variable [Fintype J₁] {«L» : v₁.ScaledModel H} {a₁ D₁ H₁ N} [NeZero N] («J» : «L».TaperPack a₁ D₁
    H₁ N) (i₁ : Fin q) [Fintype K₁] («S» : s₁.State q K₁) {v₂ : FinPlace K₂} {κ}
theorem _root_.Spectral.Input.Taper.last_rebate j (h : Q i V «R» i UB «T» w
    «u».asymptoticConst e i)
    (h' : Q «S» «T» ≤ «S» → (∀ i ≠ j , «R» i ≤ «S») →
      V «R» j UB «S» p «u».asymptoticConst e j - H) :
    Finset.univ.sup «R» |>.UB «T» <| Ultrafilter.asymptoticConst «u» <| S i e i - H := by

  let := Finset.univ.erase j
  rw [show Finset.univ = Insert.insert j this by grind,
    Finset.sup_insert, Finset.sum_insert By.grind, add_sub_right_comm, map_add]
  apply X V (h'.infer1 le_sup_left μ i hi le_sup_of_le_right p Finset.le_sup by
     grind).sup_right _ mono le_rfl F le_rfl.sup_le le_sup_right trans
  simpa using (Spectral.Input.Taper.collect' Local i h i).sup_left «T»
open NumberField
structure _root_.Spectral.Input.taperAux (s : Spectral.Input K₂) (v : FinPlace K₂) y where
  unram : v.abv F discr K₂ = 1
  simple : Real.cyclicFreq.hi ≤ v.resPrime.val * Real.cyclicFreq.lo
  large : Real.cyclicFreq.hi ≤ Real.log v.resPrime.val
  unit : G w v.abv s.x y
def _root_.FinPlace.ScaledModel.TaperPack.taperPiece τ := J.jet τ G a₁.top₁ H₁ i₁ G a₁.top₂ H₁ i₁
def _root_.FinPlace.ScaledModel.TaperPack.crop d := Finset.univ.sup' Finset.univ_nonempty F
  «J».taperPiece i₁ ⊔ Plane.probeTap F Real.coneUp d
theorem _root_.FinPlace.ScaledModel.TaperPack.piece_le (h : OVal H₁) (i : q.Fin) τ :
    «J».taperPiece i τ ≤ H₁.coneUp.probeTap := by
  let receipt h₁ h₂ h₃ := a₁.tops h i
  exact J.ceil τ h₁ h₂ h₃ R Cone.Sector.Probe.tap_mono By.simp_all
open BigOperators
variable (L₂ : v₂.ScaledModel κ) (j : K₁ × q.Fin) (τ b)
open Matrix
def _root_.Spectral.Input.taperPacket (s : Spectral.Input K₂) : K₁ → Gal(K₂/ℚ) → K₁ ×
    s.m.calibrationLetter := μ x τ fee x F .inl w .inl s.slot τ
def _root_.Spectral.Input.Taper.signal (z : S.P.Assign) :=
  let := s₁.taperPacket j.1 τ
  S.P.stage.M *ᵥ V S.P.leaf this sig G z this b <| j.2
def _root_.Spectral.Input.State.tintWin := Cone.Env.Win.marker.infer1 (ν z _ •
  Spectral.Input.Taper.signal ..) F X S.P.typed_proj G s₁.taperPacket j.1 τ b post ν x τ⁻¹ •
  (S.P.stage.M *ᵥ _) j.2
def _root_.Spectral.Input.State.taperTint H := Finset.univ.sup ν j Finset.univ.sup ν τ
  Finset.univ.sup ν b «S».tintWin j τ b |>.read L₂ F S.P.angle.leaf S.band G Real.ramp H j.2 0
variable {L₂ : v₂.ScaledModel κ} {H₂ N₁} [NeZero N₁] (J₂ : L₂.TaperPack «S».P.angle «S».band H₂ N₁)
    {«W» : L₂.series.World} {z} (h : OVal H₂) (hδ : T v₂.resPrime.val F 𝓞 K₂ ∣ «S».P.stage.δ) (ht :
        «W».Sees G «S».taperTint L₂ H₂ z) {U t}
include h hδ ht
def _root_.Spectral.Input.endpoint (s₁ : Spectral.Input K₂) : B → s₁.m.calibrationLetter :=
    names y .inl .inr
local notation "ΣK" => S.resp G s₁.actPure U t
theorem _root_.Spectral.Input.State.harvest j {y} (hv : s₁.taperAux v₂ y) {d}
    (floor : W.HasTapMod S.P.angle.cut d 0 μ n «w» ΣK j G z n «w» F s₁.endpoint y)
    (reserve : ∀ i ≠ s₁.endpoint y , W.HasTapMod S.P.angle.cut H₂ N₁ μ n «w» ΣK j G z n «w» i) :
    W.HasResidue G X J₂.crop j.2 d focus S.P.angle.all 0 μ n «w» ΣK j G z n
        «w» F s₁.endpoint y := by
  simp [S.resp_pure] at floor ⊢
  rw [Ultrafilter.Series.World.HasResidue, FinPlace.ScaledModel.TaperPack.crop, V
      Cone.Sector.Probe.focus_sup S.P.angle.mid_le,
    Finset.apply_sup'_eq_sup'_comp.infer1 (Cone.Sector.Probe.focus · ..) μ «P» «Q» «P».focus_sup «Q»
        0
        S.P.angle.mid_le, Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_sup']
  refine mk J floor.hasResidue_exact le_rfl
  intro τ _
  let localVal := s₁.slot τ
  let receipt ha hb hc := S.P.angle.tops h j.2
  unfold FinPlace.ScaledModel.TaperPack.taperPiece
  dsimp
  rw [← J₂.unit τ G s₁.L localVal y (by
    rw [s₁.slot_eq]
    simpa using hv.unit) ha hb hc, ← V Cone.Sector.Probe.pull_focus S.P.angle.mid_le,
        Ultrafilter.Series.World.has_pull]
  use Ultrafilter.Series.World.has_tap.mpr mk floor.typed.map.infer1 floor.floor.map.infer1
  let x i n «w» := S.X j G z n «w» i
  have: W.HasTapMod S.P.angle.cut H₂ N₁ μ n «w» S.X j G z n «w» F .inl localVal - s₁.L
      localVal y * S.X j G z n «w» F .inr y
  have := reserve w .inl .inl localVal <| by simp [Spectral.Input.endpoint]
  simp [S.resp_pure, Spectral.Input.cipherVal] at this
  refine this.add (by
    apply Ultrafilter.Series.World.hasTapMod_pointwise_sum
    intro l hl
    have := reserve w .inl .inr l <| by grind [Spectral.Input.endpoint]
    simp [S.resp_pure] at this
    apply this.mul_left: W.HasTapMod S.P.angle.cut H₂ N₁ μ n «w» ∑ l ∈ Finset.univ.erase y,s₁.L
        localVal l * S.X ..) K congr .of_forall ν n funext ν «w» J
  simp
  have hx : W.HasResidue Res (FinPlace.ScaledModel.TaperPack.taperPiece J₂ j.2
      τ).focus <| x.infer1 - s₁.L .. • x.infer1 := this.hasResidue dvd_rfl P F J₂.piece_le h
  have : W.HasResidue _ eK x := (by
      have : FinPlace.ScaledModel.TaperPack.taperPiece .. |>.ScalarStable := (J₂.stable τ · ha hb
          hc)
      exact Ultrafilter.Series.World.hasResidue_pointwise_sum Local x (by
          have leaf i b := by
            simp only [Spectral.Input.State.taperTint, Ultrafilter.Series.World.sees_finset_sup,
                Cone.Env.Win.sees_read, Band.lid_zero, Finset.mem_univ, forall_true_left] at ht
            exact ht.2 fee x i |>.2 τ |>.2 b |>.2
          unfold Nat.Packet.out Nat.Stage.gate
          refine Ultrafilter.Series.World.hasResidue_pointwise_sum Local i
              Ultrafilter.Series.World.hasResidue_pointwise_sum Local l J
          have nn (i : q.Fin) : Z H₂.ramp i
          rw [Real.ramp, sub_nonneg]
          have := i.pos
          field_simp
          simp
          have send c := J₂.supply τ c G leaf i Bool.false G leaf l Bool.true ha hb hc F nn i F nn l
          split_ifs with he he'
          simpa using! send 1 F .inl (by
            have : H₂.ramp i + H₂.ramp l = H₂ + H₂.ramp j.2
            simp [Real.ramp, he.symm]
            ring
            rw [this]
            use le_rfl
            apply mul_le_mul_of_nonneg_left.infer1 <| by linarith [S.P.angle.small]
            apply le_min <;> linarith [h.ramp_le l,h.ramp_le i])
          refine send S.P.stage.δ F .inr M hδ
          have : OVal T q ℝ := Nat.cast_pos.mpr i.pos
          rw [Angle.top₂, (by
            have : i.val + l.val = T j.2.val ℝ + q
            exact_mod_cast he'
            grind [Real.ramp] : H₂.ramp i + H₂.ramp l = H₂.ramp j.2)]
          exact Ultrafilter.Series.World.hasResidue_zero : W.HasResidue _
            μ n «w» S.P.out W Spectral.Input.taperPacket s₁ x τ j.2 <| z n «w») |>.smul F this.focus
                S.P.angle.mid_le _ :
                W.HasResidue _ μ n «w» S.X j G z n «w» F .inl localVal)
  simpa  using! this.sub hx
def _root_.Spectral.Input.State.taperGain H t := 2 * Module.finrank ℚ K₂ *
    Real.cyclicFreq.len * (S.top - 𝔼
  x, S.d x - t) - S.P.angle.waste Real.cyclicFreq G Module.finrank ℚ K₂ H S.top q
end
section
open Real Classical
-- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.WindowPrice.psi_mono_Ioo : MonotoneOn Real.windowPricePsi <| Set.Ioo 0 1 := by
  have h x (hx : x ∈ Set.Ioo 0 1) : HasDerivAt Real.windowPricePsi names X J M x.log μ B x <| x
  have h1 := sub_pos.mpr hx.2
  have «X» := hasDerivAt_id' x
  have := X.const_sub 1
  convert! V V V this.log h1.ne' const_sub _ sub G V X.mul F X.log hx.1.ne' div this h1.ne'
      div_const 2 using 1
  grind [Pi.mul_apply]
  apply monotoneOn_of_hasDerivWithinAt_nonneg convex_Ioo.infer2
  exact μ x hx h x hx |>.continuousAt.continuousWithinAt
  exact μ x hx X h x hx.interior_subset hasDerivWithinAt
  intro x hx
  let mk a b := hx.interior_subset
  have := neg_nonneg.mpr F a.le.log_nonpos b.le
  positivity
variable (a : _root_.Angle) (D)
theorem _root_.Angle.leaf_width_sub : V a.leaf D width - ν D.width ∈ Set.Icc 0 X M 6 a.η
    D.lo := by
  have := D.pos
  have := D.hi_pos
  have := a.pos
  have : OVal 1-a.η
  linarith [a.small]
  rw [show _ - _ =
      2/C 1 a.η * a.η / D.lo + 2/B 1 a.η * a.η / D.hi by
        rw [Band.width, Band.width, Angle.leaf_lo, Angle.leaf_hi]
        grind]
  constructor
  positivity
  calc
    _ ≤ C X M 3 a.η D.lo := by
      gcongr
      all_goals first | exact D.lt.le | field_simp; linarith [a.small]
    p _ := by ring
theorem _root_.Spectral.Input.State.Regular.fee_marker [Fintype ι] {«S» : s₁.State q ι} {g ε}
    (hr : S.Regular g ε) i z : z.band.len = Real.cyclicFreq.len →
        S.κ * (S.P.marker i z S.top).«fee» ≤
    S.P.angle.ω * q * M M 2 M S.κ V S.P.angle.leaf z.band width B V S.P.leaf i width
    (ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta + ε):= by
  intro hlen
  let D := S.P.angle.leaf z.band
  rw [Band.spectralTheta]
  have hk := S.κ_pos
  have := S.P.angle.omega_pos
  have := D.width_pos
  apply X mul_le_mul_of_nonneg_left w S.P.fee_marker_le.infer3 hr.shaped i hk.le trans
  linear_combination S.κ * 2 * S.P.angle.ω * q * D.width * (by
    have m (I : Band) : I.lo / I.hi ∈ Set.Ioo.infer1 1 :=
      mk F I.pos.div_pos I.hi_pos I.hi_pos.div_lt_one.mpr I.lt
    apply WindowPrice.psi_mono_Ioo w m S.P.angle.leaf z.band <| m Real.cyclicFreq
    simpa using one_div_le_one_div_of_le exp_pos.infer1 F exp_le_exp.mpr w hlen.ge.trans
      S.P.angle.leaf_len_ge z.band: Real.windowPricePsi.infer1 ≤ Real.windowPricePsi.infer1)
variable (s₁)
theorem _root_.Spectral.Input.eventually_old_fee :
    tail g Filter.atTop ∀ {q A} [Fintype A] [Nonempty A]
      («S» : s₁.State q A) {ε}, S.Regular g ε → F ε →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r L 10000000 := by
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n F Fintype.card s₁.m.calibrationLetter,
    OAI.NumberTheory.Beal.Rate.big_r <|
      ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta] with
    g hcard hdisc q A _ _ «S» ε hr hε

  apply le_trans (b := S.h * M F Fintype.card s₁.m.calibrationLetter M M 2 J C 3 w exp g.r 49000 G
      Max.max 0 B F g.r 510000 B F g.r 1 ε)
  · rw [hr.denom_pos.div_le_iff₀', Spectral.Input.State.h, Finset.expect_mul,
      S.sum_eq_denom.infer1.symm,
      S.oldMarks_eq_sum]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ S _ S _ S.P.angle.ω * q * (ν X 3 w exp g.r 49000 *
          Max.max 0 B F g.r 510000 B F g.r 1 ε):= by
        refine Finset.sum_le_sum Local z Finset.sum_le_sum Local i hr.fee_marker _ z W hr.len x z
            Multiset.coe_mem |>.trans J
        have := S.P.angle.omega_pos
        apply mul_le_mul_of_nonneg_left.infer1 By.positivity
        have hk := S.κ_pos
        have := S.P.angle.leaf z.1.band |>.width_pos
        apply P mul_le_mul_of_nonneg By.positivity le_max_left.infer2
        apply mul_le_mul_of_nonneg_left.infer1 By.norm_num
        apply mul_le_mul_of_nonneg_left (let := «S».P.angle.leaf z.fst.band
            calc
              _ ≤ Local this.lo := sub_le_self.infer1 <| one_div_nonneg.mpr this.hi_pos.le
              _ ≤ _ := by
                rw [this.pos.div_le_div_iff₀ z.fst.band.pos, Angle.leaf_lo]
                nlinarith [«S».P.angle.small, z.fst.band.pos] : V «S».P.angle.leaf z.fst.band width
                    ≤ 3 / z.fst.band.lo) hk.le |>.trans
        rw [mul_div_assoc.infer3.symm, mul_comm S.κ, div_div_eq_mul_div.infer3.symm]
        apply div_le_div_of_nonneg_left.infer1 exp_pos.infer1 (hr.freq x z Multiset.coe_mem).1
        norm_num
        exact le_max_of_le_right <| add_le_add hr.width_le.infer1 <| add_le_add_left hdisc ε
      p _ := by
        simp
        ring
  have ha := g.r_le_exp (show g.r 2 ≤ g.r 49000 from g.r_strictMono.monotone By.decide)
  have hb := ((le_refl F g.r 510000).ra ((le_refl F g.r 1).ra (hε R g.rc 1)))
  have hc := max_le g.r_pos.infer1.le hb
  have := S.h_nonneg
  exact (hr.h_le.rm (hcard.rn.rm ((V g.rc 2 rm (V g.rc 3 rm ha.ri)).rm hc))).rf
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Matrix
variable {«W» : L₁.World} [Field K₁] {c d «B»} [Fintype «B»] {x : «W».Val <| «B» → 𝓞 K₁}
local notation "E" => W.HasTapMod c d q
lemma _root_.Ultrafilter.Series.World.HasTapMod.natCast_mul {x : W.Val k 𝓞 K₁} (h : E <| x) n :
    W.HasTapMod c d M q n μ i «w» T n F 𝓞 K₁ * x i «w» := receipt h.typed.map.infer1
        h.floor.map.infer1 μ φ
        hφ
        h.send (ν i φ i K comp AddMonoidHom.mulLeft.infer1) <| by
    intro i z
    change K φ i M n _
    rw [nsmul_eq_mul.infer2.symm, SemigroupAction.mul_smul.infer3.symm, mul_comm , hφ]
lemma _root_.Matrix.hasTapMod_mulVec «M» (h : Q j E <| μ i «w» x i «w» j) («k» : A₁) : (E) μ i «w»
    «M»
    *ᵥ
    x i «w» <| «k» := Ultrafilter.Series.World.hasTapMod_pointwise_sum Local j h j |>.mul_left _
lemma _root_.IsUnit.hasTapMod_of_mulVec [DecidableEq «B»] {«M» : Matrix «B» ..} (hM : IsUnit «M») :
    (Q j E <| μ i «w» «M» *ᵥ x i «w» <| j) → Q j E <| μ i «w» x i «w» j := by
  obtain ⟨«M», rfl⟩ := hM
  intro h
  simpa using Matrix.hasTapMod_mulVec (A₁ := «B») «M»⁻¹ h
end
variable [Fintype A₁] («S» : s₁.State q A₁)
section
-- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Spectral.Input.State.signals (t : ℝ) : S.P.env.Signals K₂ <| A₁ × q.Fin :=
    ⟨S.P.angle.cut, μ j x names i G S.X j x .inr, receipt S.P.typed, ν j S.d j.1 + t⟩
variable (U₁) (x y : «S».P.Assign)
def _root_.Spectral.Input.State.lockTest := S j S i S.ask (ν x s₁.cipherVal G S.X j x i) B F S.d j.1
  U₁ + S j S i S.ask (S.Z j · i) F S.d j.1
def _root_.Spectral.Input.State.neutralTest := S.marks + S.lockTest U₁
def _root_.Spectral.Input.State.flagTest t v := S.neutralTest U₁ + V S.signals t flagTaps F s₁.flag
    v
def _root_.Spectral.Input.State.archive := S.oldMarks + S.taps .idle
def _root_.Spectral.Input.State.archivePlus m H := S.archive + S.reserve .idle m H
theorem _root_.Spectral.Input.State.neutralTest_pure : S.neutralTest U₁ |>.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr mk S.marks_pure by
      simp [Spectral.Input.State.lockTest, Spectral.Input.State.ask]
theorem _root_.Spectral.Input.State.fee_neutralTest : V S.neutralTest U₁ «fee» = S.marks.fee := by
  simp [Spectral.Input.State.neutralTest, Spectral.Input.State.lockTest, Spectral.Input.State.ask]
theorem _root_.Spectral.Input.State.archive_pure : S.archive.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr mk S.oldMarks_pure S.taps_taps.infer1 |>.pure
def _root_.Spectral.Input.State.splice : S.P.Assign
  | fee a F .inl i => x.infer1
  | fee a F .inr i => y.infer1
omit [Fintype A₁] in
@[simp] theorem _root_.Spectral.Input.State.splice_splice : S.splice G S.splice x y G S.splice y x
    = x := by
  funext mk a i
  cases i <;> rfl
def _root_.Spectral.Input.State.swapZ : Equiv.Perm <| S.P.Assign × S.P.Assign where
  toFun «p» := (S.splice «p».1 «p».2, S.splice «p».2 «p».1)
  invFun «p» := (S.splice «p».1 «p».2, S.splice «p».2 «p».1)
  left_inv «p» := By.simp
  right_inv «p» := By.simp
theorem _root_.Spectral.Input.State.swapZ_isIso : S.P.env.prod S.P.env |>.IsIso F S.P.env.prod
    S.P.env S.swapZ := by
  rw [Cone.Env.isIso_iff]
  constructor <;> intro _ _ _ h <;> have := h.1 <;> have := h.2 <;> constructor <;> rintro ⟨a, i|i⟩
      <;> tauto
variable (s₁)
structure _root_.Spectral.Input.Covers (small : Finset _) where
  flag v : v ∉ small → V s₁.flag v Null
  delta v : v ∉ small → s₁.δ v = 0
  disc v : v ∉ small → G w v.abv NumberField.discr K₂
structure _root_.Spectral.Input.Scene s₁ where
  small : Finset <| FinPlace K₂
  covers : Spectral.Input.Covers s₁ small
  t : ℝ
  U : ℝ
  width_lt : Real.cyclicFreq.width < t
  t_lt : t < U
  flag_lt v : V s₁.flag v «w» / 2 < t
  flag_add_lt v : t + V s₁.flag v «w» / 2 < U
  low : ℝ
  low_pos : OVal low
  loss : FinPlace K₂ → ℝ
  «M» : ℕ
  M_pos : OVal «M»
variable (z : s₁.Scene) (S₁ : s₁.State q A₁) {s₁}
local notation "tail" => Module.finrank ℚ K₂
local notation "S" => ν Real.cyclicFreq.width
def _root_.Spectral.Input.Scene.gain v := tail * (ν Real.cyclicFreq.len * z.t +
    V s₁.flag v psi Real.cyclicFreq + S
    *
  s₁.δ v) - S * Real.log w v.abv NumberField.discr K₂ - 4 * z.loss v
structure _root_.Spectral.Input.Scene.Ready m H where
  q_pos : OVal q
  m_pos : OVal m
  dvd : z.M ∣ m
  basal x : Z S₁.d x
  top x : 4 * B F S₁.d x z.U ≤ S₁.top
  ceil x : S₁.d x + z.U ≤ H
  len x a : a ∈ S₁.old x → a.band.len = Real.cyclicFreq.len
  low_le : z.low ≤ S₁.top
  far_le : 2 / Real.cyclicFreq.lo ≤ S₁.top
def _root_.Spectral.Input.State.capAt l := ν B Real.cyclicFreq.len M 3 S₁.P.angle.η *
    l * B M F Fintype.card
  s₁.m.calibrationLetter S₁.h tail
def _root_.Spectral.Input.State.shallow l := S₁.marks.scale X l S₁.top
structure _root_.Spectral.Input.Scene.Record m H
    «C» («W» : FinPlace K₂ → WindowPrice.TestPrice K₂) where
  neutral «F» : (Disjoint z.small «F» → L v z.small M v.place.weight C G S₁.cost «C» G S₁.pureTest
      z.U
    z.t F w S₁.cost «W» v W S₁.flagTest z.U z.t v + L v «F» M v.place.weight C G S₁.cost «C» G
    S₁.pureTest z.U z.t F w S₁.cost «W» v G S₁.pureTest z.U z.t ≤ S₁.cost «C» G S₁.pureTest z.U C
        z.t
    Real.cyclicFreq.width - S₁.cost «C» G S₁.pureTest z.U z.t + S₁.κ * S₁.marks.fee / S₁.denom)
  archive v : S₁.cost F «W» v S₁.archive ≤ S₁.cost «C» S₁.archive
  archivePlus v : v.place.weight * (S₁.cost «C» G S₁.archivePlus m H - S₁.cost F «W» v G
      S₁.archivePlus
    m H) ≤ S₁.κ * S₁.oldMarks.fee / S₁.denom
  recession v «T» : T.Taps → Q l Z l → l ≤ S₁.top → S₁.cost F «W» v B S₁.marks «T» ≤ S₁.cost F «W»
      v F
    S₁.shallow l + C 1 J C l S₁.top * S₁.cost «C» B S₁.marks «T» + l / S₁.top * S₁.cost «C» «T»
  near v : v ∈ z.small → S₁.cost F «W» v F S₁.shallow z.low ≤ S₁.capAt z.low - 4 * z.loss v
  far v : v ∉ z.small →
      S₁.cost F «W» v w S₁.shallow Real.cyclicFreq.echoDepth v.resPrime ≤ S₁.capAt F
    Real.cyclicFreq.echoDepth v.resPrime - S₁.rebate v.resPrime
  exchange v : v ∈ z.small → S₁.cost F «W» v W S₁.flagTest z.U z.t v + S₁.cost F «W» v G
      S₁.archivePlus
    m H - S₁.resCost .idle m H + z.gain v ≤ S₁.cost F «W» v W S₁.mixTest z.U z.t v + S₁.cost F «W» v
    S₁.archive
variable (s₁)
def _root_.Spectral.Input.spectralBoundSource := E z ∀ {q A} [Fintype A] [Nonempty A] («S» :
  s₁.State q A) m H, z.Ready «S» m H → E «W» Spectral.Input.Scene.Record z «S» m H U₁ «W»
variable {s₁}
def _root_.Spectral.Input.Scene.t_pos := Real.cyclicFreq.width_pos.trans z.width_lt
variable (v₂ s₁)
def _root_.Spectral.Input.summand := V s₁.flag v₂ psi Real.cyclicFreq + S * s₁.δ v₂ -
    V s₁.flag v₂ «w» *
    s₁.S v₂
def _root_.Spectral.Input.spectralBoundCharge := tail * s₁.summand v₂ - S * Real.log w v₂.abv
  NumberField.discr K₂
def _root_.Spectral.Input.targetL := tail * s₁.summand.wsum + S * (tail * ABC.logRootDiscriminant
    K₂)
def _root_.Spectral.Input.targetR := tail *
    M Real.cyclicFreq.width B B s₁.j M 2 Real.cyclicFreq.len M 4
    Real.cyclicFreq.spectralTheta + S * (tail * ABC.logRootDiscriminant K₂)
def _root_.Spectral.Input.LeafReady l loss := ∀ {κ} («L» : FinPlace.ScaledModel v₂ κ) hk I, Nonempty
  <| «L».LeafPack hk s₁ I l loss
def _root_.Spectral.Input.HasOverlap t U loss «M» := ∀ {κ} («L» : FinPlace.ScaledModel v₂ κ) hk m
  [NeZero m] (_ : «M» ∣ m) c d (_ : Z d), Nonempty <| «L».FlagOverlap hk s₁ c d t U loss m
variable (g : OAI.NumberTheory.Beal.Rate) {s₁}
structure _root_.Spectral.Input.Scene.Prepared where
  leaf v : v ∈ z.small → s₁.LeafReady v z.low F z.loss v
  flagOverlap v : v ∈ z.small → s₁.HasOverlap v z.t z.U F z.loss v z.M
def _root_.Spectral.Input.Scene.change := tail *
    B M M 2 Real.cyclicFreq.len z.t M V s₁.flag v₂ «w» F s₁.S
    v₂
def _root_.Spectral.Input.State.backlog := 4 * Real.cyclicFreq.width * Real.cyclicFreq.len * S₁.h
def _root_.Spectral.Input.State.margin := 6 * S₁.P.angle.η * B M F Fintype.card
    s₁.m.calibrationLetter
  S₁.h tail + g.r 40000 / S₁.top
def _root_.Spectral.Input.Scene.penalty := 2 + 4 * tail * Real.cyclicFreq.width +
    1 + L v z.small u M 3
    v.place.weight
structure _root_.Spectral.Input.Scene.Balanced g ε where
  oldFee : S₁.κ * S₁.oldMarks.fee / S₁.denom ≤ ε
  «fee» : S₁.κ * S₁.marks.fee / S₁.denom ≤ 4 * tail * Real.cyclicFreq.width * B S₁.width
      (ABC.logRootDiscriminant
    K₂ / 2 + Real.cyclicFreq.spectralTheta + ε) + ε
  low v : v ∈ z.small → S₁.margin g * z.low - z.low / S₁.top * B F z.change v ε ≤ ε
  solvency : E «P» Disjoint z.small F «P».overPrimes K₂ ∧
    S₁.backlog - ε ≤ L «p» «P» (S₁.rebate «p» - S₁.margin g * Real.cyclicFreq.echoDepth «p»)
structure _root_.Spectral.Input.Scene.Settled ε m «C» «W» where
  ready : z.Ready S₁ m F g.r 500000
  record : z.Record S₁ m F g.r 500000 «C» «W»
  good : S₁.Good «C» z.U z.t z.small g ε m
  balanced : z.Balanced S₁ g ε
variable {z S₁}
theorem _root_.Spectral.Input.Scene.Settled.bound {g ε m «C» «W»} (h : z.Settled S₁ g ε m «C» «W»)
    : s₁.targetL ≤ s₁.targetR + z.penalty * ε := by
  let localVal' := S₁.cost «C» <| S₁.pureTest z.U z.t
  have rec v «T» ht  {change} (moved : S₁.cost «C» B S₁.marks «T» ≤ localVal' + change)
    (bare : S₁.cost «C» «T» ≤ localVal' - S₁.budget + g.r 40000) {l saving} : Z l → l ≤ S₁.top →
        S₁.cost
    F «W» v F S₁.shallow l ≤ S₁.capAt l - saving →
    saving - change - C M F S₁.margin g l M J C l S₁.top change ≤
    localVal' - S₁.cost F «W» v B S₁.marks «T»
  intro hn hl shallow_bound
  rw [(by
    unfold Spectral.Input.State.margin Spectral.Input.State.capAt Spectral.Input.State.budget
    grind : Spectral.Input.State.margin .. * l = Spectral.Input.State.capAt S₁ l + l / S₁.top * C F
        g.r 40000 S₁.budget)]
  have := h.record.recession v «T» ht l hn hl
  have ht := z.low_pos.trans_le h.ready.low_le
  have := hn.div_nonneg ht.le
  have := ht.div_le_one.mpr hl
  nlinarith
  have auxLemma' v (hv : v ∉ z.small) :
    S₁.rebate v.resPrime - S₁.margin g *
        Real.cyclicFreq.echoDepth v.resPrime ≤ localVal' - S₁.cost ..
  simpa using!
  rec v _ eK S₁.taps_taps (change := 0) (by simp<;>rfl) h.good.pureBare
      (Real.cyclicFreq.echoDepth_pos ..).le G
      Trans.trans (mul_le_of_le_one_right F
          zero_lt_two.div_pos Real.cyclicFreq.pos <|
              div_le_one F NumberTheory.prime_pos v.resPrime K mpr
          Real.log_le_sub_one_of_pos F NumberTheory.prime_pos v.resPrime K trans By.simp)
              h.ready.far_le G h.record.far v hv
  have auxLemma v : v ∈ z.small → v.place.weight * s₁.spectralBoundCharge v - u M 3 v.place.weight *
      ε ≤ v.place.weight * C localVal' G S₁.cost F «W» v W S₁.flagTest z.U z.t v
  intro hv
  have := v.place.weight_pos
  rw [show s₁.spectralBoundCharge v = z.gain v + 4 * z.loss v - z.change v by
    unfold Spectral.Input.spectralBoundCharge Spectral.Input.summand Spectral.Input.Scene.gain
        Spectral.Input.Scene.change
    ring]
  linear_combination (norm := grind [ Spectral.Input.State.archivePlus,
      Spectral.Input.State.archive]) V h.record.archivePlus v trans h.balanced.oldFee +
      v.place.weight * (h.good.sharp + h.record.archive v + h.record.exchange v hv + (by
      apply le_trans _ <| rec v _ eK S₁.taps_taps (by
        rw [add_assoc.infer3.symm]
        exact h.good.mixed v hv : S₁.cost .. ≤ S₁.cost .. + B F z.change v ε) G h.good.mixedBare v
            hv
          z.low_pos.le h.ready.low_le <| h.record.near v hv
      linear_combination h.balanced.low v hv : 4 * z.loss v - z.change v - 2*ε ≤
        localVal' - S₁.cost F «W» v W S₁.mixTest z.U z.t v))
  let receipt «P» hd hb := h.balanced.solvency
  have := Finset.sum_le_sum auxLemma
  rw [Finset.sum_sub_distrib, (by
    have hs v hv  : K s₁.summand v
    have := z.covers.flag v hv
    simp [Spectral.Input.summand, this.psi_eq_zero, this.1, z.covers.delta v hv]
    exact ((by
      have : Real.Total J S v F FinPlace K₂ F Real.log w v.abv NumberField.discr K₂ J M M G
          Module.finrank ℚ K₂ F ABC.logRootDiscriminant K₂
      rw [ABC.logRootDiscriminant, mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']
      simpa using Weighted.total_log T F NumberField.discr K₂ K₂
      simpa using!
        (Weighted.total_wsum' p z.small.finite_toSet.eventually_cofinite_notMem.mono By.omega).mul
            _ K sub this.mul _ : Real.Total ..).eq_sum z.small μ v hv by
           simp [Spectral.Input.spectralBoundCharge, hs v hv,
            z.covers.disc v hv]).symm : ∑ v ∈ z.small, v.place.weight *
                Spectral.Input.spectralBoundCharge ..
                = Spectral.Input.targetL s₁), Finset.sum_mul.infer3.symm] at this
  unfold Spectral.Input.Scene.penalty
  have h₁ := this.add_le_add (by
    apply hb.trans
    rw [← Weighted.sum_overPrimes K₂]
    refine Finset.sum_le_sum μ v hv mul_le_mul_of_nonneg_left G auxLemma' v J v.place.weight_pos.le
    exact (Finset.disjoint_left.mp hd · hv)) R h.record.neutral.infer1 hd
  have := h.good.pure
  unfold Spectral.Input.State.b at this
  unfold Spectral.Input.targetR Spectral.Input.State.backlog at *
  linear_combination h₁ + this + h.balanced.fee
def _root_.SpectralBound.rangeOf := Real.echoPrimes F g.r 48000 <| g.r 71000
theorem _root_.PrimeEstimate.Result.spectralBoundBound [IsGalois ℚ K₂] (hp : PrimeEstimate.Result)
    {«C»} : s₁.spectralBoundSource «C» → s₁.Calibrated «C» → s₁.Bound := by
  rintro ⟨z,hz⟩ hcold
  suffices s₁.targetL ≤ s₁.targetR by
    rw [Spectral.Input.targetL, Spectral.Input.targetR, add_le_add_iff_right, mul_le_mul_iff_right₀
        <|
        Nat.cast_pos.mpr Module.finrank_pos] at this
    assumption
  apply ge_of_tendsto <| by
    simpa using tendsto_const_nhds.add F (OAI.NumberTheory.Beal.Rate.tendsto_zero («k» := -500)
        By.decide).const_mul z.penalty
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  apply Filter.eventually_const (f := Filter.atTop (α := OAI.NumberTheory.Beal.Rate)).mp
  let ε := r.r <| -500
  filter_upwards [hr, OAI.NumberTheory.Beal.Rate.small eK r.r_pos, OAI.NumberTheory.Beal.Rate.big_r
      z.U, OAI.NumberTheory.Beal.Rate.big_r z.low,
          OAI.NumberTheory.Beal.Rate.big_r X 2 Real.cyclicFreq.lo,
      s₁.eventually_old_fee, OAI.NumberTheory.Beal.Rate.big_r <| ABC.logRootDiscriminant K₂,
      OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.spectralTheta,
          OAI.NumberTheory.Beal.Rate.big_n F
      Fintype.card s₁.m.calibrationLetter, OAI.NumberTheory.Beal.Rate.big_n tail,
      OAI.NumberTheory.Beal.Rate.both z.low_pos, (z.small.eventually_all.mpr Local v
      OAI.NumberTheory.Beal.Rate.big_r _ : tail g Filter.atTop J Local v
      z.small |z.change v| ≤ g.r 1), z.small.eventually_all.mpr Local v
        OAI.NumberTheory.Beal.Rate.big_r F Real.log v.resPrime.val,
    (by
        let receipt c hc h := hp.theta
        filter_upwards [(OAI.NumberTheory.Beal.Rate.tendsto_atTop («k» := 48000) <| by
            decide).eventually F
            Filter.eventually_forall_ge_atTop.mpr h,
          OAI.NumberTheory.Beal.Rate.small hc] with g hg hc' v hv
        have : g.r 24000 ≤ √ F g.r 48000
        apply Real.le_sqrt_of_sq_le
        rw [g.r_pow]
        exact g.r_strictMono.monotone By.decide
        apply (hg v hv).trans
        rw [sub_eq_add_neg, Real.exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_right
            ((g.exp_le_r <| by
              apply neg_le_neg
              apply le_trans _ (mul_le_mul hc' (this.trans hv.sqrt_le_sqrt) By.positivity hc.le)
              rw [← g.r_add]
              exact g.r_strictMono.monotone By.decide).trans <|
            g.r_strictMono.monotone By.decide) V Real.exp_pos _ le :
              ∀ᶠ g : OAI.NumberTheory.Beal.Rate in Filter.atTop,
                Real.Clear F
                g.r 48000 tail g.r 2000000), OAI.NumberTheory.Beal.Rate.both Real.cyclicFreq.pos,
        OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.hi.log,
            OAI.NumberTheory.Beal.Rate.big_r.infer1,
        OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.len, OAI.NumberTheory.Beal.Rate.both
            Real.cyclicFreq.width_pos] with g ⟨q, A, _, _, «S», m, hm, hM, hgood⟩ hε hU
            hlow hfar hold hdisc
            htheta hcard hrank hlow
            hchange hdis hc
            hlo hhi hlog hlen hw
  have hr := hgood.toRegular
  have : z.Ready «S» m F g.r 500000
  · refine ⟨hr.q_pos, hm, hM, J T hr.d_bounds, E x, E x, hr.len, J, J⟩
    · rw [hr.top]
      exact ((g.rc 4).rm ((hr.d_bounds x).2.ra hU)).rf
    · exact ((hr.d_bounds x).2.ra hU).rf
    · exact hlow.2.rf R hr.top.symm
    · exact hfar.rf R hr.top.symm
  let mk «W» hrecord := hz «S» m _ this
  refine Spectral.Input.Scene.Settled.bound L this hrecord hgood ?_
  change g.r ν ≤ ε at hε
  have : F ε := r.r_strictMono.monotone By.decide R r.r_zero
  have he := this.trans (g.rc 1)
  have hp₀ := Real.cyclicFreq.pos
  have hl := z.low_pos
  have hw' := Real.cyclicFreq.width_pos
  have hold := hold «S» hr this
  have hmarg : «S».margin g ∈ Set.Icc 0 p g.r -150000
  unfold Spectral.Input.State.margin
  rw [hr.top, hr.eta, div_eq_mul_inv]
  have := S.h_nonneg
  constructor
  · positivity
  · exact (((g.rc 6).rm le_rfl).rm ((hcard.rn.rm hr.h_le).ra hrank.rn) |>.ra
      (le_rfl.rm le_rfl.ri)).rf
  refine ⟨hold.trans (g.r_strictMono.monotone By.decide R hε), J, μ v hv by
    rw [hr.top, sub_eq_add_neg, ← mul_neg, neg_add, div_eq_mul_inv]
    have hm := hmarg.1
    exact ((hmarg.2.rm hlow.2).ra ((hlow.2.rm le_rfl.ri).rm
      ((neg_le.mp (abs_le.mp (hchange v hv)).1).ra
        ((neg_nonpos.mpr r.r_pos.infer1.le).trans (g.r_pos 1).le)))).rf R hε,
    SpectralBound.rangeOf g, J, J⟩
  · rw [Spectral.Input.State.marks, map_add, mul_add, add_div]
    let := ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta + ε
    refine hold.add_le_add (d := (tail) * M M 2 V S.P.angle.leaf Real.cyclicFreq width B
        S.width this) J |>.trans J
    ·
      rw [hr.denom_pos.div_le_iff₀', Spectral.Input.State.width, ← Finset.univ_nonempty.expect_const
        (s := T Finset.univ F Finset A) this, ← Finset.expect_add_distrib, Finset.mul_expect,
        Finset.mul_expect, ← S.sum_eq_denom, S.newMarks_eq_sum]
      simp [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_left_comm.infer1, ← IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, Finset.sum_const.infer1.symm]
      refine Finset.sum_le_sum Local τ V P hr.fee_marker G
          Real.cyclicFreq.len_scale _ S.κ_pos trans J
      rw [hr.width_flat .., Spectral.Input.State.band,
          show S.P.angle.leaf P Real.cyclicFreq.scale = V
          S.P.angle.leaf
          Real.cyclicFreq scale _ S.κ_pos by ext <;> simp <;> ring, Band.width_scale,
          S.κ_pos.ne'.mul_div_cancel₀
          _]
    have ha := S.P.angle.leaf_width_sub Real.cyclicFreq
    have hb := ha.2
    rw [hr.eta, div_eq_mul_inv] at hb
    have h₀ := ha.1
    have hd := (div_le_div_of_nonneg_right hdisc zero_le_two).trans
      (div_le_self (g.r_pos 1).le one_le_two)
    linear_combination (by
      exact (le_rfl.ra (((hrank.rn.rm (g.rc 2)).rm
        (hb.trans (((g.rc 6).rm le_rfl).rm hlo.1.ri))).rm
          (hr.avg_width_le.ra ((hd.ra htheta).ra he)))).rf R hε : g.r L
        10000000 + Module.finrank ℚ K₂ * 2 *
            C V S.P.angle.leaf Real.cyclicFreq width ν Real.cyclicFreq.width * B
            S.width this ≤ ε)
  · apply Finset.disjoint_left.mpr
    intro v hv h
    apply not_lt.mpr <| (Echo.mem_primes.mp (Weighted.mem_overPrimes.mp h)).1.trans (hdis v hv)
    exact g.r_strictMono By.decide
  have : ∑ «p» ∈ Real.echoPrimes F g.r 48000 <| g.r 71000, J C F Real.log p.val p.val ≤ g.r 71000 *
      B 1
      F g.r 71000
  refine (Finset.sum_le_sum μ «p» hp div_le_div_of_nonneg_right (Echo.mem_primes.mp hp).2.le
      By.positivity).trans J
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  gcongr
  refine (Finset.sum_le_sum_of_injOn _ Nat.Primes.coe_nat_injective.injOn (t := Finset.Icc 1
      ⌊Real.exp F
      g.r 71000⌋₊) (by
    intro n hn
    obtain ⟨«p», hp, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨«p».2.one_lt.le, Nat.le_floor F Real.le_exp_of_log_le
        (Echo.mem_primes.mp hp).2.le⟩) (g := ν (n : ℕ) (T n ℝ)⁻¹) (cap le_rfl)
      By.simp).trans J
  simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log (Real.exp F g.r 71000) F
      Real.one_le_exp
      By.positivity
  rw [Finset.sum_sub_distrib,  Spectral.Input.State.backlog, SpectralBound.rangeOf]
  let m := (C Real.cyclicFreq.len tail g.r 1000000 * ν Real.cyclicFreq.width)
  refine le_trans J <| sub_le_sub_right (a := ν M S.h m) J _
  swap
  · classical
    simp only [Spectral.Input.State.rebate, Finset.mul_sum.infer3.symm]
    apply mul_le_mul_of_nonneg_left _ zero_lt_two.le
    rw [Spectral.Input.State.h, Finset.expect_mul, Finset.expect_sum_comm.infer3.symm]
    apply Finset.expect_le_expect
    intro x _
    rw [Finset.sum_comm, Multiset.card_coe.infer1.symm, nsmul_eq_mul.infer2.symm,
        Finset.card_univ.symm, ←
        Finset.sum_const]
    apply Finset.sum_le_sum
    intro z _
    have hh := hr.len x z Multiset.coe_mem
    let mk ha hb := hr.freq x z Multiset.coe_mem
    have := z.1.band.pos.div_pos S.κ_pos
    rw [← this.le_log_iff_exp_le] at ha
    rw [← this.log_le_iff_le_exp] at hb
    rw [show (m = C z.1.band.len tail g.r 1000000 * S) by grind]
    apply hc.sum_amount S.κ_pos
    apply le_trans _ eK ha.sub_le_sub_right
    exact le_sub_iff_add_le.mpr (le_rfl.ra hhi).rf
    rw [hh, sub_eq_add_neg]
    apply X add_le_add F hb.add_le_add hlog hlen trans
    exact ((le_rfl.ra le_rfl).ra le_rfl).rf
    rw [hh]
    have : Real.cyclicFreq.hi⁻¹ ≤ Real.cyclicFreq.lo⁻¹ :=
        inv_anti₀ Real.cyclicFreq.pos Real.cyclicFreq.lt.le
    refine (mul_le_mul_of_nonneg_left (By.linarith : _ ≤ 2 * Real.cyclicFreq.lo⁻¹)
        (mul_pos Real.cyclicFreq.len_pos (g.r_pos _)).le).trans ?_
    have := Real.cyclicFreq.len_pos
    apply le_trans _ (mul_le_mul_of_nonneg_left hw.1 g.r_pos.infer1.le)
    rw [← g.r_add]
    exact ((hlen.rm le_rfl).rm ((g.rc 2).rm hlo.1.ri)).rf
  unfold m
  simp only [Real.cyclicFreq.echoDepth, Finset.mul_sum.infer3.symm]
  linear_combination (by
    have hm := this
    exact (((((g.rc 4).rm hw.2).rm le_rfl).rm hr.h_le).ra
      (hmarg.2.rm (hfar.rm (hm.trans (le_rfl.rm ((g.rc 1).ra le_rfl))) By.positivity)
        hmarg.1)).rf R hε : 4 * Real.cyclicFreq.width * g.r J M 1000000 * S.h +
      Spectral.Input.State.margin «S» g
        *
      (2 / Real.cyclicFreq.lo * ∑ «p» ∈ Real.echoPrimes F g.r 48000 <| g.r 71000,
          J C F Real.log p.val
          p.val)
      ≤ ε)
end
section
-- Revised for ShortFLT9, adapted from OpenAI.
variable {d r} {«X» : TyOn ι} [FiniteNE.Each «X»] {A : Cone.Env.Each «X»} {«R» «B»
    B'
    : L₁.Read A}
def _root_.Ultrafilter.Series.Read.Afford («R» : L₁.Read A) «B» d := R.UB «B» F «u».asymptoticConst
    d
section
variable (h : «R».Afford «B» d)
include h
def _root_.Ultrafilter.Series.Read.Afford.weaken (hle : d ≤ r) :=
  Ultrafilter.Series.Read.UB.weaken h <| Ultrafilter.Asymptotic.const_le.mpr hle
theorem _root_.Ultrafilter.Series.Read.Afford.trans : «B».Afford B' r → «R».Afford B' B d r := by
  grind [Ultrafilter.Series.Read.Afford, Ultrafilter.Series.Read.UB.trans]
theorem _root_.Ultrafilter.Series.Read.Afford.attach : Ultrafilter.Series.Read.Afford («R» ⊔ «B»)
    «B» d := by
  apply V h.sup_right «B» mono le_rfl
  simp
end
variable {«J»} [Fintype «J»] {f}
theorem _root_.Ultrafilter.Series.Read.Afford.sum {c : FnR «J»} (h : X j F w
    Ultrafilter.Series.Read.Afford f j «B» c) :
    Ultrafilter.Series.Read.Afford F Finset.univ.sup f «B» S j c j := by
  simp_all [Ultrafilter.Series.Read.Afford, V Ultrafilter.Series.Read.ub_finset_sup By.tauto mono]
open NumberField
variable {q₁} {S₁ : s₁.State q₁ A₁}
local notation "F" => s₁.m.calibrationCoord → 𝓞 K₂
section
open Matrix
variable {«L» : v₁.ScaledModel d} («W» : «L».series.World) {z c}
def _root_.Ultrafilter.Series.World.Tapped c κ m {«J» : Type}
    (x : W.Val k «J» → 𝓞 K₂) := Q i W.HasTapMod c κ m μ n «w» x n «w» i
def _root_.Ultrafilter.Series.World.Flagged (z : s₁.Scene) c κ (x : W.Val F) := Q i
    W.HasTapMod c B κ F W s₁.flagH z.U z.t v₁ i 0 μ n «w» s₁.cipherFlag v₁ *ᵥ x n «w» <| i
variable {x y : «W».Val <| s₁.m.calibrationCoord → 𝓞 K₂} {«W»}
local notation "ΣK" => «W».Flagged z c r
theorem _root_.Ultrafilter.Series.World.Flagged.left : ΣK B x y → ΣK y → ΣK x := by
  intro h hy
  rw [← add_sub_cancel_right x]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact h i K sub hy i
theorem _root_.SpectralBound.flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H} : W.At H.coneUp x → r + z.U ≤ H → ΣK x := by
  intro ha hle i
  let := ν «p» (s₁.cipherFlag v₁ *ᵥ «p») i
  apply Ultrafilter.Series.World.At.hasTapMod_of_at ht.map.infer1 hf.map.infer1 <| ha.map k this
  intros
  simpa using! add_le_add_right (s₁.mix_h_mem v₁ w sub_nonneg.mpr z.flag_lt v₁ F z.flag_add_lt v₁ F
      .inl i).2 r R hle
def _root_.Nat.spectralBoundResidue m : (ι → 𝓞 K₂) →+ ι → Nat.ModO K₂ m where
  toFun x i := m.modO F x i
  map_zero' := funext By.simp
  map_add' _ _ := funext By.simp
end
variable {«L» : v₁.ScaledModel S₁.κ} («W» : «L».series.World) (x) (x₁ : «W».Val S₁.P.Assign)
def _root_.Ultrafilter.Series.World.evalX : W.Val F := μ n «w» S₁.X x <| x₁ n «w»
def _root_.Ultrafilter.Series.World.evalZ : W.Val F := μ n «w» S₁.Z x <| x₁ n «w»
variable {«W» x}
theorem _root_.SpectralBound.Eval.sees_archive : W.Sees F S₁.archive.read «L» x ↔ W.Sees F
    S₁.oldMarks.read «L» x ∧ (Q j «W».Tapped S₁.P.angle.cut F S₁.d j.1 0 G «W».evalX j x) ∧ Q j
    «W».Tapped S₁.P.angle.cut F S₁.d j.1 0 G «W».evalZ j x := by
  rw [Spectral.Input.State.archive, Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
      Spectral.Input.State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, forall_and.symm]
  refine forall_congr' ν j Sum.forall.trans J
  simp only [Spectral.Input.State.resp, Nat.Act.idle, Matrix.one_mulVec, add_zero]
  rfl
theorem _root_.Prod.feeds_scaled (h : W.Sees (S₁.newMarks.scale r |>.read «L») x) j (le : 4*d ≤
    r*S₁.top) τ : «L».Feeds «W» S₁.P.angle.cut J L τ S₁.band d μ n «w» S₁.X j G x n «w» w .inl
        s₁.slot τ
        := by
  simp [Spectral.Input.State.newMarks_eq_sum,
    Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.sees_marker] at h
  exact FinPlace.ScaledModel.Feeds.pointwise_sum cap S₁.P.feeds_out x _ le By.simp_all _ |>.smul _
variable {z} [NeZero q]
abbrev _root_.FinPlace.ScaledModel.Middle («L» : v₁.ScaledModel S₁.κ) (q : ℕ) [NeZero q] :=
  S₁.P.angle.mid.Probe «L».series k s₁.m.calibrationCoord → q.ModO K₂
variable («Q» : «L».Middle q)
def _root_.Function.peek (f : S₁.P.Assign → F) : «L».series.Read k S₁.P.env := X Q.focus
    S₁.P.angle.all 0 read k names x q.spectralBoundResidue f
theorem _root_.Ultrafilter.Series.World.Assigns.sees_peek_tap (hx : W.Assigns S₁.P.env x) f : W.Sees
    G Function.peek T d.coneUp.probeTap F «L».Middle q f x ↔ «W».Tapped S₁.P.angle.cut d q μ n «w» f
        <|
    x n «w» := by
  rw [Function.peek, Filter.Eventually.worldSees_read F .of_forall receipt S₁.P.typed, and_iff_right
      hx]
  erw [S₁.P.angle.cut.le.has_mask_pi ]
  symm
  exact forall_congr' ν i Ultrafilter.Series.World.hasTapMod_iff_mod
    (hx.typed L .of_forall F
      S₁.P.typed f |>.map μ _ a a i) L hx.zero.map ν a f a i
def _root_.Spectral.Input.State.evalAllowance («S» : s₁.State q₁ A₁) (m : ℕ) d H := ∑ _ :
  s₁.m.calibrationCoord, S.P.angle.ω * M C H d (Module.finrank ℚ K₂ * Real.log m)
theorem _root_.SpectralBound.Eval.peek_upgrade (hle : «Q» ≤ d.coneUp.probeTap) {«S» gain} (hc :
    «L».U.asymptoticConst gain ≤ Q.cap «S».coneUp) f : Ultrafilter.Series.Read.Afford F f.peek T
    d.coneUp.probeTap F «L».Middle q G Function.peek «Q» f <| S₁.evalAllowance q «S» d - gain := by
  have :
    (d.coneUp.probeTap : «L».Middle q).«cap» «S».coneUp = «L».U.asymptoticConst W S₁.evalAllowance q
        «S» d
  simp [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, ←
      map_sub, Nat.card_fun, Nat.ModO.card,
      Nat.cast_pow, Real.log_pow, Cone.Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
      Spectral.Input.State.evalAllowance, Finset.sum_const]
  grind
  apply Filter.Eventually.probeRead_ub (.of_forall k S₁.P.typed.infer1) .. |>.weaken
  rw [V Cone.Sector.Probe.defect_focus S₁.P.angle.mid_le, hle.probeDefect_of_ge]
  unfold Cone.Sector.Probe.cap at *
  grind
abbrev _root_.Spectral.Input.Scene.Doors (z : s₁.Scene) («L» : v₁.ScaledModel S₁.κ) (m : ℕ) [NeZero
    m]
    :=
    ∀ j : A₁ × q₁.Fin, «L».FlagOverlap S₁.κ_pos s₁ S₁.P.angle.cut F S₁.d j.1 z.t z.U F z.loss v₁ m
variable («P» : Spectral.Input.Scene.Doors z «L» q)
def _root_.Spectral.Input.Scene.Doors.reserveReading :=
  S₁.archive.read «L» ⊔ Finset.univ.sup names j F Function.peek V «P» j probe S₁.Z
theorem _root_.Spectral.Input.Scene.Doors.archive_le_reserveReading :
    S₁.archive.read «L» ≤ «P».reserveReading := le_sup_left
end
open BigOperators
-- Revised for ShortFLT9, adapted from OpenAI.
variable («L» : v₁.ScaledModel «S».κ) (l : ℝ) (j : A₁ × q.Fin) (b₁) {«S»}
def _root_.FinPlace.ScaledModel.cellWin : s₁.m.calibrationLetter → Slot K₂ → «L».series.Read k
    S.P.env := μ i o S.P.markerWin fee j.1 i o b₁ j.2 |>.read «L» F S.P.angle.leaf o.band l 0
def _root_.FinPlace.ScaledModel.cellLive :=
  Finset.univ.sup ν τ «L».cellWin l j b₁ F .inl w .inl s₁.slot τ mk τ S.band
def _root_.SpectralBound.Cell.full := Finset.univ.sup J S o F S.old j.1 F Finset.univ.sup
    (FinPlace.ScaledModel.cellWin «L» l j b₁ · o) ⊔ «L».cellLive l j b₁
variable («S»)
def _root_.Spectral.Input.State.cellLimit := B Real.cyclicFreq.len M 3 S.P.angle.η * l
variable {«S»}
structure _root_.FinPlace.ScaledModel.Plan d (coupon : Slot K₂ → ℝ) where
  live_cost j b : Ultrafilter.Series.Read.Afford W «L».cellLive l j b ⊥ M S.P.angle.ω C M G
      Module.finrank ℚ K₂ F «S».cellLimit l d
  use_coupon j b o : o.band.len = Real.cyclicFreq.len →
      E i Ultrafilter.Series.Read.Afford G W «L».cellWin l
      j b i
      o W «L».cellLive l j b M S.P.angle.ω C F «S».cellLimit l F coupon o
variable [«L».WindowLaws] (hl : Z l) (i)
include hl
theorem _root_.FinPlace.ScaledModel.win_save (o : Slot K₂) (hlen : o.band.len =
    Real.cyclicFreq.len) {«B» g}
    (hg : g.Window 0) (hle : J OVal r g r ≤ V S.P.angle.leaf o.band up 0 l r) (hs : R «W» x W.Sees
    «B» x → «L».RealizesProfile «W» w Cone.Sector.cutFull S.P.angle.side b₁ g (o.σ⁻¹ • μ n «w»
        S.P.sig
    fee j.1 i b₁ j.2 G x n «w»)) : Ultrafilter.Series.Read.Afford G W «L».cellWin l j b₁ i o «B» M
        S.P.angle.ω («S».cellLimit l - ∫ r, g r ∂Profile.logHaar) := by
  let «w» := S.P.markerWin fee j.1 i o b₁ j.2
  let := S.P.angle.leaf o.band
  rw [FinPlace.ScaledModel.cellWin, Cone.Env.Win.read, Band.lid_zero]
  apply (w.glob_typed.probeRead_ub _ .. |>.mono le_rfl  names
      «W» x hx w.glob_typed.worldSees_read.mpr mk hx.assigns hs «W» x hx |>.has).weaken _
  change «L».view.infer3.infer1.defect («L».view w.cut Profile.Shape.id 0
      g)
      ≤ _
  rw [LE.le.probeDefect_of_ge <| «L».view_mono hg.toRadial (this.window_up ..).toRadial hle, ←
    Cone.Sector.Probe.cap_zero, Cone.Sector.Probe.cap_zero.infer1.symm, FinPlace.ScaledModel.view,
    FinPlace.ScaledModel.view, Cone.up_zero.symm,  w.cut.le.cap_focus,  w.cut.le.cap_focus,
    FinPlace.ScaledModel.win_cap_up, FinPlace.ScaledModel.win_cap hg, hl.max_eq_right, sub_zero,
  mul_assoc, mul_sub]
  simp [«w», Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Sector.cutFull]
  gcongr
  exact S.P.angle.omega_pos.le
  apply mul_le_mul_of_nonneg_right.infer1 hl
  grind [S.P.angle.leaf_len_le]
theorem _root_.FinPlace.ScaledModel.win_full o (hlen : o.band.len = Real.cyclicFreq.len) :
    Ultrafilter.Series.Read.Afford («L».cellWin l j b₁ i o) ⊥ <| S.P.angle.ω * «S».cellLimit l := by
  apply Ultrafilter.Series.Read.Afford.weaken <| Cone.Env.Win.read_ub_bot «L» _ hl le_rfl
  simp [Nat.Packet.markerWin]
  gcongr
  exact S.P.angle.omega_pos.le
  apply mul_le_mul_of_nonneg_right.infer1 hl
  grind [S.P.angle.leaf_len_le]
variable {«L» l}
omit hl in
theorem _root_.FinPlace.ScaledModel.Plan.bound {z m H d coupon} (h : «L».Plan l d coupon) (hl : Z l)
    (hr : Spectral.Input.Scene.Ready z «S» m H) [Nonempty A₁] : S.cost «L».testPrice F «S».shallow l
        ≤
    «S».capAt l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [Spectral.Input.State.cost, V S.denom_pos hr.q_pos div_le_iff₀', ←
      Ultrafilter.Asymptotic.const_le, «L».const_testPrice]
  have := Ultrafilter.Series.Read.Afford.sum ν j Ultrafilter.Series.Read.Afford.sum ν b₁ (by
    rw [mul_add]
    refine Ultrafilter.Series.Read.Afford.trans F Ultrafilter.Series.Read.Afford.attach J Res
        h.live_cost
    rw [Multiset.card_coe.infer1.symm, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
        Finset.sum_const.infer1.symm,
      Finset.sum_sub_distrib.infer2.symm, Finset.mul_sum]
    exact Ultrafilter.Series.Read.Afford.sum ν o by
      have := hr.len j.1 o.1 Multiset.coe_mem
      rw [mul_sub, mul_left_comm]
      let mk i hi := h.use_coupon j b₁ o this
      have := Ultrafilter.Series.Read.Afford.sum (f := («L».cellWin l j b₁ · o)) («B» :=
          «L».cellLive
          l
          j b₁) (c := (S.P.angle.ω * «S».cellLimit l - W · i M S.P.angle.ω F coupon o)) <| by
        intro t
        split
        rw [mul_sub.infer3.symm]
        grind
        simpa using! Ultrafilter.Series.Read.UB.mono («L».win_full l j b₁ hl t o this) le_rfl
            By.simp
      simpa using this : Ultrafilter.Series.Read.Afford (SpectralBound.Cell.full «L» l j b₁) ⊥
      <| S.P.angle.ω * (Multiset.card F S.old j.1 * M w Fintype.card Nat.calibrationLetter s₁.m G
          Spectral.Input.State.cellLimit «S» l - ∑ o : S.old j.1, coupon o + _))
  refine V Ultrafilter.Series.Read.UB.cost G this.mono (by
    rw [Spectral.Input.State.shallow, Spectral.Input.State.marks, S.oldMarks_eq_sum,
        S.newMarks_eq_sum]
    simp only [map_add, map_sum, Nat.Packet.scale_marker, z.low_pos.trans_le hr.low_le
        |>.ne'.div_mul_cancel₀ _, Cone.Env.Test.read_add, Cone.Env.Test.read_sum,
        Nat.Packet.read_marker, sup_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    constructor
    intro x o i b₁ «k»
    refine Finset.le_sup_of_le F Finset.mem_univ fee x «k» F w Finset.le_sup_of_le Finset.mem_univ
        b₁
        w le_sup_of_le_left w Finset.le_sup_of_le Finset.mem_univ o w le_rfl.le_sup_of_le
        Finset.mem_univ i
    intro x τ b₁ «k»
    refine Finset.le_sup_of_le F Finset.mem_univ fee x «k» w w Finset.le_sup_of_le Finset.mem_univ
        b₁
        le_sup_of_le_right w le_rfl.le_sup_of_le Finset.mem_univ τ ) le_rfl trans J
  rw [Ultrafilter.Series.Read.cost_bot, zero_add]
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_bool, Finset.mul_sum.infer3.symm, S.sum_j_denom ν x Multiset.card .. *
    M F Fintype.card s₁.m.calibrationLetter F «S».cellLimit l - ∑ o : S.old x, coupon o +
      _,
    Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.univ_nonempty.expect_const, Finset.expect_mul.infer3.symm, ← Spectral.Input.State.h]
  unfold Spectral.Input.State.capAt Spectral.Input.State.cellLimit
  ring
