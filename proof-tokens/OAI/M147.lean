import OAI.M151
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Beal.WindowPrice.Recession
noncomputable section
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

/-- Denominator primes. -/
def _root_.Band.denominators :=
  Real.primeEstimatePrimes F Real.log J C D.lo I.lo \ Real.primeEstimatePrimes F Real.log J C D.hi
      I.hi

/-- Sum of logs of denominator primes. -/
def _root_.Band.denLog := ∑ «p» ∈ I.denominators D, Real.log p.val
variable {I D «p»}

lemma _root_.NeutralSubstitution.mem_denominators :
    «p» ∈ I.denominators D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [Band.denominators, PrimeEstimate.mem_primes, Real.log_le_log_iff eK NumberTheory.prime_pos
      F D.pos.div_pos
      I.pos,
    Real.log_le_log_iff eK NumberTheory.prime_pos F D.hi_pos.div_pos I.hi_pos,
    I.pos.le_div_iff₀, I.hi_pos.le_div_iff₀]

lemma _root_.LE.le.denominators_anti I : Antitone <| Band.denominators I := fun D D' h «p» hp =>
    NeutralSubstitution.mem_denominators.mpr mk F (NeutralSubstitution.mem_denominators.mp
        hp).1.trans J mk Band.le_iff.mp h Band.le_iff.mp
    h |>.2 |>.trans_lt F NeutralSubstitution.mem_denominators.mp hp

variable (h : PrimeEstimate.Result)
include h

lemma _root_.PrimeEstimate.Result.theta_limit :
    Filter.atTop.Tendsto (ν x (∑ «p» ∈ x.log.primeEstimatePrimes, Real.log p.val) / x) F 𝓝 1 := by
  let receipt c hc hc' := h.theta
  have : Filter.Tendsto (ν x Real.exp _) .. :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
      Filter.Tendsto.const_mul_atTop hc <| Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply this.squeeze_zero' (by simp) _
  filter_upwards [Filter.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually hc'] with x hx h'
  rw [Real.exp_sub, hx.exp_log] at h'
  rwa [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, hx.abs_of_pos, Real.exp_neg, hx.div_le_iff₀,
    mul_comm]

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def _root_.LT.lt.logBand {g : ℝ} : OVal g → ℝ → Band :=
  μ hg t ⟨_, g.exp * t.exp, Real.exp_pos _, lt_mul_of_one_lt_left eK Real.exp_pos
      <| Real.one_lt_exp_iff.mpr hg⟩

omit h in
@[simp] lemma _root_.NeutralSubstitution.logBand_lo {g } (hg : OVal g) t : V hg.logBand t lo =
    t.exp := rfl

omit h in
@[simp] lemma _root_.NeutralSubstitution.logBand_hi {g } (hg : OVal g) t : V hg.logBand t hi =
    g.exp * t.exp := rfl

end

/-! ### Periods and coverings -/

/-- Two phases agree to within `δ`, modulo `L`. -/
def _root_.Real.neutralSubstitutionClose (δ L x y : ℝ)  := ∃ n : ℤ, |x - y - n * L| ≤ δ

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def _root_.Nat.Primes.Covers («p» : Nat.Primes) {ι : Type} (D : ι → Band)  :=
  J OVal «u» ∃ (i : ι) (n : ℤ), T p.val ℝ ^n * «u» ∈ D i

open NumberField Classical
section
variable {«K»} [Field «K»] [NumberField «K»]

/-- A (two-entry) row. -/
abbrev _root_.NeutralSubstitution.Row («R» : Type*) := Fin 2 → «R»

/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure _root_.NeutralSubstitution.Box («K» : Type) where
  b : Fin 2 → NeutralSubstitution.Row «K»
  «w» : Fin 2 → ℝ
section
omit [NumberField «K»] in
/-- Standard box. -/
def _root_.NeutralSubstitution.Box.std : NeutralSubstitution.Box «K» := mk Res Pi.basisFun 0
variable («B» : NeutralSubstitution.Box «K») (v : FinPlace «K»)

omit [NumberField «K»] in
def _root_.NeutralSubstitution.Box.det  := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field «K»] [NumberField «K»] in
def _root_.NeutralSubstitution.Box.vol  := S i B.w i
def _root_.NeutralSubstitution.Box.UnitDet  := v.abv B.det = 1
def _root_.NeutralSubstitution.Box.Exact  := Q i E a v.abv a = Real.exp F B.w i

def _root_.NeutralSubstitution.Box.Contains x   :=
  ∃ c : Fin 2 → «K», (Q i v.abv F c i ≤ Real.exp F B.w i) ∧ x = S i c i • B.b i
@[simp] lemma _root_.NeutralSubstitution.Box.unitDet_std : NeutralSubstitution.Box.std.UnitDet v :=
    by
      simp [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det,
          NeutralSubstitution.Box.std]

omit [NumberField «K»] in
@[simp] lemma _root_.NeutralSubstitution.Box.vol_std : (NeutralSubstitution.Box.std :
    NeutralSubstitution.Box «K»).vol = 0 := by
      simp [NeutralSubstitution.Box.std, NeutralSubstitution.Box.vol]

@[simp] lemma _root_.NeutralSubstitution.Box.exact_std : NeutralSubstitution.Box.std.Exact v := by
  intro
  use 1
  simp [NeutralSubstitution.Box.std]

/-!
## Triangularization

Scale the frame rows by elements whose absolute values are the two rounded
radii. Pivot on the larger first entry. In the resulting triangle, fixing
the first coordinate leaves just one scalar condition on the second.
-/

lemma _root_.FinPlace.boxTriangle (hd: B.UnitDet v) {«E»}: «E»
    = v.step.log ∨ «E» = 0 ∧ B.Exact v → ∃ l t z ,(«E» = 0 →
    «B» = NeutralSubstitution.Box.std → l = 0 ∧ t = 0 ∧ z = 0) ∧
      B.vol ≤ l + t + 2 * «E» ∧ (E a v.abv a = l.exp) ∧ (E a v.abv a = t.exp) ∧
      Q x v.abv F x 0 ≤ l.exp → v.abv (x 1 - z * x 0) ≤ t.exp → B.Contains v x := by
  intro he
  by_cases hs : «E» = 0 ∧ «B» = NeutralSubstitution.Box.std
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨0, 0, 0, by simp, by simp, mk 1 by simp, mk 1 by simp, names x hx hy receipt x J J⟩
  simp_all [NeutralSubstitution.Box.std]
  simpa [NeutralSubstitution.Box.std] using Pi.basisFun .. |>.sum_repr x |>.symm
  have round i : E a v.abv a ≤ Real.exp F B.w i ∧ Real.exp C F B.w i «E» ≤ v.abv a
  rcases he with rfl | ⟨rfl, h⟩
  let receipt n h₁ h₂ := exists_mem_Ico_zpow V B.w i exp_pos v.one_lt_step
  let mk a ha := v.valuation_surjective «K» F WithZero.exp n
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
  rw [show this = «u» 0 * «u» 1 * B.det
      by
          simp [this, a, NeutralSubstitution.Box.det]; ring, map_mul, map_mul, hd, mul_one,
              NeutralSubstitution.Box.vol, Fin.sum_univ_two]
  convert mul_le_mul F hl 0 F hl 1 V Real.exp_pos _ le <| v.abv.nonneg _
  rw [← Real.exp_add]
  grind
  have lift c d (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v <| c • a 0 + d • a 1
  use ν i ![c,d] i * «u» i
  constructor
  intro i
  simp
  exact mul_le_of_le_one_left eK v.abv.nonneg (by fin_cases i <;> assumption) R hu i
  simp [ a, SemigroupAction.mul_smul]
  unfold this at hD
  generalize a 0 = x, a 1 = y at hD lift
  wlog hp : v.abv F y 0 ≤ v.abv F x 0 generalizing x y
  refine this y x J (by grind [add_comm]) hp.le_of_not_ge
  rwa [mul_comm F y 0, mul_comm F y 1, ← neg_sub <| _ * y 1, AddGroupSeminormClass.map_neg_eq_map]
  have := v.abv.pos_iff.mp <| Real.exp_pos _ R hD
  have h : x 0 ≠ 0
  intro h
  simp_all
  let z := x 1 / x 0
  let t := y 1 - z * y 0
  have : x 0 * t = x 0 * y 1 - x 1 * y 0
  grind
  rw [← this, map_mul] at hD
  have := pos_of_mul_pos_right (Real.exp_pos _ R hD) <| v.abv.nonneg _
  have hl := v.abv.pos h
  refine ⟨_, _, z, by tauto, J,
    mk F x 0 hl.exp_log.symm, mk t this.exp_log.symm, J⟩
  rwa [← sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, hl.exp_log, this.exp_log]
  rw [hl.exp_log, this.exp_log]
  intro r hx hy
  let d := (r 1 - z * r 0) / t
  let c := (r 0 - d * y 0) / x 0
  have hd' : v.abv d ≤ 1
  rwa [map_div₀, this.div_le_one]
  suffices r = c • x + d • y from this.symm ▸ lift c d (by
    rw [map_div₀, hl.div_le_one, sub_eq_add_neg]
    refine v.isNonarchimedean .. R hx.max_le J
    simpa  using mul_le_of_le_one_left eK v.abv.nonneg hd' R hp) hd'
  funext i
  fin_cases i <;> simp  <;> grind

/-!
After triangularization, scale the two coordinates separately. An integral
basis grid trades excess accuracy on the first coordinate for accuracy on the second.
-/

end
end
section
variable {«K» : Type} [Field «K»] [NumberField «K»]
section
/-! ### Local conditions on rows -/

/-- A function supported at finite places in `S`. -/
def _root_.Finset.finitePart («S» : Finset <| FinPlace «K») (f : FinPlace «K» → ℝ) : Place «K» → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ «S» then f v else 0

lemma _root_.NeutralSubstitution.finitePart_mean «S» (f : FinPlace «K» → ℝ) :
    Real.HasMean F «S».finitePart f <| ∑ v ∈ «S», v.place.weight * f v := by
  have : Function.Light F «S».finitePart f := Place.eventually_iff_fin.mpr F
      S.finite_toSet.eventually_cofinite_notMem.mono μ _ h h.ite_eq_right
  use this
  have : Function.HasFiniteSupport ν v v.weight * «S».finitePart f v :=
    this.hasFiniteSupport.mul_right _
  rw [Function.gaugeMean, Place.finsum_split this]
  simp  [Finset.finitePart]
  rw [finsum_eq_sum_of_support_subset ..]
  apply rfl.sum_congr
  simp_all
  simp_all

/-- A function supported over `P`. -/
def _root_.Finset.primePart («P» : Finset Nat.Primes) (f : FnR Nat.Primes) : Place «K» → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ «P» then f v.resPrime else 0

variable («K») in
lemma _root_.NeutralSubstitution.primePart_mean «P» f :
    Real.HasMean («P».primePart («K» := «K») f) <| ∑ «p» ∈ «P», f «p» := by
  rw [← Weighted.sum_overPrimes «K» ..]
  convert NeutralSubstitution.finitePart_mean ..
  ext
  simp [Finset.finitePart, Finset.primePart]

/-- Large denominator places avoid any exceptional set. -/
lemma _root_.Band.denominators_eventually I {«Q» : FinPlace «K» → Prop} (h :
    tail v Filter.cofinite «Q» v) :
    E «B» Q D «B» ≤ D.lo → Q v v.resPrime ∈ Band.denominators I D → «Q» v := by
  let mk a ha := (Filter.eventually_cofinite.mp h |>.image ν v T v.resPrime.val ℝ).bddAbove
  use (a+1)*I.hi
  intro D hD v hv
  by_contra hq
  exact I.hi_pos.le_of_mul_le_mul_right F hD.trans V D.lt.trans F
      NeutralSubstitution.mem_denominators.mp hv le
      K not_gt ha (by tauto) R lt_add_one _
section
variable («F» : Spectral.Flag) (D : Band)

/-- Flag coefficient budgets (in log units). -/
def _root_.Spectral.Flag.flagRate (i : Fin 2)  :=
  if i = 0 then D.lo * J C F.w 2 else -D.hi * J C F.w 2
def _root_.Band.flagBox : NeutralSubstitution.Box «K» := ⟨μ i j F.mat i j, «F».flagRate D⟩
end

section
variable {«F» D } {v } {x : NeutralSubstitution.Row «K»} (hx : X Band.flagBox «F» D Contains v x)
include hx

end
variable (s : Spectral.Input «K») (φ : FinPlace «K» → Gal(«K»/ℚ))

/-- Local permitted row at a denominator place. -/
def _root_.Spectral.Input.Loose v  (x : NeutralSubstitution.Row «K»)  :=
  ∃ (a : «K») (b : NeutralSubstitution.Row «K»), v.abv a ≤ Real.exp M 2 F Real.log v.resPrime.val ∧
    (Q i v.abv F b i ≤ 1) ∧ Q i x i = a * s.L w s.slot φ v i + b i

variable («S» : Finset F FinPlace «K») (D )

/-- The local requirements on an auxiliary row at a finite place. -/
structure _root_.Spectral.Input.neutralSubstitutionLocal v x  where
  flag : v ∈ «S» → X Band.flagBox F s.flag v D Contains v x
  integral : v ∉ «S» → v.resPrime ∉ s.band.denominators D → Q i v.abv F x i ≤ 1
  loose : v ∉ «S» → s.Loose φ v x

/-- The requirements, with discount `d` at infinity. -/
structure _root_.Spectral.Input.Admits d (D : Band) (x : NeutralSubstitution.Row «K»)  where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace «K») i, v F x i ≤ Real.exp (-D.hi * d)
  fin : Q v s.neutralSubstitutionLocal φ «S» D v x

variable {s φ «S» D} in
lemma _root_.Spectral.Input.Admits.restrict {d D' x } (h : s.Admits φ «S» d D x)
    (hd : Z d) (hD : D' ≤ D) : s.Admits φ «S» d D' x where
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
    integral hv hp := h.fin v |>.integral hv (hp <| LE.le.denominators_anti _ hD ·)
    loose := h.fin v |>.loose }
def _root_.Spectral.Input.denRate : Place «K» → ℝ := Finset.primePart F
    s.band.denominators D ν «p» 2 * Real.log p.val

def _root_.Spectral.Input.flagTotal  := ∑ v ∈ «S», v.place.weight * J C V s.flag v «w» 2
def _root_.Spectral.Input.flagPart  := «S».finitePart ν v V s.flag v «w» / 2

end
section

/-- The projective row height is the weighted sum of local log sup norms. -/
def _root_.NeutralSubstitution.Row.rowHeight (x : NeutralSubstitution.Row «K»)  :=
    Function.gaugeMean
    ν v Real.log <| v.abvMax x

lemma _root_.Ne.rowMean {x : NeutralSubstitution.Row «K»} : x ≠ 0 → x.rowHeight.HasMean (Real.log <|
    ·.abvMax x) := by
  intro hx
  use J
  rfl
  let mk i hi := Function.ne_iff.mp hx
  filter_upwards [(Filter.eventually_all.mpr ν j by
    by_cases h : x j = 0
    simp_all
    exact h.eventually_one.mono μ _ h h.le : ∀ᶠ v : Place «K» in Filter.cofinite, Q j v.abv F x j ≤
        1),
        hi.eventually_one] with v hv hv'
  have : v.abvMax x = 1 := v.abvMax_le zero_le_one hv K antisymm hv'.symm.le.trans <|
      v.le_abvMax eK Set.finite_range i
  change Real.log _ = 0
  simp_all

variable {s φ } {«S» : Finset F FinPlace «K»}
  {d } {D x }
section
variable (hx : Spectral.Input.Admits s φ «S» d D x)
include hx

/-- Combining bounds at flagged places with the other row bounds. -/
lemma _root_.Spectral.Input.Admits.height_estimate (f : FinPlace «K» → ℝ)
    (hf : J Local v «S» Real.log
    F v.place.abvMax x ≤ f v) :
    x.rowHeight ≤ -D.hi * d + 2 * s.band.denLog D + ∑ v ∈ «S», v.place.weight * f v := by
  rw [Band.denLog, Finset.mul_sum]
  apply hx.ne.rowMean.le F V V Real.hasMean_arch _ add Res NeutralSubstitution.primePart_mean add
      Res NeutralSubstitution.finitePart_mean
  rintro (v | v)
  simp only [Place.gaugeArch, Finset.primePart, Finset.finitePart, Place.isInf_inf,
      add_zero]
  exact Real.log_le_iff_le_exp W Place.abvMax_pos _ eK Set.finite_range hx.ne K mpr Place.abvMax_le
      _ V Real.exp_pos _ le <| hx.small v
  rw [Real.arch_eq_zero <| by simp, zero_add, Finset.finitePart]
  split
  exact hf _ ‹_› K trans le_add_of_nonneg_left <| by
    rw [Finset.primePart]
    positivity
  simp
  exact V Real.log_le_iff_le_exp W Place.abvMax_pos _ eK Set.finite_range hx.ne mpr W
      Place.abvMax_le _ V Real.exp_pos _ le ν i by
      rw [Finset.primePart]
      split
      · let receipt a b receipt ha hb h := hx.fin v |>.loose ‹_›
        rw [h i]
        refine v.isNonarchimedean .. R max_le (J) F V hb i trans J
        simp
        exact mul_le_of_le_one_right eK v.abv.nonneg eK v.abv_le_one R ha
        exact Real.one_le_exp_iff.mpr <| by positivity
      simpa  using hx.fin v |>.integral ‹_› ‹_› _

lemma _root_.Spectral.Input.Admits.flag_sup v : v ∈ «S» → Real.log F v.place.abvMax x ≤ D.lo * J C
    V s.flag v «w» 2 := ν hv V
    Real.log_le_iff_le_exp W Place.abvMax_pos _ eK Set.finite_range hx.ne mpr W Place.abvMax_le _ V
      Real.exp_pos _ le ν i by
  let «F» := s.flag v
  obtain ⟨c, hc, rfl⟩ := hx.fin v |>.flag hv
  have hb j : v.abv (c j * F.mat j i) ≤ Real.exp ..
  simp
  refine mul_le_of_le_one_right eK v.abv.nonneg F v.abv_le_one Res F.mat R V hc j trans J
  apply Real.exp_le_exp.mpr
  simp only [Band.flagBox, Spectral.Flag.flagRate]
  split
  rfl
  exact mul_le_mul_of_nonneg_right F V neg_nonpos.mpr D.hi_pos.le trans D.pos.le F
      F.w_nonneg.div_nonneg zero_le_two
  rw [Fin.sum_univ_two]
  exact v.isNonarchimedean .. R max_le F hb 0 F hb 1

lemma _root_.Spectral.Input.Admits.rowHeight_upper : Z d → s.band.denLog D ≤ D.lo * s.band.width →
    x.rowHeight ≤ D.lo * B
    M 2 s.band.width F s.flagTotal «S» := by
  intro hd hden
  apply hx.height_estimate _ hx.flag_sup |>.trans
  rw [mul_add, Spectral.Input.flagTotal, Finset.mul_sum]
  apply add_le_add
  linarith [D.hi_pos.le.mul_nonneg hd]
  grind
end

def _root_.NeutralSubstitution.Row.neutralSubstitutionSigned («F» : Spectral.Flag) (x :
    NeutralSubstitution.Row «K»)  :=
  if F.cross x = 0 then -F.w/2 else F.w/2
variable (s φ «S»)

/-- A good band: there is a basis of admissible rows. -/
def _root_.Spectral.Input.HasBasis d D   :=
  ∃ b : Module.Basis F Fin 2 «K» _, Q i Spectral.Input.Admits s φ «S» d D <| b i

end

/-! ### Choosing auxiliary bands -/
variable (s φ ) («S» : Finset F FinPlace «K»)

/-- Auxiliary bands and rows for discount `d`, covering a period. -/
structure _root_.Spectral.Input.Aux d «p» m where
  D : Fin m → Band
  cover : Nat.Primes.Covers «p» D
  χ : m.Fin → Module.Basis F Fin 2 «K» F NeutralSubstitution.Row «K»
  admits : Q i Q j Spectral.Input.Admits s φ «S» d F D i <| χ i j

set_option maxHeartbeats 400000 in
theorem _root_.Spectral.Input.neutralSubstitutionAuxiliary :
    PrimeEstimate.Result → (∀ v ∉ «S», V s.flag v «w» = 0) →
    ∀ᶠ d in 𝓝[<] s.band.width, E z ∃ «C» > 0,
      Q «R» E «p» «R» ≤ Real.log p.val ∧ ∃ m : ℕ, m ≤ «C» * Real.log p.val ∧
        Q «B» ∃ a : Spectral.Input.Aux s φ «S» d «p» m,
          (Q i «B» ≤ V a.D i lo) ∧ Q i V a.D i lo / V a.D i hi = z := by
  intro hpnt hS
  have det v D : (Band.flagBox («K» := «K») (s.flag v) D).det = 1
  simpa [Band.flagBox, NeutralSubstitution.Box.det, Matrix.det_fin_two] using congrArg (Int.cast
      («R» := «K»)) (s.flag
      v).det
  have loose :     tail v Filter.cofinite ∃ «B» : NeutralSubstitution.Box «K», B.UnitDet v ∧ B.Exact
      v ∧
      B.vol = 2 * Real.log v.resPrime.val ∧ Q x B.Contains v x → Spectral.Input.Loose s φ v x
  obtain ⟨i, hi⟩ : E i T F s.x i «K» ≠ 0
  by_contra! h
  exact s.x_ne_zero <| funext J w Subtype.ext h
  filter_upwards [(Filter.eventually_all.mpr ν τ Place.eventually_iff_fin.mp
      <| Not.eventually_one <| by rw [s.slot_eq]; simp_all : ∀ᶠ v :
          FinPlace «K»
        in Filter.cofinite, Q τ v.abv G s.L F s.slot τ i = 1)] with v hv
  let : NeutralSubstitution.Box «K» :=
    ⟨![(s.L w s.slot φ v ·), Pi.single C 1 i 1],
      ![2 * Real.log v.resPrime.val, 0]⟩
  refine ⟨this, J, J, by simp [this, NeutralSubstitution.Box.vol], J⟩
  fin_cases i <;> simpa [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det, this] using
      hv _
  intro j
  fin_cases j
  use (v.resPrime.val : «K»)⁻¹^2
  simp [v.abv_resPrime, this, two_mul, Real.exp_add, sq, Real.exp_log <| NumberTheory.prime_pos _]
  use 1
  simp [this]
  rintro x ⟨c, hc, rfl⟩
  refine ⟨_, _, hc 0, J, ν j rfl⟩
  intro j
  simp [this, Pi.single_apply]
  split <;> simp_all [this]
  have mean x : Real.HasMean (fun v : Place «K» => Real.log <| v.abv x) 0 :=
    mk F Place.hasFiniteSupport_log _ Place.product_formula _
  obtain ⟨ρ, hr, «C», hL⟩ : ∃ ρ > s.band.width, E «C» ∀ {d D x}, Spectral.Input.Admits s φ «S» d D
      x →
    Z d → Band.denLog s.band D ≤ D.lo * s.band.width →
    D.lo * C B ρ d M 2 s.band.width ≤ S.card * NeutralSubstitution.Row.rowHeight x + «C»
  have auxLemma («F» : Spectral.Flag) (v : FinPlace «K») :
    ∃ «C» ≥ 0, ∀ x : NeutralSubstitution.Row «K», F.cross x ≠ 0 →
      Real.log F v.place.abvMax x ≤
        Real.log w v.abv F.cross x + B F NeutralSubstitution.Row.rowHeight x «C» / v.place.weight
  let «C» := Real.log <| ‖F.α 0‖ + ‖F.α 1‖
  use Max.max «C» 0, le_max_right ..
  intro x hx
  have hne : x ≠ 0
  rintro rfl
  simp [Spectral.Flag.cross] at hx
  let g «w» := Real.log F w.abvMax x + Place.gaugeArch «w» «C» - Real.log w w.abv F.cross x
  have hg : Real.HasMean g (NeutralSubstitution.Row.rowHeight x+«C» - 0)
  apply V V Ne.rowMean hne add F Real.hasMean_arch «C» add
  have h := mean F F.cross x
  exact ⟨h.light.hasFiniteSupport.neg, by
    rw [← h.eq]
    simp [Function.gaugeMean, finsum_neg_distrib]⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  simpa [g, Place.gaugeArch, mul_comm]
    using (by
    rw [← hg.eq]
    refine single_le_finsum _ F hg.light.hasFiniteSupport.mul_right _ ν «w» mul_nonneg
        w.weight_pos.le <| sub_nonneg.mpr J
    rw [Real.log_le_iff_le_exp <| w.abv.pos hx, Real.exp_add, Real.exp_log <| w.abvMax_pos F
        Set.finite_range _
      hne]
    have hb i := w.le_abvMax F Set.finite_range x i
    cases «w» with
    | fin «u» =>
      rw [Real.arch_eq_zero <| by simp, Real.exp_zero, mul_one]
      exact F.abv_cross_le .. |>.trans <| by simp_all
    | inf «u» =>
      rw [Place.gaugeArch, if_pos <| by simp, mul_comm .., Spectral.Flag.cross, sub_eq_add_neg]
      refine Place.inf «u» |>.abv.add_le .. |>.trans
        <| le_trans J <| mul_le_mul_of_nonneg_right F Real.le_exp_log _
          (Place.inf «u» |>.abvMax_pos F Set.finite_range _ hne).le
      rw [AddGroupSeminormClass.map_neg_eq_map, map_mul, map_mul, add_mul]
      have hi i : V Place.inf «u» abv _ = ‖F.α i‖ := u.map_intCast _
      rw [hi, hi]
      gcongr <;> apply hb : v.place.weight * g v.place ≤
          NeutralSubstitution.Row.rowHeight x+«C» - 0).trans <|
              by simp
  let receipt ρ hr hr' := s.stable
  choose «C» hc hc' using ν v auxLemma F s.flag v v
  use ρ, hr, ∑ v ∈ «S», «C» v
  intro d D x hx hd hden
  let f v := -D.lo * NeutralSubstitution.Row.neutralSubstitutionSigned F s.flag v x +
      (NeutralSubstitution.Row.rowHeight x + «C»
      v) / v.place.weight
  have hn : Z x.rowHeight
  let mk i hi := Function.ne_iff.mp hx.ne
  exact mean _ |>.le F Ne.rowMean hx.ne ν v Real.log_le_log F v.abv.pos hi
      <| v.le_abvMax F Set.finite_range x i
  have := hx.height_estimate f <| by
    intro v hv
    dsimp  [f, NeutralSubstitution.Row.neutralSubstitutionSigned]
    split
    refine hx.flag_sup v hv |>.trans <| le_add_of_le_of_nonneg (by linarith) J
    exact div_nonneg G add_nonneg hn F hc v v.place.weight_pos.le
    rename_i hne
    refine hc' v x hne |>.trans <| add_le_add_left J _
    let receipt c hc hx := hx.fin v |>.flag hv
    have he : (s.flag v).cross x = c 1
    have := det v D
    simp_all [Spectral.Flag.cross, Band.flagBox, NeutralSubstitution.Box.det]
    grind
    apply (V Real.log_le_iff_le_exp F v.abv.pos hne mpr <| he ▸ hc 1).trans
    exact mul_le_mul_of_nonneg_right F neg_le_neg D.lt.le
      <| div_nonneg V s.flag v w_nonneg zero_le_two
  simp only [f,mul_add, mul_div_cancel₀ _ (Place.weight_pos _).ne', mul_left_comm _
      J M D.lo] at this
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_left (by
    apply hr' x hx.ne |>.trans
    refine finsum_eq_sum_of_support_subset _ J |>.le
    exact μ v hv by_contra ν h by
      apply hv
      simp [ hS v h] : ρ ≤ ∑ v ∈ «S», v.place.weight *
          NeutralSubstitution.Row.neutralSubstitutionSigned ..) D.pos.le,
        mul_le_mul_of_nonneg_right D.lt.le hd]
  let I := s.band
  have den {g} (hg : OVal g) : g
    < I.len → Filter.atTop.Tendsto (ν t Band.denLog I F hg.logBand t / t.exp) F 𝓝 (1 / I.lo - g.exp
        /
        I.hi)
  intros
  let := g.exp_pos.div_pos I.hi_pos
  have scale {a} (ha : OVal a) : Filter.atTop.Tendsto
    (ν t (∑ «p» ∈ Real.primeEstimatePrimes <| Real.log <| a * t.exp, Real.log p.val) / Real.exp t) F
        𝓝 a
  have := V hpnt.theta_limit.comp F Real.tendsto_exp_atTop.const_mul_atTop ha mul_const a
  grind
  refine Filter.Tendsto.congr' (.of_forall ν t J) w V scale F one_div_pos.mpr I.pos sub
      scale this
  dsimp
  rw [Band.denLog, Band.denominators, LT.lt.logBand,
      X one_div_mul_eq_div I.lo t.exp symm,
      mul_div_right_comm _, Finset.sum_sdiff_eq_sub, sub_div]
  intro «p» hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans G Real.log_le_log F this.mul_pos t.exp_pos G mul_le_mul_of_nonneg_right (by
    rw [I.hi_pos.div_le_div_iff₀ I.pos, one_mul, ← I.pos.le_div_iff₀, ← Band.exp_len]
    gcongr) t.exp_pos.le
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds s.band.width_pos,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds
      <| show 2 * s.band.width - ρ < s.band.width by linarith]
    with d hd hd₀ hd'
  let a := ρ + d - 2 * s.band.width
  have : ∀ᶠ g in 𝓝[>] 0, ∀ hg : OVal g,
    tail t Filter.atTop E x Spectral.Input.Admits s φ «S» d G LT.lt.logBand hg t x
  have hA := S.finite_toSet
  let «E» v := if v ∈ (↑«S» : Set (FinPlace «K»)) then v.step.log else 0
  let «C» := Real.log 2 + |Gauge.spanLoss «K»| - Gauge.spanLoss «K» + Gauge.fieldLoss «K» +
      «E».away.gaugeMean
  let mk «B» hB := s.band.denominators_eventually F
      S.finite_toSet.eventually_cofinite_notMem.and loose
  have h D (hD : «B» ≤ D.lo) (hd : «C»-(2*s.band.denLog D + C D.lo D.hi*s.flagTotal
      «S»)/2≤-D.hi*d) :
      E x Spectral.Input.Admits s φ «S» d D x
  have h v :
      E «F» F.UnitDet v ∧ (v ∉ «S» → F.Exact v) ∧
        s.denRate D F .fin v + C D.lo D.hi * s.flagPart «S» F .fin v ≤ F.vol ∧
        (v ∉ «S» → v.resPrime ∉ s.band.denominators D → «F» = NeutralSubstitution.Box.std) ∧
        Q x F.Contains v x → Spectral.Input.neutralSubstitutionLocal s ..
  simp  [Spectral.Input.denRate, Finset.primePart, Spectral.Input.flagPart, Finset.finitePart]
  by_cases hp : v.resPrime ∈ s.band.denominators D
  let receipt hn «F» mk hu receipt he hv hl := hB D hD v hp
  change v ∉ «S» at hn
  use «F»
  simp [hp, hn, hv, hu, he]
  intro x hx
  use (by tauto), (by tauto), k hl _ hx
  by_cases hv : v ∈ «S»
  use D.flagBox F s.flag v
  simp [NeutralSubstitution.Box.UnitDet, det, hv, hp]
  simp [NeutralSubstitution.Box.vol, Band.flagBox, Spectral.Flag.flagRate, sub_eq_add_neg, add_mul]
  intro x hx
  use Function.const _ hx, (by tauto), (by tauto)
  use NeutralSubstitution.Box.std
  simp [hv, hp]
  intro x hx
  have this i : v.abv F x i ≤ 1
  obtain ⟨c, hc, rfl⟩ := hx
  simpa [NeutralSubstitution.Box.std, Pi.single_apply] using hc i
  use (by tauto), this, Function.const _ ⟨0, x, by
     simpa using
      V Real.exp_pos _ le, this, by simp⟩
  choose «F» hu he hf hstd hlocal using h
  have hc : tail v Filter.cofinite «F» v = NeutralSubstitution.Box.std :=
    (S.finite_toSet.eventually_cofinite_notMem.and V Finset.finite_preimage _
        eventually_cofinite_notMem |>.mono
      (by tauto))
  rw [Band.denLog, Finset.mul_sum, Spectral.Input.flagTotal] at hd
  unfold «C» at hd
  choose l t z hs hv hl ht hbox using ν v by
    apply FinPlace.boxTriangle _ v F hu v («E» := «E» v)
    grind
  have h0 := V (hA.eventually_cofinite_notMem.mono μ _ h
      h.ite_eq_right).and hc mono μ v h hs v h.1 h.2
  have hl0 := h0.mono μ _ h h.1
  have ht0 := h0.mono μ _ h h.2.1
  have  := by
    apply (NeutralSubstitution.primePart_mean «K» (s.band.denominators D) (ν «p» 2 * Real.log p.val)
        |>.add <| NeutralSubstitution.finitePart_mean
        .. |>.const_mul
        _).le w V hl0.light_away.hasMean.add ht0.light_away.hasMean add
            (Filter.Eventually.light_away F
        hA.eventually_cofinite_notMem.mono μ _ h h.ite_eq_right).hasMean.const_mul 2
    rintro (v|v)
    simp [Function.away, Finset.primePart, Finset.finitePart]
    exact hf v R hv v
  let mk b receipt hb0 hb hb' := ht0.gaugeScaled ht
  by_cases  l.away.gaugeMean ≤ t.away.gaugeMean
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
  exact hb' «w» R Real.exp_le_exp.mpr <| by linarith [abs_nonneg <| Gauge.spanLoss «K»,
      one_lt_two.log_pos]
  let mk a receipt ha0 ha ha' := hl0.gaugeScaled hl
  let s := C l.away.gaugeMean t.away.gaugeMean / 2
  let mk c hc := (by
    let a v := z v * a / b
    have ha : tail v Filter.cofinite a v = 0 := h0.mono μ v h by grind
    have hs := Filter.eventually_cofinite.mp ha
    let mk d hd := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 «K»)) hs.toFinset a
    have : T d.val «K» ≠ 0
    simp
    have den v : ∃ z : 𝓞 «K», z = d.val * a v
    by_cases h : a v = 0
    simp_all
    exact hd v <| hs.mem_toFinset.mpr h
    choose z hz using den
    have hs := Filter.eventually_cofinite.mp (by
      filter_upwards [Place.eventually_iff_fin.mp this.eventually_one] with v hv
      exact hv.ge : ∀ᶠ v : FinPlace «K» in Filter.cofinite, 1 ≤ v.abv d.val)
    choose n hn using fun v : FinPlace «K» => exists_pow_lt_of_lt_one F v.abv.pos this
        v.one_lt_step.inv_lt_one_of_one_lt₀
    simp_rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hn
    obtain ⟨b,hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      _ n (Local v v.prime)
      (cap cap μ h e h <| IsDedekindDomain.HeightOneSpectrum.ext e) (z ·)
    use b / d.val
    intro v
    rw [div_sub' this, ← hz, map_div₀, div_le_iff₀ <| v.abv.pos this,one_mul]
    by_cases h : 1 ≤ v.abv d.val
    exact v.abv_le_one C b F z v R h
    simpa using (Res v.mem_pow_iff G hb v F hs.mem_toFinset.mpr h |>.trans_lt F hn v).le
    : E c ∀ v : FinPlace «K», v.abv C c (z v * a / b) ≤ 1)
  let receipt x y receipt hx0 hx receipt hy hx' hy' := (by
    have hs : Z s
    unfold s
    linarith
    let b := integralBasis «K»
    let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 «K»
    let z («u» : FnZ I) := S i T F «u» i ℚ • b i
    have repr «u» i : b.repr F z «u» i = «u» i := b.repr_sum_self _ i
    have int «u» : IsIntegral ℤ <| z «u»
    apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    apply isIntegral_algebraMap.mul
    rw [integralBasis_apply ..]
    exact RingOfIntegers.basis «K» i |>.prop
    have norm {x r } (h : Q i |_| ≤ r.exp) («w» : InfinitePlace «K») :
        «w» x ≤ Real.exp B r F Gauge.spanLoss «K»
    rw [Real.exp_add, ← b.sum_repr x]
    apply le_trans (b := S i «w» _) Res «w».1.sum_le
    apply le_trans _ <| mul_le_mul_of_nonneg_left w X le_ciSup V Set.finite_range _ bddAbove «w»
        trans Real.le_exp_log _ V Real.exp_pos _ le
    rw [Finset.mul_sum]
    gcongr
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
    exact mul_le_mul_of_nonneg_right F h i <| «w».1.nonneg _
    let := ⌊s.exp⌋₊+1
    let v («u» : I → Fin u this) i : ℤ := «u» i
    let f «u» i : ℝ := b.repr M c  w z v «u» i
    let g «u» i := Int.fract G f «u» i * this
    let bin «u» i : this.Fin := ⟨⌊g «u» i⌋₊,
      (Nat.floor_lt <| by positivity).mpr
        <| mul_lt_of_lt_one_left (by positivity) <| Int.fract_lt_one _⟩
    obtain ⟨«u»,t,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bin <| by
      simp
      exact Nat.pow_lt_pow_left this.lt_succ_self Fintype.card_pos.ne'
    refine ⟨z F v «u» - z F v t, z ν i ⌊f «u» i⌋ - ⌊f t i⌋, J,
      int _ |>.sub <| int _, int _, norm J, norm J⟩
    intro h
    apply ne
    funext i
    simpa [repr, v, Fin.ext_iff] using congrArg J F b.repr i <| sub_eq_zero.mp h
    intro
    rw [map_sub, Finsupp.sub_apply, repr, repr]
    push_cast
    apply le_trans _ (by
    simp  [this,  Real.exp_add, zero_lt_two.exp_log]
    linarith [s.exp_pos.le.floor_le, Real.one_le_exp hs] : this ≤ Real.exp _)
    unfold v
    rw [abs_le]
    norm_cast
    rw [Int.subNatNat_eq_coe]
    omega
    intro i
    simp only [mul_sub, map_sub, Finsupp.sub_apply, repr]
    push_cast
    have h a := Nat.floor_le <| show Z g a i from by positivity
    have «k» a := Nat.lt_floor_add_one <| g a i
    rw [Real.exp_neg, ← one_div, s.exp_pos.le_div_iff₀]
    apply X mul_le_mul_of_nonneg_left (by
        simpa [this] using Nat.lt_floor_add_one _ |>.le: Real.exp s
        ≤ this) F abs_nonneg _ trans
    rw [← abs_of_nonneg <| this.cast_nonneg (α := ℝ), ← abs_mul]
    convert (by
      rw [abs_sub_le_iff]
      have := congrArg (Nat.cast : FnR ℕ) G congrArg Fin.val F e.congrFun i
      constructor <;> linarith [h «u»,h t,«k» «u»,«k» t] : |g «u» i - g t i| ≤ 1)
    unfold g Int.fract
    ring
    : ∃ x y , x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      (∀ «w» : InfinitePlace «K», «w» x ≤ Real.exp (s + Real.log 2 + Gauge.spanLoss «K»)) ∧
      ∀ «w» : InfinitePlace «K», «w» C M c x  y ≤ Real.exp (-s + Gauge.spanLoss «K»))
  let := c*x-y
  use ![a*x, b*this], (ha0.mul_ne_zero hx0 <| congrFun · 0)
  swap
  intro v
  apply hlocal
  have hx := FinPlace.isIntegral_iff _ hx v
  apply hbox
  simp
  exact mul_le_of_le_one_right F v.abv.nonneg _ hx R ha v
  let := b*this - z v*M a x
  change v.abv this ≤ _
  rw [show this = b*C M C c  J C  M  F z v  a  b x  y by field_simp; ring, map_mul]
  refine mul_le_of_le_one_right F v.abv.nonneg _ (J) R hb v
  rw [sub_eq_add_neg]
  refine v.isNonarchimedean .. R max_le J J
  rw [map_mul]
  exact mul_le_of_le_one_right F v.abv.nonneg _ hx R hc v
  simp
  exact FinPlace.isIntegral_iff y hy v
  · intro «w»
    refine Fin.forall_fin_two.mpr mk J J
    all_goals simp
    apply mul_le_mul F ha' «w» F hx' «w» F «w».1.nonneg _ V Real.exp_pos _ le |>.trans
    swap
    apply mul_le_mul F hb' «w» F hy' «w» F «w».1.nonneg _ V Real.exp_pos _ le |>.trans
    all_goals
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold s
      linarith [le_abs_self <| Gauge.spanLoss «K», one_lt_two.log_pos]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    <| (by
    apply ContinuousAt.eventually_lt
    fun_prop
    fun_prop
    simp [Band.width] at hd ⊢
    linarith: tail g F 𝓝 _ 0-B M 2 C J C 1 s.band.lo J C F Real.exp g s.band.hi M C 1 F Real.exp g G
        Spectral.Input.flagTotal s «S»/2 < -Real.exp g*d).and <| gt_mem_nhds s.band.len_pos]
    with g hg'
  intro hg
  filter_upwards [(tendsto_const_nhds (x := «C») |>.div_atTop Real.tendsto_exp_atTop |>.sub
    <| den hg hg'.2 |>.const_mul 2 |>.add_const
      _ |>.div_const 2).eventually_le_const hg'.1,
    Real.tendsto_exp_atTop.eventually <| Filter.eventually_ge_atTop «B»] with t ht hB
  apply h _ hB
  simp
  field_simp at ht
  linarith
  let receipt b had mk hb hb' := (this.and
    <| Ioo_mem_nhdsGT s.band.len_pos).exists
  let g := b / 2
  have hg  := half_pos hb
  let := S.card * B M 2 s.band.width G Spectral.Input.flagTotal s «S» + |«C»|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, this < Real.exp _ * a :=
    (V Real.tendsto_exp_atTop.comp F tendsto_natCast_atTop_atTop.atTop_mul_const hg atTop_mul_const
        (by
      linarith)
      |>.eventually <| Filter.eventually_gt_atTop this).exists
  let A t := s.HasBasis φ «S» d F hg.logBand t
  let f (i : Fin N) := i.val * g + g
  have hf : tail t Filter.atTop E i A B t F f i := by
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 <| (had hb).and <| by
      filter_upwards [den hb hb' |>.eventually_le_const (by
        simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
        simp_all : 1 / s.band.lo - Real.exp b / s.band.hi < s.band.width)] with t ht
      exact V div_le_iff₀' F Real.exp_pos _ mp ht
    filter_upwards [Filter.eventually_ge_atTop t₀, Filter.eventually_ge_atTop 0] with t ht ht'
    let t' (n : ℕ) := t + n * g
    have ht₁ n := ht₀ F t' n <| ht.trans <| le_add_of_nonneg_right <| by positivity
    choose x hx using J T ht₁
    by_contra! hbad
    have heq n (hn : n ≤ N) : NeutralSubstitution.Row.rowHeight F x 0 =
        NeutralSubstitution.Row.rowHeight F x n
    induction n
    rfl
    rename_i n ih
    apply (ih <| by omega).trans
    by_contra hne
    apply hbad mk n hn
    · use basisOfLinearIndependentOfCardEqFinrank (by
        rw [LinearIndependent.pair_iff' (hx n).ne]
        intro a ha
        apply hne
        rw [← ha]
        symm
        rw [← zero_add (x n).rowHeight, ← V V mean a add (hx n).ne.rowMean eq,
            NeutralSubstitution.Row.rowHeight,
            Function.gaugeMean, Function.gaugeMean]
        refine finsum_congr ν v congrArg _ J
        rw [← Real.log_mul V v.abv.pos (by
            rintro rfl; exact (hx n.succ).ne <| by simpa using ha.symm)
            ne'
            G v.abvMax_pos F
            Set.finite_range _ (hx n).ne]
        simp  [Place.abvMax,
          Real.mul_iSup_of_nonneg _]
        :
          LinearIndependent «K» ![x n, x n.succ]) <| by simp
      simp
      constructor
      apply (hx n).restrict hd₀.le
      swap
      apply (hx n.succ).restrict hd₀.le
      all_goals
        simp [Band.le_iff, t', ← Real.exp_add, g, f]
        constructor <;> linarith
    apply X mul_lt_mul_of_pos_left hN F Real.exp_pos t not_ge
    have h := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
    rw [heq N le_rfl] at h
    have l := hL F hx N hd₀.le J receipt ht₁ N
    simp [t', Real.exp_add] at h l
    unfold this a
    nlinarith [Real.one_le_exp ht', le_abs_self «C», abs_nonneg «C», S.card.cast_nonneg (α := ℝ)]
  clear * - hf hpnt hg
  have mesh {x d } : Z x → OVal d → ∃ n : ℕ, T n ℝ ≤ x/d ∧ |n*d - x|
    ≤ d
  intro hx hd
  have := Nat.floor_le F hx.div_nonneg hd.le
  exact receipt _ this abs_le.mpr <| by
    constructor
    linarith [w hd.div_lt_iff₀.mp Nat.lt_floor_add_one J C x d]
    linarith [hd.le_div_iff₀.mp this]
  have auxLemma «R» {ε } : OVal ε → ∃ «p» : Nat.Primes, «R»
        ≤ Real.log p.val ∧
      Q «B» Q y ∃ t ≥ «B», A t ∧ Real.neutralSubstitutionClose ε F Real.log p.val t y
  have auxLemma N {ε } : OVal ε → ∃ «P» : Fin N → Nat.Primes,
    (Q i «R» ≤ Real.log V «P» i val) ∧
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
  let δ := d / u J C «T» d
  have hδ : OVal δ
  positivity
  let L i := Real.log V «P» i val
  obtain ⟨q, hq, hq'⟩ : ∃ «p» : Nat.Primes, «R» ≤ Real.log p.val ∧ Q i Real.neutralSubstitutionClose
      δ F L i F Real.log p.val d
  let receipt c hc hc' := hpnt.exists_prime
  have hfact i : Fact (OVal L i) := ⟨Nat.prime_log_pos _⟩
  let a i : AddCircle <| L i := T 1 ℝ
  obtain ⟨n,hn,⟨«p»,hp,hp'⟩,he,hR⟩ := ((mapClusterPt_zero_atTop_nsmul a |>.frequently
    («p» := ν x ‖x‖ < δ / 2)
    <| continuous_norm.continuousAt.eventually <| gt_mem_nhds <| by simpa ).and_eventually
    <| tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := k d).eventually
      <| hc'.and <| (by
    simp only [neg_mul]
    exact w Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_sqrt_atTop.const_mul_atTop hc
      |>.eventually_le_const <| half_pos hδ : tail x Filter.atTop Real.exp (-c * √x) ≤ δ / 2).and <|
        Filter.eventually_ge_atTop «R»).exists
  use «p», hR.trans hp.le
  intro i
  have := norm_le_pi_norm _ i |>.trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at this
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at this
  use round <| (L i)⁻¹ * n, by grind
  let D := Real.log q.val
  have hD : OVal D := Nat.prime_log_pos _
  refine ⟨Fin.cons q «P», J, D + «T»/d*D, by positivity, J⟩
  simpa [Fin.forall_fin_succ] using And.intro hq hP
  intro y
  obtain ⟨«k», hk⟩ := existsUnique_add_zsmul_mem_Ico hD .. |>.exists
  rw [zsmul_eq_mul, zero_add] at hk
  let t := y 0 + «k» * D
  let receipt x hx hxy := hc ν i y i.succ - t
  let receipt n hn hn' := mesh hx.1 hd
  have := hn.trans <| div_le_div_of_nonneg_right hx.2 hd.le
  use t + n * D, ⟨add_nonneg hk.1 <| by positivity,
    add_le_add hk.2.le <| mul_le_mul_of_nonneg_right this hD.le⟩
  simp  [Fin.forall_fin_succ, Fin.cons_zero]
  constructor
  use «k» + n
  dsimp [t, D]
  push_cast
  ring_nf
  simpa using hε.le
  intro i
  obtain ⟨j,hj⟩ := hxy i
  obtain ⟨m,hm⟩ := hq' i
  have hδ : n * δ ≤ d
  rw [← mul_div_assoc, div_le_iff₀ <| by positivity]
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
  have hL  := le_trans Res le_max_right hp
  have hL'  := zero_lt_one.trans_le hL
  let := ⌊Real.log p.val / d⌋₊ + 1
  use «p», le_trans Res le_max_left hp, this
  constructor
  rw [add_mul, one_div_mul_eq_div]
  simpa [this] using add_le_add F Nat.floor_le (by positivity) hL
  intro «B»
  choose t ht ha ht' using fun i : Fin this => hc «B» <| i.val * d - g/2
  choose χ hχ using ha
  refine ⟨.«mk» (ν i hg.logBand F t i) J χ hχ, ν i ht i R V lt_add_one _ le R Real.add_one_le_exp
      _, J⟩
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
  rw [← Real.exp_add, ← Real.le_log_iff_exp_le this,
    ← Real.log_lt_iff_lt_exp this,
        Real.log_mul X zpow_pos F NumberTheory.prime_pos «p» _ ne' hu.ne',
    Real.log_zpow]
  grind
end

/-- A family of signal pairs with depths, for neutral substitution. -/
structure _root_.Cone.Env.Signals «K» [Field «K»] [NumberField «K»] {«X» } (A : Cone.Env «X») («J» :
    Type) where
  cut : Beal.Cut
  y : «J» → «X» → Fin 2 → 𝓞 «K»
  typed : Q j A.Typed cut.I <| y j
  t : «J» → ℝ
section
variable {«K»} [Field «K»] [NumberField «K»] {«X»} {A : Cone.Env «X»}
  {«J»} (Y : A.Signals «K» «J») (s : Spectral.Input «K»)
def _root_.Cone.Env.Signals.Large  := (Q j s.band.width ≤ Y.t j) ∧ Q j Q v V s.flag v «w» / 2 ≤ Y.t
    j

@[simps] def _root_.Cone.Env.Signals.arg : «J» → Fin 2 → A.Tap «K» := μ j i ⟨Y.cut,
    ν a Y.y ..,
    Y.typed j |>.post (· i),
    0⟩

@[simps] def _root_.Cone.Env.Signals.flagArg : Spectral.Flag → «J» → Fin 2 → A.Tap «K» :=
    names «F» j
    i ⟨Y.cut,
    ν a S «k» F.mat .. * Y.y ..,
    Y.typed j |>.post (S «k» F.mat i «k» * · «k»),
    0⟩
variable [Fintype «J»]

/-- The exact taps, lowered by a common offset `d`. -/
def _root_.Cone.Env.Signals.taps d   := S j S i Real.testTap G Y.arg j i C F Y.t j d

/-- The flagged exact taps. -/
def _root_.Cone.Env.Signals.flagTaps «F»   :=
  S j S i Real.testTap W Y.flagArg «F» j i
    (Y.t j + if i = 0 then F.w / 2 else -J C F.w 2)
end
variable {«K»} [Field «K»] [NumberField «K»]

def _root_.Spectral.Input.Supply (s : Spectral.Input «K») {«X» «J» } [Finite «X»] [Nonempty «X»]
    [Fintype «J»]
    {A : Cone.Env «X»} (Y : A.Signals «K» «J») «T»  {κ : ℝ} (hk : OVal κ)
    δ v   :=
  J OVal a a ≤ 1 →
  ∀ (L : FinPlace.ScaledModel v κ) «W» x,
    W.Sees («T» + Y.taps 0 |>.scale a |>.read L) x →
    Q j Q τ L.Feeds «W» Y.cut ⟨τ, s.band.scale κ hk⟩ M a B F Y.t j δ
      μ i «w» S «k» s.L F s.slot τ «k» * Y.y j G x i «w» «k»

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def _root_.WindowPrice.System.neutralSubstitutionRule («P» : WindowPrice.System «K») s   :=
  ∀ {«X» «J» } [Finite «X»] [Nonempty «X»] [Fintype «J»] {A : Cone.Env «X»}
    (Y : A.Signals «K» «J») «T»,
  Y.Large s → T.Pure →
  ∀ {κ } (hk : OVal κ) {δ }, OVal δ → (tail v Filter.cofinite s.Supply Y «T» hk δ v) →
  Q «S» Q H (Q v V s.flag v «w» ≠ 0 → v ∈ «S») → Disjoint «S» H →
    ∑ v ∈ «S», v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» w Y.flagTaps s.flag v) +
    (∑ v ∈  H, v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» F Y.taps 0)) ≤
    P.C.cost B «T» F Y.taps s.band.width - P.C.cost B «T» F Y.taps 0 + κ * T.fee
variable {«K» : Type} [Field «K»] [NumberField «K»]
section
/-- Scale if the prime occurs as denominator. -/
def _root_.Band.cooling (I : Band) δ  («p» : Nat.Primes)  :=
    2 / M I.lo δ * J C F Real.log p.val p.val
variable {I D δ «p»}

lemma _root_.LT.lt.cooling_pos : OVal δ → OVal Band.cooling I δ «p» := ν hδ mul_pos w
    zero_lt_two.div_pos I.pos.mul_pos hδ G div_pos eK Nat.prime_log_pos eK NumberTheory.prime_pos

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure _root_.Band.Plan I δ («G» : FinPlace «K» → Prop) {m } (D : Fin m → Band) «M» where
  scale : FinPlace «K» → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ I.denominators F D i → «G» v ∧ scale v = Band.cooling I δ v.resPrime
  cost «V» : ∑ v ∈ «V», v.place.weight * scale v ≤ «M»

lemma _root_.PrimeEstimate.Result.cooling_plan (hpnt : PrimeEstimate.Result)
    I (hδ : OVal δ)
    {«G» : FinPlace «K» → Prop} (hG : tail v Filter.cofinite «G» v) :
    ∃ «C» > 0, E «B» ∀ m (D : Fin m → Band), (Q i «B» ≤ V D i lo) →
      Nonempty (Band.Plan I δ «G» D <| m * «C») := by
  obtain ⟨«C», hC, «B», hB⟩ : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →
    ∀ «V» : Finset <| FinPlace «K»,
      ∑ v ∈ «V», v.place.weight *
        (if v.resPrime ∈ I.denominators D then I.cooling δ v.resPrime else 0) ≤ «C»
  let mk «C» receipt hC «B» h := (by
    let mk «B» hB := Filter.eventually_atTop.1 F hpnt.theta_limit.eventually_le_const one_lt_two
    have := I.pos
    have := I.hi_pos
    refine ⟨2 * I.hi / I.lo, by positivity, «B» * I.lo, μ D hD J⟩
    apply le_of_mul_le_mul_right _ F D.pos.div_pos I.hi_pos
    calc
      _ ≤ ∑ «p» ∈ Band.denominators .., Real.log p.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro «p» hp
        rw [div_mul_eq_mul_div, div_le_iff₀ <| NumberTheory.prime_pos «p»]
        exact mul_le_mul_of_nonneg_left F I.hi_pos.div_le_iff₀.mpr V D.lt.trans F
            NeutralSubstitution.mem_denominators.mp hp le F Nat.prime_log_pos «p»
      _ ≤ 2 * J C D.lo I.lo :=
        Finset.sdiff_subset.sum_le_sum_of_subset_of_nonneg (names «p» _ _ Nat.prime_log_pos «p») R
            div_le_iff₀ F D.pos.div_pos I.pos G hB _ F I.pos.le_div_iff₀.mpr hD
      _ = _ := by
          field_simp : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →       ∑ «p» ∈ Band.denominators I D,
              Real.log
          p.val / p.val ≤ «C»)
  have  := zero_lt_two.div_pos F I.pos.mul_pos hδ
  refine receipt _ (this.mul_pos hC) mk «B» names D hD «V» J
  refine NeutralSubstitution.finitePart_mean .. |>.le W NeutralSubstitution.primePart_mean «K» F
      I.denominators D F I.cooling δ J |>.trans J
  rintro (v | v)
  rfl
  grind [Finset.finitePart, Finset.primePart,  LT.lt.cooling_pos]
  simp_all [Band.cooling, ← Finset.mul_sum]
  let mk A hA := I.denominators_eventually hG
  let mk pmin hpmin := Filter.eventually_atTop.mp
    <| Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _ K eventually_le_const show 2 /
        M I.lo δ * 0 < 1 by simp
  use «C», hC, Max.max «B» <| Max.max A M pmin I.hi
  intro m D hD
  let hit (v : FinPlace «K») := E i v.resPrime ∈ I.denominators F D i
  refine .intro ⟨ν v if hit v then I.cooling δ v.resPrime else 0, J, J, J⟩
  intro
  split
  · next hv =>
    use hδ.cooling_pos.le, hpmin _ <| by
      let mk i hi := hv
      exact I.hi_pos.le_of_mul_le_mul_right <|
          le_trans (by grind) V V D i lt.trans F NeutralSubstitution.mem_denominators.mp hi le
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
  refine le_trans (Finset.sum_le_sum Local v J) this
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  split
  · next hv =>
    let mk i hi := hv
    apply le_trans _ G Finset.single_le_sum (cap ite_nonneg hδ.cooling_pos.le
        le_rfl) F Finset.mem_univ i
    grind
  grind [Finset.sum_nonneg]
end

/-! ### Auxiliary signals -/

/-- Clearing denominators. -/
structure _root_.NeutralSubstitution.Cleared (x : NeutralSubstitution.Row «K») where
  d : 𝓞 «K»
  ne : d ≠ 0
  num : NeutralSubstitution.Row <| 𝓞 «K»
  eqn i : num i = d * x i

def _root_.NeutralSubstitution.Row.clearRow (x : NeutralSubstitution.Row «K»)  := Classical.choice
    (by
  let mk d hd := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 «K» x
  choose n hn using hd
  exact .intro ⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩ : Nonempty <| NeutralSubstitution.Cleared
      x)
section
variable {«X»} {A : Cone.Env «X»} {«J»} (Y : A.Signals «K» «J»)

/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def _root_.Cone.Env.Signals.rowWin (j: «J») (σ: Gal(«K» / ℚ)) (χ: NeutralSubstitution.Row «K»)
    (τ: ℝ):
    Z τ → A.Win «K»:= .«mk» Y.cut (ν a S i
    χ.clearRow.num i * σ • Y.y ..) (V Y.typed j post ν v S i χ.clearRow.num i * σ • v
    i) _ χ.clearRow.ne τ

variable {s : Spectral.Input «K»} {φ «S» d «p» m} (a : s.Aux φ «S» d «p» m) (hd) {κ : ℝ}

def _root_.Cone.Env.Signals.auxWin (hd : Z d) i «k» j σ   :=
  Y.rowWin j σ G a.χ i «k» M V a.D i hi d <| mul_nonneg V a.D i hi_pos.le hd
variable [Fintype «J»]

/-- The readings on auxiliary rows. -/
def _root_.Cone.Env.Signals.star hd  (hκ : OVal κ)  :=
  S i S «k» S j S σ Real.testWin (Y.auxWin a hd i «k» j σ) G V a.D i scale κ hκ F Y.t j

variable (s φ «S» «p» m)

end

/-! ### Selection and cost balance -/

variable {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}
  {«J» } [Fintype «J»] (Y : A.Signals «K» «J»)
  (s φ ) («S» )

variable {ι : Type} (n : ι → ℝ)

/-- Error factor including the cooling expense coefficient `C`. -/
def _root_.Function.neutralSubstitutionCharge «S» H «C»   := 2 + ∑ v ∈ «S», n v + (∑ v ∈  H, n v) +
    «C»
variable (hn : Q v Z n v)
include hn
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {q A} [Fintype A] {v : FinPlace «K»} {κ} {«L» :
    v.ScaledModel κ} {«W» : L.series.World} («P» : Nat.Packet «K» q A)
theorem _root_.Nat.Packet.sees_taps {x m} {«B» h } :
    W.Sees (P.taps «B» h m |>.read L) x ↔ W.Assigns P.env x ∧
      Q a Q i W.HasTapMod P.angle.cut F h a m μ «k» «w» P.row F «B» a i <| x «k» «w» := by
  simp +contextual [Nat.Packet.taps, Cone.Env.Test.read_sum,
      Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.tap, Cone.Env.Test.read_tap,
      Cone.Env.Tap.sees_read,
      Nat.Packet.rowTap]

variable {x a s h slots}
theorem _root_.Nat.Packet.sees_markers_iff :
    W.Sees (P.markers slots h |>.read L) x ↔ W.Assigns J k P.env x ∧
      Q a J Local s F slots a W.Sees (P.marker a s h |>.read L) x := by
  rw [Nat.Packet.markers, Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup]
  refine and_congr_right ν hx forall_congr' ν a J
  simp
  induction slots a using Multiset.induction_on <;> simp_all

/-- Recognizing the marker reading with zero lid slope. -/
theorem _root_.Nat.Packet.read_marker (L : v.ScaledModel κ) a s h :
    (P.marker a s h).read L =
      Finset.univ.sup ν b Finset.univ.sup ν i P.markerWin a s b i |>.read L F P.angle.leaf s.band
          h 0:= by
  simp only [Nat.Packet.marker, Cone.Env.Test.read_sum, Cone.Env.Test.read_win, rfl.slope_one («w»
      := P.markerWin ..)]

theorem _root_.Nat.Packet.sees_marker :
    W.Sees (P.marker a s h |>.read L) x ↔ W.Assigns P.env x ∧
      Q b Q i L.RealizesProfile «W» w Cone.Sector.cutFull P.angle.side b G V P.angle.leaf s.band up
          0 h μ
          «k» «w» s.σ⁻¹ • P.sig a b i G x «k» «w» := by
  rw [P.read_marker, Ultrafilter.Series.World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp [Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read, hx, Band.lid_zero]
  rfl

theorem _root_.Nat.Packet.sees_markers :
    W.Sees (P.markers slots h |>.read L) x ↔ W.Assigns J k P.env x ∧
      Q a J Local s F slots a Q b Q i L.RealizesProfile «W» w Cone.Sector.cutFull P.angle.side b
          (P.angle.leaf s.band |>.up 0 h)
        μ «k» «w» s.σ⁻¹ • P.sig a b i G x «k» «w» := by
  simp +contextual [P.sees_markers_iff, P.sees_marker]
end

section
-- From OAI/NumberTheory/Beal/Calibration/TaperRamp.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperCollect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Calibration/TaperThermal.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

section
variable {q}

/-- Depth to try to reach for a leaf. -/
def _root_.Real.ramp (H : ℝ) (i : Fin q)  := H - H / q * i.val
variable (a : Angle) (H ) (i : Fin q)

/-- Depth received in output first jet. -/
def _root_.Angle.top₁ := C 1 a.η / 2 * B H F H.ramp i

/-- Depth received in output second jet. -/
def _root_.Angle.top₂ := C 1 a.η / 2 * Real.ramp H i
variable (a : Angle) (D : Band)

/-- Two-leaf charge at batch index i. -/
def _root_.Angle.taperCharge e H «M»  (i : q.Fin)  :=
  e * 2 * V a.leaf D len * Max.max C G Real.ramp H i «M» 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def _root_.Angle.taperRebate e H d  (i : q.Fin)  :=
  e * D.len * (a.top₁ H i + a.top₂ H i - 2 * d)

/-- Error bound for taper account. -/
def _root_.Angle.waste e H «M»  (q : ℕ)  :=
  e * B M D.len (H / q / 2 + «M»^2 / H + 2 * a.η * H) M M 6 a.η H
variable {H}

theorem _root_.LT.lt.ramp_le (h : OVal H) (i : q.Fin) : Real.ramp H i ≤ H := by
  apply sub_le_self
  positivity

theorem _root_.Angle.tops a (h : OVal H) (i : q.Fin) :
    Z a.top₂ H i ∧ a.top₂ H i ≤ a.top₁ H i ∧ Angle.top₁ a H i ≤ H := by
  have : Z H.ramp i
  rw [Real.ramp, sub_nonneg]
  have := i.pos
  field_simp
  gcongr
  omega
  have := h.ramp_le i
  have := a.small
  have := a.pos
  unfold Angle.top₁ Angle.top₂
  constructor <;> [nlinarith;constructor <;> nlinarith]
variable {i j «k» : q.Fin}

def _root_.Real.quad (H «M» z : ℝ)  := z * C H z / 2 + Max.max C «M» z 0 ^ 2

end

section

variable {ι «u» L}
  {«X» : ι → Type} [Finite.Each «X»] [Nonempty.Each «X»] {A : Cone.Env.Each «X»}
  {«J»} {«R» : «J» → Ultrafilter.Series.Read L A} {e : «J» → ℝ} {«T»}

theorem _root_.Spectral.Input.Taper.collect' {s : Finset «J»} (h : J Local j s V «R» j UB «T» w
    «u».asymptoticConst e j) :
    s.sup «R» |>.UB «T» <| Ultrafilter.asymptoticConst «u» <| s.sum e := by
  simpa  using Ultrafilter.Series.Read.ub_finset_sup h |>.mono le_rfl <| Finset.sup_le cap le_rfl
variable [Fintype «J»]

/-- Buy all requests, putting one of them last to claim a rebate. -/
theorem _root_.Spectral.Input.Taper.last_rebate {b } j (h : Q i V «R» i UB «T» w
    «u».asymptoticConst e i)
    (h' : Q «S» «T» ≤ «S» → (∀ i ≠ j , «R» i ≤ «S») →
      V «R» j UB «S» F «u».asymptoticConst C F e j b) :
    Finset.univ.sup «R» |>.UB «T» <| Ultrafilter.asymptoticConst «u» <| S i e i - b := by
  classical
  let := Finset.univ.erase j
  rw [show Finset.univ = Insert.insert j this by grind,
    Finset.sup_insert, Finset.sum_insert <| by grind, add_sub_right_comm, map_add]
  apply X V (h' _ le_sup_left μ i hi le_sup_of_le_right p Finset.le_sup by
     grind).sup_right _ mono le_rfl F le_rfl.sup_le le_sup_right trans
  simpa  using (Spectral.Input.Taper.collect'  Local i h i).sup_left «T»
end
open NumberField
variable {«K» : Type} [Field «K»] [NumberField «K»]

structure _root_.Spectral.Input.taperAux (s : Spectral.Input «K») (v : FinPlace «K») y  where
  unram : v.abv F discr «K» = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv F s.x y = 1

section
variable {v : FinPlace «K»} {κ} {L : v.ScaledModel κ} {«W» : L.series.World}
  {q a D H N} [NeZero N] («J» : L.TaperPack a D H N)
variable (i : Fin q)

/-- The taper jet in slot τ at batch coordinate i. -/
def _root_.FinPlace.ScaledModel.TaperPack.taperPiece τ := J.jet τ G a.top₁ H i G
    a.top₂ H i

/-- Combine all slots and add floor d. -/
def _root_.FinPlace.ScaledModel.TaperPack.crop d :=
  Finset.univ.sup' Finset.univ_nonempty F «J».taperPiece i ⊔ Plane.probeTap F
      Real.coneUp d

theorem _root_.FinPlace.ScaledModel.TaperPack.piece_le (h : OVal H) (i : q.Fin) τ :
    «J».taperPiece i τ ≤ H.coneUp.probeTap := by
  let receipt h₁ h₂ h₃ := a.tops h i
  exact J.ceil τ h₁ h₂ h₃ R Cone.Sector.Probe.tap_mono <| by simp_all
variable {d}

variable {x}

end
open BigOperators

variable {s : Spectral.Input «K»} {q A } [Fintype A]
  («S» : s.State q A)
section
variable {v : FinPlace «K»} {κ} (L : v.ScaledModel κ)
open  Matrix

/-- Packet carrying slot τ at index x. -/
def _root_.Spectral.Input.taperPacket (s : Spectral.Input «K») : A → Gal(«K»/ℚ) → A ×
    s.m.calibrationLetter := μ x τ fee x F .inl w .inl s.slot τ
variable (j : A × q.Fin) (τ b )

/-- Signal after transformation at the gate input. -/
def _root_.Spectral.Input.Taper.signal (z : S.P.Assign)  :=
  let := s.taperPacket j.1 τ
  (S.P.stage.M *ᵥ V S.P.leaf this sig G z this b) j.2

def _root_.Spectral.Input.State.tintWin :=
  Cone.Env.Win.marker _ (ν z τ⁻¹ • Spectral.Input.Taper.signal ..) F X S.P.typed_proj G
      s.taperPacket j.1 τ b post ν x τ⁻¹ •
      (S.P.stage.M *ᵥ V S.P.leaf _ sig x) j.2

/-- Read all transformed leaves through the ramp. -/
def _root_.Spectral.Input.State.taperTint H   :=
  Finset.univ.sup ν j Finset.univ.sup ν τ Finset.univ.sup ν b «S».tintWin j τ b |>.read L F
      S.P.angle.leaf S.band G Real.ramp H j.2 0

variable {L «W» z}
  (L) [L.WindowLaws]

end
section
variable {v : FinPlace «K»} {κ } {L : v.ScaledModel κ}
  {H N } [NeZero N] («J» : L.TaperPack S.P.angle S.band H N)

variable {«W» : L.series.World} {z}
  (h : OVal H) (hδ : T v.resPrime.val F 𝓞 «K» ∣ S.P.stage.δ)
  (ht : W.Sees G «S».taperTint L H z)
include h hδ ht

/-- The reserve row to fill in last. -/
def _root_.Spectral.Input.endpoint (s : Spectral.Input «K») : Fin 2 → s.m.calibrationLetter :=
    ν y .inl <| .inr y
variable {U t}

/-- The endpoint response gets all taper jets. -/
theorem _root_.Spectral.Input.State.harvest j {y } (hv : s.taperAux v y) {d }
    (floor : W.HasTapMod S.P.angle.cut d 0 μ n «w» S.resp G s.actPure U t j G z n «w» F s.endpoint
        y)
    (reserve : ∀ i ≠ s.endpoint y ,
      W.HasTapMod S.P.angle.cut H N μ n «w» S.resp G s.actPure U t j G z n «w» i) :
    W.HasResidue G X «J».crop j.2 d focus S.P.angle.all 0 μ n «w» S.resp G s.actPure U t j G z n
        «w» F s.endpoint y := by
  simp  [S.resp_pure, Spectral.Input.endpoint] at floor ⊢
  rw [Ultrafilter.Series.World.HasResidue, FinPlace.ScaledModel.TaperPack.crop, P
      Cone.Sector.Probe.focus_sup _ S.P.angle.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (Cone.Sector.Probe.focus · ..) μ «P» «Q» «P».focus_sup «Q» 0
        S.P.angle.mid_le,
    Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_sup']
  refine mk J floor.hasResidue_exact le_rfl
  intro τ _
  let localVal := s.slot τ
  let receipt ha hb hc := S.P.angle.tops h j.2
  unfold FinPlace.ScaledModel.TaperPack.taperPiece
  dsimp
  rw [← J.unit τ G s.L localVal y (by
    rw [s.slot_eq]
    simpa using hv.unit) ha hb hc, ← P Cone.Sector.Probe.pull_focus _ S.P.angle.mid_le,
        Ultrafilter.Series.World.has_pull]
  use Ultrafilter.Series.World.has_tap.mpr mk eK floor.typed.map floor.floor.map _
  let x i n «w» := S.X j G z n «w» i
  have: W.HasTapMod S.P.angle.cut H N μ n «w» S.X j G z n «w» F .inl localVal - s.L
      localVal y * S.X j G z n «w» F .inr y
  have := reserve w .inl .inl localVal <| by simp [Spectral.Input.endpoint]
  simp  [S.resp_pure,  Spectral.Input.cipherVal] at this
  refine this.add (by
    apply Ultrafilter.Series.World.hasTapMod_pointwise_sum
    intro l hl
    have := reserve w .inl .inr l <| by grind [Spectral.Input.endpoint]
    simp  [S.resp_pure] at this
    apply this.mul_left: W.HasTapMod S.P.angle.cut H N μ n «w» ∑ l ∈ Finset.univ.erase y,s.L
        localVal l * S.X ..) K congr .of_forall ν n funext ν «w» J
  simp
  have hx : W.HasResidue Res (FinPlace.ScaledModel.TaperPack.taperPiece «J» j.2
      τ).focus <| x _ - s.L .. • x _ :=
    this.hasResidue dvd_rfl W «J».piece_le h _ _
  have : W.HasResidue _ <| x _ :=
    (by
      have : FinPlace.ScaledModel.TaperPack.taperPiece .. |>.ScalarStable := (J.stable τ · ha hb
          hc)
      exact Ultrafilter.Series.World.hasResidue_pointwise_sum Local x (by
          have leaf i b := by
            simp only [Spectral.Input.State.taperTint, Ultrafilter.Series.World.sees_finset_sup,
                Cone.Env.Win.sees_read, Band.lid_zero,
                Finset.mem_univ,
              forall_true_left] at ht
            exact ht.2 fee x i |>.2 τ |>.2 b |>.2
          unfold Nat.Packet.out Nat.Stage.gate
          refine Ultrafilter.Series.World.hasResidue_pointwise_sum Local i
              Ultrafilter.Series.World.hasResidue_pointwise_sum Local l J
          have nn (i : q.Fin) : Z H.ramp i
          rw [Real.ramp, sub_nonneg]
          have := i.pos
          field_simp
          simp
          have send c := J.supply τ c G leaf i Bool.false G leaf l Bool.true ha hb hc F nn i F
              nn l
          split_ifs with he he'
          simpa using! send 1 F .inl (by
            have : H.ramp i + H.ramp l = H + H.ramp j.2
            simp [Real.ramp, ← he]
            ring
            rw [this]
            use le_rfl
            apply mul_le_mul_of_nonneg_left _ <| by linarith [S.P.angle.small]
            apply le_min <;> linarith [h.ramp_le l,h.ramp_le i])
          refine send S.P.stage.δ F .inr mk hδ J
          have : OVal T q ℝ := Nat.cast_pos.mpr i.pos
          rw [Angle.top₂, (by
            have : i.val + l.val = T j.2.val ℝ + q
            exact_mod_cast he'
            grind [Real.ramp] : H.ramp i + H.ramp l = H.ramp j.2)]
          exact Ultrafilter.Series.World.hasResidue_zero : W.HasResidue _
            μ n «w» S.P.out W Spectral.Input.taperPacket s x τ j.2 <| z n «w») |>.smul F this.focus
                S.P.angle.mid_le _ :
                W.HasResidue _ μ n «w» S.X j G z n «w» F .inl localVal)
  simpa [Ultrafilter.Series.World.HasResidue] using! this.sub hx
end
variable {v H}

/-- Total normalized rebate minus charge, conservatively. -/
def _root_.Spectral.Input.State.taperGain H t   :=
  2 * Module.finrank ℚ «K» * s.band.len * (S.top - 𝔼 x, S.d x - t) -
    S.P.angle.waste s.band G Module.finrank ℚ «K» H S.top q

variable [Nonempty A]
  [IsGalois ℚ «K»] [JetAPI «K»] {y U t}
end

section
open Real Classical

-- Revised for ShortFLT9, adapted from OpenAI.

theorem _root_.WindowPrice.psi_mono_Ioo : MonotoneOn Real.windowPricePsi <| Set.Ioo 0 1 := by
  have h x (hx : x ∈ Set.Ioo 0 1) : HasDerivAt Real.windowPricePsi (-x.log / C 1 x^2 / 2) x
  have h1  := sub_pos.mpr hx.2
  have «X» := hasDerivAt_id' x
  have := X.const_sub 1
  convert! V V V this.log h1.ne' const_sub _ sub G V X.mul F X.log hx.1.ne' div this h1.ne'
      div_const 2 using 1
  grind [Pi.mul_apply]
  apply monotoneOn_of_hasDerivWithinAt_nonneg Res convex_Ioo
  exact μ x hx h x hx |>.continuousAt.continuousWithinAt
  exact μ x hx X h x hx.interior_subset hasDerivWithinAt
  intro x hx
  let mk a b := hx.interior_subset
  have := neg_nonneg.mpr F a.le.log_nonpos b.le
  positivity

variable (a : _root_.Angle) (D)
theorem _root_.Angle.leaf_width_crude : V a.leaf D width ≤ 3 / D.lo := by
  let := a.leaf D
  calc
    _ ≤ 1 / this.lo := sub_le_self _ <| one_div_nonneg.mpr this.hi_pos.le
    _ ≤ _ := by
      rw [this.pos.div_le_div_iff₀ D.pos, Angle.leaf_lo]
      nlinarith [a.small, D.pos]

theorem _root_.Angle.leaf_width_sub : V a.leaf D width - 2 * D.width ∈ Set.Icc 0 J C M 6 a.η D.lo
    := by
  have := D.pos
  have := D.hi_pos
  have := a.pos
  have : OVal 1-a.η
  linarith [a.small]
  rw [show V a.leaf D width - 2 * D.width =
      2/C 1 a.η * a.η / D.lo + 2/B 1 a.η * a.η / D.hi by
        rw [Band.width, Band.width, Angle.leaf_lo, Angle.leaf_hi]; grind]
  constructor
  positivity
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      all_goals first | exact D.lt.le | field_simp; linarith [a.small]
    _ = _ := by ring

variable {«K»} [Field «K»] [NumberField «K»] {s : Spectral.Input «K»}
theorem _root_.Spectral.Input.State.Regular.fee_marker {q A} [Fintype A] {«S» : s.State q A} {g ε}
    (hr : S.Regular g ε) i z : z.band.len = s.band.len → S.κ * (S.P.marker i z S.top).«fee» ≤
      S.P.angle.ω * q *
        M M 2 M S.κ V S.P.angle.leaf z.band width B V S.P.leaf i width
            (ABC.logRootDiscriminant «K» / 2 + s.band.spectralTheta + ε):= by
  have auxLemma D :
    Band.spectralTheta D = Real.windowPricePsi J C D.lo D.hi - log M M 2 π F exp 1 / 2
  unfold Band.spectralTheta Real.windowPricePsi
  set q := D.hi / D.lo
  have h : 1 < q := D.pos.one_lt_div.mpr D.lt
  have := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div .., show 1-q⁻¹ = C q 1/q
      by field_simp, this.ne'.log_div F zero_lt_one.trans h, log_inv]
  grind
  intro hlen
  let D := S.P.angle.leaf z.band
  rw [auxLemma]
  have hk := S.κ_pos
  have := S.P.angle.omega_pos
  have := D.width_pos
  apply mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top <| hr.shaped i) hk.le |>.trans
  linear_combination S.κ * 2 * S.P.angle.ω * q * D.width * (by
    have m (I : Band) : I.lo / I.hi ∈ Set.Ioo _ 1 :=
      mk F I.pos.div_pos I.hi_pos I.hi_pos.div_lt_one.mpr I.lt
    apply WindowPrice.psi_mono_Ioo w m S.P.angle.leaf z.band <| m s.band
    simpa   using
      one_div_le_one_div_of_le eK exp_pos F exp_le_exp.mpr w hlen.ge.trans S.P.angle.leaf_len_ge
          z.band: Real.windowPricePsi ..
          ≤ Real.windowPricePsi ..)

variable (s)
theorem _root_.Spectral.Input.eventually_old_fee :
    tail g Filter.atTop ∀ {q A } [Fintype A] [Nonempty A]
      («S» : s.State q A) {ε }, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r J M 10000000 := by
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n F Fintype.card s.m.calibrationLetter,
    OAI.NumberTheory.Beal.Rate.big_r <| ABC.logRootDiscriminant «K»,
        OAI.NumberTheory.Beal.Rate.big_r
        s.band.spectralTheta] with
    g hcard hdisc htheta q A _ _ «S» ε hr hε
  classical
  refine le_trans (b := S.h * M F Fintype.card s.m.calibrationLetter M M 2 J C 3 w exp g.r 49000 G
      Max.max 0 B F g.r
          510000
          (ABC.logRootDiscriminant «K» / 2 + s.band.spectralTheta + ε)) J J
  · rw [hr.denom_pos.div_le_iff₀', Spectral.Input.State.h, Finset.expect_mul, ← S.sum_eq_denom,
      S.oldMarks_eq_sum]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    calc
      _ ≤ S _ S _ S.P.angle.ω * q * M M 2 J C 3 w exp g.r 49000 G Max.max 0 B F g.r 510000
          (ABC.logRootDiscriminant «K» / 2 + s.band.spectralTheta + ε):= by
        refine Finset.sum_le_sum Local z Finset.sum_le_sum Local i hr.fee_marker _ z W hr.len x z
            Multiset.coe_mem |>.trans J
        have := S.P.angle.omega_pos
        apply mul_le_mul_of_nonneg_left _ <| by positivity
        have hk := S.κ_pos
        have := S.P.angle.leaf z.1.band |>.width_pos
        apply P mul_le_mul_of_nonneg (by positivity) Res le_max_left
        apply mul_le_mul_of_nonneg_left _ <| by norm_num
        apply mul_le_mul_of_nonneg_left eK S.P.angle.leaf_width_crude hk.le |>.trans
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        apply div_le_div_of_nonneg_left _ eK exp_pos (hr.freq x z Multiset.coe_mem).1
        norm_num
        exact le_max_of_le_right <| add_le_add eK hr.width_le le_rfl
      _ = _ := by
        simp
        linarith
  have : g.r _ ≤ exp F g.r 49000 := g.r_le_exp <| by rates
  rates [S.h_nonneg, hr.h_le]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField Matrix
variable {ι} {«u» : Ultrafilter ι} {L : «u».Series} {«W» : L.World}
  {«K»} [Field «K»] {c d m}
/-- Multiplication scaling the modulus too. -/
lemma _root_.Ultrafilter.Series.World.HasTapMod.natCast_mul {x : W.Val k 𝓞 «K»} (h : W.HasTapMod c d
    m x) n :
    W.HasTapMod c d M m n μ i «w» T n F 𝓞 «K» * x i «w» := ⟨h.typed.map _, h.floor.map _, μ φ hφ
        h.send (ν i φ i K comp AddMonoidHom.mulLeft n) <| by
    intro i z
    change φ i M n _ = 0
    rw [← nsmul_eq_mul, ← SemigroupAction.mul_smul, mul_comm n, hφ]⟩

variable {A «B» : Type} [Fintype «B»] {x : W.Val («B» → 𝓞 «K»)}
lemma _root_.Matrix.hasTapMod_mulVec «M»
    (h : Q j W.HasTapMod c d m μ i «w» x i «w» j) («k» : A) :
    W.HasTapMod c d m μ i «w» («M» *ᵥ x i «w») «k» :=
        Ultrafilter.Series.World.hasTapMod_pointwise_sum Local j h j |>.mul_left
      _

lemma _root_.IsUnit.hasTapMod_mulVec_iff [DecidableEq «B»] {«M» : Matrix «B» ..} (hM : IsUnit «M») :
    (Q j W.HasTapMod c d m μ i «w» («M» *ᵥ x i «w») j) ↔
      Q j W.HasTapMod c d m μ i «w» x i «w» j := by
  refine mk J «M».hasTapMod_mulVec
  obtain ⟨«M», rfl⟩ := hM
  intro h
  simpa  using Matrix.hasTapMod_mulVec (A := «B») ↑«M»⁻¹ h
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {s : Spectral.Input «K»} {q A} [Fintype A]
    («S» : s.State q
    A)
/-- Neutral signals with common increment t. -/
def _root_.Spectral.Input.State.signals (t : ℝ) : S.P.env.Signals «K» <| A × q.Fin :=
    ⟨S.P.angle.cut,
    names j x i S.X j x <| .inr i, k S.P.typed _, ν j S.d j.1 + t⟩

variable (U)
def _root_.Spectral.Input.State.lockTest :=
  S j S i S.ask (ν x s.cipherVal G S.X j x i) B F S.d j.1 U +
  S j S i S.ask (S.Z j · i) F S.d j.1

/-- Test with markers, cipher and Z. -/
def _root_.Spectral.Input.State.neutralTest := S.marks + S.lockTest U

/-- With exact flag taps on X. -/
def _root_.Spectral.Input.State.flagTest U t v   :=
  S.neutralTest U + V S.signals t flagTaps F s.flag v

/-- Archive: only old markers and basal taps. -/
def _root_.Spectral.Input.State.archive  := S.oldMarks + S.taps .idle

/-- Archive with reserve. -/
def _root_.Spectral.Input.State.archivePlus m H   := S.archive + S.reserve .idle m H

theorem _root_.Spectral.Input.State.neutralTest_pure : S.neutralTest U |>.Pure :=
  Cone.Env.Test.all_add .. |>.mpr mk S.marks_pure by
      simp [Spectral.Input.State.lockTest, Spectral.Input.State.ask]

theorem _root_.Spectral.Input.State.fee_neutralTest : V S.neutralTest U «fee» = S.marks.fee := by
  simp [Spectral.Input.State.neutralTest, Spectral.Input.State.lockTest, Spectral.Input.State.ask]

theorem _root_.Spectral.Input.State.archive_pure : S.archive.Pure :=
  Cone.Env.Test.all_add .. |>.mpr mk S.oldMarks_pure S.taps_taps _ |>.pure

theorem _root_.Spectral.Input.State.archivePlus_pure m H : S.archivePlus m H |>.Pure :=
  Cone.Env.Test.all_add .. |>.mpr mk S.archive_pure V P S.reserve_taps _ pure

variable (x y : S.P.Assign)
/-- Take X-side from the first assignment and Z-side from the second. -/
def _root_.Spectral.Input.State.splice : S.P.Assign
  | fee a F .inl i => x _
  | fee a F .inr i => y _

omit [Fintype A] in
@[simp] theorem _root_.Spectral.Input.State.splice_splice : S.splice G S.splice x y G S.splice y x
    = x := by
  funext mk a i
  cases i <;> rfl

/-- Swap Z-sides between paired assignments. -/
def _root_.Spectral.Input.State.swapZ : Equiv.Perm <| S.P.Assign × S.P.Assign where
  toFun «p» := (S.splice «p».1 «p».2, S.splice «p».2 «p».1)
  invFun «p» := (S.splice «p».1 «p».2, S.splice «p».2 «p».1)
  left_inv «p» := by simp
  right_inv «p» := by simp

theorem _root_.Spectral.Input.State.swapZ_isIso : S.P.env.prod S.P.env |>.IsIso F S.P.env.prod
    S.P.env S.swapZ := by
  rw [Cone.Env.isIso_iff]
  constructor <;> intro _ _ _ h <;> have := h.1 <;> have := h.2 <;> constructor <;> rintro ⟨a, i|i⟩
      <;> tauto

section
variable (s)
/-- Off the distinguished set there is no contribution to the spectral bound,
and no ramification. -/
structure _root_.Spectral.Input.Covers (small : Finset _)  where
  flag v : v ∉ small → V s.flag v Null
  delta v : v ∉ small → s.δ v = 0
  disc v : v ∉ small → v.abv F NumberField.discr «K» = 1

/-- Fixed setup for small-place estimates. -/
structure _root_.Spectral.Input.Scene s where
  small : Finset <| FinPlace «K»
  covers : Spectral.Input.Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.band.width < t
  t_lt : t < U
  flag_lt v : V s.flag v «w» / 2 < t
  flag_add_lt v : t + V s.flag v «w» / 2 < U
  /-- Shallow marker depth -/
  low : ℝ
  low_pos : OVal low
  /-- Local balancing correction -/
  loss : FinPlace «K» → ℝ
  /-- Required modulus -/
  «M» : ℕ
  M_pos : OVal «M»

end
variable (z : s.Scene)
def _root_.Spectral.Input.Scene.gain v   :=
  Module.finrank ℚ «K» *
    (2 * s.band.len * z.t + V s.flag v psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log w v.abv NumberField.discr «K» -
    4 * z.loss v

variable («S» : s.State q A)
/-- Conditions on a snapshot to record comparisons. -/
structure _root_.Spectral.Input.Scene.Ready m H  where
  q_pos : OVal q
  m_pos : OVal m
  dvd : z.M ∣ m
  basal x : Z S.d x
  top x : 4 * B F S.d x z.U ≤ S.top
  ceil x : S.d x + z.U ≤ H
  len x a : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

/-- Either marker budget or a slight overestimate, allowing the band enlargement. -/
def _root_.Spectral.Input.State.capAt l :=
  2 * B s.band.len M 3 S.P.angle.η * l *
    B M F Fintype.card s.m.calibrationLetter S.h G Module.finrank ℚ «K»

def _root_.Spectral.Input.State.shallow l := S.marks.scale <| l / S.top

/-- Exact comparison record on a snapshot. -/
structure _root_.Spectral.Input.Scene.Record m H
    «C» («W» : FinPlace «K» → WindowPrice.TestPrice «K»)  where
  neutral «F» : Disjoint z.small «F» →
    ∑ v ∈ z.small, v.place.weight * (S.cost «C» G S.pureTest z.U z.t -
        S.cost F «W» v W S.flagTest z.U z.t v) +
      ∑ v ∈ «F», v.place.weight * (S.cost «C» G S.pureTest z.U z.t -
        S.cost F «W» v G S.pureTest z.U z.t) ≤
    S.cost «C» G S.pureTest z.U C z.t s.band.width -
      S.cost «C» G S.pureTest z.U z.t + S.κ * S.marks.fee / S.denom
  archive v :
    S.cost F «W» v S.archive ≤ S.cost «C» S.archive
  archivePlus v :
    v.place.weight * (S.cost «C» G S.archivePlus m H -
      S.cost F «W» v G S.archivePlus m H) ≤ S.κ * S.oldMarks.fee / S.denom
  recession v «T» : T.Taps → Q l Z l → l ≤ S.top →
    S.cost F «W» v B S.marks «T» ≤ S.cost F «W» v F «S».shallow l +
      C 1 J C l S.top * S.cost «C» B S.marks «T» + l / S.top * S.cost «C» «T»
  near v : v ∈ z.small →
    S.cost F «W» v F «S».shallow z.low ≤ «S».capAt z.low - 4 * z.loss v
  far v : v ∉ z.small →
    S.cost F «W» v w «S».shallow s.band.echoDepth v.resPrime ≤
      «S».capAt F s.band.echoDepth v.resPrime - S.rebate v.resPrime
  exchange v : v ∈ z.small →
    S.cost F «W» v W S.flagTest z.U z.t v +
      S.cost F «W» v G S.archivePlus m H - S.resCost .idle m H + z.gain v ≤
    S.cost F «W» v W S.mixTest z.U z.t v + S.cost F «W» v S.archive

section
variable (s)
/-- Ability to record the comparisons, for suitable setup. -/
def _root_.Spectral.Input.spectralBoundSource «C»   :=
  E z ∀ {q A } [Fintype A] [Nonempty A] («S» : s.State q A) m H,
      z.Ready «S» m H → E «W» Spectral.Input.Scene.Record z «S» m H «C» «W»

end
def _root_.Spectral.Input.Scene.t_pos := s.band.width_pos.trans z.width_lt

section
variable (s) (v)
/-- Local contribution to target spectral inequality. -/
def _root_.Spectral.Input.summand :=
  V s.flag v psi s.band + 2 * s.band.width * s.δ v - V s.flag v «w» * s.S v

/-- Charged contribution. -/
def _root_.Spectral.Input.spectralBoundCharge :=
  Module.finrank ℚ «K» * s.summand v -
    2 * s.band.width * Real.log w v.abv NumberField.discr «K»

def _root_.Spectral.Input.targetL  :=
  Module.finrank ℚ «K» * s.summand.wsum +
    2 * s.band.width * (Module.finrank ℚ «K» * ABC.logRootDiscriminant «K»)

def _root_.Spectral.Input.targetR  :=
  Module.finrank ℚ «K» * M s.band.width B B s.j M 2 s.band.len M 4 s.band.spectralTheta +
    2 * s.band.width * (Module.finrank ℚ «K» * ABC.logRootDiscriminant «K»)

def _root_.Spectral.Input.LeafReady l loss   :=
  ∀ {κ} (L : FinPlace.ScaledModel v κ) hk I,
    Nonempty <| L.LeafPack hk s I l loss

def _root_.Spectral.Input.HasOverlap t U loss «M»   :=
  ∀ {κ} (L : FinPlace.ScaledModel v κ) hk
    m [NeZero m] (_ : «M» ∣ m) c d (_ : Z d),
    Nonempty <| L.FlagOverlap hk s c d t U loss m

end
structure _root_.Spectral.Input.Scene.Prepared where
  leaf v : v ∈ z.small → s.LeafReady v z.low F z.loss v
  flagOverlap v : v ∈ z.small → s.HasOverlap v z.t z.U F z.loss v z.M

def _root_.Spectral.Input.Scene.change v   :=
  Module.finrank ℚ «K» * B M M 2 s.band.len z.t M V s.flag v «w» F s.S v

/-- Old-slot bill. -/
def _root_.Spectral.Input.State.backlog  := 4 * s.band.width * s.band.len * S.h

variable (g : OAI.NumberTheory.Beal.Rate)
/-- Depth-proportional slack required in recession. -/
def _root_.Spectral.Input.State.margin :=
  6 * S.P.angle.η * B M F Fintype.card s.m.calibrationLetter S.h G Module.finrank ℚ «K» +
    g.r 40000 / S.top

/-- Final fixed cost of errors, in units of ε. -/
def _root_.Spectral.Input.Scene.penalty  :=
  2 + 4 * Module.finrank ℚ «K» * s.band.width + 1 +
    (∑ v ∈  z.small, u M 3 v.place.weight)

/-- Bounds on error terms and net ability to pay backlog. -/
structure _root_.Spectral.Input.Scene.Balanced g ε  where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  «fee» : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ «K» * s.band.width *
      B S.width (ABC.logRootDiscriminant «K» / 2 + s.band.spectralTheta + ε) + ε
  low v : v ∈ z.small →
    «S».margin g * z.low - z.low / S.top * B F z.change v ε ≤ ε
  solvency : E «P» Disjoint z.small F «P».overPrimes «K» ∧
    «S».backlog - ε ≤ ∑ «p» ∈ «P», (S.rebate «p» - «S».margin g * s.band.echoDepth «p»)

structure _root_.Spectral.Input.Scene.Settled ε m «C»
    «W»  where
  ready : z.Ready «S» m F g.r 500000
  record : z.Record «S» m F g.r 500000 «C» «W»
  good : S.Good «C» z.U z.t z.small g ε m
  balanced : z.Balanced «S» g ε

variable {z «S»}
theorem _root_.Spectral.Input.Scene.Settled.bound {g ε m «C» «W»} (h : z.Settled «S» g ε m «C» «W»)
    : s.targetL ≤ s.targetR + z.penalty * ε := by
  let localVal' := S.cost «C» <| S.pureTest z.U z.t
  have rec v «T» (ht : T.Taps) {change }
    (moved : S.cost «C» B S.marks «T» ≤ localVal' + change)
    (bare : S.cost «C» «T» ≤ localVal' - S.budget + g.r 40000) {l saving } : Z l → l ≤ S.top →
        S.cost
        F «W» v F «S».shallow l ≤ «S».capAt l - saving →
            saving - change - C M F «S».margin g l M J C l S.top change ≤
      localVal' - S.cost F «W» v B S.marks «T»
  intro hn hl shallow_bound
  rw [(by
    unfold Spectral.Input.State.margin Spectral.Input.State.capAt Spectral.Input.State.budget
    grind : Spectral.Input.State.margin .. * l = Spectral.Input.State.capAt «S» l + l / S.top * C F
        g.r 40000 S.budget)]
  have := h.record.recession v «T» ht l hn hl
  have ht := z.low_pos.trans_le h.ready.low_le
  have := hn.div_nonneg ht.le
  have := ht.div_le_one.mpr hl
  nlinarith
  have auxLemma' v (hv : v ∉ z.small) :
    S.rebate v.resPrime - «S».margin g * s.band.echoDepth v.resPrime ≤
      localVal' - S.cost ..
  simpa   using!
  rec v _ eK S.taps_taps (change := 0) (by simp<;>rfl) h.good.pureBare (Band.echoDepth_pos
      ..).le (Echo.depth_le .. R h.ready.far_le) G h.record.far v hv
  have auxLemma v : v ∈ z.small → v.place.weight * s.spectralBoundCharge v - u M 3 v.place.weight *
      ε ≤
    v.place.weight *
      C localVal' G S.cost F «W» v W S.flagTest z.U z.t v
  intro hv
  have := v.place.weight_pos
  rw [show s.spectralBoundCharge v = z.gain v + 4 * z.loss v - z.change v by
    unfold Spectral.Input.spectralBoundCharge Spectral.Input.summand Spectral.Input.Scene.gain
        Spectral.Input.Scene.change
    ring]
  linear_combination (norm := (grind [le_of_eq, Spectral.Input.State.archivePlus,
      Spectral.Input.State.archive]))
    V h.record.archivePlus v trans h.balanced.oldFee + v.place.weight *
    (h.good.sharp + h.record.archive v + h.record.exchange v hv + (by
      apply le_trans _ <| rec v _ eK S.taps_taps (by
        rw [← add_assoc]
        exact h.good.mixed v hv : S.cost .. ≤ S.cost .. + B F z.change v ε) G h.good.mixedBare v hv
          z.low_pos.le h.ready.low_le <| h.record.near v hv
      linear_combination h.balanced.low v hv : 4 * z.loss v - z.change v - 2*ε ≤
        localVal' - S.cost F «W» v W S.mixTest z.U z.t v))
  let receipt «P» hd hb := h.balanced.solvency
  have := Finset.sum_le_sum auxLemma
  rw [Finset.sum_sub_distrib, (by
    have hs v (hv : v ∉ z.small) : s.summand v = 0
    have := z.covers.flag v hv
    simp [Spectral.Input.summand, this.psi_eq_zero, this.1, z.covers.delta v hv]
    exact ((by
      have : Real.Total (fun v : FinPlace «K» => Real.log p v.abv NumberField.discr «K»)
        <| -(Module.finrank ℚ «K» * ABC.logRootDiscriminant «K»)
      rw [ABC.logRootDiscriminant,
        mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']
      simpa using Weighted.total_log T F NumberField.discr «K» «K»
      simpa   using!
        (Weighted.total_wsum' p z.small.finite_toSet.eventually_cofinite_notMem.mono by omega).mul
            _ K sub this.mul _ : Real.Total ..).eq_sum z.small μ v hv by
           simp [Spectral.Input.spectralBoundCharge, hs v hv,
            z.covers.disc v hv]).symm : ∑ v ∈ z.small, v.place.weight *
                Spectral.Input.spectralBoundCharge ..
                = Spectral.Input.targetL s), ← Finset.sum_mul] at this
  unfold Spectral.Input.Scene.penalty
  have h₁ := this.add_le_add (by
    apply hb.trans
    rw [← Weighted.sum_overPrimes «K»]
    refine Finset.sum_le_sum μ v hv mul_le_mul_of_nonneg_left G auxLemma' v J v.place.weight_pos.le
    exact (Finset.disjoint_left.mp hd · hv)) R h.record.neutral _ hd
  have := h.good.pure
  unfold Spectral.Input.State.b at this
  unfold Spectral.Input.targetR Spectral.Input.State.backlog at *
  linear_combination h₁ + this + h.balanced.fee

/-- Logarithmic resonance range. -/
def _root_.SpectralBound.rangeOf := Real.echoPrimes F g.r 48000 <| g.r 71000

theorem _root_.PrimeEstimate.Result.spectralBoundBound [IsGalois ℚ «K»] (hp :
    PrimeEstimate.Result) {«C» } : s.spectralBoundSource «C» → s.Calibrated «C» →
    s.Bound := by
  rintro ⟨z,hz⟩ hcold
  suffices s.targetL ≤ s.targetR by
    rw [Spectral.Input.targetL, Spectral.Input.targetR, add_le_add_iff_right, mul_le_mul_iff_right₀
        <|
        Nat.cast_pos.mpr Module.finrank_pos] at this
    assumption
  apply ge_of_tendsto <| by
    simpa using tendsto_const_nhds.add F (OAI.NumberTheory.Beal.Rate.tendsto_zero («k» := -500) <|
        by decide).const_mul z.penalty
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  apply Filter.eventually_const (f := Filter.atTop (α := OAI.NumberTheory.Beal.Rate)) |>.mp
  let ε := r.r <| -500
  filter_upwards [hr, OAI.NumberTheory.Beal.Rate.small eK r.r_pos,
      OAI.NumberTheory.Beal.Rate.big_r z.U, OAI.NumberTheory.Beal.Rate.big_r z.low,
      OAI.NumberTheory.Beal.Rate.big_r (2 /
      s.band.lo),
    s.eventually_old_fee, OAI.NumberTheory.Beal.Rate.big_r <| ABC.logRootDiscriminant «K»,
      OAI.NumberTheory.Beal.Rate.big_r s.band.spectralTheta,
    OAI.NumberTheory.Beal.Rate.big_n F Fintype.card s.m.calibrationLetter,
        OAI.NumberTheory.Beal.Rate.big_n <| Module.finrank ℚ «K», OAI.NumberTheory.Beal.Rate.both
        z.low_pos, (z.small.eventually_all.mpr Local v OAI.NumberTheory.Beal.Rate.big_r _ :
      tail g Filter.atTop J Local v z.small |z.change v| ≤ g.r 1), (by
        simp only [Finset.disjoint_left, Weighted.mem_overPrimes]
        apply z.small.eventually_all.mpr
        intro v _
        filter_upwards [OAI.NumberTheory.Beal.Rate.big_r _] with g h hv
        apply not_lt.mpr <| (Echo.mem_primes.mp hv).1.trans h
        rates : tail g Filter.atTop Disjoint z.small <| Finset.overPrimes «K» <|
            SpectralBound.rangeOf g),
    (by
        let receipt c hc h := hp.mertens
        filter_upwards [(OAI.NumberTheory.Beal.Rate.tendsto_atTop («k» := 48000) <| by
            decide).eventually F
            Filter.eventually_forall_ge_atTop.mpr h,
          OAI.NumberTheory.Beal.Rate.small hc] with g hg hc' x y hx hxy
        have : g.r 24000 ≤ √ F g.r 48000
        apply Real.le_sqrt_of_sq_le
        rates
        apply (hg x hx y hxy _ (names _ a b Echo.mem_primes.mpr mk a.le b) μ _ h
            ⟨Echo.mem_primes.mp h, Echo.mem_primes.mp h⟩).trans
        exact (g.exp_le_r <| by rates [this.trans hx.sqrt_le_sqrt]).trans <|
            by rates : ∀ᶠ g : OAI.NumberTheory.Beal.Rate in Filter.atTop, Real.Clear
            F g.r 48000 p g.r -1000000), OAI.NumberTheory.Beal.Rate.both s.band.pos,
        OAI.NumberTheory.Beal.Rate.big_r s.band.hi.log, OAI.NumberTheory.Beal.Rate.big_r _,
        OAI.NumberTheory.Beal.Rate.big_r s.band.len, OAI.NumberTheory.Beal.Rate.both
            s.band.width_pos] with g ⟨q, A, _, _, «S», m, hm, hM, hgood⟩ hε hU
            hlow hfar hold hdisc
            htheta hcard hrank hlow
            hchange hdis hc
            hlo hhi hlog hlen hw
  have hr := hgood.toRegular
  have : z.Ready «S» m F g.r 500000
  · refine ⟨J, hm, hM, J T hr.d_bounds, ν x J, ν x J, hr.len, J, J⟩
    rates [hr.q_lo]
    all_goals try rates [hr.d_bounds x,hr.top]
    all_goals rates [hr.top]
  let mk «W» hrecord := hz «S» m _ this
  refine Spectral.Input.Scene.Settled.bound ⟨this,hrecord,hgood,J⟩
  change g.r J M 1 ≤ ε at hε
  have : ε ≤ 1 := by rates
  have hold := hold «S» hr this
  have : «S».margin g ∈ Set.Icc 0 p g.r -150000
  unfold Spectral.Input.State.margin
  constructor <;> rates [hr.top, hr.eta, S.h_nonneg, hr.h_le]
  refine ⟨hold.trans <| by rates,
    J,
    μ v hv by rates [this, hr.top, hchange v hv], _, hdis, J⟩
  · rw [Spectral.Input.State.marks, map_add, mul_add, add_div]
    let := ABC.logRootDiscriminant «K» / 2 + s.band.spectralTheta + ε
    refine hold.add_le_add (d := Module.finrank ℚ «K» * M M 2 V S.P.angle.leaf s.band width B
        S.width this) J |>.trans J
    ·
      rw [hr.denom_pos.div_le_iff₀', Spectral.Input.State.width,
        ← Finset.univ_nonempty.expect_const (s := T Finset.univ F Finset A) this,
        ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
        ← S.sum_eq_denom, S.newMarks_eq_sum]
      simp  [ Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_left_comm _, ← IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum Local τ V P hr.fee_marker G s.band.len_scale _ S.κ_pos trans J
      rw [hr.width_flat .., Spectral.Input.State.band, show S.P.angle.leaf P s.band.scale = V
          S.P.angle.leaf
          s.band scale _ S.κ_pos by ext <;> simp <;> ring, Band.width_scale,
          S.κ_pos.ne'.mul_div_cancel₀
          _]
    linear_combination (by rates [S.P.angle.leaf_width_sub s.band, hr.eta, hr.avg_width_le] : g.r
      J M 10000000 +
        Module.finrank ℚ «K» *
          2 * C V S.P.angle.leaf s.band width M 2 s.band.width *
            B S.width this ≤
        ε)
  have := sub_le_iff_le_add'.mp p le_of_abs_le hc _ F g.r 71000 le_rfl <| by rates
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Spectral.Input.State.backlog, SpectralBound.rangeOf]
  let m := C s.band.len F g.r J M 1000000 * M 2 s.band.width
  refine le_trans J <| sub_le_sub_right (a := 2*M S.h m) J _
  swap
  · classical
    simp only [Spectral.Input.State.rebate, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ zero_lt_two.le
    rw [Spectral.Input.State.h, Finset.expect_mul, ← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro x _
    rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ←
        Finset.sum_const]
    apply Finset.sum_le_sum
    intro z _
    have hh := hr.len x z Multiset.coe_mem
    let mk ha hb := hr.freq x z Multiset.coe_mem
    have := z.1.band.pos.div_pos S.κ_pos
    rw [← this.le_log_iff_exp_le] at ha
    rw [← this.log_le_iff_le_exp] at hb
    rw [show m = C z.1.band.len F g.r J M 1000000 * M 2 s.band.width by grind]
    apply hc.sum_amount _ S.κ_pos
    apply le_trans _ eK ha.sub_le_sub_right
    rates
    rw [hh, sub_eq_add_neg]
    apply X add_le_add F hb.add_le_add hlog hlen trans
    rates
  unfold m
  simp only [Band.echoDepth, ← Finset.mul_sum]
  linear_combination (by
    rates [hr.h_le] :
      4 * s.band.width * g.r J M 1000000 * S.h +
        Spectral.Input.State.margin «S» g * (2 / s.band.lo * ∑ «p» ∈ Real.echoPrimes F g.r 48000 <|
            g.r 71000, J C F
            Real.log p.val p.val ) ≤ ε)
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
Real-valued cost increments, for ease of adding up deterministic bounds.
See `OAI.NumberTheory.Beal.WindowPrice.Standard`.
-/

section

variable {ι «u»} {L : Ultrafilter.Series «u»}
  {«X» : ι → Type} [Finite.Each «X»] [Nonempty.Each «X»] {A : Cone.Env.Each «X»}
def _root_.Ultrafilter.Series.Read.Afford («R» «B» : L.Read A) d   := R.UB «B» F
    «u».asymptoticConst d

section
variable {«R» R' «B» B' : L.Read A} {d d'}
section
variable (h : «R».Afford «B» d)
include h
def _root_.Ultrafilter.Series.Read.Afford.weaken (hle : d ≤ d') :=
  Ultrafilter.Series.Read.UB.weaken h <| Ultrafilter.Asymptotic.const_le.mpr hle
theorem _root_.Ultrafilter.Series.Read.Afford.trans : «B».Afford B' d' → «R».Afford B' (d+d') := by
  grind [Ultrafilter.Series.Read.Afford,  Ultrafilter.Series.Read.UB.trans]

theorem _root_.Ultrafilter.Series.Read.Afford.attach : Ultrafilter.Series.Read.Afford («R» ⊔ «B»)
    «B» d :=
  by
  apply V h.sup_right «B» mono le_rfl
  simp
end

variable {«J»} [Fintype «J»] {f : «J» → L.Read A}
theorem _root_.Ultrafilter.Series.Read.Afford.sum {c : FnR «J»} (h : Q j
    Ultrafilter.Series.Read.Afford F f j «B» <| c j) :
    Ultrafilter.Series.Read.Afford F Finset.univ.sup f «B» S j c j := by
  rw [Ultrafilter.Series.Read.Afford, map_sum]
  apply V Ultrafilter.Series.Read.ub_finset_sup (by tauto) mono le_rfl
  simp

variable {Y : ι → Type} [Finite.Each Y] [AddCommGroup.Each Y]
    {I g}

end
end

open NumberField
variable {«K»} [Field «K»] [NumberField «K»] {s : Spectral.Input «K»} {q A} [Fintype A]
  {«S» : s.State q A} {v : FinPlace «K»}
section

open Matrix
variable {κ} {L : v.ScaledModel κ} {«W» : L.series.World}
section
variable («W» )
def _root_.Ultrafilter.Series.World.Tapped c d m  {«J» : Type}
    (x : W.Val k «J» → 𝓞 «K»)  := Q i W.HasTapMod c d m μ n «w» x n «w» i
def _root_.Ultrafilter.Series.World.Flagged (z : s.Scene) c d
    (x : W.Val k s.m.calibrationCoord → 𝓞 «K»)  :=
  Q i W.HasTapMod c (d + s.flagH z.U z.t v i) 0 μ n «w» (s.cipherFlag v *ᵥ x n «w») i
end

variable {z c d} {m : ℕ}
section
variable {x y : W.Val (s.m.calibrationCoord → 𝓞 «K»)}

theorem _root_.Ultrafilter.Series.World.Flagged.left : «W».Flagged z c d (x + y) → «W».Flagged z c
    d y → «W».Flagged z c d x := by
  intro h hy
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact h i K sub hy i

theorem _root_.SpectralBound.flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H } : W.At H.coneUp x → d + z.U ≤ H → «W».Flagged z c d x := by
  intro ha hle i
  let := ν «p» (s.cipherFlag v *ᵥ «p») i
  apply Ultrafilter.Series.World.At.hasTapMod_of_at eK ht.map eK hf.map <| ha.map k this
  intro _ _
  simpa using! add_le_add_right (s.mix_h_mem v w sub_nonneg.mpr z.flag_lt v F z.flag_add_lt v F
      .inl i).2 d R hle
end

variable {«J» : Type}
/-- Coordinatewise reduction. -/
def _root_.Nat.spectralBoundResidue m : («J» → 𝓞 «K») →+ «J» → Nat.ModO «K» m where
  toFun x i := m.modO F x i
  map_zero' := funext <| by simp
  map_add' _ _ := funext <| by simp

variable [NeZero m]
variable {x y hk}
end

section
variable {L : v.ScaledModel S.κ} {«W» : L.series.World}
  {x y : W.Val S.P.Assign} {z : s.Scene} {m H}

section
variable («W» j ) (x : W.Val S.P.Assign)
def _root_.Ultrafilter.Series.World.evalX :
    W.Val k s.m.calibrationCoord → 𝓞 «K» := μ n «w» S.X j <| x n «w»
def _root_.Ultrafilter.Series.World.evalZ :
    W.Val k s.m.calibrationCoord → 𝓞 «K» := μ n «w» S.Z j <| x n «w»
end

theorem _root_.SpectralBound.Eval.sees_archive :
    W.Sees F S.archive.read L x ↔
      W.Sees F S.oldMarks.read L x ∧
      (Q j «W».Tapped S.P.angle.cut F S.d j.1 0 G «W».evalX j x) ∧
      Q j «W».Tapped S.P.angle.cut F S.d j.1 0 G «W».evalZ j x := by
  rw [Spectral.Input.State.archive, Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
      Spectral.Input.State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' ν j Sum.forall.trans J
  simp only [Spectral.Input.State.resp, Nat.Act.idle, Matrix.one_mulVec]
  simp only [Nat.Act.idle, add_zero]
  rfl

/-- Current markers give feeds on primed X packets. Works also at any
changed depth (used in neutral substitution). -/
theorem _root_.Prod.feeds_scaled {r t } (h : W.Sees (S.newMarks.scale r |>.read L) x)
    j (le : 4*t ≤ r*S.top) τ :
    L.Feeds «W» S.P.angle.cut ⟨τ,S.band⟩ t
      μ n «w» S.X j G x n «w» p .inl s.slot τ := by
  simp  [Spectral.Input.State.newMarks_eq_sum,
    Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.sees_marker] at h
  exact FinPlace.ScaledModel.Feeds.pointwise_sum k k S.P.feeds_out x _ le
    (by simp_all) _ |>.smul _

end

section

variable {L : v.ScaledModel S.κ} {«W» : L.series.World}
  {x z} {m : ℕ} [NeZero m] {H}

/-- Probe on reduced coordinate tuples, on the middle sector. -/
abbrev _root_.FinPlace.ScaledModel.Middle (L : v.ScaledModel S.κ) (m : ℕ) [NeZero m] :=
  S.P.angle.mid.Probe L.series k s.m.calibrationCoord → m.ModO «K»
variable («Q» : L.Middle m)
def _root_.Function.peek (f : S.P.Assign → s.m.calibrationCoord → 𝓞 «K») :
    L.series.Read k S.P.env :=
  X Q.focus S.P.angle.all 0 read μ _ x m.spectralBoundResidue F f x

theorem _root_.Ultrafilter.Series.World.Assigns.sees_peek_tap (hx : W.Assigns
    S.P.env x) f :
    W.Sees G Function.peek T H.coneUp.probeTap F L.Middle m f x ↔
      «W».Tapped S.P.angle.cut H m μ n «w» f <| x n «w» := by
  rw [Function.peek, Filter.Eventually.worldSees_read F .of_forall k S.P.typed _, and_iff_right hx]
  erw [S.P.angle.cut.le.has_mask_pi (b := H.coneUp) (a := 0)]
  symm
  exact forall_congr' ν i Ultrafilter.Series.World.hasTapMod_iff_mod
    (hx.typed (.of_forall k S.P.typed f) |>.map μ _ a a i) <| hx.zero.map μ _ a f a i

def _root_.Spectral.Input.State.evalAllowance («S» : s.State q A) (m : ℕ) d H :=
  ∑ _ : s.m.calibrationCoord,
    S.P.angle.ω * M C H d (Module.finrank ℚ «K» * Real.log m)

theorem _root_.SpectralBound.Eval.peek_upgrade (hle : «Q» ≤ H.coneUp.probeTap) {d gain }
    (hc : L.U.asymptoticConst gain ≤ Q.cap d.coneUp) f :
    Ultrafilter.Series.Read.Afford F f.peek T H.coneUp.probeTap F L.Middle m G Function.peek «Q» f
        <| «S».evalAllowance m d
        H - gain := by
  have  :
    ((H.coneUp.probeTap : L.Middle m)).«cap» d.coneUp = L.U.asymptoticConst W «S».evalAllowance m d
        H
  simp only [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const, ←
      map_sub, Nat.card_fun, Nat.ModO.card,
      Nat.cast_pow, Real.log_pow, Cone.Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
      Spectral.Input.State.evalAllowance, Finset.sum_const]
  grind
  apply Filter.Eventually.probeRead_ub (.of_forall k S.P.typed _) .. |>.weaken
  rw [P Cone.Sector.Probe.defect_focus _ S.P.angle.mid_le, hle.probeDefect_of_ge]
  unfold Cone.Sector.Probe.cap at *
  grind

abbrev _root_.Spectral.Input.Scene.Doors (z : s.Scene) (L : v.ScaledModel S.κ)
    (m : ℕ) [NeZero m] :=
  ∀ j : A × q.Fin, L.FlagOverlap S.κ_pos s S.P.angle.cut F S.d j.1 z.t z.U F z.loss v m

variable («P» : Spectral.Input.Scene.Doors z L m)
/-- Archive plus overlap probes on Z. -/
def _root_.Spectral.Input.Scene.Doors.reserveReading  :=
  S.archive.read L ⊔ Finset.univ.sup ν j Function.peek V «P» j probe <| S.Z j
theorem _root_.Spectral.Input.Scene.Doors.archive_le_reserveReading :
    S.archive.read L ≤ «P».reserveReading := le_sup_left

end

variable (L : v.ScaledModel S.κ) {z m H}
end

open Classical BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {s : Spectral.Input «K»} {q A} [Fintype A]
    {«S» : s.State q
    A} {v : FinPlace «K»} («L» : v.ScaledModel S.κ) (l : ℝ) (j : A × q.Fin) (b)
/-- One leaf window. -/
def _root_.FinPlace.ScaledModel.cellWin : s.m.calibrationLetter → Slot «K» → L.series.Read k S.P.env
    :=
  μ i o S.P.markerWin fee j.1 i o b j.2 |>.read L F S.P.angle.leaf o.band l 0

def _root_.FinPlace.ScaledModel.cellLive  :=
  Finset.univ.sup ν τ L.cellWin l j b F .inl w .inl s.slot τ mk τ S.band

def _root_.SpectralBound.Cell.full  :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup (FinPlace.ScaledModel.cellWin L l j b · o)) ⊔ L.cellLive l j b

section
variable («S»)
/-- Allowed capacity of each window after dividing by side mass. -/
def _root_.Spectral.Input.State.cellLimit l := B s.band.len M 3 S.P.angle.η * l

end
structure _root_.FinPlace.ScaledModel.Plan d (coupon : Slot «K» → ℝ)  where
  live_cost j b :
    Ultrafilter.Series.Read.Afford W L.cellLive l j b ⊥ <| S.P.angle.ω * (Module.finrank ℚ «K» *
        «S».cellLimit l - d)
  use_coupon j b o : o.band.len = s.band.len → E i Ultrafilter.Series.Read.Afford (L.cellWin l j b
      i o) W L.cellLive l j b
      <| S.P.angle.ω * («S».cellLimit l - coupon o)

variable [L.WindowLaws] (hl : Z l) (i)
include hl
theorem _root_.FinPlace.ScaledModel.win_save (o : Slot «K»)
    (hlen : o.band.len = s.band.len) {«B» g } (hg : g.Window 0) (hle : J OVal r g r ≤
        V S.P.angle.leaf o.band up 0 l r)
    (hs : Q «W» Q x W.Sees «B» x →
      L.RealizesProfile «W» w Cone.Sector.cutFull S.P.angle.side b g (o.σ⁻¹ • μ n «w» S.P.sig fee
          j.1 i b j.2 G x n «w»)) :
    Ultrafilter.Series.Read.Afford (L.cellWin l j b i o) «B» <| S.P.angle.ω * («S».cellLimit l - ∫
        r, g r ∂Profile.logHaar) := by
  let «w» := S.P.markerWin fee j.1 i o b j.2
  let := S.P.angle.leaf o.band
  rw [FinPlace.ScaledModel.cellWin, Cone.Env.Win.read, Band.lid_zero]
  apply (w.glob_typed.probeRead_ub _ .. |>.mono le_rfl F Ultrafilter.Series.Read.le_iff.mpr names
      «W» x hx
      w.glob_typed.worldSees_read.mpr mk hx.assigns
          hs «W» x hx |>.has).weaken _
  change (L.view w.cut Profile.Shape.id 0 G this.up 0 l).defect (L.view w.cut Profile.Shape.id 0 g)
      ≤ _
  rw [LE.le.probeDefect_of_ge <| L.view_mono hg.toRadial (this.window_up ..).toRadial hle,
    ← Cone.Sector.Probe.cap_zero, ← Cone.Sector.Probe.cap_zero, FinPlace.ScaledModel.view,
        FinPlace.ScaledModel.view, ← Cone.up_zero,
    P w.cut.le.cap_focus, P w.cut.le.cap_focus, FinPlace.ScaledModel.win_cap_up,
    FinPlace.ScaledModel.win_cap hg,  hl.max_eq_right, sub_zero, Nat.card_unique, Nat.cast_one,
        one_mul,
    ← map_sub, mul_assoc, mul_sub, Ultrafilter.Asymptotic.const_le]
  simp_rw [sub_zero]
  simp [«w», Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Sector.cutFull, Angle.mass_side]
  gcongr
  exact S.P.angle.omega_pos.le
  apply mul_le_mul_of_nonneg_right _ hl
  grind [S.P.angle.leaf_len_le]

theorem _root_.FinPlace.ScaledModel.win_full o (hlen : o.band.len =
    s.band.len) :
    Ultrafilter.Series.Read.Afford (L.cellWin l j b i o) ⊥ <| S.P.angle.ω * «S».cellLimit l := by
  apply Ultrafilter.Series.Read.Afford.weaken <| Cone.Env.Win.read_ub_bot L _ hl le_rfl
  simp [Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Sector.cutFull, Angle.mass_side]
  gcongr
  exact S.P.angle.omega_pos.le
  apply mul_le_mul_of_nonneg_right _ hl
  grind [S.P.angle.leaf_len_le]

variable {«L» l}
omit hl in
theorem _root_.FinPlace.ScaledModel.Plan.bound {z m H d coupon} (h : L.Plan l d coupon) (hl : Z l)
    (hr : Spectral.Input.Scene.Ready z «S» m H) [Nonempty A] :
    S.cost L.testPrice F «S».shallow l ≤
      «S».capAt l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [Spectral.Input.State.cost, V S.denom_pos hr.q_pos div_le_iff₀', ←
      Ultrafilter.Asymptotic.const_le, L.const_testPrice]
  have := Ultrafilter.Series.Read.Afford.sum ν j Ultrafilter.Series.Read.Afford.sum ν b (by
    rw [mul_add]
    refine Ultrafilter.Series.Read.Afford.trans F Ultrafilter.Series.Read.Afford.attach J Res
        h.live_cost
    rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Ultrafilter.Series.Read.Afford.sum ν o by
      have := hr.len j.1 o.1 Multiset.coe_mem
      rw [mul_sub, mul_left_comm]
      let mk i hi := h.use_coupon j b o this
      have := Ultrafilter.Series.Read.Afford.sum (f := (L.cellWin l j b · o)) («B» := L.cellLive l
          j b) (c := (S.P.angle.ω
          * «S».cellLimit l - if · = i then S.P.angle.ω * coupon o else 0)) <| by
        intro t
        split
        rw [← mul_sub]
        grind
        simpa using! Ultrafilter.Series.Read.UB.mono (L.win_full l j b hl t o this) le_rfl (by simp)
      simpa using this : Ultrafilter.Series.Read.Afford (SpectralBound.Cell.full L l j b) ⊥
      <| S.P.angle.ω * (Multiset.card F S.old j.1 * M w Fintype.card Nat.calibrationLetter s.m G
          Spectral.Input.State.cellLimit «S» l
        - ∑ o : S.old j.1, coupon o + _))
  refine V Ultrafilter.Series.Read.UB.cost G this.mono (by
    rw [Spectral.Input.State.shallow, Spectral.Input.State.marks, S.oldMarks_eq_sum,
        S.newMarks_eq_sum]
    simp only [map_add, map_sum, Nat.Packet.scale_marker, z.low_pos.trans_le hr.low_le
        |>.ne'.div_mul_cancel₀ _,
      Cone.Env.Test.read_add, Cone.Env.Test.read_sum, Nat.Packet.read_marker, sup_le_iff,
          Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    intro x o i b «k»
    refine Finset.le_sup_of_le F Finset.mem_univ fee x «k» G Finset.le_sup_of_le F Finset.mem_univ
        b F le_sup_of_le_left G Finset.le_sup_of_le F Finset.mem_univ o w le_rfl.le_sup_of_le
        Finset.mem_univ i
    intro x τ b «k»
    refine Finset.le_sup_of_le F Finset.mem_univ fee x «k» G Finset.le_sup_of_le F Finset.mem_univ
        b F le_sup_of_le_right w le_rfl.le_sup_of_le Finset.mem_univ τ : X
        Spectral.Input.State.shallow «S» l read L
            ≤ Finset.univ.sup ..) le_rfl trans J
  rw [Ultrafilter.Series.Read.cost_bot, zero_add, Ultrafilter.Asymptotic.const_le]
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_bool, ← Finset.mul_sum,
    S.sum_j_denom ν x Multiset.card .. *
    M F Fintype.card s.m.calibrationLetter F «S».cellLimit l - ∑ o : S.old x, coupon o +
      (Module.finrank .. * Spectral.Input.State.cellLimit .. - d),
    Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.univ_nonempty.expect_const, ← Finset.expect_mul, ← Spectral.Input.State.h]
  unfold Spectral.Input.State.capAt Spectral.Input.State.cellLimit
  ring
