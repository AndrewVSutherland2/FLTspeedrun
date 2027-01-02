-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M151
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Beal.WindowPrice.Recession
section
open OAI.NumberTheory.Beal
variable {g : Rate} {i j : ℤ} {x y : ℝ}
theorem OAI.NumberTheory.Beal.Rate.rc (g : Rate) x (h : x ≤ 10 ^ 30) :
    x ≤ g.r 1 :=
  h.trans g.big.le
theorem OAI.NumberTheory.Beal.Rate.rc' (g : Rate) (c : ℕ) (h : decide (c ≤ 10 ^ 30) = true) :
    (c : ℝ) ≤ g.r 1 :=
  g.rc c (mod_cast of_decide_eq_true h)
theorem OAI.NumberTheory.Beal.Rate.rle (g : Rate) (h : decide (i ≤ j) = true) : g.r i ≤ g.r j :=
  g.r_strictMono.monotone (of_decide_eq_true h)
theorem LE.le.rn {m n} (h : m ≤ g.n n) : m ≤ g.r n :=
  Trans.trans (Nat.cast_le.mpr h) g.cast_n.infer1
theorem LE.le.rf : x ≤ g.r i → i ≤ j → x ≤ g.r j :=
  fun a h => Trans.trans a (g.r_strictMono.monotone h)
theorem LE.le.rf' (a : x ≤ g.r i) (h : decide (i ≤ j) = true) : x ≤ g.r j :=
  a.rf (of_decide_eq_true h)
theorem LE.le.ra : x ≤ g.r i → y ≤ g.r j → x + y ≤ g.r (1 + max i j) := by
  intro a b
  rw [g.r_add]
  apply le_trans.infer1 <| mul_le_mul_of_nonneg_right (g.rc' 2 rfl) g.r_pos.infer1.le
  simpa [two_mul] using add_le_add (a.rf le_max_left.infer2) (b.rf le_max_right.infer2)
theorem LE.le.rm (a : x ≤ g.r i) (h : 0 ≤ x) (b : y ≤ g.r j) :
    x * y ≤ g.r (i + j) := by
  simpa [g.r_add] using Trans.trans (mul_le_mul_of_nonneg_left b h)
      (mul_le_mul_of_nonneg_right a g.r_pos.infer1.le)
theorem LE.le.rcm (b : y ≤ g.r j) (c : ℕ) (h : decide (c ≤ 10 ^ 30) = true) :
    c * y ≤ g.r (1 + j) :=
  (g.rc' c h).rm (Nat.cast_nonneg c) b
theorem LE.le.rnm {m n} (a : m ≤ g.n n) (b : y ≤ g.r j) : m * y ≤ g.r (n + j) :=
  a.rn.rm (Nat.cast_nonneg m) b
theorem LE.le.ri (a : g.r i ≤ x) : x⁻¹ ≤ g.r (-i) := by
  simpa [g.r_neg] using inv_anti₀ g.r_pos.infer1 a
end
  -- Exponential comparisons adapted from OAI.NumberTheory.Beal.Rate.Tactic.
namespace OAI.NumberTheory.Beal.Rate
open Real
section
variable (g : Rate) {x : ℝ}
theorem r_le_exp (hx : g.r 2 ≤ x) : g.r 10000000000 ≤ exp x := by
  rw [← log_le_log_iff g.r_pos.infer1 exp_pos.infer1, log_exp, g.log_r]
  exact (((log_le_sub_one_of_pos (g.r_pos 1)).trans (sub_le_self _ zero_le_one)).rcm
    10000000000 rfl).rf' rfl |>.trans hx
theorem exp_le_r (hx : x ≤ -g.r 2) : exp x ≤ g.r (-10000000000) := by
  rw [g.r_neg, ← inv_inv (exp x), exp_neg.infer1.symm]
  exact inv_anti₀ g.r_pos.infer1 <| g.r_le_exp (le_neg.mpr hx)
end
end OAI.NumberTheory.Beal.Rate
noncomputable section
open Classical
variable {ι K₁ A₁ K₂ : Type}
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
def _root_.Band.denominators :=
  Real.primeEstimatePrimes (Real.log (D.lo / I.lo)) \
    Real.primeEstimatePrimes (Real.log (D.hi / I.hi))
def _root_.Band.denLog :=
  ∑ p ∈ I.denominators D, Real.log p.val
variable {p I D}
lemma _root_.NeutralSubstitution.mem_denominators :
    p ∈ I.denominators D ↔ p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [Band.denominators, PrimeEstimate.mem_primes,
    Real.log_le_log_iff NumberTheory.prime_pos.infer1 (D.pos.div_pos I.pos),
    Real.log_le_log_iff NumberTheory.prime_pos.infer1
        (D.hi_pos.div_pos I.hi_pos), I.pos.le_div_iff₀,
    I.hi_pos.le_div_iff₀]
lemma _root_.PrimeEstimate.Result.exists_prime {η} (hη : 0 < η) : ∀ᶠ x in Filter.atTop, ∃ p :
    Nat.Primes, x < Real.log p.val ∧ Real.log p.val < x + η := by
  have := PrimeEstimate.theta.comp Real.tendsto_exp_atTop
  filter_upwards [(this.comp <|
                Filter.tendsto_atTop_add_const_left.infer1 (η / 2) Filter.tendsto_id).const_mul
            (Real.exp (η / 2)) |>.sub
          this |>.eventually <|
      lt_mem_nhds <| show 0 < _ * 1 - 1 by simp [hη]] with
    x hx
  by_contra! hn
  have : (η / 2 + x).exp.log.primeEstimatePrimes = x.exp.log.primeEstimatePrimes
  ext p
  simp [PrimeEstimate.mem_primes]
  grind
  simp_all [Real.exp_add, mul_div_assoc', mul_div_mul_left]
@[simps]
def _root_.LT.lt.logBand {g : ℝ} : 0 < g → ℝ → Band := fun hg t =>
  .mk _ (g.exp * t.exp) Real.exp_pos.infer1
    <| lt_mul_of_one_lt_left Real.exp_pos.infer1 (Real.one_lt_exp_iff.mpr hg)
end
def _root_.Real.neutralSubstitutionClose δ (L : ℝ) x y :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ
def _root_.Nat.Primes.Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) :=
  ∀ u, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ) ^ n * u ∈ D i
open NumberField Classical
section
variable [Field ι] [NumberField ι]
abbrev _root_.NeutralSubstitution.Row (R : Type*) :=
  Fin 2 → R
structure _root_.NeutralSubstitution.Box (K : Type) where
  b : Fin 2 → NeutralSubstitution.Row K
  w : Fin 2 → ℝ
def _root_.NeutralSubstitution.Box.std : NeutralSubstitution.Box ι :=
  ⟨Pi.basisFun .., 0⟩
variable (B : NeutralSubstitution.Box ι) (v : FinPlace ι)
def _root_.NeutralSubstitution.Box.det :=
  B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0
def _root_.NeutralSubstitution.Box.vol :=
  ∑ i, B.w i
def _root_.NeutralSubstitution.Box.UnitDet :=
  v.abv B.det = 1
def _root_.NeutralSubstitution.Box.Exact :=
  ∀ i, ∃ a, v.abv a = Real.exp (B.w i)
def _root_.NeutralSubstitution.Box.Contains x :=
  ∃ c : _ → ι, (∀ i, v.abv (c i) ≤ Real.exp (B.w i)) ∧ x = ∑ i, c i • B.b i
lemma _root_.NeutralSubstitution.Box.unitDet_std : NeutralSubstitution.Box.std.UnitDet v := by
  simp [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det, NeutralSubstitution.Box.std]
lemma _root_.NeutralSubstitution.Box.vol_std :
    (NeutralSubstitution.Box.std : NeutralSubstitution.Box ι).vol = 0 := by
  simp [NeutralSubstitution.Box.std, NeutralSubstitution.Box.vol]
lemma _root_.NeutralSubstitution.Box.exact_std : NeutralSubstitution.Box.std.Exact v :=
    fun _ => ⟨1, by simp [NeutralSubstitution.Box.std]⟩
attribute [simp] NeutralSubstitution.Box.unitDet_std NeutralSubstitution.Box.vol_std
  NeutralSubstitution.Box.exact_std
lemma _root_.FinPlace.boxTriangle (hd : B.UnitDet v) {E} (he : E = v.step.log ∨ E = 0
    ∧ B.Exact v) : ∃ l t z,
        (E = 0 → B = NeutralSubstitution.Box.std → l = 0 ∧ t = 0 ∧ z = 0) ∧
          B.vol ≤ l + t + 2 * E ∧
            (∃ a, v.abv a = l.exp) ∧
              (∃ a, v.abv a = t.exp) ∧
                ∀ x, v.abv (x 0) ≤ l.exp → v.abv (x 1 - z * x 0) ≤ t.exp → B.Contains v x := by
  by_cases hs : E = 0 ∧ B = NeutralSubstitution.Box.std
  obtain ⟨rfl, rfl⟩ := hs
  refine
    .intro 0 <| .intro 0 ⟨0, fun _ _ => ⟨rfl, rfl, rfl⟩,
      ⟨by simp, ⟨1, Real.exp_zero.symm ▸ map_one _⟩, ⟨1, Real.exp_zero.symm ▸ map_one _⟩,
        fun x hx hy => ⟨x, ?_,
        ?_⟩⟩⟩
  simp_all [NeutralSubstitution.Box.std]
  simpa [NeutralSubstitution.Box.std] using Pi.basisFun.infer2 |>.sum_repr x |>.symm
  have round i : ∃ a, v.abv a ≤ Real.exp (B.w i) ∧ Real.exp (B.w i - E) ≤ v.abv a
  rcases he with rfl | ⟨rfl, h⟩
  let ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow (B.w i).exp_pos v.one_lt_step
  let ⟨a, ha⟩ := v.valuation_surjective ι (WithZero.exp n)
  rw [v.abv_eq_step_zpow_iff.infer2.symm] at ha
  rw [v.step_pos.ne'.zpow_add_one₀] at h₂
  use a, ha.trans_le h₁
  rw [ha, Real.exp_sub, v.step_pos.exp_log, v.step_pos.div_le_iff₀]
  linarith
  let ⟨a, ha⟩ := h i
  grind
  choose u hu hl using round
  let a i := u i • B.b i
  let := a 0 0 * a 1 1 - a 0 1 * a 1 0
  have hD : Real.exp (B.vol - 2 * E) ≤ v.abv this
  rw [show this = u 0 * u 1 * B.det
      by
      simp [this, a, NeutralSubstitution.Box.det]
      ring,
    map_mul, map_mul, hd, mul_one, NeutralSubstitution.Box.vol, Fin.sum_univ_two]
  convert mul_le_mul (hl 0) (hl 1) Real.exp_pos.infer1.le v.abv.nonneg.infer1
  rw [Real.exp_add.infer2.symm]
  grind
  have lift c d (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v <| c • a 0 + d • a 1
  use fun i => ![c, d] i * u i
  constructor
  intro i
  simp
  exact
    Trans.trans (mul_le_of_le_one_left v.abv.nonneg.infer1 (by fin_cases i <;> assumption)) (hu i)
  simp [a, SemigroupAction.mul_smul]
  unfold this at hD
  generalize a 0 = x, a 1 = y at hD lift
  wlog hp : v.abv (y 0) ≤ v.abv (x 0) generalizing x y
  refine this y x ?_ (by grind [add_comm]) hp.le_of_not_ge
  rwa [mul_comm (y 0), mul_comm (y 1), ← neg_sub <| _ * y 1, AddGroupSeminormClass.map_neg_eq_map]
  have := v.abv.pos_iff.mp <| Trans.trans Real.exp_pos.infer1 hD
  have h : x 0 ≠ 0 := fun h => by simp_all
  let z := x 1 / x 0
  let t := y 1 - z * y 0
  have : x 0 * t = x 0 * y 1 - x 1 * y 0 := by grind
  rw [this.symm, map_mul] at hD
  have := pos_of_mul_pos_right (Trans.trans Real.exp_pos.infer1 hD) v.abv.nonneg.infer1
  have hl := v.abv.pos h
  refine ⟨_, _, z, fun h e => (hs ⟨h,e⟩).elim, ?_,
    ⟨x 0, hl.exp_log.symm⟩, .intro t this.exp_log.symm, ?_⟩
  rwa [sub_le_iff_le_add.symm, Real.exp_le_exp.symm, Real.exp_add, hl.exp_log, this.exp_log]
  rw [hl.exp_log, this.exp_log]
  intro r hx hy
  let d := (r 1 - z * r 0) / t
  let c := (r 0 - d * y 0) / x 0
  have hd' : v.abv d ≤ 1 := by rwa [map_div₀, this.div_le_one]
  suffices r = c • x + d • y from
    this.symm ▸
      lift c d
        (by
          rw [map_div₀, hl.div_le_one, sub_eq_add_neg]
          refine Trans.trans v.isNonarchimedean.infer2 (hx.max_le ?_)
          simpa using Trans.trans (mul_le_of_le_one_left v.abv.nonneg.infer1 hd') hp)
        hd'
  exact funext fun i => by fin_cases i <;> simp <;> grind
end
section
variable [Field K₁] [NumberField K₁] (F : Spectral.Flag) (D₃ : Band) (s : Spectral.Input K₁)
  (φ : FinPlace K₁ → Gal(K₁/ℚ)) (S : Finset (FinPlace K₁)) (D₂) {d₁ D₁ x₁}
  (x₂ : NeutralSubstitution.Row K₁)
def _root_.Finset.finitePart (f : FinPlace K₁ → ℝ) : Place K₁ → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0
lemma _root_.NeutralSubstitution.finitePart_mean f :
    Real.HasMean (S.finitePart f) (∑ v ∈ S, v.place.weight * f v) := by
  have : Function.Light (S.finitePart f) :=
    Place.eventually_iff_fin.mpr
      (S.finite_toSet.eventually_cofinite_notMem.mono fun _ h => h.ite_eq_right)
  use this
  have : Function.HasFiniteSupport fun v => v.weight * S.finitePart f v :=
    this.hasFiniteSupport.mul_right.infer1
  rw [Function.gaugeMean, Place.finsum_split this]
  simp [Finset.finitePart]
  rw [finsum_eq_sum_of_support_subset]
  apply rfl.sum_congr
  simp_all
  simp_all
def _root_.Finset.primePart (P : Finset Nat.Primes) (f : FnR Nat.Primes) : Place K₁ → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0
variable (K₁) in
lemma _root_.NeutralSubstitution.primePart_mean P f :
    Real.HasMean (P.primePart (K₁ := K₁) f) (∑ p ∈ P, f p) := by
  rw [← Weighted.sum_overPrimes K₁]
  convert NeutralSubstitution.finitePart_mean.infer2
  exact funext fun _ => by simp [Finset.finitePart, Finset.primePart]
lemma _root_.Band.denominators_eventually I {Q : FinPlace K₁ → Prop}
    (h : ∀ᶠ v in Filter.cofinite, Q v) :
    ∃ B, ∀ D, B ≤ D.lo → ∀ v, v.resPrime ∈ Band.denominators I D → Q v := by
  let ⟨a, ha⟩ := (h.image fun v => (v.resPrime.val : ℝ)).bddAbove
  use (a + 1) * I.hi
  intro D hD v hv
  by_contra
  exact
    (I.hi_pos.le_of_mul_le_mul_right
          (hD.trans (D.lt.trans (NeutralSubstitution.mem_denominators.mp hv)).le)).not_gt
      (Trans.trans (ha (by solve_by_elim)) lt_add_one.infer1)
def _root_.Spectral.Flag.flagRate (i : Fin 2) :=
  if i = 0 then D₃.lo * (F.w / 2) else -D₃.hi * (F.w / 2)
def _root_.Band.flagBox : NeutralSubstitution.Box K₁ :=
  ⟨fun i j => F.mat i j, F.flagRate D₃⟩
def _root_.Spectral.Input.Loose v (x : NeutralSubstitution.Row K₁) :=
  ∃ (a : K₁) (b : NeutralSubstitution.Row K₁),
    v.abv a ≤ Real.exp (2 * Real.log v.resPrime.val) ∧
      (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.L (s.slot (φ v)) i + b i
structure _root_.Spectral.Input.neutralSubstitutionLocal v x where
  flag : v ∈ S → (Band.flagBox (s.flag v) D₂).Contains v x
  integral : v ∉ S → v.resPrime ∉ Real.cyclicFreq.denominators D₂ → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → s.Loose φ v x
structure _root_.Spectral.Input.Admits d (D : Band) (x : NeutralSubstitution.Row K₁) where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K₁) i, v (x i) ≤ Real.exp (-D.hi * d)
  fin : ∀ v, s.neutralSubstitutionLocal φ S D v x
variable {s φ S D₂} in
lemma _root_.Spectral.Input.Admits.restrict {d D' x} (h : s.Admits φ S d D₂ x) (hd : 0 ≤ d)
    (hD : D' ≤ D₂) : s.Admits φ S d D' x
    where
  ne := h.ne
  small v
    i :=
    Trans.trans (h.small ..)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD)) hd))
  fin
    v :=
    { flag
        hv := by
        let ⟨c, hc, hx⟩ := h.fin v |>.flag hv
        use c, fun i => Trans.trans (hc i) (Real.exp_le_exp.mpr ?_), hx
        have := s.flag v |>.w_nonneg.div_nonneg zero_le_two
        obtain ⟨⟩ := Band.le_iff.mp hD
        simp [Band.flagBox, Spectral.Flag.flagRate]
        split <;> gcongr
      integral hv
        hp :=
        h.fin v |>.integral hv
          (hp <|
            (fun D D' h p hp =>
                NeutralSubstitution.mem_denominators.mpr
                  ⟨NeutralSubstitution.mem_denominators.mp hp |>.1.trans (Band.le_iff.mp h |>.1),
                    Band.le_iff.mp h |>.2.trans_lt (NeutralSubstitution.mem_denominators.mp hp)⟩)
              D' D₂ hD v.resPrime ·)
      loose := h.fin v |>.loose }
def _root_.Spectral.Input.denRate : Place K₁ → ℝ :=
  Finset.primePart (Real.cyclicFreq.denominators D₂) fun p => 2 * Real.log p.val
def _root_.Spectral.Input.flagTotal :=
  ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)
def _root_.Spectral.Input.flagPart :=
  S.finitePart fun v => (s.flag v).w / 2
def _root_.NeutralSubstitution.Row.rowHeight :=
  Function.gaugeMean fun v => Real.log <| v.abvMax x₂
lemma _root_.Ne.rowMean {x : NeutralSubstitution.Row K₁} :
    x ≠ 0 → x.rowHeight.HasMean (Real.log <| ·.abvMax x) := fun hx => by
      use ?_
      rfl
      let ⟨i, hi⟩ := Function.ne_iff.mp hx
      change ∀ᶠ v : Place K₁ in Filter.cofinite, Real.log (v.abvMax x) = 0
      filter_upwards [(Filter.eventually_all.mpr fun j =>
            by
            by_cases h : x j = 0
            simp_all
            exact h.eventually_one.mono fun _ h => h.le :
          ∀ᶠ v : Place K₁ in Filter.cofinite, ∀ j, v.abv (x j) ≤ 1),
        hi.eventually_one] with v hv hv'
      have : v.abvMax x = 1 :=
        (v.abvMax_le zero_le_one hv).antisymm
          (hv'.symm.le.trans <| v.le_abvMax Set.finite_range.infer1 i)
      simp_all
section
variable (hx : Spectral.Input.Admits s φ S d₁ D₁ x₁) {s φ S}
include hx
lemma _root_.Spectral.Input.Admits.height_estimate (f : FinPlace K₁ → ℝ)
    (hf : ∀ v ∈ S, Real.log (v.place.abvMax x₁) ≤ f v) :
    x₁.rowHeight ≤
      -D₁.hi * d₁ + 2 * Real.cyclicFreq.denLog D₁ + ∑ v ∈ S, v.place.weight * f v := by
  rw [Band.denLog, Finset.mul_sum]
  apply
    hx.ne.rowMean.le
      ((Real.hasMean_arch.infer1.add (NeutralSubstitution.primePart_mean ..)).add
        NeutralSubstitution.finitePart_mean.infer2)
  rintro (v | v)
  simp only [Place.gaugeArch, Finset.primePart, Finset.finitePart, Place.isInf_inf, add_zero]
  exact
    (Real.log_le_iff_le_exp (Place.abvMax_pos _ Set.finite_range.infer1 hx.ne)).mpr
      (Place.abvMax_le _ Real.exp_pos.infer1.le <| hx.small v)
  rw [Real.arch_eq_zero (by simp), Finset.finitePart]
  split
  exact
    (hf.infer1 ‹_›).trans
      (le_add_of_nonneg_left <| by
        rw [Finset.primePart]
        positivity)
  exact
    (Real.log_le_iff_le_exp (Place.abvMax_pos _ Set.finite_range.infer1 hx.ne)).mpr
      (Place.abvMax_le _ Real.exp_pos.infer1.le fun i =>
        by
        rw [Finset.primePart]
        split
        · let ⟨a, b, ⟨ha, hb, h⟩⟩ := hx.fin v |>.loose ‹_›
          rw [h]
          refine Trans.trans v.isNonarchimedean.infer2 (max_le ?_ ((hb i).trans ?_))
          simp
          exact Trans.trans (mul_le_of_le_one_right v.abv.nonneg.infer1 v.abv_le_one.infer1) ha
          exact Real.one_le_exp_iff.mpr (by positivity)
        simpa using hx.fin v |>.integral ‹_› ‹_› _)
lemma _root_.Spectral.Input.Admits.flag_sup v :
    v ∈ S → Real.log (v.place.abvMax x₁) ≤ D₁.lo * ((s.flag v).w / 2) := fun hv =>
  (Real.log_le_iff_le_exp (Place.abvMax_pos _ Set.finite_range.infer1 hx.ne)).mpr
    (Place.abvMax_le _ Real.exp_pos.infer1.le fun i =>
      by
      let F := s.flag v
      obtain ⟨c, hc, rfl⟩ := hx.fin v |>.flag hv
      have hb j : v.abv (_ * F.mat j i) ≤ _
      simp
      refine
        Trans.trans (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.mat ..)))
          ((hc j).trans ?_)
      apply Real.exp_le_exp.mpr
      simp only [Band.flagBox, Spectral.Flag.flagRate]
      split
      rfl
      exact
        mul_le_mul_of_nonneg_right ((neg_nonpos.mpr D₁.hi_pos.le).trans D₁.pos.le)
          (F.w_nonneg.div_nonneg zero_le_two)
      rw [Fin.sum_univ_two]
      exact Trans.trans v.isNonarchimedean.infer2 (max_le (hb 0) <| hb 1))
lemma _root_.Spectral.Input.Admits.rowHeight_upper :
    0 ≤ d₁ →
      Real.cyclicFreq.denLog D₁ ≤ D₁.lo * Real.cyclicFreq.width →
        x₁.rowHeight ≤ D₁.lo * (2 * Real.cyclicFreq.width + s.flagTotal S) :=
            fun hd hden => hx.height_estimate.infer1 hx.flag_sup |>.trans (by grind
            [Spectral.Input.flagTotal, Finset.mul_sum, D₁.hi_pos.le.mul_nonneg hd])
end
def _root_.NeutralSubstitution.Row.neutralSubstitutionSigned :=
  if F.cross x₂ = 0 then -F.w / 2 else F.w / 2
structure _root_.Spectral.Input.Aux d p m where
  D : Fin m → Band
  cover : Nat.Primes.Covers p D
  χ : m.Fin → Module.Basis (Fin 2) K₁ (NeutralSubstitution.Row K₁)
  admits : ∀ i j, Spectral.Input.Admits s φ S d (D i) <| χ i j
set_option maxHeartbeats 1100000 in
theorem _root_.Spectral.Input.neutralSubstitutionAuxiliary (hS :
    (∀ v ∉ S, (s.flag v |>.w) = 0)) : ∀ᶠ d in 𝓝[<] Real.cyclicFreq.width,
          ∃ z,
            ∃ C > 0,
              ∀ R,
                ∃ p,
                  R ≤ Real.log p.val ∧
                    ∃ m : ℕ,
                      m ≤ C * Real.log p.val ∧
                        ∀ B,
                          ∃ a : Spectral.Input.Aux s φ S d p m,
                            (∀ i, B ≤ (a.D i).lo) ∧ ∀ i, (a.D i).lo / (a.D i).hi = z := by
  have det v D : (Band.flagBox (K₁ := K₁) (s.flag v) D).det = 1
  simpa [Band.flagBox, NeutralSubstitution.Box.det, Matrix.det_fin_two] using
    congrArg (Int.cast (R := K₁)) (s.flag v).det
  have loose :
    ∀ᶠ v in Filter.cofinite,
      ∃ B : NeutralSubstitution.Box K₁,
        B.UnitDet v ∧
          B.Exact v ∧
            B.vol = 2 * Real.log v.resPrime.val ∧
              ∀ x, B.Contains v x → Spectral.Input.Loose s φ v x
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K₁) ≠ 0
  by_contra! h
  exact s.x_ne_zero <| funext fun xc => Subtype.ext (h xc)
  filter_upwards [(Filter.eventually_all.mpr fun τ =>
        Place.eventually_iff_fin.mp <| Not.eventually_one <| by simp_all [s.slot_eq] :
      ∀ᶠ v : FinPlace K₁ in Filter.cofinite, ∀ τ, v.abv (s.L (s.slot τ) i) = 1)] with
    v hv
  let : NeutralSubstitution.Box K₁ :=
    ⟨![(s.L (s.slot (φ v)) ·), Pi.single (1 - i) 1], ![2 * Real.log v.resPrime.val, 0]⟩
  refine ⟨this, ?_, ?_, by simp [this, NeutralSubstitution.Box.vol], ?_⟩
  fin_cases i <;>
    simpa [NeutralSubstitution.Box.UnitDet, NeutralSubstitution.Box.det, this] using hv.infer1
  intro j
  fin_cases j
  exact ⟨(v.resPrime.val : K₁)⁻¹ ^ 2, by simp
      [v.abv_resPrime, this, two_mul, Real.exp_add, sq, Real.exp_log NumberTheory.prime_pos.infer1]⟩
  exact ⟨1, by simp [this]⟩
  rintro x ⟨c, hc, rfl⟩
  refine ⟨_, _, hc 0, fun j => ?_, fun j => rfl⟩
  simp [this, Pi.single_apply]
  split <;> simp_all [this]
  have mean x : Real.HasMean (fun v : Place K₁ => Real.log (v.abv x)) 0 :=
    ⟨Place.hasFiniteSupport_log.infer1, Place.product_formula.infer1⟩
  obtain ⟨ρ, hr, C, hL⟩ :
    ∃ ρ > Real.cyclicFreq.width,
      ∃ C,
        ∀ {d D x},
          Spectral.Input.Admits s φ S d D x →
            0 ≤ d →
              Band.denLog Real.cyclicFreq D ≤ D.lo * Real.cyclicFreq.width →
                D.lo * (ρ + d - 2 * Real.cyclicFreq.width) ≤
                  S.card * NeutralSubstitution.Row.rowHeight x + C
  have auxLemma (F : Spectral.Flag) (v : FinPlace K₁) :
    ∃ C ≥ 0,
      ∀ x : NeutralSubstitution.Row K₁,
        F.cross x ≠ 0 →
          Real.log (v.place.abvMax x) ≤
            Real.log (v.abv (F.cross x)) +
              (NeutralSubstitution.Row.rowHeight x + C) / v.place.weight
  let C := Real.log (‖F.α 0‖ + ‖F.α 1‖)
  refine ⟨Max.max C 0, le_max_right.infer2, fun x hx => ?_⟩
  have hne : x ≠ 0
  rintro rfl
  simp [Spectral.Flag.cross] at hx
  let g w :=
    Real.log (w.abvMax x) + Place.gaugeArch w C - Real.log (w.abv (F.cross x))
  have hg : Real.HasMean g (NeutralSubstitution.Row.rowHeight x + C - 0)
  apply ((Ne.rowMean hne).add (Real.hasMean_arch C)).add
  have h := mean (F.cross x)
  exact
    ⟨h.light.hasFiniteSupport.neg, h.eq ▸ by simp [Function.gaugeMean, finsum_neg_distrib]⟩
  rw [sub_le_iff_le_add'.symm, le_div_iff₀ v.place.weight_pos]
  simpa [g, Place.gaugeArch, mul_comm] using
    (hg.eq ▸ by
      refine
        single_le_finsum _ hg.light.hasFiniteSupport.mul_right.infer1 fun w =>
          mul_nonneg w.weight_pos.le <| sub_nonneg.mpr ?_
      rw [Real.log_le_iff_le_exp <| w.abv.pos hx, Real.exp_add,
        Real.exp_log (w.abvMax_pos Set.finite_range.infer1 hne)]
      have hb i := w.le_abvMax (Set.finite_range x) i
      cases w with
      | fin u =>
        rw [Real.arch_eq_zero (by simp), Real.exp_zero, mul_one]
        exact F.abv_cross_le.infer2 |>.trans (by simp_all)
      | inf
        u =>
        rw [Place.gaugeArch, if_pos (by simp), mul_comm.infer2, Spectral.Flag.cross,
          sub_eq_add_neg]
        refine
          (Place.inf u |>.abv.add_le ..).trans
            (le_trans ?_
              (mul_le_mul_of_nonneg_right Real.le_exp_log.infer1
                ((Place.inf u).abvMax_pos Set.finite_range.infer1 hne).le))
        rw [AddGroupSeminormClass.map_neg_eq_map, map_mul, map_mul, add_mul]
        have hi i : (Place.inf u).abv _ = ‖F.α i‖ := u.map_intCast.infer1
        rw [hi, hi]
        gcongr <;> apply hb :
          v.place.weight * g v.place ≤ NeutralSubstitution.Row.rowHeight x + C - 0).trans <|
      by simp
  let ⟨ρ, hr, hr'⟩ := s.stable
  choose C hc hc' using fun v => auxLemma (s.flag v) v
  use ρ, hr, ∑ v ∈ S, C v
  intro d D x hx hd hden
  let f v :=
    -D.lo * NeutralSubstitution.Row.neutralSubstitutionSigned (s.flag v) x +
      (NeutralSubstitution.Row.rowHeight x + C v) / v.place.weight
  have hn : 0 ≤ x.rowHeight
  let ⟨i, hi⟩ := Function.ne_iff.mp hx.ne
  exact
    mean.infer1 |>.le (Ne.rowMean hx.ne) fun v =>
      Real.log_le_log (v.abv.pos hi) <| v.le_abvMax (Set.finite_range x) i
  have :=
    hx.height_estimate f <| fun v hv => by
      dsimp [f, NeutralSubstitution.Row.neutralSubstitutionSigned]
      split
      exact hx.flag_sup v hv |>.trans <| le_add_of_le_of_nonneg (by linarith) (div_nonneg
          (add_nonneg hn (hc v)) v.place.weight_pos.le)
      rename_i hne
      refine hc' v x hne |>.trans (add_le_add_left ?_ _)
      let ⟨c, hc, hx⟩ := hx.fin v |>.flag hv
      have he : (s.flag v).cross x = c 1
      have := det v D
      simp_all [Spectral.Flag.cross, Band.flagBox, NeutralSubstitution.Box.det]
      grind
      apply ((Real.log_le_iff_le_exp (v.abv.pos hne)).mpr <| he ▸ hc 1).trans
      exact
        mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le) <|
          div_nonneg (s.flag v).w_nonneg zero_le_two
  simp only [f, mul_add, mul_div_cancel₀ _ Place.weight_pos.infer1.ne',
    mul_left_comm.infer1 (-D.lo)] at this
  simp [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  linarith [mul_le_mul_of_nonneg_left
      (by
        apply hr' x hx.ne |>.trans
        refine finsum_eq_sum_of_support_subset _ ?_ |>.le
        exact fun v hv =>
          by_contra fun h => by
            apply hv
            simp [hS v h] :
        ρ ≤ ∑ v ∈ S, v.place.weight * NeutralSubstitution.Row.neutralSubstitutionSigned.infer2)
      D.pos.le,
    mul_le_mul_of_nonneg_right D.lt.le hd]
  let I := Real.cyclicFreq
  have den {g} (hg : 0 < g) :
    g < I.len →
      Filter.atTop.Tendsto (fun t => Band.denLog I (hg.logBand t) / t.exp)
        (𝓝 (1 / I.lo - g.exp / I.hi))
  intros
  let := g.exp_pos.div_pos I.hi_pos
  have scale {a} (ha : 0 < a) :
    Filter.atTop.Tendsto
      (fun t =>
        (∑ p ∈ Real.primeEstimatePrimes (Real.log (a * t.exp)), Real.log p.val) / Real.exp t)
      (𝓝 a)
  have := (PrimeEstimate.theta.comp (Real.tendsto_exp_atTop.const_mul_atTop ha)).mul_const a
  grind
  refine
    Filter.Tendsto.congr' (.of_forall fun t => ?_)
      ((scale (one_div_pos.mpr I.pos)).sub (scale this))
  dsimp
  rw [Band.denLog, Band.denominators, LT.lt.logBand, (one_div_mul_eq_div I.lo t.exp).symm,
    mul_div_right_comm.infer1, Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact
    hp.trans
      (Real.log_le_log (this.mul_pos t.exp_pos)
        (mul_le_mul_of_nonneg_right
          (by
            rw [I.hi_pos.div_le_div_iff₀ I.pos, one_mul, I.pos.le_div_iff₀.symm,
              Band.exp_len.infer1.symm]
            gcongr)
          t.exp_pos.le))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds Real.cyclicFreq.width_pos,
    mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show 2 * Real.cyclicFreq.width - ρ < Real.cyclicFreq.width by linarith))] with
    d hd hd₀ hd'
  let a := ρ + d - 2 * Real.cyclicFreq.width
  have :
    ∀ᶠ g in 𝓝[>] 0,
      ∀ hg : 0 < g,
        ∀ᶠ t in Filter.atTop, ∃ x, Spectral.Input.Admits s φ S d (LT.lt.logBand hg t) x
  have hA := S.finite_toSet
  let E v := if v ∈ (↑S : Set (FinPlace K₁)) then v.step.log else 0
  let C := Real.log 2 + |Gauge.spanLoss K₁| + Gauge.fieldLoss K₁ + E.away.gaugeMean
  let ⟨B, hB⟩ :=
    Real.cyclicFreq.denominators_eventually
      (S.finite_toSet.eventually_cofinite_notMem.and loose)
  have h D (hD : B ≤ D.lo)
    (hd :
      C - (2 * Real.cyclicFreq.denLog D + (D.lo - D.hi) * s.flagTotal S) / 2 ≤ -D.hi * d) :
    ∃ x, (Spectral.Input.Admits s φ S) d D x
  have h v :
    ∃ F,
      F.UnitDet v ∧
        (v ∉ S → F.Exact v) ∧
          Spectral.Input.denRate D (.fin v) + (D.lo - D.hi) * s.flagPart S (.fin v) ≤ F.vol ∧
            (v ∉ S →
                v.resPrime ∉ Real.cyclicFreq.denominators D → F = NeutralSubstitution.Box.std) ∧
              ∀ x, F.Contains v x → s.neutralSubstitutionLocal φ S D v x
  simp [Spectral.Input.denRate, Finset.primePart, Spectral.Input.flagPart, Finset.finitePart]
  by_cases hp : v.resPrime ∈ Real.cyclicFreq.denominators D
  let ⟨hn, F, ⟨hu, ⟨he, hv, hl⟩⟩⟩ := hB D hD v hp
  change v ∉ S at hn
  use F
  simp [hp, hn, hv, hu, he]
  intro x hx
  exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
  by_cases hv : v ∈ S
  use D.flagBox (s.flag v)
  simp [NeutralSubstitution.Box.UnitDet, det, hv, hp]
  simp [NeutralSubstitution.Box.vol, Band.flagBox, Spectral.Flag.flagRate, sub_eq_add_neg,
    add_mul]
  exact fun x hx => ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
  use NeutralSubstitution.Box.std
  simp [hv, hp]
  intro x hx
  have this i : v.abv (x i) ≤ 1
  obtain ⟨c, hc, rfl⟩ := hx
  simpa [NeutralSubstitution.Box.std, Pi.single_apply] using hc i
  exact ⟨fun h => (hv h).elim, fun _ _ => this,
    fun _ => ⟨0, x, by simpa using Real.exp_pos.infer1.le, this, by simp⟩⟩
  choose F hu he hf hstd hlocal using h
  have hc : ∀ᶠ v in Filter.cofinite, F v = NeutralSubstitution.Box.std :=
    (S.finite_toSet.eventually_cofinite_notMem.and
          (Finset.finite_preimage (Real.cyclicFreq.denominators D)).eventually_cofinite_notMem).mono
      fun v h => hstd v h.1 h.2
  rw [Band.denLog, Finset.mul_sum, Spectral.Input.flagTotal] at hd
  unfold C at hd
  choose l t z hs hv hl ht hbox using fun v =>
    by
    apply FinPlace.boxTriangle _ v (hu v) (E := E v)
    grind
  have h0 :=
    (hA.eventually_cofinite_notMem.mono fun _ h => h.ite_eq_right) |>.and hc |>.mono fun v h =>
      hs v h.1 h.2
  have hl0 := h0.mono fun _ h => h.1
  have ht0 := h0.mono fun _ h => h.2.1
  have := by
    apply
      ((NeutralSubstitution.primePart_mean K₁ (Real.cyclicFreq.denominators D) fun p =>
                2 * Real.log p.val).add
            ((NeutralSubstitution.finitePart_mean ..).const_mul _)).le
        ((hl0.light_away.hasMean.add ht0.light_away.hasMean).add
          ((Filter.Eventually.light_away
                (hA.eventually_cofinite_notMem.mono fun _ h => h.ite_eq_right)).hasMean.const_mul
            2))
    rintro (v | v)
    simp [Function.away, Finset.primePart, Finset.finitePart]
    exact Trans.trans (hf v) (hv v)
  let ⟨b, hb0, hb, hb'⟩ := ht0.gaugeScaled ht
  by_cases l.away.gaugeMean ≤ t.away.gaugeMean
  use ![0, b], (hb0 <| congrFun · 1)
  swap
  · refine fun v => hlocal.infer2 <| hbox v _ (by simp [Real.exp_nonneg]) ?_
    simpa using hb v
  intro w i
  fin_cases i
  simp [Real.exp_nonneg]
  exact
    Trans.trans (hb' w)
      (Real.exp_le_exp.mpr <| by linarith [abs_nonneg <| Gauge.spanLoss K₁, one_lt_two.log_pos])
  let ⟨a, ha0, ha, ha'⟩ := hl0.gaugeScaled hl
  let s := (l.away.gaugeMean - t.away.gaugeMean) / 2
  let ⟨c, hc⟩ :=
    (by
      let a v := z v * a / b
      have ha : ∀ᶠ v in Filter.cofinite, a v = 0 := h0.mono fun v h => by grind
      have hs := Filter.eventually_cofinite.mp ha
      let ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K₁)) hs.toFinset a
      have : (d.val : K₁) ≠ 0 := by simp
      have den v : ∃ z : 𝓞 K₁, z = d.val * a v
      by_cases h : a v = 0
      simp_all
      exact hd v <| hs.mem_toFinset.mpr h
      choose z hz using den
      have hs :=
        Filter.eventually_cofinite.mp
          ((Place.eventually_iff_fin.mp this.eventually_one).mono fun v hv => hv.ge : ∀ᶠ v :
              FinPlace K₁ in Filter.cofinite, 1 ≤ v.abv d.val)
      choose n hn using fun v : FinPlace K₁ =>
        exists_pow_lt_of_lt_one (v.abv.pos this) v.one_lt_step.inv_lt_one_of_one_lt₀
      simp_rw [inv_pow, zpow_natCast.infer2.symm, zpow_neg.infer2.symm] at hn
      obtain ⟨b, hb⟩ :=
        IsDedekindDomain.exists_forall_sub_mem_ideal _ n (fun v _ => v.prime)
          (fun _ => fun _ _ => fun _ h => fun e => h <| IsDedekindDomain.HeightOneSpectrum.ext e)
          (z ·)
      refine ⟨b / d.val, fun v => ?_⟩
      rw [div_sub' this, ← hz, map_div₀, div_le_iff₀ <| v.abv.pos this, one_mul]
      by_cases h : 1 ≤ v.abv d.val
      exact Trans.trans (v.abv_le_one (b - z v)) h
      simpa using ((v.mem_pow_iff ..) (hb v (hs.mem_toFinset.mpr h))).trans_lt (hn v) |>.le :
      ∃ c, ∀ v : FinPlace K₁, v.abv (c - (z v * a / b)) ≤ 1)
  let ⟨x, y, ⟨hx0, hx, ⟨hy, hx', hy'⟩⟩⟩ :=
    (by
      have hs : 0 ≤ s
      unfold s
      linarith
      let b := integralBasis K₁
      let I := Module.Free.ChooseBasisIndex ℤ <| 𝓞 K₁
      let z (u : FnZ I) := ∑ i, (u i : ℚ) • b i
      have repr u i : b.repr (z u) i = u i := b.repr_sum_self _ i
      have int u : IsIntegral ℤ <| z u
      exact IsIntegral.sum _ fun i _ => by
        rw [Rat.smul_def, Rat.cast_intCast]
        apply isIntegral_algebraMap.mul
        rw [integralBasis_apply ..]
        exact RingOfIntegers.basis K₁ i |>.prop
      have norm {x r} (h : ∀ i, |_| ≤ r.exp) (w : InfinitePlace K₁) :
        w x ≤ Real.exp (r + Gauge.spanLoss K₁)
      rw [Real.exp_add, ← b.sum_repr x]
      apply le_trans (b := ∑ i, w _) (w.1.sum_le ..)
      apply
        le_trans _ <|
          mul_le_mul_of_nonneg_left
            ((le_ciSup (Set.finite_range _).bddAbove w).trans (Real.le_exp_log _))
            (Real.exp_pos _).le
      rw [Finset.mul_sum]
      gcongr
      rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast]
      exact mul_le_mul_of_nonneg_right (h i) (w.1.nonneg _)
      let := ⌊s.exp⌋₊ + 1
      let v (u : I → Fin (this + 1)) i : ℤ := u i
      let f u i : ℝ := b.repr (c * z (v u)) i
      let g u i := Int.fract (f u i) * this
      let bin u i : this.Fin :=
        ⟨⌊g u i⌋₊,
          (Nat.floor_lt (by positivity)).mpr
            (mul_lt_of_lt_one_left (by positivity) Int.fract_lt_one.infer1)⟩
      obtain ⟨u, t, ne, e⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt bin <|
          by
          simpa using Nat.pow_lt_pow_left this.lt_succ_self Fintype.card_pos.ne'
      refine
        ⟨z (v u) - z (v t), z fun i => ⌊f u i⌋ - ⌊f t i⌋, ?_, (int _).sub (int _), int _,
          norm ?_, norm ?_⟩
      refine fun h => ne <| funext fun i => ?_
      simpa [repr, v, Fin.ext_iff] using (congrArg fun xc => b.repr xc i) <| sub_eq_zero.mp h
      intro
      rw [map_sub, Finsupp.sub_apply, repr, repr]
      push_cast
      apply
        le_trans _
          (by
            simp [this, Real.exp_add, zero_lt_two.exp_log]
            linarith [s.exp_pos.le.floor_le, Real.one_le_exp hs] : this ≤ Real.exp _)
      unfold v
      rw [abs_le]
      norm_cast
      exact Int.subNatNat_eq_coe ▸ by omega
      intro i
      simp only [mul_sub, map_sub, Finsupp.sub_apply, repr]
      push_cast
      have h a := (Nat.floor_eq_iff (show 0 ≤ g a i from (by positivity))).mp rfl
      rw [Real.exp_neg, one_div.infer1.symm, s.exp_pos.le_div_iff₀]
      apply
        (mul_le_mul_of_nonneg_left
            (by simpa [this] using Nat.lt_floor_add_one.infer1 |>.le : Real.exp s ≤ this)
            (abs_nonneg _)).trans
      rw [← abs_of_nonneg <| this.cast_nonneg (α := ℝ), abs_mul.infer2.symm]
      convert
        (by
          rw [abs_sub_le_iff]
          have := congrArg (Nat.cast : FnR ℕ) (congrArg Fin.val (e.congrFun i))
          grind [h u, h t] : |g u i - g t i| ≤ 1)
      unfold g Int.fract
      ring :
      ∃ x y,
        x ≠ 0 ∧
          IsIntegral ℤ x ∧
            IsIntegral ℤ y ∧
              (∀ w : InfinitePlace K₁, w x ≤ Real.exp (s + Real.log 2 + Gauge.spanLoss K₁)) ∧
                ∀ w : InfinitePlace K₁, w (c * x - y) ≤ Real.exp (-s + Gauge.spanLoss K₁))
  let := c * x - y
  use ![a * x, b * this], (ha0.mul_ne_zero hx0 <| congrFun · 0)
  swap
  refine fun v => hlocal _ _ ?_
  have hx := FinPlace.isIntegral_iff.infer1 hx v
  apply hbox
  simp
  exact Trans.trans (mul_le_of_le_one_right (v.abv.nonneg _) hx) (ha v)
  let := b * this - z v * (a * x)
  change v.abv this ≤ _
  rw [show this = b * ((c - z v * a / b) * x - y)
      by
      field_simp
      ring,
    map_mul]
  refine (Trans.trans (mul_le_of_le_one_right (v.abv.nonneg _) ?_) (hb v))
  rw [sub_eq_add_neg]
  refine Trans.trans (v.isNonarchimedean ..) (max_le ?_ ?_)
  rw [map_mul]
  exact Trans.trans (mul_le_of_le_one_right (v.abv.nonneg _) hx) (hc v)
  simp
  exact FinPlace.isIntegral_iff y hy v
  · intro w
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    all_goals simp
    apply (((mul_le_mul (ha' w)) (hx' w)) (w.1.nonneg _) (Real.exp_pos _).le).trans
    swap
    apply (((mul_le_mul (hb' w)) (hy' w)) (w.1.nonneg _) (Real.exp_pos _).le).trans
    all_goals
      rw [Real.exp_add.infer2.symm, Real.exp_le_exp]
      unfold s
      linarith [le_abs_self <| Gauge.spanLoss K₁, one_lt_two.log_pos]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds <|
      (by   apply ContinuousAt.eventually_lt
            fun_prop
            fun_prop
            simp [Band.width] at hd ⊢
            linarith :
            ∀ᶠ g in 𝓝 _,
              0 -
                  (2 * (1 / Real.cyclicFreq.lo - Real.exp g / Real.cyclicFreq.hi) +
                      (1 - Real.exp g) * Spectral.Input.flagTotal s S) /
                    2 <
                -Real.exp g * d).and <|
        gt_mem_nhds Real.cyclicFreq.len_pos] with
    g hg'
  intro hg
  filter_upwards [tendsto_const_nhds (x := C).div_atTop Real.tendsto_exp_atTop |>.sub
        ((((den hg hg'.2).const_mul 2).add_const _).div_const 2) |>.eventually_le_const
      hg'.1,
    Real.tendsto_exp_atTop.eventually <| Filter.eventually_ge_atTop B] with t ht hB
  apply h _ hB
  simp
  field_simp at ht
  linarith
  let ⟨b, had, hb, hb'⟩ := this.and (Ioo_mem_nhdsGT Real.cyclicFreq.len_pos) |>.exists
  let g := b / 2
  have hg := half_pos hb
  let := S.card * (2 * Real.cyclicFreq.width + Spectral.Input.flagTotal s S) + |C|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, this < Real.exp _ * a :=
    ((Real.tendsto_exp_atTop.comp
                (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const
            (by linarith) |>.eventually <|
        Filter.eventually_gt_atTop this).exists
  let A t :=
    ∃ b : Module.Basis (Fin 2) K₁ _, ∀ i, Spectral.Input.Admits s φ S d (hg.logBand t) <| b i
  let f (i : Fin N) := i.val * g + g
  have hf : ∀ᶠ t in Filter.atTop, ∃ i, A (t + f i) := by
    obtain ⟨t₀, ht₀⟩ :=
      Filter.eventually_atTop.1 <|
        (had hb).and <|
          by
          filter_upwards [den hb hb' |>.eventually_le_const
              (by
                simp only [Band.width, sub_lt_sub_iff_left,
                  div_lt_div_iff_of_pos_right Real.cyclicFreq.hi_pos]
                simp_all :
                1 / Real.cyclicFreq.lo - Real.exp b / Real.cyclicFreq.hi <
                  Real.cyclicFreq.width)] with
            t ht
          exact (div_le_iff₀' Real.exp_pos.infer1).mp ht
    filter_upwards [Filter.eventually_ge_atTop t₀, Filter.eventually_ge_atTop 0] with t ht ht'
    let t' (n : ℕ) := t + n * g
    have ht₁ n := ht₀ (t' n) (ht.trans (le_add_of_nonneg_right (by positivity)))
    choose x hx using (ht₁ · |>.1)
    by_contra! hbad
    have heq n (hn : n ≤ N) :
      NeutralSubstitution.Row.rowHeight (x 0) = NeutralSubstitution.Row.rowHeight (x n)
    induction n
    rfl
    rename_i n ih
    refine (ih (by omega)).trans <| by_contra fun hne => hbad ⟨n, hn⟩ ?_
    · use
        basisOfLinearIndependentOfCardEqFinrank
            (by
              rw [LinearIndependent.pair_iff' (hx n).ne]
              refine fun a ha => hne <| ha ▸ .symm ?_
              rw [← zero_add (x n).rowHeight, ← ((mean a).add (hx n).ne.rowMean).eq,
                NeutralSubstitution.Row.rowHeight, Function.gaugeMean, Function.gaugeMean]
              refine finsum_congr fun v => congrArg _ ?_
              rw [←
                Real.log_mul
                  (v.abv.pos (by rintro rfl; exact hx n.succ |>.ne <| by simpa using ha.symm)).ne'
                  (v.abvMax_pos (Set.finite_range _) (hx n).ne)]
              simp [Place.abvMax, Real.mul_iSup_of_nonneg _] :
              LinearIndependent K₁ ![x n, x n.succ]) <|
          (by simp)
      simp
      constructor
      apply (hx n).restrict hd₀.le
      swap
      apply (hx n.succ).restrict hd₀.le
      all_goals
        simp [Band.le_iff, t', ← Real.exp_add, g, f]
        constructor <;> linarith
    apply (mul_lt_mul_of_pos_left hN (Real.exp_pos t)).not_ge
    have h := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
    rw [heq N le_rfl] at h
    have l := hL (hx N) hd₀.le (ht₁ N).2
    simp [t', Real.exp_add] at h l
    unfold this a
    nlinarith [Real.one_le_exp ht', le_abs_self C, abs_nonneg C,
      S.card.cast_nonneg (α := ℝ)]
  clear * - hf hg
  have mesh {x d} : 0 ≤ x → 0 < d → ∃ n : ℕ, (n : ℝ) ≤ x / d ∧ |n * d - x| ≤ d
  intro hx hd
  have h := (Nat.floor_eq_iff (hx.div_nonneg hd.le)).mp rfl
  refine ⟨_, h.1, ?_⟩
  rw [hd.le_div_iff₀, hd.div_lt_iff₀] at h
  grind [abs_le]
  have auxLemma R {ε} :
    0 < ε →
      ∃ p : Nat.Primes,
        R ≤ Real.log p.val ∧
          ∀ B y, ∃ t ≥ B, A t ∧ Real.neutralSubstitutionClose ε (Real.log p.val) t y
  have auxLemma N {ε} :
    0 < ε →
      ∃ P : Fin N → Nat.Primes,
        (∀ i, R ≤ Real.log (P i).val) ∧
          ∃ T ≥ 0,
            ∀ y : Fin N → ℝ,
              ∃ x ∈ Set.Icc 0 T,
                ∀ i, Real.neutralSubstitutionClose ε (Real.log (P i).val) x <| y i
  intro hε
  induction N generalizing ε
  use Fin.elim0
  simp
  tauto
  rename_i ih
  let d := ε / 3
  have hd : 0 < d := by positivity
  let ⟨P, hP, ⟨T, hT, hc⟩⟩ := ih hd
  let δ := d / (T / d + 1)
  have hδ : 0 < δ := by positivity
  let L i := Real.log (P i).val
  obtain ⟨q, hq, hq'⟩ :
    ∃ p : Nat.Primes,
      R ≤ Real.log p.val ∧ ∀ i, Real.neutralSubstitutionClose δ (L i) (Real.log p.val) d
  have hfact i : Fact (0 < L i) := ⟨Nat.prime_log_pos _⟩
  let a i : AddCircle <| L i := (1 : ℝ)
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, hR⟩ :=
    ((mapClusterPt_zero_atTop_nsmul a |>.frequently (p := fun x => ‖x‖ < δ / 2) <|
            continuous_norm.continuousAt.eventually <| gt_mem_nhds (by simpa)).and_eventually <|
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d).eventually <|
          (PrimeEstimate.Result.exists_prime (half_pos hδ)).and <|
            Filter.eventually_ge_atTop R).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have := norm_le_pi_norm.infer1 i |>.trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at this
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at this
  use round ((L i)⁻¹ * n), (by grind)
  let D := Real.log q.val
  have hD : 0 < D := Nat.prime_log_pos _
  refine ⟨Fin.cons q P, ?_, D + T / d * D, (by positivity), ?_⟩
  simpa [Fin.forall_fin_succ] using And.intro hq hP
  intro y
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hD .. |>.exists
  rw [zsmul_eq_mul, zero_add] at hk
  let t := y 0 + k * D
  let ⟨x, hx, hxy⟩ := hc fun i => y i.succ - t
  let ⟨n, hn, hn'⟩ := mesh hx.1 hd
  have := hn.trans <| div_le_div_of_nonneg_right hx.2 hd.le
  use t + n * D,
    ⟨add_nonneg hk.1 (by positivity), add_le_add hk.2.le <| mul_le_mul_of_nonneg_right this hD.le⟩
  simp [Fin.forall_fin_succ, Fin.cons_zero]
  constructor
  use k + n
  dsimp [t, D]
  push_cast
  ring_nf
  simpa using hε.le
  refine fun i => (hxy i).elim fun j hj => (hq' i).elim fun m hm => ?_
  have : n * δ ≤ d
  rw [mul_div_assoc.infer3.symm, div_le_iff₀ (by positivity)]
  nlinarith
  use j + n * m
  push_cast
  simp only [abs_le] at hj hm hn' ⊢
  rw [show ε = 3 * d by ring]
  constructor <;> nlinarith
  intro hε
  obtain ⟨P, hP, T, -, hc⟩ := auxLemma N hε
  by_contra! hbad
  choose B y hy using fun i => hbad _ <| hP i
  have ht : ∀ᶠ t in Filter.atTop, ∀ i, B i ≤ t + f i
  exact
    Filter.eventually_all.mpr fun i =>
      (Filter.eventually_ge_atTop _).mono fun _ h => sub_le_iff_le_add.mp h
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp <| hf.and ht
  obtain ⟨x, hx, hxy⟩ := hc fun i => y i - f i - t
  obtain ⟨⟨i, this⟩, hb⟩ := ht _ <| le_add_of_nonneg_right hx.1
  apply hy i _ (hb i) this
  obtain ⟨k, hk⟩ := hxy i
  use k
  grind only
  let d := g / 8
  have hd : 0 < d := by positivity
  refine ⟨(Real.exp g)⁻¹, 1 / d + 1, ⟨by positivity, fun R => ?_⟩⟩
  obtain ⟨p, hp, hc⟩ := auxLemma (Max.max ..) hd
  have hL := le_trans le_max_right.infer2 hp
  have hL' := zero_lt_one.trans_le hL
  let := ⌊Real.log p.val / d⌋₊ + 1
  use p, le_trans le_max_left.infer2 hp, this
  constructor
  rw [add_mul, one_div_mul_eq_div]
  simpa [this] using add_le_add (Nat.floor_le (by positivity)) hL
  intro B
  choose t ht ha ht' using fun i : Fin this => hc B <| i.val * d - g / 2
  choose χ hχ using ha
  refine
    ⟨.mk (fun i => hg.logBand <| t i) ?_ χ hχ, fun i =>
      Trans.trans (ht i) (Trans.trans (lt_add_one _).le (Real.add_one_le_exp _)), ?_⟩
  swap
  intro i
  change Real.exp _ / (Real.exp g * Real.exp _) = _
  field_simp
  intro u hu
  let ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hL' (Real.log u) 0
  simp at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  clear mesh
  let : Fin this :=
    ⟨n,
      Nat.lt_succ_iff.mpr <| Nat.le_floor <| hn.trans <| div_le_div_of_nonneg_right hk.2.le hd.le⟩
  refine (ht' this).elim fun j hj => ⟨this, k + j, ?_⟩
  have := mul_pos (zpow_pos (NumberTheory.prime_pos p) (k + j)) hu
  simp only [Band.mem_iff, LT.lt.logBand]
  rw [Real.exp_add.infer2.symm, ← Real.le_log_iff_exp_le this, ← Real.log_lt_iff_lt_exp this,
    Real.log_mul (zpow_pos (NumberTheory.prime_pos p) _).ne' hu.ne', Real.log_zpow]
  grind
end
structure _root_.Cone.Env.Signals K [Field K] [NumberField K] {X} (A : Cone.Env X) (J : Type) where
  cut : Beal.Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I <| y j
  t : J → ℝ
variable {A : Cone.Env K₁} {K : Type}
section
variable [Field A₁] [NumberField A₁] (Y : A.Signals A₁ K) (s : Spectral.Input A₁)
def _root_.Cone.Env.Signals.Large :=
  (∀ j, Real.cyclicFreq.width ≤ Y.t j) ∧ ∀ j v, (s.flag v).w / 2 ≤ Y.t j
@[simps]
def _root_.Cone.Env.Signals.arg : K → Fin 2 → A.Tap A₁ := fun j i =>
  ⟨Y.cut, fun a => Y.y .., (Y.typed j).post (· i), 0⟩
@[simps]
def _root_.Cone.Env.Signals.flagArg : Spectral.Flag → K → Fin 2 → A.Tap A₁ := fun F j i =>
  ⟨Y.cut, fun a => ∑ k, _, (Y.typed j).post fun ξ₁ => ∑ k, F.mat i k * ξ₁ k, 0⟩
variable [Fintype K]
def _root_.Cone.Env.Signals.taps d :=
  ∑ j, ∑ i, Real.testTap (Y.arg j i) (Y.t j - d)
def _root_.Cone.Env.Signals.flagTaps F :=
  ∑ j, ∑ i, Real.testTap (Y.flagArg F j i) (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))
end
variable [Field K] [NumberField K]
def _root_.Spectral.Input.Supply (s : Spectral.Input K) {X J} [FiniteNE X] [Fintype J]
    {A : Cone.Env X} (Y : A.Signals K J) T {κ : ℝ} (hk : 0 < κ) δ v :=
  ∀ a,
    0 < a →
      a ≤ 1 →
        ∀ (L : FinPlace.ScaledModel v κ) W x,
          W.Sees (T + Y.taps 0 |>.scale a |>.read L) x →
            ∀ j τ,
                L.Feeds W Y.cut ⟨τ, Real.cyclicFreq.scale κ hk⟩ (a * (Y.t j + δ)) fun i w =>
                  ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k
def _root_.WindowPrice.System.neutralSubstitutionRule (P : WindowPrice.System K) s :=
  ∀ {X J} [FiniteNE X] [Fintype J] {A : Cone.Env X} (Y : A.Signals K J) T,
    Y.Large s →
      T.Pure →
        ∀ {κ} (hk : 0 < κ) {δ},
          0 < δ →
            (∀ᶠ v in Filter.cofinite, s.Supply Y T hk δ v) →
              ∀ S H,
                  (∀ v, (s.flag v).w ≠ 0 → v ∈ S) →
                    Disjoint S H →
                      ∑ v ∈ S,
                            v.place.weight *
                              (P.C.cost (T + Y.taps 0) -
                                (P.W v κ).cost (T + Y.flagTaps (s.flag v))) +
                          ∑ v ∈ H,
                            v.place.weight *
                              (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
                        P.C.cost (T + Y.taps Real.cyclicFreq.width) -
                            P.C.cost (T + Y.taps 0) +
                          κ * T.fee
section
def _root_.Band.cooling (I : Band) δ (p : Nat.Primes) :=
  2 / (I.lo * δ) * (Real.log p.val / p.val)
variable {I₁ δ₁ p}
lemma _root_.LT.lt.cooling_pos (hδ : 0 < δ₁) : 0 < Band.cooling I₁ δ₁ p := mul_pos
    (zero_lt_two.div_pos (I₁.pos.mul_pos hδ))
  (div_pos Nat.prime_log_pos.infer1 NumberTheory.prime_pos.infer1)
structure _root_.Band.Plan I δ (G : FinPlace K → Prop) {m} (D : Fin m → Band) M where
  scale : FinPlace K → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ I.denominators (D i) → G v ∧ scale v = Band.cooling I δ v.resPrime
  cost V : ∑ v ∈ V, v.place.weight * scale v ≤ M
lemma _root_.PrimeEstimate.Result.cooling_plan I (hδ : 0 < δ₁)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in Filter.cofinite, G v) :
    ∃ C > 0,
      ∃ B,
        ∀ m (D : Fin m → Band),
          (∀ i, B ≤ (D i).lo) → Nonempty (Band.Plan I δ₁ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ :
    ∃ C rfl B,
        ∀ D,
          B ≤ D.lo →
            ∀ V : Finset (FinPlace K),
              (∑ v ∈ V,
                  v.place.weight *
                    if (v.resPrime ∈ I.denominators D) then I.cooling δ₁ v.resPrime else 0) ≤
                C
  let ⟨C, hC, B, h⟩ :=
    (by
      let ⟨B, hB⟩ := Filter.eventually_atTop.1 (PrimeEstimate.theta.eventually_le_const one_lt_two)
      have := I.pos
      have := I.hi_pos
      refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, fun D hD => ?_⟩
      apply le_of_mul_le_mul_right.infer1 (D.pos.div_pos I.hi_pos)
      calc
        _ ≤ ∑ p ∈ Band.denominators.infer2, Real.log p.val := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro p hp
          rw [div_mul_eq_mul_div, div_le_iff₀ <| NumberTheory.prime_pos p]
          exact
            mul_le_mul_of_nonneg_left
              (I.hi_pos.div_le_iff₀.mpr
                (D.lt.trans (NeutralSubstitution.mem_denominators.mp hp)).le)
              (Nat.prime_log_pos p)
        _ ≤ _ :=
          Trans.trans
            (Finset.sdiff_subset.sum_le_sum_of_subset_of_nonneg fun p _ _ =>
              Nat.prime_log_pos p)
            ((div_le_iff₀ (D.pos.div_pos I.pos)) (hB.infer1 (I.pos.le_div_iff₀.mpr hD)))
        _ = _ := by field_simp :
      ∃ C > 0,
        ∃ B, ∀ D, B ≤ D.lo → ∑ p ∈ Band.denominators I D, Real.log p.val / p.val ≤ C)
  have := zero_lt_two.div_pos (I.pos.mul_pos hδ)
  refine .intro _ <| .intro (this.mul_pos hC) <| .intro B fun D hD V => ?_
  refine
    NeutralSubstitution.finitePart_mean.infer2 |>.le
        (NeutralSubstitution.primePart_mean K (I.denominators D) (I.cooling δ₁)) ?_ |>.trans
      ?_
  rintro (v | v)
  rfl
  grind [Finset.finitePart, Finset.primePart, LT.lt.cooling_pos]
  simp_all [Band.cooling, ← Finset.mul_sum]
  let ⟨A, hA⟩ := I.denominators_eventually hG
  let ⟨pmin, hpmin⟩ :=
    Filter.eventually_atTop.mp <|
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul.infer1.eventually_le_const
        (show 2 / (I.lo * δ₁) * 0 < 1 by simp)
  refine ⟨C, hC, Max.max B <| Max.max A (pmin * I.hi), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ I.denominators (D i)
  refine .intro <| .mk (fun v => if hit v then I.cooling δ₁ v.resPrime else 0) ?_ ?_ ?_
  intro
  split
  ·
    next hv =>
      use hδ.cooling_pos.le,
        hpmin.infer1 <| by
          let ⟨i, hi⟩ := hv
          exact
            I.hi_pos.le_of_mul_le_mul_right <|
              le_trans (by grind) ((D i).lt.trans (NeutralSubstitution.mem_denominators.mp hi)).le
  simp
  refine fun v i hi => ⟨by grind, ite_eq_left ?_⟩
  grind
  intro V
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hB (D i) (by grind) V
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) this
  rw [Finset.mul_sum.infer3.symm]
  apply mul_le_mul_of_nonneg_left.infer1 v.place.weight_pos.le
  split
  ·
    next hv =>
      let ⟨i, hi⟩ := hv
      apply
        le_trans.infer1
          ((Finset.single_le_sum fun _ _ => ite_nonneg hδ.cooling_pos.le le_rfl)
            (Finset.mem_univ i))
      grind
  grind [Finset.sum_nonneg]
end
structure _root_.NeutralSubstitution.Cleared (x : NeutralSubstitution.Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : NeutralSubstitution.Row <| 𝓞 K
  eqn i : num i = d * x i
def _root_.NeutralSubstitution.Row.clearRow (x : NeutralSubstitution.Row K) :=
  Classical.choice
    (by
      let ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
      choose n hn using hd
      exact ⟨d, nonZeroDivisors.coe_ne_zero.infer1, n, hn⟩ :
      Nonempty <| NeutralSubstitution.Cleared x)
variable (Y : A.Signals K K₂) {s : Spectral.Input K} {φ S d p m} (a : s.Aux φ S d p m)
  {κ : ℝ}
def _root_.Cone.Env.Signals.rowWin (j : K₂) (σ : Gal(K/ℚ)) (χ : NeutralSubstitution.Row K)
    (τ : ℝ) : 0 ≤ τ → A.Win K :=
  .mk Y.cut (fun a => ∑ i, _) ((Y.typed j).post fun v => ∑ i, χ.clearRow.num i * σ • v i) _
    χ.clearRow.ne τ
def _root_.Cone.Env.Signals.auxWin (hd : 0 ≤ d) i k j σ :=
  Y.rowWin j σ (a.χ i k) (_ * d) <| mul_nonneg (a.D i).hi_pos.le hd
variable [Fintype K₂] (n : FnR ι) (hn : ∀ v, 0 ≤ n v)
def _root_.Cone.Env.Signals.star hd (hκ : 0 < κ) :=
  ∑ i, ∑ k, ∑ j, ∑ σ, Real.testWin (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)
def _root_.Function.neutralSubstitutionCharge S H C :=
  2 + ∑ v ∈ S, n v + ∑ v ∈ H, n v + C
end
variable {q : ℕ}
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K} [Field K] [NumberField K] [Fintype ι] {v : FinPlace K} {κ} {L : v.ScaledModel κ}
  {W : L.series.World} (P : Nat.Packet K q ι) {x slots s h}
theorem _root_.Nat.Packet.sees_taps {x m B h} :
    W.Sees (P.taps B h m |>.read L) x ↔
      W.Assigns P.env x ∧
        ∀ a i,
            W.HasTapMod P.angle.cut (h a) m fun k w => P.row (B a) i <| x k w := by
  simp +contextual [Nat.Packet.taps, Ultrafilter.Series.World.sees_finset_sup, Nat.Packet.tap,
    Cone.Env.Tap.sees_read, Nat.Packet.rowTap]
theorem _root_.Nat.Packet.sees_markers_iff :
    W.Sees (P.markers slots h |>.read L) x ↔
      W.Assigns P.env x ∧ ∀ a, ∀ s ∈ slots a, W.Sees (P.marker a s h |>.read L) x := by
  rw [Nat.Packet.markers, Cone.Env.Test.read_sum, Ultrafilter.Series.World.sees_finset_sup]
  exact and_congr_right fun hx => forall_congr' fun a => by induction slots a using
      Multiset.induction_on <;> simp_all
theorem _root_.Nat.Packet.read_marker (L : v.ScaledModel κ) a s h :
    (P.marker a s h).read L =
      Finset.univ.sup fun b =>
        Finset.univ.sup fun i => P.markerWin a s b i |>.read L (P.angle.leaf s.band) h 0 :=
  by simp [Nat.Packet.marker, rfl.slope_one (w := P.markerWin ..)]
theorem _root_.Nat.Packet.sees_marker :
    W.Sees ((P.marker slots s h).read L) x ↔
      W.Assigns P.env x ∧
        ∀ b i,
            L.RealizesProfile W (Cone.Sector.cutFull (P.angle.side b))
              ((P.angle.leaf s.band).up 0 h) fun k w =>
              s.σ⁻¹ • P.sig slots b i (x k w) := by
  rw [P.read_marker, Ultrafilter.Series.World.sees_finset_sup]
  exact and_congr_right fun hx => by
    simp [Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read, hx, Band.lid_zero]
    rfl
theorem _root_.Nat.Packet.sees_markers :
    W.Sees (P.markers slots h |>.read L) x ↔
      W.Assigns P.env x ∧
        ∀ a,
          ∀ s ∈ slots a,
            ∀ b i,
                L.RealizesProfile W (Cone.Sector.cutFull (P.angle.side b))
                  (P.angle.leaf s.band |>.up 0 h) fun k w =>
                  s.σ⁻¹ • P.sig a b i (x k w) :=
  by simp +contextual [P.sees_markers_iff, P.sees_marker]
end
variable {u : Ultrafilter ι} {L₁ : u.Series} [Field K₂] [NumberField K₂] {v₁ : FinPlace K₂}
  {s₁ : Spectral.Input K₂}
section
  -- From OAI/NumberTheory/Beal/Calibration/TaperRamp.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Calibration/TaperCollect.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Calibration/TaperThermal.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Real.ramp (H : ℝ) (i : Fin q) :=
  H - H / q * i.val
variable (a₂ : Angle) (H) (i : Fin q)
def _root_.Angle.top₁ :=
  (1 - a₂.η) / 2 * (H + H.ramp i)
def _root_.Angle.top₂ :=
  (1 - a₂.η) / 2 * Real.ramp H i
variable (a : Angle) (D : Band) {X : TyOn ι} [FiniteNE.Each X] {A : Cone.Env.Each X} {J₁ H}
  {R : J₁ → Ultrafilter.Series.Read L₁ A} {e : FnR J₁} {T}
def _root_.Angle.taperCharge e H M (i : q.Fin) :=
  e * 2 * (a.leaf D).len * Max.max (Real.ramp H i - M) 0
def _root_.Angle.taperRebate e H d (i : q.Fin) :=
  e * D.len * (a.top₁ H i + a.top₂ H i - 2 * d)
def _root_.Angle.waste e H M (q : ℕ) :=
  e * (D.len * (H / q / 2 + M ^ 2 / H + 2 * a.η * H) + 6 * a.η * H)
theorem _root_.LT.lt.ramp_le (h : 0 < H) (i : q.Fin) : Real.ramp H i ≤ H := by
  apply sub_le_self
  positivity
theorem _root_.Angle.tops (h : 0 < H) (i : q.Fin) :
    0 ≤ a.top₂ H i ∧ a.top₂ H i ≤ a.top₁ H i ∧ Angle.top₁ a H i ≤ H := by
  have : 0 ≤ H.ramp i
  simp [Real.ramp]
  have := i.pos
  field_simp
  gcongr
  omega
  have := h.ramp_le i
  have := a.small
  have := a.pos
  unfold Angle.top₁ Angle.top₂
  refine ⟨?_, ?_, ?_⟩
  all_goals nlinarith
def _root_.Real.quad (H : ℝ) M z :=
  z * (H - z) / 2 + Max.max (M - z) 0 ^ 2
theorem _root_.Spectral.Input.Taper.collect' {s : Finset J₁}
    (h : ∀ j ∈ s, (R j).UB T (u.asymptoticConst (e j))) :
    s.sup R |>.UB T <| Ultrafilter.asymptoticConst u <| s.sum e := by
  simpa using
    Ultrafilter.Series.Read.ub_finset_sup h |>.mono le_rfl <| Finset.sup_le fun _ _ => le_rfl
variable [Fintype J₁] {L : v₁.ScaledModel H} {a₁ D₁ H₁ N} [NeZero N]
  (J : L.TaperPack a₁ D₁ H₁ N) (i₁ : Fin q) [Fintype K₁] (S : s₁.State q K₁)
  {v₂ : FinPlace K₂} {κ}
theorem _root_.Spectral.Input.Taper.last_rebate j
    (h : ∀ i, (R i).UB T (u.asymptoticConst (e i)))
    (h' :
      ∀ S,
        T ≤ S → (∀ i ≠ j, R i ≤ S) → (R j).UB S (u.asymptoticConst (e j - H))) :
    Finset.univ.sup R |>.UB T <| Ultrafilter.asymptoticConst u <| ∑ i, e i - H := by
  let := Finset.univ.erase j
  rw [show Finset.univ = Insert.insert j this by grind, Finset.sup_insert,
    Finset.sum_insert (by grind), add_sub_right_comm, map_add]
  apply
    (((h'.infer1 le_sup_left fun i hi => le_sup_of_le_right (Finset.le_sup (by grind))).sup_right
            _).mono
        le_rfl (le_rfl.sup_le le_sup_right)).trans
  simpa using (Spectral.Input.Taper.collect' fun i _ => h i).sup_left T
open NumberField
structure _root_.Spectral.Input.taperAux (s : Spectral.Input K₂) (v : FinPlace K₂) y where
  unram : v.abv (discr K₂) = 1
  simple : Real.cyclicFreq.hi ≤ v.resPrime.val * Real.cyclicFreq.lo
  large : Real.cyclicFreq.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1
def _root_.FinPlace.ScaledModel.TaperPack.taperPiece τ :=
  J.jet τ (a₁.top₁ H₁ i₁) (a₁.top₂ H₁ i₁)
def _root_.FinPlace.ScaledModel.TaperPack.crop d :=
  Finset.univ.sup' Finset.univ_nonempty (J.taperPiece i₁) ⊔ Plane.probeTap (Real.coneUp d)
theorem _root_.FinPlace.ScaledModel.TaperPack.piece_le (h : 0 < H₁) (i : q.Fin) τ :
    J.taperPiece i τ ≤ H₁.coneUp.probeTap := by
  let ⟨h₁, h₂, h₃⟩ := a₁.tops h i
  exact Trans.trans (J.ceil τ h₁ h₂ h₃) (Cone.Sector.Probe.tap_mono (by simp_all))
open BigOperators
variable (L₂ : v₂.ScaledModel κ) (j : K₁ × q.Fin) (τ b)
open Matrix
def _root_.Spectral.Input.taperPacket (s : Spectral.Input K₂) :
    K₁ → Gal(K₂/ℚ) → K₁ × s.m.calibrationLetter := fun x τ => (x, .inl (.inl (s.slot τ)))
def _root_.Spectral.Input.Taper.signal (z : S.P.Assign) :=
  let := s₁.taperPacket j.1 τ
  S.P.stage.M *ᵥ (S.P.leaf this).sig (z this b) <| j.2
def _root_.Spectral.Input.State.tintWin :=
  Cone.Env.Win.marker.infer1 (fun z => _ • Spectral.Input.Taper.signal ..)
    ((S.P.typed_proj (s₁.taperPacket j.1 τ) b).post fun x => τ⁻¹ • (S.P.stage.M *ᵥ _) j.2)
def _root_.Spectral.Input.State.taperTint H :=
  Finset.univ.sup fun j =>
    Finset.univ.sup fun τ =>
      Finset.univ.sup fun b =>
        S.tintWin j τ b |>.read L₂ (S.P.angle.leaf S.band) (Real.ramp H j.2) 0
variable {L₂ : v₂.ScaledModel κ} {H₂ N₁} [NeZero N₁]
  (J₂ : L₂.TaperPack S.P.angle S.band H₂ N₁) {W : L₂.series.World} {z} (h : 0 < H₂)
  (hδ : (v₂.resPrime.val : 𝓞 K₂) ∣ S.P.stage.δ) (ht : W.Sees (S.taperTint L₂ H₂) z) {U t}
include h hδ ht
def _root_.Spectral.Input.endpoint (s₁ : Spectral.Input K₂) : Fin 2 → s₁.m.calibrationLetter :=
  fun y => .inl <| .inr y
theorem _root_.Spectral.Input.State.harvest j {y} (hv : s₁.taperAux v₂ y) {d}
    (floor :
      W.HasTapMod S.P.angle.cut d 0 fun n w =>
        S.resp (s₁.actPure U t) j (z n w) (s₁.endpoint y))
    (reserve :
      ∀ i ≠ s₁.endpoint y,
        W.HasTapMod S.P.angle.cut H₂ N₁ fun n w =>
          S.resp (s₁.actPure U t) j (z n w) i) :
    W.HasResidue ((J₂.crop j.2 d).focus S.P.angle.all 0) fun n w =>
      S.resp (s₁.actPure U t) j (z n w) (s₁.endpoint y) := by
  simp [S.resp_pure] at floor ⊢
  rw [Ultrafilter.Series.World.HasResidue, FinPlace.ScaledModel.TaperPack.crop,
    Cone.Sector.Probe.focus_sup _ _ _ S.P.angle.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (Cone.Sector.Probe.focus · ..) fun P Q =>
      P.focus_sup Q 0 S.P.angle.mid_le,
    Ultrafilter.Series.World.has_sup, Ultrafilter.Series.World.has_sup']
  refine ⟨fun τ _ => ?_, floor.hasResidue_exact le_rfl⟩
  let localVal := s₁.slot τ
  let ⟨ha, hb, hc⟩ := S.P.angle.tops h j.2
  unfold FinPlace.ScaledModel.TaperPack.taperPiece
  dsimp
  rw [←
    J₂.unit τ (s₁.L localVal y)
      (by
        rw [s₁.slot_eq]
        simpa using hv.unit)
      ha hb hc,
    ← Cone.Sector.Probe.pull_focus _ _ _ S.P.angle.mid_le, Ultrafilter.Series.World.has_pull]
  use Ultrafilter.Series.World.has_tap.mpr <| .intro floor.typed.map.infer1 floor.floor.map.infer1
  let x i n w := S.X j (z n w) i
  have :
    W.HasTapMod S.P.angle.cut H₂ N₁ fun n w =>
      S.X j (z n w) (.inl localVal) - s₁.L localVal y * S.X j (z n w) (.inr y)
  have := reserve (.inl (.inl localVal)) <| by simp [Spectral.Input.endpoint]
  simp [S.resp_pure, Spectral.Input.cipherVal] at this
  refine
    (this.add
          (by
            apply Ultrafilter.Series.World.hasTapMod_pointwise_sum
            intro l hl
            have := reserve (.inl (.inr l)) <| by grind [Spectral.Input.endpoint]
            simp [S.resp_pure] at this
            apply this.mul_left :
            W.HasTapMod S.P.angle.cut H₂ N₁ fun n w =>
              ∑ l ∈ Finset.univ.erase y, s₁.L localVal l * S.X ..)).congr
      (.of_forall fun n => funext fun w => ?_)
  simp
  have hx :
    W.HasResidue ((FinPlace.ScaledModel.TaperPack.taperPiece J₂ j.2 τ).focus ..) <|
      x.infer1 - s₁.L .. • x.infer1 :=
    this.hasResidue dvd_rfl (J₂.piece_le h _ _)
  have : W.HasResidue _ (x _) :=
    (by
      have : FinPlace.ScaledModel.TaperPack.taperPiece .. |>.ScalarStable :=
        (J₂.stable τ · ha hb hc)
      exact
        Ultrafilter.Series.World.hasResidue_pointwise_sum fun x _ =>
          (by have leaf i b := by
                simp only [Spectral.Input.State.taperTint,
                  Ultrafilter.Series.World.sees_finset_sup, Cone.Env.Win.sees_read, Band.lid_zero,
                  Finset.mem_univ, forall_true_left] at ht
                exact ht.2 (x, i) |>.2 τ |>.2 b |>.2
              unfold Nat.Packet.out Nat.Stage.gate
              refine
                Ultrafilter.Series.World.hasResidue_pointwise_sum fun i _ =>
                  Ultrafilter.Series.World.hasResidue_pointwise_sum fun l _ => ?_
              have nn (i : q.Fin) : 0 ≤ H₂.ramp i
              rw [Real.ramp, sub_nonneg]
              have := i.pos
              field_simp
              simp
              have send c :=
                J₂.supply τ c (leaf i Bool.false) (leaf l Bool.true) ha hb hc (nn i) (nn l)
              split_ifs with he he'
              simpa using!
                send 1
                  (.inl
                    (by
                      have : H₂.ramp i + H₂.ramp l = H₂ + H₂.ramp j.2
                      simp [Real.ramp, he.symm]
                      ring
                      refine this ▸ ⟨le_rfl, ?_⟩
                      apply mul_le_mul_of_nonneg_left.infer1 <| by linarith [S.P.angle.small]
                      apply le_min <;> linarith [h.ramp_le l, h.ramp_le i]))
              refine send S.P.stage.δ (.inr <| .intro hδ ?_)
              have : 0 < (q : ℝ) := Nat.cast_pos.mpr i.pos
              rw [Angle.top₂,
                (by
                  have : i.val + l.val = (j.2.val : ℝ) + q := mod_cast he'
                  grind [Real.ramp] : H₂.ramp i + H₂.ramp l = H₂.ramp j.2)]
              exact Ultrafilter.Series.World.hasResidue_zero :
              W.HasResidue _ fun n w =>
                S.P.out (Spectral.Input.taperPacket s₁ x τ) j.2 <| z n w) |>.smul
            (this.focus S.P.angle.mid_le) _ :
      W.HasResidue _ fun n w => S.X j (z n w) (.inl localVal))
  simpa using! this.sub hx
def _root_.Spectral.Input.State.taperGain H t :=
  2 * Module.finrank ℚ K₂ * Real.cyclicFreq.len * (S.top - 𝔼 x, S.d x - t) -
    S.P.angle.waste Real.cyclicFreq (Module.finrank ℚ K₂) H S.top q
end
section
open Real Classical
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.WindowPrice.psi_mono_Ioo : MonotoneOn Real.windowPricePsi <| Set.Ioo 0 1 := by
  have h x (hx : x ∈ Set.Ioo 0 1) : HasDerivAt Real.windowPricePsi (-x.log / (1 - x) ^ 2 / 2) <| x
  rcases sub_pos.mpr hx.2, hasDerivAt_id' x with ⟨h1, X⟩
  have := X.const_sub 1
  convert!
    (((this.log h1.ne').const_sub _).sub ((X.mul (X.log hx.1.ne')).div this h1.ne')).div_const
      2 using
    1
  grind [Pi.mul_apply]
  apply monotoneOn_of_hasDerivWithinAt_nonneg convex_Ioo.infer2
  exact fun x hx => h x hx |>.continuousAt.continuousWithinAt
  exact fun x hx => (h x hx.interior_subset).hasDerivWithinAt
  intro x hx
  let ⟨a, b⟩ := hx.interior_subset
  have := neg_nonneg.mpr (a.le.log_nonpos b.le)
  positivity
variable (a : _root_.Angle) (D)
theorem _root_.Angle.leaf_width_sub :
    (a.leaf D).width - 2 * D.width ∈ Set.Icc 0 (6 * a.η / D.lo) := by
  have := D.pos
  have := D.hi_pos
  have := a.pos
  have : 0 < 1 - a.η := by linarith [a.small]
  rw [show _ - _ = 2 / (1 - a.η) * a.η / D.lo + 2 / (1 + a.η) * a.η / D.hi
      by
      rw [Band.width, Band.width, Angle.leaf_lo, Angle.leaf_hi]
      grind]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      all_goals
        first
        | exact D.lt.le
        | field_simp; linarith [a.small]
    _ = _ := by ring
theorem _root_.Spectral.Input.State.Regular.fee_marker [Fintype ι] {S : s₁.State q ι} {g ε}
    (hr : S.Regular g ε) i z :
    z.band.len = Real.cyclicFreq.len →
      S.κ * (S.P.marker i z S.top).fee ≤
        S.P.angle.ω * q *
          (2 * (S.κ * (S.P.angle.leaf z.band).width) *
            ((S.P.leaf i).width +
              (ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta + ε))) :=
                  fun hlen => by
                let D := S.P.angle.leaf z.band
                rw [Band.spectralTheta]
                have hk := S.κ_pos
                have := S.P.angle.omega_pos
                have := D.width_pos
                apply (mul_le_mul_of_nonneg_left (S.P.fee_marker_le.infer3
                    (hr.shaped i)) hk.le).trans
                linear_combination
                  S.κ * 2 * S.P.angle.ω * q * D.width *
                    (by
                      have m (I : Band) : I.lo / I.hi ∈ Set.Ioo.infer1 1 :=
                        ⟨I.pos.div_pos I.hi_pos, I.hi_pos.div_lt_one.mpr I.lt⟩
                      apply WindowPrice.psi_mono_Ioo (m (S.P.angle.leaf z.band))
                          <| m Real.cyclicFreq
                      simpa using
                        one_div_le_one_div_of_le exp_pos.infer1
                          (exp_le_exp.mpr (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))) :
                      Real.windowPricePsi.infer1 ≤ Real.windowPricePsi.infer1)
variable (s₁)
theorem _root_.Spectral.Input.eventually_old_fee :
    ∀ᶠ g in Filter.atTop,
      ∀ {q A} [Fintype A] [Nonempty A] (S : s₁.State q A) {ε},
        S.Regular g ε → ε ≤ 1 → S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [OAI.NumberTheory.Beal.Rate.big_n (Fintype.card s₁.m.calibrationLetter),
    OAI.NumberTheory.Beal.Rate.big_r <|
      ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta] with
    g hcard hdisc q A _ _ S ε hr hε
  apply
    le_trans (b :=
      S.h *
        (Fintype.card s₁.m.calibrationLetter *
          (2 * (3 / exp (g.r 49000)) * Max.max 0 (g.r 510000 + (g.r 1 + ε)))))
  · simp only [hr.denom_pos.div_le_iff₀', Spectral.Input.State.h, Finset.expect_mul,
      S.sum_eq_denom.infer1.symm,
      S.oldMarks_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc
      _ ≤
          ∑ _,
            ∑ _,
              S.P.angle.ω * q *
                (2 * (3 / exp (g.r 49000)) * Max.max 0 (g.r 510000 + (g.r 1 + ε))) := by
        refine
          Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum fun i _ =>
              hr.fee_marker _ z (hr.len x z Multiset.coe_mem) |>.trans ?_
        have := S.P.angle.omega_pos
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hk := S.κ_pos
        have := S.P.angle.leaf z.1.band |>.width_pos
        apply mul_le_mul_of_nonneg _ _ (by positivity) le_max_left.infer2
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply
          mul_le_mul_of_nonneg_left
              (let := S.P.angle.leaf z.fst.band
                calc
                  _ ≤ 1 / this.lo := sub_le_self.infer1 <| one_div_nonneg.mpr this.hi_pos.le
                  _ ≤ _ := by
                    rw [this.pos.div_le_div_iff₀ z.fst.band.pos, Angle.leaf_lo]
                    nlinarith [S.P.angle.small, z.fst.band.pos] :
                (S.P.angle.leaf z.fst.band).width ≤ 3 / z.fst.band.lo)
              hk.le |>.trans
        rw [mul_div_assoc.infer3.symm, mul_comm S.κ, div_div_eq_mul_div.infer3.symm]
        apply div_le_div_of_nonneg_left _ exp_pos.infer1 (hr.freq x z Multiset.coe_mem).1
        norm_num
        exact le_max_of_le_right <| add_le_add hr.width_le.infer1 <| add_le_add_left hdisc ε
      _ = _ := by
        simp
        ring
  have ha := g.r_le_exp (show g.r 2 ≤ g.r 49000 from g.rle rfl)
  have hb := (le_refl (g.r 510000)).ra ((le_refl (g.r 1)).ra (Trans.trans hε (g.rc' 1 rfl)))
  have := S.h_nonneg
  exact (hr.h_le.rm (by positivity) (hcard.rnm
    (((ha.ri.rcm 3 rfl).rcm 2 rfl).rm (by positivity) (max_le g.r_pos.infer1.le hb)))).rf' rfl
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Matrix
variable {W : L₁.World} [Field K₁] {c d B} [Fintype B] {x : W.Val <| B → 𝓞 K₁}
lemma _root_.Ultrafilter.Series.World.HasTapMod.natCast_mul {x : W.Val fun _ => 𝓞 K₁}
    (h : W.HasTapMod c d q <| x) n :
    W.HasTapMod c d (q * n) fun i w => (n : 𝓞 K₁) * x i w :=
  .mk h.typed.map.infer1 h.floor.map.infer1 fun φ hφ =>
    h.send (fun i => (φ i).comp AddMonoidHom.mulLeft.infer1) <|
      fun i z => (by rw [nsmul_eq_mul.infer2.symm, SemigroupAction.mul_smul.infer3.symm, mul_comm,
          hφ] : φ i (n * _) = 0)
lemma _root_.Matrix.hasTapMod_mulVec M (h : ∀ j, W.HasTapMod c d q <| fun i w => x i w j)
    (k : A₁) : W.HasTapMod c d q fun i w => M *ᵥ x i w <| k :=
  Ultrafilter.Series.World.hasTapMod_pointwise_sum fun j _ => h j |>.mul_left _
lemma _root_.IsUnit.hasTapMod_of_mulVec [DecidableEq B] {M : Matrix B ..} : IsUnit M →
    (∀ j, W.HasTapMod c d q <| fun i w => M *ᵥ x i w <| j) →
      ∀ j, W.HasTapMod c d q <| fun i w => x i w j := by
  rintro ⟨M, rfl⟩
  exact fun h => by simpa using Matrix.hasTapMod_mulVec (A₁ := B) M⁻¹ h
end
variable [Fintype A₁] (S : s₁.State q A₁)
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Spectral.Input.State.signals (t : ℝ) : S.P.env.Signals K₂ <| A₁ × q.Fin :=
  .mk S.P.angle.cut (fun j x i => S.X j x <| .inr i) (fun _ => S.P.typed.infer1) fun j =>
    S.d j.1 + t
variable (U₁) (x y : S.P.Assign)
def _root_.Spectral.Input.State.lockTest :=
  ∑ j, ∑ i, S.ask (fun x => s₁.cipherVal (S.X j x) i) (S.d j.1 + U₁) +
    ∑ j, ∑ i, S.ask (S.Z j · i) (S.d j.1)
def _root_.Spectral.Input.State.neutralTest :=
  S.marks + S.lockTest U₁
def _root_.Spectral.Input.State.flagTest t v :=
  S.neutralTest U₁ + (S.signals t).flagTaps (s₁.flag v)
def _root_.Spectral.Input.State.archive :=
  S.oldMarks + S.taps .idle
def _root_.Spectral.Input.State.archivePlus m H :=
  S.archive + S.reserve .idle m H
theorem _root_.Spectral.Input.State.neutralTest_pure : S.neutralTest U₁ |>.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr
    ⟨S.marks_pure, by simp [Spectral.Input.State.lockTest, Spectral.Input.State.ask]⟩
theorem _root_.Spectral.Input.State.fee_neutralTest : (S.neutralTest U₁).fee = S.marks.fee := by
  simp [Spectral.Input.State.neutralTest, Spectral.Input.State.lockTest, Spectral.Input.State.ask]
theorem _root_.Spectral.Input.State.archive_pure : S.archive.Pure :=
  Cone.Env.Test.all_add.infer3 |>.mpr ⟨S.oldMarks_pure, S.taps_taps.infer1.pure⟩
def _root_.Spectral.Input.State.splice : S.P.Assign
  | (a, .inl i) => x.infer1
  | (a, .inr i) => y.infer1
omit [Fintype A₁] in
@[simp]
theorem _root_.Spectral.Input.State.splice_splice :
    S.splice (S.splice x y) (S.splice y x) = x := funext fun ⟨a, i⟩ => by cases i <;> rfl
def _root_.Spectral.Input.State.swapZ : Equiv.Perm <| S.P.Assign × S.P.Assign
    where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp
theorem _root_.Spectral.Input.State.swapZ_isIso :
    S.P.env.prod S.P.env |>.IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Cone.Env.isIso_iff]
  constructor <;> intro _ _ _ h <;> have := h.1 <;> have := h.2 <;> constructor <;>
      rintro ⟨a, i | i⟩ <;>
    tauto
variable (s₁)
structure _root_.Spectral.Input.Covers (small : Finset _) where
  flag v : v ∉ small → (s₁.flag v).Null
  delta v : v ∉ small → s₁.δ v = 0
  disc v : v ∉ small → v.abv (NumberField.discr K₂) = 1
structure _root_.Spectral.Input.Scene s₁ where
  small : Finset <| FinPlace K₂
  covers : Spectral.Input.Covers s₁ small
  t : ℝ
  U : ℝ
  width_lt : Real.cyclicFreq.width < t
  t_lt : t < U
  flag_lt v : (s₁.flag v).w / 2 < t
  flag_add_lt v : t + (s₁.flag v).w / 2 < U
  low : ℝ
  low_pos : 0 < low
  loss : FinPlace K₂ → ℝ
  M : ℕ
  M_pos : 0 < M
variable (z : s₁.Scene) (S₁ : s₁.State q A₁) {s₁}
def _root_.Spectral.Input.Scene.gain v :=
  Module.finrank ℚ K₂ *
        (2 * Real.cyclicFreq.len * z.t + (s₁.flag v).psi Real.cyclicFreq +
          2 * Real.cyclicFreq.width * s₁.δ v) -
      2 * Real.cyclicFreq.width * Real.log (v.abv (NumberField.discr K₂)) -
    4 * z.loss v
structure _root_.Spectral.Input.Scene.Ready m H where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal x : 0 ≤ S₁.d x
  top x : 4 * (S₁.d x + z.U) ≤ S₁.top
  ceil x : S₁.d x + z.U ≤ H
  len x a : a ∈ S₁.old x → a.band.len = Real.cyclicFreq.len
  low_le : z.low ≤ S₁.top
  far_le : 2 / Real.cyclicFreq.lo ≤ S₁.top
def _root_.Spectral.Input.State.capAt l :=
  2 * (Real.cyclicFreq.len + 3 * S₁.P.angle.η) * l *
    (Fintype.card s₁.m.calibrationLetter * S₁.h + Module.finrank ℚ K₂)
def _root_.Spectral.Input.State.shallow l :=
  S₁.marks.scale (l / S₁.top)
structure _root_.Spectral.Input.Scene.Record m H C
    (W : FinPlace K₂ → WindowPrice.TestPrice K₂) where
  neutral F :
    Disjoint z.small F →
      ∑ v ∈ z.small,
            v.place.weight *
              (S₁.cost C (S₁.pureTest z.U z.t) - (S₁.cost (W v)) (S₁.flagTest z.U z.t v)) +
          ∑ v ∈ F,
            v.place.weight *
              (S₁.cost C (S₁.pureTest z.U z.t) - (S₁.cost (W v)) (S₁.pureTest z.U z.t)) ≤
        S₁.cost C (S₁.pureTest z.U (z.t - Real.cyclicFreq.width)) -
            S₁.cost C (S₁.pureTest z.U z.t) +
          S₁.κ * S₁.marks.fee / S₁.denom
  archive v : S₁.cost (W v) S₁.archive ≤ S₁.cost C S₁.archive
  archivePlus v :
    v.place.weight * (S₁.cost C (S₁.archivePlus m H) - S₁.cost (W v) (S₁.archivePlus m H)) ≤
      S₁.κ * S₁.oldMarks.fee / S₁.denom
  recession v T :
    T.Taps →
      ∀ l,
        0 ≤ l →
          l ≤ S₁.top →
            S₁.cost (W v) (S₁.marks + T) ≤
              S₁.cost (W v) (S₁.shallow l) + (1 - l / S₁.top) * S₁.cost C (S₁.marks + T) +
                l / S₁.top * S₁.cost C T
  near v : v ∈ z.small → S₁.cost (W v) (S₁.shallow z.low) ≤ S₁.capAt z.low - 4 * z.loss v
  far v :
    v ∉ z.small →
      S₁.cost (W v) (S₁.shallow (Real.cyclicFreq.echoDepth v.resPrime)) ≤
        S₁.capAt (Real.cyclicFreq.echoDepth v.resPrime) - S₁.rebate v.resPrime
  exchange v :
    v ∈ z.small →
      S₁.cost (W v) (S₁.flagTest z.U z.t v) + S₁.cost (W v) (S₁.archivePlus m H) -
            S₁.resCost .idle m H +
          z.gain v ≤
        S₁.cost (W v) (S₁.mixTest z.U z.t v) + S₁.cost (W v) S₁.archive
variable (s₁)
def _root_.Spectral.Input.spectralBoundSource :=
  ∃ z,
    ∀ {q A} [Fintype A] [Nonempty A] (S : s₁.State q A) m H,
      z.Ready S m H → ∃ W, Spectral.Input.Scene.Record z S m H U₁ W
variable {s₁}
def _root_.Spectral.Input.Scene.t_pos :=
  Real.cyclicFreq.width_pos.trans z.width_lt
variable (v₂ s₁)
def _root_.Spectral.Input.summand :=
  (s₁.flag v₂).psi Real.cyclicFreq + 2 * Real.cyclicFreq.width * s₁.δ v₂ -
    (s₁.flag v₂).w * s₁.S v₂
def _root_.Spectral.Input.spectralBoundCharge :=
  Module.finrank ℚ K₂ * s₁.summand v₂ -
    2 * Real.cyclicFreq.width * Real.log (v₂.abv (NumberField.discr K₂))
def _root_.Spectral.Input.targetL :=
  Module.finrank ℚ K₂ * s₁.summand.wsum +
    2 * Real.cyclicFreq.width * (Module.finrank ℚ K₂ * ABC.logRootDiscriminant K₂)
def _root_.Spectral.Input.targetR :=
  Module.finrank ℚ K₂ *
      (Real.cyclicFreq.width *
        (s₁.j + 2 * Real.cyclicFreq.len + 4 * Real.cyclicFreq.spectralTheta)) +
    2 * Real.cyclicFreq.width * (Module.finrank ℚ K₂ * ABC.logRootDiscriminant K₂)
def _root_.Spectral.Input.LeafReady l loss :=
  ∀ {κ} (L : FinPlace.ScaledModel v₂ κ) hk I, Nonempty <| L.LeafPack hk s₁ I l loss
def _root_.Spectral.Input.HasOverlap t U loss M :=
  ∀ {κ} (L : FinPlace.ScaledModel v₂ κ) hk m [NeZero m] (_ : M ∣ m) c d (_ : 0 ≤ d),
    Nonempty <| L.FlagOverlap hk s₁ c d t U loss m
variable (g : OAI.NumberTheory.Beal.Rate) {s₁}
structure _root_.Spectral.Input.Scene.Prepared where
  leaf v : v ∈ z.small → s₁.LeafReady v z.low (z.loss v)
  flagOverlap v : v ∈ z.small → s₁.HasOverlap v z.t z.U (z.loss v) z.M
def _root_.Spectral.Input.Scene.change :=
  Module.finrank ℚ K₂ * (2 * Real.cyclicFreq.len * z.t + (s₁.flag v₂).w * s₁.S v₂)
def _root_.Spectral.Input.State.backlog :=
  4 * Real.cyclicFreq.width * Real.cyclicFreq.len * S₁.h
def _root_.Spectral.Input.State.margin :=
  6 * S₁.P.angle.η * (Fintype.card s₁.m.calibrationLetter * S₁.h + Module.finrank ℚ K₂) +
    g.r 40000 / S₁.top
def _root_.Spectral.Input.Scene.penalty :=
  2 + 4 * Module.finrank ℚ K₂ * Real.cyclicFreq.width + 1 +
    ∑ v ∈ z.small, (3 * v.place.weight + 1)
structure _root_.Spectral.Input.Scene.Balanced g ε where
  oldFee : S₁.κ * S₁.oldMarks.fee / S₁.denom ≤ ε
  «fee» :
    S₁.κ * S₁.marks.fee / S₁.denom ≤
      4 * Module.finrank ℚ K₂ * Real.cyclicFreq.width *
          (S₁.width + (ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta + ε)) +
        ε
  low v : v ∈ z.small → S₁.margin g * z.low - z.low / S₁.top * (z.change v + ε) ≤ ε
  solvency :
    ∃ P,
      Disjoint z.small (P.overPrimes K₂) ∧
        S₁.backlog - ε ≤
          ∑ p ∈ P, (S₁.rebate p - S₁.margin g * Real.cyclicFreq.echoDepth p)
structure _root_.Spectral.Input.Scene.Settled ε m C W where
  ready : z.Ready S₁ m (g.r 500000)
  record : z.Record S₁ m (g.r 500000) C W
  good : S₁.Good C z.U z.t z.small g ε m
  balanced : z.Balanced S₁ g ε
variable {z S₁}
theorem _root_.Spectral.Input.Scene.Settled.bound {g ε m C W}
    (h : z.Settled S₁ g ε m C W) : s₁.targetL ≤ s₁.targetR + z.penalty * ε := by
  let localVal' := S₁.cost C <| S₁.pureTest z.U z.t
  have rec v T ht {change} (moved : S₁.cost C (S₁.marks + T) ≤ localVal' + change)
    (bare : S₁.cost C T ≤ localVal' - S₁.budget + g.r 40000) {l saving} :
    0 ≤ l →
      l ≤ S₁.top →
        S₁.cost (W v) (S₁.shallow l) ≤ S₁.capAt l - saving →
          saving - change - (S₁.margin g * l - l / S₁.top * change) ≤
            localVal' - S₁.cost (W v) (S₁.marks + T)
  intro hn hl shallow_bound
  rw [(by
      unfold Spectral.Input.State.margin Spectral.Input.State.capAt Spectral.Input.State.budget
      grind :
      Spectral.Input.State.margin.infer2 * l =
        Spectral.Input.State.capAt S₁ l + l / S₁.top * (g.r 40000 - S₁.budget))]
  have := h.record.recession v T ht l hn hl
  have ht := z.low_pos.trans_le h.ready.low_le
  have := hn.div_nonneg ht.le
  have := ht.div_le_one.mpr hl
  nlinarith
  have auxLemma' v (hv : v ∉ z.small) :
    S₁.rebate v.resPrime - S₁.margin g * Real.cyclicFreq.echoDepth v.resPrime ≤
      localVal' - S₁.cost ..
  simpa using!
    rec v _ (S₁.taps_taps _) (change := 0) (by simp <;> rfl) h.good.pureBare
      (Real.cyclicFreq.echoDepth_pos ..).le
      (Trans.trans
        (mul_le_of_le_one_right (zero_lt_two.div_pos Real.cyclicFreq.pos) <|
          (div_le_one (NumberTheory.prime_pos v.resPrime)).mpr
            ((Real.log_le_sub_one_of_pos (NumberTheory.prime_pos v.resPrime)).trans (by simp)))
        h.ready.far_le)
      (h.record.far v hv)
  have auxLemma v :
    v ∈ z.small →
      v.place.weight * s₁.spectralBoundCharge v - (3 * v.place.weight + 1) * ε ≤
        v.place.weight * (localVal' - S₁.cost (W v) (S₁.flagTest z.U z.t v))
  intro hv
  have := v.place.weight_pos
  rw [show s₁.spectralBoundCharge v = z.gain v + 4 * z.loss v - z.change v
      by
      unfold Spectral.Input.spectralBoundCharge Spectral.Input.summand Spectral.Input.Scene.gain
        Spectral.Input.Scene.change
      ring]
  linear_combination (norm :=
    grind [Spectral.Input.State.archivePlus, Spectral.Input.State.archive])
    (h.record.archivePlus v).trans h.balanced.oldFee +
      v.place.weight *
        (h.good.sharp + h.record.archive v + h.record.exchange v hv +
          (by
            apply
              le_trans.infer1 <|
                rec v _ S₁.taps_taps.infer1
                    (by
                      rw [add_assoc.infer3.symm]
                      exact h.good.mixed v hv : S₁.cost.infer2 ≤ S₁.cost.infer2 + (z.change v + ε))
                    (h.good.mixedBare v hv) z.low_pos.le h.ready.low_le <|
                  h.record.near v hv
            linear_combination h.balanced.low v hv :
            4 * z.loss v - z.change v - 2 * ε ≤
              localVal' - S₁.cost (W v) (S₁.mixTest z.U z.t v)))
  let ⟨P, hd, hb⟩ := h.balanced.solvency
  have := Finset.sum_le_sum auxLemma
  rw [Finset.sum_sub_distrib,
    (by
      have hs v hv : s₁.summand v = 0
      have := z.covers.flag v hv
      simp [Spectral.Input.summand, this.psi_eq_zero, this.1, z.covers.delta v hv]
      exact ((by
                have :
                  Real.Total (fun v : FinPlace K₂ => Real.log (v.abv (NumberField.discr K₂)))
                    (-(Module.finrank ℚ K₂ * ABC.logRootDiscriminant K₂))
                rw [ABC.logRootDiscriminant,
                  mul_div_cancel₀.infer1 <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']
                simpa using Weighted.total_log (NumberField.discr K₂ : K₂)
                simpa using!
                  ((Weighted.total_wsum'
                            (z.small.finite_toSet.eventually_cofinite_notMem.mono (by omega))).mul
                        _).sub
                    this.mul.infer1 :
                Real.Total.infer2).eq_sum z.small fun v hv => by
            simp [Spectral.Input.spectralBoundCharge, hs v hv, z.covers.disc v hv]).symm :
      ∑ v ∈ z.small, v.place.weight * Spectral.Input.spectralBoundCharge.infer2 =
        Spectral.Input.targetL s₁),
    Finset.sum_mul.infer3.symm] at this
  unfold Spectral.Input.Scene.penalty
  have h₁ :=
    Trans.trans
      (this.add_le_add
        (by
          apply hb.trans
          rw [← Weighted.sum_overPrimes K₂]
          refine
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (auxLemma' v ?_) v.place.weight_pos.le
          exact (Finset.disjoint_left.mp hd · hv)))
      (h.record.neutral _ hd)
  have := h.good.pure
  unfold Spectral.Input.State.b at this
  unfold Spectral.Input.targetR Spectral.Input.State.backlog at *
  linear_combination h₁ + this + h.balanced.fee
def _root_.SpectralBound.rangeOf :=
  Real.echoPrimes (g.r 48000) <| g.r 71000
-- Adapted from lean/History.lean and Window.lean of FLT Short, edition Tuned
-- (https://github.com/nasqret/flt-short, commit f3d743841d8f, archive fermat-spectral-cut).
-- FLT Short project, coordinated by Bartosz Naskręcki. Apache 2.0. Modified for FLT.
namespace DyadicPay
open Real Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Spectral.Input K}
  {m : ℕ} {A : Type} [Fintype A] (S : s.State m A)
def retune (j : ℕ) : s.State m A :=
  {S with κ := S.κ / 2^j, κ_pos := div_pos S.κ_pos (by positivity)}
abbrev History := Σ x : A, (S.old x).ToType
def old (i : History S) : Band := i.2.1.band
def weight (_ : History S) : ℝ := (Fintype.card A : ℝ)⁻¹
theorem count : (∑ i, weight S i) = S.h := by
  rw [Fintype.sum_sigma, Spectral.Input.State.h, expect_eq_sum_div_card, div_eq_mul_inv, sum_mul]
  simp [weight,Multiset.card_coe]
theorem normalization (P : Finset Nat.Primes) (j : ℕ) :
    credit univ (old S) (weight S) P (S.κ / 2^j) = ∑ p ∈ P, (retune S j).rebate p := by
  simp only [credit, Spectral.Input.State.rebate, retune, expect_eq_sum_div_card, card_univ,
    Fintype.sum_sigma, old, weight, Finset.mul_sum, Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun p _ => by ring
variable {S} {g : OAI.NumberTheory.Beal.Rate} {ε : ℝ}
theorem pay_history (hr : S.Regular g ε)
    {n L : ℕ} {P : Finset Nat.Primes} (hn : 0 < n)
    (large : ∀ i, n ≤ 2 * (old S i).lo / S.κ)
    (cover : ∀ i, ∀ p : Nat.Primes, 2 * (old S i).lo ≤ p.val * S.κ →
      p.val * S.κ ≤ 2^n * (old S i).lo → p ∈ P)
    (hL : 0 < L) (upper : ∀ p ∈ P, p.val ≤ L)
    (hm : 0 ≤ S.margin g)
    (budget : 4 * error * S.h + n * (S.margin g * (4 * (log L + PrimeSum.C))) ≤ n * ε) :
    ∃ j < n, (retune S j).backlog - ε ≤ ∑ p ∈ P,
      ((retune S j).rebate p - (retune S j).margin g * Real.cyclicFreq.echoDepth p) := by
  rw [← count] at budget
  obtain ⟨j,hj,h⟩ := one_frequency univ (old S) (weight S) S.κ_pos hn
    (fun i _ => (div_eq_iff (old S i).pos.ne').mp
      ((Real.log_injOn_pos (div_pos (old S i).hi_pos (old S i).pos)
        (div_pos Real.cyclicFreq.hi_pos Real.cyclicFreq.pos) (hr.len i.1 _ Multiset.coe_mem)).trans
          (show (1:ℝ) / (2:ℝ)⁻¹ = 2 by norm_num)))
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun i _ => large i) (fun i _ => cover i) hL upper hm budget
  refine ⟨j,hj,?_⟩
  rw [count, normalization] at h
  have hb : (retune S j).backlog = 4 * log 2 * S.h := by
    unfold Spectral.Input.State.backlog
    rw [show (retune S j).h = S.h by rfl]
    norm_num [Real.cyclicFreq, Band.width, Band.len, _root_.q]
  rw [hb, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact h
end DyadicPay
namespace DyadicPay
open Real Filter OAI.NumberTheory.Beal
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {s : Spectral.Input K}
  {m : ℕ} {A : Type} [Fintype A] (S : s.State m A)
def Paid (g : Rate) (ε : ℝ) : Prop :=
  S.backlog - ε ≤ ∑ p ∈ SpectralBound.rangeOf g,
    (S.rebate p - S.margin g * Real.cyclicFreq.echoDepth p)
variable {S} {g : Rate} {ε : ℝ}
theorem margin_mem [Nonempty A] (hr : S.Regular g ε)
    (hcard : Fintype.card s.m.calibrationLetter ≤ g.n 1) (hrank : Module.finrank ℚ K ≤ g.n 1) :
    S.margin g ∈ Set.Icc 0 (g.r (-150000)) := by
  unfold Spectral.Input.State.margin
  rw [hr.top, hr.eta, div_eq_mul_inv]
  have := S.h_nonneg
  have hη := g.r_pos (-1000000000)
  have ht := g.r_pos 200000
  have h40 := g.r_pos 40000
  refine ⟨by positivity, ?_⟩
  exact
      (((g.rc 6 (by norm_num)).rm (by positivity) le_rfl).rm (by positivity)
        ((hcard.rn.rm (by positivity) hr.h_le).ra hrank.rn) |>.ra
          (le_rfl.rm h40.le le_rfl.ri)).rf (of_decide_eq_true rfl)
theorem eventually_pay (s : Spectral.Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {m : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : s.State m A) {ε : ℝ},
      g.r (-1) ≤ ε → S.Regular g ε → ∃ j < g.n 16000, Paid (retune S j) g ε := by
  filter_upwards [Rate.big_n (Fintype.card s.m.calibrationLetter),
    Rate.big_n (Module.finrank ℚ K), Rate.big_r error, Rate.big_r PrimeSum.C] with
    g hcard hrank he hc m A _ _ S ε hε hr
  let L := ⌊exp (g.r 71000)⌋₊
  have hL : 0 < L := Nat.floor_pos.mpr (Real.one_le_exp (g.r_pos _).le)
  have hl : log L ≤ g.r 71000 :=
    (log_le_iff_le_exp (by exact_mod_cast hL)).mpr (Nat.floor_le (exp_pos _).le)
  have hm := margin_mem hr hcard hrank
  have hf (i : History S) :
      (old S i).lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) :=
    hr.freq i.1 _ Multiset.coe_mem
  have h0 (i : History S) : 0 < (old S i).lo := (old S i).pos
  have ee : 0 < error :=
    add_pos (add_pos (mul_pos two_pos (log_pos (by norm_num))) four_pos) three_pos
  have h1 := ((g.rc 4 (by norm_num)).rm (by norm_num) he).rm (by positivity) hr.h_le
  have h3 := (le_rfl : g.r 16000 ≤ g.r 16000).rm (g.r_pos _).le
    (hm.2.rm hm.1 ((g.rc 4 (by norm_num)).rm (by norm_num) (hl.ra hc)))
  refine pay_history (P := SpectralBound.rangeOf g) (L := L) hr (g.n_pos 16000)
    (fun i => ?_) (fun i p a b => Echo.mem_primes.mpr ⟨?_, ?_⟩) hL (fun p hp => ?_) hm.1 ?_
  · rw [Rate.cast_n, mul_div_assoc]
    have := (div_le_div_iff_of_pos_right S.κ_pos).mpr (h0 i).le
    linarith [(hf i).1, Real.add_one_le_exp (g.r 49000),
      g.r_strictMono.monotone (show (16000:ℤ) ≤ 49000 by decide), zero_div S.κ]
  · apply (le_log_iff_exp_le (NumberTheory.prime_pos p)).mpr
    exact ((exp_le_exp.mpr (g.r_strictMono.monotone (by decide))).trans (hf i).1).trans
      ((div_le_iff₀ S.κ_pos).mpr (by linarith [h0 i]))
  · have h : (p.val:ℝ) ≤ 2^(g.n 16000) * exp (g.r 70000) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (hf i).2 (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ S.κ_pos]
      exact b
    refine (log_le_log (NumberTheory.prime_pos p) h).trans_lt ?_
    rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp, Rate.cast_n]
    have h2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have := (le_rfl : g.r 16000 ≤ g.r 16000).ra (le_rfl : g.r 70000 ≤ g.r 70000)
    have h4 := mul_le_of_le_one_right (g.r_pos 16000).le h2
    have h5 := g.r_strictMono (show (1 + max 16000 70000 : ℤ) < 71000 by decide)
    push_cast
    linarith
  · exact Nat.le_floor
      ((log_le_iff_le_exp (NumberTheory.prime_pos p)).mp (Echo.mem_primes.mp hp).2.le)
  · rw [Rate.cast_n]
    refine ((h1.ra h3).rf (show _ ≤ (15999:ℤ) by decide)).trans ?_
    rw [show (15999:ℤ) = 16000 + -1 by rfl, g.r_add]
    exact mul_le_mul_of_nonneg_left hε (g.r_pos _).le
end DyadicPay
def _root_.Spectral.Input.Calibrated {K : Type} [Field K] [NumberField K] (s : Spectral.Input K)
    (C : WindowPrice.TestPrice K) :=
  ∀ U t,
      Real.cyclicFreq.width < t →
        t < U →
          (∀ v, (s.flag v).w / 2 < t) →
            (∀ v, t + (s.flag v).w / 2 < U) →
              ∀ small M,
                  0 < M →
                    ∀ᶠ r : OAI.NumberTheory.Beal.Rate in Filter.atTop,
                      ∀ᶠ g in Filter.atTop,
                        ∃ q A,
                            ∃ (_ : Fintype A) (_ : Nonempty A) (S : s.State q A),
                              ∃ m, 0 < m ∧ M ∣ m ∧ DyadicPay.Paid S g (r.r (-500)) ∧
                                S.Good C U t small g (r.r (-500)) m
theorem _root_.Spectral.Input.spectralBoundBound [IsGalois ℚ K₂]
    {C} : s₁.spectralBoundSource C → s₁.Calibrated C → s₁.Bound := by
  rintro ⟨z, hz⟩ hcold
  suffices s₁.targetL ≤ s₁.targetR
    by
    rwa [Spectral.Input.targetL, Spectral.Input.targetR, add_le_add_iff_right,
      mul_le_mul_iff_right₀ <| Nat.cast_pos.mpr Module.finrank_pos] at this
  apply
    ge_of_tendsto <| by
      simpa using
        tendsto_const_nhds.add
          ((OAI.NumberTheory.Beal.Rate.tendsto_zero (k := -500) (of_decide_eq_true rfl)).const_mul
            z.penalty)
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt z.small z.M
      z.M_pos] with
    r hr
  apply Filter.eventually_const (f := Filter.atTop (α := OAI.NumberTheory.Beal.Rate)).mp
  let ε := r.r <| -500
  filter_upwards [hr, OAI.NumberTheory.Beal.Rate.small (r.r_pos _),
    OAI.NumberTheory.Beal.Rate.big_r z.U, OAI.NumberTheory.Beal.Rate.big_r z.low,
    OAI.NumberTheory.Beal.Rate.big_r (2 / Real.cyclicFreq.lo), s₁.eventually_old_fee,
    OAI.NumberTheory.Beal.Rate.big_r <| ABC.logRootDiscriminant K₂,
    OAI.NumberTheory.Beal.Rate.big_r Real.cyclicFreq.spectralTheta,
    OAI.NumberTheory.Beal.Rate.big_n (Fintype.card s₁.m.calibrationLetter),
    OAI.NumberTheory.Beal.Rate.big_n (Module.finrank ℚ K₂),
    OAI.NumberTheory.Beal.Rate.both z.low_pos,
    (z.small.eventually_all.mpr fun v _ => OAI.NumberTheory.Beal.Rate.big_r _ :
      ∀ᶠ g in Filter.atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1),
    z.small.eventually_all.mpr fun v _ =>
      OAI.NumberTheory.Beal.Rate.big_r (Real.log v.resPrime.val),
    OAI.NumberTheory.Beal.Rate.both Real.cyclicFreq.pos] with g
    ⟨q, A, _, _, S, m, hm, hM, hpaid, hgood⟩ hε hU hlow hfar hold hdisc htheta hcard hrank hlow
    hchange hdis hlo
  have hr := hgood.toRegular
  have : z.Ready S m (g.r 500000)
  · refine .mk hr.q_pos hm hM (hr.d_bounds · |>.1) (fun x => ?_) (fun x => ?_) hr.len ?_ ?_
    · rw [hr.top]
      exact (((hr.d_bounds x).2.ra hU).rcm 4 rfl).rf' rfl
    · exact ((hr.d_bounds x).2.ra hU).rf' rfl
    · exact Trans.trans (hlow.2.rf' rfl) hr.top.symm
    · exact Trans.trans (hfar.rf' rfl) hr.top.symm
  let ⟨W, hrecord⟩ := hz S m _ this
  refine Spectral.Input.Scene.Settled.bound <| .mk this hrecord hgood ?_
  change g.r (-1) ≤ ε at hε
  have : ε ≤ 1 := Trans.trans (r.rle rfl) r.r_zero
  have he := this.trans (g.rc' 1 rfl)
  have hp₀ := Real.cyclicFreq.pos
  have hl := z.low_pos
  have hw' := Real.cyclicFreq.width_pos
  have hold := hold S hr this
  have hmarg := DyadicPay.margin_mem hr hcard hrank
  refine
    ⟨hold.trans (Trans.trans (g.rle rfl) hε), ?_, fun v hv =>
      by
      rw [hr.top, sub_eq_add_neg, mul_neg.infer2.symm, neg_add, div_eq_mul_inv]
      have hm := hmarg.1
      exact
        Trans.trans
          (((hmarg.2.rm hmarg.1 hlow.2).ra
              ((hlow.2.rm hl.le le_rfl.ri).rm (mul_nonneg hl.le (inv_nonneg.mpr g.r_pos.infer1.le))
                ((neg_le.mp (abs_le.mp (hchange v hv)).1).ra
                  ((neg_nonpos.mpr r.r_pos.infer1.le).trans (g.r_pos 1).le)))).rf' rfl)
          hε,
      SpectralBound.rangeOf g, ?_, ?_⟩
  · rw [Spectral.Input.State.marks, map_add, mul_add, add_div]
    let := ABC.logRootDiscriminant K₂ / 2 + Real.cyclicFreq.spectralTheta + ε
    refine
      hold.add_le_add (d :=
          Module.finrank ℚ K₂ *
            (2 * (S.P.angle.leaf Real.cyclicFreq).width * (S.width + this)))
          ?_ |>.trans
        ?_
    · rw [hr.denom_pos.div_le_iff₀', Spectral.Input.State.width, ←
        Finset.univ_nonempty.expect_const (s := (Finset.univ :
            Finset A)) this, Finset.expect_add_distrib.infer3.symm, Finset.mul_expect,
            Finset.mul_expect, S.sum_eq_denom.infer1.symm,
        S.newMarks_eq_sum]
      simp [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        rw [mul_left_comm.infer1, IsGalois.card_aut_eq_finrank.infer3.symm,
            Nat.card_eq_fintype_card, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
            Finset.sum_const.infer1.symm]
        refine
          Finset.sum_le_sum fun τ _ =>
            (hr.fee_marker _ _ (Real.cyclicFreq.len_scale _ S.κ_pos)).trans ?_
        rw [hr.width_flat.infer1, Spectral.Input.State.band,
          show
            S.P.angle.leaf Real.cyclicFreq.scale.infer2 =
              (S.P.angle.leaf Real.cyclicFreq).scale _ S.κ_pos
            by ext <;> simp <;> ring,
          Band.width_scale, S.κ_pos.ne'.mul_div_cancel₀.infer1]
    have ha := S.P.angle.leaf_width_sub Real.cyclicFreq
    have hb := ha.2
    rw [hr.eta, div_eq_mul_inv] at hb
    have h₀ := ha.1
    have hd :=
      (div_le_div_of_nonneg_right hdisc zero_le_two).trans (div_le_self (g.r_pos 1).le one_le_two)
    linear_combination
      (Trans.trans
            ((le_rfl.ra
                (((hrank.rnm (g.rc' 2 rfl)).rm (by positivity)
                  (hb.trans ((le_rfl.rcm 6 rfl).rm
                    (mul_nonneg (by norm_num) g.r_pos.infer1.le) hlo.1.ri))).rm (by positivity)
                  (hr.avg_width_le.ra ((hd.ra htheta).ra he)))).rf' rfl)
            hε :
        g.r (-10000000) +
            Module.finrank ℚ K₂ * 2 *
                ((S.P.angle.leaf Real.cyclicFreq).width - 2 * Real.cyclicFreq.width) *
              (S.width + this) ≤
          ε)
  · exact Finset.disjoint_left.mpr fun v hv h => (not_lt.mpr <| (Echo.mem_primes.mp
      (Weighted.mem_overPrimes.mp h)).1.trans (hdis v hv)) <| g.r_strictMono (of_decide_eq_true rfl)
  exact hpaid
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {d r} {X : TyOn ι} [FiniteNE.Each X] {A : Cone.Env.Each X} {R B B' : L₁.Read A}
def _root_.Ultrafilter.Series.Read.Afford (R : L₁.Read A) B d :=
  R.UB B (u.asymptoticConst d)
section
variable (h : R.Afford B d)
include h
def _root_.Ultrafilter.Series.Read.Afford.weaken (hle : d ≤ r) :=
  Ultrafilter.Series.Read.UB.weaken h <| Ultrafilter.Asymptotic.const_le.mpr hle
theorem _root_.Ultrafilter.Series.Read.Afford.trans : B.Afford B' r → R.Afford B' (d + r) :=
  by grind [Ultrafilter.Series.Read.Afford, Ultrafilter.Series.Read.UB.trans]
theorem _root_.Ultrafilter.Series.Read.Afford.attach :
    Ultrafilter.Series.Read.Afford (R ⊔ B) B d := (h.sup_right B).mono le_rfl <| by simp
end
variable {J} [Fintype J] {f q₁} {S₁ : s₁.State q₁ A₁}
theorem _root_.Ultrafilter.Series.Read.Afford.sum {c : FnR J}
    (h : ∀ j, Ultrafilter.Series.Read.Afford (f j) B <| c j) :
    Ultrafilter.Series.Read.Afford (Finset.univ.sup f) B (∑ j, c j) := by
  simp_all [Ultrafilter.Series.Read.Afford,
    (Ultrafilter.Series.Read.ub_finset_sup (by solve_by_elim)).mono]
open NumberField
section
open Matrix
variable {L : v₁.ScaledModel d} (W : L.series.World) {z c}
def _root_.Ultrafilter.Series.World.Tapped c κ m {J : Type} (x : W.Val fun _ => J → 𝓞 K₂) :=
  ∀ i, W.HasTapMod c κ m fun n w => x n w i
def _root_.Ultrafilter.Series.World.Flagged (z : s₁.Scene) c κ
    (x : W.Val (s₁.m.calibrationCoord → 𝓞 K₂)) :=
  ∀ i,
    W.HasTapMod c (κ + (s₁.flagH z.U z.t v₁) i) 0 fun n w => s₁.cipherFlag v₁ *ᵥ x n w <| i
variable {x y : W.Val <| s₁.m.calibrationCoord → 𝓞 K₂} {W}
theorem _root_.Ultrafilter.Series.World.Flagged.left (h : W.Flagged z c r (x + y)) (hy :
    W.Flagged z c r y) : W.Flagged z c r x := by
  rw [← add_sub_cancel_right x]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub (hy i)
theorem _root_.SpectralBound.flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x) {H} :
    W.At H.coneUp x → r + z.U ≤ H → W.Flagged z c r x := fun ha hle i => by
      let := fun p => (s₁.cipherFlag v₁ *ᵥ p) i
      apply Ultrafilter.Series.World.At.hasTapMod_of_at ht.map.infer1 hf.map.infer1
          <| ha.map fun _ => this
      intros
      simpa using!
        Trans.trans
          (add_le_add_right
            (s₁.mix_h_mem v₁ (sub_nonneg.mpr (z.flag_lt v₁)) (z.flag_add_lt v₁) (.inl i)).2 r)
          hle
def _root_.Nat.spectralBoundResidue m : (ι → 𝓞 K₂) →+ ι → Nat.ModO K₂ m
    where
  toFun x i := m.modO (x i)
  map_zero' := funext (by simp)
  map_add' _ _ := funext (by simp)
end
variable {L : v₁.ScaledModel S₁.κ} (W : L.series.World) (x) (x₁ : W.Val S₁.P.Assign)
def _root_.Ultrafilter.Series.World.evalX : W.Val (s₁.m.calibrationCoord → 𝓞 K₂) := fun n w =>
  S₁.X x <| x₁ n w
def _root_.Ultrafilter.Series.World.evalZ : W.Val (s₁.m.calibrationCoord → 𝓞 K₂) := fun n w =>
  S₁.Z x <| x₁ n w
variable {W x}
theorem _root_.SpectralBound.Eval.sees_archive :
    W.Sees (S₁.archive.read L) x ↔
      W.Sees (S₁.oldMarks.read L) x ∧
        (∀ j, W.Tapped S₁.P.angle.cut (S₁.d j.1) 0 (W.evalX j x)) ∧
          ∀ j, W.Tapped S₁.P.angle.cut (S₁.d j.1) 0 (W.evalZ j x) := by
  rw [Spectral.Input.State.archive, Cone.Env.Test.read_add, Ultrafilter.Series.World.sees_sup,
    Spectral.Input.State.sees_taps]
  exact and_congr_right fun hx => by
    rw [and_iff_right hx.assigns, forall_and.symm]
    refine forall_congr' fun j => Sum.forall.trans ?_
    simp only [Spectral.Input.State.resp, Nat.Act.idle, Matrix.one_mulVec, add_zero]
    rfl
theorem _root_.Prod.feeds_scaled (h : W.Sees (S₁.newMarks.scale r |>.read L) x) j
    (le : 4 * d ≤ r * S₁.top) τ :
    L.Feeds W S₁.P.angle.cut ⟨τ, S₁.band⟩ d fun n w =>
      S₁.X j (x n w) (.inl (s₁.slot τ)) := by
  simp [Spectral.Input.State.newMarks_eq_sum, Ultrafilter.Series.World.sees_finset_sup,
    Nat.Packet.sees_marker] at h
  exact
    FinPlace.ScaledModel.Feeds.pointwise_sum fun _ _ =>
      S₁.P.feeds_out x _ le (by simp_all) _ |>.smul _
variable {z} [NeZero q]
abbrev _root_.FinPlace.ScaledModel.Middle (L : v₁.ScaledModel S₁.κ) (q : ℕ) [NeZero q] :=
  S₁.P.angle.mid.Probe L.series fun _ => s₁.m.calibrationCoord → q.ModO K₂
variable (Q : L.Middle q)
def _root_.Function.peek (f : S₁.P.Assign → s₁.m.calibrationCoord → 𝓞 K₂) :
    L.series.Read fun _ => S₁.P.env :=
  (Q.focus S₁.P.angle.all 0).read fun _ x => q.spectralBoundResidue <| f x
theorem _root_.Ultrafilter.Series.World.Assigns.sees_peek_tap (hx : W.Assigns S₁.P.env x) f :
    W.Sees (Function.peek (d.coneUp.probeTap : L.Middle q) f) x ↔
      W.Tapped S₁.P.angle.cut d q fun n w => f <| x n w := by
  rw [Function.peek, Filter.Eventually.worldSees_read (.of_forall fun _ => S₁.P.typed.infer1),
    and_iff_right hx]
  erw [S₁.P.angle.cut.le.has_mask_pi]
  symm
  exact
    forall_congr' fun i =>
      Ultrafilter.Series.World.hasTapMod_iff_mod
        (hx.typed (.of_forall fun _ => S₁.P.typed f) |>.map fun _ a => a i)
        (hx.zero.map fun _ a => f a i)
def _root_.Spectral.Input.State.evalAllowance (S : s₁.State q₁ A₁) (m : ℕ) d H :=
  ∑ _ : s₁.m.calibrationCoord, S.P.angle.ω * ((H - d) * (Module.finrank ℚ K₂ * Real.log m))
theorem _root_.SpectralBound.Eval.peek_upgrade (hle : Q ≤ d.coneUp.probeTap) {S gain}
    (hc : L.U.asymptoticConst gain ≤ Q.cap S.coneUp) f :
    Ultrafilter.Series.Read.Afford (f.peek (d.coneUp.probeTap : L.Middle q))
        (Function.peek Q f) <|
      S₁.evalAllowance q S d - gain := by
  have :
    (d.coneUp.probeTap : L.Middle q).cap S.coneUp =
      L.U.asymptoticConst (S₁.evalAllowance q S d)
  simp [Cone.Sector.Probe.cap, Cone.Sector.Probe.len_tap, Ultrafilter.Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, Nat.ModO.card, Spectral.Input.State.evalAllowance]
  grind
  apply Filter.Eventually.probeRead_ub (.of_forall fun _ => S₁.P.typed.infer1) .. |>.weaken
  rw [Cone.Sector.Probe.defect_focus _ _ _ S₁.P.angle.mid_le, hle.probeDefect_of_ge]
  unfold Cone.Sector.Probe.cap at *
  grind
abbrev _root_.Spectral.Input.Scene.Doors (z : s₁.Scene) (L : v₁.ScaledModel S₁.κ) (m : ℕ)
    [NeZero m] :=
  ∀ j : A₁ × q₁.Fin, L.FlagOverlap S₁.κ_pos s₁ S₁.P.angle.cut (S₁.d j.1) z.t z.U (z.loss v₁) m
variable (P : Spectral.Input.Scene.Doors z L q)
def _root_.Spectral.Input.Scene.Doors.reserveReading :=
  S₁.archive.read L ⊔ Finset.univ.sup fun j => Function.peek (P j).probe <| S₁.Z j
theorem _root_.Spectral.Input.Scene.Doors.archive_le_reserveReading :
    S₁.archive.read L ≤ P.reserveReading :=
  le_sup_left
end
open BigOperators
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (L : v₁.ScaledModel S.κ) (l : ℝ) (j : A₁ × q.Fin) (b₁) {S}
def _root_.FinPlace.ScaledModel.cellWin := fun i o =>
  S.P.markerWin (j.1, i) o b₁ j.2 |>.read L (S.P.angle.leaf o.band) l 0
def _root_.FinPlace.ScaledModel.cellLive :=
  Finset.univ.sup fun τ => L.cellWin l j b₁ (.inl (.inl (s₁.slot τ))) <| .mk τ S.band
def _root_.SpectralBound.Cell.full :=
  (Finset.univ.sup fun o : S.old j.1 =>
      Finset.univ.sup (FinPlace.ScaledModel.cellWin L l j b₁ · o)) ⊔
    L.cellLive l j b₁
variable (S) in
def _root_.Spectral.Input.State.cellLimit :=
  (Real.cyclicFreq.len + 3 * S.P.angle.η) * l
structure _root_.FinPlace.ScaledModel.Plan d (coupon : Slot K₂ → ℝ) where
  live_cost j b :
    Ultrafilter.Series.Read.Afford (L.cellLive l j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K₂ * S.cellLimit l - d))
  use_coupon j b o :
    o.band.len = Real.cyclicFreq.len →
      ∃ i,
        Ultrafilter.Series.Read.Afford ((L.cellWin l j b) i o) (L.cellLive l j b)
          (S.P.angle.ω * (S.cellLimit l - coupon o))
variable [L.WindowLaws] (hl : 0 ≤ l) (i)
include hl
theorem _root_.FinPlace.ScaledModel.win_save (o : Slot K₂)
    (hlen : o.band.len = Real.cyclicFreq.len) {B g} : g.Window 0 → (∀ r, 0 < r → g r ≤
        (S.P.angle.leaf o.band).up 0 l r) → (∀ W x,
          W.Sees B x →
            L.RealizesProfile W (Cone.Sector.cutFull (S.P.angle.side b₁)) g
              (o.σ⁻¹ • fun n w => S.P.sig (j.1, i) b₁ j.2 (x n w))) →
                  Ultrafilter.Series.Read.Afford ((L.cellWin l j b₁) i o) B
      (S.P.angle.ω * (S.cellLimit l - ∫ r, g r ∂Profile.logHaar)) := fun hg hle hs => by
        let w := S.P.markerWin (j.1, i) o b₁ j.2
        let := S.P.angle.leaf o.band
        rw [FinPlace.ScaledModel.cellWin, Cone.Env.Win.read, Band.lid_zero]
        apply
          (w.glob_typed.probeRead_ub _ .. |>.mono le_rfl fun W x hx =>
                w.glob_typed.worldSees_read.mpr ⟨hx.assigns, hs W x hx |>.has⟩).weaken
            _
        change L.view.infer3.infer1.defect (L.view w.cut Profile.Shape.id 0 g) ≤ _
        rw [LE.le.probeDefect_of_ge <| L.view_mono hg.toRadial this.window_up.infer2.toRadial hle,
            Cone.Sector.Probe.cap_zero.infer1.symm, Cone.Sector.Probe.cap_zero.infer1.symm,
            FinPlace.ScaledModel.view,
          FinPlace.ScaledModel.view, Cone.up_zero.symm, w.cut.le.cap_focus, w.cut.le.cap_focus,
          FinPlace.ScaledModel.win_cap_up, FinPlace.ScaledModel.win_cap hg, hl.max_eq_right,
              sub_zero,
          mul_assoc, mul_sub]
        simp [w, Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Sector.cutFull]
        gcongr
        exact S.P.angle.omega_pos.le
        apply mul_le_mul_of_nonneg_right.infer1 hl
        grind [S.P.angle.leaf_len_le]
theorem _root_.FinPlace.ScaledModel.win_full o (hlen : o.band.len = Real.cyclicFreq.len) :
    Ultrafilter.Series.Read.Afford (L.cellWin l j b₁ i o) ⊥ <|
      S.P.angle.ω * S.cellLimit l := by
  apply Ultrafilter.Series.Read.Afford.weaken <| Cone.Env.Win.read_ub_bot L _ hl le_rfl
  simp [Nat.Packet.markerWin]
  gcongr
  exact S.P.angle.omega_pos.le
  apply mul_le_mul_of_nonneg_right.infer1 hl
  grind [S.P.angle.leaf_len_le]
variable {L l}
omit hl in
theorem _root_.FinPlace.ScaledModel.Plan.bound {z m H d coupon} (h : L.Plan l d coupon)
    (hl : 0 ≤ l) (hr : Spectral.Input.Scene.Ready z S m H) [Nonempty A₁] :
    S.cost L.testPrice (S.shallow l) ≤
      S.capAt l - 2 * d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [Spectral.Input.State.cost, (S.denom_pos hr.q_pos).div_le_iff₀',
      Ultrafilter.Asymptotic.const_le.symm, L.const_testPrice]
  have :=
    Ultrafilter.Series.Read.Afford.sum fun j =>
      Ultrafilter.Series.Read.Afford.sum fun b₁ =>
        (by
          rw [mul_add]
          refine
            Ultrafilter.Series.Read.Afford.trans (Ultrafilter.Series.Read.Afford.attach ?_)
              (h.live_cost ..)
          rw [Multiset.card_coe.infer1.symm, nsmul_eq_mul.infer2.symm, Finset.card_univ.symm,
            Finset.sum_const.infer1.symm, Finset.sum_sub_distrib.infer2.symm, Finset.mul_sum]
          exact
            Ultrafilter.Series.Read.Afford.sum fun o =>
              by
              have := hr.len j.1 o.1 Multiset.coe_mem
              rw [mul_sub, mul_left_comm]
              let ⟨i, hi⟩ := h.use_coupon j b₁ o this
              have :=
                Ultrafilter.Series.Read.Afford.sum (f := (L.cellWin l j b₁ · o)) (B :=
                    L.cellLive l j b₁) (c :=
                    fun ξ₁ =>
                      S.P.angle.ω * S.cellLimit l -
                        if ξ₁ = i then S.P.angle.ω * coupon o else 0) <|
                  fun t => by
                    split
                    grind
                    simpa using!
                      Ultrafilter.Series.Read.UB.mono (L.win_full l j b₁ hl t o this) le_rfl
                        (by simp)
              simpa using this :
          Ultrafilter.Series.Read.Afford (SpectralBound.Cell.full L l j b₁) ⊥ <|
            S.P.angle.ω *
              (Multiset.card (S.old j.1) *
                    (Fintype.card (Nat.calibrationLetter s₁.m) *
                      Spectral.Input.State.cellLimit S l) -
                  ∑ o : S.old j.1, coupon o +
                _))
  refine
    (Ultrafilter.Series.Read.UB.cost
          (this.mono
            (by
              rw [Spectral.Input.State.shallow, Spectral.Input.State.marks, S.oldMarks_eq_sum,
                S.newMarks_eq_sum]
              simp only [map_add, map_sum, Nat.Packet.scale_marker,
                z.low_pos.trans_le hr.low_le |>.ne'.div_mul_cancel₀ _, Cone.Env.Test.read_add,
                Cone.Env.Test.read_sum, Nat.Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
                Finset.mem_univ, forall_true_left]
              constructor
              intro x o i b₁ k
              refine
                Finset.le_sup_of_le (Finset.mem_univ (x, k))
                  (Finset.le_sup_of_le (Finset.mem_univ b₁)
                    (le_sup_of_le_left
                      (Finset.le_sup_of_le (Finset.mem_univ o)
                        (le_rfl.le_sup_of_le (Finset.mem_univ i)))))
              intro x τ b₁ k
              refine
                Finset.le_sup_of_le (Finset.mem_univ (x, k))
                  (Finset.le_sup_of_le (Finset.mem_univ b₁)
                    (le_sup_of_le_right (le_rfl.le_sup_of_le (Finset.mem_univ τ)))))
            le_rfl)).trans
      ?_
  rw [Ultrafilter.Series.Read.cost_bot, zero_add]
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_bool, Finset.mul_sum.infer3.symm,
    S.sum_j_denom fun x =>
      Multiset.card.infer1 * (Fintype.card s₁.m.calibrationLetter * S.cellLimit l) -
          ∑ o : S.old x, coupon o +
        _,
    Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.univ_nonempty.expect_const,
    Finset.expect_mul.infer3.symm, ← Spectral.Input.State.h]
  unfold Spectral.Input.State.capAt Spectral.Input.State.cellLimit
  ring
