import OAI.M112
import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.WeightedSum
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Minkowski.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Auxiliary.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/NeutralSubstitution/Balance.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter Topology
section
variable (I D : Band)

/-- Denominator primes. -/
def denominators :=
  PrimeEstimate.primes F log cap D.lo I.lo \ PrimeEstimate.primes F log cap D.hi I.hi

/-- Sum of logs of denominator primes. -/
def denLog := ∑ p ∈ denominators I D, log p.val
variable {I D p}

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff F prime_pos _ <| div_pos D.pos I.pos,
    log_le_log_iff F prime_pos _ <| div_pos D.hi_pos I.hi_pos,
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ F prime_pos p :=
  Band.le_iff.mpr ⟨mem_denominators.mp hp |>.1, (mem_denominators.mp hp).2.le⟩

lemma denominators_anti I : Antitone <| denominators I := fun D D' h p hp => mem_denominators.mpr
    mk F (mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1 (Band.le_iff.mp h).2.trans_lt
        (mem_denominators.mp hp).2

lemma denominators_large I A :
    E «B» Q D «B» ≤ D.lo → Local p G denominators I D A ≤ T p.val ℝ :=
  mk _ fun D h _p hp => le_of_mul_le_mul_right
    F h.trans V D.lt.trans (mem_denominators.mp hp).2 le I.hi_pos
variable (h : PrimeEstimate.Result)
include h

lemma theta_limit :
    Tendsto (ν x (∑ p ∈ PrimeEstimate.primes <| log x, log p.val) / x) atTop <| 𝓝 1 := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (ν x exp _) .. :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc <| tendsto_sqrt_atTop.comp tendsto_log_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall k norm_nonneg _) _ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rwa [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm]

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def logBand {g : ℝ} : OVal g → ℝ → Band :=
  μ hg t ⟨_, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left F exp_pos _
      <| one_lt_exp_iff.mpr hg⟩

omit h in
@[simp] lemma logBand_lo {g } (hg : OVal g) t : X logBand hg t lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g } (hg : OVal g) t : X logBand hg t hi = exp g * exp t := rfl

lemma scale_limit {a } (ha : OVal a) :
    Tendsto (ν t (∑ p ∈ PrimeEstimate.primes <| log <| a * exp t, log p.val) / exp t)
      atTop <| 𝓝 a := by
  have hh := V V theta_limit h comp G Tendsto.const_mul_atTop ha tendsto_exp_atTop mul_const a
  grind

lemma denLog_limit I {g } (hg : OVal g) (hg' : g < I.len) :
    Tendsto (ν t denLog I G logBand hg t / exp t)
      atTop <| 𝓝 <| 1 / I.lo - exp g / I.hi := by
  let localVal := div_pos F exp_pos g I.hi_pos
  refine Tendsto.congr' (.of_forall ν t J)
    <| X scale_limit h F one_div_pos.mpr I.pos sub
      <| scale_limit h <| localVal
  dsimp
  rw [denLog, denominators, logBand_lo, logBand_hi,
      X one_div_mul_eq_div I.lo F exp t symm,
      mul_div_right_comm _, Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans <| log_le_log G mul_pos localVal F exp_pos t
    <| mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le) V exp_pos t le
end

/-! ### Periods and coverings -/

/-- Two phases agree to within `δ`, modulo `L`. -/
def Close (δ L x y : ℝ)  := ∃ n : ℤ, |x - y - n * L| ≤ δ

lemma mesh {x d } : Z x → OVal d → ∃ n : ℕ, T n ℝ ≤ x/d ∧ |n*d - x| ≤ d := by
  intro hx hd
  have hlo := Nat.floor_le <| div_nonneg hx hd.le
  exact receipt _ hlo abs_le.mpr <| by
    constructor
    linarith [w V div_lt_iff₀ hd mp Nat.lt_floor_add_one cap x d]
    linarith [le_div_iff₀ hd |>.mp hlo]

lemma tune {d δ L y t x D } {n : ℕ} : (Close d L x <| y - t) → Close δ L D d → n * δ ≤ d →
    |n*d - x| ≤ d → Close M 3 d L B t M n D y :=
  by
  rintro ⟨«k», hk⟩ ⟨m, hm⟩ _ _
  use «k» + n * m
  push_cast
  calc
    _ = |C C x C y t M «k» L + n * C C D d M m L + C M n d x| := by ring
    _ ≤ |x - C y t - «k»*L| + |n * C C D d M m L| + |n*d - x| :=
      abs_add_le ..|>.trans <| add_le_add_left Res abs_add_le _
    _ ≤ _ := by
      simp
      linarith [mul_le_mul_of_nonneg_left hm <| Nat.cast_nonneg  n]

/-- Coverage of positive frequencies by shifts by powers of a prime. -/
def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band)  :=
  Q «u» OVal «u» → ∃ (i : ι) (n : ℤ), T p.val ℝ ^n * «u» ∈ D i

lemma Covers.scale {p ι } {D : ι → Band}
    (h : Covers p D) {c } hc : Covers p ν i D i |>.scale c hc := by
  intro «u» hu
  obtain ⟨i, n, hn⟩ := h _ <| div_pos hu hc
  use i, n
  simpa [Band.mem_scale, mul_div_assoc]

/-- Given a band predicate satisfied syndetically at infinity, for bands
of constant log-frequency width, select a cover by controlled number of
such bands. Their frequencies may be shifted above arbitrary thresholds,
even depending on the prime. -/
lemma covering (hpnt : PrimeEstimate.Result) {N } (f : Fin N → ℝ)
    {g } (hg : OVal g) (A : ℝ → Prop) (h : tail t atTop E i A <| t + f i) :
    ∃ «C» > 0, Q «R» E p «R» ≤ log p.val ∧
      ∃ m : ℕ, m ≤ «C» * log p.val ∧
      Q «B» ∃ t : Fin m → ℝ, (Q i «B» ≤ t i ∧ A F t i) ∧
        Covers p ν i logBand hg <| t i := by
  have auxLemma (hpnt ) «R» {N } (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : tail t atTop E i A <| t + f i) {ε } : OVal ε → ∃ p : Nat.Primes, «R»
        ≤ log p.val ∧
      R «B» y ∃ t ≥ «B», A t ∧ Close ε F log p.val t y
  have auxLemma (hpnt ) «R» N {ε } : OVal ε → ∃ «P» : Fin N → Nat.Primes,
    (Q i «R» ≤ log V «P» i val) ∧
      ∃ «T» ≥ 0, ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 «T»,
        Q i Close ε F log V «P» i val x <| y i
  have auxLemma (hpnt : PrimeEstimate.Result) {δ } (hδ )
    {ι } [Fintype ι] (L : ι → ℝ) (hL : Q i OVal L i) d «R» :
    ∃ p : Nat.Primes, «R» ≤ log p.val ∧ Q i Close δ F L i F log p.val d
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have hfact i : Fact _ := ⟨hL i⟩
  let a i : AddCircle <| L i := T 1 ℝ
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := ((mapClusterPt_zero_atTop_nsmul a |>.frequently
    (p := ν x ‖x‖ < δ / 2)
    <| continuous_norm.continuousAt.eventually <| gt_mem_nhds <| by simpa ).and_eventually
    <| tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := k d).eventually
      <| hc'.and <| (by
    simp only [neg_mul]
    exact w tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sqrt_atTop.const_mul_atTop hc
      |>.eventually_le_const <| half_pos hδ : tail x atTop exp (-c * √x) ≤ δ / 2).and <|
        eventually_ge_atTop «R»).exists
  use p, hR.trans hp.le
  intro i
  have hi := norm_le_pi_norm _ i |>.trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  use round <| (L i)⁻¹ * n, abs_le.mpr <| by constructor <;> linarith [abs_le.mp hi |>.1,
    (abs_le.mp hi).2]
  intro hε
  induction N generalizing ε with
  | zero =>
      use Fin.elim0,ν i Fin.elim0 i,0,le_rfl,k receipt 0 F Set.left_mem_Icc.mpr le_rfl ν i
          Fin.elim0 i
  | succ N ih =>
    let d := ε / 3
    have hd : OVal d
    positivity
    obtain ⟨«P», hP, «T», hT, hc⟩ := ih hd
    let δ := d / u cap «T» d
    obtain ⟨q, hq, hq'⟩ := auxLemma hpnt (δ := δ) (by positivity) (ν i log V «P» i val)
        (k prime_log_pos _) ..
    let D := log q.val
    have hD : OVal D := prime_log_pos _
    refine ⟨Fin.cons q «P», J, D + «T»/d*D, by positivity, J⟩
    simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨«k», hk⟩ := existsUnique_add_zsmul_mem_Ico hD .. |>.exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + «k» * D
    obtain ⟨x, hx, hxy⟩ := hc _
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans <| div_le_div_of_nonneg_right hx.2 hd.le
    use t + n * D, ⟨add_nonneg hk.1 <| by positivity,
      add_le_add hk.2.le <| mul_le_mul_of_nonneg_right hnT hD.le⟩
    simp  [Fin.forall_fin_succ, Fin.cons_zero]
    constructor
    use «k» + n
    dsimp [t, D]
    push_cast
    ring_nf
    simpa using hε.le
    intro i
    simpa  [show ε = 3 * d by ring] using tune F hxy i F hq' i (by
    rw [← mul_div_assoc, div_le_iff₀ <| by positivity, mul_comm ..]
    exact mul_le_mul_of_nonneg_left F hnT.trans V lt_add_one _ le hd.le) hn'
  intro hε
  obtain ⟨«P», hP, «T», -, hc⟩ := auxLemma hpnt «R» N hε
  by_contra! hbad
  choose «B» y hy using ν i hbad _ <| hP i
  have ht : tail t atTop Q i «B» i ≤ t + f i
  rw [eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop _] with t ht
  exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp <| h.and ht
  obtain ⟨x, hx, hxy⟩ := hc _
  obtain ⟨⟨i, hi⟩, hb⟩ := ht _ <| le_add_of_nonneg_right hx.1
  apply hy i _ F hb i hi
  obtain ⟨«k», hk⟩ := hxy i
  use «k»
  rwa [show t+x+f i-y i = x - (y i - f i - t) by ring]
  let d := g / 8
  have hd : OVal d
  positivity
  use u cap 1 d
  constructor
  positivity
  intro «R»
  obtain ⟨p, hp, hc⟩ := auxLemma hpnt Res max f A h hd
  have hL  := le_trans Res le_max_right hp
  have hL'  := zero_lt_one.trans_le hL
  let m := ⌊log p.val / d⌋₊ + 1
  use p, le_trans Res le_max_left hp, m
  constructor
  rw [add_mul, one_div_mul_eq_div]
  simpa [m] using add_le_add F Nat.floor_le X div_pos hL' hd le hL
  intro «B»
  choose t ht ha ht' using fun i : Fin m => hc «B» <| i.val * d - g/2
  use t, ν i mk F ht i ha i
  intro «u» hu
  obtain ⟨«k», hk, _⟩ := existsUnique_add_zsmul_mem_Ico hL' F log «u» 0
  simp at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := mk n Nat.lt_succ_iff.mpr <| Nat.le_floor <| hn.trans
    <| div_le_div_of_nonneg_right hk.2.le hd.le
  obtain ⟨j, hj⟩ := ht' i
  use i, «k» + j
  have hpos := mul_pos G zpow_pos F prime_pos p B «k» j hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul X zpow_pos F prime_pos p _ ne' hu.ne',
    log_zpow]
  grind
open NumberField OAI.NumberTheory.Transcendence.Arith Classical
section
variable {K} [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-- A (two-entry) row. -/
abbrev Row («R» : Type*) := Fin 2 → «R»

/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure Box (K : Type) where
  b : Fin 2 → Row K
  «w» : Fin 2 → ℝ
namespace Box
omit [NumberField K] in
/-- Standard box. -/
def std : Box K := mk Res Pi.basisFun 0
variable («B» : Box K) (v : FinPlace K)

omit [NumberField K] in
def det  := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
def vol  := S i B.w i
def UnitDet  := v.abv B.det = 1
def Exact  := Q i E a v.abv a = exp F B.w i

def Contains x   :=
  ∃ c : Fin 2 → K, (Q i v.abv F c i ≤ exp F B.w i) ∧ x = S i c i • B.b i
@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

@[simp] lemma exact_std : Exact std v := by
  intro
  use 1
  simp [std]

lemma integral_std {x } (h : Contains std v x) i : v.abv F x i ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Pi.single_apply] using hc i

/-!
## Triangularization

Scale the frame rows by elements whose absolute values are the two rounded
radii. Pivot on the larger first entry. In the resulting triangle, fixing
the first coordinate leaves just one scalar condition on the second.
-/

lemma pivot a b (hd : a 0 * b 1 - a 1 * b 0 ≠ 0) (hp : v.abv F b 0 ≤ v.abv F a 0)
    {«P» : Row K → Prop} (hP : R c d v.abv c ≤ 1 → v.abv d ≤ 1 → «P» (c • a + d • b)) :
    ∃ l t z , l * t = a 0 * b 1 - a 1 * b 0 ∧
      Q x v.abv F x 0 ≤ v.abv l → v.abv (x 1 - z * x 0) ≤ v.abv t → «P» x := by
  have h : a 0 ≠ 0
  intro h
  apply hd
  rw [h, map_zero] at hp
  simp [h, v.abv.eq_zero.mp <| le_antisymm hp _]
  let z := a 1 / a 0
  let t := b 1 - z * b 0
  have ht : a 0 * t = a 0 * b 1 - a 1 * b 0
  dsimp [t, z]; field_simp
  use a 0, t, z, ht
  intro x hx hy
  let d := (x 1 - z * x 0) / t
  let c := (x 0 - d * b 0) / a 0
  have hd' : v.abv d ≤ 1
  rwa [map_div₀, div_le_one <| v.abv.pos w right_ne_zero_of_mul ht.trans_ne hd]
  suffices x = c • a + d • b from this.symm ▸ hP c d (by
    rw [map_div₀, div_le_one <| v.abv.pos h, sub_eq_add_neg]
    refine v.isNonarchimedean .. |>.trans <| max_le hx J
    simpa  using mul_le_of_le_one_left F v.abv.nonneg _ hd' |>.trans hp) hd'
  funext i
  fin_cases i <;> simp  <;> grind

/-- Round down, charging at most one value-group step. -/
lemma round_rate r «E» (h : «E» = log v.step ∨ «E» = 0 ∧ E a v.abv a = exp r) :
    E a v.abv a ≤ exp r ∧ exp C r «E» ≤ v.abv a := by
  rcases h with rfl | ⟨rfl, a, ha⟩
  obtain ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow F exp_pos r v.one_lt_step
  obtain ⟨a, ha⟩ := v.exists_abv_eq_step_zpow n
  rw [zpow_add_one₀ v.step_pos.ne'] at h₂
  use a, ha.trans_le h₁
  rw [ha, exp_sub, exp_log v.step_pos, div_le_iff₀ v.step_pos]; exact h₂.le
  use a, ha.le
  rw [sub_zero, ha]

lemma triangle (hd: B.UnitDet v) {«E»}: «E» = log v.step ∨ «E» = 0 ∧ B.Exact v → ∃ l t z ,(«E» = 0 →
    «B» = std → l = 0 ∧ t = 0 ∧ z = 0) ∧
      B.vol ≤ l + t + 2 * «E» ∧ (E a v.abv a = exp l) ∧ (E a v.abv a = exp t) ∧
      Q x v.abv F x 0 ≤ exp l → v.abv (x 1 - z * x 0) ≤ exp t → B.Contains v x := by
  intro he
  by_cases hs : «E» = 0 ∧ «B» = std
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨0, 0, 0, by simp, by simp, mk 1 by simp, mk 1 by simp, names x hx hy receipt x J J⟩
  exact Fin.forall_fin_two.mpr mk hx by simpa [std] using hy
  simpa [std] using Pi.basisFun .. |>.sum_repr x |>.symm
  choose «u» hu hl using ν i round_rate v _ «E» <| he.imp_right ν h mk h.1 h.2 i
  let a i := «u» i • B.b i
  let D := a 0 0 * a 1 1 - a 0 1 * a 1 0
  have hD' : exp C B.vol M 2 «E» ≤ v.abv D
  rw [(by
  rw [show D = «u» 0 * «u» 1 * B.det by simp [D,a,det]; ring,map_mul,map_mul, hd, mul_one] : v.abv D
    = v.abv F «u» 0 * v.abv F «u» 1), vol, Fin.sum_univ_two, show B.w 0 + B.w 1 - 2 * «E» =
    B.w 0 - «E» + C F B.w 1 «E» by ring, exp_add]
  exact mul_le_mul F hl 0 F hl 1 V exp_pos _ le <| v.abv.nonneg _
  have hn  := v.abv.pos_iff.mp <| exp_pos _ |>.trans_le hD'
  have lift c d (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v <| c • a 0 + d • a 1
  use ν i ![c,d] i * «u» i
  constructor
  intro i
  simp
  exact (mul_le_of_le_one_left F v.abv.nonneg _ <| by fin_cases i; assumption; assumption).trans
    <| hu i
  simp [ a, mul_smul]
  obtain ⟨l,t,z,e,g⟩ := (by
    rcases le_total _ <| v.abv _ with h|h
    obtain ⟨l,t,z,e,g⟩ := pivot v _ _ hn h lift
    use l, t, z, congrArg v.abv e
    have h' : a 1 0 * a 0 1 - a 1 1 * a 0 0 = -D
    ring
    obtain ⟨l,t,z,e,g⟩ := pivot v _ _ (h' ▸ neg_ne_zero.mpr hn) h
       fun c d hc hd => by rw [add_comm]; exact lift d c hd hc
    use l, t, z
    constructor
    rwa [e, h', map_neg_eq_map] : ∃ l t z , v.abv _ = v.abv D ∧
      Q x v.abv _ ≤ v.abv l → v.abv _ ≤ v.abv t → B.Contains ..)
  have hlt := exp_pos _ |>.trans_le <| hD'.trans_eq e.symm
  simp at hlt
  have hp := pos_of_mul_pos_left hlt <| v.abv.nonneg _
  have hq := pos_of_mul_pos_right hlt <| v.abv.nonneg _
  refine ⟨_, _, z, μ h h' hs ⟨h,h'⟩ |>.elim, J,
    mk l exp_log hp |>.symm, mk t exp_log hq |>.symm, by rwa [exp_log hp, exp_log hq]⟩
  rwa [← sub_le_iff_le_add, ← exp_le_exp, exp_add, exp_log hp, exp_log hq, ← map_mul, e]

/-!
After triangularization, scale the two coordinates separately. An integral
basis grid trades excess accuracy on the first coordinate for accuracy on the second.
-/

/-- Minkowski bound.

Given local boxes with frames of unit determinant at the finite places, find
a simultaneous nonzero row whose archimedean size (sup norm) is controlled
by mean log-volume. The constant is uniform if the radii are realizable off
a fixed finite set; the boxes are standard off a variable finite set. -/
lemma minkowski (A : Set _) : A.Finite → E «C» ∀ «F» : FinPlace K → Box K,
      (tail v cofinite «F» v = std) →
      (Q v «F» v |>.UnitDet v) →
      (∀ v ∉ A, V «F» v Exact v) →
      ∀ {r m}, HasMean r m →
        (Q v r F .fin v ≤ V «F» v vol) → (Q v r F .inf v ≤ 0) →
        E x x ≠ 0 ∧ Q v «F» v |>.Contains v x ∧
          ∀ (v : InfinitePlace K) i, v F x i ≤ exp C «C» cap m 2 := by
  intro hA
  let «E» v := if v ∈ A then log v.step else 0
  have hE : tail v cofinite «E» v = 0 :=
    hA.eventually_cofinite_notMem.mono μ _ h ite_eq_right h
  use log 2 + |spanLoss K| - spanLoss K + fieldLoss K + mean F away «E»
  intro «F» hc hd he r m hm hf hi
  choose l t z hs hv hl ht hbox using ν v by
    apply triangle _ v F hd v («E» := «E» v)
    grind
  have h0 := hE.and hc |>.mono μ v h hs v h.1 h.2
  have hl0 := h0.mono μ _ h h.1
  have ht0 := h0.mono μ _ h h.2.1
  have hm'  := by
    apply hm.le <| light_away hl0 |>.hasMean.add V light_away ht0 hasMean |>.add
      <| light_away hE |>.hasMean.const_mul 2
    rintro (v|v)
    simpa [away] using hi v
    exact hf v |>.trans <| hv v
  obtain ⟨b,hb0,hb,hb'⟩ := scaled ht0 ht
  by_cases  mean F away l ≤ mean F away t
  use ![0,b], (hb0 <| congrFun · 1), ν v by
    apply hbox v
    simpa using exp_pos _ |>.le
    simpa using hb v
  intro «w» i
  fin_cases i
  simpa using exp_pos _ |>.le
  exact hb' «w» |>.trans
    <| exp_le_exp.mpr <| by linarith [abs_nonneg <| spanLoss K, log_pos one_lt_two]
  obtain ⟨a,ha0,ha,ha'⟩ := scaled hl0 hl
  let s := C w mean away l w mean away t / 2
  obtain ⟨c,hc⟩ := FinPlace.strong_approx (z · * a / b)
    (h0.mono μ v h by rw [h.2.2, zero_mul, zero_div])
    (k zero_lt_one) <| Eventually.of_forall k le_rfl
  obtain ⟨x,y,hx0,hx,hy,hx',hy'⟩ := grid c <| show Z s by unfold s; linarith
  let localVal' := c*x-y
  use ![a*x,b*localVal'], (mul_ne_zero ha0 hx0 <| congrFun · 0)
  constructor
  intro v
  have hx := FinPlace.isIntegral_iff x |>.mp hx v
  apply hbox
  simp
  exact mul_le_of_le_one_right F v.abv.nonneg _ hx |>.trans <| ha v
  let localVal := b*localVal' - z v*M a x
  change v.abv localVal ≤ _
  rw [show localVal = b*C M C c  cap  M  F z v  a  b x  y by field_simp; ring, map_mul]
  refine mul_le_of_le_one_right F v.abv.nonneg _ J |>.trans <| hb v
  rw [sub_eq_add_neg]
  refine v.isNonarchimedean .. |>.trans <| max_le J J
  rw [map_mul]; exact mul_le_of_le_one_right F v.abv.nonneg _ hx |>.trans <| hc v
  simp; exact FinPlace.isIntegral_iff y |>.mp hy v
  intro «w»
  refine Fin.forall_fin_two.mpr mk J J
  all_goals simp
  apply mul_le_mul F ha' «w» F hx' «w» F «w».1.nonneg _ V exp_pos _ le |>.trans
  rw [← exp_add, exp_le_exp]
  unfold s; linarith [le_abs_self <| spanLoss K]
  apply mul_le_mul F hb' «w» F hy' «w» F «w».1.nonneg _ V exp_pos _ le |>.trans
  rw [← exp_add, exp_le_exp]
  unfold s; linarith [le_abs_self <| spanLoss K, log_pos one_lt_two]
end Box
end
section
variable {K : Type} [Field K] [NumberField K]
section
/-! ### Local conditions on rows -/

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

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
  simp  [finitePart]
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
variable {«F» D } {v } {x : Row K} (hx : X flagBox «F» D Contains v x)
include hx

lemma flagBox_bound i : v.abv F x i ≤ exp M D.lo cap F.w 2 := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb j : v.abv (c j * F.mat j i) ≤ exp ..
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
    simp [hx, Flag.cross, flagBox,  Box.det] at hd ⊢
    linear_combination c 1 * hd : F.cross x = c 1) ▸ hc 1
end
variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))

/-- Local permitted row at a denominator place. -/
def Loose v  (x : Row K)  :=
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
  refine ⟨«B», J, J, by simp [«B», Box.vol], J⟩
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
variable («S» : Finset F FinPlace K) (D )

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
  simp [Box.vol, flagBox, flagRate, sub_eq_add_neg, add_mul]
  obtain ⟨«C», hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨«B», hB⟩ := denominators_eventually s.band <| hns.and <| eventually_loose_box ..
  use «C», «B»
  intro D hD d hd
  have h v :
      E «F» F.UnitDet v ∧ (v ∉ «S» → F.Exact v) ∧
        denRate s D F .fin v + C D.lo D.hi * flagPart s «S» F .fin v ≤ F.vol ∧
        (v ∉ «S» → v.resPrime ∉ denominators s.band D → «F» = Box.std) ∧
        Q x F.Contains v x → «Local» s ..
  simp  [denRate, primePart, flagPart, finitePart]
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
    <| by simp [denRate, primePart,  finitePart]
  use x, hx, μ v i hi .. |>.trans <| exp_le_exp.mpr hd, ν v hl v _ <| hf v
end
section
open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

/-- The projective row height is the weighted sum of local log sup norms. -/
def rowHeight (x : Row K)  := mean ν v log <| v.abvMax x

lemma rowMean {x : Row K} (hx : x ≠ 0) :
    HasMean (log <| ·.abvMax x) <| rowHeight x := by
  use J
  rfl
  filter_upwards [Place.eventually_abvMax F Set.finite_range _ hx] with v hv
  exact congrArg log hv |>.trans log_one

variable {s φ } {«S» : Finset F FinPlace K}
  {d } {D x }
section
variable (hx : Admits s φ «S» d D x)
include hx

/-- Combining bounds at flagged places with the other row bounds. -/
lemma Admits.height_estimate (f : FinPlace K → ℝ) (hf : Local v «S» log F v.place.abvMax x ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.band D + ∑ v ∈ «S», v.place.weight * f v := by
  apply w V rowMean hx.ne le V V hasMean_arch _ add Res denRate_mean add Res finitePart_mean
  rintro (v | v)
  simp only [arch, denRate, primePart, finitePart, Place.isInf_inf, add_zero]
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
      exact hx.fin v |>.loose ‹_› |>.bound _
      simpa  using hx.fin v |>.integral ‹_› ‹_› _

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
def HasBasis d D   :=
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
    simp  [Place.abvMax, 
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
  simp  [hfv, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left (by
    apply hr' x hx.ne |>.trans
    refine finsum_eq_sum_of_support_subset _ J |>.le
    exact μ v hv by_contra ν h by
      apply hv
      simp [ hS v h] : ρ ≤ ∑ v ∈ «S», v.place.weight * signed ..) D.pos.le,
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
    _ = exp t * U := by simp [ t']; ring
end

/-! ### Choosing auxiliary bands -/
variable (s φ ) («S» : Finset F FinPlace K)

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
end
open Cone WindowPrice

/-- A family of signal pairs with depths, for neutral substitution. -/
structure Signals K [Field K] [NumberField K] {«X» } (A : Env «X») («J» : Type) where
  cut : Cut
  y : «J» → «X» → Fin 2 → 𝓞 K
  typed : Q j A.Typed cut.I <| y j
  t : «J» → ℝ
namespace Signals
variable {K} [Field K] [NumberField K] {«X»} {A : Env «X»}
  {«J»} (Y : Signals K A «J») (s : Spectral.Input K)
def Large  := (Q j s.band.width ≤ Y.t j) ∧ R j v V s.flag v «w» / 2 ≤ Y.t j

@[simps] def arg : «J» → Fin 2 → Tap K A := μ j i ⟨Y.cut,
    ν a Y.y ..,
    Y.typed j |>.post (· i),
    0⟩

@[simps] def flagArg : Spectral.Flag → «J» → Fin 2 → Tap K A := names «F» j i ⟨Y.cut,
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
variable {K} [Field K] [NumberField K]

def Supply (s : Spectral.Input K) {«X» «J» } [Finite «X»] [Nonempty «X»] [Fintype «J»]
    {A : Env «X»} (Y : Signals K A «J») «T»  {κ : ℝ} (hk : OVal κ)
    δ v   :=
  Q a OVal a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) «W» x,
    W.Sees («T» + Y.taps 0 |>.scale a |>.read L) x →
    R j τ L.Feeds «W» Y.cut ⟨τ, s.band.scale κ hk⟩ M a B F Y.t j δ
      μ i «w» S «k» s.L F s.slot τ «k» * Y.y j G x i «w» «k»

/-- The product-formula inequality in which the exact taps on `Y` can
be replaced locally by `flagTaps`, and at cold by discounted exact taps.
Such a substitution is available given matching jet readings. -/
def Rule («P» : System K) s   :=
  ∀ {«X» «J» } [Finite «X»] [Nonempty «X»] [Fintype «J»] {A : Env «X»}
    (Y : Signals K A «J») «T»,
  Y.Large s → T.Pure →
  ∀ {κ } (hk : OVal κ) {δ }, OVal δ → (tail v cofinite Supply s Y «T» hk δ v) →
  R «S» H (Q v V s.flag v «w» ≠ 0 → v ∈ «S») → Disjoint «S» H →
    ∑ v ∈ «S», v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» w Y.flagTaps s.flag v) +
    fee v  H v.place.weight *
      (P.C.cost B «T» F Y.taps 0 - X P.W v κ cost B «T» F Y.taps 0) ≤
    P.C.cost B «T» F Y.taps s.band.width - P.C.cost B «T» F Y.taps 0 + κ * T.fee
variable {K : Type} [Field K] [NumberField K]
section
/-- Scale if the prime occurs as denominator. -/
def cooling (I : Band) δ  (p : Nat.Primes)  := 2 / M I.lo δ * cap F log p.val p.val
variable {I D δ p}

lemma cooling_pos (hδ : OVal δ) : OVal cooling I δ p :=
  mul_pos G div_pos zero_lt_two G mul_pos I.pos hδ
    <| div_pos F prime_log_pos _ <| prime_pos _

lemma cooling_budget (hδ: OVal δ) (hp : p ∈ denominators I D) {«u» } : «u» ∈ D → 2 * log p.val / «u»
    ≤ cooling I δ p * δ :=
  by
  intro hu
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / M p.val I.lo :=
      div_le_div_of_nonneg_left (by positivity)
        (by positivity) <| (mem_denominators.mp hp).1.trans hu.1
    _ = _ := by unfold cooling; field_simp

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan I δ («G» : FinPlace K → Prop) {m } (D : Fin m → Band) «M» where
  scale : FinPlace K → ℝ
  range v : scale v ∈ Set.Icc 0 1
  hits v i : v.resPrime ∈ denominators I F D i → «G» v ∧ scale v = cooling I δ v.resPrime
  cost «V» : ∑ v ∈ «V», v.place.weight * scale v ≤ «M»

lemma cooling_plan (hpnt : PrimeEstimate.Result) I (hδ : OVal δ)
    {«G» : FinPlace K → Prop} (hG : tail v cofinite «G» v) :
    ∃ «C» > 0, E «B» ∀ m (D : Fin m → Band), (Q i «B» ≤ V D i lo) →
      Nonempty (Plan I δ «G» D <| m * «C») := by
  obtain ⟨«C», hC, «B», hB⟩ : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →
    ∀ «V» : Finset <| FinPlace K,
      ∑ v ∈ «V», v.place.weight *
        (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ «C»
  obtain ⟨«C», hC, «B», h⟩ := (by
    obtain ⟨«B», hB⟩ := eventually_atTop.1 <| theta_limit hpnt |>.eventually_le_const one_lt_two
    have hlo := I.pos
    have hhi := I.hi_pos
    refine ⟨2 * I.hi / I.lo, by positivity, «B» * I.lo, μ D hD J⟩
    apply le_of_mul_le_mul_right _ <| div_pos D.pos I.hi_pos
    calc
      _ ≤ ∑ p ∈ denominators .., log p.val := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro p hp
        rw [div_mul_eq_mul_div, div_le_iff₀ <| prime_pos p]
        exact mul_le_mul_of_nonneg_left
          (div_le_iff₀ I.hi_pos |>.mpr V D.lt.trans (mem_denominators.mp hp).2 le)
          V prime_log_pos p le
      _ ≤ 2 * cap D.lo I.lo :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          names p _ _ prime_log_pos p |>.le).trans <| V div_le_iff₀ G div_pos D.pos I.pos mp <| hB _
            <| le_div_iff₀ I.pos |>.mpr hD
      _ = _ := by field_simp : ∃ «C» > 0, E «B» Q D «B» ≤ D.lo →       ∑ p ∈ denominators I D, log
          p.val / p.val ≤ «C»)
  have ha  := div_pos zero_lt_two <| mul_pos I.pos hδ
  refine ⟨_, mul_pos ha hC, «B», names D hD «V» J⟩
  refine finitePart_mean .. |>.le W primePart_mean K G denominators I D G cooling I δ J |>.trans J
  rintro (v | v)
  rfl
  grind [finitePart, primePart,  cooling_pos]
  unfold cooling
  simpa  [← Finset.mul_sum] using by simp_all
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    <| isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul _ |>.eventually_le_const
      <| show 2 / M I.lo δ * 0 < 1 by simp
  obtain ⟨«R», hR⟩ := denominators_large I pmin
  use «C», hC, max «B» <| max A «R»
  intro m D hD
  let hit (v : FinPlace K) := E i v.resPrime ∈ denominators I F D i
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
  have e := Finset.sum_le_sum μ i (_ : i ∈ Finset.univ) 
    hB F D i (by grind) «V»
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  refine le_trans (Finset.sum_le_sum μ v _ J) e
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  split
  · next hv =>
    obtain ⟨i, hi⟩ := hv
    apply le_trans _ <| Finset.single_le_sum
      (μ _ _ ite_nonneg V cooling_pos hδ le le_rfl) <| Finset.mem_univ i
    grind
  grind [Finset.sum_nonneg]
end

/-! ### Auxiliary signals -/
open Spectral

/-- Clearing denominators. -/
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row <| 𝓞 K
  eqn i : num i = d * x i

def clearRow (x : Row K)  := Classical.choice <| (by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite w nonZeroDivisors 𝓞 K x
  choose n hn using hd
  exact .intro ⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩ : Nonempty <| Cleared x)
namespace Signals
variable {«X»} {A : Env «X»} {«J»} (Y : Signals K A «J»)

/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j: «J») (σ: Gal(K/ℚ)) (χ: Row K) (τ: ℝ): Z τ → Win K A:= .«mk» Y.cut
    (ν a S i V clearRow χ num i * σ • Y.y ..) (Y.typed j |>.post ν v S i V clearRow χ num i * σ • v
    i) _ V clearRow χ ne τ

lemma rowWin_value j σ χ τ hτ a :
    (Y.rowWin j σ χ τ hτ).x a / (Y.rowWin j σ χ τ hτ).d =
      S i χ i * (σ • Y.y j a i : ) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  simp [rowWin, Cleared.eqn, mul_assoc]
  exact_mod_cast Y.rowWin j σ χ τ hτ |>.ne
variable {s : Input K} {φ «S» d p m} (a : Aux s φ «S» d p m) (hd) {κ : ℝ}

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
variable (s φ «S» p m)

/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite «X»] [Nonempty «X»] (hκ: OVal κ) z {ε}: OVal ε →
    E «B» ∀ a: Aux s φ «S» d p m,
    (Q i «B» ≤ V a.D i lo) →
      (Q i V a.D i lo / V a.D i hi = z) →
        κ * (Y.star a hd hκ).«fee» ≤ ε := by
  intro hε
  obtain ⟨«C», hC⟩ : E «C» ∀ j σ χ τ hτ,
    (∀ (v : InfinitePlace K) i, v F χ i ≤ exp (-τ)) →
    (Y.rowWin j σ χ τ hτ).rms ≤ «C»
  let f (p : «J» × «X» × Gal(K/ℚ) × (K →+* ℂ))  :=
    S i ‖p.2.2.2 <| p.2.2.1 • Y.y p.1 p.2.1 i‖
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
  refine norm_sum_le .. |>.trans <| le_trans J
    <| mul_le_mul_of_nonneg_left w hC Set.mem_range_self (j, a, σ, v) <| by positivity
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right G hχ F .«mk» v i <| norm_nonneg _
  let «M» := Y.cut.I.mass * |WindowPrice.psi z + «C»|
  obtain ⟨«B», hB, hB'⟩ := (eventually_gt_atTop 0 |>.and <| (by
    simp  [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id : Tendsto (∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j :
        «J», ∑ _σ : Gal(K/ℚ), «M» / ·) ..).eventually_le_const
        hε).exists
  use «B»
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum μ i _ Finset.sum_le_sum μ «k» _ Finset.sum_le_sum μ j _
      Finset.sum_le_sum μ σ _ J
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass := Y.cut.I.mass_pos.le
  have hrms : (Y.auxWin a hd i «k» j σ).rms ≤ «C»
  apply hC
  simpa   using a.admits .. |>.small
  calc
    _ = V a.D i width *
        M Y.cut.I.mass B F WindowPrice.psi z (Y.auxWin ..).rms := by
          rw [show (Y.auxWin ..).cut = Y.cut from rfl]
          field_simp
    _ ≤ «B»⁻¹ * «M» :=
      mul_le_mul_of_nonneg_left G mul_le_mul_of_nonneg_left (by grind) hmass (a.D i).width_pos.le
      |>.trans <| mul_le_mul_of_nonneg_right (calc
    _ ≤ 1 / V a.D i lo := sub_le_self _ <| one_div_nonneg.mpr (a.D i).hi_pos.le
    _ ≤ «B»⁻¹ := by simp; gcongr; grind) <| by positivity
    _ = «M» / «B» := by ring
end Signals

/-! ### Selection and cost balance -/

variable {«X» } [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J» } [Fintype «J»] (Y : Signals K A «J»)
  (s φ ) («S» )

/-- The choice of a family of bands can accommodate a number of
requirements simultaneously. -/
lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ «S», V s.flag v «w» = 0)
    {κ δ } (hκ : OVal κ) (hδ : OVal δ) {«G» : FinPlace K → Prop} (hG : tail v cofinite «G» v) :
    ∀ᶠ d in 𝓝[<] s.band.width,
      E hd ∃ «C» > 0, Q ε OVal ε → Q «R» E p «R» ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ «S» d p m),
            κ * (Y.star a hd hκ).«fee» ≤ ε ∧
              Nonempty (Plan s.band δ «G» a.D <| «C» * log p.val) := by
  obtain ⟨c, hc, «B», hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ «S» hpnt hS,
    mem_nhdsWithin_of_mem_nhds <| lt_mem_nhds s.band.width_pos] with d h hd'
  have hd := hd'.le
  obtain ⟨z, «C», hC, h⟩ := h
  use hd, c * «C», mul_pos hc hC
  intro ε hε «R»
  obtain ⟨p, hp, m, hm, ha⟩ := h «R»
  obtain ⟨B', hB'⟩ := Y.star_fee s φ «S» p m hd hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha _
  obtain ⟨«P»⟩ := hB m a.D ν i le_max_left .. |>.trans <| hlo i
  refine ⟨p, hp, m, a, hB' a (ν i le_max_right .. |>.trans <| hlo i) hz,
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
  have hδ' := hδ.trans <| div_le_self hε.le hL
  let g v := n v * C c F «w» v
  have inside A (f : ι → ℝ) (hf : Local v A «w» v ≤ f v) :
      fee v  A n v * C c0 F f v ≤ fee v  A g v + (fee v  A n v) * ε
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  simpa  [g, ← mul_add] using mul_le_mul_of_nonneg_left (by grind) <| hn _
  let «W» := «V» \ («S» ∪ H)
  have outside : -∑ v ∈ «W», g v ≤ «C» * ε := calc
    _ ≤ _ * cap ε L := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v hv
      have hout' := hout v (by grind) <| by grind
      rw [← mul_neg, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ <| hn _
      linarith [mul_le_mul_of_nonneg_left hδ <| hr v]
    _ ≤ «C» * L * cap ε L := mul_le_mul_of_nonneg_right F hC «W» <| by positivity
    _ = «C» * ε := by field_simp
  rw [← Finset.sum_sdiff <| Finset.union_subset hSV hHV, Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside «S» wf hS, inside H w0 hH]
