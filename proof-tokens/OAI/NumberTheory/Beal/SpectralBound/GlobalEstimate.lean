-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance
import OAI.NumberTheory.Beal.SpectralBound.PrimeErrors
import OAI.NumberTheory.Beal.Calibration.Fee
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K} [Field K] [NumberField K] {s : Input K} {q A}
  [Fintype A] («S» : State s q A)

/-- Neutral signals with common increment t. -/
def signals (t : ℝ) : NeutralSubstitution.Signals K S.P.env <| A × Fin q where
  cut := S.P.angle.cut
  y j x i := S.X j x <| .inr i
  typed _ := S.P.typed _
  t j := S.d j.1 + t

section
variable (U : ℝ)
def lockTest :=
  S j S i S.ask (ν x cipherVal s G S.X j x i) B F S.d j.1 U +
  S j S i S.ask (S.Z j · i) F S.d j.1

/-- Test with markers, cipher and Z. -/
def neutralTest := S.marks + S.lockTest U
end

/-- With exact flag taps on X. -/
def flagTest (U t : ℝ) (v : FinPlace K)  :=
  S.neutralTest U + V S.signals t flagTaps F s.flag v

/-- Archive: only old markers and basal taps. -/
def archive  := S.oldMarks + S.taps .idle

/-- Archive with reserve. -/
def archivePlus (m : ℕ) (H : ℝ)  := S.archive + S.reserve .idle m H
theorem neutralTest_add U t c :
    S.neutralTest U + V S.signals t taps c = S.pureTest U C t c := by
  rw [neutralTest, add_assoc]
  congr
  rw [lockTest, add_right_comm, taps_eq, NeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero, ← add_sub_assoc]
  rfl

theorem flagTaps_eq U t v :
    V S.signals t flagTaps F s.flag v =
      S j S i S.ask (ν x flagVal s v G S.X j x i)
        (S.d j.1 + flagH s U t v F .inr i) := by
  refine Finset.sum_congr rfl μ j _ Finset.sum_congr rfl μ i _ J
  simp only [flagVal, zsmul_eq_mul]
  apply congrArg _
  fin_cases i <;> simp [signals, flagH] <;> ring

theorem lockTest_taps U : S.lockTest U |>.Taps := by simp [lockTest, ask, Test.Taps]
theorem neutralTest_pure U : S.neutralTest U |>.Pure :=
  Test.all_add .. |>.mpr mk S.marks_pure S.lockTest_taps U |>.pure
theorem fee_neutralTest U : V S.neutralTest U «fee» = S.marks.fee := by
  rw [neutralTest, map_add, S.lockTest_taps U |>.«fee», add_zero]

theorem archive_pure : S.archive.Pure :=
  Test.all_add .. |>.mpr mk S.oldMarks_pure S.taps_taps _ |>.pure
theorem archivePlus_pure m H : S.archivePlus m H |>.Pure :=
  Test.all_add .. |>.mpr mk S.archive_pure S.reserve_taps _ _ _ |>.pure
theorem fee_archivePlus m H : X S.archivePlus m H «fee» = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, S.taps_taps _ |>.«fee»,
    S.reserve_taps _ _ _ |>.«fee», add_zero, add_zero]

section Splice
open Cone
/-- Take X-side from the first assignment and Z-side from the second. -/
def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x _
  | (a, .inr i) => y _

omit [Fintype A] in
@[simp] theorem splice_splice x y : S.splice G S.splice x y G S.splice y x = x := by
  funext mk a i
  cases i <;> rfl

/-- Swap Z-sides between paired assignments. -/
def swapZ : Equiv.Perm <| S.P.Assign × S.P.Assign where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem splice_rel {I x x' y y' } : S.P.env.rel I x x' → S.P.env.rel I y y' → S.P.env.rel I
    G S.splice x y G S.splice x' y' :=
  by
  rintro _ _ ⟨a, i|i⟩
  tauto
  tauto

theorem swapZ_isIso : S.P.env.prod S.P.env |>.IsIso F S.P.env.prod S.P.env S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => mk G S.splice_rel h.1 h.2 S.splice_rel h.2 h.1
end Splice
end OAI.NumberTheory.Beal.Calibration.State

namespace OAI.NumberTheory.Beal.SpectralBound
section
open WindowPrice Spectral Calibration NumberField Real OAI.NumberTheory.Transcendence.Arith
variable {K} [Field K] [NumberField K]
/-- Off the distinguished set there is no contribution to the spectral bound,
and no ramification. -/
structure Covers (s : Input K) (small : Finset _)  where
  flag v : v ∉ small → V s.flag v Null
  delta v : v ∉ small → s.δ v = 0
  disc v : v ∉ small → v.abv F discr K = 1

/-- Fixed setup for small-place estimates. -/
structure Scene s where
  small : Finset <| FinPlace K
  covers : Covers s small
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
  loss : FinPlace K → ℝ
  /-- Required modulus -/
  «M» : ℕ
  M_pos : OVal «M»

variable {s : Input K}
def Scene.gain (z : Scene s) (v : FinPlace K)  :=
  Module.finrank ℚ K *
    (2 * s.band.len * z.t + V s.flag v psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * log w v.abv discr K -
    4 * z.loss v

variable {q A}
/-- Conditions on a snapshot to record comparisons. -/
structure Ready (z : Scene s) («S» : State s q A) m H  where
  q_pos : OVal q
  m_pos : OVal m
  dvd : z.M ∣ m
  basal x : Z S.d x
  top x : 4 * B F S.d x z.U ≤ S.top
  ceil x : S.d x + z.U ≤ H
  len x a : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

variable [Fintype A]
section
variable («S» : State s q A) (l : ℝ)
/-- Either marker budget or a slight overestimate, allowing the band enlargement. -/
def capAt :=
  2 * B s.band.len M 3 S.P.angle.η * l *
    B M w Fintype.card Letter s.m S.h G Module.finrank ℚ K

def shallow := S.marks.scale <| l / S.top
end

/-- Exact comparison record on a snapshot. -/
structure Record (z : Scene s) («S» : State s q A) m H
    «C» («W» : FinPlace K → TestPrice K)  where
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
    S.cost F «W» v B S.marks «T» ≤ S.cost F «W» v G shallow «S» l +
      C 1 cap l S.top * S.cost «C» B S.marks «T» + l / S.top * S.cost «C» «T»
  near v : v ∈ z.small →
    S.cost F «W» v G shallow «S» z.low ≤ capAt «S» z.low - 4 * z.loss v
  far v : v ∉ z.small →
    S.cost F «W» v G shallow «S» G Echo.depth s.band v.resPrime ≤
      capAt «S» G Echo.depth s.band v.resPrime - S.rebate v.resPrime
  exchange v : v ∈ z.small →
    S.cost F «W» v W S.flagTest z.U z.t v +
      S.cost F «W» v G S.archivePlus m H - S.resCost .idle m H + z.gain v ≤
    S.cost F «W» v W S.mixTest z.U z.t v + S.cost F «W» v S.archive

/-- Ability to record the comparisons, for suitable setup. -/
def Source (s : Input K) («C» : TestPrice K)  :=
  E z ∀ {q A } [Fintype A] [Nonempty A] («S» : State s q A) m H,
      Ready z «S» m H → E «W» Record z «S» m H «C» «W»
end

section
open WindowPrice Spectral Calibration Weighted
  NumberField Real OAI.NumberTheory.Transcendence.Arith Filter
variable {K : Type} [Field K] [NumberField K] {s : Input K}

section
variable (z : Scene s)
def Scene.t_pos := s.band.width_pos.trans z.width_lt
theorem Scene.U_pos : OVal z.U := z.t_pos.trans z.t_lt
end

variable {z : Scene s} {q : ℕ} {A : Type} {«S» : State s q A} {m : ℕ} {H : ℝ}
theorem Ready.top_pos (h : Ready z «S» m H) : OVal S.top := z.low_pos.trans_le h.low_le
theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z «S» m H) : OVal S.denom :=
  S.denom_pos h.q_pos

variable (s)
section
variable (v : FinPlace K)
/-- Local contribution to target spectral inequality. -/
def summand :=
  V s.flag v psi s.band + 2 * s.band.width * s.δ v - V s.flag v «w» * s.S v

/-- Charged contribution. -/
def charge :=
  Module.finrank ℚ K * summand s v -
    2 * s.band.width * log w v.abv discr K
end

def targetL  :=
  Module.finrank ℚ K * wsum F summand s +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

def targetR  :=
  Module.finrank ℚ K * M s.band.width B B s.j M 2 s.band.len M 4 F theta s.band +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  rw [targetL, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ <| Nat.cast_pos.mpr Module.finrank_pos]
  rfl

end

section
open Calibration Spectral Cone ProbeCalculus
  NumberField OAI.NumberTheory.Transcendence.Arith Filter
variable {K} [Field K] [NumberField K] (s : Input K)
section
variable (v : FinPlace K)
def LeafReady (l loss : ℝ)  :=
  ∀ {κ} (L : ScaledModel v κ) hk I,
    Nonempty <| L.LeafPack hk s I l loss

def HasOverlap (t U loss : ℝ) («M» : ℕ)  :=
  ∀ {κ} (L : ScaledModel v κ) hk
    m [NeZero m] (_ : «M» ∣ m) c d (_ : Z d),
    Nonempty <| L.FlagOverlap hk s c d t U loss m
end

structure Prepared {s : Input K} (z : Scene s)  where
  leaf v : v ∈ z.small → LeafReady s v z.low F z.loss v
  flagOverlap v : v ∈ z.small → HasOverlap s v z.t z.U F z.loss v z.M

theorem exists_prepared [IsGalois ℚ K] [JetAPI K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨«S», hS⟩ : E small Covers s small
  let «P» v := V s.flag v Null ∧ s.δ v = 0 ∧ v.abv F discr K = 1
  have he : tail v cofinite «P» v :=
    eventually_cofinite.mpr s.finite |>.and
      <| eventually_cofinite.mpr s.finite_δ |>.and
      <| Place.eventually_iff_fin.mp <| Place.eventually_one <| by exact_mod_cast discr_ne_zero K
  let small := eventually_cofinite.mp he |>.toFinset
  have h v : v ∉ small → «P» v
  simp [small]
  use small
  constructor
  grind
  grind
  grind
  obtain ⟨b,hb⟩ := s.exists_bound_w
  obtain ⟨t,hwt,hbt⟩ := (eventually_gt_atTop s.band.width |>.and <| eventually_gt_atTop <|
    b/2).exists
  have ht v : V s.flag v «w» / 2 < t
  linarith [hb v]
  choose loss _ leaf flagOverlap using ν v JetAPI.flagOverlap s v t V ht v le
  obtain ⟨l,hlpos,hleaf⟩ := (eventually_gt_atTop 0 |>.and <| S.eventually_all.mpr μ v _ leaf
    v).exists
  obtain ⟨U,hU',htu,hu⟩ := ((S.eventually_all.mpr μ v _ flagOverlap v).and <|
    w V eventually_gt_atTop t and eventually_gt_atTop B t cap b 2).exists
  choose! q hq hp using hU'
  use .«mk» «S» hS t U hwt htu ht ν v by linarith [hb v] l hlpos loss _ <| Finset.prod_pos hq,
    hleaf
  exact fun v hv κ L hk m _ dvd => hp v hv L hk m <| Finset.dvd_prod_of_mem q hv |>.trans dvd
end

open WindowPrice Calibration Spectral Weighted
  NumberField Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K} [Field K] [NumberField K] {s : Input K}
  {q A} [Fintype A] (z : Scene s) («S» : State s q A)

def Scene.change (v : FinPlace K)  :=
  Module.finrank ℚ K * B M M 2 s.band.len z.t M V s.flag v «w» F s.S v
theorem Scene.charge_eq v : charge s v = z.gain v + 4 * z.loss v - z.change v := by
  unfold charge summand gain change
  ring

/-- Old-slot bill. -/
def backlog  := 4 * s.band.width * s.band.len * S.h

/-- Depth-proportional slack required in recession. -/
def margin (g : Rate)  :=
  6 * S.P.angle.η * B M w Fintype.card Letter s.m S.h G Module.finrank ℚ K +
    g.r 40000 / S.top

/-- Final fixed cost of errors, in units of ε. -/
def Scene.penalty  :=
  2 + 4 * Module.finrank ℚ K * s.band.width + 1 +
    ∑ v ∈ z.small, u M 3 v.place.weight

/-- Bounds on error terms and net ability to pay backlog. -/
structure Balanced g ε  where
  oldFee : S.κ * S.oldMarks.fee / S.denom ≤ ε
  «fee» : S.κ * S.marks.fee / S.denom ≤
    4 * Module.finrank ℚ K * s.band.width *
      B S.width (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε) + ε
  low v : v ∈ z.small →
    margin «S» g * z.low - z.low / S.top * B F z.change v ε ≤ ε
  solvency : E «P» Disjoint z.small G overPrimes K «P» ∧
    backlog «S» - ε ≤ ∑ p ∈ «P», (S.rebate p - margin «S» g * Echo.depth s.band p)

structure Settled (g : Rate) ε m «C»
    «W»  where
  ready : Ready z «S» m <| g.r 500000
  record : Record z «S» m F g.r 500000 «C» «W»
  good : S.Good «C» z.U z.t z.small g ε m
  balanced : Balanced z «S» g ε

namespace Settled
variable {z «S» g ε m «C» «W»}
  (h : Settled z «S» g ε m «C» «W»)
include h
/-- Recede from shallow marker depth to full depth with move taps. -/
theorem recede v «T» (ht : T.Taps) {anchor change }
    (moved : S.cost «C» B S.marks «T» ≤ anchor + change)
    (bare : S.cost «C» «T» ≤ anchor - S.budget + g.r 40000) {l saving } : Z l → l ≤ S.top → S.cost
        F «W» v G shallow «S» l ≤ capAt «S» l - saving →
            saving - change - C M G margin «S» g l M cap l S.top change ≤
      anchor - S.cost F «W» v B S.marks «T» := by
  intro hn hl shallow_bound
  rw [(by
    unfold margin capAt State.budget
    grind : margin «S» g * l = capAt «S» l + l / S.top * C F g.r 40000 S.budget)]
  have r := h.record.recession v «T» ht l hn hl
  have hr0 := div_nonneg hn h.ready.top_pos.le
  have hr1 := sub_nonneg.mpr <| div_le_one h.ready.top_pos |>.mpr hl
  nlinarith

theorem bound : targetL s ≤ targetR s + z.penalty * ε := by
  let localVal := S.pureTest z.U z.t
  let localVal' := S.cost «C» localVal
  have auxLemma' v (hv : v ∉ z.small) :
    S.rebate v.resPrime - margin «S» g * Echo.depth s.band v.resPrime ≤
      localVal' - S.cost F «W» v localVal
  simpa   using!
  h.recede v _ F S.taps_taps _ (change := 0) (by simp; rfl) h.good.pureBare
    (Echo.depth_pos ..).le (Echo.depth_le .. |>.trans h.ready.far_le) <| h.record.far v hv
  have auxLemma v : v ∈ z.small → v.place.weight * charge s v - u M 3 v.place.weight * ε ≤
    v.place.weight *
      C localVal' G S.cost F «W» v W S.flagTest z.U z.t v
  intro hv
  have hw := v.place.weight_pos
  rw [z.charge_eq]
  linear_combination (norm := (grind [le_of_eq, State.archivePlus, State.archive]))
    V h.record.archivePlus v trans h.balanced.oldFee + v.place.weight *
    (h.good.sharp + h.record.archive v + h.record.exchange v hv + (by
      apply le_trans _ <| h.recede v _ F S.taps_taps _ (by
        rw [← add_assoc]
        exact h.good.mixed v hv : S.cost .. ≤ S.cost .. + B F z.change v ε) G h.good.mixedBare v hv
          z.low_pos.le h.ready.low_le <| h.record.near v hv
      linear_combination h.balanced.low v hv : 4 * z.loss v - z.change v - 2*ε ≤
        localVal' - S.cost F «W» v W S.mixTest z.U z.t v))
  obtain ⟨«P»,hd,hb⟩ := h.balanced.solvency
  have small := Finset.sum_le_sum auxLemma
  rw [Finset.sum_sub_distrib, (by
    have hs v (hv : v ∉ z.small) : summand s v = 0
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
    exact ((by
      have hLocal : Total (fun v : FinPlace K => log <| v.abv <| discr K)
        <| -(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)
      rw [OAI.NumberTheory.ABC.logRootDiscriminant,
        mul_div_cancel₀ _ <| Nat.cast_ne_zero.mpr Module.finrank_pos.ne']
      simpa using total_log T F discr K K
      simpa   using!
        (total_wsum' <| z.small.finite_toSet.eventually_cofinite_notMem.mono
            <| by omega).mul _ |>.sub
          <| hLocal.mul _ : Total ..).eq_sum z.small μ v hv by simp [charge, hs v hv,
            z.covers.disc v hv]).symm : ∑ v ∈ z.small, v.place.weight * charge s v
                = targetL s), ← Finset.sum_mul] at small
  unfold Scene.penalty
  linear_combination (add_le_add small <| by
    apply hb.trans
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum μ v hv mul_le_mul_of_nonneg_left G auxLemma' v J v.place.weight_pos.le
    exact (Finset.disjoint_left.mp hd · hv)).trans <| h.record.neutral _ hd |>.trans
      (by
        have hc := h.good.pure
        unfold State.b at hc
        unfold targetR backlog
        linear_combination hc + h.balanced.fee : S.cost «C» G S.pureTest z.U C z.t s.band.width -
            localVal' + S.κ * S.marks.fee / S.denom ≤
          targetR s + backlog «S» + B 2 M M 4 G Module.finrank ℚ K s.band.width * ε)
end Settled

theorem eventually_margin (s : Input K) :
    tail g atTop ∀ {q A } [Fintype A] [Nonempty A]
      («S» : State s q A) {ε }, S.Regular g ε →
        margin «S» g ∈ Set.Icc 0 (g.r <| -150000) := by
  filter_upwards [Rate.big_n <| Fintype.card <| Letter s.m,
    Rate.big_n <| Module.finrank ℚ K] with g hcard hrank q A _ _ «S» ε hr
  unfold margin
  constructor <;> rates [hr.top, hr.eta, S.h_nonneg, hr.h_le]

/-- Logarithmic resonance range. -/
def rangeOf (g : Rate) := Echo.primes F g.r 48000 <| g.r 71000

variable [IsGalois ℚ K]
theorem eventually_balanced : PrimeEstimate.Result → tail g atTop ∀ {q A } [Fintype A]
    [Nonempty A]
      («S» : State s q A) {ε }, ε ∈ Set.Icc (g.r <| -1) 1 → S.Regular g ε →
        Balanced z «S» g ε := by
  intro hp
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, (z.small.eventually_all.mpr μ v _ Rate.big_r _ :
      tail g atTop Local v z.small |z.change v| ≤ g.r 1), (by
        simp only [Finset.disjoint_left, mem_overPrimes]
        apply z.small.eventually_all.mpr
        intro v _
        filter_upwards [Rate.big_r _] with g h hv
        apply not_lt.mpr <| (Echo.mem_primes.mp hv).1.trans h
        rates : tail g atTop Disjoint z.small <| overPrimes K <| rangeOf g),
    (by
      filter_upwards [(by
        obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
        filter_upwards [(Rate.tendsto_atTop («k» := 48000) <| by decide).eventually h,
          Rate.small hc] with g hg hc'
        have : g.r 24000 ≤ √ F g.r 48000
        apply le_sqrt_of_sq_le
        rates
        exact hg _ <| (g.exp_le_r <| by rates).trans <| by rates : ∀ᶠ g : Rate in atTop, Echo.Clear
            F g.r 48000 <| g.r <| -1000000), eventually_margin s, Rate.both s.band.pos,
        Rate.big_r <| log s.band.hi, Rate.big_r _,
        Rate.big_r s.band.len, Rate.both s.band.width_pos] with
        g hc hm hlo hhi hlog hlen hw q A _ _ «S» ε hε hr
      have hm' := hm «S» hr
      have hd := hc.sum_depth s.band («w» := g.r 71000) <| by rates
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
      linear_combination hr.sum_rebate hc («w» := g.r 71000) (by rates) (by
        apply add_le_add G add_le_add le_rfl hlog hlen |>.trans
        rates) + (by
        rates [hr.h_le] :
          4 * s.band.width * g.r (-1000000) * S.h +
            margin «S» g * ∑ p ∈ Echo.primes F g.r 48000 <| g.r 71000, Echo.depth s.band p ≤ ε) :
                tail g atTop ∀ {q A } [Fintype A] [Nonempty A]
        («S» : State s q A) {ε }, g.r (-1) ≤ ε → S.Regular g ε →
          backlog «S» - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin «S» g
              * Echo.depth s.band p))] with g hold hfee hm hlow hc hd hs q A _ _ «S» ε hε hr
  exact ⟨hold «S» hr hε.2 |>.trans <| by rates,
      hfee «S» hr hε.2 |>.trans <| by gcongr; rates,
      by
        intro v hv
        rates [hm «S» hr, hr.top, hc v hv],
      _, hd, hs «S» hε.1 hr⟩

theorem bound (hp : PrimeEstimate.Result) {«C» } : Source s «C» → Calibrated s «C» → s.Bound := by
  rintro ⟨z,hz⟩ hcold
  rw [bound_iff]
  apply ge_of_tendsto <| by
    simpa using tendsto_const_nhds  |>.add
      <| (Rate.tendsto_zero («k» := -500) <| by decide).const_mul z.penalty
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  have hLocal : tail g atTop ∀ {q } {A } [Fintype A]
    («S» : State s q A) {ε }, S.Regular g ε →
      ∀ {m }, OVal m → z.M ∣ m → Ready z «S» m F g.r 500000
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r <| 2 / s.band.lo] with
    g hU hlow hfar q A _ «S» ε hr m hm hM
  constructor
  rates [hr.q_lo]
  assumption
  assumption
  exact (hr.d_bounds · |>.1)
  intro x
  rates [hr.d_bounds x, hr.top]
  intro x
  rates [hr.d_bounds x]
  exact hr.len
  rates [hr.top]
  rates [hr.top]
  obtain ⟨g, ⟨q,A,_,_,«S»,m,hm,hM,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and <| V Rate.small F r.r_pos _ and
      <| hLocal.and <| eventually_balanced z hp).exists
  have hready := hrdy «S» hgood.toRegular hm hM
  obtain ⟨«W»,hrecord⟩ := hz «S» m _ hready
  exact (.«mk» hready hrecord hgood <| hbal «S» ⟨hε, by rates ⟩ hgood.toRegular : Settled ..).bound
