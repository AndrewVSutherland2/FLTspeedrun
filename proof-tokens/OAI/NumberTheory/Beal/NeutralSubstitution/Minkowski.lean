-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K} [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)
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
def Contains (x : Row K)  :=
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
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
    Fin.mk_one, c] <;> grind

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
  simp [Fin.sum_univ_two, a, mul_smul]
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
lemma minkowski (A : Set _) : A.Finite → E «C» ∀ («F» : FinPlace K → Box K),
      (tail v cofinite «F» v = std) →
      (Q v «F» v |>.UnitDet v) →
      (∀ v ∉ A, V «F» v Exact v) →
      ∀ {r m}, HasMean r m →
        (Q v r F .fin v ≤ V «F» v vol) → (Q v r F .inf v ≤ 0) →
        E x x ≠ 0 ∧ (Q v «F» v |>.Contains v x) ∧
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
