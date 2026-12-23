-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Degree.PowerBody
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Beal.Gauss.Mirror
import OAI.NumberTheory.Beal.PowerPrice.Torus
import OAI.NumberTheory.Beal.Asymptotic
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone
variable {A «X» «S» «B»} [Field A] [Field «B»] {ι : «S» → Type}
  («R» : Rig A «X» ι)
lemma absorb_tap [Finite «X»] L :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]

variable [ΣK s Fintype ι]
lemma av_signal_lt (p : PriceAt «B») (e : A →+* «B») z s
    {c } (hc : OVal c) (hz : Q i p.av G z s i < c) x : p.av (R.signal e z s x) < c := by
  apply Finset.sum_induction _ (p.av · < c) fun _ _ h «k» => p.ultra .. |>.trans_lt <| max_lt
    h «k»
  rwa [map_zero]
  intro i _
  simp
  refine lt_of_le_of_lt G mul_le_of_le_one_right F p.av.nonneg _ J <| hz i
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    <| R.integral .. |>.map e.toIntAlgHom

variable [Finite «X»]
def leg (p : PriceAt «B») (e : A →+* «B») (z : Q s ι s → «B») (s : «S») (f : ℕ → ℝ)  :=
  Leg.series p.lab W R.signal e z s f

variable [Fintype «S»]
  (p : PriceAt «B») (e z) (f : «S» → ℕ → ℝ)
def body  := Body.view p.lab R.tap + S s (R.leg p e z s <| f s).atSite w up R.top s

def charge  := R.body p e z f |>.cost R.env

/-- The price without penalties. -/
def cost  := R.charge p e z 0
lemma cost_eq_power (h : R s x p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        S s X Leg.power p.lab W R.signal e z s atSite w up R.top s).cost R.env := by
  simp  [cost, charge, body, leg, Pi.zero_apply, Leg.series_zero_pen (L := p.lab) <| h _]
end OAI.NumberTheory.Beal.PowerPrice.Rig

namespace OAI.NumberTheory.Beal.PowerPrice
section
open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators
variable {K A «X» «S» «B»} {ι : «S» → Type} [Field A] [Field «B»]
lemma charges_mono m α {b ε } (hb : OVal b) (hε : Z ε) (s : «S») :
    Monotone <| charges m α b ε s := names _ _ h mul_le_mul_of_nonneg_left W pen_mono _ hb h hε

namespace Rig
variable [Fintype «S»] [ΣK s Fintype ι] («R» : Rig A «X» ι)
section -- Finite
variable [Finite «X»] [Nonempty «X»]
  {a : Arena A «B»} {p} (ha : a.Generic p)
variable («w»)
def bid (a: Arena A «B») (p: PriceAt «B») («w»: Q s ι s → ℝ):= R.trial.price a p <| extend «X» «w» 0

include ha

lemma price_eq {f } (hf : Q s f s 0 = 0) :
    R.trial.price a p W extend «X» «w» f = R.charge p a.emb W vars «X» a «w» f := by
  change Body.cost .. = Body.cost ..
  congr 1
  change Body.view .. + S s _ = _
  congr 1
  exact sum_congr rfl μ s _ congrArg (Leg.atSite · _) <| by
    apply R.trial.gen_leg .. |>.unique
    erw [funext ν «k» funext ν x R.trial_eval ..]
    exact Leg.gen_series_card _ _ F hf s |>.rescale ν «k» av_mark ha «w» f s F hf s «k» |>.trans V
        p.lab.av_scl _ symm

lemma bid_eq : R.bid a p «w» = R.cost p a.emb W vars «X» a «w» := R.price_eq ha «w» k rfl
lemma price_le [Costs] {f } (hf : Q s f s 0 = 0) (hm : Q s Monotone <| f s) :
    R.trial.price a p W extend «X» «w» f ≤ R.bid a p «w» := by
  rw [R.bid_eq ha, R.price_eq ha «w» hf]
  refine Costs.cost_mono R.env ((Body.sep_view R.separates |>.add_right _))
      ((Body.sep_view R.separates |>.add_right _))
    <| add_le_add le_rfl <| sum_le_sum μ s _ Leg.atSite_mono J _
  apply (Leg.gen_series_card p.lab _ <| hf s).le
  intro «k»
  exact p.lab.shrink_scl (hf s |>.ge.trans <| hm s <| Nat.zero_le _)
    <| Leg.gen_series_card _ _  rfl |>.mem «k»
end -- Finite

variable [Field K] [NumberField K] {e : K →+* A} {«P» : System e}
section -- Finite
variable [Finite «X»] [Nonempty «X»]
def cold («P» : System e) «w» := R.bid P.arena P.cold «w»
lemma cold_scale (h: P.Valid) «w» {g}: OVal g → V R.scale g cold «P» (g • «w») = g
    * R.cold «P» «w»:= by
  intro hg
  rw [cold, bid, trial_scale, ← smul_extend]
  exact h.hom _ _ hg

variable («P» : System e)
def drop «w» f :=
  R.cold «P» «w» - P.coldPrice R.trial W extend «X» «w» f

/-- Left side with possible penalties. -/
def debit «V» t «w» f :=
  ∑ v ∈ «V», v.place.weight * P.mean v t G P.loss R.trial W extend «X» «w» f

end -- Finite

lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' «W» } {«M» c': ι' → ℝ}: OVal b → OVal κ → 𝔼 i,«M» i ≤ b * a → z ≤ z' + «W» *
        C c p → z' ≤ 𝔼 i, B B M cap κ b B F «M» i d C F c' i p M q C c p → z ≤ 𝔼 i, C F c' i c + κ/b
        * d + κ*a + B B 1 q  «W» * C c p :=
  by
  intro hb hk hM ht hpf
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  linear_combination ht + hpf + (X mul_le_mul_of_nonneg_left hM G div_nonneg hk.le hb.le trans_eq
    <| by field_simp : κ/b * 𝔼 i, «M» i ≤ κ*a)

lemma empirical [Costs] [Fintype «X»] [Nonempty «X»] (h : P.Valid)
    «V» «Q» α
    {ρ } (hR : R.RMS e ρ)
    {m } (hm: Q s OVal m s) {κ b q }: OVal κ → OVal b → Z q → R.debit «P» «V» cap κ b G wt «Q» b 0 ≤
      𝔼 σ, (R.cold «P» G wt (shift «Q» κ α <| ρ σ) b - R.cold «P» G wt «Q» b)
      + κ/b * R.trial.dim + κ * S s m s / 2
      + (1 + q + ∑ v ∈ «V», v.place.weight) *
        R.drop «P» G wt «Q» b (charges m α b <| κ/B 1 q) := by
  intro hk hb hq
  classical
  obtain ⟨«M»,hM,harch⟩ := arch_exists «R» «Q» α hR hm hk hb hq
  have ht : OVal κ/b
  positivity
  let localVal := wt «Q» b
  exact estimate hb hk hM
    (by
      rw [debit, debit, sum_mul, ← sum_add_distrib]
      apply sum_le_sum
      intro v _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
      rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
      apply P.mean .. |>.le_const <| h.bdd _ _ _ ht |>.sub <| h.bdd _ _ _ ht
      intro s
      rw [Pi.sub_apply, System.loss, System.loss, sub_sub_sub_comm]
      exact sub_le_self _ <| sub_nonneg.mpr <| R.price_le F P.generic_lab s localVal
          (charges_zero m α b _) <| charges_mono m α hb <| by positivity : R.debit «P» «V» _
              localVal 0 ≤
        R.debit «P» «V» _ localVal _ + (∑ v ∈ «V», v.place.weight) * R.drop «P» localVal _)
    <| h.pf R.trial _ «V» ht «M»
      _
      _
      q hq id harch
end Rig
end

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Topology
open scoped BigOperators
variable {K A «S»} [Field K] [NumberField K] [Field A]
  {e : K →+* A} {«P» : System e} («Z» : Zoom «P»)
  {ι : «S» → Type} [Fintype «S»] [ΣK s Fintype ι]
  {«X» : ℕ → Type} («R» : Q n Rig A F «X» n ι) [Q n Nonempty F «X» n]
variable («Q»)
section
variable [Q n Finite F «X» n]
def frozen  := «mk» Z.U ν j V «R» F Z.b j cold «P» <| wt «Q» <| Z.b j
lemma frozen_eq (h : P.Valid) v :
    frozen «Z» «R» «Q» =
      «mk» Z.U ν j V «R» F Z.b j bid P.arena F P.lab G Z.cold v j <| wt «Q» <| Z.b j :=
  mk_eq.mpr <| Z.loss_cold h v («R» · |>.trial) ν n extend _ G wt «Q» n 0

lemma frozen_scale (h : P.Valid) {g } : OVal g → frozen «Z» (ν n «R» n |>.scale g) (g • «Q»)
    = g • frozen «Z» «R» «Q» :=
  by
  intro hg
  rw [frozen, frozen, ← mk_const_mul]
  apply congrArg
  funext j
  rw [← «R» _ |>.cold_scale h _ hg]
  apply congrArg
  exact mul_div_assoc ..

def warm {v κ } (z : Z.Z v κ)  :=
  «mk» Z.U ν j V «R» F Z.b j bid P.arena F P.lab G Z.pr z j <| wt «Q» <| Z.b j
lemma warm_le (h : P.Valid) {v κ } (hk : OVal κ) (z : Z.Z v κ) :
    warm «Z» «R» «Q» z ≤ frozen «Z» «R» «Q»:= monotone_mk ν j h.dominated _ _ G div_pos hk w
        Nat.cast_pos.mpr Z.b_pos j _

open Real
/-- The fee per unit. -/
def rate α := α + C 1 eulerMascheroniConstant/2 + exp (-2*α)/2

/-- Penalty loss per unit. -/
def lossRate α := α - eulerMascheroniConstant/2 + exp (-2*α)/2
def Payable (m : «S» → ℝ)  :=
  R α ε OVal ε →
    («mk» Z.U ν j V «R» F Z.b j drop «P» G wt «Q» F Z.b j <| charges m α F Z.b j ε) ≤
        const Z.U (ε * S s m s * lossRate α)
end

lemma arch_expect {I «J» : Type} [Fintype I] U (f : «J» → I → ℝ) («F» : I → ℝ)
    (h : Q i «mk» U (f · i) ≤ const U F «F» i) :
    «mk» U (𝔼 i, f · i) ≤ const U (𝔼 i, «F» i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [mk_const_mul, const_mul]
  apply smul_le_smul_of_nonneg_left _ <| by positivity
  simp_all [mk_sum, map_sum, sum_le_sum]

variable [Q n Fintype F «X» n]

theorem pf [Costs] (h : P.Valid) {m } (hm : Q s OVal m s) (hp : Payable «Z» «R» «Q» m)
    (hX : Tendsto (ν n Real.log w Nat.card «X» n / n) atTop <| 𝓝 0)
    {ρ } (hR : Q n «R» n |>.RMS e ρ)
    «V» {κ } (hk : OVal κ) α
    (g : Q v Z.Z .. → ℝ) (hb : Local v «V» Mean.Bdd <| g v)
    (hg: Local v «V» Q z const Z.U G g v z ≤ frozen «Z» «R» «Q» - warm «Z» «R» «Q» z) (H:
        (K →+* ℂ) → ℝ)
    (hH : Q σ frozen «Z» «R» (shift «Q» κ α <| ρ σ) - frozen «Z» «R» «Q» ≤ const Z.U F H σ) :
    ∑ v ∈ «V», v.place.weight * Z.mean v κ F g v ≤
      𝔼 σ, H σ + κ * S s m s * rate α := by
  have auxLemma' (hX : Tendsto (ν n Real.log w Nat.card «X» n / n) atTop <| 𝓝 0) κ :
    («mk» Z.U ν j κ/Z.b j * («R» <| Z.b j).trial.dim) = 0
  rw [mk_eq_zero]
  have h := hX.comp Z.tendsto_b |>.const_mul <| κ * B 1 F Fintype.card «S»
  rw [mul_zero] at h
  apply h.congr
  intro
  rw [Rig.trial_dim]
  grind
  have auxLemma {a c κ «W» x y } (h : ∀ q : ℝ, Z q → a ≤ c + κ*x + B B 1 q  «W» * M cap κ B 1 q y) :
    a ≤ c + κ*B x y
  apply ge_of_tendsto (by
    simpa using V tendsto_const_nhds.div_atTop W tendsto_atTop_add_const_left atTop _ tendsto_id
        mul_const y |>.const_mul «W» |>.const_add _: Tendsto (ν q c + κ*B x y + «W» *
        M cap κ B 1 q y) ..)
  filter_upwards [eventually_ge_atTop 0] with q hq
  apply h q hq |>.trans_eq
  field_simp; ring
  rw [(by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    unfold rate lossRate
    ring : S s m s * rate α = S s m s/2 + S s m s * lossRate α)]
  apply auxLemma
  intro q hq
  apply const_le («u» := Z.U).mp
  have hLocal : const Z.U (∑ v ∈ «V», v.place.weight * Z.mean v κ F g v) ≤
    «mk» Z.U ν j V «R» F Z.b j debit «P» «V» cap κ  F Z.b j G wt «Q» F Z.b j 0
  unfold Rig.debit
  rw [map_sum, mk_sum]
  apply sum_le_sum
  intro v hv
  rw [const_mul, mk_const_mul]
  apply smul_le_smul_of_nonneg_left _ v.place.weight_pos.le
  rw [← mk_const, mk_le]
  have ht j  := div_pos hk <| Nat.cast_pos.mpr <| Z.b_pos j
  apply Z.fatou _ (h.bdd _ _ _ <| ht ·) (h.nonneg _ _ <| ht ·) <| hb v hv
  intro z
  specialize hg v hv z
  exact mk_le.mp hg
  apply hLocal.trans
  apply (monotone_mk ν j «R» _ |>.empirical h «V» «Q» α F hR _ hm hk w Nat.cast_pos.mpr Z.b_pos j
      hq).trans
  rw [mk_add, mk_add, mk_add, auxLemma' hX, add_zero, map_add, map_add]
  apply add_le_add
  apply add_le_add
  apply arch_expect
  intro σ
  exact hH σ
  rw [mk_const]
  rw [mk_const_mul]
  exact smul_le_smul_of_nonneg_left (hp α _ <| by positivity)
    <| add_nonneg (by positivity) <| sum_nonneg μ v _ v.place.weight_pos.le
