-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Bose.Gauss
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowProtocol.Transmit
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter Topology
open scoped BigOperators
variable {K} [Field K] [NumberField K]
variable {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»]
  {e : K →+* «F»} {«S» : System e} («Z» : Zoom «S»)
  {«X»} [Finite «X»] [Nonempty «X»] {A : Env «X»}
  {«J» D} [Fintype «J»] [Fintype D] {N} («P» : Mux K A «J» D N)
variable {v κ h} [Costs] [Bose] [Profiles]
lemma net e (L : ScaledModel v κ) (a : Arena «F» L.B)
    (he : a.emb.comp e = L.emb) (ha : Q «k» a.Generic V L.lab «k» toPriceAt)
    b (hb : ∃ g > 0, Q «k» L.b «k» = g * b «k») (hh : OVal h) δ :
    Tracks (ν «T» P.bid h δ 0 true e L a b «T» - P.bid h δ 0 false e L a b «T»)
      <| P.cost L δ := by
  intro ε hε
  filter_upwards [P.near_bid e v κ hh δ 0 <| half_pos hε] with «T» ht
  simpa
    using ht true L b hb a he ha |>.diff <| ht false L b hb a he ha

lemma covary e (L : ScaledModel v κ) (a : Arena «F» L.B)
    (he : a.emb.comp e = L.emb) (ha : Q «k» a.Generic V L.lab «k» toPriceAt)
    δ {g } hg :
    P.cost G L.scale g hg δ = g⁻¹ * (P.scale g g⁻¹ <| inv_pos.mpr hg).cost L δ := by
  apply net «P» e Res L.scale F a.scale g he (ν «k» ha «k» |>.scale hg)
    L.b ⟨g, hg, k rfl⟩ one_pos δ |>.eq <| net _ e L a he ha
      L.b ⟨1, one_pos, k one_mul _ |>.symm⟩ G mul_pos hg one_pos δ |>.smul
        <| inv_pos.mpr hg
  intro
  rw [Mux.bid_scale, Mux.bid_scale, smul_sub]
  rfl

variable (hs : S.Valid)
include hs
lemma ice_net v (hh : OVal h) δ :
    Tracks (ν «T» P.frozen h δ 0 true «Z» «T» - P.frozen h δ 0 false «Z» «T»)
      <| P.cost F Z.coldLab v δ := by
  rw [P.frozen_eq _ _ _ _ _ hs v, P.frozen_eq _ _ _ _ _ hs v]
  exact net «P» e F Z.coldLab v S.arena rfl (ν «k» S.generic_lab _)
    _ ⟨1, one_pos, k one_mul _ |>.symm⟩ hh δ

lemma homogeneous v {g } : OVal g → (P.scale g 1 one_pos).cost F Z.coldLab v 0 = g * P.cost
    F Z.coldLab v 0 :=
  by
  intro hg
  apply ice_net «Z» _ hs v G mul_pos hg one_pos 0 |>.eq <| ice_net «Z» «P» hs v one_pos 0 |>.smul hg
  intro
  rw [smul_sub, ← P.frozen_scale _ _ _ _ _ hs hg, ← P.frozen_scale _ _ _ _ _ hs hg,
    smul_zero, smul_zero]

/-- Baseline in a particular cold laboratory. -/
def bench : FinPlace K → ℝ → Asymptotic Z.U :=
  μ v «T» P.baseline 1 «T» F Z.coldLab v (Z.b ·)
lemma ice v δ β :
    Tracks (ν «T» P.frozen 1 δ β true «Z» «T» - bench «Z» «P» v «T»)
      <| P.cost F Z.coldLab v δ - P.correction v 0 β := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [P.near_bid e v 0 one_pos δ β hε] with «T» ht
  exact ht true F Z.coldLab v _
    ⟨1, one_pos, k one_mul _ |>.symm⟩ S.arena rfl ν «k» S.generic_lab _

lemma ice₀ v δ :
    Tracks (ν «T» P.frozen 1 δ 0 true «Z» «T» - bench «Z» «P» v «T»)
      <| P.cost F Z.coldLab v δ := by simpa [Mux.correction] using ice «Z» «P» hs v δ 0

variable [UnivBose]
lemma melt v₀ v hk δ {ε } : OVal ε → tail «T» atTop ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true «Z» z «T» - bench «Z» «P» v₀ «T»)
        (P.cost G Z.thermalLab hk z δ - P.dues κ v) ε := by
  intro hε
  filter_upwards [P.near_bid e v κ one_pos δ 0 hε] with «T» ht z
  have hb : bench .. = P.baseline 1 «T» Res Z.thermalLab _ :=
    congrArg F Asymptotic.mk Z.U <| funext ν «k» congrArg (ν «μ» P.baseCost 1 «T» _ 0 ν I «μ» I
        <| Z.b «k»)
        <| UnivBose.μ_eq hs F Z.t_pos «k» G div_pos hk F Z.b_pos_real «k»
          G Z.cold v₀ «k» G Z.pr z «k» F V Z.coldLab v₀ lab «k» F X Z.thermalLab hk z lab «k» rfl
              rfl
  have hc : P.correction v κ 0 = P.dues κ v := by simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, hb]
  exact ht true G Z.thermalLab hk z (ν «k» Z.b «k»)
    ⟨1, one_pos, k V one_mul _ symm⟩ S.arena rfl (ν «k» S.generic_lab G Z.pr z «k»)

lemma dominance v₀ (hd : Q i V P.win i d = 1)
    hk (z : Z.Z v κ) δ :
    P.cost G Z.thermalLab hk z δ ≤ P.cost F Z.coldLab v₀ δ := by
  have ht : Tracks .. :=
    μ _ hε melt «Z» «P» hs v₀ v hk δ hε |>.mono μ _ h h z
  rw [show P.dues .. = 0 by simp [Mux.dues, hd], sub_zero] at ht
  exact ht.le (ice₀ «Z» «P» hs v₀ δ) ν «T» sub_le_sub (PowerPrice.warm_le «Z» _ _ hs hk z) le_rfl

variable [Degree.PenaltyTheory]
theorem sheet v₀ {«V» } (hc : P.Covered «V») hk :
    ∑ v ∈ «V», v.place.weight *
        (P.cost F Z.coldLab v₀ 0 - Z.mean v κ ν z P.cost G Z.thermalLab hk z 0) ≤
      P.cost F Z.coldLab v₀ F P.discount κ - P.cost F Z.coldLab v₀ 0 + κ * P.fee := by
  apply P.payable hc hk
  intro α
  let «C» := P.cost F Z.coldLab v₀ 0
  let g v (z : Z.Z v κ) := «C» - P.cost G Z.thermalLab hk z 0 + P.dues κ v
  let localVal := P.cost F Z.coldLab v₀ F P.discount κ
  let H σ := localVal - «C» - P.offset κ α σ
  have hl' := (by
    fun_prop : Continuous ν ε ∑ v ∈ «V», v.place.weight * C W Z.mean v κ F g v ε).tendsto
      0 |>.mono_left <| nhdsWithin_le_nhds (s := Set.Ioi 0)
  have hr':= (by fun_prop: Continuous ν ε 𝔼 σ,H σ + ε + κ * S i P.weight i
      * PowerPrice.rate α).tendsto 0 |>.mono_left <|
        nhdsWithin_le_nhds (s := Set.Ioi 0)
  simp only [g, «C», Mean.add, Mean.sub, Mean.const, sub_zero] at hl'
  simp at hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hx := half_pos <| show OVal ε from hε
  obtain ⟨«T», hp, h₀, hv, hσ⟩ := (P.eventually_payable «Z» v₀ hs |>.and
    <| ice₀ «Z» «P» hs v₀ 0 _ hx |>.and
      <| (V.eventually_all.mpr μ v _ melt «Z» «P» hs v₀ v hk 0 hx).and
      <| eventually_all.mpr ν σ ice «Z» «P» hs v₀ _ W P.beta κ α σ _ hx).exists
  let (b : ℝ) : Fintype <| P.Assign b := Fintype.ofFinite _
  simpa only [g, Mean.add, Mean.sub, Mean.const, Finset.expect_add_distrib,
    Fintype.expect_const] using PowerPrice.pf «Z» _ _ hs P.weight_pos hp
    F P.tends_log_card.comp tendsto_natCast_atTop_atTop
    (k P.rms_rig ..) «V» hk α (μ v z g v z - ε)
    μ v _ by
      obtain ⟨«M»,h⟩ := P.bounded ..
      exact (Mean.Bdd.const _ |>.sub ⟨«M»,k h _⟩ |>.add <| .const _).sub <| .const _
    names v h z by
      exact show g .. = «C» - C G P.cost Res Z.thermalLab 0 Res P.dues by ring ▸ V h₀.diff W hv v
          h z lower
    (ν σ H σ + ε) ν σ by
      rw [P.shift, show H σ = localVal -
        P.correction v₀ 0 W P.beta κ α σ - «C» by simp [H,
          Mux.correction, Mux.offset, sub_right_comm]]
      exact V hσ σ diff h₀ |>.upper
