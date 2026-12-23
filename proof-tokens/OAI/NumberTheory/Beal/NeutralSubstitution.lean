-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.NeutralSubstitution.Gap

noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K} [Field K] [NumberField K]
open scoped Topology

def remove_error c {x y } (hc : OVal c)
    (h : ∀ ε : ℝ, OVal ε → x ≤ y + ε * c) := le_of_forall_pos_le_add μ _ ha by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ <| div_pos ha hc

theorem rule [IsGalois ℚ K] [Profiles] [JetAPI K]
    (hpnt : PrimeEstimate.Result) «P» (s : Input K) : Rule «P» s := by
  have auxLemma {«X» } {A : Env «X»} («T» : Test K A) :
    tail «V» atTop T.Covered «V»
  induction «T» using Test.induct2 with
  | zero
  | tap => simp [Test.Covered]
  | win «w» =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp <| Place.eventually_one <| by exact_mod_cast w.ne
    filter_upwards [eventually_ge_atTop _] with «V» hV
    simp only [Test.Covered, Test.all_win]
    exact μ v hv of_not_not ν hn hv <| hV <| eventually_cofinite.mp h |>.mem_toFinset.mpr hn
  | add x y hx hy =>
    filter_upwards [hx, hy] with «V» h «k»
    exact Test.all_add .. |>.mpr mk h «k»
  intro «X» «J» _ _ _ A Y «T» hY hT κ hk δ hδ hs «S» H hS hSH
  have ht j := V s.band.width_pos.trans_le F hY.1 j le
  -- It suffices to take the discount slightly smaller.
  apply ge_of_tendsto <| (P.C_transfer.continuous_cost fun x y t _ =>
      Test.Mix.refl .. |>.add <| Test.Mix.sum μ _ _ Test.Mix.sum μ _ _ .run <| le_of_eq
          <| by ring: Continuous ν d P.C.cost <| «T» + Y.taps
          d).continuousWithinAt  (s := Set.Iio s.band.width).tendsto.sub_const _ |>.add_const _
  filter_upwards [selection Y s frob «S» hpnt (μ v hv of_not_not (hv <| hS v ·))
    hk hδ <| discr_unit.and hs |>.and <| show tail v cofinite v ∉ H by simp ] with d sel
  obtain ⟨hd, «C», hC, choose⟩ := sel
  let n (v : FinPlace K) := v.place.weight
  have hn : Q v Z n v := ν v v.place.weight_pos.le
  apply remove_error _ <| charge_pos n hn «S» H hC.le
  intro ε hε
  -- Choose a covering family with period large enough for the gap estimate.
  obtain ⟨«R», hR⟩ := gap Y s «S» hd hk «P» «T» ht hε
  obtain ⟨p, hp, m, a, «fee», ⟨r⟩⟩ := choose ε hε _
  obtain ⟨hpr, hp1⟩ := max_le_iff.mp hp
  obtain ⟨«V», hV, hSV, hHV⟩ := (auxLemma _ |>.and
    <| eventually_ge_atTop «S» |>.and <| eventually_ge_atTop H).exists
  -- Product formula and local comparisons.
  refine balance n hn hSH hSV hHV («w» := ν v P.W v κ |>.cost <| «T» + Y.star a hd hk)

    hε hp1 W hR p hpr a J J J (r.range · |>.1) r.cost J
  apply P.pf hk hV |>.trans
  rw [map_add Test.fee, mul_add, ← add_assoc]
  exact add_le_add G add_le_add G sub_le_sub (discount Y a hd hk «P» «T» hT) le_rfl le_rfl «fee»
  exact ν v flagged Y a hd hk «P» «T»
  exact μ v hv plain Y a hd hk «P» «T» (Finset.disjoint_left.mp hSH · hv)
    μ i hi (r.hits v i hi).1.2 hv
  exact names v hv _ cooled Y a hd hk «P» «T» hv ht hT hδ F r.range v
    μ i hi mk (r.hits v i hi).1.1 r.hits v i hi |>.2
