-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SpectralBound.Markers
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.WindowPrice.Existence
import OAI.NumberTheory.Beal.NeutralSubstitution
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.Calibration.Calibrate

namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice  
variable {«K»} [Field «K»] [NumberField «K»] {s : Input «K»} {q A} [Fintype A]
  {«S» : State s q A} {v z m H}
section
variable (hr : Ready z «S» m H)
include hr
theorem slot_request {L : ScaledModel v S.κ} {«W» x r } (hr0 : OVal r)
    (hx : W.Sees (S.neutralTest z.U |>.scale r |>.read L) x) j τ :
    E slot L.Feeds «W» S.P.angle.cut ⟨τ,S.band⟩ M r B F S.d j.1 z.U slot ∧
      W.HasTapMod S.P.angle.cut M r B F S.d j.1 z.U 0
        μ n «w» slot n «w» - S i s.L F s.slot τ i * V S.signals z.t y j G x n «w» i := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-,hn⟩,hc,-⟩ := hx
  refine receipt _ (Eval.feeds_scaled hn j J τ) J
  simpa [mul_left_comm] using mul_le_mul_of_nonneg_left F hr.top _ hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact hc.2 j |>.2 _ |>.2

theorem supply v :
    NeutralSubstitution.Supply s F S.signals z.t F S.neutralTest z.U S.κ_pos C z.U z.t v := by
  intro a ha _ L «W» x hx j τ
  rw [show V S.signals z.t t j + C z.U z.t = S.d j.1 + z.U by
    simp [State.signals]]
  simp at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 ..
  exact sub_sub_cancel slot _ ▸ hs.sub <| .exact ht
end

variable [IsGalois ℚ «K»] [JetAPI «K»] [Profiles]
theorem record [Nonempty A] «P» (hz : Prepared z) (hr : Ready z «S» m H)
    (rule : NeutralSubstitution.Rule «P» s) :
    Record z «S» m H P.C (P.W · S.κ) where
  neutral «F» hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ ⟨ν j z.width_lt.le.trans p le_add_of_nonneg_left hr.basal j.1,
       μ j v z.flag_lt v K le.trans le_add_of_nonneg_left <| hr.basal j.1⟩
         F S.neutralTest_pure z.U S.κ_pos F sub_pos.mpr z.t_lt
        w .of_forall supply hr z.small «F»
        (μ v hv by_contra ν h hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right W P.dom v S.κ_pos S.archive_pure hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa  [State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} <| S.archivePlus_pure m H
  recession v «T» ht l h0 hl := by
    simp  [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right (P.recession_add v S.κ_pos ⟨div_nonneg h0 hr.top_pos.le,
        div_le_one
      hr.top_pos |>.mpr hl⟩ ht.pure S.marks) hr.denom_pos.le
  near v hv := by
    apply P.W_transfer v S.κ_pos |>.le G .div_const F .cost _ _ <| .const _
    exact (near_lab · hz hv hr)
  far v hv := by
    apply P.W_transfer v S.κ_pos |>.le G .div_const F .cost _ _ <| .const _
    exact (far_lab · hv hr)
  exchange v hv := by
    apply P.W_transfer v S.κ_pos |>.le G .add G .sub G .add G .div_const F .cost _ _ G .div_const
        F .cost _ _ F .const _ F .const _ <| .add G .div_const F .cost _ _ <| .div_const F .cost _ _
    exact (exchange_lab · hz hv hr)

theorem source «P» (s : Input «K») : NeutralSubstitution.Rule «P» s → Source s P.C := by
  intro rule
  obtain ⟨z,hz⟩ := exists_prepared s
  use z, fun «S» m H hr => mk _ record «P» hz hr rule
end OAI.NumberTheory.Beal.SpectralBound

namespace OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Beal.Calibration OAI.NumberTheory.Beal.Calibration.PolarAux ProbeCalculus
    Cone Spectral Matrix in
theorem inequality : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing →
    SpectralInequality :=
  by
  intro hc «K» _ _ _ _ s
  have := bose
  have : UnivBose := LocalModel.BoseImpl.universality
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨«P»⟩ := WindowPrice.from_inputs F Gauss.existence hc «K»
  have := Jets.jets «K»
  exact SpectralBound.bound PrimeEstimate.result W SpectralBound.source «P» s W
      NeutralSubstitution.rule PrimeEstimate.result «P» s <| by
        have  := Degree.segreTheory
        exact Tree.calibration_of_selection W Tree.selection s G Width.of_saturated «P» F
            Segre.saturated «P» Res sweepUpper
          (by
            intro q hq A _ _ «S» U t «T» m «M» H ht hU hH hM hm
            apply «P».C_transfer.le G .add G .const_mul 2 G .sub G .div_const F .cost _ _ F .const
                _ F
                .const _ <| .add G .sub G .div_const F .cost _ _ F .const _ <| .div_const F .cost _
                    _
            exact (polar_lab s · «S» U t «T» m «M» H ht hU hH hM hm)) <| taper ..
