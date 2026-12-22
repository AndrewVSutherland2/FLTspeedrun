module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing

import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Calibration.Calibrate
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.NeutralSubstitution
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.SpectralBound.Markers
import OAI.NumberTheory.Beal.WindowPrice.Existence

noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
variable {z : Scene s} {m : ℕ} {H : ℝ}

private theorem slot_request (hr : Ready z S m H) {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)} {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x) (j : A × Fin q) (τ : Gal(K/ℚ)) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨τ,S.band⟩ (r*(S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r*(S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  -- A sum supplies each of its summands, also after scaling.
  have parts {P Q : Test K S.P.env} (h : W.Sees (((P + Q).scale r).read L) x) :
      W.Sees ((P.scale r).read L) x ∧ W.Sees ((Q.scale r).read L) x := by
    rwa [map_add, Test.read_add, World.sees_sup] at h
  have hn := (parts (parts hx).1).2
  have hc := (parts (parts hx).2).1
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  -- Read only the requested cipher, first by packet and then by slot.
  rw [map_sum, Test.read_sum] at hc
  have row := (World.sees_finset_sup.mp hc).2 j (Finset.mem_univ _)
  rw [map_sum, Test.read_sum] at row
  have cell := (World.sees_finset_sup.mp row).2 (s.slot τ) (Finset.mem_univ _)
  rw [State.scale_ask] at cell
  exact (State.sees_ask.mp cell).2

private theorem supply (hr : Ready z S m H) (v : FinPlace K) :
    NeutralSubstitution.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos (z.U - z.t) v := by
  intro a ha _ L W x hx j τ
  rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
    simp only [State.signals, add_assoc, add_comm z.t (z.U - z.t), sub_add_cancel]]
  rw [map_add, Test.read_add, World.sees_sup] at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 j τ
  rw [← sub_sub_cancel slot (fun i w => ∑ k, s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
  exact hs.sub (.exact ht)

variable [IsGalois ℚ K] [JetAPI K] [Profiles]

private theorem record [Nonempty A] (P : System K) (hz : Prepared z) (hr : Ready z S m H)
    (rule : NeutralSubstitution.Rule P s) :
    Record z S m H P.C (fun v => P.W v S.κ) where
  neutral F hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    have hl : (S.signals z.t).Large s :=
      ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)),
       fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
        (.of_forall (supply hr)) z.small F
        (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [Finset.sum_singleton, State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
  recession v T ht l h0 hl := by
    have htop := hr.top_pos
    have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
    simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right (P.recession_add v S.κ_pos hs ht.pure S.marks) hr.denom_pos.le
  near v hv := by
    unfold State.cost
    refine (P.W_transfer v S.κ_pos).le (.div_const (.cost _) _) (.const _) ?_
    exact fun L => near_lab L hz hv hr
  far v hv := by
    unfold State.cost
    refine (P.W_transfer v S.κ_pos).le (.div_const (.cost _) _) (.const _) ?_
    exact fun L => far_lab L hv hr
  exchange v hv := by
    unfold State.cost
    refine (P.W_transfer v S.κ_pos).le
      (.add (.sub (.add (.div_const (.cost _) _) (.div_const (.cost _) _)) (.const _)) (.const _))
      (.add (.div_const (.cost _) _) (.div_const (.cost _) _)) ?_
    exact fun L => exchange_lab L hz hv hr

public theorem source (P : System K) (s : Input K) (rule : NeutralSubstitution.Rule P s) :
    Source s P.C := by
  obtain ⟨z,hz⟩ := exists_prepared s
  exact ⟨z, fun S m H hr => ⟨_, record P hz hr rule⟩⟩

end OAI.NumberTheory.Beal.SpectralBound

namespace OAI.NumberTheory.Beal.Spectral

public theorem inequality (hc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) :
    SpectralInequality := by
  intro K _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs (Gauss.existence hc) K
  have := Jets.jets K
  have h := SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)
  exact SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)

end OAI.NumberTheory.Beal.Spectral
