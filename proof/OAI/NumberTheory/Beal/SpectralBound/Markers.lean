module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.SpectralBound.Exchange

import OAI.NumberTheory.Beal.Packet.Bounds
import OAI.NumberTheory.Beal.Packet.Laws
import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Cell

variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)

/-- One leaf window. -/
def win (i : Letter) (o : Slot K) : Read L.series (fun _ => S.P.env) :=
  (S.P.markerWin (j.1,i) o b j.2).read L (S.P.angle.leaf o.band) l 0

def live : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun τ : Gal(K/ℚ) =>
    win L l j b (.inl (.inl (s.slot τ))) ⟨τ, S.band⟩

def full : Read L.series (fun _ => S.P.env) :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup fun i => win L l j b i o) ⊔ live L l j b

theorem shallow_le (ht : 0 < S.top) :
    (shallow S l).read L ≤ Finset.univ.sup fun j => Finset.univ.sup fun b => full L l j b := by
  rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
  simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ ht.ne',
    Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro x o i b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_left (Finset.le_sup_of_le
        (Finset.mem_univ o) (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))))
  · intro x τ b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_right (Finset.le_sup_of_le
        (Finset.mem_univ τ) le_rfl)))

/-- Allowed capacity of each window after dividing by side mass. -/
def limit (S : State s q A) (l : ℝ) := (s.band.len + 3 * S.P.angle.η) * l

structure Plan (d : ℝ) (coupon : Slot K → ℝ) : Prop where
  live_cost (j : A × Fin q) (b : Bool) :
    Afford (live L l j b) ⊥ (S.P.angle.ω * (Module.finrank ℚ K * limit S l - d))
  use_coupon (j : A × Fin q) (b : Bool) (o : Slot K) (hlen : o.band.len = s.band.len) :
    ∃ i, Afford (win L l j b i o) (live L l j b)
      (S.P.angle.ω * (limit S l - coupon o))

omit [Fintype A] in
private theorem length_limit (hl : 0 ≤ l) (o : Slot K) (hlen : o.band.len = s.band.len) :
    (S.P.angle.leaf o.band).len * l ≤ limit S l := by
  apply mul_le_mul_of_nonneg_right _ hl
  exact (S.P.angle.leaf_len_le o.band).trans_eq (by rw [hlen])

theorem win_save [L.WindowLaws] (hl : 0 ≤ l) (i : Letter) (o : Slot K)
    (hlen : o.band.len = s.band.len) {B : Read L.series (fun _ => S.P.env)}
    {g : ℝ → ℝ} (hg : Window 0 g) (hle : ∀ r, 0 < r → g r ≤ (S.P.angle.leaf o.band).up 0 l r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W (.full (S.P.angle.side b)) g
        (o.σ⁻¹ • fun n w => S.P.sig (j.1,i) b j.2 (x n w))) :
    Afford (win L l j b i o) B (S.P.angle.ω * (limit S l - ∫ r, g r ∂logHaar)) := by
  refine (Afford.win _ _ hl hg hle hs).weaken ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (length_limit l hl o hlen) _) S.P.angle.omega_pos.le

variable [L.WindowLaws]

theorem win_full (hl : 0 ≤ l) (i : Letter) (o : Slot K) (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ (S.P.angle.ω * limit S l) := by
  refine Afford.weaken (Win.read_ub_bot L _ hl le_rfl) ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le

namespace Plan

variable {L l} {z : Scene s} {m : ℕ} {H : ℝ} {d : ℝ} {coupon : Slot K → ℝ}
variable (h : Plan L l d coupon) (hl : 0 ≤ l) (hr : Ready z S m H)
include h hl hr

private theorem old_cost (o : S.old j.1) :
    Afford (Finset.univ.sup fun i => win L l j b i o) (live L l j b)
      (S.P.angle.ω * (Fintype.card Letter * limit S l - coupon o)) := by
  have hlen := hr.len _ _ (show o.1 ∈ _ from Multiset.coe_mem)
  rw [mul_sub, mul_left_comm]
  refine Afford.one (fun i => (win_full L l j b hl i o hlen).mono le_rfl bot_le) ?_
  rw [← mul_sub]
  exact h.use_coupon j b o hlen

private theorem full_cost :
    Afford (full L l j b) ⊥
      (S.P.angle.ω * ((Multiset.card (S.old j.1) * (Fintype.card Letter * limit S l)
        - ∑ o : S.old j.1, coupon o) + (Module.finrank ℚ K * limit S l - d))) := by
  rw [mul_add]
  refine Afford.trans (Afford.attach ?_) (h.live_cost j b)
  rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Afford.sum (h.old_cost j b hl hr)

theorem bound [Nonempty A] :
    S.cost L.testPrice (shallow S l) ≤
      capAt S l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have ub := Afford.sum fun j => Afford.many fun b => h.full_cost j b hl hr
  have uc := Read.UB.cost (ub.mono (shallow_le L l hr.top_pos) le_rfl)
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [S.sum_j_denom fun x => Multiset.card (S.old x) *
    (Fintype.card Letter * limit S l) - (∑ o : S.old x, coupon o) +
      (Module.finrank ℚ K * limit S l - d)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  grobner

end Plan
end Cell

open Cell

variable {z : Scene s} {m : ℕ} {H : ℝ} [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]

section Far
variable [JetAPI K]

private theorem far_plan (hu : v.abv (discr K) = 1) :
    Plan L (Echo.depth s.band v.resPrime) 0
      (fun o => Echo.amount s.band S.κ o.band v.resPrime) := by
  have hl := (Echo.depth_pos s.band v.resPrime).le
  constructor
  · intro j b
    rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Afford.many fun _ => win_full L _ j b hl _ _ (s.band.len_scale _ S.κ_pos)
  · intro j b o hlen
    let τ := o.σ * frob v
    refine ⟨.inl (.inl (s.slot τ)), win_save L _ j b hl _ o hlen
      (Echo.window _ S.κ_pos _ _) (fun r _ => Echo.le_old _ S.κ_pos _ _ _ r) ?_⟩
    intro W x hx
    have h := (World.sees_finset_sup.mp hx).2 τ (Finset.mem_univ _)
    rw [win, Win.sees_read, Band.lid_zero] at h
    rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
    have hw := Echo.window s.band S.κ_pos o.band v.resPrime
    refine JetAPI.realizesProfile_frob S.κ_pos hu hw (fun _ => Echo.low _ S.κ_pos _ _) ?_
    exact h.2.mono (Band.window_up ..).toRadial
      (hw.dilate (Echo.p_pos _)).toRadial (fun r _ => Echo.le_new _ S.κ_pos _ _ _ r)

theorem far_lab [Nonempty A] (hv : v ∉ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime := by
  simpa only [State.rebate, mul_zero, sub_zero] using
    (far_plan L (z.covers.disc v hv)).bound (Echo.depth_pos ..).le hr

end Far

section Near

open MeasureTheory

private theorem live_near (hz : Prepared z) (hv : v ∈ z.small) (j : A × Fin q) (b : Bool) :
    Afford (live L z.low j b) ⊥
      (S.P.angle.ω * (Module.finrank ℚ K * limit S z.low - 2*z.loss v)) := by
  have hk := S.κ_pos
  obtain ⟨p⟩ := hz.leaf _ hv L hk (S.P.angle.side b)
  let f (i : s.Rows) := S.P.sig (j.1, .inl (.inl i)) b j.2
  let y (_ : L.ι) (x : S.P.Assign) (i : s.Rows) := modO p.N (f i x)
  have ty : ∀ᶠ n in L.U, S.P.env.Typed (S.P.angle.side b) (y n) :=
    .of_forall fun _ _ _ h => funext fun _ => congrArg _ (S.P.typed_sig _ _ _ h)
  let R : Read L.series (fun _ => S.P.env) := p.probe.read y
  have base : Afford R ⊥ (S.P.angle.ω * (Module.finrank ℚ K * s.band.len * z.low - 2*z.loss v)) :=
    Afford.base ty p.probe p.floor (by rw [p.cap, Angle.mass_side])
  let D := s.band.scale (S.κ/2) (by positivity)
  have hi : ∫ r, D.up 0 z.low r ∂logHaar = s.band.len * z.low := by
    simpa only [max_eq_right z.low_pos.le, sub_zero, D, Band.len_scale] using D.integral_up 0 z.low
  have hle (r) (hr : 0 < r) : D.up 0 z.low r ≤ (S.P.angle.leaf S.band).up 0 z.low r := by
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/(S.κ/2) by
        rw [div_div_eq_mul_div, mul_comm]]
      exact (Band.mem_scale ..).mp hd
    · rw [D.up_of_notMem _ _ hd]; exact (Band.window_up ..).le hr
  have over : Afford (live L z.low j b) R
      (Module.finrank ℚ K * (S.P.angle.ω * (limit S z.low - s.band.len * z.low))) := by
    rw [← hi, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Afford.many fun τ => win_save L _ _ _ z.low_pos.le _ _ (s.band.len_scale _ hk)
      (D.window_up _ _) hle ?_
    intro W x hx
    obtain ⟨ha,hp⟩ := (World.sees_read ty).mp hx
    exact p.supply (fun i n w => f i (x n w))
      (fun _ => ha.typed (.of_forall fun _ => S.P.typed_sig ..))
      (fun i => ha.zero.map (fun _ => f i)) hp τ
  exact (over.trans base).weaken (le_of_eq (by grobner))

theorem near_lab [Nonempty A] (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (shallow S z.low) ≤ capAt S z.low - 4*z.loss v := by
  have plan : Plan L z.low (2*z.loss v) (fun _ => 0) := by
    refine ⟨live_near L hz hv, fun j b o hlen => ?_⟩
    simp only [sub_zero]
    exact ⟨.inl (.inr 0), (win_full L _ _ _ z.low_pos.le _ _ hlen).mono le_rfl bot_le⟩
  rw [show 4*z.loss v = 2*(2*z.loss v) by grobner]
  simpa using plan.bound z.low_pos.le hr

end Near

end OAI.NumberTheory.Beal.SpectralBound
