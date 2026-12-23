-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.SpectralBound.Exchange
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {«S» : State s q A} {v : FinPlace K}
namespace Cell
variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b)
/-- One leaf window. -/
def win : Letter s.m → Slot K → Read L.series k S.P.env :=
  μ i o S.P.markerWin (j.1,i) o b j.2 |>.read L F S.P.angle.leaf o.band l 0
def live  :=
  Finset.univ.sup ν τ win L l j b w .inl .inl F s.slot τ mk τ S.band

def full  :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup (win L l j b · o)) ⊔ live L l j b

/-- Allowed capacity of each window after dividing by side mass. -/
def limit («S» : State s q A) l := B s.band.len M 3 S.P.angle.η * l
structure Plan d (coupon : Slot K → ℝ)  where
  live_cost j b :
    Afford (live L l j b) ⊥ <| S.P.angle.ω * (Module.finrank ℚ K * limit «S» l - d)
  use_coupon j b o : o.band.len = s.band.len → E i Afford (win L l j b i o) (live L l j b)
      <| S.P.angle.ω * (limit «S» l - coupon o)

omit [Fintype A] in
theorem length_limit (hl : Z l) (o : Slot K) : o.band.len = s.band.len →
    V S.P.angle.leaf o.band len * l ≤ limit «S» l :=
  by
  intro hlen
  apply mul_le_mul_of_nonneg_right _ hl
  grind [S.P.angle.leaf_len_le]

theorem win_save [L.WindowLaws] (hl : Z l) i (o : Slot K)
    (hlen : o.band.len = s.band.len) {«B» g } (hg : Window 0 g) (hle : Q r OVal r → g r ≤
        V S.P.angle.leaf o.band up 0 l r)
    (hs : R «W» x W.Sees «B» x →
      L.RealizesProfile «W» w .full S.P.angle.side b g
        (o.σ⁻¹ • μ n «w» S.P.sig (j.1,i) b j.2 <| x n «w»)) :
    Afford (win L l j b i o) «B» <| S.P.angle.ω * (limit «S» l - ∫ r, g r ∂logHaar) := by
  apply Afford.win _ _ hl hg hle hs |>.weaken
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    G sub_le_sub_right (length_limit l hl o hlen) _ S.P.angle.omega_pos.le

variable [L.WindowLaws]
theorem win_full (hl : Z l) i o (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ <| S.P.angle.ω * limit «S» l := by
  apply Afford.weaken <| Win.read_ub_bot L _ hl le_rfl
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le

namespace Plan
variable {L l z m H d coupon}
variable (h : Plan L l d coupon) (hl : Z l) (hr : Ready z «S» m H)
include h hl hr

theorem bound [Nonempty A] :
    S.cost L.testPrice G shallow «S» l ≤
      capAt «S» l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le, L.const_testPrice]
  have ub := Afford.sum ν j Afford.many ν b (by
    rw [mul_add]
    refine Afford.trans F Afford.attach J <| h.live_cost ..
    rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Afford.sum <| ν o by
      have hlen := hr.len _ _ <| show o.1 ∈ _ from Multiset.coe_mem
      rw [mul_sub, mul_left_comm]
      apply Afford.one ν i win_full L l j b hl i o hlen |>.mono le_rfl bot_le
      rw [← mul_sub]
      apply h.use_coupon <;> assumption : Afford (full L l j b) ⊥
      <| S.P.angle.ω * (Multiset.card F S.old j.1 * M w Fintype.card Letter s.m G limit «S» l
        - ∑ o : S.old j.1, coupon o + (Module.finrank ℚ K * limit «S» l - d)))
  have uc := Read.UB.cost (ub.mono (by
    rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
    simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ hr.top_pos.ne',
      Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    intro x o i b «k»
    refine Finset.le_sup_of_le F Finset.mem_univ (x,«k») <| Finset.le_sup_of_le
      F Finset.mem_univ b <| le_sup_of_le_left <| Finset.le_sup_of_le
        F Finset.mem_univ o <| Finset.le_sup_of_le F Finset.mem_univ i le_rfl
    intro x τ b «k»
    refine Finset.le_sup_of_le F Finset.mem_univ (x,«k») <| Finset.le_sup_of_le
      F Finset.mem_univ b <| le_sup_of_le_right <| Finset.le_sup_of_le
        F Finset.mem_univ τ le_rfl : X shallow «S» l read L
            ≤ Finset.univ.sup ν j Finset.univ.sup (full L l j ·)) le_rfl)
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans w Asymptotic.const_le.mpr le_of_eq J
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum,
    S.sum_j_denom ν x Multiset.card F S.old x *
    M w Fintype.card Letter s.m G limit «S» l - (∑ o : S.old x, coupon o) +
      (Module.finrank ℚ K * limit «S» l - d),
    Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  ring
end Plan
end Cell

open Cell
variable {z : Scene s} {m : ℕ} {H : ℝ} [IsGalois ℚ K] (L : ScaledModel v S.κ) [L.WindowLaws]
section Far
variable [JetAPI K]

theorem far_lab [Nonempty A]: v ∉ z.small → Ready z «S» m H →
    S.cost L.testPrice G shallow «S» G Echo.depth s.band v.resPrime ≤
      capAt «S» G Echo.depth s.band v.resPrime - S.rebate v.resPrime := by
  intro hv hr
  have hLocal : Plan L G Echo.depth s.band v.resPrime 0
    ν o Echo.amount s.band S.κ o.band v.resPrime
  have hl := Echo.depth_pos s.band v.resPrime |>.le
  constructor
  intro j b
  rw [sub_zero, mul_left_comm, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact Afford.many k win_full L _ j b hl _ _ <| s.band.len_scale _ S.κ_pos
  intro j b o hlen
  let τ := o.σ * frob v
  use .inl <| .inl <| s.slot τ, win_save L _ j b hl _ o hlen
    (Echo.window _ S.κ_pos ..) (μ r _ Echo.le_old _ S.κ_pos ..) J
  intro «W» x hx
  have h := World.sees_finset_sup.mp hx |>.2 τ <| Finset.mem_univ _
  rw [win, Win.sees_read, Band.lid_zero] at h
  rw [show o.σ⁻¹ = frob v * τ⁻¹ by simp [τ], mul_smul]
  have hw := Echo.window s.band S.κ_pos o.band v.resPrime
  apply JetAPI.realizesProfile_frob S.κ_pos G z.covers.disc v hv hw k Echo.low _ S.κ_pos _ _
  exact h.2.mono (Band.window_up ..).toRadial
    V hw.dilate F prime_pos _ toRadial μ r _ Echo.le_new _ S.κ_pos ..
  simpa only [State.rebate, mul_zero, sub_zero] using
    hLocal.bound (Echo.depth_pos ..).le hr
end Far

section Near
open MeasureTheory

theorem near_lab [Nonempty A] : Prepared z → v ∈ z.small → Ready z «S» m H → S.cost L.testPrice
    G shallow «S» z.low ≤ capAt «S» z.low - 4*z.loss v :=
  by
  intro hz hv hr
  rw [show 4*z.loss v = 2*M 2  F z.loss v by ring]
  simpa using (by
    use (μ j b by
      have hk := S.κ_pos
      obtain ⟨p⟩ := hz.leaf _ hv L hk <| S.P.angle.side b
      let f i := S.P.sig (j.1, .inl <| .inl i) b j.2
      let y (_ : L.ι) x i := modO p.N <| f i x
      have ty : tail n L.U S.P.env.Typed _ <| y n :=
        .of_forall fun _ _ _ h => funext k congrArg _ <| S.P.typed_sig _ _ _ h
      let D := s.band.scale cap S.κ 2 <| by positivity
      have hle r (hr : OVal r) : D.up 0 z.low r ≤ V S.P.angle.leaf S.band up 0 z.low r
      by_cases hd : r ∈ D
      rw [D.up_of_mem _ _ hd, Band.up_of_mem]
      apply S.P.angle.mem_leaf_of_double
      rw [State.band, Band.mem_scale, show 2*r/S.κ = r/cap S.κ 2 by field_simp]
      exact Band.mem_scale .. |>.mp hd
      exact D.up_of_notMem _ _ hd ▸ (Band.window_up ..).le hr
      apply ((by
        rw [← (by
        simpa  [max_eq_right z.low_pos.le, D] using D.integral_up 0 z.low : ), ←
          IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
        refine Afford.many ν τ win_save L _ _ _ z.low_pos.le _ _ G s.band.len_scale _ hk
          Res D.window_up hle J
        intro «W» x hx
        obtain ⟨ha,hp⟩ := World.sees_read ty |>.mp hx
        exact p.supply _
          (k ha.typed <| .of_forall k S.P.typed_sig ..)
          (ν i ha.zero.map _) hp τ : Afford _ _
          <| Module.finrank ℚ K * M S.P.angle.ω C Res limit M s.band.len z.low).trans
              <| Afford.base
            ty p.probe p.floor <| by rw [p.cap, Angle.mass_side]).weaken
      grind)
    intro j b o hlen
    simp only [sub_zero]
    use .inl <| .inr 0, win_full L _ _ _ z.low_pos.le _ _ hlen |>.mono le_rfl bot_le :
        Plan L z.low _
      k 0).bound z.low_pos.le hr
