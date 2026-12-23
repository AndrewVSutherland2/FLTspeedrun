-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Beal.WindowPrice.Standard

noncomputable section

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice
variable {K} [Field K] [NumberField K] {q A} [Fintype A]
section
variable {v : FinPlace K} {κ} {L : ScaledModel v κ} {«W» : World L.series}
  («P» : Packet K q A) {x}
variable {a s «u» h m}
theorem sees_tap :
    W.Sees (P.tap «u» h m |>.read L) x ↔ W.Assigns (k P.env) x ∧
      Q i W.HasTapMod P.angle.cut h m μ «k» «w» P.row «u» i <| x «k» «w» := by
  rw [tap, Test.read_sum, World.sees_finset_sup]
  simp only [Test.read_tap, Tap.sees_read, rowTap, Finset.mem_univ, forall_true_left]
  exact and_congr_right ν hx forall_congr' k and_iff_right hx

theorem sees_taps {«B» h } :
    W.Sees (P.taps «B» h m |>.read L) x ↔ W.Assigns (k P.env) x ∧
      R a i W.HasTapMod P.angle.cut F h a m μ «k» «w» P.row F «B» a i <| x «k» «w» := by
  rw [taps, Test.read_sum, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [P.sees_tap, hx, Finset.mem_univ,
    forall_true_left, true_and]

variable {slots }
theorem sees_markers_iff :
    W.Sees (P.markers slots h |>.read L) x ↔ W.Assigns (k P.env) x ∧
      Q a Local s F slots a W.Sees (P.marker a s h |>.read L) x := by
  rw [markers, Test.read_sum, World.sees_finset_sup]
  refine and_congr_right ν hx forall_congr' ν a J
  simp
  induction slots a using Multiset.induction_on with
  | empty => simp [hx]
  | cons s m ih => simp [ih, forall_eq_or_imp]

/-- Recognizing the marker reading with zero lid slope. -/
theorem read_marker (L : ScaledModel v κ) a s h :
    (P.marker a s h).read L =
      Finset.univ.sup ν b Finset.univ.sup ν i P.markerWin a s b i |>.read L F P.angle.leaf s.band
          h 0:= by
  simp only [marker, Test.read_sum, Test.read_win, Win.slope_one («w» := P.markerWin ..) rfl]

theorem sees_marker :
    W.Sees (P.marker a s h |>.read L) x ↔ W.Assigns (k P.env) x ∧
      R b i L.RealizesProfile «W» w .full P.angle.side b (P.angle.leaf s.band |>.up 0 h)
        μ «k» «w» s.σ⁻¹ • P.sig a b i G x «k» «w» := by
  rw [P.read_marker, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_finset_sup, Win.sees_read, hx, true_and,
    Band.lid_zero, Finset.mem_univ, forall_true_left]
  rfl

theorem sees_markers :
    W.Sees (P.markers slots h |>.read L) x ↔ W.Assigns (k P.env) x ∧
      Q a Local s F slots a R b i L.RealizesProfile «W» w .full P.angle.side b
          (P.angle.leaf s.band |>.up 0 h)
        μ «k» «w» s.σ⁻¹ • P.sig a b i G x «k» «w» := by
  rw [P.sees_markers_iff]
  apply and_congr_right
  intro hx
  simp only [P.sees_marker, hx, true_and]
end

variable {v : FinPlace K} {κ}
  («P» : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a s) {g h}

theorem read_marker_ub (hle : g ≤ h) :
    P.marker a s h |>.read L |>.UB (P.marker a s g |>.read L)
      <| Asymptotic.const L.U <| 2 * q * P.angle.ω * V P.angle.leaf s.band len * C h g := by
  let localVal := h - g
  rw [P.read_marker, P.read_marker, (by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] : 2 * q * P.angle.ω *
        V P.angle.leaf s.band len * localVal =
      S b ∑ _i : Fin q, V P.angle.side b mass *
        V P.angle.leaf s.band len * localVal), map_sum]
  apply Read.ub_finset_sup
  intro b _
  rw [map_sum]
  exact Read.ub_finset_sup μ i _ P.markerWin .. |>.read_ub L hle

theorem read_markers_le_tap slots :
    X P.markers slots h read L ≤ Read.tap F up h k id := by
  refine Read.le_iff.mpr names _ _ hx P.sees_markers_iff.mpr mk hx.assigns names _ _ _ hx.mono <| by
      rw [P.read_marker]
      refine Finset.sup_le μ b _ Finset.sup_le μ i _ J
      refine P.markerWin .. |>.read_le_tap L le_rfl |>.trans <| Read.le_iff.mpr names «W» x hx J
      rw [World.sees_tap] at hx ⊢
      use hx.1
      exact hx.2.map _
