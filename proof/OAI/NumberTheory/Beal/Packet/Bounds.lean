module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.WindowPrice.Standard

import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

public noncomputable section

namespace OAI.NumberTheory.Beal.Packet

open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]

section

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable (P : Packet K q A) {x : W.Val (fun _ => P.Assign)}
variable {a : A} {s : Slot K} {u : A → 𝓞 K} {h : ℝ} {m : ℕ}

theorem sees_tap :
    W.Sees ((P.tap u h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ i, W.HasTapMod P.angle.cut h m (fun k w => P.row u i (x k w)) := by
  rw [tap, Test.read_sum, World.sees_finset_sup]
  simp only [Test.read_tap, Tap.sees_read, rowTap, Finset.mem_univ, forall_true_left]
  exact and_congr_right fun hx => forall_congr' fun _ => and_iff_right hx

theorem sees_taps {B : Matrix A A (𝓞 K)} {h : A → ℝ} :
    W.Sees ((P.taps B h m).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a i, W.HasTapMod P.angle.cut (h a) m (fun k w => P.row (B a) i (x k w)) := by
  rw [taps, Test.read_sum, World.sees_finset_sup]
  exact and_congr_right fun hx => by simp only [P.sees_tap, hx, Finset.mem_univ,
    forall_true_left, true_and]

theorem sees_markers_iff {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, W.Sees ((P.marker a s h).read L) x := by
  rw [markers, Test.read_sum, World.sees_finset_sup]
  refine and_congr_right fun hx => forall_congr' fun a => ?_
  rw [forall_prop_of_true (Finset.mem_univ _)]
  induction slots a using Multiset.induction_on with
  | empty => simp [hx]
  | cons s m ih => simp [ih, forall_eq_or_imp]

/-- Recognizing the marker reading with zero lid slope. -/
theorem read_marker (L : ScaledModel v κ) (a : A) (s : Slot K) (h : ℝ) :
    (P.marker a s h).read L =
      Finset.univ.sup fun b => Finset.univ.sup fun i =>
        (P.markerWin a s b i).read L (P.angle.leaf s.band) h 0 := by
  simp only [marker, Test.read_sum, Test.read_win, Win.slope_one (w := P.markerWin _ _ _ _) rfl]

theorem sees_marker :
    W.Sees ((P.marker a s h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ b i, L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.read_marker, World.sees_finset_sup]
  refine and_congr_right fun hx => ?_
  simp only [World.sees_finset_sup, Win.sees_read, hx, true_and,
    Band.lid_zero, Finset.mem_univ, forall_true_left]
  rfl

theorem sees_markers {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, ∀ b i,
      L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.sees_markers_iff]
  exact and_congr_right fun hx => by simp only [P.sees_marker, hx, true_and]

end

variable {v : FinPlace K} {κ : ℝ}
variable (P : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a : A) (s : Slot K) {g h : ℝ}

theorem read_marker_le_tap : (P.marker a s h).read L ≤ Read.tap (up h) (fun _ => id) := by
  rw [P.read_marker]
  refine Finset.sup_le fun b _ => Finset.sup_le fun i _ => ?_
  refine ((P.markerWin a s b i).read_le_tap L le_rfl).trans (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap] at hx ⊢
  exact ⟨hx.1, hx.2.map _⟩

theorem read_marker_ub (hle : g ≤ h) :
    ((P.marker a s h).read L).UB ((P.marker a s g).read L)
      (Asymptotic.const L.U (2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g))) := by
  have hd : 2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g) =
      ∑ b : Bool, ∑ _i : Fin q, (P.angle.side b).mass *
        (P.angle.leaf s.band).len * (h - g) := by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  rw [P.read_marker, P.read_marker, hd, map_sum]
  refine Read.ub_finset_sup fun b _ => ?_
  rw [map_sum]
  exact Read.ub_finset_sup fun i _ => (P.markerWin a s b i).read_ub L hle

theorem read_markers_le_tap (slots : A → Multiset (Slot K)) :
    (P.markers slots h).read L ≤ Read.tap (up h) (fun _ => id) := by
  refine Read.le_iff.mpr fun _ _ hx => P.sees_markers_iff.mpr ⟨hx.assigns,
    fun _ _ _ => hx.mono (P.read_marker_le_tap ..)⟩

end OAI.NumberTheory.Beal.Packet
