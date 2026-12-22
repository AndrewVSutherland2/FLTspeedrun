-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
noncomputable section
open NumberField
open scoped BigOperators
namespace OAI.NumberTheory.Beal
open Cone WindowPrice
lemma expect_pi_eval {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype <| X i] [∀ i, Nonempty <| X i] [Fintype <| ∀ i, X i] i (f : X i → ℝ) :
    𝔼 x : ∀ i, X i, f (x i) = 𝔼 y, f y := by
  classical
  calc
    _ = 𝔼 p , f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt ..) _ _ <| by simp
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp

lemma expect_log_le {ι } [Fintype ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    𝔼 i, Real.log (f i) ≤ Real.log (𝔼 i, f i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (p := f) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (by intros; positivity) (by simp) <| by grind
  simp_all [Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul, Finset.mul_sum,
    div_eq_inv_mul]

namespace Angle
variable (g : Angle) (D : Band)
lemma leaf_scale c hc : g.leaf (D.scale c hc) = (g.leaf D).scale c hc := by
  ext <;> simp <;> ring

lemma leaf_len_ge : D.len ≤ (g.leaf D).len := by
  apply Real.log_le_log <| div_pos D.hi_pos D.pos
  rw [div_le_div_iff₀ D.pos (g.leaf D).pos, leaf_lo, leaf_hi]
  nlinarith [mul_pos (mul_pos g.pos D.pos) D.hi_pos]

lemma leaf_len_le : (g.leaf D).len ≤ D.len + 3 * g.η := by
  have l : 0 < (1 - g.η) / 2
  linarith [g.small]
  have h : 0 < (1 + g.η) / 2
  linarith [g.pos]
  rw [Band.len, leaf_hi, leaf_lo, mul_div_mul_comm, Real.log_mul (by positivity)
    (div_pos D.hi_pos D.pos).ne', Band.len, add_comm, add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos <| by positivity).trans
  rw [sub_le_iff_le_add, div_le_iff₀ l]
  nlinarith [g.small, g.pos]
end Angle

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type}
lemma Leaf.width_nonneg (R : Leaf K q) : 0 ≤ R.width := by
  apply div_nonneg
  positivity
  positivity

namespace Packet
variable (P : Packet K q A) [Fintype A]
lemma marker_pure a s h : (P.marker a s h).Pure := by
  simp [marker, Test.Pure, markerWin, Win.marker]

lemma markers_pure s h : (P.markers s h).Pure := by
  simp only [markers, Test.Pure, Test.all_sum]
  intro a _
  induction s a using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp
    use P.marker_pure a t h

omit [NumberField K] in
lemma taps_taps B h m : (P.taps B h m).Taps := by
  simp [Test.Taps, taps, tap]

lemma markers_add s t h :
    P.markers (s+t) h = P.markers s h + P.markers t h := by simp [markers, Finset.sum_add_distrib]
@[simp] lemma markers_zero h : P.markers 0 h = 0 := by simp [markers]
@[simp] lemma scale_marker a s h g :
    (P.marker a s h).scale g = P.marker a s (g*h) := by simp [marker, Test.win]

omit [NumberField K] in
lemma expect_sig [Fintype P.Assign] a b i (f : 𝓞 K → ℝ) :
    𝔼 x, f (P.sig a b i x) = 𝔼 y, f ((P.leaf a).sig y i) := by
  let f' y := f <| (P.leaf a).sig y i
  exact (expect_pi_eval (X := fun a => Bool → (P.leaf a).α) ..).trans
    <| expect_pi_eval  b f'

lemma markerWin_rms a s b i :
    (P.markerWin a s b i).rms =
      Real.log (1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| (P.leaf a).sig x i‖ ^ 2) / 2 := by
  simp [markerWin, Win.marker, Win.rms]
  congr 2
  apply Eq.trans _ <| OAI.NumberTheory.Transcendence.Arith.Emb.expect_comp s.σ⁻¹.toRingHom _
  apply Finset.expect_congr rfl
  intro σ _
  let := Fintype.ofFinite P.Assign
  exact P.expect_sig a b i fun y => ‖σ <| s.σ⁻¹ • y‖ ^ 2

lemma fee_marker_le a s h {ε } (sh : (P.leaf a).Shaped ε) :
    let D := P.angle.leaf s.band
    (P.marker a s h).fee ≤
      2 * P.angle.ω * q * D.width *
        (psi (D.lo / D.hi) +
          ((P.leaf a).width + OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - Real.log
            (2 * Real.pi * Real.exp 1) / 2 + ε)) := by
  intro D
  let W i := 1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| (P.leaf a).sig x i‖ ^ 2
  rw [(by
    have cm b i : (P.markerWin a s b i).cut.I.mass = P.angle.ω :=
      P.angle.mass_side b
    simp [marker, Test.win, markerWin_rms, cm, W, D, two_mul] : (P.marker ..).fee =
      2 * ∑ i, P.angle.ω * D.width * (psi (D.lo / D.hi) + Real.log (W i) / 2))]
  obtain rfl | hq := eq_or_ne q 0
  simp
  have : NeZero q := .mk hq
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, Fintype.card_fin,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_div]
  simp  [← mul_assoc]
  rw [mul_right_comm _ D.width q]
  have hω := P.angle.omega_pos
  have hD := D.width_pos
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  apply add_le_add le_rfl
  have hW i : 0 < W i
  positivity
  apply (div_le_div_of_nonneg_right (expect_log_le hW) <| by norm_num).trans
  rwa [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
end Packet
end OAI.NumberTheory.Beal
