-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Calibration.SweepSetup

noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
def leafTerm (s : SweepData K q A J) (a : A)  := s.base * s.vol a
def bandTerm (s : SweepData K q A J) (a : A)  :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (s.top - (s.reb j).f a)
def markerTerm (s : SweepData K q A J) (a : A)  :=
  2 * ∑ j ∈ s.labels a, (s.P.angle.leaf <| s.band j).len * (s.top - s.base)
def padTerm (s : SweepData K q A J) (H : ℝ) (a : A)  :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)
def rewardTerm (s : SweepData K q A J) (H : ℝ) (a : A)  :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)
theorem pred_split : s.pred = 𝔼 a, s.h a * s.vol a + 𝔼 a, s.bandTerm a := by
  simp [pred, Finset.expect_add_distrib, vol, bandTerm, band, labels, Finset.sum_filter]

theorem leafCost_eq (hs : s.Valid g) :
    s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a := by
  unfold leafCost leafTerm vol
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Embeddings.card]
  have hq : 0 < q := Nat.cast_pos.mpr hs.q_pos
  have he : 0 < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  simp only [ Finset.mul_sum, Leaf.width,  Finset.sum_div]
  field_simp

omit [Fintype A] in
theorem band_bound (ht : s.base ≤ s.top)
    (hL : ∀ D , (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η) H a :
    s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
      s.bandTerm a + Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) := by
  unfold markerTerm padTerm rewardTerm bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply le_trans _ <| add_le_add le_rfl <| mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (s.labels a).card_le_univ)
    <| mul_nonneg (mul_nonneg (by norm_num) s.P.angle.pos.le) <| sub_nonneg.mpr ht
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  linear_combination 2 * mul_le_mul_of_nonneg_right (hL <| s.band j) (sub_nonneg.mpr ht) + 2 *
    mul_le_mul_of_nonneg_left
    (show (s.reb j).f a ≤ s.level .. from le_max_right ..) (s.band j).len_pos.le

theorem vol_bound (hs : s.Valid g) a : s.vol a ≤ finrank ℚ K * g.r 600000 := by
  apply (Finset.sum_le_sum fun σ _ => (hs.len ..).2).trans
  simp  [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, le_refl]

omit [Fintype A] [DecidableEq A] [Fintype J] in
theorem depth_id (s : SweepData K q A J) a :
    s.depth a = s.h a + max (s.base - s.h a) 0 := by
  simp_all [add_max, add_sub_cancel, add_zero, depth]

theorem leaf_bound (hs : s.Valid g) a c :
    s.leafTerm a + (s.depth a - s.base) * (s.vol a + c) ≤
      s.h a * s.vol a + max (s.base - s.h a) 0 * (finrank ℚ K * g.r 600000) +
        (s.depth a - s.base) * c := by
  rw [leafTerm, depth_id]
  linear_combination mul_le_mul_of_nonneg_left (vol_bound hs a) <| le_max_right ..

variable [Nonempty A]
theorem depth_mean (hs : s.Valid g) :
    𝔼 a, (s.depth a - s.base) ≤ g.r 6000 + g.r (-9_000_000) := by
  simp only [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  linear_combination hs.mean + hs.tail

theorem cost_norm (hs : s.Valid g) H c e :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A) =
      𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c)) +
        𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a) +
      e / s.P.angle.ω := by
  rw [leafCost_eq hs]
  unfold markerCost markerTerm  padding padTerm reward rewardTerm
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q w n l m c p r , 0 < q → 0 < w → 0 < n →
      (q*w*l + 2*q*w*m + (q*(w*c) + q*n*e) + q*w*p - q*w*r)/(q*w*n) =
        (l+c)/n + (2*m+p-r)/n + e/w from
    this _ _ _ _ _ _ _ _ (Nat.cast_pos.mpr hs.q_pos) s.P.angle.omega_pos <| by positivity
  intros
  field_simp
  ring

/-- Bill the dither inequality. -/
theorem dither_testPrice (hs : s.Valid g) (ht : s.base ≤ s.top)
    (hL : ∀ D , (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost } (hc : 0 ≤ c)
    (hd : cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e + s.padding H) :
    cost / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
        e / s.P.angle.ω) := by
  have hω := s.P.angle.omega_pos
  apply (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd) <| by positivity).trans
  rw [cost_norm hs, pred_split]
  apply le_trans <| add_le_add (add_le_add
    (Finset.expect_le_expect fun a _ => leaf_bound hs ..)
    <| Finset.expect_le_expect fun a _ => band_bound ht hL ..) le_rfl
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_const
      Finset.univ_nonempty]
  grw [hs.tail, depth_mean hs]
  apply le_of_eq
  abel
end SweepData
end OAI.NumberTheory.Beal.Calibration
