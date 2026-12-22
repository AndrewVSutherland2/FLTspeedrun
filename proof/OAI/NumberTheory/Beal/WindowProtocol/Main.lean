module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Gauss.LocalModel
public import OAI.NumberTheory.Beal.Sensor.Read
public import OAI.NumberTheory.Beal.WindowProtocol.Fee

import OAI.NumberTheory.Beal.Bose.Gauss
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowProtocol.Balance
import OAI.NumberTheory.Beal.WindowProtocol.Transmit

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Zoom
open Cone WindowPrice OAI.NumberTheory.Transcendence.Arith Asymptotic Filter Topology
open scoped BigOperators

/-- Remove a common error from the two sides of the weighted inequality.
This limit uses only the finite sum of the weights. -/
private lemma close_error {ι : Type} (V : Finset ι) (w f : ι → ℝ) (a b : ℝ)
    (he : ∀ ε : ℝ, 0 < ε → ∑ i ∈ V, w i * (f i - ε) ≤ a + ε + b) :
    ∑ i ∈ V, w i * f i ≤ a + b := by
  have ht : Tendsto (fun ε : ℝ => a + ε + b + (∑ i ∈ V, w i) * ε)
      (𝓝[>] 0) (𝓝 (a + b)) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.const_add a).add_const b).add (h.const_mul (∑ i ∈ V, w i)))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := he ε hε
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  exact sub_le_iff_le_add.mp h

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
variable {v : FinPlace K} {κ h : ℝ} [Costs] [Bose] [Profiles]

private lemma net (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (b : L.I → ℝ) (hb : ∃ g > 0, ∀ k, L.b k = g * b k) (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.bid h δ 0 true e L a b T - P.bid h δ 0 false e L a b T)
      (P.cost L δ) := by
  intro ε hε
  refine (P.near_bid e v κ hh δ 0 (half_pos hε)).mono fun T ht => ?_
  simpa only [sub_sub_sub_cancel_right, ↓reduceIte, Bool.false_eq_true, sub_zero]
    using (ht true L b hb a he ha).diff (ht false L b hb a he ha)

public lemma covary (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (he : a.emb.comp e = L.emb) (ha : ∀ k, a.Generic (L.lab k).toPriceAt)
    (δ : D → ℝ) {g : ℝ} (hg : 0 < g) :
    P.cost (L.scale g hg) δ = g⁻¹ * (P.scale g g⁻¹ (inv_pos.mpr hg)).cost L δ := by
  refine (net P e (L.scale g hg) (a.scale g) he (fun k => (ha k).scale hg)
    L.b ⟨g, hg, fun _ => rfl⟩ one_pos δ).eq
    ((net (P.scale g g⁻¹ (inv_pos.mpr hg)) e L a he ha
      L.b ⟨1, one_pos, fun _ => (one_mul _).symm⟩ (mul_pos hg one_pos) δ).smul
        (inv_pos.mpr hg)) ?_
  intro T
  rw [Mux.bid_scale, Mux.bid_scale, smul_sub]
  rfl

variable (hs : S.Valid)
include hs

private lemma ice_net (v : FinPlace K) (hh : 0 < h) (δ : D → ℝ) :
    Tracks (fun T => P.frozen h δ 0 true Z T - P.frozen h δ 0 false Z T)
      (P.cost (Z.coldLab v) δ) := by
  rw [P.frozen_eq _ _ _ _ _ hs v, P.frozen_eq _ _ _ _ _ hs v]
  exact net P e (Z.coldLab v) S.arena rfl (fun k => S.generic_lab (Z.cold v k))
    (fun k => Z.b k) ⟨1, one_pos, fun _ => (one_mul _).symm⟩ hh δ

public lemma homogeneous (v : FinPlace K) {g : ℝ} (hg : 0 < g) :
    (P.scale g 1 one_pos).cost (Z.coldLab v) 0 = g * P.cost (Z.coldLab v) 0 := by
  refine (ice_net Z _ hs v (mul_pos hg one_pos) 0).eq ((ice_net Z P hs v one_pos 0).smul hg) ?_
  intro T
  rw [smul_sub, ← P.frozen_scale _ _ _ _ _ hs hg, ← P.frozen_scale _ _ _ _ _ hs hg,
    smul_zero, smul_zero]

/-- Baseline in a particular cold laboratory. -/
private def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

private lemma ice (v : FinPlace K) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 δ β true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ - P.correction v 0 β) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  exact (P.near_bid e v 0 one_pos δ β hε).mono fun _ ht => ht true (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))

private lemma ice₀ (v : FinPlace K) (δ : D → ℝ) :
    Tracks (fun T => P.frozen 1 δ 0 true Z T - bench Z P v T)
      (P.cost (Z.coldLab v) δ) := by simpa [Mux.correction] using ice Z P hs v δ 0

variable [UnivBose]

private lemma melt (v₀ v : FinPlace K) (hk : 0 < κ) (δ : D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) δ - P.dues κ v) ε := by
  refine (P.near_bid e v κ one_pos δ 0 hε).mono fun T ht z => ?_
  have hb : bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) :=
    congrArg (Asymptotic.mk Z.U) (funext fun k =>
      congrArg (fun μ => P.baseCost 1 T (Z.b k) 0 (fun I => μ I (Z.b k)))
        (UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
          (Z.cold v₀ k) (z k) ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl))
  have hc : P.correction v κ 0 = P.dues κ v := by simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, hb]
  exact ht true (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (z k))

public lemma dominance (v₀ : FinPlace K) (hd : ∀ i, (P.win i).d = 1)
    (hk : 0 < κ) (z : Z.Z v κ) (δ : D → ℝ) :
    P.cost (Z.thermalLab hk z) δ ≤ P.cost (Z.coldLab v₀) δ := by
  have ht : Tracks (fun T => P.warm 1 δ 0 true Z z T - bench Z P v₀ T)
      (P.cost (Z.thermalLab hk z) δ - P.dues κ v) :=
    fun _ hε => (melt Z P hs v₀ v hk δ hε).mono fun _ h => h z
  rw [show P.dues κ v = 0 by simp [Mux.dues, hd], sub_zero] at ht
  exact ht.le (ice₀ Z P hs v₀ δ) (fun T => sub_le_sub (PowerPrice.warm_le Z _ _ hs hk z) le_rfl)

variable [Degree.PenaltyTheory]

public theorem sheet (v₀ : FinPlace K) {V : Finset (FinPlace K)} (hc : P.Covered V) (hk : 0 < κ) :
    ∑ v ∈ V, v.place.weight *
        (P.cost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0)) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * P.fee := by
  refine P.payable hc hk fun α => ?_
  let C := P.cost (Z.coldLab v₀) 0
  -- Match the order of the two differences in the local estimates.
  let g (v) (z : Z.Z v κ) := C - (P.cost (Z.thermalLab hk z) 0 - P.dues κ v)
  let H (σ) := P.cost (Z.coldLab v₀) (P.discount κ) - C - P.offset κ α σ
  refine close_error V (fun v => v.place.weight) _ _ _ fun ε hε => ?_
  -- The three approximations below use the same baseline. Taking differences
  -- cancels it and turns two half-errors into one error ε.
  have hx := half_pos (show 0 < ε from hε)
  have base := (P.eventually_payable Z v₀ hs).and (ice₀ Z P hs v₀ 0 _ hx)
  have warm := V.eventually_all.mpr (fun v _ => melt Z P hs v₀ v hk 0 hx)
  have cold := eventually_all.mpr (fun σ => ice Z P hs v₀ (P.discount κ) (P.beta κ α σ) _ hx)
  refine (base.and (warm.and cold)).exists.elim fun T bounds => ?_
  have hp := bounds.1.1
  have h₀ := bounds.1.2
  have hv := bounds.2.1
  have hσ := bounds.2.2
  let (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := PowerPrice.pf Z _ _ hs P.weight_pos hp
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    (fun _ => P.rms_rig e 1 T) V hk α (fun v z => g v z - ε)
    (fun v _ => (P.bounded 0 v κ).elim fun M h =>
      ((Mean.Bdd.const _).sub (Mean.Bdd.sub ⟨M,fun _ => h _⟩ (.const _))).sub (.const _))
    (fun v h z => (h₀.diff (hv v h z)).lower)
    (fun σ => H σ + ε) (fun σ => by
      rw [P.shift, show H σ = (P.cost (Z.coldLab v₀) (P.discount κ) -
        P.correction v₀ 0 (P.beta κ α σ)) - C by simp [H,
          Mux.correction, Mux.offset, sub_right_comm]]
      exact ((hσ σ).diff h₀).upper)
  have diff (x y z : ℝ) : x - (y - z) = x - y + z := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
  simpa only [g, H, C, Mean.add, Mean.sub, Mean.const, diff, Finset.expect_add_distrib,
    Fintype.expect_const] using h

end OAI.NumberTheory.Beal.Gauss.Zoom
