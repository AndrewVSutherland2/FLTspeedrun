module -- Revised for ShortFLT9, adapted from OpenAI.
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski

import OAI.NumberTheory.Transcendence.Arith.Place.Approx

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

/-- A (two-entry) row. -/
abbrev Row (R : Type*) := Fin 2 → R

/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure Box (K : Type) where
  b : Fin 2 → Row K
  w : Fin 2 → ℝ

namespace Box

omit [NumberField K] in
/-- Standard box. -/
def std : Box K := ⟨Pi.basisFun K _, 0⟩

variable (B : Box K) (v : FinPlace K)

omit [NumberField K] in
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
def vol : ℝ := ∑ i, B.w i

def UnitDet : Prop := v.abv B.det = 1

def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)

def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i

@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩

lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) : v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i

/-!
## Triangularization

Scale the frame rows by elements whose absolute values are the two rounded
radii. Pivot on the larger first entry. In the resulting triangle, fixing
the first coordinate leaves just one scalar condition on the second.
-/

private lemma pivot (a b : Row K) (hd : a 0 * b 1 - a 1 * b 0 ≠ 0) (hp : v.abv (b 0) ≤ v.abv (a 0))
    {P : Row K → Prop} (hP : ∀ c d, v.abv c ≤ 1 → v.abv d ≤ 1 → P (c • a + d • b)) :
    ∃ l t z : K, l * t = a 0 * b 1 - a 1 * b 0 ∧
      ∀ x, v.abv (x 0) ≤ v.abv l → v.abv (x 1 - z * x 0) ≤ v.abv t → P x := by
  have h : a 0 ≠ 0 := fun h => hd (by
    rw [h, map_zero] at hp
    simp [h, v.abv.eq_zero.mp (le_antisymm hp (v.abv.nonneg _))])
  let z := a 1 / a 0
  let t := b 1 - z * b 0
  have hz : z * a 0 = a 1 := div_mul_cancel₀ _ h
  have ht : a 0 * t = a 0 * b 1 - a 1 * b 0 := by
    unfold t
    rw [mul_sub, ← mul_assoc, mul_comm (a 0) z, hz]
  have ht' : t ≠ 0 := right_ne_zero_of_mul (ht.trans_ne hd)
  refine ⟨a 0, t, z, ht, fun x hx hy => ?_⟩
  let d := (x 1 - z * x 0) / t
  let c := (x 0 - d * b 0) / a 0
  have hd' : v.abv d ≤ 1 := by rwa [map_div₀, div_le_one (v.abv.pos ht')]
  have hc : v.abv c ≤ 1 := by
    rw [map_div₀, div_le_one (v.abv.pos h), sub_eq_add_neg]
    refine (v.isNonarchimedean ..).trans (max_le hx ?_)
    simpa [map_neg_eq_map, map_mul] using (mul_le_of_le_one_left (v.abv.nonneg _) hd').trans hp
  suffices x = c • a + d • b from this.symm ▸ hP c d hc hd'
  -- Back substitution in the two coordinates.
  have h₀ : c * a 0 + d * b 0 = x 0 := by
    unfold c
    rw [div_mul_cancel₀ _ h, sub_add_cancel]
  have h₁ : d * t = x 1 - z * x 0 := div_mul_cancel₀ _ ht'
  apply funext
  refine Fin.forall_fin_two.mpr ⟨h₀.symm, ?_⟩
  change x 1 = c * a 1 + d * b 1
  calc
    x 1 = d * t + z * x 0 := (eq_sub_iff_add_eq.mp h₁).symm
    _ = c * a 1 + d * b 1 := by
      rw [← h₀, mul_add z, add_comm (z * (c * a 0)), ← add_assoc, mul_left_comm z d,
        ← mul_add d, show t + z * b 0 = b 1 from sub_add_cancel .., mul_left_comm z c, hz, add_comm]

/-- Round down, charging at most one value-group step. -/
private lemma round_rate (r E : ℝ) (h : E = log v.step ∨ (E = 0 ∧ ∃ a, v.abv a = exp r)) :
    ∃ a : K, v.abv a ≤ exp r ∧ exp (r - E) ≤ v.abv a := by
  rcases h with rfl | ⟨rfl, a, ha⟩
  · obtain ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow (exp_pos r) v.one_lt_step
    obtain ⟨a, ha⟩ := v.exists_abv_eq_step_zpow n
    rw [zpow_add_one₀ v.step_pos.ne'] at h₂
    exact ⟨a, ha.trans_le h₁, by
      rw [ha, exp_sub, exp_log v.step_pos, div_le_iff₀ v.step_pos]; exact h₂.le⟩
  · exact ⟨a, ha.le, by rw [sub_zero, ha]⟩

private lemma triangle (hd : B.UnitDet v) {E : ℝ} (he : E = log v.step ∨ (E = 0 ∧ B.Exact v)) :
    ∃ l t : ℝ, ∃ z : K, (E = 0 → B = std → l = 0 ∧ t = 0 ∧ z = 0) ∧
      B.vol ≤ l + t + 2 * E ∧ (∃ a, v.abv a = exp l) ∧ (∃ a, v.abv a = exp t) ∧
      ∀ x : Row K, v.abv (x 0) ≤ exp l → v.abv (x 1 - z * x 0) ≤ exp t → B.Contains v x := by
  by_cases hs : E = 0 ∧ B = std
  · obtain ⟨rfl, rfl⟩ := hs
    refine ⟨0, 0, 0, by simp, by simp, ⟨1, by simp⟩, ⟨1, by simp⟩, fun x hx hy =>
      ⟨x, ?_, ?_⟩⟩
    · exact Fin.forall_fin_two.mpr ⟨hx, by simpa [std] using hy⟩
    · simpa [std] using ((Pi.basisFun K _).sum_repr x).symm
  choose u bounds using fun i => round_rate v (B.w i) E (he.imp_right fun h => ⟨h.1, h.2 i⟩)
  let a (i) := u i • B.b i
  let D := a 0 0 * a 1 1 - a 0 1 * a 1 0
  have hD : v.abv D = v.abv (u 0) * v.abv (u 1) := by
    have scale : D = u 0 * u 1 * B.det := by
      simp only [D, a, det, Pi.smul_apply, smul_eq_mul, mul_sub]
      rw [mul_mul_mul_comm (u 0) (B.b 0 0), mul_mul_mul_comm (u 0) (B.b 0 1)]
    rw [scale, map_mul, map_mul, hd, mul_one]
  have hD' : exp (B.vol - 2 * E) ≤ v.abv D := by
    rw [hD, vol, Fin.sum_univ_two, two_mul, ← sub_add_sub_comm, exp_add]
    exact mul_le_mul (bounds 0).2 (bounds 1).2 (exp_pos _).le (v.abv.nonneg _)
  have hn : D ≠ 0 := v.abv.pos_iff.mp ((exp_pos _).trans_le hD')
  have lift (c d : K) (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v (c • a 0 + d • a 1) := by
    refine ⟨fun i => ![c,d] i * u i, fun i => ?_, ?_⟩
    · rw [map_mul]
      have hcd : ∀ i : Fin 2, v.abv (![c,d] i) ≤ 1 := Fin.forall_fin_two.mpr ⟨hc,hd⟩
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (hcd i)).trans (bounds i).1
    · simp [Fin.sum_univ_two, a, mul_smul]
  have tri : ∃ l t z : K, v.abv (l * t) = v.abv D ∧
      ∀ x : Row K, v.abv (x 0) ≤ v.abv l → v.abv (x 1 - z * x 0) ≤ v.abv t → B.Contains v x := by
    rcases le_total (v.abv (a 1 0)) (v.abv (a 0 0)) with h|h
    · obtain ⟨l,t,z,step⟩ := pivot v _ _ hn h lift
      exact ⟨l, t, z, congrArg v.abv step.1, step.2⟩
    · have h' : a 1 0 * a 0 1 - a 1 1 * a 0 0 = -D := by
        unfold D
        rw [neg_sub, mul_comm (a 1 0), mul_comm (a 1 1)]
      obtain ⟨l,t,z,step⟩ := pivot v (a 1) (a 0) (by rw [h']; exact neg_ne_zero.mpr hn) h
        (P := B.Contains v) (fun c d hc hd => by rw [add_comm]; exact lift d c hd hc)
      exact ⟨l, t, z, by rw [step.1, h', map_neg_eq_map], step.2⟩
  obtain ⟨l,t,z,htz⟩ := tri
  have e := htz.1
  have g := htz.2
  have hlt := (exp_pos _).trans_le (hD'.trans_eq e.symm)
  rw [map_mul] at hlt
  have hp := pos_of_mul_pos_left hlt (v.abv.nonneg _)
  have hq := pos_of_mul_pos_right hlt (v.abv.nonneg _)
  refine ⟨log (v.abv l), log (v.abv t), z, fun h h' => (hs ⟨h,h'⟩).elim, ?_,
    ⟨l, (exp_log hp).symm⟩, ⟨t, (exp_log hq).symm⟩, by rwa [exp_log hp, exp_log hq]⟩
  rwa [← sub_le_iff_le_add, ← exp_le_exp, exp_add, exp_log hp, exp_log hq, ← map_mul, e]

/-!
After triangularization, scale the two coordinates separately. An integral
basis grid trades excess accuracy on the first coordinate for accuracy on the second.
-/

/-- Minkowski bound.

Given local boxes with frames of unit determinant at the finite places, find
a simultaneous nonzero row whose archimedean size (sup norm) is controlled
by mean log-volume. The constant is uniform if the radii are realizable off
a fixed finite set; the boxes are standard off a variable finite set. -/
lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  let E (v : FinPlace K) := if v ∈ A then log v.step else 0
  have hE : ∀ᶠ v in cofinite, E v = 0 :=
    hA.eventually_cofinite_notMem.mono fun _ h => ite_eq_right h
  refine ⟨fieldLoss K + (log 2 + spanLoss K) + mean (away E), ?_⟩
  intro F hc hd he r m hm hf hi
  choose l t z data using fun v => triangle (F v) v (hd v) (E := E v)
    (by
      unfold E
      split
      · exact .inl rfl
      · exact .inr ⟨rfl, he v ‹_›⟩)
  have hbox (v) := (data v).2.2.2.2
  have h0 := (hE.and hc).mono (fun v h => (data v).1 h.1 h.2)
  have hl0 := h0.mono fun _ h => h.1
  have ht0 := h0.mono fun _ h => h.2.1
  have hm' : m ≤ mean (away l) + mean (away t) + 2 * mean (away E) := by
    refine hm.le (((light_away hl0).hasMean.add (light_away ht0).hasMean).add
      ((light_away hE).hasMean.const_mul 2)) ?_
    rintro (v|v)
    · simpa [away] using hi v
    · exact (hf v).trans (data v).2.1
  refine (scaled ht0 (fun v => (data v).2.2.2.1)).elim fun b right => ?_
  have hb0 := right.1
  have hb := right.2.1
  have hb' := right.2.2
  have hlog : 0 < log 2 := log_pos one_lt_two
  -- Both coordinates will have effective mean q after balancing.
  let q := (mean (away l) + mean (away t)) / 2
  have hq : m / 2 ≤ q + mean (away E) := by
    rw [div_le_iff₀ two_pos, add_mul, div_mul_cancel₀ _ two_ne_zero, mul_comm _ 2]
    exact hm'
  have budget (d : ℝ) (hd : d ≤ log 2 + spanLoss K) :
      fieldLoss K - q + d ≤
        fieldLoss K + (log 2 + spanLoss K) + mean (away E) - m/2 := by
    rw [le_sub_iff_add_le]
    refine (add_le_add (add_le_add le_rfl hd) hq).trans_eq ?_
    rw [← add_assoc, add_right_comm _ _ q, sub_add_cancel]
  -- Balance the two means by a single application of the grid estimate.
  refine (scaled hl0 (fun v => (data v).2.2.1)).elim fun a left => ?_
  have ha0 := left.1
  have ha := left.2.1
  have ha' := left.2.2
  let s := (mean (away l) - mean (away t)) / 2
  obtain ⟨c,hc⟩ := FinPlace.strong_approx (fun v => z v * a / b)
    (h0.mono fun v h => by rw [h.2.2, zero_mul, zero_div])
    (fun _ => zero_lt_one) (Eventually.of_forall fun _ => le_rfl)
  refine (grid c s).elim fun x row => row.elim fun y hgrid => ?_
  have hx0 := hgrid.1
  have hx := hgrid.2.1
  have hy := hgrid.2.2.1
  have hx' := hgrid.2.2.2.1
  have hy' := hgrid.2.2.2.2
  have hlq : mean (away l) - s = q := by
    unfold q s
    rw [add_div, sub_div, sub_sub_eq_add_sub, add_sub_right_comm, sub_half]
  have htq : mean (away t) + s = q := by
    unfold q s
    rw [add_div, sub_div, ← add_sub_assoc, add_comm, add_sub_assoc, sub_half]
  refine ⟨![a*x,b*(c*x-y)], ?_, fun v => ?_, ?_⟩
  · intro h
    have e : x = 0 := (mul_eq_zero.mp (show a*x = 0 from congrFun h 0)).resolve_left ha0
    have f : c*x-y = 0 := (mul_eq_zero.mp (show b*(c*x-y) = 0 from congrFun h 1)).resolve_left hb0
    exact hx0 e (by simpa [e] using f)
  · have hx := (FinPlace.isIntegral_iff x).mp hx v
    apply hbox
    · rw [Matrix.cons_val_zero, map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) hx).trans (ha v)
    change v.abv (b*(c*x-y) - z v*(a*x)) ≤ _
    have residual : b*(c*x-y) - z v*(a*x) = b*((c-z v*a/b)*x-y) := by
      rw [sub_mul, sub_right_comm, mul_sub b (c * x - y), ← mul_assoc b (z v*a/b),
        mul_div_cancel₀ _ hb0, mul_assoc (z v)]
    rw [residual, map_mul]
    refine (mul_le_of_le_one_right (v.abv.nonneg _) ?_).trans (hb v)
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_right (v.abv.nonneg _) hx).trans (hc v)
    · rw [map_neg_eq_map]; exact (FinPlace.isIntegral_iff y).mp hy v
  · intro w
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
    · refine (mul_le_mul (ha' w) (hx' w) (w.1.nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      rw [add_assoc s, ← add_assoc _ s, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, hlq]
      exact budget _ le_rfl
    · refine (mul_le_mul (hb' w) (hy' w) (w.1.nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      rw [← add_assoc _ (-s), ← sub_eq_add_neg, ← sub_add_eq_sub_sub, htq]
      exact budget _ (le_add_of_nonneg_left hlog.le)

end Box

end OAI.NumberTheory.Beal.NeutralSubstitution
