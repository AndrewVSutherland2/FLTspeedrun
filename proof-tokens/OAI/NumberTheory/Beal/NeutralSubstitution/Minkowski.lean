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
  have ht : a 0 * t = a 0 * b 1 - a 1 * b 0 := by
    dsimp [t, z]; field_simp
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
  funext i
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
    Fin.mk_one, c] <;> field_simp <;> grind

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
  choose u hu hl using fun i => round_rate v (B.w i) E (he.imp_right fun h => ⟨h.1, h.2 i⟩)
  let a (i) := u i • B.b i
  let D := a 0 0 * a 1 1 - a 0 1 * a 1 0
  have hD : v.abv D = v.abv (u 0) * v.abv (u 1) := by
    rw [show D = u 0 * u 1 * B.det by simp [D, a, det]; ring, map_mul, map_mul, hd, mul_one]
  have hD' : exp (B.vol - 2 * E) ≤ v.abv D := by
    rw [hD, vol, Fin.sum_univ_two, show B.w 0 + B.w 1 - 2 * E =
      (B.w 0 - E) + (B.w 1 - E) by ring, exp_add]
    exact mul_le_mul (hl 0) (hl 1) (exp_pos _).le (v.abv.nonneg _)
  have hn : D ≠ 0 := v.abv.pos_iff.mp ((exp_pos _).trans_le hD')
  have lift (c d : K) (hc : v.abv c ≤ 1) (hd : v.abv d ≤ 1) : B.Contains v (c • a 0 + d • a 1) := by
    refine ⟨fun i => ![c,d] i * u i, fun i => ?_, ?_⟩
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (by fin_cases i; exact hc; exact hd)).trans
        (hu i)
    · simp [Fin.sum_univ_two, a, mul_smul]
  have tri : ∃ l t z : K, v.abv (l * t) = v.abv D ∧
      ∀ x : Row K, v.abv (x 0) ≤ v.abv l → v.abv (x 1 - z * x 0) ≤ v.abv t → B.Contains v x := by
    rcases le_total (v.abv (a 1 0)) (v.abv (a 0 0)) with h|h
    · obtain ⟨l,t,z,e,g⟩ := pivot v _ _ hn h lift
      exact ⟨l,t,z,congrArg v.abv e,g⟩
    · have h' : a 1 0 * a 0 1 - a 1 1 * a 0 0 = -D := by unfold D; ring
      obtain ⟨l,t,z,e,g⟩ := pivot v (a 1) (a 0) (by rw [h']; exact neg_ne_zero.mpr hn) h
        (P := B.Contains v) (fun c d hc hd => by rw [add_comm]; exact lift d c hd hc)
      exact ⟨l,t,z,by rw [e, h', map_neg_eq_map],g⟩
  obtain ⟨l,t,z,e,g⟩ := tri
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
  refine ⟨log 2 + |spanLoss K| - spanLoss K + fieldLoss K + mean (away E), ?_⟩
  intro F hc hd he r m hm hf hi
  choose l t z hs hv hl ht hbox using fun v => triangle (F v) v (hd v) (E := E v)
    (by grind)
  have h0 := (hE.and hc).mono (fun v h => hs v h.1 h.2)
  have hl0 := h0.mono fun _ h => h.1
  have ht0 := h0.mono fun _ h => h.2.1
  have hm' : m ≤ mean (away l) + mean (away t) + 2 * mean (away E) := by
    refine hm.le (((light_away hl0).hasMean.add (light_away ht0).hasMean).add
      ((light_away hE).hasMean.const_mul 2)) ?_
    rintro (v|v)
    · simpa [away] using hi v
    · exact (hf v).trans (hv v)
  obtain ⟨b,hb0,hb,hb'⟩ := scaled ht0 ht
  by_cases hle : mean (away l) ≤ mean (away t)
  · refine ⟨![0,b], fun h => hb0 (congrFun h 1), fun v => hbox v _
      (by simpa using (exp_pos (l v)).le) (by simpa using hb v), fun w i => ?_⟩
    fin_cases i
    · simpa using (exp_pos _).le
    · exact (hb' w).trans
        (exp_le_exp.mpr (by linarith [abs_nonneg (spanLoss K), log_pos one_lt_two]))
  obtain ⟨a,ha0,ha,ha'⟩ := scaled hl0 hl
  let s := (mean (away l) - mean (away t)) / 2
  obtain ⟨c,hc⟩ := FinPlace.strong_approx (fun v => z v * a / b)
    (h0.mono fun v h => by rw [h.2.2, zero_mul, zero_div])
    (fun _ => zero_lt_one) (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨x,y,hx0,hx,hy,hx',hy'⟩ := grid c (show 0 ≤ s by unfold s; linarith)
  refine ⟨![a*x,b*(c*x-y)], fun h => mul_ne_zero ha0 hx0 (congrFun h 0), fun v => ?_, ?_⟩
  · have hx := (FinPlace.isIntegral_iff x).mp hx v
    apply hbox
    · rw [Matrix.cons_val_zero, map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) hx).trans (ha v)
    change v.abv (b*(c*x-y) - z v*(a*x)) ≤ _
    rw [show b*(c*x-y) - z v*(a*x) = b*((c-z v*a/b)*x-y) by field_simp; ring, map_mul]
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
      unfold s; linarith [le_abs_self (spanLoss K)]
    · refine (mul_le_mul (hb' w) (hy' w) (w.1.nonneg _) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      unfold s; linarith [le_abs_self (spanLoss K), log_pos one_lt_two]
end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
