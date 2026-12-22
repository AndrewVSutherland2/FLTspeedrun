module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous multiplicative extraction

For a shift by `x`, minimize its uniform upper ratio over functions in
the orbit cone dominating the original function. This infimum still
bounds exponential growth along powers of `x`.

On any finite list of coordinates containing the unit, sum the corresponding
translates of a near minimizer. This sum is another majorant in the cone,
so somewhere its ratio nearly attains the infimum. After normalization the
individual ratios are bounded above and their weighted sum is nearly sharp.
Compactness gives equality at every coordinate in the list, and then at
all coordinates. Each new extraction preserves the earlier equalities.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter Topology

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M} (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M} (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  exact h.coeff_le (by simpa using hh)

lemma le (h : OrbitCone p q) {x y : M} (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  exact h.le_mul (by simpa using hh)

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  exact h.le_mul (by simpa using hh)

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) : q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

lemma shift (h : OrbitCone p q) (z) : OrbitCone p (fun y => q (y * z)) :=
  fun a b x y hh => h a b (x * z) (fun i => y i * z) fun t => by
    simpa only [mul_assoc] using hh (z * t)

lemma trans {r} (h : OrbitCone p q) (g : OrbitCone q r) : OrbitCone p r :=
  fun a b x y hh => g a b x y fun z => h.shift z a b x y hh

private def slice (p : M → ℝ) := {q | OrbitCone p q ∧ q 1 = 1}

private lemma compact (hn : ∀ x, 0 ≤ p x)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) : IsCompact (slice p) := by
  choose C h using hb
  have hc : IsClosed {q | OrbitCone p q} := by
    simp only [OrbitCone, Set.ofPred_forall]
    repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact (isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))).of_isClosed_subset
    (hc.inter (isClosed_eq (continuous_apply 1) continuous_const))
    (fun _ hq x _ => ⟨OrbitCone.nonneg hq.1 hn x, OrbitCone.bound hq.1 hq.2 (h x)⟩)

private lemma step (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q ∈ slice p, (∀ y, q (x * y) = q x * q y) ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  classical
  let A := {a : ℝ | ∃ r, OrbitCone p r ∧ p ≤ r ∧ ∀ y, r (x*y) ≤ a * r y}
  let m := sInf A
  obtain ⟨C,hC⟩ := hb x
  have ne : A.Nonempty := ⟨C,p,refl p,le_rfl,hC⟩
  have lo : 0 ∈ lowerBounds A := by
    rintro a ⟨r,_,hr,h⟩
    exact nonneg_of_mul_nonneg_left ((hn _).trans ((hr _).trans (h 1)))
      (zero_lt_one.trans_le (hu.symm.le.trans (hr 1)))
  have hm : 0 ≤ m := le_csInf ne lo
  suffices goal : ∃ q ∈ slice p, ∀ y, q (x*y) = m * q y by
    obtain ⟨q,hq,e⟩ := goal
    have eq : q x = m := by simpa [hq.2] using e 1
    refine ⟨q,hq,by rw [eq]; exact e,fun b h => ?_⟩
    rw [eq] at h
    obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne h
    have pos : 0 < b := hm.trans_lt h
    have na : 0 ≤ a := lo ⟨r,ho,hr,g⟩
    have bd (n : ℕ) : r (x^n) ≤ a^n * r 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        simpa [pow_succ',pow_succ',mul_assoc] using (g _).trans (mul_le_mul_of_nonneg_left ih na)
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg na pos.le)
      ((div_lt_one pos).mpr ha)).mul_const (r 1)
    filter_upwards [t.eventually (gt_mem_nhds (by simp : 0 * r 1 < 1))] with n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos pos n)] at h
    exact (hr _).trans_lt ((bd _).trans_lt h)

  suffices goal : (slice p ∩ ⋂ y, {q | q (x*y) = m * q y}).Nonempty from
    let ⟨q,hq,e⟩ := goal; ⟨q,hq,Set.mem_iInter.mp e⟩
  refine (compact hn hb).inter_iInter_nonempty
    (fun y => {q | q (x*y) = m * q y}) (fun _ => isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro s
  let Y := insert (1 : M) s
  have approx (ε : ℝ) (he : 0 < ε) :
      ∃ q ∈ slice p, (∀ y, q (x*y) ≤ (m+ε) * q y) ∧
        (m-ε) * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q (x*y) := by
    obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right m he)
    let T z := ∑ y ∈ Y, r (y*z)
    have ht : OrbitCone p T := by
      intro I _ c d u v h
      simp only [T, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i y => d i * _)]
      simp_rw [mul_comm _ u, mul_comm _ (v _)]
      exact Finset.sum_le_sum fun y _ => ho.shift y c d u v h
    have hT (z) : p z ≤ T z := by
      have h := Finset.single_le_sum (s := Y) (f := fun y => r (y*z))
        (fun y _ => (hn _).trans (hr _)) (Finset.mem_insert_self 1 s)
      simpa using (show p (1*z) ≤ T z from (hr _).trans h)
    have : ¬ ∀ z, T (x*z) ≤ (m-ε) * T z :=
      fun h => (sub_lt_self m he).not_ge (csInf_le ⟨0,lo⟩ ⟨T,ht,hT,h⟩)
    obtain ⟨z,hz⟩ := not_forall.mp this
    have pos : 0 < r z := by
      by_contra! h
      have e (y) : r (y*z) = 0 := by
        obtain ⟨B,hB⟩ := hb y
        have eq := le_antisymm h ((hn _).trans (hr _))
        have g := OrbitCone.le_mul (ho.shift z) (x := y) (y := 1) (b := B) (by simpa using hB)
        exact le_antisymm (by simpa [eq] using g) ((hn _).trans (hr _))
      simp [T, ← mul_assoc, e] at hz
    refine ⟨fun t => r (t*z) / r z, ⟨?_, by simp [pos.ne']⟩, ?_, ?_⟩
    · intro I _ c d u v h
      simp only [← mul_div_assoc, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (ho.shift z c d u v h) pos.le
    · intro y
      simp only [← mul_div_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right ((g _).trans
        (mul_le_mul_of_nonneg_right ha.le (ho.nonneg hn _))) pos.le
    · simp only [← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ pos.le
      simpa [T, mul_left_comm x, mul_assoc] using (le_of_not_ge hz)

  choose! r hr hle hge using approx
  let l := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ ε : ℝ in l, 0 < ε := hl self_mem_nhdsWithin
  have h0 := tendsto_id'.mpr (hl.trans nhdsWithin_le_nhds)
  obtain ⟨q,hq,h⟩ := (compact hn hb).ultrafilter_le_nhds (l.map r)
    (le_principal_iff.mpr (hp.mono hr))
  have tq := tendsto_pi_nhds.mp (show Tendsto r l (𝓝 q) from h)
  have up (y) : q (x*y) ≤ m * q y := by
    simpa using le_of_tendsto_of_tendsto (tq (x*y)) ((h0.const_add m).mul (tq y))
      (hp.mono fun ε he => hle ε he y)
  have low : m * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q (x*y) := by
    simpa using le_of_tendsto_of_tendsto
      ((h0.const_sub m).mul (tendsto_finsetSum Y fun y _ => tq y))
      (tendsto_finsetSum Y fun y _ => tq (x*y)) (hp.mono hge)
  rw [Finset.mul_sum] at low
  have exactY := (Finset.sum_eq_sum_iff_of_le (s := Y) (fun y _ => up y)).mp
    (le_antisymm (Finset.sum_le_sum fun y _ => up y) low)
  exact ⟨q,hq,Set.mem_iInter₂.mpr fun y hy => exactY y (Finset.mem_insert_of_mem hy)⟩

private lemma inherit_eq {x : M} {a : ℝ} (h : OrbitCone p q)
    (e : ∀ z, p (x*z) = a * p z) (y) : q (x*y) = a * q y := by
  refine le_antisymm (h.le_mul fun z => by rw [mul_assoc, e]) ?_
  rw [← one_mul (q (x*y))]
  exact h.coeff_le fun z => by rw [one_mul, mul_assoc, e]

/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  classical
  obtain ⟨q,hq,e,g⟩ := step hn hu hb x
  let t (y) := {r : M → ℝ | ∀ z, r (y*z) = r y * r z}
  have closed (y) : IsClosed (t y) := by
    unfold t
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  have hq' : OrbitCone p q := hq.1
  have bound {r} (h : OrbitCone p r) (y) : ∃ C, ∀ z, r (y*z) ≤ C * r z := by
    obtain ⟨C,hC⟩ := hb y
    refine ⟨C,fun z => ?_⟩
    simpa using OrbitCone.le_mul (h.shift z) (x := y) (y := 1) (b := C) (by simpa using hC)
  suffices goal : (slice q ∩ ⋂ y, t y).Nonempty by
    obtain ⟨r,⟨hr,h1⟩,hm⟩ := goal
    have h : r x = q x := by simpa [h1] using inherit_eq hr e 1
    exact ⟨⟨⟨r,h1⟩,Set.mem_iInter.mp hm⟩,hq'.trans hr, by simpa [h] using g⟩
  refine (compact (hq'.nonneg hn) (bound hq')).inter_iInter_nonempty _ closed fun s => ?_
  induction s using Finset.induction_on with
  | empty => exact ⟨q,⟨refl q,hq.2⟩,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨r,⟨hr,h1⟩,old⟩ := ih
    have pr : OrbitCone p r := hq'.trans hr
    obtain ⟨u,⟨h,h1⟩,new,_⟩ := step (pr.nonneg hn) h1 (bound pr) y
    refine ⟨u,⟨OrbitCone.trans hr h,h1⟩,Set.mem_iInter₂.mpr fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact new
    have f := inherit_eq h (Set.mem_iInter₂.mp old z hz)
    have eq : u z = r z := by simpa [h1] using f 1
    exact fun w => by rw [f,eq]

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
