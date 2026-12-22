-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib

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

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open Filter Topology
variable {M : Type*} [CommMonoid M] {p q : M → ℝ}
/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone (p q : M → ℝ)  :=
  ∀ {I : Type} [Fintype I] a (b : I → ℝ) x (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone
lemma coeff_le (h : OrbitCone p q) {a b } {x y } (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by simpa using h a (fun _ : Unit => b) x (fun _ => y) <| by simpa 
lemma le_mul (h : OrbitCone p q) {b } {x y } (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := one_mul (q x) ▸ h.coeff_le (by simpa )

lemma le (h : OrbitCone p q) {x y } (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := one_mul (q y) ▸
  h.le_mul <| by simpa 

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x } {b }
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa 

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x } {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) : q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y <| by simpa 

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) x : 0 ≤ q x := by
  rw [← one_mul <| q x, ← zero_mul <| q x]
  apply h.coeff_le
  intro 
  simp; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

lemma shift (h : OrbitCone p q) z : OrbitCone p fun y => q <| y * z :=
  fun a b x y hh => by
  apply h ..
  intro 
  simpa only [mul_assoc] using hh _

lemma trans {r} (h : OrbitCone p q) (g : OrbitCone q r) : OrbitCone p r :=
  fun a b x y hh => g a b x y fun z => h.shift z a b x y hh
def slice (p : M → ℝ) := {q | OrbitCone p q ∧ q 1 = 1}
lemma compact (hn : ∀ x, 0 ≤ p x)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) : IsCompact <| slice p := by
  choose C h using hb
  exact (isCompact_univ_pi fun x => isCompact_Icc ..).of_isClosed_subset
    ((by
    simp only [OrbitCone, Set.ofPred_forall]
    repeat' apply isClosed_iInter
            intro 
    apply isClosed_le
    fun_prop
    fun_prop : IsClosed {q | OrbitCone ..}).inter <| isClosed_eq (continuous_apply 1)
      continuous_const)
    fun _ hq x _ => ⟨OrbitCone.nonneg hq.1 hn x, OrbitCone.bound hq.1 hq.2 <| h x⟩

lemma step (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) x :
    ∃ q ∈ slice p, (∀ y, q (x * y) = q x * q y) ∧
      ∀ b, q x < b → ∀ᶠ n  in atTop, p (x ^ n) < b ^ n := by
  classical
  let A := {a  | ∃ r, OrbitCone p r ∧ p ≤ r ∧ ∀ y, r (x*y) ≤ a * r y}
  let m := sInf A
  obtain ⟨C,hC⟩ := hb x
  have ne : A.Nonempty := ⟨C,p,refl p,le_rfl,hC⟩
  have lo : 0 ∈ lowerBounds A
  rintro a ⟨r,_,hr,h⟩
  exact nonneg_of_mul_nonneg_left ((hn _).trans <| (hr _).trans <| h 1)
    <| zero_lt_one.trans_le <| hu.symm.le.trans <| hr 1
  suffices goal : ∃ q ∈ slice p, ∀ y, q (x*y) = m * q y by
    obtain ⟨q,hq,e⟩ := goal
    have eq  := by simpa [hq.2] using e 1
    use q, hq
    constructor
    rwa [eq]
    intro b h
    rw [eq] at h
    obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne h
    have pos  := (le_csInf ne lo).trans_lt h
    have na  := lo ⟨r,ho,hr,g⟩
    have bd n : r (x^n) ≤ a^n * r 1
    induction n with
    | zero 
    | succ n ih =>
      simpa [pow_succ',mul_assoc] using (g _).trans <| mul_le_mul_of_nonneg_left ih na
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg na pos.le)
      <| (div_lt_one pos).mpr ha).mul_const _).eventually <| gt_mem_nhds (by simp : 0 * r 1 < 1)]
        with n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one <| pow_pos pos n] at h
    exact (hr _).trans_lt <| (bd _).trans_lt h

  suffices goal : (slice p ∩ ⋂ y, {q | q _ = m * q y}).Nonempty from
    let ⟨q,hq,e⟩ := goal; ⟨q,hq,Set.mem_iInter.mp e⟩
  apply (compact hn hb).inter_iInter_nonempty _ fun _ => by
    apply isClosed_eq
    fun_prop
    fun_prop
  intro s
  let Y := insert 1 s
  have approx ε (he : 0 < ε) :
      ∃ q ∈ slice p, (∀ y, q (x*y) ≤ (m+ε) * q y) ∧
        (m-ε) * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q (x*y)
  obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne <| lt_add_of_pos_right m he
  let T z := ∑ y ∈ Y, r (y*z)
  have hT z  := by
    simpa using (hr _).trans <| Finset.single_le_sum  (f := fun y => r <| y*z)
      (fun y _ => (hn _).trans <| hr _) <| Finset.mem_insert_self 1 s
  obtain ⟨z,hz⟩ := not_forall.mp fun h => (sub_lt_self m he).not_ge <| csInf_le ⟨0,lo⟩ ⟨T,by
    intro I _ c d u v h
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm ]
    simp_rw [mul_comm .., mul_comm _ <| v _]
    exact Finset.sum_le_sum fun y _ => ho.shift y c d u v h,hT,h⟩
  have pos : 0 < r z
  by_contra! h
  have e y : r (y*z) = 0
  obtain ⟨B,hB⟩ := hb y
  have g := OrbitCone.le_mul (ho.shift z)  (y := 1)  <| by simpa 
  apply le_antisymm _ <| (hn _).trans <| hr _
  simpa [le_antisymm h <| (hn _).trans <| hr _] using g
  simp [T, ← mul_assoc, e] at hz
  refine ⟨fun t => r (t*z) / r z, ⟨?_, by simp [pos.ne']⟩, ?_, ?_⟩
  intro I _ c d u v h
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (ho.shift z c d u v h) pos.le
  intro 
  simp  [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right ((g _).trans
    <| mul_le_mul_of_nonneg_right ha.le <| ho.nonneg hn _) pos.le
  simp only [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pos.le
  simpa [mul_left_comm x, mul_assoc] using le_of_not_ge hz

  choose! r hr hle hge using approx
  let l := Ultrafilter.of <| 𝓝[>] (0 : ℝ)
  have hl : (l : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ ε : ℝ in l, 0 < ε := hl self_mem_nhdsWithin
  have h0 := tendsto_id'.mpr <| hl.trans nhdsWithin_le_nhds
  obtain ⟨q,hq,h⟩ := (compact hn hb).ultrafilter_le_nhds (l.map r)
    <| le_principal_iff.mpr <| hp.mono hr
  have tq := tendsto_pi_nhds.mp <| h
  have up y  := by
    simpa using le_of_tendsto_of_tendsto (tq _) ((h0.const_add m).mul <| tq y)
      <| hp.mono fun ε he => hle ε he y
  have low  := by
    simpa using le_of_tendsto_of_tendsto
      ((h0.const_sub m).mul <| tendsto_finsetSum Y fun y _ => tq y)
      (tendsto_finsetSum Y fun y _ => tq _) <| hp.mono hge
  rw [Finset.mul_sum] at low
  use q, hq, Set.mem_iInter₂.mpr fun y hy => (Finset.sum_eq_sum_iff_of_le  fun y _ => up y).mp
    (le_antisymm (Finset.sum_le_sum fun y _ => up y) low) y <| Finset.mem_insert_of_mem hy

lemma inherit_eq {x } {a } (h : OrbitCone p q)
    (e : ∀ z, p (x*z) = a * p z) y : q (x*y) = a * q y := by
  apply le_antisymm <| h.le_mul fun z => by rw [mul_assoc, e]
  exact one_mul (q <| x*y) ▸ h.coeff_le fun z => by rw [one_mul, mul_assoc, e]

/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) x :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n  in atTop, p (x ^ n) < b ^ n := by
  classical
  obtain ⟨q,hq,e,g⟩ := step hn hu hb x
  let t y := {r : M → ℝ | ∀ z, r (y*z) = r y * r z}
  have closed y : IsClosed <| t y
  unfold t
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro 
  apply isClosed_eq
  fun_prop
  fun_prop
  have hq' : OrbitCone .. := hq.1
  have bound {r} (h : OrbitCone p r) y : ∃ C, ∀ z, r (y*z) ≤ C * r z
  obtain ⟨C,hC⟩ := hb y
  use C
  intro z
  simpa using OrbitCone.le_mul (h.shift z)  (y := 1)  <| by simpa 
  suffices goal : (slice q ∩ ⋂ y, t y).Nonempty by
    obtain ⟨r,⟨hr,h1⟩,hm⟩ := goal
    use ⟨.mk r h1,Set.mem_iInter.mp hm⟩, hq'.trans hr
    simpa [by simpa [h1] using inherit_eq hr e 1] using g
  apply (compact (hq'.nonneg hn) <| bound hq').inter_iInter_nonempty _ closed
  intro s
  induction s using Finset.induction_on with
  | empty => use q
             constructor
             use refl q, hq.2
             simp
  | insert y s _ ih =>
    obtain ⟨r,⟨hr,h1⟩,old⟩ := ih
    have pr : OrbitCone .. := hq'.trans hr
    obtain ⟨u,⟨h,h1⟩,new,_⟩ := step (pr.nonneg hn) h1 (bound pr) y
    use u, ⟨OrbitCone.trans hr h,h1⟩, Set.mem_iInter₂.mpr fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl|hz
    assumption
    have f := inherit_eq h <| Set.mem_iInter₂.mp old z hz
    intro 
    rw [f,(by simpa [h1] using f 1 : )]
end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
