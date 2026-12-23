-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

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
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open Filter Topology
variable {«M»} [CommMonoid «M»] {«p» q : «M» → ℝ}
/-- `q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`. -/
def OrbitCone («p» q : «M» → ℝ)  :=
  ∀ {I : Type} [Fintype I] a (b : I → ℝ) x (y : I → «M»),
    (Q t a * «p» M x t ≤ S i b i * «p» M F y i t) →
      a * q x ≤ S i b i * q F y i

namespace OrbitCone
section
variable (h : OrbitCone «p» q)
include h
lemma coeff_le {a b x y } (hh : Q t a * «p» M x t ≤ b * «p» M y t) :
    a * q x ≤ b * q y := by simpa using h a (fun _ : Unit => b) x G Function.const _ y <| by simpa
lemma le_mul {b x y } (hh : Q t «p» M x t ≤ b * «p» M y t) :
    q x ≤ b * q y := one_mul F q x ▸ h.coeff_le (by simpa )

lemma le {x y } (hh : Q t «p» M x t ≤ «p» M y t) : q x ≤ q y := one_mul F q y ▸
  h.le_mul <| by simpa

lemma bound (hq : q 1 = 1) {x b }
    (hh : Q t «p» M x t ≤ b * «p» t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa

lemma le_sum {I : Type} [Fintype I] {x } {y : I → «M»}
    (hh : Q t «p» M x t ≤ S i «p» M F y i t) : q x ≤ S i q F y i := by
  simpa using h 1 G Function.const _ 1 x y <| by simpa

lemma nonneg (hp : Q x Z «p» x) x : Z q x := by
  rw [← one_mul <| q x, ← zero_mul <| q x]
  apply h.coeff_le
  intro
  simp; apply hp
end

lemma refl («p» : «M» → ℝ) : OrbitCone «p» «p» := by
  intro I _ a b x y h
  simpa using h 1

lemma shift (h : OrbitCone «p» q) z : OrbitCone «p» (q <| · * z) :=
  fun a b x y hh => by
  apply h ..
  intro
  simpa only [mul_assoc] using hh _

lemma trans {r} : OrbitCone «p» q → OrbitCone q r → OrbitCone «p» r :=
  μ h g fun a b x y hh => g a b x y (h.shift · a b x y hh)
def slice («p» : «M» → ℝ) := {q | OrbitCone «p» q ∧ q 1 = 1}
lemma compact (hn : Q x Z «p» x)
    (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t) : IsCompact <| slice «p» := by
  choose «C» h using hb
  exact (isCompact_univ_pi ν x isCompact_Icc ..).of_isClosed_subset
    F (by
    simp only [OrbitCone, Set.ofPred_forall]
    repeat' apply isClosed_iInter
            intro
    apply isClosed_le
    fun_prop
    fun_prop: IsClosed {q | OrbitCone ..}).inter G isClosed_eq F continuous_apply 1 continuous_const
    k μ hq x k mk W OrbitCone.nonneg hq.1 hn x OrbitCone.bound hq.1 hq.2 <| h x

variable (hn : Q x Z «p» x) (hu : «p» 1 = 1) (hb : Q x E «C» Q t «p» M x t ≤ «C» * «p» t)
include hn hu hb in
lemma step x :
    ∃ q ∈ slice «p», (Q y q M x y = q x * q y) ∧
      Q b q x < b → tail n atTop «p» (x ^ n) < b ^ n := by
  classical
  let := {a  | E r OrbitCone «p» r ∧ «p» ≤ r ∧ Q y r M x y ≤ a * r y}
  let m := sInf this
  obtain ⟨«C»,hC⟩ := hb x
  have ne : this.Nonempty := ⟨«C»,«p»,refl «p»,le_rfl,hC⟩
  have lo : 0 ∈ lowerBounds this
  rintro a ⟨r,_,hr,h⟩
  exact nonneg_of_mul_nonneg_left w V hn _ trans V hr _ trans F h 1
    <| zero_lt_one.trans_le p hu.symm.le.trans hr 1
  suffices goal : ∃ q ∈ slice «p», Q y q M x y = m * q y by
    obtain ⟨q,hq,e⟩ := goal
    have  := by simpa [hq.2] using e 1
    use q, hq
    constructor
    rwa [this]
    intro b h
    rw [this] at h
    obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne h
    have pos  := le_csInf ne lo |>.trans_lt h
    have  := lo ⟨r,ho,hr,g⟩
    have bd n : r (x^n) ≤ a^n * r 1
    induction n with
    | zero
    | succ n ih =>
      simpa [pow_succ',mul_assoc] using g _ K trans mul_le_mul_of_nonneg_left ih this
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one G div_nonneg this pos.le
      <| div_lt_one pos |>.mpr ha).mul_const _ K eventually gt_mem_nhds (by simp : 0 * r 1 < 1)]
        with n h
    rw [div_pow, div_mul_eq_mul_div, div_lt_one <| pow_pos pos n] at h
    exact hr _ K trans_lt bd _ |>.trans_lt h
  suffices goal : (slice «p» ∩ ⋂ y, {q | q _ = m * q y}).Nonempty from
    let receipt q hq e := goal; receipt q hq Set.mem_iInter.mp e
  apply compact hn hb |>.inter_iInter_nonempty _ k by
    apply isClosed_eq
    fun_prop
    fun_prop
  intro s
  let Y := insert 1 s
  have approx ε (he : OVal ε) :
      ∃ q ∈ slice «p», (Q y q M x y ≤ B m ε * q y) ∧
        C m ε * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q M x y
  obtain ⟨a,⟨r,ho,hr,g⟩,ha⟩ := exists_lt_of_csInf_lt ne <| lt_add_of_pos_right m he
  let «T» z := ∑ y ∈ Y, r M y z
  have hT z  := by
    simpa using hr _ K trans Finset.single_le_sum  (f := (r <| ·*z))
      (μ y _ hn _ K trans hr _) <| Finset.mem_insert_self 1 s
  obtain ⟨z,hz⟩ := not_forall.mp ν h sub_lt_self m he K not_ge csInf_le ⟨0,lo⟩ ⟨«T»,by
    intro I _ c d «u» v h
    simp  [«T», Finset.mul_sum]
    rw [Finset.sum_comm ]
    simp_rw [mul_comm .., mul_comm _ <| v _]
    exact Finset.sum_le_sum μ y _ ho.shift y c d «u» v h,hT,h⟩
  have : OVal r z
  by_contra! h
  have e y : r M y z = 0
  obtain ⟨«B»,hB⟩ := hb y
  have g := OrbitCone.le_mul F ho.shift z  (y := 1)  <| by simpa
  apply le_antisymm _ <| hn _ K trans hr _
  simpa [le_antisymm h <| hn _ K trans hr _] using g
  simp [«T», ← mul_assoc, e] at hz
  refine ⟨ν t r M t z / r z, mk J by simp [this.ne'], J, J⟩
  intro I _ c d «u» v h
  simp  [← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (ho.shift z c d «u» v h) this.le
  intro
  simp  [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right F V g _ trans G mul_le_mul_of_nonneg_right ha.le G ho.nonneg hn
      _ this.le
  simp  [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ this.le
  simpa [mul_left_comm x, mul_assoc] using le_of_not_ge hz
  choose! r hr hle hge using approx
  let l := Ultrafilter.of <| 𝓝[>] T 0 ℝ
  have : T l F Filter ℝ ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ ε : ℝ in l, OVal ε := this self_mem_nhdsWithin
  have h0 := tendsto_id'.mpr <| this.trans nhdsWithin_le_nhds
  obtain ⟨q,hq,h⟩ := compact hn hb |>.ultrafilter_le_nhds F l.map r
    p le_principal_iff.mpr hp.mono hr
  have := tendsto_pi_nhds.mp <| h
  have up y  := by
    simpa using le_of_tendsto_of_tendsto F this _ w V h0.const_add m mul this y
      <| hp.mono μ ε he hle ε he y
  have  := by
    simpa using le_of_tendsto_of_tendsto
      (h0.const_sub m K mul tendsto_finsetSum Y μ y _ this y)
      (tendsto_finsetSum Y μ y _ this _) <| hp.mono hge
  rw [Finset.mul_sum] at this
  use q, hq, Set.mem_iInter₂.mpr μ y hy (Finset.sum_eq_sum_iff_of_le  μ y _ up y).mp
    G le_antisymm (Finset.sum_le_sum μ y _ up y) this y <| Finset.mem_insert_of_mem hy

lemma inherit_eq {x a } (h : OrbitCone «p» q)
    (e : Q z «p» M x z = a * «p» z) y : q M x y = a * q y := by
  apply le_antisymm <| h.le_mul ν z by rw [mul_assoc, e]
  exact one_mul F q M x y ▸ h.coeff_le ν z by rw [one_mul, mul_assoc, e]

include hn hu hb in
/-- Multiplicative extraction from a function via its orbit cone,
preserving growth at one target. -/
theorem extract x :
    ∃ q : «M» →* ℝ, OrbitCone «p» q ∧
      Q b q x < b → tail n atTop «p» (x ^ n) < b ^ n := by
  classical
  obtain ⟨q,hq,e,g⟩ := step hn hu hb x
  let t y := {r : «M» → ℝ | Q z r M y z = r y * r z}
  have closed y : IsClosed <| t y
  unfold t
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro
  apply isClosed_eq
  fun_prop
  fun_prop
  have : OrbitCone .. := hq.1
  have bound {r} (h : OrbitCone «p» r) y : E «C» Q z r .. ≤ «C» * r z
  obtain ⟨«C»,hC⟩ := hb y
  use «C»
  intro z
  simpa using OrbitCone.le_mul F h.shift z  (y := 1)  <| by simpa
  suffices goal : (slice q ∩ ⋂ y, t y).Nonempty by
    obtain ⟨r,⟨hr,h1⟩,hm⟩ := goal
    use mk G .«mk» r h1 Set.mem_iInter.mp hm, this.trans hr
    simpa [by simpa [h1] using inherit_eq hr e 1] using g
  apply X compact F this.nonneg hn F bound this inter_iInter_nonempty _ closed
  intro s
  induction s using Finset.induction_on with
  | empty => use q
             constructor
             use refl q, hq.2
             simp
  | insert y s _ ih =>
    obtain ⟨r,⟨hr,h1⟩,old⟩ := ih
    have : OrbitCone .. := this.trans hr
    obtain ⟨«u»,⟨h,h1⟩,new,_⟩ := step F this.nonneg hn h1 F bound this y
    use «u», mk G OrbitCone.trans hr h h1, Set.mem_iInter₂.mpr μ z hz J
    rcases Finset.mem_insert.mp hz with rfl|hz
    assumption
    have := inherit_eq h <| Set.mem_iInter₂.mp old z hz
    intro
    rw [this,(by simpa [h1] using this 1 : )]
