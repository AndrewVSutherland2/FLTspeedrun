-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Beal
variable {ι : Type*} («u» : Ultrafilter ι)
def vanishing : Submodule ℝ <| ι → ℝ where
  carrier := {f | Tendsto f «u» <| 𝓝 0}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    show Tendsto (ν i f i + g i) ..
    simpa using Tendsto.add hf hg
  smul_mem' c f hf := by
    show Tendsto (c * f ·) ..
    simpa using Tendsto.const_mul c hf

/-- Families of reals modulo differences converging to zero. -/
def Asymptotic := (ι → ℝ) ⧸ vanishing «u»

namespace Asymptotic
instance : AddCommGroup <| Asymptotic «u» := inferInstanceAs (AddCommGroup <| _ ⧸ vanishing «u»)
instance : Module ℝ <| Asymptotic «u» := inferInstanceAs (Module ℝ <| _ ⧸ vanishing «u»)

/-- Pass to the asymptotic class. -/
def «mk» : (ι → ℝ) →ₗ[ℝ] Asymptotic «u» := vanishing «u» |>.mkQ
theorem mk_surjective : Function.Surjective <| «mk» «u» := vanishing «u» |>.mkQ_surjective

/-- The class of a constant sequence. -/
def const  := «mk» «u» |>.comp <| LinearMap.pi k .id
theorem mk_const a : «mk» «u» (k a) = const «u» a := rfl

variable {«u»} {f g : ι → ℝ} {a b : ℝ}
theorem mk_eq : «mk» «u» f = «mk» «u» g ↔ Tendsto (ν i f i - g i) «u» F 𝓝 0 :=
  Submodule.Quotient.eq ..
theorem mk_eq_const : «mk» «u» f = const «u» a ↔ Tendsto f «u» F 𝓝 a := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]

theorem mk_eq_zero : «mk» «u» f = 0 ↔ Tendsto f «u» F 𝓝 0 := mk_eq_const   (a := 0)

theorem mk_congr (h : f =ᶠ[«u»] g) : «mk» «u» f = «mk» «u» g :=
  mk_eq.mpr <| tendsto_const_nhds.congr' <| h.mono μ i hi by simp [hi]

@[simp]
theorem const_inj : const «u» a = const «u» b ↔ a = b :=
  ⟨ν h tendsto_nhds_unique tendsto_const_nhds
    <| mk_eq_const.mp <| mk_const .. |>.trans h, congrArg _⟩

@[simp]
theorem const_eq_zero : const «u» a = 0 ↔ a = 0 := by
  simpa   using const_inj   (b := 0)

/-- An arbitrary representative. -/
def rep (x : Asymptotic «u»)  := mk_surjective «u» x |>.choose

@[simp]
theorem mk_rep x : «mk» «u» x.rep = x := mk_surjective .. |>.choose_spec
def Pre («u» : Ultrafilter ι) (f g : ι → ℝ)  :=
  Q ε OVal ε → tail i «u» f i ≤ g i + ε
theorem pre_eq (h : «mk» «u» f = «mk» «u» g) : Pre «u» f g :=
  μ _ hε V V mk_eq.mp h eventually F ge_mem_nhds hε mono k sub_le_iff_le_add'.mp

theorem pre_ev (h : f ≤ᶠ[«u»] g) : Pre «u» f g :=
  μ _ hε h.mono μ _ hi hi.trans <| le_add_of_nonneg_right hε.le
theorem Pre.trans {«k» } (h : Pre «u» f g) (h' : Pre «u» g «k») : Pre «u» f «k» := by
  intro ε hε
  filter_upwards [h _ <| half_pos hε, h' _ <| half_pos hε] with i hi hi'
  linarith

instance : LinearOrder <| Asymptotic «u» where
  le x y := Pre «u» x.rep y.rep
  le_refl _ := pre_eq rfl
  le_trans _ _ _ := Pre.trans
  le_antisymm x y h h' := by
    rw [← mk_rep x, ← mk_rep y]
    apply mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ <| half_pos hε, h' _ <| half_pos hε]
    grind [Real.dist_eq, sub_zero, abs_lt]
  le_total x y := (Ultrafilter.eventually_or.mp
    <| .of_forall ν i le_total ..).imp pre_ev pre_ev
  toDecidableLE := Classical.decRel _

theorem mk_le : «mk» «u» f ≤ «mk» «u» g ↔ Q ε OVal ε → tail i «u» f i ≤ g i + ε := by
  use ν h pre_eq V mk_rep _ symm |>.trans h |>.trans <| pre_eq
      <| mk_rep _,ν h V pre_eq F mk_rep _ trans h |>.trans <| pre_eq V mk_rep _ symm

theorem mk_mono (h : f ≤ᶠ[«u»] g) : «mk» «u» f ≤ «mk» «u» g := mk_le.mpr <| pre_ev h
theorem monotone_mk : Monotone <| «mk» «u» := names _ _ h mk_mono <| Eventually.of_forall h
theorem mk_lt : «mk» «u» f < «mk» «u» g ↔ E ε OVal ε ∧ tail i «u» f i + ε < g i := by
  simp [← not_le, mk_le]

instance : IsOrderedAddMonoid <| Asymptotic «u» where
  add_le_add_left x y h z := by
    rw [← mk_rep x, ← mk_rep y, ← mk_rep z] at *
    rw [← map_add, ← map_add, mk_le]
    exact μ ε hε mk_le.mp h ε hε |>.mono μ i hi by
      simpa [add_right_comm ..]

theorem smul_pos_aux (ha : OVal a) (x : Asymptotic «u») : OVal x → OVal a • x := by
  intro hx
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← map_zero <| «mk» «u», mk_lt] at hx
  obtain ⟨ε, hε, hm⟩ := hx
  rw [← map_smul, ← map_zero <| «mk» «u», mk_lt]
  use a * ε, mul_pos ha hε
  filter_upwards [hm] with i hi
  simpa using mul_lt_mul_of_pos_left hi ha

instance : IsStrictOrderedModule ℝ <| Asymptotic «u» where
  smul_lt_smul_of_pos_left _ ha _ _ h := by
    simpa [smul_sub] using smul_pos_aux ha _ <| sub_pos.mpr h
  smul_lt_smul_of_pos_right _ hx _ _ h := by
    simpa [sub_smul] using smul_pos_aux F sub_pos.mpr h _ hx

theorem const_strictMono : StrictMono <| const «u» :=
  names _ _ h lt_of_le_of_ne (monotone_mk  k h.le)
    (h.ne <| const_inj.mp ·)

@[simp]
theorem const_le : const «u» a ≤ const «u» b ↔ a ≤ b := const_strictMono.le_iff_le

@[simp]
theorem const_nonneg : Z const «u» a ↔ Z a := by rw [← map_zero <| const «u», const_le]

@[simp]
theorem const_pos : OVal const «u» a ↔ OVal a := by rw [← map_zero
    <| const «u», const_strictMono.lt_iff_lt]

theorem const_max x y : const «u» G max x y = max G const «u» x G const «u» y :=
  const_strictMono.monotone.map_max
theorem const_abs x : const «u» |x| = |const «u» x| := by
  simp only [abs_eq_max_neg, const_max, map_neg]

variable {x y}
/-- Real perturbations detect weak order. -/
theorem le_of_forall_le_add_const (h : Q ε OVal ε → x ≤ y + const «u» ε) : x ≤ y := by
  rw [← mk_rep x, ← mk_rep y] at *
  intro ε hε
  specialize h _ <| half_pos hε
  rw [← mk_const, ← map_add, mk_le] at h
  simpa [add_assoc] using h _ <| half_pos hε

theorem eq_of_forall_abs_sub_le_const (h : Q ε OVal ε → |x - y| ≤ const «u» ε) : x = y := by
  simpa [sub_eq_zero] using (le_of_forall_le_add_const μ ε hε by simpa using h ε hε : |x - y| ≤
    0)

/-- Real part. Agrees with the inverse of `const` on bounded elements;
junk (linear but not monotone) on unbounded elements. -/
def st : Asymptotic «u» →ₗ[ℝ] ℝ := const «u» |>.leftInverse

@[simp]
theorem st_const a : st G const «u» a = a :=
  LinearMap.leftInverse_apply_of_inj F LinearMap.ker_eq_bot.mpr const_strictMono.injective _
theorem const_st : const «u» a ≤ x → x ≤ const «u» b → const «u» F st x = x := by
  intro hx hx'
  obtain ⟨c, rfl⟩ : E c x = const «u» c
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← mk_const, mk_le] at hx hx'
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc F u.map f <| by
    simp
    change tail i «u» f i ∈ Set.Icc C a 1 u b
    filter_upwards [hx _ one_pos, hx' _ one_pos] with i hi hi'
    constructor
    linarith
    assumption
  use c, mk_eq_const.mpr hc
  simp

theorem const_st_of_nonneg (hx : Z x) (hx' : x ≤ const «u» b) :
    const «u» F st x = x := const_st (a := 0) (by simpa ) hx'
theorem const_mul a b : const «u» M a b = a • const «u» b := map_smul _ a b
theorem mk_add f g : «mk» «u» (ν i f i + g i) = «mk» «u» f + «mk» «u» g := map_add ..
theorem mk_sub f g : «mk» «u» (ν i f i - g i) = «mk» «u» f - «mk» «u» g := map_sub ..
theorem mk_const_mul a f :
    «mk» «u» (a * f ·) = a • «mk» «u» f := map_smul _ a f
theorem mk_sum {«J» } s (f : «J» → ι → ℝ) :
    «mk» «u» (∑ j ∈ s, f j ·) = ∑ j ∈ s, «mk» «u» F f j := by
  simp  [ map_sum, ← Finset.sum_apply]
