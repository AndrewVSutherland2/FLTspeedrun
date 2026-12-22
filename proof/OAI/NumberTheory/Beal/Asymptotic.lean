module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import OAI.Arithmetic

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

public noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

private def vanishing : Submodule ℝ (ι → ℝ) where
  carrier := {f | Tendsto f u (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    show Tendsto (fun i => f i + g i) u (𝓝 0)
    simpa using Tendsto.add hf hg
  smul_mem' c f hf := by
    show Tendsto (fun i => c * f i) u (𝓝 0)
    simpa using Tendsto.const_mul c hf

/-- Families of reals modulo differences converging to zero. -/
def Asymptotic := (ι → ℝ) ⧸ vanishing u

namespace Asymptotic

@[no_expose]
instance : AddCommGroup (Asymptotic u) := inferInstanceAs (AddCommGroup (_ ⧸ vanishing u))
@[no_expose]
instance : Module ℝ (Asymptotic u) := inferInstanceAs (Module ℝ (_ ⧸ vanishing u))

/-- Pass to the asymptotic class. -/
def mk : (ι → ℝ) →ₗ[ℝ] Asymptotic u := (vanishing u).mkQ

theorem mk_surjective : Function.Surjective (mk u) := (vanishing u).mkQ_surjective

/-- The class of a constant sequence. -/
def const : ℝ →ₗ[ℝ] Asymptotic u := (mk u).comp (LinearMap.pi fun _ => .id)

theorem mk_const (a : ℝ) : mk u (fun _ => a) = const u a := by rw [const]; rfl

variable {u} {f g : ι → ℝ} {a b : ℝ}

theorem mk_eq : mk u f = mk u g ↔ Tendsto (fun i => f i - g i) u (𝓝 0) :=
  Submodule.Quotient.eq _ (x := f) (y := g)

theorem mk_eq_const : mk u f = const u a ↔ Tendsto f u (𝓝 a) := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]

theorem mk_eq_zero : mk u f = 0 ↔ Tendsto f u (𝓝 0) := by
  simpa using mk_eq_const (u := u) (f := f) (a := 0)

theorem mk_congr (h : f =ᶠ[u] g) : mk u f = mk u g :=
  mk_eq.mpr (tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi]))

@[simp]
theorem const_inj : const u a = const u b ↔ a = b :=
  ⟨fun h => tendsto_nhds_unique tendsto_const_nhds
    (mk_eq_const.mp ((mk_const u a).trans h)), congrArg _⟩

@[simp]
theorem const_eq_zero : const u a = 0 ↔ a = 0 := by
  simpa only [map_zero] using const_inj (u := u) (a := a) (b := 0)

/-- An arbitrary representative. -/
def rep (x : Asymptotic u) : ι → ℝ := (mk_surjective u x).choose

@[simp]
theorem mk_rep (x : Asymptotic u) : mk u x.rep = x := (mk_surjective u x).choose_spec

private def Pre (u : Ultrafilter ι) (f g : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε

private theorem pre_eq (h : mk u f = mk u g) : Pre u f g :=
  fun _ hε => ((mk_eq.mp h).eventually (ge_mem_nhds hε)).mono fun _ hi =>
    sub_le_iff_le_add'.mp hi

private theorem pre_ev (h : f ≤ᶠ[u] g) : Pre u f g :=
  fun _ hε => h.mono fun _ hi => hi.trans (le_add_of_nonneg_right hε.le)

private theorem Pre.trans {k : ι → ℝ} (h : Pre u f g) (h' : Pre u g k) : Pre u f k := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
  linarith_grobner

@[no_expose]
instance : LinearOrder (Asymptotic u) where
  le x y := Pre u x.rep y.rep
  le_refl _ := pre_eq rfl
  le_trans _ _ _ := Pre.trans
  le_antisymm x y h h' := by
    rw [← mk_rep x, ← mk_rep y]
    apply mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
    grind [Real.dist_eq, sub_zero, abs_lt]
  le_total x y := (Ultrafilter.eventually_or.mp
    (.of_forall fun i => le_total (x.rep i) (y.rep i))).imp pre_ev pre_ev
  toDecidableLE := Classical.decRel _

theorem mk_le : mk u f ≤ mk u g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε := by
  change Pre u _ _ ↔ Pre u f g
  exact ⟨fun h => ((pre_eq (mk_rep _).symm).trans h).trans (pre_eq (mk_rep _)),
    fun h => ((pre_eq (mk_rep _)).trans h).trans (pre_eq (mk_rep _).symm)⟩

theorem mk_mono (h : f ≤ᶠ[u] g) : mk u f ≤ mk u g := mk_le.mpr (pre_ev h)

theorem monotone_mk : Monotone (mk u) := fun _ _ h => mk_mono (Eventually.of_forall h)

theorem mk_lt : mk u f < mk u g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in u, f i + ε < g i := by
  simp [← not_le, mk_le]

instance : IsOrderedAddMonoid (Asymptotic u) where
  add_le_add_left x y h z := by
    rw [← mk_rep x, ← mk_rep y, ← mk_rep z] at *
    rw [← map_add, ← map_add, mk_le]
    exact fun ε hε => (mk_le.mp h ε hε).mono fun i hi => by
      simpa [add_right_comm _ ε] using add_le_add_left hi (z.rep i)

private theorem smul_pos_aux (ha : 0 < a) (x : Asymptotic u) (hx : 0 < x) : 0 < a • x := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← map_zero (mk u), mk_lt] at hx
  obtain ⟨ε, hε, hm⟩ := hx
  rw [← map_smul, ← map_zero (mk u), mk_lt]
  refine ⟨a * ε, mul_pos ha hε, ?_⟩
  filter_upwards [hm] with i hi
  simpa using mul_lt_mul_of_pos_left hi ha

instance : IsStrictOrderedModule ℝ (Asymptotic u) where
  smul_lt_smul_of_pos_left _ ha _ _ h := by
    simpa [← sub_pos, ← smul_sub] using smul_pos_aux ha _ (sub_pos.mpr h)
  smul_lt_smul_of_pos_right _ hx _ _ h := by
    simpa [← sub_pos, ← sub_smul] using smul_pos_aux (sub_pos.mpr h) _ hx

theorem const_strictMono : StrictMono (const u) :=
  fun _ _ h => lt_of_le_of_ne (monotone_mk (u := u) (fun _ => h.le))
    fun e => h.ne (const_inj.mp e)

@[simp]
theorem const_le : const u a ≤ const u b ↔ a ≤ b := const_strictMono.le_iff_le

@[simp]
theorem const_lt : const u a < const u b ↔ a < b := const_strictMono.lt_iff_lt

@[simp]
theorem const_nonneg : 0 ≤ const u a ↔ 0 ≤ a := by rw [← map_zero (const u), const_le]

@[simp]
theorem const_pos : 0 < const u a ↔ 0 < a := by rw [← map_zero (const u), const_lt]

theorem const_max (x y : ℝ) : const u (max x y) = max (const u x) (const u y) :=
  const_strictMono.monotone.map_max

theorem const_abs (x : ℝ) : const u |x| = |const u x| := by
  simp only [abs_eq_max_neg, const_max, map_neg]

variable {x y : Asymptotic u}

/-- Real perturbations detect weak order. -/
theorem le_of_forall_le_add_const (h : ∀ ε : ℝ, 0 < ε → x ≤ y + const u ε) : x ≤ y := by
  rw [← mk_rep x, ← mk_rep y] at *
  refine mk_le.mpr fun ε hε => ?_
  specialize h _ (half_pos hε)
  rw [← mk_const, ← map_add, mk_le] at h
  simpa [add_assoc] using h _ (half_pos hε)

theorem eq_of_forall_abs_sub_le_const (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ const u ε) : x = y := by
  have : |x - y| ≤ 0 := le_of_forall_le_add_const fun ε hε => by simpa using h ε hε
  simpa [sub_eq_zero] using this

/-- Between constants, all elements are constants. -/
theorem exists_eq_const (hx : const u a ≤ x) (hx' : x ≤ const u b) : ∃ c : ℝ, x = const u c := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← mk_const, mk_le] at hx hx'
  have : (u.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a-1) (b+1)) := by
    rw [le_principal_iff]
    change ∀ᶠ i in u, f i ∈ Set.Icc (a-1) (b+1)
    filter_upwards [hx _ one_pos, hx' _ one_pos] with i hi hi'
    exact ⟨by linarith_grobner, hi'⟩
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (u.map f) this
  exact ⟨c, mk_eq_const.mpr hc⟩

/-- Real part. Agrees with the inverse of `const` on bounded elements;
junk (linear but not monotone) on unbounded elements. -/
def st : Asymptotic u →ₗ[ℝ] ℝ := (const u).leftInverse

@[simp]
theorem st_const (a : ℝ) : st (const u a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr const_strictMono.injective) _

theorem const_st (hx : const u a ≤ x) (hx' : x ≤ const u b) : const u (st x) = x := by
  obtain ⟨c, rfl⟩ := exists_eq_const hx hx'
  simp

theorem const_st_of_nonneg (hx : 0 ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := const_st (a := 0) (by simpa using hx) hx'

theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b := map_smul (const u) a b

theorem mk_add (f g : ι → ℝ) : mk u (fun i => f i + g i) = mk u f + mk u g := map_add (mk u) f g

theorem mk_sub (f g : ι → ℝ) : mk u (fun i => f i - g i) = mk u f - mk u g := map_sub (mk u) f g

theorem mk_const_mul (a : ℝ) (f : ι → ℝ) :
    mk u (fun i => a * f i) = a • mk u f := map_smul (mk u) a f

theorem mk_sum {J : Type*} (s : Finset J) (f : J → ι → ℝ) :
    mk u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mk u (f j) := by
  simp only [← map_sum, ← Finset.sum_apply]

end Asymptotic

end OAI.NumberTheory.Beal
