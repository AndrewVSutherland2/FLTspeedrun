module -- Revised for ShortFLT9, adapted from OpenAI.

public import OAI.NumberTheory.Beal.Bose.Cost
public import OAI.NumberTheory.Beal.Cone.Convexity

import OAI.NumberTheory.Beal.Cone.Back
import OAI.NumberTheory.Beal.Cone.Costs

@[expose] public noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

/-- A scalar with specified valuation. -/
def scl (t : ℝ) : L.K :=
  if t = 0 then 1 else (L.onto _ (exp_pos (-t))).choose

@[simp] theorem scl_zero : L.scl 0 = 1 := by simp [scl]

@[simp] theorem av_scl (t : ℝ) : L.av (L.scl t) = exp (-t) := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [scl, ite_eq_right h] using (L.onto _ (exp_pos (-t))).choose_spec

@[simp] theorem scl_ne_zero (t : ℝ) : L.scl t ≠ 0 := L.av.pos_iff.mp ((L.av_scl t).symm ▸ exp_pos _)

theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by simp [L.mem_int]

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

/-- Multiply by an integral scalar. -/
theorem smul_mem {a} (ha : L.av a ≤ 1) (hf : f ∈ M) : a • f ∈ M := M.smul_mem ⟨a, ha⟩ hf

/-- Replace a scalar by one of no greater absolute value. -/
theorem shrink {a b} (hab : L.av a ≤ L.av b) (h : b • f ∈ M) : a • f ∈ M := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact M.zero_mem
  have bp := (L.av.pos ha).trans_le hab
  have bi : L.av (a / b) ≤ 1 := by rw [map_div₀]; exact (div_le_one bp).mpr hab
  have := L.smul_mem bi h
  rwa [smul_smul, div_mul_cancel₀ _ (L.av.pos_iff.mp bp)] at this

theorem shrink_scl {s t} (hst : s ≤ t) (h : L.scl s • f ∈ M) : L.scl t • f ∈ M :=
  L.shrink (by simpa using hst) h

/-! ## Monic reduction -/

section

open Polynomial

private theorem pow_span [Finite X] {f : X → L.K} (hf : ∀ x, L.av (f x) ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
  let := Fintype.ofFinite X
  let a (x : X) : L.int := ⟨f x, hf x⟩
  let p : Polynomial L.int := ∏ x, (Polynomial.X - C (a x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hd : p.natDegree = Nat.card X := by simp [Nat.card_eq_fintype_card, p]
  have hz : Polynomial.aeval f p = 0 := by
    funext x
    unfold p
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub, aeval_X, aeval_C, Pi.sub_apply]
    exact sub_self _
  have le : (Algebra.adjoin L.int {f}).toSubmodule ≤ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
    rw [← Submodule.span_range_natDegree_eq_adjoin hm hz, hd]
    refine Submodule.span_mono fun y hy => ?_
    let : DecidableEq (X → L.K) := fun _ _ => Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  exact le ((Algebra.adjoin ..).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end

/-- High powers follow from the first `Nat.card X`, also with a prefactor. -/
theorem pow_mem [Finite X] (hf : ∀ x, L.av (f x) ≤ 1) {h : X → L.K} (i : ℕ)
    (hmem : ∀ j, j ≤ i → j < Nat.card X → h * f ^ j ∈ M) : h * f ^ i ∈ M := by
  by_cases hi : i < Nat.card X
  · exact hmem i le_rfl hi
  have le : Submodule.span L.int (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) ≤
      M.comap (LinearMap.mulLeft L.int h) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j =>
      hmem j.val (j.isLt.le.trans (not_lt.mp hi)) j.isLt
  exact le (L.pow_span hf i)

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

/-- Closure under multiplication, expressed as idempotence. -/
def Closed (M : Leg L X) : Prop := M + M = M

variable {M N : Leg L X} {f g : X → L.K}

theorem Closed.mul_mem (h : M.Closed) (hf : f ∈ M.space) (hg : g ∈ M.space) : f * g ∈ M.space :=
  (congrArg space h).le (Submodule.mul_mem_mul hf hg)

theorem le_add_left (M N : Leg L X) : M ≤ M + N := le_add_of_nonneg_right N.nonneg

theorem le_add_right (M N : Leg L X) : N ≤ M + N := le_add_of_nonneg_left M.nonneg

theorem Closed.of_le (h : M + M ≤ M) : M.Closed := le_antisymm h (le_add_left ..)

theorem Closed.of_mul (h : ∀ f ∈ M.space, ∀ g ∈ M.space, f*g ∈ M.space) : M.Closed :=
  .of_le (Submodule.mul_le.mpr h)

theorem Closed.pow_mem (h : M.Closed) (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => rw [pow_zero]; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

@[simp] theorem closed_zero : Closed (0 : Leg L X) := zero_add _

theorem Closed.add (h : M.Closed) (k : N.Closed) : (M+N).Closed :=
  (add_add_add_comm M N M N).trans (congrArg₂ (· + ·) h k)

theorem Closed.add_le (h : M.Closed) {A B : Leg L X} (ha : A ≤ M) (hb : B ≤ M) :
    A + B ≤ M := (add_le_add ha hb).trans h.le

theorem Closed.sum {s : Finset I} {A : I → Leg L X} (h : ∀ i ∈ s, (A i).Closed) :
    (∑ i ∈ s, A i).Closed := Finset.sum_induction _ _ (fun _ _ => Closed.add) closed_zero h

theorem Closed.sum_le (h : M.Closed) {s : Finset I} {A : I → Leg L X}
    (hle : ∀ i ∈ s, A i ≤ M) : ∑ i ∈ s, A i ≤ M :=
  Finset.sum_induction _ (· ≤ M) (fun _ _ => h.add_le) M.nonneg hle

theorem const_mem (M : Leg L X) (a : L.K) (ha : L.av a ≤ 1) : (fun _ : X => a) ∈ M.space := by
  have : a • (1 : X → L.K) = fun _ => a := funext fun _ => mul_one _
  exact this ▸ L.smul_mem ha M.one

/-- The subalgebra of observations available on a closed leg. -/
def Closed.subalgebra (h : M.Closed) : Subalgebra L.int (X → L.K) where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2

def Closed.subring (h : M.Closed) : Subring (X → L.K) := h.subalgebra.toSubring

@[simp] theorem closed_tap [Finite X] (p : X → Y) : (tap L p).Closed := by
  refine Closed.of_mul fun f hf g hg => ?_
  exact ⟨fun x => L.int.mul_mem (hf.1 x) (hg.1 x),
    fun x y h => congrArg₂ (· * ·) (hf.2 x y h) (hg.2 x y h)⟩

/-! ## Series and powers -/

variable [Finite X] {pen : ℕ → ℝ}

theorem series_one (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    1 ∈ Submodule.span L.int
      (Set.range (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val)) := by
  cases isEmpty_or_nonempty X
  · exact Subsingleton.elim (1 : X → L.K) 0 ▸ Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨0,Nat.card_pos⟩, by simp [h]⟩

/-- The leg of powers with penalties, indexed from 0 to (but not including) the
number of assignments. Dummy zero if the initial penalty is not zero. -/
def series (L : PriceModel) (f : X → L.K) (pen : ℕ → ℝ) : Leg L X :=
  if h : pen 0 = 0 then span L _ (series_one L f h) else 0

theorem gen_series_card (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    (series L f pen).Gen (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val) := by
  simp_all [series, gen_span]

omit [Finite X] in
theorem Gen.rescale {a b : I → L.K} {p : I → X → L.K}
    (h : M.Gen (fun i => a i • p i)) (he : ∀ i, L.av (b i) = L.av (a i)) :
    M.Gen (fun i => b i • p i) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => L.shrink (he i).le (h.mem i))
  · rw [← h]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      L.shrink (he i).ge (Submodule.subset_span ⟨i,rfl⟩))

theorem gen_series (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0) (hm : Monotone pen) :
    (series L f pen).Gen (fun i => L.scl (pen i) • f ^ i) := by
  have H := gen_series_card L f h
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    change (fun _ => L.scl (pen i)) * f ^ i ∈ _
    apply L.pow_mem hf
    exact fun j hji hj => L.shrink_scl (hm hji) (H.mem ⟨j,hj⟩)
  · rw [← H]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.val,rfl⟩)

theorem comap_series [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0)
    (hm : Monotone pen) (p : Y → X) : (series L f pen).comap p = series L (f ∘ p) pen :=
  ((gen_series hf h hm).comap p).unique (gen_series (f := f ∘ p) (fun _ => hf _) h hm)

/-- The power leg, for an integral observation. Dummy zero otherwise. -/
def power (L : PriceModel) (f : X → L.K) : Leg L X :=
  if ∀ x, L.av (f x) ≤ 1 then series L f 0 else 0

theorem series_zero_pen (hf : ∀ x, L.av (f x) ≤ 1) :
    series L f 0 = power L f := (ite_eq_left hf).symm

theorem gen_power_card (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : Fin (Nat.card X) => f ^ i.val) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series_card L f (pen := 0) rfl)

theorem gen_power (hf : ∀ x, L.av (f x) ≤ 1) : (power L f).Gen (fun i : ℕ => f ^ i) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series hf (pen := 0) rfl monotone_const)

theorem mem_power (hf : ∀ x, L.av (f x) ≤ 1) : f ∈ (power L f).space := by
  simpa only [pow_one] using (gen_power hf).mem 1

theorem comap_power [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (p : Y → X) :
    (power L f).comap p = power L (f ∘ p) :=
  ((gen_power hf).comap p).unique (gen_power (f := f ∘ p) (fun _ => hf _))

@[simp] theorem closed_power (L : PriceModel) (f : X → L.K) : (power L f).Closed := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · have h := gen_power hf
    apply Closed.of_le
    exact (h.add h).le fun ij => by
      simpa only [pow_add] using h.mem (ij.1+ij.2)
  · rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ M := by
  by_cases hb : ∀ x, L.av (f x) ≤ 1
  · exact (gen_power hb).le fun i => h.pow_mem hf i
  · rw [power, ite_eq_right hb]
    exact M.nonneg

theorem power_add_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f + g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.add_mem _ (le_add_left _ _ (mem_power hf)) (le_add_right _ _ (mem_power hg)))

theorem power_smul_le {a b : L.K} (hab : L.av a ≤ L.av b) (hb : ∀ x, L.av (b*f x) ≤ 1) :
    power L (a • f) ≤ power L (b • f) :=
  (closed_power ..).power_le (L.shrink hab (mem_power (f := b • f) hb))

/-- Powers of a scaled observation, with the scalar pulled out. -/
theorem gen_power_smul_card {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : Fin (Nat.card X) => a^i.val • (f^i.val)) := by
  simpa only [smul_pow] using gen_power_card (f := a • f) hf

theorem power_le_tap {p : X → Y} (hp : ∀ x y, p x = p y → f x = f y) : power L f ≤ tap L p := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · exact (closed_tap p).power_le ⟨hf,hp⟩
  · rw [power, ite_eq_right hf]; exact nonneg _

end Leg

end OAI.NumberTheory.Beal.Cone
end

public noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body

open Real

variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}

/-- Simultaneous movement of the site and score. -/
theorem slide_power_scl {s₀ s₁ sm t : ℝ} {a₀ a₁ am : Plane} (hs : sm = (1-t)*s₀ + t*s₁)
    (ha : am = (1-t) • a₀ + t • a₁) (h₀ : ∀ x, L.av (f x) ≤ exp s₀) (h₁ : ∀ x, L.av (f x) ≤ exp s₁)
    (hm : ∀ x, L.av (f x) ≤ exp sm) :
    Slide t ((Leg.power L (L.scl s₀ • f)).atSite a₀)
      ((Leg.power L (L.scl s₁ • f)).atSite a₁)
      ((Leg.power L (L.scl sm • f)).atSite am) := by
  have int {s : ℝ} (h : ∀ x, L.av (f x) ≤ exp s) (x) : L.av (L.scl s * f x) ≤ 1 := by
    simpa [map_mul, L.av_scl, exp_neg] using (inv_mul_le_one₀ (exp_pos _)).mpr (h x)
  subst am
  let c (s : ℝ) (i : Fin (Nat.card X)) := L.scl s ^ i.val
  have ne (s) (i) : c s i ≠ 0 := pow_ne_zero _ (L.scl_ne_zero s)
  refine Slide.leg (fun i : Fin (Nat.card X) => f ^ i.val) (c s₀) (c s₁) (c sm) _ _
    (ne _) (ne _) (ne _) (Leg.gen_power_smul_card (int h₀))
    (Leg.gen_power_smul_card (int h₁)) (Leg.gen_power_smul_card (int hm)) ?_
  intro i
  simp only [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  grobner

/-- Sending powers, frame form. -/
theorem wire_power [Costs] {v : X → Y} {s : ℝ} (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)

section
omit [Finite X]

/-- Simultaneous summation under common context, each estimate assuming that context. -/
theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ} (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _

/-- Summing simultaneous additions under a common context. -/
theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X) {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) : (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)
variable {a b c d : Body L X} {e : ℝ}

theorem FrameLE.sandwich (h : b.FrameLE c e) (hab : a ≤ b) (hcd : c ≤ d) : a.FrameLE d e := by
  simpa using ((frameLE_of_le hab).trans h).trans (frameLE_of_le hcd)

end

end OAI.NumberTheory.Beal.Cone.Body
