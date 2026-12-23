-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Bose.Cost
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Real
open scoped Classical
namespace PriceModel
variable (L : PriceModel)
/-- A scalar with specified valuation. -/
def scl (t : ℝ)  :=
  if t = 0 then 1 else (L.core.onto _ <| exp_pos <| -t).choose
@[simp] theorem scl_zero : L.scl 0 = 1 := by simp [scl]
@[simp] theorem av_scl t : L.av F L.scl t = exp (-t) := by
  by_cases h : t = 0
  simp [h]
  simpa  [scl, ite_eq_right h] using X L.core.onto _ F exp_pos _ choose_spec

@[simp] theorem scl_ne_zero t : L.scl t ≠ 0 := L.av.pos_iff.mp <| V L.av_scl t symm ▸ exp_pos _
theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ Z t := by simp [L.core.mem_int]

variable {«X» : Type} {«M» : Submodule L.int («X» → L.K)} {f}
/-- Multiply by an integral scalar. -/
theorem smul_mem {a} (ha : L.av a ≤ 1) (hf : f ∈ «M») : a • f ∈ «M» := M.smul_mem ⟨a, ha⟩ hf

/-- Replace a scalar by one of no greater absolute value. -/
theorem shrink {a b} : L.av a ≤ L.av b → b • f ∈ «M» → a • f ∈ «M» := by
  intro hab h
  by_cases ha : a = 0
  rw [ha, zero_smul]; exact M.zero_mem
  have bp := L.av.pos ha |>.trans_le hab
  have := L.smul_mem (by rw [map_div₀]; exact div_le_one bp |>.mpr hab) h
  rwa [smul_smul, div_mul_cancel₀ _ <| L.av.pos_iff.mp bp] at this

theorem shrink_scl {s t} : s ≤ t → L.scl s • f ∈ «M» → L.scl t • f ∈ «M» :=
  ν hst L.shrink <| by simpa

/-! ## Monic reduction -/

section
open Polynomial
theorem pow_span [Finite «X»] {f : «X» → L.K} (hf : Q x L.av F f x ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range fun j : Fin <| Nat.card «X» => f ^ T j ℕ) := by
  let := Fintype.ofFinite «X»
  let a x : L.int := mk _ hf x
  let p  := ∏ x, C Polynomial.X w «C» a x
  exact (by
    rw [← Submodule.span_range_natDegree_eq_adjoin (monic_prod_of_monic _ _ μ x _ monic_X_sub_C
      _) (by
    funext x
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero <| Finset.mem_univ x
    simp
    exact sub_self _ : Polynomial.aeval f p = 0), (by simp [Nat.card_eq_fintype_card, p] :
      p.natDegree = Nat.card «X»)]
    apply Submodule.span_mono
    intro y hy
    let : DecidableEq <| «X» → L.K := μ _ _ Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact .intro ⟨j,Finset.mem_range.mp hj⟩ rfl : (Algebra.adjoin ..).toSubmodule ≤ Submodule.span
      ..) <| Algebra.adjoin .. |>.pow_mem G Algebra.self_mem_adjoin_singleton _ _ _
end

/-- High powers follow from the first `Nat.card X`, also with a prefactor. -/
theorem pow_mem [Finite «X»] (hf : Q x L.av F f x ≤ 1) {h } i
    (hmem : ∀ j ≤ i , j < Nat.card «X» → h * f ^ j ∈ «M») : h * f ^ i ∈ «M» := by
  by_cases hi : i < Nat.card «X»
  exact hmem i le_rfl hi
  exact (Submodule.span_le.mpr <| Set.range_subset_iff.mpr ν j hmem j.val w j.isLt.le.trans
      not_lt.mp hi j.isLt: Submodule.span L.int (Set.range fun j :
        Fin _ => f ^ T j ℕ) ≤
      M.comap Res LinearMap.mulLeft) <| L.pow_span hf i
end PriceModel

namespace Leg
variable {L : PriceModel} {«X» Y I : Type}
/-- Closure under multiplication, expressed as idempotence. -/
def Closed («M» : Leg L «X»)  := «M» + «M» = «M»

variable {«M» N : Leg L «X»} {f g : «X» → L.K}
theorem Closed.mul_mem (h : M.Closed) (hf : f ∈ M.space) (hg : g ∈ M.space) : f * g ∈ M.space :=
  congrArg space h |>.le <| Submodule.mul_mem_mul hf hg
section
variable («M» N : Leg L «X»)
theorem le_add_left : «M» ≤ «M» + N := le_add_of_nonneg_right N.nonneg
theorem le_add_right : N ≤ «M» + N := le_add_of_nonneg_left M.nonneg
end
def Closed.of_le (h : «M» + «M» ≤ «M») := le_antisymm h <| le_add_left ..
theorem Closed.of_mul (h : Local f M.space Local g M.space f*g ∈ M.space) : M.Closed :=
  .of_le <| Submodule.mul_le.mpr h
section
variable (h : M.Closed)
include h in
theorem Closed.pow_mem (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => simp; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

@[simp] theorem closed_zero : Closed T 0 G Leg L «X» := zero_add _
include h in
theorem Closed.add («k» : N.Closed) : «M»+N |>.Closed :=
  add_add_add_comm .. |>.trans <| congrArg₂ _ h «k»
include h in
theorem Closed.add_le {A «B» } (ha : A ≤ «M») (hb : «B» ≤ «M») :
    A + «B» ≤ «M» := add_le_add ha hb |>.trans h.le
theorem Closed.sum {s } {A : I → Leg L «X»} : (Local i s V A i Closed) → (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction _ _ (μ _ _ Closed.add) closed_zero
include h in
theorem Closed.sum_le {s } {A : I → Leg ..}
    (hle : Local i s A i ≤ «M») : ∑ i ∈ s, A i ≤ «M» :=
  Finset.sum_induction _ (· ≤ «M») (μ _ _ h.add_le) M.nonneg hle

theorem const_mem («M»: Leg ..) a (ha: L.av a ≤ 1): (fun _: «X» => a) ∈ M.space:=
    (funext k mul_one _: a • 1 = k a) ▸ L.smul_mem ha M.one

/-- The subalgebra of observations available on a closed leg. -/
def Closed.subalgebra (h : M.Closed) : Subalgebra L.int <| «X» → L.K where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2

include h in
def Closed.subring : Subring <| «X» → L.K := h.subalgebra.toSubring
end
@[simp] theorem closed_tap [Finite «X»] (p : «X» → Y) : tap L p |>.Closed := by
  apply Closed.of_mul
  intro f hf g hg
  use ν x L.int.mul_mem F hf.1 x <| hg.1 x, names x y h congrArg₂ (· * ·) W hf.2 x y h <| hg.2
    x y h

/-! ## Series and powers -/

variable [Finite «X»] {pen : ℕ → ℝ}
theorem series_one (L : PriceModel) (f : «X» → L.K) : pen 0 = 0 → 1 ∈ Submodule.span L.int
      (Set.range fun i : Fin <| Nat.card «X» => L.scl F pen i.val • f ^ i.val) := by
  intro h
  cases isEmpty_or_nonempty «X»
  exact Subsingleton.elim (1 : «X» → L.K) 0 ▸ Submodule.zero_mem _
  exact Submodule.subset_span mk G .«mk» 0 Nat.card_pos by simp [h]

/-- The leg of powers with penalties, indexed from 0 to (but not including) the
number of assignments. Dummy zero if the initial penalty is not zero. -/
def series L (f : «X» → L.K) (pen : ℕ → ℝ) : Leg L «X» :=
  if h : pen 0 = 0 then span L _ <| series_one L f h else 0
theorem gen_series_card L (f : «X» → L.K) : pen 0 = 0 → (series L f pen).Gen fun i : Fin
    <| Nat.card «X» => L.scl F pen i.val • f ^ i.val :=
  by
  simp_all [series, gen_span]

omit [Finite «X»] in
theorem Gen.rescale {a b : I → L.K} {p : I → «X» → L.K}
    (h : M.Gen ν i a i • p i) (he : Q i L.av F b i = L.av F a i) :
    M.Gen ν i b i • p i := by
  apply le_antisymm
  exact Submodule.span_le.mpr <| Set.range_subset_iff.mpr ν i L.shrink V he i le <| h.mem i
  exact h ▸ Submodule.span_le.mpr <| Set.range_subset_iff.mpr ν i L.shrink V he i ge
      <| Submodule.subset_span mk i rfl

theorem gen_series : (Q x L.av F f x ≤ 1) → pen 0 = 0 → Monotone pen →
    (series L f pen).Gen ν i L.scl F pen i • f ^ i :=
  by
  intro hf h hm
  have H := gen_series_card L f h
  apply le_antisymm
  rw [Submodule.span_le, Set.range_subset_iff]
  intro i
  apply L.pow_mem hf
  exact names j hji hj L.shrink_scl F hm hji <| H.mem mk j hj
  exact H ▸ Submodule.span_mono (Set.range_subset_iff.mpr ν i .intro i.val rfl)

theorem comap_series [Finite Y] (hf : Q x L.av F f x ≤ 1) (h : pen 0 = 0)
    (hm : Monotone pen) (p : Y → «X») : (series L f pen).comap p = series L (f ∘ p) pen :=
  gen_series hf h hm |>.comap p |>.unique <| gen_series  (k hf _) h hm

/-- The power leg, for an integral observation. Dummy zero otherwise. -/
def power L (f : «X» → L.K) : Leg L «X» :=
  if Q x L.av F f x ≤ 1 then series L f 0 else 0
section
variable (hf : Q x L.av F f x ≤ 1)
include hf in
theorem series_zero_pen :
    series L f 0 = power L f := ite_eq_left hf |>.symm
include hf in
theorem gen_power_card :
    power L f |>.Gen fun i : Fin <| Nat.card «X» => f ^ i.val := by
  simpa  [series_zero_pen hf]
    using gen_series_card L f (pen := 0) rfl

include hf in
theorem gen_power : power L f |>.Gen fun i : ℕ => f ^ i := by
  simpa  [series_zero_pen hf]
    using gen_series hf (pen := 0) rfl monotone_const

include hf in
theorem mem_power : f ∈ X power L f space := by
  simpa   using gen_power hf |>.mem 1

theorem comap_power [Finite Y] (hf : Q x L.av F f x ≤ 1) (p : Y → «X») :
    X power L f comap p = power L (f ∘ p) :=
  gen_power hf |>.comap p |>.unique <| gen_power  k hf _

@[simp] theorem closed_power L (f : «X» → L.K) : power L f |>.Closed := by
  by_cases hf : Q x L.av F f x ≤ 1
  have h := gen_power hf
  apply Closed.of_le
  apply h.add h |>.le
  intro ij
  simpa  [pow_add] using h.mem <| ij.1+ij.2
  rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ «M» := by
  by_cases hb : Q x L.av F f x ≤ 1
  exact gen_power hb |>.le (h.pow_mem hf ·)
  rw [power, ite_eq_right hb]
  exact M.nonneg

include hf in
theorem power_add_le (hg : Q x L.av F g x ≤ 1) :
    power L B f g ≤ power L f + power L g :=
  (closed_power .. |>.add <| closed_power ..).power_le
    <| Submodule.add_mem _ W le_add_left _ _ F mem_power hf <| le_add_right _ _ <| mem_power hg
end

theorem power_smul_le {a b } (hab : L.av a ≤ L.av b) (hb : Q x L.av M b  F f x ≤ 1) :
    power L (a • f) ≤ power L (b • f) :=
  closed_power .. |>.power_le <| L.shrink hab <| mem_power  hb

/-- Powers of a scaled observation, with the scalar pulled out. -/
theorem gen_power_smul_card {a } (hf : Q x L.av M a F f x ≤ 1) :
    (power L <| a • f).Gen fun i : Fin <| Nat.card «X» => a^i.val • f^i.val := by
  simpa  [smul_pow] using gen_power_card (f := a • f) hf

theorem power_le_tap {p : «X» → Y} (hp : R x y p x = p y → f x = f y) : power L f ≤ tap L p := by
  by_cases hf : Q x L.av F f x ≤ 1
  exact closed_tap p |>.power_le mk hf hp
  rw [power, ite_eq_right hf]; exact nonneg _
end Leg
end OAI.NumberTheory.Beal.Cone
end

noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body
open Real
variable {L : PriceModel} {«X» Y} [Finite «X»] {f : «X» → L.K}
/-- Simultaneous movement of the site and score. -/
theorem slide_power_scl {s₀ s₁ sm t a₀ a₁ am } : sm = C 1 t*s₀ + t*s₁ → am = C 1 t • a₀
    + t • a₁ → (Q x L.av F f x ≤ exp s₀) → (Q x L.av F f x ≤ exp s₁) → (Q x L.av F f x
    ≤ exp sm) → Slide t F (Leg.power L <| L.scl s₀ • f).atSite a₀
      F (Leg.power L <| L.scl s₁ • f).atSite a₁ F (Leg.power L <| L.scl sm • f).atSite am := by
  intro hs ha h₀ h₁ hm
  have int {s } (h : Q x L.av F f x ≤ exp s) x : L.av (L.scl s * f x) ≤ 1
  simpa [exp_neg] using V inv_mul_le_one₀ F exp_pos _ mpr <| h x
  subst am
  let c s (i : Fin <| Nat.card «X») := L.scl s ^ i.val
  have ne s i : c s i ≠ 0 := pow_ne_zero _ <| L.scl_ne_zero s
  apply Slide.leg _ _ _ _ _ _ F ne _ F ne _ F ne _ w Leg.gen_power_smul_card int h₀
    w Leg.gen_power_smul_card int h₁ <| Leg.gen_power_smul_card <| int hm
  intro
  simp  [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  ring

/-- Sending powers, frame form. -/
theorem wire_power [Costs] {v : «X» → Y} {s } (hv : R x y v x = v y → f x = f y)
    (hs : OVal s) (hf : Q x L.av F f x ≤ exp (-s)) a p :
    tap L a v + X Leg.power L f atSite p |>.FrameLE W tap L a v
      <| boseCost G dist a p s := by
  by_cases h : a = p
  subst p
  simp
  apply frameLE_of_le
  rw [← Leg.tap_atSite, ← Leg.atSite_add]
  exact Leg.atSite_mono (Leg.closed_tap v |>.add_le le_rfl <| Leg.power_le_tap hv) _
  refine Costs.wire (Leg.gen_power_card ν x hf x |>.trans <| exp_le_one_iff.mpr <|
    neg_nonpos.mpr hs.le) v J (·.val * s) J h |>.mono J
  intro x y e i
  simp  [Pi.pow_apply, hv x y e]
  intro i x
  rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ F L.av.nonneg _ F hf x _
  simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
     dist_nonneg hs _

section
omit [Finite «X»]

/-- Summing simultaneous additions under a common context. -/
theorem frameLE_pay_sum {I } «S» b {f : I → Body L «X»} {e : I → ℝ}
    (h: Local i «S» (b + f i).FrameLE b <| e i): b + ∑ i ∈ «S»,f i |>.FrameLE b
        <| ∑ i ∈ «S»,e i:= by
  have auxLemma {I } «S» b
    {f g : I → Body L «X»} {e : I → ℝ} (h : Local i «S» (b + f i).FrameLE B b F g i <| e i) :
    b + ∑ i ∈ «S», f i |>.FrameLE (b + ∑ i ∈ «S», g i) <| ∑ i ∈ «S», e i
  classical
  induction «S» using Finset.induction_on with
  | empty =>
    intro
    simp
  | insert a «S» ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    apply X h a Res Finset.mem_insert_self add_right _ |>.trans
    rw [add_comm b _, add_assoc, add_assoc]
    exact (ih μ i hi h i <| Finset.mem_insert_of_mem hi).add_left _
  simpa using auxLemma «S» b (g := Function.const _ 0) μ i hi V add_zero b symm ▸ h i hi
variable {a b c d : Body L «X»} {e}
theorem FrameLE.sandwich : b.FrameLE c e → a ≤ b → c ≤ d → a.FrameLE d e := by
  intro h hab hcd
  simpa using frameLE_of_le hab |>.trans h |>.trans <| frameLE_of_le hcd
