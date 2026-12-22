-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
namespace OAI.NumberTheory.Beal
/-- A mean on bounded functions. Only use positivity on bounded functions. -/
structure Mean X where
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  const' c : toLinearMap (fun _ => c) = c
  nonneg' {f } (h : ∀ x, 0 ≤ f x) {c } (hc : ∀ x, f x ≤ c) : 0 ≤ toLinearMap f

namespace Mean
variable {X Y : Type*}
/-- Bounded function. -/
def Bdd (f : X → ℝ)  := ∃ c , ∀ x, |f x| ≤ c

namespace Bdd
lemma const c : Bdd fun _ : X => c := by
  use |c|
  simp
lemma of_interval {f : X → ℝ} {a b } (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : Bdd f := by
  use max b <| -a
  grind

lemma add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd <| f + g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  use a+b, fun x => by
    apply (abs_add_le ..).trans
    grind

lemma neg {f : X → ℝ} (hf : Bdd f) : Bdd <| -f := by
  obtain ⟨a, ha⟩ := hf
  use a
  simp_all

lemma sub {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd <| f - g := by
  simpa  [sub_eq_add_neg] using hf.add hg.neg

lemma smul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd <| c • f := by
  obtain ⟨a, ha⟩ := hf
  use |c| * a, fun x => (abs_mul ..).le.trans
    <| mul_le_mul_of_nonneg_left (ha x) <| abs_nonneg c
end Bdd

instance : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    congr
    simp_all

instance : LinearMapClass (Mean X) ℝ .. where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'

variable (m : Mean X)
@[simp] lemma const c : m (fun _ => c) = c := m.const' c
lemma nonneg {f } (hf : Bdd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ m f := by
  obtain ⟨a, ha⟩ := hf
  exact m.nonneg' h fun x => (le_abs_self _).trans <| ha x

lemma mono {f g } (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  rw [← sub_nonneg, ← map_sub]
  apply m.nonneg <| hg.sub hf
  simp_all

lemma le_const {f } {c } (hf : Bdd f) (h : ∀ x, f x ≤ c) : m f ≤ c :=
  by
  apply (m.mono hf (.const c) h).trans
  simp
lemma const_le {f } {c } (hf : Bdd f) (h : ∀ x, c ≤ f x) : c ≤ m f :=
  (m.const c).ge.trans <| m.mono (.const c) hf h
lemma abs_le {f } {c } (h : ∀ x, |f x| ≤ c) : |m f| ≤ c :=
  _root_.abs_le.mpr ⟨m.const_le ⟨c,h⟩ <| by grind,
    m.le_const ⟨c,h⟩ <| by grind⟩

include m in
lemma nonempty : Nonempty X := by
  by_contra 
  exact zero_lt_one.not_ge <| (m.const_le (.const _) <| by simp_all).trans (m.const 0).le

/-- Pushforward. -/
def map (g : X → Y) : Mean Y where
  toLinearMap := {
    toFun := fun f => m <| f ∘ g
    map_add' := fun f h => map_add ..
    map_smul' := fun c f => map_smul m ..
  }
  const' := m.const'
  nonneg' h _ hc := m.nonneg' (by grind) fun x => hc _

/-! Helper forms of linearity for rewriting expressions under binders. -/

lemma add f g : m (fun x => f x + g x) = m f + m g := map_add ..
lemma sub f g : m (fun x => f x - g x) = m f - m g := map_sub ..
lemma mul a f : m (fun x => a * f x) = a * m f := map_smul m ..
lemma sum {I } s (f : I → X → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr
  ext 
  simp

lemma Bdd.sum {I } s (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bdd <| f i) : Bdd fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const ..
  | insert i s his ih =>
    simp  [Finset.sum_insert his]
    exact (hf i <| by simp).add <| ih fun j hj => by
      grind
end Mean
end OAI.NumberTheory.Beal
