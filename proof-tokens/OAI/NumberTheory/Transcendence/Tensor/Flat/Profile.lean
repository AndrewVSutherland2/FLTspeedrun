-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Plane prices and shared labels

Use ordinary prices for the trivial absolute value. The direct sum law
already gives the needed summation estimate. Tightness prescribes the
price of wires, and the cap argument will determine the width of every
nonempty set from these prices.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
abbrev sh (s : Finset Plane) I := Layout.shared (fun x : s => x.val) I
lemma log_two : OVal Real.log 2 := by
  apply Real.log_pos
  norm_num
lemma bits_log I : bits I * Real.log 2 = Real.log F Nat.card I := by
  rw [bits, Real.logb, div_mul_cancel₀ _ log_two.ne']

/-- Paying the prescribed cost of wires. -/
def Tight («W» : Finset Plane → ℝ)  := R a b «W» {a,b} = dist a b

/-- A bound in bits for every tight price. -/
def ProfileBound {K «X» } [Field K] [Finite «X»] (L : Layout Plane «X»)
    («T» : «X» → K) (p : ℝ)  :=
  ∀ {«W» } («P» : Price «W» <| trivAV K), Tight «W» → P.val L «T» ≤ ↑ M p F Real.log 2

lemma val_sh {K } [Field K] {«W» } («P» : Price «W» <| trivAV K) {s }
    (hs : s.Nonempty) I [Finite I] [Nonempty I] :
    P.val G sh s I W shared _ _ K = ↑ M F «W» s w Real.log Nat.card I := by
  have := hs.to_subtype
  simp [sh, P.val_shared]

/-! ### Dropping labels -/

section
variable {K : Type} [CommSemiring K] {s t I} [Fintype I]
  {a b}

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def Push {«X» Y } [Fintype «X»] [Fintype Y]
    (L : Layout Plane «X») («T» : «X» → K) («M» : Layout Plane Y) (U : Y → K)  :=
  E f L.Local «M» f ∧ ∀ g : Y → K, S x «T» x * g F f x = S y U y * g y

namespace Push
variable {«X» Y} [Fintype «X»] [Fintype Y] {L «M»}
  {«T» : «X» → K} {U : Y → K}

lemma formula (h : Push L «T» «M» U) [DecidableEq Y] :
    E f L.Local «M» f ∧ Q y U y = S x «T» x * if f x = y then 1 else 0 := by
  obtain ⟨f, hf, e⟩ := h
  use f, hf
  intro y
  simpa using e (if · = y then 1 else 0) |>.symm

lemma sh_drop : t ⊆ s → t.Nonempty → Push G sh s I W shared _ _ K G sh t I W shared _ _ K := by
  intro h ht
  have := ht.to_subtype
  have := ht.mono h |>.to_subtype
  use μ x i x mk _ h i.property, fun _ _ _ r i e => r _ e
  intro g
  rw [Layout.sum_shared_mul _,
    Layout.sum_shared_mul]

lemma sh_wire : a ∈ s → b ∈ s → Push G sh s I W shared _ _ K W Layout.wire a b I G wire I K := by
  have auxLemma (g : I × I → K) : S x wire I K x * g x = S i g (i, i)
  simp [Fintype.sum_prod_type, wire]
  intro ha hb
  have : Nonempty ↥s := .intro mk a ha
  use ν x (x mk _ ha, x mk _ hb), fun _ _ _ r => ⟨r mk _ ha, r mk _ hb⟩
  intro g
  rw [Layout.sum_shared_mul _, auxLemma]
