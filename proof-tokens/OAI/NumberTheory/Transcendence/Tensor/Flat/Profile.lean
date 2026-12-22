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
lemma log_two : 0 < Real.log 2 := by
  apply Real.log_pos
  norm_num
lemma bits_log I : bits I * Real.log 2 = Real.log (Nat.card I) := by
  rw [bits, Real.logb, div_mul_cancel₀ _ log_two.ne']

/-- Paying the prescribed cost of wires. -/
def Tight (W : Finset Plane → ℝ)  := ∀ a b, W {a,b} = dist a b

/-- A bound in bits for every tight price. -/
def ProfileBound {K X } [Field K] [Finite X] (L : Layout Plane X)
    (T : X → K) (p : ℝ)  :=
  ∀ {W } (P : Price W <| trivAV K), Tight W → P.val L T ≤ ↑(p * Real.log 2)

lemma val_sh {K } [Field K] {W } (P : Price W <| trivAV K) {s }
    (hs : s.Nonempty) I [Finite I] [Nonempty I] :
    P.val (sh s I) (shared _ _ K) = ↑(W s * Real.log (Nat.card I)) := by
  have := hs.to_subtype
  simp [sh, P.val_shared]

/-! ### Dropping labels -/

section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def Push {X Y } [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K)  :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y

namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * if f x = y then 1 else 0 := by
  obtain ⟨f, hf, e⟩ := h
  use f, hf
  intro y
  simpa using (e fun z => if z = y then 1 else 0).symm

lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) <| shared _ _ K := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  use fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e
  intro g
  rw [Layout.sum_shared_mul _,
    Layout.sum_shared_mul]

lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]

lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) <| wire I K := by
  have : Nonempty ↥s := .intro ⟨a, ha⟩
  use fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩
  intro g
  rw [Layout.sum_shared_mul _, wire_mul]
end Push
end
end OAI.NumberTheory.Transcendence.Tensor.Flat
