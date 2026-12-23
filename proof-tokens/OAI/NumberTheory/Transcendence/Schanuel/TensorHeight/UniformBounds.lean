-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Weights
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-!
# Uniform bounds for powers of a family of tensors
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
set_option maxHeartbeats 50000
variable {K «S» «T»} [Field K] [NumberField K] [Places K] {I}
open Filter
open scoped Pointwise
/-- Bonds uniformly across a menu. -/
def UniformBound («P» : WeightedPrices K «S» I) (U : Set <| Obj K «S») (a : ℝ) (b : I → ℝ)  :=
  Local x U PowerBound «P» x a b

namespace UniformBound
variable {«P» : WeightedPrices K «S» I} {U «V»}
  {a a'} {b b' : I → ℝ}
lemma singleton {x } : PowerBound «P» x a b → UniformBound «P» {x} a b := by
  rintro _ _ rfl
  assumption

section
variable (h : UniformBound «P» U a b)
include h
lemma mono (ha : a ≤ a') (hb : Q i b i ≤ b' i) :
    UniformBound «P» U a' b' := μ _ hx h _ hx |>.mono ha hb
lemma mul («k» : UniformBound «P» «V» a' b') :
    UniformBound «P» M U «V» B a a' ν i b i + b' i := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h _ hx |>.mul <| «k» _ hy

lemma pow (n : ℕ) : UniformBound «P» (U^n) M n a (n * b ·) := by
  induction n with
  | zero =>
    simp
    exact singleton PowerBound.one
  | succ n ih => simpa  [pow_succ, add_mul] using ih.mul h
end

lemma pad {x } {«J» : ℕ} (hj : OVal «J») (h : UniformBound «P» U M «J» a («J» * b ·))
    (buy : AsymptoticSpan (x^«J») U) c {ε } : OVal ε → ∃ A : Alpha .., A.Finite ∧
      (R n y (n,y) ∈ A → PowerBound «P» y M n a (n * b ·)) ∧
      tail n atTop DualBound G Words A M «J» n M c («J»*n : ) M ε («J»*n : ) <| x^ M «J» n := by
  intro he
  obtain ⟨«B», fb, hb, yes⟩ := buy _ M ε «J» <| by positivity
  refine ⟨TensorPrice.pad «J» «B», fb.image _, J, yes.mono J⟩
  rintro n y ⟨⟨m,z⟩, hz, e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨«w», hw, rel⟩ := hb hz
  simpa  [Nat.mul_comm «J», mul_assoc] using h.pow m «w» hw |>.res rel
  intro n t
  rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
  exact t.mono F words_pad hj le_rfl le_rfl
end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Finite «S»] [Nonempty «S»] x «V» (b: Price .. → ℝ): Live «V» →
    (∀ n: ℕ,«V»^n |>.Finite) →
    (Q i ∃ y ∈ «V»,b i ≤ i y) → (Q a ∃ («J»: ℕ) (_: OVal «J») («T»: Type) (_: Finite «T») (f: «S» →
        «T») (_: Function.Injective f) («P» :
        WeightedPrices ..) (_: Q i V P.price i pull f = i) (U : Set <| Obj K «T»),UniformBound «P» U
          M «J» a («J» * b ·) ∧
        AsymptoticSpan (Obj.map f x^«J») U) → AsymptoticSpan x «V» := by
  intro live finite budget finance
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply splice _ _ live
  intro c hc ε he
  obtain ⟨«J»,hj, «T», _, f, hf, «P», ext, U, fund, buy⟩ := finance <| -B B cap ε 2 c M 2 F bits r.X
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c <| half_pos he
  obtain ⟨«B», fb, cheap, upgrade⟩ := redeem fa hb F r.map f hc he <| by grind
  use «J», hj, B.pre f, Alpha.finite_pre fb hg
  constructor
  intro m y hy _
  apply buy_of_prices _ _ F finite m <| live.pow m
  intro i
  obtain ⟨z, hz, low⟩ := budget i
  use z^m, Set.pow_mem_pow hz, ((congrArg (· y) <| ext i).symm.trans_le
      <| cheap m _ hy i).trans <| by simp; gcongr
  filter_upwards [tickets, tendsto_atTop_mono (Nat.le_mul_of_pos_left · hj)
    tendsto_id |>.eventually upgrade] with n t «u»
  apply DualBound.word_unmap hg
  simpa  using «u» t
