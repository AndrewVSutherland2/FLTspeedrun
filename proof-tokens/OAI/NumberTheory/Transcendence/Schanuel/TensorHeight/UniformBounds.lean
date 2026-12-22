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
variable {K S T : Type} [Field K] [NumberField K] [Places K] {I : Type*}
open Filter
open scoped Pointwise
/-- Bonds uniformly across a menu. -/
def UniformBound (P : WeightedPrices K S I) (U : Set <| Obj K S) (a : ℝ) (b : I → ℝ)  :=
  ∀ x ∈ U, PowerBound P x a b

namespace UniformBound
variable {P : WeightedPrices K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}
lemma singleton {x } (h : PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  assumption

lemma mono (h : UniformBound P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    UniformBound P U a' b' := fun _ hx => (h _ hx).mono ha hb
lemma mul (h : UniformBound P U a b) (k : UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') fun i => b i + b' i := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul <| k _ hy

lemma pow (h : UniformBound P U a b) (n : ℕ) : UniformBound P (U^n) (n*a) fun i => n * b i := by
  induction n with
  | zero =>
    simp
    exact singleton PowerBound.one
  | succ n ih => simpa  [pow_succ, add_mul] using ih.mul h

lemma pad {x } {J : ℕ} (hj : 0 < J) (h : UniformBound P U (J*a) fun i => J * b i)
    (buy : AsymptoticSpan (x^J) U) c {ε } (he : 0 < ε) :
    ∃ A : Alpha .., A.Finite ∧
      (∀ n y, (n,y) ∈ A → PowerBound P y (n*a) fun i => n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A <| J*n) (c*(J*n : )) (ε*(J*n : )) <| x^(J*n) := by
  obtain ⟨B, fb, hb, yes⟩ := buy _ (ε*J) <| by positivity
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  rintro n y ⟨⟨m,z⟩, hz, e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨w, hw, rel⟩ := hb hz
  simpa  [Nat.mul_comm J, mul_assoc] using (h.pow m w hw).res rel
  intro n t
  rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
  exact t.mono (words_pad hj) le_rfl le_rfl
end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Finite S] [Nonempty S] x V (b : Price .. → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V^n).Finite) (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a ,
      ∃ (J : ℕ) (_ : 0 < J) (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f) (P :
        WeightedPrices ..) (_ : ∀ i, (P.price i).pull f = i) (U : Set <| Obj K T), UniformBound P U
          (J*a) (fun i => J * b i) ∧
        AsymptoticSpan (Obj.map f x^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply splice _ _ live
  intro c hc ε he
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance <| -(ε/2 + c + 2 * bits r.X)
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c <| half_pos he
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he <| by grind
  use J, hj, B.pre f, Alpha.finite_pre fb hg
  constructor
  intro m y hy _
  apply buy_of_prices _ _ (finite m) <| live.pow m
  intro i
  obtain ⟨z, hz, low⟩ := budget i
  use z^m, Set.pow_mem_pow hz, ((congrArg (fun q  => q y) <| ext i).symm.trans_le
      <| cheap m _ hy i).trans <| by simp; gcongr
  filter_upwards [tickets, (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj)
    tendsto_id).eventually upgrade] with n t u
  apply DualBound.word_unmap hg
  simpa  using u t
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
