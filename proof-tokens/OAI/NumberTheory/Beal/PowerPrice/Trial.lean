-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
import OAI.NumberTheory.Beal.Gauss.Trial
open scoped PointwiseFamily
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss OAI.NumberTheory.ExtendedRiemannHypothesis
variable {«S» : Type} {ι : «S» → Type} {A «X» «B»} [Field A] [Field «B»]
abbrev Var («X» : Type) (ι : «S» → Type) := Sigma ι ⊕ «S» × Fin F Nat.card «X»

section
variable {«C» : Type}
/-- Extract signal variables. -/
def sig (z : Var «X» ι → «C») s i := z <| .inl mk s i

/-- Marker variable, replaced by 1 at index zero. -/
def mark [One «C»] (z : Var «X» ι → «C») (s : «S») «k»  :=
  if k.val = 0 then 1 else z <| .inr mk s «k»
end

/-- Combine the two sets of weights. -/
def extend «X» («w» : Q s ι s → ℝ) (f : «S» → ℕ → ℝ) : Var «X» ι → ℝ :=
  Sum.elim (ν p «w» p.1 p.2) ν p f p.1 p.2.val
lemma smul_extend («w» : Q s ι s → ℝ) (g : ℝ) : g • extend «X» «w» 0 = extend «X» (g • «w») 0 := by
  ext (p|p)
  rfl
  simp [extend]

variable [Fintype «S»] [ΣK s Fintype ι]
def vars «X» (a : Arena A «B») («w» : Q s ι s → ℝ) := sig <| a.x <| extend «X» «w» 0
lemma av_vars {a : Arena A «B»} {p } (ha : a.Generic p)
    «w» s (i : ι s) : p.av (vars «X» a «w» s i) = Real.exp (-«w» s i) := ha ..

namespace Rig
variable («R» : Rig A «X» ι) [Finite «X»] [Nonempty «X»]
def trial : Trial A G Var «X» ι «X» where
  env := R.env
  tap := R.tap
  «S»
  idx _ := Fin _
  site s := up <| R.top s
  coeff s «k» x := mark MvPolynomial.X s «k» *
    R.signal MvPolynomial.C F sig MvPolynomial.X .. ^ k.val
  sep := R.separates
  unit _ := mk G .«mk» 0 Nat.card_pos by
    intro x
    simp [mark]
  integral s «k» x := by
    apply mul_mem
    unfold mark
    split
    exact one_mem _
    exact intPoly_X _
    apply pow_mem
    exact sum_mem μ i _ mul_mem F intPoly_X _ <| intPoly_C <| R.integral s i x

lemma trial_dim : R.trial.dim = B 1 F Fintype.card «S» * Real.log F Nat.card «X» := by
  change Real.log _ + ∑ _s : «S», Real.log w Nat.card Fin _ = _
  simp [add_mul]

lemma trial_scale g : V R.scale g trial = R.trial.scale g := by
  simp  [Trial.scale, trial, scale, up_mul]
  rfl

lemma trial_eval σ (z : Var .. → «B») (s : «S») («k» : Fin _) x :
    MvPolynomial.eval₂Hom σ z W R.trial.coeff s «k» x =
      mark z s «k» * R.signal σ F sig z s x ^ k.val := by
  dsimp only [trial]
  simp
  congr
  unfold mark
  split <;> simp
  simp [signal, sig]

omit [Finite «X»] [Nonempty «X»] in
lemma av_mark {a : Arena A «B»} {p } (ha : a.Generic p)
    («w» : Q s ι s → ℝ) f s (hf : f s 0 = 0) «k» :
    p.av W mark F a.x W extend «X» «w» f s «k» = Real.exp (-f s k.val) := by
  unfold mark
  split
  rename_i h
  rw [map_one, h, hf, neg_zero, Real.exp_zero]
  exact ha ..
