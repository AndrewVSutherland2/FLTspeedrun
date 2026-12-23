import OAI.Combinatorics.WeakComposition
import OAI.NumberTheory.Beal.Gauss.Trial
import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
open scoped PointwiseFamily
-- From OAI/NumberTheory/Beal/PowerPrice/Trial.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PowerPrice/Penalty.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PowerPrice/Torus.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice
open Cone Gauss
section

 
variable {«S» : Type} {ι : «S» → Type} {A «X» «B»} [Field A] [Field «B»]
abbrev Var («X» : Type) (ι : «S» → Type) := Sigma ι ⊕ «S» × Fin F Nat.card «X»
variable {«C» : Type}

/-- Extract signal variables. -/
def sig (z : Var «X» ι → «C») s i := z <| .inl mk s i

/-- Marker variable, replaced by 1 at index zero. -/
def mark [One «C»] (z : Var «X» ι → «C») s  «k»  :=
  if k.val = 0 then 1 else z <| .inr mk s «k»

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
  simp  [ trial, scale, up_mul]
  rfl

lemma trial_eval σ (z : Var .. → «B») (s : «S») («k» : Fin _) x :
    MvPolynomial.eval₂Hom σ z W R.trial.coeff s «k» x =
      mark z s «k» * R.signal σ F sig z s x ^ k.val := by
  dsimp  [trial]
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
end Rig
end
open Real Finset BigOperators OAI.Combinatorics
section
def pen r b  («k» : ℕ)  := «k» * max 0 (log «k» - log M b r - 1) / M 2 b
@[simp] lemma pen_zero r b : pen r b 0 = 0 := by simp [pen]

lemma pen_mono r {b } : OVal b → Monotone G pen r b := by
  intro _ «k» l h
  apply div_le_div_of_nonneg_right _ <| by positivity
  by_cases hk : «k» = 0
  rw [hk, Nat.cast_zero, zero_mul]; positivity
  gcongr

lemma tangent {x y } : Z x → OVal y → x * u (log y - log x) ≤ y := by
  intro hx hy
  rcases hx.eq_or_lt with h | h
  simpa [← h] using hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  apply log_le_sub_one_of_pos
  positivity
variable {r b }

lemma pow_le (hr : OVal r) (hb : OVal b) «k» {z } : Z z → exp (-b * pen r b «k») * z^«k» ≤ exp
    (b*r/2 * z^2) :=
  by
  intro hz
  by_cases hk : «k» = 0
  simpa [hk] using one_le_exp <| by positivity
  rcases hz.eq_or_lt with h | h
  simp [← h, zero_pow hk]
  rw [← log_le_log_iff (by positivity) <| by positivity,
    log_mul (by positivity) <| by positivity, log_exp, log_pow, log_exp]
  have := tangent F Nat.cast_nonneg «k» <| show OVal b*r*z^2 by positivity
  rw [log_mul (by positivity) <| by positivity, log_pow] at this
  linear_combination this / 2 + (by
    rw [pen, div_mul_cancel₀ _ <| by positivity]
    apply mul_le_mul_of_nonneg_left <| le_max_right ..
    positivity : «k» * (log «k» - log _ - 1) ≤ pen r .. * M 2 b) / 2

/-- Expectation envelope. -/
def «G» r  (p : ℝ × ℝ)  :=
  p.2 / 2 * (log B p.2 p.1 - log r - eulerMascheroniConstant) + r / 2

lemma G_continuousAt r {m } : OVal m → ContinuousAt F «G» r (0,m) := by
  unfold «G»
  fun_prop (disch := positivity)

lemma G_limit {m } (hm : OVal m) α :
    «G» M m F exp (-2*α) (0,m) =
      m * B C α cap eulerMascheroniConstant 2 cap F exp (-2*α)  2 := by
  simp  [«G»]
  rw [log_mul hm.ne' <| by positivity, log_exp]
  ring

lemma expect_pen_le (hr : OVal r) (hb : OVal b) {n } d i :
    𝔼 «k» : WeakComposition n d, pen r b F k.val i ≤ «G» r (1/b, d/n/b) := by
  have auxLemma  (hr : OVal r) (hb : OVal b) «k» :
    pen r b «k» ≤ B C M «k» F log «k» M «k» u F log M b r M b r / M 2 b
  apply div_le_div_of_nonneg_right _ <| by positivity
  rw [P mul_max_of_nonneg <| by positivity]
  apply max_le
  linear_combination tangent F Nat.cast_nonneg «k» <| show OVal b*r by positivity
  linear_combination mul_nonneg hb.le hr.le
  have : NeZero n := .«mk» i.pos.ne'
  apply (expect_le_expect μ «k» _ auxLemma hr hb _).trans
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul .., WeakComposition.expect_val]
  simp only [«G»]
  rw [← add_div, log_div (by positivity) hb.ne', log_mul hb.ne' hr.ne']
  linear_combination WeakComposition.expect_mul_log_le d i / M 2 b + r/2 * mul_inv_cancel₀ hb.ne'
end
open RealInnerProductSpace
variable {K A «X» «S» : Type} {ι : «S» → Type} [Field K] [Field A]

def Rig.RMS [Q s Fintype <| ι s] [NumberField K] [Fintype «X»]
    («R» : Rig A «X» ι) e  (ρ : (K →+* ℂ) → Q s ι s → ℝ)  :=
  ∃ «B» : _ → «S» → ℝ,
    (∀ (σ : A →+* ℂ) s, S i exp M 2 W ρ F σ.comp e s i *
      𝔼 x, ‖σ <| R.coeff s i x‖ ^ 2 ≤ «B» F σ.comp e s) ∧
    Q s 𝔼 σ, «B» σ s ≤ 1

/-- Weights of the marker variables in the initial trial. -/
def charges (m : «S» → ℝ) α b ε s «k» :=
  ε * pen (m s * exp (-2*α)) b «k»

@[simp] lemma charges_zero m α b ε (s : «S») :
    charges m α b ε s 0 = 0 := by simp [charges]

def signed (z : Var .. → ℂ) (d : Var .. → Bool) (j : Var «X» ι) :=
  if d j then -z j else z j

def radius (ρ : Q s ι s → ℝ) m α b   :=
  extend «X» (μ s i α + ρ s i) <| charges m α b <| -b
variable [ΣK s Fintype ι] («R» : Rig A «X» ι)
section
variable (σ) {ρ m α b}
  {z : Var «X» ι → ℂ} (hz : Q j ‖z j‖ = exp (radius ρ m α b j))
include hz

lemma entry [Fintype «S»] [Finite «X»] [Nonempty «X»] d x
    s («k» : Fin _) : OVal b → OVal m s → ‖MvPolynomial.eval₂Hom σ G signed z d
        <| R.trial.coeff s «k» x‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ F sig G signed z d s x‖ ^ 2) := by
  intro hb hm
  rw [R.trial_eval, norm_mul, norm_pow, (by
    unfold mark
    split
    rename_i h
    rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signed
    split
    rw [norm_neg]; exact hz _
    exact hz _ : ‖mark ..‖ = exp (-b * pen _ b k.val))]
  apply pow_le _ hb _ <| norm_nonneg _
  positivity
variable [Fintype (Var «X» ι → Bool)]

lemma average [Fintype «X»] s {«B» } : OVal b → OVal m s → S i exp M 2 G ρ s i * 𝔼 x, ‖σ
    <| R.coeff s i x‖ ^ 2 ≤ «B» → 𝔼 d,𝔼 x,b * (m s * exp (-2*α)) / 2
        * ‖R.signal σ F sig G signed z d s x‖ ^ 2
      ≤ b * M cap F m s 2 «B» := by
  have auxLemma x s :
    𝔼 d, ‖R.signal σ F sig G signed z d s x‖ ^ 2 =
      exp M 2 α * S i exp M 2 G ρ s i * ‖σ <| R.coeff ..‖ ^ 2
  have auxLemma {«ν» ι : Type} [Fintype ι] [Fintype <| «ν» → Bool]
    v (hv : Function.Injective v) (z : ι → ℂ) :
    𝔼 d : «ν» → Bool, ‖ S i if d <| v i then -z i else z i‖ ^ 2 = S i ‖z i‖ ^ 2
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i, ← Fintype.expect_const (ι := «ν» → Bool) ⟪z i, z i⟫]
  apply expect_congr rfl
  intro d _
  split
  simp
  rfl
  intro j _ h
  rw [← neg_eq_self, ← expect_neg_distrib]
  let e  := Equiv.piCongrRight (if v i
      = · then .«mk» not not Bool.not_not Bool.not_not else Equiv.refl _)
  apply Fintype.expect_equiv e
  intro d
  rw [← inner_neg_left]
  congr
  cases hd : d _ <;> simp [e, hd]
  simp [e, hv.ne h.symm]
  simp
  simp  [Rig.signal, sig, signed, ite_mul]
  rw [auxLemma, mul_sum]
  apply sum_congr rfl
  intro 
  rw [norm_mul, hz, show radius .. = α + ρ .. from rfl]
  simp  [sq, two_mul, exp_add]; ac_rfl
  intro
  simpa
  intro hb hm h
  rw [expect_comm]
  simp_rw [← mul_expect, auxLemma, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  apply Eq.trans_le _ <| mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h <| by positivity) hb.le
  field_simp
end
variable («Q» : Q s ι s → ℝ)

/-- Weights in the initial rig. -/
def wt b s i := «Q» s i / b

/-- How the weight numerators shift with the torus radii. -/
def shift κ α (ρ : Q s ι s → ℝ) s i :=
  «Q» s i + κ * B α G ρ s i

/-- Construct admissible torus bounds for the cancellation product formula step. -/
lemma arch_exists [NumberField K] [Fintype «S»] [Fintype «X»] [Nonempty «X»]
    [Fintype <| Var «X» ι → Bool]
    {e } «Q» α {ρ }
    (hR : R.RMS e ρ) {m } (hm : Q s OVal m s)
    {κ b q } : OVal κ → OVal b → Z q → ∃ «M» : (K →+* ℂ) → ℝ, 𝔼 σ, «M» σ ≤ b * S s m s / 2 ∧
      R.trial.Arch e (μ σ j let «w» := extend «X» G wt «Q» b (charges m α b <| κ/B 1 q) j
        (extend «X» G wt (shift «Q» κ α <| ρ σ) b 0 j - «w» +
          q * (extend «X» G wt «Q» b 0 j - «w»)) / cap κ b) «M» id := by
  intro hk hb hq
  obtain ⟨«B»,hB,hmean⟩ := hR
  use ν σ S s b * (m s / 2 * «B» σ s)
  constructor
  rw [expect_sum_comm, mul_sum]
  apply sum_le_sum
  intro s _
  rw [← mul_expect, ← mul_expect]
  exact mul_le_mul_of_nonneg_left G mul_le_of_le_one_right (div_nonneg V hm s le
      <| by norm_num) F hmean s hb.le
  intro σ z hz'
  have hz j : ‖z j‖ = exp (radius w ρ σ.comp e m α b j)
  rw [hz']
  cases j <;>
    simp  [radius, extend, wt, shift, charges, 
      Pi.zero_apply] <;>
    field_simp <;> ring
  use μ d x S s b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ F sig G signed z d s x‖ ^ 2
  constructor
  intro d x «k»
  rw [exp_sum]
  exact prod_le_prod₀ (k k norm_nonneg _) μ s _ entry «R» σ hz d x s _ hb <| hm s
  simpa only [expect_sum_comm] using sum_le_sum μ s _ average «R» σ hz s hb F hm s <| hB ..
