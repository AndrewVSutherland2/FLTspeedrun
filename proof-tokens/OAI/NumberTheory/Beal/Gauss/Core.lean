-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.Beal.Mean.Refine
noncomputable section
/-!
## Monomials
-/

namespace OAI.NumberTheory.Beal.Gauss
section
variable {«ν» A «B» : Type}
/-- Pairing of an exponent vector with weights or log radii. -/
def wt (d : «ν» →₀ ℕ) : («ν» → ℝ) →ₗ[ℝ] ℝ where
  toFun «w» := d.sum μ j n n * «w» j
  map_add' «w» z := by simp [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c «w» := by
    simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

@[fun_prop] theorem continuous_wt (d : «ν» →₀ ℕ) : Continuous <| wt d := by
  change Continuous fun «w» : «ν» → ℝ => ∑ j ∈ d.support, d j * «w» j
  fun_prop

section
variable [CommMonoid A]
def mon (d : «ν» →₀ ℕ) (x : «ν» → A)  := d.prod μ j n x j ^ n
theorem mon_mul d (x y : «ν» → A) : mon d M x y = mon d x * mon d y := by
  simp [mon, Finsupp.prod, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem mon_radius {«F» } [FunLike «F» ..] [MonoidHomClass «F» ..]
    {f : «F»} {x : «ν» → A} {«w» } (h : Q j f F x j = Real.exp F «w» j) d :
    f G mon d x = Real.exp G wt d «w» := by
  simp_all [mon, Finsupp.prod, wt, Finsupp.sum, map_prod, Real.exp_sum, Real.exp_nat_mul]
end

open MvPolynomial
variable [CommSemiring A] [CommSemiring «B»]
theorem expand {«P» } {D : Finset _}
    (h : P.support ⊆ D) (f : A →+* «B») (x : «ν» → «B») :
    eval₂Hom f x «P» = ∑ d : D, mon d.val x * f F P.coeff d.val := by
  change eval₂ .. = _
  rw [eval₂_eq, Finset.sum_subset h _, ← Finset.sum_attach]
  exact Finset.sum_congr rfl μ _ _ mul_comm ..
  grind
end

section
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {A «B» : Type} [Field A] [Field «B»]
  {«ν» «X» : Type}
def coeff («P» : «X» → MvPolynomial «ν» A) (d : «ν» →₀ ℕ) : «X» → A := ν x «P» x |>.coeff d

/-- A price on the arena is good if variables have the desired valuations
and coefficient extraction from a polynomial tensor is cheap. -/
structure Good (a : Arena A «B») p  where
  inj {«ν» : Type} [Finite «ν»] («w» : «ν» → ℝ) : Function.Injective <| a.eval «w»
  generic : a.Generic p
  lower {«ν» «X» : Type} [Finite «ν»] [Finite «X»]
    «w» {L : Layout ..} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {«P» : «X» → MvPolynomial ..} {D : Finset <| «ν» →₀ ℕ}
    (hD : Q x V «P» x support ⊆ D) {d} : coeff «P» d ≠ 0 → p.price.real L
        (a.emb ∘ coeff «P» d) - wt d «w» ≤
      p.price.real L (a.eval «w» ∘ «P») + Flat.width s * Real.log D.card

theorem coeff_mem {«P» : «X» → MvPolynomial «ν» A} {D }
    (hD : Q x V «P» x support ⊆ D) {d} : coeff «P» d ≠ 0 → d ∈ D := by
  intro hd
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
  exact hD x <| MvPolynomial.mem_support_iff.mpr hx

theorem eval_ne {a : Arena A «B»} [Finite «ν»] {«w» } (h : Function.Injective <| a.eval «w»)
    {«P» : «X» → MvPolynomial «ν» A} : «P» ≠ 0 → a.eval «w» ∘ «P» ≠ 0 := by
  intro hP
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr mk x map_ne_zero_iff _ h |>.mpr hx

/-- Ability to extend prices while preserving boundedness of sets of absolute values. -/
def Extending (a : Arena A «B»)  :=
  ∀ f : A → ℝ, ∃ g : «B» → ℝ,
    ∀ v («P» : PlanePrice v),
      (Q x v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log <| v x) →
      E p Good a p ∧
        (Q y p.av y ≤ g y) ∧
        (Q x p.av F a.emb x = v x) ∧
        ∀ {«X» } [Finite «X»] L («T» : «X» → A),
          p.price.real L (a.emb ∘ «T») = P.real L «T»
end

/-!
## Intermediate product formula apparatus

A Gauss system satisfying the product formula inequality for constant tensors.
-/

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.Transcendence.Arith
variable {A «B» K : Type} [Field A] [Field «B»] [Field K] [NumberField K]
/-- ℓ¹ archimedean bound for an ordinary tensor. -/
def Arch {«X» : Type} [Fintype «X»] i («T» : «X» → A) («M» : (K →+* ℂ) → ℝ) :=
  ∀ σ : A →+* ℂ, S x ‖σ <| «T» x‖ ≤ Real.exp w «M» σ.comp i

/-- Comparison on integral constant tensors. -/
def Dominates (a : Arena A «B») (p : PriceAt «B») (b : Arena A «B») (q : PriceAt «B») :=
  ∀ {«X» } [Finite «X»] L {«T» : «X» → A},
    (Q x IsIntegral ℤ <| «T» x) →
    q.price.real L (b.emb ∘ «T») ≤ p.price.real L (a.emb ∘ «T»)

open scoped BigOperators
structure Core {i : K →+* A} («S» : System i)  where
  cold_good : Good S.arena S.cold
  good {v t} (s : S.Ω v t) : Good S.arena <| S.lab s
  dom {v t} (s : S.Ω v t) : Dominates S.arena S.cold S.arena <| S.lab s
  hom {«X» } [Finite «X»] L {«T» : «X» → A}
      (h : Q x IsIntegral ℤ <| «T» x) {g } (hg : OVal g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ «T») =
    S.cold.price.real L (S.arena.emb ∘ «T»)
  regular v t : ∃ _ : TopologicalSpace <| S.Ω v t, CompactSpace G S.Ω v t ∧
    X S.mean v t Regular ∧
    ∀ {«X» } [Finite «X»] (L : Layout Plane «X») «T»,
      Continuous fun s : S.Ω v t => S.lab s |>.price.real L «T»
  pf {«X» } [Fintype «X»] L {«T» : «X» → A}
     (hn : «T» ≠ 0) (hi : Q x IsIntegral ℤ <| «T» x) {«M»} (h : Arch i «T» «M»)
     «V» {t}: OVal t → ∑ v ∈ «V»,v.place.weight * S.mean v t (ν s S.cold.price.real L
         (S.arena.emb ∘ «T») - (S.lab s).price.real L (S.arena.emb ∘ «T»)) ≤
      t * 𝔼 σ, «M» σ
