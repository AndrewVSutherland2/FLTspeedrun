module -- Revised for ShortFLT9, adapted from OpenAI.

public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Mean.Refine

@[expose] public noncomputable section

/-!
## Monomials
-/

namespace OAI.NumberTheory.Beal.Gauss

section

variable {ν A B : Type}

/-- Pairing of an exponent vector with weights or log radii. -/
def wt (d : ν →₀ ℕ) : (ν → ℝ) →ₗ[ℝ] ℝ where
  toFun w := d.sum fun j n => n * w j
  map_add' w z := by simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum,
      mul_left_comm c]

@[fun_prop] theorem continuous_wt (d : ν →₀ ℕ) : Continuous (wt d) := by
  change Continuous fun w : ν → ℝ => ∑ j ∈ d.support, (d j : ℝ) * w j
  fun_prop

def mon [CommMonoid A] (d : ν →₀ ℕ) (x : ν → A) : A := d.prod fun j n => x j ^ n

theorem mon_mul [CommMonoid A] (d : ν →₀ ℕ) (x y : ν → A) : mon d (x*y) = mon d x * mon d y := by
  simp only [mon, Finsupp.prod, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem mon_radius [CommMonoid A] {F : Type*} [FunLike F A ℝ] [MonoidHomClass F A ℝ]
    {f : F} {x : ν → A} {w : ν → ℝ} (h : ∀ j, f (x j) = Real.exp (w j)) (d : ν →₀ ℕ) :
    f (mon d x) = Real.exp (wt d w) := by
  simp [mon, Finsupp.prod, wt, Finsupp.sum, map_prod, h, Real.exp_sum, Real.exp_nat_mul]

open MvPolynomial
variable [CommSemiring A] [CommSemiring B]

theorem expand {P : MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (h : P.support ⊆ D) (f : A →+* B) (x : ν → B) :
    eval₂Hom f x P = ∑ d : D, mon d.val x * f (P.coeff d.val) := by
  change eval₂ _ _ _ = _
  rw [eval₂_eq, Finset.sum_subset h _, ← Finset.sum_attach]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro d _ hd
    rw [notMem_support_iff.mp hd, map_zero, zero_mul]

end

section

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A B : Type} [Field A] [Field B]
variable {ν X : Type}

def coeff (P : X → MvPolynomial ν A) (d : ν →₀ ℕ) : X → A := fun x => (P x).coeff d

/-- A price on the arena is good if variables have the desired valuations
and coefficient extraction from a polynomial tensor is cheap. -/
structure Good (a : Arena A B) (p : PriceAt B) : Prop where
  inj {ν : Type} [Finite ν] (w : ν → ℝ) : Function.Injective (a.eval w)
  generic : a.Generic p
  lower {ν X : Type} [Finite ν] [Finite X]
    (w : ν → ℝ) {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) :
    p.price.real L (a.emb ∘ coeff P d) - wt d w ≤
      p.price.real L (a.eval w ∘ P) + Flat.width s * Real.log D.card

theorem coeff_mem {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (hD : ∀ x, (P x).support ⊆ D) {d} (hd : coeff P d ≠ 0) : d ∈ D := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
  exact hD x (MvPolynomial.mem_support_iff.mpr hx)

theorem eval_ne {a : Arena A B} [Finite ν] {w : ν → ℝ} (h : Function.Injective (a.eval w))
    {P : X → MvPolynomial ν A} (hP : P ≠ 0) : a.eval w ∘ P ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero_iff _ h).mpr hx⟩

/-- Ability to extend prices while preserving boundedness of sets of absolute values. -/
def Extending (a : Arena A B) : Prop :=
  ∀ f : A → ℝ, ∃ g : B → ℝ,
    ∀ (v : AbsoluteValue A ℝ) (P : PlanePrice v),
      (∀ x, v x ≤ f x) →
      DenseRange (fun x : Aˣ => Real.log (v x)) →
      ∃ p : PriceAt B, Good a p ∧
        (∀ y, p.av y ≤ g y) ∧
        (∀ x, p.av (a.emb x) = v x) ∧
        ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
          p.price.real L (a.emb ∘ T) = P.real L T

end

/-!
## Intermediate product formula apparatus

A Gauss system satisfying the product formula inequality for constant tensors.
-/

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]

/-- ℓ¹ archimedean bound for an ordinary tensor. -/
def Arch {X : Type} [Fintype X] (i : K →+* A) (T : X → A) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))

/-- Comparison on integral constant tensors. -/
def Dominates (a : Arena A B) (p : PriceAt B) (b : Arena A B) (q : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) →
    q.price.real L (b.emb ∘ T) ≤ p.price.real L (a.emb ∘ T)

open scoped BigOperators

structure Core {i : K →+* A} (S : System i) : Prop where
  cold_good : Good S.arena S.cold
  good {v t} (s : S.Ω v t) : Good S.arena (S.lab s)
  dom {v t} (s : S.Ω v t) : Dominates S.arena S.cold S.arena (S.lab s)
  hom {X : Type} [Finite X] (L : Layout Plane X) {T : X → A}
      (h : ∀ x, IsIntegral ℤ (T x)) {g : ℝ} (hg : 0 < g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ T) =
    S.cold.price.real L (S.arena.emb ∘ T)
  regular (v t) : ∃ _ : TopologicalSpace (S.Ω v t), CompactSpace (S.Ω v t) ∧
    (S.mean v t).Regular ∧
    ∀ {X : Type} [Finite X] (L : Layout Plane X) (T),
      Continuous (fun s : S.Ω v t => (S.lab s).price.real L T)
  pf {X : Type} [Fintype X] (L : Layout Plane X) {T : X → A}
     (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
     (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
      t * 𝔼 σ, M σ

end OAI.NumberTheory.Beal.Gauss
