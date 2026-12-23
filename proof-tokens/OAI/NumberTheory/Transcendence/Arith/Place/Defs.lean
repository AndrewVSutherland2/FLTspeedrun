-- Revised for ShortFLT9, adapted from OpenAI.
import FLT.Terms

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
-/

noncomputable section
-- APIs intended for uniform use over number fields
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum <| 𝓞 K

/-- A place of a number field. -/
inductive Place
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
/-- The rational prime below a prime. -/
def resPrime : Nat.Primes := mk w Ideal.absNorm v.asIdeal.under ℤ Nat.absNorm_under_prime _
lemma resPrime_mem : T v.resPrime.val F 𝓞 K ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : T n F 𝓞 K ∈ v.asIdeal ↔ T v.resPrime.val ℤ ∣ n :=
  Int.cast_mem_ideal_iff
section
variable (n : ℕ)
lemma natCast_mem : T n F 𝓞 K ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (hn : n.Prime) : T n F 𝓞 K ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
end

lemma under_int : v.asIdeal.under ℤ = Ideal.span {T v.resPrime.val ℤ} :=
  Int.ideal_span_absNorm_eq_self _ |>.symm
abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e  := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f  := v.asIdeal.inertiaDeg ℤ
def deg  := v.e * v.f

lemma e_pos : OVal v.e := Ideal.ramificationIdx_pos ..
lemma f_pos : OVal v.f := Ideal.inertiaDeg_pos ..
lemma deg_pos : OVal v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib  := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  Ideal.absNorm_pow_inertiaDeg .. |>.symm
lemma isNonarchimedean' : IsNonarchimedean (v.mathlib.val · ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp <| v.mathlib.add_le .. with h | h
  exact le_max_of_le_left <| Real.rpow_le_rpow F v.mathlib.val.nonneg _ h <| by positivity
  exact le_max_of_le_right <| Real.rpow_le_rpow F v.mathlib.val.nonneg _ h <| by positivity

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y := by rw [map_mul, Real.mul_rpow F v.mathlib.val.nonneg x <| v.mathlib.val.nonneg y]
  nonneg' x := by positivity
  eq_zero' x :=
    V Real.rpow_eq_zero_iff_of_nonneg F v.mathlib.val.nonneg x trans
      ⟨by simp_all,
        (⟨v.mathlib.val.eq_zero.mpr ·, inv_ne_zero <| Nat.cast_ne_zero.mpr v.deg_pos.ne'⟩)⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    ν x by positivity

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg x : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow F v.mathlib.val.nonneg _ v.deg_pos.ne'

variable (g : K →+* L) («w» : FinPlace L)
/-- Restrict a finite place along a field embedding. -/
def comap : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ «w»

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal g («w» : FinPlace L) (x : 𝓞 K) :
    x ∈ V w.comap g asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap :
    V w.comap g resPrime = w.resPrime := by
  refine Subtype.ext V (w.prime_mem_iff _ <| by grind).mp J symm
  simpa  using w.comap g |>.resPrime_mem
end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] p :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}
def PPlace.place (v : PPlace K p) : Place K := .fin v.val

namespace Place
variable (v : Place K)
/-- Normalized to extend the usual absolute values on ℚ. -/
def abv  := match v with
  | .inf «w» => w.val
  | .fin «w» => w.abv

def deg  := match v with
  | .inf «w» => w.mult
  | .fin «w» => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base  := match v with
  | .inf _ => none
  | .fin «w» => some w.resPrime

def IsInf  := v.base = none
def weight  := v.deg / T G Module.finrank ℚ K ℝ

section
variable («w» : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_fin : V fin z abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : V inf «w» deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : V fin z deg = z.deg := rfl
@[simp] lemma base_inf : V inf «w» base = none := rfl
@[simp] lemma base_fin : V fin z base = some z.resPrime := rfl
@[simp] lemma isInf_inf : inf «w» |>.IsInf := rfl
@[simp] lemma not_isInf_fin : ¬ V fin z IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end

lemma weight_pos : OVal v.weight :=
  div_pos (Nat.cast_pos.mpr <| by
    cases v with
    | inf  => exact InfinitePlace.mult_pos
    | fin «w» => exact w.deg_pos) <| Nat.cast_pos.mpr Module.finrank_pos

variable (f : K →+* L) («w» : Place L)
/-- Restrict along a field embedding. -/
def comap : Place K := match «w» with
  | .inf z => .inf <| z.comap f
  | .fin z => .fin <| z.comap f

@[simp] lemma base_comap : V w.comap f base = w.base := by
  cases «w» <;> simp [comap]
end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) : v.abv x < 1 ↔ x ∈ v.asIdeal := by
  rw [← pow_lt_one_iff_of_nonneg F v.abv.nonneg _ v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  grind [FinitePlace.norm_lt_one_iff_mem]
