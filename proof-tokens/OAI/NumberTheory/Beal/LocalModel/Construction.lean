-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.LocalModel
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Cone Filter Polynomial
open scoped Classical
namespace Construction
theorem primitive {B : Type} [Field B] [CharZero B] {x : B} (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ <| nonZeroDivisors ℤ
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  use f.primPart, f.isPrimitive_primPart
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left <| Int.cast_ne_zero.mpr <| mt content_eq_zero_iff.mp hn

theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]} (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := .mk hp
  let  := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  exact isIntegral_trans x (by
    refine ⟨f.map _, ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit
      <| hf _ <| (C_dvd_iff_dvd_coeff ..).mpr fun i => ?_
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using congrArg (fun g  => g.coeff i) h : IsAlgebraic (ZMod p) x).isIntegral

section
variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}
def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' {x y} hx hy := (P.ultra ..).trans <| max_le hx hy
  zero_mem' := (map_zero P.av).le.trans <| pow_nonneg (P.av.nonneg _) _
  smul_mem' r x hx := (map_mul ..).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) <| hS r.property).trans hx

abbrev RingAt (hS : S ≤ P.int) n := S ⧸ ball p P hS n
abbrev π (hS : S ≤ P.int) n : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk _
theorem aeval_zero hS n (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π ..).toIntAlgHom x) f = 0 ↔ P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem cast_pow (hS : S ≤ P.int) n : ((p.val ^ n : ) : RingAt p P hS n) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av _ ≤ P.av p.val ^ n
  simp

def scalars  :=
  ((integralClosure ℤ <| RingAt p P le_rfl 1).toSubring.comap <| π p P le_rfl 1).map
    P.int.subtype

theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property

theorem alg_mem [CharZero B] {x } (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  refine ⟨.mk x hx, integral_of_primitive p.property (by simpa using cast_pow p P le_rfl 1)  hf ?_,
    rfl⟩
  apply (aeval_zero ..).mpr
  simp [he, map_zero]

theorem lt_mem [CharZero B] {x } (hx : P.av x < 1) : x ∈ scalars p P := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (P.av.pos <| Nat.cast_ne_zero.mpr p.property.ne_zero) hx
  let y : P.int := .mk x hx.le
  refine ⟨y, ⟨_, monic_X_pow _, (aeval_zero p P le_rfl 1 y <| X ^ k).mpr ?_⟩, rfl⟩
  simpa using hk.le

theorem integral hS (h : S ≤ scalars p P)
    n (x : S) : IsIntegral ℤ <| π p P hS n x := by
  obtain ⟨y, hy, he⟩ := h x.property
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero ..).mp hy
  use f ^ n, hf.pow _, (aeval_zero ..).mpr ?_
  simp_all [map_pow, pow_le_pow_left₀]

theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] n : Finite <| RingAt p P hS n := by
  let R := RingAt p P hS n
  let N := p.val ^ n
  have hF  := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨⟨Ideal.Quotient.mk_surjective.forall.mpr <| integral p P hS h n⟩,
      Algebra.FiniteType.of_surjective (π ..).toIntAlgHom Ideal.Quotient.mk_surjective⟩
  let : NeZero N := ⟨pow_ne_zero n p.property.ne_zero⟩
  let  := (ZMod.castHom (ringChar.dvd <| cast_pow ..) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod N) R
  exact Module.finite_of_finite <| ZMod N
end
end Construction

open Construction
variable {B : Type} [Field B] [CharZero B]
theorem exists_of_price p P (hp : P.av p.val < 1)
    (halg : Nonempty <| AlgebraicClosure ℚ →+* B) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ (fun f : ℕ → B => f <| prec i) '' i.2) ∩ O
  have hs i : (s i).Finite := (base.finite_toSet.union <| i.2.finite_toSet.image _).inter_of_left _
  let S i := Subring.closure <| s i
  have hO i : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS i  := (hO i).trans <| scalars_le_int ..
  have hft i : Algebra.FiniteType ℤ <| S i := (Subalgebra.fg_iff_finiteType _).mp
    <| Subalgebra.fg_def.mpr ⟨_, hs i, Algebra.adjoin_int _⟩
  use {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O 
    O_le_int := scalars_le_int ..
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S 
    S_le_O := hO
    eventually_mem_S_seq x hx := (eventually_ge_mem 0 _).mono fun _ hi =>
      Subring.subset_closure ⟨Or.inr ⟨x, hi.2 <| Finset.mem_singleton_self x, rfl⟩, hx _⟩
    R := fun i => RingAt ..
    finite := fun i => Construction.finite p P _ (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }, rfl, fun _ hx ho _ =>
      Subring.subset_closure ⟨Or.inl hx, ho⟩

/-- Copy to keep definitional equality of underlying ordinary price. -/
def withPrice {p } (L : LocalModel B p) P (h : L.toPriceAt = P)  :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }

/-- Construct inner laboratory above any price over `p`. -/
def make p (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty <| AlgebraicClosure ℚ →+* B) (base : Finset B) : LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1

theorem mem_make {p } {P } {hp }
    {halg } {base } {x } (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) : x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i
end OAI.NumberTheory.Beal.LocalModel
