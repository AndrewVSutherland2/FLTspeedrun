module -- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

public import OAI.NumberTheory.Beal.LocalModel

@[expose] public noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Filter Polynomial

abbrev Modp (p : Nat.Primes) (R : Type) [CommRing R] := R ⧸ Ideal.span {(p.val : R)}

abbrev modp (p : Nat.Primes) {R : Type} [CommRing R] : R →+* Modp p R := Ideal.Quotient.mk _

lemma modp_eq_zero {p : Nat.Primes} {R : Type} [CommRing R] {x : R} :
    modp p x = 0 ↔ (p.val : R) ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma map_int_eval {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (x : A) (g : ℤ[X]) :
    f (aeval x g) = aeval (f x) g := (aeval_algHom_apply f.toIntAlgHom x g).symm

attribute [-instance] instIsNoetherianRingOfIsArtinianRing in
private lemma exists_model (p : Nat.Primes) (F : Type) [Field F] [Finite F] [CharP F p.val] :
    ∃ (g : ℤ[X]) (s : F → ℤ[X]), g.Monic ∧ 0 < g.natDegree ∧
      ∀ (R : Type) [CommRing R] (x : R), (p.val : R) = 0 → aeval x g = 0 →
        ∃ φ : F →+* R, ∀ y, aeval x (s y) = φ y := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  let := (ZMod.castHom (dvd_refl p.val) F).toAlgebra
  obtain ⟨a, ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod p.val) F
  let pb := (IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (R := ZMod p.val) a)).map
      ((IntermediateField.equivOfEq ha).trans IntermediateField.topEquiv)
  have hmono := minpoly.monic pb.isIntegral_gen
  have hsurj : Function.Surjective (algebraMap ℤ (ZMod p.val)) := ZMod.intCast_surjective
  refine (lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr (fun _ => hsurj _)) hmono).elim fun g lifted => ?_
  have hg := lifted.1
  have hd := lifted.2.1
  have hm := lifted.2.2
  have hrep (y : F) : ∃ f : ℤ[X], aeval pb.gen (f.map (algebraMap ℤ (ZMod p.val))) = y := by
    refine (pb.exists_eq_aeval y).elim fun r repr => ?_
    refine (map_surjective _ hsurj r).elim fun f hf => ?_
    exact ⟨f, by rw [hf, repr.2]⟩
  choose s hs using hrep
  refine ⟨g,s,hm,hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen,fun R _ x hp hx => ?_⟩
  let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
  have he : aeval x (minpoly (ZMod p.val) pb.gen) = 0 := by rw [← hg, aeval_map_algebraMap, hx]
  refine ⟨(pb.lift _ he).toRingHom, fun y => ?_⟩
  have e := pb.lift_aeval _ he ((s y).map (algebraMap ℤ (ZMod p.val)))
  rw [hs, aeval_map_algebraMap] at e
  exact e.symm

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
variable (F : Type) [Field F] [Finite F]

private lemma small (z : L.O) (hz : modp p z = 0) : L.av z < 1 := by
  obtain ⟨z',rfl⟩ := modp_eq_zero.mp hz
  rw [Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop)).trans_lt L.av_p_lt

private lemma large (z z' : L.O) (hz : modp p z * modp p z' = 1) : L.av z = 1 := by
  have h := small L (z*z'-1) (by rw [map_sub, map_mul, map_one, hz, sub_self])
  change L.av ((z : B) * z' - 1) < 1 at h
  have he : L.av z * L.av z' = 1 := by
    simpa using L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)
      (h.trans_eq (map_one L.av).symm)
  refine le_antisymm (L.av_le_one z.prop) ?_
  exact he.ge.trans (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop))

omit [CharZero B] in
private lemma root {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (e : K →+* B) (g : ℤ[X]) (hd : 0 < g.natDegree) : ∃ x : B, aeval x g = 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K g (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨e y, by rw [← map_int_eval, hy, map_zero]⟩

/-- Residue labels in lab `L`, whose reductions eventually give a ring
homomorphism modulo p. -/
lemma labels [CharP F p.val] :
    ∃ l : F → B,
      ((∀ x, l x ∈ L.O) ∧
       (∀ x, L.av (l x ^ Nat.card F - l x) < 1) ∧
       (∀ x y, x ≠ y → L.av (l x - l y) = 1)) ∧
      ∀ᶠ i in LocalModel.U B,
        ∃ φ : F →+* Modp p (L.R i), ∀ x, modp p (L.red i (l x)) = φ x := by
  refine (exists_model p F).elim fun g model => model.elim fun s properties => ?_
  have hm := properties.1
  have hd := properties.2.1
  have rep := properties.2.2
  refine (root (Classical.choice L.hasQbar) g hd).elim fun x hx => ?_
  have hxO : x ∈ L.O := L.mem_O_of_isIntegral ⟨g,hm,hx⟩
  let l (y) := aeval x (s y)
  -- Evaluate the same representative polynomials in every subring containing x.
  let lift (A : Subring B) (h : x ∈ A) (y : F) := aeval (⟨x,h⟩ : A) (s y)
  have hl (A : Subring B) (h : x ∈ A) (y : F) : l y = (lift A h y : B) :=
    (map_int_eval A.subtype ⟨x,h⟩ _).symm
  have special (A : Subring B) (hxA : x ∈ A) (R : Type) [CommRing R] (f : A →+* R) :
      ∃ φ : F →+* Modp p R, ∀ y, modp p (f (lift A hxA y)) = φ y := by
    let a : A := ⟨x,hxA⟩
    have hg : aeval a g = 0 := Subtype.ext ((map_int_eval A.subtype a g).trans hx)
    have hp : (p.val : Modp p R) = 0 :=
      (map_natCast (modp (R := R) p) _).symm.trans (modp_eq_zero.mpr dvd_rfl)
    let t := (modp p).comp f
    refine (rep _ (t a) hp ((map_int_eval t a g).symm.trans (by rw [hg, map_zero]))).elim
      fun φ hφ => ?_
    exact ⟨φ, fun y => (map_int_eval t a _).trans (hφ y)⟩
  refine ⟨l,?_,?_⟩
  · -- In the ring of integers this gives the two absolute-value estimates.
    let r := lift L.O hxO
    refine (special L.O hxO _ (.id _)).elim fun φ hφ => ?_
    change ∀ y, modp p (r y) = φ y at hφ
    simp only [hl L.O hxO]
    refine ⟨fun y => (r y).prop, fun y => ?_, fun y z hyz => ?_⟩
    · let := Fintype.ofFinite F
      refine small L (r y ^ Nat.card F - r y) ?_
      rw [map_sub, map_pow, hφ, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
    · refine large L (r y - r z) (r (y-z)⁻¹) ?_
      rw [map_sub, hφ, hφ, hφ, ← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hyz), map_one]
  · -- Applying the same argument in each sufficiently late stage gives compatibility.
    filter_upwards [L.eventually_mem_S hxO] with i hi
    refine (special _ hi _ (L.π i)).elim fun φ hφ => ?_
    exact ⟨φ, fun y => by rw [hl _ hi, LocalModel.red_coe, hφ]⟩

end OAI.NumberTheory.Beal.Segre
