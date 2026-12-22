-- Revised for ShortFLT9, adapted from OpenAI.
import OAI.NumberTheory.Beal.LocalModel
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Filter Polynomial
abbrev Modp (p : Nat.Primes) (R : Type) [CommRing R] := R ⧸ Ideal.span {(p.val : R)}
abbrev modp p {R } [CommRing R] : R →+* Modp p R := Ideal.Quotient.mk _
lemma modp_eq_zero {p } {R } [CommRing R] {x } :
    modp p x = 0 ↔ (p.val : R) ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
lemma map_int_eval {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) x (g : ℤ[X]) :
    f (aeval x g) = aeval (f x) g := (aeval_algHom_apply f.toIntAlgHom ..).symm
lemma exists_model (p : Nat.Primes) (F : Type) [Field F] [Finite F] [CharP F p.val] :
    ∃ (g : ℤ[X]) (s : F → ℤ[X]), g.Monic ∧ 0 < g.natDegree ∧
      ∀ (R : Type) [CommRing R] x, (p.val : R) = 0 → aeval x g = 0 →
        ∃ φ : F →+* R, ∀ y, aeval x (s y) = φ y := by
  have : Fact p.val.Prime := .mk p.prop
  let := (ZMod.castHom (dvd_refl p.val) F).toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p.val) F
  have hsurj : Function.Surjective <| algebraMap ℤ <| ZMod p.val := ZMod.intCast_surjective
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr fun _ => hsurj _) <| minpoly.monic pb.isIntegral_gen
  have hrep y : ∃ f : ℤ[X], aeval pb.gen (f.map <| algebraMap ℤ <| ZMod p.val) = y
  obtain ⟨r,-,hr⟩ := pb.exists_eq_aeval y
  obtain ⟨f,rfl⟩ := map_surjective _ hsurj r
  simp_all
  choose s hs using hrep
  use g, s, hm, hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen
  intro R _ x hp hx
  let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
  have he : aeval x (minpoly (ZMod p.val) pb.gen) = 0
  rw [← hg, aeval_map_algebraMap, hx]
  use (pb.lift _ he).toRingHom
  intro y
  have e := pb.lift_aeval _ he <| (s y).map <| algebraMap ..
  rw [hs, aeval_map_algebraMap] at e
  simp_all

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
variable (F : Type) [Field F] [Finite F]
lemma small (z : L.O) (hz : modp p z = 0) : L.av z < 1 := by
  obtain ⟨z',rfl⟩ := modp_eq_zero.mp hz
  simp
  exact (mul_le_of_le_one_right (L.av.nonneg _) <| L.av_le_one z'.prop).trans_lt L.av_p_lt

lemma large (z z' : L.O) (hz : modp p z * modp p z' = 1) : L.av z = 1 := by
  apply le_antisymm <| L.av_le_one z.prop
  exact (by
    simpa using L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)
      <| (small L (z*z'-1) <| by simp_all).trans_eq (map_one L.av).symm : ).ge.trans <|
        mul_le_of_le_one_right (L.av.nonneg _) <| L.av_le_one z'.prop

omit [CharZero B] in
lemma root {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (e : K →+* B) (g : ℤ[X]) (hd : 0 < g.natDegree) : ∃ x : B, aeval x g = 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K g (natDegree_pos_iff_degree_pos.mp hd).ne'
  use e y
  rw [← map_int_eval, hy, map_zero]

/-- Residue labels in lab `L`, whose reductions eventually give a ring
homomorphism modulo p. -/
lemma labels [CharP F p.val] :
    ∃ l : F → B,
      ((∀ x, l x ∈ L.O) ∧
       (∀ x, L.av (l x ^ Nat.card F - l x) < 1) ∧
       ∀ x y, x ≠ y → L.av (l x - l y) = 1) ∧
      ∀ᶠ i in LocalModel.U B,
        ∃ φ : F →+* Modp .., ∀ x, modp p (L.red i <| l x) = φ x := by
  obtain ⟨g,s,hm,hd,rep⟩ := exists_model p F
  obtain ⟨x,hx⟩ := root (Classical.choice L.hasQbar) g hd
  have hxO  := L.mem_O_of_isIntegral ⟨g,hm,hx⟩
  let l y := aeval x <| s y
  have special (A : Subring B) (hxA : x ∈ A) R [CommRing R] (f : A →+* R) :
      ∃ (r : F → A) (φ : F →+* Modp ..),
        (∀ y, l y = r y) ∧ ∀ y, modp p (f <| r y) = φ y
  let a : A := .mk x hxA
  let t := (modp p).comp f
  obtain ⟨φ,hφ⟩ := rep _ _ ((map_natCast ..).symm.trans <| modp_eq_zero.mpr dvd_rfl) <|
    (map_int_eval t ..).symm.trans <| by rw [(Subtype.ext <| (map_int_eval A.subtype ..).trans hx :
      aeval a g = 0), map_zero]
  use fun y => aeval a <| s y, φ, fun y => (map_int_eval A.subtype a _).symm, fun y => (map_int_eval
    ..).trans <| hφ y
  use l
  constructor
  obtain ⟨r,φ,hr,hφ⟩ := special L.O hxO _ <| .id _
  change ∀ y, modp p (r y) = φ y at hφ
  simp only [hr]
  refine ⟨by simp, fun y => ?_, fun y z hyz => ?_⟩
  let := Fintype.ofFinite F
  apply small L <| r y ^ Nat.card F - r y
  rw [map_sub, map_pow, hφ, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  apply large L (r y - r z) <| r (y-z)⁻¹
  rw [map_sub, hφ, hφ, hφ, ← map_sub, ← map_mul, mul_inv_cancel₀ <| sub_ne_zero.mpr hyz, map_one]
  filter_upwards [L.eventually_mem_S hxO] with i hi
  obtain ⟨r,φ,hr,hφ⟩ := special _ hi _ (L.π i)
  exact ⟨φ, by simpa only [hr, LocalModel.red_coe] using hφ⟩
end OAI.NumberTheory.Beal.Segre
