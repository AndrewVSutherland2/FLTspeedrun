-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

namespace OAI.NumberTheory.ABC.Witt
/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W
variable {p s : ℕ} {R S : Type*}
@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := congrArg mk <| funext h

/-- Equivalence with the slots. -/
def slotEquiv : W p s R ≃ (Fin s → R) := ⟨slot, mk, by grind, fun _ => rfl⟩

/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk x.coeff, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]
/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing <| W p s R //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance : CommRing <| W p s R := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R := mathRingEquiv.symm.toRingHom.comp <| WittVector.truncate
  s
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) : (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective <| ofFull (p := p) (R := R) (s := s) :=
  mathRingEquiv.symm.surjective.comp <| WittVector.truncate_surjective _ _ _

/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F } [FunLike F ..] [RingHomClass F R S] (f : F) : W p s R →+* W p s S :=
  by
  apply ofDesc (fun x => mk fun j => f <| x.slot j) <| ofFull.comp <| WittVector.map f
  tauto

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  by
  apply ofDesc (fun x => x.slot 0) WittVector.constantCoeff
  simp

/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp <| WittVector.teichmuller p with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t } (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot <| Fin.castLE h j) ofFull fun _ => rfl
@[simp] theorem slot_zero j : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F } [FunLike F ..] [RingHomClass F R S]
    (f : F) (x : W p ..) (j : Fin s) : (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := rfl
@[simp] theorem slot_trunc {t } h (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
@[simp] theorem map_teich {F } [FunLike F ..] [RingHomClass F R S] (f : F) x :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  ext; simp_all [apply_ite]

open WittVector MvPolynomial
/-- Compare the ghost components of two polynomial maps over an arbitrary
ring. Multiplying each slot by the indicated power scales all terms in
ghost component n by the same factor, r^(p^n). -/
theorem scale_full r (x : WittVector p R) :
    teichmuller p r * x = ⟨fun i => r ^ p^i * x.coeff i⟩ := by
  have e := IsPoly₂.comp  (hf := (by
    use fun j => if j = 0 then X 0 else 0
    intro A _ y
    funext j
    change (if j = 0 then y.coeff 0 else 0) = _
    split <;> simp_all : IsPoly p fun _ _ y => teichmuller p _)) (hg := idIsPolyI' p).ext (by
    use fun i => X (0,0) ^ p^i * X (1,i)
    simp [peval, Function.uncurry] : IsPoly₂ p fun _ _ y z => ⟨fun i => y.coeff 0 ^ p^i * z.coeff
      i⟩) (by
    intro A _ y z n
    rw [map_mul, ghostComponent_teichmuller, ghostComponent_apply, ghostComponent_apply,
      aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le <| by grind]
    exact mul_left_comm ..) R (teichmuller p r) x
  assumption

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem slot_teich_mul r (x : W p s R) j :
    (teich r * x).slot j = r^ p^j.val * x.slot j := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  change (ofFull (teichmuller p r) * _).slot _ = _
  rw [← map_mul, scale_full]
  rfl
end W
end OAI.NumberTheory.ABC.Witt
