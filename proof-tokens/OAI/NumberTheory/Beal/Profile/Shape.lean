-- Revised for ShortFLT9, adapted from OpenAI.
import Mathlib
noncomputable section
namespace OAI.NumberTheory.Beal.Profile
/-- A positively graded additive group functor whose elements have
unrestricted coordinates over every ring. -/
structure Shape where
  X : Type → Type
  [group (R ) [CommRing R] : AddCommGroup <| X R]
  D : Type
  [finite : Finite D]
  w : D → ℕ
  pos : ∀ d, 0 < w d
  coord {R } [CommRing R] : X R ≃ (D → R)
  map {R A } [CommRing R] [CommRing A] : (R →+* A) → X R →+ X A
  scale {R } [CommRing R] : R → X R →+ X R
  coord_map {R A } [CommRing R] [CommRing A]
    (f : R →+* A) x d : coord (map f x) d = f (coord x d)
  coord_scale {R } [CommRing R] c (x : X R) d :
    coord (scale c x) d = c ^ w d * coord x d
attribute [instance] Shape.group Shape.finite
attribute [simp] Shape.coord_map Shape.coord_scale
namespace Shape
variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)
instance [Finite R] : Finite <| S.X R := Finite.of_equiv _ S.coord.symm
lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h

@[simp]
lemma coord_zero d : S.coord (0 : S.X R) d = 0 := by
  simpa [zero_pow (S.pos d).ne'] using S.coord_scale (0 : R) 0 d

@[simp]
lemma scale_one_apply x : S.scale (1 : R) x = x := by
  apply S.ext
  simp
lemma scale_mul_apply a b (x : S.X R) : S.scale (a * b) x = S.scale a (S.scale b x) :=
  by
  apply S.ext
  simp [mul_pow, mul_assoc]
lemma map_scale (f : R →+* A) a x :
    S.map f (S.scale a x) = S.scale (f a) (S.map f x) := by
  apply S.ext
  simp
abbrev id : Shape where
  X R := R
  group := by intros; infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := (Equiv.funUnique ..).symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by rw [pow_one]; rfl

/-- A homogeneous additive map of weighted degree `n/m`. -/
structure Unary m n (S T : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) x :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] c (x : S.X R) :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)

/-- A bilinear map of weighted degree one in each variable. -/
structure Bilin (S T U : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) x y :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] c x (y : T.X R) :
    f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] c x (y : T.X R) :
    f x (T.scale c y) = U.scale c (f x y)

abbrev mul : Bilin id id id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc ..
  scale_r c x y := mul_left_comm ..

/-- Criterion for exactness under pullback of a unary map:
each input coordinate occurs as some output coordinate with matching weights. -/
def Unary.Reflects {m n } {S T } (g : Unary m n S T)  :=
  ∀ i, ∃ j, m * S.w i = n * T.w j ∧
    ∀ {R } [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i
end Shape
end OAI.NumberTheory.Beal.Profile
