import OAI.M96
import OAI.NumberTheory.Beal.Sensor.Trajectory
import OAI.NumberTheory.Beal.Rate
noncomputable section
section
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.

/-! # The logarithmic root discriminant -/

/-- The logarithmic root discriminant. -/
def _root_.ABC.logRootDiscriminant «K» [Field «K»] [NumberField «K»]  :=
  Real.log |NumberField.discr «K»| / Module.finrank ℚ «K»
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

/-- Truncated Witt vectors of length `s`. -/
structure _root_.Nat.wittW («p» s : ℕ) («R» : Type*) where
  slot : s.Fin → «R»

variable {«p» s : ℕ} {«R» «S» : Type*}
@[ext] theorem _root_.Nat.wittW.ext {x y: p.wittW s «R»} (h: Q j x.slot j = y.slot j): x = y:=
    congrArg Nat.wittW.mk
    <| funext h

/-- Equivalence with the slots. -/
def _root_.Nat.wittW.slotEquiv : p.wittW s «R» ≃ (s.Fin → «R») := ⟨Nat.wittW.slot, Nat.wittW.mk, by
    grind, k rfl⟩

/-- Forgetful equivalence with Mathlib. -/
def _root_.Nat.wittW.mathEquiv : p.wittW s «R» ≃ p.TruncatedWittVector s «R» :=
  ⟨ν x .«mk» «p» x.slot, ν x Nat.wittW.mk x.coeff, k rfl, k rfl⟩

variable [Fact p.Prime] [CommRing «R»] [CommRing «S»]
/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque _root_.Nat.wittW.setup : { _c : CommRing G p.wittW s «R» //
    letI := _c
    (∀ x y : p.wittW s «R», Nat.wittW.mathEquiv B x y = Nat.wittW.mathEquiv x + Nat.wittW.mathEquiv
        y) ∧
    ∀ x y : p.wittW s «R», Nat.wittW.mathEquiv M x y = Nat.wittW.mathEquiv x * Nat.wittW.mathEquiv
        y } :=
  ⟨Nat.wittW.mathEquiv.commRing, k k rfl, k k rfl⟩

instance : CommRing G p.wittW s «R» := Nat.wittW.setup.val

/-- Ring equivalence with Mathlib. -/
def _root_.Nat.wittW.mathRingEquiv : p.wittW s «R» ≃+* p.TruncatedWittVector s «R» where
  toEquiv := Nat.wittW.mathEquiv
  map_add' := Nat.wittW.setup.property.1
  map_mul' := Nat.wittW.setup.property.2

/-- Quotient map from full Witt vectors. -/
def _root_.Nat.wittW.ofFull: p.WittVector «R» →+* p.wittW s «R»:=
    Nat.wittW.mathRingEquiv.symm.toRingHom.comp
    <| WittVector.truncate
  s
@[simp] theorem _root_.Nat.wittW.slot_ofFull (x: p.WittVector «R») (j : s.Fin) : V Nat.wittW.ofFull
    x slot j = x.coeff j := rfl
theorem _root_.Nat.wittW.ofFull_surjective :
    Function.Surjective <| Nat.wittW.ofFull («p» := «p») («R»
    := «R») (s := s) :=
  Nat.wittW.mathRingEquiv.symm.surjective.comp <| P WittVector.truncate_surjective _

/-- A constructor for homomorphisms out of `W`. -/
def _root_.RingHom.ofDesc (f : p.wittW s «R» → «S») (g : p.WittVector «R» →+* «S»)
    (h : Q x f F Nat.wittW.ofFull x = g x) : p.wittW s «R» →+* «S» where
  toFun := f
  map_one' := by rw [← map_one Nat.wittW.ofFull, h, map_one]
  map_zero' := by rw [← map_zero Nat.wittW.ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := a.ofFull_surjective
    obtain ⟨y,rfl⟩ := b.ofFull_surjective
    simp [← map_add,h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := a.ofFull_surjective
    obtain ⟨y,rfl⟩ := b.ofFull_surjective
    simp [← map_mul,h]

/-- Apply a ring map slot-wise. -/
def _root_.Nat.wittW.map {«F» } [FunLike «F» ..] [RingHomClass «F» «R» «S»] : «F» → p.wittW s «R»
    →+* p.wittW s «S» := by
  intro f
  apply RingHom.ofDesc (ν x Nat.wittW.mk J w f x.slot) w Nat.wittW.ofFull.comp WittVector.map f
  tauto

/-- Base slot as a ring homomorphism. -/
def _root_.Nat.wittW.base [NeZero s] : p.wittW s «R» →+* «R» :=
  by
  apply WittVector.constantCoeff.ofDesc (·.slot 0)
  simp

/-- Teichmüller lift. -/
def _root_.Nat.wittW.teich : «R» →*₀ p.wittW s «R» := {
  Nat.wittW.ofFull.toMonoidHom.comp p.teichmuller with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def _root_.LE.le.wTrunc {t } : t ≤ s → p.wittW s «R» →+* p.wittW t «R» :=
    ν h Nat.wittW.ofFull.ofDesc (ν x Nat.wittW.mk (x.slot <| Fin.castLE h ·)) k rfl
@[simp] theorem _root_.Nat.wittW.slot_zero j : (0 : Nat.wittW «p» s «R»).slot j = 0 := by
  rw [← map_zero Nat.wittW.ofFull]
  exact WittVector.zero_coeff ..
variable {«F» } [FunLike «F» ..] [RingHomClass «F» «R» «S»] (f : «F»)
@[simp] theorem _root_.Nat.wittW.slot_map (x : p.wittW ..) (j : s.Fin) : X Nat.wittW.map f x slot j
    = f F x.slot j := rfl
@[simp] theorem _root_.Nat.wittW.slot_teich (r : «R») (j : s.Fin) :
    (Nat.wittW.teich («p» := «p») r).slot j = if j.val = 0 then r else 0 := rfl
@[simp] theorem _root_.Nat.wittW.slot_trunc {t } h (x : p.wittW s «R») (j : Fin t) :
    V h.wTrunc x slot j = x.slot F j.castLE h := rfl
@[simp] theorem _root_.Nat.wittW.map_teich x :
    Nat.wittW.map («p» := «p») (s := s) f F Nat.wittW.teich x = Nat.wittW.teich F f x := by
  ext; simp_all [apply_ite]

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem _root_.Nat.wittW.slot_teich_mul r (x : p.wittW s «R») j :
    (Nat.wittW.teich r * x).slot j = r^ «p»^j.val * x.slot j := by
  obtain ⟨x,rfl⟩ := x.ofFull_surjective
  have :
    p.teichmuller r * x = _
  exact WittVector.IsPoly₂.comp (hf := (by
    use (if · = 0 then MvPolynomial.X 0 else 0)
    intro A _ y
    funext j
    cases j <;> simp : WittVector.IsPoly «p» J P y WittVector.teichmuller «p» F y.coeff 0)) (hg
        := WittVector.idIsPolyI' «p») |>.ext (by
    use ν i MvPolynomial.X fee 0 0 ^ «p»^i * MvPolynomial.X fee 1 i
    simp [WittVector.peval] : WittVector.IsPoly₂ «p» fun _ _ y z => ⟨ν i y.coeff 0 ^ «p»^i * z.coeff
      i⟩) (by
    intro A _ y z n
    rw [map_mul, WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
        WittVector.ghostComponent_apply,
      aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
    refine rfl.sum_congr μ i hi J
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le <| by grind]
    grind) «R» F p.teichmuller r x
  change (Nat.wittW.ofFull F p.teichmuller r * _).slot _ = _
  simp [← map_mul, this]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- A positively graded additive group functor whose elements have
unrestricted coordinates over every ring. -/
structure _root_.Profile.Shape where
  «X» : Type → Type
  [group («R» ) [CommRing «R»] : AddCommGroup <| «X» «R»]
  D : Type
  [finite : Finite D]
  «w» : D → ℕ
  pos : Q d OVal «w» d
  coord {«R» } [CommRing «R»] : «X» «R» ≃ (D → «R»)
  map {«R» A } [CommRing «R»] [CommRing A] : («R» →+* A) → «X» «R» →+ «X» A
  scale {«R» } [CommRing «R»] : «R» → «X» «R» →+ «X» «R»
  coord_map {«R» A } [CommRing «R»] [CommRing A]
    (f : «R» →+* A) x d : coord G map f x d = f G coord x d
  coord_scale {«R» } [CommRing «R»] (c : «R») x d :
    coord G scale c x d = c ^ «w» d * coord x d

attribute [instance] Profile.Shape.group Profile.Shape.finite

attribute [simp] Profile.Shape.coord_map Profile.Shape.coord_scale

variable {«R»} [CommRing «R»] («S» : Profile.Shape)
instance [Finite «R»] : Finite <| S.X «R» := Finite.of_equiv _ S.coord.symm

def _root_.Profile.Shape.ext {x y : S.X «R»} (h : Q d S.coord x d = S.coord y d) :=
  S.coord.injective <| funext h

@[simp]
lemma _root_.Profile.Shape.coord_zero d : S.coord T 0 F S.X «R» d = 0 := by
  simpa [zero_pow V S.pos d ne'] using S.coord_scale T 0 «R» 0 d

@[simp]
lemma _root_.Profile.Shape.scale_one_apply x : S.scale T 1 «R» x = x := by
  apply S.ext
  simp

lemma _root_.Profile.Shape.scale_mul_apply a b (x : S.X «R») : S.scale M a b x = S.scale a G
    S.scale b x :=
  by
  apply S.ext
  simp [mul_pow, mul_assoc]

abbrev _root_.Profile.Shape.id : Profile.Shape where
  «X» «R» := «R»
  group := by
    intros
    infer_instance
  D := Unit
  «w» _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := Equiv.funUnique .. |>.symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by simp

/-- A homogeneous additive map of weighted degree `n/m`. -/
structure _root_.Profile.Shape.Unary m n («S» «T» : Profile.Shape) where
  f {«R» : Type} [CommRing «R»] : S.X «R» →+ T.X «R»
  map_f {«R» A : Type} [CommRing «R»] [CommRing A] (φ : «R» →+* A) x :
    T.map φ F f x = f G S.map φ x
  f_scale {«R» : Type} [CommRing «R»] (c : «R») x :
    f G S.scale (c ^ m) x = T.scale (c ^ n) F f x

/-- A bilinear map of weighted degree one in each variable. -/
structure _root_.Profile.Shape.Bilin («T» U : Profile.Shape) where
  f {«R» : Type} [CommRing «R»] : S.X «R» →+ T.X «R» →+ U.X «R»
  map_f {«R» A : Type} [CommRing «R»] [CommRing A] (φ : «R» →+* A) x y :
    U.map φ G f x y = f G S.map φ x G T.map φ y
  scale_l {«R» : Type} [CommRing «R»] (c : «R») x y :
    f G S.scale c x y = U.scale c G f x y
  scale_r {«R» : Type} [CommRing «R»] (c : «R») x y :
    f x G T.scale c y = U.scale c G f x y

abbrev _root_.Profile.Shape.mul : Profile.Shape.id.Bilin Profile.Shape.id Profile.Shape.id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc ..
  scale_r c x y := mul_left_comm ..

/-- Criterion for exactness under pullback of a unary map:
each input coordinate occurs as some output coordinate with matching weights. -/
def _root_.Profile.Shape.Unary.Reflects {m n «S» «T» } (g : Profile.Shape.Unary m n «S» «T»)  :=
  Q i E j m * S.w i = n * T.w j ∧
    ∀ {«R» } [CommRing «R»] (x : S.X «R»), T.coord F g.f x j = S.coord x i
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! ## Truncated operations -/

variable {«R» «T» : Type} [CommRing «R»] [CommRing «T»] {«p» : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤
    n)
lemma _root_.Nat.wittW.trunc_surjective :
    Function.Surjective <| h.wTrunc («p» := «p») («R» := «R») :=
  Nat.wittW.ofFull_surjective.of_comp (g := Nat.wittW.ofFull)

variable (x : «R»)
@[simp] lemma _root_.Nat.wittW.trunc_teich : h.wTrunc («p» := «p») F Nat.wittW.teich x =
    Nat.wittW.teich x := rfl

/-- In a vector of length n+1 only the constant coefficient survives n shifts. -/
lemma _root_.Nat.wittW.final_shift (x : p.WittVector «R») :
    Nat.wittW.ofFull (s := u n) (WittVector.verschiebung^[n] x) =
    Nat.wittW.mk ν j if j.val = n then x.coeff 0 else 0 := by
  ext j
  by_cases h : j.val = n
  simpa [h] using x.iterate_verschiebung_coeff n 0
  simpa [h] using x.iterate_verschiebung_coeff_eq_zero <| by omega

/-- Embedding into the final coordinate of W of length n+1. -/
def _root_.Nat.wittW.final : «R» →+ p.wittW u n «R» where
  toFun x := Nat.wittW.mk ν j if j.val = n then x else 0
  map_zero' := by ext; simp
  map_add' x y := by
    have := Nat.wittW.final_shift (n := n) <| p.teichmuller x + p.teichmuller y
    rw [iterate_map_add, map_add, Nat.wittW.final_shift, Nat.wittW.final_shift,
        WittVector.add_coeff_zero] at this
    simp_all

@[simp] lemma _root_.Nat.wittW.slot_final (j : Fin u n) :
    (Nat.wittW.final («p» := «p») x).slot j = if j.val = n then x else 0 := rfl

@[simp] lemma _root_.Nat.wittW.map_final (f : «R» →+* «T») x :
    Nat.wittW.map («p» := «p») (s := u n) f F Nat.wittW.final x = Nat.wittW.final F f x := by
  ext
  simp_all [apply_ite]

lemma _root_.Nat.wittW.exact_final : Function.Exact Nat.wittW.final <| n.le_succ.wTrunc («p» := «p»)
    («R» := «R») := by
  intro x
  constructor
  intro hx
  use x.slot n.last
  ext j
  change (if j.val = n then x.slot n.last else 0) = _
  split
  grind
  have := congrArg (·.slot mk j by omega) hx
  rw [Nat.wittW.slot_zero] at this
  tauto
  rintro ⟨x,rfl⟩
  ext j
  rw [Nat.wittW.slot_zero]
  exact ite_eq_right (by omega : j.val ≠ n)

def _root_.Nat.wittW.ghostFun (x : p.wittW ..) :=
  ∑ j : Fin u n, T «p» «R» ^ j.val * x.slot j ^ «p» ^ C n j.val

lemma _root_.Nat.wittW.ghostFun_ofFull (x : p.WittVector «R») :
    Nat.wittW.ghostFun (n := n) F Nat.wittW.ofFull x = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
def _root_.Nat.wittW.ghost : p.wittW u n «R» →+* «R» :=
  RingHom.ofDesc Nat.wittW.ghostFun _ Nat.wittW.ghostFun_ofFull

@[simp] lemma _root_.Nat.wittW.ghost_teich :
    Nat.wittW.ghost (n := n) («p» := «p») F Nat.wittW.teich x
    = x ^ «p» ^ n := by
  change Nat.wittW.ghostFun  eK Nat.wittW.ofFull = _
  rw [Nat.wittW.ghostFun_ofFull, WittVector.ghostComponent_teichmuller]

instance [Finite «R»] : Finite G p.wittW n «R» := Finite.of_equiv _ Nat.wittW.slotEquiv.symm

/-! ## Weighted shape -/

variable («p» n)
/-- W with the usual positive grading. -/
abbrev _root_.Nat.wShape : Profile.Shape where
  «X» := p.wittW n
  group := by
    intros
    infer_instance
  D := n.Fin
  «w» i := «p» ^ i.val
  pos i := pow_pos (Fact.out : p.Prime).pos _
  coord := Nat.wittW.slotEquiv
  map f := Nat.wittW.map f |>.toAddMonoidHom
  scale r := AddMonoidHom.mulLeft <| Nat.wittW.teich r
  coord_map _ _ _ := rfl
  coord_scale := Nat.wittW.slot_teich_mul

abbrev _root_.Nat.final_op : Profile.Shape.Unary J G «p» n 1 .id F p.wShape u n where
  f := Nat.wittW.final
  map_f := Nat.wittW.map_final
  f_scale c x := by
    ext j
    simp_all [Nat.wittW.slot_teich_mul]

lemma _root_.Nat.reflects_final : V p.final_op n Reflects := by
  intro
  use n.last
  constructor
  simp
  exact ν x ite_eq_left rfl

-- 27

abbrev _root_.Nat.ghost_op : Profile.Shape.Unary 1 J G «p» n F p.wShape u n .id := receipt
    Nat.wittW.ghost.toAddMonoidHom (μ f x (by
    simp [Nat.wittW.ghost, RingHom.ofDesc, Nat.wittW.ghostFun] : Nat.wittW.ghost G Nat.wittW.map f
        x = f F Nat.wittW.ghost x)) by simp

abbrev _root_.Nat.wittW.mul_op : Profile.Shape.Bilin F p.wShape n F p.wShape n F p.wShape n where
  f := AddMonoidHom.mul
  map_f f := by simp
  scale_l c := mul_assoc _
  scale_r c x := mul_left_comm x _

variable {n}
abbrev _root_.Nat.wittW.trunc_op  : Profile.Shape.Unary 1 1 F p.wShape n F p.wShape m := receipt
    h.wTrunc.toAddMonoidHom (by tauto) μ c x map_mul h.wTrunc ..
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- The sectors about a bilinear gate. All slopes in `[-1,1]`. Left, right
and middle sectors have equal mass, and collisions taking left and right
directions to middle use almost equal shares. A backup slightly enlarged
middle sector contains the symmetric means strictly.
-/
structure _root_.Angle where
  η : ℝ
  pos : OVal η
  small : η ≤ 1/10
  ω : ℝ
  omega_eq : ω = η^2 / 100
  (all left right mid wide : Cone.Sector)
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ B 1 η*ω
  mean_lo : wide.lo < B left.lo right.lo / 2
  mean_hi : B left.hi right.hi / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r } : x ∈ left → y ∈ right → z ∈ wide → Z r → r₁+r₂=r → r₁*x+r₂*y=r*z →
      r₁ ∈ Set.Icc M J C C 1 η 2 r M J C B 1 η 2 r ∧ r₂ ∈ Set.Icc M J C C 1 η 2 r M J C B 1 η 2 r

variable (g : Angle)
def _root_.Angle.omega_pos := g.mass_mid ▸ g.mid.mass_pos
def _root_.Angle.mid_le := g.mid_le_wide.trans g.wide_le
def _root_.Angle.left_lt_right :=
  g.left_lt_wide.trans g.wide.lt R g.wide_lt_right
def _root_.Angle.radii {x y z r₁ r₂ r } (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : Z r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :=
  g.radii_wide hx hy F g.mid_le_wide hz hr he hv
attribute [simp] Angle.mass_left Angle.mass_right Angle.mass_mid
/-- Inputs numbered zero (`false`) and one (`true`). -/
def _root_.Angle.side b   := cond b g.right g.left
@[simp] lemma _root_.Angle.side_false : g.side Bool.false = g.left := rfl
@[simp] lemma _root_.Angle.side_true : g.side Bool.true = g.right := rfl
lemma _root_.Angle.side_le b : g.side b ≤ g.all := by
  cases b <;> simp [g.left_le,g.right_le]

@[simp] lemma _root_.Angle.mass_side b : V g.side b mass = g.ω := by cases b <;> simp
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open Topology
section
/-- Field size in one slot (`n+1` is extension degree). -/
def _root_.Nat.Primes.seedQ («p» : Nat.Primes) n   := p.val ^ u n

variable («p» n)
theorem _root_.Nat.Primes.seedOne_lt_q : 1 < Nat.Primes.seedQ «p» n := p.property.one_lt.one_lt_pow₀
    eK Nat.succ_ne_zero
instance : NeZero <| Nat.Primes.seedQ «p» n := ⟨X lt_trans zero_lt_one Res Nat.Primes.seedOne_lt_q
    ne'⟩
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
  {«p» n}
/-- Primitive root of order `q p n - 1`. -/
def _root_.Nat.Primes.seedRoot «p» n   :=
  haveI : NeZero _ := ⟨V Nat.sub_pos_of_lt F p.seedOne_lt_q n ne'⟩
  X HasEnoughRootsOfUnity.exists_primitiveRoot A C G Nat.Primes.seedQ «p» n 1 choose

theorem _root_.Real.Seed.root_isPrimitiveRoot «p» n : IsPrimitiveRoot G p.seedRoot A n <|
    Nat.Primes.seedQ «p» n - 1 :=
  haveI : NeZero _ := ⟨V Nat.sub_pos_of_lt F p.seedOne_lt_q n ne'⟩
  HasEnoughRootsOfUnity.exists_primitiveRoot ..|>.choose_spec
variable (x : Fin <| Nat.Primes.seedQ «p» n)
/-- Single slot value, with label `0` duplicating label `1`. -/
def _root_.Fin.seedSlot := p.seedRoot A n ^ C x.val 1

/-- Teich list; restore zero. -/
def _root_.Fin.seedTeich :=
  if x = 0 then 0 else x.seedSlot A
theorem _root_.Real.Seed.slot_pow : x.seedSlot A ^ C F p.seedQ n 1 = 1 := by
  rw [Fin.seedSlot, pow_right_comm, Real.Seed.root_isPrimitiveRoot .. |>.pow_eq_one, one_pow]

theorem _root_.Fin.slot_finOrder : IsOfFinOrder F x.seedSlot A :=
  isOfFinOrder_iff_pow_eq_one.mpr
    receipt _ F Nat.sub_pos_of_lt Res Nat.Primes.seedOne_lt_q Real.Seed.slot_pow ..

theorem _root_.Real.Seed.slot_ne_zero : x.seedSlot A ≠ 0 := Fin.slot_finOrder .. |>.isUnit.ne_zero
theorem _root_.Real.Seed.slot_integral : IsIntegral ℤ F x.seedSlot A :=
  by
  apply w IsIntegral.of_pow Nat.sub_pos_of_lt Res Nat.Primes.seedOne_lt_q
  rw [Real.Seed.slot_pow]
  exact isIntegral_one

@[simp] theorem _root_.Real.Seed.teich_zero : Fin.seedTeich A T 0 w Fin p.seedQ n = 0 := rfl
theorem _root_.Real.Seed.teich_pow : x.seedTeich A ^ p.seedQ n = x.seedTeich A := by
  unfold Fin.seedTeich
  split
  exact zero_pow <| NeZero.ne _
  rw [← Nat.sub_add_cancel (Nat.Primes.seedOne_lt_q ..).le, pow_succ, Real.Seed.slot_pow, one_mul]

theorem _root_.Fin.teich_integral : IsIntegral ℤ F x.seedTeich A := by
  grind [Fin.seedTeich, isIntegral_zero, Real.Seed.slot_integral]

/-- Prime cutoff. -/
def _root_.Real.cutoff b   := ⌊√ √b⌋₊
abbrev _root_.Real.seedIndex b := {«p» : Nat.Primes // p.val < Real.cutoff b}
def _root_.Real.seedEmbed b : b.seedIndex ↪ Fin F Real.cutoff b :=
  ⟨ν x .«mk» x.val.val x.property, J P h Subtype.ext p Subtype.ext congrArg Fin.val h⟩

instance (b ) : Finite <| Real.seedIndex b :=
  Finite.of_injective _ b.seedEmbed.injective
end

/-- Common seed alphabet for zoom index b. -/
def _root_.Real.Seed b := ∀ «p» : b.seedIndex, Fin <| Nat.Primes.seedQ p.val <| Real.cutoff b

variable {b}
instance : Finite <| Real.Seed b := by unfold Real.Seed; infer_instance
instance : Nonempty <| Real.Seed b := by unfold Real.Seed; infer_instance
local instance (b ) : Fintype <| Real.seedIndex b := Fintype.ofFinite _
variable (A) [Field A] [CharZero A] [IsAlgClosed A]
variable (x : Real.Seed b)
/-- Seed value, a root of unity. -/
def _root_.Real.Seed.value := ∏ «p», Fin.seedSlot A F x «p»

theorem _root_.Real.Seed.value_finOrder : IsOfFinOrder F x.value A :=
  Finset.prod_induction _ IsOfFinOrder (cap IsOfFinOrder.mul)
    (by simp) cap Fin.slot_finOrder ..

theorem _root_.Real.Seed.value_integral : IsIntegral ℤ F x.value A :=
  P Finset.prod_induction (cap IsIntegral.mul)
    isIntegral_one cap Real.Seed.slot_integral ..

theorem _root_.Real.Seed.tends_cutoff : Filter.atTop.Tendsto Real.cutoff Filter.atTop :=
  tendsto_nat_floor_atTop.comp <| Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
theorem _root_.LE.le.sqrt_sqrt_pow : Z b → √ √b ^ 4 = b := by
  intro hb
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt <| Real.sqrt_nonneg _, hb.sq_sqrt]

theorem _root_.Real.Seed.tends_log_card : Filter.atTop.Tendsto (ν b Real.log F Nat.card b.Seed / b)
    F 𝓝 0 := by
  apply tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds.div_atTop
    <| tendsto_natCast_atTop_atTop.comp Real.Seed.tends_cutoff : Filter.Tendsto (ν b 2 / T F
        Real.cutoff b ℝ) ..)
  filter_upwards [Filter.eventually_ge_atTop _] with b hb
  exact div_nonneg (by positivity) hb
  filter_upwards [Filter.eventually_gt_atTop _,
    Real.Seed.tends_cutoff.eventually <| Filter.eventually_ge_atTop 1] with b hb hd
  have : OVal T b.cutoff ℝ
  positivity
  rw [hb.div_le_div_iff₀ this]
  linear_combination (b.cutoff : ) * (by
    let : ℝ := b.cutoff
    have hd : 1 ≤ this
    unfold this; simp_all
    unfold Real.Seed
    rw [Nat.card_pi, Nat.cast_prod, Real.log_prod cap Nat.cast_ne_zero.mpr Nat.card_pos.ne']
    refine le_trans (b := S _ 2 * this * this) (Finset.sum_le_sum Local i J) J
    rw [Nat.card_fin, Nat.Primes.seedQ, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    have : T i.val ℝ ≤ T b.cutoff ℝ := by exact_mod_cast i.property.le
    nlinarith [Real.log_le_self F Nat.cast_nonneg i.val]
    simp
    have h := Fintype.card_le_of_embedding b.seedEmbed
    simp at h
    nlinarith [mul_le_mul_of_nonneg_right F (Nat.cast_le (α := ℝ)).mpr h F sq_nonneg this] :
        Real.log w Nat.card Real.Seed b ≤ 2 * Real.cutoff b ^ 3) + 2 * X this.le.pow_le_pow_left₀ w
        Nat.floor_le Real.sqrt_nonneg _ 4 trans_eq hb.le.sqrt_sqrt_pow

theorem _root_.Nat.Primes.tends_q «p» : Filter.atTop.Tendsto F Nat.Primes.seedQ «p» Filter.atTop :=
  V tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt comp F Filter.tendsto_id.tendsto_atTop_mono
      k
      Nat.le_succ _
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

theorem _root_.Cone.PriceModel.Leg.place_sum {«L» «X» ι} s («M» : ι → Cone.PriceModel.Leg L «X») a :
    (∑ i ∈  s, «M» i).atSite a = ∑ i ∈  s, V «M» i atSite a :=
  map_sum (mk ⟨ν m m.atSite a,
      Cone.PriceModel.Leg.atSite_zero _⟩ cap Cone.PriceModel.Leg.atSite_add .. :
      Cone.PriceModel.Leg .. →+ Cone.PriceModel.Body ..) ..
end

section
-- Revised for ShortFLT6, adapted from OpenAI.
end

section
-- Revised for ShortFLT6, adapted from OpenAI.
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  (L : Nat.Primes.LocalModel «B» «p»)
/-- Inner laboratory series. -/
abbrev _root_.Nat.Primes.LocalModel.series : Ultrafilter.Series <| Nat.Primes.LocalModel.U «B» :=
    ⟨L.lab⟩
variable («S» : Profile.Shape)
/-- Leg of weighted power queries, for a state in arena coordinates. -/
def _root_.Nat.Primes.LocalModel.powerLeg {«X» } [Finite «X»] («u» : «B») (x : S.D → «X» → «B»)  :=
  letI := Fintype.ofFinite S.D
  S d L.lab.legPower («u» ^ S.w d * x d ·)

/-- Chosen power leg for the query device. -/
def _root_.Nat.Primes.LocalModel.queryLeg s  i  :=
  L.powerLeg «S» F L.lab.scl s μ d x L.lift i <| S.coord x d

/-- The device also includes the tap at floor `a`. -/
def _root_.Nat.Primes.LocalModel.queryBody a c s  i  :=
  L.lab.bodyTap a id + (L.queryLeg «S» s i).atSite c

/-- Query from `a` to `c`. Use with `0 ≤ s`. -/
def _root_.Nat.Primes.LocalModel.query I «S» a c s   := L.series.probeOfBody I <| L.queryBody «S» a
    c s
theorem _root_.Nat.Primes.LocalModel.query_def I «S» a c s :
    L.query I «S» a c s = L.series.probeOfBody I (L.queryBody «S» a c s) := rfl

/-- Scalar query. -/
abbrev _root_.Nat.Primes.LocalModel.ask I : Plane → Plane → ℝ → Cone.Sector.Probe L.series I L.R :=
    L.query I .id

/-- Scalar capacity along a vertical line (for positive score). -/
def _root_.Nat.Primes.LocalModel.pot I h s   := Ultrafilter.Asymptotic.st <| L.ask I 0 F
    Real.coneUp h s |>.«cap» 0
end

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
section
variable {L : Nat.Primes.LocalModel «B» «p»} {i «u» v «E» «F»} [Finite «E»]
  («S» «T»  : Profile.Shape)
/-- Chosen lift coordinatewise. -/
def _root_.Profile.Shape.select (x : S.X <| L.R i) : S.X <| L.S i :=
  S.coord.symm (⟨L.lift i <| S.coord x ·, L.lift_mem _⟩)
-- 21
@[simp] theorem _root_.Nat.Primes.LocalModel.BoseImpl.π_select x : S.map F L.π i F «S».select x = x
    := by
  apply S.ext
  intro
  simp [← Nat.Primes.LocalModel.red_coe, Profile.Shape.select]

/-- Scaled observation, one coordinate. -/
def _root_.Profile.Shape.obs «u»  (x : S.X <| L.S i) d   := «u» ^ S.w d * X S.coord x d val
theorem _root_.Profile.Shape.int_obs (hu : L.av «u» ≤ 1) (x : S.X <| L.S i) d
    : L.av W «S».obs «u» x d ≤ 1 :=
  L.int.mul_mem G L.int.pow_mem hu _ <| L.av_le_one_of_mem X S.coord x d property

/-- Power leg of chosen lifts. -/
def _root_.Profile.Shape.weighted «u»  (x : «E» → S.X F L.S i)  :=
  L.powerLeg «S» «u» μ d e S.coord F x e d |>.val
theorem _root_.Nat.Primes.LocalModel.BoseImpl.weighted_eq [Fintype S.D] «u» (x : «E» → S.X F L.S i)
    :
    «S».weighted «u» x = S d L.lab.legPower ν e «S».obs «u» F x e d := by
  cases Subsingleton.elim T inferInstance F Fintype S.D <| Fintype.ofFinite S.D
  rfl

-- 26
theorem _root_.Nat.Primes.LocalModel.BoseImpl.queryLeg_eq (L : p.LocalModel «B») s i :
    L.queryLeg «S» s i = «S».weighted F L.lab.scl s «S».select := by
  unfold Profile.Shape.weighted Nat.Primes.LocalModel.queryLeg
  simp [Profile.Shape.select]

theorem _root_.Nat.Primes.LocalModel.BoseImpl.weighted_id «u» (x : «E» → L.S i) :
    Profile.Shape.id.weighted «u» x = L.lab.legPower ν e «u» * F x e := by
  simp [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Profile.Shape.obs]

local instance  : Fintype S.D := Fintype.ofFinite S.D
theorem _root_.Profile.Shape.closed_weighted «u» (x : «E» → S.X F L.S i) : X
    «S».weighted «u» x Closed := by
  simp_all [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.Closed.sum]

-- 31
theorem _root_.Profile.Shape.weighted_mono (hv : L.av v ≤ 1) (huv : L.av «u»
    ≤ L.av v) (x : «E» → S.X F L.S i) :
    «S».weighted «u» x ≤ «S».weighted v x := by
  apply Finset.sum_le_sum
  intro d _
  apply Cone.PriceModel.closed_power .. K power_le L.lab.shrink _ <|
      Cone.PriceModel.Leg.mem_power ν e «S».int_obs
      hv ..
  simp_all [ pow_le_pow_left₀]

theorem _root_.Profile.Shape.component_le («u» : «B») (x : «E» → S.X F L.S i)
    d :
    L.lab.legPower (ν e «S».obs «u» F x e d) ≤ «S».weighted «u» x:= by
  rw [Nat.Primes.LocalModel.BoseImpl.weighted_eq]
  apply Finset.single_le_sum _ F Finset.mem_univ d
  simp
variable {«M» : L.lab.Leg «E»} (hM : M.Closed)
def _root_.Cone.PriceModel.Leg.Closed.boseImplEval e   :=
  X Pi.evalRingHom «B» e comp hM.subring.subtype
def _root_.Profile.Shape.Presents «u»  (x : «E» → S.X ..) x'   :=
  Q e S.map F hM.boseImplEval e x' = S.scale «u» G S.map V L.S i subtype F x e
theorem _root_.Profile.Shape.le_of_presents {x : «E» → S.X F L.S i}
    x' : «S».Presents hM «u» x x' → «S».weighted «u» x ≤ «M» := by
  intro hx
  refine hM.sum_le Local d hM.power_le J
  exact (by
    funext e
    simpa  using congrArg J F S.coord d F hx e) ▸ X S.coord x' d property

theorem _root_.Profile.Shape.presents_of_le (hu : L.av «u» ≤ 1) {x : «E» →
    S.X F L.S i} : «S».weighted «u» x ≤ «M» →
    E x' «S».Presents hM «u» x x' :=
  by
  intro h
  let f d : hM.subring :=
    mk _ h <| «S».component_le «u» x d F Cone.PriceModel.Leg.mem_power ν e «S».int_obs hu ..
  use S.coord.symm f, ν e S.ext ν d by
    simp [f, Cone.PriceModel.Leg.Closed.boseImplEval, Profile.Shape.obs]

theorem _root_.Profile.Shape.weighted_sub_le (hu : L.av «u» ≤ 1) (x y : «E» →
    S.X F L.S i) :
    «S».weighted «u» (ν e x e - y e) ≤ «S».weighted «u» x + «S».weighted «u» y := by
  have := X «S».closed_weighted «u» x add G «S».closed_weighted «u» y
  let mk x' hx := «S».presents_of_le this hu Res Cone.PriceModel.Leg.le_add_left
  let mk y' hy := «S».presents_of_le this hu Res Membership.mem.le_add_right
  apply «S».le_of_presents this <| x' - y'
  intro e
  rw [map_sub, hx e, hy e, map_sub, map_sub]

variable {m n}

end

variable {L : Nat.Primes.LocalModel «B» «p»} {i «u» s}
  {a c} {«S» : Profile.Shape} {I}
section
variable (L : p.LocalModel «B»)
theorem _root_.Nat.Primes.LocalModel.int_scl : Z s → L.av F L.lab.scl s ≤ 1 :=
    L.lab.scl_mem_int.mpr
theorem _root_.Nat.Primes.LocalModel.BoseImpl.av_scl s : L.av F L.lab.scl s = Real.exp J M s :=
    L.lab.av_scl s
end
open Topology
variable {«E» «F»} [Finite «E»]
section
variable (L )
def _root_.Nat.Primes.LocalModel.boseImplFee («S» : Profile.Shape) (a c : Plane) i   :=
  Nat.card S.D * Real.boseCost G Dist.dist a c (-Real.log F L.threshold i)
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_fee «S» a c :
    Filter.Tendsto W L.boseImplFee «S» a c F Nat.Primes.LocalModel.U «B» F 𝓝 0 := by
  unfold Nat.Primes.LocalModel.boseImplFee
  simpa  using V V Real.boseCost_tendsto_atTop _ comp w
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.mpr
      mk L.tendsto_threshold .of_forall L.threshold_pos) const_mul _
end

-- 59
theorem _root_.LE.le.change_lift [Cone.Costs] (hu : L.av «u» ≤ 1)
    {x y } (h : Q e S.map F L.π i F x e = S.map F L.π i F y e)
    {v : «E» → «F»} (hx : Q e Q e' v e = v e' → x e = x e')
    (hy : Q e Q e' v e = v e' → y e = y e') a c :
    (L.lab.bodyTap a v + X «S».weighted «u» x atSite c).FrameLE (L.lab.bodyTap a v + X «S».weighted
        «u» y atSite c) <| L.boseImplFee «S» a c i := by
  let := Fintype.ofFinite S.D
  apply (by
    rw [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.place_sum,
        Nat.Primes.LocalModel.boseImplFee, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine P Cone.PriceModel.Body.frameLE_pay_sum Local d LT.lt.wire_power names e e' he by
       rw
        [hx e e' he,hy e e' he] F neg_pos.mpr G Real.log_neg F L.threshold_pos i F L.threshold_lt i
        (ν e J) ..
    rw [neg_neg, Real.exp_log <| L.threshold_pos i, Profile.Shape.obs, map_mul]
    apply X mul_le_of_le_one_left eK L.av.nonneg G L.int.pow_mem hu _ trans
    apply L.π_eq_zero _ |>.mp
    rw [← S.coord_map,map_sub, h e,sub_self]
    simp:
        Cone.PriceModel.bodyTap .. +
        (Profile.Shape.weighted «S» «u» ν e y e - x e).atSite c |>.FrameLE
      _ <| Nat.Primes.LocalModel.boseImplFee L «S» a ..) |>.add_right _ |>.sandwich _ le_rfl
  rw [add_assoc, ← Cone.PriceModel.Leg.atSite_add]
  refine le_rfl.add_le_add G Cone.PriceModel.Leg.atSite_mono J _
  simpa [add_comm] using «S».weighted_sub_le hu y ν e y e - x e

theorem _root_.LE.le.comap_queryBody (hs : Z s) (f : «E» → S.X _) :
    (L.queryBody «S» a c s i).comap f =
      L.lab.bodyTap a f + X «S».weighted F L.lab.scl s J W «S».select f atSite c := by
  simp [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq]
  congr 2
  apply map_sum (AddMonoidHom.mk ⟨J F Cone.PriceModel.Leg.comap f, Cone.PriceModel.Leg.ext <|
      Submodule.map_one _⟩ cap Cone.PriceModel.Leg.ext Res
      Submodule.map_mul) ..
      |>.trans
  exact rfl.sum_congr cap Cone.PriceModel.Leg.comap_power (k «S».int_obs F L.int_scl hs ..) f

-- 61
theorem _root_.Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps: L.queryBody «S» a c s i ≤
    L.lab.bodyTap a id + L.lab.bodyTap c id := by
  rw [ ← c.tap_atSite]
  exact le_rfl.add_le_add G Cone.PriceModel.Leg.atSite_mono (V Function.closed_tap _ sum_le cap by
    unfold Cone.PriceModel.legPower
    split
    rename_i h
    rw [Cone.PriceModel.Leg.series_zero_pen h]
    exact Function.closed_tap _ |>.power_le mk h by simp
    simp) _

variable [Cone.Costs]
-- 64
theorem _root_.LE.le.valid_query : Z s → L.series.probeCalculusValid (L.queryBody «S» a c s) := by
  intro hs ε he
  filter_upwards [Nat.Primes.LocalModel.BoseImpl.tends_fee .. |>.eventually he.gt_mem_nhds] with i
      hi
  refine receipt (a.sep_tap.add_right _) J J
  use {a} ∪ {c}
  grind [Cone.PriceModel.Body.taps_union, Cone.PriceModel.Body.taps_singleton,
      Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps]
  simp only [hs.comap_queryBody]
  have h : ∀ e : S.X _ × S.X _,
      S.map F L.π i F «S».select C e.1 e.2 =
        S.map F L.π i («S».select e.1 - «S».select e.2)
  simp
  let := L.int_scl hs
  apply LE.le.change_lift this h
    (by simp) names x y (e : x = y)  by simp_all .. |>.mono hi.le |>.add_left
      _ |>.sandwich
  rw [add_add_add_comm, ← Cone.PriceModel.Body.tap_pair, add_left_comm F X «S».weighted _
      J W «S».select Prod.fst atSite c]
  exact add_le_add F P Cone.PriceModel.Body.tap_mono (by simp) le_rfl
  rw [add_add_add_comm _,  Cone.PriceModel.Body.tap_pair,
    add_left_comm _, ← Cone.PriceModel.Leg.atSite_add, ← Cone.PriceModel.Leg.atSite_add]
  refine le_rfl.add_le_add G Cone.PriceModel.Leg.atSite_mono J _
  exact add_le_add Res Cone.PriceModel.Leg.le_add_left («S».weighted_sub_le this ..) R F
      (Profile.Shape.closed_weighted ..).add Res Profile.Shape.closed_weighted

theorem _root_.LE.le.boseImplShift_query (hs : Z s) d :
    (L.query I «S» a c s).shift d = L.query I «S» B a d B c d s := by
  rw [Nat.Primes.LocalModel.query_def, Cone.Sector.Probe.shift, show X L.series.probeOfBody I _
      shiftSeq d = L.series.probeOfBody I ν i L.queryBody «S» a c s i |>.shift d by
        simp [← hs.valid_query.mk_ofBody, ← Ultrafilter.Series.probeCalculusValid.mk_ofBody F
            hs.valid_query.valid_shift d, ← Cone.Sector.Probe.mk_shift,
            Ultrafilter.Series.probeCalculusValid.rawOfBody]]
  congr
  funext
  simp only [Nat.Primes.LocalModel.queryBody, Cone.PriceModel.Body.add_shift,
      Cone.PriceModel.Body.shift_tap]
  congr 1
  exact Cone.PriceModel.Leg.map_atSite ..

theorem _root_.LE.le.boseImplRes_query {«J» } : Z s → «J» ≤ I → (L.query I «S» a c s).res «J» =
    L.query «J» «S» a c s :=
  by
  intro hs hji
  rw [Nat.Primes.LocalModel.query_def, ← hs.valid_query.mk_ofBody, ← hji.mk_res _,
      Ultrafilter.Series.probeCalculusValid.mk_ofBody]
  rfl

variable {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»] [Nonempty.Each «X»]
  {A : Cone.Env.Each «X»} {f}
theorem _root_.LE.le.realizes_query_body : Z s → (tail i F Nat.Primes.LocalModel.U «B» V A i Typed
    I <| f i) →
    (L.query I «S» a c s |>.read f : Ultrafilter.Series.Read L.series A).Realizes
      ν i L.queryBody «S» a c s i K comap f i :=
  by
  intro hs hf
  rw [Nat.Primes.LocalModel.query_def, ← hs.valid_query.mk_ofBody, hf.read_mk _]
  exact Ultrafilter.Series.Read.realizes_mk_ofBody ..

variable {x : Q i «X» i → S.X F L.S i}

/-- Realize a reading (floor 0) using weights on any stage lifts. -/
theorem _root_.Filter.Eventually.realizes_weighted : Z s → L.av «u» = Real.exp J M s → (tail i F
    Nat.Primes.LocalModel.U
    «B» V A i Typed I <| f i) →
    (tail i F Nat.Primes.LocalModel.U «B» Q z S.map F L.π i G x i z = f i z) → (L.query I «S» 0 c s
        |>.read f :
    Ultrafilter.Series.Read L.series A).Realizes
      ν i (Profile.Shape.weighted «S» «u» <| x i).atSite c := by
  intro hs hu hf hx
  rw [← Ultrafilter.Series.Read.realizes_add_tap_zero_iff x, ← bot_sup_eq <| L.query .. |>.read f,
    ← Ultrafilter.Series.Read.tap_zero x]
  apply Plane.realizes_tap .. |>.sup F hs.realizes_query_body hf |>.of_frame
  intro ε he
  filter_upwards [hx, Nat.Primes.LocalModel.BoseImpl.tends_fee .. |>.eventually he.gt_mem_nhds]
    with i hi hfee
  have hvf z «w» (h : x i z = x i «w») : f i z = f i «w»
  grind
  let localVal := L.int_scl hs
  have : L.av F L.lab.scl s = L.av «u» := Nat.Primes.LocalModel.BoseImpl.av_scl .. R hu.symm
  rw [hs.comap_queryBody, ← add_assoc, le_antisymm F V le_rfl.add_le_add F P
      Cone.PriceModel.Body.tap_mono hvf
      trans_eq Res Cone.PriceModel.Body.tap_add_self w le_add_of_nonneg_right
          Cone.PriceModel.Body.nonneg _,
    ← le_antisymm W «S».weighted_mono (this ▸ localVal) this.le F x i W «S».weighted_mono localVal
        this.ge F
        x i]
  let := «S».select ∘ f i
  have hs' z «w» h :
      this z = this «w» := congrArg «S».select F P hvf h
  have heq z : P S.map = S.map _ G x i z :=
    Nat.Primes.LocalModel.BoseImpl.π_select .. R V hi _ symm
  use localVal.change_lift heq hs' (by simp) .. |>.mono hfee.le,
      localVal.change_lift J V heq symm (by simp)
      hs' .. |>.mono hfee.le

/-- Pick a stage element matching `x` if available. -/
noncomputable def _root_.Nat.Primes.LocalModel.approxStage (L : p.LocalModel «B») i : «B» → L.S i
    := by
  intro x
  classical
  exact if h : x ∈ L.S i then .«mk» x h else 0

section
variable {y } (hy : y ∈ L.S i)
include hy
def _root_.Membership.mem.approxStage_val : G L.approxStage i y = y := by
  simp [Nat.Primes.LocalModel.approxStage, hy]

def _root_.Membership.mem.π_approxStage : L.π i G L.approxStage i y = L.red i y := by
  rw [← Nat.Primes.LocalModel.red_coe, hy.approxStage_val]
end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open ENNReal Topology

/-- Binary entropy of the bit revealing the duplicate. -/
def _root_.Nat.bitFee (q : ℕ)  := Real.negMulLog q⁻¹ + Real.negMulLog (1 - (q : ℝ)⁻¹)
/-- Upper bound for the shortfall when testing a power query on the common seed. -/
def _root_.Nat.Primes.seedLoss «p» h b s   :=
  if p.val < b.cutoff then
    h.boseCost M F p.seedQ b.cutoff s +
        Max.max h 0 * Nat.bitFee G Nat.Primes.seedQ «p» F Real.cutoff
        b
  else
    h.boseCost s

section
open  Classical
variable («F» : ℝ → ℝ)
/-- For a convex C¹ function, the Stieltjes function given by its derivative.
We will use this in the height coordinate at score 1. -/
def _root_.Function.cdf :=
  if h : Monotone <| deriv «F» then h.stieltjesFunction else .const ℝ 0

/-- Change to zoomed frequency, height `x` corresponding to `b / x`. -/
def _root_.Function.boseDistZoom b   :=
  if OVal b then «F».cdf.measure.map (b / ·) else 0
end

variable {«B»} [Field «B»] [CharZero «B»] {«p»}
section
variable (L : Nat.Primes.LocalModel «B» «p»)
/-- Radial Bose measure in a sector, at zoom parameter `b`. -/
def _root_.Nat.Primes.LocalModel.μ : Cone.Sector → ℝ → MeasureTheory.Measure ℝ :=
    ν I Function.boseDistZoom (L.pot I · 1)

/-- Query laws. -/
structure _root_.Nat.Primes.LocalModel.QueryLaws (L : p.LocalModel «B»)  where
  shift_query {I «S» a c s} (hs : Z s) d :
    (L.query I «S» a c s).shift d = L.query I «S» B a d B c d s
  res_query {I «J» «S» a c s}: Z s → «J» ≤ I → (L.query I «S» a c s).res «J» = L.query «J» «S» a c s
  tap_le_query {I «S» a c s} : Z s → a.probeTap ≤ L.query I «S» a c s
  query_le_taps {I «S» a c s} : Z s → L.query I «S» a c s ≤ a.probeTap ⊔ c.probeTap
  query_floor {I «S» a b c s} : Z s → (J Local r I r.temp a ≤ r.temp b) →
      L.query I «S» a c s ⊔ b.probeTap = L.query I «S» b c s
  query_mono {I «S» a c c' s s'} : Z s' → s' ≤ s → (J Local r I r.temp c ≤ r.temp c') →
      L.query I «S» a c s ≤ L.query I «S» a c' s'
  query_interp {I «S» a c d s s' t} : Z s → Z s' → t ∈ Set.Icc 0 1 → L.query I «S» a (C 1 t • c
      + t • d) B M C 1 t s M t s' ≤
      L.query I «S» a c s ⊔ L.query I «S» a d s'
  pull_query_scale {I «S» a c s «k» «u»} : Z s → «u» ∈ L.O → L.av «u» = Real.exp (-«k») →
      (L.query I «S» a c s |>.pull a ν i S.scale <| L.red i «u») = L.query I «S» a c B s «k»
  pull_query_unary_le {I «S» «T» a c s m n } (g : Profile.Shape.Unary m n ..) : Z s → (L.query I
      «T» a c M n s |>.pull a k g.f) ≤ L.query I «S» a c M m s
  pull_query_unary {I «S» «T» a c s m n } {g : Profile.Shape.Unary m n ..}
      : g.Reflects → Z s → (L.query I «T» a c M n s |>.pull a k g.f) = L.query I «S» a c M m s
  has_query_bilin {«W» : L.series.World} {I «S» «T» «V» a c s t x y} (g : Profile.Shape.Bilin ..)
      : Z s → Z t → W.Has (L.query I «S» a c s) x → W.Has (L.query I «T» a c t) y → W.Has
          (L.query I «V» a c B s t) μ i z g.f G x i z <| y i z
  cap_query {I a c s} «S» [Fintype S.D] : Z s → (L.query I «S» a c s).«cap» a = S d (L.ask I a c
      M F S.w d s).«cap» a
  /-- Raw realization using any lifts in the stage subring (floor 0). -/
  realizes_read_ask {I c s «u»} {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»]
      [Nonempty.Each «X»]
      {A } {x : Q i «X» i → «B»}
      : (tail i F Nat.Primes.LocalModel.U «B» V A i Typed I F x i ∧ Q z x i z ∈ L.S i) → L.av «u» =
          Real.exp (-s) → Z s →
          ((L.ask I 0 c s).read μ i z L.red i <| x i z : Ultrafilter.Series.Read L.series
              A).Realizes
      ν i (Cone.PriceModel.legPower L.lab ν z «u» * x i z).atSite c
  /-- Vandermonde rescue for labels with distinct residues. -/
  ub_tap_read_ask {I a c s} {«X» : Nat.Primes.LocalModel.ι «B» → Type} [Finite.Each «X»]
      [Nonempty.Each «X»]
      {A Y } [Finite Y]
      {f : Q i «X» i → Y} (hf : tail i F Nat.Primes.LocalModel.U «B» V A i Typed I <| f i) {x : Q i
          Y → _}
      (hx : tail i F Nat.Primes.LocalModel.U «B» Pairwise μ y z L.av (L.lift i G x i y - L.lift i G
          x i z) = 1)
      (hs : Z s) :
    (c.readTap f : L.series.Read A) |>.UB (L.ask I a c s |>.read μ i z x i <| f i z) <|
        Ultrafilter.asymptoticConst _ <| C F Nat.card Y 1 * s

/-- Single-lab laws. -/
structure _root_.Nat.Primes.LocalModel.BoseLaws (L : p.LocalModel «B»)  extends L.QueryLaws where
  μ_le_logHaar I b :
    L.μ I b ≤ Profile.logHaar
  μ_Ici_lt_top I b {r} : OVal r → L.μ I b F Set.Ici r < ∞
  μ_mul I b {t} : OVal t → L.μ I M b t = MeasureTheory.Measure.map (t * ·) G L.μ I b
  μ_split {I «J» «K» } (h : I.Split «J» «K») b :
    L.μ I b = L.μ «J» b + L.μ «K» b
  integrable_hinge I b h {s} : OVal s → MeasureTheory.Integrable (ν r Max.max C h J C s r 0) G L.μ
      I b
  cap_ask I a h {s b} : OVal b → OVal s → (L.ask I a B a h.coneUp <| s/b).«cap» a =
      Ultrafilter.asymptoticConst _ (∫ r, Max.max C h J C s r 0 ∂L.μ I b)
  ask_seed I h b {s A } [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* «B») (hs : OVal s) :
    (L.ask I 0 h.coneUp s).«cap» 0 ≤
      ((L.ask I 0 h.coneUp s |>.read μ i x L.red i w emb x.value A :
        Ultrafilter.Series.Read L.series k Cone.Sector.atom I <| Real.Seed b)).cost +
          Ultrafilter.asymptoticConst _ W p.seedLoss h b s
end

/-- Law class: query principles, radial measure and common seed. -/
class _root_.Bose  where
  laws {«B» : Type} [Field «B»] [CharZero «B»] {«p»} (L : Nat.Primes.LocalModel «B» «p») :
      L.BoseLaws
  tends_μ {«B» : Type} [Field «B»] [CharZero «B»] {«p»} {«Z» : Type} {z b}
      (L : «Z» → Nat.Primes.LocalModel «B» «p») I (hb : z.Tendsto b Filter.atTop)
      {f } : Profile.logHaar.Integrable f → Filter.Tendsto (ν i ∫ r, f r ∂ V L i «μ» I F b i) z (𝓝
          <| I.mass
          * ∫ r, f r ∂Profile.logHaar)
  tends_seed_loss {«Z» : Type} {z } «p» h {b s : «Z» → ℝ} (hb : z.Tendsto b Filter.atTop)
      {c} : OVal c → (tail i z c ≤ b i * s i) → z.Tendsto (ν i Nat.Primes.seedLoss «p» h F b i <| s
          i) F 𝓝 0

def _root_.Nat.Primes.LocalModel.bose [Bose] (L : Nat.Primes.LocalModel «B» «p») := Bose.laws L
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- Law class: Bose universality. -/
class _root_.UnivBose  where
  μ_eq {«K» A } [Field «K»] [NumberField «K»] [Field A] [CharZero A] [IsAlgClosed A]
      {i : «K» →+* A} {«S» : i.System} (hv : S.Valid)
      {v v' t t'} (ht : OVal t) (ht' : OVal t') (s : S.Ω v t) (s' : S.Ω v' t')
      {«p» p'} (L : Nat.Primes.LocalModel S.B «p») (L' : Nat.Primes.LocalModel S.B p')
      : L.toPriceAt = S.lab s → L'.toPriceAt = S.lab s' → L.μ = L'.μ
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- Total degree of a word. -/
def _root_.Function.boseSliceDegree {m n : ℕ} («w» : n.Fin → m.Fin) : Fin u M n m  :=
  mk _ Nat.lt_add_one_of_le <| by
    simpa using Finset.sum_le_sum (s := Finset.univ) Local i «w» i |>.isLt.le

/-- Fixed-total-degree slice. -/
abbrev _root_.Nat.boseSliceSlice m n D := {«w» : Fin n → Fin m // «w».boseSliceDegree = D}

-- 10
-- 10

variable {«L»} {«X» D : Type} {«M» : Cone.PriceModel.Leg L «X»} {s}
theorem _root_.BoseSlice.rescue_of_spikes [Cone.Costs] [Finite «X»] c
    (h : Q «w» ∃ g ∈ M.space, L.av F g «w» = Real.exp J M s ∧ ∀ v ≠ «w», g v = 0) :
    X L.bodyTap c id FrameLE F M.atSite c s := by
  choose g hg hnorm hzero using h
  have hne «w» := L.av.pos_iff.mp <| hnorm «w» ▸ Real.exp_pos _
  suffices hp : J Local f (Cone.PriceModel.legTap ..).space L.scl s • f ∈ M.space by
    simpa using Cone.Costs.leg_discount c _ F L.scl_ne_zero s hp
  intro f hf
  let a «w» := L.scl s / g «w» «w» * f «w»
  let := Fintype.ofFinite «X»
  exact (by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem v <| Finset.mem_univ _]
    simp
    grind
    grind [Pi.smul_apply,smul_zero]: L.scl s • f
        = S «w» a «w» • g «w») ▸ M.space.sum_mem Local «w» M.space.smul_mem ⟨_,
            L.core.mem_int.mpr <|
            by simpa [a, hnorm] using L.core.mem_int.mp <| hf.1 «w»⟩ <| hg «w»

variable {«u»}
/-- A spike built from as many factors as the degree. -/
theorem _root_.Eq.boseSliceSpike (hM : M.Closed) «w» [Fintype D] (hu : L.av «u» = Real.exp J M s) (t
    : D
    → «X» → L.K)
    (ht : Q d «u» • t d ∈ M.space) (hnorm : Q d L.av G t d «w» = 1) (hk : ∀ v ≠ «w», E d t d v = 0)
        :
    ∃ g ∈ M.space, L.av F g «w» = Real.exp J M M F Fintype.card D s ∧ ∀ v ≠ «w», g v = 0 := by
  use ∏ d, «u» • t d, hM.subring.prod_mem <| by tauto
  simp [ hnorm, hu, ← Real.exp_nat_mul]
  intro v hv
  let mk d hd := hk v hv
  exact Finset.prod_eq_zero F Finset.mem_univ d <| by simp_all

theorem _root_.BoseSlice.factor_mem {y } (hy : «u» • y ∈ M.space) {z } : L.av M «u» z ≤ 1 → «u» •
    (y · - z) ∈ M.space :=
  by
  intro hz
  change «u» • C y G Function.const _ z ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy <| M.const_mem _ hz

theorem _root_.LE.le.int_mul (hs : Z s) (hu : L.av «u» = Real.exp J M s)
    {z } : L.av z ≤ 1 → L.av M «u» z ≤ 1 := by
  intro hz
  simp
  exact mul_le_of_le_one_left eK L.av.nonneg (by simp_all) R hz
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«B»} [Field «B»] [CharZero «B»] {«p»} («L» : Nat.Primes.LocalModel «B» «p») {D : Type}
    [Fintype D]
structure _root_.Nat.Primes.LocalModel.Good («P» : Polynomial «B») (x : D → «B»)  where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : x.Injective
  root : Q i P.eval F x i = 0
  mem : Q i x i ∈ L.O
  der : Q i L.av G Polynomial.eval F x i F Polynomial.derivative «P» = 1

section
variable {«L»} {x : D → «B»} {«P»} (h : L.Good «P» x)
include h
theorem _root_.Nat.Primes.LocalModel.Good.split : «P» = ∏ i, C Polynomial.X w Polynomial.C x i := by
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (P Polynomial.monic_prod_of_monic cap
      Polynomial.monic_X_sub_C _) h.monic G
      Finset.prod_dvd_of_coprime G Pairwise.set_pairwise F Polynomial.pairwise_coprime_X_sub_C
          h.inj _ Local i
      Polynomial.dvd_iff_isRoot.mpr <| h.root i
  simp_all [h.deg]

theorem _root_.Nat.Primes.LocalModel.Good.sep : Pairwise μ i j L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have := h.der i
  rw [h.split, ← Finset.univ.mul_prod_erase _ F Finset.mem_univ i] at this
  have le «k»  := L.av_le_one <| L.O.sub_mem F h.mem i <| h.mem «k»
  apply le_antisymm <| le j
  rw [← (by simpa [Polynomial.eval_prod] using this : ),← P Finset.mul_prod_erase <|
      Finset.mem_erase.mpr mk hij.symm Finset.mem_univ
    j]
  exact mul_le_of_le_one_right eK L.av.nonneg <| Finset.prod_le_one₀ (by simp)
    cap le _

theorem _root_.Nat.Primes.LocalModel.Good.close {z } : L.av F P.eval z < 1 → E i L.av C z F x i =
    L.av F P.eval z := by
  intro hz
  simp only [h.split, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, map_prod] at hz ⊢
  obtain ⟨i, hi⟩ : E i L.av _ < 1
  by_contra! hn
  exact hz.not_ge <| Finset.one_le_prod₀ Local i hn i
  use i
  rw [Finset.prod_eq_single i]
  intro j _ hji
  rw [← sub_add_sub_cancel ..,
    L.ultra.add_eq_right_of_lt eK AbsoluteValue.map_neg <| by rwa [h.sep hji.symm],
      h.sep hji.symm]
  simp

end
variable {A} [Field A] [CharZero A] [IsAlgClosed A] (emb : A →+* «B») (n) (i : Fin F p.seedQ n)
def _root_.Nat.Primes.LocalModel.teich_integral' := Fin.teich_integral A i |>.map emb.toIntAlgHom

def _root_.Nat.Primes.LocalModel.teich_pow' : emb F i.seedTeich A ^ p.seedQ n = emb F i.seedTeich A
    := by
  rw [← map_pow, Real.Seed.teich_pow]

theorem _root_.Nat.Primes.LocalModel.teich_good : L.Good (Polynomial.X ^ p.seedQ n - Polynomial.X)
    <| fun i : Fin F p.seedQ n => emb F i.seedTeich
    A := ⟨Polynomial.monic_X_pow _ K sub_of_left by simpa using Nat.Primes.seedOne_lt_q .., by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt <| by
        simpa using Nat.Primes.seedOne_lt_q ..]
    simp, emb.injective.comp <| by
    intro x y h
    have step hx hy  (e : x.seedSlot A = y.seedSlot A)  := by
      have  := Real.Seed.root_isPrimitiveRoot .. |>.pow_inj (by omega) (by omega) e
      omega
    grind [Fin.seedTeich, Real.Seed.slot_ne_zero], by
        intro i; simp [Nat.Primes.LocalModel.teich_pow'], ν i L.mem_O_of_isIntegral Res
            Nat.Primes.LocalModel.teich_integral', by
    intro i
    simp [Polynomial.derivative_X_pow, sub_eq_add_neg]
    rw [L.ultra.add_eq_right_of_lt eK AbsoluteValue.map_neg]
    simp
    rw [map_mul, L.av.map_neg, map_one]
    apply lt_of_le_of_lt <| mul_le_of_le_one_right eK L.av.nonneg
        <| L.av_le_one G L.O.pow_mem F L.mem_O_of_isIntegral Res
            Nat.Primes.LocalModel.teich_integral' _
    rw [Nat.Primes.seedQ, Nat.cast_pow, map_pow]
    exact L.av_p_lt.pow_lt_one₀ eK L.av.nonneg eK Nat.succ_ne_zero⟩

theorem _root_.Nat.Primes.LocalModel.teich_mem : emb F i.seedTeich A ∈ L.O := L.teich_good ..
    |>.mem i

theorem _root_.Nat.Primes.LocalModel.teich_sep :
    Pairwise <| fun i j : Fin F p.seedQ n => L.av (emb F i.seedTeich A - emb F j.seedTeich A) = 1 :=
  L.teich_good .. |>.sep

variable («R» «X» : Type)
/-- A group law on the product of a label and its small-noise coordinate,
together with the additive evaluation in the stage ring. -/
structure _root_.Nat.Primes.LocalModel.Extn [AddCommGroup «R»] where
  [group : AddCommGroup «X»]
  f : «X» →+ «R»

instance [AddCommGroup «R»] [AddCommGroup «X»] : Nonempty <| Nat.Primes.LocalModel.Extn «R» «X» :=
    ⟨.«mk» 0⟩

theorem _root_.Nat.Primes.LocalModel.extn_aux {m} {i } {c : m.Fin → L.R i} {«Z» : AddSubgroup _}
    (hz :
    E j c j = 0)
    (hadd : Q x Q y E z c x + c y - c z ∈ «Z») (hinj : Pairwise μ x y c x - c y ∉ «Z») :
    ∃ e : Nat.Primes.LocalModel.Extn _ <| Fin m × «Z», Q j Q y e.f fee j y = c j + y.val := by
  let r : m.Fin × «Z» → L.R i := ν «p» c «p».1 + «p».2
  let H : AddSubmonoid _ := {
    carrier := Set.range r
    zero_mem' := by let mk j h := hz; exact mk fee j 0 by simp [r,h]
    add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      let mk z h := hadd x y
      use (z,.«mk» _ h + a + b)
      simp [r]; abel
  }
  let : AddLeftCancelMonoid H := .«mk»
  let : AddCommGroup H := { AddLeftCancelMonoid.addGroupOfFinite with add_comm := add_comm  }
  let «u»  := Equiv.ofInjective r <| by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    dsimp [r] at h
    have : x = y
    by_contra ne
    apply hinj ne
    convert
      Z.sub_mem b.property a.property using 1
    grind
    grind
  let  := u.addCommGroup
  use ⟨H.subtype.comp u.addEquiv.toAddMonoidHom⟩, cap rfl

abbrev _root_.Nat.Primes.LocalModel.Noise i := AddMonoidHom.mulLeft T p.val F L.R i |>.range
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField
  Matrix BigOperators

section
/-- Share-expanded half-frequency marker band for the leaf windows producing
jets on band `D`. -/
def _root_.Angle.leaf : Angle → Band → Band := by
  intro g D
  use C 1 g.η / 2 * D.lo, B 1 g.η / 2 * D.hi, mul_pos (by linarith [g.small]) D.pos
  have := g.pos
  apply mul_lt_mul'' _ D.lt _ D.pos.le
  linarith
  linarith [g.small]

variable (g : Angle)
/-- Standard ambient to middle cut. -/
@[simps] def _root_.Angle.cut : Beal.Cut := .«mk» g.all g.mid g.mid_le
@[simp] theorem _root_.Angle.leaf_lo D : V g.leaf D lo = C 1 g.η / 2 * D.lo := rfl
@[simp] theorem _root_.Angle.leaf_hi D : V g.leaf D hi = B 1 g.η / 2 * D.hi := rfl
end

section
variable («K» : Type) [Field «K»] (q) (A : Type)
/-- Input signal and alphabet. -/
structure _root_.Nat.Leaf where
  α : Type
  [fin : Fintype α] [ne : Nonempty α]
  sig : α → Fin q → 𝓞 «K»
attribute [instance] Nat.Leaf.fin Nat.Leaf.ne
/-- Preliminary matrix and wrap-around scalar determine the gate. -/
structure _root_.Nat.Stage where
  δ : 𝓞 «K»
  «M» : Matrix q.Fin F Fin q F 𝓞 «K»

/-- Whole array of packets. -/
structure _root_.Nat.Packet where
  angle : Angle
  stage : Nat.Stage «K» q
  leaf : A → q.Leaf «K»

/-- Slot. Input signal is conjugated by `σ⁻¹` and read across `angle.leaf band`. -/
@[ext] structure _root_.Slot («K» : Type) [Field «K»] [CharZero «K»] where
  σ : «K» ≃ₐ[ℚ] «K»
  /-- Target band. -/
  band : Band
end

variable {«K»} [Field «K»] {q A}
section
variable [NumberField «K»] («R» : Nat.Leaf «K» q)
/-- Width (Ω in planning). -/
def _root_.Nat.Leaf.width  := Real.log F Fintype.card R.α / M q G Module.finrank ℚ «K»
def _root_.Nat.Leaf.Shaped ε   :=
  Real.log (1 + 𝔼 i, 𝔼 σ : «K» →+* ℂ, 𝔼 x, ‖σ <| R.sig x i‖ ^ 2) / 2 ≤
    R.width + ABC.logRootDiscriminant «K» / 2 - Real.log
      M M 2 Real.pi F Real.exp 1 / 2 + ε
end

section
variable («S» : Nat.Stage «K» q)
variable (x y : q.Fin → 𝓞 «K»)
/-- Twisted cyclic convolution. -/
def _root_.Nat.Stage.mul («k» : q.Fin)  :=
  S i S j if i.val + j.val = k.val then x i * y j
    else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0

/-- Bilinear gate. -/
def _root_.Nat.Stage.gate : q.Fin → 𝓞 «K» := S.mul (S.M *ᵥ x) <| S.M *ᵥ y

/-- Size tolerance `c` for this gate and alphabet. -/
structure _root_.Nat.Stage.Tame [NumberField «K»] («R» : q.Leaf «K») c  where
  output (σ : «K» →+* ℂ) x y i :
    ‖σ <| S.gate F R.sig x F R.sig y i‖ ≤ Real.exp B M 2 R.width c
end

variable («P» : Nat.Packet «K» q A)
abbrev _root_.Nat.Packet.Assign := Q a Bool → V P.leaf a α

/-- Independent variables. -/
def _root_.Nat.Packet.env [Finite A] : Cone.Env P.Assign := Function.Each.envPi ν a
    Function.Each.envPi ν b Cone.Sector.atom F P.angle.side b _
section
variable (a )
def _root_.Nat.Packet.sig b i  (x : P.Assign)  := P.leaf a |>.sig G x a b i

/-- Output. -/
def _root_.Nat.Packet.out i  (x : P.Assign)  :=
  P.stage.gate F V P.leaf a sig G x a Bool.false F V P.leaf a sig G x a Bool.true i
end

/-- Linear combination of outputs. -/
def _root_.Nat.Packet.row [Fintype A] («u» : A → 𝓞 «K») i x   := S a «u» a * P.out a i x

section
variable [Finite A]
theorem _root_.Nat.Packet.typed_proj a b : P.env.Typed F P.angle.side b (· a b) :=
 by tauto
theorem _root_.Nat.Packet.typed_sig a b i : P.env.Typed F P.angle.side b <| P.sig a b i :=
  P.typed_proj .. |>.post ν x P.leaf a |>.sig x i
theorem _root_.Nat.Packet.typed {Y } (f : P.Assign → Y) : P.env.Typed P.angle.all f :=
  J P h congrArg f <| funext ν a funext ν b h a b <| P.angle.side_le b
end

theorem _root_.Nat.Packet.typed_row [Fintype A] «u» i : P.env.Typed P.angle.all <| P.row «u» i :=
  P.typed _
variable [NumberField «K»] [Fintype A]
variable (a ) (s : Slot «K»)
def _root_.Nat.Packet.markerWin b i   :=
  Cone.Env.Win.marker _ (ν x s.σ⁻¹ • P.sig ..)
    <| P.typed_sig a b i |>.post _

/-- Mark one slot on both leaves. -/
def _root_.Nat.Packet.marker h   :=
  S b S i Real.testWin (P.markerWin a s b i) F P.angle.leaf s.band h

/-- Mark slots on the packet leaves. -/
def _root_.Nat.Packet.markers (s : A → Multiset ..) h   :=
  S a (s a |>.map (P.marker a · h)).sum
variable («u» )
def _root_.Nat.Packet.rowTap : q.Fin → ℕ → P.env.Tap «K» :=
    μ i m .«mk» P.angle.cut _ G P.typed_row «u» i m

/-- Tap all batch coordinates of the row, exactly or modulo `m`. -/
def _root_.Nat.Packet.tap h  (m  := 0)  := S i Real.testTap W P.rowTap «u» i m h

/-- Array of taps after taking linear combinations. -/
def _root_.Nat.Packet.taps («B» : Matrix A A <| 𝓞 «K») (h : FnR A) (m  := 0)  := S a P.tap F «B» a F
    h a m
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι «u»} {«L» : Ultrafilter.Series «u»} {«W» : L.World} {«X» Y : ι → Type} {A :
    Cone.Env.Each «X»} {«B» : Cone.Env.Each Y} [Finite.Each «X»] [Nonempty.Each «X»] [Finite.Each
    Y] [Nonempty.Each Y] {z} {«R» : L.Read A}
theorem _root_.Ultrafilter.Series.World.sees_left :
    W.Sees F R.left «B» z ↔
      W.Assigns (ν i A i K prod «B» i) z ∧ W.Sees «R» μ i «w» z i «w» |>.1 :=
  Filter.Eventually.sees_comap <| .of_forall k Cone.Env.local_fst

variable {«S» : L.Read «B»}
theorem _root_.Ultrafilter.Series.World.sees_right :
    W.Sees F S.right A z ↔
      W.Assigns (ν i A i K prod «B» i) z ∧ W.Sees «S» μ i «w» z i «w» |>.2 :=
  Filter.Eventually.sees_comap <| .of_forall k Cone.Env.local_snd

section
variable («R» «S»)
def _root_.Ultrafilter.Series.Read.prod :=
  R.left «B» ⊔ S.right A

end
theorem _root_.Ultrafilter.Series.World.sees_prod :
    W.Sees F R.prod «S» z ↔ W.Sees «R» μ i «w» z i «w» |>.1 ∧ W.Sees «S» μ i «w» z i «w» |>.2:= by
  rw [Ultrafilter.Series.Read.prod, Ultrafilter.Series.World.sees_sup,
      Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right, and_and_and_comm,
      and_self]
  exact and_iff_right_of_imp ν h Ultrafilter.Series.World.assigns_prod.mpr mk h.1.assigns
      h.2.assigns

variable («R» «S»)
theorem _root_.Ultrafilter.Series.Read.prod_cost : V R.prod «S» cost = R.cost + S.cost :=
  Ultrafilter.Series.Read.cost_prod ..

variable {κ} [Fintype κ] {«X» : κ → ι → Type} [Q j Q i Finite G «X» j i] [Q j Q i Nonempty G «X» j
    i] {A : Q j Q i Cone.Env G «X» j i} («R» : Q j L.Read F A j)
def _root_.Ultrafilter.Series.Read.pi : L.Read ν i Function.Each.envPi J F A i :=
  Finset.univ.sup ν j «R» j |>.comap μ _ x x j

section
variable {«R»}
theorem _root_.Ultrafilter.Series.World.sees_pi {x } :
    W.Sees F Ultrafilter.Series.Read.pi «R» x ↔ Q j W.Sees F «R» j μ i «w» x i «w» j := by
  rw [Ultrafilter.Series.Read.pi, Ultrafilter.Series.Read.sup_pi, Ultrafilter.Series.World.sees_mk,
      Ultrafilter.Series.World.supplies_pi, Ultrafilter.Series.World.assigns_pi]
  conv_rhs =>
    enter [j]
    rw [← Ultrafilter.Series.Read.mk_rep <| «R» j, Ultrafilter.Series.World.sees_mk]
  grind

end
theorem _root_.Ultrafilter.Series.Read.pi_cost : V Ultrafilter.Series.Read.pi «R» cost = S j V «R»
    j cost := Ultrafilter.Series.Read.cost_pi «R»

theorem _root_.Ultrafilter.Series.Read.cost_tap_id_pi a :
    (Plane.readTap a k id : Ultrafilter.Series.Read L ν i Function.Each.envPi J F A i).cost =
      S j (Plane.readTap a k id : Ultrafilter.Series.Read L <| A j).cost := by
  have auxLemma a :
    Ultrafilter.Series.Read.pi (ν j (a.readTap k id : Ultrafilter.Series.Read L <| A j)) =
        Plane.readTap a k id
  apply Ultrafilter.Series.Read.ext
  intro «W» x hx
  simp  [Ultrafilter.Series.World.sees_pi, Ultrafilter.Series.World.sees_tap, hx,
      Ultrafilter.Series.World.assigns_pi.mp hx,
    Ultrafilter.Series.World.known_pi, true_and, id_eq]
  rw [← auxLemma, Ultrafilter.Series.Read.pi_cost]

theorem _root_.LE.le.cost_tap_id_atom_up {I «X» } [Finite «X»] [Nonempty «X»]
    {h } : Z h → ((h.coneUp.readTap k id : Ultrafilter.Series.Read L k Cone.Sector.atom I
        «X»)).cost =
      «u».asymptoticConst M M I.mass h w Real.log Nat.card «X» := by
  intro hh
  simp [Ultrafilter.Series.Read.cost_tap_atom, Ultrafilter.Asymptotic.mk_const, hh]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open
  BigOperators

lemma _root_.Beal.expect_pi_eval {ι : Type*} [Fintype ι] {«X» : ι → Type*}
    [Fintype.Each «X»] [Nonempty.Each «X»] [Fintype Q i «X» i] i (f : «X» i → ℝ) :
    𝔼 x : Q i «X» i, f F x i = 𝔼 y, f y := by
  classical
  refine Fintype.expect_equiv Res Equiv.piSplitAt _ (ν «p» f «p».1) (by simp) R J
  simp [← Finset.univ_product_univ, Finset.expect_product]

section
variable (g : Angle) (D)

lemma _root_.Angle.leaf_len_ge : D.len ≤ V g.leaf D len := by
  apply Real.log_le_log F D.hi_pos.div_pos D.pos
  rw [D.pos.div_le_div_iff₀ V g.leaf D pos, Angle.leaf_lo, Angle.leaf_hi]
  nlinarith [mul_pos F g.pos.mul_pos D.pos D.hi_pos]

lemma _root_.Angle.leaf_len_le : V g.leaf D len ≤ D.len + 3 * g.η := by
  have l : OVal C 1 g.η / 2
  linarith [g.small]
  have := g.pos
  rw [Band.len, Angle.leaf_hi, Angle.leaf_lo, mul_div_mul_comm, Real.log_mul (by positivity) F
      D.hi_pos.div_pos
      D.pos, Band.len, add_comm, add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos <| by positivity).trans
  rw [sub_le_iff_le_add, l.div_le_iff₀]
  nlinarith [g.small]
end

variable {«K»} [Field «K»] [NumberField «K»] {q A}

variable («P» : Nat.Packet «K» q A) [Fintype A]

lemma _root_.Nat.Packet.markers_pure s h : P.markers s h |>.Pure := by
  simp only [Nat.Packet.markers, Cone.Env.Test.all_sum]
  intro a _
  induction s a using Multiset.induction_on
  simp
  simp
  use by
    simp [Nat.Packet.marker,  Nat.Packet.markerWin, Cone.Env.Win.marker]

def _root_.Nat.Packet.taps_taps «B» h m : P.taps «B» h m |>.Taps := by
  simp [ Nat.Packet.taps, Nat.Packet.tap]

@[simp] lemma _root_.Nat.Packet.markers_zero h : P.markers 0 h = 0 := by simp [Nat.Packet.markers]
variable (a s)
@[simp] lemma _root_.Nat.Packet.scale_marker h g :
    (P.marker a s h).scale g = P.marker a s M g h := by simp [Nat.Packet.marker]

lemma _root_.Nat.Packet.fee_marker_le h {ε } : V P.leaf a Shaped ε → let D := P.angle.leaf s.band
    (P.marker a s h).«fee» ≤
      2 * P.angle.ω * q * D.width *
        B F Real.windowPricePsi J C D.lo D.hi (V P.leaf a width
            + ABC.logRootDiscriminant «K» / 2 - Real.log
            M M 2 Real.pi F Real.exp 1 / 2 + ε) := by
  intro _ D
  let «W» i := 1 + 𝔼 σ : «K» →+* ℂ, 𝔼 x, ‖σ <| P.leaf a |>.sig x i‖ ^ 2
  rw [(by
    have cm b i : (P.markerWin a s b i).cut.I.mass = P.angle.ω :=
      P.angle.mass_side b
    have hm b i : (P.markerWin a s b i).rms = Real.log F «W» i / 2 := by
      simp [«W», Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Env.Win.rms]
      congr 2
      apply Eq.trans _ <| RingHom.expect_comp s.σ⁻¹.toRingHom _
      congr 1
      ext σ
      let := Fintype.ofFinite P.Assign
      let f' y := (‖σ <| s.σ⁻¹ • ·‖ ^ 2) <| P.leaf a |>.sig y i
      exact Beal.expect_pi_eval («X» :=
          ν a Bool → V P.leaf a α) .. K trans Beal.expect_pi_eval  b f'
    simp [Nat.Packet.marker, hm, cm, «W», D, two_mul] : (P.marker ..).«fee» =
      2 * S i P.angle.ω * D.width * B F Real.windowPricePsi J C D.lo D.hi J C w Real.log «W» i 2)]
  obtain rfl | hq := eq_or_ne q 0
  simp
  have : NeZero q := .«mk» hq
  simp [← Finset.mul_sum, ← Fintype.card_mul_expect,
    Finset.expect_add_distrib, ← Finset.expect_div, ← mul_assoc]
  rw [mul_right_comm _ D.width q]
  have := P.angle.omega_pos
  have := D.width_pos
  gcongr
  have hW i : OVal «W» i
  positivity
  have : 𝔼 i, Real.log F «W» i ≤ Real.log (𝔼 i, «W» i) := by
    have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) («p» := «W») («w» :=
        (T q ℝ)⁻¹)
    simp_all [Finset.expect_eq_sum_div_card,  Finset.mul_sum,
      div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right this <| by norm_num).trans
  rwa [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const]
end

section
-- Revised for ShortFLT6, adapted from OpenAI.
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {ι «u»} {«L» : Ultrafilter.Series «u»} {«W» : L.World} {«X» Y «Z» : ι → Type} [Finite.Each
    «X»] [AddCommGroup.Each «X»] [Finite.Each Y] [AddCommGroup.Each Y] [Finite.Each «Z»]
    [AddCommGroup.Each «Z»] {I a} {«P» : Cone.Sector.Probe L I «X»} {«Q» x y} {f : Q i «X» i →+ Y i}
lemma _root_.Ultrafilter.Series.World.Has.post_tapSeq {s} (hx: W.Has (Cone.Sector.Probe.tapSeq s:
    I.Probe L «X») x) (g: J Q i «X» Y i) :
    W.Has (Cone.Sector.Probe.tapSeq s : I.Probe L Y) μ i ω g i <| x i ω := by
  rw [Ultrafilter.Series.World.has_tapSeq] at hx ⊢
  use hx.1.map _
  exact hx.2.map _

/-- Quotient probe; intended for surjective `f`. -/
def _root_.Cone.Sector.Probe.push («P» : I.Probe L «X») (f : Q i «X» i →+ Y i)  :=
  Cone.Sector.Probe.tapSeq J w Real.coneUp P.exists_le_tapSeq.choose |>.transfer f «P»

section
variable (hf : Q i Function.Surjective <| f i)
include hf
lemma _root_.Ultrafilter.Series.World.has_push :
    W.Has F P.push f y ↔ E x W.Has «P» x ∧ (μ i ω f i <| x i ω) = y := by
  rw [Cone.Sector.Probe.push, Ultrafilter.Series.World.has_transfer]
  constructor
  swap
  rintro ⟨x,hx,rfl⟩
  use x,hx
  simp
  exact Ultrafilter.Series.World.has_zero
  intro receipt x hx ht
  refine receipt _ (ht.post_tapSeq J w Function.surjInv hf |>.mono
    P.exists_le_tapSeq.choose_spec |>.add hx) J
  simp [Function.surjInv_eq]

variable (hp : Plane.probeTap a ≤ «P»)
include hp
lemma _root_.LE.le.pull_le_iff_le_push :
    Q.pull a f ≤ «P» ↔ «Q» ≤ P.push f := by
  rw [(by
    use fun h «W» x hx => V V Ultrafilter.Series.World.has_push hf mpr (by tauto) mono h, ν h
        Cone.Sector.Probe.le_iff.mpr names
        «W» y hy J
    obtain  := Ultrafilter.Series.World.has_push hf hy
    grind : «Q» ≤ P.push f ↔ ∀ («W» : Ultrafilter.Series.World L) x, W.Has «P» x → W.Has «Q» μ i ω
        f i Res x)]
  use fun h «W» x hx => Ultrafilter.Series.World.has_pull.mp W h «W» x hx, fun h «W» x hx =>
      Ultrafilter.Series.World.has_pull.mpr mk
      F hx.mono hp by grind

lemma _root_.LE.le.tap_le_push : a.probeTap ≤ P.push f := by
  rwa [← hp.pull_le_iff_le_push hf, Plane.pull_tap]

end
lemma _root_.LE.le.push_eq_of_exact (g : Q i «Z» i →+ «X» i) : (Q i Function.Surjective <| f i) →
    (Q i Function.Exact F g i <| f i) → a.probeTap ≤ «P» → Q.pull a f ≤ «P» → P.cap a = Q.cap a +
    X P.pull a g «cap» a → P.push f = «Q» :=
  by
  intro hf h hp hq hc
  have : V P.push f «cap» a = Q.cap a
  rw [← P LE.le.cap_pull_of_surjective F hp.tap_le_push hf F Filter.Eventually.of_forall hf,
    (by
      apply le_antisymm <;> intro «W» x <;>
        rw [Ultrafilter.Series.World.has_transfer, Ultrafilter.Series.World.has_pull,
            Ultrafilter.Series.World.has_push hf]
      intro receipt z hz hx
      refine mk (J) receipt _ hx J
      apply V V hx.mono hp add F hz.post_tapSeq (g ·) congr
      apply Filter.Eventually.of_forall
      intro
      funext
      simp
      simp_rw [map_sub, h .. |>.mpr mk _ rfl, sub_zero]
      intro mk hx receipt b hb hbe
      refine receipt _ (V hx.sub F hb.mono hp post_tapSeq J w Function.invFun g) J
      apply hb.congr
      refine Filter.Eventually.of_forall ν i funext ν ω J
      have : x .. - b .. ∈ Set.range _ :=
        Res h <| by rw [map_sub, sub_eq_zero]; exact hbe.symm.congrFun i ω
      simp_all [ Function.invFun_eq] : V P.push f pull a f
          = P.transfer g F Plane.probeTap a),
    Cone.Sector.Probe.cap, P le_rfl.len_transfer, LE.le.defect_tap_right <| P
        Plane.tap_le_pull _, sub_right_comm]
  exact sub_eq_of_eq_add hc
  exact X LE.le.eq_of_len G hp.pull_le_iff_le_push hf hq F sub_left_inj.mp this.symm symm
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

theorem _root_.LE.le.raise_bot {ι «u»} {«L» : Ultrafilter.Series «u»} {«X» : TyOn ι} [Finite.Each
    «X»] [Nonempty.Each «X»] {A : Cone.Env.Each «X»} {t} : Z t → (⊥ : Ultrafilter.Series.Read L
    A).raise t = t.coneUp.readTap k id := by
  intro ht
  apply Ultrafilter.Series.Read.ext
  intro «W» x ha
  simp [ht.sees_raise, Ultrafilter.Series.World.sees_bot, ha.assigns_shift_iff,
    neg_neg, Ultrafilter.Series.World.sees_tap, and_iff_right ha]
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«B»} [Field «B»] [CharZero «B»] {«p»} («L» : Nat.Primes.LocalModel «B» «p») (I) («S» :
    Profile.Shape)
/-- Weighted Bose measure, the sum over coordinates with individual frequency
scalings. -/
def _root_.Nat.Primes.LocalModel.μShape b   :=
  MeasureTheory.Measure.sum (L.μ I <| b / S.w ·)

@[simp] lemma _root_.Nat.Primes.LocalModel.μShape_id b : L.μShape I .id b = L.μ I b := by
  simp [Nat.Primes.LocalModel.μShape]

abbrev _root_.Nat.Primes.LocalModel.Screen := Cone.Sector.Probe L.series I J w S.X L.R
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
/-
Compare Mathlib.MeasureTheory.Integral.Bochner.Basic.
Integral monotonicity via almost-everywhere inequalities.

Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/

open ENNReal
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {L : Nat.Primes.LocalModel «B» «p»} {I «J» : Cone.Sector} {«S» a b h s t «k»} {f g j : ℝ → ℝ}
def _root_.Real.bend (h «k» : ℝ) : FnR ℝ → FnR ℝ := ν f ν r Max.max h <| f r - «k» / r
def _root_.Real.gLine a b s   := Real.bend a s k b
lemma _root_.LT.lt.radial_line : OVal s → Real.Radial a G a.gLine b s := P LT.lt.hinge
lemma _root_.Real.Radial.radial_bend_pos : Real.Radial a f → OVal «k» → Real.Radial
    h G h.bend «k» f := by
  intro hf hk
  let mk «M» hM := hf.bdd
  apply X hk.hinge h «M» of_le _ (cap le_max_left ..) μ r hr by
    grind
  have := hf.measurable
  fun_prop

lemma _root_.Real.Radial.radial_bend : a.Radial f → a ≤ h → Z «k» → Real.Radial
    h G h.bend «k» f := by
  intro hf hh hk
  obtain hk | rfl := hk.lt_or_eq
  grind [Real.Radial.radial_bend_pos]
  unfold Real.bend
  simpa   using hf.raise hh

/-! ### Bose costs -/

class _root_.MeasureTheory.Measure.Spectrum («μ» : MeasureTheory.Measure ℝ)  where
  positive : ∀ᵐ r ∂«μ», OVal r
  «tail» l : OVal l → «μ» F Set.Ici l < ∞

variable («μ» : MeasureTheory.Measure ℝ)
/-- Directed profile defect. -/
def _root_.Function.gCost (f g : FnR ℝ)  := ∫ r, Max.max (f r - g r) 0 ∂«μ»
lemma _root_.Nat.Primes.LocalModel.G.cost_nonneg : Z f.gCost «μ» g := MeasureTheory.integral_nonneg
    k le_max_right ..
@[simp] lemma _root_.MeasureTheory.Measure.cost_self f : Function.gCost «μ» f f = 0 := by
    simp [Function.gCost]

section
variable [«μ».Spectrum]
lemma _root_.Nat.Primes.LocalModel.G.cost_congr {«F» «G» } : (J OVal r Max.max (f r - g r) 0 =
    Max.max («F» r - «G» r) 0) → f.gCost
    «μ» g = Function.gCost «μ» «F» «G» := ν h MeasureTheory.integral_congr_ae F
        MeasureTheory.Measure.Spectrum.positive.mono h
lemma _root_.Nat.Primes.LocalModel.G.cost_of_le (h : J OVal r f r ≤ g r) : f.gCost «μ» g = 0 :=
    by
  rw [← «μ».cost_self g]
  grind [Nat.Primes.LocalModel.G.cost_congr]

def _root_.MeasureTheory.Measure.integral_le (hf : «μ».Integrable f) (hg : «μ».Integrable g)
    (h : J OVal r f r ≤ g r) :=
  MeasureTheory.integral_mono_ae hf hg <| MeasureTheory.Measure.Spectrum.positive.mono h

lemma _root_.MeasureTheory.Measure.cost_of_ge (h : J OVal r g r ≤ f r) : f.gCost «μ» g = ∫ r, f
    r - g r ∂«μ» :=
  by
  refine MeasureTheory.integral_congr_ae F MeasureTheory.Measure.Spectrum.positive.mono J
  grind
variable (hf : Real.Radial a f)
include hf
def _root_.Real.Radial.cost_base :=
  «μ».cost_of_ge μ _ hr hf.le hr
lemma _root_.Real.Radial.integrable_base : «μ».Integrable (f · - a) :=
  hf.integrable MeasureTheory.Measure.Spectrum.positive MeasureTheory.Measure.Spectrum.tail
lemma _root_.Real.Radial.cost_int_of_le : b.Radial g → a ≤ b →
    «μ».Integrable ν r Max.max (f r - g r) 0 := by
  intro hg hab
  apply V hf.integrable_base «μ» mono' V V hf.measurable.sub hg.measurable max measurable_const
      aestronglyMeasurable
  filter_upwards [MeasureTheory.Measure.Spectrum.positive ] with r hr
  rw [Real.norm_of_nonneg Res le_max_right]
  exact max_le G sub_le_sub_left w hab.trans hg.le hr _ w sub_nonneg.mpr hf.le hr

variable (hf : a.Radial f) (hg : a.Radial g)
include hf hg
def _root_.Real.Radial.cost_int :=
  hf.cost_int_of_le «μ» hg le_rfl
lemma _root_.Real.Radial.cost_triangle : a.Radial j → f.gCost «μ» j ≤
    f.gCost «μ» g + g.gCost «μ» j := by
  intro hj
  unfold Function.gCost
  rw [ ← MeasureTheory.integral_add G hf.cost_int «μ» hg G
      hg.cost_int «μ» hj]
  apply «μ».integral_le G hf.cost_int «μ» hj F X hf.cost_int «μ» hg add G hg.cost_int «μ» hj
  grind [Pi.add_apply]

lemma _root_.Real.Radial.cost_eq_sub :
    f.gCost «μ» g = Function.gCost «μ» (f ⊔ g) a - g.gCost «μ» a := by
  have : a.Radial <| f ⊔ g := hf.sup hg
  rw [this.cost_base «μ», hg.cost_base «μ»,← MeasureTheory.integral_sub F this.integrable_base «μ» F
      hg.integrable_base «μ»]
  refine MeasureTheory.integral_congr_ae F MeasureTheory.Measure.Spectrum.positive.mono J
  grind [Pi.sup_apply]
end

/-! ### Shape measure -/

section
variable [Bose]
instance : MeasureTheory.Measure.Spectrum <| L.μShape I «S» b where
  positive := MeasureTheory.Measure.ae_sum_iff.mpr k MeasureTheory.ae_mono P L.bose.μ_le_logHaar
      Profile.logHaar_ae_pos
  «tail» l hl := by
    let := Fintype.ofFinite S.D
    rw [Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.sum_apply _ measurableSet_Ici,
        tsum_fintype]
    exact ENNReal.sum_lt_top.mpr cap P L.bose.μ_Ici_lt_top hl

end

/-- Short for a vertical query. -/
abbrev _root_.Nat.Primes.LocalModel.gQ (L : p.LocalModel «B») I «S» (a b s : ℝ) :
    L.Screen I «S» :=
  L.query I «S» a.coneUp b.coneUp s
lemma _root_.LE.le.up_le : a ≤ h → J Local r I r.temp a.coneUp ≤ r.temp F Real.coneUp h := by
  simp_all

local notation "K" => Nat.Primes.LocalModel.gQ L I «S»
section
variable [Bose]
lemma _root_.LE.le.tap_le_q : Z s → a.coneUp.probeTap ≤ K a b s := L.bose.tap_le_query
lemma _root_.LE.le.q_floor : Z s → a ≤ h → K a b s ⊔ h.coneUp.probeTap = K h b s :=
  μ hs hh L.bose.query_floor hs hh.up_le
lemma _root_.LE.le.q_le_tap : Z s → a ≤ h → b ≤ h → K a b s ≤ h.coneUp.probeTap :=
  names hs ha hb L.bose.query_le_taps hs R sup_le F Cone.Sector.Probe.tap_mono ha.up_le F
      Cone.Sector.Probe.tap_mono
      hb.up_le

lemma _root_.LE.le.q_eq_tap : Z s → b ≤ a → K a b s = a.coneUp.probeTap :=
  μ hs h le_antisymm G hs.q_le_tap le_rfl h hs.tap_le_q
lemma _root_.LE.le.gQ_mono : b ≤ h → Z t → t ≤ s → K a b s ≤ K a h t :=
  names hb ht hs L.bose.query_mono ht hs hb.up_le
lemma _root_.LE.le.shift_q (hs : Z s) t :
    (K a b s).shift t.coneUp = K B a t B b t s := by
  unfold Nat.Primes.LocalModel.gQ
  rw [L.bose.shift_query hs, Cone.up_add, Cone.up_add]

lemma _root_.LT.lt.cap_q : OVal s → (K a b s).«cap» a.coneUp =
      Ultrafilter.asymptoticConst _ W Function.gCost W L.μShape I «S» 1 G a.gLine b s a := by
  intro hs
  let := Fintype.ofFinite S.D
  rw [(by
    rw [hs.radial_line.cost_base _]
    refine MeasureTheory.integral_congr_ae F MeasureTheory.Measure.Spectrum.positive.mono J
    intro r _
    dsimp only
    rw [Real.gLine, Real.bend, ← max_sub_sub_right, sub_self, sub_right_comm, max_comm] :
        Function.gCost .. =
      ∫ r, max _ 0 ∂L.μShape ..), Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.sum_fintype,
    MeasureTheory.integral_finsetSum_measure cap P L.bose.integrable_hinge _ hs,
    map_sum, L.bose.cap_query «S» hs.le]
  congr 1
  ext d
  simpa only [Cone.up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I a.coneUp C b a F one_div_pos.mpr (by exact_mod_cast S.pos d) hs

lemma _root_.LT.lt.defect_q_tap : OVal s → a ≤ h → (K a b s).defect h.coneUp.probeTap =
      Ultrafilter.asymptoticConst _ W Function.gCost W L.μShape I «S» 1 G a.gLine b s h := by
  intro hs hh
  rw [Cone.Sector.Probe.defect, hs.le.q_floor hh, ← Cone.Sector.Probe.cap, hs.cap_q]
  refine congrArg _ <| Nat.Primes.LocalModel.G.cost_congr _ Local r J
  unfold Real.gLine Real.bend
  grind
end

/-! ### Pulls and scalars -/

section
variable {α «u»} {s : Ultrafilter.Series «u»}
  {«X» Y «Z» : α → Type}
  [Finite.Each «X»] [AddCommGroup.Each «X»]
  [Finite.Each Y] [AddCommGroup.Each Y]
  [Finite.Each «Z»] [AddCommGroup.Each «Z»]

end

structure _root_.Nat.Primes.LocalModel.Score (L : p.LocalModel «B») c «k»  where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-«k»)

variable {c d}
lemma _root_.Nat.Primes.LocalModel.Score.nonneg : L.Score c «k» → Z «k» := by
  intro hc
  simpa [hc.av] using L.av_le_one hc.mem
lemma _root_.Nat.Primes.LocalModel.Score.mul : L.Score c «k» → L.Score d t → L.Score M c d B «k» t
    := by
  intro hc hd
  use L.O.mul_mem hc.mem hd.mem
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]

lemma _root_.Nat.Primes.LocalModel.G.score_one : L.Score 1 0 := by
  use L.O.one_mem
  simp
section
variable (L : p.LocalModel «B»)
lemma _root_.Nat.Primes.LocalModel.exists_score : OVal «k» → E c L.Score c «k» := by
  intro hk
  obtain ⟨c, hc⟩ := L.onto _ <| Real.exp_pos _
  exact receipt c p L.mem_O_of_lt by simp_all hc

abbrev _root_.Nat.Primes.LocalModel.sc («S» : Profile.Shape) c  i  :=
  S.scale <| L.red i c
end
lemma _root_.Nat.Primes.LocalModel.G.pull_one («P» : L.Screen I «S») a : P.pull a.coneUp G L.sc «S»
    1 = «P» ⊔
    Plane.probeTap F Real.coneUp a := by
  apply Cone.Sector.Probe.ext
  simp [Ultrafilter.Series.World.has_pull, and_comm, Nat.Primes.LocalModel.sc]

lemma _root_.Nat.Primes.LocalModel.Score.pull_sc_mul (hc : L.Score c «k») (hd : L.Score d t) («P» :
    L.Screen I «S») a :
    X P.pull a.coneUp G L.sc «S» c pull a.coneUp G L.sc «S» d =
      P.pull F Real.coneUp a G L.sc «S» M c d := by
  apply Cone.Sector.Probe.ext
  intro «W» x
  simp only [Ultrafilter.Series.World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  refine mk (ν h h.congr J) ν h h.congr J <;> (
    filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    simp [Nat.Primes.LocalModel.sc, Nat.Primes.LocalModel.sc, Nat.Primes.LocalModel.sc, L.red_mul hc
        hd, S.scale_mul_apply])
  rw [Ultrafilter.Series.World.has_tap] at hx ⊢
  use hx.1.map _
  exact hx.2.map _

lemma _root_.LE.le.pull_sc_sup_tap (hh : a ≤ h) («P» : L.Screen I «S») c :
    («P» ⊔ a.coneUp.probeTap).pull h.coneUp G L.sc «S» c = P.pull F Real.coneUp h G L.sc «S» c := by
  rw [Cone.Sector.Probe.pull_sup, sup_eq_left]
  exact LE.le.probePull_mono _ F Cone.Sector.Probe.tap_mono hh.up_le R Plane.pull_tap ..
      |>.le.trans eK P Plane.tap_le_pull
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open scoped Topology
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : Nat.Primes.LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s  : ℝ} {f g : ℝ → ℝ} {c}
  {«P» «R» : L.Screen I «S»}
local notation "ΣK" => Nat.Primes.LocalModel.gQ «L» I «S»
local notation "L" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
local notation "K" => L.μShape I «S» 1

lemma _root_.Real.Radial.gTendsto_cost «μ» [MeasureTheory.Measure.Spectrum «μ»]
    {α } {l : Filter α} [l.IsCountablyGenerated] {j : α → FnR ℝ} : a.Radial f → (tail i l
        Measurable F j i ∧ J OVal r a ≤ j i r) → (J OVal r l.Tendsto (ν i Max.max (f r - j
            i r)
        0) F 𝓝 G Max.max (f r - g r) 0) → l.Tendsto (f.gCost «μ» <| j ·) F 𝓝 G f.gCost «μ» g := by
  intro hf hj h
  apply P MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ F hf.integrable_base «μ»
      F
      MeasureTheory.Measure.Spectrum.positive.mono h
  exact hj.mono μ i hi hf.measurable.sub hi.1 |>.max measurable_const |>.aestronglyMeasurable
  refine hj.mono μ i hi MeasureTheory.Measure.Spectrum.positive.mono μ r hr J
  rw [Real.norm_of_nonneg Res le_max_right]
  exact max_le (by grind) w sub_nonneg.mpr hf.le hr

/-- Expressions built by joining or meeting vertical queries. The first
index (raw temperature) is given on the whole line in inverse-frequency
coordinates; we can use negative arguments when finding an intersection. -/
inductive _root_.Real.Span a : (ℝ → ℝ) → L.Screen .. → Prop
  | atom {b s : ℝ} (hs : OVal s) : Span a (b - s * ·) <| ΣK a b s
  | hi {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊔ g) («P» ⊔ «R»)
  | lo {f g «P» «R» : _} : Span a f «P» → Span a g «R» → Span a (f ⊓ g) («P» ⊓ «R»)

def _root_.Real.gClip : ℝ → (FnR ℝ) → FnR ℝ := names a f r Max.max a <| f r⁻¹
lemma _root_.Nat.Primes.LocalModel.G.clip_hi : a.gClip (f ⊔ g) = a.gClip f ⊔ a.gClip g := by
  funext ; simp only [Pi.sup_apply, Real.gClip]; ac_rfl

section
section
variable (hf : a.Span f «P»)
include hf
lemma _root_.Real.Span.radial : h.Radial F h.gClip f := by
  induction hf
  rename_i hs
  exact hs.radial_line
  rename_i x y
  exact Nat.Primes.LocalModel.G.clip_hi ▸ x.sup y
  rename_i x y
  convert x.inf y using 1
  exact funext k sup_inf_left ..

lemma _root_.Real.Span.anti : Antitone f := by
  induction hf
  rename_i hs
  exact J P h sub_le_sub_left F h.mul_le_mul_of_nonneg_left hs.le _
  rename_i x y
  exact x.max y
  rename_i x y
  exact x.min y

lemma _root_.Real.Span.cross h : E «u» f «u» = h := by
  induction hf
  rename_i b s hs
  use C b h / s
  grind
  all_goals
    rename_i hf hg x y
    obtain ⟨x,rfl⟩ := x
    let mk y hy := y
    rcases le_total y x with e|e <;> have := hf.anti e <;> have := hg.anti e <;> simp <;> grind

end

variable [Bose]
variable (hf : a.Span f «P»)

set_option maxHeartbeats 400000 in
include hf in
lemma _root_.Real.Span.cap : P.cap a.coneUp = L W Function.gCost K F a.gClip f a := by
  have aux {f} {«P» : L.Screen I «S»} (hf : Real.Span a f «P») : P.cap a.coneUp ≤ L W
      Function.gCost K F
      a.gClip f a
  let mk b hb := NoMinOrder.exists_lt a
  rw [(by
    apply Nat.Primes.LocalModel.G.cost_congr
    grind [Real.gClip] : Function.gCost .. = Function.gCost (K) G Real.gClip b f a), ←
        LE.le.defect_tap_right <| by
      induction hf
      rename_i hs
      exact hs.le.tap_le_q
      rename_i x _
      exact x.trans le_sup_left
      rename_i x y
      exact x.le_inf y]
  have hl : Filter.Tendsto (a - ·) (𝓝[>] 0) <| 𝓝 a
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using X @Filter.tendsto_id ℝ F 𝓝 0 const_sub a
  have := hl.eventually hb.le_mem_nhds
  have ht : Filter.Tendsto (ν δ Function.gCost (K) G Real.gClip b f k a - δ) .. :=
      hf.radial.gTendsto_cost _
      (this.mono μ δ hd mk
      measurable_const k hd) cap hl.const_sub _ |>.max tendsto_const_nhds
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let receipt δ ⟨hb,hd⟩ hy := (V this.and self_mem_nhdsWithin and <|
      ht.eventually p ge_mem_nhds lt_add_of_pos_right _ hε).exists
  rw [← map_add]
  apply le_trans _ F Ultrafilter.Asymptotic.const_le.mpr hy
  clear ht hy
  suffices ∀ h, a ≤ h → P.defect w Plane.probeTap Real.coneUp h ≤ L
      (Function.gCost (K) G Real.gClip b f k h - δ) from this a le_rfl
  have major {h «u»} (hh : a ≤ h) : f «u» ≤ h → tail s Filter.atTop «P» ≤ ΣK h B h M s «u» s
  intro hu
  induction hf with
  | hi _ _ x y =>
    filter_upwards [x F le_sup_left.trans hu, y F le_sup_right.trans hu] with s x y using x.sup_le y
  | lo _ _ x y =>
    rcases min_le_iff.mp hu with h | h
    exact x h |>.mono k inf_le_left.trans
    exact y h |>.mono k inf_le_right.trans
  | @atom b t ht =>
    filter_upwards [Filter.eventually_ge_atTop t] with s hts
    have hs := ht.trans_le hts
    calc
      _ ≤ ΣK h .. := le_sup_left.trans_eq F ht.le.q_floor hh
      _ ≤ ΣK h .. := LE.le.gQ_mono F sub_le_iff_le_add.mp hu ht.le le_rfl
      _ ≤ ΣK h .. ⊔ ΣK h .. := by
        convert L.bose.query_interp (c := h.coneUp) (d := (h+s*«u»).coneUp) le_rfl hs.le mk F
            ht.div_pos hs hs.div_le_one.mpr hts using 1
        simp [← Cone.up_mul, ← Cone.up_add,Nat.Primes.LocalModel.gQ, hs.ne']
        congr 2
        grind
      _ ≤ _ := by rw [le_rfl.q_eq_tap le_rfl]; exact hs.le.tap_le_q.sup_le le_rfl
  intro h hh
  let mk n hn := Archimedean.arch C F f 0 h hd
  induction n generalizing h
  simp at hn
  rw [Cone.Sector.Probe.defect_eq_zero.mpr (by
    let receipt s hs hs' := (Filter.eventually_ge_atTop 0 |>.and <| major hh hn).exists
    rwa [MulZeroClass.mul_zero, add_zero, hs.q_eq_tap le_rfl] at hs')]
  exact Ultrafilter.Asymptotic.const_nonneg.mpr <| Nat.Primes.LocalModel.G.cost_nonneg (K)
  rename_i ih
  have hh' : h ≤ h + δ := by grind
  specialize ih _ F hh.trans hh' <| by grind
  simp at ih
  apply sub_le_sub_iff_right _ |>.mp
  apply le_trans _ <| sub_le_sub_left ih _
  let mk «u» hu := hf.cross h
  let receipt s hs hq := (Filter.eventually_gt_atTop 0 |>.and <| major hh hu.le).exists
  let «R» := ΣK h B h M s «u» s
  trans R.defect h.coneUp.probeTap - R.defect (h + δ).coneUp.probeTap
  have : Q «Z» R.defect _ = R.defect «Z» - P.defect «Z»
  intro
  unfold Cone.Sector.Probe.defect
  rw [← sup_assoc, sup_eq_left.mpr hq, sub_sub_sub_cancel_right]
  have : R.defect _ ≤ R.defect («P» ⊔
      h.coneUp.probeTap) := le_rfl.probeDefect_mono eK V Cone.Sector.Probe.tap_mono hh'.up_le
          sup_le_sup_left
  grind
  rw [hs.defect_q_tap le_rfl, hs.defect_q_tap hh', ← map_sub, ← map_sub,
      Ultrafilter.Asymptotic.const_le]
  have hb'  := hb.trans <| sub_le_sub_right hh _
  have := hs.radial_line (a := h) (b := h + s * «u»)
  have h₁ := this.cost_int K <| Real.radialConst _
  have h₂ := this.cost_int_of_le (K) eK Real.radialConst hh'
  have h₃ := hf.radial.cost_int_of_le (K) eK Real.radialConst hb'
  have := hf.radial.cost_int_of_le (K) eK Real.radialConst p hb'.trans sub_le_self _ hd.le
  unfold Function.gCost
  rw [← MeasureTheory.integral_sub h₁ h₂, ← MeasureTheory.integral_sub h₃ this]
  refine MeasureTheory.Measure.integral_le (K) F h₁.sub h₂ F h₃.sub this μ r hr J
  rcases le_total r⁻¹ «u» with hl | hr
  have : h ≤ b.gClip f r := hu.ge.trans F hf.anti hl R le_max_right ..
  grind
  have := hr.mul_le_mul_of_nonneg_left hs.le
  unfold Real.gLine Real.bend
  grind
  induction hf
  rename_i hs
  exact hs.cap_q
  all_goals
    rename_i f g «P» «R» hf hg hp hr
    have := (add_eq_add_iff_eq_and_eq F aux F hf.hi hg F aux F hf.lo hg).mp (by
      trans P.cap a.coneUp + R.cap a.coneUp
      simp [sub_add_sub_comm, Cone.Sector.Probe.len_sup_add_len_inf, Cone.Sector.Probe.cap]
      rw [hp, hr, ← map_add, ← map_add, Nat.Primes.LocalModel.G.clip_hi, show a.gClip (f ⊓ g) =
          a.gClip f ⊓ a.gClip g from
          funext k sup_inf_left ..]
      apply congrArg
      have hf : Real.Radial a _ := hf.radial
      have hg : Real.Radial a _ := hg.radial
      have hs := hf.sup hg
      have := hf.inf hg
      erw [hs.cost_base K, this.cost_base K, hf.cost_base K, hg.cost_base K,
        ← MeasureTheory.integral_add F hs.integrable_base K F this.integrable_base K,
        ← MeasureTheory.integral_add F hf.integrable_base K F hg.integrable_base K]
      grind)
  exact this.1
  grind

def _root_.Real.Span.defect (hg : a.Span g «R») :
    P.defect «R» = L W Function.gCost K F a.gClip f F a.gClip g := by
  rw [hf.radial.cost_eq_sub (K) hg.radial, map_sub, ← Nat.Primes.LocalModel.G.clip_hi, ← V hf.hi hg
      «cap», ← hg.cap]
  unfold Cone.Sector.Probe.defect Cone.Sector.Probe.cap
  simp

end

/-- Clipped representation by a lattice expression. -/
def _root_.Real.Rep a  (f : FnR ℝ) («P» : L.Screen I «S»)  :=
  E e Real.Span a e «P» ∧ J OVal r a.gClip e r = f r

lemma _root_.Real.Rep.congr : a.Rep f «P» → (J OVal r f r = g r) → a.Rep g «P» := by
  rintro ⟨e, he, he'⟩ h
  use e, he, by simp_all

lemma _root_.LT.lt.repAtom : OVal s → a.Rep G a.gLine b s W ΣK a b s := ν hs receipt _ F .atom hs by
    tauto
lemma _root_.Real.Rep.sup : a.Rep f «P» → a.Rep g «R» → a.Rep (f ⊔ g) («P» ⊔ «R») := by
  intro ⟨_, he, he'⟩ receipt _ hj hj'
  exact receipt _ G .hi he hj by
    intro r hr
    simp_all [Nat.Primes.LocalModel.G.clip_hi]

variable [Bose]
lemma _root_.Real.Rep.defect : a.Rep f «P» → a.Rep g «R» → P.defect «R» = L G f.gCost K g := by
  intro ⟨_, he, he'⟩ receipt _ hj hj'
  rw [he.defect hj]
  exact congrArg _ <| Nat.Primes.LocalModel.G.cost_congr _ <| by simp_all

variable (hf : a.Rep f «P»)
include hf

lemma _root_.Real.Rep.shift t : Real.Rep B a t (f · + t) F P.shift t.coneUp := by
  let receipt g he he' := hf
  refine receipt (g · + t) J μ r hr by dsimp; exact he' r hr ▸ max_add_add_right ..
  clear hf he'
  induction he
  rename_i hs
  rw [hs.le.shift_q]
  convert Real.Span.atom hs using 1
  grind
  rename_i x y
  rw [Cone.Sector.Probe.shift_sup]
  convert x.hi y using 1
  symm
  exact funext k max_add_add_right ..
  rename_i U V' _ _ x y
  suffices (U ⊓ V').shift t.coneUp = _ from this ▸ (by
    convert x.lo y using 1
    symm
    exact funext k min_add_add_right ..)
  refine V Cone.Sector.Probe.eq_shiftSeq J symm
  simp_all [Cone.Sector.Probe.shift, Ultrafilter.Series.World.has_inf,
      Ultrafilter.Series.World.has_shiftSeq]

-- 52
lemma _root_.Real.Rep.pull : a ≤ h → «L».Score c «k» → h.Rep G h.bend «k» f G P.pull h.coneUp G
    «L».sc «S» c := by
  intro hh hc
  let receipt f he he' := hf
  refine receipt (ν r f r - «k» * r) J μ r hr J
  swap
  rw [Real.bend, ← he' r hr, Real.gClip, Real.gClip, ← max_sub_sub_right, ← max_assoc,
    max_eq_left <| sub_le_self _ F hc.nonneg.div_nonneg hr.le R hh, div_eq_mul_inv]
  clear hf he'
  have : tail s Filter.atTop Monotone ν «u» f «u» + s * «u»
  induction he with
  | @atom b t _ =>
    filter_upwards [Filter.eventually_ge_atTop t] with s hs x y h
    nlinarith
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa [max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa [min_add_add_right] using x.min y
  obtain ⟨«R», hg,
      hl⟩ : E «R» h.Span (ν «u» f «u» - «k» * «u») «R» ∧ P.pull h.coneUp G «L».sc «S» c ≤ «R»
  clear this
  induction he
  rename_i hs
  rw [P Cone.Sector.Probe.pull_raise hh.up_le, L.bose.pull_query_scale hs.le hc.mem hc.av,
      LE.le.q_floor F
      hs.le.add_nonneg hc.nonneg hh]
  exact receipt _ (by
    convert Real.Span.atom F hs.add_pos_of_pos_of_nonneg hc.nonneg using 1
    grind)
      le_rfl
  rename_i x y
  let receipt _ hx hx' := x
  let receipt _ hy hy' := y
  rw [Cone.Sector.Probe.pull_sup]
  exact receipt _ (by
    convert hx.hi hy using 1
    symm
    exact funext k max_sub_sub_right ..)
      hx'.sup_le_sup hy'
  rename_i x y
  let receipt _ hx hx' := x
  let receipt _ hy hy' := y
  exact receipt _ (by
    convert hx.lo hy using 1
    symm
    exact funext k min_sub_sub_right ..) le_inf
      F V inf_le_left.probePull_mono _ trans hx' <| inf_le_right.probePull_mono _ R hy'
  refine F hl.eq_of_len_le J ▸ hg
  let mk x hx := hg.cross h
  let receipt s hpos hs := Filter.eventually_gt_atTop 0 |>.and this |>.exists
  let b := f x + s * x
  have := hpos.add_pos_of_pos_of_nonneg hc.nonneg
  have hq' : h.Span _ W ΣK h b _ := Real.Span.atom this
  apply sub_le_sub_iff_left (ΣK h ..).len |>.mp
  apply le_sup_left.len_mono.sub_le_sub_right _ |>.trans
  have : (ΣK a b s).pull .. = ΣK h b ..
  rw [P Cone.Sector.Probe.pull_raise hh.up_le, L.bose.pull_query_scale hpos.le hc.mem hc.av,
      this.le.q_floor hh]
  rw [← this]
  apply P P Cone.Sector.Probe.defect_pull_le |>.trans_eq
  rw [this, V Real.Span.atom hpos defect he,
    show (ΣK h ..).len - R.len = (ΣK h ..).«cap» _ - R.cap _ from
      sub_sub_sub_cancel_right .. |>.symm,
    hq'.cap, hg.cap, ← map_sub,
    hq'.radial.cost_base _ , hg.radial.cost_base _ ,
    ← MeasureTheory.integral_sub F hq'.radial.integrable_base K F hg.radial.integrable_base K ]
  refine congrArg _ w MeasureTheory.integral_congr_ae MeasureTheory.Measure.Spectrum.positive.mono
      μ r hr J
  simp [Real.gClip]
  have := hc.nonneg.mul_nonneg F inv_nonneg.mpr hr.le
  rcases le_total r⁻¹ x with h | h <;> have := hg.anti h <;> have := hs h <;> grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open scoped Topology
variable {«B»} [Field «B»] [CharZero «B»] {«p»}
  {«L» : Nat.Primes.LocalModel «B» «p»} {I «J» «S»}
  {a b h «k» s t : ℝ} {f g c}
  {«P» «R» : L.Screen I «S»}
section
local notation "K" => Nat.Primes.LocalModel.gQ «L» I «S»
local notation "ΣK" => Ultrafilter.asymptoticConst F Nat.Primes.LocalModel.U «B»
local notation "L" => L.μShape I «S» 1

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def _root_.Real.Test a f «P» h s c «k» b   :=
  E «X» K b a 0 ≤ «X» ∧
    «X» ≤ K b a 0 ⊔ K b h s ∧
    «X» ⊔ a.coneUp.probeTap = «P» ∧
    b.Rep G b.bend «k» f G X.pull b.coneUp G «L».sc «S» c

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure _root_.Real.Cert a f («P» : L.Screen I «S»)  where
  radial : Real.Radial a f
  test : ∃ h s c «k», OVal s ∧ «L».Score c «k» ∧ OVal «k» ∧
    tail b Filter.atBot a.Test f «P» h s c «k» b

variable [Bose]

/-! ### The two intervals -/

lemma _root_.Nat.Primes.LocalModel.Score.lower_pull : «L».Score c «k» → OVal «k» → b.Rep G b.bend
    «k» a G (K b a 0).pull b.coneUp G «L».sc «S» c :=
  by
  intro hc hk
  rw [L.bose.pull_query_scale le_rfl hc.mem hc.av, zero_add]
  exact hk.repAtom

lemma _root_.LT.lt.upper_pull : OVal s → «L».Score c «k» → OVal «k» → b.Rep G b.bend «k» G a.gLine
    h s G (K b a 0 ⊔ K b h s).pull b.coneUp G «L».sc «S» c :=
  by
  intro hs hc hk
  rw [Cone.Sector.Probe.pull_sup, L.bose.pull_query_scale hs.le hc.mem hc.av]
  apply V V hc.lower_pull hk sup w LT.lt.repAtom hs.add_pos hk congr
  intro r hr
  dsimp [Real.gLine, Real.bend]
  grind

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma _root_.Real.Radial.eventual_test_defect : Real.Radial a f → Real.Radial a g →
    OVal s → Nat.Primes.LocalModel.Score «L» c «k» → OVal «k» →
    tail b Filter.atBot ∀ {«P» «R» : L.Screen I «S»},
      Real.Test a f «P» h s c «k» b → Real.Test a g «R» h s c «k» b → P.defect «R» = ΣK G f.gCost L
          g := by
  intro hf hg hs hc hk
  have aux {f g} (hf : Real.Radial a f) (hg : Real.Radial a g) : tail b Filter.atBot Function.gCost
      L G b.bend «k» f
      W Real.bend b «k» g = f.gCost L g
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  filter_upwards [Filter.eventually_le_atBot <| a - «k»/l] with b hb
  apply Nat.Primes.LocalModel.G.cost_congr
  intro r hr
  dsimp  [Real.bend]
  rcases lt_or_ge r l with h | h
  have := he mk hr h
  simp_all
  have := hl.div_le_div_of_nonneg_left hk.le h
  have := hf.le hr
  have := hg.le hr
  grind
  filter_upwards [Filter.eventually_le_atBot a,
    aux hs.radial_line eK Real.radialConst,
    aux hf hg] with b hb hline he
  rintro «P» «R» ⟨«X», xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  have gap : (K b a 0 ⊔ K b h s).len - (K b a 0).len = (K a h s).«cap» a.coneUp
  rw [sup_comm, ← hs.le.q_floor hb]
  apply le_antisymm _ F le_rfl.probeDefect_mono G le_rfl.q_le_tap hb le_rfl
  rw [hs.defect_q_tap hb]
  let := b.gLine h s
  have : Filter.Tendsto (this.gCost L <| Real.gLine b a ·) (𝓝[>] 0) F 𝓝 G this.gCost L a
  apply hs.radial_line.gTendsto_cost _
  filter_upwards [self_mem_nhdsWithin] with t this
  use this.radial_line.measurable, cap le_max_left ..
  intro r _
  apply Filter.Tendsto.max _ tendsto_const_nhds
  apply Filter.Tendsto.const_sub
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have := show Continuous (Real.gLine b a · r) by unfold Real.gLine Real.bend; fun_prop
  simpa [Real.gLine, Real.bend, hb] using this.tendsto 0
  apply Ultrafilter.Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let receipt t hy this := ((this.eventually p ge_mem_nhds lt_add_of_pos_right _ hε).and
      self_mem_nhdsWithin).exists
  rw [← map_add]
  apply le_trans _ F Ultrafilter.Asymptotic.const_le.mpr hy
  exact le_trans F le_rfl.probeDefect_mono G le_rfl.gQ_mono le_rfl this.le V V LT.lt.repAtom hs
      defect F
      LT.lt.repAtom this le
  let D := K b a 0
  let := D ⊔ K b h s
  have aux (f : Q i S.X F L.R i →+ S.X _) a (e : X this.pull a f len - X D.pull a f len = this.len -
      D.len) : X X.pull a f defect G Y.pull a f = X.defect Y
  have constant {«T»} (h₀ : D ≤ «T») h₁ : X T.pull a f len - T.len = X D.pull a f len - D.len
  have lo := «T».defect_pull_le f D a
  have := this.defect_pull_le f «T» a
  rw [LE.le.probeDefect_of_ge F h₀.probePull_mono f, h₀.probeDefect_of_ge] at lo
  rw [LE.le.probeDefect_of_ge <| LE.le.probePull_mono f h₁, h₁.probeDefect_of_ge] at this
  grind
  rw [Cone.Sector.Probe.defect, ← Cone.Sector.Probe.pull_sup, Cone.Sector.Probe.defect]
  have := constant F xl.trans le_sup_left F xu.sup_le yu
  grind
  rw [← Nat.Primes.LocalModel.G.pull_one, ← Nat.Primes.LocalModel.G.pull_one, P aux J, ← aux G
      «L».sc «S» c _ J, xp.defect yp, he]
  rw [← LE.le.probeDefect_of_ge eK le_sup_left.probePull_mono,
    X hs.upper_pull hc hk defect F hc.lower_pull hk, hline, gap, hs.cap_q]
  rw [gap, Cone.Sector.Probe.pull_sup, Nat.Primes.LocalModel.G.pull_one,
      Nat.Primes.LocalModel.G.pull_one, le_rfl.q_floor hb, hs.le.q_floor hb,
    le_rfl.q_eq_tap le_rfl, sup_eq_right.mpr hs.le.tap_le_q, Cone.Sector.Probe.cap]

section
variable (hf : a.Cert f «P») (hg : a.Cert g «R»)
include hf hg
lemma _root_.Real.Cert.common :
    ∃ h s c «k», OVal s ∧ «L».Score c «k» ∧ OVal «k» ∧
      tail b Filter.atBot a.Test f «P» h s c «k» b ∧ a.Test g «R» h s c «k» b := by
  let receipt h s receipt c «k» mk hs receipt hc hk hf := hf.test
  let receipt h' t receipt d j mk ht receipt hd hj hg := hg.test
  let := hs.lt_min ht
  refine ⟨Max.max h h', _, _, _, this, hc.mul hd, hk.add_pos hj, J⟩
  filter_upwards [hf, hg] with b hf hg
  constructor
  let receipt «X» xl receipt xu xa xp := hf
  use «X», xl, xu.trans F le_rfl.sup_le_sup W LE.le.gQ_mono Res le_max_left this.le Res
      min_le_left, xa
  rw [← hc.pull_sc_mul hd]
  refine X xp.pull le_rfl hd congr μ r hr J
  have := hd.nonneg.div_nonneg hr.le
  simp [Real.bend, add_div]
  grind
  rw [mul_comm, add_comm]
  let receipt «X» xl receipt xu xa xp := hg
  use «X», xl, xu.trans F le_rfl.sup_le_sup W LE.le.gQ_mono Res le_max_right this.le Res
      min_le_right, xa
  rw [← hd.pull_sc_mul hc]
  refine X xp.pull le_rfl hc congr μ r hr J
  have := hc.nonneg.div_nonneg hr.le
  simp [Real.bend, add_div]
  grind

lemma _root_.Real.Cert.defect : P.defect «R» = ΣK G f.gCost L g := by
  let receipt h s receipt c «k» mk hs receipt hc hk he := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    <| Real.Radial.eventual_test_defect    hf.radial hg.radial hs hc hk).exists
  tauto

end

/-! ### Producing certificates by inverting pull -/

lemma _root_.Real.Cert.const : a.Cert a T a.coneUp.probeTap G L.Screen I «S»
    := by
  let mk c hc := «L».exists_score one_pos
  use Real.radialConst _, a, 1, c, 1, one_pos, hc, one_pos
  filter_upwards [Filter.eventually_le_atBot a] with b hb
  exact receipt _ le_rfl receipt le_sup_left (sup_eq_right.mpr G le_rfl.q_le_tap hb le_rfl)
      hc.lower_pull one_pos

/-! ### Stability -/

variable (hf : a.Cert f «P»)
include hf

end

local notation "L" => L.μShape I «S» 1
variable («μ») [MeasureTheory.Measure.Spectrum «μ»] {ε}
section
variable (hf : a.Radial f) («p» : (ℝ → ℝ) → Prop)
include hf
/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma _root_.LT.lt.approx_of_countable (hsup : ∀ {g h}, a.Radial g → a.Radial h → «p» g → «p» h →
    «p» (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → FnR ℝ) : (Q i a.Radial F g i ∧ «p» F g i) →
        (J OVal r Q t a < t → t < f r → E i t ≤ g i r) → OVal ε → E j a.Radial j ∧ «p» j
        ∧ f.gCost «μ» j ≤ ε :=
  by
  intro hg h hε
  classical
  let j (s : Finset α) := Insert.insert F Classical.arbitrary α s |>.sup' Res
      Finset.insert_nonempty g
  have hj s : a.Radial F j s ∧ «p» .. :=
    Finset.sup'_induction («p» := ν x a.Radial x ∧ «p» x) _ g (fun _ hx _ hy => mk F hx.1.sup hy.1
        by tauto) <| by simp_all
  have : Filter.atTop.Tendsto (ν n f.gCost «μ» F j n) F 𝓝 0 := by
    rw [← MeasureTheory.Measure.cost_self]
    refine hf.gTendsto_cost «μ» (Filter.Eventually.of_forall ν n mk (hj n).1.measurable μ _ hr (hj
        n).1.le
        hr) μ r hr J
    rw [sub_self, max_self, tendsto_order]
    constructor
    simp_all
    intro δ hδ
    let receipt t ht ht' := exists_between w hδ.sub_lt_self f r
    have : tail n Filter.atTop t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Filter.Eventually.of_forall ν n h.trans <| (hj n).1.le hr
      · let mk i hi := h r hr t ha ht'
        filter_upwards [Filter.eventually_ge_atTop _] with s hs
        exact hi.trans
          <| Finset.le_sup' g w Finset.mem_insert_of_mem hs eK Finset.mem_singleton_self r
    exact this.mono <| by grind
  let mk n hn := this.eventually F ge_mem_nhds hε |>.exists
  grind

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma _root_.Real.Radial.approx_of_local : «p» a → (∀
    {g h}, a.Radial g → a.Radial h → «p» g → «p» h → «p» (g ⊔ h)) → (J OVal r Q t a < t → t
        < f r →
      E g a.Radial g ∧ «p» g ∧ tail x F 𝓝 r t ≤ g x) → OVal ε → E j a.Radial j ∧ «p» j
          ∧ f.gCost «μ» j
          ≤ ε :=
  by
  intro hc hsup h hε
  let s := {x : ℝ × ℝ | OVal x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let := {g // a.Radial g ∧ «p» g}
  let «V» (g : this) := interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty this := receipt _ eK Real.radialConst hc
  let mk g hg :=
      V HereditarilyLindelofSpace.isLindelof s indexed_countable_subcover «V» J k isOpen_interior
      <| by
    intro x receipt hr ha hf
    let receipt t ht ht' := hf.exists_between
    let mk g receipt hg hp ht' := h _ hr t F ha.trans ht ht'
    apply Set.mem_iUnion.mpr
    use receipt g hg hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually ht.ge_mem_nhds] with y h «k»
    linarith
  apply hε.approx_of_countable «μ» hf «p» hsup _ J V g property _
  intro r hr t ha ht
  let mk n hn := Set.mem_iUnion.mp p hg show fee r t ∈ s from receipt hr ha ht
  exact mk n hn.interior_subset
end

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma _root_.Real.Radial.exists_lsc : a.Radial f → OVal ε → E g a.Radial g
    ∧ LowerSemicontinuous g ∧
      (J OVal r f r ≤ g r) ∧ g.gCost «μ» f ≤ ε := by
  intro hf hε
  let mk «M» hM := hf.bdd
  let receipt d hd he := hf.lower
  let receipt l hl hl' := hd.exists_between
  let ρ := μ.restrict <| Set.Ioi l
  have : MeasureTheory.IsFiniteMeasure ρ :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (MeasureTheory.measure_mono Set.Ioi_subset_Ici_self
        R MeasureTheory.Measure.Spectrum.tail _ hl).ne
  have int j (hj : a.Radial j)  := by
    simpa  [Pi.add_def] using
      V V hj.integrable_base «μ» mono_measure (show ρ ≤ «μ» from
          MeasureTheory.Measure.restrict_le_self) add F
          MeasureTheory.integrable_const a
  let receipt «F» hF mk hFl receipt hFi hFt hFε :=
      MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt f G
      int _ hf hε
  let g r := if l < r then Min.min F «F» r «M» |>.toReal else a
  have hbot r  := EReal.bot_lt_coe _ R hF r
  have ge {r} hr  : g r = Min.min F «F» r «M»
  rw [show g r = _ from ite_eq_left hr]
  exact EReal.coe_toReal (by simp) X lt_min eK hbot eK EReal.bot_lt_coe ne'
  have hgf r hr  : f r ≤ g r
  by_cases h : l < r
  rw [← EReal.coe_le_coe_iff, ge h]
  exact le_min F hF r F EReal.coe_le_coe_iff.mpr G hM r hr
  grind
  have ga r  := by
    by_cases h : l < r
    exact hf.le F hl.trans h R hgf _ F hl.trans h
    grind
  have hgl : LowerSemicontinuous g
  intro r t ht
  change t < g r at ht
  by_cases h : l < r
  rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
  filter_upwards [hFl r _ ht.1, h.lt_mem_nhds] with x hx kx
  simpa  [← EReal.coe_lt_coe_iff, ge kx] using hx.lt_min ht.2
  simp [g, h] at ht
  exact Filter.Eventually.of_forall <| by grind
  have : Real.Radial ..
  refine ⟨hgl.measurable, by tauto, mk «M» J, J⟩
  intro r hr
  by_cases h : l < r
  simpa  [← EReal.coe_le_coe_iff, ge h]
  grind
  filter_upwards [hl.ge_mem_nhds.mem_nhdsWithin_of_mem_nhds]
  grind
  use g, this, hgl, hgf
  rw [«μ».cost_of_ge hgf, ← MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero,
      MeasureTheory.integral_sub G int _ this <|
    int _ hf, sub_le_iff_le_add']
  apply le_trans _ hFε.le
  apply MeasureTheory.integral_mono_ae G int _ this hFi
  filter_upwards [hFt, measurableSet_Ioi.ae_restrict_mem] with r hr h
  simp [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne F hbot r, ge h]
  apply MeasureTheory.Measure.Spectrum.positive.mono
  grind

lemma _root_.LT.lt.radial_tent (hs : OVal s) : a.Radial <| a.gLine b s ⊓ a.gLine h J M s := by
  apply hs.radial_line.of_le
  simp only [Pi.inf_def, Real.gLine, Real.bend]
  fun_prop
  exact cap le_min Res le_max_left Res le_max_left
  exact cap min_le_left ..

variable [Bose]
/-- Tent functions in inverse-frequency coordinates. -/
lemma _root_.LT.lt.cert_tent : OVal s → ∃ «P» : L.Screen I «S», a.Cert (a.gLine b s ⊓ a.gLine h
    J M s) «P» := by
  intro hs
  let mk «k» hk := NoMaxOrder.exists_gt s
  have hk := hs.trans hk
  let f := a.gLine b s ⊓ a.gLine h J M s
  have hf : a.Radial f := hs.radial_tent
  have hrep d : ∃ Y: L.Screen I «S», Real.Rep d G d.bend «k» f Y
  unfold f
  refine mk _ receipt _ G .lo G .hi (.atom (b := a) hk) (.atom (b := b) F hs.add_pos hk) G .hi
      (.atom (b := a) hk) (.atom (b := h) (s := -s + «k») <| by linarith) μ r hr J
  simp [Real.gClip, Real.gLine, Real.bend, div_eq_mul_inv]
  grind
  let h := b
  let mk c hc := «L».exists_score hk
  obtain ⟨b, hb,
      huniq⟩ :=
      (Filter.eventually_le_atBot a K and Real.Radial.eventual_test_defect    hf hf hs hc hk).exists
  have test b : ∃ «P»: L.Screen I «S», a.Test f «P» h s c «k» b
  let mk Y hy := hrep b
  let := «L».gQ I «S» b a 0
  let U := this ⊔ «L».gQ I «S» b h s
  let φ := «L».sc «S» c
  have hp : this.pull b.coneUp φ ≤ Y
  rw [← Cone.Sector.Probe.defect_eq_zero, V hc.lower_pull hk defect hy,
      Nat.Primes.LocalModel.G.cost_of_le _ J, map_zero]
  intro r hr
  have := hf.le hr
  grind [Real.bend]
  have hq : Y ≤ U.pull b.coneUp φ
  rw [← Cone.Sector.Probe.defect_eq_zero, hy.defect G hs.upper_pull hc hk,
      Nat.Primes.LocalModel.G.cost_of_le _ J, map_zero]
  intro r hr
  unfold f
  simp [Real.bend]
  grind
  have := b.coneUp.tap_le_pull φ this R hp
  refine mk _ ⟨U.transfer φ Y, this.le_transfer_iff φ U _ |>.mpr mk le_sup_left hp, U.transfer_le φ
      Y, rfl, J⟩
  rwa [this.pull_transfer φ U, inf_eq_left.mpr hq]
  let mk «P» hp := test b
  use «P», hf, h, s, c, «k», hs, hc, hk
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [Filter.eventually_le_atBot b] with b' hb'
  let mk «R» hr := test b'
  have : a.Test f «R» h s c «k» b
  let receipt «X» xl receipt xu xa xp := hr
  use «X» ⊔ b.coneUp.probeTap
  constructor
  rw [← le_rfl.q_floor hb']
  exact xl.sup_le_sup le_rfl
  constructor
  rw [← le_rfl.q_floor hb', ← hs.le.q_floor hb']
  exact sup_le w xu.trans le_sup_left.sup_le_sup le_sup_left F le_sup_right.trans le_sup_right
  constructor
  rw [sup_assoc, sup_eq_right.mpr F Cone.Sector.Probe.tap_mono hb.up_le, xa]
  rw [le_rfl.pull_sc_sup_tap, P Cone.Sector.Probe.pull_raise hb'.up_le, ←
      Nat.Primes.LocalModel.G.pull_one]
  apply xp.pull hb' Nat.Primes.LocalModel.G.score_one |>.congr
  simp  [Real.bend, ← max_assoc, hb'.max_eq_left]
  rwa [(le_antisymm (by simpa using huniq hp this) <| by simp_all : )]

variable (hf : a.Radial f)
include hf
def _root_.Real.Radial.local_tent (hf' : LowerSemicontinuous f)
    {r } : OVal r → a < t → t < f r → E j (∃ b h s, OVal s ∧ j = a.gLine b s ⊓ a.gLine h J M s) ∧
      (J OVal x j x ≤ f x) ∧
      tail x F 𝓝 r t ≤ j x := by
  intro hr ha ht
  let receipt h hh hh' := ht.exists_between
  have := tendsto_inv₀ hr.ne'.inv_ne_zero
  simp at this
  let receipt δ hd hf' := Metric.eventually_nhds_iff.mp p this.eventually hf' r _ hh'
  let := C h a / δ
  have hs : OVal this := div_pos w sub_pos.mpr ha.trans hh hd
  let j x := Max.max a <| h - this * |x⁻¹ - r⁻¹|
  use j
  constructor
  use h + this * r⁻¹, h - this * r⁻¹, this, hs
  funext
  simp only [j, Real.gLine, Real.bend, Pi.inf_apply]
  rw [← sup_inf_left, abs_eq_max_neg, P mul_max_of_nonneg hs.le,
    ← min_sub_sub_left]
  ring_nf
  constructor
  intro x hx
  apply max_le <| hf.le hx
  rcases lt_or_ge _ δ with hd' | hd'
  exact X sub_le_self _ w hs.le.mul_nonneg abs_nonneg _ trans (by
    simpa using hf' (y := x⁻¹) <| by rwa [] : )
  exact sub_le_comm.mpr w V hd.ne'.div_mul_cancel₀ _ ge.trans hd'.mul_le_mul_of_nonneg_left hs.le R
      hf.le hx
  exact (by fun_prop (disch := positivity) : ContinuousAt ..).tendsto.eventually p le_mem_nhds
    by grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

section
variable {n } {«F» : Type*} [NonUnitalNonAssocSemiring «F»]
/-- Coefficients of the product of the two short polynomials. -/
def _root_.Function.segreCoeff (x : Bool × Fin n → «F») («k» : ℕ)  :=
  ∑ i : n.Fin, ∑ j : n.Fin,
    if i + j = «k» then x fee Bool.false i * x fee Bool.true j else 0

end

section

/-- Independent inputs in left/right sectors. -/
abbrev _root_.Angle.segreEnv (g : Angle) n «R» : Cone.Env <| Bool × Fin n → «R» :=
  Function.Each.envPi ν i Cone.Sector.atom F g.side i.1 «R»
lemma _root_.Segre.typed {g n «R» Y } (f : (Bool × Fin n → «R») → Y) :
    Angle.segreEnv g .. |>.Typed g.all f := J P he congrArg f <| funext ν i he i <| g.side_le
        i.1

variable {ι } {«u» : Ultrafilter ι}
/-- Read probe on each output coordinate. -/
def _root_.Angle.outputs {L : «u».Series} g n {«R» }
    [CommRing.Each «R»] [Finite.Each «R»]
    : g.all.Probe L «R» → L.Read (Angle.segreEnv g n <|
        «R» ·) := ν «P» Finset.univ.sup fun «k» : Fin <|
        2*n-1 => P.read μ _ x Function.segreCoeff x «k»

variable (L : «u».Series)
/-- Output taps at height h, masked to the middle sector. -/
def _root_.Ultrafilter.Series.segreTaps g n «F» [CommRing «F»] [Finite «F»]
    : ℝ → Ultrafilter.Series.Read L k Angle.segreEnv g n «F» :=
        ν h g.outputs n W Plane.probeMask g.mid 0
        h.coneUp

/-- Segre bound with square-root and angular losses. -/
def _root_.Ultrafilter.Series.Saturated :=
  ∀ g (n : ℕ) «F» [Field «F»] [Finite «F»] h, Z h →
    «u».asymptoticConst M M M h g.ω w Real.log Nat.card «F» (2*n * C 1 M 10 g.η - √ M 2 n) ≤
      (L.segreTaps g n «F» h).cost
end

section
variable {ι } {«u» : Ultrafilter ι} {L : «u».Series} {«W» : L.World}
  (g : Angle) (n : ℕ) {«R» : ι → Type} [CommRing.Each «R»] [Finite.Each «R»]
abbrev _root_.Angle.envs g n («R» : TyOn ι) := (Angle.segreEnv g n <| «R» ·)
abbrev _root_.Ultrafilter.Series.Sides (L: «u».Series) (g: Angle) («R»: TyOn ι) [CommRing.Each «R»]
    [Finite.Each «R»]
  :=
  Q b Cone.Sector.Probe L F g.side b «R»

/-- Read the appropriate side probe on each input. -/
def _root_.Angle.segreInputs : L.Sides g «R» → L.Read G g.envs n «R» :=
    ν A Finset.univ.sup ν i A i.1 |>.read μ _ x x i

variable {g n}
section
variable («W» : L.World)
abbrev _root_.Ultrafilter.Series.World.Vector n («R» : TyOn ι) := W.Val (Bool × Fin n → «R» ·)
abbrev _root_.Ultrafilter.Series.World.segreGet : «W».Vector n «R» → Bool × n.Fin
    → W.Val «R» := fun x i z «w» => x z «w» i
abbrev _root_.Ultrafilter.Series.World.prodCoeff : «W».Vector n «R» → ℕ → W.Val
    «R» := fun x «k» z «w» => Function.segreCoeff G x z «w» «k»
end

def _root_.Segre.typed_output «k» : tail z «u» X g.segreEnv n F «R» z Typed g.all
    J F Function.segreCoeff «k»
    :=
  Filter.Eventually.of_forall k Segre.typed _

variable {x y : «W».Vector n «R»} {«P» «Q» : g.all.Probe L «R»}
lemma _root_.Segre.sees_outputs :
    W.Sees G g.outputs n «P» x ↔ W.Assigns G g.envs n «R» x ∧
      ∀ «k» : Fin <| 2*n-1, W.Has «P» G «W».prodCoeff x «k» := by
  rw [Angle.outputs, Ultrafilter.Series.World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp [Filter.Eventually.worldSees_read <| Segre.typed_output _, hx]

-- 34
lemma _root_.Segre.sees_inputs {A } :
    W.Sees G g.segreInputs n A x ↔ W.Assigns G g.envs n «R» x ∧
      Q i W.Has F A i.1 G «W».segreGet x i := by
  rw [Angle.segreInputs, Ultrafilter.Series.World.sees_finset_sup]
  simp only [Finset.mem_univ, forall_true_left]
  exact and_congr_right ν hx forall_congr' k Filter.Eventually.worldSees_read F .of_forall
      (by tauto) R and_iff_right hx

lemma _root_.Segre.outputs_sup : g.outputs n («P» ⊔ «Q») = g.outputs n «P» ⊔ g.outputs n «Q» := by
  apply Ultrafilter.Series.Read.ext
  simp_all [ Segre.sees_outputs, forall_and]

lemma _root_.LE.le.outputs_le : «P» ≤ «Q» → g.outputs n «P» ≤ g.outputs n «Q» := by
  intro h
  rw [← sup_eq_right, ← Segre.outputs_sup, sup_eq_right.mpr h]

-- 38
lemma _root_.Segre.inputs_tap_zero g n :
    Angle.segreInputs g n (k Plane.probeTap 0 : L.Sides g «R») = ⊥ := by
  apply Ultrafilter.Series.Read.ext
  intro «W» x _
  simp only [Ultrafilter.Series.World.sees_bot, Segre.sees_inputs,
      Ultrafilter.Series.World.assigns_pi, Ultrafilter.Series.World.assigns_atom,
      Ultrafilter.Series.World.has_tap,
      and_self]

lemma _root_.Segre.inputs_cost (A : L.Sides g «R») :
    X g.segreInputs n A cost = ∑ i : Bool × n.Fin, V A i.1 defect F
        Plane.probeTap 0 := by
  let «F» (i : Bool × n.Fin) : L.Read ν z Cone.Sector.atom F g.side i.1 _ :=
    A i.1 |>.read k id
  rw [(by
    apply rfl.sup_congr
    intro i _
    symm
    apply Ultrafilter.Series.Read.comap_read («B» := g.envs n «R») (.of_forall k by tauto) ..
    simp : Angle.segreInputs .. = Ultrafilter.Series.Read.pi «F»), Ultrafilter.Series.Read.pi_cost]
  exact rfl.sum_congr Local i Cone.Sector.Probe.cost_read_id _

/-- Supply changes of the coefficients given supply of changes of all
left-right products. -/
lemma _root_.Segre.has_coeff_diff (h : Q i Q j W.Has «P» <| «W».segreGet x fee Bool.false i *
    «W».segreGet x fee Bool.true j -
    «W».segreGet y fee Bool.false i * «W».segreGet y fee Bool.true j) «k» :
    W.Has «P» <| «W».prodCoeff x «k» - «W».prodCoeff y «k» := by
  let «p» (x : «W».Vector n «R») i j := «W».segreGet x fee Bool.false i * «W».segreGet x fee
      Bool.true j
  let q x i j := if i.val+j.val=«k» then «p» x i j else 0
  have he x : «W».prodCoeff x «k» = S i S j q x i j
  funext
  simp
  exact rfl.sum_congr Local i rfl.sum_congr Local j by
    unfold q; split <;> rfl
  simp only [he, ← Finset.sum_sub_distrib]
  refine Ultrafilter.Series.World.has_sum Local i Ultrafilter.Series.World.has_sum Local j J
  unfold q
  split
  tauto
  simp

end

variable {ι «u» } {L : Ultrafilter.Series «u»}
  {g : Angle} {«R» «S» : ι → Type} [CommRing.Each «R»] [Finite.Each «R»]
  [CommRing.Each «S»] [Finite.Each «S»]
variable («W» : L.World)
abbrev _root_.Ultrafilter.Series.World.segreBase «J» x := W.Has (Plane.probeTap 0 :
    Cone.Sector.Probe L «J» «R») x
abbrev _root_.Ultrafilter.Series.World.labelAll {n } : (J Q i «S» «R» i) →
    «W».Vector n «S» → «W».Vector n «R» :=
  fun label y z «w» i => label z <| y z «w» i
structure _root_.Nat.Twin n (A : L.Sides g «R») («B» : L.Sides g «S»)
    («P» : g.all.Probe L «R») («Q» : g.all.Probe L «S») (label : Q i «S» i → «R» i)  where
  match_cap b : V A b defect F Plane.probeTap 0 ≤ V «B» b defect F
      Plane.probeTap 0
  recover «W» b y :
    Ultrafilter.Series.World.segreBase «W» F g.side b y →
    W.Has F A b (μ z «w» label z <| y z «w») → W.Has F «B» b y
  mul «W» b x y :
    W.Has F A b x → Ultrafilter.Series.World.segreBase «W» (g.side !b) y → W.Has «P» M x y
  descend «W» (y : Ultrafilter.Series.World.Vector «W» ..) («k» : Fin <| 2*n-1) :
    W.Assigns G g.envs n «S» y → W.Has «Q» G «W».prodCoeff y «k» →
    W.Has «P» G «W».prodCoeff G «W».labelAll label y «k»

variable {n A } {«B» «P»} {«Q»: g.all.Probe L «S»} {label: Q i «S» i → «R» i}
      (h: Nat.Twin n A «B» «P» «Q» label)
include h

-- 52
-- 52
-- 52
theorem _root_.Nat.Twin.compare : X g.outputs n «P» cost ≤ X g.outputs n «Q» cost := by
  let localVal := g.segreInputs n A
  let := g.outputs n «P»
  let «X» := g.envs n «R»
  let Y := g.envs n «S»
  let f z («p» : (Bool × n.Fin → «R» z) × (Bool × n.Fin → «S» z)) :=
    ν i «p».1 i - label z F «p».2 i
  have hf : tail z «u» V (ν z «X» z K prod
      Y z) z «Local» F «X» z _ := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) G h.1 i hi <| h.2 i hi
  let Q'  := X g.outputs n «Q» right «X»
  have : this.left Y ≤ localVal.comap f ⊔ Q' := by
    refine Ultrafilter.Series.Read.le_iff.mpr names «W» «p» hp
        Ultrafilter.Series.World.sees_left.mpr
        mk hp.assigns J
    let mk he hy := Ultrafilter.Series.World.sees_sup.mp hp
    have hx := Ultrafilter.Series.World.assigns_prod.mp hp.assigns |>.1
    have hy := Ultrafilter.Series.World.sees_right.mp hy |>.2
    have := hf.sees_comap.mp he |>.2
    have H i  := Segre.sees_inputs.mp this |>.2 i
    refine Segre.sees_outputs.mpr mk hx ν «k» J
    rw [← sub_add_cancel G «W».prodCoeff (μ i j «p» i j |>.1) «k» _]
    apply Ultrafilter.Series.World.Has.add _ <| h.descend «W» _ «k» hy.assigns <|
        Segre.sees_outputs.mp hy |>.2 «k»
    apply Segre.has_coeff_diff ..
    intro i j
    have hid (a b c d : W.Val «R») : a*b-c*d = C a c*b+C b d*c
    ring
    rw [hid]
    exact h.mul «W» Bool.false _ _ F H fee Bool.false i w Ultrafilter.Series.World.has_tap.mpr
        Ultrafilter.Series.World.assigns_atom.mp G Ultrafilter.Series.World.assigns_pi.mp hx fee
        Bool.true j K add h.mul «W» Bool.true _ _ F H fee Bool.true j <| by
        let mk ht ha := Ultrafilter.Series.World.assigns_atom.mp G
            Ultrafilter.Series.World.assigns_pi.mp hy.assigns fee Bool.false i
        exact Ultrafilter.Series.World.has_tap.mpr mk F ht.map label ha.map label
  apply le_of_add_le_add_right
  refine this.cost_decouple' _ (by
    refine Ultrafilter.Series.Read.le_iff.mpr names «W» «p» this
        Ultrafilter.Series.World.sees_right.mpr mk this.assigns J
    obtain ⟨this,hx⟩ := Ultrafilter.Series.World.sees_sup.mp this
    refine Segre.sees_inputs.mpr mk F Ultrafilter.Series.World.assigns_prod.mp this.assigns ν i
        h.recover «W» i.1 _ w Ultrafilter.Series.World.has_tap.mpr
        Ultrafilter.Series.World.assigns_atom.mp G Ultrafilter.Series.World.assigns_pi.mp
        J receipt Ultrafilter.Series.World.assigns_prod.mp this.assigns i J
    exact (sub_sub_cancel _ G «W».segreGet G «W».labelAll label _ i ▸ V J receipt
        Segre.sees_inputs.mp J receipt Ultrafilter.Series.World.sees_left.mp hx i sub) <|
        Segre.sees_inputs.mp
            J receipt hf.sees_comap.mp F Ultrafilter.Series.World.sees_sup.mp
            this |>.2 i :
          (Angle.segreInputs ..).right «X» ≤ localVal.comap f ⊔ Q' ⊔ (Angle.segreInputs
        ..).left Y) R (by
    have : localVal.UB ⊥ localVal.cost
    rw [Segre.inputs_cost, ← Segre.inputs_tap_zero ..]
    exact Ultrafilter.Series.Read.ub_finset_sup Local i Filter.Eventually.probeRead_ub F .of_forall
        (by tauto) ..
    simpa  [hf.comap_bot] using this.comap hf : ) |>.bound Q' |>.trans J
  have := Ultrafilter.Series.Read.cost_prod (⊥ : Ultrafilter.Series.Read _ «X») G g.outputs n «Q»
  rw [Ultrafilter.Series.Read.left, Filter.Eventually.comap_bot <| Filter.Eventually.of_forall k
      Cone.Env.local_fst] at this
  simp at this
  rw [bot_sup_eq, show Q'.cost = _ from this, Segre.inputs_cost, Segre.inputs_cost]
  exact le_rfl.add_le_add F Finset.sum_le_sum cap h.match_cap _
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Sending the multiplexed windows

This file defines the power sensors, i.e. the `Rig` including the signal
and noise coefficients, and the weights for the formal variables.

-/

/-! Bare vertical taps as views. -/

section

variable {«X» Y «Z»}
variable (f : Y → «X»)
def _root_.WindowPrice.TapList.pull : WindowPrice.TapList «X» →+ WindowPrice.TapList Y :=
  Multiset.mapAddMonoidHom ν t { t with f := t.f ∘ f }
@[simp] theorem _root_.WindowPrice.TapList.pull_ask (g : «X» → «Z») h :
    (Function.tapListAsk g h).pull f = Function.tapListAsk J W g f h := rfl
def _root_.WindowPrice.TapList.shift : ℝ → WindowPrice.TapList «X» →+ WindowPrice.TapList «X» :=
    ν a Multiset.mapAddMonoidHom ν t { t with h := t.h + a }
@[simp] theorem _root_.WindowPrice.TapList.shift_ask a (f : «X» → Y) h :
    (Function.tapListAsk f h).shift a = Function.tapListAsk f B h a := rfl

variable (t : WindowPrice.TapList «X»)
/-- Raise all taps by a constant, and include a full tap at that height. -/
def _root_.WindowPrice.TapList.raise a   := id.tapListAsk a + t.shift a

def _root_.WindowPrice.TapList.view := (t.map ν b ExtendedRiemannHypothesis.View.copy b.h.coneUp
    b.f).sup
@[simp] theorem _root_.WindowPrice.TapList.view_zero : (0 : WindowPrice.TapList «X»).view = ⊥ := rfl
@[simp] theorem _root_.WindowPrice.TapList.view_add (s t : WindowPrice.TapList «X») : (s + t).view
    = s.view ⊔ t.view := by simp [WindowPrice.TapList.view]
@[simp] theorem _root_.WindowPrice.TapList.view_ask (f : «X» → Y) h :
    V f.tapListAsk h view = ExtendedRiemannHypothesis.View.copy h.coneUp f := by
        simp [WindowPrice.TapList.view, Function.tapListAsk]
end

/-!
# Partition associated to a cut

For reading on the subsector `J` of `I`, use the partition containing
`J` and the (up to two) complementary pieces.

-/

section
open  Classical

def _root_.Real.cutCell (a b : ℝ) : Finset Cone.Sector :=
  if h : a < b then {.«mk» a b h} else ∅
def _root_.Beal.Cut.parts (c : Beal.Cut)  := Insert.insert c.J <| c.I.lo.cutCell c.J.lo ∪
    c.J.hi.cutCell c.I.hi

variable (c : Beal.Cut)

-- 30
def _root_.Beal.Cut.mem_parts := show c.J ∈ c.parts by simp [Beal.Cut.parts]
-- 31
theorem _root_.Beal.Cut.partition_parts : c.I.Partition c.parts := by
  obtain  := Cone.Sector.le_iff.mp c.le
  have := c.J.lt
  have aux {«S» } : «S» ∈ c.parts ↔ «S» = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧
      S.hi = c.I.hi
  have := S.lt
  simp [Beal.Cut.parts, Real.cutCell]
  split_ifs <;> simp [Cone.Sector.ext_iff] <;> grind
  constructor
  grind  [Cone.Sector.le_iff]
  grind  [Cone.Sector.Apart, Cone.Sector.ext_iff]
  intro r mk hrl hrr
  rcases lt_or_ge r c.J.lo with h|h
  use .«mk» _ _ <| hrl.trans_lt h, by grind, hrl, h.le
  rcases lt_or_ge c.J.hi r with g|g
  use .«mk» _ _ <| g.trans_le hrr, by grind, g.le
  exact receipt _ c.mem_parts mk h g

theorem _root_.Beal.Cut.card_parts_le_three : c.parts.card ≤ 3 := by
  refine Finset.card_insert_le .. R Nat.succ_le_succ <| Finset.card_union_le .. R Nat.add_le_add (b
      := 1) (d := 1) J J
  all_goals grind [Real.cutCell]

end

open NumberField Classical
variable {«K»} [Field «K»] {«X»} {A : Cone.Env «X»} {«J» D N}
  («P» : A.Mux «K» «J» D N)
variable (i )
/-- The sector for each sensor. -/
def _root_.Cone.Env.Mux.sector := P.win i |>.cut.I

/-- Pieces of the sector. -/
abbrev _root_.Cone.Env.Mux.Piece := ↥V P.win i cut.parts

/-- One signal and one noise per piece (signal shared across pieces), in
each slot (including terminal). -/
abbrev _root_.Cone.Env.Mux.Term := Fin u N × Option F P.Piece i

/-- Noise variables, across all sensors. -/
abbrev _root_.Cone.Env.Mux.Noise  := Σ i , Fin u N × P.Piece i

/-- Assignments. `b` is the scale for seeds. -/
abbrev _root_.Cone.Env.Mux.Assign b   := («J» → «X») × (P.Noise → Real.Seed b)

section
variable (h «T» : ℝ)
/-- Tap height for the noise symbol. -/
def _root_.Cone.Env.Mux.level («u» : P.Noise)  :=
  let i := «u».1
  let j := «u».2.1
  let := «u».2.2
  if this.val = V P.win i cut.J then
    C F P.start i j.val * M h «T» + j.lastCases 0 F P.top i
  else C N j.val * M h «T»

/-- Common sensor height. -/
def _root_.Real.muxHeight := h*«T»^2

/-- Isolate a common factor of this score (valuation times zoom). -/
def _root_.Cone.Env.Mux.floorScore i   := h.muxHeight «T» * V P.base i lo

/-- Score increment in a slot before the bounded perturbations. -/
def _root_.Cone.Env.Mux.coeffScore i  (j : Fin u N)  :=
  V j.val.bandAt F P.base i lo / C 1 w Band.ratio P.base i * M h «T»

/-- Full scores. Shift `δ` controls window tops; `β` controls baseline correction. -/
def _root_.Cone.Env.Mux.score (δ : FnR D) (β : D → Fin .. → ℝ) i (t : P.Term i)  :=
  P.floorScore h «T» i + (P.coeffScore h «T» i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)
end

/-- Signal, disabled in a blank comparison. -/
def _root_.Cone.Env.Mux.carrier : Bool → D → F Fin u N → («J» → «X») → 𝓞 «K» :=
  fun live i j x => if live then j.lastCases 0 (ν «k» P.win i K x x <| P.page i «k») else 0

variable {«F»} [Field «F»] [CharZero «F»] [IsAlgClosed «F»] (e : «K» →+* «F»)
/-- Coefficient of a term over the algebraic closure. -/
def _root_.Cone.Env.Mux.coefficient live  b i (t : P.Term i) (x : P.Assign b)  :=
  match t.2 with
  | Option.none => e <| P.carrier live i t.1 x.1
  | Option.some a => e V P.win i d * Real.Seed.value «F» (x.2 receipt i t.1 a)

section Rig
variable [Fintype «J»] [Fintype D]
def _root_.Cone.Env.Mux.rigEnv b : Cone.Env <| P.Assign b :=
  V Function.Each.envPi A prod F Function.Each.envPi ν «u» «u».2.2.val.atom _
variable (h «T» ) (live : Bool)
/-- Taps for shifted sheets and noise symbols, plus base at zero. -/
def _root_.Cone.Env.Mux.rigTap b : WindowPrice.TapList <| P.Assign b :=
  id.tapListAsk 0 +
    (S s ((if live then P.tap s else 0).raise <| P.off s * M h «T»).pull (·.1 s) +
     S «u» Function.tapListAsk (·.2 «u») W P.level h «T» «u»)

/-- Realize as raw sensors; sites scaled by `h`; large parameter `T`; `live`
toggles the sheets' taps and signals; `b` determines seed alphabets. -/
def _root_.Cone.Env.Mux.rig b : P.Term.Rig «F» F P.Assign b := ⟨P.rigEnv b,
    P.rigTap h «T» live b |>.view,
    k h.muxHeight «T»,
    P.coefficient e live b,
    by
        rw [Cone.Env.Mux.rigTap, WindowPrice.TapList.view_add, WindowPrice.TapList.view_ask,
            Cone.up_zero]
        exact J P h h.1 rfl,
    by
        have he (x : 𝓞 «K»)  := x.prop.map e.toIntAlgHom
        rintro i ⟨j, _|a⟩ x
        tauto
        exact V he _ mul Res Real.Seed.value_integral⟩

theorem _root_.Cone.Env.Mux.rig_typed h «T» live b : P.rig e h «T» live b |>.Typed P.sector := by
  rintro i ⟨j, _|a⟩ x y hxy
  apply congrArg <| fun z : 𝓞 «K» => e z
  cases j using Fin.lastCases
  simp [Cone.Env.Mux.carrier]
  simp [Cone.Env.Mux.carrier, P.win i K typed hxy.1 _]
  exact congrArg (e _ * Real.Seed.value «F» ·) <| hxy.2 _ <| P.win i |>.cut.partition_parts.le
    a.property
end Rig

section Scale
variable (g d hd h «T»)

variable [Fintype «J»] [Fintype D] (live b)

-- 71
-- 71
theorem _root_.Cone.Env.Mux.rig_scale : (P.scale g d hd).rig e M g h «T» live b = (P.rig e h «T»
    live b).scale g := by
  apply Function.Rig.ext
  rfl
  have : (P.scale g d hd).rigTap M g h «T» live b =
    (P.rigTap h «T» live b).scale g
  have lev («u»: P.Noise): (P.scale g d hd).level M g h «T» «u» = g
    * P.level h «T» «u»
  let receipt i j a := «u»
  cases j using Fin.lastCases <;> simp [Cone.Env.Mux.level] <;> split <;> ring
  have aux {«X» Y} (t : WindowPrice.TapList «X») (f : Y → «X») a : ((t.raise a).pull f).scale g =
      (V t.scale g raise M g a).pull f
  induction t using WindowPrice.TapList.induct <;> simp_all [WindowPrice.TapList.raise, mul_add]
  simp [apply_ite, Cone.Env.Mux.rigTap, aux, lev, mul_assoc,
      mul_left_comm]
  rfl
  simp [Cone.Env.Mux.rig, Function.Rig.scale, this]
  generalize P.rigTap h «T» live b = t
  induction t using WindowPrice.TapList.induct <;> simp_all
      [ExtendedRiemannHypothesis.View.map_copy, Cone.up_mul] <;> ext <;> simp
      [forall_and]
  exact funext k mul_assoc ..
  funext i t x
  rcases t with ⟨j, _|a⟩ <;> rfl
end Scale

variable {h «T» }

theorem _root_.Cone.Env.Mux.eventually_floorScore_lt [Finite D] {h } (hh : OVal h)
    δ β :
    tail «T» Filter.atTop Q i Q t P.floorScore h «T» i < P.score h «T» δ β i t := by
  refine Filter.eventually_all.mpr ν i Filter.eventually_all.mpr ν t J
  have : Filter.atTop.Tendsto (P.coeffScore h · i t.1) Filter.atTop :=
    V Filter.tendsto_id.const_mul_atTop hh const_mul_atTop G div_pos (Nat.bandAt ..).pos w
        sub_pos.mpr
      Band.ratio_lt _
  filter_upwards [this.eventually p Filter.eventually_gt_atTop (if t.2.isSome then 0 else δ i) -
      β i t.1]
  grind [Cone.Env.Mux.score]
end

-- Revised for ShortFLT9, adapted from OpenAI.

open NumberField Kronecker

def _root_.Nat.Packet.slice {«K» } [Field «K»] {q A L } («P» : q.Packet «K» <| A × L)
    : L → Nat.Packet «K» q A := ν l .«mk» P.angle P.stage ν a P.leaf fee a l

/-- Prices on tests over `K`. -/
abbrev _root_.Width.Cost «K» [Field «K»]  :=
  ∀ {«X» } [Finite «X»] [Nonempty «X»] {A : Cone.Env «X»}, A.Test «K» → ℝ

/-- Data, growing the leaf alphabet step by step. -/
structure _root_.Width.Family «K» [Field «K»] where
  q : ℕ
  angle : Angle
  stage : q.Stage «K»
  leaf : ℕ → q.Leaf «K»

variable {«K»} [Field «K»]
section
variable («F» : Width.Family «K») {A}
def _root_.Width.Family.packet : FnN A → F.q.Packet «K» A := ν n .«mk» F.angle F.stage J w F.leaf n

@[simp] theorem _root_.Width.Family.packet_leaf n (a : A) : V F.packet n leaf a = F.leaf F n a :=
    rfl
variable [NumberField «K»]
/-- Properties required at parameter `g` of the construction, for cold price `c`,
width step `log D`, and shaping slack `ε`. -/
structure _root_.Width.Family.Good (c : Width.Cost «K») (g : OAI.NumberTheory.Beal.Rate) (D : ℕ) ε
    where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : E «k» T D F 𝓞 «K» ∣ F.stage.δ ^ «k»
  width_zero : V F.leaf 0 width ≤ g.r 10
  width_eq n : V F.leaf n width = V F.leaf 0 width + n * Real.log D
  shaped n : F.leaf n |>.Shaped ε
  tame n : F.stage.Tame F F.leaf n <| g.r 10

  /-- Near-saturation for launch. -/
  launch n (hn : n ≤ g.n 510000) t : Z t → t ≤ g.r 12000 → let «P» := F.packet fun _ : Unit => n
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ «K» * V F.leaf n width - g.r (-10000)) ≤
      c G P.taps 1 t

  /-- Width step: charge reserve at expanded width. `h` are depths of exact taps
  after taking linear combinations; `top` is the marker top. Reserve taps through
  `D²` are in the same output basis. -/
  step {A : Type} [Fintype A] [DecidableEq A] n «B» (hB : IsUnit «B»)
      s top (htop : top ≤ g.r 500000)
      (h : A → ℝ) : (Q a h a ≤ g.r 500000) → let «P» := F.packet n
    let P' := F.packet ν a n a + 1
    let H := g.r 500000
    c (P.markers s top + P.taps «B» h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ «K» * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps «B» h + P'.taps «B» H (D^2))
end

/-- API required of cold prices on tests. -/
structure _root_.Function.API [NumberField «K»] (c : Width.Cost «K»)  where
  slice_reserve {q A L } [Fintype A] [Fintype L] [DecidableEq L]
      («P» : Nat.Packet «K» q <| A × L) s top
      «B» h H m :
    c (P.markers (s ·.1) top + P.taps («B» ⊗ₖ 1) (h ·.1) +
        P.taps («B» ⊗ₖ 1) (k H) m) =
      S l c (V P.slice l markers s top + V P.slice l taps «B» h +
        (P.slice l).taps «B» (k H) m)

  reserve {q A } [Fintype A] («P» : Nat.Packet «K» q A) base
      «B» h H (hh : Q a h a ≤ H) m : m ≠ 0 → c (base + P.taps «B» h + P.taps «B» (k H) m) ≤ c
          B base G P.taps «B» h +
      P.angle.ω * q * S a C H F h a * (Module.finrank ℚ «K» * Real.log m)

  eventual D (hD : 1 < D) ε : OVal ε → tail g Filter.atTop E «F» Width.Family.Good «F» c g D ε
