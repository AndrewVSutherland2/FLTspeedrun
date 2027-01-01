-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M96
import OAI.NumberTheory.Beal.Sensor.Trajectory
import OAI.NumberTheory.Beal.Rate
noncomputable section
attribute [local instance 1] Fintype.ofFinite
open Classical
  -- Omitted unused declarations for ShortFLT, adapted from OpenAI.
def _root_.ABC.logRootDiscriminant K [Field K] [NumberField K] :=
  Real.log |NumberField.discr K| / Module.finrank ℚ K
section
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Adapted from TauCeti/RingTheory/WittVector/Truncated/Basic.lean (28c6021624fd).
  -- Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0. Modified for FLT.
abbrev _root_.Nat.wittW :=
  TruncatedWittVector
variable {p s : ℕ} {R S : Type*} [Fact p.Prime] [CommRing R] [CommRing S]
def _root_.Nat.wittW.ofFull : p.WittVector R →+* p.wittW s R :=
  WittVector.truncate s
@[simp]
theorem _root_.Nat.wittW.slot_ofFull (x : p.WittVector R) (j : s.Fin) :
    (Nat.wittW.ofFull x).coeff j = x.coeff j :=
  rfl
theorem _root_.Nat.wittW.ofFull_surjective :
    Function.Surjective (Nat.wittW.ofFull : p.WittVector R →+* p.wittW s R) :=
  WittVector.truncate_surjective _ _ _
def _root_.RingHom.ofDesc (f : p.wittW s R → S) (g : p.WittVector R →+* S) : (∀ x, f
    (Nat.wittW.ofFull x) = g x) → p.wittW s R →+* S :=
  fun h => by
    refine .mk ⟨⟨f, by simpa using h 1⟩, ?_⟩ (by simpa using h 0) ?_
    all_goals simp [Nat.wittW.ofFull_surjective.forall, ← map_add, ← map_mul, h]
variable {F}
def _root_.Nat.wittW.map [FunLike F ..] [RingHomClass F R S] :
    F → p.wittW s R →+* p.wittW s S := by
  intro f
  apply
    RingHom.ofDesc (fun x => TruncatedWittVector.mk _ fun xc => f (x.coeff xc))
      (Nat.wittW.ofFull.comp (WittVector.map f))
  tauto
def _root_.Nat.wittW.teich : R →*₀ p.wittW s R :=
  { Nat.wittW.ofFull.toMonoidHom.comp p.teichmuller with map_zero' := by simp }
def _root_.LE.le.wTrunc {t} : t ≤ s → p.wittW s R →+* p.wittW t R := fun h =>
  Nat.wittW.ofFull.ofDesc (fun x => (TruncatedWittVector.mk _) (x.coeff <| Fin.castLE h ·))
    fun _ => rfl
variable [FunLike F ..] [RingHomClass F R S] (f : F)
theorem _root_.Nat.wittW.slot_map (x : p.wittW ..) (j : s.Fin) :
    (Nat.wittW.map f x).coeff j = f (x.coeff j) :=
  rfl
theorem _root_.Nat.wittW.slot_teich (r : R) (j : s.Fin) :
    (Nat.wittW.teich (p := p) r).coeff j = if j.val = 0 then r else 0 :=
  rfl
theorem _root_.Nat.wittW.slot_trunc {t} h (x : p.wittW s R) (j : Fin t) :
    (h.wTrunc x).coeff j = x.coeff (j.castLE h) :=
  rfl
attribute [simp] Nat.wittW.slot_map Nat.wittW.slot_teich Nat.wittW.slot_trunc
theorem _root_.Nat.wittW.map_teich x :
    (Nat.wittW.map f (Nat.wittW.teich x) : p.wittW s S) = Nat.wittW.teich (f x) := by
  ext
  simp_all [apply_ite]
theorem _root_.Nat.wittW.slot_teich_mul r (x : p.wittW s R) j :
    (Nat.wittW.teich r * x).coeff j = r ^ p ^ j.val * x.coeff j := by
  obtain ⟨x, rfl⟩ := x.ofFull_surjective
  have : p.teichmuller r * x = _
  exact
    WittVector.IsPoly₂.comp (hf :=
        (by
          use fun ξ₁ => if ξ₁ = 0 then MvPolynomial.X 0 else 0
          intros
          exact funext fun j => by cases j <;> simp :
          WittVector.IsPoly p fun _ _ y => WittVector.teichmuller p (y.coeff 0)))
        (hg := WittVector.idIsPolyI' p) |>.ext
      (⟨fun i => MvPolynomial.X (0, 0) ^ p ^ i * MvPolynomial.X (1, i), by simp
          [WittVector.peval]⟩ :
        WittVector.IsPoly₂ p fun _ _ => fun y z =>
          WittVector.mk p fun i => y.coeff 0 ^ p ^ i * z.coeff i)
      (by
        intros
        rw [map_mul, WittVector.ghostComponent_teichmuller]
        simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.mul_sum]
        exact rfl.sum_congr fun i hi => by
            rw [mul_pow, pow_mul.infer3.symm, pow_add.infer3.symm]
            grind)
      R (p.teichmuller r) x
  simp [Nat.wittW.teich, ← map_mul, this]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Profile.Shape where
  X (R : Type) [CommRing R] : Type
  [group (R) [CommRing R] : AddCommGroup <| X R]
  D : Type
  [finite : Finite D]
  w : D → ℕ
  pos : ∀ d, 0 < w d
  coord {R} [CommRing R] : X R ≃ (D → R)
  map {R A} [CommRing R] [CommRing A] : (R →+* A) → X R →+ X A
  scale {R} [CommRing R] : R → X R →+ X R
  coord_map {R A} [CommRing R] [CommRing A] (f : R →+* A) x d :
    coord (map f x) d = f (coord x d)
  coord_scale {R} [CommRing R] (c : R) x d : coord (scale c x) d = c ^ w d * coord x d
attribute [instance] Profile.Shape.group Profile.Shape.finite
attribute [simp] Profile.Shape.coord_map Profile.Shape.coord_scale
variable {R} [CommRing R] (S : Profile.Shape)
instance [Finite R] : Finite <| S.X R :=
  Finite.of_equiv.infer1 S.coord.symm
def _root_.Profile.Shape.ext {x y : S.X R} (h : ∀ d, S.coord x d = _) :=
  S.coord.injective <| funext h
lemma _root_.Profile.Shape.coord_zero d : S.coord (0 : S.X R) d = 0 := by
  simpa [S.pos.infer1.ne'] using S.coord_scale (0 : R) 0 d
lemma _root_.Profile.Shape.scale_one_apply x : S.scale (1 : R) x = x := S.ext <| by simp
lemma _root_.Profile.Shape.scale_mul_apply a b (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) := S.ext <| by simp [mul_pow, mul_assoc]
abbrev _root_.Profile.Shape.id : Profile.Shape
    where
  X R _ := R
  group := by
    intros
    infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ.infer1
  coord := Equiv.funUnique .. |>.symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale := by simp
structure _root_.Profile.Shape.Unary m n (S T : Profile.Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) x :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] (c : R) x :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)
structure _root_.Profile.Shape.Bilin (T U : Profile.Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) x y :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] (c : R) x y : f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] (c : R) x y : f x (T.scale c y) = U.scale c (f x y)
abbrev _root_.Profile.Shape.mul : Profile.Shape.id.Bilin Profile.Shape.id Profile.Shape.id
    := ⟨AddMonoidHom.mul,
      fun φ => map_mul φ,
      fun c x y => mul_assoc.infer3,
      fun c x y => mul_left_comm.infer3⟩
def _root_.Profile.Shape.Unary.Reflects {m n S T} (g : Profile.Shape.Unary m n S T) :=
  ∀ i,
    ∃ j,
      m * S.w i = n * T.w j ∧
        ∀ {R} [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {R T : Type} [CommRing R] [CommRing T] {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n) (x : R)
lemma _root_.Nat.wittW.trunc_surjective :
    Function.Surjective (h.wTrunc : p.wittW n R →+* _) :=
  Nat.wittW.ofFull_surjective.of_comp (g := Nat.wittW.ofFull)
lemma _root_.Nat.wittW.trunc_teich :
    h.wTrunc (p := p) (Nat.wittW.teich x) = Nat.wittW.teich x :=
  rfl
lemma _root_.Nat.wittW.final_shift (x : p.WittVector R) :
    Nat.wittW.ofFull (s := n + 1) (WittVector.verschiebung^[n] x) =
      TruncatedWittVector.mk.infer1 fun j => if j.val = n then x.coeff 0 else 0 := by
  ext j
  by_cases h : j.val = n
  simpa [h] using x.iterate_verschiebung_coeff n 0
  simpa [h] using x.iterate_verschiebung_coeff_eq_zero (by omega)
def _root_.Nat.wittW.final : R →+ p.wittW (n + 1) R
    where
  toFun x := TruncatedWittVector.mk.infer1 fun j => if j.val = n then x else 0
  map_zero' := by
    ext
    simp
  map_add' x
    y := by
    have := Nat.wittW.final_shift (n := n) <| p.teichmuller x + p.teichmuller y
    simp_all [Nat.wittW.final_shift, WittVector.add_coeff_zero]
lemma _root_.Nat.wittW.slot_final (j : Fin (n + 1)) :
    (Nat.wittW.final (p := p) x).coeff j = if j.val = n then x else 0 :=
  rfl
attribute [simp] Nat.wittW.map_teich Profile.Shape.coord_zero Profile.Shape.scale_one_apply
  Nat.wittW.trunc_teich Nat.wittW.slot_final
@[simp]
lemma _root_.Nat.wittW.map_final (f : R →+* T) x :
    (Nat.wittW.map f (Nat.wittW.final x) : p.wittW (n + 1) T) = Nat.wittW.final (f x) := by
  ext
  simp_all [apply_ite]
lemma _root_.Nat.wittW.exact_final :
    Function.Exact Nat.wittW.final (n.le_succ.wTrunc : _ →+* p.wittW n R) := fun x => by
      constructor
      refine fun hx => ⟨x.coeff n.last, ?_⟩
      ext j
      simp
      split
      grind
      have := congrArg (·.coeff ⟨j, by grind⟩) hx
      simpa using this.symm
      rintro ⟨x, rfl⟩
      ext j
      simp [(by grind : j.val ≠ n)]
def _root_.Nat.wittW.ghostFun (x : p.wittW (n+1) R) :=
  ∑ j : Fin (n + 1), p ^ j.val * x.coeff j ^ p ^ (n - j.val)
lemma _root_.Nat.wittW.ghostFun_ofFull (x : p.WittVector R) :
    Nat.wittW.ghostFun (n := n) (Nat.wittW.ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial,
    Fin.sum_univ_eq_sum_range.infer2.symm]
  rfl
def _root_.Nat.wittW.ghost : p.wittW (n + 1) R →+* R :=
  RingHom.ofDesc Nat.wittW.ghostFun _ Nat.wittW.ghostFun_ofFull
@[simp]
lemma _root_.Nat.wittW.ghost_teich :
    Nat.wittW.ghost (n := n) (p := p) (Nat.wittW.teich x) = x ^ p ^ n := by
  change Nat.wittW.ghostFun (Nat.wittW.ofFull (p.teichmuller x)) = _
  simp [Nat.wittW.ghostFun_ofFull]
instance [Finite R] : Finite (p.wittW n R) :=
  inferInstanceAs <| Finite <| Fin n → R
variable (p n)
abbrev _root_.Nat.wShape : Profile.Shape
    where
  X := p.wittW n
  group := by
    intros
    infer_instance
  D := n.Fin
  w i := p ^ i.val
  pos i := pow_pos (Fact.out : p.Prime).pos _
  coord := Equiv.refl _
  map f := Nat.wittW.map f |>.toAddMonoidHom
  scale r := AddMonoidHom.mulLeft <| Nat.wittW.teich r
  coord_map _ _ _ := rfl
  coord_scale := Nat.wittW.slot_teich_mul
abbrev _root_.Nat.final_op : Profile.Shape.Unary (p ^ n) 1 .id (p.wShape (n + 1))
    where
  f := Nat.wittW.final
  map_f := Nat.wittW.map_final
  f_scale c
    x := TruncatedWittVector.ext fun i => by
      erw [Nat.wittW.slot_teich_mul, Nat.wittW.slot_final]
      split <;> simp_all
lemma _root_.Nat.reflects_final : (p.final_op n).Reflects := fun _ => by
  use n.last
  simp
  exact fun x => ite_eq_left rfl
abbrev _root_.Nat.ghost_op : Profile.Shape.Unary 1 (p ^ n) (p.wShape (n + 1)) .id :=
  ⟨Nat.wittW.ghost.toAddMonoidHom, fun f x => by
    simp [Nat.wittW.ghost, RingHom.ofDesc, Nat.wittW.ghostFun], by simp⟩
abbrev _root_.Nat.wittW.mul_op : Profile.Shape.Bilin (p.wShape n) (p.wShape n) <| p.wShape n
    := ⟨AddMonoidHom.mul,
      by simp,
      fun c => mul_assoc.infer1,
      fun c x => mul_left_comm x _⟩
variable {n}
abbrev _root_.Nat.wittW.trunc_op : Profile.Shape.Unary 1 1 (p.wShape n) (p.wShape m) :=
  .mk h.wTrunc.toAddMonoidHom (fun _ _ => rfl) fun c x => map_mul h.wTrunc ..
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
structure _root_.Angle where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 10
  ω : ℝ
  omega_eq : ω = η ^ 2 / 100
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
  mass_wide_le : wide.mass ≤ (1 + η) * ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r} :
    x ∈ left →
      y ∈ right →
        z ∈ wide →
          0 ≤ r →
            r₁ + r₂ = r →
              r₁ * x + r₂ * y = r * z →
                r₁ ∈ Set.Icc (((1 - η) / 2) * r) ((1 + η) / 2 * r) ∧
                  r₂ ∈ Set.Icc (((1 - η) / 2) * r) ((1 + η) / 2 * r)
variable (g : Angle)
def _root_.Angle.omega_pos :=
  g.mass_mid ▸ g.mid.mass_pos
def _root_.Angle.mid_le :=
  g.mid_le_wide.trans g.wide_le
def _root_.Angle.left_lt_right :=
  Trans.trans (g.left_lt_wide.trans g.wide.lt) g.wide_lt_right
def _root_.Angle.radii {x y z r₁ r₂ r} hx hy (hz : z ∈ g.mid) (hr : 0 ≤ r) (he : r₁ + r₂ = r)
    (hv : r₁ * x + r₂ * y = r * z) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv
attribute [simp] Angle.mass_left Angle.mass_right Angle.mass_mid
def _root_.Angle.side b :=
  cond b g.right g.left
@[simp]
lemma _root_.Angle.side_false : g.side Bool.false = g.left :=
  rfl
@[simp]
lemma _root_.Angle.side_true : g.side Bool.true = g.right :=
  rfl
lemma _root_.Angle.side_le b : g.side b ≤ g.all := by cases b <;> simp [g.left_le, g.right_le]
lemma _root_.Angle.mass_side b : (g.side b).mass = g.ω := by cases b <;> simp
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open Topology
section
def _root_.Nat.Primes.seedQ (p : Nat.Primes) n :=
  p.val ^ (n + 1)
variable (p n)
theorem _root_.Nat.Primes.seedOne_lt_q : 1 < Nat.Primes.seedQ p n :=
  p.property.one_lt.one_lt_pow₀ Nat.succ_ne_zero.infer1
instance : NeZero <| Nat.Primes.seedQ p n :=
  ⟨(lt_trans zero_lt_one (Nat.Primes.seedOne_lt_q ..)).ne'⟩
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A] {p n}
def _root_.Nat.Primes.seedRoot p n :=
  haveI : NeZero.infer1 := ⟨(Nat.sub_pos_of_lt (p.seedOne_lt_q n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (Nat.Primes.seedQ p n - 1)).choose
theorem _root_.Real.Seed.root_isPrimitiveRoot p n :
    IsPrimitiveRoot (p.seedRoot A n) (Nat.Primes.seedQ p n - 1) :=
  haveI : NeZero.infer1 := ⟨(Nat.sub_pos_of_lt (p.seedOne_lt_q n)).ne'⟩
  HasEnoughRootsOfUnity.exists_primitiveRoot .. |>.choose_spec
variable (x : Fin <| Nat.Primes.seedQ p n)
def _root_.Fin.seedSlot :=
  p.seedRoot A n ^ (x.val - 1)
def _root_.Fin.seedTeich :=
  if x = 0 then 0 else x.seedSlot A
theorem _root_.Real.Seed.slot_pow : x.seedSlot A ^ (p.seedQ n - 1) = 1 := by
  simp [Fin.seedSlot, ← pow_mul, Real.Seed.root_isPrimitiveRoot .. |>.pow_eq_one_iff_dvd]
theorem _root_.Fin.slot_finOrder : IsOfFinOrder (x.seedSlot A) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.sub_pos_of_lt Nat.Primes.seedOne_lt_q.infer2, Real.Seed.slot_pow ..⟩
theorem _root_.Real.Seed.slot_ne_zero : x.seedSlot A ≠ 0 :=
  Fin.slot_finOrder .. |>.isUnit.ne_zero
theorem _root_.Real.Seed.slot_integral : IsIntegral ℤ (x.seedSlot A) := by
  apply IsIntegral.of_pow (Nat.sub_pos_of_lt Nat.Primes.seedOne_lt_q.infer2)
  rw [Real.Seed.slot_pow]
  exact isIntegral_one
theorem _root_.Real.Seed.teich_zero : Fin.seedTeich A (0 : Fin (p.seedQ n)) = 0 :=
  rfl
theorem _root_.Real.Seed.teich_pow : x.seedTeich A ^ p.seedQ n = x.seedTeich A := by
  unfold Fin.seedTeich
  grind [Nat.sub_add_cancel, Real.Seed.slot_pow]
theorem _root_.Fin.teich_integral : IsIntegral ℤ (x.seedTeich A) := by
  grind [Fin.seedTeich, isIntegral_zero, Real.Seed.slot_integral]
def _root_.Real.cutoff b :=
  ⌊√√b⌋₊
abbrev _root_.Real.seedIndex b :=
  { p : Nat.Primes // p.val < Real.cutoff b }
def _root_.Real.seedEmbed b : b.seedIndex ↪ Fin (Real.cutoff b) :=
  ⟨fun x => .mk x.val.val x.property, fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h))⟩
instance (b) : Finite <| Real.seedIndex b :=
  Finite.of_injective.infer1 b.seedEmbed.injective
end
def _root_.Real.Seed b :=
  ∀ p : b.seedIndex, Fin <| Nat.Primes.seedQ p.val <| Real.cutoff b
variable {b}
instance : Finite <| Real.Seed b := by unfold Real.Seed; infer_instance
instance : Nonempty <| Real.Seed b := by unfold Real.Seed; infer_instance
local instance (b) : Fintype <| Real.seedIndex b :=
  Fintype.ofFinite.infer1
variable (A) [Field A] [CharZero A] [IsAlgClosed A] (x : Real.Seed b)
def _root_.Real.Seed.value :=
  ∏ p, Fin.seedSlot A (x p)
theorem _root_.Real.Seed.value_finOrder : IsOfFinOrder (x.value A) :=
  Finset.prod_induction.infer1 IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp) fun _ _ =>
    Fin.slot_finOrder ..
theorem _root_.Real.Seed.value_integral : IsIntegral ℤ (x.value A) :=
  Finset.prod_induction _ _ (fun _ _ => IsIntegral.mul) isIntegral_one fun _ _ =>
    Real.Seed.slot_integral ..
theorem _root_.Real.Seed.tends_cutoff : Filter.atTop.Tendsto Real.cutoff Filter.atTop :=
  tendsto_nat_floor_atTop.comp <| Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
theorem _root_.LE.le.sqrt_sqrt_pow : 0 ≤ b → √√b ^ 4 = b := by grind [Real.sqrt_nonneg]
theorem _root_.Real.Seed.tends_log_card :
    Filter.atTop.Tendsto (fun b => Real.log (Nat.card b.Seed) / b) (𝓝 0) := by
  apply
    tendsto_const_nhds.tendsto_of_tendsto_of_tendsto_of_le_of_le' <|
      tendsto_const_nhds (x := 2) |>.div_atTop <|
        tendsto_natCast_atTop_atTop.comp Real.Seed.tends_cutoff
  exact (Filter.eventually_ge_atTop 1).mono fun b hb => by positivity
  filter_upwards [Filter.eventually_gt_atTop.infer1,
    Real.Seed.tends_cutoff.eventually_ge_atTop 1] with b hb hd
  dsimp
  have : 0 < (b.cutoff : ℝ) := by positivity
  rw [hb.div_le_div_iff₀ this]
  linear_combination
    ↑b.cutoff *
        (by
          let : ℝ := b.cutoff
          have hd : 1 ≤ this := (mod_cast hd : 1 ≤ (b.cutoff:ℝ))
          rw [Real.Seed, Nat.card_pi, Nat.cast_prod,
            Real.log_prod fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne']
          refine le_trans (b := ∑ _, 2 * this * this) (Finset.sum_le_sum fun i _ => ?_) ?_
          simp [Nat.Primes.seedQ]
          have : i.val ≤ this := Nat.cast_le.mpr i.property.le
          nlinarith [Real.log_le_self (Nat.cast_nonneg i.val)]
          simp
          nlinarith [mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr $ by simpa using Fintype.card_le_of_embedding b.seedEmbed)
              (sq_nonneg this)] :
          Real.log (Nat.card b.Seed) ≤ 2 * b.cutoff ^ 3) +
      2 *
        (this.le.pow_le_pow_left₀ (Nat.floor_le Real.sqrt_nonneg.infer1) 4).trans_eq
          hb.le.sqrt_sqrt_pow
theorem _root_.Nat.Primes.tends_q p :
    Filter.atTop.Tendsto (Nat.Primes.seedQ p) Filter.atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).comp
    (Filter.tendsto_id.tendsto_atTop_mono Nat.le_succ)
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Cone.PriceModel.Leg.place_sum {L X ι} s (M : ι → Cone.PriceModel.Leg L X)
    a : (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum
    (⟨⟨fun m => m.atSite a, Cone.PriceModel.Leg.atSite_zero.infer1⟩, (by simp)⟩ :
      Cone.PriceModel.Leg .. →+ _)
    ..
    -- Revised for ShortFLT6, adapted from OpenAI.
    -- Revised for ShortFLT6, adapted from OpenAI.
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {B} [Field B] [CharZero B] {p}
section
variable (L : Nat.Primes.LocalModel B p) (S : Profile.Shape)
abbrev _root_.Nat.Primes.LocalModel.series : Ultrafilter.Series <| Nat.Primes.LocalModel.U B :=
  ⟨L.lab⟩
def _root_.Nat.Primes.LocalModel.powerLeg {X} [Finite X] (u : B)
    (x : S.D → X → B) :=
  letI := Fintype.ofFinite
  ∑ d, L.lab.legPower (u ^ S.w d * x d ·)
def _root_.Nat.Primes.LocalModel.queryLeg s i :=
  L.powerLeg S (L.lab.scl s) fun d x => L.lift i <| S.coord x d
def _root_.Nat.Primes.LocalModel.queryBody a c s i :=
  L.lab.bodyTap a id + (L.queryLeg S s i).atSite c
def _root_.Nat.Primes.LocalModel.query I S a c s :=
  L.series.probeOfBody I <| L.queryBody S a c s
theorem _root_.Nat.Primes.LocalModel.query_def I S a c s :
    L.query I S a c s = L.series.probeOfBody I (L.queryBody S a c s) :=
  rfl
abbrev _root_.Nat.Primes.LocalModel.ask I :
    Plane → Plane → ℝ → Cone.Sector.Probe L.series I L.R :=
  L.query I .id
def _root_.Nat.Primes.LocalModel.pot I h s :=
  Ultrafilter.Asymptotic.st <| L.ask I 0 (Real.coneUp h) s |>.cap 0
end
variable {L : Nat.Primes.LocalModel B p}
section
variable {i u v E F} [Finite E] (S T : Profile.Shape)
def _root_.Profile.Shape.select (x : S.X <| L.R i) : S.X <| L.S i :=
  S.coord.symm (⟨L.lift i <| S.coord x ·, L.lift_mem.infer1⟩)
theorem _root_.Nat.Primes.LocalModel.BoseImpl.π_select x : S.map (L.π i) (S.select x) = x :=
    S.ext <| by simp [← Nat.Primes.LocalModel.red_coe, Profile.Shape.select]
def _root_.Profile.Shape.obs u (x : S.X <| L.S i) d :=
  u ^ S.w d * (S.coord x d).val
theorem _root_.Profile.Shape.int_obs (hu : L.av u ≤ 1) (x : S.X <| L.S i) d :
    L.av (S.obs u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) <| L.av_le_one_of_mem (S.coord x d).property
def _root_.Profile.Shape.weighted u (x : E → S.X (L.S i)) :=
  L.powerLeg S u fun d e => S.coord (x e) d |>.val
theorem _root_.Nat.Primes.LocalModel.BoseImpl.weighted_eq [Fintype S.D] u
    (x : E → S.X (L.S i)) :
    S.weighted u x = ∑ d, L.lab.legPower fun e => S.obs u (x e) d := by
  cases Subsingleton.elim (inferInstance : Fintype.infer1) <| Fintype.ofFinite S.D
  rfl
theorem _root_.Nat.Primes.LocalModel.BoseImpl.queryLeg_eq (L : p.LocalModel B) s i :
    L.queryLeg S s i = S.weighted (L.lab.scl s) S.select := by
  simp [Profile.Shape.weighted, Nat.Primes.LocalModel.queryLeg, Profile.Shape.select]
theorem _root_.Nat.Primes.LocalModel.BoseImpl.weighted_id u (x : E → L.S i) :
    Profile.Shape.id.weighted u x = L.lab.legPower fun e => u * x e := by
  simp [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Profile.Shape.obs]
local instance : Fintype S.D :=
  Fintype.ofFinite S.D
theorem _root_.Profile.Shape.closed_weighted u (x : E → S.X (L.S i)) :
    (S.weighted u x).Closed := by
  simp_all [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.Closed.sum]
theorem _root_.Profile.Shape.weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v)
    (x : E → S.X (L.S i)) : S.weighted u x ≤ S.weighted v x := by
  apply Finset.sum_le_sum
  intros
  apply
    Cone.PriceModel.closed_power.infer2.power_le
      (L.lab.shrink.infer1 <| Cone.PriceModel.Leg.mem_power fun e => S.int_obs hv ..)
  simp_all [pow_le_pow_left₀]
theorem _root_.Profile.Shape.component_le (u : B) (x : E → S.X (L.S i)) d :
    L.lab.legPower (fun e => S.obs u (x e) d) ≤ S.weighted u x := by
  apply Finset.single_le_sum.infer1 (Finset.mem_univ d)
  simp
variable {M : L.lab.Leg E} (hM : M.Closed)
def _root_.Cone.PriceModel.Leg.Closed.boseImplEval e :=
  (Pi.evalRingHom B e).comp hM.subring.subtype
def _root_.Profile.Shape.Presents u (x : E → _) x' :=
  ∀ e, S.map (hM.boseImplEval e) x' = S.scale u (S.map (L.S i).subtype (x e))
theorem _root_.Profile.Shape.le_of_presents {x : E → S.X (L.S i)} x' :
    S.Presents hM u x x' → S.weighted u x ≤ M := by
  refine fun hx => hM.sum_le fun d _ => hM.power_le ?_
  exact
    (funext fun e => by simpa using congrArg (fun xc => S.coord xc d) (hx e)) ▸
        (S.coord x' d).property
theorem _root_.Profile.Shape.presents_of_le (hu : L.av u ≤ 1) {x : E → S.X (L.S i)} :
    S.weighted u x ≤ M → ∃ x', S.Presents hM u x x' := fun h => by
      use
      S.coord.symm fun d =>
        .mk _
          <| h <| S.component_le u x d (Cone.PriceModel.Leg.mem_power fun e => S.int_obs hu ..),
      fun e => S.ext fun d => by simp [Profile.Shape.obs, Cone.PriceModel.Leg.Closed.boseImplEval]
theorem _root_.Profile.Shape.weighted_sub_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    S.weighted u (fun e => x e - y e) ≤ S.weighted u x + S.weighted u y := by
  have := (S.closed_weighted u x).add (S.closed_weighted u y)
  let ⟨x', hx⟩ := S.presents_of_le this hu Cone.PriceModel.Leg.le_add_left.infer2
  exact (S.presents_of_le this hu Membership.mem.le_add_right.infer2).elim fun y' hy =>
    S.le_of_presents this (x' - y') <| by simp_all [Profile.Shape.Presents]
end
variable {i u s a c} {S : Profile.Shape} {I E F} [Finite E]
section
variable (L : p.LocalModel B)
theorem _root_.Nat.Primes.LocalModel.int_scl : 0 ≤ s → L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr
theorem _root_.Nat.Primes.LocalModel.BoseImpl.av_scl s : L.av (L.lab.scl s) = Real.exp (-s) :=
  L.lab.av_scl s
end
open Topology
section
variable (L)
def _root_.Nat.Primes.LocalModel.boseImplFee (S : Profile.Shape) (a c : Plane) i :=
  Nat.card S.D * Real.boseCost (Dist.dist a c) (-Real.log (L.threshold i))
theorem _root_.Nat.Primes.LocalModel.BoseImpl.tends_fee S a c :
    Filter.Tendsto (L.boseImplFee S a c) (Nat.Primes.LocalModel.U B) (𝓝 0) := by
  unfold Nat.Primes.LocalModel.boseImplFee
  simpa using
    (Real.boseCost_tendsto_atTop.infer1.comp
        (Filter.tendsto_neg_atBot_atTop.comp
          (Real.tendsto_log_nhdsGT_zero.comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩)))).const_mul.infer1
end
theorem _root_.LE.le.change_lift (hu : L.av u ≤ 1) {x y}
    (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e)) {v : E → F}
    (hx : ∀ e e', v e = v e' → x e = x e') (hy : ∀ e e', v e = v e' → y e = y e') a c :
    L.lab.bodyTap a v + (S.weighted u x).atSite c |>.FrameLE
        (L.lab.bodyTap a v + (S.weighted u y).atSite c) <|
      L.boseImplFee S a c i := by
  apply (by
          rw [Nat.Primes.LocalModel.BoseImpl.weighted_eq, Cone.PriceModel.Leg.place_sum,
            Nat.Primes.LocalModel.boseImplFee, Nat.card_eq_fintype_card, Finset.card_univ.symm,
            nsmul_eq_mul.infer2.symm, Finset.sum_const.infer1.symm]
          refine
            Cone.PriceModel.Body.frameLE_pay_sum.infer2 fun d _ =>
              LT.lt.wire_power (fun e e' he => by rw [hx e e' he, hy e e' he])
                (neg_pos.mpr (Real.log_neg (L.threshold_pos i) (L.threshold_lt i)))
                (fun e => ?_) ..
          rw [neg_neg, Real.exp_log <| L.threshold_pos i, Profile.Shape.obs, map_mul]
          refine (mul_le_of_le_one_left (by positivity) (L.int.pow_mem hu _)).trans <|
              L.π_eq_zero.infer1 |>.mp ?_
          simp [← S.coord_map, h] :
          _ + (Profile.Shape.weighted S u fun e => y e - x e).atSite c |>.FrameLE _
            _) |>.add_right
        _ |>.sandwich _ le_rfl
  rw [add_assoc, Cone.PriceModel.Leg.atSite_add.infer3.symm]
  refine le_rfl.add_le_add (Cone.PriceModel.Leg.atSite_mono ?_ _)
  simpa [add_comm] using S.weighted_sub_le hu y fun e => y e - _
theorem _root_.LE.le.comap_queryBody (hs : 0 ≤ s) (f : E → _) :
    (L.queryBody S a c s i).comap f =
      L.lab.bodyTap a f + (S.weighted (L.lab.scl s) (S.select ∘ f)).atSite c := by
  simp [Nat.Primes.LocalModel.queryBody, Nat.Primes.LocalModel.BoseImpl.queryLeg_eq]
  congr
  apply
    map_sum
        (AddMonoidHom.mk
          ⟨fun xc => Cone.PriceModel.Leg.comap xc f,
            Cone.PriceModel.Leg.ext <| Submodule.map_one.infer1⟩
          fun _ _ => Cone.PriceModel.Leg.ext (Submodule.map_mul ..))
        .. |>.trans
  exact
    rfl.sum_congr fun _ _ =>
      Cone.PriceModel.Leg.comap_power (fun _ => S.int_obs (L.int_scl hs) ..) f
theorem _root_.Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps :
    L.queryBody S a c s i ≤ L.lab.bodyTap a id + L.lab.bodyTap c id := by
  rw [c.tap_atSite.infer1.symm]
  exact
    le_rfl.add_le_add
      (Cone.PriceModel.Leg.atSite_mono
        (Function.closed_tap.infer1.sum_le fun _ _ =>
          by
          unfold Cone.PriceModel.legPower
          split
          exact Cone.PriceModel.Leg.series_zero_pen
              (by solve_by_elim) ▸ Function.closed_tap.infer1.power_le ⟨by solve_by_elim, by
              simp_all⟩
          simp)
        _)
variable [Cone.Costs] {X : Nat.Primes.LocalModel.ι B → Type} [FiniteNE.Each X] {A : Cone.Env.Each X}
  {f}
attribute [simp] Angle.mass_side Real.Seed.teich_zero Nat.Primes.LocalModel.BoseImpl.π_select
theorem _root_.LE.le.valid_query :
    0 ≤ s → L.series.probeCalculusValid (L.queryBody S a c s) := fun hs ε he => by
      filter_upwards [Nat.Primes.LocalModel.BoseImpl.tends_fee .. |>.eventually he.gt_mem_nhds]
          with i
        hi
      refine .mk a.sep_tap.add_right.infer1 ⟨{ a } ∪ { c }, by
        grind [Cone.PriceModel.Body.taps_union, Cone.PriceModel.Body.taps_singleton,
        Nat.Primes.LocalModel.BoseImpl.queryBody_le_taps]⟩ ?_
      simp [hs.comap_queryBody]
      have h :
        ∀ e : _ × _,
          S.map (L.π i) (S.select (e.1 - e.2)) =
            S.map (L.π i) (S.select e.1 - S.select e.2)
      simp
      let := L.int_scl hs
      apply
        LE.le.change_lift this h (by simp) fun x y (e : x = y) => by simp_all .. |>.mono
              hi.le |>.add_left
            _ |>.sandwich
      rw [add_add_add_comm, ← Cone.PriceModel.Body.tap_pair,
        add_left_comm ((S.weighted _ _).atSite c)]
      exact add_le_add ((Cone.PriceModel.Body.tap_mono _ _) (by simp)) le_rfl
      rw [add_add_add_comm, Cone.PriceModel.Body.tap_pair, add_left_comm,
          Cone.PriceModel.Leg.atSite_add.infer3.symm, Cone.PriceModel.Leg.atSite_add.infer3.symm]
      exact le_rfl.add_le_add (Cone.PriceModel.Leg.atSite_mono (by
        exact
        Trans.trans (add_le_add Cone.PriceModel.Leg.le_add_left.infer2 (S.weighted_sub_le this ..))
          (Profile.Shape.closed_weighted.infer3.add Profile.Shape.closed_weighted.infer3)) _)
theorem _root_.LE.le.boseImplShift_query (hs : 0 ≤ s) d :
    (L.query I S a c s).shift d = L.query I S (a + d) (c + d) s := by
  rw [Nat.Primes.LocalModel.query_def, Cone.Sector.Probe.shift,
    show
      (L.series.probeOfBody I _).shiftSeq d =
        L.series.probeOfBody I fun i => L.queryBody S a c s i |>.shift d
      by
      simp [hs.valid_query.mk_ofBody.symm,
        ← Ultrafilter.Series.probeCalculusValid.mk_ofBody (hs.valid_query.valid_shift d),
        Cone.Sector.Probe.mk_shift.infer2.symm, Ultrafilter.Series.probeCalculusValid.rawOfBody]]
  congr
  funext
  simp [Nat.Primes.LocalModel.queryBody]
  congr
  exact Cone.PriceModel.Leg.map_atSite.infer3
theorem _root_.LE.le.boseImplRes_query {J} :
    0 ≤ s → J ≤ I → (L.query I S a c s).res J = L.query J S a c s := by
  exact fun hs hji => by simp [Nat.Primes.LocalModel.query_def, hs.valid_query.mk_ofBody.symm,
      hji.mk_res]
theorem _root_.LE.le.realizes_query_body (hs : 0 ≤ s) (hf : (∀ᶠ i in Nat.Primes.LocalModel.U B,
    (A i).Typed I <| f i)) : (L.query I S a c s |>.read f :
    Ultrafilter.Series.Read L.series A).Realizes fun i =>
          (L.queryBody S a c s i).comap (f i) := by
  simpa [Nat.Primes.LocalModel.query_def, hs.valid_query.mk_ofBody.symm, hf.read_mk] using
  Ultrafilter.Series.Read.realizes_mk_ofBody.infer2
variable {x : ∀ i, X i → S.X (L.S i)} {y} (hy : y ∈ L.S i)
theorem _root_.Filter.Eventually.realizes_weighted :
    0 ≤ s →
      L.av u = Real.exp (-s) →
        (∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I (f i)) →
          (∀ᶠ i in Nat.Primes.LocalModel.U B, ∀ z, S.map (L.π i) (x i z) = f i z) →
            (L.query I S 0 c s |>.read f : Ultrafilter.Series.Read L.series A).Realizes
              fun i => Profile.Shape.weighted S u (x i) |>.atSite c := fun hs hu hf hx => by
                rw [← Ultrafilter.Series.Read.realizes_add_tap_zero_iff, ← bot_sup_eq
                    <| L.query .. |>.read f,
                  Ultrafilter.Series.Read.tap_zero.infer1.symm]
                apply Plane.realizes_tap.infer2 |>.sup (hs.realizes_query_body hf) |>.of_frame
                intro ε he
                filter_upwards [hx,
                  Nat.Primes.LocalModel.BoseImpl.tends_fee .. |>.eventually he.gt_mem_nhds] with i
                      hi hfee
                have hvf z w (h : x i z = x i w) : f i z = f i w := by grind
                let localVal := L.int_scl hs
                have : L.av _ = _ := Trans.trans (Nat.Primes.LocalModel.BoseImpl.av_scl ..) hu.symm
                rw [hs.comap_queryBody, add_assoc.infer3.symm,
                  le_antisymm
                    ((le_rfl.add_le_add ((Cone.PriceModel.Body.tap_mono _ _) hvf)).trans_eq
                      (Cone.PriceModel.Body.tap_add_self ..))
                    (le_add_of_nonneg_right (Cone.PriceModel.Body.nonneg _)),
                  ←
                  le_antisymm (S.weighted_mono (by linarith) this.le _)
                    (S.weighted_mono localVal this.ge _)]
                let := S.select ∘ f i
                have hs' z w h : this z = this w := congrArg S.select ((hvf _ _) h)
                have heq z : _ = S.map _ (x i z) :=
                  Trans.trans (Nat.Primes.LocalModel.BoseImpl.π_select ..) hi.infer1.symm
                use localVal.change_lift heq hs' (by simp) .. |>.mono hfee.le,
                  localVal.change_lift (by grind) (by simp) hs' .. |>.mono hfee.le
noncomputable def _root_.Nat.Primes.LocalModel.approxStage (L : p.LocalModel B) i :
    B → L.S i := fun x => if h : x ∈ _ then .mk x h else 0
def _root_.Membership.mem.approxStage_val : L.approxStage i y = y := by
  simp_all [Nat.Primes.LocalModel.approxStage]
def _root_.Membership.mem.π_approxStage : L.π i (L.approxStage i y) = L.red i y := by
  rw [Nat.Primes.LocalModel.red_coe.infer3.symm, hy.approxStage_val]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open ENNReal Topology
def _root_.Nat.bitFee (q : ℕ) :=
  Real.negMulLog q⁻¹ + Real.negMulLog (1 - (q : ℝ)⁻¹)
def _root_.Nat.Primes.seedLoss p h b s :=
  if p.val < b.cutoff then
    h.boseCost (p.seedQ b.cutoff * s) +
      Max.max h 0 * Nat.bitFee (Nat.Primes.seedQ p (Real.cutoff b))
  else h.boseCost s
variable (F : FnR ℝ)
def _root_.Function.cdf :=
  if h : Monotone <| deriv F then h.stieltjesFunction else .const ℝ 0
def _root_.Function.boseDistZoom b :=
  if 0 < b then F.cdf.measure.map (b / ·) else 0
variable {B} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p)
def _root_.Nat.Primes.LocalModel.μ := fun I => Function.boseDistZoom (L.pot I · 1)
structure _root_.Nat.Primes.LocalModel.QueryLaws (L : p.LocalModel B) where
  shift_query {I S a c s} (hs : 0 ≤ s) d :
    (L.query I S a c s).shift d = L.query I S (a + d) (c + d) s
  res_query {I J S a c s} :
    0 ≤ s → J ≤ I → (L.query I S a c s).res J = L.query J S a c s
  tap_le_query {I S a c s} : 0 ≤ s → a.probeTap ≤ L.query I S a c s
  query_le_taps {I S a c s} : 0 ≤ s → L.query I S a c s ≤ a.probeTap ⊔ c.probeTap
  query_floor {I S a b c s} :
    0 ≤ s →
      (∀ r ∈ I, r.temp a ≤ r.temp b) → L.query I S a c s ⊔ b.probeTap = L.query I S b c s
  query_mono {I S a c c' s s'} :
    0 ≤ s' →
      s' ≤ s → (∀ r ∈ I, r.temp c ≤ r.temp c') → L.query I S a c s ≤ L.query I S a c' s'
  query_interp {I S a c d s s' t} :
    0 ≤ s →
      0 ≤ s' →
        t ∈ Set.Icc 0 1 →
          L.query I S a ((1 - t) • c + t • d) ((1 - t) * s + t * s') ≤
            L.query I S a c s ⊔ L.query I S a d s'
  pull_query_scale {I S a c s k u} :
    0 ≤ s →
      u ∈ L.O →
        L.av u = Real.exp (-k) →
          (L.query I S a c s |>.pull a fun i => S.scale <| L.red i u) =
            L.query I S a c (s + k)
  pull_query_unary_le {I S T a c s m n} (g : Profile.Shape.Unary m n ..) :
    0 ≤ s → (L.query I T a c (n * s) |>.pull a fun _ => g.f) ≤ L.query I S a c (m * s)
  pull_query_unary {I S T a c s m n} {g : Profile.Shape.Unary m n ..} :
    g.Reflects →
      0 ≤ s → (L.query I T a c (n * s) |>.pull a fun _ => g.f) = L.query I S a c (m * s)
  has_query_bilin {W : L.series.World} {I S T V a c s t x y}
    (g : Profile.Shape.Bilin ..) :
    0 ≤ s →
      0 ≤ t →
        W.Has (L.query I S a c s) x →
          W.Has (L.query I T a c t) y →
            W.Has (L.query I V a c (s + t)) fun i z => g.f (x i z) <| y i z
  cap_query {I a c s} S [Fintype S.D] :
    0 ≤ s → (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a
  realizes_read_ask {I c s u} {X : Nat.Primes.LocalModel.ι B → Type} [FiniteFamily X] {A}
    {x : ∀ i, X i → B} :
    (∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i) →
      L.av u = Real.exp (-s) →
        0 ≤ s →
          (L.ask I 0 c s |>.read fun i z => L.red i (x i z) :
                Ultrafilter.Series.Read L.series A).Realizes
            fun i => (Cone.PriceModel.legPower L.lab fun z => u * x i z).atSite c
  ub_tap_read_ask {I a c s} {X : Nat.Primes.LocalModel.ι B → Type} [FiniteFamily X] {A Y}
    [Finite Y] {f : ∀ i, X i → Y}
    (hf : ∀ᶠ i in Nat.Primes.LocalModel.U B, (A i).Typed I <| f i) {x : ∀ i, Y → _}
    : (∀ᶠ i in Nat.Primes.LocalModel.U B,
        Pairwise fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1) → 0 ≤ s →
            (c.readTap f : L.series.Read A).UB (L.ask I a c s |>.read fun i z => x i (f i z))
      ((Ultrafilter.asymptoticConst _) ((Nat.card Y - 1) * s))
structure _root_.Nat.Primes.LocalModel.BoseLaws (L : p.LocalModel B) extends
    L.QueryLaws where
  μ_le_logHaar I b : L.μ I b ≤ Profile.logHaar
  μ_Ici_lt_top I b {r} : 0 < r → L.μ I b (Set.Ici r) < ∞
  μ_mul I b {t} : 0 < t → L.μ I (b * t) = MeasureTheory.Measure.map (t * ·) (L.μ I b)
  μ_split {I J K} (h : I.Split J K) b : L.μ I b = L.μ J b + L.μ K b
  integrable_hinge I b h {s} :
    0 < s → MeasureTheory.Integrable (fun r => Max.max (h - s / r) 0) (L.μ I b)
  cap_ask I a h {s b} :
    0 < b →
      0 < s →
        (L.ask I a (a + h.coneUp) <| s / b).cap a =
          Ultrafilter.asymptoticConst.infer1 (∫ r, Max.max (h - s / r) 0 ∂L.μ I b)
  ask_seed I h b {s A} [Field A] [CharZero A] [IsAlgClosed A] (emb : A →+* B) : 0 < s →
      (L.ask I 0 h.coneUp s).cap 0 ≤
      ((L.ask I 0 h.coneUp s |>.read fun i x => L.red i (emb (x.value A)) :
            Ultrafilter.Series.Read L.series fun _ => Cone.Sector.atom I <| Real.Seed b)).cost +
        Ultrafilter.asymptoticConst.infer1 (p.seedLoss h b s)
class _root_.Bose where
  laws {B : Type} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p) : L.BoseLaws
  tends_μ {B : Type} [Field B] [CharZero B] {p} {Z : Type} {z b}
    (L : Z → Nat.Primes.LocalModel B p) I (hb : z.Tendsto b Filter.atTop) {f} :
    Profile.logHaar.Integrable f →
      Filter.Tendsto (fun i => ∫ r, f r ∂(L i).μ I (b i)) z
        (𝓝 <| I.mass * ∫ r, f r ∂Profile.logHaar)
  tends_seed_loss {Z : Type} {z} p h {b s : FnR Z} (hb : z.Tendsto b Filter.atTop) {c} :
    0 < c →
      (∀ᶠ i in z, c ≤ b i * s i) →
        z.Tendsto (fun i => Nat.Primes.seedLoss p h (b i) <| s i) (𝓝 0)
def _root_.Nat.Primes.LocalModel.bose [Bose] (L : Nat.Primes.LocalModel B p) :=
  Bose.laws L
end
  -- Revised for ShortFLT9, adapted from OpenAI.
class _root_.UnivBose where
  μ_eq {K A} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
    {i : K →+* A} {S : i.System}
    (hv : S.Valid) {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
    {p p'} (L : Nat.Primes.LocalModel S.B p) (L' : Nat.Primes.LocalModel S.B p') :
    L.toPriceAt = S.lab s → L'.toPriceAt = S.lab s' → L.μ = L'.μ
section
  -- Revised for ShortFLT9, adapted from OpenAI.
def _root_.Function.boseSliceDegree {m n} (w : n.Fin → m.Fin) : Fin (n * m + 1) :=
  ⟨_, by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => w i |>.isLt.le⟩
abbrev _root_.Nat.boseSliceSlice m n D :=
  { w : Fin n → Fin m // w.boseSliceDegree = D }
variable {L} {X D : Type} {M : Cone.PriceModel.Leg L X} {s u z}
theorem _root_.BoseSlice.rescue_of_spikes [Finite X] c : (∀ w, ∃ g ∈ M.space, L.av
    (g w) = Real.exp (-s) ∧ ∀ v ≠ w, g v = 0) → (L.bodyTap c id).FrameLE (M.atSite c) s :=
  fun h => by
    choose g hg hnorm hzero using h
    have hne w := hnorm w ▸ Real.exp_pos.infer1
    suffices hp : ∀ f ∈ (Cone.PriceModel.legTap ..).space, L.scl s • f ∈ M.space by
      simpa using Cone.Costs.leg_discount.infer2 (by simp) hp
    intro f hf
    let a w := L.scl s / g w w * f w
    exact
      (funext fun v => by
        rw [Finset.sum_apply, Finset.sum_eq_single_of_mem v Finset.mem_univ.infer1]
        simp
        grind
        grind [Pi.smul_apply, smul_zero] : L.scl s • f = ∑ w, a w • g w) ▸
        M.space.sum_mem fun w _ =>
          M.space.smul_mem
            ⟨_, L.core.mem_int.mpr (by simpa [hnorm] using L.core.mem_int.mp <| hf.1 w)⟩
            (by solve_by_elim)
theorem _root_.Eq.boseSliceSpike (hM : M.Closed) w [Fintype D]
    (hu : L.av u = Real.exp (-s)) (t : D → X → L.K) (ht : ∀ d, u • t d ∈ M.space)
    (hnorm : ∀ d, L.av (t d w) = 1) (hk : ∀ v ≠ w, ∃ d, t d v = 0) :
    ∃ g ∈ M.space, L.av (g w) = Real.exp (-(Fintype.card D * s)) ∧ ∀ v ≠ w, g v = 0 := by
  use ∏ d, u • t d, hM.subring.prod_mem (by solve_by_elim)
  simpa [hnorm, hu, Real.exp_nat_mul.infer2.symm, Finset.prod_eq_zero_iff] using fun v hv => by
      grind [hk v hv]
theorem _root_.BoseSlice.factor_mem {y} (hy : u • y ∈ M.space) :
    L.av (u * z) ≤ 1 → u • (y · - z) ∈ M.space := fun hz => by
      change u • (y - z) ∈ _
      rw [smul_sub]
      exact M.space.sub_mem hy <| M.const_mem.infer1 hz
theorem _root_.LE.le.int_mul (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s)) :
    L.av z ≤ 1 → L.av (u * z) ≤ 1 := fun hz => by
      simpa using Trans.trans (mul_le_of_le_one_left (L.av.nonneg z) (by simp_all)) hz
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {B} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p) {D : Type} [Fintype D]
structure _root_.Nat.Primes.LocalModel.Good (P : Polynomial B) (x : D → B) where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : x.Injective
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((Polynomial.eval (x i)) (Polynomial.derivative P)) = 1
section
variable {L} {x : D → B} {P} (h : L.Good P x)
include h
theorem _root_.Nat.Primes.LocalModel.Good.split :
    P = ∏ i, (Polynomial.X - Polynomial.C (x i)) := by
  apply
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic.infer2 fun _ _ => Polynomial.monic_X_sub_C.infer1) h.monic
      (Finset.prod_dvd_of_coprime
        (Pairwise.set_pairwise (Polynomial.pairwise_coprime_X_sub_C h.inj) _) fun i _ =>
        Polynomial.dvd_iff_isRoot.mpr <| h.root i)
  simp_all [h.deg]
theorem _root_.Nat.Primes.LocalModel.Good.sep : Pairwise fun i j => L.av (x i - x j) = 1 :=
    fun i j hij => by
  have := h.der i
  simp_all [h.split, Polynomial.eval_prod, ← Finset.univ.mul_prod_erase _ (Finset.mem_univ i)]
  have le k := L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  apply le_antisymm (by solve_by_elim)
  rw [this.symm, ← Finset.mul_prod_erase.infer2 <|
    Finset.mem_erase.mpr ⟨by solve_by_elim, Finset.mem_univ _⟩]
  exact mul_le_of_le_one_right (L.av.nonneg _) <|
    Finset.prod_le_one₀ (fun _ _ => L.av.nonneg _) (by solve_by_elim)
theorem _root_.Nat.Primes.LocalModel.Good.close {z} :
    L.av (P.eval z) < 1 → ∃ i, L.av (z - x i) = L.av (P.eval z) := fun hz => by
      simp_all [h.split, Polynomial.eval_prod]
      obtain ⟨i⟩ : ∃ i, L.av _ < 1
      by_contra!
      exact hz.not_ge <| Finset.one_le_prod₀ (by simpa)
      use i
      rw [Fintype.prod_eq_single]
      intro j hji
      have := h.sep hji.symm
      rwa [sub_add_sub_cancel.infer3.symm, L.ultra.add_eq_right_of_lt L.av.map_neg (by linarith)]
end
variable {A} [Field A] [CharZero A] [IsAlgClosed A] (emb : A →+* B) (n) (i : Fin (p.seedQ n))
def _root_.Nat.Primes.LocalModel.teich_integral' :=
  Fin.teich_integral A i |>.map emb.toIntAlgHom
def _root_.Nat.Primes.LocalModel.teich_pow' :
    emb (i.seedTeich A) ^ p.seedQ n = emb (i.seedTeich A) := by
  rw [map_pow.infer3.symm, Real.Seed.teich_pow]
theorem _root_.Nat.Primes.LocalModel.teich_good :
    L.Good (Polynomial.X ^ p.seedQ n - Polynomial.X) fun i : Fin (p.seedQ n) =>
      emb (i.seedTeich A) :=
  ⟨(Polynomial.monic_X_pow.infer1).sub_of_left (by simpa using Nat.Primes.seedOne_lt_q.infer2), by
    simp [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Nat.Primes.seedOne_lt_q.infer2],
    emb.injective.comp <| fun x y => by
      have step hx (e : x.seedSlot A = y.seedSlot A) := by
        have := Real.Seed.root_isPrimitiveRoot .. |>.pow_inj (by omega) (by omega) e
        omega
      grind [Fin.seedTeich, Real.Seed.slot_ne_zero],
    by simp [Nat.Primes.LocalModel.teich_pow'], fun i =>
    L.mem_O_of_isIntegral (Nat.Primes.LocalModel.teich_integral' ..),
    fun _ => by
      simp [Polynomial.derivative_X_pow, sub_eq_add_neg]
      rw [L.ultra.add_eq_right_of_lt (by simp)]
      simp
      rw [map_mul]
      apply
        lt_of_le_of_lt
          (mul_le_of_le_one_right (by positivity)
            (L.av_le_one
              (L.O.pow_mem
                  (L.mem_O_of_isIntegral Nat.Primes.LocalModel.teich_integral'.infer3)
                _)))
      simp [Nat.Primes.seedQ, L.av_p_lt.pow_lt_one₀ (by positivity)]⟩
theorem _root_.Nat.Primes.LocalModel.teich_mem : emb (i.seedTeich A) ∈ L.O :=
  L.teich_good .. |>.mem i
theorem _root_.Nat.Primes.LocalModel.teich_sep :
    Pairwise fun i j : Fin (p.seedQ n) =>
      L.av (emb (i.seedTeich A) - emb (j.seedTeich A)) = 1 :=
  L.teich_good .. |>.sep
variable (R X : Type)
structure _root_.Nat.Primes.LocalModel.Extn [AddCommGroup R] where
  [group : AddCommGroup X]
  f : X →+ R
instance [AddCommGroup R] [AddCommGroup X] : Nonempty <| Nat.Primes.LocalModel.Extn R X :=
  ⟨.mk 0⟩
theorem _root_.Nat.Primes.LocalModel.extn_aux {m i} {c : m.Fin → L.R i} {Z : AddSubgroup _}
    (hz : ∃ j, c j = 0) (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise fun x y => c x - c y ∉ Z) :
    ∃ e : Nat.Primes.LocalModel.Extn _ <| Fin m × Z, ∀ j y, e.f (j, y) = c j + y.val := by
  let r : m.Fin × Z → _ := fun p => c p.1 + p.2
  let H : AddSubmonoid.infer1 :=
    { carrier := Set.range r
      zero_mem' :=
        let ⟨j, h⟩ := hz;
        ⟨(j, 0), by simp_all [r]⟩
      add_mem' := by
        rintro _ _ ⟨⟨x, a⟩, rfl⟩ ⟨⟨y, b⟩, rfl⟩
        let ⟨z, h⟩ := hadd x y
        use Prod.mk z <| .mk _ h + a + b
        simp [r]
        abel }
  let : AddLeftCancelMonoid H := .mk
  let : AddCommGroup H := { AddLeftCancelMonoid.addGroupOfFinite with add_comm }
  let u :=
    Equiv.ofInjective r <| fun ⟨x, a⟩ ⟨y, b⟩ h => by
      have : x = y
      refine by_contra fun ne => hinj ne ?_
      convert Z.sub_mem b.property a.property using 1
      grind
      grind
  let := u.addCommGroup
  use ⟨H.subtype.comp u.addEquiv.toAddMonoidHom⟩, fun _ _ => rfl
abbrev _root_.Nat.Primes.LocalModel.Noise i :=
  AddMonoidHom.mulLeft (p.val : L.R i) |>.range
end
section
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Matrix BigOperators
@[simps]
def _root_.Angle.leaf : Angle → Band → Band := fun g D => by
  use (1 - g.η) / 2 * D.lo, (1 + g.η) / 2 * D.hi, mul_pos (by linarith [g.small]) D.pos
  have := g.pos
  apply mul_lt_mul''.infer1 D.lt _ D.pos.le
  linarith
  linarith [g.small]
variable (g : Angle)
@[simps]
def _root_.Angle.cut : Beal.Cut :=
  .mk g.all g.mid g.mid_le
variable (K : Type) [Field K] (q) (A : Type)
structure _root_.Nat.Leaf where
  α : Type
  [fin : Fintype α]
  [ne : Nonempty α]
  sig : α → Fin q → 𝓞 K
attribute [instance] Nat.Leaf.fin Nat.Leaf.ne
structure _root_.Nat.Stage where
  δ : 𝓞 K
  M : Matrix q.Fin (Fin q) (𝓞 K)
structure _root_.Nat.Packet where
  angle : Angle
  stage : Nat.Stage K q
  leaf : A → q.Leaf K
@[ext]
structure _root_.Slot (K : Type) [Field K] [CharZero K] where
  σ : K ≃ₐ[ℚ] K
  band : Band
variable {K} {q A}
section
variable [NumberField K] (R : Nat.Leaf K q)
def _root_.Nat.Leaf.width :=
  Real.log (Fintype.card R.α) / (q * Module.finrank ℚ K)
def _root_.Nat.Leaf.Shaped ε :=
  Real.log (1 + (𝔼 i, 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ (R.sig x i)‖ ^ 2)) / 2 ≤
    R.width + ABC.logRootDiscriminant K / 2 - Real.log (2 * Real.pi * Real.exp 1) / 2 + ε
end
variable (S : Nat.Stage K q) (x y : q.Fin → 𝓞 K) (P : Nat.Packet K q A)
def _root_.Nat.Stage.mul (k : q.Fin) :=
  ∑ i,
    ∑ j,
      if i.val + j.val = k.val then x i * y j
      else if i.val + j.val = k.val + q then S.δ * (x i * y j) else 0
def _root_.Nat.Stage.gate :=
  S.mul (S.M *ᵥ x) <| S.M *ᵥ y
structure _root_.Nat.Stage.Tame [NumberField K] (R : q.Leaf K) c where
  output (σ : K →+* ℂ) x y i :
    ‖σ (((S.gate (R.sig x)) (R.sig y)) i)‖ ≤ Real.exp (2 * R.width + c)
abbrev _root_.Nat.Packet.Assign :=
  ∀ a, Bool → (P.leaf a).α
def _root_.Nat.Packet.env [Finite A] : Cone.Env P.Assign :=
  Function.Each.envPi fun a =>
    Function.Each.envPi fun b => Cone.Sector.atom (P.angle.side b) _
section
variable (a)
def _root_.Nat.Packet.sig b i (x : P.Assign) :=
  P.leaf a |>.sig (x a b) i
def _root_.Nat.Packet.out i (x : P.Assign) :=
  P.stage.gate ((P.leaf a).sig (x a Bool.false)) ((P.leaf a).sig (x a Bool.true)) i
end
def _root_.Nat.Packet.row [Fintype A] (u : A → _) i x :=
  ∑ a, u a * P.out a i x
section
variable [Finite A]
theorem _root_.Nat.Packet.typed_proj a b : P.env.Typed (P.angle.side b) (· a b) :=
  fun _ _ h => h a b le_rfl
theorem _root_.Nat.Packet.typed_sig a b i : P.env.Typed (P.angle.side b) <| P.sig a b i :=
  P.typed_proj .. |>.post fun x => P.leaf.infer1.sig x i
theorem _root_.Nat.Packet.typed {Y} (f : P.Assign → Y) : P.env.Typed P.angle.all f :=
  fun _ _ h =>
  congrArg.infer1 (funext fun a => funext fun b => h.infer2 <| P.angle.side_le b)
end
theorem _root_.Nat.Packet.typed_row [Fintype A] u i :
    P.env.Typed P.angle.all <| P.row u i :=
  P.typed.infer1
variable [NumberField K] [Fintype A] (a) (s : Slot K) (u)
def _root_.Nat.Packet.markerWin b i :=
  Cone.Env.Win.marker.infer1 (fun x => s.σ⁻¹ • _) <| P.typed_sig a b i |>.post _
def _root_.Nat.Packet.marker h :=
  ∑ b, ∑ i, Real.testWin (P.markerWin a s b i) (P.angle.leaf s.band) h
def _root_.Nat.Packet.markers (s : A → Multiset ..) h :=
  ∑ a, (s a |>.map (P.marker a · h)).sum
def _root_.Nat.Packet.rowTap : q.Fin → ℕ → P.env.Tap K := fun i m =>
  .mk P.angle.cut _ (P.typed_row u i) m
def _root_.Nat.Packet.tap h (m := 0) :=
  ∑ i, Real.testTap (P.rowTap u i m) h
def _root_.Nat.Packet.taps (B : Matrix A A <| _) (h : FnR A) (m := 0) :=
  ∑ a, P.tap (B a) (h a) m
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι u} {L : Ultrafilter.Series u} {W : L.World} {X Y : TyOn ι} {A : Cone.Env.Each X} {B :
  Cone.Env.Each Y} [FiniteNE.Each X] [FiniteFamily Y] {z} {R : L.Read A} {S : L.Read B}
theorem _root_.Ultrafilter.Series.World.sees_left :
    W.Sees (R.left B) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees R fun i w => z i w |>.1 :=
  Filter.Eventually.sees_comap (by simp)
theorem _root_.Ultrafilter.Series.World.sees_right :
    W.Sees (S.right A) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees S fun i w => z i w |>.2 :=
  Filter.Eventually.sees_comap (by simp)
variable (R S) in
def _root_.Ultrafilter.Series.Read.prod :=
  R.left B ⊔ S.right A
theorem _root_.Ultrafilter.Series.World.sees_prod :
    W.Sees (R.prod S) z ↔
      W.Sees R fun i w => z i w |>.1 ∧ W.Sees S fun i w => z i w |>.2 := by
  rw [Ultrafilter.Series.Read.prod, Ultrafilter.Series.World.sees_sup,
    Ultrafilter.Series.World.sees_left, Ultrafilter.Series.World.sees_right, and_and_and_comm,
    and_self]
  exact
    and_iff_right_of_imp fun h =>
      Ultrafilter.Series.World.assigns_prod.mpr <| .intro h.1.assigns h.2.assigns
variable (R S)
theorem _root_.Ultrafilter.Series.Read.prod_cost : (R.prod S).cost = R.cost + S.cost :=
  Ultrafilter.Series.Read.cost_prod ..
variable {κ} [Fintype κ] {X : κ → TyOn ι} [∀ j, ∀ i, Finite (X j i)]
  [∀ j, ∀ i, Nonempty (X j i)] {A : ∀ j, ∀ i, Cone.Env (X j i)} (R : ∀ j, L.Read (A j))
def _root_.Ultrafilter.Series.Read.pi : L.Read fun i => Function.Each.envPi fun xc => A xc i :=
  Finset.univ.sup fun j => R j |>.comap fun _ x => x j
variable {R} in
theorem _root_.Ultrafilter.Series.World.sees_pi {x} :
    W.Sees (Ultrafilter.Series.Read.pi R) x ↔ ∀ j, W.Sees (R j) fun i w => x i w j := by
  simp [Ultrafilter.Series.Read.pi, Ultrafilter.Series.Read.sup_pi,
    Ultrafilter.Series.World.supplies_pi, Ultrafilter.Series.World.assigns_pi]
  conv_rhs =>
    enter [j]
    rw [← Ultrafilter.Series.Read.mk_rep <| R j, Ultrafilter.Series.World.sees_mk]
  grind
theorem _root_.Ultrafilter.Series.Read.pi_cost :
    (Ultrafilter.Series.Read.pi R).cost = ∑ j, (R j).cost :=
  Ultrafilter.Series.Read.cost_pi R
theorem _root_.Ultrafilter.Series.Read.cost_tap_id_pi a :
    (Plane.readTap a fun _ => id :
          Ultrafilter.Series.Read L fun i => Function.Each.envPi fun xc => A xc i).cost =
      ∑ j, (Plane.readTap a fun _ => id : Ultrafilter.Series.Read L <| A j).cost := by
  rw [Ultrafilter.Series.Read.pi_cost.infer1.symm]
  congr
  exact Ultrafilter.Series.Read.ext <| by simp_all
      [Ultrafilter.Series.World.sees_pi, Ultrafilter.Series.World.sees_tap,
    Ultrafilter.Series.World.assigns_pi.mp, Ultrafilter.Series.World.known_pi]
theorem _root_.LE.le.cost_tap_id_atom_up {I X} [FiniteNE X] {h} :
    0 ≤ h →
      (h.coneUp.readTap fun _ => id :
            Ultrafilter.Series.Read L fun _ => Cone.Sector.atom I X).cost =
        u.asymptoticConst (I.mass * h * Real.log (Nat.card X)) :=
  by simp_all [Ultrafilter.Series.Read.cost_tap_atom, Ultrafilter.Asymptotic.mk_const]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
open BigOperators
lemma _root_.Beal.expect_pi_eval {ι} [Fintype ι] {X : ι → _} [Fintype.Each X]
    [Nonempty.Each X] [Fintype (∀ i, X i)] i (f : _ → ℝ) :
    𝔼 x : ∀ i, X i, f (x i) = 𝔼 y, f y := by
  refine
    Trans.trans (Fintype.expect_equiv Equiv.piSplitAt.infer2 _ (fun p => f p.1) (by simp)) ?_
  simp [← Finset.univ_product_univ, Finset.expect_product]
section
variable (g : Angle) (D)
lemma _root_.Angle.leaf_len_ge : D.len ≤ (g.leaf D).len := by
  apply Real.log_le_log (D.hi_pos.div_pos D.pos)
  rw [D.pos.div_le_div_iff₀ g.leaf.infer1.pos, Angle.leaf_lo, Angle.leaf_hi]
  nlinarith [g.pos.mul_pos D.pos, D.hi_pos]
lemma _root_.Angle.leaf_len_le : (g.leaf D).len ≤ D.len + 3 * g.η := by
  have l : 0 < (1 - g.η) / 2 := by linarith [g.small]
  have := g.pos
  rw [Band.len, Angle.leaf_hi, Angle.leaf_lo, mul_div_mul_comm,
    Real.log_mul (by positivity) (D.hi_pos.div_pos D.pos), Band.len, add_comm,
    add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  simp [l.div_le_iff₀]
  nlinarith [g.small]
end
variable {K} [Field K] [NumberField K] {q A} (P : Nat.Packet K q A) [Fintype A]
lemma _root_.Nat.Packet.markers_pure s h : P.markers s h |>.Pure := by
  simp [Nat.Packet.markers]
  intro a
  induction s a using Multiset.induction_on
  simp
  simp_all [Nat.Packet.marker, Nat.Packet.markerWin, Cone.Env.Win.marker]
def _root_.Nat.Packet.taps_taps B h m : P.taps B h m |>.Taps := by
  simp [Nat.Packet.taps, Nat.Packet.tap]
lemma _root_.Nat.Packet.markers_zero h : P.markers 0 h = 0 := by simp [Nat.Packet.markers]
variable (a s)
lemma _root_.Nat.Packet.scale_marker h g : (P.marker a s h).scale g = P.marker a s (g * h) :=
  by simp [Nat.Packet.marker]
attribute [simp] Nat.Packet.markers_zero Nat.Packet.scale_marker
lemma _root_.Nat.Packet.fee_marker_le h {ε} (_ : (P.leaf a).Shaped ε) : let := P.angle.leaf s.band
      (P.marker a s h).fee ≤
        2 * P.angle.ω * q * this.width *
          (Real.windowPricePsi (this.lo / this.hi) +
            (((P.leaf a).width + ABC.logRootDiscriminant K / 2 -
                Real.log (2 * Real.pi * Real.exp 1) / 2) +
              ε)) := by
  intro D
  let W i := 1 + 𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ <| P.leaf a |>.sig x i‖ ^ 2
  rw [(by
      have cm b i : (P.markerWin a s b i).cut.I.mass = P.angle.ω := P.angle.mass_side b
      have hm b i : (P.markerWin a s b i).rms = Real.log (W i) / 2 := by
        simp [Nat.Packet.markerWin, Cone.Env.Win.marker, Cone.Env.Win.rms]
        congr 2
        apply Eq.trans.infer1 <| RingHom.expect_comp s.σ⁻¹.toRingHom _
        congr
        ext σ
        let := Fintype.ofFinite P.Assign
        let f' y := (fun ξ₁ => ‖σ <| s.σ⁻¹ • ξ₁‖ ^ 2) <| P.leaf a |>.sig y i
        exact
          (Beal.expect_pi_eval (X := fun a => Bool → (P.leaf a).α) ..).trans
            (Beal.expect_pi_eval b f')
      simp [Nat.Packet.marker, hm, cm, D, two_mul] :
      P.marker.infer3.fee =
        2 *
          ∑ i,
            P.angle.ω * D.width * (Real.windowPricePsi (D.lo / D.hi) + Real.log (W i) / 2))]
  obtain rfl | hq := eq_or_ne q 0
  simp
  have : NeZero q := by solve_by_elim
  simp [Finset.mul_sum.infer3.symm, ← Fintype.card_mul_expect, Finset.expect_add_distrib,
    ← Finset.expect_div, ← mul_assoc, mul_right_comm.infer1 D.width q]
  have := P.angle.omega_pos
  have := D.width_pos
  gcongr
  have hW i : 0 < W i := by positivity
  apply
    (div_le_div_of_nonneg_right
        (by
          have :=
            strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (p := W) (w :=
              q⁻¹)
          simp_all [Finset.expect_eq_sum_div_card, Finset.mul_sum, div_eq_inv_mul] :
          𝔼 i, _ ≤ Real.log (𝔼 i, W i))
        (by norm_num)).trans
  rwa [Finset.expect_add_distrib, Finset.univ_nonempty.expect_const]
end
  -- Revised for ShortFLT6, adapted from OpenAI.
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {ι u} {L : Ultrafilter.Series u} {W : L.World} {X Y Z : TyOn ι}
  [FiniteGroups X] [FiniteGroups Y] [FiniteGroups Z] {I a} {P : Cone.Sector.Probe L I X}
  {Q x y} {f : ∀ i, X i →+ Y i}
lemma _root_.Ultrafilter.Series.World.Has.post_tapSeq {s}
    (hx : W.Has (Cone.Sector.Probe.tapSeq s : I.Probe L X) x) (g : ∀ i, X i → _) :
    W.Has (Cone.Sector.Probe.tapSeq s : I.Probe L Y) fun i ω => g i <| x i ω := by
  simp_all [Ultrafilter.Series.World.has_tapSeq, Ultrafilter.Series.World.Known.map]
def _root_.Cone.Sector.Probe.push (P : I.Probe L X) (f : ∀ i, X i →+ Y i) :=
  (Cone.Sector.Probe.tapSeq fun xc => Real.coneUp (P.exists_le_tapSeq.choose xc)) |>.transfer f
    P
section
variable (hf : ∀ i, Function.Surjective <| f i) (hp : Plane.probeTap a ≤ P)
include hf
lemma _root_.Ultrafilter.Series.World.has_push :
    W.Has (P.push f) y ↔ ∃ x, W.Has P x ∧ (fun i ω => f i <| x i ω) = y := by
  rw [Cone.Sector.Probe.push, W.has_transfer]
  constructor <;> intro ⟨x, hx, ht⟩
  refine
    ⟨_,
      (ht.post_tapSeq fun xc => Function.surjInv (hf xc)) |>.mono
          P.exists_le_tapSeq.choose_spec |>.add
        hx,
      ?_⟩
  simp [Function.surjInv_eq]
  subst ht
  use x
  simp_all
  exact W.has_zero
include hp
lemma _root_.LE.le.pull_le_iff_le_push : Q.pull a f ≤ P ↔ Q ≤ P.push f := by
  simp_all [LE.le, Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_push hf]
lemma _root_.LE.le.tap_le_push : a.probeTap ≤ P.push f := by
  rwa [← hp.pull_le_iff_le_push hf, Plane.pull_tap]
end
lemma _root_.LE.le.push_eq_of_exact (g : ∀ i, Z i →+ _) :
    (∀ i, Function.Surjective <| f i) →
      (∀ i, Function.Exact (g i) <| f i) →
        a.probeTap ≤ P →
          Q.pull a f ≤ P → P.cap a = Q.cap a + (P.pull a g).cap a → P.push f = Q := by
  intro hf h hp hq hc
  have : (P.push f).cap a = Q.cap a
  rw [← LE.le.cap_pull_of_surjective _ _ (hp.tap_le_push hf) (Filter.Eventually.of_forall hf),
    (by
      apply le_antisymm <;> intro W x <;>
        rw [Ultrafilter.Series.World.has_transfer, Ultrafilter.Series.World.has_pull,
          Ultrafilter.Series.World.has_push hf]
      refine fun ⟨z, hz, hx⟩ => ⟨?_, _, hx, ?_⟩
      exact ((hx.mono hp).add (hz.post_tapSeq (g ·))).congr
          <| Filter.Eventually.of_forall fun i => funext fun _ => sub_add_cancel.infer2
      exact funext fun i => funext fun ω => by rw [map_sub, (h i _).mpr ⟨_, rfl⟩, sub_zero]
      intro ⟨hx, b, hb, hbe⟩
      refine ⟨_, (hx.sub (hb.mono hp)).post_tapSeq fun xc => Function.invFun (g xc), hb.congr ?_⟩
      refine Filter.Eventually.of_forall fun i => funext fun ω => ?_
      have hr : x i ω - b i ω ∈ Set.range (g i) :=
        (h i _).mp (by simpa only [map_sub, sub_eq_zero] using congrFun (congrFun hbe.symm i) ω)
      rw [Pi.sub_apply, Pi.sub_apply, Function.invFun_eq hr, sub_sub_cancel] :
      P.push.infer1.pull a f = P.transfer g (Plane.probeTap a)),
    Cone.Sector.Probe.cap, le_rfl.len_transfer, LE.le.defect_tap_right Plane.tap_le_pull.infer3,
    sub_right_comm]
  exact sub_eq_of_eq_add hc
  exact (LE.le.eq_of_len (hp.pull_le_iff_le_push hf hq) (sub_left_inj.mp this.symm)).symm
end
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.LE.le.raise_bot {ι u} {L : Ultrafilter.Series u} {X : TyOn ι}
    [FiniteFamily X] {A : Cone.Env.Each X} {t} :
    0 ≤ t → (⊥ : Ultrafilter.Series.Read L A).raise t = t.coneUp.readTap fun _ => id :=
        fun ht => Ultrafilter.Series.Read.ext <| by simp_all
        [ht.sees_raise, Ultrafilter.Series.World.Assigns.assigns_shift_iff,
      Ultrafilter.Series.World.sees_tap]
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {B} [Field B] [CharZero B] {p} (L : Nat.Primes.LocalModel B p) (I)
  (S : Profile.Shape)
def _root_.Nat.Primes.LocalModel.μShape b :=
  MeasureTheory.Measure.sum (L.μ I <| b / S.w ·)
@[simp]
lemma _root_.Nat.Primes.LocalModel.μShape_id b : L.μShape I .id b = L.μ I b := by
  simp [Nat.Primes.LocalModel.μShape]
abbrev _root_.Nat.Primes.LocalModel.Screen :=
  Cone.Sector.Probe L.series I fun xc => S.X (L.R xc)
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
variable {B} [Field B] [CharZero B] {p} {L : Nat.Primes.LocalModel B p} {I J : Cone.Sector}
  {S a b h s t k} {f g j : ℝ → ℝ}
def _root_.Real.bend (h k : ℝ) : FnR ℝ → FnR ℝ := fun f r => Max.max h <| f r - k / r
def _root_.Real.gLine a b s :=
  Real.bend a s fun _ => b
lemma _root_.LT.lt.radial_line : 0 < s → Real.Radial a (a.gLine b s) :=
  LT.lt.hinge.infer2
lemma _root_.Real.Radial.radial_bend_pos :
    Real.Radial a f → 0 < k → Real.Radial h (h.bend k f) := fun hf hk => by
      apply (hk.hinge h hf.bdd.choose).of_le _ (fun _ _ => le_max_left.infer2) (by grind)
      have := hf.measurable
      fun_prop
lemma _root_.Real.Radial.radial_bend :
    a.Radial f → a ≤ h → 0 ≤ k → Real.Radial h (h.bend k f) := by
  intro hf hh hk
  obtain hk | rfl := hk.lt_or_eq
  exact hf.radial_bend_pos hk
  unfold Real.bend
  simpa using hf.raise hh
class _root_.MeasureTheory.Measure.Spectrum (μ : MeasureTheory.Measure ℝ) where
  positive : ∀ᵐ r ∂μ, 0 < r
  «tail» l : 0 < l → μ (Set.Ici l) < ∞
variable (μ : MeasureTheory.Measure ℝ)
def _root_.Function.gCost (f g : FnR ℝ) :=
  ∫ r, Max.max (f r - g r) 0 ∂μ
lemma _root_.Nat.Primes.LocalModel.G.cost_nonneg : 0 ≤ f.gCost μ g :=
  MeasureTheory.integral_nonneg fun _ => le_max_right ..
@[simp]
lemma _root_.MeasureTheory.Measure.cost_self f : Function.gCost μ f f = 0 := by
  simp [Function.gCost]
section
variable [μ.Spectrum]
lemma _root_.Nat.Primes.LocalModel.G.cost_congr {F G} :
    (∀ r, 0 < r → Max.max (f r - g r) 0 = (Max.max (F r - G r)) 0) →
      f.gCost μ g = Function.gCost μ F G :=
  fun h => MeasureTheory.integral_congr_ae <| MeasureTheory.Measure.Spectrum.positive.mono h
lemma _root_.Nat.Primes.LocalModel.G.cost_of_le : (∀ r, 0 < r → f r ≤ g r) → f.gCost μ g = 0 :=
  by grind [μ.cost_self g, Nat.Primes.LocalModel.G.cost_congr]
def _root_.MeasureTheory.Measure.integral_le (hf : μ.Integrable f) (hg : μ.Integrable g)
    (h : ∀ r, 0 < r → _ ≤ g r) :=
  MeasureTheory.integral_mono_ae hf hg <| MeasureTheory.Measure.Spectrum.positive.mono h
lemma _root_.MeasureTheory.Measure.cost_of_ge (h : ∀ r, 0 < r → g r ≤ f r) :
    f.gCost μ g = ∫ r, f r - g r ∂μ := by
  refine MeasureTheory.integral_congr_ae (MeasureTheory.Measure.Spectrum.positive.mono (by grind))
variable (hf : Real.Radial a f)
include hf
def _root_.Real.Radial.cost_base :=
  μ.cost_of_ge fun _ hr => hf.le hr
lemma _root_.Real.Radial.integrable_base : μ.Integrable (f · - a) :=
  hf.integrable MeasureTheory.Measure.Spectrum.positive MeasureTheory.Measure.Spectrum.tail
lemma _root_.Real.Radial.cost_int_of_le :
    b.Radial g → a ≤ b → μ.Integrable fun r => Max.max (f r - g r) 0 := by
  intro hg hab
  apply
    (hf.integrable_base μ).mono'
      ((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable
  exact MeasureTheory.Measure.Spectrum.positive.mono fun r hr => by grind
      [Real.norm_of_nonneg, Pi.sub_apply, hf.le hr, hg.le hr]
variable (hf : a.Radial f) (hg : a.Radial g)
include hf hg
def _root_.Real.Radial.cost_int :=
  hf.cost_int_of_le μ hg le_rfl
lemma _root_.Real.Radial.cost_triangle :
    a.Radial j → f.gCost μ j ≤ f.gCost μ g + g.gCost μ j := fun hj => by
      apply
        MeasureTheory.integral_add (hf.cost_int μ hg) (hg.cost_int μ hj) ▸
          μ.integral_le (hf.cost_int μ hj) ((hf.cost_int μ hg).add (hg.cost_int μ hj))
      grind [Pi.add_apply]
lemma _root_.Real.Radial.cost_eq_sub :
    f.gCost μ g = Function.gCost μ (f ⊔ g) a - g.gCost μ a := by
  refine
    (hf.sup hg).cost_base μ ▸
      hg.cost_base μ ▸
        MeasureTheory.integral_sub ((hf.sup hg).integrable_base μ) (hg.integrable_base μ) ▸
          MeasureTheory.integral_congr_ae
            (MeasureTheory.Measure.Spectrum.positive.mono (by grind))
end
variable [Bose] in
instance : MeasureTheory.Measure.Spectrum <| L.μShape I S b
    where
  positive :=
    MeasureTheory.Measure.ae_sum_iff.mpr fun _ =>
      MeasureTheory.ae_mono L.bose.μ_le_logHaar.infer2 Profile.logHaar_ae_pos
  «tail» l
    hl := by
    simpa only [Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.sum_apply.infer1
        measurableSet_Ici,
      tsum_fintype] using ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl
abbrev _root_.Nat.Primes.LocalModel.gQ (L : p.LocalModel B) I S (a b s : ℝ) :
    L.Screen I S :=
  L.query I S a.coneUp b.coneUp s
lemma _root_.LE.le.up_le : a ≤ h → ∀ r ∈ I, r.temp a.coneUp ≤ r.temp (Real.coneUp h) :=
  by simp_all
section
variable [Bose]
lemma _root_.LE.le.tap_le_q :
    0 ≤ s → a.coneUp.probeTap ≤ Nat.Primes.LocalModel.gQ L I S a b s :=
  L.bose.tap_le_query
lemma _root_.LE.le.q_floor (hs : 0 ≤ s) (hh : a ≤ h) :
    Nat.Primes.LocalModel.gQ L I S a b s ⊔ h.coneUp.probeTap =
          Nat.Primes.LocalModel.gQ L I S h b s := L.bose.query_floor hs hh.up_le
lemma _root_.LE.le.q_le_tap :
    0 ≤ s → a ≤ h → b ≤ h → Nat.Primes.LocalModel.gQ L I S a b s ≤ h.coneUp.probeTap :=
  fun hs ha hb =>
  Trans.trans (L.bose.query_le_taps hs)
    (sup_le (Cone.Sector.Probe.tap_mono ha.up_le) (Cone.Sector.Probe.tap_mono hb.up_le))
lemma _root_.LE.le.q_eq_tap :
    0 ≤ s → b ≤ a → Nat.Primes.LocalModel.gQ L I S a b s = a.coneUp.probeTap := fun hs h =>
  le_antisymm (hs.q_le_tap le_rfl h) hs.tap_le_q
lemma _root_.LE.le.gQ_mono (hb : b ≤ h) (ht : 0 ≤ t) (hs : t ≤ s) :
    Nat.Primes.LocalModel.gQ L I S a b s ≤
            Nat.Primes.LocalModel.gQ L I S a h t := L.bose.query_mono ht hs hb.up_le
lemma _root_.LE.le.shift_q (hs : 0 ≤ s) t :
    (Nat.Primes.LocalModel.gQ L I S a b s).shift t.coneUp =
      Nat.Primes.LocalModel.gQ L I S (a + t) (b + t) s := by
  unfold Nat.Primes.LocalModel.gQ
  simp_all [L.bose.shift_query, Cone.up_add]
lemma _root_.LT.lt.cap_q (hs : 0 < s) : (Nat.Primes.LocalModel.gQ L I S a b s).cap a.coneUp =
        Ultrafilter.asymptoticConst _
          (Function.gCost (L.μShape I S 1) (a.gLine b s) <| a) := by
  rw [(by
      rw [hs.radial_line.cost_base _]
      exact MeasureTheory.integral_congr_ae
          (MeasureTheory.Measure.Spectrum.positive.mono (fun r _ => by
          dsimp
          rw [Real.gLine, Real.bend, max_sub_sub_right.infer3.symm, sub_self, sub_right_comm,
            max_comm])) :
      Function.gCost .. = ∫ r, max.infer2 ∂_),
    Nat.Primes.LocalModel.μShape, MeasureTheory.Measure.sum_fintype,
    MeasureTheory.integral_finsetSum_measure fun _ _ => L.bose.integrable_hinge _ _ _ hs,
    map_sum, L.bose.cap_query S hs.le]
  congr
  ext d
  simpa [Cone.up_sub, mul_comm] using
    L.bose.cap_ask I a.coneUp (b - a) (one_div_pos.mpr (mod_cast S.pos d)) hs
lemma _root_.LT.lt.defect_q_tap (hs : 0 < s) (hh : a ≤ h) :
    (Nat.Primes.LocalModel.gQ L I S a b s).defect h.coneUp.probeTap =
          Ultrafilter.asymptoticConst _
            (Function.gCost (L.μShape I S 1) (a.gLine b s) <| h) := by
  rw [Cone.Sector.Probe.defect, hs.le.q_floor hh, ← Cone.Sector.Probe.cap, hs.cap_q]
  apply congrArg.infer1 <| Nat.Primes.LocalModel.G.cost_congr ..
  unfold Real.gLine Real.bend
  grind
end
structure _root_.Nat.Primes.LocalModel.Score (L : p.LocalModel B) c k where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-k)
variable {c d}
lemma _root_.Nat.Primes.LocalModel.Score.nonneg (hc : L.Score c k) : 0 ≤ k := by
  simpa [hc.av] using L.av_le_one hc.mem
lemma _root_.Nat.Primes.LocalModel.Score.mul :
    L.Score c k → L.Score d t → L.Score (c * d) (k + t) :=
        fun hc hd => ⟨hc.mem.mul_mem hd.mem, by grind [hc.av, hd.av, neg_add, Real.exp_add]⟩
lemma _root_.Nat.Primes.LocalModel.G.score_one : L.Score 1 0 := ⟨L.O.one_mem, by simp⟩
section
variable (L : p.LocalModel B)
lemma _root_.Nat.Primes.LocalModel.exists_score : 0 < k → ∃ c, L.Score c k := fun _ => by
  choose c hc using L.onto _ Real.exp_pos.infer1
  exact ⟨c, L.mem_O_of_lt (by simp_all), hc⟩
abbrev _root_.Nat.Primes.LocalModel.sc (S : Profile.Shape) c i :=
  S.scale <| L.red i c
end
lemma _root_.Nat.Primes.LocalModel.G.pull_one (P : L.Screen I S) a :
    P.pull a.coneUp (L.sc S 1) = P ⊔ Plane.probeTap (Real.coneUp a) := Cone.Sector.Probe.ext
        <| by simp [Ultrafilter.Series.World.has_pull, and_comm, Nat.Primes.LocalModel.sc]
lemma _root_.Nat.Primes.LocalModel.Score.pull_sc_mul (hc : L.Score c k) (hd : L.Score d t)
    (P : L.Screen I S) a :
    (P.pull a.coneUp (L.sc S c)).pull a.coneUp (L.sc S d) =
      P.pull (Real.coneUp a) (L.sc S (c * d)) := by
  apply Cone.Sector.Probe.ext
  intros
  simp [Ultrafilter.Series.World.has_pull, Ultrafilter.Series.World.has_tap]
  intros ht ha
  rw [and_iff_right <| .intro ht.map.infer1 ha.map.infer1]
  constructor <;> refine fun h => h.congr ?_ <;>
      filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] <;>
    grind [L.red_mul, S.scale_mul_apply]
lemma _root_.LE.le.pull_sc_sup_tap (hh : a ≤ h) (P : L.Screen I S) c :
    (P ⊔ a.coneUp.probeTap).pull h.coneUp (L.sc S c) =
      P.pull (Real.coneUp h) (L.sc S c) := by
  simp [Cone.Sector.Probe.pull_sup]
  exact
    Trans.trans (LE.le.probePull_mono _ (Cone.Sector.Probe.tap_mono hh.up_le))
      (Trans.trans Plane.pull_tap.infer2 h.coneUp.tap_le_pull.infer2)
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open scoped Topology
variable {B} [Field B] [CharZero B] {p} {L : Nat.Primes.LocalModel B p} {I J S}
  {a b h k s : ℝ} {f g : FnR ℝ} {c} {P R : L.Screen I S}
lemma _root_.Real.Radial.gTendsto_cost μ [MeasureTheory.Measure.Spectrum μ] {α} {l : Filter α}
    [l.IsCountablyGenerated] {j : α → FnR ℝ} :
    a.Radial f →
      (∀ᶠ i in l, Measurable (j i) ∧ ∀ r, 0 < r → a ≤ j i r) →
        (∀ r, 0 < r → l.Tendsto (fun i => Max.max (f r - j i r) 0) (𝓝 (Max.max (f r - g r) 0))) →
          l.Tendsto (f.gCost μ <| j ·) (𝓝 (f.gCost μ g)) := fun hf hj h => by
            apply
              MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _
                (hf.integrable_base μ) (MeasureTheory.Measure.Spectrum.positive.mono h)
            exact hj.mono fun i hi => hf.measurable.sub hi.1 |>.max measurable_const
                |>.aestronglyMeasurable
            exact hj.mono fun i hi => MeasureTheory.Measure.Spectrum.positive.mono fun r hr => by
                grind
                [Real.norm_of_nonneg, hf.le hr]
inductive _root_.Real.Span a : (ℝ → ℝ) → L.Screen .. → Prop
  | atom {b s : ℝ} (hs : 0 < s) : Span a (b - s * ·) <| Nat.Primes.LocalModel.gQ L I S a b s
  | hi {f g P R : _} : Span a f P → Span a g R → Span a (f ⊔ g) (P ⊔ R)
  | lo {f g P R : _} : Span a f P → Span a g R → Span a (f ⊓ g) (P ⊓ R)
def _root_.Real.gClip : ℝ → FnR ℝ → FnR ℝ := fun a f r => Max.max a <| f r⁻¹
lemma _root_.Nat.Primes.LocalModel.G.clip_hi : a.gClip (f ⊔ g) = a.gClip f ⊔ a.gClip g := by
  funext
  simp [Real.gClip]
  ac_rfl
section
section
variable (hf : a.Span f P)
include hf
lemma _root_.Real.Span.radial : h.Radial (h.gClip f) := by
  induction hf <;> rename_i x y
  exact y.radial_line
  exact Nat.Primes.LocalModel.G.clip_hi ▸ x.sup y
  convert x.inf y
  exact sup_inf_left.infer3
lemma _root_.Real.Span.anti : Antitone f := by
  induction hf <;> rename_i x y
  exact fun _ _ h => sub_le_sub_left (by simp_all) _
  exact x.max y
  exact x.min y
lemma _root_.Real.Span.cross h : ∃ u, f u = h := by
  induction hf
  rename_i b s hs
  exact ⟨(b - h) / s, by grind⟩
  all_goals
    rename_i hf hg x y
    choose x hx using x
    choose y hy using y
    rcases le_total y x with e | e <;> simp <;> grind [hf.anti e, hg.anti e]
end
variable [Bose] (hf : a.Span f P)
include hf in
lemma _root_.Real.Span.cap_le :
    P.cap a.coneUp ≤
      Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
        (((Function.gCost (L.μShape I S 1)) (a.gClip f)) a) := by
  let ⟨b, hb⟩ := NoMinOrder.exists_lt a
  rw [(by
      apply Nat.Primes.LocalModel.G.cost_congr
      grind [Real.gClip] : Function.gCost .. = Function.gCost.infer1 (Real.gClip b f) a),
    ←
    LE.le.defect_tap_right <| by
      induction hf
      rename_i hs
      exact hs.le.tap_le_q
      order
      simp_all]
  have hl : Filter.Tendsto (a - ·) (𝓝[>] 0) <| _
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using @Filter.tendsto_id ℝ (𝓝 0) |>.const_sub a
  have := hl.eventually hb.le_mem_nhds
  have ht : Filter.Tendsto (fun δ => Function.gCost (L.μShape I S 1) (Real.gClip b f) _) .. :=
    hf.radial.gTendsto_cost _ (this.mono (by simp_all)) fun _ _ =>
      hl.const_sub.infer1 |>.max tendsto_const_nhds
  refine Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let ⟨δ, ⟨hb, hd⟩, hy⟩ :=
    ((this.and self_mem_nhdsWithin).and <|
        ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).exists
  apply le_trans _ (Ultrafilter.Asymptotic.const_le.mpr hy)
  clear ht hy
  suffices
    ∀ h,
      a ≤ h →
        P.defect (Plane.probeTap (Real.coneUp h)) ≤
          Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
            ((Function.gCost (L.μShape I S 1) <| Real.gClip b f) fun _ => h - δ)
    from by grind
  have major {h u} (hh : a ≤ h) :
    f u ≤ h → ∀ᶠ s in Filter.atTop, P ≤ Nat.Primes.LocalModel.gQ L I S h (h + s * u) s
  intro hu
  induction hf
  rename_i t ht
  filter_upwards [Filter.eventually_ge_atTop t] with s hts
  have := ht.trans_le hts
  calc
    _ ≤ _ :=
      Trans.trans (le_sup_left.trans_eq (ht.le.q_floor hh))
        (LE.le.gQ_mono (sub_le_iff_le_add.mp hu) ht.le le_rfl)
    _ ≤ Nat.Primes.LocalModel.gQ L I S h .. ⊔ _ := by
      convert
        L.bose.query_interp (c := h.coneUp) (d := h + s * u |>.coneUp) le_rfl this.le
          ⟨(by positivity), this.div_le_one.mpr hts⟩ using
        1
      simp [← Cone.up_mul, ← Cone.up_add]
      grind
    _ ≤ _ := by
      simpa only [le_rfl.q_eq_tap le_rfl] using this.le.tap_le_q.sup_le le_rfl
  rename_i x y
  filter_upwards [x (le_sup_left.trans hu), y (le_sup_right.trans hu)] using by simp_all
  rename_i x y
  rcases min_le_iff.mp hu with h | h
  exact x h |>.mono fun _ => inf_le_left.trans
  exact y h |>.mono fun _ => inf_le_right.trans
  intro h hh
  let ⟨n, hn⟩ := Archimedean.arch (f 0 - h) hd
  induction n generalizing h
  simp at hn
  rw [Cone.Sector.Probe.defect_eq_zero.mpr
      (by
        let ⟨s, hs, hs'⟩ := (Filter.eventually_ge_atTop 0 |>.and <| major hh hn).exists
        grind [hs.q_eq_tap])]
  exact Ultrafilter.Asymptotic.const_nonneg.mpr Nat.Primes.LocalModel.G.cost_nonneg.infer1
  rename_i ih
  have hh' : h ≤ h + δ := by grind
  specialize ih _ (hh.trans hh') (by grind)
  simp at ih
  apply sub_le_sub_iff_right.infer1 |>.mp
  apply le_trans <| sub_le_sub_left ih _
  let ⟨u, hu⟩ := hf.cross h
  let ⟨s, hs, hq⟩ := (Filter.eventually_gt_atTop 0).and (major hh hu.le) |>.exists
  let R := Nat.Primes.LocalModel.gQ L I S h (h + s * u) s
  trans R.defect h.coneUp.probeTap - R.defect (h + δ).coneUp.probeTap
  have : ∀ Z, R.defect _ = R.defect Z - P.defect Z
  intro
  unfold Cone.Sector.Probe.defect
  rw [sup_assoc.infer3.symm, sup_eq_left.mpr hq, sub_sub_sub_cancel_right]
  have : _ ≤ R.defect (P ⊔ h.coneUp.probeTap) :=
    le_rfl.probeDefect_mono ((Cone.Sector.Probe.tap_mono hh'.up_le).sup_le_sup_left _)
  grind
  rw [hs.defect_q_tap le_rfl, hs.defect_q_tap hh', map_sub.infer3.symm, map_sub.infer3.symm,
    Ultrafilter.Asymptotic.const_le]
  have hb' := hb.trans <| sub_le_sub_right hh _
  have := hs.radial_line (a := h) (b := h + s * u)
  have h₁ := this.cost_int (L.μShape I S 1) <| Real.radialConst.infer1
  have h₂ := this.cost_int_of_le (L.μShape I S 1) Real.radialConst.infer1 hh'
  have h₃ := hf.radial.cost_int_of_le (L.μShape I S 1) Real.radialConst.infer1 hb'
  have :=
    hf.radial.cost_int_of_le (L.μShape I S 1) Real.radialConst.infer1
      (hb'.trans (sub_le_self _ hd.le))
  refine
    MeasureTheory.integral_sub h₁ h₂ ▸
      MeasureTheory.integral_sub h₃ this ▸
        MeasureTheory.Measure.integral_le _ (h₁.sub h₂) (h₃.sub this) fun r hr => ?_
  rcases le_total _ u with hl | hr
  have : h ≤ b.gClip f r := Trans.trans (hu.ge.trans (hf.anti hl)) le_max_right.infer2
  grind
  have := hr.mul_le_mul_of_nonneg_left hs.le
  unfold Real.gLine Real.bend
  grind
include hf in
lemma _root_.Real.Span.cap :
    P.cap a.coneUp =
      Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
        (((Function.gCost (L.μShape I S 1)) (a.gClip f)) a) := by
  induction hf
  rename_i hs
  exact hs.cap_q
  all_goals
    rename_i f g P R hf hg hp hr
    have :=
      add_eq_add_iff_eq_and_eq (hf.hi hg).cap_le (hf.lo hg).cap_le
        (by
          trans P.cap a.coneUp + R.cap a.coneUp
          simp [sub_add_sub_comm, Cone.Sector.Probe.len_sup_add_len_inf, Cone.Sector.Probe.cap]
          rw [hp, hr, map_add.infer3.symm, map_add.infer3.symm]
          erw [((hf.hi hg).radial (h := a)).cost_base (L.μShape I S 1),
            ((hf.lo hg).radial (h := a)).cost_base (L.μShape I S 1),
            (hf.radial).cost_base (L.μShape I S 1),
              (hg.radial).cost_base (L.μShape I S 1), ←
            MeasureTheory.integral_add
              (((hf.hi hg).radial (h := a)).integrable_base (L.μShape I S 1)) <|
              ((hf.lo hg).radial (h := a)).integrable_base (L.μShape I S 1),
            ←
            MeasureTheory.integral_add ((hf.radial).integrable_base (L.μShape I S 1)) <|
              (hg.radial).integrable_base (L.μShape I S 1)]
          grind [Real.gClip, Pi.inf_apply, Pi.sup_apply])
    grind
def _root_.Real.Span.defect (hg : a.Span g R) :
    P.defect R =
      Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
        (((Function.gCost (L.μShape I S 1)) (a.gClip f)) (a.gClip g)) := by
  simp [hf.radial.cost_eq_sub _ hg.radial, map_sub, Nat.Primes.LocalModel.G.clip_hi.symm, ←
    (hf.hi hg).cap, hg.cap.symm, Cone.Sector.Probe.defect, Cone.Sector.Probe.cap]
end
def _root_.Real.Rep a (f : FnR ℝ) (P : L.Screen I S) :=
  ∃ e, Real.Span a e P ∧ ∀ r, 0 < r → a.gClip e r = f r
lemma _root_.Real.Rep.congr : a.Rep f P → (∀ r, 0 < r → f r = g r) → a.Rep g P := by
  grind [Real.Rep]
lemma _root_.LT.lt.repAtom :
    0 < s → a.Rep (a.gLine b s) ((Nat.Primes.LocalModel.gQ L I S) a b s) := fun hs =>
  ⟨_, by solve_by_elim, by solve_by_elim⟩
lemma _root_.Real.Rep.sup : a.Rep f P → a.Rep g R → a.Rep (f ⊔ g) (P ⊔ R) := fun
    ⟨_, he, he'⟩ ⟨_, hj, hj'⟩ => ⟨_, by solve_by_elim, by simp_all
    [Nat.Primes.LocalModel.G.clip_hi]⟩
variable [Bose] (hf : a.Rep f P)
lemma _root_.Real.Rep.defect :
    a.Rep f P →
      a.Rep g R →
        P.defect R =
          Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
            (f.gCost (L.μShape I S 1) <| g) := by
  exact fun ⟨_, he, he'⟩ ⟨_, hj, hj'⟩ => by grind
      [he.defect hj, Nat.Primes.LocalModel.G.cost_congr]
include hf
lemma _root_.Real.Rep.shift t : Real.Rep (a + t) (f · + t) (P.shift t.coneUp) := by
  let ⟨g, he, he'⟩ := hf
  refine
    ⟨(g · + t), ?_, fun r hr => by
      dsimp
      exact he' r hr ▸ max_add_add_right.infer3⟩
  clear hf he'
  induction he
  rename_i hs
  rw [hs.le.shift_q]
  convert Real.Span.atom hs
  grind
  rename_i x y
  rw [Cone.Sector.Probe.shift_sup]
  convert x.hi y
  exact max_add_add_right.infer3.symm
  rename_i x y
  convert x.lo y
  exact min_add_add_right.infer3.symm
  exact (Cone.Sector.Probe.eq_shiftSeq (by
    simp_all [Cone.Sector.Probe.shift, Ultrafilter.Series.World.has_inf,
    Ultrafilter.Series.World.has_shiftSeq])).symm
lemma _root_.Real.Rep.pull (hh : a ≤ h) (hc : L.Score c k) : h.Rep (h.bend k f) (P.pull h.coneUp
    (L.sc S c)) := by
  let ⟨f, he, he'⟩ := hf
  refine ⟨fun r => f r - k * r, ?_, fun r hr => ?_⟩
  swap
  rw [Real.bend, ← he' r hr, Real.gClip, Real.gClip, max_sub_sub_right.infer3.symm,
    max_assoc.infer3.symm,
    max_eq_left <| Trans.trans (sub_le_self.infer1 (hc.nonneg.div_nonneg hr.le)) hh,
    div_eq_mul_inv]
  clear hf he'
  have : ∀ᶠ s in Filter.atTop, Monotone fun u => f u + s * u
  · induction he
    rename_i t _
    exact (Filter.eventually_ge_atTop t).mono fun s hs x y h => by nlinarith
    all_goals
      rename_i x y
      filter_upwards [x, y] with s x y
    simpa [max_add_add_right] using x.max y
    simpa [min_add_add_right] using x.min y
  obtain ⟨R, hg, hl⟩ :
    ∃ R, h.Span (fun u => f u - k * u) R ∧ P.pull h.coneUp (L.sc S c) ≤ R
  · clear this
    induction he
    rename_i hs
    rw [Cone.Sector.Probe.pull_raise.infer2 hh.up_le,
      L.bose.pull_query_scale hs.le hc.mem hc.av, LE.le.q_floor (hs.le.add_nonneg hc.nonneg) hh]
    refine ⟨_, ?_, le_rfl⟩
    convert Real.Span.atom (hs.add_pos_of_pos_of_nonneg hc.nonneg) using 1
    grind
    all_goals
      rename_i x y
      let ⟨_, hx, hx'⟩ := x
      let ⟨_, hy, hy'⟩ := y
    rw [Cone.Sector.Probe.pull_sup]
    exact ⟨_, by simpa [Pi.sup_def, max_sub_sub_right] using hx.hi hy, hx'.sup_le_sup hy'⟩
    refine
      ⟨_, ?_,
        le_inf (Trans.trans inf_le_left.probePull_mono.infer1 hx')
          (Trans.trans inf_le_right.probePull_mono.infer1 hy')⟩
    simpa [Pi.inf_def, min_sub_sub_right] using hx.lo hy
  refine hl.eq_of_len_le ?_ ▸ hg
  let ⟨x, hx⟩ := hg.cross h
  let ⟨s, hpos, hs⟩ := Filter.eventually_gt_atTop 0 |>.and this |>.exists
  let b := f x + s * x
  have := hpos.add_pos_of_pos_of_nonneg hc.nonneg
  have hq' : h.Span _ (Nat.Primes.LocalModel.gQ L I S h b _) := Real.Span.atom this
  apply sub_le_sub_iff_left ((Nat.Primes.LocalModel.gQ L I S) h ..).len |>.mp
  apply le_sup_left.len_mono.sub_le_sub_right _ |>.trans
  have :
    ((Nat.Primes.LocalModel.gQ L I S) a b s).pull .. =
      (Nat.Primes.LocalModel.gQ L I S) h ..
  rw [Cone.Sector.Probe.pull_raise.infer2 hh.up_le,
    L.bose.pull_query_scale hpos.le hc.mem hc.av, this.le.q_floor hh]
  rw [this.symm]
  apply Cone.Sector.Probe.defect_pull_le.infer2 _ _ |>.trans_eq
  rw [this, (Real.Span.atom hpos).defect he,
    show _ = (Nat.Primes.LocalModel.gQ L I S h ..).cap _ - R.cap _ from
      sub_sub_sub_cancel_right.infer3.symm,
    hq'.cap, hg.cap, map_sub.infer3.symm, hq'.radial.cost_base _, hg.radial.cost_base _, ←
    MeasureTheory.integral_sub (hq'.radial.integrable_base (L.μShape I S 1)) <|
      hg.radial.integrable_base (L.μShape I S 1)]
  refine
    congrArg _
      (MeasureTheory.integral_congr_ae
        (MeasureTheory.Measure.Spectrum.positive.mono fun r hr => ?_))
  rcases le_total r⁻¹ x with h | h <;>
    grind [Real.gClip, hc.nonneg.div_nonneg hr.le, hg.anti h, hs h]
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open scoped Topology
variable {B} [Field B] [CharZero B] {p} {L : Nat.Primes.LocalModel B p} {I J S}
  {a b h k s t : ℝ} {f g c} {P R : L.Screen I S}
section
def _root_.Real.Test a f P h s c k b :=
  ∃ X,
    Nat.Primes.LocalModel.gQ L I S b a 0 ≤ X ∧
      X ≤
          Nat.Primes.LocalModel.gQ L I S b a 0 ⊔
            Nat.Primes.LocalModel.gQ L I S b h s ∧
        X ⊔ a.coneUp.probeTap = P ∧ b.Rep (b.bend k f) (X.pull b.coneUp (L.sc S c))
structure _root_.Real.Cert a f (P : L.Screen I S) where
  radial : Real.Radial a f
  test :
    ∃ h s c k,
      0 < s ∧ L.Score c k ∧ 0 < k ∧ ∀ᶠ b in Filter.atBot, a.Test f P h s c k b
variable [Bose]
lemma _root_.Nat.Primes.LocalModel.Score.lower_pull (hc : L.Score c k) (hk : 0 < k) : b.Rep
    (b.bend k a)
          (((Nat.Primes.LocalModel.gQ L I S) b a 0).pull b.coneUp (L.sc S c)) := by
  simp [L.bose.pull_query_scale le_rfl hc.mem hc.av]
  exact hk.repAtom
lemma _root_.LT.lt.upper_pull (hs : 0 < s) (hc : L.Score c k) (hk : 0 < k) : b.Rep (b.bend k
    (a.gLine h s))
            (((Nat.Primes.LocalModel.gQ L I S) b a 0 ⊔
                  (Nat.Primes.LocalModel.gQ L I S) b h s).pull
              b.coneUp (L.sc S c)) := by
                rw [Cone.Sector.Probe.pull_sup, L.bose.pull_query_scale hs.le hc.mem hc.av]
                apply ((hc.lower_pull hk).sup (LT.lt.repAtom (hs.add_pos hk))).congr
                dsimp [Real.gLine, Real.bend]
                grind
lemma _root_.Real.Radial.eventual_test_defect :
    Real.Radial a f →
      Real.Radial a g →
        0 < s →
          Nat.Primes.LocalModel.Score L c k →
            0 < k →
              ∀ᶠ b in Filter.atBot,
                ∀ {P R : L.Screen I S},
                  Real.Test a f P h s c k b →
                    Real.Test a g R h s c k b →
                      P.defect R =
                        Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
                          (f.gCost (L.μShape I S 1) <| g) := by
  intro hf hg hs hc hk
  have aux {f g} (hf : Real.Radial a f) (hg : Real.Radial a g) :
    ∀ᶠ b in Filter.atBot,
      Function.gCost _ (b.bend k f) (Real.bend b k g) = f.gCost (L.μShape I S 1) g
  let ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| hf.near.and hg.near
  filter_upwards [Filter.eventually_le_atBot (a - k / l)] with b hb
  apply Nat.Primes.LocalModel.G.cost_congr
  intro r hr
  unfold Real.bend
  rcases lt_or_ge r l with h | h
  have := he <| .intro hr h
  simp_all
  have := hl.div_le_div_of_nonneg_left hk.le h
  have := hg.le
  grind
  filter_upwards [Filter.eventually_le_atBot a, aux hs.radial_line Real.radialConst.infer1,
    aux hf hg] with b hb hline he
  rintro P R ⟨X, xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  have gap :
    (_ ⊔ (Nat.Primes.LocalModel.gQ L I S) b h s).len - _ =
      ((Nat.Primes.LocalModel.gQ L I S) a h s).cap a.coneUp
  rw [sup_comm, ← hs.le.q_floor hb]
  apply le_antisymm.infer1 (le_rfl.probeDefect_mono (le_rfl.q_le_tap hb le_rfl))
  rw [hs.defect_q_tap hb]
  let := b.gLine h s
  have :
    Filter.Tendsto (this.gCost (L.μShape I S 1) <| Real.gLine b a ·) (𝓝[>] 0)
      (𝓝 (this.gCost (L.μShape I S 1) a))
  apply hs.radial_line.gTendsto_cost _
  filter_upwards [self_mem_nhdsWithin] with t this
  use this.radial_line.measurable, fun _ _ => le_max_left.infer2
  intros
  apply tendsto_nhdsWithin_of_tendsto_nhds
  apply Continuous.tendsto'
  unfold Real.gLine Real.bend
  fun_prop
  simp [Real.gLine, Real.bend, hb]
  exact Ultrafilter.Asymptotic.le_of_forall_le_add_const fun ε hε => by
    let ⟨t, hy, this⟩ :=
      ((this.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and self_mem_nhdsWithin).exists
    apply le_trans _ (Ultrafilter.Asymptotic.const_le.mpr hy)
    exact
      le_trans (le_rfl.probeDefect_mono (le_rfl.gQ_mono le_rfl this.le))
        ((LT.lt.repAtom hs).defect (LT.lt.repAtom this)).le
  let D := Nat.Primes.LocalModel.gQ L I S b a 0
  let := D ⊔ Nat.Primes.LocalModel.gQ L I S b h s
  have aux (f : ∀ i, S.X (L.R i) →+ _) a
    (e : (this.pull a f).len - (D.pull a f).len = this.len - D.len) :
    (X.pull a f).defect (Y.pull a f) = X.defect Y
  have step {P Q : L.Screen I S} (h : P ≤ Q) :
    (Q.pull a f).len - Q.len ≤ (P.pull a f).len - P.len
  have := Q.defect_pull_le f P a
  rw [LE.le.probeDefect_of_ge (h.probePull_mono f), h.probeDefect_of_ge] at this
  grind
  simp [Cone.Sector.Probe.defect, ← Cone.Sector.Probe.pull_sup]
  grind [step (xu.sup_le yu), step (le_sup_right : Y ≤ X ⊔ Y)]
  rw [Nat.Primes.LocalModel.G.pull_one.infer2.symm, Nat.Primes.LocalModel.G.pull_one.infer2.symm,
    aux, aux.infer3.symm, xp.defect yp, he]
  rw [← LE.le.probeDefect_of_ge (le_sup_left.probePull_mono _),
    (hs.upper_pull hc hk).defect (hc.lower_pull hk), hline, gap, hs.cap_q]
  rw [gap, Cone.Sector.Probe.pull_sup, Nat.Primes.LocalModel.G.pull_one,
    Nat.Primes.LocalModel.G.pull_one, le_rfl.q_floor hb, hs.le.q_floor hb, le_rfl.q_eq_tap le_rfl,
    sup_eq_right.mpr hs.le.tap_le_q, Cone.Sector.Probe.cap]
variable (hf : a.Cert f P)
section
variable (hg : a.Cert g R)
include hf hg
lemma _root_.Real.Cert.common :
    ∃ h s c k,
      0 < s ∧
        L.Score c k ∧
          0 < k ∧ ∀ᶠ b in Filter.atBot, a.Test f P h s c k b ∧ a.Test g R h s c k b := by
  let ⟨h, s, ⟨c, k, ⟨hs, ⟨hc, hk, hf⟩⟩⟩⟩ := hf.test
  let ⟨h', t, ⟨d, j, ⟨ht, ⟨hd, hj, hg⟩⟩⟩⟩ := hg.test
  let := hs.lt_min ht
  refine ⟨Max.max h h', _, .intro _ <| .intro _ ⟨this, hc.mul hd, by positivity, ?_⟩⟩
  filter_upwards [hf, hg] with b ⟨X, xl, ⟨xu, xa, xp⟩⟩ ⟨Y, yl, ⟨yu, ya, yp⟩⟩
  constructor
  use X, xl, xu.trans (le_rfl.sup_le_sup (LE.le.gQ_mono (by simp) this.le (min_le_left _ _))), xa
  simpa [← hc.pull_sc_mul hd] using (xp.pull le_rfl hd).congr fun r hr => by grind
      [Real.bend, hd.nonneg.div_nonneg hr.le]
  use Y, yl, yu.trans (le_rfl.sup_le_sup (LE.le.gQ_mono (by simp) this.le (min_le_right _ _))), ya
  rw [mul_comm, ← hd.pull_sc_mul hc]
  exact (yp.pull le_rfl hc).congr fun r hr => by grind [hc.nonneg.div_nonneg hr.le, Real.bend]
lemma _root_.Real.Cert.defect :
    P.defect R =
      Ultrafilter.asymptoticConst (Nat.Primes.LocalModel.U B)
        (f.gCost (L.μShape I S 1) <| g) := by
  let ⟨hs, hc, hk, he⟩ := hf.common hg |>.choose_spec.choose_spec.choose_spec.choose_spec
  obtain :=
    Filter.Eventually.exists <| he.and <| hf.radial.eventual_test_defect hg.radial hs hc hk
  tauto
end
lemma _root_.Real.Cert.const : a.Cert a (a.coneUp.probeTap : L.Screen I S) := by
  choose c hc using L.exists_score one_pos
  refine ⟨a.radialConst, a, 1, ⟨c, 1, one_pos, ⟨hc, one_pos,
      (Filter.eventually_le_atBot a).mono fun b hb => ?_⟩⟩⟩
  exact
    .intro _ <| .intro le_rfl
      ⟨le_sup_left, sup_eq_right.mpr (le_rfl.q_le_tap hb le_rfl), hc.lower_pull one_pos⟩
end
variable (μ) [MeasureTheory.Measure.Spectrum μ] {ε} (hf : a.Radial f)
section
variable (p : (FnR ℝ) → Prop)
include hf
lemma _root_.LT.lt.approx_of_countable
    (hsup : ∀ {g h}, a.Radial g → a.Radial h → p g → p h → p (g ⊔ h)) {α : Type*}
    [Countable α] [Nonempty α] (g : α → FnR ℝ) :
    (∀ i, a.Radial (g i) ∧ p (g i)) →
      (∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r) →
        0 < ε → ∃ j, a.Radial j ∧ p j ∧ f.gCost μ j ≤ ε := fun hg h hε => by
          let (s : Finset α) := Insert.insert (Classical.arbitrary α) s |>.sup' (by simp) g
          have hj s : a.Radial (this s) ∧ _ :=
            Finset.sup'_induction (p := fun x => _ ∧ p x) _ g
              (fun _ hx _ hy => ⟨hx.1.sup hy.1, by grind⟩) (by simp_all)
          have : (Filter.atTop.Tendsto fun n => f.gCost μ <| this n) <| 𝓝 0
          refine
            MeasureTheory.Measure.cost_self.infer2.symm ▸
              hf.gTendsto_cost μ
                (Filter.Eventually.of_forall fun n => .intro
                    (hj n).1.measurable fun _ hr => hj n |>.1.le hr)
                fun r hr => ?_
          rw [sub_self, max_self, tendsto_order]
          constructor
          simp_all
          intro δ hδ
          let ⟨t, ht, ht'⟩ := exists_between (hδ.sub_lt_self (f r))
          have : ∀ᶠ n in Filter.atTop, t ≤ this n r := by
            rcases le_or_gt t a with h | ha
            exact Filter.Eventually.of_forall fun n => h.trans <| (hj n).1.le hr
            let ⟨i, hi⟩ := h r hr t ha ht'
            exact
              Filter.eventually_ge_atTop.infer1.mono fun s hs =>
                hi.trans <|
                  Finset.le_sup' g (Finset.mem_insert_of_mem
                      (hs Finset.mem_singleton_self.infer1)) r
          exact this.mono (by grind)
          let := this.eventually (ge_mem_nhds hε) |>.exists
          grind
lemma _root_.Real.Radial.approx_of_local :
    p a →
      (∀ {g h}, a.Radial g → a.Radial h → p g → p h → p (g ⊔ h)) →
        (∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ g, a.Radial g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x) →
          0 < ε → ∃ j, a.Radial j ∧ p j ∧ f.gCost μ j ≤ ε := fun hc hsup h hε => by
            let s := {x : ℝ × ℝ | 0 < x.1 ∧ x.2 ∈ Set.Ioo a (f x.1)}
            let := { g // a.Radial g ∧ p g }
            let V (g : this) := interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
            have : Nonempty this := ⟨_, Real.radialConst.infer1, hc⟩
            let ⟨g, hg⟩ :=
              ((HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover V fun _ =>
                  isOpen_interior) <|
                by
                intro x ⟨hr, ha, hf⟩
                let ⟨t, ht, ht'⟩ := hf.exists_between
                let ⟨g, hg, hp, ht'⟩ := h.infer1 hr t (ha.trans ht) ht'
                refine Set.mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
                filter_upwards [continuousAt_fst.tendsto.eventually ht',
                  continuousAt_snd.tendsto.eventually ht.ge_mem_nhds] with y h k
                linarith
            apply hε.approx_of_countable μ hf p hsup _ (g · |>.property) _
            intro r hr t ha ht
            let ⟨n, hn⟩ := Set.mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
            exact .intro n hn.interior_subset
end
lemma _root_.Real.Radial.exists_lsc (hf : a.Radial f) (hε : 0 < ε) : ∃ g, a.Radial g
    ∧ LowerSemicontinuous g ∧ (∀ r, 0 < r → f r ≤ g r) ∧ g.gCost μ f ≤ ε := by
  let ⟨M, hM⟩ := hf.bdd
  let ⟨d, hd, he⟩ := hf.lower
  let ⟨l, hl, hl'⟩ := hd.exists_between
  let ρ := μ.restrict <| Set.Ioi l
  have : MeasureTheory.IsFiniteMeasure ρ :=
    MeasureTheory.isFiniteMeasure_restrict.mpr
      (Trans.trans (MeasureTheory.measure_mono Set.Ioi_subset_Ici_self)
          (MeasureTheory.Measure.Spectrum.tail.infer1 hl)).ne
  have int j (hj : a.Radial j) := by
    simpa [Pi.add_def] using
      ((hj.integrable_base μ).mono_measure
            (show ρ ≤ μ from MeasureTheory.Measure.restrict_le_self)).add
        (MeasureTheory.integrable_const a)
  let ⟨F, hF, ⟨hFl, ⟨hFi, hFt, hFε⟩⟩⟩ :=
    MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt f (int _ hf) hε
  let g r := if l < r then Min.min (F r) M |>.toReal else a
  have hbot r := Trans.trans EReal.bot_lt_coe.infer1 (hF r)
  have ge {r} hr : g r = Min.min (F r) M
  rw [show g r = _ from ite_eq_left hr]
  exact EReal.coe_toReal (by simp) (lt_min (hbot r) EReal.bot_lt_coe.infer1).ne'
  have hgf r hr : f r ≤ _
  by_cases h : l < r
  rw [EReal.coe_le_coe_iff.symm, ge h]
  exact le_min (hF r) (EReal.coe_le_coe_iff.mpr (hM r hr))
  grind
  have ga r := by
    by_cases h : l < r
    exact (hf.le (hl.trans h)).trans (hgf _ (hl.trans h))
    grind
  have hgl : LowerSemicontinuous g := fun r t ht => by
    change t < _ at ht
    by_cases h : l < r
    rw [EReal.coe_lt_coe_iff.symm, ge h, lt_min_iff] at ht
    filter_upwards [hFl r _ ht.1, h.lt_mem_nhds]
    grind [EReal.coe_lt_coe_iff]
    grind [Filter.Eventually.of_forall]
  have : Real.Radial ..
  refine .mk hgl.measurable (by solve_by_elim) (.intro M ?_) ?_
  intro r
  by_cases h : l < r
  simpa [← EReal.coe_le_coe_iff, ge h]
  grind
  filter_upwards [hl.ge_mem_nhds.mem_nhdsWithin_of_mem_nhds]
  grind
  use g, this, hgl, hgf
  rw [μ.cost_of_ge hgf, MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero.infer1.symm,
    MeasureTheory.integral_sub (int _ this) (int _ hf), sub_le_iff_le_add']
  apply le_trans _ hFε.le
  apply MeasureTheory.integral_mono_ae (by solve_by_elim) hFi
  filter_upwards [hFt, measurableSet_Ioi.ae_restrict_mem] with r hr h
  simp [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne (hbot r), ge h]
  apply MeasureTheory.Measure.Spectrum.positive.mono
  grind
lemma _root_.LT.lt.radial_tent (hs : 0 < s) : a.Radial <| a.gLine b s ⊓ a.gLine h (-s) := by
  apply hs.radial_line.of_le
  simp [Pi.inf_def, Real.gLine, Real.bend]
  fun_prop
  exact fun _ _ => le_min le_max_left.infer2 le_max_left.infer2
  exact fun _ _ => min_le_left.infer2
variable [Bose]
lemma _root_.LT.lt.cert_tent (hs : 0 < s) : ∃ P : L.Screen I S, a.Cert (a.gLine b s ⊓ a.gLine h
    (-s)) P := by
  let ⟨k, hk'⟩ := exists_gt s
  have hk := hs.trans hk'
  let f := a.gLine b s ⊓ a.gLine h (-s)
  have hf : a.Radial f := hs.radial_tent
  let ⟨c, hc⟩ := L.exists_score hk
  obtain ⟨d, huniq⟩ :=
    Filter.Eventually.exists <|
      (Filter.eventually_le_atBot a).and (hf.eventual_test_defect hf hs hc hk)
  have test d : ∃ P, a.Test f P b s c k d
  let q := L.gQ I S d
  let D := q a 0
  let U := D ⊔ q b s
  let φ := L.sc S c
  let Y := D.pull d.coneUp φ ⊔ q h (k - s)
  have ht : _ ≤ Y := Trans.trans (d.coneUp.tap_le_pull φ D) le_sup_left
  refine
    .intro _
      ⟨_, ht.le_transfer_iff φ U _ |>.mpr ⟨le_sup_left, le_sup_left⟩, U.transfer_le φ Y, rfl, ?_⟩
  rw [ht.pull_transfer]
  unfold Y
  rw [Cone.Sector.Probe.pull_sup, L.bose.pull_query_scale le_rfl hc.mem hc.av, zero_add,
    L.bose.pull_query_scale hs.le hc.mem hc.av]
  refine
    ⟨_, .lo (.hi (.atom hk) (.atom (sub_pos.mpr hk'))) (.hi (.atom hk) (.atom (hs.add_pos hk))),
      ?_⟩
  simp [f, Real.gClip, Real.gLine, Real.bend]
  grind
  let ⟨P, hp⟩ := test d
  use P, hf, b, s, c, k, hs, hc, hk
  refine (Filter.eventually_le_atBot d).mono fun b' hb' => (test b').elim fun R hr => ?_
  have : a.Test f R b s c k d
  let ⟨X, xl, ⟨xu, xa, xp⟩⟩ := hr
  use X ⊔ d.coneUp.probeTap
  rw [← le_rfl.q_floor hb', ← hs.le.q_floor hb']
  refine ⟨sup_le_sup_right xl _, ⟨by order, ?_⟩⟩
  simp_all [sup_assoc, Cone.Sector.Probe.tap_mono]
  rw [le_rfl.pull_sc_sup_tap, Cone.Sector.Probe.pull_raise.infer2 hb'.up_le,
      Nat.Primes.LocalModel.G.pull_one.infer2.symm]
  apply xp.pull hb' Nat.Primes.LocalModel.G.score_one |>.congr
  grind [Real.bend]
  rwa [(le_antisymm (by simpa using huniq.right hp this) (by simp_all) :)]
def _root_.Real.Radial.local_tent (hf' : LowerSemicontinuous f) {r} (hr : 0 < r) (ha : a < t) (ht :
    t < f r) : ∃ j,
            (∃ b h s, 0 < s ∧ j = a.gLine b s ⊓ a.gLine h (-s)) ∧
              (∀ x, 0 < x → j x ≤ f x) ∧ ∀ᶠ x in 𝓝 r, t ≤ j x := by
  let ⟨h, hh, hh'⟩ := ht.exists_between
  have := tendsto_inv₀ hr.ne'.inv_ne_zero
  simp at this
  let ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (this.eventually (hf' r _ hh'))
  let := (h - a) / δ
  have hs : 0 < this := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j x := Max.max a (h - this * |x⁻¹ - r⁻¹|)
  use j
  constructor
  use h + this * r⁻¹, h - this * r⁻¹, this, hs
  funext
  simp [j, Real.gLine, Real.bend, sup_inf_left.infer3.symm, abs_eq_max_neg, mul_max_of_nonneg _ _
      hs.le,
    min_sub_sub_left.infer3.symm]
  ring_nf
  constructor
  refine fun x hx => (max_le <| hf.le hx) ?_
  rcases lt_or_ge.infer1 δ with hd' | hd'
  exact
    (sub_le_self _ (hs.le.mul_nonneg (abs_nonneg _))).trans
      (by simpa using hf' (y := x⁻¹) hd' :)
  exact
    Trans.trans
      (sub_le_comm.mpr
        (hd.ne'.div_mul_cancel₀.infer1.ge.trans (hd'.mul_le_mul_of_nonneg_left hs.le)))
      (hf.le hx)
  exact
    (by fun_prop (disch := positivity) : ContinuousAt.infer2).tendsto.eventually
      (le_mem_nhds (by grind))
end
section
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {n F} [NonUnitalNonAssocSemiring F] in
def _root_.Function.segreCoeff (x : Bool × Fin n → F) (k : ℕ) :=
  ∑ i : n.Fin, ∑ j : n.Fin, if i + j = k then x (Bool.false, i) * x (Bool.true, j) else 0
abbrev _root_.Angle.segreEnv (g : Angle) n R : Cone.Env <| Bool × Fin n → R :=
  Function.Each.envPi fun i => Cone.Sector.atom (g.side i.1) R
lemma _root_.Segre.typed {g n R Y} (f : (Bool × Fin n → R) → Y) :
    Angle.segreEnv g .. |>.Typed g.all f := fun _ _ he =>
  congrArg.infer1 <| funext fun i => he i <| g.side_le i.1
variable {ι} {u : Ultrafilter ι}
def _root_.Angle.outputs {L : u.Series} g n {R} [CommRing.Each R] [Finite.Each R] :
    g.all.Probe L R → L.Read (Angle.segreEnv g n <| R ·) := fun P =>
  Finset.univ.sup fun k : Fin (2 * n - 1) => P.read fun _ x => Function.segreCoeff x k
variable (L : u.Series)
def _root_.Ultrafilter.Series.segreTaps g n F [CommRing F] [Finite F] :
    ℝ → Ultrafilter.Series.Read L fun _ => Angle.segreEnv g n F := fun h =>
  g.outputs n (Plane.probeMask g.mid h.coneUp)
def _root_.Ultrafilter.Series.Saturated :=
  ∀ g (n : ℕ) F [Field F] [Finite F] h,
    0 ≤ h →
      u.asymptoticConst
          (h * g.ω * Real.log (Nat.card F) * (2 * n * (1 - 10 * g.η) - √(2 * n))) ≤
        (L.segreTaps g n F h).cost
section
variable {L : u.Series} {W : L.World} (g : Angle) (n : ℕ) {R : TyOn ι}
  [CommRing.Each R] [Finite.Each R]
abbrev _root_.Angle.envs (R : TyOn ι) :=
  (Angle.segreEnv g n <| R ·)
abbrev _root_.Ultrafilter.Series.Sides (L : u.Series) (g : Angle) R [CommRing.Each R]
    [Finite.Each R] :=
  ∀ b, Cone.Sector.Probe L (g.side b) R
def _root_.Angle.segreInputs : L.Sides g R → L.Read (g.envs n R) := fun A =>
  Finset.univ.sup fun i => A i.1 |>.read fun _ x => x i
variable {g n}
section
variable (W : L.World)
abbrev _root_.Ultrafilter.Series.World.Vector n (R : TyOn ι) :=
  W.Val (Bool × Fin n → R ·)
abbrev _root_.Ultrafilter.Series.World.segreGet : W.Vector n R → Bool × n.Fin → W.Val R :=
  fun x i z w => x z w i
abbrev _root_.Ultrafilter.Series.World.prodCoeff : W.Vector n R → ℕ → W.Val R :=
  fun x k z w => Function.segreCoeff (x z w) k
end
lemma _root_.Segre.typed_input i :
    ∀ᶠ z in u, (g.segreEnv n (R z)).Typed (g.side i.1) fun x => x i :=
  .of_forall fun _ _ _ h => h i le_rfl
def _root_.Segre.typed_output k :
    ∀ᶠ z in u, (g.segreEnv n (R z)).Typed g.all fun xc => Function.segreCoeff xc k :=
  Filter.Eventually.of_forall fun _ => Segre.typed.infer1
variable {x y : W.Vector n R} {P Q : g.all.Probe L R}
lemma _root_.Segre.sees_outputs :
    W.Sees (g.outputs n P) x ↔
      W.Assigns (g.envs n R) x ∧ ∀ k : Fin (2 * n - 1), W.Has P (W.prodCoeff x k) := by
  simp_all [Angle.outputs, Ultrafilter.Series.World.sees_finset_sup,
    Segre.typed_output.infer1.worldSees_read]
lemma _root_.Segre.sees_inputs {A} :
    W.Sees (g.segreInputs n A) x ↔
      W.Assigns (g.envs n R) x ∧ ∀ i, W.Has (A i.1) <| W.segreGet x i := by
  simp only [Angle.segreInputs, Ultrafilter.Series.World.sees_finset_sup, Finset.mem_univ,
    forall_true_left]
  exact
    and_congr_right fun hx =>
      forall_congr' fun i =>
        (Filter.Eventually.worldSees_read (Segre.typed_input i)).trans
          (and_iff_right hx)
lemma _root_.Segre.outputs_sup : g.outputs n (P ⊔ Q) = g.outputs n P ⊔ g.outputs n Q :=
    Ultrafilter.Series.Read.ext <| by simp_all [Segre.sees_outputs, forall_and]
lemma _root_.LE.le.outputs_le (h : P ≤ Q) : g.outputs n P ≤ g.outputs n Q := by rw
  [sup_eq_right.symm, Segre.outputs_sup.symm, sup_eq_right.mpr h]
lemma _root_.Segre.inputs_tap_zero g n :
    Angle.segreInputs g n (fun _ => Plane.probeTap 0 : L.Sides g R) = ⊥ :=
        Ultrafilter.Series.Read.ext <| by simp
        [Segre.sees_inputs, Ultrafilter.Series.World.assigns_pi,
      Ultrafilter.Series.World.assigns_atom, Ultrafilter.Series.World.has_tap]
lemma _root_.Segre.inputs_cost (A : L.Sides g R) :
    (g.segreInputs n A).cost = ∑ i : Bool × n.Fin, (A i.1).defect (Plane.probeTap 0) := by
  rw [show Angle.segreInputs .. = Ultrafilter.Series.Read.pi fun i => A i.1 |>.read fun _ => id
      by
      refine rfl.sup_congr fun i _ => .symm ?_
      apply Ultrafilter.Series.Read.comap_read
        (Filter.Eventually.of_forall fun z => show (g.segreEnv n (R z)).Local _ _ from
          fun _ _ _ h => h i)
      simp,
    Ultrafilter.Series.Read.pi_cost]
  simp [Cone.Sector.Probe.cost_read_id]
lemma _root_.Segre.has_coeff_diff
    (h :
      ∀ i j,
          W.Has P <|
            W.segreGet x (Bool.false, i) * W.segreGet x (Bool.true, j) -
              W.segreGet y (Bool.false, i) * W.segreGet y (Bool.true, j))
    k : W.Has P <| W.prodCoeff x k - W.prodCoeff y k := by
  let q (x : W.Vector n R) i j :=
    if i.val + j.val = k then W.segreGet x (Bool.false, i) * W.segreGet x (Bool.true, j)
    else 0
  have he x : W.prodCoeff x k = ∑ i, ∑ j, q x i j
  funext z w
  simpa [Function.segreCoeff, Finset.sum_apply] using rfl.sum_congr fun i _ => rfl.sum_congr fun j
      _ => by unfold q; split <;> rfl
  simp only [he, Finset.sum_sub_distrib.infer2.symm]
  refine Ultrafilter.Series.World.has_sum fun i _ => Ultrafilter.Series.World.has_sum fun j _ => ?_
  unfold q
  split
  exact h i j
  simp
end
variable {L : Ultrafilter.Series u} {g : Angle} {R S : TyOn ι} [CommRing.Each R]
  [Finite.Each R] [CommRing.Each S] [Finite.Each S] (W : L.World)
abbrev _root_.Ultrafilter.Series.World.segreBase J x :=
  W.Has (Plane.probeTap 0 : Cone.Sector.Probe L J R) x
abbrev _root_.Ultrafilter.Series.World.labelAll {n} :
    (∀ i, S i → R i) → W.Vector n S → W.Vector n R := fun label y z w i =>
  label z <| y z w i
structure _root_.Nat.Twin n (A : L.Sides g R) (B : L.Sides g S)
    (P : g.all.Probe L R) (Q : g.all.Probe L S) (label : ∀ i, S i → R i) where
  match_cap b : (A b).defect (Plane.probeTap 0) ≤ (B b).defect (Plane.probeTap 0)
  recover W b y :
    Ultrafilter.Series.World.segreBase W (g.side b) y →
      W.Has (A b) (fun z w => label z <| y z w) → W.Has (B b) y
  mul W b x y :
    W.Has (A b) x → Ultrafilter.Series.World.segreBase W (g.side !b) y → W.Has P (x * y)
  descend W (y : Ultrafilter.Series.World.Vector W ..) (k : Fin (2 * n - 1)) :
    W.Assigns (g.envs n S) y →
      W.Has Q (W.prodCoeff y k) → W.Has P (W.prodCoeff (W.labelAll label y) k)
variable {n A B P} {Q : g.all.Probe L S} {label : ∀ i, S i → R i}
  (h : Nat.Twin n A B P Q label)
include h
theorem _root_.Nat.Twin.compare : (g.outputs n P).cost ≤ (g.outputs n Q).cost := by
  let localVal := g.segreInputs n A
  let := g.outputs n P
  let X := g.envs n R
  let Y := g.envs n S
  have hf : ∀ᶠ z in u, ((fun z => (X z).prod (Y z)) z).Local (X z) _ :=
    .of_forall fun z _ _ _ h i hi => congrArg₂ (· - label z ·) (h.1 i hi) (h.2 i hi)
  let Q' := (g.outputs n Q).right X
  have : this.left Y ≤ localVal.comap (fun z p i => p.1 i - label z (p.2 i)) ⊔ Q'
  refine fun W p hp => Ultrafilter.Series.World.sees_left.mpr ⟨hp.assigns, ?_⟩
  let ⟨he, hy⟩ := Ultrafilter.Series.World.sees_sup.mp hp
  have := Ultrafilter.Series.World.assigns_prod.mp hp.assigns |>.1
  have hy := Ultrafilter.Series.World.sees_right.mp hy |>.2
  have H i := Segre.sees_inputs.mp (hf.sees_comap.mp he |>.2) |>.2 i
  refine Segre.sees_outputs.mpr ⟨this, fun k => ?_⟩
  rw [← sub_add_cancel (W.prodCoeff _ k)]
  apply
    Ultrafilter.Series.World.Has.add _ <|
      h.descend W _ k hy.assigns <| Segre.sees_outputs.mp hy |>.2 k
  apply Segre.has_coeff_diff
  intro i j
  have hid (a b c d : W.Val R) : a * b - c * d = (a - c) * b + (b - d) * c := by ring
  rw [hid]
  exact
    (h.mul W Bool.false _ _ (H (Bool.false, i))
          (Ultrafilter.Series.World.has_tap.mpr
            (Ultrafilter.Series.World.assigns_atom.mp
              (Ultrafilter.Series.World.assigns_pi.mp this (Bool.true, j))))).add
      (h.mul W Bool.true _ _ (H (Bool.true, j)) <|
        by
        let ⟨ht, ha⟩ :=
          Ultrafilter.Series.World.assigns_atom.mp
            (Ultrafilter.Series.World.assigns_pi.mp hy.assigns (Bool.false, i))
        exact Ultrafilter.Series.World.has_tap.mpr ⟨ht.map label, ha.map label⟩)
  apply le_of_add_le_add_right
  refine
    Trans.trans
      (this.cost_decouple' _
        (by
          refine fun W p this => Ultrafilter.Series.World.sees_right.mpr ⟨this.assigns, ?_⟩
          obtain ⟨this, hx⟩ := Ultrafilter.Series.World.sees_sup.mp this
          refine
            Segre.sees_inputs.mpr
              ⟨Ultrafilter.Series.World.assigns_prod.mp this.assigns, fun i =>
                h.recover W i.1 _
                  (Ultrafilter.Series.World.has_tap.mpr
                    (Ultrafilter.Series.World.assigns_atom.mp
                      (Ultrafilter.Series.World.assigns_pi.mp
                        (Ultrafilter.Series.World.assigns_prod.mp this.assigns).2 i)))
                  ?_⟩
          exact
            sub_sub_cancel.infer1 (W.segreGet (W.labelAll label _) i) ▸
                ((Segre.sees_inputs.mp (Ultrafilter.Series.World.sees_left.mp hx).2).2 i).sub <|
              Segre.sees_inputs.mp
                  (hf.sees_comap.mp (Ultrafilter.Series.World.sees_sup.mp this)).2 |>.2
                i :
          (Angle.segreInputs ..).right X ≤ _))
      ((by  have : localVal.UB ⊥ localVal.cost
            rw [Segre.inputs_cost, Segre.inputs_tap_zero.infer2.symm]
            exact
              Ultrafilter.Series.Read.ub_finset_sup fun i _ =>
                Filter.Eventually.probeRead_ub (Segre.typed_input i) ..
            simpa [hf.comap_bot] using this.comap hf :) |>.bound Q' |>.trans ?_)
  have _this :=
    Ultrafilter.Series.Read.cost_prod (⊥ : Ultrafilter.Series.Read _ X) (g.outputs n Q)
  rw [Ultrafilter.Series.Read.left, Filter.Eventually.comap_bot (by simp)] at _this
  simp_all [Q', localVal, Segre.inputs_cost]
  gcongr
  apply h.match_cap
end
  -- Revised for ShortFLT9, adapted from OpenAI.
section
  -- Revised for ShortFLT9, adapted from OpenAI.
section
variable {X Y Z} (f : Y → X)
def _root_.WindowPrice.TapList.pull : WindowPrice.TapList X →+ WindowPrice.TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }
theorem _root_.WindowPrice.TapList.pull_ask (g : X → Z) h :
    (Function.tapListAsk g h).pull f = Function.tapListAsk (g ∘ f) h :=
  rfl
def _root_.WindowPrice.TapList.shift (a : ℝ) : WindowPrice.TapList X →+ WindowPrice.TapList X :=
    Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }
theorem _root_.WindowPrice.TapList.shift_ask a (f : X → Y) h :
    (Function.tapListAsk f h).shift a = Function.tapListAsk f (h + a) :=
  rfl
variable (t : WindowPrice.TapList X)
def _root_.WindowPrice.TapList.raise a :=
  id.tapListAsk a + t.shift a
def _root_.WindowPrice.TapList.view :=
  (t.map fun b => ExtendedRiemannHypothesis.View.copy b.h.coneUp b.f).sup
theorem _root_.WindowPrice.TapList.view_zero : (0 : WindowPrice.TapList X).view = ⊥ :=
  rfl
theorem _root_.WindowPrice.TapList.view_add (s t : WindowPrice.TapList X) :
    (s + t).view = s.view ⊔ t.view := by simp [WindowPrice.TapList.view]
theorem _root_.WindowPrice.TapList.view_ask (f : X → Y) h :
    (f.tapListAsk h).view = ExtendedRiemannHypothesis.View.copy h.coneUp f := Multiset.sup_singleton
end
section
def _root_.Real.cutCell (a b : ℝ) : Finset Cone.Sector :=
  if h : a < b then {.mk a b h} else ∅
variable (c : Beal.Cut)
def _root_.Beal.Cut.parts :=
  Insert.insert c.J <| c.I.lo.cutCell c.J.lo ∪ c.J.hi.cutCell c.I.hi
def _root_.Beal.Cut.mem_parts :=
  show c.J ∈ c.parts by simp [Beal.Cut.parts]
theorem _root_.Beal.Cut.partition_parts : c.I.Partition c.parts := by
  obtain := c.le
  have := c.J.lt
  have {S} :
    S ∈ c.parts ↔
      S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi
  have := S.lt
  simp [Beal.Cut.parts, Real.cutCell]
  split_ifs <;> simp [Cone.Sector.ext_iff] <;> grind
  constructor
  grind [Cone.Sector.le_iff]
  grind [Cone.Sector.Apart, Cone.Sector.ext_iff]
  intro r ⟨hrl, hrr⟩
  rcases lt_or_ge r c.J.lo with h | h
  use .mk _ _ <| hrl.trans_lt h, by grind, hrl, h.le
  rcases lt_or_ge c.J.hi r with g | g
  use .mk _ _ <| g.trans_le hrr, by grind, g.le
  exact ⟨_, c.mem_parts, h, g⟩
theorem _root_.Beal.Cut.card_parts_le_three : c.parts.card ≤ 3 := by
  grind [Beal.Cut.parts, Real.cutCell]
end
open NumberField Classical
variable {K} [Field K] {X} {A : Cone.Env X} {J D N} (P : A.Mux K J D N) (i)
def _root_.Cone.Env.Mux.sector :=
  P.win i |>.cut.I
abbrev _root_.Cone.Env.Mux.Piece :=
  ↥(P.win i).cut.parts
abbrev _root_.Cone.Env.Mux.Term :=
  Fin (N + 1) × Option (P.Piece i)
abbrev _root_.Cone.Env.Mux.Noise :=
  Σ i, Fin (N + 1) × P.Piece i
abbrev _root_.Cone.Env.Mux.Assign b :=
  (J → X) × (P.Noise → Real.Seed b)
section
variable (h T : ℝ)
def _root_.Cone.Env.Mux.level (u : P.Noise) :=

  let j := u.2.1

  if u.2.2.val = (P.win u.1).cut.J then
    (P.start u.1 - j.val) * (h * T) + j.lastCases 0 (P.top u.1)
  else (N - j.val) * (h * T)
def _root_.Real.muxHeight :=
  h * T ^ 2
def _root_.Cone.Env.Mux.floorScore i :=
  h.muxHeight T * (P.base i).lo
def _root_.Cone.Env.Mux.coeffScore i (j : Fin (N + 1)) :=
  (j.val.bandAt (P.base i)).lo / (1 - Band.ratio (P.base i)) * (h * T)
def _root_.Cone.Env.Mux.score (δ : FnR D) (β : D → _ → ℝ) i (t : P.Term i) :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)
end
def _root_.Cone.Env.Mux.carrier : Bool → D → Fin (N + 1) → (J → X) → 𝓞 K :=
  fun live i j x =>
  if live then j.lastCases 0 fun k => (P.win i).x (x <| P.page i k) else 0
variable {F} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
def _root_.Cone.Env.Mux.coefficient live b i (t : P.Term i) (x : P.Assign b) :=
  match t.2 with
  | Option.none => e <| P.carrier live i t.1 x.1
  | Option.some a => e (P.win i).d * Real.Seed.value F (x.2 ⟨i, t.1, a⟩)
section
variable [Fintype J] [Fintype D] (h T) (live : Bool)
def _root_.Cone.Env.Mux.rigEnv b : Cone.Env <| P.Assign b :=
  (Function.Each.envPi A).prod (Function.Each.envPi fun u => u.2.2.val.atom _)
def _root_.Cone.Env.Mux.rigTap b : WindowPrice.TapList <| P.Assign b :=
  id.tapListAsk 0 +
    ((∑ s, ((if live then P.tap s else 0) |>.raise (P.off s * (h * T))).pull (·.1 s)) +
      ∑ u, Function.tapListAsk (·.2 u) (P.level h T u))
attribute [simp] WindowPrice.TapList.pull_ask WindowPrice.TapList.shift_ask
  WindowPrice.TapList.view_zero WindowPrice.TapList.view_add WindowPrice.TapList.view_ask
def _root_.Cone.Env.Mux.rig b : P.Term.Rig F (P.Assign b) :=
  ⟨P.rigEnv b, P.rigTap h T live b |>.view, h.muxHeight T, P.coefficient e live b,
    by
    simp [Cone.Env.Mux.rigTap]
    exact fun _ _ h => h.1 rfl,
    by
    have (x : 𝓞 K) := x.prop.map e.toIntAlgHom
    rintro i ⟨j, _ | a⟩ x
    tauto
    exact this.infer1.mul (Real.Seed.value_integral ..)⟩
theorem _root_.Cone.Env.Mux.rig_typed b : P.rig e h T live b |>.Typed P.sector := by
  rintro i ⟨j, _ | a⟩ x y hxy
  apply congrArg e
  simp [Cone.Env.Mux.carrier, (P.win i).typed hxy.1.infer1]
  exact
    congrArg (_ * Real.Seed.value F ·)
      (hxy.2 _ (P.win i |>.cut.partition_parts.le a.property))
end
variable (g d hd h T) [Fintype J] [Fintype D] (live b) in
theorem _root_.Cone.Env.Mux.rig_scale :
    (P.scale g d hd).rig e (g * h) T live b = (P.rig e h T live b).scale g := by
  apply Function.Rig.ext
  rfl
  have : (P.scale g d hd).rigTap (g * h) T live b = (P.rigTap h T live b).scale g
  have lev u : (P.scale g d hd).level (g * h) T u = g * P.level h T u
  let ⟨i, j, a⟩ := u
  cases j using Fin.lastCases <;> simp [Cone.Env.Mux.level] <;> ring
  have aux Y (t : WindowPrice.TapList X) (f : Y → X) a :
    ((t.raise a).pull f).scale g = ((t.scale g).raise (g * a)).pull f
  induction t using WindowPrice.TapList.induct <;> simp_all [WindowPrice.TapList.raise, mul_add]
  simp [apply_ite, Cone.Env.Mux.rigTap, aux, lev, mul_assoc, mul_left_comm]
  rfl
  simp [Cone.Env.Mux.rig, Function.Rig.scale, this]
  generalize P.rigTap h T live b = t
  induction t using WindowPrice.TapList.induct <;>
        simp_all [ExtendedRiemannHypothesis.View.map_copy, Cone.up_mul] <;>
      ext <;>
    simp [forall_and]
  exact funext fun _ => mul_assoc.infer3
  funext i t
  rcases t with ⟨j, _ | a⟩ <;> rfl
variable {h T}
theorem _root_.Cone.Env.Mux.eventually_floorScore_lt [Finite D] {h} (hh : 0 < h) δ β :
    ∀ᶠ T in Filter.atTop, ∀ i t, P.floorScore h T i < P.score h T δ β i t := by
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun t => ?_
  have : Filter.atTop.Tendsto (P.coeffScore h · i t.1) Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop hh).const_mul_atTop
      (div_pos Nat.bandAt.infer2.pos (sub_pos.mpr Band.ratio_lt.infer1))
  filter_upwards [this.eventually
      (Filter.eventually_gt_atTop ((if t.2.isSome then 0 else δ i) - β i t.1))]
  grind [Cone.Env.Mux.score]
end
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Kronecker
variable {K}
def _root_.Nat.Packet.slice [Field K] {q A L} : (q.Packet K <| A × L) → L → Nat.Packet K q A :=
  fun P l => .mk P.angle P.stage fun a => P.leaf (a, l)
abbrev _root_.Width.Cost K [Field K] :=
  ∀ {X} [FiniteNE X] {A : Cone.Env X}, A.Test K → ℝ
structure _root_.Width.Family K [Field K] where
  q : ℕ
  angle : Angle
  stage : q.Stage K
  leaf : ℕ → q.Leaf K
variable [Field K] (F : Width.Family K) {A}
def _root_.Width.Family.packet : FnN A → F.q.Packet K A := fun n =>
  .mk F.angle F.stage fun xc => F.leaf (n xc)
@[simp]
theorem _root_.Width.Family.packet_leaf n (a : A) : (F.packet n).leaf a = F.leaf (n a) :=
  rfl
variable [NumberField K]
structure _root_.Width.Family.Good (c : Width.Cost K) (g : OAI.NumberTheory.Beal.Rate) (D : ℕ)
    ε where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : ∃ k, (D : 𝓞 K) ∣ F.stage.δ ^ k
  width_zero : (F.leaf 0).width ≤ g.r 10
  width_eq n : (F.leaf n).width = (F.leaf 0).width + n * Real.log D
  shaped n : F.leaf n |>.Shaped ε
  tame n : F.stage.Tame (F.leaf n) <| g.r 10
  launch n (hn : n ≤ g.n 510000) t :
    0 ≤ t →
      t ≤ g.r 12000 →
        let P := F.packet fun _ : Unit => n
        F.angle.ω * F.q * (t * 2 * Module.finrank ℚ K * (F.leaf n).width - g.r (-10000)) ≤
          c (P.taps 1 t)
  step {A : Type} [Fintype A] [DecidableEq A] n B (hB : IsUnit B) s top
    (htop : top ≤ g.r 500000) (h : FnR A) :
    (∀ a, h a ≤ g.r 500000) →
      let P := F.packet n
      let P' := F.packet fun a => n a + 1
      let H := g.r 500000
      c (P.markers s top + P.taps B h) +
          F.angle.ω * F.q * Fintype.card A *
            (H * 2 * Module.finrank ℚ K * Real.log D - (g.r <| -10000)) ≤
        c (P'.markers s top + P'.taps B h + P'.taps B H (D ^ 2))
structure _root_.Function.API [NumberField K] (c : Width.Cost K) where
  slice_reserve {q A L} [Fintype A] [Fintype L] [DecidableEq L]
    (P : Nat.Packet K q <| A × L) s top B h H m :
    c
        (P.markers (s ·.1) top + P.taps (B ⊗ₖ 1) (h ·.1) +
          P.taps (B ⊗ₖ 1) (fun _ => H) m) =
      ∑ l,
        c
          ((P.slice l).markers s top + (P.slice l).taps B h +
            (P.slice l).taps B (fun _ => H) m)
  reserve {q A} [Fintype A] (P : Nat.Packet K q A) base B h H (hh : ∀ a, h a ≤ H) m :
    m ≠ 0 →
      c (base + P.taps B h + P.taps B (fun _ => H) m) ≤
        c (base + P.taps B h) +
          P.angle.ω * q * ∑ a, (H - h a) * (Module.finrank ℚ K * Real.log m)
  eventual D (hD : 1 < D) ε : 0 < ε → ∀ᶠ g in Filter.atTop, ∃ F, Width.Family.Good F c g D ε
