import OAI.M83
import OAI.NumberTheory.Beal.Gauss.Sign
import OAI.M74
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

open BigOperators

/-- Weak compositions of `d` into `n` parts. -/
abbrev _root_.Nat.WeakComposition n d := {f : Fin n → ℕ // S i f i = d}

variable {n d}

/-- Enumerate tuples with Mathlib's antidiagonal, keeping the sum equation available
as the subtype property. -/
instance : Fintype <| Nat.WeakComposition n d :=
  Fintype.subtype _ k Finset.Nat.mem_antidiagonalTuple
instance [NeZero n] : Nonempty <| Nat.WeakComposition n d :=
    .intro mk G Pi.single 0 d Fintype.sum_pi_single' ..
def _root_.Fin.weakCompositionMore : n.Fin → n.WeakComposition d → Nat.WeakComposition n u d := by
  intro j «k»
  use «k».1 + Pi.single j 1
  simp only [Pi.add_apply, Finset.sum_add_distrib, «k».2, Fintype.sum_pi_single']
variable («k» : Nat.WeakComposition n d)

variable (d i)
lemma _root_.Fin.expect_step («F» «G» : FnR ℕ)
    (h : ∀ «k» : ℕ, u «k» * («F» u «k» - «F» «k») = «G» «k») :
    𝔼 «k» : n.WeakComposition u d, «F» F k.val i =
      𝔼 «k» : n.WeakComposition d, «F» F k.val i +
        (𝔼 «k» : n.WeakComposition d, «G» F k.val i) / B d n := by
  have : NeZero n := .«mk» i.pos.ne'
  have val («k» : n.WeakComposition d) : S j u T F k.val j ℝ = d+n
  simp [Finset.sum_add_distrib, ← Nat.cast_sum, k.property]
  have more («F» : Nat.WeakComposition .. → ℝ) :
      ∑ «k» : n.WeakComposition d, S j u F k.val j * «F» F j.weakCompositionMore «k»
      = u d * S «k» «F» «k» := by
    have auxLemma j («k» : n.WeakComposition u d) : k.val j ≠ 0 → «k» ∈ Set.range
        j.weakCompositionMore
    intro
    let mk f hf := ExistsAddOfLE.exists_add_of_le (by
      intro
      grind : Pi.single j 1 ≤ «k».1)
    rw [add_comm _ f] at hf
    have := k.property
    simp [hf, Finset.sum_add_distrib] at this
    use mk f this, Subtype.ext hf.symm
    have h j :
        S «k» u F k.val j * «F» F j.weakCompositionMore «k»
        = S «k» k.val j * «F» «k»
    apply Fintype.sum_of_injective j.weakCompositionMore <| by simp [Function.Injective,
        Fin.weakCompositionMore]
    intro «k» hk
    simp [not_ne_iff.mp J w hk P auxLemma]
    simp [Fin.weakCompositionMore]
    simp [h, Finset.sum_comm, ← Finset.sum_mul, ← Nat.cast_sum, Finset.mul_sum]
    congr with «k»
    simp [k.property]
  have auxLemma («F» : Nat.WeakComposition .. → ℝ) :
    𝔼 «k» : n.WeakComposition d, S j u F k.val j * «F» ..
    = B d n * 𝔼 «k», «F» «k»
  have := more 1
  simp [val] at this
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, more, ← mul_div_assoc,
    div_eq_div_iff (by positivity) <| by positivity]
  grind
  have := i.pos
  apply mul_left_cancel₀ <| show T d ℝ + n ≠ 0 by positivity
  rw [← auxLemma, mul_add, mul_div_cancel₀ _ <| by
      positivity, Finset.mul_expect, ← Finset.expect_add_distrib]
  congr with «k»
  rw [← val «k», Finset.sum_mul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i <| Finset.mem_univ i]
  simp [Fin.weakCompositionMore, ← mul_sub, h]
  intro j _ hji
  simp [Fin.weakCompositionMore, hji]

lemma _root_.Fin.expect_zero i («F» : FnR ℕ) : 𝔼 «k» : n.WeakComposition 0, «F» F k.val i = «F» 0
    := by
  have : NeZero n := .«mk» i.pos.ne'
  have z («k»: Nat.WeakComposition ..):= Nat.eq_zero_of_le_zero <| Finset.single_le_sum (by omega)
      F Finset.mem_univ
      i R k.property
  simp_rw [z]
  simp

/-- Each part of a uniform weak composition has mean `d / n`. -/
lemma _root_.Nat.WeakComposition.expect_val : 𝔼 «k» : n.WeakComposition d, T F k.val i ℝ = d / n :=
    by
  have : OVal n := Nat.cast_pos.mpr i.pos
  have : NeZero n := .«mk» i.pos.ne'
  induction d
  rw [Fin.expect_zero]; simp
  rename_i d ih
  rw [i.expect_step d _ (· + 1), Finset.expect_add_distrib, ih, Fintype.expect_const]
  push_cast
  field_simp
  simp

def _root_.Nat.weakCompositionFee : ℕ → ℝ := ν x u x * x.harmonic - x
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-- An explicit product presentation for an environment. -/
structure _root_.Cone.Rows («X» : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Cone.Sector
  equiv : «X» ≃ Q i α i
attribute [instance] Cone.Rows.fintype
variable {«X» Y «Z» κ : Type} {I «J»}
def _root_.Cone.Rows.rel («R» : Cone.Rows «X») I x x'   :=
  Q i R.tag i ≤ I → R.equiv x i = R.equiv x' i

/-- Independent variables tagged with sectors. `X` is the type of assignments. -/
structure _root_.Cone.Env «X» where
  /-- `rel I x x'` if `x` and `x'` agree on all variables tagged by subsectors of `I`. -/
  rel : Cone.Sector → «X» → «X» → Prop
  valid : ∃ «R» : Cone.Rows «X», R.rel = rel

@[ext] theorem _root_.Cone.Env.ext {A «B» : Cone.Env «X»} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x
    x') : A = «B» := by
  have  := funext ν I funext ν x funext ν y propext <| h I x y
  cases A
  congr

section
variable («R» : Cone.Rows «X»)
def _root_.Cone.Rows.env : Cone.Env «X» := receipt R.rel «R» rfl
instance [Nonempty «X»] i : Nonempty <| R.α i := ⟨R.equiv eK Classical.arbitrary i⟩
instance [Finite «X»] [Nonempty «X»] i : Finite <| R.α i :=
  .of_surjective _ <| Function.surjective_eval i |>.comp R.equiv.surjective
def _root_.Cone.Rows.atom (I : Cone.Sector) «X» : Cone.Rows «X» := ⟨Unit, k «X», k I,
    Equiv.funUnique .. |>.symm⟩

theorem _root_.Cone.Rows.atom_rel {x x' } : X Cone.Rows.atom I «X» rel «J» x x' ↔ I ≤ «J» → x = x'
    :=
  mk (· ()) Local h h
def _root_.Cone.Rows.prod («S» : Cone.Rows Y) : Cone.Rows <| «X» × Y := ⟨_,
    _,
    Sum.elim R.tag S.tag,
    R.equiv.prodCongr S.equiv |>.trans
        V Equiv.sumPiEquivProdPi G Sum.elim R.α S.α symm⟩

theorem _root_.Cone.Rows.prod_rel «S» {x x' : «X» × Y} :
    V R.prod «S» rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  use ν h mk J w h .inl J w h .inr
  exact ν h Sum.rec h.1 h.2

def _root_.Function.Each.rowsPi [Fintype κ] {«X» : TyOn κ} : Cone.Rows.Each «X» → Cone.Rows
    Q i «X» i := ν «R» ⟨Σ i, V «R» i ι, ν «p» «R» «p».1 |>.α «p».2, ν «p» «R» «p».1 |>.tag «p».2,
        Equiv.piCongrRight J V «R» equiv |>.trans
    V Equiv.piCurry _ symm⟩

theorem _root_.Cone.Rows.pi_rel [Fintype κ] {«X» : TyOn κ} «R» {x x' : Q i «X» i} :
    V Function.Each.rowsPi «R» rel I x x' ↔ Q i «R» i |>.rel I F x i <| x' i :=
  ⟨names h i j h mk i j, by tauto⟩
end

section
theorem _root_.Cone.Env.rows_exists A : ∃ «R» : Cone.Rows «X», R.env = A := by
  let mk «R» hR := A.valid
  use «R», Cone.Env.ext names I x x' by rw [← hR]; rfl
variable (A : Cone.Env «X»)
def _root_.Cone.Env.rows := A.rows_exists.choose
@[simp] theorem _root_.Cone.Env.rows_env : A.rows.env = A := A.rows_exists.choose_spec
def _root_.Cone.Sector.atom (I : Cone.Sector) «X» : Cone.Env «X» where
  rel «J» x x' := I ≤ «J» → x = x'
  valid := mk _ funext k funext k funext k propext Cone.Rows.atom_rel

@[simp] theorem _root_.Cone.Env.atom_rel {x x' } : X Cone.Sector.atom I «X» rel «J» x x' ↔ I ≤ «J»
    → x = x' := Iff.rfl
def _root_.Cone.Env.prod  («B» : Cone.Env Y) : Cone.Env <| «X» × Y where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    rw [← A.rows_env, ← B.rows_env]
    use A.rows.prod B.rows
    funext
    exact propext Res Cone.Rows.prod_rel

@[simp] theorem _root_.Cone.Env.prod_rel {A : Cone.Env «X»} {«B» } {x x' : «X» × Y} :
    V A.prod «B» rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl
def _root_.Function.Each.envPi [Finite κ] {«X» : TyOn κ} (A : Cone.Env.Each «X») : Cone.Env Q i
    «X» i where
  rel I x x' := Q i A i |>.rel I F x i <| x' i
  valid := by
    let := Fintype.ofFinite κ
    choose «R» hR using J V A valid
    use Function.Each.rowsPi «R»
    funext
    simp  [Cone.Rows.pi_rel, hR]

/-- `f` only depends on variables tagged within `I`. -/
def _root_.Cone.Env.Typed  I  (f : «X» → Y)  := ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'
variable (A : Cone.Env «X») («B» : Cone.Env Y)
/-- Type-preserving map. -/
def _root_.Cone.Env.Local (f : «X» → Y)  :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I F f x F f x'
def _root_.Cone.Env.IsIso (f : «X» ≃ Y)  :=
  ∀ I x x', A.rel I x x' ↔ B.rel I F f x F f x'

variable {A : Cone.Env «X»} {«B» : Cone.Env Y} {«C»}
  {f : «X» → Y} {g : Y → «Z»} {x x'}
@[simp] theorem _root_.Cone.Env.rel_refl : A.rel I x x :=
  by rw [← A.rows_env]; tauto

theorem _root_.Cone.Env.typed_exists (A : Cone.Env «X») : E I A.Typed I id := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  let mk I hI := Finite.exists_le R.tag
  use I, J P h R.equiv.injective p funext by tauto

theorem _root_.Cone.Env.Typed.mono : A.Typed I f → I ≤ «J» → A.Typed «J» f := fun hf hle _ _ h =>
    hf <| by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  exact μ i hi h i <| hi.trans hle
theorem _root_.Cone.Env.Typed.post (hf : A.Typed I f) (g : Y → «Z») : A.Typed I <| g ∘ f :=
  J P h congrArg g <| hf h
theorem _root_.Cone.Env.Typed.comp: B.Typed I g → A.Local «B» f → A.Typed I J W g f := by tauto
theorem _root_.Cone.Env.Local.comp : B.Local «C» g → A.Local «B» f → A.Local «C» J W g f :=
 by tauto
@[simp] theorem _root_.Cone.Env.local_atom : A.Local F I.atom Y f ↔ A.Typed I f :=
  ⟨by tauto, fun h _ _ _ «k» hle => h.mono hle «k»⟩
@[simp] theorem _root_.Cone.Env.typed_atom : Cone.Sector.atom I «X» |>.Typed I f := by tauto
@[simp] theorem _root_.Cone.Env.local_id : A.Local A id := by tauto
@[simp] theorem _root_.Cone.Env.local_fst : A.prod «B» |>.«Local» A Prod.fst := k by simp_all
@[simp] theorem _root_.Cone.Env.local_snd : A.prod «B» |>.«Local» «B» Prod.snd := k by simp

variable {e}
theorem _root_.Cone.Env.IsIso.local : A.IsIso «B» e → A.Local «B» e := ν he k cap he ..
theorem _root_.Cone.Env.IsIso.symm : A.IsIso «B» e → B.IsIso A e.symm := by
  intro he I
  simp [he I]

theorem _root_.Cone.Env.isIso_iff : A.IsIso «B» e ↔ A.Local «B» e ∧ B.Local A e.symm := by
  use ν h .intro h.local h.symm.local, fun h I x x' => mk (h.1 ·) ν «k» J
  simpa using h.2 «k»
end

@[simp] theorem _root_.Cone.Rows.env_atom : X Cone.Rows.atom I «X» env = I.atom «X» := Cone.Env.ext
    k cap Cone.Rows.atom_rel
@[simp] theorem _root_.Cone.Rows.env_prod («R» : Cone.Rows «X») («S» : Cone.Rows Y) : V R.prod «S»
    env = R.env.prod S.env :=
  Cone.Env.ext k cap R.prod_rel «S»
@[simp] theorem _root_.Cone.Rows.env_pi [Fintype κ] {«X» : TyOn κ} («R» : Cone.Rows.Each «X») :
    «R».rowsPi.env = Function.Each.envPi J V «R» env := Cone.Env.ext k cap Cone.Rows.pi_rel _
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open  BigOperators
structure _root_.Gauss.Trial A «ν» «X» [Field A] where
  env : Cone.Env «X»
  tap : ExtendedRiemannHypothesis.View Plane «X»
  «S» : Type
  idx : «S» → Type
  [finS : Fintype «S»] [finIdx : Finite.Each idx]
  site : «S» → Plane
  coeff : Q s idx s → «X» → MvPolynomial «ν» A
  sep : Q x Q y (Q a tap.rel a x y) → x = y
  unit : Q s E «k» Q x coeff s «k» x = 1
  integral : ∀ s «k» x, coeff s «k» x ∈ Gauss.intPoly ..

attribute [instance] Gauss.Trial.finS Gauss.Trial.finIdx
variable {A «B» «K» «ν» «X» : Type} [Field A] [Field «B»] [Field «K»]
  («T» : Gauss.Trial A «ν» «X»)
instance (s ) : Nonempty <| T.idx s := T.unit s |>.nonempty
def _root_.Gauss.Trial.scale (g : ℝ)  :=
  { «T» with
    site := (g • T.site ·)
    tap := T.tap.map (g • ·)
    sep := names x y h T.sep x y <| by tauto }

def _root_.Gauss.Trial.dim  := Real.log F Nat.card «X» + S s Real.log w Nat.card T.idx s

/-- An archimedean bound on geometric mean over assignments and sign copies,
uniform on a torus; can vary with embedding of the base field. -/
def _root_.Gauss.Trial.Arch [Fintype «X»] i  (radius : («K» →+* ℂ) → FnR «ν») («M» : FnR _)
    {«J» : Type} [Fintype «J»] (sign : «J» → FnB «ν»)  :=
  ∀ (σ : A →+* ℂ) (z : «ν» → ℂ),
    (Q v ‖z v‖ = Real.exp G radius F σ.comp i v) →
    ∃ b : «J» → FnR «X»,
      (∀ j x («k» : Q s T.idx s),
        ∏ s, ‖σ.eval₂Hom (ν v if sign j v then -z v else z v) W T.coeff s F «k» s x‖ ≤ Real.exp G b
            j x) ∧
      𝔼 j, 𝔼 x, b j x ≤ «M» F σ.comp i

variable [Finite «ν»] (a : Gauss.Arena A «B») («p» : Cone.PriceAt «B») («w» s)
def _root_.Gauss.Trial.leg : p.lab.Leg «X» :=
  by
  apply Cone.PriceModel.legSpan _ μ «k» x a.eval «w» <| T.coeff s «k» x
  let mk «k» hk := T.unit s
  apply Submodule.subset_span
  use «k», funext ν x by simp_all

theorem _root_.Gauss.Trial.gen_leg : T.leg a «p» «w» s |>.Gen μ «k» x a.eval «w» <| T.coeff s «k» x
    := rfl
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

@[ext] structure _root_.Function.Rig (A «X» : Type) [Field A] {«S» : Type} (ι : «S» → Type) where
  env : Cone.Env «X»
  tap : ExtendedRiemannHypothesis.View Plane «X»
  top : «S» → ℝ
  coeff : Q s ι s → «X» → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ <| coeff s i x

variable {A «X» «S»} [Field A] {ι : «S» → Type} («R» : ι.Rig A «X»)
lemma _root_.Function.Rig.separates : R.tap.Separates := J P h R.tap_zero <| h 0
def _root_.Function.Rig.Typed (I : «S» → Cone.Sector)  := Q s Q i R.env.Typed F I s <| R.coeff s i
def _root_.Function.Rig.scale g   :=
  { «R» with
    tap := R.tap.map (g • ·)
    top := (g * R.top ·)
    tap_zero := J P h R.tap_zero <| by simp_all }

variable [Fintype.Each ι] {«B»  : Type} [CommRing «B»]
/-- The input to the power leg of sensor `s`, evaluated in a field (or
polynomial ring) `B`. -/
def _root_.Function.Rig.signal (e : A →+* «B») (z : J Q s ι «B») s x   := S i z s i * e W R.coeff
    s i x
lemma _root_.Function.Rig.signal_typed {I } (h : R.Typed I) e (z : J Q s ι «B») s :
    R.env.Typed F I s <| R.signal e z s := by
  intro x x' hr
  simp  [Function.Rig.signal, h s _ hr]
end

section
-- From OAI/NumberTheory/Beal/PowerPrice/Trial.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PowerPrice/Penalty.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/PowerPrice/Torus.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

section

variable {«S» : Type} {ι : «S» → Type} {A «X» «B»} [Field A] [Field «B»]
abbrev _root_.Function.Var («X» : Type) (ι : TyOn «S») := Sigma ι ⊕ «S» × Fin F Nat.card «X»
variable {«C» : Type}

/-- Extract signal variables. -/
def _root_.PowerPrice.sig (z : ι.Var «X» → «C») s i := z <| .inl mk s i

/-- Marker variable, replaced by 1 at index zero. -/
def _root_.Fin.powerPriceMark [One «C»] (z : ι.Var «X» → «C») s  «k»  :=
  if k.val = 0 then 1 else z <| .inr mk s «k»

/-- Combine the two sets of weights. -/
def _root_.Function.Var.powerPriceExtend «X» («w» : J Q s ι ℝ) (f : «S» → FnR ℕ) : ι.Var «X» → ℝ
    :=
  Sum.elim (ν «p» «w» «p».1 «p».2) ν «p» f «p».1 «p».2.val

variable [Fintype «S»] [Fintype.Each ι]
def _root_.Gauss.Arena.vars «X» (a : Gauss.Arena A «B») («w» : J Q s ι ℝ) :=
    PowerPrice.sig p a.x Function.Var.powerPriceExtend «X» «w» 0

section
variable («R» : ι.Rig A «X») [Finite «X»] [Nonempty «X»]

def _root_.Function.Rig.trial : Gauss.Trial A F ι.Var «X» «X» := ⟨R.env, R.tap, «S», k Fin _, ν s
    Real.coneUp <| R.top s, names s «k» x «k».powerPriceMark MvPolynomial.X s *
    R.signal MvPolynomial.C F PowerPrice.sig MvPolynomial.X .. ^ k.val, R.separates, k mk G .«mk» 0
        Nat.card_pos by
    simp [Fin.powerPriceMark], by
    intro s «k» x
    apply MulMemClass.mul_mem
    unfold Fin.powerPriceMark
    split
    simp
    exact Gauss.intPoly_X _
    apply pow_mem
    exact sum_mem Local i MulMemClass.mul_mem eK Gauss.intPoly_X p Gauss.intPoly_C R.integral s
        i x⟩

lemma _root_.Function.Rig.trial_scale g : V R.scale g trial = R.trial.scale g := by
  simp  [ Function.Rig.trial, Function.Rig.scale, Cone.up_mul]
  rfl

end
end
open BigOperators
section
def _root_.Real.pen r b  («k» : ℕ)  := «k» * Max.max 0 (Real.log «k» - Real.log M b r - 1) / M 2 b
@[simp] lemma _root_.PowerPrice.pen_zero r b : Real.pen r b 0 = 0 := by simp [Real.pen]

lemma _root_.LE.le.tangent {x y } : Z x → OVal y → x * u (y.log - Real.log x) ≤ y := by
  intro hx hy
  rcases hx.eq_or_lt with h | h
  simpa [← h] using hy.le
  rw [← hy.ne'.log_div h.ne', mul_comm, ← h.le_div_iff₀, ← le_sub_iff_add_le]
  apply Real.log_le_sub_one_of_pos
  positivity
variable {r b }

/-- Expectation envelope. -/
def _root_.Real.powerPriceG r  («p» : ℝ × ℝ)  :=
  «p».2 / 2 * (Real.log B «p».2 «p».1 - r.log - Real.eulerMascheroniConstant) + r / 2

lemma _root_.PowerPrice.expect_pen_le (hr : OVal r) (hb : OVal b) {n } d i :
    𝔼 «k» : Nat.WeakComposition n d, r.pen b F k.val i ≤ Real.powerPriceG r (1/b, d/n/b) := by
  have auxLemma «k» :
    r.pen b «k» ≤ B C M «k» F Real.log «k» M «k» u F Real.log M b r M b r / M 2 b
  unfold Real.pen
  gcongr
  rw [P mul_max_of_nonneg <| by positivity]
  apply max_le
  linear_combination «k».cast_nonneg.tangent <| show OVal b*r by positivity
  nlinarith
  have : NeZero n := .«mk» i.pos.ne'
  have :
      𝔼 «k» : n.WeakComposition d, k.val i * Real.log F k.val i ≤
        d / n * C u F Real.log u J C d n Real.eulerMascheroniConstant := by
    calc
      _ ≤ 𝔼 «k» : Nat.WeakComposition .., (k.val i * harmonic F k.val i -
          k.val i * Real.eulerMascheroniConstant) := by
        apply Finset.expect_le_expect
        intro «k» _
        by_cases h : k.val i = 0
        simp_all
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ <| by positivity
        have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' <| k.val i
        grind [Real.eulerMascheroniSeq']
      _ ≤ _ := by
        rw [Finset.expect_sub_distrib, ← Finset.expect_mul .., Nat.WeakComposition.expect_val,
            mul_sub]
        exact sub_le_sub_right (by
          have hn : T 0 ℝ < n := Nat.cast_pos.mpr i.pos
          have auxLemma d :
            𝔼 «k» : n.WeakComposition d, Nat.weakCompositionFee F k.val i =
              u J C d n * (harmonic B d n - n.harmonic)
          induction d
          rw [Fin.expect_zero]
          simp [Nat.weakCompositionFee]
          rename_i d ih
          rw [i.expect_step d Nat.weakCompositionFee ν x x.weakCompositionFee + x+1]
          rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Nat.WeakComposition.expect_val,
              Fintype.expect_const,
            ih, Nat.succ_add, harmonic_succ]
          push_cast
          field_simp
          ring
          intro
          unfold Nat.weakCompositionFee
          simp
          field_simp
          ring
          have h x  : x * x.harmonic = x.weakCompositionFee - harmonic x + x
          unfold Nat.weakCompositionFee
          ring
          simp_rw [h]
          rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, auxLemma,
              Nat.WeakComposition.expect_val]
          linear_combination (by
            induction d
            simp [i.expect_zero (harmonic ·)]
            rename_i d ih
            rw [i.expect_step d (harmonic ·) k 1, Fintype.expect_const,
                Nat.succ_add,
              harmonic_succ]
            push_cast
            rw [add_sub_right_comm, ← one_div]
            exact ih.add_le_add <| one_div_le_one_div_of_le (by positivity) <| by linarith
            intro
            rw [harmonic_succ]
            push_cast
            grind : harmonic B d n - harmonic n
                  ≤ 𝔼 «k» : Nat.WeakComposition n d, T w harmonic k.val i ℝ) + d / n * (by
            have := Real.strictAnti_eulerMascheroniSeq'.antitone <| show n ≤ d+n by omega
            simp [Real.eulerMascheroniSeq', i.pos.ne'] at this
            rw [div_add_one hn.ne', Real.log_div (by positivity) hn.ne']
            linarith : harmonic B d n - harmonic n ≤ Real.log u J C d n)) _
  apply (Finset.expect_le_expect Local «k» auxLemma _).trans
  rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Fintype.expect_const,
    ← Finset.expect_mul .., Nat.WeakComposition.expect_val,
    Real.powerPriceG, ← add_div, Real.log_div (by positivity) hb.ne', hb.ne'.log_mul hr.ne']
  linear_combination this / M 2 b + r/2 * hb.ne'.mul_inv_cancel₀
end

variable {«K» A «X» «S» : Type} {ι : «S» → Type} [Field «K»] [Field A]

def _root_.Function.Rig.RMS [Fintype.Each ι] [NumberField «K»] [Fintype «X»]
    («R» : ι.Rig A «X») e  (ρ : («K» →+* ℂ) → J Q s ι ℝ)  :=
  ∃ «B» : _ → FnR «S»,
    (∀ (σ : A →+* ℂ) s, S i Real.exp M 2 W ρ F σ.comp e s i *
      𝔼 x, ‖σ <| R.coeff s i x‖ ^ 2 ≤ «B» F σ.comp e s) ∧
    Q s 𝔼 σ, «B» σ s ≤ 1

/-- Weights of the marker variables in the initial trial. -/
def _root_.Function.powerPriceCharges (m : FnR «S») α b ε s «k» :=
  ε * Real.pen (m s * Real.exp (-2*α)) b «k»

@[simp] lemma _root_.Function.charges_zero m α b ε (s : «S») :
    Function.powerPriceCharges m α b ε s 0 = 0 := by simp [Function.powerPriceCharges]

def _root_.PowerPrice.signed (z : Function.Var .. → ℂ) (d : Function.Var .. → Bool) (j : ι.Var «X»)
    :=
  if d j then -z j else z j

def _root_.Real.powerPriceRadius (ρ : J Q s ι ℝ) m α b   :=
  Function.Var.powerPriceExtend «X» (μ s i α + ρ s i) <| Function.powerPriceCharges m α b <| -b
variable [Fintype.Each ι] («R» : ι.Rig A «X»)
section
variable (σ) {ρ m α b}
  {z : ι.Var «X» → ℂ} (hz : Q j ‖z j‖ = Real.exp (Real.powerPriceRadius ρ m α b j))
include hz

variable [Fintype (ι.Var «X» → Bool)]

end
variable («Q» : Q s ι s → ℝ)

/-- Weights in the initial rig. -/
def _root_.Real.powerPriceWt b s i := «Q» s i / b

/-- How the weight numerators shift with the torus radii. -/
def _root_.Real.powerPriceShift κ α (ρ : J Q s ι ℝ) s i :=
  «Q» s i + κ * B α G ρ s i
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
section
open Classical
variable {L} {«X» Y «Z» : Type} [Finite «X»]
  {b  : Cone.PriceModel.Body L «X»} {«V» : ExtendedRiemannHypothesis.View Plane «X»} {f : «X» → Y}
section
variable (b )
/-- `b` carries taps jointly determining `f`. -/
def _root_.Cone.PriceModel.Body.Encodes (f : «X» → Y)  :=
  E «V» b + L.bodyView «V» ≤ b ∧
    Q x Q x' (Q a V.rel a x x') → f x = f x'

def _root_.Cone.PriceModel.Body.Sep := b.Encodes id
end
variable {g : «X» → «Z»}
theorem _root_.Cone.PriceModel.Body.Encodes.mono : b.Encodes f → (Q x Q x' f x = f x' → g x = g x')
    → b.Encodes g :=
  by
  rintro ⟨«V»,hb,hV⟩ hf
  use «V», hb, by tauto

theorem _root_.Cone.PriceModel.Body.Encodes.add_right (h : b.Encodes f) c : b+c |>.Encodes f := by
  let receipt «V» hb hV := h
  use «V»
  constructor
  rw [add_right_comm]; gcongr
  assumption

theorem _root_.Cone.PriceModel.Body.Encodes.add_left (h : b.Encodes f) c : c+b |>.Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem _root_.Cone.PriceModel.Body.Encodes.pair : b.Encodes f → b.Encodes g → b.Encodes ν x (f x,
    g x) := by
  intro ⟨«V», hb, hV⟩ receipt «W» hc hW
  refine receipt («V» ⊔ «W») J names x y r Prod.ext W hV x y (by simp_all) <| hW x y <| by simp_all
  rw [Cone.PriceModel.Body.view_sup, ← add_assoc]
  exact hb.add_le_add le_rfl R hc

theorem _root_.Cone.PriceModel.Body.Encodes.map (h : b.Encodes f) «p» : b.map «p» |>.Encodes f := by
  let receipt «V» hb hV := h
  use V.map «p»
  constructor
  simpa using hb.map_mono «p»
  tauto

theorem _root_.Cone.PriceModel.Body.Sep.add_right (h : b.Sep) c : b + c |>.Sep :=
    Cone.PriceModel.Body.Encodes.add_right h c
def _root_.Cone.PriceModel.Body.Sep.add_left (h : b.Sep) c := Cone.PriceModel.Body.Encodes.add_left
    h c
variable [Finite Y]
theorem _root_.Cone.PriceModel.Body.Sep.encodes_comap (h : b.Sep) (r : Y → «X») : b.comap r
    |>.Encodes r :=
  by
  let receipt «V» hb hV := h
  use V.comap r
  constructor
  simpa using hb.bodyComap_mono r
  tauto
theorem _root_.Cone.PriceModel.Body.Sep.comap (h : b.Sep) {r : Y → «X»} (hr : r.Injective) :
    b.comap r |>.Sep := h.encodes_comap r K mono by assumption
def _root_.Cone.PriceModel.Body.Sep.map (h : b.Sep) «p» := Cone.PriceModel.Body.Encodes.map h «p»
theorem _root_.Cone.PriceModel.Body.Sep.shift (h : b.Sep) a : b.shift a |>.Sep := h.map _
theorem _root_.Cone.PriceModel.Body.Sep.prod {c : L.Body Y} (h : b.Sep) («k» : c.Sep) :
    b.comap Prod.fst + c.comap Prod.snd |>.Sep :=
  h.encodes_comap Prod.fst |>.add_right _ |>.pair <| k.encodes_comap Prod.snd |>.add_left _

-- 24
theorem _root_.Cone.PriceModel.Body.sep_pi {I } [Fintype I] {Y : TyOn I} [Finite.Each Y]
    {b : Q i L.Body _} (h : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i Y i => x i).Sep := by
  have e i : (S j V b j comap fun x : Q i Y i => x j).Encodes <| ν x x i
  rw [← P Finset.add_sum_erase <| Finset.mem_univ i]
  exact h i |>.encodes_comap _ |>.add_right _
  choose «V» hb hV using e
  refine receipt F .join «V» (J) names x y r funext <| by tauto
  rw [Cone.PriceModel.Body.view_join]
  apply Finset.sum_induction _ ν a _+a ≤ _
  intro a c ha hc
  rw [← add_assoc]
  exact ha.add_le_add le_rfl R hc
  simp
  tauto

theorem _root_.ExtendedRiemannHypothesis.View.Separates.sep_view : V.Separates → V
    L.bodyView «V» Sep := k receipt «V» (by simp) by assumption

@[simp] theorem _root_.Plane.sep_tap a: X L.bodyTap a (id:
    «X» → «X») Sep:= receipt _
    (Cone.PriceModel.Body.view_add_self ..).le by tauto

theorem _root_.Finset.Nonempty.sep_taps {«S» } : S.Nonempty → X L.bodyTaps «S» (id : «X» → «X»)
    Sep := ν h receipt _ (Cone.PriceModel.Body.view_add_self ..).le J P «k» «k» _
        h.choose_spec
end

section
section
open Classical
variable {L «X» Y}
/-! ### Backs -/

/-- Rear chain on one side. Up to reflection this is the path from (0,-1),
straight towards (1,0), then continuing vertically. We cut it off at
the ray of temperature zero for slope `s`, and use the vertices. -/
def _root_.Real.rearSide (sign s : ℝ) : Finset Plane :=
  let := (1 + Max.max s 0)⁻¹
  { !₂[sign * this, this - 1], !₂[sign * this, -s * this] }

def _root_.Cone.Sector.rear (I : Cone.Sector)  :=
  Insert.insert (Real.coneUp <| -1) <| Real.rearSide 1 I.hi ∪ Real.rearSide J M 1 J M I.lo
variable («R» : Cone.Rows «X»)
/-- The rear taps at scale `r`. -/
def _root_.Cone.Rows.backs (r : ℝ)  :=
  (ExtendedRiemannHypothesis.View.join ν i Function.viewCopies V R.tag i rear J F R.equiv i).map (r
      • ·)
theorem _root_.Cone.Rows.backs_has r: R.backs r |>.Has (Real.coneUp <| -r) id:= names x y «k»
    R.equiv.injective
    F funext ν i «k» _ (by rw [← Cone.up_mul]; simp: r • Real.coneUp _ = Real.coneUp _) i Res
    Finset.mem_insert_self

theorem _root_.Cone.Rows.backs_separates r : R.backs r |>.Separates :=
  J P h R.backs_has r <| h _

/-- Ordinary width budget for backs and origin taps at scale one. -/
def _root_.Cone.Rows.base :=
  S i Finset.flatWidth G Insert.insert 0 V R.tag i rear * Real.log w Nat.card R.α i

/-- Translation cost. -/
def _root_.Cone.Rows.drift a   := S i V R.tag i dot a * Real.log w Nat.card R.α i
def _root_.Cone.Env.drift (A : Cone.Env «X») a   := A.rows.drift a

section
/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def _root_.Cone.PriceModel.Body.ord (b : Cone.PriceModel.Body L «X»)  := L.price.real b.out.lay
    b.out.total

section
variable [Finite «X»] (b : Cone.PriceModel.Body L «X»)
/-- Add backs. -/
def _root_.Cone.PriceModel.Body.backed («R» : Cone.Rows «X») r   := b + L.bodyView F R.backs r
theorem _root_.Cone.PriceModel.Body.sep_backed «R» r : b.backed «R» r |>.Sep :=
  V ExtendedRiemannHypothesis.View.Separates.sep_view F R.backs_separates r add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def _root_.Cone.PriceModel.Body.cost (A : Cone.Env «X»)  :=
  Filter.atTop.limUnder ν r X b.backed A.rows r ord - r * A.rows.base
end

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def _root_.Cone.PriceModel.Body.FrameLE (b c : Cone.PriceModel.Body L «X») d   :=
  ∀ ⦃Y ⦄ [Finite Y] [Nonempty Y] f (s : L.Body Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem _root_.Cone.PriceModel.Body.FrameLE.trans {b c e : Cone.PriceModel.Body L «X»} {d d' } :
    b.FrameLE c d → c.FrameLE e d' → b.FrameLE e
    B d d' :=
  by
  intro h «k» Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact h f s hs R add_le_add W «k» f s hs le_rfl
variable {b c : Cone.PriceModel.Body L «X»}
theorem _root_.Cone.PriceModel.Body.FrameLE.mono {d d' } : b.FrameLE c d → d ≤ d' → b.FrameLE c d'
    :=
  fun h hle Y _ _ f s hs => h f s hs R le_rfl.add_le_add hle

theorem _root_.Cone.PriceModel.Body.FrameLE.add_left {b c d } (h : b.FrameLE c d) (a : L.Body «X») :
    a+b |>.FrameLE B a c d := by
  intro Y _ _ f s hs
  simpa  [ add_assoc] using P h eK hs.add_right

theorem _root_.Cone.PriceModel.Body.FrameLE.add_right {b c d } (h : b.FrameLE c d) (a : L.Body «X»)
    :
    b+a |>.FrameLE B c a d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem _root_.Cone.PriceModel.Body.FrameLE.comap {d } (h : b.FrameLE c d) (f : Y → «X») :
    b.comap f |>.FrameLE F c.comap f d := by
  intro «Z» _ _ g s hs
  simpa   using h _ s hs

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive _root_.Cone.PriceModel.Body.Slide {L } (t : ℝ) : {«X» : Type} → Cone.PriceModel.Body .. →
    Cone.PriceModel.Body .. → Cone.PriceModel.Body L «X» → Prop
  | refl {«X» : Type} (b : L.Body «X») : Slide t b b b
  | add {«X» : Type} {b c e b' c' e' : L.Body «X»} (h : Slide t b c e) («k» : Slide t b' c' e') :
      Slide t B b b' B c c' <| e+e'
  | comap {«X» Y : Type} {b c e } (h : Slide t b c e) (f : Y → «X») :
      Slide t F b.comap f F c.comap f <| e.comap f
  | shift {«X» : Type} {b c e : L.Body «X»} (h : Slide t b c e) a «p» :
      Slide t F b.shift a F c.shift «p» <| e.shift <| C 1 t • a + t • «p»
  | leg {«X» I } [Finite I] {M₀ M₁ Mm : Cone.PriceModel.Leg ..} (f : I → «X» → L.K)
      (c₀ c₁ cm : I → L.K) a «p»
      (n₀ : Q i c₀ i ≠ 0) (n₁ : Q i c₁ i ≠ 0) (nm : Q i cm i ≠ 0)
      (g₀ : M₀.Gen μ i x c₀ i * f i x) (g₁ : M₁.Gen μ i x c₁ i * f i x)
      (gm : Mm.Gen μ i x cm i * f i x)
      (h : Q i Real.log w L.av cm i =
        C 1 t * Real.log w L.av c₀ i + t * Real.log w L.av c₁ i) :
      Slide t F M₀.atSite a F M₁.atSite «p» <| Mm.atSite <| C 1 t • a + t • «p»

theorem _root_.Plane.slide_tap [Finite «X»] t (f : «X» → Y) a «p» :
    Cone.PriceModel.Body.Slide t W Cone.PriceModel.bodyTap L a f W Cone.PriceModel.bodyTap L «p» f
        <|
        Cone.PriceModel.bodyTap L (C 1 t • a + t • «p») f := by
  simpa using (Cone.PriceModel.Body.Slide.refl  <| Cone.PriceModel.bodyTap L 0 f).shift ..

theorem _root_.Cone.PriceModel.Body.slide_sum {I t } s {b c e : I → L.Body «X»}
    (h : J Local i s Cone.PriceModel.Body.Slide t F b i F c i <| e i) :
    Cone.PriceModel.Body.Slide t (∑ i ∈  s, b i) (∑ i ∈  s, c i) <| ∑ i ∈  s, e i := by
  induction s using Finset.induction_on
  tauto
  rename_i i s hi ih
  simpa [hi.sum_insert] using (h i <| by simp).add <| by simp_all

/-- Restrict a product power to words in `s`. -/
def _root_.Cone.PriceModel.Body.batch (b : L.Body «X») {n } (s : Finset <| Fin n → «X») : L.Body s
    :=
  S i b.comap ν x x.val i
end
end

open Classical
variable {«K» «X» I}
theorem _root_.Cone.Fam.Sim.tpi [Fintype I] [CommRing «K»] {«R» } {t «u» : I → Cone.Fam «K» «X»}
    (h : Q i t i |>.Sim «R» <| «u» i) : t.famTpi.Sim «R» «u».famTpi := by
  let (i : I) := Fintype.ofFinite V t i idx
  simp only [Cone.Fam.sim_iff] at h ⊢
  let mk f hf := Classical.axiomOfChoice h
  let := «u».famTpi
  let a i («p» : t.famTpi.idx × this.idx) := («p».1 i, «p».2 i)
  use ν «p» ∏ i, f i G a i «p», Layout.pure_prod Local i (hf i).1.pull <| k cap ν h mk F h.1 i h.2 i
  intro x y
  simp only [ J X hf, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem _root_.Cone.PriceModel.Body.gen_sum {L } [Fintype I] {b : I → Cone.PriceModel.Body L «X»}
    {t }
    (h : Q i b i K Gen t i) : S i b i |>.Gen <| Function.famTpi t := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with _ | hn
    · simp
      apply Cone.PriceModel.Body.zero_gen.reindex ⟨μ _ i isEmptyElim i, (), Function.const _ rfl,
          k funext isEmptyElim⟩
      exact k cap mk G Function.const _ isEmptyElim Function.const _ trivial
      simp
    let i := hn.choice
    rw [Fintype.sum_eq_add_sum_subtype_ne ..]
    let localVal' := {j // j ≠ i}
    let := t i K tmul Function.famTpi fun j : localVal' => t j
    have : t.famTpi.Sim L.int this ∧ this.Sim ..
    apply Equiv.sim_equiv Res Equiv.piSplitAt
    intro a «p» q
    constructor
    tauto
    intro h j
    by_cases e : j = i
    subst j
    exact h.1
    exact h.2 mk j e
    exact μ x «p» Fintype.prod_eq_mul_prod_subtype_ne ..
    exact (h i K add ih _ (he ▸ Fintype.card_subtype_lt  <| not_not.mpr rfl)
      (I := localVal')   (h ·) rfl).change this.2 this.1

/-- Restrict a power to words in `s`. -/
abbrev _root_.Cone.Fam.batch [CommMonoid «K»] (t : Cone.Fam «K» «X») {n }
    (s : Finset <| Fin n → «X») :
    Cone.Fam «K» s :=
  Function.famTpi ν i t.comap ν x x.val i

section
variable [CommSemiring «K»] [Finite «X»] {«V» : ExtendedRiemannHypothesis.View Plane «X»}
theorem _root_.Cone.Fam.total_view_tmul_encode t (h : V.Separates) x j :
    V V «V».famView «K» tmul t total fee F V.encode x j = t.coeff x j := by
  let := Fintype.ofFinite «X»
  simp [Cone.Fam.total_apply,  h.injective.eq_iff]

variable {n}
theorem _root_.Function.total_batch_encode t (h : V.Separates) {s }
    «w» (hw : «w» ∈ s) (j : Fin n → t.idx) :
    V V V «V».famView «K» tmul t batch s total (ν i fee w V.encode «w» i F j i) =
      ∏ i, t.coeff F «w» i F j i := by
  rw [Cone.Fam.total_apply, Finset.sum_eq_single mk «w» hw]
  simp
  intro v _ hv
  let mk i hi := Function.ne_iff.mp F hv.mt Subtype.ext
  dsimp
  apply Finset.prod_eq_zero <| Finset.mem_univ i
  simp_all [h.injective.eq_iff]
  simp

variable {K'} [CommSemiring K']
  (t) (φ : «K» →+* K')

end
end
end

/-- The only abstract law is convexity along slides. The other ordinary
pricing laws follow directly from the price model. -/
class _root_.Cone.Costs  where
  ord_slide {L «X» } [Finite «X»] {t } {b₀ b₁ bm : Cone.PriceModel.Body L «X»}
    : b₀.Slide t b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ C 1 t * b₀.ord + t * b₁.ord

/-- Convex function bounded above far right. -/
theorem _root_.LE.le.antitone_of_convex_bdd {f : FnR ℝ} : Set.univ.ConvexOn ℝ f →
    Filter.atTop.IsBoundedUnder (·
    ≤ ·) f → Antitone f :=
  by
  intro hf hb x y hxy
  rcases hxy.eq_or_lt with rfl | h
  rfl
  let mk «M» hM := hb
  have  := by
    apply ge_of_tendsto <| tendsto_const_nhds (x := «M» - f y).div_atTop <|
      P Filter.tendsto_atTop_add_const_right Filter.tendsto_id
    filter_upwards [hM, Filter.eventually_gt_atTop y] with z hz hyz
    exact hf.slope_mono_adjacent trivial trivial h hyz R div_le_div_of_nonneg_right eK
        hz.sub_le_sub_right F sub_nonneg.mpr hyz.le
  rwa [div_le_iff₀ <| sub_pos.mpr h, MulZeroClass.zero_mul, sub_nonpos] at this

variable {«X» Y} [Finite «X»]

variable {L}

theorem _root_.Cone.PriceModel.Body.stage_convex [Cone.Costs] (b : Cone.PriceModel.Body L «X») «R» :
    Set.univ.ConvexOn ℝ ν r X b.backed «R» r ord - r * R.base := by
  use convex_univ
  intro x _ y _ s t hs ht he
  have : s = 1-t
  linarith
  subst s
  refine le_trans G sub_le_sub_right ((Cone.Costs.ord_slide (b₀ := b.backed «R» x) (b₁ := b.backed
      «R»
      y)) (J) mk ht by linarith) _ J
  simp [Cone.PriceModel.Body.backed, Cone.Rows.backs, ← Cone.PriceModel.Body.map_view,
      Cone.PriceModel.Body.view_join, Cone.PriceModel.Body.sum_map]
  refine .add eK .refl <| Cone.PriceModel.Body.slide_sum _ Local i J
  have hh s : L.bodyTaps s J F R.equiv i = ∑ a ∈ s, L.bodyTap a J F R.equiv i
  induction s using Finset.induction_on
  simp
  rename_i h ih
  rw [h.sum_insert, ← Finset.singleton_union, Cone.PriceModel.Body.taps_union,
      Cone.PriceModel.Body.taps_singleton, ih]
  rw [← Cone.PriceModel.bodyTaps, hh]
  simp
  refine Cone.PriceModel.Body.slide_sum _ Local a J
  simp_all [add_smul, SemigroupAction.mul_smul, Plane.slide_tap]
  apply le_of_eq
  ring

variable [Nonempty «X»] {b c : Cone.PriceModel.Body L «X»}
theorem _root_.Cone.PriceModel.Body.FrameLE.stage {d } (h : b.FrameLE c d) «R» r :
    X b.backed «R» r ord ≤ X c.backed «R» r ord + d := by
  simpa  [Cone.PriceModel.Body.backed, add_comm _] using h id _ w
      ExtendedRiemannHypothesis.View.Separates.sep_view
      R.backs_separates r
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Joint convexity and translation invariance on the plane

Consequences of the general `real_between`.
-/

variable {«K» «M» «X»} [Field «K»] [Finite «X»] {v : AbsoluteValue «K» ℝ} («p» : v.PlanePrice)
/-- Joint placement convexity (the paper at `r:jointplacement`). -/
theorem _root_.Function.Price.convexOn_real (L : Layout «M» «X») «T» :
    Set.univ.ConvexOn ℝ ν z p.real F L.map z «T» := by
  use convex_univ
  rintro h - «k» - a b ha hb hab
  let localVal'' := 1 - b
  obtain rfl : a = localVal''
  linarith
  apply p.real_between L «T» h «k» _ mk hb by linarith
  intro i _
  simp  [Plane.width_pair, dist_eq_norm]
  let localVal := localVal'' • h i + b • «k» i
  let := h i - «k» i
  rw [show h i - localVal = b • this by module,
    show localVal - «k» i = localVal'' • this by module,
    norm_smul, hb.norm_of_nonneg, norm_smul, ha.norm_of_nonneg]
  tauto

/-- Translation invariance. -/
theorem _root_.Function.Price.translation «L» («T» : «X» → «K») z :
    p.real F L.map (· + z) «T» = p.real L «T» := by
  have aux L z :
    p.real F L.map (· + z) «T» ≤ p.real L «T»
  by_cases hT : «T» = 0
  simp_all
  have : Nonempty «X» := ⟨Function.ne_iff.mp hT |>.choose⟩
  let mk x hx := Finite.exists_max <| v ∘ «T»
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) i := C 1 t • i + z
  have : Filter.Tendsto (ν t p.real w L.map f t «T») F nhds 0 F nhds G p.real F L.map (· + z) «T»
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (by simp) ν t p.move_on L «T» F f t (· + z) _ names _ hi hn V hn F
      L.finite_supp.mem_toFinset.mpr hi elim
  simp only [Plane.width_pair]
  simpa [f] using (by fun_prop: Continuous ν t ∑ i ∈ L.finite_supp.toFinset, dist (f t
      i) (i+z) * Real.log _).tendsto 0
  apply le_of_tendsto p this.mono_left nhdsWithin_le_nhds (s := Set.Ioi 0)
  filter_upwards [zero_lt_one.Ioc_mem_nhdsGT] with t ht
  have := p.convexOn_real L «T» |>.2 F Set.mem_univ id (Set.mem_univ k t⁻¹ •
      z) F sub_nonneg.mpr ht.2 ht.1.le Res sub_add_cancel
  dsimp only at this
  rw [show C 1 t • id + t • _ = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, show L.map (k t⁻¹ • z) = Layout.atom _ «X» by
      ext
      use μ h e L.separate <| by tauto
      simp_all, smul_eq_mul, smul_eq_mul] at this
  linarith  [ mul_le_mul_of_nonneg_left (by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, G p.val_pure X
        Layout.at_atom _ «T» pure x hx]
    exact p.entry_le_val .. : p.real G Layout.atom (t⁻¹ • z) «X» «T» ≤ p.real L «T») ht.1.le]
  apply le_antisymm Res aux
  have := aux F L.map (· + z) <| -z
  rwa [← Layout.map_comp, show _ ∘ _ = id by grind, Layout.map_id] at this
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«L» «X» Y} [Finite «X»] {t «u» : Cone.Fam L.K «X»} {b c : Cone.PriceModel.Body L «X»}
/-- A simulation gives a (possibly non-strict) price decrease for totals. -/
theorem _root_.Cone.Fam.Sim.val_le_of_sim: t.Sim L.int «u» → L.price.val
    u.lay u.total ≤ L.price.val t.lay t.total := by
  intro h
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite t.idx
  let receipt «k» hk e := Cone.Fam.sim_iff.mp h
  apply L.price.mono_kernel F hk.hom L.int.subtype J V «k» property
  intro
  simpa [Cone.Fam.total_apply,e,Finset.sum_mul] using Finset.sum_comm

theorem _root_.Cone.Costs.ord_eq : b.Gen t → b.ord = L.price.real t.lay t.total := ν h congrArg _ G
    le_antisymm w
    Cone.Fam.Sim.val_le_of_sim h.sim b.out_gen.mem w Cone.Fam.Sim.val_le_of_sim
      b.out_gen.sim h.mem

theorem _root_.Cone.PriceModel.Body.Gen.sep_sim_view : b.Gen t → b.Sep → E «V»
    V.Separates ∧ t.Sim L.int G ExtendedRiemannHypothesis.View.famView L.K «V» := by
  intro h receipt «V» hb hV
  use «V»
  constructor
  assumption
  exact Cone.PriceModel.Body.view_gen .. |>.le_iff h F b.nonneg.le_add_of_nonneg_left.trans hb

section
variable [Nonempty «X»]
/-- Separation ensures totals are nonzero. -/
theorem _root_.Cone.PriceModel.Body.Gen.total_ne_zero : b.Gen t → b.Sep → t.total ≠ 0 :=
    by
  intro h hb
  let := Fintype.ofFinite «X»
  let receipt «V» hV hs := h.sep_sim_view hb
  intro he
  have := hs.val_le_of_sim
  simp [L.price.val_eq_bot.mpr he, L.price.val_eq_bot] at this
  have := this.congrFun w V.encode Classical.arbitrary «X»
  simp [Cone.Fam.total_apply, hV.injective.eq_iff] at this

theorem _root_.Cone.PriceModel.Body.Gen.val_ord : b.Gen t → b.Sep → L.price.val t.lay
    t.total = ↑b.ord := by
  intro h hb
  simpa  [Cone.Costs.ord_eq h] using L.price.val_eq_real _ F h.total_ne_zero hb

theorem _root_.Cone.Costs.ord_mono : b.Sep → b ≤ c → b.ord ≤ c.ord := by
  intro hb h
  rw [← WithBot.coe_le_coe, ← b.out_gen.val_ord hb]
  exact Cone.Fam.Sim.val_le_of_sim G b.out_gen.le_iff c.out_gen h R L.price.val_le_real ..

end
variable [Finite Y]
theorem _root_.Equiv.ord_equiv (b : L.Body Y) (e : «X» ≃ Y) : V b.comap e ord = b.ord := by
  rw [Cone.Costs.ord_eq <| b.out_gen.comap e]
  exact congrArg _ <| funext ν i finsum_comp_equiv e (f := ν x b.out.coeff x i)

theorem _root_.Cone.Costs.ord_shift (b : L.Body «X») a : V b.shift a ord = b.ord :=
  Cone.Costs.ord_eq eK b.out_gen.map R L.price.translation ..

variable [Nonempty «X»]
theorem _root_.Cone.PriceModel.Body.Sep.ord_prod [Nonempty Y] {c : L.Body Y} : b.Sep
    → c.Sep →
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord :=
  by
  intro hb hc
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  rw [Cone.Costs.ord_eq w V b.out_gen.comap Prod.fst add c.out_gen.comap Prod.snd]
  refine Eq.trans J <| P L.price.real_tmul F b.out_gen.total_ne_zero hb F c.out_gen.total_ne_zero hc
  congr 1
  funext
  simp only [Cone.Fam.total_apply, Fintype.sum_prod_type, Tensor.tmul_apply, Finset.sum_mul_sum]

theorem _root_.Cone.Costs.ord_pi {ι } [Fintype ι] {«X» : TyOn ι}
    [Finite.Each «X»] [Nonempty.Each «X»] {b : Q i L.Body _} (hb : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i «X» i => x i).ord = S i V b i ord := by
  let (i : ι) := Fintype.ofFinite <| «X» i
  rw [Cone.Costs.ord_eq p Cone.PriceModel.Body.gen_sum by tauto]
  refine Eq.trans J <| L.price.real_tpi _ ν i Cone.PriceModel.Body.Gen.total_ne_zero V b i out_gen
      <| hb i
  congr 1
  funext
  simp only [tpi,Cone.Fam.total_apply,Fintype.prod_sum]

variable («L» «X»)
theorem _root_.Cone.PriceModel.ord_taps {«S»}: S.Nonempty → (Cone.PriceModel.bodyTaps L «S» (id:
    «X» → «X»)).ord = «S».flatWidth
        * Real.log F Nat.card «X»:= by
  intro hs
  let := Fintype.ofFinite «X»
  let «V» : ExtendedRiemannHypothesis.View Plane «X» := id.viewCopies «S»
  have : Cone.PriceModel.bodyTaps .. |>.Gen F «V».famView L.K := Cone.PriceModel.Body.view_gen ..
  rw [← WithBot.coe_eq_coe, ← this.val_ord hs.sep_taps, (by
    funext
    rw [Cone.Fam.total_apply, Finset.sum_apply]
    grind: (ExtendedRiemannHypothesis.View.famView ..).total = S x (if ·
        = V.encode x then T 1 L.K else 0)), L.price.direct hs]
  simp [L.price.val_delta, ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card,
      ExtendedRiemannHypothesis.View.famView]
  intro _ receipt x y h
  obtain ⟨a,ha⟩ := Quotient.exists_rep _
  obtain ⟨b,hb⟩ := Quotient.exists_rep _
  exact (Classical.not_imp.mp ν e h w ha.symm.trans V Quotient.sound e trans hb).1
  intro a ha i j x y hx hy h
  simp_all
  tauto
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Sizes of tensor formats

Bit sizes multiply by the number of copies under tensor powers and add
under products of nonempty formats.
-/

/-! ## Size -/

variable («X»)
theorem _root_.Tensor.bits_nonneg : Z bits «X» := by
  unfold bits
  rcases Nat.eq_zero_or_pos <| Nat.card «X» with h|h
  simp_all
  apply Real.logb_nonneg
  norm_num
  exact_mod_cast h

theorem _root_.Equiv.bits_congr {«X» Y} : «X» ≃ Y → bits «X» = bits Y := by
  intro e
  rw [bits,bits,Nat.card_congr e]

section
variable [Fintype «X»]
theorem _root_.Tensor.bits_eq :
    bits «X» = Real.logb 2 F Fintype.card «X» := by rw [bits, Nat.card_eq_fintype_card]

theorem _root_.Tensor.bits_le_iff [Nonempty «X»] r :
    bits «X» ≤ r ↔ Fintype.card «X» ≤ T 2 ℝ ^r := by
  rw [Tensor.bits_eq, Real.logb_le_iff_le_rpow (by norm_num) <| Nat.cast_pos.mpr Fintype.card_pos]

theorem _root_.Tensor.rpow_bits [Nonempty «X»] : T 2 ℝ ^ bits «X» = Fintype.card «X» := by
  rw [Tensor.bits_eq, Real.rpow_logb (by norm_num) (by norm_num) <| Nat.cast_pos.mpr
      Fintype.card_pos]

theorem _root_.Tensor.card_le_rpow_bits : Fintype.card «X» ≤ T 2 ℝ ^ bits «X» := by
  rcases isEmpty_or_nonempty «X»
  simp
  positivity
  rw [Tensor.rpow_bits]

end
theorem _root_.Tensor.bits_subsingleton [Subsingleton «X»] : bits «X» = 0 := by
  rcases isEmpty_or_nonempty «X»
  simp [bits]
  simp [bits]

@[simp] theorem _root_.Tensor.bits_bool : bits Bool = 1 := by norm_num [Tensor.bits_eq]

variable (Y) [Finite «X»]
theorem _root_.Tensor.bits_fun : bits («X» → Y) = Nat.card «X» * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem _root_.Tensor.bits_prod [Finite Y] [Nonempty «X»] [Nonempty Y] :
    bits («X» × Y) = bits «X» + bits Y := by
  simp [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    F Nat.cast_ne_zero.mpr Nat.card_pos.ne' <| Nat.cast_ne_zero.mpr Nat.card_pos.ne']

/-!
# Word types and subexponential costs

Two words of the same type agree up to permutation. For a fixed
alphabet there are only polynomially many types, so grouping terms
in a tensor power by type costs asymptotically zero bits per copy.
-/

variable {I : Type} {n}
def _root_.Function.wordType (f : n.Fin → I) : I → Fin u n := ν i mk _ Nat.lt_succ_of_le <| by
    simpa using Subtype.val_injective.card_le_card_of_injective (fun j : {j // f j = i} => j.val)

theorem _root_.Eq.perm_of_wordType_eq {f g : Fin n → I} : f.wordType = g.wordType → ∃ e :
    Equiv.Perm _, Q j g F e j = f j :=
  by
  intro h
  classical
  have hc i : Fintype.card {j // f j = i} = Fintype.card {j // g j = i}
  simp only [← Nat.card_eq_fintype_card]
  exact congrArg Fin.val F h.congrFun i
  exact mk _ Equiv.ofFiberEquiv_map J w Fintype.equivOfCardEq hc

theorem _root_.Nat.eventually_poly_le «k» {ε : ℝ} : OVal ε → tail n Filter.atTop (↑n + 1 : )^«k» ≤
    T 2 ℝ ^ M
    ε n := by
  intro hε
  let r := T 2 ℝ ^ε
  have : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0  := zero_lt_one.trans this
  filter_upwards [V Filter.tendsto_add_atTop_nat 1 eventually
      (this.tendsto_pow_const_div_const_pow_of_one_lt «k» K eventually ge_mem_nhds <|
      by positivity : ∀ᶠ m : ℕ in Filter.atTop, m^«k» / r^m ≤ 1/r)] with n hn
  have := div_le_iff₀ eK hr0.pow_pos hn
  rwa [pow_succ', ← mul_assoc, one_div, hr0.ne'.inv_mul_cancel₀, one_mul,
       ← Real.rpow_mul_natCast <| by norm_num] at this

variable (I)
theorem _root_.LT.lt.eventually_bits_types [Finite I] {ε } : OVal ε → tail n Filter.atTop bits (I →
    Fin
    u n) ≤ ε*n :=
  by
  intro hε
  classical
  let := Fintype.ofFinite I
  filter_upwards [Nat.eventually_poly_le _ hε] with n hn
  rwa [Tensor.bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Sector decomposition of tensor powers

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

The multiplicative use is in `Beal.Gauss.Diagonal`.
-/

variable {«S» «X»} («L» : Layout «S» «X»)
/-- Alphabet on which we count occurrences: site and local leg index. -/
abbrev _root_.Layout.scoreKeys := Σ a : L.supp, L.Leg a.1

noncomputable instance [Finite «X»] (L : Layout «S» «X») : Fintype L.scoreKeys := by
  haveI : Finite L.supp := L.finite_supp
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev _root_.Layout.scoreSector n := L.scoreKeys → Fin u n

variable {n} («L» : Layout «S» «X»)
/-- Fine sector decomposition by local types. -/
def _root_.Layout.sect (x : n.Fin → «X»)
    : L.scoreSector n :=
  ν «k» Function.wordType (L.coord «k».1.1 <| x ·) «k».2

variable {«L»} [Finite «X»]
def _root_.Layout.scoreSector.scoreMask («K» : Type) [Zero «K»]
    [One «K»] : L.scoreSector n → (n.Fin → «X») → «K» := μ q x if L.sect x = q then 1 else 0

/-- Representative of a sector (if nonempty). -/
def _root_.Layout.scoreSector.sample [Nonempty «X»] (q :
    L.scoreSector n)  := L.sect.invFun q

/-- Sector of a power. -/
def _root_.Layout.scoreSector.scorePiece {«K»} [CommSemiring «K»] (q : L.scoreSector
    n) «T» := n.tpow «T» * q.scoreMask «K»
end

section
open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

def _root_.Cone.PriceAt.diag {«K» «X»} [Field «K»] [Finite «X»] («p» : Cone.PriceAt «K») (D : Layout
    (Plane × Plane) «X») («T» d₀ d₁ : «X»
    → «K») {t } (ht : t ∈
    Set.Icc 0 1) (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁) (n₀ : Q x d₀ x ≠ 0) (n₁ : Q x d₁ x ≠ 0) (hn :
    Q x C 1 t*Real.log w p.av d₀ x + t*Real.log w p.av d₁ x = 0) : p.price.real F D.map (C 1 t •
    @Prod.fst Plane Plane + t • @Prod.snd Plane Plane) «T» ≤ C 1 t*p.price.real F D.map
    Prod.fst M «T» d₀ + t*p.price.real F D.map Prod.snd M «T» d₁ := by
  by_cases hT : «T» = 0
  simp_all
  let mk x hx := Function.ne_iff.mp hT
  have : Nonempty «X» := ⟨x⟩
  let «M» := D.map ν x C 1 t • x.1 + t • x.2
  let s := Insert.insert 0 M.finite_supp.toFinset
  have : s.Nonempty := Finset.insert_nonempty ..
  let c := s.flatWidth * Fintype.card D.scoreKeys
  have lim b := tendsto_const_nhds (x := b) |>.add F X Real.tendsto_log_linear 1 zero_le_one
      const_mul c
  simp at lim
  apply V lim _ ge_of_tendsto
  filter_upwards [Filter.eventually_gt_atTop 0] with n nh
  apply le_of_mul_le_mul_left _ F Nat.cast_pos.mpr nh
  rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ <| by positivity]
  have ep : ∑ q : D.scoreSector n, q.scorePiece «T» = n.tpow «T»
  ext
  simp [Layout.scoreSector.scorePiece,Layout.scoreSector.scoreMask]
  let receipt q hq h := p.price.exists_term_real this F V M.supp_pow n trans (by simp [s]) w
      ep.trans_ne hT.tpow_ne_zero n
  rw [ep, P Gauss.real_tpow hT] at h
  refine h.trans <| add_le_add J J
  have  := sub_nonneg.mpr ht.2
  simp only [«M», Layout.pow, ← Layout.map_pi]
  apply le_trans <| p.price.convexOn_real .. |>.2 F Set.mem_univ Prod.fst F Set.mem_univ Prod.snd
      this ht.1 Res
      sub_add_cancel
  have piece {d} (hd : D.Pure d) (hn : Q
      x d x ≠ 0)
      f : S i Real.log F p.av w d q.sample i + p.price.real F V
          D.pow n map f F q.scorePiece «T» ≤
      n * p.price.real F D.map f M «T» d := by
    let z := n.tpow d q.sample
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr cap hn _
    have : «T»*d ≠ 0
    exact Function.ne_iff.mpr mk x hx.mul_ne_zero F hn x
    rw [← (by simp [z, Real.log_prod, hn] : Real.log F p.av z = S i Real.log _), ← P
        Gauss.real_smul
        hz hq, ← P Gauss.real_tpow this, Layout.pow, Layout.pow, ← Layout.map_pi,
      ← WithBot.coe_le_coe, ← p.price.val_eq_real _ F hz.smul_ne_zero hq,
      ← p.price.val_eq_real _ F this.tpow_ne_zero n]
    have : V D.pow n Pure F q.scoreMask «K» :=
      Layout.Local.layoutPure_eq (Layout.local_pi ν «k» (by
        intro x y h
        unfold Layout.sect
        beta_reduce
        rw [funext (P D.at_coord _ <| h ·)] : D.pow n |>.At ..).local_atom) <| by tauto
    apply p.price.val_le_of_pull_mul eK Layout.local_id <| this.map f
    intro
    unfold Layout.scoreSector.scoreMask
    split <;> simp
    intro x
    simp [Layout.scoreSector.scorePiece,Layout.scoreSector.scoreMask, Finset.prod_mul_distrib]
    split
    rename_i hx
    have : D.sect q.sample = D.sect x := Function.invFun_eq (by tauto) R hx.symm
    have : z = n.tpow d x
    let mk c receipt f hf e := hd.factor D.finite_supp.toFinset <| by simp
    simp only [z, Tensor.tpi_apply, e, Finset.prod_mul_distrib]
    congr 1
    simp_rw [Finset.prod_comm (s := Finset.univ)]
    refine rfl.prod_congr μ a ha J
    let mk σ hσ := Eq.perm_of_wordType_eq (funext ν «k» this.congrFun ⟨mk a by simp_all, «k»⟩ :
        Function.wordType
      (ν i D.coord ..) = Function.wordType ν i D.coord ..)
    exact P σ.prod_equiv ν i hf a _ _ <| Res D.coord_eq_iff <| by grind
    simp [this]
    ring
    simp
  have := ht.1
  have := Finset.sum_eq_zero (s := Finset.univ) Local i hn F q.sample i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  linear_combination (1-t) * piece hd₀ n₀ Prod.fst + t * piece hd₁ n₁ Prod.snd - this
  simp [c,mul_assoc]
end

section
-- From OAI/NumberTheory/Beal/Cone/Rear.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/Back.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Cone/Entropy.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

open Topology
section
variable {I «J» «S» «T» r}
section
variable (I : Cone.Sector)

/-- Rear sites at scale r. -/
def _root_.Real.proofTail (r : ℝ) := I.rear.image (r • ·)
theorem _root_.Cone.Sector.rear_ne : I.rear.Nonempty := Finset.insert_nonempty ..
end

theorem _root_.Cone.Proof.tail_ne I r : Real.proofTail I r |>.Nonempty :=
  I.rear_ne.image _

theorem _root_.Finset.Nonempty.top_union (hs : S.Nonempty) (ht : T.Nonempty) s :
    s.topTemp («S» ∪ «T») = Max.max F s.topTemp «S» G Real.topTemp «T» s := by
  simp [Real.topTemp,hs,ht,Finset.sup'_union]

theorem _root_.LE.le.top_smul (hr : Z r) (hs : S.Nonempty) s :
    s.topTemp F S.image (r • ·) = r * Real.topTemp «S» s := by
  simp [Real.topTemp,hs,hr.mul₀_sup']

theorem _root_.Cone.Proof.neg_smul («S» : Finset Plane) (r : ℝ) :
    (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
  simp  [Finset.image_image, Function.comp_def]

theorem _root_.Cone.Proof.width_mono : S.Nonempty → «S» ⊆ «T» → «S».flatWidth ≤ Finset.flatWidth
    «T» := by
  intro hs h
  rw [Cone.width_eq_integral_add,Cone.width_eq_integral_add]
  apply add_le_add <;> apply MeasureTheory.integral_mono eK Finset.integrable_topTemp eK
      Finset.integrable_topTemp
  exact hs.topTemp_mono h
  exact Finset.Nonempty.topTemp_mono eK hs.image h.image_subset_image

/-! ### Rear support values -/

def _root_.Real.proofX («u» : ℝ) := (1 + Max.max «u» 0)⁻¹
theorem _root_.Real.xpos «u» : OVal Real.proofX «u» := by unfold Real.proofX; positivity
def _root_.Real.proofHigh s «u» := C s «u» * Real.proofX «u»
def _root_.Real.proofLow s «u» := -u s * Real.proofX «u» + 1

theorem _root_.Cone.Proof.top_both (I : Cone.Sector) s :
    s.topTemp I.rear = Max.max J M 1 G Max.max F s.proofHigh I.hi G Real.proofHigh J M s J M I.lo ∧
    s.topTemp F I.rear.image (-·) = Max.max 1 G Max.max F s.proofLow I.hi G Real.proofLow J M s
        J M I.lo := by
  have e d «u» :
      s.topTemp F d.rearSide «u» = Real.proofHigh M d s «u» ∧
      s.topTemp F V d.rearSide «u» image (-·) = Real.proofLow M d s «u»
  have : «u».proofX - 1 ≤ -«u» * «u».proofX
  unfold Real.proofX
  field_simp
  grind
  simp [Real.rearSide, Real.temp, show _⁻¹ = «u».proofX from rfl, Real.proofHigh, Real.proofLow]
  grind
  have this d «u» : Real.rearSide d «u» |>.Nonempty := Finset.insert_nonempty ..
  have aux {«S»} (h : S.Nonempty) a : s.topTemp G Insert.insert a «S» = Max.max F s.temp a F
      s.topTemp «S» :=
      by simp [Real.topTemp,h,h.sup'_insert]
  simp [Cone.Sector.rear, Finset.image_union,
    aux <| this .. |>.mono Finset.subset_union_left,
    aux <| this .. |>.image _ |>.mono Finset.subset_union_left,
    Finset.Nonempty.top_union Res this Res this, Finset.Nonempty.top_union (this .. |>.image _) <|
        this .. |>.image _,
    e .., e ..]

theorem _root_.LE.le.nested {«u» v } (h : «u» ≤ v) s :
    s.proofHigh v ≤ Max.max J M 1 F s.proofHigh «u» ∧ s.proofLow v ≤ Max.max 1 G Real.proofLow s «u»
        := by
  have e «u» : s.proofHigh «u» = B u s G Max.max 0 J M «u» * «u».proofX + -1
  rw [show Max.max .. = Max.max «u» 0 - «u» by grind]
  unfold Real.proofHigh Real.proofX
  grind
  have aux {a b c } hab  : a * v.proofX + c ≤ Max.max c B M b «u».proofX c
  rcases le_total a 0 with t|t
  exact le_max_of_le_left w add_le_of_nonpos_left t.mul_nonpos_of_nonpos_of_nonneg v.xpos
  exact le_max_of_le_right G add_le_add (mul_le_mul hab G inv_anti₀ (by positivity) w
      le_rfl.add_le_add h.max_le_max le_rfl v.xpos F t.trans hab) le_rfl
  rw [e,e]
  use aux <| by gcongr, aux le_rfl

theorem _root_.LE.le.width_tail_union : Z r → I ≤ «J» → Finset.flatWidth (r.proofTail I ∪
    r.proofTail «J») = Finset.flatWidth
    G Real.proofTail I r :=
  by
  intro hr h
  let mk l «u» := Cone.Sector.le_iff.mp h
  have aux s := And.intro F «u».nested s <| l.neg_le_neg.nested <| -s
  rw [Cone.width_eq_integral_add,Cone.width_eq_integral_add]
  congr 1 <;> refine MeasureTheory.integral_congr_ae <| .of_forall ν s J
  rw [Finset.Nonempty.top_union Res Cone.Proof.tail_ne Res Cone.Proof.tail_ne, Real.proofTail,
      Real.proofTail,
      hr.top_smul «J».rear_ne,
    hr.top_smul I.rear_ne, Cone.Proof.top_both .. |>.1, Cone.Proof.top_both .. |>.1]
  exact max_eq_left <| mul_le_mul_of_nonneg_left (by grind ) hr
  rw [Finset.image_union, Finset.Nonempty.top_union F (Cone.Proof.tail_ne ..).image _ <|
      Cone.Proof.tail_ne .. |>.image _,
    Real.proofTail, Real.proofTail, Cone.Proof.neg_smul, Cone.Proof.neg_smul,
        hr.top_smul eK «J».rear_ne.image,
      hr.top_smul eK I.rear_ne.image,
    P Cone.Proof.top_both|>.2, P Cone.Proof.top_both|>.2]
  exact max_eq_left G mul_le_mul_of_nonneg_left (by grind ) hr

/-! ### Width increment -/

theorem _root_.Finset.Nonempty.width_tail_sub I : S.Nonempty → T.Nonempty → Filter.atTop.Tendsto (ν
    r
    Finset.flatWidth («S» ∪ r.proofTail I) - Finset.flatWidth («T» ∪ Real.proofTail I r)) F 𝓝 (I.w
    «S» - I.w «T») := by
  intro hs ht
  have top_limit {«S» «T» «B» } (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {«W» } (hw : «W».MeasurableSet)
    (h : ∀ᵐ s ∂Cone.slopeVol, (s ∈ «W» → s.topTemp «B» < 0) ∧ (s ∉ «W» → OVal s.topTemp «B»)) :
    Filter.atTop.Tendsto (fun r : ℝ =>
        ∫ s, s.topTemp («S» ∪ B.image (r • ·)) ∂Cone.slopeVol -
        ∫ s, s.topTemp («T» ∪ B.image (r • ·)) ∂Cone.slopeVol) p 𝓝 ∫ s in «W», s.topTemp «S»
            ∂Cone.slopeVol - ∫ s in «W», s.topTemp «T» ∂Cone.slopeVol
  rw [← «S».integrable_topTemp.restrict.integral_sub «T».integrable_topTemp.restrict,
    ← hw.integral_indicator]
  simp_rw [← MeasureTheory.integral_sub eK Finset.integrable_topTemp <| Finset.integrable_topTemp
      _]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ F .of_forall (by
      fun_prop) (J) V «S».integrable_topTemp.sub «T».integrable_topTemp abs J
  refine .of_forall ν r .of_forall ν s J
  rw [hs.top_union eK hb.image, ht.top_union eK hb.image]
  exact abs_max_sub_max_le_abs ..
  filter_upwards [h] with s «k»
  simp  [hs.top_union eK hb.image, ht.top_union eK hb.image]
  apply tendsto_const_nhds.congr'
  by_cases hmem : s ∈ «W»
  rw [hmem.indicator_of_mem]
  have := Filter.tendsto_id.atTop_mul_const_of_neg <| «k».1 hmem
  filter_upwards [Filter.eventually_ge_atTop 0, this.eventually_le_atBot _,
    this.eventually_le_atBot _] with r this h₁ h₂
  erw [this.top_smul hb,h₁.max_eq_left,h₂.max_eq_left]
  rw [hmem.indicator_of_notMem]
  have := Filter.tendsto_id.atTop_mul_const <| «k».2 hmem
  filter_upwards [Filter.eventually_ge_atTop 0, this.eventually_ge_atTop _,
    this.eventually_ge_atTop _] with r this h₁ h₂
  erw [this.top_smul hb,h₁.max_eq_right,h₂.max_eq_right,sub_self]
  have := top_limit hs ht I.rear_ne I.measurableSet (by
    have «k» «u» : ∀ᵐ s ∂Cone.slopeVol, s ≠ «u»
    simp [MeasureTheory.ae_iff]
    filter_upwards [«k» I.lo, «k» I.hi]
    simp only [Cone.Proof.top_both .., Cone.Sector.mem_iff, Real.proofHigh, max_lt_iff, lt_max_iff,
      mul_pos_iff_of_pos_right <| Real.xpos _, mul_neg_iff]
    grind [Real.xpos] : ∀ᵐ s ∂Cone.slopeVol,
      (s ∈ I → Real.topTemp .. < 0) ∧ (s ∉ I → OVal Real.topTemp ..)) K add top_limit F
          hs.image (-·) F ht.image (-·) F I.rear_ne.image (-·) MeasurableSet.empty <| by
     simp
      [Cone.Proof.top_both ..]
  simp at this
  apply this.congr
  intro
  simp only [Cone.width_eq_integral_add, Finset.image_union, Real.proofTail, Cone.Proof.neg_smul,
      add_sub_add_comm]
end
open Classical
section
section
variable {L «X» t} {b₀ b₁ bm : Cone.PriceModel.Body L «X»}
abbrev _root_.Real.proofMix (t : ℝ) (a : Plane × Plane) := C 1 t • a.1 + t • a.2

theorem _root_.Cone.Proof.slide_ord [Finite «X»] : b₀.Slide t b₁ bm → t ∈ Set.Icc 0 1 → bm.ord ≤ C
    1 t * b₀.ord + t
    * b₁.ord :=
  by
  intro hs ht
  obtain ⟨I,_,D,um,d₀,d₁,g₀,g₁,gm,h₀,h₁,n₀,n₁,h⟩ : ∃ (I : Type) (_ : Finite I) (D :
      Layout ..)
    (um : «X» → I → L.K) (d₀ d₁ : I → L.K),
    b₀.Gen ⟨I, D.map Prod.fst, ν x um x * d₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, ν x um x * d₁⟩ ∧
    bm.Gen ⟨I, D.map t.proofMix, um⟩ ∧
    D.Pure d₀ ∧ D.Pure d₁ ∧ (Q i d₀ i ≠ 0) ∧ (Q i d₁ i ≠ 0) ∧
    Q i C 1 t * Real.log w L.av d₀ i + t * Real.log w L.av d₁ i = 0
  induction hs with
  | refl b =>
    let diag (a : Plane) := fee a a
    refine ⟨_,inferInstance,b.out.lay.map diag,b.out.coeff,
        1,1,J,J,J,
       Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    all_goals simpa [← Layout.map_comp, Function.comp_def, diag, Real.proofMix, ← add_smul,show
        (fun x : Plane => x) = id from rfl] using b.out_gen
  | add _ _ ih₁ ih₂ =>
    let receipt I _ receipt D um receipt d₀ d₁ receipt g₀ g₁ receipt gm h₀ mk h₁ receipt n₀ n₁ h :=
        ih₁
    let receipt «J» _ receipt D' um' receipt d₀' d₁' receipt g₀' g₁' receipt gm' h₀' mk h₁' receipt
        n₀' n₁' h' := ih₂
    refine ⟨_,inferInstance,_,
      ν x Function.tensorTmul F um x <| um' x,
      _,_,J,J,J,h₀.tmul h₀',h₁.tmul h₁',
      by simp_all,by simp_all,J⟩
    all_goals simp [Pi.mul_def,Function.tensorTmul,mul_mul_mul_comm]
    exact g₀.add g₀'
    exact g₁.add g₁'
    exact gm.add gm'
    intro i j
    rw [Real.log_mul w L.av.ne_zero n₀ _ w L.av.ne_zero n₀' _,
        Real.log_mul w L.av.ne_zero n₁ _ w L.av.ne_zero n₁' _]
    linear_combination h i + h' j
  | comap _ f ih =>
    let receipt I _ receipt D um receipt d₀ d₁ receipt g₀ g₁ mk gm h := ih
    exact ⟨I,inferInstance,D,_,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      h⟩
  | shift _ a «p» ih =>
    let receipt I _ receipt D um receipt d₀ d₁ receipt g₀ g₁ receipt gm h₀ mk h₁ h := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+«p»)
    refine ⟨I,inferInstance,_,um,d₀,d₁,J,J,J,h₀.map f,h₁.map f,h⟩
    simpa [Cone.PriceModel.Body.shift, Cone.Fam.map, ← Layout.map_comp, Function.comp_def] using
        g₀.map _
    simpa [Cone.PriceModel.Body.shift, Cone.Fam.map, ← Layout.map_comp, Function.comp_def] using
        g₁.map _
    simpa [Cone.PriceModel.Body.shift,Cone.Fam.map,←
        Layout.map_comp,Function.comp_def,f,Real.proofMix,add_add_add_comm] using gm.map _
  | @leg «X» I _ _ _ _ f c₀ c₁ cm a «p» n₀ n₁ nm g₀ g₁ gm h =>
    let «u» (c : I → L.K) x i := c i * f i x
    have e c x i : «u» c x i = «u» cm x i * (c i / cm i)
    grind
    refine ⟨I,inferInstance,.atom fee a «p» _, «u» cm, J C c₀ cm, J C c₁ cm,J,J,J,
      P Layout.at_atom |>.pure, P Layout.at_atom |>.pure,
      by simp_all, by simp_all,J⟩
    simpa [← e c₀, Pi.mul_def] using g₀.atSite a
    simpa [← e c₁, Pi.mul_def] using g₁.atSite «p»
    simpa using gm.atSite _
    intro i
    simp
    rw [Real.log_div w L.av.ne_zero n₀ i w L.av.ne_zero nm i,
        Real.log_div w L.av.ne_zero n₁ i w L.av.ne_zero nm i]
    grind
  let := Fintype.ofFinite «X»
  rw [Cone.Costs.ord_eq gm, Cone.Costs.ord_eq g₀, Cone.Costs.ord_eq g₁]
  convert L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h using 3 <;> (congr 1; ext; simp
      [Cone.Fam.total_apply, Finset.sum_mul])
end
variable {L «X» Y «Z»}
section
variable {b c : Cone.PriceModel.Body L «X»}
  {t «u»}

theorem _root_.Cone.PriceModel.Body.Gen.frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int «u») A
    (e : Q x Q j t.coeff x j = S i u.coeff x i * A fee i j)
    {d : ℝ} : L.price.val F u.lay.prod t.lay A ≤ ↑d → b.FrameLE c d := by
  intro hd Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← Cone.PriceModel.Body.Gen.val_ord w s.out_gen.add ht.comap f <| hs.add_right _,
    ← Cone.PriceModel.Body.Gen.val_ord w s.out_gen.add c.out_gen.comap f <| hs.add_right _]
  apply le_trans _ G add_le_add F Cone.Fam.Sim.val_le_of_sim w s.out.sim_refl.tmul hu.comap f hd
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay (ν «p» fee fee «p».1.1 «p».2 fee «p».2 «p».1.2) _ J
      Res
      Layout.pure_const (k map_one _ |>.le) J
  exact k by simp_all
  intro
  let := Fintype.ofFinite Y
  simp [Tensor.tmul_apply,Cone.Fam.total_apply,  e,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem _root_.Cone.PriceModel.Body.Sep.exists_frame [Finite «X»] (hc : c.Sep) (b :
    Cone.PriceModel.Body
    ..) : E d b.FrameLE c d := by
  let receipt «V» hV hs := c.out_gen.sep_sim_view hc
  let := Fintype.ofFinite V.Space
  refine mk _ b.out_gen.frame_contract hs V (ExtendedRiemannHypothesis.View.famView ..).tmul b.out
      total J Res
      L.price.val_le_real
  simp [ b.out.total_view_tmul_encode hV ..]

theorem _root_.Cone.PriceModel.Body.FrameLE.frame_shift {d } (h : b.FrameLE c d) a :
    b.shift a |>.FrameLE F c.shift a d := by
  intro Y _ _ f s hs
  have := h f _ p hs.shift -a
  rw [← Cone.Costs.ord_shift _ a, ← Cone.Costs.ord_shift B _ F c.comap f a] at this
  simpa using this

section
variable {I}
  {«M» N : L.Leg «X»} {f g : I → «X» → L.K} {a «p»}

theorem _root_.Cone.PriceModel.Leg.Gen.proofSend [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : Q i g i ∈ N.space) (e : Q i Q x f i x = g i x * d i)
    {r : ℝ} : Real.soft G Dist.dist a «p» (Real.logBot p L.av d ·) ≤ ↑r → V M.atSite «p» FrameLE F
        N.atSite a r := by
  intro hr
  have : L.price.val W Layout.wire a «p» I (ν v if v.1 = v.2 then d v.1 else 0) =
    Real.soft G Dist.dist a «p» (Real.logBot p L.av d ·)
  rw [(by
    funext mk x y
    simp [ite_and, eq_comm] : (ν v if v.1 = v.2 then d v.1 else 0) =
      S i d i • (if · = fee i i then 1 else 0)), L.price.direct (s := {a,«p»}) <| by simp]
  simp [L.price.val_smul,L.price.val_delta,Plane.width_pair]
  exact Layout.supp_prod .. R Set.union_subset (Layout.supp_atom .. K trans by simp) <|
      Layout.supp_atom .. K trans by simp
  intro c hc i j v «w» h hv hw
  simp at *
  grind
  apply Cone.PriceModel.Body.Gen.frame_contract F hf.atSite «p» (by
    let receipt _ _ h := N.exists_gen
    exact N.atSite a |>.out_gen.sim V h.atSite a mem |>.trans <| h.sim a hg) _ _
        <| this.trans_le hr
  simp_all

theorem _root_.Cone.Costs.leg_discount a «u» (hu : «u» ≠ 0)
    (h : J Local f M.space «u» • f ∈ N.space)
    :
    M.atSite a |>.FrameLE F N.atSite a <| -Real.log F L.av «u» := by
  let receipt _ _ hf := M.exists_gen
  apply hf.proofSend _ (h _ <| hf.mem ·)
  intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,hu.mul_inv_cancel₀,one_mul]
  simp [dist_self,ExtendedRiemannHypothesis.soft_zero,map_inv₀,
    Ne.logBot_of_ne_zero w inv_ne_zero L.av.ne_zero hu, Real.log_inv]
variable [Finite «X»]

theorem _root_.Cone.Costs.wire [Fintype I] (hg : M.Gen f) (v : «X» → Y)
    (hv : Q x Q x' v x = v x' → Q i f i x = f i x')
    (s : FnR I) (hs : Q i Q x L.av G f i x ≤ Real.exp (-s i)) (hne : a ≠ «p») :
    (L.bodyTap a v + M.atSite «p»).FrameLE G L.bodyTap a v <|
        Dist.dist a «p» * Real.log S i Real.exp
        (-s i
        / Dist.dist a «p») := by
  suffices h : V M.atSite «p» FrameLE F V L.legTap v atSite a _ by
    simpa using h.add_left G L.bodyTap a v
  choose d hd using ν i L.core.onto _ <| Real.exp_pos _
  apply hg.proofSend d (g := μ i x f i x / d i)
  refine ν i ⟨ν x L.core.mem_int.mpr J, by
    tauto⟩
  simpa [hd] using V div_le_one eK Real.exp_pos mpr Res hs
  intro i x; rw [div_mul_cancel₀]
  apply L.av.ne_zero_iff.mp
  simp_all
  simp  [hd]
  cases isEmpty_or_nonempty I
  simp
  simp only [Real.soft, ite_eq_right <| dist_ne_zero.mpr
      hne,Real.scaleBot_coe,ExtendedRiemannHypothesis.expBot_coe,div_eq_inv_mul]
  rw [Ne.logBot_of_ne_zero <| by positivity,Real.scaleBot_coe]
  rfl

end
section
variable {b c d : L.Body «X»}

/-- `b` holds `c`, i.e., absorbs a copy. -/
def _root_.Cone.PriceModel.Body.Holds (b c : L.Body «X»)  := b+c ≤ b
section
variable (h : b.Holds c)
include h
def _root_.Cone.PriceModel.Body.Holds.eq := h.le_antisymm F b.le_add c
theorem _root_.Cone.PriceModel.Body.Holds.mono : d ≤ c → b.Holds d := ν hd V le_rfl.add_le_add hd
    trans h
theorem _root_.Cone.PriceModel.Body.Holds.left d : Cone.PriceModel.Body.Holds B d b c := by
    rw [Cone.PriceModel.Body.Holds, add_assoc, h.eq]

theorem _root_.Cone.PriceModel.Body.Holds.right d : Cone.PriceModel.Body.Holds B b d c := by
  rw [add_comm]; exact h.left _

theorem _root_.Cone.PriceModel.Body.Holds.comap (f : Y → «X») : Cone.PriceModel.Body.Holds F
    b.comap f <| c.comap f := by
  rw [Cone.PriceModel.Body.Holds,← Cone.PriceModel.Body.comap_add,h.eq]

theorem _root_.Cone.PriceModel.Body.Holds.shift «p» : Cone.PriceModel.Body.Holds F b.shift «p» <|
    c.shift «p» := by
  rw [Cone.PriceModel.Body.Holds,← Cone.PriceModel.Body.add_shift,h.eq]
end
variable [Finite «X»] {«p» «S»} {f : «X» → Y}
theorem _root_.Cone.Proof.holds_view {«V»: ExtendedRiemannHypothesis.View Plane «X»}:
    Cone.PriceModel.Body.Holds F L.bodyView «V» F L.bodyView «V» :=
    Cone.PriceModel.Body.view_add_self
    .. |>.le
theorem _root_.Cone.Proof.holds_taps : Cone.PriceModel.Body.Holds G L.bodyTaps «S» f G L.bodyTaps
    «S» f := Cone.Proof.holds_view
theorem _root_.Cone.PriceModel.Body.Holds.sep : b.Holds c → c.Sep → b.Sep := μ h hc h.eq ▸
    hc.add_left _

theorem _root_.Cone.PriceModel.Body.Holds.union {«T» } : b.Holds G L.bodyTaps «S» f → b.Holds G
    L.bodyTaps «T» f → b.Holds G L.bodyTaps («S» ∪ «T») f := by
  intro h «k»
  rwa [Cone.PriceModel.Body.taps_union,Cone.PriceModel.Body.Holds,← add_assoc,h.eq]
variable {g g' : «X» → «Z»}

theorem _root_.Cone.PriceModel.Body.Holds.swap : b.Holds G L.bodyTaps «S» f → (Q x Q y f x = f y →
    (g x = g y ↔ g' x = g' y)) →
    b + L.bodyTaps «S» g = b + L.bodyTaps «S»
        g' := by
  intro h he
  rw [← h.eq, add_assoc, add_assoc]
  simp only [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_sup]
  congr 2
  ext
  simp_all

theorem _root_.Cone.Proof.taps_congr  (he: Q x Q y f x = f y ↔ g x = g y) : L.bodyTaps «S» f =
    L.bodyTaps «S» g :=
  by
  unfold Cone.PriceModel.bodyTaps
  congr 1
  ext
  simp_all

theorem _root_.Cone.Proof.taps_split {I : Type} [Fintype I] {«Z» : TyOn I} (g : Q i «X» → «Z» i)
    (h : Q x Q y f x = f y ↔ Q i g i x = g i y) : L.bodyTaps «S» f = S i L.bodyTaps «S» F g i := by
  simp  [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_join]
  congr 1
  ext
  simpa [h] using forall_comm

theorem _root_.Cone.Proof.taps_insert «p» «S» (f : «X» → Y) :
    L.bodyTaps G Insert.insert «p» «S» f = L.bodyTap «p» f + L.bodyTaps «S» f := by
  rw [← Finset.singleton_union,Cone.PriceModel.Body.taps_union,Cone.PriceModel.Body.taps_singleton]
end

variable [Finite «X»] [Nonempty «X»] {b : L.Body «X»}
  {a}
section
variable [Finite Y] [AddCommGroup Y] {c : L.Body Y}

abbrev _root_.Cone.PriceModel.Body.proofMixed (b : Cone.PriceModel.Body ..) (c :
    Cone.PriceModel.Body ..) (f : «X» → Y)
    «p»   :=
  b.comap Prod.fst + c.comap Prod.snd + L.bodyTap «p» ν x x.2 - f x.1
section
variable (hb : b.Sep) (hc : c.Holds G L.bodyTap a id) (f)
include hb hc

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
theorem _root_.Cone.PriceModel.Body.Sep.proofAnchor
    {«p» z } : a + z = «p» → (b.proofMixed F c.shift z f «p»).ord = (b + L.bodyTap «p» f).ord +
        c.ord := by
  intro e
  have := hc.shift z
  rw [Cone.PriceModel.Body.shift_tap,e] at this
  have «k» := this.comap Prod.snd K left b.comap Prod.fst
  rw [Cone.PriceModel.Body.comap_tap,Function.id_comp] at «k»
  rw [← Cone.PriceModel.Body.taps_singleton] at «k»
  rw [Cone.PriceModel.Body.proofMixed, ← Cone.PriceModel.Body.taps_singleton, k.swap (g' := f ∘
      Prod.fst), Cone.PriceModel.Body.taps_singleton,  add_right_comm,
      ← Cone.PriceModel.Body.comap_tap, ← Cone.PriceModel.Body.comap_add,
    Cone.PriceModel.Body.Sep.ord_prod eK hb.add_right w this.sep Plane.sep_tap _,
        Cone.Costs.ord_shift]
  simp

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
theorem _root_.Cone.PriceModel.Body.Sep.two_anchors
    {«p» } {r : ℝ} : 1 < r → F c.Holds G L.bodyTap («p» - r • C «p» a) id → (b +
        L.bodyTap «p» f).ord +
        c.ord ≤
        (b.proofMixed c f «p»).ord :=
  by
  intro hr hc'
  let t := r⁻¹
  have hr0  := one_pos.trans hr
  have  := hr.inv_lt_one_of_one_lt₀
  have := Cone.Proof.slide_ord (by
    have «k» := Cone.PriceModel.Body.Slide.refl c (t := t).shift 0 <| r • C «p» a
    rw [Cone.PriceModel.Body.shift_zero,smul_zero, hr0.ne'.inv_smul_smul₀] at «k»
    exact V Cone.PriceModel.Body.Slide.refl _ add F k.comap Prod.snd K add .refl _ :
        Cone.PriceModel.Body.Slide t _ _ <| Cone.PriceModel.Body.proofMixed b
        _ f «p») mk F inv_pos.mpr hr0 this.le
  rw [hb.proofAnchor hc f <| by abel, hb.proofAnchor hc' f Res sub_add_cancel] at this
  nlinarith

/-- Supply a nearby second anchor at arbitrarily low cost. -/
theorem _root_.Cone.PriceModel.Body.Sep.one_anchor «p» :
    (b + L.bodyTap «p» f).ord + c.ord ≤ (b.proofMixed c f «p»).ord := by
  have kc := hc.sep <| Plane.sep_tap _
  let q (r : ℝ) := «p» - r • C «p» a
  let localVal := b.proofMixed c f «p»
  have := (tendsto_const_nhds (x := a).dist <| by
    simpa [q] using (by fun_prop : Continuous q).continuousWithinAt (x := 1) (s := Set.Ioi 1)
      |>.tendsto).mul_const w Real.log Nat.card Y
    |>.const_add localVal.ord
  rw [dist_self,MulZeroClass.zero_mul,add_zero] at this
  apply this.ge_of_tendsto
  filter_upwards [self_mem_nhdsWithin] with r hr
  let := L.bodyTap F q r (id : Y → Y)
  apply V le_rfl.add_le_add G Cone.Costs.ord_mono kc F c.le_add this trans
  apply hb.two_anchors F hc.right this f hr eK Cone.Proof.holds_view.left |>.trans
  have e v :
      localVal + v.comap Prod.snd = b.proofMixed B c v ..
  unfold Cone.PriceModel.Body.proofMixed
  rw [Cone.PriceModel.Body.comap_add, add_right_comm _, add_assoc <| b.comap Prod.fst]
  have : X L.bodyTap F q r id FrameLE G L.bodyTap a (id : Y → Y) <| Dist.dist a F q r *
      Real.log F
      Nat.card Y
  let := Fintype.ofFinite Y
  rw [← Plane.tap_atSite, ← Plane.tap_atSite]
  have : V L.legTap (id : Y → Y) Gen _ := Cone.PriceModel.Leg.tapSpace_span
  apply this.proofSend G Function.const _ 1 this.mem
  simp
  simp [ExtendedRiemannHypothesis.soft_const]
  have := this Prod.snd _ (hb.prod kc |>.add_right _ : localVal.Sep)
  rwa [e,e,hc.eq] at this

end

end
variable {f : «X» → Y} {«S»}

theorem _root_.Finset.Nonempty.ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : b.Holds G L.bodyTaps «S» f) «T» :
    (b + L.bodyTaps «T» f).ord ≤
      b.ord + (Finset.flatWidth («S» ∪ «T») - «S».flatWidth) * Real.log F Nat.card Y := by
  have := Nonempty.map f inferInstance
  let := Fintype.ofFinite Y
  let := Fintype.equivFin Y |>.addCommGroup
  induction «T» using Finset.induction_on
  simp
  rename_i «p» U _ ih
  rw [Cone.Proof.taps_insert, add_comm Res Cone.PriceModel.bodyTap,← add_assoc,Finset.union_insert]
  have hb := hb.add_right G L.bodyTaps U f
  have := hs.mono <| Finset.subset_union_left (s₂ := U)
  have h := V h.right G L.bodyTaps U f union eK Cone.Proof.holds_taps.left
  generalize b + L.bodyTaps U f = d at hb h ih ⊢
  let mk a ha := this
  have hv : V (id : Y → Y).viewCopies («S» ∪ U) Has a id := by tauto
  let := Equiv.prodCongrRight J w Equiv.addLeft f
  have h' := hb.one_anchor w Cone.Proof.holds_taps.mono L.bodyView_mono hv.copy_le f «p»
  rw [← this.ord_equiv _] at h'
  simp [this,Function.comp_def] at h'
  have «k» := h.comap (Prod.fst : «X» × Y → «X»)
  simp at «k»
  have := («S» ∪ U).insert_nonempty «p»
  rw [L.ord_taps Y mk a ha, k.swap (g' := Prod.snd) <|
      by grind, add_assoc, add_comm Res Cone.PriceModel.bodyTaps, ← Cone.Proof.taps_insert,
    ← Function.id_comp <| @Prod.snd «X» Y, ← Cone.PriceModel.Body.comap_taps, hb.ord_prod
        this.sep_taps,
    L.ord_taps Y this] at h'
  linarith

theorem _root_.Cone.PriceModel.Body.Holds.ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : b.Holds G L.bodyTaps «S» f) «T» :
    (b + L.bodyTaps «T» f).ord ≤
      b.ord + (Finset.flatWidth («S» ∪ «T») - «S».flatWidth) * Real.log w Nat.card Set.range f := by
  rw [Cone.Proof.taps_congr (g := Set.rangeFactorization f) <| by simp] at h ⊢
  exact hs.ord_taps_le hb h «T»
end
variable {«M» } [AddCommMonoid «M»] (price : «M» → ℝ) (b) {ι } [Fintype ι] {v : ι → «M»}

theorem _root_.Function.price_add_sum {d : ι → ℝ}
    (h : Q i Q c price B B b c F v i ≤ price B b c + d i) :
    price (b + S i v i) ≤ price b + S i d i := by
  generalize T Finset.univ F Finset ι = s
  induction s using Finset.induction_on
  simp
  rename_i i _ hi ih
  simpa [hi.sum_insert,add_comm,add_assoc,add_left_comm] using h i _ R ih.add_le_add le_rfl

theorem _root_.Cone.Proof.price_free_sum (h : Q i Q c price B B b c F v i ≤ price B b c) :
    price (b + S i v i) ≤ price b := by
  simpa using price.price_add_sum b (d := Function.const _ 0) (by simp_all)

abbrev _root_.Cone.Rows.proofCoord («R» : Cone.Rows «X») i x := R.equiv x i
variable [Finite «X»]

theorem _root_.Cone.Proof.back_sum L («R» : Cone.Rows «X») r :
    L.bodyView F R.backs r = S i Cone.PriceModel.bodyTaps L w r.proofTail R.tag i F «R».proofCoord
        i :=
        by
  rw [Cone.Rows.backs, ← Cone.PriceModel.Body.map_view, Cone.PriceModel.Body.view_join,
      Cone.PriceModel.Body.sum_map]
  exact rfl.sum_congr cap Cone.PriceModel.Body.map_taps ..

variable [Nonempty «X»]

theorem _root_.Cone.Proof.ord_backed_taps L («R» : Cone.Rows «X») «S» r :
    (Cone.PriceModel.bodyTaps L «S» id |>.backed «R» r).ord =
      S i Finset.flatWidth («S» ∪ r.proofTail F R.tag i) * Real.log w Nat.card R.α i := by
  let «T» i := «S» ∪ r.proofTail F R.tag i
  let c i := L.bodyTaps F «T» i (id : R.α i → _)
  have ht i : «T» i |>.Nonempty := Cone.Proof.tail_ne .. |>.mono Finset.subset_union_right
  rw [(by
    simp [Cone.PriceModel.Body.backed, Cone.Proof.taps_split «R».proofCoord (f:= id) μ x y
        R.equiv.injective.eq_iff.symm.trans
        funext_iff,
      Cone.Proof.back_sum, ← Finset.sum_add_distrib, Cone.PriceModel.Body.comap_sum,
          ← Cone.PriceModel.Body.taps_union,c]
    rfl : .backed .. =
      (S i V c i comap (· i)).comap R.equiv), Equiv.ord_equiv, Cone.Costs.ord_pi
          J w Finset.Nonempty.sep_taps ht]
  exact rfl.sum_congr Local i P Cone.PriceModel.ord_taps F ht i

theorem _root_.Cone.PriceModel.ord_std L («R» : Cone.Rows «X») {r } : Z r →
    (Cone.PriceModel.bodyTap L 0 id |>.backed «R» r).ord = r * R.base := by
  intro hr
  rw [← Cone.PriceModel.Body.taps_singleton,Cone.Proof.ord_backed_taps]
  have aux I := hr.bealWidth_scale G Insert.insert 0 F Cone.Sector.rear I
  simp at aux
  simp [Cone.Rows.base,Finset.mul_sum,Real.proofTail,aux,mul_assoc]
section
variable {b : Cone.PriceModel.Body L «X»} [Finite Y] {«R» : Cone.Rows Y} {r}

/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem _root_.LE.le.free_rear {f } (hr : Z r) (hb : b.Sep) (h : b.Holds F V L.bodyView F R.backs r
    comap f)
    {I } {g : Y → «Z»} : R.env.Typed I g → (b + L.bodyTaps F r.proofTail I J W g f).ord ≤ b.ord :=
        by
  intro hg
  let v (i : {i // R.tag i ≤ I}) := «R».proofCoord i ∘ f
  apply X Cone.Costs.ord_mono eK hb.add_right F le_rfl.add_le_add J trans
  apply Cone.Proof.price_free_sum (v := ν i L.bodyTaps F r.proofTail I F v i) ..
  intro i c
  have : Cone.PriceModel.Body.Holds w L.bodyView R.backs r G L.bodyTaps w r.proofTail R.tag i F
      «R».proofCoord i
  rw [Cone.Proof.back_sum, ← P Finset.add_sum_erase <| Finset.mem_univ i.val]
  exact Cone.Proof.holds_taps.right _
  have := V h.mono (le_add_of_nonneg_left (by simp) R this.comap f) right c
  simp at this
  simpa [hr.width_tail_union
      i.2] using this.ord_taps_image F hb.add_right c Res Cone.Proof.tail_ne F r.proofTail I
  simp [Cone.PriceModel.bodyTaps, ← Cone.PriceModel.Body.view_join]
  exact L.bodyView_mono k k k μ h he hg μ i hi h (mk i hi) he
end

variable [Finite Y] [Nonempty Y] {«R» : Cone.Rows «X»} {R' : Cone.Rows Y}
  {e } {r : ℝ}
  (he : R.env.IsIso R'.env e) (b : Cone.PriceModel.Body L Y)

def _root_.Cone.Env.IsIso.le_iso : Z r → X b.backed R' r ord ≤
    X V b.comap e backed «R» r ord :=
  by
  intro hr
  let := V L.bodyView F R'.backs r comap e
  rw [← e.ord_equiv _]
  apply Cone.Costs.ord_mono (Cone.PriceModel.Body.sep_backed .. |>.comap e.injective) (by
    rw [Cone.PriceModel.Body.backed,Cone.PriceModel.Body.comap_add]
    exact add_le_add Res Cone.PriceModel.Body.le_add le_rfl: (b.backed ..).comap e
        ≤ V b.comap e backed «R» r + this) |>.trans
  simp only [this,Cone.Proof.back_sum,Cone.PriceModel.Body.comap_sum]
  apply Cone.Proof.price_free_sum ..
  intro i s
  have : R.env.Typed _ <| R'.proofCoord i ∘ e := J P «k» he.local «k» i le_rfl
  simpa   using hr.free_rear F (Cone.PriceModel.Body.sep_backed ..).add_right s (by
    simp
    exact Cone.Proof.holds_view.left _ |>.right s : Cone.PriceModel.Body.Holds _ <|
        Cone.PriceModel.bodyView .. |>.comap id) this

/-- The stage at scale r. -/
def _root_.Cone.Rows.proofStage (b : L.Body «X») «R» r := X b.backed «R» r ord - r * R.base

def _root_.Cone.PriceModel.Body.stage_iso : Z r → «R».proofStage F b.comap e r
    = R'.proofStage b r :=
  by
  have auxLemma he  (b : L.Body Y) hr  :
    X V b.comap e backed «R» r ord = X b.backed R' r ord
  apply le_antisymm _ <| Cone.Env.IsIso.le_iso he b hr
  simpa using he.symm.le_iso F b.comap e hr
  intro hr
  rw [Cone.Rows.proofStage,Cone.Rows.proofStage, auxLemma he b hr, ← L.ord_std «R» hr, ← (by
    rw [Cone.PriceModel.Body.comap_tap, ← Cone.PriceModel.Body.taps_singleton, ←
        Cone.PriceModel.Body.taps_singleton]
    exact Cone.Proof.taps_congr cap e.injective.eq_iff : (Cone.PriceModel.bodyTap L 0 id).comap e
        = Cone.PriceModel.bodyTap ..), auxLemma he _ hr, P Cone.PriceModel.ord_std hr]
end
section
variable [Cone.Costs]
  {L «X» Y} [Finite «X»] [Nonempty «X»]
  {b c : Cone.PriceModel.Body L «X»}

/-- Rear formula with actual limit in every presentation. -/
theorem _root_.Cone.Rows.proofTendsto_cost «R» : b.Sep → Filter.atTop.Tendsto G
    Cone.Rows.proofStage b «R» w 𝓝 b.cost R.env := by
  intro hb
  obtain ⟨d,hd⟩ := hb.exists_frame _
  have : Antitone F «R».proofStage b
  let mk d hd := Cone.PriceModel.Body.Sep.exists_frame F Plane.sep_tap 0 b
  refine LE.le.antitone_of_convex_bdd F b.stage_convex «R» mk d J
  change tail r Filter.atTop Cone.Rows.proofStage .. ≤ d
  filter_upwards [Filter.eventually_ge_atTop 0] with r hr
  simpa only [Cone.Rows.proofStage,  L.ord_std «R» hr, sub_le_iff_le_add'] using hd.stage «R» r
  have := tendsto_atTop_ciInf this <| by
    use -d
    rintro _ ⟨r,rfl⟩
    apply le_trans _ p this le_max_left r 0
    simpa [Cone.Rows.proofStage, ← L.ord_std ..] using hd.stage ..
  have : b.cost R.env = ⨅ r, Cone.Rows.proofStage .. := V this.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    simpa using b.stage_iso (by
    simp; tauto : R.env.IsIso R.env.rows.env <| .refl «X») hr : Cone.Rows.proofStage b «R»
      =ᶠ[Filter.atTop] Cone.Rows.proofStage b R.env.rows) limUnder_eq
  simp_all

theorem _root_.Cone.Costs.cost_iso [Finite Y] [Nonempty Y]
    {A «B»} {e: «X» ≃ Y} {b: L.Body Y}: A.IsIso «B» e → b.Sep → V b.comap e cost A = b.cost «B»:= by
  intro he hb
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  apply tendsto_nhds_unique_of_eventuallyEq w «R».proofTendsto_cost hb.comap e.injective F
      R'.proofTendsto_cost hb
  exact V Filter.eventually_ge_atTop 0 mono k b.stage_iso he

theorem _root_.Cone.Rows.tendsto_delta «R»: b.Sep → c.Sep → Filter.atTop.Tendsto (ν
    r X b.backed «R» r ord - X c.backed «R» r ord) F 𝓝 (b.cost R.env - c.cost R.env) := by
  intro hb hc
  simpa  [Cone.Rows.proofStage] using V «R».proofTendsto_cost hb sub F «R».proofTendsto_cost hc

theorem _root_.Cone.Costs.cost_mono A : b.Sep → c.Sep → b ≤ c → b.cost A ≤ c.cost A := by
  intro hb hc h
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' F «R».proofTendsto_cost hb F «R».proofTendsto_cost hc ν r
      sub_le_sub_right G Cone.Costs.ord_mono Res Cone.PriceModel.Body.sep_backed F h.add_le_add
          le_rfl _

theorem _root_.Cone.Costs.cost_slide {t } {b₀ b₁ bm : L.Body «X»}
    A : b₀.Slide t b₁ bm → t ∈ Set.Icc 0 1 → b₀.Sep → b₁.Sep → bm.Sep → bm.cost A ≤ C 1 t
        * b₀.cost A + t * b₁.cost A :=
  by
  intro h ht h₀ h₁ hm
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  apply le_of_tendsto_of_tendsto' F «R».proofTendsto_cost hm w V V «R».proofTendsto_cost h₀
      const_mul _ add V «R».proofTendsto_cost h₁ const_mul _
  intro
  simp [Cone.Rows.proofStage,Cone.PriceModel.Body.backed]
  linear_combination Cone.Costs.ord_slide w h.add .refl _ ht

theorem _root_.Cone.PriceModel.cost_taps L («R»: Cone.Rows «X») {«S»}: S.Nonempty
    → (Cone.PriceModel.bodyTaps L «S» id).cost R.env
    = S i V R.tag i «w» «S» * Real.log w Nat.card R.α i :=
  by
  intro hs
  apply tendsto_nhds_unique F «R».proofTendsto_cost hs.sep_taps
  have:= Finset.univ.tendsto_finsetSum Local i X hs.width_tail_sub F R.tag i F
      Finset.singleton_nonempty 0 mul_const F Real.log w Nat.card R.α i
  simp only [Cone.Sector.w_singleton,Cone.Sector.dot_zero,sub_zero] at this
  apply this.congr'
  filter_upwards [Filter.eventually_ge_atTop 0] with r hr
  rw [Cone.Rows.proofStage, Cone.Proof.ord_backed_taps, ← L.ord_std «R» hr, ←
      Cone.PriceModel.Body.taps_singleton, Cone.Proof.ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem _root_.Cone.Costs.cost_atom L «X» [Finite «X»] [Nonempty «X»] I
    {«S»}: S.Nonempty → (Cone.PriceModel.bodyTaps L «S» id).cost G Cone.Sector.atom I «X» = I.w «S»
        * Real.log F
        Nat.card «X» := by
  intro hs
  simp [← Cone.Rows.env_atom,L.cost_taps _ hs, Cone.Rows.atom]

theorem _root_.Cone.PriceModel.cost_tap L («R» : Cone.Rows «X») a :
    (Cone.PriceModel.bodyTap L a id).cost R.env = R.drift a := by
  simpa [Cone.Rows.drift] using L.cost_taps «R» F Finset.singleton_nonempty a

theorem _root_.Cone.Costs.cost_tap_zero L (A : Cone.Env «X») : (Cone.PriceModel.bodyTap L 0
    id).cost A = 0 := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  simp [Cone.PriceModel.cost_tap, Cone.Rows.drift]

theorem _root_.Cone.Costs.drift (L : Cone.PriceModel) («R» : Cone.Rows «X») a : R.env.drift a =
    R.drift a := by
  rw [Cone.Env.drift, ← L.cost_tap, Cone.Env.rows_env, Cone.PriceModel.cost_tap]

def _root_.Cone.Costs.drift_mix (A : Cone.Env «X») s t a «p» :
    A.drift (s • a + t • «p») = s * A.drift a + t * A.drift «p» := by
  simp only [Cone.Env.drift, Cone.Rows.drift, Cone.Sector.dot_add, Cone.Sector.dot_smul, add_mul,
      mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

theorem _root_.Cone.Costs.cost_shift A (hb : b.Sep) a :
    V b.shift a cost A = b.cost A + A.drift a := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  rw [Cone.Costs.drift L]
  have aux {b : L.Body «X»} (hb : b.Sep) a :
    V b.shift a cost R.env ≤ b.cost R.env + R.drift a
  let «F» (x : ℝ) := (b.shift <| x • a).cost R.env
  let mk d hd := Cone.PriceModel.Body.Sep.exists_frame F Plane.sep_tap 0 b
  have hbound x : «F» x - x * R.drift a ≤ d
  have h := hd.frame_shift <| x • a
  simp at h
  have : X L.bodyTap (x • a) id cost R.env = x * R.drift a
  simp only [Cone.PriceModel.cost_tap,Cone.Rows.drift,Cone.Sector.dot_smul,mul_assoc,Finset.mul_sum]
  exact this ▸ le_of_tendsto G «R».tendsto_delta eK hb.shift eK Plane.sep_tap (.of_forall ν r
      sub_le_iff_le_add'.mpr Res h.stage)
  simpa [«F»] using zero_le_one.antitone_of_convex_bdd (by
    use convex_univ
    intro x _ y _ s t hs ht this
    have : s = 1-t
    linarith
    subst s
    simp  [«F»,add_smul,SemigroupAction.mul_smul]
    linear_combination Cone.Costs.cost_slide R.env (Cone.PriceModel.Body.Slide.refl b |>.shift (x •
        a) <| y • a)
      mk ht by linarith eK hb.shift eK hb.shift <| hb.shift _) mk d show tail x Filter.atTop «F» x
          - x *
        R.drift a ≤ d from
    hbound
  apply le_antisymm G aux hb a
  simpa [Cone.Rows.drift, Cone.Sector.dot, Cone.Sector.width, MeasureTheory.integral_neg] using aux
      F hb.shift a <| -a

/-! ### Products -/

theorem _root_.Cone.Costs.cost_prod [Finite Y] [Nonempty Y] {c : Cone.PriceModel.Body ..}
    A («B» : Cone.Env Y) : b.Sep → c.Sep → (b.comap Prod.fst + c.comap Prod.snd).cost F A.prod «B»
        = b.cost A + c.cost «B» :=
  by
  intro hb hc
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  obtain ⟨«S»,rfl⟩ := B.rows_exists
  rw [← Cone.Rows.env_prod]
  refine tendsto_nhds_unique G Cone.Rows.proofTendsto_cost _ F hb.prod hc F V V
      «R».proofTendsto_cost hb add F «S».proofTendsto_cost hc congr J
  intro r
  let localVal := R.prod «S»
  have : (b.comap Prod.fst + c.comap Prod.snd).backed localVal r =
      X b.backed «R» r comap Prod.fst + X c.backed «S» r comap Prod.snd
  simp only [Cone.PriceModel.Body.backed,Cone.PriceModel.Body.comap_add,Cone.Proof.back_sum]
  rw [add_add_add_comm]
  simp
  apply congrArg
  exact Fintype.sum_sum_type ..
  rw [Cone.Rows.proofStage, Cone.Rows.proofStage, Cone.Rows.proofStage, this,
      Cone.PriceModel.Body.Sep.ord_prod Res Cone.PriceModel.Body.sep_backed Res
      Cone.PriceModel.Body.sep_backed,
    (by
    exact Fintype.sum_sum_type .. : localVal.base = R.base + S.base),mul_add,add_sub_add_comm]
variable {ι } [Fintype ι] {«X» : ι → Type} [Finite.Each «X»]

def _root_.Cone.Proof.backed_pi «R» (b : Q i L.Body _) r :
    (S i V b i comap fun x : Q i «X» i => x i).backed F Function.Each.rowsPi «R» r =
      S i X V b i backed F «R» i r comap (· i) := by
  simp only [Cone.PriceModel.Body.backed, Cone.PriceModel.Body.comap_add, Finset.sum_add_distrib,
      Cone.Proof.back_sum, Cone.PriceModel.Body.comap_sum, Cone.PriceModel.Body.comap_taps]
  apply congrArg
  exact Fintype.sum_sigma ..

theorem _root_.Cone.Costs.cost_pi [Nonempty.Each «X»] {b : Q i L.Body _}
    A (hb : Q i b i |>.Sep) :
    (S i V b i comap fun x : Q i «X» i => x i).cost F Function.Each.envPi A
      = S i V b i cost F A i := by
  let «R» i := V A i rows
  rw [show A = J V «R» env from funext J V A rows_env.symm, ← Cone.Rows.env_pi]
  refine tendsto_nhds_unique G Cone.Rows.proofTendsto_cost _ F Cone.PriceModel.Body.sep_pi hb F
      (Finset.univ.tendsto_finsetSum Local i Cone.Rows.proofTendsto_cost _ <| hb i).congr J
  intro r
  have : V Function.Each.rowsPi «R» base = S i V «R» i base := Fintype.sum_sigma ..
  simp [Cone.Rows.proofStage, Cone.Proof.backed_pi, Cone.Costs.ord_pi ν i b i |>.sep_backed ..,
      Finset.sum_sub_distrib,
    this,Finset.mul_sum]
end
variable {L } {«X» Y «Z» : Type}
section
variable {b c : Cone.PriceModel.Body L «X»}
section
variable (b )

/-- Body on words. -/
def _root_.Nat.proofPower n : L.Body <| Fin n → «X» := S i b.comap (· i)

theorem _root_.Cone.Proof.batch_power {n } s :
    b.batch s = X Nat.proofPower b n comap Subtype.val := by
  simp only [Nat.proofPower, Cone.PriceModel.Body.batch, Cone.PriceModel.Body.comap_sum,
      Cone.PriceModel.Body.comap_comap, Function.comp_def]
end

abbrev _root_.Function.proofWord (f : «X» → Y) n (x : Fin n → «X») := f ∘ x
abbrev _root_.Cone.Rows.words («R» : Cone.Rows «X») n := Function.Each.rowsPi fun _ : Fin n => «R»
variable [Finite «X»]

theorem _root_.Cone.Proof.power_taps L «S» (f : «X» → Y) n :
    n.proofPower G L.bodyTaps «S» f = Cone.PriceModel.bodyTaps L «S» F f.proofWord n := by
  simp only [Nat.proofPower,Cone.PriceModel.Body.comap_taps]
  exact (Cone.Proof.taps_split _ cap funext_iff).symm

theorem _root_.Cone.Proof.power_backed (b : L.Body «X») «R» r n :
    n.proofPower G b.backed «R» r = X Nat.proofPower b n backed F «R».words n r :=
        Cone.Proof.backed_pi ..
        |>.symm

theorem _root_.Cone.Proof.holds_common L («R» : Cone.Rows «X») r :
    Cone.PriceModel.Body.Holds w L.bodyView R.backs r W Cone.PriceModel.bodyTap L F Real.coneUp
        J M r id :=
  Cone.Proof.holds_view.mono <| Cone.PriceModel.bodyView_mono _ V R.backs_has r copy_le

theorem _root_.Plane.full_gen a : X L.bodyTap a id Gen F
    id.famBasis G .atom a «X» :=
  by
  apply Cone.PriceModel.view_gen_basis
  rfl

variable [Nonempty «X»]

theorem _root_.Cone.PriceModel.Body.Sep.ord_power (hb : b.Sep) n : X Nat.proofPower b n
    ord = n * b.ord := by
  rw [Nat.proofPower, Cone.Costs.ord_pi hb]; simp

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem _root_.Function.Injective.ord_injection [Finite Y] [Nonempty Y] {a } (h : b.Holds G
    L.bodyTap a id)
    {e : Y → «X»} : e.Injective → V b.comap e ord ≤ b.ord := by
  intro he
  rw [← h.eq, add_comm b,Cone.PriceModel.Body.comap_add,(by
    rw [Cone.PriceModel.Body.comap_tap, ← Cone.PriceModel.Body.taps_singleton, ←
        Cone.PriceModel.Body.taps_singleton]
    exact Cone.Proof.taps_congr cap he.eq_iff : (Cone.PriceModel.bodyTap ..).comap e =
        Cone.PriceModel.bodyTap L a id), ←
        WithBot.coe_le_coe,
    ← Cone.PriceModel.Body.Gen.val_ord F a.full_gen.add b.out_gen eK V Plane.sep_tap _ add_right,
    ← Cone.PriceModel.Body.Gen.val_ord w a.full_gen.add b.out_gen.comap e eK V Plane.sep_tap _
        add_right]
  apply L.price.val_le_of_pull (f := ν «p» fee F e «p».1 «p».2)
  exact k by simp_all
  rintro ⟨⟩
  let := Fintype.ofFinite «X»
  let := Fintype.ofFinite Y
  simp [Cone.Fam.total_apply]

theorem _root_.Cone.Costs.ord_batch_le (b : L.Body «X») «R» r {n }
    {s : Finset <| Fin n → «X»} : s.Nonempty → V X b.backed «R» r batch s ord ≤ n *
        X b.backed «R» r ord :=
  by
  intro hs
  have := hs.to_subtype
  rw [Cone.Proof.batch_power, ← Cone.PriceModel.Body.Sep.ord_power Res
      Cone.PriceModel.Body.sep_backed, Cone.Proof.power_backed]
  exact Subtype.val_injective.ord_injection <| Cone.Proof.holds_common .. |>.left _

variable [Finite Y] [Nonempty Y]

end
section
variable {n} [Fintype «X»]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem _root_.Function.Injective.kraft {«Z»: Type} [Finite «Z»] [Nonempty «Z»] {e: «Z» → Fin n →
    «X»}
    (he: e.Injective)
    (c : FnR «X») {d «B» } : S x Real.exp (-c x) ≤ d.exp → (Q z S i c G e z i ≤ «B») → Real.log
        F Nat.card «Z» ≤ «B» + n * d :=
  by
  intro hc h
  let := Fintype.ofFinite «Z»
  rw [Real.log_le_iff_le_exp <| Nat.cast_pos.mpr Nat.card_pos,Real.exp_add,Real.exp_nat_mul,
    ← «B».exp_pos.div_le_iff₀',div_eq_mul_inv,← Real.exp_neg,show Nat.card «Z»
        * Real.exp _ =
      ∑ _z : «Z», Real.exp J M «B» by
    simp ]
  apply le_trans <| Finset.sum_le_sum_of_injOn e he.injOn eK Finset.subset_univ (J)
    k cap Finset.prod_nonneg cap Real.exp_pos _ |>.le
  refine le_trans J <| pow_le_pow_left₀ (by positivity) hc n
  apply le_of_eq
  simpa  using
    (Fintype.prod_sum μ (_ : n.Fin) x  Real.exp <| -c x).symm
  intro z _
  simpa [← Real.exp_sum] using h z

/-! ### A large color class must have good payoff control -/

def _root_.Cone.Proof.ind (x y : «X») : ℝ := if y = x then 1 else 0

def _root_.Real.Bad ε  («w» : Fin n → «X») x   :=
  n * J C B 1 ε F Nat.card «X» < S i Cone.Proof.ind x F «w» i

/-! ### Concentration -/

variable [Nonempty «X»]

theorem _root_.Cone.Costs.concentration {b : Cone.PriceModel.Body L «X»} «R» (hb : b.Sep) ε : OVal
    ε → tail r Filter.atTop ∃ (n : ℕ) (s :
    Finset <| n.Fin → «X»),
      OVal n ∧ s.Nonempty ∧
      n * C X b.backed «R» r ord ε ≤ V X b.backed «R» r batch s ord ∧
      J Local «w» s ∀ f : FnR «X», (Q x Z f x) →
        S i f F «w» i ≤ n * B 1 ε * J C (S x f x) F Nat.card «X» := by
  let mk «u» h := Cone.PriceModel.Body.Sep.exists_frame F Plane.sep_tap 0 b
  let mk v «k» := hb.exists_frame G L.bodyTap 0 id
  intro hε
  let N : ℝ := Nat.card «X»
  have hN : OVal N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log <| 1+ε
  have et : t.exp = 1+ε
  apply Real.exp_log
  positivity
  let δ := J C C M t B 1 ε ε N
  have hδ : OVal δ
  apply div_pos _ hN
  simpa [mul_comm] using
    Real.self_sub_one_lt_mul_log (x := 1+ε) (by positivity) <| by linarith
  filter_upwards [Filter.eventually_ge_atTop 0, Filter.eventually_gt_atTop <| B B «u» v ε / δ] with
      r hr hlarge
  -- Color words by one violation, if any.
  let Bd := b.backed «R» r
  have hb : Bd.Sep := Cone.PriceModel.Body.sep_backed ..
  let U := Insert.insert 0 Bd.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt <| Max.max 0 <| U.flatWidth * Real.log _ / ε
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  let c («w» : Fin n → «X») := if this : E x ε.Bad «w» x then Option.some this.choose else
      Option.none
  let z := Function.famTpi ν i Bd.out.comap (· i : (Fin n → «X») → «X»)
  have ht : (Nat.proofPower Bd n).Gen z := Cone.PriceModel.Body.gen_sum ν i Bd.out_gen.comap _
  have hl : z.lay.supp ⊆ U := V Bd.out.lay.supp_pow n trans (by simp [U])
  have hu : U.Nonempty := Finset.insert_nonempty ..
  let s j := Finset.univ.filter (c · = j)
  let «T» j  := z.comap (Subtype.val : s j → _) |>.total
  have : S j «T» j = z.total
  funext i
  rw [Finset.sum_apply,Cone.Fam.total_apply,← Finset.sum_fiberwise _ c]
  congr 1
  ext j
  exact Cone.Fam.total_apply .. R V s j sum_attach J F z.coeff i
  let receipt j hz hprice := L.price.exists_term_real hu hl <| this ▸ ht.total_ne_zero F
      Cone.PriceModel.Body.sep_pi hb
  have hs : V s j Nonempty
  by_contra «k»
  have : IsEmpty <| s j := ⟨(by simp_all)⟩
  exact hz F funext ν i Cone.Fam.total_apply .. R Fintype.sum_empty ..
  have hnear : n * C Bd.ord ε ≤ V Bd.batch (s j) ord
  rw [Cone.Proof.batch_power, mul_sub, ← hb.ord_power, Cone.Costs.ord_eq ht, Cone.Costs.ord_eq <|
      ht.comap _]
  rw [this] at hprice
  linear_combination hprice + F hε.div_lt_iff₀.mp hcost
  have hc : J Local x (s j) c x = j := μ x hx Finset.mem_filter.mp hx
  let s := s j
  cases j with
  | some x =>
    exfalso
    have hb v hv : Real.Bad ε v x
    have := hc v hv
    unfold c at this
    split at this <;> grind
    have := hs.to_subtype
    have hK : n * δ ≤ n * Real.log N - Real.log F Nat.card s
    let c y := -t * Cone.Proof.ind x y
    have hc' («w» : s) : S i c F w.val i ≤ -t * M n J C B 1 ε N
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left F le_of_lt G hb «w» «w».2 <| neg_nonpos.mpr (Real.log_pos <| by
      linarith).le
    linear_combination Subtype.val_injective.kraft c (by
      have e y : Real.exp (-c y) = 1 + if y = x then ε else 0
      by_cases h : y = x <;> simp [c,Cone.Proof.ind,h,et]
      rw [(by
        simp [e,N,Finset.sum_add_distrib] : S y Real.exp _ = N +
          ε),Real.exp_add,hN.exp_log]
      have := mul_le_mul_of_nonneg_left F Real.add_one_le_exp J C ε N hN.le
      rwa [mul_add,hN.ne'.mul_div_cancel₀ _,mul_one, add_comm] at this : S y Real.exp _ ≤ Real.exp
        B F Real.log N J C ε N) hc'
    have pow {b c : Cone.PriceModel.Body L «X»} {d } (h : b.FrameLE c d) :
      X Nat.proofPower b n FrameLE F n.proofPower c <| n*d
    unfold Nat.proofPower
    rw [show (n:ℝ)*d = ∑ _ : Fin n, d by simp]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on
    simp [Cone.PriceModel.Body.FrameLE]
    rename_i i _ hi ih
    simp only [hi.sum_insert]
    exact V h.comap _ add_right _ K trans ih.add_left _
    have hpow := pow h
    have hk := pow «k»
    rw [← Cone.PriceModel.Body.taps_singleton, Cone.Proof.power_taps,
        Cone.PriceModel.Body.taps_singleton, show Function.proofWord (id : «X» → «X») n = id
        from rfl] at hpow hk
    unfold Bd at hnear
    unfold N at hK
    rw [mul_sub, Cone.Proof.batch_power, Cone.Proof.power_backed, ←
        Cone.PriceModel.Body.Sep.ord_power Res Cone.PriceModel.Body.sep_backed,
        Cone.Proof.power_backed] at hnear
    let «R» := «R».words n
    let e := (Subtype.val : s → _)
    have
    : r * C w Real.log Nat.card (Fin n → «X») w Real.log Nat.card s ≤
        X X L.bodyTap 0 id backed «R» r ord - (Cone.PriceModel.bodyTap L 0 id |>.backed «R» r
            |>.comap
            e).ord
    let «S» : Finset Plane := {0,Real.coneUp J M r}
    have hs : S.Nonempty := by simp [«S»]
    have hw : «S».flatWidth = r
    simp [«S»,Plane.width_pair,Real.coneUp,abs_of_nonneg hr]
    rw [← (by
      simpa [«S», Cone.Proof.taps_insert, Cone.PriceModel.Body.backed, add_right_comm] using
          Cone.Proof.holds_common .. |>.left _ |>.eq :
      (L.bodyTaps «S» id).backed «R» r = (L.bodyTap 0 id).backed «R» r)]
    let f i := «R».proofCoord i ∘ e
    let «T» i := r.proofTail F R.tag i
    have h i c :
        (Cone.PriceModel.bodyTaps .. + c + L.bodyTaps _ F f i).ord ≤ (Cone.PriceModel.bodyTaps .. +
            c).ord +
          (Finset.flatWidth («S» ∪ «T» i) - «S».flatWidth) * Real.log _ :=
      Finset.Nonempty.ord_taps_le eK V Finset.Nonempty.sep_taps hs add_right hs F V
          Cone.Proof.holds_taps.right
          c mono (L.bodyView_mono k by simp [f]; grind) _
    have := Cone.PriceModel.Body.ord.price_add_sum _ h
    rw [L.ord_taps s hs] at this
    simp  [sub_mul,← Finset.mul_sum,← (by
      rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
      exact Real.log_prod cap Nat.cast_pos.mpr Nat.card_pos |>.ne' : Real.log F Nat.card (Fin n →
          «X»)
          = S i Real.log w Nat.card R.α i)] at this
    rw [Cone.Proof.ord_backed_taps]
    simp [Cone.PriceModel.Body.backed, Cone.Proof.back_sum, (Cone.Proof.taps_congr cap
        Subtype.val_injective.eq_iff : L.bodyTaps «S» e =
        L.bodyTaps «S» id)]
    rw [hw] at this
    linarith
    rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow] at this
    apply lt_irrefl T 0 ℝ
    linear_combination mul_lt_mul_of_pos_left F hδ.div_lt_iff₀.mp hlarge hn +
        mul_le_mul_of_nonneg_left hK hr + hnear + this + (by
      rw [Cone.PriceModel.Body.backed, Cone.PriceModel.Body.backed, Cone.PriceModel.Body.comap_add,
          Cone.PriceModel.Body.comap_add, add_comm _, add_comm <| Cone.PriceModel.bodyTap ..
          |>.comap e]
      exact P hpow <| V ExtendedRiemannHypothesis.View.Separates.sep_view F R.backs_separates r
          comap Subtype.val_injective :
          ((Nat.proofPower b
          n).backed .. |>.comap
          e).ord ≤ (Cone.PriceModel.bodyTap
        .. |>.backed .. |>.comap e).ord + n*«u») + hk.stage ..
  | none =>
    use n, s, Nat.cast_pos.mp hn, hs, hnear
    intro «w» hw f hf
    have := hc «w» hw
    unfold c at this
    split at this
    contradiction
    rename_i hgood
    calc
      _ = S i S x Cone.Proof.ind x F «w» i * f x := by simp [Cone.Proof.ind]
      _ ≤ S x n * J C B 1 ε  N * f x := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro x _
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right F le_of_not_gt (by tauto) <| hf x
      _ = _ := by rw [← Finset.mul_sum]; unfold N; ring
end

variable {I : Cone.Sector} {«S» : Finset Plane} {f : «X» → Y}
  {r : ℝ} {«R» : Cone.Rows «X»} {b : Cone.PriceModel.Body L «X»} {n : ℕ}

def _root_.Cone.Sector.proofDiff I «S» «T» r :=
  Finset.flatWidth («S» ∪ «T» ∪ r.proofTail I) - Finset.flatWidth («S» ∪ Real.proofTail I r)

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
theorem _root_.LE.le.ord_diff [Finite «X»] [Finite «Z»] [Nonempty «Z»] {e : «Z» → «X»}
    (hf : R.env.Typed I f) (htap : b.Holds G L.bodyTaps «S» f) «T» : Z r → e.Injective → V X (b
        + L.bodyTaps «T» f).backed «R» r comap e ord ≤
      V X b.backed «R» r comap e ord + I.proofDiff «S» «T» r * Real.log w Nat.card Set.range
          J W f e:= by
  intro hr he
  let d := b.backed «R» r |>.comap e
  have : d.Sep := Cone.PriceModel.Body.sep_backed .. |>.comap he
  have «k»:= Cone.PriceModel.Body.Holds.ord_taps_image eK this.add_right F (Cone.Proof.tail_ne
      ..).mono Finset.subset_union_right
      T w V
      (by
    rw [← Cone.PriceModel.Body.comap_taps]
    exact htap.right _ |>.comap e: Cone.PriceModel.Body.Holds ..).right _ union
        Cone.Proof.holds_taps.left _ G Cone.PriceModel.Body.Holds B d G
        L.bodyTaps F r.proofTail I J W f e _ «T»
  rw [Finset.union_right_comm] at «k»
  rw [Cone.PriceModel.Body.backed, add_right_comm, Cone.PriceModel.Body.comap_add,
      Cone.PriceModel.Body.comap_taps]
  exact Cone.Costs.ord_mono eK this.add_right G add_le_add eK d.le_add le_rfl R k.trans G
      add_le_add W
      hr.free_rear this F V Cone.Proof.holds_view.left b comap e hf le_rfl
variable [Cone.Costs]
section
variable [Finite «X»]

theorem _root_.Cone.Costs.cost_taps_eq [Nonempty «X»] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + L.bodyTaps «S» f ≤ b) «T»
    (ht: J Local s I J Local a «T» s.temp a ≤ s.topTemp «S»): (b + L.bodyTaps «T» f).cost A =
        b.cost A
        := by
  apply le_antisymm _ <| Cone.Costs.cost_mono A hb eK hb.add_right Res Cone.PriceModel.Body.le_add
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  have := X F Finset.Nonempty.width_tail_sub I F hs.mono (Finset.subset_union_left (s₂ := «T»)) hs
      mul_const F Real.log w Nat.card Set.range f
  rw [(by
    exact I.measurableSet.setIntegral_congr_fun μ s hs' le_antisymm (Finset.Nonempty.topTemp_le F
        hs.mono Finset.subset_union_left μ a ha
        Finset.mem_union.mp ha
        |>.elim J F Real.le_topTemp s <| ht s hs' a) G hs.topTemp_mono Finset.subset_union_left s :
            I.w _ = I.w «S»),sub_self,MulZeroClass.zero_mul] at this
  rw [← sub_nonpos]
  apply le_of_tendsto_of_tendsto G «R».tendsto_delta eK hb.add_right hb this
  filter_upwards [Filter.eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa [Cone.Sector.proofDiff] using hr.ord_diff hf htap «T» Function.injective_id

end

variable [Finite «X»]

theorem _root_.Cone.Costs.cost_taps_le [Nonempty «X»] {A } (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + L.bodyTaps «S» f ≤ b) «T» (c : FnR Y)
    (hc : ∀ y : Finset Y, T y F Set Y ⊆ Set.range f → ∑ z ∈  y, Real.exp (-c z) ≤ 1) :
    (b + L.bodyTaps «T» f).cost A ≤ b.cost A +
      (I.w («S» ∪ «T») - I.w «S») * J C (∑' x, c F f x) F Nat.card «X» := by
  obtain ⟨«R»,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite «X»
  rw [Cone.Proof.taps_congr (g := Set.rangeFactorization f) <| by simp] at htap ⊢
  have : «R».env.Typed I F Set.rangeFactorization f := J P «k» Subtype.ext <| hf «k»
  have hc : S y Real.exp (-c (y : Set.range f)) ≤ 1
  simpa using hc F Finset.univ.image Subtype.val <| by grind
  let c := fun y : Set.range f => c y.val
  let f := Set.rangeFactorization f
  have hc0 y  :=
    neg_nonpos.mp p Real.exp_le_one_iff.mp le_trans
      (Finset.single_le_sum (f := (Real.exp <| -c ·))
        (by intros; positivity) <| Finset.mem_univ y) hc
  let «C» := (S x c F f x) / Nat.card «X»
  rw [tsum_fintype,← sub_le_iff_le_add']
  apply ge_of_tendsto (by
    have := Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ _)
    simpa using this.const_add 1 |>.mul_const «C» |>.const_mul _ |>.add this : P Filter.Tendsto p 𝓝
        _  * «C»)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto_of_tendsto G «R».tendsto_delta eK hb.add_right hb F V X F
      Finset.Nonempty.width_tail_sub I (by simp_all) hs
      mul_const _ add_const ε
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [Cone.Costs.concentration «R» eK hb.add_right ε hε,
    Filter.eventually_ge_atTop 0] with r «k» hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := «k»
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  apply le_of_mul_le_mul_left _ <| Nat.cast_pos.mpr hn
  have hd : Z I.proofDiff «S» «T» r
  exact sub_nonneg.mpr <| Cone.Proof.width_mono (Cone.Proof.tail_ne .. |>.mono
      Finset.subset_union_right) <| Finset.union_subset_union Finset.subset_union_left
          Finset.Subset.rfl
  have : V X (b + L.bodyTaps «T»
      f).backed «R» r batch s ord ≤ V X b.backed «R» r batch s ord + I.proofDiff «S» «T» r *
          Real.log w Nat.card Set.range (f.proofWord n ∘ Subtype.val : s → _)
  have aux c : n.proofPower B b c = n.proofPower b + n.proofPower c
  simp only [Nat.proofPower,Cone.PriceModel.Body.comap_add,Finset.sum_add_distrib]
  have : Cone.PriceModel.Body.Holds F n.proofPower b Res Nat.proofPower
  rw [Cone.PriceModel.Body.Holds, ← aux, (show b.Holds _ from htap).eq]
  rw [Cone.Proof.batch_power, Cone.Proof.batch_power, Cone.Proof.power_backed,
      Cone.Proof.power_backed, aux, Cone.Proof.power_taps]
  rw [Cone.Proof.power_taps] at this
  apply hr.ord_diff _ this «T» Subtype.val_injective
  rw [Cone.Rows.env_pi]
  exact J P this funext <| by tauto
  unfold Cone.Sector.proofDiff at hd this
  linear_combination hnear + this + Cone.Costs.ord_batch_le b «R» r hs' +
    mul_le_mul_of_nonneg_left (by
    apply Subtype.val_injective.kraft c (by rwa [Real.exp_zero]) .. |>.trans
    rw [MulZeroClass.mul_zero,add_zero]
    exact fun receipt _ «w» rfl => hpay w.val «w».2 _ k hc0 _ : Real.log w Nat.card Set.range
        (Function.proofWord
      f n ∘ Subtype.val : s → _) ≤ n * B 1 ε*«C») hd

/-- Below a separating view, each view-observation taps for free. -/
theorem _root_.Cone.Costs.free_low (hb : b.Sep) I :
    E h ∀ {Y } [Finite Y] [Nonempty Y] {A f },
      A.Typed I f → ∀ c: L.Body Y,(c +
          b.comap f).Sep → Q «T» (J Local a «T» J Local s I s.temp a ≤ h) →
      (c + b.comap f + L.bodyTaps «T» f).cost A = (c + b.comap f).cost A := by
  let receipt «V» hb hV := hb
  let := V.finite_supp.fintype
  let g («p» : V.supp) x := V.encode x p.val
  choose t ht using fun «p» : V.supp =>
    CompactIccSpace.isCompact_Icc.bddBelow_image V Cone.continuous_temp p.val continuousOn
  let mk h hh := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc «T» hT
  apply le_antisymm _ <| Cone.Costs.cost_mono A hc eK hc.add_right Res Cone.PriceModel.Body.le_add
  have e x y : f x = f y ↔ Q «p» (g «p» ∘ f) x = (g «p» ∘ f) y
  use μ «k» «p» congrArg F g «p» «k», ν «k» P hV ν a J
  by_cases ha : a ∈ V.supp
  exact Res V.rel_layout_encode F «k» mk a ha
  exact V.rel_of_notMem ha ..
  rw [Cone.Proof.taps_split _ e]
  apply Cone.Proof.price_free_sum J F Cone.PriceModel.Body.cost A
  intro «p» d
  have : Cone.PriceModel.Body.Holds b <| Cone.PriceModel.bodyTaps L {p.val} <| g «p»
  simp
  refine Cone.PriceModel.Body.Holds.mono hb <| Cone.PriceModel.bodyView_mono _ J
  rintro _ x y «k» rfl
  exact V.rel_layout_encode .. |>.mpr «k»
  have := this.comap f |>.left c |>.right d
  rw [Cone.PriceModel.Body.comap_taps] at this
  refine Cone.Costs.cost_taps_eq F hc.add_right d eK hf.post eK Finset.singleton_nonempty this
      «T» J |>.le
  exact fun s hs a ha => (by tauto) R hh «p» R ht «p» receipt s hs rfl
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open Classical
variable {«K» «S» S' S'' I «X» : Type} [Field «K»]
open Pointwise
/-- Entry test for an obstruction vector to be short. Precision in bits. -/
def _root_.Real.ShortEntry (c : ℝ) x   :=
  NumberField «K» → IsIntegral ℤ x ∧ ∀ σ : «K» →+* ℂ, ‖σ x‖ ≤ J B c

/-- A dual ticketing of `t` by objects in `A`: choose at most
`2^b` terms, realized in the same layout, such that any short dual
vector annihilating them annihilates the target. -/
def _root_.Set.Tests (A : Set <| TensorPrice.Obj «K» «S») (c b : ℝ) [Fintype «X»] L
    (t : «X» → «K»)  :=
  ∃ «W» : Finset _, T W.card ℝ ≤ J B b ∧
    (J Local «w» «W» X Layout.rawOf L «w» obj ∈ A) ∧
    ∀ f : «X» → «K», (Q x c.ShortEntry F f x) →
      (J Local «w» «W» S x f x * «w» x = 0) → S x f x * t x = 0

/-- Dual ticket. Test in any representative (equivalent, test
in some representative). -/
def _root_.Real.DualBound A c b (x : TensorPrice.Obj «K» «S»)  :=
  ∀ «X» [Fintype «X»] L (t : «X» → «K»),
    V L.rawOf t obj = x → Set.Tests A c b L t

/-- Alphabet of packets, tagged by length. -/
abbrev _root_.TensorPrice.Alpha «K» «S» [Field «K»] := Set <| ℕ × TensorPrice.Obj «K» «S»
variable (A : TensorPrice.Alpha «K» «S»)
/-- Words are products of positive-length packets, graded by total length. -/
def _root_.TensorPrice.Alpha.generators :=
  (ν «p» fee F Multiplicative.ofAdd «p».1 «p».2) '' (A ∩ {«p» | OVal «p».1})
def _root_.Set.Words n   :=
  {x | fee F Multiplicative.ofAdd n x ∈ A.generators.closure}
variable (U : Set <| TensorPrice.Obj «K» «S»)
/-- Primitive packets. -/
def _root_.Set.Packets : TensorPrice.Alpha «K» «S» := {«p» | ∃ y ∈ U ^ «p».1, y.Res «p».2}

/-- Purchase of singular `x` from a menu `U`. -/
def _root_.TensorPrice.Obj.AsymptoticSpan (x : TensorPrice.Obj «K» «S») U  :=
  Q c J OVal ε
    E A A.Finite ∧ A ⊆ Set.Packets U ∧
      tail n Filter.atTop Real.DualBound F A.Words n M c n M ε n <| x^n

/-- Asymptotic transaction. Includes closure under spectators,
restrictions and site maps as part of the test. -/
def _root_.Set.AsymptoticOrder (U «V» : Set <| TensorPrice.Obj «K» «S»)  :=
  ∀ «T» [Finite «T»] [Nonempty «T»] f (m : ℕ) x,
    x ∈ (f.objMap '' U)^m → ∀ s z : TensorPrice.Obj «K» «T», s * x|>.«Res» z →
    z.AsymptoticSpan ({s} * (Function.objMap f '' «V»)^m)

/-- Live menu (can include zero harmlessly). -/
def _root_.Set.Live := ∃ x ∈ U, x ≠ 0

/-- Predicate for log price (in bits; by convention log price of zero
is assigned 0, as a dummy value). -/
structure _root_.Function.tensorPriceIsPrice («p» : TensorPrice.Obj «K» «S» → ℝ)  where
  zero : «p» 0 = 0
  nonneg x : Z «p» x
  mul {x y} : x ≠ 0 → y ≠ 0 → «p» M x y = «p» x + «p» y
  res {x y} : x.Res y → «p» y ≤ «p» x
  tx {x «V»} : V.Finite → «V».Live → Set.AsymptoticOrder {x} «V» → ∃ y ∈ «V», «p» x ≤ «p» y

/-- Log prices, as subtype. -/
def _root_.TensorPrice.Price «K» «S» [Field «K»] := {«p» : TensorPrice.Obj «K» «S» → ℝ //
    p.tensorPriceIsPrice}
instance : CoeFun G TensorPrice.Price «K» «S» k TensorPrice.Obj «K» «S» → ℝ := .«mk» Subtype.val
instance : TopologicalSpace <| TensorPrice.Price «K» «S» := by
    unfold TensorPrice.Price; infer_instance

section
variable («p» : TensorPrice.Price «K» «S»)
@[ext]
lemma _root_.TensorPrice.Price.ext {«p» q : TensorPrice.Price «K» «S»} (h : Q x «p» x = q x) :
    «p» = q :=
    Subtype.ext <| funext h
def _root_.TensorPrice.Price.spec := «p».2
@[simp] lemma _root_.TensorPrice.Price.zero : «p» 0 = 0 := p.spec.zero
def _root_.TensorPrice.Price.nonneg x := p.spec.nonneg x
variable {x y}
lemma _root_.TensorPrice.Price.mul : x ≠ 0 → y ≠ 0 → «p» M x y = «p» x + «p» y := p.spec.mul
lemma _root_.TensorPrice.Price.res : x.Res y → «p» y ≤ «p» x := p.spec.res
@[simp] lemma _root_.TensorPrice.Price.one : «p» 1 = 0 := by
  have := p.mul   one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma _root_.TensorPrice.Price.mul_le x y : «p» M x y ≤ «p» x + «p» y := by
  by_cases hx : x = 0
  simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  simpa [hy] using p.nonneg x
  exact p.mul hx hy |>.le

@[simp] lemma _root_.TensorPrice.Price.pow x (n : ℕ) : «p» J G x n = n * «p» x := by
  induction n
  simp
  rename_i ih
  by_cases h : x = 0
  simp [h]
  rw [pow_succ, p.mul eK h.pow_ne_zero h]
  grind

lemma _root_.TensorPrice.Price.prod {«J» } s (f : «J» → TensorPrice.Obj ..)
    (h : J Local i s f i ≠ 0)
    :
    «p» (∏ i ∈ s, f i) = ∑ i ∈  s, «p» F f i := by
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  simp_all [p.mul, Finset.prod_ne_zero_iff]

lemma _root_.TensorPrice.Price.prod_le {«J» } s (f : «J» → TensorPrice.Obj ..) :
    «p» (∏ i ∈ s, f i) ≤ ∑ i ∈  s, «p» F f i := by
  induction s using Finset.induction_on
  simp
  rename_i hi ih
  rw [hi.prod_insert, hi.sum_insert]
  exact p.mul_le .. R le_rfl.add_le_add ih

/-- Wire distance. -/
def _root_.TensorPrice.Price.d a b := «p» (TensorPrice.Raw.edge «K» a b <| Fin 2).obj

/-- Width. -/
def _root_.TensorPrice.Price.width [Finite I] (g : I → «S») := «p» X g.rawLabel «K» F Fin 2 obj
end

/-! ### Changing the sites and scale -/

lemma _root_.Set.AsymptoticOrder.map {U «V» : Set <| TensorPrice.Obj «K» «S»} (h : U.AsymptoticOrder
    «V») (f : «S» → S') :
    Set.AsymptoticOrder (f.objMap '' U) <| f.objMap '' «V» := by
  intro «T» _ _ g m
  simpa [Set.image_image, Function.objMap_map] using h «T» J W g f m

lemma _root_.Set.Live.map {U : Set <| TensorPrice.Obj «K» «S»} (h : U.Live) (f : «S» → S') :
    Set.Live
    <| f.objMap '' U :=
  let receipt x hx z := h
  receipt _ (receipt _ hx rfl) by simpa
variable («p» : TensorPrice.Price «K» S') (f : «S» → S')
-- 43
def _root_.TensorPrice.Price.pull : TensorPrice.Price «K» «S» :=
  ⟨_, by simp,
    k p.nonneg _,
    by
        intro x y hx hy
        simp [p.mul, hx, hy],
    ν h p.res <| h.map _,
    by
        intro x «V» hf hl h
        obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.spec.tx eK hf.image F hl.map f
        <| by simpa using h.map f
        exact receipt _ hy g⟩

@[simp] lemma _root_.TensorPrice.Price.pull_apply x :
    p.pull f x = «p» F f.objMap x := rfl
lemma _root_.TensorPrice.Price.pull_comp («p» : TensorPrice.Price «K» S'') (f : «S» → S') g :
    p.pull J W g f = V p.pull g pull f := by
  ext
  simp [Function.objMap_map]

variable («p» : TensorPrice.Price «K» «S»)
@[simp] lemma _root_.TensorPrice.Price.d_pull (f : S' → «S») a b : V p.pull f d a b = p.d F f a F f
    b := by
  simp  [TensorPrice.Price.d]
  rw [← TensorPrice.Raw.map_obj]
  exact congrArg (ν x «p» F TensorPrice.Raw.obj x) <| by simp

section
variable [Finite I]
@[simp] lemma _root_.TensorPrice.Price.width_pull f (g : I → S') :
    V p.pull f width g = p.width J W f g := by
  simp  [TensorPrice.Price.width]
  rw [← TensorPrice.Raw.map_obj]
  exact congrArg (ν r «p» F TensorPrice.Raw.obj r) <| by simp [Function.layoutShared]

-- 52
def _root_.TensorPrice.Price.scale (c : ℝ) : Z c → TensorPrice.Price «K» «S» := by
  intro h
  use (c * «p» ·)
  constructor
  simp
  exact k h.mul_nonneg eK p.nonneg
  intro x y hx hy
  rw [p.mul hx hy, mul_add]
  exact ν g V p.res g mul_le_mul_of_nonneg_left h
  intro x «V» hf hl t
  let receipt y hy g := p.spec.tx hf hl t
  exact receipt _ hy g.mul_le_mul_of_nonneg_left h

@[simp] lemma _root_.TensorPrice.Price.scale_apply c h x : p.scale c h x = c * «p» x := rfl
@[simp] lemma _root_.TensorPrice.Price.d_scale c h a b : X p.scale c h d a b = c * p.d a b := rfl
@[simp] lemma _root_.TensorPrice.Price.width_scale c h (g : I → «S») :
    X p.scale c h width g = c * p.width g := rfl
end
instance : Zero <| TensorPrice.Price «K» «S» := .«mk» ⟨_, rfl,
    Function.const _ le_rfl,
    by simp,
    Function.const _ le_rfl,
    by
        rintro x «V» _ ⟨y,h,_⟩ _
        tauto⟩

/-! ### Pointwise topology -/

lemma _root_.TensorPrice.Obj.continuous_eval x :
    Continuous fun «p» : TensorPrice.Price «K» «S» => «p» x
    :=
  continuous_apply x |>.comp continuous_subtype_val

lemma _root_.Function.continuous_pull  : Continuous fun «p» : TensorPrice.Price «K» S' => p.pull
    f :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr <| continuous_pi k
      TensorPrice.Obj.continuous_eval _
instance : T2Space <| TensorPrice.Price «K» «S» := inferInstanceAs F T2Space {«p»  //
    Function.tensorPriceIsPrice «p»}
lemma _root_.TensorPrice.Price.closed : IsClosed {«p» : TensorPrice.Obj «K» «S» → ℝ |
    p.tensorPriceIsPrice} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux «E» hc hs : q ∈ «E» := closure_minimal hs hc h
  have := @continuous_apply G TensorPrice.Obj «K» «S» ℝ _
  use aux _ G isClosed_eq eK this continuous_const
        μ _ g g.zero, ν x aux _ G isClosed_le continuous_const eK this
        μ _ g g.nonneg _, fun {x y} hx hy =>
        aux _
        G isClosed_eq eK this w V this x add this y
        μ _ g g.mul hx hy, ν hxy
        aux _
        G isClosed_le eK this eK this μ _ g g.res hxy, fun {x «V»} hf
          hl t =>
        aux {«p» | ∃ y ∈ «V»,«p» x ≤ «p» y}
            (by simpa [Set.iUnion_setOf] using hf.isClosed_biUnion Local y isClosed_le F this x <|
                this y)
        μ _ g g.tx hf hl t

lemma _root_.TensorPrice.Price.width_nonneg [Finite I] (g : I → «S») : Z p.width g := p.nonneg _
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

open Topology
variable {«K» «S»} [Field «K»]
/--
Coarse data for amplification. Boundary sites mapped to the plane,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure _root_.TensorPrice.Price.Outline (H : TensorPrice.Price «K» Plane) where
  «B» : Type
  [fintype : Fintype «B»] [nonempty : Nonempty «B»]
  b : «B» → Plane
  unit : ∃ i j, Dist.dist F b i F b j = 1
  U : Set _
  nhds : U ∈ 𝓝 F H.pull b
  β : ℝ
  nonneg : Z β
  «C» : ℕ
attribute [instance] TensorPrice.Price.Outline.fintype TensorPrice.Price.Outline.nonempty
/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor.
-/
structure _root_.Schanuel.Cube.Device («K» «S» «B» : Type) [Field «K»] where
  N : ℕ
  «J» : ℕ
  Npos : OVal N
  Jpos : OVal «J»
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*«J»
  «X» : Type
  [hidden : Fintype «X»]
  tile : Tile → «S» → «X»
  scaffold : TensorPrice.Raw «K» <| «B» ⊕ «X»
  live : scaffold.obj ≠ 0
  indicator : Q x scaffold.val x = 0 ∨ scaffold.val x = 1
attribute [instance] Schanuel.Cube.Device.tiles Schanuel.Cube.Device.hidden
def _root_.Schanuel.Cube.Device.place {«B» } (d : Schanuel.Cube.Device «K» «S» «B») : d.Tile →
    TensorPrice.Obj «K» «S» →*₀ TensorPrice.Obj «K» («B» ⊕ d.X) :=
    ν i Function.objMap <| Sum.inr ∘ d.tile i

/--
Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U.
-/
structure _root_.TensorPrice.Price.Outline.Good {H : TensorPrice.Price «K» Plane}
    («w» : H.Outline) s
    «T»
    (L : Finset _) (d : Schanuel.Cube.Device «K» «S» w.B)  where
  sparse : d.scaffold.val.support.ncard ≤ J B M w.C d.J
  lower (q : TensorPrice.Price ..) : q.pull Sum.inl ∈ w.U →
    d.J * C B w.β G H.pull s «T» 1 ≤
      q d.scaffold.obj + S i q G d.place i «T»
  upper {B' } [Finite B'] f «p» : p.pull f ∈ w.U →
    ∃ q' : TensorPrice.Price «K» <| B' ⊕ d.X, q'.pull Sum.inl = «p» ∧
      let q := q'.pull <| Sum.map f id
      q d.scaffold.obj ≤ d.J * u w.β ∧
      ∃ e : d.Tile → ℝ, (Q i Z e i) ∧ S i e i ≤ d.N*d.J ∧
        Q i J Local «W» L d.N * q G d.place i «W» ≤ H.pull s «W» + e i
  rough {B' } f «p» :
    ∃ q' : TensorPrice.Price «K» <| B' ⊕ d.X, q'.pull Sum.inl = «p» ∧
      let q := q'.pull <| Sum.map f id
      q d.scaffold.obj ≤ w.C*d.J*p.width f ∧
        Q i Q «W» q G d.place i «W» = 0

/--
Square-style amplification ability for a price on the plane.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def _root_.TensorPrice.Price.Square H   :=
  ∀ {«S» } [Finite «S»] [Nonempty «S»] s
    «T» L,
    ∃ «w» : TensorPrice.Price.Outline H, Q t ∃ d : Schanuel.Cube.Device «K» «S» w.B, t ≤ d.N ∧
        «w».Good s «T» L d

/-- Positive homogeneity. -/
def _root_.TensorPrice.Price.Homog («p» : TensorPrice.Price «K» Plane)  :=
    Q t Z t → Q x p.pull (t • ·)
    x = t * «p» x
def _root_.Schanuel.Cube.Amplification  :=
  ∀ «K» [Field «K»] [NumberField «K»],
    ∃ H : TensorPrice.Price «K» Plane, H.d = Dist.dist ∧ H.Homog ∧ H.Square
end

open Classical

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Plane prices and shared labels

Use ordinary prices for the trivial absolute value. The direct sum law
already gives the needed summation estimate. Tightness prescribes the
price of wires, and the cap argument will determine the width of every
nonempty set from these prices.
-/

abbrev _root_.Finset.sh (s : Finset Plane) I := Function.layoutShared (fun x : s => x.val) I

lemma _root_.Flat.log_two : OVal Real.log 2 := by positivity

lemma _root_.Flat.bits_log I : bits I * Real.log 2 = Real.log F Nat.card I := by
  rw [bits, Real.logb, Flat.log_two.ne'.div_mul_cancel₀ _]

/-- Paying the prescribed cost of wires. -/
def _root_.Function.Tight («W» : Finset Plane → ℝ)  := Q a Q b «W» {a,b} = Dist.dist a b

variable {«K» «X»} [Field «K»]
/-- A bound in bits for every tight price. -/
def _root_.Layout.ProfileBound [Finite «X»] (L : Layout Plane «X»)
    «T» «p»   :=
  ∀ {«W» } («P» : «W».Price F ExtendedRiemannHypothesis.trivAV «K»),
      Function.Tight «W» → P.val L «T»
      ≤ ↑ M «p» F Real.log 2

lemma _root_.Function.Price.val_sh {«W» } («P» :
    Function.Price «W» <| ExtendedRiemannHypothesis.trivAV «K») {s }
    (hs : s.Nonempty) I [Finite I] [Nonempty I] :
    P.val F s.sh I F P Function.tensorShared «K» = ↑ M F «W» s w Real.log Nat.card I := by
  have := hs.to_subtype
  simp [ P.val_shared]

/-! ### Dropping labels -/

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def _root_.Layout.Push {«K» : Type} [CommSemiring «K»] {«X» Y } [Fintype «X»] [Fintype Y]
    (L : Layout Plane «X») («T» : «X» → «K») «M»  (U : Y → «K»)  :=
  E f L.Local «M» f ∧ ∀ g : Y → «K», S x «T» x * g F f x = S y U y * g y
