import OAI.M234
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Grouping words and restricting to nonnegative weights
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/UniformBounds.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Uniform bounds for powers of a family of tensors
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Plane.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# From obstructions on finite sets of sites to the planar height bound
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Comparison.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Amplification.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Finite generation and grouping words into blocks
-/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Multiplicative
section
variable {«M» : Type*} [CommMonoid «M»]

/-- Nonnegative-weight lines of a finitely generated inventory. -/
def cut («w» : «M» →* Multiplicative ℤ) («P» : Submonoid «M») : Submonoid «M» where
  carrier := {x ∈ «P» | Z toAdd F «w» x}
  one_mem' := mk P.one_mem by simp
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, «k»⟩
    use P.mul_mem hx hy
    simp; exact add_nonneg h «k»

/-- Gordan's lemma, here with a single inequality. -/
theorem fg_cut «w» {«P» : Submonoid «M»} : P.FG → X cut «w» «P» FG := by
  rintro ⟨s, rfl⟩
  -- Use multiplicity vectors on s plus a slot for leftover weight.
  let «G» := Multiplicative <| Option s → ℕ
  have : WellQuasiOrderedLE «G» := inferInstanceAs p WellQuasiOrderedLE Option s → ℕ
  let eval : «G» →* «M» :=
    { toFun := (∏ a : s, a ^ toAdd · F some a)
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl k k pow_add .. }
  let : «G» →* Multiplicative ℤ :=
    { toFun := (ofAdd <| toAdd · none)
      map_one' := rfl
      map_mul' := μ x y congrArg ofAdd <| Int.natCast_add .. }
  suffices cut «w» F Submonoid.closure s =
      Submonoid.map eval (w.comp eval |>.eqLocusM this) by
    simpa  [this] using Submonoid.fg_eqLocusM .. |>.map _
  ext x
  constructor
  rintro ⟨hx, hw⟩
  obtain ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
  let v : «G» := ofAdd ν i i.elim a (n ·)
  have : eval v = x := s.prod_attach _ |>.trans hn
  refine receipt v J this
  change «w» _ = ofAdd T a ℤ
  rw [this, ← ha]
  rfl
  rintro ⟨v, hv, rfl⟩
  use Submonoid.prod_mem _ μ a _ pow_mem F Submonoid.subset_closure a.property _
  exact hv ▸ Int.natCast_nonneg _
variable {A}

/-- A scheme for extending evidence from letters to words, with two
parameters: available tokens (of type A), and a bit overhead.
The same tokens may be reused; the bit overhead adds. -/
structure Batch («P» : «M» → Set A → ℝ → Prop)  where
  mono {x s t b c} : «P» x s b → s ⊆ t → b ≤ c → «P» x t c
  one : «P» 1 ∅ 0
  mul {s x y b c} : «P» x s b → «P» y s c → «P» M x y s B b c
namespace Batch
variable {«P» : «M» → Set A → ℝ → Prop} (h : Batch «P»)
include h

theorem pow {x s b} (hx : «P» x s b) (n : ℕ) : «P» (x ^ n) s <| n*b := by
  induction n with
  | zero => simpa  using h.mono h.one F Set.empty_subset s le_rfl
  | succ n ih => simpa  [pow_succ, add_mul] using h.mul ih hx

theorem allpowers {x s b d } : «P» x s b → OVal d → «P» (x^d) s 0 → E c Q n «P» (x^n) s c := by
  intro hx hd hfree
  use d * max 0 b
  intro n
  rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  apply h.mono G h.mul G h.pow hx _ G h.pow hfree _ Set.Subset.rfl
  simp
  exact mul_le_mul_of_nonneg F Nat.cast_le.mpr X Nat.mod_lt n hd le
    Res le_max_right F Nat.cast_nonneg _ <| le_max_left ..

/-- A uniform bound on all powers of each generator gives a single
finite stock and a single overhead for every word. -/
theorem uniformly {U } : U.Finite → (Local x U ∃ (s : Set A) (_ : s.Finite) (b : ℝ), Q n «P»
    (x^n) s b) → ∃ (s : Set A) (_ : s.Finite) (b : ℝ), Local x F Submonoid.closure U «P» x s b :=
  by
  intro hf g
  classical
  rw [← hf.coe_toFinset] at g ⊢
  generalize hf.toFinset = U at *
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submonoid.closure_empty]
    use ∅, Set.finite_empty, 0
    rintro _ rfl
    exact h.one
  | insert x s hx ih =>
    obtain ⟨«u», hu, b, «p»⟩ := g x <| Finset.mem_insert_self ..
    obtain ⟨v, hv, c, q⟩ := ih μ y hy g y <| Finset.mem_insert_of_mem hy
    use «u» ∪ v, hu.union hv, b+c
    intro a ha
    obtain ⟨n, _, rfl⟩ := Submonoid.mem_closure_finset.mp ha
    rw [Finset.prod_insert hx]
    exact h.mul W h.mono F «p» _ Set.subset_union_left le_rfl
      <| h.mono (q _ <| Submonoid.prod_mem _ μ y hy pow_mem F Submonoid.subset_closure hy _)
          Set.subset_union_right le_rfl
end Batch
end
open Tensor TensorPrice Filter
section
abbrev GradedTensor «K» «S» [Field «K»] := (Multiplicative ℕ × Obj «K» «S») × Multiplicative ℤ
variable {«K» «S»} [Field «K»] {I}
abbrev issue : ℕ → Obj «K» «S» → ℤ → GradedTensor «K» «S» := names n x j ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def WeightedPrices.bank («P»: WeightedPrices «K» «S» I) (b: I → ℝ): Submonoid
    <| GradedTensor «K» «S» where
  carrier := {t | P.within (toAdd t.1.1 * b ·) t.1.2 F toAdd t.2 ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨ν i J, k rfl⟩
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, «k»⟩ ⟨h, hx⟩ ⟨g, hy⟩
    constructor
    intro i
    simp
    linarith  [h i, g i, P.price i |>.mul_le x y]
    simp_all

/-- Payouts from an inventory, at a given length. -/
def issues: F Submonoid G GradedTensor «K» «S» → ℕ → WeightTest «K» «S»:=
    fun «M» n x j => issue n x j ∈
  «M»
variable [NumberField «K»] [Places «K»]
variable («P» : WeightedPrices «K» «S» I) (b )
def reserve (s : Set <| GradedTensor «K» «S»)  := Submonoid.closure <| s ∩ P.bank b

def Cashable a δ 
    (t : Multiplicative ℕ × Obj «K» «S») s c  :=
  let := toAdd t.1
  HasSpanBound t.2 B M this a B M this δ  c B M this δ  c <| issues W reserve «P» b s this

lemma batch  b a δ :
    Batch <| Cashable «P» b a δ where
  mono h hs le := by
    apply P h.mono names _ _ hx Submonoid.closure_mono G Set.inter_subset_inter_left _ hs hx
    gcongr
    gcongr
  one := by
    simp  [Cashable]
    exact HasSpanBound.one <| Submonoid.one_mem _
  mul hx hy := by
    simp  [Cashable, add_mul]
    rw [add_add_add_comm <| _*δ, add_add_add_comm _]
    exact hx.mul hy k k k k μ hr hs k Submonoid.mul_mem _ hr hs
variable {«P» : WeightedPrices «K» «S» I} {b : I → ℝ} {a δ}

lemma cash {n : ℕ} {x } {e c } : OVal n → HasSpanBound x B M n a e e (P.within
    (n * b ·)) → e ≤ n*δ + c → E s s.Finite ∧ Cashable «P» b a δ (ofAdd n, x) s c :=
  by
  intro hn h le
  have key : ∀ᶠ s : Finset G GradedTensor «K» «S» in atTop,
      HasSpanBound x B M n a e e G issues W reserve «P» b s n := by
    refine h.finite_mono fun y j _ hy => J
    filter_upwards [eventually_finset_mem_atTop <| issue ..] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, (hn.ne' · |>.elim)⟩
  obtain ⟨s, hs⟩ := key.exists
  exact receipt s s.finite_toSet hs.mono G add_le_add_right le _ le k k id

variable [Finite «S»] {A : Alpha ..} (hf : A.Finite) (hb : R n x (n,x) ∈ A → PowerBound «P» x
    M n a ν i n * b i)
include hf hb

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock (hd : OVal δ) :
    E «M» M.FG ∧ «M» ≤ P.bank b ∧
      E c Q n Local x G Words A n HasSpanBound x B M n a B M n δ  c B M n δ  c <| issues «M» n := by
  refine (ν H J) <| batch «P» b a δ |>.uniformly
    (hf.inter_of_left _ |>.image _ : A.generators.Finite) J
  obtain ⟨s, fs, c, g⟩ := H
  refine ⟨reserve .., J,
    Submonoid.closure_le.mpr Set.inter_subset_right,
    c, μ n x g _⟩
  use V fs.inter_of_left F P.bank b toFinset
  simp; rfl
  rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
  change OVal n at hn
  obtain ⟨⟨c, h⟩, m, hm, g⟩ := hb n x hx |>.liquid (by positivity : OVal n*δ)
  obtain ⟨s, fs, t⟩ := cash   hn h p le_add_of_nonneg_left by positivity
  simp  [← mul_assoc _, ← Nat.cast_mul] at g
  obtain ⟨«u», fu, «k»⟩ := cash (δ:=δ)  G Nat.mul_pos hm hn g
    <| by rw [Nat.cast_mul, add_zero]; exact le_of_eq <| by ring
  have «B» := batch «P» b a δ
  refine receipt _ F fs.union fu B.allpowers W B.mono t Set.subset_union_left le_rfl hm J
  exact B.mono «k» Set.subset_union_right le_rfl

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem (r : Raw ..) {c ε } : OVal c → OVal ε → a + ε/2 + c + 2 * bits r.X ≤ 0 → ∃ «B» :
        Alpha .., B.Finite ∧
      (R n x (n,x) ∈ «B» → Q i P.price i x ≤ n * b i) ∧
      tail n atTop DualBound G Words A n M c n M cap ε 2  n (r.obj ^ n) →
        DualBound G Words «B» n M c n M ε n (r.obj ^ n) := by
  intro hc he room
  have : OVal ε/8
  positivity
  obtain ⟨«M», fg, ok, d, stock⟩ := stock hf hb this
  obtain ⟨«B», fb, cheap, bank⟩ : ∃ «B» : Alpha .., B.Finite ∧
    (R n x (n,x) ∈ «B» → Q i P.price i x ≤ n * b i) ∧
    ∀ n x j, issues «M» n x j → Z j → x ∈ Words «B» n
  let : GradedTensor «K» «S» →* _ := MonoidHom.snd ..
  obtain ⟨s, hs⟩ := fg_cut this fg
  let «B»  := (ν t (toAdd t.1.1, t.1.2)) '' T s F Set G GradedTensor «K» «S»
  have good t ht : t ∈ P.bank b ∧ Z toAdd t.2
  have : t ∈ cut ..
  exact hs ▸ Submonoid.subset_closure ht
  use ok this.1, this.2
  use «B», s.finite_toSet.image _
  constructor
  rintro n x ⟨t, ht, e⟩ i
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨this, _⟩, pos⟩ := good t ht
  exact le_trans (le_add_of_nonneg_right <| mul_nonneg F P.nonneg _ <| by exact_mod_cast pos) <|
      this i
  have all t (ht : t ∈ cut this «M») : t.1.2 ∈ Words «B» F toAdd t.1.1
  rw [← hs] at ht
  induction ht using Submonoid.closure_induction with
  | mem t ht =>
    rcases Nat.eq_zero_or_pos _ with hz | hp
    rw [(good t ht).1.2 hz, hz]; exact word_one
    exact word_single ⟨t, ht, rfl⟩ hp
  | one => exact word_one
  | mul _ _ _ _ this «k» => exact word_mul this «k»
  exact fun n x j this hj => all _ mk this hj
  use «B», fb, cheap
  have large x : ∀ᶠ n : ℕ in atTop, x < n*cap ε 8 :=
    tendsto_natCast_atTop_atTop.atTop_mul_const this K eventually eventually_gt_atTop _
  filter_upwards [large <| -d, large <| d + bits F LocalIndex «K»] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  apply P t _ rfl |>.trans
  intro this hw
  refine (stock n _ hw _ this rfl |>.exit (by linarith  )
    G mul_nonneg hc.le F Nat.cast_nonneg n J
    names y j hy k bank n y j hy).mono
    Set.Subset.rfl le_rfl J
  rw [bits_fun, Nat.card_fin]
  linarith  [mul_nonpos_of_nonneg_of_nonpos F Nat.cast_nonneg n room,
     bits_nonneg <| LocalIndex «K»]
  linarith  [ bits_nonneg <| LocalIndex «K»]
end
section
variable {«K» «S» «T»} [Field «K»] [NumberField «K»] [Places «K»] {I}
open Pointwise

/-- Bonds uniformly across a menu. -/
def UniformBound («P» : WeightedPrices «K» «S» I) (U : Set <| Obj «K» «S») a b   :=
  Local x U PowerBound «P» x a b
namespace UniformBound
variable {«P» : WeightedPrices «K» «S» I} {U «V» a a'} {b b' : I → ℝ}

lemma singleton {x } : PowerBound «P» x a b → UniformBound «P» {x} a b := by
  rintro _ _ rfl
  assumption
section
variable (h : UniformBound «P» U a b)
include h

lemma mono (ha : a ≤ a') (hb : Q i b i ≤ b' i) :
    UniformBound «P» U a' b' := μ _ hx h _ hx |>.mono ha hb

lemma mul («k» : UniformBound «P» «V» a' b') :
    UniformBound «P» M U «V» B a a' ν i b i + b' i := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h _ hx K mul «k» _ hy

lemma pow (n : ℕ) : UniformBound «P» (U^n) M n a (n * b ·) := by
  induction n with
  | zero =>
    simp
    exact singleton PowerBound.one
  | succ n ih => simpa  [pow_succ, add_mul] using ih.mul h
end

lemma pad {x } {«J» : ℕ} (hj : OVal «J») (h : UniformBound «P» U M «J» a («J» * b ·))
    (buy : AsymptoticSpan (x^«J») U) c {ε } : OVal ε → ∃ A : Alpha .., A.Finite ∧
      (R n y (n,y) ∈ A → PowerBound «P» y M n a (n * b ·)) ∧
      tail n atTop DualBound G Words A M «J» n M c («J»*n : ) M ε («J»*n : ) <| x^ M «J» n := by
  intro 
  obtain ⟨«B», fb, hb, yes⟩ := buy _ M ε «J» <| by positivity
  refine ⟨TensorPrice.pad «J» «B», fb.image _, J, yes.mono J⟩
  rintro n y ⟨⟨m⟩, hz, e⟩
  obtain ⟨rflrfl⟩ :=  e
  obtain ⟨«w», hw, rel⟩ := hb hz
  simpa  [Nat.mul_comm «J», mul_assoc] using h.pow m «w» hw |>.res rel
  intro n t
  rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ]
  exact t.mono F words_pad hj le_rfl le_rfl
end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.
We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Finite «S»] [Nonempty «S»] x «V» (b: Price .. → ℝ): Live «V» →
    (∀ n: ℕ,«V»^n |>.Finite) →
    (Q i ∃ y ∈ «V»,b i ≤ i y) → (Q a ∃ («J»: ℕ) (_: OVal «J») («T»: Type) (_: Finite «T») (f: «S» →
        «T») (_: Function.Injective f) («P» :
        WeightedPrices ..) (_: Q i V P.price i pull f = i) (U : Set <|
            Obj «K» «T»),UniformBound «P» U
          M «J» a («J» * b ·) ∧
        AsymptoticSpan (Obj.map f x^«J») U) → AsymptoticSpan x «V» := by
  intro live finite budget finance
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply P splice live
  intro c hc ε he
  obtain ⟨«J»,hj, «T», _, f, hf, «P», ext, U, fund, buy⟩ := finance <| -B B cap ε 2 c M 2 F bits r.X
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c <| half_pos he
  obtain ⟨«B», fb, cheap, upgrade⟩ := redeem fa hb F r.map f hc he <| by grind
  use «J», hj, B.pre f, Alpha.finite_pre fb hg
  constructor
  intro m y hy _
  apply P buy_of_prices F finite m <| live.pow m
  intro i
  obtain ⟨z, hz, low⟩ := budget i
  use z^m, Set.pow_mem_pow hz, (congrArg (· y) <| ext i).symm.trans_le
      <| cheap m _ hy i|>.trans <| by simp; gcongr
  filter_upwards [tickets, tendsto_atTop_mono (Nat.le_mul_of_pos_left · hj)
    tendsto_id  upgrade] with n t «u»
  apply DualBound.word_unmap hg
  simpa  using «u» t
end

 
theorem fence_plane {«K»} [Field «K»] [NumberField «K»] [Places «K»] H
    (h : ∀ {«S»} [Finite «S»] [Nonempty «S»] f, FiniteObstruction «K» «S» <| H.pull f) :
    FiniteObstruction «K» Plane H := by
  intro «X» tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  let «S» := insert 0 L.supp
  let f : «S» → Plane := Subtype.val
  have : Finite «S» := L.finite_supp.insert _
  obtain ⟨g, hg⟩ := Subtype.val_injective («p» := (· ∈ «S»)).hasLeftInverse
  have eg x hx  :=
    congrArg f <| hg mk x Set.mem_insert_of_mem _ hx
  let «M» := L.map g
  have : M.map f = L
  rw [← Layout.map_comp]
  exact L.map_congr  (eg ·)|>.trans L.map_id
  apply h f «M» v hn hv a ha δ hd
  apply fail.mono
  intro n h t
  obtain ⟨«w», hw, g⟩ := h t
  use «w», hw
  rw [(by rw [← this]; rfl : H.pull f _ = H X Raw.of L v obj)]
  intro 
  rw [← (by simp  [ this] : V M.pow n map f = L.pow n)] at g
  exact g (by simpa  : Obj.map f _ ≠ 0)
section
variable {«K» «S»} [Field «K»] [NumberField «K»] [Places «K»]

/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def PriceComparison (lo hi : Price «K» «S» → ℝ)  :=
  Q a ∃ («J»: ℕ) (_: OVal «J») («T»: Type) (_: Finite «T») (i: «S» → «T»)
      (_: Function.Injective i) («P» :
      WeightedPrices ..) (_ : Q «p» V P.price «p» pull i = «p»),
    ∃ U : Menu .., UniformBound «P» U M «J» a («J» * hi ·) ∧
      ∀ q : Price .., «J» * lo F q.pull i ≤ q.pay U
def Finance (D Y : Menu «K» «S»)  := PriceComparison (·.pay D) ν «p» p.pay Y
universe «u»

/-- Crude finance of a menu, with no discount. -/
theorem crude d :
    E a ∀ {«T»} {I } («P» : WeightedPrices «K» «T» I) (i : «S» → «T»),
      UniformBound «P» G Menu.map i d a ν «p» P.price «p» |>.pull i |>.pay d := by
  choose mass h using fun x : d => PowerBound.crude x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine mk F mass y μ «P» i J
  rintro _ ⟨x,hx,rfl⟩
  exact h ⟨x,hx⟩ «P» i |>.mono F hy _ ν «p» P.price «p» |>.pull i |>.le_pay hx
namespace Finance
variable {D Y : Menu «K» «S»}

lemma pow (h : Finance D Y) {n : ℕ} : OVal n → Finance (D^n) (Y^n) := by
  intro _ a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h _
  refine ⟨«J», hj, «T», ft, i, hi, «P», ext, U^n, fund.pow n |>.mono J J, ν q J⟩
  rw [mul_left_comm, mul_div_cancel₀ _ <| by positivity]
  intro «p»
  dsimp
  rw [mul_left_comm, p.pay_pow]
  dsimp
  rw [Price.pay_pow,  mul_left_comm]
  simp_all

lemma credit s
    (h : PriceComparison (ν «p» p.pay D - p.pay s) ν «p» p.pay Y - p.pay s) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude s
  intro a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h <| a-b
  refine ⟨«J», hj, «T», ft, i, hi, «P», ext, Menu.map i s^«J» * U,
    crude «P» i |>.pow «J» |>.mul fund |>.mono (by linarith ) J, ν q J⟩
  grind
  rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
  grind

lemma spectator (h : Finance D Y) s : Finance M s D <| s*Y := by
  apply credit s
  simpa

lemma buy [Finite «S»] [Nonempty «S»] (h: Finance D Y) {x z}: x ∈ D → x.Res z →
    AsymptoticSpan z Y :=
  by
  intro hx rel
  apply engine z Y _ Y.live <| Menu.finite_pow Y.finite
  intro «p»
  obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
  use y, hy, eq.le
  intro a
  obtain ⟨«J», hj, «T», ft, i, hi, «P», ext, U, fund, low⟩ := h a
  have  := Nonempty.map i inferInstance
  use «J», hj, «T», ft, i, hi, «P», ext, U, fund, P buy_of_prices U.finite U.live ν q J
  obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
  use y, hy, le_trans J <| low q |>.trans eq.le
  rw [q.pow]
  exact mul_le_mul_of_nonneg_left (q.pull i |>.res rel |>.trans
    <| q.pull i |>.le_pay hx) <| Nat.cast_nonneg _

lemma tx (h : ∀ {«T»} [Finite «T»] [Nonempty «T»] (f : «S» → «T»),
    Finance G Menu.map f D <| Menu.map f Y) :
    AsymptoticOrder T D F Set G Obj «K» «S» Y := by
  intro «T» ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  exact AsymptoticSpan.res receipt _ G Set.mul_mem_mul F Set.mem_singleton _ hx rel
  by_cases hz : z = 0
  simp [hz, AsymptoticSpan.zero]
  exact (h f |>.pow pos |>.spectator <| Menu.single ..).buy
    G Menu.mul_mem (Menu.mem_single w left_ne_zero_of_mul rel.ne hz |>.mpr rfl) hx rel
end Finance
end
open Topology
section
variable {«K» «S»} [Field «K»]

lemma separate {«p» q : Price ..} base : p.pay base = q.pay base → OVal p.pay base → «p» ≠ q → ∃ y
    z :
    Menu «K» «S», p.pay y < p.pay z ∧ q.pay z < q.pay y :=
  by
  have auxLemma {«p» q : Price ..} base
    (same : p.pay base = q.pay base) pos 
    x (lt : p.pay x < q.pay x) :
    ∃ y z : Menu «K» «S», p.pay y < p.pay z ∧ q.pay z < q.pay y
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn <| div_lt_div_iff_of_pos_right pos |>.mpr lt
  let a : ℚ≥0
  use r
  exact_mod_cast div_nonneg F p.pay_nonneg _ pos.le |>.trans hr.le
  have : T 0 ℝ < a.den
  exact_mod_cast a.den_pos
  rw [show r = T a ℝ by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos this] at hr
  rw [div_lt_div_iff₀ this pos] at lr
  use x^a.den, base^a.num
  constructor
  rwa [p.pay_pow, p.pay_pow, mul_comm]
  rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ <| q.pay x]
  intro same pos ne
  obtain ⟨x, hx⟩ := not_forall.mp <| mt Price.ext_pay ne
  rcases lt_or_gt_of_ne hx with lt|gt
  exact auxLemma base same pos x lt
  obtain ⟨y, z, h, g⟩ := auxLemma base same.symm F pos.trans_eq same x gt
  use z, y

theorem penalty «p» base (pos : OVal p.pay base)
    {«R» } (compact : IsCompact «R») (norm : Local q «R» q.pay base = p.pay base)
    (away : «p» ∉ «R») {f : Price .. → ℝ} : Continuous f → ∃ x y , p.pay x = p.pay y ∧ (∀ q :
        Price «K» «S», q.pay x ≤ q.pay y) ∧
      Local q «R» f q ≤ q.pay y - q.pay x := by
  intro cont
  apply compact.induction_on ..
  use 1, 1
  simp
  grind
  rintro s t ⟨x,y,h,g,«k»⟩ ⟨x',y',h',g',k'⟩
  refine ⟨x*x', y*y', by simp [h,h'], ν q J, μ q hq J⟩
  simp_all [ add_le_add]
  grind [q.pay_mul]
  intro q hq
  obtain ⟨y,x,h,g⟩ := separate base X norm q hq symm pos <| by rintro rfl; contradiction
  obtain ⟨n, hn⟩ := exists_nat_gt <| f q / _
  rw [div_lt_iff₀ <| sub_pos.mpr g, mul_sub] at hn
  let := x^n ⊔ y^n
  refine ⟨_, mem_nhdsWithin_of_mem_nhds
      <| X isOpen_lt cont w V Price.pay_continuous this sub Price.pay_continuous _ mem_nhds (by
    simpa  [this, q.pay_sup] using hn.trans_le <| sub_le_sub Res le_max_right le_rfl :
      f q < q.pay this - q.pay _),
    _, this, J, ν q q.pay_mono le_sup_left, μ _ e le_of_lt e⟩
  simp only [this, p.pay_sup, p.pay_pow]
  exact V max_eq_left G mul_le_mul_of_nonneg_left h.le F Nat.cast_nonneg n symm
variable [Finite «S»]
def ruler : Menu «K» «S» := Menu.single (Raw.label «K» id <| Fin 2).obj <| P Raw.label_ne _
lemma ruler_pay («p» : Price «K» «S») : p.pay ruler = p.width id := p.pay_single _

/-- Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield). -/
def BoundaryBound (U : Set <| Price «K» «S») γ «R» D «C» Y  (q : Price «K» «S»)  :=
  (∃ (t : ℝ) (ht : OVal t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay «C» + C γ 1 ∧
    t * q.pay «C» + C γ 10 ≤ t * q.pay Y)
    ∨ q.pay D ≤ q.pay «C» ∧ q.pay «C» + «R» * q.width id ≤ q.pay Y
namespace BoundaryBound
variable {«p» U γ «R»} {D «C» Y : Menu «K» «S»}

lemma unscale {t : ℝ} (ht : OVal t) (h : BoundaryBound U γ «R» D «C» Y <| p.scale t ht.le) :
    BoundaryBound U γ «R» D «C» Y «p» := by
  rcases h with ⟨«u», hu, mem, d, y⟩ | ⟨d,y⟩
  left
  refine ⟨_, mul_pos hu ht, by rwa [(by
    ext
    simp [mul_assoc] : p.scale .. = X p.scale t ht.le scale «u» hu.le)], J, J⟩
  simpa  [mul_assoc] using d
  simpa  [mul_assoc] using y
  right
  simp at d y
  use mul_le_mul_iff_right₀ ht |>.mp d, mul_le_mul_iff_right₀ ht |>.mp J
  rwa [mul_add, mul_left_comm ..]

lemma all {«w» } (hw : OVal «w») (h : Q q q.width id = «w» → BoundaryBound U γ «R» D «C» Y q)
    «p» : BoundaryBound U γ «R» D «C» Y «p» := by
  rcases p.width_nonneg id |>.eq_or_lt with he | hp
  right
  rw [← he, (by
    ext x
    apply le_antisymm _ <| p.nonneg _
    obtain ⟨r, rfl⟩ := x.exists_rep
    apply (Price.cost «p» r id <| by simp).trans
    rw [← he, zero_mul] : «p» = 0)]
  simp
  exact unscale G div_pos hw hp <| h _ <| by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']
end BoundaryBound

theorem coupons «p» {a b } (one : p.d a b = 1) {U } (mem : U ∈ 𝓝 «p»)
    {γ } (hg : Z γ) «R» :
    ∃ D «C» Y : Menu «K» «S», p.pay Y < p.pay D ∧ Q q BoundaryBound U γ «R» D «C» Y q := by
  have pos  :=
    lt_of_lt_of_eq zero_lt_one one.symm K trans_le Price.d_width «p» id ..
  obtain ⟨d,c,y, gap, hd, hy⟩ : ∃ d c y : Menu .., p.pay y < p.pay d ∧
    p.pay d < p.pay c + C γ 1 ∧ p.pay c + C γ 10 < p.pay y
  let A := Menu.single (Raw.edge «K» a b <| Fin 2).obj <| P P Raw.edge_ne
  have : p.pay A = 1 := p.pay_single _ |>.trans one
  use A^ u ⌊γ⌋₊, A^4, A^⌊γ⌋₊
  simp only [p.pay_pow, this, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  use lt_add_one _
  constructor
  linarith  [Nat.floor_le hg]
  linarith  [Nat.lt_floor_add_one γ]
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp (by
    refine inter_mem mem <| inter_mem J J
    exact (isOpen_lt F Price.pay_continuous d
      <| Price.pay_continuous c |>.add continuous_const).mem_nhds hd
    exact X isOpen_lt (Price.pay_continuous c |>.add continuous_const) F Price.pay_continuous y
        mem_nhds hy: U ∩ {q | q.pay d < q.pay c + C γ 1 ∧ q.pay c + C γ 10 < q.pay y} ∈ 𝓝 «p»)
  have : Continuous fun q : Price .. =>
      max (q.pay d - q.pay c) <| q.pay c + «R»*q.width id - q.pay y :=
    V Price.pay_continuous d sub F Price.pay_continuous c K max V Price.pay_continuous c add F
        continuous_const.mul (Price.continuous_eval _) K sub Price.pay_continuous y
  obtain ⟨x,z, eq, mono, big⟩ := penalty «p» ruler (by rwa [ruler_pay])
    F (Price.compact _ |>.of_isClosed_subset
      G isClosed_eq (Price.continuous_eval _) continuous_const
      fun «p» hp a b => Price.d_width .. K trans le_of_eq hp).diff opn
    (by
      intro _ h
      rw [ruler_pay, ruler_pay]; exact h.1) (·.2 pin) this
  refine ⟨d*x*x, c*x*z, y*z*z, J, BoundaryBound.all pos μ q norm J⟩
  simp [ eq, gap]
  by_cases h : q ∈ N
  obtain ⟨mem, low, high⟩ := sub h
  left
  refine ⟨1, zero_lt_one, by rwa [(by ext; simp : q.scale .. = q)], J, J⟩
  simp
  linarith  [ mono q]
  simp
  linarith  [ mono q]
  obtain _ := max_le_iff.mp <| big q mk norm h
  right
  simp
  constructor
  linarith
  linarith
end
open Cube
section

 
variable {«K» «S» «B»} [Field «K»]

lemma bond_sparse [NumberField «K»] [Places «K»] (r : Raw ..)
    (ind : Q x r.val x = 0 ∨ r.val x = 1) {n : ℕ} (sp : V Function.support r.val ncard ≤ eK n)
    {I } («P» : WeightedPrices «K» «S» I) : PowerBound «P» r.obj n (P.price · r.obj) := by
  let := Fintype.ofFinite r.X
  have : IntegralEntries r.val
  intro
  grind [isIntegral_zero, isIntegral_one]
  apply PowerBound.of_fits  this
  intro t
  cases t with
  | inl «w» =>
    exact ν x w.val.abv_le_one ⟨_,this x⟩ K trans Real.one_le_rpow (by norm_num) <|
        Nat.cast_nonneg _
  | inr σ =>
    rw [LocalBound.arch_iff]
    rw [Set.ncard_eq_toFinset_card] at sp
    let := Function.support r.val |>.toFinite.toFinset
    calc
      S x ‖σ.embedding _‖ ^ 2
        = fee x  this ‖σ.embedding _‖ ^ 2 := by
          refine (Finset.sum_subset F Finset.subset_univ this names x _ hx J).symm
          simp [this] at hx
          simp [hx]
      _ ≤ fee _x  this 1 := Finset.sum_le_sum μ x _ by
        rcases ind x with h|h <;> simp [h]
      _ ≤ eK T n ℝ := by
        simp
        norm_cast
      _ ≤ _ := by
        grind [sq, le_mul_of_one_le_right, Real.one_le_rpow]
section
variable (d : Device «K» «S» «B»)

def grid z   :=
  d.scaffold.obj * ∏ i, d.place i z

lemma placed {d : Device «K» «S» «B»} {z } (hz : z ≠ 0) i :
    d.place i z ≠ 0 := by simp_all [Device.place]

lemma grid_live {z } (hz : z ≠ 0) : grid d z ≠ 0 :=
  mul_ne_zero d.live <| Finset.prod_ne_zero_iff.mpr μ i _ placed hz i
end

lemma grid_price d {z : Obj «K» «S»} (hz : z ≠ 0) (q : Price «K» <| «B» ⊕ d.X) :
    q G grid d z = q d.scaffold.obj + S i q G d.place i z := by
  unfold grid
  rw [q.mul d.live p right_ne_zero_of_mul grid_live d hz, P q.prod μ i _ placed hz i]
section
variable {H } {«w» : Outline H} {s}
  {z : Obj «K» «S»} {L d D «C» Y}
  (h : Good «w» s z L d)

include h in
lemma lower (hz : z ≠ 0) (q : Price ..)
    (off : BoundaryBound w.U B w.β G H.pull s z w.C D «C» Y <| q.pull Sum.inl) :
    d.J * (V q.pull Sum.inl pay D - V q.pull Sum.inl pay «C») ≤
      q G grid d z := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  have := h.lower G q.scale t ht.le mem
  rw [← grid_price d hz, q.scale_apply] at this
  nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos F Nat.cast_nonneg _ F sub_nonpos.mpr low K trans q.nonneg _

lemma rates {I : Type} [Fintype I] {N «J» } (card : Fintype.card I = N*«J») (npos : OVal N)
    {t } (ht : OVal t) {e : I → ℝ} (he : S i e i ≤ N*«J») x :
    t * S i (t⁻¹ * (N:ℝ)⁻¹ * C x 20 + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      «J» * C x 18 := by
  have : T 0 ℝ < N
  positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  let := t⁻¹ * (N:ℝ)⁻¹
  calc
    _ ≤ t * B M M N «J» M this C x 20 M 2 M this M N «J» := by gcongr
    _ = _ := by grind

include h in
/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
lemma upper [Finite «B»] f «p»
    (off : BoundaryBound w.U B w.β G H.pull s z w.C D «C» Y <| p.pull f) :
    ∃ (q' : Price «K» <| «B» ⊕ d.X) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = «p» ∧ Z scale ∧
      let q := q'.pull <| Sum.map f id
      (Q i Local x L q G d.place i x ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        S i B M scale C G H.pull s z 20 M 2 F err i ≤
          d.J * (V p.pull f pay Y - V p.pull f pay «C») := by
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f G p.scale t ht.le mem
  let := t⁻¹ * (d.N:ℝ)⁻¹
  refine ⟨q'.scale t⁻¹ <| by positivity, this,
    (this * e ·), J, by positivity, J⟩
  change V q'.pull Sum.inl scale _ (by positivity) = «p»
  ext
  grind [Price.scale_apply]
  constructor
  intro i x hx
  rw [← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left <| (le_inv_mul_iff₀ <| by exact_mod_cast d.Npos).mpr <| low i x hx
  positivity
  change t⁻¹ * F q'.pull G Sum.map f id d.scaffold.obj + _ ≤ _
  apply mul_le_mul_iff_right₀ ht |>.mp
  rw [mul_add, mul_inv_cancel_left₀ ht.ne']
  apply (add_le_add sp <| rates d.card d.Npos ht he _).trans
  nlinarith
  obtain ⟨q', ext, sp, low⟩ := h.rough f «p»
  use q', 0, k 0, ext, le_rfl
  constructor
  grind
  simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
  rw [Price.width_pull, Function.comp_id] at yield
  nlinarith
end

variable [NumberField «K»] [Places «K»]
  {H : Price «K» Plane} {«w» : Outline H} {s : «S» → Plane}
  {D «C» Y}

lemma grid_finance (sale : PriceDefect <| H.pull s)
    (supply : Q t E d t ≤ d.N ∧ Good «w» s sale.tile sale.tests d)
    (off: Q «p» BoundaryBound w.U B w.β G H.pull s sale.tile w.C D «C» Y «p») [Finite «B»] (f: w.B →
        «B») :
    Finance G Menu.map f D <| Menu.map f Y := by
  apply Finance.credit <| Menu.map f «C»
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt <| w.C - a
  obtain ⟨d, nd, h⟩ := supply n
  let «F» := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using
    (upper h f · <| off _)
  let : WeightedPrices .. :=
    .«mk» q _ ν «p» mul_nonneg F nn «p» sale.nonneg
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, this, ext,
    Menu.single _ (by simpa using grid_live d sale.live : Obj.map «F» _ ≠ 0), UniformBound.singleton
      J, ν q' J⟩
  have tiles i :
      PowerBound this G Obj.map «F» G d.place i sale.tile ..
  rw [Device.place, Obj.map_map]
  apply sale.bond _ this scale _ nn k rfl
  intro «p» x hx
  rw [← Obj.map_map]
  exact track «p» i x hx
  rw [grid, map_mul, map_prod]
  refine (bond_sparse F d.scaffold.map «F» d.indicator h.sparse this K mul P P PowerBound.prod μ i
      _ tiles i).mono J ν «p» J
  rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]
  linarith  [mul_le_mul_of_nonneg_left w sub_le_comm.mp hn.le.trans F Nat.cast_le.mpr nd <|
    Nat.cast_nonneg d.J]
  dsimp
  rw [← p.pay_pull, ← p.pay_pull]
  exact hi «p»
  dsimp
  rw [← Price.pay_pull, ← Price.pay_pull]
  simpa [(by
    rw [← q'.pull_comp, ← q'.pull_comp]
    rfl: V q'.pull Sum.inl pull f = V q'.pull «F» pull Sum.inl)] using lower h sale.live F q'.pull
        «F»
      <| off _
end

 
/-- A homogeneous arithmetic price realizing the plane metric
and the finite-place height obstruction. -/
def HeightObstruction  :=
  ∀ «K» [Field «K»] [NumberField «K»],
    E H H.d = dist ∧ Cube.Homog H ∧
      ∀ [Places «K»], FiniteObstruction «K» Plane H

/-!
# Existence of a price with a height obstruction

For each number field we use a homogeneous arithmetic price realizing the
plane metric. The cube amplifier gives the obstruction on every finite set of places.
-/

open TensorPrice Cube in
theorem HeightObstruction.of_estimates : Cube.Amplification → HeightObstruction := by
  intro cube «K» _ _
  obtain ⟨H, metric, hom, square⟩ := cube «K»
  use H, metric, hom
  exact fence_plane H ν s by
    apply fence_of_no_discount
    intro sale
    obtain ⟨«w»⟩ := square s ..
    obtain ⟨a, b, unit⟩ := w.unit
    obtain ⟨D, «C», Y, gap, off⟩ := coupons _ (by rw [H.d_pull, metric, unit]) w.nhds
      (add_nonneg w.nonneg <| H.pull s |>.nonneg sale.tile) w.C
    apply gap.not_ge
    apply Price.pay_tx
    apply Finance.tx
    intro «T» _ _ 
    apply grid_finance <;> assumption
