import OAI.M86
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.
section

/-- Valuation of the row determinant, equal to the loss in extracting square roots. -/
def _root_.Nat.wild : ℕ → ℝ := ν «p» if «p» = 2 then 1 else 0
variable («p» ) (short : Bool)
/-- Value of content of a flag row (cyclic matrix at flag root). -/
def _root_.Nat.vf :=
  if short then p.wild else Nat.wild «p» / 2

/-- Depth in flag coordinates. -/
def _root_.Nat.shapeDepth m   := m - 2 * Nat.vf «p» short

/-- Active sign: short flags near +1. -/
def _root_.Bool.ε {«R» } [One «R»] [Neg «R»] : Bool → «R» := ν short if short then 1 else -1

/-- Weight estimate per unit in jet parameters c,d. -/
def _root_.Real.shapeScore q σ c d   := 2 * (Real.exp (-σ / 2) * q.sqrt * Real.sqrt M d C M 2 c d -
    c) / C q 1

/-- Local estimates available in cyclic height inequality. -/
inductive _root_.Nat.Primes.shapeLocal («p» : Nat.Primes) q (x : p.val.PadicAlgCl) gain : Prop
  | inactive {m D } (h : m.JExact x <| m - D) (hg : gain = -p.val.wild)
      (hd : gain ≤ |m|/2 - D)
  | active short {m } c d
      (h : m.JExact C x short.ε <| m - 1) (hm : p.val.wild < m - p.val.wild)
      (hc : c ≤ p.val.shapeDepth short m) (hd : d ≤ p.val.shapeDepth short m - 1) (hd0 : Z d) (hdc
          : d ≤ c)
      (hg : gain ≤ 2 * p.val.vf short + Real.shapeScore q short.weightLog c d)

theorem _root_.LE.le.shapeScore_scale q σ c d {t } : Z t → q.shapeScore σ M t c M t d = t *
    Real.shapeScore q σ c d := by
  intro ht
  unfold Real.shapeScore
  rw [show t*d * C M 2 M t c   M t d = t^2 * M d C M 2 c  d by ring,
    Real.sqrt_mul <| sq_nonneg t, ht.sqrt_sq]
  ring

end

def _root_.Real.cyclicFreq (q : ℝ) : 1 < q → Band := ν hq ⟨q⁻¹,
    1,
    by positivity,
    hq.inv_lt_one_of_one_lt₀⟩

/-- A guaranteed contribution at a flag. The other inequalities on
`F.w` and `g` are to handle instability. -/
structure _root_.LT.lt.Credible («F» : Spectral.Flag) (σ q : ℝ) hq g  where
  gain : C q 1 * g ≤ F.psi F q.cyclicFreq hq - F.w * σ
  nonneg : OVal F.w → Z σ
  bound_w : F.w ≤ q.sqrt * Real.exp (-σ / 2) * F.c
  bound_g : C q 1 * g ≤ 2 * C 1 J C 1 q.sqrt * F.w

def _root_.Spectral.Flag.shapePenalty («F» : Spectral.Flag)  := Real.log (F.α 0^2 + F.α 1^2) / 2

/-- Height correction at a finite place. -/
def _root_.PadicAlgCl.shapeCorr {«p» } [Fact p.Prime] («w» z : PadicAlgCl «p»)  :=
  Real.log G Max.max 1 ‖z‖ - Real.log G Max.max ‖Fin.shapeRow «w» z 0‖ ‖Fin.shapeRow «w» z 1‖
def _root_.LT.lt.Witness {«p» } [Fact p.Prime] {q } hq  («w» z : PadicAlgCl «p») g   :=
  «w».shapeCorr z ≤ p.wild * Real.log «p» ∧
    E «F» F.FitsLocal G Fin.shapeRow «w» z ∧
      LT.lt.Credible «F» «F».shapePenalty q hq (g * Real.log «p» - 2 * «w».shapeCorr z) ∧
      (OVal F.w → F.cross G Fin.shapeRow «w» z ≠ 0) ∧
      («p» ≠ 2 → ‖z ^ 2 - 1‖ = 1 → ‖z ^ 2 + 1‖ = 1 →
        g = 0 ∧ F.Null)

def _root_.Cyclic.LocalBridge  :=
  ∀ «p»  q (hq : 1 < q) «w» z t d,
    Cyclic.Shape.Root «w» → z ^ 2 =
        t → t ≠ 1 → t ≠ -1 → Nat.Primes.shapeLocal «p» q t d → hq.Witness
        «w» z d

variable {q}
/-- Use logarithmic frequency `t = log u`. -/
theorem _root_.Cyclic.psi_freq («F» : Spectral.Flag) hq :
    F.psi F q.cyclicFreq hq = ∫ t in -Real.log q..0,
      Min.min F.w G Min.min C M M 2 F.c F Real.exp J M t F.w M F.d F Real.exp J M t := by
  rw [Spectral.Flag.psi, MeasureTheory.setIntegral_map (by exact measurableSet_Ico)
    (by fun_prop) <| by fun_prop, (by
    ext t
    simp [Real.cyclicFreq, Band.mem_iff, ← Real.exp_zero]
    intro
    rw [← Real.exp_le_exp (x := -q.log), Real.exp_neg, Real.exp_log F zero_lt_one.trans hq] :
        Real.exp ⁻¹'
        Real.cyclicFreq .. = Set.Ico (-Real.log q) 0),
        MeasureTheory.integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le <| by linarith [hq.log_pos]]
  simp  [div_eq_mul_inv, Real.exp_neg]

variable {«F» }

def _root_.Real.chosenW q σ c d   := Real.exp (-σ / 2) * Real.sqrt q * Real.sqrt M d C M 2 c  d
end

section
-- Revised for ShortFLT9, adapted from OpenAI.
end

section
/-
Adapted from OpenAI's Cyclic/Rational.lean and Cyclic/FiberNumbers.lean
at d8a83e95f278. Apache-2.0. ShortFLT9 modifies the proof to retain only the square construction
and exploit the stronger order hypotheses available in Fermat's equation.
-/

def _root_.Nat.Primes.fiber_ν : Nat.Primes → FnR ℕ := μ «p» U U.factorization p.val
end

section
open Classical BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Computing each rational-place contribution as a finite average.
-/

variable {«K» «L» : Type*} [Field «K»] [NumberField «K»] [Field L] [NumberField L]
def _root_.Place.fin_injective : Function.Injective <| Place.fin («K» := «K») := cap Place.fin.inj

@[to_additive]
lemma _root_.Place.finprod_split {«M» } [CommMonoid «M»] {f : Place «K» → «M»} :
    f.HasFiniteMulSupport →
    ∏ᶠ v, f v = (∏ «w» , f F Place.inf «w») * ∏ᶠ «w» , f F Place.fin «w» :=
  by
  intro hf
  rw [← finprod_mem_univ f, ← (by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    tauto
    tauto : Set.range _ ∪ Set.range Place.fin = Set.univ), finprod_mem_union' (by grind)
      eK hf.inter_of_right
    <| hf.inter_of_right _, finprod_mem_range cap Place.inf.inj, finprod_mem_range
        Place.fin_injective,
    finprod_eq_prod_of_fintype]

lemma _root_.Place.product_formula x : ∑ᶠ v : Place «K», v.weight * Real.log F v.abv x = 0 := by
  by_cases hx : x = 0
  simp_all
  have := congrArg Real.log (by
    rw [Place.finprod_split <| by
      apply V Filter.eventually_cofinite.mp hx.eventually_one subset
      exact names v hv (e : v.abv x = 1)  by
        simp_all]
    simp_rw [Place.abv_fin, Place.deg_fin, FinPlace.abv_pow_deg]
    exact finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm (f := (· x)) ▸
      NumberField.prod_abs_eq_one hx : ∏ᶠ v : Place «K», v.abv x ^ v.deg = 1)
  rw [Real.log_one, Real.log_finprod <| by simp_all] at this
  calc
    _ = (∑ᶠ v : Place «K», Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ «K» : ℝ)⁻¹ := by
          rw [finsum_mul]
          grind [Place.weight, Real.log_pow]
    _ = 0 := by simp_all

lemma _root_.Arith.finsum_fiber {α β «M» : Type*} [DecidableEq β] [AddCommMonoid «M»] («p» : α → β)
    {f : α → «M»} : f.HasFiniteSupport → ∑ᶠ b, ∑ᶠ a, (if «p» a = b then f a else 0) = ∑ᶠ a,
        f a := by
  intro hf
  rw [finsum_eq_sum f hf, ← finsum_sum_filter «p»]
  apply finsum_congr
  intro b
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  apply hf.mem_toFinset.mpr
  simp_all

/-- Place induced by an embedding. -/
def _root_.Option.embPlace : (b : Option Nat.Primes) → («K» →+* b.closureAt) → Place «K»
  | Option.none, σ => .inf <| .«mk» σ
  | Option.some _, σ => σ.ofEmb.place

lemma _root_.Option.expect_place b (f : Place «K» → ℝ) :
    𝔼 σ , f F b.embPlace σ =
      ∑ᶠ v , if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (Option.embPlace b ·), finsum_mul]
  apply finsum_congr
  intro v
  split
  subst b
  have : Nat.card {σ : «K» →+* v.base.closureAt // v.base.embPlace σ = v} = v.deg
  cases v
  rename_i «w»
  exact Nat.card_congr (Equiv.subtypeEquivRight ν σ Place.inf.injEq .. |>.to_iff) R (by
    simpa  [ Fintype.card_subtype] using w.card_filter_mk_eq :
      Nat.card {σ  // NumberField.InfinitePlace.mk σ = «w»} = w.mult)
  rename_i «w»
  let «u» : Nat.PPlace .. := .«mk» «w» rfl
  apply Eq.trans _ F u.card_fiber w.resPrime.val.PadicAlgCl
  refine Nat.card_congr <| Equiv.subtypeEquivRight ν σ J
  rw [Subtype.ext_iff]
  exact Place.fin.injEq .. |>.to_iff
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [rfl.sum_congr (g := k f v), Finset.sum_const, this, Place.weight]
  ring
  grind
  rename_i this
  rw [Finset.sum_eq_zero, MulZeroClass.zero_mul]
  intro σ hσ
  exact V this (congrArg Place.base (Finset.mem_filter.mp hσ |>.2).symm R by
    cases b
    rfl
    exact congrArg Option.some F Subtype.ext σ.ofEmb.property) elim

lemma _root_.RingHom.weighted_comap i {f : Place «K» → ℝ} : f.HasFiniteSupport → ∑ᶠ «w» : Place L,
    w.weight * f
    F w.comap i = ∑ᶠ v, v.weight * f v :=
  by
  intro hf
  rw [← Arith.finsum_fiber (f := ν «w» w.weight * f F «w».comap i) Place.base G
      Function.HasFiniteSupport.mul_right Place.weight F hf.preimage' Local v i.finite_comap v
      ,
    ← Arith.finsum_fiber (f := ν v v.weight * f v) Place.base <| hf.mul_right Place.weight]
  apply finsum_congr
  intro b
  rw [← Option.expect_place .., ← Option.expect_place .., ← i.expect_comp]
  have aux (σ : L →+* b.closureAt) : b.embPlace F σ.comp i = V b.embPlace σ comap i
  cases b
  rfl
  refine congrArg Place.fin w FinPlace.abv_injective AbsoluteValue.ext ν x J
  simp_all
  simp_all

lemma _root_.RingHom.sum_weight_comap [DecidableEq <| Place «K»] i (v : Place «K») :
    (∑ᶠ «w» : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have:= i.weighted_comap (Set.finite_singleton v K subset by
      simp: Function.HasFiniteSupport ν «u» if
      «u» = v then T 1 ℝ
        else 0)
  rw [finsum_eq_single _ v <| by simp_all] at this
  simp_all

section
variable («K»)
lemma _root_.Option.sum_weight_base b :
    (∑ᶠ v : Place «K», if v.base = b then v.weight else 0) = 1 := by
  simpa  using (Option.expect_place b fun _ : Place «K» => 1).symm

end
lemma _root_.Place.base_surjective : Function.Surjective <| Place.base («K» := «K») := by
  intro b
  by_contra! h
  simpa [h] using b.sum_weight_base «K»
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«S» «X» Y : Type} [Fintype «X»] [Fintype Y]
/-- Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack. -/
def _root_.Layout.SignExpansion (L : Layout «S» «X») n   :=
  ∀ (I : Type) [Fintype I] (f : I → «X» → ℂ),
    ∃ c : FnZ n.Fin, ∃ d : Fin n → FnZ «X»,
      (Q x S j c j * d j x = 1) ∧
      Q j L.Pure F d j ∧
        S i ‖ S x d j x * f i x‖ ^ 2 ≤ S i S x ‖f i x‖ ^ 2

variable {I : Type} [Fintype I]
theorem _root_.Nat.tintMask [DecidableEq «X»] (f : I → «X» → ℂ)
    n (s : Finset «X») : s.card < J B n → ∃ c : FnZ n.Fin, ∃ d : n.Fin → FnZ «X»,
      (Q x S j c j * d j x = if x ∈ s then 1 else 0) ∧
      Q j S i ‖ S x d j x * f i x‖ ^ 2 ≤ S i S x ‖f i x‖ ^ 2 := by
  have auxLemma s :
    ∃ σ : FnZ «X», (Q x σ x = 1 ∨ σ x = -1) ∧
      S i ‖∑ x ∈  s, σ x * f i x‖ ^ 2 ≤ S i ∑ x ∈  s, ‖f i x‖ ^ 2
  induction s using Finset.induction_on
  use 1
  simp
  rename_i x s hx ih
  obtain ⟨σ, hσ, h⟩ := ih
  let z i := ∑ y ∈  s, σ y * f i y
  obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      S i ‖z i + e * f i x‖ ^ 2 ≤ S i ‖z i‖ ^ 2 + S i ‖f i x‖ ^ 2
  by_contra! bad
  have «p» := by tauto
  have := bad _ <| Or.inr rfl
  simp  [← sub_eq_add_neg] at «p» this
  have := rfl.sum_congr (s₁ := Finset.univ) Local i parallelogram_law_with_norm ℂ F z i <| f i x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
  linarith
  use ν y if y = x then e else σ y
  constructor
  grind
  simp only [hx.sum_insert,  Finset.sum_add_distrib]
  have eq i : ∑ y ∈  s, (if y = x then e else σ y) * f .. = z i :=
    rfl.sum_congr μ y hy by rw [ite_eq_right <| by grind]
  simp_rw [eq]
  grind
  intro hs
  induction n generalizing s
  simp_all
  rename_i n ih
  let receipt σ hσ h := auxLemma s
  let d₀ x := if x ∈ s then σ x else 0
  obtain ⟨e,t,ht,ht'⟩: ∃ (e: ℤ) (t: Finset «X»),t.card < J B n ∧ Q x e * d₀ x + 2 *
      (if x ∈ t then 1 else 0) = if x ∈ s then 1 else 0
  have := Finset.card_filter_add_card_filter_not (s := s) (σ · = 1)
  by_cases b : V s.filter (σ · = 1) card < J B n
  refine receipt (-1) _ mk b ν x J
  grind
  use 1, s.filter (¬ σ · = 1)
  grind
  let mk c receipt d hc hd := ih t ht
  use Fin.cons e (2 * c ·), Fin.cons d₀ d
  constructor
  intro
  rw [Fin.sum_univ_succ]
  simpa [mul_assoc, ← Finset.mul_sum, hc] using ht' _
  intro j
  refine j.cases J ν j by tauto
  simpa [d₀] using
    h.trans <| Finset.sum_le_sum Local i by simp [Finset.sum_le_sum_of_subset_of_nonneg]

variable {«L» : Layout «S» «X»} {«M» : Layout «S» Y} {a b}
/-- Sequential tinting. -/
theorem _root_.Layout.SignExpansion.prod : L.SignExpansion a → «M».SignExpansion b →
    Layout.SignExpansion
    F L.prod «M» M b a :=
  by
  intro h «k» I _ f
  let mk c receipt d hc hd := «k» (I × «X») μ z y f z.1 fee z.2 y
  let g j i x := S y d j y * f i fee x y
  choose «u» v hu hv using ν j h I _
  let «C» («p» : b.Fin × a.Fin) := c «p».1 * «u» «p».1 «p».2
  let D («p» : b.Fin × a.Fin) := Function.tensorTmul G v «p».1 «p».2 <| d «p».1
  let := finProdFinEquiv (m := b) (n := a)
  use J w «C» this.symm, J w D this.symm
  constructor
  intro mk x y
  rw [← this.sum_comp, Fintype.sum_prod_type]
  have row m n : «C» fee m n * D fee m n fee x y = c m * d .. * («u» .. * v ..)
  unfold  D Function.tensorTmul
  ring
  simpa  [row, ← Finset.mul_sum, hu, mul_one] using hc y
  rintro j
  obtain ⟨⟨m,n⟩, rfl⟩ := this.surjective j
  simp
  use hv .. |>.1 |>.tmul F hd m
  simp only [Fintype.sum_prod_type, D, Function.tensorTmul, Int.cast_mul, mul_assoc, ←
      Finset.mul_sum]
  apply (hv ..).2.trans
  simpa only [Fintype.sum_prod_type] using hd m |>.2

theorem _root_.Layout.SignExpansion.pull («k» : «M».SignExpansion b) (e : «X» ≃ Y) : L.Local
    «M» e →
    L.SignExpansion b :=
  by
  intro he I _ f
  let mk c receipt d hc hd := «k» I μ i y f i <| e.symm y
  use c, μ j x d j <| e x, ν x hc _, ν j mk F (hd j).1.pull he J
  simpa [← e.sum_comp] using hd j |>.2

theorem _root_.TensorHeight.tint_subsingleton [Subsingleton «X»] : L.SignExpansion 1 := by
  intro I _ f
  refine receipt 1 1 mk (by simp) ν j mk eK L.pure_const J
  rcases isEmpty_or_nonempty «X»
  simp
  let : Unique «X» := mk F .«mk» Classical.ofNonempty k Subsingleton.elim ..
  simp

theorem _root_.TensorHeight.tint_pi {A : TyOn I} [Fintype.Each A] [DecidableEq I]
    (D : Q i Layout «S» <| A i) {b} (h : Q i Layout.SignExpansion F D i b) :
    Layout.SignExpansion F Layout.pi D <| b ^ Fintype.card I := by
  generalize hn : Fintype.card I = n
  induction n generalizing I
  have := Fintype.card_eq_zero_iff.mp hn
  simp_all [ TensorHeight.tint_subsingleton]
  rename_i n ih _ _ _
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp <| show OVal Fintype.card I by omega
  apply V V h i prod W ih _ (by tauto) (by simp [ hn]) pull Res Equiv.piSplitAt
  tauto

/-- Decompose the power of a pure tensor into polynomially many pure
indicator tensors. -/
theorem _root_.Layout.Pure.mask_pow {«K»} [Field «K»] [Fintype «S»] {m } (hm : L.Pure m) n :
    ∃ («B» : Type) (_ : Fintype «B»), Fintype.card «B» ≤ u n ^ Fintype.card «X» ∧
    ∃ c : «B» → «K», ∃ mask : «B» → FnZ _,
      (Q z n.tpow m z = S i c i * mask i z) ∧
      (Q i L.pow n K Pure mask i) ∧
      Q i Q z mask i z = 0 ∨ mask i z = 1 := by
  classical
  let mk r receipt f hf h := hm.factor Finset.univ <| by simp
  let g (z : n.Fin → «X») s := ∏ j, f s F z j
  have hpow z : n.tpow m z = r ^ n * ∏ s, g z s
  simp [h, Finset.prod_mul_distrib, g]
  exact .inl Res Finset.prod_comm
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let hit z : Set.range g := receipt _ z rfl
  let mask i z : ℤ := if i = hit z then 1 else 0
  refine ⟨Set.range g, inferInstance, J, ν i r ^ n * ∏ s, i.val s, mask, ν z J,
    ν i J, by grind⟩
  choose «p» hp using fun i : Set.range g => i.property
  simpa using Fintype.card_le_of_injective _ (by
    intro i j e
    let mk σ hσ := e.perm_of_wordType_eq
    apply Subtype.ext
    rw [← hp, ← hp]
    funext
    apply σ.prod_equiv
    grind : Function.Injective J w Function.wordType «p»)
  rw [Finset.sum_eq_single_of_mem F hit z eK Finset.mem_univ
    names i _ hi by simp [mask, hi]]
  grind
  let gate s z : ℤ := if i.val s = g z s then 1 else 0
  refine receipt Finset.univ 1 receipt gate J ν z J
  intro s x y e
  have : g .. = g .. := rfl.prod_congr Local j hf s _ _ <| e j
  grind
  simp  [gate, Fintype.prod_boole, one_mul]
  exact rfl.if_congr F Subtype.ext_iff.trans funext_iff rfl
end

section
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Local.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Local and global estimates

Fix any finite set of finite places. At those places we bound each entry,
and at the infinite places we bound the Frobenius norm. Each place can use
its own expansion of the tensor. We combine their log bounds in bits with
the same weights as in the product formula.

The final test pairing is integral, so its log absolute value is nonpositive
at every omitted place. A strictly negative combined bound on the selected
places therefore forces that pairing to vanish.
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Span.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Local expansions and bounds on the span of tensors
-/
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Powers.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
/-!
# Span bounds for restrictions of tensor powers
-/

open Classical
section

/-- The finite places under consideration for the current height estimate. -/
class _root_.TensorHeight.Places («K» : Type) [Field «K»] [NumberField «K»] where
  selected : Finset <| FinPlace «K»

abbrev _root_.TensorHeight.LocalIndex «K» [Field «K»] [NumberField «K»]
    [«p» : TensorHeight.Places «K»] :=
  ↥p.selected ⊕ NumberField.InfinitePlace «K»
variable {«K»} [Field «K»] [NumberField «K»] [«p» : TensorHeight.Places «K»]
def _root_.TensorHeight.LocalIndex.tensorHeightPlace : TensorHeight.LocalIndex «K» → Place «K» :=
    Sum.elim (·.val.place) Place.inf
variable («u» : TensorHeight.LocalIndex «K» → ℝ)

/-- Weighted mean on the selected places. -/
def _root_.Function.tensorHeightTax :=
  (S t t.tensorHeightPlace.weight * «u» t) / ∑ t : TensorHeight.LocalIndex «K»,
      t.tensorHeightPlace.weight

theorem _root_.Real.tax_const x : Function.tensorHeightTax («K»:=«K») J k x = x := by
  rw [Function.tensorHeightTax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _
      (Finset.univ_nonempty.sum_pos Local t t.tensorHeightPlace.weight_pos).ne']

theorem _root_.TensorHeight.tax_add («u» v : TensorHeight.LocalIndex «K» → ℝ) :
    Function.tensorHeightTax (ν t «u» t + v t) =
    «u».tensorHeightTax + v.tensorHeightTax := by
  simp only [Function.tensorHeightTax, mul_add, Finset.sum_add_distrib, add_div]

theorem _root_.Function.tax_neg_iff : «u».tensorHeightTax < 0 ↔ S t t.tensorHeightPlace.weight *
    «u» t < 0 := by
  rw [Function.tensorHeightTax, div_lt_iff₀ F Finset.univ_nonempty.sum_pos Local t
      t.tensorHeightPlace.weight_pos,
      MulZeroClass.zero_mul]

theorem _root_.TensorHeight.exit_zero «u» (x : «K») :
    IsIntegral ℤ x → Function.tensorHeightTax «u» <
    0 → (Q t
    t.tensorHeightPlace.abv x ≤ 2 ^ «u» t) → x
    = 0 :=
  by
  intro hi hu h
  by_contra hx
  let g (v : Place «K») := v.weight * Real.log F v.abv x
  have hg : g.HasFiniteSupport
  apply V Filter.eventually_cofinite.mp hx.eventually_one subset
  intro v hv e
  apply hv
  simp [g, e]
  have:= mul_neg_of_neg_of_pos F «u».tax_neg_iff.mp hu F Real.log_pos (by norm_num: T 1 ℝ <2)
  rw [Finset.sum_mul] at this
  refine this.not_ge <| (by
    have  := Place.product_formula x
    rw [Place.finsum_split hg, add_comm] at this
    rw [← this, Fintype.sum_sum_type]
    apply add_le_add_left
    rw [finsum_eq_sum_of_support_subset _
      μ v hv Finset.mem_union.mpr p .inr hg.fun_comp_of_injective
        Place.fin_injective |>.mem_toFinset.mpr hv]
    erw [Finset.sum_attach p.selected ν v g v.place]
    exact Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_left ν v k k
        mul_nonpos_of_nonneg_of_nonpos V Place.weight_pos _ le
      <| Real.log_nonpos eK v.abv.nonneg <| v.abv_le_one mk x hi : Z S t g F
          TensorHeight.LocalIndex.tensorHeightPlace t).trans <|
        Finset.sum_le_sum Local t J
  have := Real.log_le_log F t.tensorHeightPlace.abv.pos hx F h t
  rw [Real.log_rpow <| by norm_num] at this
  rw [mul_assoc]
  exact this.mul_le_mul_of_nonneg_left t.tensorHeightPlace.weight_pos.le
variable {«X» Y : Type} [Fintype «X»] [Fintype Y]
theorem _root_.TensorHeight.two_add (a b : ℝ) : T 2 ℝ ^ B a b = J B a * J B b := Real.rpow_add (by
    norm_num) ..

theorem _root_.LE.le.two_mono {a b : ℝ} : a ≤ b → T 2 ℝ ^ a ≤ J B b :=
 by simp

def _root_.FinPlace.finite_sum (v : FinPlace «K») {I : Type}
    [Fintype I] {f : I → «K»} {r : ℝ}
    (h : Q i v.abv F f i ≤ J B r) : v.abv S i f i ≤ J B r := by
  rcases isEmpty_or_nonempty I
  simp
  positivity
  let receipt i _ hi := v.isNonarchimedean.finset_image_add_of_nonempty f Finset.univ_nonempty
  exact hi.trans <| h i

/-- Supremum at finite places and Frobenius norm at infinity. -/
def _root_.TensorHeight.LocalIndex.LocalBound (t : TensorHeight.LocalIndex «K») (v : «X» → «K») (a :
    ℝ)  :=
  match t with
  | .inl «w» => Q x w.val.abv F v x ≤ J B a
  | .inr σ => σ.archEu v ≤ J B a
section
variable {t } {a b : ℝ} {v «w» : «X» → «K»}

theorem _root_.TensorHeight.LocalIndex.LocalBound.arch_iff σ :
    TensorHeight.LocalIndex.LocalBound F .inr σ v a ↔ S x ‖σ.embedding <| v x‖ ^ 2 ≤ J B a ^ 2 := by
  simp [TensorHeight.LocalIndex.LocalBound, NumberField.InfinitePlace.archEu,
      Real.sqrt_le_iff, NumberField.InfinitePlace.norm_embedding_eq, finsum_eq_sum_of_fintype,
          Real.rpow_nonneg]
section
variable (h : TensorHeight.LocalIndex.LocalBound t v a)
include h

def _root_.TensorHeight.LocalIndex.LocalBound.neg : t.LocalBound J M v a := by
  cases t with
  | inl
  | inr => simpa [TensorHeight.LocalIndex.LocalBound]

def _root_.TensorHeight.LocalIndex.LocalBound.mono (e : a ≤ b) : t.LocalBound v b := by
  cases t
  exact ν x h x R e.two_mono
  exact h.le_trans e.two_mono

end

theorem _root_.TensorHeight.LocalIndex.LocalBound.sum {«u» : Y → «X» → «K»} (h : Q y t.LocalBound F
    «u» y a) :
    TensorHeight.LocalIndex.LocalBound t S y «u» y <| a + bits Y := by
  cases t
  intro x
  rw [Finset.sum_apply]
  exact FinPlace.finite_sum _ ν y h .. R LE.le.two_mono w le_add_of_nonneg_right Tensor.bits_nonneg
      _
  rename_i v
  refine le_trans J <| (Finset.sum_le_sum (s:=Finset.univ) Local y h y).trans J
  have auxLemma («T» : «X» → «K») : v.archEu «T» = ‖WithLp.toLp 2 <| v.embedding ∘ «T»‖ := by
    simp [NumberField.InfinitePlace.archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq,
        NumberField.InfinitePlace.norm_embedding_eq]
  simp_rw [auxLemma, (by
    ext; simp  : v.embedding ∘ S i «u» i = S i v.embedding ∘ «u» i), WithLp.toLp_sum]
  exact norm_sum_le ..
  rw [Finset.sum_const, nsmul_eq_mul, TensorHeight.two_add, mul_comm]
  apply mul_le_mul_of_nonneg_left <| Tensor.card_le_rpow_bits _
  positivity

theorem _root_.TensorHeight.LocalIndex.LocalBound.pi [DecidableEq Y] {«u» : Y → «X» → «K»}
    {b : FnR Y}
    (h : Q y t.LocalBound F «u» y F b y) : TensorHeight.LocalIndex.LocalBound t F tpi «u» S y b y
        := by
  cases t
  intro
  rw [Tensor.tpi_apply,map_prod, Real.rpow_sum_of_pos <| by norm_num]
  exact Finset.prod_le_prod₀ (by simp) <| by tauto
  rw [TensorHeight.LocalIndex.LocalBound, Function.Price.archEu_tpi, Real.rpow_sum_of_pos <| by
      norm_num]
  exact Finset.prod_le_prod₀ (cap Function.Price.archEu_nonneg ..) <| by tauto
end
section
omit [NumberField «K»]

/-- Integral throughout. -/
def _root_.Function.IntegralEntries (v : «X» → «K») := Q x IsIntegral ℤ <| v x
variable {v : «X» → «K»}

end

def _root_.Function.IntegralEntries.fits {v : «X» → «K»} : v.IntegralEntries → E a Q t
    TensorHeight.LocalIndex.LocalBound t v a := by
  intro h
  let mk c hc := Set.finite_range J F NumberField.InfinitePlace.archEu v |>.bddAbove
  let mk n hn := pow_unbounded_of_one_lt c (by norm_num : T 1 ℝ <2)
  use n
  rintro («w»|σ)
  exact ν x w.val.abv_le_one ⟨_, h x⟩ R Real.one_le_rpow (by norm_num) eK Nat.cast_nonneg
  simpa [TensorHeight.LocalIndex.LocalBound] using V hc F Set.mem_range_self σ trans hn.le

def _root_.TensorHeight.LocalIndex.LocalBound.unit [Unique «X»] (t : TensorHeight.LocalIndex «K») :
    t.LocalBound (fun _ : «X» => 1) 0 := by
  cases t
  simp [TensorHeight.LocalIndex.LocalBound]
  rw [TensorHeight.LocalIndex.LocalBound, show J k T 1 «K» = 1 from rfl, Function.Price.archEu_unit,
      Real.rpow_zero]

end

section
variable {«K» «S» «X» Y} [Field «K»] [NumberField «K»] [TensorHeight.Places «K»] [Fintype «X»]
    [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev _root_.TensorHeight.WeightTest «K» «S» [Field «K»] := TensorPrice.Obj «K» «S» → FnP ℤ
section
variable (L ) (v : «X» → «K») (a b : ℝ) («W» : TensorHeight.WeightTest «K» «S»)

/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def _root_.TensorHeight.WeightTest.LocalExpansion :=
  v.IntegralEntries ∧ E «u» Function.tensorHeightTax «u» ≤ a ∧
  Q t ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ («w» : I → «X» → «K») (j : FnZ I),
      (Q x v x = S i «w» i x) ∧
      Q i TensorHeight.LocalIndex.LocalBound t F «w» i («u» t + j i) ∧
        (V L.rawOf F «w» i obj ≠ 0 → «W» X Layout.rawOf L F «w» i obj F j i)

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def _root_.Layout.SpanBound :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ (c : I → «K») (y : I → «X» → «K»),
      (Q x v x = S i c i * y i x) ∧
      Q i «W».LocalExpansion L F y i B a F bits «X» b
end

/-- The span bound holds for every representative. -/
def _root_.TensorPrice.Obj.HasSpanBound (r : TensorPrice.Obj «K» «S») a b «W»   :=
  ∀ ⦃«X»⦄ [Fintype «X»] L (v : «X» → «K»),
    V L.rawOf v obj = r → Layout.SpanBound L v a b «W»

variable {L : Layout «S» «X»} {«M» v } {z : Y → «K»}
  {a b a' b' : ℝ} {«W» W' W'' : TensorHeight.WeightTest «K» «S»}

theorem _root_.TensorHeight.WeightTest.LocalExpansion.mono : «W».LocalExpansion L v a b → a ≤ a' →
    b ≤ b' →
    (Q r Q j «W» r j → W' r j) →
    W'.LocalExpansion L v a' b' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ea eb ew
  use hv, «u», hu.trans ea
  intro t
  let receipt I tI receipt hi «w» receipt j e g := h t
  use I, tI, hi.trans eb.two_mono, «w», j, e, ν i ⟨g i, ν h P ew <| g i |>.2 h⟩

theorem _root_.TensorHeight.WeightTest.LocalExpansion.trivial : v.IntegralEntries → (Q t
    TensorHeight.LocalIndex.LocalBound t v a) → «W» V L.rawOf v obj 0
    →
    «W».LocalExpansion L v a 0 :=
  names hv h hw receipt hv _ mk a.tax_const.le ν t receipt Unit inferInstance receipt (by simp) _
      receipt _ (by simp) k ⟨by grind, k hw⟩

theorem _root_.TensorHeight.WeightTest.LocalExpansion.prod : «W».LocalExpansion L v a b →
    W'.LocalExpansion «M» z a' b' →
    (∀ r j s i, «W» r j →
    W' s i → r*s ≠ 0 → W'' M r s B j i) →
        W''.LocalExpansion F L.prod «M» F v.tensorTmul z B a a' B b b' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ⟨hz, u', hu', h'⟩ hw
  refine ⟨k hv _ K mul hz _, _, TensorHeight.tax_add .. |>.le.trans F hu.add_le_add hu', ν t J⟩
  let receipt I tI receipt hi «w» receipt i e g := h t
  let receipt «J» tJ receipt hj w' receipt j e' g' := h' t
  refine ⟨I × «J», inferInstance, J,
    ν «p» Function.tensorTmul F «w» «p».1 <| w' «p».2, ν «p» i «p».1 + j «p».2, ν x J,
    ν «p» mk J J⟩
  rw [Fintype.card_prod, Nat.cast_mul, TensorHeight.two_add]
  gcongr
  rw [Tensor.tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp [Finset.mul_sum]
  have h := g «p».1 |>.1
  have := g' «p».2 |>.1
  simp only [Int.cast_add]
  rw [add_add_add_comm]
  cases t
  rename_i q
  intro
  rw [Tensor.tmul_apply, map_mul, TensorHeight.two_add]
  apply mul_le_mul eK h eK this <| q.val.abv.nonneg _
  positivity
  rw [TensorHeight.LocalIndex.LocalBound, Function.Price.archEu_tmul, TensorHeight.two_add]
  apply h.mul_le_mul this Res Function.Price.archEu_nonneg
  positivity
  intro hn
  change (Layout.rawOf ..).obj * (Layout.rawOf ..).obj ≠ 0 at hn
  exact P P hw F J receipt g _ hn.left_ne_zero_of_mul F J receipt g' _ hn.right_ne_zero_of_mul hn

theorem _root_.TensorHeight.WeightTest.LocalExpansion.comap (h : «W».LocalExpansion L v a b) (e : Y
    ≃ «X») : M.Local L e →
    «W».LocalExpansion «M» J W v e a b :=
  by
  intro he
  let mk hv receipt «u» hu h := h
  use ν y hv _, «u», hu
  intro t
  let receipt I tI receipt hi «w» receipt i f g := h t
  use I, tI, hi, («w» · ∘ e), i, ν y f _, ν «k» mk J J
  have := g «k» |>.1
  cases t
  tauto
  rw [TensorHeight.LocalIndex.LocalBound.arch_iff] at this ⊢
  simpa [← e.sum_comp] using this
  simpa  [(TensorPrice.Raw.obj_eq.mpr <| .inl receipt e he _ : (Layout.rawOf ..).obj = (Layout.rawOf
      ..).obj)] using g «k» |>.2

theorem _root_.Layout.SpanBound.zero : L.SpanBound 0 a b «W» :=
  receipt Empty inferInstance receipt (by simp; positivity) Empty.elim mk Empty.elim by simp

theorem _root_.Layout.SpanBound.liquid : L.SpanBound v a b «W» → TensorPrice.Obj.HasSpanBound V
    L.rawOf v obj a b «W» := by
  intro h Y _ «M» z eq
  rcases TensorPrice.Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  exact (show z = v ∘ e from funext hz) ▸ by
    let receipt I tI receipt hi c receipt y f g := h
    use I, tI, hi, c, (y · ∘ e), k f _
    intro i
    exact Equiv.bits_congr e ▸ g i |>.comap e he
  exact (show z = 0 from hz) ▸ Layout.SpanBound.zero
section
variable {x y}

theorem _root_.TensorPrice.Obj.HasSpanBound.mono : x.HasSpanBound a b «W» → a ≤ a' → b ≤ b' → (Q r
    Q j «W» r j → W' r j) →
    TensorPrice.Obj.HasSpanBound x a' b' W' :=
  fun h ea eb ew ⦃_⦄ _ L v e => by
    let receipt I tI receipt hi c receipt y e g := h L v e
    use I, tI, hi.trans eb.two_mono, c, y, e, ν i g i |>.mono (by gcongr) eb ew

theorem _root_.TensorPrice.Obj.HasSpanBound.zero: TensorPrice.Obj.HasSpanBound 0 a b «W»:= fun «X»
    _ L v e => (show v = 0 from TensorPrice.Raw.obj_zero.mp e) ▸
  Layout.SpanBound.zero

end

variable {I} {«V» : I → TensorHeight.WeightTest «K» «S»} {l}

variable {c A}

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem _root_.TensorHeight.WeightTest.LocalExpansion.exit : «W».LocalExpansion L v a b → Z b → Z c
    → a + B B b c F bits «X» < 0 →
    (Q r Q j «W» r j → r ≠ 0 → Z j → r ∈ A) → Set.Tests A c B w bits TensorHeight.LocalIndex «K» b L
        v :=
  by
  rintro ⟨hv, «u», hu, h⟩ _ _ _ _
  choose I tI hi «w» j e g using h
  let U t := Finset.univ.filter ν i Z j t i ∧ V L.rawOf G «w» t i obj ≠ 0
  let «R» t := U t K image «w» t
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  rw [TensorHeight.two_add]
  refine le_trans (b := S i T V «R» i card ℝ) J <| (Finset.sum_le_sum Local t le_trans J <| hi
      t).trans J
  exact_mod_cast Finset.card_biUnion_le
  exact_mod_cast Finset.card_image_le.trans V U t card_le_univ
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  apply mul_le_mul_of_nonneg_right eK Tensor.card_le_rpow_bits
  positivity
  grind
  intro f hf hz
  have  := (hf · inferInstance |>.1)
  have eq t : S x f x * v x = S i S x f x * «w» t i x
  simpa  [e t, Finset.mul_sum] using Finset.sum_comm
  have hterm t i : S x f x * «w» t i x = 0 ∨ t.LocalBound ..
  rcases lt_or_ge G j t i 0 with h|h
  right
  exact (g ..).1.mono p add_le_of_nonpos_right by exact_mod_cast h.le
  left
  by_cases hne : V L.rawOf G «w» t i obj = 0
  simp [show «w» t i = 0 from TensorPrice.Raw.obj_zero.mp hne]
  exact hz _ <| Finset.mem_biUnion.mpr receipt t eK Finset.mem_univ Finset.mem_image_of_mem _
      <| Finset.mem_filter.mpr
      receipt eK Finset.mem_univ h hne
  apply TensorHeight.exit_zero («u» · + B B b c   F bits «X») _ <| IsIntegral.sum _ Local x this x
      K mul hv x
  rw [TensorHeight.tax_add, Real.tax_const]
  linarith
  rintro (w'|σ)
  rw [eq _]
  apply FinPlace.finite_sum
  intro i
  rcases hterm F .inl w' i with h|h
  rw [h, map_zero]
  positivity
  refine w'.val.finite_sum (ν x J) R LE.le.two_mono p le_add_of_nonneg_right by
      have := Tensor.bits_nonneg «X»
      positivity
  simp
  exact mul_le_of_le_one_left eK w'.val.abv.nonneg (w'.val.abv_le_one mk _ this x) R h x
  let : TensorHeight.LocalIndex «K» := .inr σ
  change σ _ ≤ _
  rw [← σ.norm_embedding_eq, eq this, map_sum]
  refine norm_sum_le .. R le_trans (b := S _i M J B F bits «X» M J B c J B F «u»
      this) (Finset.sum_le_sum Local i J) J
  rcases hterm .. with h|h
  rw [h, map_zero, norm_zero]
  positivity
  rw [map_sum]
  apply le_trans _ <| mul_le_mul_of_nonneg_right F Tensor.card_le_rpow_bits «X»
    <| by positivity
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le .. R Finset.sum_le_sum Local x J
  simp
  apply mul_le_mul F (hf x inferInstance).2 σ.embedding <|
      le_of_sq_le_sq (Finset.single_le_sum (cap sq_nonneg _) F Finset.mem_univ
      x R TensorHeight.LocalIndex.LocalBound.arch_iff _ h) <| by positivity
  positivity
  positivity
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right eK hi (by positivity) R le_of_eq J
  simp only [TensorHeight.two_add]
  ring

end
variable {«K» «S» «X» Y : Type} [Field «K»] [NumberField «K»] [TensorHeight.Places «K»]
    [Fintype «X»]
    [Fintype Y]

/-- Overhead for polynomially many terms. -/
def _root_.Nat.tensorHeightCharge (d n : ℕ)  := d * bits F Fin u n
theorem _root_.Nat.tensorHeightCharge_nonneg d n : Z Nat.tensorHeightCharge d n :=
    mul_nonneg eK Nat.cast_nonneg <| Tensor.bits_nonneg _

theorem _root_.TensorHeight.two_charge d n : T 2 ℝ ^ Nat.tensorHeightCharge d n = ↑ u n ^ d := by
  rw [Nat.tensorHeightCharge, mul_comm, Real.rpow_mul_natCast <| by
      norm_num, Tensor.rpow_bits, Fintype.card_fin]
def _root_.Function.tensorHeightAct (d : «X» × Y → ℤ) (v : «X» → «K») (y : Y)  :=
    S x v x * d fee x y
variable {σ : NumberField.InfinitePlace «K»}

theorem _root_.TensorHeight.fits_scaled {v : «X» → «K»} a g :
    TensorHeight.LocalIndex.LocalBound F .inr σ v B g a ↔
      S x ‖↑J G T 2 ℝ J M a * σ.embedding F v x‖ ^ 2 ≤ J B g ^ 2 := by
  simp [TensorHeight.LocalIndex.LocalBound.arch_iff, mul_pow, ← Finset.mul_sum]
  rw [Real.rpow_neg <| by norm_num, inv_pow, inv_mul_le_iff₀ <| by positivity, TensorHeight.two_add,
    mul_pow, mul_comm _]

variable {L : Layout «S» «X»} {«M» v } {z : Y → «K»}
  {«W» }

/-! ### Bonds and their liquidity -/

universe «u»

/-- Prices on the working site set, with slopes. -/
structure _root_.TensorHeight.WeightedPrices «K» «S» [Field «K»] (I : Type «u») where
  price : I → TensorPrice.Price «K» «S»
  slope : I → ℝ
  nonneg : Q i Z slope i
variable {I : Type «u»}
variable («P» : TensorHeight.WeightedPrices «K» «S» I)

/-- Price cut: allowable given a bill at each price. -/
def _root_.TensorHeight.WeightedPrices.within : FnR I → TensorHeight.WeightTest «K» «S» :=
    ν b μ x j Q i P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def _root_.TensorHeight.WeightedPrices.PowerBound x a  (b : FnR I)  :=
  x ≠ 0 →
  ∃ («X» : Type) (_ : Fintype «X») (L : Layout ..) (v : «X» → «K»),
    TensorPrice.Obj.Res V L.rawOf v obj x ∧
    E d Q n TensorHeight.WeightTest.LocalExpansion F L.pow n F n.tpow v M n a G
        Nat.tensorHeightCharge d n F P.within (n *
        b ·)

variable {«P» : TensorHeight.WeightedPrices «K» «S» I} {x y a a'} {b b' }

lemma _root_.TensorHeight.WeightedPrices.PowerBound.mono : «P».PowerBound x a b → a ≤ a' → (Q i b i
    ≤ b' i) → «P».PowerBound x a' b' := by
  intro h _ hb hx
  let receipt «X» tX receipt L v receipt rel d g := h hx
  use «X», tX, L, v, rel, d, ν n V g n mono (by gcongr) le_rfl cap μ h i h i R
      mul_le_mul_of_nonneg_left eK hb eK Nat.cast_nonneg

lemma _root_.TensorHeight.WeightedPrices.PowerBound.res : «P».PowerBound x a b → x.Res y →
    «P».PowerBound y a b := by
  intro h rel hy
  let receipt «X» tX mk L receipt v r g := h <| rel.ne hy
  exact receipt «X» tX receipt L v mk (r.trans rel) g

lemma _root_.TensorHeight.WeightedPrices.PowerBound.mul : «P».PowerBound x a b → «P».PowerBound y
    a' b' → «P».PowerBound M x y B a a' ν i b i
    + b' i :=
  by
  intro hx hy hn
  let receipt «X» tX receipt L v receipt r c g := hx hn.left_ne_zero_of_mul
  let receipt Y tY receipt «M» z receipt s d h := hy hn.right_ne_zero_of_mul
  use «X» × Y, inferInstance, L.prod «M», v.tensorTmul z, r.mul s, c+d
  intro n
  simp only [Nat.tensorHeightCharge,Nat.cast_add,add_mul,mul_add]
  let l := L.rawOf v
  let := «M».rawOf z
  have ne : V V l.prod this power n obj ≠ 0
  simpa [l,this] using pow_ne_zero n <| r.mul s |>.ne hn
  let receipt e he eq := ne.iso_of (by
      simp [mul_pow] : V V l.prod this power n obj = V V l.power n prod F this.power n obj)
  rw [show n.tpow F v.tensorTmul z = _ ∘ e from funext eq]
  refine TensorHeight.WeightTest.LocalExpansion.prod F g n F h n J |>.comap e he
  intro x j y «k» hx hy _ i
  simp
  linarith  [hx i, hy i, P.price i |>.mul_le x y]

lemma _root_.Function.IntegralEntries.of_fits :
    v.IntegralEntries → (Q t TensorHeight.LocalIndex.LocalBound t v a) → «P».PowerBound V L.rawOf v
        obj a J F P.price X
    Layout.rawOf L v obj :=
  by
  intro hv g
  intro
  use «X», inferInstance, L, v, .refl _, 0
  intro n
  simp [Nat.tensorHeightCharge]
  apply TensorHeight.WeightTest.LocalExpansion.trivial (v := n.tpow v) (k IsIntegral.prod _ cap hv
      _) ν t by simpa using TensorHeight.LocalIndex.LocalBound.pi (Y := n.Fin) k g t
  intro i
  simp
  change P.price i (Layout.rawOf .. |>.power n).obj ≤ _
  simp

lemma _root_.TensorHeight.WeightedPrices.PowerBound.one : «P».PowerBound 1 0 k 0 := by
  apply (Function.IntegralEntries.of_fits
    G Function.const _ isIntegral_one k TensorHeight.LocalIndex.LocalBound.unit _).mono le_rfl
  simp
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
Basic lemmas on spectral input data (`OAI.NumberTheory.Beal.Spectral`).
-/

variable {«K» : Type} [Field «K»] [NumberField «K»] («F» : Spectral.Flag) {«R»} [CommRing «R»]
    (a : «R»)
theorem _root_.Spectral.Flag.det_cast : T F F.α 0 «R» * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have := F.det
  rw [Matrix.det_fin_two] at this
  simpa using congrArg (fun z : ℤ ↦ T z «R») this

theorem _root_.Spectral.Flag.α_ne_zero [Nontrivial «R»] : (ν i T F F.α i «R») ≠ 0 := by
  intro h
  have := F.det_cast («R» := «R»)
  simp [h.congrFun] at this

theorem _root_.Spectral.Flag.coords (z : Fin 2 → «R») i : z i = F.pivot z * F.α i + F.cross z * F.β
    i := by
  rw [Spectral.Flag.pivot, Spectral.Flag.cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  all_goals grind [F.det_cast («R» := «R»)]

theorem _root_.Spectral.Flag.cross_smul z : F.cross (a • z) = a * F.cross z := by
  simp  [Spectral.Flag.cross]
  ring

theorem _root_.Spectral.Flag.Null.psi_eq_zero {«F» : Spectral.Flag} (h : F.Null) band :
    F.psi band = 0 := by simp [Spectral.Flag.psi, h.1, h.2.1, h.2.2]

theorem _root_.Function.finite_delta (z : Fin 2 → «K») : Function.HasFiniteSupport
    J F Function.spectralDelta z :=
  Filter.eventually_cofinite.mp <| by
  filter_upwards [Place.eventually_iff_fin.mp <| Place.eventually_log _,
    Place.eventually_iff_fin.mp <| Place.eventually_log _] with v h₀ h₁
  rw [Function.spectralDelta, neg_eq_zero, max_def]
  split
  assumption
  assumption

variable (v : FinPlace «K»)
theorem _root_.Spectral.Flag.abv_int_mul_le x (i : ℤ) : v.abv M x i ≤ v.abv x := by
  simp
  exact mul_le_of_le_one_right eK v.abv.nonneg
    <| v.isNonarchimedean.apply_intCast_le_one Res map_zero_le F map_one v.abv v.abv.map_neg

variable (z)
theorem _root_.Spectral.Flag.abv_pivot_le :
    v.abv F F.pivot z ≤ Max.max w v.abv z 0 w v.abv z 1 := by
  rw [Spectral.Flag.pivot, sub_eq_add_neg]
  apply v.isNonarchimedean .. |>.trans
  rw [v.abv.map_neg]
  exact max_le_max Res Spectral.Flag.abv_int_mul_le Res Spectral.Flag.abv_int_mul_le

theorem _root_.Spectral.Flag.abv_cross_le :
    v.abv F F.cross z ≤ Max.max w v.abv z 0 w v.abv z 1 := by
  rw [Spectral.Flag.cross, sub_eq_add_neg, max_comm]
  apply v.isNonarchimedean .. |>.trans
  rw [v.abv.map_neg, mul_comm _ <| z 0, mul_comm ..]
  exact max_le_max Res Spectral.Flag.abv_int_mul_le Res Spectral.Flag.abv_int_mul_le

variable {«F» v z}
theorem _root_.Spectral.Flag.Fits.abv_cross (h : F.Fits v z) : v.abv F F.cross z ≤ Real.exp J M F.c
    * v.abv F F.pivot
    z :=
  by
  apply V div_le_iff₀ F v.abv.pos h.1 mp
  have : 1 < T v.resPrime.val ℝ := by exact_mod_cast v.resPrime.prop.one_lt
  simpa [Spectral.Flag.slope, Nat.VBound, Real.rpow_def_of_pos F zero_lt_one.trans this, mul_neg,
      this.log_pos.ne'.mul_div_cancel₀] using h.2.val

theorem _root_.Spectral.Flag.Fits.delta_eq : F.Fits v z → z.spectralDelta v = -Real.log w v.abv
    F.pivot z := by
  have :
    Max.max .. = Max.max w v.abv F.pivot z ..
  have h i : v.abv F z i ≤ Max.max ..
  exact (F.coords z i ▸ v.isNonarchimedean ..) R max_le_max Res Spectral.Flag.abv_int_mul_le Res
      Spectral.Flag.abv_int_mul_le
  exact le_antisymm G max_le F h 0 F h 1 G max_le Res F.abv_pivot_le Res F.abv_cross_le
  intro h
  rw [Function.spectralDelta, this, max_eq_left]
  exact h.abv_cross.trans G mul_le_of_le_one_left eK v.abv.nonneg w Real.exp_le_one_iff.mpr
      neg_nonpos.mpr F.c_nonneg

variable (s : Spectral.Input «K»)
theorem _root_.Spectral.Input.finite_δ : s.δ.HasFiniteSupport := Function.finite_delta _

theorem _root_.Spectral.Input.finite_w : Function.HasFiniteSupport J V s.flag «w» :=
    s.finite.subset names _ hv hn hv hn.1

theorem _root_.Spectral.Input.finite_psi : Function.HasFiniteSupport ν v s.flag v |>.psi s.band :=
  s.finite.subset names _ hv hn hv <| hn.psi_eq_zero s.band
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
Basic identities for fourth roots of unity.
-/

variable {«K» «L»} [Field «K»] [Field L]
lemma _root_.RingHom.map_row (σ : «K» →+* L) «w» z i : σ G i.shapeRow «w» z = Fin.shapeRow F σ «w» F
    σ z i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [Fin.shapeRow]

variable {«w» z : «K»}
lemma _root_.Cyclic.Shape.Root.map (h : Cyclic.Shape.Root «w») (σ : «K» →+* L) :
    Cyclic.Shape.Root <|
    σ «w» := by simpa [Cyclic.Shape.Root] using congrArg σ h

lemma _root_.Cyclic.Shape.Root.cases : Cyclic.Shape.Root «w» → Cyclic.Shape.Root z → z = «w» ∨ z =
    -«w» := by grind [Cyclic.Shape.Root]

section

open ComplexConjugate

variable {«w» : ℂ} (h : Cyclic.Shape.Root «w»)
include h
lemma _root_.Cyclic.Shape.Root.conj_ne : conj «w» ≠ «w» := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  unfold Cyclic.Shape.Root at h
  have : x^2 = -1
  exact_mod_cast h
  nlinarith

def _root_.Cyclic.Shape.Root.conj :=
  V h.cases eK h.map resolve_left h.conj_ne

end

def _root_.Function.shapeQ (y : Fin 2 → ℂ)  := ‖y 0‖^2 + ‖y 1‖^2

lemma _root_.Ne.Q_pos {y } : y ≠ 0 → OVal Function.shapeQ y := by
  intro hy
  let mk i hi := Function.ne_iff.mp hy
  unfold Function.shapeQ
  fin_cases i <;> positivity

lemma _root_.Cyclic.Shape.Q_row {«w» } (hw : Cyclic.Shape.Root «w») z : Function.shapeQ G
    Fin.shapeRow «w» z = 2 * (1 + ‖z‖^2) := by
  simp [Function.shapeQ, Fin.shapeRow, ← mul_one_add, mul_pow, (by
      rw [← norm_pow, hw, norm_neg, NormOneClass.norm_one] : ‖«w»‖^2 = 1), ←
    Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add]
  ring

lemma _root_.Cyclic.Shape.penalty_eq «F» : Spectral.Flag.shapePenalty «F» = Real.log F
    Function.shapeQ (F.α ·) / 2 :=
    by simp [Spectral.Flag.shapePenalty,Function.shapeQ]

variable («p» : ℕ)
theorem _root_.Nat.wild_nonneg : Z p.wild := by unfold Nat.wild; positivity

theorem _root_.Nat.vf_le b : p.vf b ≤ p.wild := by
  unfold Nat.vf
  split_ifs <;> linarith [p.wild_nonneg]

variable («w»)
/-- Determinant of the rows at 0 and infinity. -/
def _root_.Cyclic.Shape.det := «w» + «w»

variable {«p»} [Fact p.Prime] {«w» : p.PadicAlgCl}
theorem _root_.Cyclic.Shape.Root.sq : Cyclic.Shape.Root «w» → «w» ^ 2 = -1 := ν hw hw

section
variable (hw : Cyclic.Shape.Root «w»)
include hw
theorem _root_.Cyclic.Shape.Root.jet : Real.JExact «w» 0 <| -p.wild := by
  simpa   using (by
      rw [hw.sq, sub_self]; exact Real.JExact.one.neg : Real.JExact _ 0 <| 0 - 0).of_sq (b :=
      Nat.wild
    «p») Nat.VExact.two

theorem _root_.Cyclic.Shape.Root.loss : Real.JExact «w» 0 <| 0-1 := by
  apply hw.jet.mono
  linarith [(by unfold Nat.wild; grind : Nat.wild «p» ≤ 1)]

theorem _root_.Cyclic.Shape.Root.jet_det : p.wild.JExact F Cyclic.Shape.det «w» <| p.wild - 1 := by
  rw [Cyclic.Shape.det, ← two_mul]
  simpa   using! Nat.VExact.two.two_of.mul_loss hw.loss

end
/-- A spectral flag with only its matrix specified. -/
def _root_.Matrix.shapeBare («M»: Matrix _ F Fin 2 ℤ) : M.det = 1 → Spectral.Flag := ν hM .«mk» «M»
    hM 0 0 0 le_rfl le_rfl le_rfl

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure _root_.PadicAlgCl.Content («M» : p.PadicAlgCl) r δ  where
  jet : Real.JExact «M» r <| 2*r - δ - 1
  sq : Real.JExact («M»^2) M 2 r <| 2*r - 1

structure _root_.PadicAlgCl.TargetRow («w» x : p.PadicAlgCl) b «F» «M»  where
  pow : x ^ 2 = Bool.ε b
  unit : p.VExact x 0
  penalty : Spectral.Flag.shapePenalty «F» = b.weightLog
  left : 1 - x = «M» * F.α 0
  right : «w» + «w» * x = «M» * F.α 1
  content : «M».Content F p.vf b p.wild

theorem _root_.Bool.weightLog_nonneg b : Z Bool.weightLog b := by
  cases b <;>
    first | rfl |
                  apply div_nonneg p Real.log_nonneg by norm_num
                  norm_num
end

section
open BigOperators

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
A small API for bookkeeping sums over finite places; product formula in
this notation. Wraps `OAI.NumberTheory.Transcendence.Arith.Place.Product`.
-/

variable {«K» : Type*} [Field «K»] [NumberField «K»] (f : FinPlace «K» → ℝ)
/-- Weighted `finsum` over finite places. -/
def _root_.Function.wsum := ∑ᶠ v, v.place.weight * f v

/-- States a value for `wsum` with finiteness. -/
structure _root_.Real.Total a  where
  finite : f.HasFiniteSupport
  eq : f.wsum = a

variable {f}
lemma _root_.Function.HasFiniteSupport.total_wsum : f.HasFiniteSupport → f.wsum.Total f := by tauto

lemma _root_.Weighted.total_wsum' : (tail v Filter.cofinite f v = 0) → f.wsum.Total f := by tauto

lemma _root_.Weighted.total_zero : Real.Total (fun _ : FinPlace «K» ↦ 0) 0 := by
  constructor
  fun_prop
  simp [Function.wsum]

variable {g : FinPlace «K» → ℝ} {a b} (h : Real.Total f a)
def _root_.Real.Total.finite' := h.finite.mul_right (·.place.weight)

def _root_.Real.Total.congr (he : Q v f v = g v) := funext he ▸ h

section
variable (hf : Real.Total f a)
include hf
lemma _root_.Real.Total.le (hg : Real.Total g b) (h : Q v f v ≤ g v) : a ≤ b := by
  exact hf.eq ▸ hg.eq ▸ finsum_le_finsum hf.finite' hg.finite' ν v mul_le_mul_of_nonneg_left F h v
      v.place.weight_pos.le

lemma _root_.Real.Total.add (hg : Real.Total g b) : Real.Total (ν v f v + g v) <| a + b := by
  use hf.finite.add hg.finite
  rw [← hf.eq, ← hg.eq]
  simpa  [Function.wsum, mul_add] using finsum_add_distrib hf.finite' hg.finite'

omit hf in
lemma _root_.Real.Total.mul c (hf : a.Total f) : Real.Total (c * f ·) <| c * a := by
  use hf.finite.mul_right _
  rw [← hf.eq, Function.wsum, Function.wsum, mul_finsum]
  grind

lemma _root_.Real.Total.neg : Real.Total (-f ·) <| -a := by simpa using hf.mul <| -1

lemma _root_.Real.Total.sub (hg : b.Total g) : Real.Total (ν v f v - g v) <| a - b := by
  simpa  [sub_eq_add_neg] using hf.add hg.neg

lemma _root_.Real.Total.div b : Real.Total (f · / b) <| a / b := by
  simpa  [div_eq_inv_mul] using hf.mul _

end
section
variable («K») {f : Nat.Primes → ℝ}
lemma _root_.Weighted.total_resPrime (hf : f.HasFiniteSupport) :
    Real.Total (fun v : FinPlace «K» ↦ f v.resPrime) <| ∑ᶠ «p», f «p» := by
  let g (o : Option Nat.Primes) := o.elim 0 f
  have : g.HasFiniteSupport := by
    apply hf.image Option.some |>.subset
    rintro (_ | «p») <;> simp [g, Function.support]
  have h : Function.HasFiniteSupport <| fun v : Place «K» => g v.base := this.preimage' Local b
      Option.finite_base ..
  use h.preimage Place.fin_injective.injOn
  have : ∑ᶠ v : Place «K», v.weight * g v.base = ∑ᶠ b, g b
  rw [← Arith.finsum_fiber (f := ν v v.weight * g v.base) Place.base F h.mul_right Place.weight]
  apply finsum_congr
  intro b
  rw [← one_mul F g b, ← b.sum_weight_base «K», finsum_mul]
  simp_all
  erw [finsum_option (f := g) hf, Place.finsum_split <| h.mul_right Place.weight] at this
  simpa [g, Function.wsum] using this

end
/-- Product formula in terms of finite places and complex embeddings. -/
lemma _root_.Weighted.total_log x : Real.Total (Real.log <| ·.abv x) <| -𝔼 σ :
    «K» →+* ℂ, Real.log ‖σ
    x‖ := by
  have h := Place.hasFiniteSupport_log x
  use h.preimage Place.fin_injective.injOn
  apply eq_neg_of_add_eq_zero_right
  erw [Option.none.expect_place ν v Real.log <| v.abv x, Place.finsum_split]
  have := Place.product_formula x
  erw [Place.finsum_split <| h.mul_right Place.weight] at this
  simpa
  exact Option.finite_base .. |>.subset
    μ v hv Classical.byContradiction J w hv ite_eq_right

/-!
Finset version of product formula helper `total_resPrime`.
Cf. also `OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes` for analogous gauge lemmas.
-/

theorem _root_.Real.Total.eq_sum {c } (hf : c.Total f)
    (s : Finset <| FinPlace «K») (hs : ∀ v ∉ s, f v = 0) : c = ∑ v ∈  s,
        v.place.weight * f v := hf.eq
      ▸ finsum_eq_sum_of_support_subset _ μ v hv by_contra ν h by
    simp_all

variable (s : Finset Nat.Primes)
theorem _root_.Finset.finite_preimage : {v : FinPlace «K» | v.resPrime ∈ s}.Finite :=
  -- as in Neutral.LocalBoxes
  s.finite_toSet.preimage' Local «p» Nat.finite_resPrime .. |>.subset k congrArg Subtype.val

section
variable («K»)
/-- Finite places over s. -/
def _root_.Finset.overPrimes : Finset <| FinPlace «K» := s.finite_preimage.toFinset

end
@[simp] theorem _root_.Weighted.mem_overPrimes {s v } :
    v ∈ Finset.overPrimes «K» s ↔ v.resPrime ∈ s := Set.Finite.mem_toFinset _

variable («K»)
theorem _root_.Weighted.sum_overPrimes (f : FnR Nat.Primes) :
    ∑ v ∈ s.overPrimes «K», v.place.weight * f v.resPrime = ∑ «p» ∈  s, f «p» := by
  have hg := Set.support_indicator_subset (s := s) (f := f)
  have := X Weighted.total_resPrime «K» F s.finite_toSet.subset hg eq_sum _ μ v hv
      Set.indicator_of_notMem F
      hv.mt Weighted.mem_overPrimes.mpr _
  rw [finsum_eq_sum_of_support_subset _ hg] at this
  refine rfl.sum_congr (by simp_all) R this.symm.trans J
  simp_all
end

section
open NumberField BigOperators Classical

-- Revised for ShortFLT9, adapted from OpenAI.

section

open ComplexConjugate

variable {«K» : Type} [Field «K»] (σ : «K» →+* ℂ) (y : Fin 2 → «K»)
def _root_.RingHom.bridgeSize := Function.shapeQ J w σ y

variable {y}
def _root_.RingHom.size_pos : y ≠ 0 → OVal RingHom.bridgeSize σ y := by
  intro hy
  apply Ne.Q_pos
  let mk i hi := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr mk i map_ne_zero σ |>.mpr hi

variable [NumberField «K»] (y : Fin 2 → «K»)
/-- Double logarithmic height with chosen metric. -/
def _root_.Function.bridgeHt :=
  𝔼 σ , Real.log G RingHom.bridgeSize σ y - 2 * Function.wsum J F Function.spectralDelta y

/-- For rational fourth powers, all the possible conjugates have the same norm. -/
structure _root_.Function.Framed (L : ℝ)  where
  ne_zero : y ≠ 0
  factor : L = 4.001
  data : ∃ «w» z , Cyclic.Shape.Root «w» ∧ y = Fin.shapeRow «w» z ∧
    ∀ τ : Gal(«K»/ℚ), τ z^4 = z^4

def _root_.Function.bridgeLift (x : Fin 2 → 𝓞 «K») : Fin 2 → «K» := (x ·)

variable {ι : Type}
def _root_.Function.bridgeOrbit (v : ι → Fin 2 → 𝓞 «K») i   :=
  ∀ τ : Gal(«K»/ℚ), E j Q «k» v j «k» = τ G v i «k»

def _root_.RingHom.bridgeOuter r t   := conj w σ y r * σ F y t

def _root_.RingHom.bridgeGram [Fintype ι] (σ : «K» →+* ℂ) (v : ι → Fin 2 → 𝓞 «K»)  :=
  1 + Matrix.of μ r t S j σ.bridgeOuter w Function.bridgeLift v j r t

abbrev _root_.Cyclic.Bridge.J := Bool × Bool × Bool

def _root_.Cyclic.Bridge.J.bridgeRows («w» z : «K») (j : Cyclic.Bridge.J) :=
  let := bif j.2.2 then «w»*z else z
  Fin.shapeRow (bif j.1 then -«w» else «w») <| bif j.2.1 then -this else this

def _root_.Cyclic.Bridge.base : Cyclic.Bridge.J := (Bool.false, Bool.false, Bool.false)

def _root_.RingHom.bridgeRebate σ  («M» : Matrix F Fin 2 F Fin 2 ℂ)  :=
  Real.log ‖M.det‖ / 2 - Real.log G RingHom.bridgeSize σ y

def _root_.Band.bridgeCharge band  («F» : Spectral.Flag) c   := F.psi band - F.w * c

def _root_.Spectral.Flag.bridgeDepth (A : Spectral.Flag) (y : Fin 2 → «K») v
    :=
  -Real.log w v.abv A.cross y - y.spectralDelta v

structure _root_.Real.Admissible (q : ℝ) hq
    y («F» : FinPlace «K» → Spectral.Flag) (g : FinPlace «K» → ℝ)  where
  fits : Q v «F» v |>.Fits v y
  cross : Q v OVal V «F» v «w» → V «F» v cross y ≠ 0
  credible : Q v LT.lt.Credible F «F» v w Spectral.Flag.shapePenalty «F» v q hq <| g v
  finite : tail v Filter.cofinite V «F» v Null

def _root_.FinPlace.bridgeLp (v : FinPlace «K») := Real.log v.resPrime.val

section
variable («K»)
lemma _root_.Function.HasFiniteSupport.total_primes {g } : g.HasFiniteSupport → Real.Total (fun v :
    FinPlace «K» ↦ g v.resPrime * v.bridgeLp) F
        Function.primeSum g := ν hg Weighted.total_resPrime «K» <| hg.mul_left ν «p» Real.log p.val

end
def _root_.FinPlace.bridgeCorr «w» z  (v : FinPlace «K»)  := PadicAlgCl.shapeCorr F v.embedding «w»
    <| v.embedding z

end
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

variable {«p» : ℕ} [Fact p.Prime]

section

variable {«w» z : p.PadicAlgCl} {t D g}

variable {b x «M» } {«F»}
section
variable (h : «w».TargetRow x b «F» «M»)

end

end

-- 21
-- 21
-- 21
-- 21
theorem _root_.Cyclic.localBridge : Cyclic.LocalBridge := by
  intro «p» q hq «w» z t g hw he h₁ h₂ h
  subst t
  let y := Fin.shapeRow «w» z
  have corr {t b} {«F»: Spectral.Flag}: Nat.VExact p.val z t → W
      Nat.VExact p.val F F.pivot y b →
      W Nat.VBound p.val F F.cross y b → «w».shapeCorr z = C b G Min.min 0 t * Real.log p.val
          := by
    intro hz hp hc
    have h := congrArg Real.log hp
    have ht := congrArg Real.log hz
    rw [Real.log_rpow eK NumberTheory.prime_pos, neg_mul] at h ht
    rw [PadicAlgCl.shapeCorr, (by
      have aux (x : p.val.PadicAlgCl) (i : ℤ) : ‖x * i‖ ≤ ‖x‖
      simp
      apply mul_le_of_le_one_right <| norm_nonneg _
      simpa [Nat.VBound] using i.intCast («p»:=p.val) |>.val
      have hh i : ‖y i‖ ≤ ‖F.pivot y‖
      exact (F.coords y i ▸ IsUltrametricDist.norm_add_le_max ..) R max_le Res aux <| aux .. R
          hc.trans hp.ge
      apply le_antisymm <| max_le F hh 0 <| hh 1
      rw [Spectral.Flag.pivot, sub_eq_add_neg]
      apply IsUltrametricDist.norm_add_le_max .. |>.trans
      rw [norm_neg]
      grind: max ‖ y 0‖ ‖ y 1‖
          = ‖F.pivot ..‖)]
    have hl := p.val.prime_log_pos
    rcases le_total ‖z‖ 1 with e|e
    have : Z t := by nlinarith [Real.log_nonpos (norm_nonneg z) e]
    simp_all
    have : t ≤ 0 := by nlinarith [Real.log_nonneg e]
    grind
  have zero {«F» σ} (hw : F.w = 0) (hd : F.d ≤ 0)
    {g } : g ≤ F.d → LT.lt.Credible «F» σ q hq g
  intro hg
  have := F.c_nonneg
  constructor
  rw [Cyclic.psi_freq, hw, MulZeroClass.zero_mul, sub_zero]
  have h t : Min.min 0 G Min.min C M M 2 F.c F Real.exp J M t 0 M F.d eK Real.exp = F.d * Real.exp _
  have := hd.mul_nonpos_of_nonpos_of_nonneg V Real.exp_pos J M t le
  rw [sub_zero, min_eq_right <| this.trans <| by positivity, this.min_eq_right]
  simp_rw [h]
  simp [Real.exp_log F zero_lt_one.trans hq, mul_comm F.d]
  gcongr
  grind
  rw [hw]
  positivity
  rw [hw]
  nlinarith
  have chosen {«F»} {σ } (hσ : Z σ)
    (hw : F.w = q.chosenW σ F.c F.d) (hd : Z F.d) {g } : g ≤ q.shapeScore σ F.c F.d →
        LT.lt.Credible «F» σ q hq g
  let f x t := Min.min F.w <| x * Real.exp J M t
  have hi x : Continuous F f x := by fun_prop
  have auxLemma :
    F.psi F q.cyclicFreq hq = ((∫ t in -q.log..0, f F.d t) + ∫ t in -q.log..0, f (2 * F.c - F.d)
        t) - q.log * F.w
  rw [Cyclic.psi_freq, ← intervalIntegral.integral_add (hi _ |>.intervalIntegrable ..) (hi _
      |>.intervalIntegrable ..),
    show q.log * F.w = ∫ _t in -q.log..0, F.w by simp,
    ← intervalIntegral.integral_sub (by
        apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  have := F.d_le.mul_le_mul_of_nonneg_right V Real.exp_pos J M t le
  unfold f
  grind
  intro hg
  change g ≤ 2 * C Res Real.chosenW F.c / C q 1 at hg
  rw [← hw, le_div_iff₀' <| sub_pos.mpr hq] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  have hw' : F.w = 0
  simp [hw, Real.chosenW, ← hd]
  apply zero hw' hd.ge
  nlinarith
  have hd' : OVal 2 * F.c - F.d
  linarith [F.d_le]
  have hw' : OVal F.w
  rw [hw,Real.chosenW]
  positivity
  have : F.w ≤ q.sqrt * Real.exp _ * F.c
  rw [hw, Real.chosenW, mul_comm q.sqrt]
  gcongr
  rw [Real.sqrt_le_left hc]
  nlinarith [sq_nonneg <| F.c - F.d]
  constructor
  apply hg.trans
  rw [auxLemma]
  have aux x (hx : OVal x) : (x.log - F.w.log -
      -q.log)*F.w + F.w - x ≤ ∫ t in -q.log..0,f x t
  let b := x.log - F.w.log
  have hcross : x * Real.exp J M b = F.w
  grind [neg_sub, Real.exp_sub, Real.exp_log]
  have hf := hi x
  have cross a (f g : FnR ℝ) (hf : Continuous f) (hg : Continuous g) (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂
      : ∀ t ≥ b, f t ≤ g t) : ∫ t in a..b, g t ≤ ∫ t in a..b, f t
  rcases le_total a b with h | h
  apply h.integral_mono_on Res hg.intervalIntegrable Res hf.intervalIntegrable
  grind
  rw [intervalIntegral.integral_symm .., intervalIntegral.integral_symm b, neg_le_neg_iff]
  apply h.integral_mono_on Res hf.intervalIntegrable Res hg.intervalIntegrable
  grind
  have h₁ := cross J M q.log F f x _ hf continuous_const (μ _ ht le_rfl.le_min <| hcross.ge.trans
      <| by gcongr) <| by grind
  have := cross 0 _ F f x (by fun_prop) hf
    (by grind)
    μ _ ht le_min F (by gcongr : _ ≤ x * Real.exp _).trans hcross.le le_rfl
  simp [f,mul_sub,hcross] at h₁ this
  linear_combination h₁ + this -
    intervalIntegral.integral_add_adjacent_intervals («μ» := MeasureTheory.MeasureSpace.volume)
      Res hf.intervalIntegrable G hf.intervalIntegrable 0 b
  have e := congrArg Real.log hw
  simp (disch := positivity) only [Real.chosenW, Real.log_mul, Real.log_sqrt, Real.log_exp] at e
  linear_combination aux _ hd + aux _ hd' + 2 * F.w * e
  grind
  assumption
  have : 1 / q.sqrt * F.w ≤ F.c
  rw [one_div, inv_mul_le_iff₀ <| by positivity]
  apply this.trans
  gcongr
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  linarith
  grind
  cases h with
  | inactive hz hg hg' =>
    rename_i m D
    let t := m/2
    have hz := hz.of_sq (b := p.val.wild) Nat.VExact.two
    have hw' := hw.jet.val.bound
    have h₁ := hw'.add_min <| hw'.mul hz.val.bound
    simp at h₁
    have hx : 1 - z ≠ 0
    grind
    obtain ⟨b, blo, hx, hy, he⟩ : E b Min.min 0 t ≤ b ∧ Nat.VBound p.val (1 - z) b ∧ Nat.VBound
        p.val («w» + «w»
        * z) b ∧ (Nat.VExact p.val F y 0 b ∨ Nat.VExact p.val F y 1
        b) := by
      rcases le_total ‖«w» + «w» * z‖ _ with h | h
      let mk b hb := hx.vExactExists («p»:=p.val)
      use b, hb.bound_iff.mp <| Nat.VExact.one.bound.mono Res min_le_left |>.sub F
          hz.val.bound.mono Res min_le_right, hb.bound, h.trans hb.bound,
        Or.inl hb
      let mk b hb := Ne.vExactExists («p»:=p.val) w norm_pos_iff.mp V norm_pos_iff.mpr hx trans_le h
      use b, hb.bound_iff.mp h₁, h.trans hb.bound, hb.bound, Or.inr hb
    have bhi : b - Min.min 0 t ≤ p.val.wild
    have h := hw'.mul hx
    simp at h
    rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff, ← hw.jet_det.val.bound_iff,
      ← V hw.jet_det.val.mul hz.val bound_iff]
    use hy.add h |>.congr <| by
        unfold Cyclic.Shape.det; ring, hy.sub h |>.congr <| by unfold Cyclic.Shape.det; ring
    let d := C g M 2 C b G Min.min 0 t
    have hd : d ≤ 0
    grind
    have h (j : Nat.Jet p.val) : Nat.VBound p.val C M F y 0 w j.D y 1 M F y 1 w j.D y 0 B M 2 b d
    simp [y,Fin.shapeRow]
    have hmin := min_le_left 0 t
    have hmin' := min_le_right 0 t
    have hwlock : j.Proxy «w» 0 <| -p.val.wild :=
      mk hw.jet.bound.der_val by rw [sub_zero]; exact hw.jet.der j
    have hz' := j.proxy hz.val.bound
    have hx := Nat.Jet.Proxy.one.mono hmin |>.add V hz'.mono hmin' neg
    simp only [← sub_eq_add_neg] at hx
    have hy := V hwlock.mono (by simp) add w hwlock.mul hz'.mono hmin'
    have herr := V hx.val.coe.mul hy.err mono Res min_le_left |>.sub <| V hy.val.coe.mul hx.err
        mono Res min_le_right
    have hmain := hw.jet_det.val.coe.bound.mul F hz.der j
    apply V V herr.mono (show 2*b+d ≤ _ by grind) add F hmain.mono J congr
    · simp  [Cyclic.Shape.det, PadicComplex.coe_eq]
      ring
    grind [abs_div]
    have zero («F» : Spectral.Flag) (he' : Nat.VExact p.val F F.pivot y b)
        (hcross : Nat.VBound p.val F F.cross y b)
        (hs : Real.JBound F F.slope y 0 d) : LT.lt.Witness hq «w» z g
    have hcorr := corr hz.val he' hcross
    have hl := p.val.prime_log_pos
    let  := { F.mat.shapeBare F.det with
      d := d * Real.log p.val
      d_le := hd.mul_nonpos_of_nonpos_of_nonneg hl.le }
    refine ⟨by rw [hcorr]; gcongr, this, mk he'.ne J, J, (lt_irrefl 0 · |>.elim), J⟩
    change Real.JBound _ J C 0 _ _
    rwa [zero_div, hl.ne'.mul_div_cancel_right₀ _]
    apply zero rfl this.d_le
    linarith
    intro hn _ _
    have : p.val.wild = 0
    simp [Nat.wild, hn]
    constructor
    linarith
    use rfl, rfl, mul_eq_zero_of_left (by linarith) _
    have wr {x y} (hx : Nat.VExact p.val x b) (hy : Nat.VBound p.val y b)
        (hh : ∀ j : Nat.Jet p.val, Nat.VBound p.val (x * j.D y - y * j.D x) <| 2 * b + d) :
            Real.JBound J C y x 0 d
    rw [div_eq_mul_inv]
    constructor
    simpa using hy.mul hx.inv.bound
    intro j
    have := j.proxy hy |>.mul <| j.proxy hx.bound |>.inv hx
    rw [add_neg_cancel] at this
    rw [this.der_iff hd]
    have := hx.coe.inv.pow 2 |>.bound.mul <| hh j
    clear * - this
    grind [ PadicComplex.coe_eq, map_inv₀]
    rcases he with he | he
    case' inl => refine zero (Matrix.shapeBare !![1, 0; 0, 1] rfl) J J J
    case' inr => refine zero (Matrix.shapeBare !![0, 1; -1, 0] rfl) J J J
    all_goals simp [y, Matrix.shapeBare, Spectral.Flag.pivot, Spectral.Flag.β, Spectral.Flag.cross,
        Spectral.Flag.α, Spectral.Flag.slope,
        neg_div]
    all_goals try assumption
    exact hx.neg
    exact (wr he hx ν j by simpa [Fin.shapeRow,y,d] using h j |>.neg).neg
    tauto
  | active b c d hz ht hc hd hd₀ hdc hg =>
    rename_i m
    have long {«w» : p.val.PadicAlgCl} (hw : Cyclic.Shape.Root
        «w») : PadicAlgCl.Content C 1 «w» J C p.val.wild 2 p.val.wild
    have  := (by
        unfold Cyclic.Shape.det; linear_combination hw.sq : C 1 «w»^2 = -Cyclic.Shape.det «w») ▸
            hw.jet_det.neg
    constructor
    rw [mul_div_cancel₀ _ <| by norm_num, sub_self, sub_eq_add_neg]
    apply (Real.JExact.one.mono <| by norm_num).bound.add hw.loss.bound.neg |>.exact
    simpa [sub_eq_add_neg] using this.val.of_pow <| by decide
    grind
    let receipt x' F' receipt M' h hx := (by
      have auxLemma {«M» : p.val.PadicAlgCl} {r }
        (h : Real.JExact «M» r <| r - 1) : PadicAlgCl.Content «M» r r
      use h.mono <| by linarith
      exact_mod_cast h.pow_loss 2
      have  := sub_pos.mp F p.val.wild_nonneg.trans_lt ht
      have hn : Cyclic.Shape.Root <| -«w» := by simpa [Cyclic.Shape.Root]
      cases b
      rcases (by rwa [hw.sq] : Real.JExact (z^2 -
          «w»^2) ..).peel_sq hw.loss Nat.VExact.two this ht.le with h
          | h
      case' inl => refine receipt «w» (Matrix.shapeBare !![1,-1;0,1] rfl) receipt _ ⟨hw.sq,
          hw.jet.val, J, J, J, long hw⟩ h.bound
      case' inr => refine ⟨ -«w», Matrix.shapeBare !![1,1;0,1] rfl, _, ⟨hn.sq, hn.jet.val, J, J, J,
            long hn⟩, by simp; exact h.bound⟩
      case' true => rcases hz.peel_sq_one Nat.VExact.two this ht.le with h | h
      case' inl => refine receipt 1 (Matrix.shapeBare !![0,1;-1,0] rfl) receipt _ ⟨one_pow _,
          Nat.VExact.one, J, J, J, auxLemma hw.jet_det⟩ h.bound
      case' inr => refine ⟨ -1, Matrix.shapeBare !![1, 0;0, 1] rfl, 2, ⟨J, Nat.VExact.one.neg, J,
          J, J,
          auxLemma
          Nat.VExact.two.two_of⟩, by simp; exact h.bound⟩
      all_goals norm_num [Spectral.Flag.shapePenalty, Spectral.Flag.α, Matrix.shapeBare,
          Bool.weightLog,
          Bool.ε,Cyclic.Shape.det,←
              sq, hw.sq, add_comm, sub_eq_add_neg] : ∃ x «F» «M», PadicAlgCl.TargetRow «w» x b «F»
                  «M» ∧ Real.JBound C z x C m p.val.wild C C m p.val.wild 1)
    have cross : M' * F'.cross y = Cyclic.Shape.det «w» * C z x'
    simp [y,Spectral.Flag.cross, Fin.shapeRow]
    grind [Cyclic.Shape.det,PadicAlgCl.TargetRow.left,PadicAlgCl.TargetRow.right]
    have he : Real.JBound C F F'.pivot y M' C m p.val.wild C C m p.val.wild 1
    have hi i : Real.JBound (F'.β i : p.val.PadicAlgCl) 0 <| 0 - 1
    apply Int.intCast _ |>.mono le_rfl
    norm_num
    have := hw.loss.bound.mul_loss <| hi 0
    rw [add_zero] at this
    rw [(by
      simp [y,Spectral.Flag.pivot, Fin.shapeRow]
      linear_combination F'.β 1*h.left - F'.β 0*h.right +
        M' * F'.det_cast («R» := p.val.PadicAlgCl) : F'.pivot _ - M' = C z x' * (-F'.β 1 - «w» *
            F'.β 0))]
    simpa [sub_eq_add_neg] using hx.mul_loss <| hi 1 |>.neg.add this.neg
    have hs : Real.JBound F F'.slope y G p.val.shapeDepth b m C G p.val.shapeDepth b m 1
    rw [Spectral.Flag.slope, ← P mul_div_mul_left h.content.jet.val.ne, cross, mul_comm _]
    have := p.val.vf_le b
    have a := h.content.sq
    have c := h.content.jet.bound.mul he
    have hy := V X a.bound.mono le_rfl Res min_le_left add G c.mono (by
        linarith) Res min_le_right exact <| a.val.add_of_lt c.val (by linarith)
    rw [show ∀ a b : p.val.PadicAlgCl, a^2 + a*(b-a) = a*b by intros; ring] at hy
    simpa [Nat.shapeDepth, div_eq_mul_inv, sub_eq_add_neg] using V hx.mul_loss hw.jet_det.bound
        mul_loss <| hy.inv.bound.mono le_rfl <| by grind
    have hp := h.content.jet.val.add_of_lt he.val <| Nat.vf_le .. R ht
    have hu := h.unit.add_of_lt hx.val F p.val.wild_nonneg.trans_lt ht
    simp at hp hu
    have hcorr : «w».shapeCorr z = p.val.vf b * Real.log p.val
    have := V hs.val.mono (hd₀.trans hdc R hc) mul hp.bound
    rw [Spectral.Flag.slope, hp.ne.div_mul_cancel₀ _, zero_add] at this
    simpa using corr hu hp this
    have hcl : ‖z ^ 2 - b.ε‖ < 1
    simpa using Nat.VExact.one.norm_lt hz.val.bound <| by grind [Nat.wild_nonneg]
    have hne : z ≠ x' := by rintro rfl; cases b <;> first | exact h₁ h.pow | exact h₂ h.pow
    have hne' := (cross ▸ hw.jet_det.val.ne.mul_ne_zero F sub_ne_zero.mpr hne : M' * F'.cross y ≠
        0).right_ne_zero_of_mul
    rw [← h.penalty] at hg
    have hσ' := h.penalty.ge.trans' F Bool.weightLog_nonneg b
    have := p.val.vf_le b
    have := p.val.prime_log_pos
    refine ⟨by simp_all, { F' with
      c := Real.log p.val * c
      d := Real.log p.val * d
      «w» := q.chosenW F'.shapePenalty M F Real.log p.val c <| Real.log p.val * d
      w_nonneg := by unfold Real.chosenW; positivity
      c_nonneg := this.le.mul_nonneg F hd₀.trans hdc
      d_le := by gcongr }, mk hp.ne J, J, k hne', J⟩
    simp_rw [this.ne'.mul_div_cancel_left₀]
    exact hs.mono hc hd
    apply chosen hσ' rfl F this.le.mul_nonneg hd₀
    rw [hcorr, P P LE.le.shapeScore_scale this.le]
    nlinarith
    intro _ h₁ h₂
    exact (hcl.ne <| by cases b <;> simpa [Bool.ε]).elim
end

section
open NumberField nonZeroDivisors

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Approximation and fractional ideals

* Strong approximation at finite places after clearing denominators.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
-/

/-! ### Fractional ideals and radii -/

-- Name with no local notation involving section variables.

abbrev _root_.Arith.FracIdeal «K» [Field «K»] [NumberField «K»] := FractionalIdeal (𝓞 «K»)⁰ «K»
end

section
open Classical NumberField

-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Weighted means over the places of a number field

Only finitely supported real functions enter the height and counting arguments.
We use the normalization in which every rational place has total weight one.
-/

variable {«K»} [Field «K»] [NumberField «K»] (v : Place «K») (c : ℝ)
/-- A cost paid at infinity only. -/
def _root_.Place.gaugeArch := if v.IsInf then c else 0

variable {v}
lemma _root_.Real.arch_eq_zero (h : ¬v.IsInf) c : v.gaugeArch c = 0 := h.ite_eq_right

variable (f : Place «K» → ℝ)
def _root_.Function.gaugeMean := ∑ᶠ v, v.weight * f v

def _root_.Function.Light := f.HasFiniteSupport

structure _root_.Real.HasMean m  where
  light : f.Light
  eq : f.gaugeMean = m

variable {f} (hf : f.Light)
def _root_.Function.Light.hasFiniteSupport : f.HasFiniteSupport := hf

include hf
theorem _root_.Function.Light.hasMean : f.gaugeMean.HasMean f := by tauto

omit hf
variable {g : Place «K» → ℝ} {a b} (hf : Real.HasMean f a) (hg : Real.HasMean g b)
def _root_.Real.HasMean.le (h : Q v f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum F hf.light.hasFiniteSupport.mul_right Place.weight
    F hg.light.hasFiniteSupport.mul_right Place.weight
    ν v mul_le_mul_of_nonneg_left F h v v.weight_pos.le

theorem _root_.Real.hasMean_arch : Real.HasMean (fun v : Place «K» => v.gaugeArch c) c := by
  use Place.finite_isInf.subset μ v hv of_not_not (hv <| Real.arch_eq_zero · c)
  apply Eq.trans _ <| congrArg (· * c) F Option.none.sum_weight_base «K» R one_mul _
  rw [finsum_mul]
  apply finsum_congr
  intro v
  by_cases h : v.base = Option.none <;> simp [Place.gaugeArch, Place.IsInf, h]

def _root_.Real.HasMean.add :
    Real.HasMean (ν v f v + g v) <| a + b := by
  use hf.light.hasFiniteSupport.add hg.light.hasFiniteSupport
  simp  [← hf.eq, ← hg.eq, Function.gaugeMean, mul_add]
  exact finsum_add_distrib eK hf.light.hasFiniteSupport.mul_right
    <| hg.light.hasFiniteSupport.mul_right _

theorem _root_.Real.HasMean.const_mul c (hf : a.HasMean f) : Real.HasMean (c * f ·) <| c * a := by
  use hf.light.hasFiniteSupport.mul_right _
  rw [← hf.eq, Function.gaugeMean, Function.gaugeMean, mul_finsum]
  grind

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. We use one scalar in each coordinate and a
simultaneous approximation in the integral basis.

-/

theorem _root_.Gauge.finrank_pos : T 0 ℝ < Module.finrank ℚ «K» :=
    Nat.cast_pos.mpr Module.finrank_pos

section
variable («K»)
/-- The prescribed integral basis gives an explicit error term for counting. -/
def _root_.Gauge.spanLoss :=
  Real.log <| ⨆ «w» : InfinitePlace «K», S i «w» G integralBasis «K» i

def _root_.Gauge.fieldLoss :=
  2 + |Real.log <| discr «K»| / Module.finrank ℚ «K» + Gauge.spanLoss «K»

end
/-- Extend a finite-place budget by zero at infinity. -/
def _root_.Function.away (f : FinPlace «K» → ℝ) : Place «K» → ℝ
  | .inf _ => 0
  | .fin «w» => f «w»

lemma _root_.Filter.Eventually.light_away {l : FinPlace «K» → ℝ} (hl : tail v Filter.cofinite l v =
    0) :
    l.away.Light := Place.eventually_iff_fin.mpr hl

theorem _root_.Filter.Eventually.gaugeScaled {l } (hl : tail v Filter.cofinite l v = 0)
    (he : Q v E a v.abv a = Real.exp F l v) :
    E a a ≠ 0 ∧ (Q v v.abv a ≤ Real.exp F l v) ∧
      ∀ «w» : InfinitePlace «K», «w» a ≤ Real.exp (Gauge.fieldLoss «K» - Gauge.spanLoss «K» -
          Function.gaugeMean F
          Function.away l) := by
  let := Gauge.fieldLoss «K» - Gauge.spanLoss «K» - l.away.gaugeMean
  have hr := hl.light_away.hasMean.add F Real.hasMean_arch this
  let «R» v := l.away v + Place.gaugeArch v this
  have hm : |Real.log <| discr «K»| / Module.finrank ℚ «K» + 1 < «R».gaugeMean
  rw [hr.eq]
  unfold this Gauge.fieldLoss
  linarith
  exact by
    have choose_power v : ∃ n : ℤ, v.step ^ J M n = Real.exp F l v
    let mk x hx := he v
    have := v.abv.pos_iff.mp <| Real.exp_pos _ |>.trans_eq hx.symm
    use -WithZero.log G v.valuation «K» x
    rw [neg_neg, ← hx, FinPlace.abv_eq_val, ← FinPlace.valToReal_exp, WithZero.exp_log <| by simpa]
    choose n hn using choose_power
    have hf : tail v Filter.cofinite n v = 0
    filter_upwards [hl] with v hv
    apply V zpow_right_strictMono₀ v.one_lt_step injective
    simpa [hv] using congrArg Inv.inv F hn v
    let f v := T v.asIdeal F Arith.FracIdeal «K» ^ n v
    let := ∏ᶠ v, f v
    let I := Units.mk0 this <| finprod_ne_zero ν «w» zpow_ne_zero _ <|
        FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot
    have hlog : Real.log F FractionalIdeal.absNorm I.val = ∑ᶠ «w» : FinPlace «K», -M w.deg F l «w»
    let : Arith.FracIdeal «K» →*₀ ℝ := Rat.castHom ℝ |>.toMonoidWithZeroHom.comp
        FractionalIdeal.absNorm
    have hg v : this F f v = (Real.exp <| l v)⁻¹ ^ v.deg
    change T eK FractionalIdeal.absNorm ℝ = _
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ←
        v.step_pow_deg,
      ← hn, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm ..,
      zpow_mul, zpow_natCast]
    change Real.log (this <| ∏ᶠ v, f v) = _
    rw [map_finprod this <| hf.mono μ v hv by simp [f,hv], finprod_congr hg, Real.log_finprod ν v by
      positivity]
    simp
    let mk x receipt hx hx0 hx' := NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt «K» I F
        lt_of_not_ge ν he (by
      refine lt_of_lt_of_le J (b := Real.exp S «w» w.mult * «R» F .inf «w») J
      let localVal := Module.finrank ℚ «K»
      let := Real.log <| discr «K»
      have : X NumberField.mixedEmbedding.minkowskiBound «K» I toReal ≤
        Real.exp (Real.log .. +
          |this| + localVal)
      rw [NumberField.mixedEmbedding.minkowskiBound,
          NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        NumberField.mixedEmbedding.volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
      simp [ENNReal.toReal_mul, Real.coe_sqrt, Int.norm_eq_abs]
      rw [ENNReal.toReal_ofReal w Rat.cast_nonneg.mpr FractionalIdeal.absNorm_nonneg _,
        Real.exp_add, Real.exp_add]
      gcongr
      exact Real.le_exp_log _
      apply (mul_le_of_le_one_left eK Real.sqrt_nonneg
        <| inv_le_one_of_one_le₀ p one_le_pow₀ by norm_num).trans
      refine Real.le_exp_log _ R Real.exp_le_exp.mpr J
      rw [Real.log_sqrt <| abs_nonneg _, Real.log_abs]
      grind
      rw [← mul_one T Res Module.finrank ℝ, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
      refine this.trans_lt <| Real.exp_lt_exp.mpr J
      rw [hlog, finsum_neg_distrib]
      have he v : «R» (.fin v) = l v
      simp [«R», Function.away,Place.gaugeArch]
      simp_rw [← he]
      have : localVal * «R».gaugeMean = ∑ᶠ v , v.deg * «R» v
      rw [Function.gaugeMean, mul_finsum]
      apply finsum_congr
      intro
      rw [Place.weight, ← mul_assoc, Gauge.finrank_pos.ne'.mul_div_cancel₀ _]
      have h := this.trans w Place.finsum_split hr.light.hasFiniteSupport.mul_right _
      simp only [Place.deg] at h
      have := Gauge.finrank_pos («K» := «K»)
      linear_combination ↑localVal * hm + h - this.ne'.mul_div_cancel₀ |Real.log _|
      simp [NumberField.mixedEmbedding.convexBodyLT_volume, NNReal.coe_prod, Real.coe_toNNReal _ V
          Real.exp_pos _ le, Real.exp_sum,
          Real.exp_nat_mul]
      exact le_mul_of_one_le_left (by positivity) <|
          NumberField.mixedEmbedding.one_le_convexBodyLTFactor _ :
          (NumberField.mixedEmbedding.minkowskiBound
          ..).toReal <
        (MeasureTheory.volume <| NumberField.mixedEmbedding.convexBodyLT «K» ν «w» V Real.exp w «R»
            .inf «w»
            toNNReal).toReal) |>.not_ge G ENNReal.toReal_mono
                (NumberField.mixedEmbedding.minkowskiBound_lt_top ..).ne he
    refine receipt x hx0 mk J J
    intro v
    have := FractionalIdeal.count_mono «K» v («J» := this) F
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0
      <| FractionalIdeal.spanSingleton_le_iff_mem.mpr hx
    rw [FractionalIdeal.count_finprod «K» v n hf] at this
    simpa  [(by
      have aux a ha  :
          v.abv _ =
            v.step ^ (-FractionalIdeal.count «K» v G FractionalIdeal.spanSingleton _ W
                Algebra.algebraMap F 𝓞 «K» «K» a)
      rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe «K» v <| by
          simpa, FinPlace.abv_eq_val,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_if_neg ha,
            FinPlace.valToReal_exp]
      let receipt a b mk hb e := IsFractionRing.div_surjective F 𝓞 «K» x
      have : Algebra.algebraMap _ «K» b ≠ 0
      grind
      rw [div_eq_iff this] at e
      apply mul_right_cancel₀ V v.abv.pos this ne'
      rw [← map_mul, ← e, aux a <|
          by grind, aux b <| by grind, e, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
        FractionalIdeal.count_mul «K» v F FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0 <|
            FractionalIdeal.spanSingleton_ne_zero_iff.mpr this,
        neg_add, zpow_add₀ v.step_pos.ne'] : v.abv x = v.step ^ (-FractionalIdeal.count «K» v
   ..)),  hn] using zpow_right_mono₀ v.one_lt_step.le <| neg_le_neg this
    intro «w»
    simpa [Real.coe_toNNReal _ V Real.exp_pos _ le,«R»,
        Function.away,Place.gaugeArch] using! V hx' «w» le
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Height budgets and denominators in number fields

For a finite-range tuple, the local sup norm is attained. At all but
finitely many places it is at most one, with equality for nonzero tuples.
-/

variable {«K» : Type*} [Field «K»] [NumberField «K»] {ι : Type*} (v : Place «K») (x : ι → «K»)
/-- Local sup of a tuple (intended for finite range). -/
def _root_.Place.abvMax := ⨆ i, v.abv F x i

variable {x}
lemma _root_.Place.le_abvMax (hx : Set.range x |>.Finite) i : v.abv F x i ≤ v.abvMax x :=
  le_ciSup (show BddAbove p Set.range v.abv ∘ x from by
    rw [Set.range_comp]; exact hx.image _ |>.bddAbove) i

def _root_.Place.abvMax_le {r } (hr : Z r) (h : Q i v.abv F x i ≤ r) :=
  Real.iSup_le h hr

lemma _root_.Place.abvMax_pos : V Set.range x Finite → x ≠ 0 → OVal v.abvMax x := by
  intro hx hx0
  let mk i hi := Function.ne_iff.mp hx0
  exact v.abv.pos hi R v.le_abvMax hx i
end

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Basic facts on places in extensions -/

section

open Classical

variable {«K» «L» : Type*} [Field «K»] [NumberField «K»] [Field L] [NumberField L] (i : «K» →+* L)
/-- Fibre over a place. -/
abbrev _root_.RingHom.placeAbove v := {«w» // Place.comap i «w» = v}

variable (v)
instance : Fintype F i.placeAbove v := RingHom.finite_comap .. |>.fintype

instance : Nonempty F i.placeAbove v := by
  let mk «w» hw := (by
    intro v
    by_contra! hv
    apply v.weight_pos.ne'
    simpa [hv] using V i.sum_weight_comap v symm : Function.Surjective <| Place.comap i) v
  tauto

lemma _root_.RingHom.sum_weight_above : ∑ «w» : i.placeAbove v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp_all [finsum_eq_if, RingHom.sum_weight_comap]

variable {v : FinPlace «K»}
def _root_.Eq.over' {«w» : FinPlace L} {i : «K» →+* L} : w.comap i = v → V Place.fin «w» comap i
    = Place.fin v := ν h congrArg Place.fin h

abbrev _root_.RingHom.finPlaceAbove v := {«w» // FinPlace.comap i «w» = v}

variable (v)
def _root_.FinPlace.aboveEquiv : i.finPlaceAbove v ≃ i.placeAbove F Place.fin v :=
  Equiv.ofBijective (mk _ Eq.over' ·.property)
    ⟨J P h Subtype.ext <| by simp_all, by
      rintro ⟨_ | z, h⟩
      tauto
      exact .intro ⟨z, Place.fin.inj h⟩ rfl⟩

instance : Fintype F i.finPlaceAbove v := Fintype.ofEquiv _ (FinPlace.aboveEquiv ..).symm

instance : Nonempty F i.finPlaceAbove v := ⟨FinPlace.aboveEquiv .. K symm Classical.arbitrary _⟩

end
