import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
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
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Arith NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Price Classical
section

/-- The finite places under consideration for the current height estimate. -/
class Places («K» : Type) [Field «K»] [NumberField «K»] where
  selected : Finset <| FinPlace «K»

abbrev LocalIndex «K» [Field «K»] [NumberField «K»] [«p» : Places «K»] :=
  ↥p.selected ⊕ InfinitePlace «K»
variable {«K»} [Field «K»] [NumberField «K»] [«p» : Places «K»]
def place : LocalIndex «K» → Place «K» := Sum.elim (·.val.place) Place.inf
variable («u» : LocalIndex «K» → ℝ)

/-- Weighted mean on the selected places. -/
def tax :=
  (S t V place t weight * «u» t) / ∑ t : LocalIndex «K», V place t weight

theorem tax_const x : tax («K»:=«K») (k x) = x := by
  rw [tax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ (Finset.sum_pos (μ t _ place t
      |>.weight_pos) Finset.univ_nonempty).ne']

theorem tax_add («u» v : LocalIndex «K» → ℝ) : tax (ν t «u» t + v t) = tax «u» + tax v := by
  simp only [tax, mul_add, Finset.sum_add_distrib, add_div]

theorem tax_scale c («u» : LocalIndex «K» → ℝ) : tax (c * «u» ·) = c * tax «u» := by
  simp only [tax, mul_left_comm .., ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff : tax «u» < 0 ↔ S t V place t weight * «u» t < 0 := by
  rw [tax, div_lt_iff₀ (Finset.sum_pos (μ t _ place t |>.weight_pos) Finset.univ_nonempty),
      zero_mul]

theorem exit_zero «u» (x : «K») : IsIntegral ℤ x → tax «u» < 0 →
    (Q t V place t abv x ≤ 2 ^ «u» t) → x
    = 0 :=
  by
  intro hi hu h
  by_contra hx
  let g (v : Place «K») := v.weight * Real.log F v.abv x
  have hg : Function.HasFiniteSupport g
  apply Place.hasFiniteMulSupport hx |>.subset
  intro v hv e
  apply hv
  simp [g, e]
  have:= mul_neg_of_neg_of_pos (tax_neg_iff «u» |>.mp hu) <| Real.log_pos
      (by norm_num: T 1 ℝ <2)
  rw [Finset.sum_mul] at this
  refine this.not_ge <| (by
    have  := Place.product_formula x
    rw [Place.finsum_split hg, add_comm] at this
    rw [← this, Fintype.sum_sum_type]
    apply add_le_add_left
    rw [finsum_eq_sum_of_support_subset _
      μ v hv Finset.mem_union.mpr p .inr hg.fun_comp_of_injective
        Place.fin_injective |>.mem_toFinset.mpr hv]
    let := ∑ v : p.selected, g v.val.place
    change _ ≤ this
    have : this = fee v  p.selected g _ :=
      Finset.sum_attach p.selected ν v g _
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonpos Finset.subset_union_left
    intro v _ _
    exact mul_nonpos_of_nonneg_of_nonpos V Place.weight_pos _ le
      <| Real.log_nonpos F v.abv.nonneg _ <| v.abv_le_one ⟨x,hi⟩ : Z S t g F place t).trans <|
        Finset.sum_le_sum μ t _ J
  have := Real.log_le_log (place t |>.abv.pos hx) <| h t
  rw [Real.log_rpow <| by norm_num] at this
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this (place t).weight_pos.le
variable {«X» Y : Type} [Fintype «X»] [Fintype Y]
theorem two_add (a b : ℝ) : T 2 ℝ ^ B a b = eK a * eK b := Real.rpow_add (by norm_num) ..

theorem two_mono {a b : ℝ} : a ≤ b → T 2 ℝ ^ a ≤ eK b :=
 by simp

omit «p» in
lemma finite_sum (v : FinPlace «K») {I : Type} [Fintype I] {f : I → «K»} {r : ℝ}
    (h : Q i v.abv F f i ≤ eK r) : v.abv S i f i ≤ eK r := by
  rcases isEmpty_or_nonempty I
  simp; positivity
  obtain ⟨i, _, hi⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f Finset.univ_nonempty
  exact hi.trans <| h i

/-- Supremum at finite places and Frobenius norm at infinity. -/
def LocalBound (t : LocalIndex «K») (v : «X» → «K») (a : ℝ)  :=
  match t with
  | .inl «w» => Q x w.val.abv F v x ≤ eK a
  | .inr σ => archEu σ v ≤ eK a
namespace LocalBound
variable {t } {a b : ℝ} {v «w» : «X» → «K»}

theorem arch_iff σ :
    LocalBound F .inr σ v a ↔ S x ‖σ.embedding <| v x‖ ^ 2 ≤ eK a ^ 2 := by
  simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, InfinitePlace.norm_embedding_eq]
  rw [Real.sqrt_le_iff, and_iff_right <| by positivity]
section
variable (h : LocalBound t v a)
include h

omit [Fintype «X»] in
theorem neg : LocalBound t (-v) a := by
  cases t with
  | inl
  | inr => simpa [LocalBound]

omit [Fintype «X»] in
theorem mono (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | inl => exact ν x h x K trans two_mono e
  | inr => exact le_trans h <| two_mono e

theorem comap (e : Y ≃ «X») : LocalBound t (v ∘ e) a := by
  cases t with
  | inl => exact ν y h _
  | inr =>
    simp only [LocalBound, archEu, finsum_eq_sum_of_fintype, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
end

theorem entry {σ } (h : LocalBound F .inr σ v a) x :
    ‖σ.embedding <| v x‖ ≤ eK a :=
  by
  apply le_of_sq_le_sq <|
      Finset.single_le_sum (k k sq_nonneg _) F Finset.mem_univ x K trans arch_iff _ |>.mp h
  positivity

theorem prod {«u»: Y → «K»}: LocalBound t v a → LocalBound t «u» b →
    LocalBound t G tmul v «u» B a b:= by
  intro h «k»
  cases t with
  | inl «w» =>
    intro
    rw [tmul_apply, map_mul, two_add]
    apply mul_le_mul F h _ F «k» _ <| w.val.abv.nonneg _
    positivity
  | inr  =>
    rw [LocalBound, archEu_tmul, two_add]
    apply mul_le_mul h «k» <| archEu_nonneg ..
    positivity

theorem sum {«u» : Y → «X» → «K»} (h : Q y LocalBound t F «u» y a) :
    LocalBound t S y «u» y <| a + bits Y := by
  cases t with
  | inl  =>
    intro x
    rw [Finset.sum_apply]
    exact finite_sum _ ν y h .. K trans two_mono p le_add_of_nonneg_right bits_nonneg _
  | inr  =>
    refine archEu_sum_le .. K trans (Finset.sum_le_sum μ y _ h y).trans J
    rw [Finset.sum_const, nsmul_eq_mul, two_add, mul_comm]
    apply mul_le_mul_of_nonneg_left <| card_le_rpow_bits _
    positivity

theorem add : LocalBound t v a → LocalBound t «w» a → LocalBound t B v «w» u a := by
  intro h «k»
  simpa using sum («u» := fun i : Bool => if i then v else «w») ν i by cases i <;> simp [h,«k»]

theorem pi [DecidableEq Y] {«u» : Y → «X» → «K»} {b : Y → ℝ}
    (h : Q y LocalBound t F «u» y <| b y) : LocalBound t F tpi «u» <| S y b y := by
  cases t with
  | inl «w» =>
    intro
    rw [tpi_apply, map_prod, Real.rpow_sum_of_pos <| by norm_num]
    exact Finset.prod_le_prod₀ (k k w.val.abv.nonneg _) μ y _ h ..
  | inr  =>
    rw [LocalBound, archEu_tpi, Real.rpow_sum_of_pos <| by norm_num]
    exact Finset.prod_le_prod₀ (k k archEu_nonneg ..) μ y _ h y
end LocalBound
section
omit [NumberField «K»]

 
/-- Integral throughout. -/
def IntegralEntries (v : «X» → «K») := Q x IsIntegral ℤ <| v x
variable {v : «X» → «K»}

omit [Fintype «X»] [Fintype Y] in
lemma IntegralEntries.prod {«u» : Y → «K»} : IntegralEntries v → IntegralEntries «u» →
    IntegralEntries G tmul v «u» :=
  names h «k» _ h _ K mul «k» _

lemma solid_dot {v «w» : «X» → «K»} : IntegralEntries v → IntegralEntries «w» → IsIntegral ℤ S x v x
    * «w» x :=
  μ h «k» IsIntegral.sum _ μ x _ h x K mul «k» x

open NumberField in
theorem clear [NumberField «K»] (v : «X» → «K») : ∃ z : «K», z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    w nonZeroDivisors RingOfIntegers «K» v
  refine receipt W algebraMap _ «K» b.val J ν x J
  simp
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
  obtain ⟨y, hy⟩ := h x
  exact hy ▸ y.property

omit [Fintype «X»] in
theorem IntegralEntries.pow (h : IntegralEntries v) n :
    IntegralEntries <| tpow v n := k IsIntegral.prod _ k k h _
end

omit [Fintype «X»] in
theorem IntegralEntries.fits {v : «X» → «K»} : IntegralEntries v → E a Q t LocalBound t v a := by
  intro h
  obtain ⟨c, hc⟩ := Set.finite_range (archEu · v) |>.bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : T 1 ℝ <2)
  use n
  rintro («w»|σ)
  exact ν x w.val.abv_le_one ⟨_, h x⟩ K trans Real.one_le_rpow (by norm_num) <| Nat.cast_nonneg _
  simpa [LocalBound] using V hc F Set.mem_range_self σ trans hn.le

omit [Fintype «X»] in
theorem LocalBound.unit [Unique «X»] (t : LocalIndex «K») : LocalBound t (fun _ : «X» => 1) 0 := by
  cases t with
  | inl => simp [LocalBound]
  | inr  => rw [LocalBound, show (k T 1 «K») = 1 from rfl, archEu_unit, Real.rpow_zero]

theorem LocalBound.pow {t } {v : «X» → «K»} {a} (h : LocalBound t v a) n :
    LocalBound t G tpow v n <| n * a := by
  simpa  using LocalBound.pi (Y := Fin n)   k h
end
open TensorPrice
section
variable {«K» «S» «X» Y} [Field «K»] [NumberField «K»] [Places «K»] [Fintype «X»] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev WeightTest «K» «S» [Field «K»] := Obj «K» «S» → ℤ → Prop
section
variable (L ) (v : «X» → «K») (a b : ℝ) («W» : WeightTest «K» «S»)

/-- Local decompositions with mass at most `a` and at most `2^b` terms. -/
def LocalExpansion :=
  IntegralEntries v ∧ E «u» tax «u» ≤ a ∧
  Q t ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ («w» : I → «X» → «K») (j : I → ℤ),
      (Q x v x = S i «w» i x) ∧
      Q i LocalBound t F «w» i («u» t + j i) ∧
        (X Raw.of L F «w» i obj ≠ 0 → «W» X Raw.of L F «w» i obj F j i)

/-- The tensor is spanned by at most `2^b` tensors with local expansions.
The allowed mass increases by the logarithm of the dimension. -/
def SpanBound :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ T 2 ℝ ^ b ∧
    ∃ (c : I → «K») (y : I → «X» → «K»),
      (Q x v x = S i c i * y i x) ∧
      Q i LocalExpansion L F y i B a F bits «X» b «W»
end

/-- The span bound holds for every representative. -/
def HasSpanBound (r : Obj «K» «S») a b «W»   :=
  ∀ ⦃«X»⦄ [Fintype «X»] L (v : «X» → «K»),
    X Raw.of L v obj = r → SpanBound L v a b «W»

variable {L : Layout «S» «X»} {«M» v } {z : Y → «K»}
  {a b a' b' : ℝ} {«W» W' W'' : WeightTest «K» «S»}

theorem LocalExpansion.mono : LocalExpansion L v a b «W» → a ≤ a' → b ≤ b' →
    (R r j «W» r j → W' r j) →
    LocalExpansion L v a' b' W' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ea eb ew
  use hv, «u», hu.trans ea
  intro t
  obtain ⟨I, tI, hi, «w», j, e, g⟩ := h t
  use I, tI, hi.trans <| two_mono eb, «w», j, e, ν i ⟨g i |>.1, ν h ew _ _ <| g i |>.2 h⟩

theorem LocalExpansion.trivial : IntegralEntries v → (Q t LocalBound t v a) → «W» X Raw.of L v obj
    0 →
    LocalExpansion L v a 0 «W» :=
  names hv h hw ⟨hv, _, tax_const a |>.le, ν t ⟨Unit, inferInstance, by simp, _, _, by simp,
      Function.const _ ⟨by simpa using h t, k hw⟩⟩⟩

theorem LocalExpansion.prod : LocalExpansion L v a b «W» → LocalExpansion «M» z a' b' W' →
    (∀ r j s i, «W» r j →
    W' s i → r*s ≠ 0 → W'' M r s B j i) →
        LocalExpansion F L.prod «M» G tmul v z B a a' B b b' W'' :=
  by
  rintro ⟨hv, «u», hu, h⟩ ⟨hz, u', hu', h'⟩ hw
  refine ⟨hv.prod hz, _, tax_add .. K le.trans add_le_add hu hu', ν t J⟩
  obtain ⟨I, tI, hi, «w», i, e, g⟩ := h t
  obtain ⟨«J», tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × «J», inferInstance, J,
    ν «p» tmul F «w» «p».1 <| w' «p».2, ν «p» i «p».1 + j «p».2, ν x J,
    ν «p» mk J J⟩
  rw [Fintype.card_prod, Nat.cast_mul, two_add]
  apply mul_le_mul hi hj
  positivity
  positivity
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp [Finset.mul_sum]
  simpa [add_add_add_comm] using (g _).1.prod (g' _).1
  intro hn
  change (Raw.of ..).obj * (Raw.of ..).obj ≠ 0 at hn
  exact P P hw (g _ |>.2 <| left_ne_zero_of_mul hn) (g' _ |>.2 <| right_ne_zero_of_mul hn) hn

theorem LocalExpansion.comap (h : LocalExpansion L v a b «W») (e : Y ≃ «X») : M.Local L e →
    LocalExpansion «M»
    (v ∘ e) a b «W» :=
  by
  intro he
  obtain ⟨hv, «u», hu, h⟩ := h
  use ν y hv _, «u», hu
  intro t
  obtain ⟨I, tI, hi, «w», i, f, g⟩ := h t
  use I, tI, hi, («w» · ∘ e), i, ν y f _, ν «k» mk F (g «k»).1.comap e J
  simpa  [(Raw.obj_eq.mpr <| .inl ⟨e, he, _⟩ : (Raw.of ..).obj = (Raw.of ..).obj)] using g «k» |>.2

theorem SpanBound.zero : SpanBound L 0 a b «W» :=
  ⟨Empty, inferInstance, by simp; positivity, Empty.elim, Empty.elim,
    by simp, ⟩

theorem SpanBound.liquid : SpanBound L v a b «W» → HasSpanBound X Raw.of L v obj a b «W» := by
  intro h Y _ «M» z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  exact (show z = v ∘ e from funext hz).symm ▸ by
    obtain ⟨I, tI, hi, c, y, f, g⟩ := h
    use I, tI, hi, c, (y · ∘ e), k f _
    intro i
    exact bits_congr e ▸ g i |>.comap e he
  exact (show z = 0 from hz).symm ▸ zero
namespace HasSpanBound
variable {x y}

theorem mono : HasSpanBound x a b «W» → a ≤ a' → b ≤ b' → (R r j «W» r j → W' r j) →
    HasSpanBound x a' b' W' :=
  fun h ea eb ew ⦃_⦄ _ L v e => by
    obtain ⟨I, tI, hi, c, y, e, g⟩ := h L v e
    use I, tI, hi.trans <| two_mono eb, c, y, e, ν i g i |>.mono (by gcongr) eb ew

theorem zero: HasSpanBound 0 a b «W»:= fun «X» _ L v e => (show v = 0 from Raw.obj_zero.mp e).symm ▸
  SpanBound.zero

theorem one : «W» 1 0 → HasSpanBound 1 0 0 «W» := by
  intro hw
  apply SpanBound.liquid ..
  refine ⟨Unit, inferInstance, by simp, Function.const _ 1, k Raw.one «K» «S» |>.val,
    by simp, k J⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial G Function.const _ isIntegral_one (k LocalBound.unit _) hw

theorem mul : HasSpanBound x a b «W» → HasSpanBound y a' b' W' → (∀ r j s i, «W» r j → W' s i →
    r*s ≠ 0 → W'' M r s B j i) → HasSpanBound M x y B a a' B b b' W'' :=
  by
  intro hx hy hw
  by_cases e : x*y = 0
  exact e ▸ zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨V Raw.exists_ne F left_ne_zero_of_mul e choose⟩
  have : Nonempty s.X := ⟨V Raw.exists_ne F right_ne_zero_of_mul e choose⟩
  have : SpanBound F r.lay.prod s.lay G tmul r.val s.val ..
  obtain ⟨I, tI, hi, c, «w», e, g⟩ := W hx r.lay r.val rfl
  obtain ⟨«J», tJ, hj, c', w', e', g'⟩ := W hy s.lay s.val rfl
  refine ⟨I × «J», inferInstance, J, ν «p» c «p».1 * c' «p».2,
    ν «p» tmul F «w» «p».1 <| w' «p».2, ν x J, ν «p» J⟩
  rw [Fintype.card_prod, Nat.cast_mul, two_add]
  apply mul_le_mul hi hj
  positivity
  positivity
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp [ Finset.mul_sum, mul_mul_mul_comm]
  simpa [bits_prod, add_add_add_comm] using g _ |>.prod F g' _ hw
  exact this.liquid
end HasSpanBound
open Filter
variable {I} {«V» : I → WeightTest «K» «S»} {l}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem LocalExpansion.finite_mono : LocalExpansion L v a b «W» → (R r j r ≠ 0 → «W» r j →
    tail i l «V» i r j) → tail i l LocalExpansion L v a b <| «V» i :=
  by
  rintro ⟨hv, «u», hu, h⟩ ew
  choose «J» tJ hi «w» j e g using h
  filter_upwards [(by
    simpa only [eventually_all] using names t «k» hx ew _ _ hx
        <| g .. |>.2 hx: tail i l R t «k» X Raw.of L G «w» t «k» obj ≠ 0 → «V» ..)] with i gi
  use hv, «u», hu, ν t ⟨_, _, hi t, _, _, e t, ν «k» ⟨g .. |>.1, gi t «k»⟩⟩

theorem HasSpanBound.finite_mono {x } : HasSpanBound x a b «W» → (R r j r ≠ 0 → «W» r j →
    tail i l «V» i r j) → tail i l HasSpanBound x a b <| «V» i :=
  by
  intro h ew
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨«J», tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr ν j g j |>.finite_mono ew] with i gi
  exact SpanBound.liquid   ⟨«J», tJ, hi, c, y, e, gi⟩
variable {c A}

lemma count_union {I «Z»: Type} [Fintype I] [DecidableEq «Z»] («R»: I →
    Finset «Z»): Fintype.card I ≤
    T 2 ℝ ^a → (Q i V «R» i card ≤ T 2 ℝ ^b) → V Finset.univ.biUnion «R» card ≤ T 2 ℝ ^ B a b :=
  by
  intro hi small
  rw [two_add]
  apply ((by
    exact_mod_cast Finset.card_biUnion_le: V Finset.univ.biUnion «R» card
        ≤ S i T V «R» i card ℝ).trans <| Finset.sum_le_sum μ i _ small i).trans
  simpa using mul_le_mul_of_nonneg_right hi <| by positivity

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem LocalExpansion.exit : LocalExpansion L v a b «W» → Z b → Z c → a + B B b c F bits «X» < 0 →
    (R r j «W» r j → r ≠ 0 → Z j → r ∈ A) → Tests A c B w bits LocalIndex «K» b L v :=
  by
  rintro ⟨hv, «u», hu, h⟩ _ _ _ _
  choose I tI hi «w» j e g using h
  let U t := Finset.univ.filter ν i Z j t i ∧ X Raw.of L G «w» t i obj ≠ 0
  let «R» t := U t K image «w» t
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  refine count_union «R» F card_le_rpow_bits _ ν t le_trans J <| hi t
  exact_mod_cast Finset.card_image_le.trans V U t card_le_univ
  grind
  intro f hf hz
  have  := (hf · inferInstance |>.1)
  have eq t : S x f x * v x = S i S x f x * «w» t i x
  simpa  [e t, Finset.mul_sum] using Finset.sum_comm
  have hterm t i : S x f x * «w» t i x = 0 ∨ LocalBound t ..
  rcases lt_or_ge G j t i 0 with h|h
  right
  exact (g ..).1.mono p add_le_of_nonpos_right by exact_mod_cast h.le
  left
  by_cases hne : X Raw.of L G «w» t i obj = 0
  simp [show «w» t i = 0 from Raw.obj_zero.mp hne]
  exact hz _ <| Finset.mem_biUnion.mpr receipt t F Finset.mem_univ _ Finset.mem_image_of_mem _
      <| Finset.mem_filter.mpr
      receipt F Finset.mem_univ _ h hne
  apply exit_zero («u» · + B B b c   F bits «X») _ <| solid_dot this hv
  rw [tax_add, tax_const]
  linarith
  rintro (w'|σ)
  rw [eq _]
  apply finite_sum
  intro i
  rcases hterm F .inl w' i with h|h
  rw [h, map_zero]; positivity
  refine (finite_sum w'.val  ν x J).trans
    <| two_mono p le_add_of_nonneg_right by have := bits_nonneg «X»; positivity
  simp
  exact (mul_le_of_le_one_left F w'.val.abv.nonneg _ <| w'.val.abv_le_one
    mk _ this x).trans <| h x
  let : LocalIndex «K» := .inr σ
  change σ _ ≤ _
  rw [← InfinitePlace.norm_embedding_eq σ, eq this, map_sum]
  calc
    _ ≤ S _i 2^ bits «X» * M eK c eK F «u» this := by
      refine norm_sum_le .. K trans Finset.sum_le_sum μ i _ J
      rcases hterm .. with h|h
      rw [h, map_zero, norm_zero]
      positivity
      rw [map_sum]
      apply le_trans _ <| mul_le_mul_of_nonneg_right F card_le_rpow_bits «X»
        <| by positivity
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      refine norm_sum_le .. K trans Finset.sum_le_sum μ x _ J
      simp
      apply mul_le_mul (hf x inferInstance |>.2 σ.embedding) <| h.entry x
      positivity
      positivity
    _ ≤ T 2 ℝ ^b * M eK F bits «X» M eK c eK F «u» this := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right <| hi _
      positivity
    _ = _ := by rw [two_add, two_add, two_add]; ring

theorem SpanBound.exit : SpanBound L v a b «W» → Z b → Z c → a + b + c + 2 * bits «X» < 0 →
    (R r j «W» r j → r ≠ 0 → Z j → r ∈ A) → Tests A c B b B w bits LocalIndex «K» b L v :=
  by
  rintro ⟨I, tI, hi, d, y, e, g⟩ hb hc _ hw
  choose «R» small inA test using
    ν i g i |>.exit hb hc (by linarith  ) hw
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  exact count_union «R» hi small
  grind
  intro f hf hz
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [mul_left_comm .., ← Finset.mul_sum]
  rw [test i f hf _, mul_zero]
  exact μ z h hz z <| Finset.mem_biUnion.mpr receipt i F Finset.mem_univ _ h
end
variable {«K» «S» «X» Y : Type} [Field «K»] [NumberField «K»] [Places «K»] [Fintype «X»] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ)  := d * bits F Fin u n
theorem charge_nonneg d n : Z charge d n := mul_nonneg F Nat.cast_nonneg _ <| bits_nonneg _

theorem charge_add d e n : charge B d e n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge d n : T 2 ℝ ^ charge d n = ↑ u n ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast <| by norm_num, rpow_bits, Fintype.card_fin]
def act (d : «X» × Y → ℤ) (v : «X» → «K») (y : Y)  := S x v x * d (x, y)
variable {σ : InfinitePlace «K»}

omit [NumberField «K»] [Places «K»] [Fintype Y] in
theorem entry_act (d : «X» × Y → ℤ) v z y :
    z * σ.embedding W act d v y = S x z * σ.embedding F v x * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

omit [Fintype Y] in
theorem fits_act_fin {«w» }
    (d: «X» × Y → ℤ) {v: «X» → «K»} {a}: LocalBound F .inl «w» v a →
        LocalBound F .inl «w» G act d v a :=
  by
  intro h y
  apply finite_sum w.val
  intro x
  simp
  exact (mul_le_of_le_one_right F w.val.abv.nonneg _
    <| w.val.abv_le_one mk _ isIntegral_intCast _).trans <| h x

theorem fits_scaled {v : «X» → «K»} a g :
    LocalBound F .inr σ v B g a ↔
      S x ‖↑(T 2 ℝ ^(-a)) * σ.embedding F v x‖ ^ 2 ≤ eK g ^ 2 := by
  rw [LocalBound.arch_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [Real.rpow_neg <| by norm_num, inv_pow, inv_mul_le_iff₀ <| by positivity, two_add,
    mul_pow, mul_comm _]

variable {L : Layout «S» «X»} {«M» v } {z : Y → «K»}
  {«W» }

theorem liquid_power [Fintype «S»] [Nonempty «X»] : L.Res v «M» z → E d ∀ n a b «W»,
      Z b →
      (∀ r s j, Obj.Res r s → «W» r j → s ≠ 0 → «W» s j) →
      LocalExpansion F L.pow n G tpow v n a b «W» →
      HasSpanBound (X Raw.of «M» z obj ^ n)
        B a B w bits InfinitePlace «K» b B b G charge d n «W» := by
  intro res
  obtain ⟨m, hm, hz⟩ := Layout.res_iff .. |>.mp res
  use Fintype.card («X» × Y) + Fintype.card «X» * Fintype.card «S»
  intro n a b «W» hb stable h
  rw [←Raw.power_obj]
  obtain ⟨hv, «u», hu, h⟩ := h
  choose I tI hi «w» j eq g using h
  let := Σ σ , I <| .inr σ
  let wt (e : this)  := «u» F .inr e.1 + j _ e.2
  let f e x : ℂ := ↑(T 2 ℝ ^(-wt e)) * e.1.embedding W «w» _ e.2 x
  -- One decomposition works at all the archimedean places simultaneously.
  obtain ⟨«B», tB, hB, «p», d, em, h⟩ := benign_power hm n f
  let extra := bits (Fin n → Y) + B w bits InfinitePlace «K» b
  have : Z extra := add_nonneg F bits_nonneg _ <| add_nonneg F bits_nonneg _ hb
  apply SpanBound.liquid 
  refine ⟨«B», tB, J, «p», ν i act F d i <| tpow v n, ν y J, ν i J⟩
  apply le_trans _ p two_mono le_add_of_nonneg_left hb
  rw [two_charge]
  exact_mod_cast hB
  rw [tpow, tpi_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [act, Finset.mul_sum, tpi_apply]
  grind
  refine ⟨ν y IsIntegral.sum _ μ x _ hv x K mul isIntegral_intCast _,
    ν t extra + «u» t, J, ν t J⟩
  rw [tax_add, tax_const]
  linarith
  refine ⟨_, _, hi t K trans w two_mono le_add_of_nonneg_right Res charge_nonneg,
    ν «k» act F d i <| «w» t «k», j t, ν y J, ν «k» mk J ν hn J⟩
  simpa only [act, eq t, Finset.sum_mul] using Finset.sum_comm
  rw [add_assoc]
  cases t with
  | inl => exact fits_act_fin _ (g ..).1 K mono le_add_of_nonneg_left this
  | inr σ =>
    rw [fits_scaled]
    simp_rw [entry_act]
    apply le_trans _ <| (h i).2.trans (by
  apply le_trans _ <| le_self_pow₀ G Real.one_le_rpow (by norm_num) this <| by decide
  rw [two_add]
  apply mul_le_mul_of_nonneg <| card_le_rpow_bits _
  have little e  := by
    have := fits_scaled (σ:=e.1) F wt e 0 (v:=«w» _ e.2)
    rw [zero_add] at this
    exact this.mp (g ..).1
  apply (Finset.sum_le_sum μ e _ little e).trans
  simp
  rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum μ σ _ hi _
  positivity
  positivity)
    have e x : ↑(T 2 ℝ ^(-B F «u» _  Res j)) *
        σ.embedding _ = f ⟨σ, «k»⟩ x := rfl
    simp_rw [e]
    exact Finset.single_le_sum (f:= ν e S y ‖ S x f e x * d i (x, y)‖ ^ 2)
      (k k Finset.sum_nonneg k k sq_nonneg _)
      <| Finset.mem_univ _
  have : Obj.Res (Raw.of ..).obj X Raw.of _ G act _ G «w» t «k» obj :=
    Obj.res_obj.mpr <| Layout.res_iff .. |>.mpr
      receipt _ w (h i).1.hom Int.castRingHom «K» k rfl
  exact P stable _ this (g .. |>.2 <| this.ne hn) hn

/-! ### Bonds and their liquidity -/

universe «u»

/-- Prices on the working site set, with slopes. -/
structure WeightedPrices «K» «S» [Field «K»] (I : Type «u») where
  price : I → Price «K» «S»
  slope : I → ℝ
  nonneg : Q i Z slope i
variable {I : Type «u»}
variable («P» : WeightedPrices «K» «S» I)

/-- Price cut: allowable given a bill at each price. -/
def WeightedPrices.within (b : I → ℝ) : WeightTest «K» «S» :=
  μ x j Q i P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def PowerBound x a  (b : I → ℝ)  :=
  x ≠ 0 →
  ∃ («X» : Type) (_ : Fintype «X») (L : Layout ..) (v : «X» → «K»),
    Obj.Res X Raw.of L v obj x ∧
    E d Q n LocalExpansion F L.pow n G tpow v n M n a G charge d n
      <| P.within (n * b ·)
namespace PowerBound
variable {«P» : WeightedPrices «K» «S» I} {x y a a'} {b b' }

lemma mono : PowerBound «P» x a b → a ≤ a' → (Q i b i ≤ b' i) → PowerBound «P» x a' b' := by
  intro h _ hb hx
  obtain ⟨«X», tX, L, v, rel, d, g⟩ := h hx
  use «X», tX, L, v, rel, d, ν n g n |>.mono
    (by gcongr) le_rfl k k μ h i h i K trans mul_le_mul_of_nonneg_left F hb _ <| Nat.cast_nonneg _

lemma res : PowerBound «P» x a b → x.Res y → PowerBound «P» y a b := by
  intro h rel hy
  obtain ⟨«X», tX, L, v, r, g⟩ := h <| rel.ne hy
  exact ⟨«X», tX, L, v, r.trans rel, g⟩

theorem via_obj {α β} : X Raw.of L v obj = X Raw.of «M» z obj → X Raw.of L v obj ≠ 0 →
    LocalExpansion «M» z α β «W» → LocalExpansion L v α β «W» :=
  by
  intro eq ne h
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  exact (show v = z ∘ e from funext eq).symm ▸ h.comap e he

lemma mul : PowerBound «P» x a b → PowerBound «P» y a' b' → PowerBound «P» M x y B a a' ν i b i
    + b' i :=
  by
  intro hx hy hn
  obtain ⟨«X», tX, L, v, r, c, g⟩ := hx <| left_ne_zero_of_mul hn
  obtain ⟨Y, tY, «M», z, s, d, h⟩ := hy <| right_ne_zero_of_mul hn
  use «X» × Y, inferInstance, L.prod «M», tmul v z, r.mul s, c+d
  intro n
  rw [charge_add, mul_add]
  apply P via_obj <| g n |>.prod F h n ..
  change V (Raw.of .. K prod Raw.of ..).power n obj =
    (Raw.of .. |>.power n).obj * (Raw.of .. |>.power n).obj
  rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  change V (Raw.of .. K prod Raw.of ..).power n obj ≠ 0
  simpa  using pow_ne_zero _ <| r.mul s |>.ne hn
  intro x j y «k» hx hy _ i
  simp
  linarith  [hx i, hy i, P.price i |>.mul_le x y]

lemma of_fits : IntegralEntries v → (Q t LocalBound t v a) → PowerBound «P»
    X Raw.of L v obj a (P.price · X Raw.of L v obj) :=
  by
  intro hv g
  intro
  use «X», inferInstance, L, v, .refl _, 0
  intro n
  rw [charge, Nat.cast_zero, zero_mul]
  apply LocalExpansion.trivial F hv.pow _ ν t g t |>.pow _
  intro i
  simp
  change P.price i (Raw.of .. |>.power n).obj ≤ _
  simp

lemma one : PowerBound «P» 1 0 k 0 := by
  apply (of_fits
    G Function.const _ isIntegral_one k LocalBound.unit _).mono le_rfl
  intro i
  exact P.price i |>.one.le

lemma prod {«J» } t (x : «J» → Obj ..) (a : «J» → ℝ) (b : «J» → I → ℝ)
    (h : Local j t PowerBound «P» F x j F a j <| b j) :
    PowerBound «P» (∏ j ∈ t, x j) (fee j  t a j) (fee j  t b j ·) := by
  induction t using Finset.induction_on with
  | empty => simpa using one
  | insert j t hj ih =>
    simp  [Finset.prod_insert hj, Finset.sum_insert hj]
    exact h j Res Finset.mem_insert_self K mul ih μ _ hk h _ <| Finset.mem_insert_of_mem
      hk

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude x :
    E a ∀ {«T» } {«J» } («P» : WeightedPrices «K» «T» «J») (f : «S» → «T»),
      PowerBound «P» G Obj.map f x a (P.price · <| Obj.map f x) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  use a, μ «P» f J
  let := r.lay.map f
  have scale («w» : r.X → «K») (a : «K») : Raw.of this «w» |>.obj.Res (Raw.of this <| a • «w»).obj
  apply Obj.res_obj.mpr
  simpa  [Pi.smul_def, mul_comm] using Layout.res_mul «w» <| this.pure_const a
  exact of_fits  h ha |>.res (by simpa  [inv_smul_smul₀ hz] using scale (z • r.val) z⁻¹ : ) |>.mono
    le_rfl ν i P.price i K res scale ..

open Filter in
/-- One witness at finite cost and a positive power meeting a given rate. -/
lemma liquid [Finite «S»] (h : PowerBound «P» x a b) {ε } : OVal ε → (E e HasSpanBound x B a e e
    <| P.within b) ∧
    ∃ n : ℕ, OVal n ∧
      HasSpanBound (x^n) B M n a M ε n M ε n (P.within (n * b ·)) := by
  intro he
  by_cases hx : x = 0
  exact hx ▸ ⟨.intro 0 HasSpanBound.zero, 1, by decide, by simp; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite «S»
  let := bits F InfinitePlace «K»
  obtain ⟨d, g⟩ : E d Q n let := this + charge d n
    HasSpanBound (x^n) B M n a this this <| P.within (n * b ·)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨«X», tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty «X» := ⟨V Raw.exists_ne F rel.ne hx choose⟩
  obtain ⟨d, «p»⟩ := liquid_power <| Obj.res_obj.mp rel
  use c+d
  intro n
  rw [charge_add]
  apply («p» n _ _ _ Res charge_nonneg (fun _ _ _ rs hr _ i => add_le_add_left (P.price i |>.res rs)
    _ K trans hr i) <| g n).mono _ w le_add_of_nonneg_left bits_nonneg _ k k id
  linarith  [charge_nonneg d n]
  use mk _ by simpa using g 1
  obtain ⟨n, np, hn,
      cn⟩ := (eventually_gt_atTop 0 K and (tendsto_natCast_atTop_atTop («R»:=ℝ).eventually
    p eventually_ge_atTop this / cap ε 2).and <| by
      filter_upwards [eventually_poly_le d <| half_pos he] with n hn
      exact (Real.rpow_le_rpow_left_iff <| by norm_num).mp <| two_charge .. |>.le.trans hn).exists
  have : this + charge .. ≤ ε*n
  linarith  [V div_le_iff₀ F half_pos he mp hn]
  use n, np, g n |>.mono (by gcongr) this μ _ _ id
