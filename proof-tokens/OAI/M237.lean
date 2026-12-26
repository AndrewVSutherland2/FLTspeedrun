import OAI.M226
noncomputable section
section
open Classical
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Expansion.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Defect.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«K» «S» : Type}
def _root_.TensorPrice.Price.AtMost [Field «K»] («p» : TensorPrice.Price «K» «S») x b :=
    tail x → «p» x ≤ b
def _root_.TensorPrice.Price.AtMost.mono [Field «K»] {«p» : TensorPrice.Price «K» «S»} {x b b'} (h
    : p.AtMost x b) (le : b ≤ b') := ν hx h hx R le
variable {«X»} [NFld «K»] [TensorHeight.Places «K»] [Fintype «X»]
structure _root_.TensorPrice.Price.PriceDefect («p» : TensorPrice.Price «K» «S») where
  tile : TensorPrice.Obj «K» «S»
  live : tile ≠ 0
  tests : Finset _
  slope : ℝ
  nonneg : Z slope
  bond {«T»} {I : Type 1} f («P» : TensorHeight.WeightedPrices «K» «T» I) (scale err : FnR I) : (Q i
      Z scale i) → (Q i P.slope i = scale i * slope) → (Q i J Local x tests P.price i F f.objMap x ≤
      scale i * «p» x + err i) → «P».PowerBound G Function.objMap f tile J M 1 ν i scale i * C F «p»
      tile 20 + 2 * err i
variable [Finite «S»] {«p» : TensorPrice.Price «K» «S»}
def _root_.TensorHeight.cost_other {«L» : Layout «S» «X»} {v} e : p.AtMost V «L».rawOf C
    v e obj F «p» V «L».rawOf v obj → «p» V «L».rawOf e obj ≤ «p» V «L».rawOf v obj + p.width id :=
        ν h calc
    _ = «p» V «L».rawOf B v J M C v e obj := By.simp
    _ ≤ _ := by
      let localVal := v-e
      let := V «L».rawOf localVal obj
      refine (p.add_le «L» _ _ id <| By.simp).trans G add_le_add_left w le_rfl.max_le V p.res (by
    rw [show p L localVal from
      funext k mul_neg_one.infer1 |>.symm]
    exact Function.res_pull_mul _ «L».local_id eK «L».pure_const : TensorPrice.Obj.Res this _) trans
        J _
      by_cases n : this = 0
      rw [n, p.zero]
      exact p.nonneg _
      tauto
variable («K» «S» «p»)
def _root_.TensorPrice.Price.FiniteObstruction := ∀ {«X»} [Fintype «X»] «L» (v : «X» → «K»), v ≠ 0 →
  v.IntegralEntries → Q a Function.tensorHeightTax a < 0 → J OVal δ ¬ ∃ᶠ n : ℕ in Filter.atTop, Q t
  E e TensorHeight.LocalIndex.LocalBound t e M n F a t ∧ p.AtMost X Layout.rawOf F «L».pow n C F
  n.tpow v e obj M n C F «p» X Layout.rawOf «L» v obj δ
variable {«K» «S» «p»}
theorem _root_.TensorHeight.fence_of_no_discount (ng : TensorPrice.Price.PriceDefect «p» → False) :
    p.FiniteObstruction «K» «S» := by
  intro «X» tX «L» v hn hv a ha δ hd fail
  let mk b hb := hv.fits
  let mk m hm := (Set.finite_range ν t b - a t).bddAbove
  let mk «C» hc := exists_nat_gt <| Max.max m 0
  rw [max_lt_iff] at hc
  have fit t := V hb t mono (by linarith [hm mk t rfl,hc.1] : b ≤ a t + «C»)
  have large {c : ℝ} (hc : OVal c) a : ∀ᶠ n : ℕ in Filter.atTop, a ≤ n * c
  exact V tendsto_natCast_atTop_atTop.atTop_mul_const hc eventually <| Filter.eventually_ge_atTop a
  have hr  := hd.half_pos.div_pos hc.2
  let mk «M» hM := large hr B 20 ν F p.width id |>.exists
  let L n choose taxroom room := (fail.and_eventually p V w large neg_pos.mpr ha B «M» 3
      and large hd.half_pos B 20 F p.width id).exists
  have  := V «L».rawOf v power_obj n
  choose e he low using choose
  let «w» t (i : Bool) := if i then n.tpow v - e t else e t
  let j (i : Bool) : ℤ := if i then n*«C» else -«M»
  let o t i := X Layout.rawOf F «L».pow n G «w» t i obj
  let label : TensorPrice.Obj «K» «S» := (Function.rawLabel «K» id <| Fin 2).obj
  refine ng ⟨_, this.symm ▸ pow_ne_zero n <| hn.mt TensorPrice.Raw.obj_zero.mp, Insert.insert label
      w Finset.univ.image Function.uncurry o, _, hr.le, J⟩
  intro «T» I f «P» scale err nn sl test
  let lay := V «L».pow n map f
  have tax c («u» : TensorHeight.LocalIndex «K» → ℝ) : Function.tensorHeightTax (c * «u» ·) = c *
      «u».tensorHeightTax
  simp only [Function.tensorHeightTax, mul_left_comm.infer3, Finset.mul_sum.infer3.symm,
      mul_div_assoc]
  have hu : Function.tensorHeightTax (ν t n * a t + B «M» 2) ≤ -1
  rw [TensorHeight.tax_add, Real.tax_const, tax]
  linarith
  intro _
  use n.Fin → «X», inferInstance, lay, n.tpow v, .refl _, Fintype.card Bool, ν m
    ⟨k IsIntegral.prod.infer1 cap IsIntegral.prod.infer1 k receipt hv, _, by rw [tax]; gcongr, E t⟩
  have eq : n.tpow v = S i «w» t i
  simp [«w»]
  let q := «p» X Layout.rawOf F «L».pow n F n.tpow v obj
  have h i : TensorHeight.LocalIndex.LocalBound t G «w» t i (n * a t + B «M» 2 - 1 + j i) ∧
      TensorPrice.Price.AtMost «p» G o t i (q - 20 -
      p.width id - δ / 2 / «C» * j i)
  specialize he t
  cases i <;> simp [o,«w»,j,q]
  use he.mono <| by linarith
  intro
  apply X TensorHeight.cost_other F e t (by
    apply V low t mono
    rw [this, p.pow]
    nlinarith) trans
  linarith
  refine mk (J) V low t mono J
  rw [sub_eq_add_neg]
  have := TensorHeight.LocalIndex.LocalBound.pi (Y := n.Fin) k fit t
  have := he.neg.mono (by gcongr; simp : _ ≤ n * B F a t «C»)
  refine TensorHeight.LocalIndex.LocalBound.mono J (by grind : n * B F a t «C» + 1 ≤ _)
  simpa using TensorHeight.LocalIndex.LocalBound.sum («u» := fun i : Bool => if i then n.tpow v
      else -e
      t) (by simp_all [Nat.tpow,mul_add,nsmul_eq_mul])
  rw [this,p.pow,mul_left_comm.infer1, hc.2.ne'.div_mul_cancel₀ _]
  linarith
  let := Bool → Fin u m
  let wt (r : this)  := S i r i * j i
  let word (f : FnB m.Fin) := tpi («w» t <| f ·)
  refine receipt this inferInstance receipt (by rw [TensorHeight.two_charge]; simp [this]) (∑ f :
      {f // f.wordType = ·}, word f.val) receipt wt (ν x J) ν r J
  simp only [Tensor.tpi_apply, eq, Finset.sum_apply]
  exact Fintype.prod_sum.infer1 R Fintype.sum_fiberwise.infer2 |>.symm
  let localVal := {f // Function.wordType f = r}
  have wt_eq (f : localVal) : S i T w j f.val i ℝ = wt r
  simp only [Int.cast_sum.infer2.symm, Int.cast_inj, ← f.property]
  rw [← Fintype.sum_fiberwise f.val]
  simp only [Function.wordType,wt,Nat.card_eq_fintype_card,Finset.card_univ.symm,
      nsmul_eq_mul.infer2.symm,←
      Finset.sum_const]
  grind
  have hb : bits localVal ≤ m
  rcases isEmpty_or_nonempty localVal
  simp [bits]
  rw [Tensor.bits_le_iff]
  simpa  using
    Nat.cast_le (α := ℝ).mpr <| Fintype.card_subtype_le (Function.wordType · = r)
  constructor
  have each (f : localVal)  := by
    simpa  [Finset.sum_add_distrib, wt_eq f,
      nsmul_eq_mul]
      using TensorHeight.LocalIndex.LocalBound.pi ν i h F f.val i |>.1
  apply V TensorHeight.LocalIndex.LocalBound.sum each mono
  linarith
  intro hn «k»
  let b i := scale «k» * C q 20 + 2 * err «k» - V P.price «k» width f - P.slope «k» * j i
  have aux i : TensorPrice.Price.AtMost F P.price «k» G Function.objMap f G o t i F b i
  unfold b
  intro live
  have : V P.price «k» width f ≤ scale «k» * p.width id + _ := (P.price «k» |>.width_pull
      ..).symm.le.trans <| test «k» label <| Finset.mem_insert_self.infer2
  apply (test «k» G o t i w Finset.mem_insert_of_mem Finset.mem_image.mpr receipt fee t i eK
      Finset.mem_univ rfl).trans
  rw [sl]
  linarith [mul_le_mul_of_nonneg_left F J receipt h i (by grind) F nn «k»]
  have each (f : localVal)  := by
    have hp : TensorPrice.Price.AtMost F P.price «k» (TensorPrice.Raw.pi ν i lay.rawOf G «w» t F
        f.val i).obj S i b F f.val i
    simp only [TensorPrice.Raw.pi_obj]
    intro hn
    exact (P.price
        «k»).prod_le .. R Finset.sum_le_sum μ i hi aux _ <| Finset.prod_ne_zero_iff.mp hn i hi
    simpa [-TensorPrice.Raw.pi_obj, b, Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        nsmul_eq_mul] using hp
  simp only [ne_eq, TensorPrice.Raw.obj_zero,Layout.rawOf] at hn
  let mk i hi := Finset.exists_ne_zero_of_sum_ne_zero hn
  have := Nonempty.intro i
  let «p» := P.price «k»
  let mk z hz := p.summation F lay.pow m (ν i word (i : localVal).val) f p V lay.supp_pow m trans by
      rw [Layout.supp_map]; exact Set.image_subset_range.infer2
  have := hb.mul_le_mul_of_nonneg_left F p.width_nonneg f
  by_cases h : X Layout.rawOf F lay.pow m F word z.val obj = 0
  rw [h, p.zero] at hz
  linarith [p.nonneg _ R each i G mt TensorPrice.Raw.obj_zero.mp hi.2]
  linarith [each z h]
end
open Classical Pointwise
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/UniformBounds.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Plane.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Comparison.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Amplification.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Existence.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«M» : Type*} [CommMonoid «M»] («w» : «M» →* Multiplicative ℤ) (P₁ : Submonoid «M»)
def _root_.MonoidHom.tensorHeightCut : Submonoid «M» where
  carrier := {x ∈ P₁ | Z Multiplicative.toAdd F «w» x}
  one_mem' := By.simp
  mul_mem' := by
    intro x y ⟨hx, h⟩ mk hy «k»
    use P₁.mul_mem hx hy
    simpa using h.add_nonneg «k»
variable {a₁ «K» «S» P₁} [Field «K»] {I}
theorem _root_.MonoidHom.fg_cut : P₁.FG → X MonoidHom.tensorHeightCut «w» P₁ FG := by
  rintro ⟨s, rfl⟩
  let «G» := Multiplicative <| Option s → ℕ
  have : WellQuasiOrderedLE «G» := inferInstanceAs p WellQuasiOrderedLE Option s → ℕ
  let eval : «G» →* «M» := {
      toFun := (∏ a : s, a ^ Multiplicative.toAdd ·  a)
      map_one' := By.simp
      map_mul' := by
        intro x y
        rw [Finset.prod_mul_distrib.symm]
        exact rfl.prod_congr cap pow_add.infer3}
  let : «G» →* Multiplicative ℤ := {
      toFun := (Multiplicative.ofAdd <|  · Option.none)
      map_one' := rfl
      map_mul' := By.tauto}
  suffices «w».tensorHeightCut F Submonoid.closure s =
      Submonoid.map eval F V w.comp eval eqLocusM this by
    simpa [this] using Submonoid.fg_eqLocusM.infer2 |>.map _
  ext x
  constructor
  intro mk hx hw
  let receipt n _ hn := Submonoid.mem_closure_finset.mp hx
  let mk a ha := Int.eq_ofNat_of_zero_le hw
  let v : «G» :=  ν i i.elim a (n ·)
  have : eval v = x := s.prod_attach _ R hn
  refine receipt v J this
  change  _ = Multiplicative.ofAdd T a ℤ
  simp [this, ← ha]
  rintro ⟨v, hv, rfl⟩
  use Submonoid.prod_mem _ Local a a.property.subset_closure.pow_mem _
  exact hv ▸ Int.natCast_nonneg _
structure _root_.Function.Batch («P» : «M» → Set a₁ → FnP ℝ) where
  mono {x s t b c} : «P» x s b → s ⊆ t → b ≤ c → «P» x t c
  one : «P» 1 ∅ 0
  mul {s x y b c} : «P» x s b → «P» y s c → «P» M x y s B b c
abbrev _root_.TensorHeight.GradedTensor «K» «S» [Field «K»] := (Multiplicative ℕ × TensorPrice.Obj
    «K» «S») × Multiplicative ℤ
abbrev _root_.Nat.issue : ℕ → TensorPrice.Obj «K» «S» → ℤ → TensorHeight.GradedTensor «K» «S» :=
    names n x j fee fee F Multiplicative.ofAdd n x F Multiplicative.ofAdd j
section
variable («P» : TensorHeight.WeightedPrices «K» «S» I) (b : FnR I)
local notation "μ" => TensorHeight.GradedTensor «K» «S»
def _root_.TensorHeight.WeightedPrices.bank : Submonoid μ where
  carrier := {t | P.within (Multiplicative.toAdd t.1.1 * b ·) t.1.2 F Multiplicative.toAdd t.2 ∧ R
      (K Multiplicative.toAdd t.1.1) G t.1.2}
  one_mem' := by
    refine ⟨E i, k rfl⟩
    simp
  mul_mem' := by
    intro ⟨mk n x, j⟩ ⟨mk m y, «k»⟩ ⟨h, hx⟩ mk g hy
    constructor
    intro i
    simp
    linarith [h i, g i, P.price i |>.mul_le x y]
    simp_all
def _root_.Nat.issues : Submonoid μ → ℕ → TensorHeight.WeightTest «K» «S»:= fun «M» n x j =>
    n.issue x j ∈
  «M»
def _root_.TensorHeight.WeightedPrices.tensorHeightReserve (s : Set μ) := Submonoid.closure <| s
    ∩ P.bank b
variable [NumberField «K»] [TensorHeight.Places «K»]
def _root_.TensorHeight.WeightedPrices.Cashable a δ (t : Multiplicative ℕ × TensorPrice.Obj «K»
    «S») s c :=
  let := Multiplicative.toAdd t.1
  t.2.HasSpanBound B M this a B M this δ c B M this δ c p this.issues «P».tensorHeightReserve b s
lemma _root_.TensorHeight.WeightedPrices.tensorHeightBatch a δ : Function.Batch W «P».Cashable b a
    δ where
  mono h hs le := by
    apply P h.mono J P hx hx.closure_mono eK hs.inter_subset_inter_left
    gcongr
    gcongr
  one := by
    simp [TensorHeight.WeightedPrices.Cashable]
    apply Layout.SpanBound.liquid ..
    refine ⟨Unit, inferInstance, by
        simp, Function.const _ 1, X TensorPrice.Raw.one «K» «S» val, By.simp, k J⟩
    rw [Tensor.bits_subsingleton, add_zero]
    exact TensorHeight.WeightTest.LocalExpansion.trivial F eK Function.const isIntegral_one J k eK
        TensorHeight.LocalIndex.LocalBound.unit Submonoid.one_mem.infer1
  mul := by
    rintro _ ⟨_,x⟩ ⟨_,y⟩ _ _ hx hy
    simp [TensorHeight.WeightedPrices.Cashable, add_mul]
    rw [add_add_add_comm M _ δ, add_add_add_comm.infer1]
    by_cases e : x*y = 0
    exact e ▸ TensorPrice.Obj.HasSpanBound.zero
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    let := Fintype.ofFinite r.X
    let := Fintype.ofFinite s.X
    have : Nonempty r.X := ⟨V TensorPrice.Raw.exists_ne e.left_ne_zero_of_mul choose⟩
    have : Nonempty s.X := ⟨V TensorPrice.Raw.exists_ne e.right_ne_zero_of_mul choose⟩
    apply Layout.SpanBound.liquid ..
    let receipt I tI receipt hi c receipt «w» e g := hx r.lay r.val rfl
    let receipt «J» tJ receipt hj c' receipt w' e' g' := hy s.lay s.val rfl
    refine ⟨I × «J», inferInstance, J, ν «p» c «p».1 * c' «p».2, ν «p» Function.tensorTmul F «w»
        «p».1 F w' «p».2, E x, E «p»⟩
    rw [Fintype.card_prod, Nat.cast_mul, TensorHeight.two_add]
    gcongr
    rw [Tensor.tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum, mul_mul_mul_comm]
    simpa [Tensor.bits_prod, add_add_add_comm] using g _ |>.prod eK g' cap cap μ hr hs k
        Submonoid.mul_mem _ hr hs
variable {«P»}
theorem _root_.Set.Finite.tensorHeightStock {b : FnR I} {δ} [Finite «S»] {A : TensorPrice.Alpha
    ..} (hf : A.Finite) (hb : R n x fee n x ∈ A → «P».PowerBound x M n a₁ ν i n * b i) : OVal δ → E
    «M» M.FG ∧ «M» ≤ P.bank b ∧ E c Q n J Local x F A.Words n x.HasSpanBound B M n a₁ B M n δ c B M
        n
    δ c F n.issues «M» := by
  intros
  have cash {n : ℕ} {x e c} : OVal n → x.HasSpanBound B M n a₁ e e F P.within (n * b ·) → e ≤ n*δ +
      c → E s s.Finite ∧ «P».Cashable b a₁ δ fee F Multiplicative.ofAdd n x s c
  intro hn h le
  suffices key : ∀ᶠ s : Finset (μ) in Filter.atTop,
      x.HasSpanBound B M n a₁ e e F n.issues G «P».tensorHeightReserve b s by
    let mk s hs := key.exists
    exact receipt s s.finite_toSet hs.mono eK le.add_le_add_right le cap id
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  let receipt «J» tJ receipt hi c receipt y e g := h r.lay r.val rfl
  refine (Filter.eventually_all.mpr ν j J).mono μ i gi Layout.SpanBound.liquid receipt «J» tJ
      receipt hi c receipt y e gi
  let L hv «u» hu h := g j
  choose I tI hi «w» m eq g using h
  filter_upwards [Filter.eventually_all.mpr ν t Filter.eventually_all.mpr ν i
    Filter.eventually_finset_mem_atTop G n.issue V r.lay.rawOf G «w» t i obj G m t i] with s hs
  use hv, «u», hu, ν t receipt _ _ receipt (hi t) _ receipt _ (eq t) ν i ⟨g .. |>.1, ν hx
      Submonoid.subset_closure receipt G hs t i F (g t i).2 hx J V hn.ne' elim⟩
  have «B» := «P».tensorHeightBatch b a₁ δ
  have : A.generators.Finite := hf.inter_of_left _ |>.image _
  have g : J Local x A.generators E s s.Finite ∧ E c Q n «P».Cashable b a₁ δ J G x n s c
  rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
  change OVal n at hn
  by_cases hz : x = 0
  use ∅, Set.finite_empty, 0
  rintro (_|m)
  simpa using B.one
  simp [TensorHeight.WeightedPrices.Cashable,hz,TensorPrice.Obj.HasSpanBound.zero]
  let ε := n*δ
  have he : OVal ε := By.positivity
  let := Fintype.ofFinite «S»
  let := bits F NumberField.InfinitePlace «K»
  obtain ⟨d, g⟩ : E d Q j let := this + Nat.tensorHeightCharge d j
    TensorPrice.Obj.HasSpanBound J G x j B M j M n a₁ this this <| P.within (j * (n*b ·) ·)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  let receipt «X» tX receipt «L» v receipt rel c g := hb n _ hx hz
  have : Nonempty «X» := ⟨V TensorPrice.Raw.exists_ne F rel.ne hz choose⟩
  let receipt m hm hz := Res Layout.res_iff F TensorPrice.Obj.res_obj.mp rel
  let dg := Fintype.card («X» × r.X) + Fintype.card «X» * Fintype.card «S»
  use c+dg
  intro n
  let b := c.tensorHeightCharge n
  have hb := c.tensorHeightCharge_nonneg n
  have := dg.tensorHeightCharge_nonneg n
  have hn := Tensor.bits_nonneg F NumberField.InfinitePlace «K»
  rw [Nat.tensorHeightCharge,Nat.cast_add,add_mul, ← Nat.tensorHeightCharge, ←
      Nat.tensorHeightCharge, TensorPrice.Raw.power_obj.infer2.symm]
  let L hv «u» hu h := g n
  choose I tI hi «w» j eq g using h
  let := Σ σ , I <| .inr σ
  let wt (e : this) := «u» F .inr e.1 + j _ e.2
  let f e x : ℂ := ↑J G T 2 ℝ L F wt e * e.1.embedding G eK «w» e.2 x
  let receipt «B» tB receipt hB rr mk mask receipt hmask hpur hzmask := hm.mask_pow n
  let fg b (z : this × R n.Fin r.X) x := (f z.1 x * mask b J tail j x z.2 j)
  choose c d hc h using J w eK (by
    rw [pow_mul]
    let «L» := «L».pow n
    let m := u n ^ Fintype.card «X»
    have h : Fintype.card (n.Fin → «X») < J B m
    unfold m
    simp
    refine lt_of_le_of_lt eK Nat.lt_two_pow_self.le.pow_le_pow_left J
    rw [pow_mul.infer3.symm]
    apply Nat.pow_lt_pow_right By.decide
    rw [add_comm n]
    have := one_add_mul_le_pow_of_sq_nonneg (a:=n) Res Nat.zero_le Res Nat.zero_le Res Nat.zero_le
        F Fintype.card «X»
    simp at this
    omega
    exact (TensorHeight.tint_pi _ ν s by
      intro I _ f
      let L c d hc this := m.tintMask f Finset.univ w h.lt_of_le_of_lt w
          Fintype.card_le_of_surjective «L».coord s Quotient.mk_surjective
      use c, d
      constructor
      simpa using hc
      exact ν j mk X Layout.at_atom s _ pure this j).pull «L».legEquiv F Layout.local_pi J V
          «L».at_coord
          local_atom : Layout.SignExpansion F «L».pow n <| u
            n ^ (Fintype.card «X» * Fintype.card «S»)) fg
  let U := «B» × Fin J G u n (Fintype.card «X» * Fintype.card «S»)
  let D (a₁ : U) (z : _ × R n.Fin r.X) := d a₁.1 a₁.2 z.1 * mask a₁.1 J tail j z.1 z.2 j
  let «p» (a₁ : U) := rr a₁.1 * c a₁.1 a₁.2
  have em x y : ∏ j, m (x j, y j) = S b «p» b * D b fee x y
  rw [Fintype.sum_prod_type]
  refine hmask _ R rfl.sum_congr Local b J
  have := congrArg (Int.cast : ℤ → «K») G hc b x
  push_cast at this
  rw [← mul_one <| rr b,← this,Finset.mul_sum,Finset.sum_mul]
  grind
  let extra := bits (n.Fin → r.X) + B w bits NumberField.InfinitePlace «K» b
  have : Z extra := add_nonneg Tensor.bits_nonneg.infer1 By.positivity
  apply Layout.SpanBound.liquid
  refine ⟨U, inferInstance, J, «p», ν i Function.tensorHeightAct F D i F n.tpow v, E y, E i⟩
  apply le_trans _ w LE.le.two_mono hb.le_add_of_nonneg_left.le_trans hn.le_add_of_nonneg_left
  rw [TensorHeight.two_charge]
  norm_cast
  simpa [U,dg,pow_add] using hB
  rw [Nat.tpow, Tensor.tpi_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, em, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Function.tensorHeightAct, Finset.mul_sum, Tensor.tpi_apply]
  grind
  refine ⟨ν y IsIntegral.sum _ Local x hv x K mul isIntegral_intCast _, ν t extra + «u» t, J, E t⟩
  rw [TensorHeight.tax_add, Real.tax_const]
  linarith
  refine ⟨_, _, hi t R LE.le.two_mono By.linarith, names «k» w Function.tensorHeightAct D i F «w» t,
      j t, E y, ν «k» mk ?_ E hn⟩
  simpa only [Function.tensorHeightAct, eq t, Finset.sum_mul] using Finset.sum_comm
  rw [add_assoc]
  cases t
  rename_i l
  intro y
  apply l.val.finite_sum
  intro x
  simp
  exact (mul_le_of_le_one_right eK l.val.abv.nonneg F l.val.abv_le_one V eK isIntegral_intCast R J
      mk w g .inl l «k» x R this.le_add_of_nonneg_left.two_mono)
  rename_i σ
  rw [TensorHeight.fits_scaled]
  simp only [Function.tensorHeightAct, map_sum, map_mul, map_intCast, mul_assoc.infer3.symm,
      Finset.mul_sum]
  let qr e := S y ‖ S x f e x * D i fee x y‖ ^ 2
  change qr ⟨σ,«k»⟩ ≤ _
  refine le_trans G Finset.single_le_sum (J) Finset.mem_univ.infer1 J
  intros
  unfold qr
  positivity
  unfold qr
  simp_rw [D,Int.cast_mul, mul_left_comm Res f]
  have hh := h i.1 i.2 |>.2
  simp [Fintype.sum_prod_type] at hh
  apply hh.trans
  refine le_trans (b:= Fintype.card (n.Fin → r.X) * S i S x ‖f i x‖ ^ 2) J J
  rw [nsmul_eq_mul.infer2.symm, ← Finset.card_univ (α:=n.Fin → r.X), Finset.sum_const.infer1.symm,
      Finset.sum_comm]
  gcongr with y z x
  rcases hzmask i.1 J tail j x y j with e|e <;> simp [fg, e]
  apply le_trans _ F w le_self_pow₀ one_le_two.one_le_rpow this By.decide
  rw [TensorHeight.two_add]
  apply mul_le_mul_of_nonneg eK Tensor.card_le_rpow_bits
  have little e := by
   have := TensorHeight.fits_scaled (σ:=e.1) F wt e 0 (v:=«w» _ e.2)
   rw [zero_add] at this
   exact this.mp (g ..).1
  apply (Finset.sum_le_sum Local e little e).trans
  simp
  rw [Fintype.card_sigma, Nat.cast_sum, TensorHeight.two_add, Tensor.rpow_bits,
   Finset.card_univ.symm, nsmul_eq_mul.infer2.symm, Finset.sum_const.infer1.symm]
  exact Finset.sum_le_sum Local σ hi _
  positivity
  positivity
  have : V V «L».pow n prod F r.lay.pow n Pure F D i := h .. |>.1.pull eK V «L».pow n local_fst
      |>.mul F V hpur i.1 pull ν s cap μ e j mk F e.1 j e.2 j
  have : TensorPrice.Obj.Res (Layout.rawOf ..).obj X Layout.rawOf _ G Function.tensorHeightAct _ G
      «w» t «k» obj := TensorPrice.Obj.res_obj.mpr <| Layout.res_iff .. |>.mpr
      receipt _ w this.hom Int.castRingHom «K» k rfl
  exact ν i add_le_add_left F V P.price i res this _ R g .. |>.2 F this.ne hn i
  let c := this + d.tensorHeightCharge 1
  have ht := g 1
  simp at ht
  let receipt s fs t := cash hn ht he.le.le_add_of_nonneg_left
  obtain ⟨m, hm, hr,
      cn⟩ := (Filter.eventually_gt_atTop 0 K and (tendsto_natCast_atTop_atTop («R»:=ℝ).eventually
    p Filter.eventually_ge_atTop this / J C ε 2).and <| by
      filter_upwards [Nat.eventually_poly_le d he.half_pos] with n hn
      exact Real.rpow_le_rpow_left_iff By.norm_num |>.mp <| TensorHeight.two_charge .. |>.le.trans
          hn).exists
  have := g m
  simp [← mul_assoc.infer1, ← Nat.cast_mul] at this
  let receipt «u» fu «k» := cash G Nat.mul_pos hm hn this (c:=0) <| by
    rw [Nat.cast_mul]
    dsimp [ε] at hr cn
    linarith [he.half_pos.div_le_iff₀.mp hr]
  have aux {x s e} (hx : «P».Cashable b a₁ δ x s e) (n : ℕ) : «P».Cashable b a₁ δ J G x n s M n e
  induction n
  simpa using B.mono B.one s.empty_subset le_rfl
  rename_i ih
  simpa [pow_succ, add_mul] using B.mul ih hx
  refine L _ F fs.union fu M m c (E j)
  rw [← j.mod_add_div m, pow_add, pow_mul]
  apply B.mono G B.mul G aux W B.mono t Set.subset_union_left le_rfl _ G aux W B.mono «k»
      Set.subset_union_right le_rfl _ Set.Subset.rfl
  simp
  gcongr
  exact add_nonneg Tensor.bits_nonneg.infer1 eK d.tensorHeightCharge_nonneg
  exact_mod_cast V j.mod_lt hm le
  obtain ⟨s,fs,c,g⟩ : E s s.Finite ∧ E c J Local x A.generators.closure «P».Cashable b a₁ δ x s c
  generalize A.generators = U at g this ⊢
  induction U,this using Set.Finite.induction_on
  simp
  use ∅, Set.finite_empty, 0, B.one
  rename_i x _ _ _ ih
  let L «u» hu b «p» := g x Set.mem_insert.infer2
  let L v hv c q := ih μ y hy g y G Set.mem_insert_of_mem _ hy
  use «u» ∪ v, hu.union hv, b+c
  simp only [Set.singleton_union.symm, Submonoid.closure_union, Submonoid.forall_mem_sup,
      Submonoid.mem_closure_singleton]
  rintro _ ⟨n,rfl⟩ z hz
  exact B.mul W B.mono eK «p» Set.subset_union_left le_rfl W B.mono G q _ hz Set.subset_union_right
      le_rfl
  refine ⟨TensorHeight.WeightedPrices.tensorHeightReserve .., J, Submonoid.closure_le.mpr
    Set.inter_subset_right, c, μ n x g _⟩
  use V fs.inter_of_left F P.bank b toFinset
  simp
  rfl
def _root_.TensorHeight.WeightedPrices.UniformBound («P» : TensorHeight.WeightedPrices «K» «S»
    a₁) (U : Set <| TensorPrice.Obj «K» «S») a b := J Local x U «P».PowerBound x a b
end
section
variable [NumberField «K»] [TensorHeight.Places «K»] {«P» : TensorHeight.WeightedPrices «K» «S»
    I} {U «V» a a'} {b b' : FnR I} (h : «P».UniformBound U a b)
include h
lemma _root_.TensorHeight.WeightedPrices.UniformBound.mul : «P».UniformBound «V» a' b' →
    «P».UniformBound M U «V» B a a' ν i b i + b' i := by
  rintro «k» _ ⟨x, hx, y, hy, rfl⟩
  exact h _ hx K mul «k» _ hy
lemma _root_.TensorHeight.WeightedPrices.UniformBound.pow (n : ℕ) : «P».UniformBound J G U n M n a
    (n * b ·) := by
  induction n
  simp
  rintro _ rfl
  exact TensorHeight.WeightedPrices.PowerBound.one
  rename_i ih
  simpa [pow_succ, add_mul] using ih.mul h
end
local notation "names" => TensorPrice.Price «K» «S»
section
variable [NumberField «K»] [TensorHeight.Places «K»] (D Y : TensorPrice.Menu «K» «S»)
def _root_.TensorHeight.PriceComparison (lo hi : names → ℝ) := Q a ∃ («J»: ℕ) (_: OVal «J») («T»:
    Type)
  (_: Finite «T») (i: «S» → «T») (_: i.Injective) («P» : TensorHeight.WeightedPrices ..) (_ : Q «p»
  V P.price «p» pull i = «p»), ∃ U : TensorPrice.Menu .., «P».UniformBound U M «J» a («J» * hi ·) ∧
  ∀ q : TensorPrice.Price .., «J» * lo F q.pull i ≤ q.pay U
def _root_.TensorPrice.Menu.Finance := TensorHeight.PriceComparison (·.pay D) ν «p» p.pay Y
universe «u»
variable {D Y}
lemma _root_.TensorPrice.Menu.Finance.credit s (h : TensorHeight.PriceComparison (ν «p» p.pay D -
    p.pay s) ν «p» p.pay Y - p.pay s) : D.Finance Y := by
  have g x : E a ∀ {«T»} {«J»} («P» : TensorHeight.WeightedPrices «K» «T» «J») (f : «S» → «T»),
    «P».PowerBound F f.objMap x a (P.price · <| f.objMap x)
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    w nonZeroDivisors NumberField.RingOfIntegers «K» r.val
  let z := Algebra.algebraMap _ «K» b.val
  have hz : tail z := by simp [z]
  have h : Function.IntegralEntries <| z • r.val
  intro x
  rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def.infer2.symm]
  obtain ⟨y,hy⟩ := h x
  exact hy ▸ y.property
  let mk a ha := h.fits
  use a, μ «P» f J
  let := r.lay.map f
  have scale («w» : r.X → «K») (a : «K») : this.rawOf «w» |>.obj.Res V this.rawOf (a • «w») obj
  apply TensorPrice.Obj.res_obj.mpr
  simpa [Pi.smul_def, mul_comm] using «w».res_pull_mul this.local_id F this.pure_const a
  exact V V h.of_fits ha res (by simpa [hz.inv_smul_smul₀] using scale (z • r.val) z⁻¹ :) mono
      le_rfl ν i V P.price i res Res scale
  choose mass l using fun x : s => g x.val
  let mk y hy := Finite.exists_max mass
  intro a
  let receipt «J» hj receipt «T» ft receipt i hi receipt «P» ext receipt U fund low := h <| a-mass y
  have : «P».UniformBound F i.menuMap s F mass y ν «p» P.price «p» |>.pull i |>.pay s
  rintro _ ⟨x,hx,rfl⟩
  exact l ⟨x,hx⟩ «P» i |>.mono eK hy ν «p» P.price «p» |>.pull i |>.le_pay hx
  refine receipt «J» hj receipt «T» ft receipt i hi receipt «P» ext receipt (i.menuMap s^«J» * U) (μ
      x hx this.pow «J» |>.mul fund x hx |>.mono By.linarith J) ν q J
  grind
  rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
  grind
lemma _root_.TensorPrice.Menu.Finance.tx (h : ∀ {«T»} [Finite «T»] [Nonempty «T»] (f : «S» → «T»),
    TensorPrice.Menu.Finance F f.menuMap D F f.menuMap Y) :
    Set.AsymptoticOrder T D F Set G TensorPrice.Obj «K» «S» Y := by
  intro «T» ft nt f m x hx s z rel
  rcases m.eq_zero_or_pos with rfl | pos
  exact TensorPrice.Obj.AsymptoticSpan.res receipt _ G Set.mul_mem_mul eK Set.mem_singleton hx rel
  by_cases hz : z = 0
  simp [hz, TensorPrice.Obj.AsymptoticSpan.zero]
  let := Not.menuSingle s w left_ne_zero_of_mul rel.ne hz
  let Y := this * f.menuMap Y ^ m
  have h : TensorPrice.Menu.Finance (this * f.menuMap D ^ m) Y
  apply TensorPrice.Menu.Finance.credit this
  simp [Y]
  intro a
  let receipt «J» hj receipt «T» ft receipt i hi receipt «P» ext receipt U fund low := h f J C a m
  refine receipt «J» hj receipt «T» ft receipt i hi receipt «P» ext receipt (U^m) (μ x hx fund.pow
      m x hx |>.mono J J) ν q J
  rw [mul_left_comm, mul_div_cancel₀ _ By.positivity]
  simp [mul_left_comm]
  simp_all [mul_left_comm]
  obtain ⟨r, rfl⟩ := z.exists_rep
  rw [TensorPrice.buy_iff]
  apply one_pos.rate_splice Y.live.complete
  intro c hc ε he
  let a := -B B J C ε 2 c M 2 F bits r.X
  let receipt «J» hj receipt «T» ft receipt i hi receipt «P» ext receipt U fund low := h a
  have := Nonempty.map i inferInstance
  have : TensorPrice.Obj.AsymptoticSpan (i.objMap r.obj^«J») U
  apply TensorPrice.buy_of_prices.infer2 U.finite U.live
  intro q
  let L y hy _ eq := q.pay_achieve U
  use y, hy, le_trans J <| low q R eq.le
  rw [q.pow]
  gcongr
  exact V V q.pull i res rel trans p V q.pull i le_pay Set.mul_mem_mul rfl hx
  let mk g hg := hi.hasLeftInverse
  let L D fd hd tickets := this M c «J» M J C ε 2 «J» By.positivity
  have hb : R n y (n, y) ∈ «J».tensorPricePad D → TensorHeight.WeightedPrices.PowerBound «P» y M
      n a (n * (·.pay Y) ·)
  intro n y receipt J L m z hz e
  let mk rfl rfl := e.inj
  let receipt «w» hw rel := hd hz
  simpa [mul_comm, mul_left_comm, mul_assoc] using fund.pow m «w» hw |>.res rel
  have : V «J».tensorPricePad D Finite := fd.image _
  have eps : OVal ε/8
  positivity
  let receipt «M» fg receipt ok d stock := this.tensorHeightStock hb eps
  let : TensorHeight.GradedTensor «K» «T» →* _ := MonoidHom.snd ..
  let mk s hs := this.fg_cut fg
  let «B» : TensorPrice.Alpha .. := (ν t fee F Multiplicative.toAdd t.1.1 t.1.2) '' T s F Set G
      TensorHeight.GradedTensor «K» «T»
  have good t ht : t ∈ P.bank (·.pay Y) ∧ Z Multiplicative.toAdd t.2
  have : t ∈ MonoidHom.tensorHeightCut ..
  exact hs ▸ Submonoid.subset_closure ht
  use ok this.1, this.2
  have fb : B.Finite := s.finite_toSet.image _
  have all t (ht : t ∈ this.tensorHeightCut «M») : t.1.2 ∈ «B».Words F Multiplicative.toAdd t.1.1
  rw [← hs] at ht
  induction ht using Submonoid.closure_induction
  rename_i t ht
  rcases Nat.eq_zero_or_pos _ with hz | hp
  exact (good t ht).1.2 hz ▸ hz ▸ TensorPrice.word_one
  exact hp.word_single By.tauto
  exact TensorPrice.word_one
  rename_i this «k»
  exact this.word_mul «k»
  have large x : ∀ᶠ n : ℕ in Filter.atTop, x < n * X ε 8 :=
    tendsto_natCast_atTop_atTop.atTop_mul_const eps K eventually Filter.eventually_gt_atTop _
  let r := r.map i
  use «J», hj, B.pre i, fb.finite_pre hg
  constructor
  intro m y hy hm
  refine LT.lt.padded J hm |>.mono Set.Subset.rfl he.le
  apply TensorPrice.buy_of_prices.infer2 F Y.finite.finite_pow m <| Y.live.pow m
  intro «p»
  let L z hz _ eq := p.pay_achieve Y
  refine receipt J G z m hz.pow_mem_pow (congrArg (· y) F ext «p» |>.symm.trans_le J)
  obtain ⟨t,ht,e⟩ := hy
  obtain ⟨⟨this,_⟩,pos⟩ := good t ht
  obtain ⟨rfl,eqn⟩ := e.inj
  change _ = i.objMap y at eqn
  rw [TensorPrice.Price.pull_apply,p.pow, ← eq, ← eqn]
  exact le_trans F le_add_of_nonneg_right G mul_nonneg eK P.nonneg By.positivity F this «p»
  have := Filter.tendsto_id.tendsto_atTop_mono J F Nat.le_mul_of_pos_left hj
  filter_upwards [tickets, this.eventually tail large d, this.eventually p large d + bits F
      TensorHeight.LocalIndex «K»] with n t h1 h2
  apply Real.DualBound.word_unmap hg
  have t := t.mono hj.words_pad le_rfl le_rfl
  simp only [one_mul, map_pow, pow_mul.infer3.symm, mul_assoc, Nat.cast_mul.infer2.symm] at t ⊢
  generalize «J» * n = n at *
  let := Fintype.ofFinite r.X
  erw [← r.power_obj] at t ⊢
  apply Set.Tests.ticket
  rw [← add_halves ε,add_mul]
  apply P t _ rfl |>.trans
  intro this hw
  classical
  let receipt I tI receipt hi c' receipt y e g := stock n _ hw _ this rfl
  choose «R» small inA test using ν i g i |>.exit (A:=«B».Words n) By.linarith F hc.le.mul_nonneg
      n.cast_nonneg (by
        rw [Tensor.bits_fun, Nat.card_fin]
        unfold a
        linarith [Tensor.bits_nonneg <|
            TensorHeight.LocalIndex «K»]) (fun x j h _ hj => all W Nat.issue n x j mk h hj)
  refine ⟨Finset.univ.biUnion «R», J, J, J⟩
  refine le_trans J <| (Finset.sum_le_sum (s:=Finset.univ) Local i small i).trans J
  exact_mod_cast Finset.card_biUnion_le
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  apply le_trans <| mul_le_mul_of_nonneg_right hi By.positivity
  rw [TensorHeight.two_add.infer2.symm]
  apply LE.le.two_mono
  linarith [Tensor.bits_nonneg <| TensorHeight.LocalIndex «K»]
  grind
  intro f hf hz
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [mul_left_comm.infer3, Finset.mul_sum.infer3.symm]
  rw [test i f hf _, MulZeroClass.mul_zero]
  exact μ z h hz z <| Finset.mem_biUnion.mpr By.tauto
end
theorem _root_.TensorPrice.Price.tensorHeightPenalty «p» base (pos : OVal p.pay base) {«R»}
    (compact : IsCompact «R») (norm : J Local q «R» q.pay base = p.pay base) (away : «p» ∉ «R») {f
        : TensorPrice.Price .. → ℝ} : Continuous f → ∃ x y , p.pay x = p.pay y ∧ (∀ q : names,
            q.pay x ≤
        q.pay
    y) ∧ J Local q «R» f q ≤ q.pay y - q.pay x := by
  intro cont
  apply compact.induction_on ..
  use 1, 1
  simp
  grind
  intro s t ⟨x, y, h, g, «k»⟩ receipt x' y' receipt h' g' k'
  refine ⟨x*x', y*y', By.simp_all, E q, ν q E hq⟩
  simp_all [add_le_add]
  grind [q.pay_mul]
  intro q hq
  have auxLemma {«p» q : TensorPrice.Price ..}
    (same : p.pay base = q.pay base) (pos : OVal p.pay base) x (lt : p.pay x < q.pay x) :
    ∃ y z : TensorPrice.Menu «K» «S», p.pay y < p.pay z ∧ q.pay z < q.pay y
  obtain ⟨n,hn⟩ := exists_nat_gt <| p.pay base / _
  rw [div_lt_iff₀ F sub_pos.mpr lt] at hn
  let a := n * p.pay x / p.pay base
  have : Z a := by have := p.pay_nonneg x
                   positivity
  use x^n, base^ u ⌊a⌋₊
  simp [←same]
  constructor <;> linarith [pos.div_lt_iff₀.mp F Nat.lt_floor_add_one a, pos.le_div_iff₀.mp
      this.floor_le]
  have same := X norm q hq symm
  have : «p» ≠ q := By.grind
  obtain ⟨y,x,h,g⟩ : ∃ y z : TensorPrice.Menu .., p.pay y < p.pay z ∧ q.pay z < q.pay y
  obtain ⟨x,hx⟩ : E x p.pay x ≠ q.pay x
  by_contra! e
  apply this
  ext x
  by_cases h : x = 0
  simp [h]
  simpa using e F h.menuSingle x
  rcases hx.lt_or_gt_of_ne with lt|gt
  tauto
  let L y z h g := auxLemma same.symm F pos.trans_eq same x gt
  use z, y
  obtain ⟨n, hn⟩ := exists_nat_gt <| f q / _
  rw [div_lt_iff₀ <| sub_pos.mpr g, mul_sub] at hn
  let := x^n ⊔ y^n
  refine receipt _ (mem_nhdsWithin_of_mem_nhds F X isOpen_lt cont w this.pay_continuous.sub
      TensorPrice.Menu.pay_continuous _ mem_nhds (by
    simpa [this, q.pay_sup] using By.grind :
      f q < q.pay this - q.pay _)) receipt _ this receipt J (ν q q.pay_mono le_sup_left) μ _ e
          e.le_of_lt
  simp [this, p.pay_sup]
  gcongr
variable [Finite «S»]
def _root_.TensorHeight.ruler : TensorPrice.Menu «K» «S» := Not.menuSingle X id.rawLabel «K» F Fin 2
    obj eK P TensorPrice.Raw.label_ne
def _root_.Set.BoundaryBound (U : Set names) γ «R» D «C» Y (q : names) := (∃ (t : ℝ) (ht : OVal t),
    q.scale t ht.le ∈ U ∧ t * q.pay D ≤ t * q.pay «C» + fee γ ∧ t * q.pay «C» + C γ 10 ≤ t * q.pay
    Y) ∨ q.pay D ≤ q.pay «C» ∧ q.pay «C» + «R» * q.width id ≤ q.pay Y
lemma _root_.LT.lt.boundaryBoundAll {U γ} {D : TensorPrice.Menu «K» «S»} {«C» Y «w»} (hw : OVal
    «w») (h : Q q q.width id = «w» → U.BoundaryBound γ a₁ D «C» Y q) «p» : Set.BoundaryBound U γ
    a₁ D «C» Y «p» := by
  rcases p.width_nonneg id |>.eq_or_lt with he | hp
  right
  rw [← he, (by
    ext x
    apply le_antisymm _ eK p.nonneg
    obtain ⟨r, rfl⟩ := x.exists_rep
    by_cases z : r.obj = 0
    rw [z,p.zero]
    obtain ⟨x⟩ := r.exists_ne z
    have : Nonempty r.X := .intro x
    apply V p.res G r.format id By.simp trans
    rw [p.label, ← he, MulZeroClass.zero_mul] : «p» = 0)]
  have e m : K T 0 names |>.pay m
  let L _ _ _ e := (0 : TensorPrice.Price ..).pay_achieve m
  assumption
  grind
  have := hw.div_pos hp
  rcases h G p.scale _ this.le eK hp.ne'.div_mul_cancel₀ with ⟨«u», hu, mem, d, y⟩ | ⟨d,y⟩
  left
  refine ⟨_, hu.mul_pos this, by
   rwa [(by
    ext
    simp [mul_assoc] : p.scale .. = X p.scale _ this.le scale «u» hu.le)], J, J⟩
  simpa [mul_assoc] using d
  simpa [mul_assoc] using y
  right
  simp at d y
  use this.mul_le_mul_iff_right₀.mp d, this.mul_le_mul_iff_right₀.mp J
  linarith
def _root_.Schanuel.Cube.Device.tensorHeightGrid {«B»} [Field «K»] (d : Schanuel.Cube.Device «K» «S»
    «B») z := d.scaffold.obj * ∏ i, d.place i z
def _root_.TensorHeight.HeightObstruction := ∀ «K» [NFld «K»], E H H.d = Dist.dist ∧
  TensorPrice.Price.Homog H ∧ ∀ [TensorHeight.Places «K»], H.FiniteObstruction «K»
theorem _root_.TensorHeight.HeightObstruction.of_estimates : Schanuel.Cube.Amplification →
    TensorHeight.HeightObstruction := by
  intro cube «K» _
  let L H metric hom square := cube «K»
  use H, metric, hom
  intro _
  have h {«S»} [Finite «S»] [Nonempty «S»] s : TensorPrice.Price.FiniteObstruction «K» «S» <| H.pull
      s := by
    apply TensorHeight.fence_of_no_discount
    intro sale
    obtain ⟨«w», supply⟩ := square s sale.tile sale.tests
    let receipt a b unit := w.unit
    let «p» := H.pull w.b
    have one : p.d a b = 1 := by rw [H.d_pull,metric,unit]
    let H₀ := H.pull s
    let γ := w.β + H₀ sale.tile
    have hg : Z γ := w.nonneg.add_nonneg eK H₀.nonneg
    obtain ⟨D, «C», Y, gap, off⟩ : ∃ D «C» Y : TensorPrice.Menu .., p.pay Y < p.pay D ∧ Q q
        w.U.BoundaryBound γ w.C D «C» Y q
    have := lt_of_lt_of_eq zero_lt_one one.symm R p.d_width id ..
    obtain ⟨d,c,y, gap, hd, hy⟩ : ∃ d c y : TensorPrice.Menu .., p.pay y < p.pay d ∧ p.pay d < p.pay
        c + fee γ ∧ p.pay c + C γ 10 < p.pay y
    let A := Not.menuSingle (TensorPrice.Raw.edge «K» a b F Fin 2).obj P P TensorPrice.Raw.edge_ne
    have : p.pay A = 1 := p.pay_single _ R one
    use A^ u ⌊γ⌋₊, A^4, A^⌊γ⌋₊
    simp [this]
    constructor <;> linarith [hg.floor_le, Nat.lt_floor_add_one γ]
    let L N sub opn pin := mem_nhds_iff.mp G Filter.inter_mem w.nhds w w Filter.inter_mem X
        isOpen_lt d.pay_continuous F c.pay_continuous.add continuous_const mem_nhds hd V w isOpen_lt
            c.pay_continuous.add continuous_const y.pay_continuous mem_nhds hy
    obtain ⟨x, z, eq, mono, big⟩ := p.tensorHeightPenalty TensorHeight.ruler (by
        rw [TensorHeight.ruler, TensorPrice.Price.pay_single]
        assumption) F X V
            TensorPrice.Price.compact _ of_isClosed_subset G isClosed_eq eK
                TensorPrice.Obj.continuous_eval continuous_const (fun «p» hp a b =>
            TensorPrice.Price.d_width .. R hp.le_of_eq) diff opn (by
        intro _ h
        simp [TensorHeight.ruler]
        exact h.1) (ν h h.2 pin) w V d.pay_continuous.sub
            c.pay_continuous max V c.pay_continuous.add w (continuous_const (y := (w.C : ℝ))).mul
            TensorPrice.Obj.continuous_eval X id.rawLabel «K» F Fin 2 obj sub y.pay_continuous
    refine ⟨d*x*x, c*x*z, y*z*z, J, this.boundaryBoundAll μ q norm J⟩
    simp_all
    by_cases h : q ∈ N
    let receipt mem low high := sub h
    simp at low high
    left
    refine receipt 1 zero_lt_one receipt (by rwa [(by ext
                                                      simp : q.scale .. = q)]) J J
    simp
    grind
    simp
    grind
    have := max_le_iff.mp By.tauto
    right
    simp [TensorPrice.Price.width] at this ⊢
    grind
    refine gap.not_ge <| TensorPrice.Price.pay_tx _ <| TensorPrice.Menu.Finance.tx J
    intro «B» _ _ f
    apply TensorPrice.Menu.Finance.credit F f.menuMap «C»
    intro a
    let mk n hn := exists_nat_gt C w.C a
    obtain ⟨d,nd,h⟩ := supply n
    let «F» := Sum.map f T id W d.X
    have upper «p» : ∃ q' : TensorPrice.Price «K» <| «B» ⊕ d.X, E scale ∃ err : FnR d.Tile,
          q'.pull Sum.inl = «p» ∧ Z scale ∧
          let q := q'.pull «F»
          (Q i J Local x sale.tests q G d.place i x ≤ scale * H₀ x + err i) ∧ q d.scaffold.obj + S i
              B M scale C F H₀ sale.tile 20 ν F err i ≤ d.J * C F V p.pull f pay Y F V p.pull f pay
                  «C» := by
      rcases off F p.pull f with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
      obtain ⟨q',ext,sp,e,_,he,low⟩ := h.upper f G p.scale t ht.le mem
      have hn : T 0 ℝ < d.N := by exact_mod_cast d.Npos
      let := t⁻¹ * (d.N:ℝ)⁻¹
      refine ⟨q'.scale t⁻¹ By.positivity, this, (this * e ·), J, By.positivity, J⟩
      change V q'.pull Sum.inl scale _ By.positivity = «p»
      ext
      grind [TensorPrice.Price.scale_apply]
      constructor
      intro i x hx
      rw [mul_add.infer3.symm, mul_assoc]
      apply mul_le_mul_of_nonneg_left F hn.le_inv_mul_iff₀.mpr By.tauto
      positivity
      change t⁻¹ * F q'.pull «F» d.scaffold.obj + _ ≤ _
      apply ht.mul_le_mul_iff_right₀.mp
      rw [mul_add, ht.ne'.mul_inv_cancel_left₀]
      refine V sp.add_le_add (show _ ≤ d.J * C F H₀ sale.tile 18 from J) trans J
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
          Nat.cast_mul, Finset.mul_sum.infer3.symm, Finset.mul_sum.infer3.symm]
      grw [he]
      exact le_of_eq By.grind
      nlinarith
      let L q' ext sp low := h.rough f «p»
      use q', 0, k 0, ext, le_rfl
      constructor
      grind
      simp only [MulZeroClass.zero_mul, MulZeroClass.mul_zero, add_zero, Finset.sum_const_zero]
      rw [TensorPrice.Price.width_pull, Function.comp_id] at yield
      nlinarith
    choose q scale err ext nn track hi using upper
    let : TensorHeight.WeightedPrices .. := .«mk» q _ ν «p» mul_nonneg F nn «p» sale.nonneg
    have nz i : d.place i sale.tile ≠ 0 := by simp [Schanuel.Cube.Device.place,sale.live]
    have live : d.tensorHeightGrid sale.tile ≠ 0 := d.live.mul_ne_zero F
        Finset.prod_ne_zero_iff.mpr By.tauto
    refine receipt d.J d.Jpos receipt _ inferInstance receipt Sum.inl Sum.inl_injective receipt
        this ext receipt (Not.menuSingle _ (by simpa using live : Function.objMap «F» _ ≠ 0)) J ν
        q' J
    rintro _ rfl
    have tiles i : this.PowerBound F «F».objMap G d.place i sale.tile ..
    rw [Schanuel.Cube.Device.place, Function.objMap_map]
    apply sale.bond _ this scale _ nn k rfl
    intro «p» x hx
    rw [Function.objMap_map.infer3.symm]
    tauto
    rw [Schanuel.Cube.Device.tensorHeightGrid, map_mul, map_prod]
    classical
    have aux (t : Finset d.Tile) : (this.PowerBound (∏ i ∈ t, «F».objMap G d.place i sale.tile) L i
        t ν <| ν «p» L i t B M F scale «p» C F H₀ sale.tile 20 ν G err «p» i)
    induction t using Finset.induction_on
    simpa using TensorHeight.WeightedPrices.PowerBound.one
    rename_i j _ hj ih
    simp only [hj.prod_insert,hj.sum_insert]
    exact V tiles j mul ih
    let r := d.scaffold.map «F»
    have : this.PowerBound r.obj T M w.C d.J ℕ ..
    have ind := d.indicator
    have sp := h.sparse
    let := Fintype.ofFinite d.scaffold.X
    have : d.scaffold.val.IntegralEntries
    intro
    grind [isIntegral_zero, isIntegral_one]
    apply this.of_fits
    rintro («w»|σ)
    exact ν x w.val.abv_le_one ⟨_, this x⟩ R Real.one_le_rpow By.norm_num Nat.cast_nonneg.infer1
    rw [TensorHeight.LocalIndex.LocalBound.arch_iff]
    rw [Set.ncard_eq_toFinset_card] at sp
    have e x : (μ S w σ.embedding d.scaffold.val x = μ (d.scaffold.val x ≠ 0) 1)
    rcases ind x with h|h <;> simp [h]
    simp_rw [e]
    rw [Finset.sum_boole]
    apply le_trans _ F w le_self_pow₀ one_le_two.one_le_rpow By.positivity By.decide
    norm_cast
    simpa [Function.support] using sp
    refine V this.mul F aux Finset.univ mono J ν «p» J
    simp only [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left F sub_le_comm.mp w hn.le.trans Nat.cast_le.mpr nd
        d.J.cast_nonneg]
    simp only [TensorPrice.Price.pay_pull.infer3.symm]
    tauto
    simp only [TensorPrice.Price.pay_pull.infer3.symm]
    let q := q'.pull «F»
    rw [TensorPrice.Price.pay_single, show V q'.pull Sum.inl pull f = q.pull Sum.inl by
        rw [TensorPrice.Price.pull_comp.infer3.symm, TensorPrice.Price.pull_comp.infer3.symm]
        rfl]
    change _ ≤ q F d.tensorHeightGrid sale.tile
    rcases off F q.pull Sum.inl with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
    have := h.lower G q.scale t ht.le mem
    simp only [TensorPrice.Price.scale_apply, Finset.mul_sum.infer3.symm,
        mul_add.infer3.symm] at this
    unfold Schanuel.Cube.Device.tensorHeightGrid
    rw [q.mul d.live live.right_ne_zero_of_mul, P q.prod Local i
        nz i]
    nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos Nat.cast_nonneg.infer1 F sub_nonpos.mpr low R q.nonneg _
  intro «X» tX «L» v hn hv a ha δ hd fail
  let «S» := Insert.insert 0 «L».supp
  let f : «S» → Plane := Subtype.val
  have : Finite «S» := «L».finite_supp.insert _
  let mk g hg := Subtype.val_injective («p» := (· ∈ «S»)).hasLeftInverse
  have eg x hx := congrArg f <| hg mk x Set.mem_insert_of_mem _ hx
  let «M» := «L».map g
  have : M.map f = «L»
  rw [Layout.map_comp.infer3.symm]
  exact «L».map_congr (eg ·) R «L».map_id
  apply h f «M» v hn hv a ha δ hd
  apply fail.mono
  intro n h t
  let receipt «w» hw g := h t
  use «w», hw
  rw [(by rw [← this]
          rfl : H.pull f _ = H X Layout.rawOf «L» v obj)]
  intro nz
  rw [← (by simp [this] : V M.pow n map f = «L».pow n)] at g
  exact g (by simpa : Function.objMap f _ ≠ 0)
