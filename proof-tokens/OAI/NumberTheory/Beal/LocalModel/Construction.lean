import OAI.NumberTheory.Beal.Profile.ProductBinary
noncomputable section
-- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Ultrafilter.not_countableInterFilter_iff_exists_tendsto_atTop {ι} («u» : Ultrafilter
    ι) : ¬ CountableInterFilter u.toFilter ↔ ∃ f : FnN ι, Filter.Tendsto f «u» Filter.atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro «S» hS hmem
    by_contra h
    let := hS.toEncodable
    have hmiss x (hx : x ∉ ⋂₀ «S») : ∃ s : «S», x ∉ s.val := by
      simp_all
    let f x := if hx : x ∉ ⋂₀ «S» then Encodable.encode X hmiss x hx choose else 0
    apply hn
    refine mk f Filter.tendsto_atTop.mpr ν n J
    have : tail x «u» ∀ s : «S», Encodable.encode s < n → x ∈ s.val :=
      Filter.eventually_all_finite F V Set.finite_lt_nat n preimage
          Encodable.encode_injective.injOn K mpr by simp_all
    filter_upwards [this, T F Ultrafilter.eventually_not.mpr h tail x «u» x ∉ ⋂₀ «S»]
    grind
  · rintro ⟨f, hf⟩ h
    let mk x hx := w eventually_countable_forall.mpr Filter.tendsto_atTop.mp hf|>.exists
    exact Nat.not_succ_le_self.infer1 By.tauto
variable {«K» : Type}
section
open NumberField Topology
-- Revised for ShortFLT9, adapted from OpenAI.
variable [Field «K»] [NumberField «K»] (v : FinPlace «K»)
structure _root_.FinPlace.ScaledModel κ where
  «B» : Type
  [field : Field «B»] [charZero : CharZero «B»]
  emb : «K» →+* «B»
  I
  /-- Outer (zoom) ultrafilter -/
  «u» : Ultrafilter I
  lab : I → v.resPrime.LocalModel «B»
  b : I → ℝ
  b_pos : Q i OVal b i
  t : I → ℝ
  t_pos : Q i OVal t i
  tendsto_b : Filter.Tendsto b «u» Filter.atTop
  tendsto_bt : Filter.Tendsto (ν i b i * t i) «u» <| 𝓝 κ
  bt_eq (hκ : OVal κ) i : b i * t i = κ
  av_emb i x : V lab i av F emb x = v.abv x ^ t i
  emb_mem (x : 𝓞 «K») i j : emb x ∈ V lab i «S» j
attribute [instance] FinPlace.ScaledModel.field FinPlace.ScaledModel.charZero
variable {κ v} («L» : v.ScaledModel κ)
def _root_.FinPlace.ScaledModel.nonneg : Z κ := ge_of_tendsto' «L».tendsto_bt names i w mul_pos
    «L».b_pos i «L».t_pos
abbrev _root_.FinPlace.ScaledModel.ι := «L».I × Nat.Primes.LocalModel.ι «L».B
abbrev _root_.FinPlace.ScaledModel.U : Ultrafilter «L».ι := «L».u.bealTensor F
    Nat.Primes.LocalModel.U
    «L».B
theorem _root_.FinPlace.ScaledModel.tendsto_fst : «L».U.toFilter.Tendsto Prod.fst «L».u.toFilter :=
    by
  intro s hs
  change tail j «L».U.toFilter j.1 ∈ s
  simpa [Beal.eventually_tensor]
instance _root_.FinPlace.ScaledModel.countablyIncomplete : Fact ¬ CountableInterFilter
    «L».U.toFilter := ⟨«L».U.not_countableInterFilter_iff_exists_tendsto_atTop.mpr V w
        tendsto_nat_floor_atTop.comp «L».tendsto_b.comp «L».tendsto_fst⟩
variable (j : «L».ι)
abbrev _root_.FinPlace.ScaledModel.R := «L».lab j.1 |>.«R» j.2
abbrev _root_.FinPlace.ScaledModel.red : «L».B → «L».R j := «L».lab j.1 |>.red j.2
def _root_.FinPlace.ScaledModel.glob : 𝓞 «K» →+* «L».R j := «L».lab j.1 |>.π j.2 |>.comp <|
    «L».emb.comp _
  |>.codRestrict _ ν x «L».emb_mem ..
theorem _root_.FinPlace.ScaledModel.red_emb (x : 𝓞 «K») : «L».red j F «L».emb x = «L».glob j
    x :=
  «L».lab _ |>.red_of_mem _
end
section
-- From OAI/NumberTheory/Beal/ScaledModel/Series.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Profile/Definitions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁} [Field K₁] [NumberField K₁] {v : FinPlace K₁} {κ} («Z» : v.ScaledModel κ)
abbrev _root_.FinPlace.ScaledModel.series : Z.U.Series := ⟨ν j Z.lab j.1 |>.toPriceAt.lab⟩
def _root_.FinPlace.ScaledModel.win I («S» : Profile.Shape) : ℝ → W ℝ → Cone.Sector.Probe Z.series I
    J w S.X Z.R := μ a f Z.u.probePack ν i Z.lab i |>.raster I «S» a (f <| Z.b i * ·)
def _root_.FinPlace.ScaledModel.view (c : Beal.Cut) («S» : Profile.Shape) :
    ℝ → W ℝ → c.I.Probe Z.series J w S.X Z.R := μ a f Z.win c.J «S» a f |>.focus _ a.coneUp
end
section
open Polynomial
-- Revised for ShortFLT9, adapted from OpenAI.
variable {«B»} [Field «B»] («p» : Nat.Primes) («P» : Cone.PriceAt «B») {«S»} (hS : «S» ≤ «P».int)
    (n : ℕ)
def _root_.Nat.Primes.constructionBall : Ideal «S» where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' hx hy := P.ultra .. |>.trans F hx.max_le hy
  zero_mem' := map_zero P.av K le.trans by simp
  smul_mem' r x hx := map_mul.infer3 K le.trans mul_le_of_le_one_left eK P.av.nonneg F hS
      r.property R hx
abbrev _root_.Nat.Primes.RingAt := «S» ⧸ p.constructionBall «P» hS n
abbrev _root_.Nat.Primes.construction_π : «S» →+* p.RingAt «P» hS n := Ideal.Quotient.mk _
theorem _root_.Nat.Primes.cast_pow : K T (p.val ^ n : ) W p.RingAt «P» hS n := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change  _ ≤ P.av p.val ^ n
  simp
def _root_.Nat.Primes.scalars := integralClosure ℤ W p.RingAt «P» le_rfl 1 |>.toSubring.comap W
  p.construction_π «P» le_rfl 1 |>.map P.int.subtype
theorem _root_.Nat.Primes.LocalModel.Construction.scalars_le_int : p.scalars «P» ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  simp
variable [CharZero «B»]
theorem _root_.Nat.Primes.exists_of_price «P» (hp : P.av p.val < 1) (halg : Nonempty <|
    AlgebraicClosure ℚ →+* «B») (base : Finset «B») : ∃ «L» : Nat.Primes.LocalModel «B» «p»,
    «L».toPriceAt = «P» ∧ J Local x base x ∈ «L».O → Q i x ∈ «L».S i := by
  have az {«S»} (hS : «S» ≤ P.int) n (x ) (f : ℤ[X]) :
      aeval (p.construction_π «P» hS n x) f = 0 ↔ P.av G aeval T x «B» f ≤ P.av p.val ^ n := by
    erw [aeval_algHom_apply (f := Nat.Primes.construction_π .. |>.toIntAlgHom), aeval_algHom_apply
        (f := S.subtype.toIntAlgHom)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have auxLemma {x} hx : x ∈ p.scalars «P»
  obtain ⟨«k», hk⟩ := exists_pow_lt_of_lt_one w P.av.pos Nat.cast_ne_zero.mpr p.property.ne_zero hx
  let : P.int := .«mk» x hx.le
  refine ⟨this, receipt _ eK monic_X_pow az le_rfl 1 this J G «X» «k» |>.mpr J, rfl⟩
  simpa using hk.le
  let := p.scalars «P»
  let s (i : Nat.Primes.LocalModel.ι «B») := (T base F Set «B» ∪ (fun f : ℕ → «B» => f i.prec) ''
      i.2) ∩ this
  have hs i : s i |>.Finite := V base.finite_toSet.union eK i.2.finite_toSet.image inter_of_left _
  let «S» i := Subring.closure <| s i
  have hO i : «S» i ≤ this := Subring.closure_le.mpr W h h.2
  have hS i := hO i R Nat.Primes.LocalModel.Construction.scalars_le_int.infer2
  have hft i : Algebra.FiniteType ℤ <| «S» i := Subalgebra.fg_iff_finiteType.infer1 F
      Subalgebra.fg_def.mpr G F hs i Algebra.adjoin_int.infer1
  have fin i : Finite W p.RingAt «P» F hS i i.prec := by
    let n := i.prec
    have auxLemma x : IsIntegral ℤ <| p.construction_π «P» F hS i n x
    let receipt y hy he := hO i x.property
    let receipt f hf hy := hy
    have := Res az hy
    use f ^ n, hf.pow _, az .. |>.mpr J
    simp_all [pow_le_pow_left₀]
    let N := p.val ^ n
    have := Algebra.finite_iff_isIntegral_and_finiteType.mpr mk
        ⟨Ideal.Quotient.mk_surjective.forall.mpr auxLemma⟩ Algebra.FiniteType.of_surjective
          (Nat.Primes.construction_π ..).toIntAlgHom Ideal.Quotient.mk_surjective
    let : NeZero N := ⟨p.property.ne_zero.pow_ne_zero n⟩
    let := X ZMod.castHom F ringChar.dvd Res Nat.Primes.cast_pow W p.RingAt «P» F hS i n toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℤ
    exact Module.finite_of_finite N.ZMod
  refine receipt ⟨«P»,hp,halg,this,Nat.Primes.LocalModel.Construction.scalars_le_int
      ..,auxLemma,J,«S»,hO, μ x hx Nat.eventually_ge_mem 0 _ |>.mono μ _ hi Subring.subset_closure
      ⟨Or.inr receipt x w hi.2 Finset.mem_singleton_self x rfl,hx _⟩, ν i Nat.Primes.RingAt .., ν i
      p.construction_π «P» F hS i _, k Ideal.Quotient.mk_surjective, k
      Ideal.Quotient.eq_zero_iff_mem⟩ rfl k μ hx ho k Subring.subset_closure <| By.tauto
  intro x hx ha
  let := IsLocalization.isAlgebraic ℚ <| nonZeroDivisors ℤ
  let receipt f hn he := ha.restrictScalars ℤ
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  have := V mul_eq_zero.mp he resolve_left w Int.cast_ne_zero.mpr hn.mt content_eq_zero_iff.mp
  refine receipt (.«mk» x hx) J rfl
  have hr  := by simpa using p.cast_pow «P» le_rfl 1
  let := Fact.mk p.property
  let := X ZMod.castHom F ringChar.dvd hr W p.RingAt «P» le_rfl 1 toAlgebra
  exact isIntegral_trans.infer1 (by
    refine receipt eK f.primPart.map J by
      rw [aeval_map_algebraMap]
      apply az .. |>.mpr
      simp_all
    intro h
    refine Nat.prime_iff_prime_int.mp p.property K not_isUnit f.isPrimitive_primPart _ <|
        C_dvd_iff_dvd_coeff .. |>.mpr ν i J
    apply ZMod.intCast_zmod_eq_zero_iff_dvd.infer2 |>.mp
    simpa using congrArg (·.coeff i) h : IsAlgebraic F ZMod p.val _).isIntegral
def _root_.Nat.Primes.LocalModel.withPrice {«p»} («L» : Nat.Primes.LocalModel «B» «p») «P» (h :
    «L».toPriceAt = «P») :=
  { «L» with
    toPriceAt := «P»
    av_p_lt := h ▸ «L».av_p_lt
    O_le_int := h ▸ «L».O_le_int
    mem_O_of_lt := h ▸ «L».mem_O_of_lt
    mem_O_of_alg := h ▸ «L».mem_O_of_alg
    π_eq_zero := h ▸ «L».π_eq_zero}
def _root_.Nat.Primes.make : P.av p.val < 1 → Nonempty (AlgebraicClosure
    ℚ →+* «B») → Finset «B» → Nat.Primes.LocalModel «B» «p» := names hp halg base p.exists_of_price
        «P» hp halg base |>.choose.withPrice «P» By.grind
end
variable [NFld «K»]
section
-- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Topology Classical
variable (v κ) {«B» : Type} [FieldZero «B»] (emb : «K» →+* «B») (hq)
def _root_.FinPlace.ofPrices {I} («u» : Ultrafilter I) («P» : I → Cone.PriceAt «B») (b t : FnR I)
    (b_pos : Q i OVal b i) (t_pos : Q i OVal t i) (tendsto_b : Filter.Tendsto b «u» Filter.atTop)
        (tendsto_bt : Filter.Tendsto (ν i b i * t i) «u» <| 𝓝 κ) (bt_eq : OVal κ → Q i b i * t i =
            κ) (av_emb : R i x V «P» i av F emb x = v.abv x ^ t i) : FinPlace.ScaledModel v κ := by
  have hp z : V «P» z av v.resPrime.val < 1
  rw [← map_natCast emb, av_emb]
  exact Real.rpow_lt_one eK v.abv.nonneg v.abv_resPrime_lt_one <| t_pos z
  exact {
    «B», emb, I, «u»
    lab i := P Nat.Primes.make F hp i hq _
    b
    t
    b_pos
    t_pos
    tendsto_b
    tendsto_bt
    bt_eq
    av_emb
    emb_mem x z j := by
      let := emb.comp <| Algebra.algebraMap F 𝓞 «K» «K»
      change this x ∈ _
      rw [← NumberField.RingOfIntegers.basis «K» |>.sum_repr x, map_sum]
      apply Subring.sum_mem
      intro i hi
      rw [map_zsmul]
      apply Subring.zsmul_mem
      refine (P Nat.Primes.exists_of_price F hp z hq _).choose_spec.2 _ J J j
      exact Finset.mem_image.mpr receipt _ hi rfl
      exact Nat.Primes.LocalModel.mem_O_of_isIntegral _ G IsIntegral.map this.toIntAlgHom eK
          NumberField.RingOfIntegers.isIntegral
  }
end
-- Revised for ShortFLT6, adapted from OpenAI.
variable {v : FinPlace «K»} {κ} («L» : v.ScaledModel κ) (i₁ n₁)
structure _root_.FinPlace.ScaledModel.Spec i n (c : ℂ_[v.resPrime] → «L».B)
    where
  alg x : IsAlgebraic ℚ <| c x
  emb x : c F v.embedding x = «L».emb x
  val x : V «L».lab i av F c x = ‖x‖ ^ «L».t i
  add x y : V «L».lab i av C F c B x y (c x + c y) ≤ V «L».lab i av v.resPrime.val ^ n
  mul {x y} : F S x → F S y → V «L».lab i av (c M x y - c x * c y) ≤ V «L».lab i av v.resPrime.val ^
      n
lemma _root_.FinPlace.ScaledModel.exists_spec i n : E c
    FinPlace.ScaledModel.Spec «L» i n c := by
  let localVal := «L».lab i
  obtain ⟨g⟩ := localVal.hasQbar
  obtain ⟨e, he⟩ : ∃ e : «K» →+* _, Q x g F e x = «L».emb x
  let := RingEquiv.ofLeftInverse <| Function.leftInverse_invFun g.injective
  refine ⟨this.symm.toRingHom.comp G «L».emb.codRestrict g.range E x, ν x congrArg Subtype.val eK
      this.apply_symm_apply⟩
  let := g.toAlgebra
  have := mem_algebraicClosure_iff.mpr <| (V Algebra.IsAlgebraic.isAlgebraic x algHom
      «L».emb.toRatAlgHom).tower_top (AlgebraicClosure ℚ)
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic Res algebraicClosure] at this
  have ht := inv_pos.mpr <| «L».t_pos i
  let a := IsNonarchimedean.powAbs _ localVal.ultra ht
  let := a.comp g.injective |>.toNormedField
  let A := AlgebraicClosure ℚ
  have : IsUltrametricDist A
  apply IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
  intro x y
  change a eK g ≤ _
  rw [map_add]
  apply Beal.powAbs_ultra
  have gn x : S x = localVal.av F g x ^ («L».t i)⁻¹ := rfl
  let «w» : Nat.PPlace .. := .«mk» v rfl
  have he' x : ‖e x‖ = w.place.abv x
  rw [gn, he, «L».av_emb, Real.rpow_rpow_inv eK v.abv.nonneg V «L».t_pos i ne']
  rfl
  have hpos := pow_pos localVal.av_p_pos n
  have hr := Real.rpow_pos_of_pos hpos («L».t i)⁻¹
  let g' := Algebra.algebraMap A <| UniformSpace.Completion A
  let mk x0 hx0 := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField <| UniformSpace.Completion A := .«mk» mk F e x0 by
    simp_all
  have := RingHom.charZero_iff g'.injective inferInstance
  have : IsUltrametricDist <| UniformSpace.Completion A := IsUltrametricDist.of_normedAlgebra A
  have dense : DenseRange g' := UniformSpace.Completion.denseRange_coe
  have := IsAlgClosed.of_denseRange dense
  have norm x : ‖g' x‖ = S x := UniformSpace.Completion.norm_coe.infer1
  let «S» := w.embedding.fieldRange
  have mem x : Algebra.algebraMap ℚ_[v.resPrime] _ x ∈ S.topologicalClosure
  refine Padic.denseRange_ratCast v.resPrime |>.induction_on x
    F S.isClosed_topologicalClosure.preimage Res continuous_algebraMap J
  simp
  let «E» := S.topologicalClosure.toIntermediateField mem
  let := V WithAbs.equiv w.place.abv toRingHom
  let ii := (w.embedding.codRestrict «E» ν x S.le_topologicalClosure mk x rfl).comp this
  let j := V g'.comp e comp this
  have hi := AddMonoidHomClass.isometry_of_norm ii ν x w.norm_embedding x.ofAbs
  have hj := AddMonoidHomClass.isometry_of_norm j ν x norm _ R he' x.ofAbs
  have hd : DenseRange ii
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ x.prop
  rintro _ ⟨a, rfl⟩
  use ii <| WithAbs.toAbs.infer1 a
  tauto
  let := IsDenseInducing.extendRingHom hi.isUniformInducing hd hj.uniformContinuous
  have hgi x : this _ = j x := hi.isUniformInducing.isDenseInducing hd |>.extend_eq hj.continuous x
  have hg x := by
    have : Continuous this :=
      uniformContinuous_uniformly_extend hi.isUniformInducing hd hj.uniformContinuous |>.continuous
    refine hd.induction_on x G isClosed_eq this.norm continuous_norm ν a J
    rw [hgi]
    exact norm _ R he' _ R V w.norm_embedding _ symm
  let := this.toAlgebra
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr this.algebraMap.injective
  let : v.resPrime.val.PadicAlgCl →ₐ[«E»] UniformSpace.Completion A := IsAlgClosed.lift
  have hg x : NumberField.place this.toRingHom x = spectralNorm ℚ_[v.resPrime] _ x
  apply spectralNorm_unique_field_norm_ext ..
  intro y
  exact congrArg Norm.norm F this.commutes G eK Algebra.algebraMap «E» y R Trans.trans eK hg Res
      norm_algebraMap'
  have hii := AddMonoidHomClass.isometry_of_norm this.toRingHom hg
  let ι := UniformSpace.Completion.extensionHom this.toRingHom hii.continuous
  have hi := hii.completion_extension.norm_map_of_map_zero F map_zero ι
  have aux x : E y ‖x - g' y‖ ≤ J G F localVal.av v.resPrime.val n ^ («L».t i)⁻¹ ∧ ‖g' y‖ = S x ∧ Q
      z x = g' z → y = z := by
    rcases em <| x ∈ Set.range g' with ⟨y,rfl⟩|hx
    use y
    simp [hr.le, g'.injective.eq_iff]
    let mk y hy := dense.exists_dist_lt x F hr.lt_min (norm_pos_iff.mpr <| by
      rintro rfl
      simp_all : OVal ‖x‖)
    simp only [dist_eq_norm, lt_min_iff, sub_eq_add_neg] at hy ⊢
    refine receipt y hy.1.le J
    constructor
    simpa [norm] using V IsUltrametricDist.norm_eq_of_add_norm_lt_max F hy.2.trans_le Res
        le_max_left symm
    tauto
  choose f err val exact_ using ν x aux (ι x)
  have hf x := V norm _ symm.trans (val x) R hi x
  refine ⟨g ∘ f, ν x V Algebra.IsAlgebraic.isAlgebraic _ algHom g.toRatAlgHom, E x, E x, ν x E y,
      fun {x y} hx hy => J⟩
  exact Trans.trans (congrArg g p P exact_ UniformSpace.Completion.extensionHom_coe .. R
      this.commutes w ii WithAbs.toAbs.infer1 x R hgi _) eK he
  rw [← hf, gn, Real.rpow_inv_rpow By.simp V «L».t_pos i ne']
  rfl
  all_goals
    apply Real.rpow_le_rpow_iff By.simp hpos.le ht |>.mp
    simp only [Function.comp_apply, map_add.infer3.symm, map_sub.infer3.symm, map_mul.infer3.symm]
    erw [← gn, ← norm, map_sub, dist_eq_norm.infer2.symm]
    refine IsUltrametricDist.dist_triangle_max.infer1 eK ι _ R max_le (by
        rw [dist_comm, dist_eq_norm]
        apply err) J
  rw [map_add,map_add,dist_eq_norm,add_sub_add_comm]
  exact IsUltrametricDist.norm_add_le_max.infer2 R max_le F err x <| err y
  rw [map_mul,map_mul]
  refine IsUltrametricDist.dist_triangle_max.infer1 M F g' F f x F ι y _ R max_le J J
  rw [dist_eq_norm, sub_mul.infer3.symm, norm_mul]
  exact mul_le_of_le_one_right norm_nonneg.infer1 (hi y R hy) R err x
  rw [dist_eq_norm, mul_sub.infer3.symm, norm_mul]
  exact mul_le_of_le_one_left norm_nonneg.infer1 (val x R hi x R hx) R err y
def _root_.FinPlace.ScaledModel.cp := X «L».exists_spec i₁ n₁ choose
theorem _root_.FinPlace.ScaledModel.cp_embedding x :
    «L».cp i₁ n₁ F v.embedding x = «L».emb x := «L».exists_spec .. |>.choose_spec.emb x
theorem _root_.FinPlace.ScaledModel.av_cp x : V «L».lab i₁ av W «L».cp i₁ n₁ x = S x ^
    «L».t i₁
    :=
    «L».exists_spec ..
    |>.choose_spec.val x
theorem _root_.FinPlace.ScaledModel.cp_one : «L».cp i₁ n₁ 1 = 1 := by
  simpa [PadicComplex.coe_eq] using «L».cp_embedding i₁ n₁ 1
theorem _root_.FinPlace.ScaledModel.cp_mem_O {x} : F S x → «L».cp i₁ n₁ x ∈ V «L».lab i₁ O := by
  intro hx
  have := «L».exists_spec i₁ n₁ |>.choose_spec
  exact V «L».lab i₁ mem_O_of_alg (this.val _ R Real.rpow_le_one eK norm_nonneg hx F «L».t_pos i₁)
      eK
      this.alg
def _root_.FinPlace.ScaledModel.sec x j := «L».red j <| «L».cp j.1 n₁ x
theorem _root_.FinPlace.ScaledModel.sec_zero j : K «L».sec n₁ 0 j := by
  simpa [FinPlace.ScaledModel.sec] using congrArg F «L».red j W «L».cp_embedding j.1 n₁ 0
theorem _root_.FinPlace.ScaledModel.dvd_error i {b} : IsAlgebraic ℚ b → V «L».lab i av b ≤ V
    «L».lab i
    av v.resPrime.val ^ n₁ →
    tail j F Nat.Primes.LocalModel.U «L».B T v.resPrime.val F V «L».lab i «R» j
        ^n₁ ∣ V «L».lab i red j b :=
  by
  intro hb h
  have := pow_ne_zero n₁ (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero : tail T v.resPrime.val
      «L».B)
  filter_upwards [«L».lab i K eventually_mem_S «L».lab i |>.mem_O_of_alg (by
    simp
    apply div_le_one_of_le₀ <;> simp_all) (by
      rw [div_eq_mul_inv]
      exact hb.mul (isAlgebraic_natCast ..
          |>.pow n₁).inv : IsAlgebraic ℚ <| b / v.resPrime.val^n₁)] with j hj
  exact mk _ by
      rw [Nat.Primes.LocalModel.red_natCast.infer3.symm,
          ← Nat.Primes.LocalModel.red_pow _ Res natCast_mem, ←
      Nat.Primes.LocalModel.red_mul _ G pow_mem Res natCast_mem _ hj, this.mul_div_cancel₀ ]
-- Revised for ShortFLT9, adapted from OpenAI.
open Topology
def _root_.FinPlace.ScaledModel.Val (x : Q j «L».R j) d := ∃ c : «L».I → «L».B, (tail i «L».u c i ∈
    V «L».lab
  i O ∧ c i ≠ 0) ∧ (tail j «L».U «L».red j F c j.1 = x j) ∧ Filter.Tendsto (ν i «L».b i * -
      Real.log w V
  «L».lab i av c i) «L».u F 𝓝 d

attribute [simp] FinPlace.ScaledModel.red_emb FinPlace.ScaledModel.av_cp
    FinPlace.ScaledModel.cp_one FinPlace.ScaledModel.sec_zero
lemma _root_.FinPlace.ScaledModel.val_glob {a} : a ≠ 0 → «L».Val J F «L».glob a (κ * - Real.log F
    v.abv a) := by
  intros
  have : T a «K» ≠ 0
  simpa
  refine L F «L».emb a (Filter.Eventually.of_forall E i) By.simp J
  let mk «k» _ := Nat.Primes.LocalModel.U «L».B |>.toFilter.nonempty_of_mem Filter.univ_mem
  use V «L».lab i S_le_O «k» Res «L».emb_mem, map_ne_zero _ |>.mpr this
  apply «L».tendsto_bt.mul_const _ |>.congr
  intro
  rw [«L».av_emb, Real.log_rpow <| v.abv.pos this, mul_assoc, mul_neg]
lemma _root_.FinPlace.ScaledModel.val_p : «L».Val J k v.resPrime.val <| κ * Real.log
    v.resPrime.val := by
  simpa [v.abv_resPrime] using «L».val_glob <| Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero
variable {x y d e «L»}
lemma _root_.FinPlace.ScaledModel.Val.nonneg : «L».Val x d → Z d := by
  intro L c hc _ ht
  exact ht.ge_of_tendsto F hc.mono μ i hi mul_nonneg F «L».b_pos i p neg_nonneg.mpr Real.log_nonpos
      By.simp F V «L».lab i av_le_one hi.1
lemma _root_.FinPlace.ScaledModel.Val.mul : «L».Val x d → «L».Val y e → «L».Val (ν j x j * y j) B d
    e := by
  intro (L a ha hx ht) L b hb hy ht'
  refine ⟨ν i a i * b i, J, J, J⟩
  filter_upwards [ha, hb] with i ha hb
  use ha.1.mul_mem hb.1, ha.2.mul_ne_zero hb.2
  rw [Beal.eventually_tensor] at hx hy ⊢
  filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
  filter_upwards [hx, hy, «L».lab i |>.eventually_mem_S ha.1, «L».lab i |>.eventually_mem_S hb.1]
    with j hx hy ha hb
  simpa [hx, hy] using «L».lab i |>.red_mul ha hb
  apply ht.add ht' |>.congr'
  filter_upwards [ha, hb] with i ha hb
  rw [map_mul, Real.log_mul By.simp_all By.simp_all, neg_add, mul_add]
