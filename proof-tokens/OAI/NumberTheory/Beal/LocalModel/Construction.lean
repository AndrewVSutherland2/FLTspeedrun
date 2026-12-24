import OAI.NumberTheory.Beal.Profile.ProductBinary
noncomputable section
section
-- Revised for ShortFLT9, adapted from OpenAI.

/-!
# Countable incompleteness of ultrafilters
-/

/-- An ultrafilter fails to be closed under countable intersections precisely when
some natural-valued function tends to infinity along it. -/
theorem _root_.Ultrafilter.not_countableInterFilter_iff_exists_tendsto_atTop {ι } («u» :
    Ultrafilter ι) :
    ¬ u.toFilter.CountableInterFilter ↔ ∃ f : FnN ι, Filter.Tendsto f «u» Filter.atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro «S» hS hmem
    by_contra h
    let := hS.toEncodable
    -- Off the intersection, record the index of any set missing the point.
    have hmiss x  (hx : x ∉ ⋂₀ «S») : ∃ s : «S», x ∉ s.val := by
      simp_all
    let f x  := if hx : x ∉ ⋂₀ «S» then Encodable.encode X hmiss x hx choose else 0
    apply hn
    refine mk f Filter.tendsto_atTop.mpr ν n J
    have : tail x «u» ∀ s : «S», Encodable.encode s < n → x ∈ s.val :=
      Filter.eventually_all_finite F V Set.finite_lt_nat n preimage
          Encodable.encode_injective.injOn K mpr by simp_all
    filter_upwards [this, (Ultrafilter.eventually_not.mpr h : tail x «u» x ∉ ⋂₀ «S»)] with x
    grind
  · rintro ⟨f, hf⟩ h
    let mk x hx := w eventually_countable_forall.mpr Filter.tendsto_atTop.mp hf|>.exists
    exact Nat.not_succ_le_self _ <| by tauto
end

section
open NumberField Topology

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K» : Type} [Field «K»] [NumberField «K»] (v : FinPlace «K»)
/-- A zoom lab with limiting temperature `κ`. -/
structure _root_.FinPlace.ScaledModel κ where
  /-- Arena field at each zoom index -/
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

variable {v} {κ} («L» : v.ScaledModel κ)
def _root_.FinPlace.ScaledModel.nonneg : Z κ := ge_of_tendsto' L.tendsto_bt ν i mul_pos F L.b_pos i
    F L.t_pos i

/-- Total index type -/
abbrev _root_.FinPlace.ScaledModel.ι := L.I × Nat.Primes.LocalModel.ι L.B

/-- Both ultrafilters in succession -/
abbrev _root_.FinPlace.ScaledModel.U : Ultrafilter L.ι := L.u.bealTensor F Nat.Primes.LocalModel.U
    L.B

theorem _root_.FinPlace.ScaledModel.tendsto_fst : L.U.toFilter.Tendsto Prod.fst L.u.toFilter := by
  intro s hs
  change tail j L.U.toFilter j.1 ∈ s
  simpa [Beal.eventually_tensor] using hs

/-- The integer part of the scale tends to infinity along the total ultrafilter. -/
instance _root_.FinPlace.ScaledModel.countablyIncomplete : Fact ¬ CountableInterFilter L.U.toFilter
    :=
  ⟨L.U.not_countableInterFilter_iff_exists_tendsto_atTop.mpr mk _ tendsto_nat_floor_atTop.comp <|
      L.tendsto_b.comp L.tendsto_fst⟩

variable (j : L.ι)
/-- Stage finite ring -/
abbrev _root_.FinPlace.ScaledModel.R := L.lab j.1 |>.«R» j.2

abbrev _root_.FinPlace.ScaledModel.red : L.B → L.R j := L.lab j.1 |>.red j.2

/-- Global integers embedded at each stage -/
def _root_.FinPlace.ScaledModel.glob : 𝓞 «K» →+* L.R j :=
  L.lab j.1 |>.π j.2 |>.comp <|
    L.emb.comp _ |>.codRestrict _ ν x L.emb_mem ..

@[simp] theorem _root_.FinPlace.ScaledModel.red_emb (x : 𝓞 «K») : L.red j F L.emb x = L.glob j x :=
  L.lab _ |>.red_of_mem _
end

section
-- From OAI/NumberTheory/Beal/ScaledModel/Series.lean:
-- Revised for ShortFLT9, adapted from OpenAI.
-- From OAI/NumberTheory/Beal/Profile/Definitions.lean:
-- Revised for ShortFLT9, adapted from OpenAI.

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} («Z» : v.ScaledModel κ)
/-- Total series for the probe calculus in a zoom lab. -/
abbrev _root_.FinPlace.ScaledModel.series : Z.U.Series :=
  ⟨ν j Z.lab j.1 |>.toPriceAt.lab⟩

/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def _root_.FinPlace.ScaledModel.win I («S» : Profile.Shape) : ℝ → (ℝ → ℝ) → Cone.Sector.Probe
    Z.series I J w S.X Z.R := μ a f Z.u.probePack ν i Z.lab i |>.raster I «S» a (f <| Z.b i * ·)

/-- Radial profile on a subsector, just floor elsewhere. -/
def _root_.FinPlace.ScaledModel.view (c : Beal.Cut) («S» : Profile.Shape) :
    ℝ → (ℝ → ℝ) → c.I.Probe Z.series J w S.X Z.R := μ a f Z.win c.J «S» a f |>.focus _ a.coneUp
end

section
open Polynomial

-- Revised for ShortFLT9, adapted from OpenAI.

variable {«B»} [Field «B»] («p» : Nat.Primes) («P» : Cone.PriceAt «B») {«S»} (hS : «S» ≤ P.int) (n
    : ℕ)
def _root_.Nat.Primes.constructionBall : Ideal «S» where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem'  hx hy := P.ultra .. |>.trans F hx.max_le hy
  zero_mem' := map_zero P.av K le.trans by simp
  smul_mem' r x hx := map_mul .. K le.trans mul_le_of_le_one_left eK P.av.nonneg F hS
      r.property R hx

abbrev _root_.Nat.Primes.RingAt n := «S» ⧸ p.constructionBall «P» hS n

abbrev _root_.Nat.Primes.construction_π : «S» →+* p.RingAt «P» hS n :=
  Ideal.Quotient.mk _

theorem _root_.Nat.Primes.cast_pow : ((p.val ^ n : ) : p.RingAt «P» hS n) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av _ ≤ P.av p.val ^ n
  simp

def _root_.Nat.Primes.scalars  :=
  integralClosure ℤ W p.RingAt «P» le_rfl 1 |>.toSubring.comap W p.construction_π «P» le_rfl 1
      |>.map P.int.subtype

theorem _root_.Nat.Primes.LocalModel.Construction.scalars_le_int : p.scalars «P» ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  simp

variable [CharZero «B»]
theorem _root_.Nat.Primes.exists_of_price «p» «P» (hp : P.av p.val < 1)
    (halg : Nonempty <| AlgebraicClosure ℚ →+* «B») (base : Finset «B») :
    ∃ L : Nat.Primes.LocalModel «B» «p»,
        L.toPriceAt = «P» ∧ J Local x base x ∈ L.O → Q i x ∈ L.S i :=
        by
  have az {«S»} (hS : «S» ≤ P.int) n (x : «S») (f : ℤ[X]) :
      aeval (p.construction_π «P» hS n x) f = 0 ↔ P.av G aeval T x «B» f ≤ P.av p.val ^ n := by
    erw [aeval_algHom_apply (f := (Nat.Primes.construction_π ..).toIntAlgHom), aeval_algHom_apply
        (f := S.subtype.toIntAlgHom)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have auxLemma  {x } hx  : x ∈ p.scalars «P»
  obtain ⟨«k», hk⟩ := exists_pow_lt_of_lt_one w P.av.pos Nat.cast_ne_zero.mpr p.property.ne_zero hx
  let : P.int := .«mk» x hx.le
  refine receipt this ⟨_, monic_X_pow _, (az le_rfl 1 this <| «X» ^ «k»).mpr J⟩ rfl
  simpa using hk.le
  let := p.scalars «P»
  let s (i : Nat.Primes.LocalModel.ι «B») := (T base F Set «B» ∪ (fun f : ℕ → «B» => f i.prec) ''
      i.2) ∩ this
  have hs i : s i |>.Finite := V base.finite_toSet.union eK i.2.finite_toSet.image inter_of_left _
  let «S» i := Subring.closure <| s i
  have hO i : «S» i ≤ this := Subring.closure_le.mpr μ _ h h.2
  have hS i  := hO i R Nat.Primes.LocalModel.Construction.scalars_le_int ..
  have hft i : Algebra.FiniteType ℤ <| «S» i := Subalgebra.fg_iff_finiteType _ F
      Subalgebra.fg_def.mpr receipt _ F hs i Algebra.adjoin_int _
  have fin i : Finite W p.RingAt «P» F hS i i.prec := by
    let n := i.prec
    have auxLemma x : IsIntegral ℤ <| p.construction_π «P» F hS i n x
    let receipt y hy he := hO i x.property
    let receipt f hf hy := hy
    have := Res az hy
    use f ^ n, hf.pow _, az .. |>.mpr J
    simp_all [ pow_le_pow_left₀]
    let N := p.val ^ n
    have  := Algebra.finite_iff_isIntegral_and_finiteType.mpr mk
        ⟨Ideal.Quotient.mk_surjective.forall.mpr auxLemma⟩ Algebra.FiniteType.of_surjective
          (Nat.Primes.construction_π ..).toIntAlgHom Ideal.Quotient.mk_surjective
    let : NeZero N := ⟨p.property.ne_zero.pow_ne_zero n⟩
    let  := X ZMod.castHom F ringChar.dvd Res Nat.Primes.cast_pow W p.RingAt «P» F hS i n toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℤ
    exact Module.finite_of_finite N.ZMod
  refine receipt ⟨«P»,hp,halg,this,Nat.Primes.LocalModel.Construction.scalars_le_int
      ..,auxLemma,J,«S»,hO,
    μ x hx Nat.eventually_ge_mem 0 _ |>.mono μ _ hi Subring.subset_closure
        ⟨Or.inr receipt x w hi.2 Finset.mem_singleton_self x rfl,hx _⟩,
    ν i Nat.Primes.RingAt ..,
    ν i p.construction_π «P» F hS i _,
    k Ideal.Quotient.mk_surjective,
    k Ideal.Quotient.eq_zero_iff_mem⟩ rfl k μ hx ho k
      Subring.subset_closure <| by tauto
  intro x hx ha
  let := IsLocalization.isAlgebraic ℚ <| nonZeroDivisors ℤ
  let receipt f hn he := ha.restrictScalars ℤ
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  have := V mul_eq_zero.mp he resolve_left w Int.cast_ne_zero.mpr hn.mt content_eq_zero_iff.mp
  refine receipt (.«mk» x hx) J rfl
  have hr : T p.val W p.RingAt «P» le_rfl 1 = 0 := by simpa using p.cast_pow «P» le_rfl 1
  let := Fact.mk p.property
  let := X ZMod.castHom F ringChar.dvd hr W p.RingAt «P» le_rfl 1 toAlgebra
  exact isIntegral_trans _ (by
    refine receipt eK f.primPart.map J by
      rw [aeval_map_algebraMap]
      apply az .. |>.mpr
      simp_all
    intro h
    refine Nat.prime_iff_prime_int.mp p.property K not_isUnit f.isPrimitive_primPart _ <|
        C_dvd_iff_dvd_coeff .. |>.mpr ν i J
    apply ZMod.intCast_zmod_eq_zero_iff_dvd .. |>.mp
    simpa using congrArg (·.coeff i) h : IsAlgebraic F ZMod p.val _).isIntegral

/-- Copy to keep definitional equality of underlying ordinary price. -/
def _root_.Nat.Primes.LocalModel.withPrice {«p» } (L : Nat.Primes.LocalModel «B» «p») «P» (h :
    L.toPriceAt = «P»)  :=
  { L with
    toPriceAt := «P»
    av_p_lt := h ▸ L.av_p_lt
    O_le_int := h ▸ L.O_le_int
    mem_O_of_lt := h ▸ L.mem_O_of_lt
    mem_O_of_alg := h ▸ L.mem_O_of_alg
    π_eq_zero := h ▸ L.π_eq_zero }

/-- Construct inner laboratory above any price over `p`. -/
def _root_.Nat.Primes.make «p» («P»: Cone.PriceAt «B»):
    P.av p.val < 1 → Nonempty (AlgebraicClosure ℚ
    →+*
    «B») →
    Finset «B» →
    Nat.Primes.LocalModel «B» «p» :=
  names hp halg base p.exists_of_price «P» hp halg base |>.choose.withPrice «P» <| by grind
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! Constructor for zoom laboratories. -/

open NumberField Topology Classical

variable {«K» : Type} [Field «K»] [NumberField «K»]
  (v κ)
  {«B» : Type} [Field «B»] [CharZero «B»]
  (emb : «K» →+* «B»)

variable (hq)

/-- Zoom lab from any family of prices, given the heated absolute value
identity and an algebraic closure of the rationals in the arena field. -/
def _root_.FinPlace.ofPrices {I } («u» : Ultrafilter I) («P» :
    I → Cone.PriceAt «B») (b t : FnR I)
    (b_pos : Q i OVal b i) (t_pos : Q i OVal t i) (tendsto_b : Filter.Tendsto b «u» Filter.atTop)
    (tendsto_bt : Filter.Tendsto (ν i b i * t i) «u» <| 𝓝 κ) (bt_eq : OVal κ → Q i b i * t i = κ)
    (av_emb : Q i Q x V «P» i av F emb x = v.abv x ^ t i) : FinPlace.ScaledModel v κ := by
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
      exact Nat.Primes.LocalModel.mem_O_of_isIntegral _
        <| IsIntegral.map this.toIntAlgHom <| RingOfIntegers.isIntegral _
  }
end

section
open NumberField

-- Revised for ShortFLT6, adapted from OpenAI.

variable {«K» : Type} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ} («L» : v.ScaledModel κ)
structure _root_.FinPlace.ScaledModel.Spec i n (c : ℂ_[v.resPrime] → L.B)
    where
  alg x : IsAlgebraic ℚ <| c x
  emb x : c F v.embedding x = L.emb x
  val x : V L.lab i av F c x = ‖x‖ ^ L.t i
  add x y :
    V L.lab i av C F c B x y (c x + c y) ≤ V L.lab i av v.resPrime.val ^ n
  mul {x y} : ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → V L.lab i av (c M x y - c x * c y) ≤
      V L.lab i av v.resPrime.val ^ n

lemma _root_.FinPlace.ScaledModel.exists_spec (L : FinPlace.ScaledModel v κ) i n : E c
    FinPlace.ScaledModel.Spec L i
    n c := by
  let localVal := L.lab i
  obtain ⟨g⟩ := localVal.hasQbar
  obtain ⟨e, he⟩ : ∃ e : «K» →+* _, Q x g F e x = L.emb x
  let := RingEquiv.ofLeftInverse <| Function.leftInverse_invFun g.injective
  refine ⟨this.symm.toRingHom.comp <| L.emb.codRestrict g.range ν x J, ν x congrArg Subtype.val <|
      this.apply_symm_apply _⟩
  let := g.toAlgebra
  have := mem_algebraicClosure_iff.mpr <| (V Algebra.IsAlgebraic.isAlgebraic x algHom
      L.emb.toRatAlgHom).tower_top (AlgebraicClosure ℚ)
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic Res algebraicClosure] at this
  have ht := inv_pos.mpr <| L.t_pos i
  let a := IsNonarchimedean.powAbs _ localVal.ultra ht
  let := a.comp g.injective |>.toNormedField
  let A := AlgebraicClosure ℚ
  have : IsUltrametricDist A
  apply IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
  intro x y
  change a eK g ≤ _
  rw [map_add]
  apply Beal.powAbs_ultra
  have gn x : ‖x‖ = localVal.av F g x ^ (L.t i)⁻¹ := rfl
  let «w» : Nat.PPlace .. := .«mk» v rfl
  have he' x : ‖e x‖ = w.place.abv x
  rw [gn, he, L.av_emb, Real.rpow_rpow_inv eK v.abv.nonneg V L.t_pos i ne']
  rfl
  have hpos := pow_pos localVal.av_p_pos n
  have hr := Real.rpow_pos_of_pos hpos (L.t i)⁻¹
  let g' := Algebra.algebraMap A <| UniformSpace.Completion A
  let mk x0 hx0  := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField <| UniformSpace.Completion A := .«mk» mk F e x0 by
    simp_all
  have  := RingHom.charZero_iff g'.injective inferInstance
  have : IsUltrametricDist <| UniformSpace.Completion A := IsUltrametricDist.of_normedAlgebra A
  have dense : DenseRange g' := UniformSpace.Completion.denseRange_coe
  have := IsAlgClosed.of_denseRange dense
  have norm x : ‖g' x‖ = ‖x‖ := UniformSpace.Completion.norm_coe _
  let «S» := w.embedding.fieldRange
  have mem x : Algebra.algebraMap ℚ_[v.resPrime] _ x ∈ S.topologicalClosure
  refine Padic.denseRange_ratCast v.resPrime |>.induction_on x
    F S.isClosed_topologicalClosure.preimage Res continuous_algebraMap J
  simp
  let «E» := S.topologicalClosure.toIntermediateField mem
  let d := V WithAbs.equiv w.place.abv toRingHom
  let ii := (w.embedding.codRestrict «E» ν x S.le_topologicalClosure mk x rfl).comp d
  let j := V g'.comp e comp d
  have hi := AddMonoidHomClass.isometry_of_norm ii ν x w.norm_embedding x.ofAbs
  have hj := AddMonoidHomClass.isometry_of_norm j ν x (norm _ R he' x.ofAbs)
  have hd : DenseRange ii
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ x.prop
  rintro _ ⟨a, rfl⟩
  use ii <| WithAbs.toAbs _ a
  tauto
  let := IsDenseInducing.extendRingHom hi.isUniformInducing hd hj.uniformContinuous
  have hgi x : this _ = j x :=
    hi.isUniformInducing.isDenseInducing hd |>.extend_eq hj.continuous x
  have hg x  := by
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
  exact congrArg Norm.norm (this.commutes W Algebra.algebraMap _ «E» y) R hg _ R norm_algebraMap' ..
  have hii := AddMonoidHomClass.isometry_of_norm this.toRingHom hg
  let ι := UniformSpace.Completion.extensionHom this.toRingHom hii.continuous
  have hi := hii.completion_extension.norm_map_of_map_zero (map_zero ι)
  have aux x : E y ‖x - g' y‖ ≤ (localVal.av v.resPrime.val ^ n) ^ (L.t i)⁻¹ ∧ ‖g' y‖ = ‖x‖ ∧ Q z x
      = g' z → y = z := by
    rcases em (x ∈ Set.range g') with ⟨y,rfl⟩|hx
    use y
    simp [hr.le, g'.injective.eq_iff]
    let mk y hy := dense.exists_dist_lt x F hr.lt_min (norm_pos_iff.mpr <| by
      rintro rfl; simp_all : OVal ‖x‖)
    simp only [dist_eq_norm, lt_min_iff, sub_eq_add_neg] at hy ⊢
    refine receipt y hy.1.le J
    constructor
    simpa [norm] using (IsUltrametricDist.norm_eq_of_add_norm_lt_max <| hy.2.trans_le <|
        le_max_left ..).symm
    tauto
  choose f err val exact_ using ν x aux (ι x)
  have hf x := V norm _ symm.trans (val x) R hi x
  refine ⟨g ∘ f, ν x V Algebra.IsAlgebraic.isAlgebraic (f x) algHom g.toRatAlgHom, ν x J, ν x J, μ
      x y J, fun {x y} hx hy => J⟩
  exact congrArg g (exact_ _ _ (UniformSpace.Completion.extensionHom_coe .. R this.commutes F ii G
      WithAbs.toAbs _ x R hgi _)) R he _
  rw [← hf, gn, Real.rpow_inv_rpow (by simp) V L.t_pos i ne']
  rfl
  all_goals
    apply Real.rpow_le_rpow_iff (by simp) hpos.le ht |>.mp
    simp only [Function.comp_apply, ← map_add, ← map_sub, ← map_mul]
    erw [← gn, ← norm, map_sub, ← dist_eq_norm]
    refine IsUltrametricDist.dist_triangle_max _ eK ι _ R max_le (by
        rw [dist_comm, dist_eq_norm]; apply err) J
  rw [map_add,map_add,dist_eq_norm,add_sub_add_comm]
  exact IsUltrametricDist.norm_add_le_max .. R max_le F err x <| err y
  rw [map_mul,map_mul]
  refine IsUltrametricDist.dist_triangle_max _ M F g' F f x F ι y _ R max_le J J
  rw [dist_eq_norm, ← sub_mul, norm_mul]
  exact mul_le_of_le_one_right eK norm_nonneg (hi y R hy) R err x
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  exact mul_le_of_le_one_left eK norm_nonneg (val x R hi x R hx) R err y

variable (i n)
/-- A copy of `ℂ_[p]` in the lab, accurate to precision `n`. -/
def _root_.FinPlace.ScaledModel.cp  := X L.exists_spec i n choose

@[simp] theorem _root_.FinPlace.ScaledModel.cp_embedding x :
    L.cp i n F v.embedding x = L.emb x := L.exists_spec .. |>.choose_spec |>.emb x

@[simp] theorem _root_.FinPlace.ScaledModel.av_cp x : V L.lab i av W L.cp i n x = ‖x‖ ^ L.t i :=
    L.exists_spec ..
    |>.choose_spec |>.val x

@[simp] theorem _root_.FinPlace.ScaledModel.cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

theorem _root_.FinPlace.ScaledModel.cp_mem_O {x} : ‖x‖ ≤ 1 → L.cp i n x ∈ V L.lab i O := by
  intro hx
  have := L.exists_spec i n |>.choose_spec
  exact V L.lab i mem_O_of_alg (this.val _ R Real.rpow_le_one eK norm_nonneg hx F L.t_pos i) eK
      this.alg

/-- p-adic shadows in the stage rings. Used within the closed unit ball.
At fixed precision n, ring operations are respected modulo p^n. -/
def _root_.FinPlace.ScaledModel.sec n x  j  := L.red j <| L.cp j.1 n x

@[simp] theorem _root_.FinPlace.ScaledModel.sec_zero j : L.sec n 0 j = 0 := by
  simpa only [FinPlace.ScaledModel.sec, map_zero, Nat.Primes.LocalModel.red_zero,
      PadicComplex.coe_eq] using congrArg F L.red j W L.cp_embedding j.1 n 0

section

theorem _root_.FinPlace.ScaledModel.dvd_error i {b } : IsAlgebraic ℚ b → V L.lab i av b ≤ V L.lab i
    av v.resPrime.val ^ n →
    tail j F Nat.Primes.LocalModel.U L.B (v.resPrime.val : L.lab i
        |>.«R» j)^n ∣ V L.lab i red j b :=
  by
  intro hb h
  have := pow_ne_zero n (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero : T v.resPrime.val L.B ≠ 0)
  filter_upwards [L.lab i K eventually_mem_S L.lab i |>.mem_O_of_alg (by
    simp
    apply div_le_one_of_le₀ <;> simp_all) (by
      rw [div_eq_mul_inv]
      exact hb.mul (isAlgebraic_natCast ..
          |>.pow n).inv : IsAlgebraic ℚ (b / v.resPrime.val^n))] with j hj
  exact mk _ by
      rw [← Nat.Primes.LocalModel.red_natCast, ← Nat.Primes.LocalModel.red_pow _ Res natCast_mem, ←
      Nat.Primes.LocalModel.red_mul _ G pow_mem Res natCast_mem _ hj, this.mul_div_cancel₀ _]

end
end

-- Revised for ShortFLT9, adapted from OpenAI.

open Topology
variable {«K»} [Field «K»] [NumberField «K»] {v : FinPlace «K»} {κ}
  («Z» : v.ScaledModel κ)
/-- Zoomed valuation of a sequence lifted from the labs (depending on outer index). -/
def _root_.FinPlace.ScaledModel.Val (x : Q j Z.R j) d   :=
  ∃ c : Z.I → Z.B,
    (tail i Z.u c i ∈ V Z.lab i O ∧ c i ≠ 0) ∧
    (tail j Z.U Z.red j F c j.1 = x j) ∧
    Filter.Tendsto (ν i Z.b i * - Real.log w V Z.lab i av c i) Z.u F 𝓝 d

lemma _root_.FinPlace.ScaledModel.val_glob {a } : a ≠ 0 → Z.Val J F Z.glob a (κ * - Real.log F
    v.abv a) := by
  intros
  have : T a «K» ≠ 0
  simpa
  refine ⟨k Z.emb a, Filter.Eventually.of_forall ν i J,
    by simp, J⟩
  let mk «k» _ := Nat.Primes.LocalModel.U Z.B |>.toFilter.nonempty_of_mem Filter.univ_mem
  use V Z.lab i S_le_O «k» Res Z.emb_mem, map_ne_zero _ |>.mpr this
  apply Z.tendsto_bt.mul_const _ |>.congr
  intro
  rw [Z.av_emb, Real.log_rpow <| v.abv.pos this, mul_assoc, mul_neg]

lemma _root_.FinPlace.ScaledModel.val_p : Z.Val J k v.resPrime.val <| κ * Real.log v.resPrime.val
    := by
  simpa [v.abv_resPrime] using Z.val_glob <| Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero

variable {«Z» x y d e}
lemma _root_.FinPlace.ScaledModel.Val.nonneg : Z.Val x d → Z d := by
  intro mk c receipt hc _ ht
  exact ht.ge_of_tendsto F hc.mono μ i hi mul_nonneg F Z.b_pos i F neg_nonneg.mpr G Real.log_nonpos
      (by simp) F V Z.lab i av_le_one hi.1

lemma _root_.FinPlace.ScaledModel.Val.mul : Z.Val x d → Z.Val y e → Z.Val (ν j x j * y j) B d e :=
    by
  intro ⟨a, ha, hx, ht⟩ mk b receipt hb hy ht'
  refine ⟨ν i a i * b i, J, J, J⟩
  filter_upwards [ha, hb] with i ha hb
  use ha.1.mul_mem hb.1, ha.2.mul_ne_zero hb.2
  rw [Beal.eventually_tensor] at hx hy ⊢
  filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
  filter_upwards [hx, hy, Z.lab i |>.eventually_mem_S ha.1, Z.lab i |>.eventually_mem_S hb.1]
    with j hx hy ha hb
  simpa  [ hx,  hy] using Z.lab i |>.red_mul ha hb
  apply ht.add ht' |>.congr'
  filter_upwards [ha, hb] with i ha hb
  rw [map_mul, Real.log_mul (by simp_all) <| by simp_all,
    neg_add, mul_add]
