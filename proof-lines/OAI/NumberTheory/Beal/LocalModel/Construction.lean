-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.NumberTheory.Beal.Profile.ProductBinary
noncomputable section
  -- Revised for ShortFLT9, adapted from OpenAI.
theorem _root_.Ultrafilter.not_countableInterFilter_iff_exists_tendsto_atTop {ι}
    (u : Ultrafilter ι) :
    ¬CountableInterFilter u.toFilter ↔ ∃ f : FnN ι, Filter.Tendsto f u Filter.atTop := by
  classical
  constructor
  · refine fun hu => by_contra fun hn => hu ⟨fun S hS hmem => by_contra fun h => ?_⟩
    let := hS.toEncodable
    have hmiss x (hx : x ∉ ⋂₀ S) : ∃ s : S, x ∉ s.val := by simp_all
    let f x := if hx : _ then Encodable.encode (hmiss x hx).choose else 0
    refine hn ⟨f, Filter.tendsto_atTop.mpr fun n => ?_⟩
    filter_upwards [((Filter.eventually_all_finite
              ((Set.finite_lt_nat n).preimage Encodable.encode_injective.injOn)).mpr
          (by simp_all) :
        ∀ᶠ x in u, ∀ s : S, _ → x ∈ s.val),
      (Ultrafilter.eventually_not.mpr h : ∀ᶠ x in u, x ∉ ⋂₀ S)]
    grind
  · rintro ⟨f, hf⟩ h
    let ⟨x, hx⟩ := eventually_countable_forall.mpr (Filter.tendsto_atTop.mp hf) |>.exists
    exact Nat.not_succ_le_self.infer1 (by solve_by_elim)
variable {K : Type}
section
open NumberField Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
variable [Field K] [NumberField K] (v : FinPlace K)
structure _root_.FinPlace.ScaledModel κ where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  emb : K →+* B
  I
  /-- Outer (zoom) ultrafilter -/
  u : Ultrafilter I
  lab : I → v.resPrime.LocalModel B
  b : I → ℝ
  b_pos : ∀ i, 0 < b i
  t : I → ℝ
  t_pos : ∀ i, 0 < t i
  tendsto_b : Filter.Tendsto b u Filter.atTop
  tendsto_bt : Filter.Tendsto (fun i => b i * t i) u <| 𝓝 κ
  bt_eq (hκ : 0 < κ) i : b i * t i = κ
  av_emb i x : (lab i).av (emb x) = v.abv x ^ t i
  emb_mem (x : 𝓞 K) i j : emb x ∈ (lab i).S j
attribute [instance] FinPlace.ScaledModel.field FinPlace.ScaledModel.charZero
variable {κ v} (L : v.ScaledModel κ)
def _root_.FinPlace.ScaledModel.nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => mul_pos (L.b_pos i) <| L.t_pos i
abbrev _root_.FinPlace.ScaledModel.ι :=
  L.I × Nat.Primes.LocalModel.ι L.B
abbrev _root_.FinPlace.ScaledModel.U : Ultrafilter L.ι :=
  L.u.bealTensor (Nat.Primes.LocalModel.U L.B)
theorem _root_.FinPlace.ScaledModel.tendsto_fst :
    L.U.toFilter.Tendsto Prod.fst L.u.toFilter := fun s hs => (by simpa [Beal.eventually_tensor] :
        ∀ᶠ j in L.U.toFilter, _)
instance _root_.FinPlace.ScaledModel.countablyIncomplete :
    Fact ¬CountableInterFilter L.U.toFilter :=
  ⟨L.U.not_countableInterFilter_iff_exists_tendsto_atTop.mpr
      ⟨_, tendsto_nat_floor_atTop.comp (L.tendsto_b.comp L.tendsto_fst)⟩⟩
variable (j : L.ι)
abbrev _root_.FinPlace.ScaledModel.R :=
  L.lab j.1 |>.R j.2
abbrev _root_.FinPlace.ScaledModel.red : L.B → L.R j :=
  L.lab j.1 |>.red j.2
def _root_.FinPlace.ScaledModel.glob : 𝓞 K →+* L.R j :=
  L.lab j.1 |>.π j.2 |>.comp <| L.emb.comp.infer1 |>.codRestrict _ fun x => L.emb_mem ..
theorem _root_.FinPlace.ScaledModel.red_emb (x : 𝓞 K) : L.red j (L.emb x) = L.glob j x :=
  L.lab.infer1 |>.red_of_mem _
end
section
  -- From OAI/NumberTheory/Beal/ScaledModel/Series.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- From OAI/NumberTheory/Beal/Profile/Definitions.lean:
  -- Revised for ShortFLT9, adapted from OpenAI.
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {K₁} [Field K₁] [NumberField K₁] {v : FinPlace K₁} {κ} (Z : v.ScaledModel κ)
abbrev _root_.FinPlace.ScaledModel.series : Z.U.Series :=
  ⟨fun j => Z.lab j.1 |>.toPriceAt.lab⟩
def _root_.FinPlace.ScaledModel.win I (S : Profile.Shape) :
    ℝ → (ℝ → ℝ) → Cone.Sector.Probe Z.series I fun xc => S.X (Z.R xc) := fun a f =>
  Z.u.probePack fun i => Z.lab i |>.raster I S a (f <| Z.b i * ·)
def _root_.FinPlace.ScaledModel.view (c : Beal.Cut) (S : Profile.Shape) :
    ℝ → (ℝ → ℝ) → c.I.Probe Z.series fun xc => S.X (Z.R xc) := fun a f =>
  Z.win c.J S a f |>.focus _ a.coneUp
end
section
open Polynomial
  -- Revised for ShortFLT9, adapted from OpenAI.
variable {B} [Field B] (p : Nat.Primes) (P : Cone.PriceAt B) {S} (hS : S ≤ P.int)
  (n : ℕ)
def _root_.Nat.Primes.constructionBall : Ideal S
    where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' hx hy := P.ultra .. |>.trans (hx.max_le hy)
  zero_mem' := (map_zero P.av).le.trans (by simp)
  smul_mem' r x
    hx :=
    (map_mul P.av (r : B) x).le.trans
      ((mul_le_of_le_one_left P.av.nonneg.infer1 (hS r.property)).trans hx)
abbrev _root_.Nat.Primes.RingAt :=
  S ⧸ p.constructionBall P hS n
abbrev _root_.Nat.Primes.construction_π : S →+* p.RingAt P hS n :=
  Ideal.Quotient.mk.infer1
theorem _root_.Nat.Primes.cast_pow : ((p.val ^ n :) : p.RingAt P hS n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simp : _ ≤ P.av p.val ^ n)
def _root_.Nat.Primes.scalars :=
  integralClosure ℤ (p.RingAt P le_rfl 1) |>.toSubring.comap
      (p.construction_π P le_rfl 1) |>.map
    P.int.subtype
theorem _root_.Nat.Primes.LocalModel.Construction.scalars_le_int : p.scalars P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  simp
variable [CharZero B]
theorem _root_.Nat.Primes.exists_of_price P (hp : P.av p.val < 1)
    (halg : Nonempty <| AlgebraicClosure ℚ →+* B) (base : Finset B) :
    ∃ L : Nat.Primes.LocalModel B p,
      L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  have az {S} (hS : S ≤ P.int) n x (f : ℤ[X]) :
    aeval (p.construction_π P hS n x) f = 0 ↔
      P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
    erw [aeval_algHom_apply (f := Nat.Primes.construction_π .. |>.toIntAlgHom),
      aeval_algHom_apply S.subtype.toIntAlgHom]
    exact Ideal.Quotient.eq_zero_iff_mem
  have auxLemma {x} hx : x ∈ p.scalars P
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)) hx
  let : P.int := .mk x hx.le
  refine ⟨this, ⟨_, by simp, az le_rfl 1 this (X ^ k) |>.mpr ?_⟩, rfl⟩
  simpa using hk.le
  let := p.scalars P
  let s (i : Nat.Primes.LocalModel.ι B) :=
    ((base : Set B) ∪ (fun f : ℕ → B => f i.prec) '' i.2) ∩ this
  have hs i : s i |>.Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S i := Subring.closure <| s i
  have hO i : S i ≤ this := Subring.closure_le.mpr (by grind)
  have hS i := Trans.trans (hO i) Nat.Primes.LocalModel.Construction.scalars_le_int.infer2
  have hft i : Algebra.FiniteType ℤ <| S i :=
    Subalgebra.fg_iff_finiteType.infer1
      (Subalgebra.fg_def.mpr ⟨_, by solve_by_elim, Algebra.adjoin_int.infer1⟩)
  have fin i : Finite (p.RingAt P (hS i) i.prec)
  let n := i.prec
  have auxLemma x : IsIntegral ℤ <| p.construction_π P (hS i) n x
  let ⟨y, hy, he⟩ := hO i x.property
  let ⟨f, hf, hy⟩ := hy
  have := (az ..) hy
  use f ^ n, hf.pow.infer1, az .. |>.mpr ?_
  simp_all [pow_le_pow_left₀]
  have :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨⟨Ideal.Quotient.mk_surjective.forall.mpr auxLemma⟩,
        Algebra.FiniteType.of_surjective (Nat.Primes.construction_π ..).toIntAlgHom
          Ideal.Quotient.mk_surjective⟩
  let :=
    (ZMod.castHom (ringChar.dvd (Nat.Primes.cast_pow ..)) (p.RingAt P (hS i) n)).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ
  exact Module.finite_of_finite (p.val ^ n).ZMod
  refine
    ⟨.mk P hp halg this Nat.Primes.LocalModel.Construction.scalars_le_int.infer2 auxLemma ?_
        S hO (fun x hx =>
        Nat.eventually_ge_mem 0 _ |>.mono fun _ hi =>
          Subring.subset_closure
            ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, by solve_by_elim⟩)
        (fun i => Nat.Primes.RingAt ..) (fun i => p.construction_π P (by solve_by_elim) _) (fun _ =>
        Ideal.Quotient.mk_surjective) fun _ => Ideal.Quotient.eq_zero_iff_mem,
      rfl, fun _ hx ho _ => Subring.subset_closure <| by solve_by_elim⟩
  intro x hx ha
  let := IsLocalization.isAlgebraic ℚ <| nonZeroDivisors ℤ
  let ⟨f, hn, he⟩ := ha.restrictScalars ℤ
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  have := (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr (hn.mt content_eq_zero_iff.mp))
  refine ⟨.mk x hx, ?_, rfl⟩
  let := Fact.mk p.property
  let :=
    (ZMod.castHom (ringChar.dvd (by simpa using p.cast_pow P le_rfl 1))
        (p.RingAt P le_rfl 1)).toAlgebra
  exact
    isIntegral_trans.infer1
      (by refine
            ⟨f.primPart.map _, ?_, by
              rw [aeval_map_algebraMap]
              simp [*]⟩
          intro h
          refine
            (Nat.prime_iff_prime_int.mp p.property).not_isUnit
              (f.isPrimitive_primPart.infer1 <| C_dvd_iff_dvd_coeff.infer2 |>.mpr fun i => ?_)
          apply ZMod.intCast_zmod_eq_zero_iff_dvd.infer2.mp
          simpa using congrArg (·.coeff i) h : IsAlgebraic (ZMod p.val) _).isIntegral
def _root_.Nat.Primes.LocalModel.withPrice {p} (L : Nat.Primes.LocalModel B p) P
    (h : L.toPriceAt = P) :=
  { L with
    toPriceAt := P
    av_p_lt := h ▸ L.av_p_lt
    O_le_int := h ▸ L.O_le_int
    mem_O_of_lt := h ▸ L.mem_O_of_lt
    mem_O_of_alg := h ▸ L.mem_O_of_alg
    π_eq_zero := h ▸ L.π_eq_zero }
end
variable [Field K] [NumberField K]
section
  -- Revised for ShortFLT9, adapted from OpenAI.
open NumberField Topology Classical
variable (v κ) {B : Type} [Field B] [CharZero B] (emb : K →+* B) (hq)
def _root_.FinPlace.ofPrices {I} (u : Ultrafilter I) (P : I → Cone.PriceAt B) (b t : FnR I) :
    (∀ i, 0 < b i) → (∀ i, 0 < t i) → Filter.Tendsto b u Filter.atTop → (Filter.Tendsto
    (fun i => b i * t i) u <| 𝓝 κ) → (0 < κ → ∀ i, b i * t i = κ) → (∀ i x, (P i).av (emb x)
    = v.abv x ^ t i) → FinPlace.ScaledModel v κ :=
  by
  intro b_pos t_pos tendsto_b tendsto_bt bt_eq av_emb
  have hp z : (P z).av v.resPrime.val < 1
  simpa only [← map_natCast emb, av_emb] using Real.rpow_lt_one v.abv.nonneg.infer1
      v.abv_resPrime_lt_one <| t_pos z
  exact
    { B, emb, I, u
      lab i := ((Nat.Primes.exists_of_price _ _) (hp i) hq _).choose.withPrice (P i) (by grind)
      b
      t
      b_pos
      t_pos
      tendsto_b
      tendsto_bt
      bt_eq
      av_emb
      emb_mem x z
        j := by
        let := emb.comp <| Algebra.algebraMap (𝓞 K) K
        change this x ∈ _
        rw [← NumberField.RingOfIntegers.basis K |>.sum_repr x, map_sum]
        apply Subring.sum_mem
        intros
        rw [map_zsmul]
        apply Subring.zsmul_mem
        refine ((Nat.Primes.exists_of_price _ _) (hp z) hq _).choose_spec.2 _ ?_ ?_ j
        exact Finset.mem_image.mpr (by solve_by_elim)
        exact
          Nat.Primes.LocalModel.mem_O_of_isIntegral _
            (IsIntegral.map this.toIntAlgHom NumberField.RingOfIntegers.isIntegral.infer1) }
end
  -- Revised for ShortFLT6, adapted from OpenAI.
variable {v : FinPlace K} {κ} (L : v.ScaledModel κ) (i₁ n₁)
structure _root_.FinPlace.ScaledModel.Spec i n (c : ℂ_[v.resPrime] → L.B) where
  alg x : IsAlgebraic ℚ <| c x
  emb x : c (v.embedding x) = L.emb x
  val x : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add x y : (L.lab i).av (c (x + y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} :
    ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (L.lab i).av (c (x * y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n
lemma _root_.FinPlace.ScaledModel.exists_spec i n : ∃ c, FinPlace.ScaledModel.Spec L i n c := by
  let localVal := L.lab i
  obtain ⟨g⟩ := localVal.hasQbar
  obtain ⟨e, he⟩ : ∃ e : K →+* _, ∀ x, g (e x) = L.emb x
  let := RingEquiv.ofLeftInverse <| Function.leftInverse_invFun g.injective
  refine
    ⟨this.symm.toRingHom.comp (L.emb.codRestrict g.range fun x => ?_), fun x =>
      congrArg Subtype.val this.apply_symm_apply.infer1⟩
  let := g.toAlgebra
  have :=
    mem_algebraicClosure_iff.mpr <|
      ((Algebra.IsAlgebraic.isAlgebraic x).algHom L.emb.toRatAlgHom).tower_top
        (AlgebraicClosure ℚ)
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ..)] at this
  have ht := inv_pos.mpr <| L.t_pos i
  let a := IsNonarchimedean.powAbs.infer1 localVal.ultra ht
  let := a.comp g.injective |>.toNormedField
  let A := AlgebraicClosure ℚ
  have : IsUltrametricDist A
  refine IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr fun x y => (?_ : a
      (g _) ≤ _)
  rw [map_add]
  apply Beal.powAbs_ultra
  have gn x : ‖x‖ = localVal.av (g x) ^ (L.t i)⁻¹ := rfl
  let w : Nat.PPlace .. := .mk v rfl
  have he' x : ‖e x‖ = w.place.abv x
  rw [gn, he, L.av_emb, Real.rpow_rpow_inv (by positivity) (by grind)]
  rfl
  have hpos := pow_pos localVal.av_p_pos n
  have hr := Real.rpow_pos_of_pos hpos (L.t i)⁻¹
  let g' := Algebra.algebraMap A <| UniformSpace.Completion A
  let ⟨x0, hx0⟩ := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField <| UniformSpace.Completion A := .mk ⟨e x0, by simp_all⟩
  have := RingHom.charZero_iff g'.injective inferInstance
  have : IsUltrametricDist <| UniformSpace.Completion A := IsUltrametricDist.of_normedAlgebra A
  have dense : DenseRange g' := UniformSpace.Completion.denseRange_coe
  have := IsAlgClosed.of_denseRange dense
  have norm x : ‖g' x‖ = ‖x‖ := UniformSpace.Completion.norm_coe.infer1
  let S := w.embedding.fieldRange
  have mem x : Algebra.algebraMap ℚ_[v.resPrime] _ x ∈ S.topologicalClosure
  refine
    Padic.denseRange_ratCast v.resPrime |>.induction_on x
      (S.isClosed_topologicalClosure.preimage (by fun_prop)) ?_
  simp
  let E := S.topologicalClosure.toIntermediateField mem
  let := (WithAbs.equiv w.place.abv).toRingHom
  let ii := (w.embedding.codRestrict E fun x => S.le_topologicalClosure <| .intro x rfl).comp this
  let j := (g'.comp e).comp this
  have hi := AddMonoidHomClass.isometry_of_norm ii fun x => w.norm_embedding x.ofAbs
  have hj := AddMonoidHomClass.isometry_of_norm j fun x => norm.infer1.trans (he' x.ofAbs)
  have hd : DenseRange ii := fun x => by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    apply closure_mono _ x.prop
    rintro _ ⟨a⟩
    exact ⟨ii <| WithAbs.toAbs.infer1 a, by tauto⟩
  let := IsDenseInducing.extendRingHom hi.isUniformInducing hd hj.uniformContinuous
  have hgi x : this _ = j x :=
    hi.isUniformInducing.isDenseInducing hd |>.extend_eq hj.continuous x
  have hg x := by
    have : Continuous this :=
      uniformContinuous_uniformly_extend hi.isUniformInducing hd
          hj.uniformContinuous |>.continuous
    refine hd.induction_on x (isClosed_eq this.norm continuous_norm) fun a => ?_
    rw [hgi]
    exact Trans.trans (by solve_by_elim) (Trans.trans
        (by solve_by_elim) w.norm_embedding.infer1.symm)
  let := this.toAlgebra
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr this.algebraMap.injective
  let : v.resPrime.val.PadicAlgCl →ₐ[E] UniformSpace.Completion A := IsAlgClosed.lift
  have hg x : NumberField.place this.toRingHom x = spectralNorm ℚ_[v.resPrime] _ x
  apply spectralNorm_unique_field_norm_ext
  intro y
  exact
    Trans.trans (congrArg Norm.norm (this.commutes (Algebra.algebraMap _ E y)))
      (Trans.trans hg.infer1 (by simp))
  have hii := AddMonoidHomClass.isometry_of_norm this.toRingHom hg
  let ι := UniformSpace.Completion.extensionHom this.toRingHom hii.continuous
  have hi := hii.completion_extension.norm_map_of_map_zero (map_zero ι)
  have aux x :
    ∃ y,
      ‖x - g' y‖ ≤ (localVal.av v.resPrime.val ^ n) ^ (L.t i)⁻¹ ∧
        ‖g' y‖ = ‖x‖ ∧ ∀ z, x = g' z → y = z := by
    rcases em <| x ∈ Set.range g' with ⟨y, rfl⟩ | hx
    simp [hr.le, g'.injective.eq_iff]
    have hx' : x ≠ 0 := fun e => hx ⟨0, (map_zero g').trans e.symm⟩
    let ⟨y, hy⟩ := dense.exists_dist_lt x (hr.lt_min (norm_pos_iff.mpr hx'))
    simp [dist_eq_norm, sub_eq_add_neg] at hy ⊢
    exact .intro y <| .intro hy.1.le ⟨by
      simpa using
      (IsUltrametricDist.norm_eq_of_add_norm_lt_max (hy.2.trans_le
          le_max_left.infer2)).symm, by tauto⟩
  choose f err val exact_ using fun x => aux (ι x)
  have hf x := Trans.trans (norm.infer1.symm.trans (val x)) (by solve_by_elim)
  refine
    ⟨g ∘ f, fun x => Algebra.IsAlgebraic.isAlgebraic.infer1.algHom g.toRatAlgHom, fun x => ?_,
      fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  exact
    Trans.trans
      (congrArg g
        (exact_ _ _
          (Trans.trans (UniformSpace.Completion.extensionHom_coe ..)
            (Trans.trans (this.commutes (ii (WithAbs.toAbs.infer1 x))) (by solve_by_elim)))))
      (by solve_by_elim)
  rw [hf.infer1.symm, gn, Real.rpow_inv_rpow (by simp) (L.t_pos i).ne']
  rfl
  all_goals
    apply Real.rpow_le_rpow_iff (by simp) hpos.le ht |>.mp
    simp only [Function.comp_apply, map_add.infer3.symm, map_sub.infer3.symm, map_mul.infer3.symm]
    erw [← gn, ← norm, map_sub, dist_eq_norm.infer2.symm]
    refine
      Trans.trans (IsUltrametricDist.dist_triangle_max.infer1 (ι _) _)
        (max_le
          (by
            rw [dist_comm, dist_eq_norm]
            apply err)
          ?_)
  simpa [dist_eq_norm, add_sub_add_comm] using
    Trans.trans IsUltrametricDist.norm_add_le_max.infer2 (max_le (err x) <| err y)
  simp
  apply Trans.trans (IsUltrametricDist.dist_triangle_max.infer1 (g' (f x) * ι y) _) max_le.infer2
  simpa [dist_eq_norm, sub_mul.infer3.symm] using
    Trans.trans (mul_le_of_le_one_right norm_nonneg.infer1 (by simp_all)) (by solve_by_elim)
  simpa [dist_eq_norm, mul_sub.infer3.symm] using
    Trans.trans (mul_le_of_le_one_left norm_nonneg.infer1 (by simp_all)) (by solve_by_elim)
def _root_.FinPlace.ScaledModel.cp :=
  (L.exists_spec i₁ n₁).choose
theorem _root_.FinPlace.ScaledModel.cp_embedding x : L.cp i₁ n₁ (v.embedding x) = L.emb x :=
  L.exists_spec .. |>.choose_spec.emb x
theorem _root_.FinPlace.ScaledModel.av_cp x : (L.lab i₁).av (L.cp i₁ n₁ x) = ‖x‖ ^ L.t i₁ :=
  L.exists_spec .. |>.choose_spec.val x
theorem _root_.FinPlace.ScaledModel.cp_one : L.cp i₁ n₁ 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i₁ n₁ 1
theorem _root_.FinPlace.ScaledModel.cp_mem_O {x} : ‖x‖ ≤ 1 → L.cp i₁ n₁ x ∈ (L.lab i₁).O :=
    fun hx => by
  have := L.exists_spec i₁ n₁ |>.choose_spec
  exact
    (L.lab i₁).mem_O_of_alg
      (Trans.trans this.val.infer1 (Real.rpow_le_one (by positivity) hx
          (L.t_pos i₁))) this.alg.infer1
def _root_.FinPlace.ScaledModel.sec x j :=
  L.red j <| L.cp j.1 n₁ x
theorem _root_.FinPlace.ScaledModel.sec_zero j : L.sec n₁ 0 j = 0 := by
  simpa [FinPlace.ScaledModel.sec] using congrArg L.red.infer1 (L.cp_embedding j.1 n₁ 0)
theorem _root_.FinPlace.ScaledModel.dvd_error i {b} (hb : IsAlgebraic ℚ b) (h : (L.lab i).av b ≤
    (L.lab i).av v.resPrime.val ^ n₁) : ∀ᶠ j in Nat.Primes.LocalModel.U L.B,
          (v.resPrime.val : (L.lab i).R j) ^ n₁ ∣ (L.lab i).red j b := by
  have :=
    pow_ne_zero n₁ (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero : (v.resPrime.val : L.B) ≠ 0)
  filter_upwards [(L.lab i).eventually_mem_S
      (L.lab i |>.mem_O_of_alg
        (by
          simpa using div_le_one_of_le₀ h (by positivity))
        (by
          simpa [div_eq_mul_inv] using hb.mul (isAlgebraic_natCast.infer1 |>.pow n₁).inv :
          IsAlgebraic ℚ <| b / v.resPrime.val ^ n₁))] with
    j hj
  exact
    ⟨_, by
      rw [Nat.Primes.LocalModel.red_natCast.infer3.symm, ←
        Nat.Primes.LocalModel.red_pow.infer1 (by simp), ←
        Nat.Primes.LocalModel.red_mul.infer1 (pow_mem (by simp) _) hj, this.mul_div_cancel₀]
        -- Revised for ShortFLT9, adapted from OpenAI.
        ⟩
open Topology
def _root_.FinPlace.ScaledModel.Val (x : ∀ j, _) d :=
  ∃ c : L.I → L.B,
    (∀ᶠ i in L.u, c i ∈ (L.lab i).O ∧ c i ≠ 0) ∧
      (∀ᶠ j in L.U, L.red j (c j.1) = x j) ∧
        Filter.Tendsto (fun i => L.b i * -Real.log ((L.lab i).av (c i))) L.u (𝓝 d)
attribute [simp] FinPlace.ScaledModel.red_emb FinPlace.ScaledModel.av_cp
  FinPlace.ScaledModel.cp_one FinPlace.ScaledModel.sec_zero
lemma _root_.FinPlace.ScaledModel.val_glob {a} :
    a ≠ 0 → L.Val (fun xc => L.glob xc a) (κ * -Real.log (v.abv a)) := by
  intros
  have : _
  simpa
  refine ⟨L.emb a, Filter.Eventually.of_forall fun i => ?_, by simp, ?_⟩
  let ⟨k, _⟩ := Nat.Primes.LocalModel.U L.B |>.toFilter.nonempty_of_mem Filter.univ_mem
  use (L.lab i).S_le_O k L.emb_mem.infer3, by simp_all
  exact L.tendsto_bt.mul_const.infer1 |>.congr fun _ => by rw [L.av_emb, Real.log_rpow <|
      by simp_all, mul_assoc, mul_neg]
lemma _root_.FinPlace.ScaledModel.val_p :
    (L.Val fun _ => v.resPrime.val) <| κ * Real.log v.resPrime.val := by
  simpa [v.abv_resPrime] using L.val_glob <| Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero
variable {x y d e L}
lemma _root_.FinPlace.ScaledModel.Val.nonneg : L.Val x d → 0 ≤ d := fun ⟨c, hc, _, ht⟩ => by
  exact
  ht.ge_of_tendsto
    (hc.mono fun i hi =>
      mul_nonneg (L.b_pos i)
        (neg_nonneg.mpr (Real.log_nonpos (by simp) ((L.lab i).av_le_one hi.1))))
lemma _root_.FinPlace.ScaledModel.Val.mul :
    L.Val x d → L.Val y e → L.Val (fun j => x j * y j) (d + e) := by
  intro ⟨a, ha, hx, ht⟩ ⟨b, hb, hy, ht'⟩
  use fun i => a i * b i, ?_, ?_, ?_
  filter_upwards [ha, hb] with i ha hb
  use ha.1.mul_mem hb.1, by grind
  rw [Beal.eventually_tensor] at hx hy ⊢
  filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
  filter_upwards [hx, hy, L.lab i |>.eventually_mem_S ha.1,
    L.lab i |>.eventually_mem_S hb.1] with j hx hy ha hb
  simpa [hx, hy] using L.lab i |>.red_mul ha hb
  apply ht.add ht' |>.congr'
  filter_upwards [ha, hb] with i ha hb
  rw [map_mul, Real.log_mul (by simp_all) (by simp_all), neg_add, mul_add]
