import OAI.Choices
import OAI.Determined
import OAI.Injective
import OAI.Lets
import OAI.Proofs
import OAI.Short

/-!
# Compacting the library part of a closed proof

The command `compact_proof` rewrites the declarations of the project. On the board
"from the axioms" every declaration the theorem depends on is charged, including those
of the library. The command `compact_base` applies the same passes to the theorems of
the dependency closure. A theorem with a new proof needs a new name, and so does a
definition that refers to it: such a definition is checked again under a fresh name.
The statement, mutual and nested types, and the operations on natural numbers that the
kernel evaluates by name keep their names, and so does everything they refer to.

`OAI.Choices` and `OAI.Lets` record what a search over the whole closure found: the form of
each proof, the lemmas and definitions to fold into their users, the steps to drop and the
local definitions to expand. A wrong record gives a longer proof, never a wrong one.
-/

namespace ShortFLT.Base
open Lean ShortFLT.Proofs

/-- Library theorems and the shorter proofs of the same statements in `OAI.Short`
and `OAI.Injective`. -/
def shorter : List (Name × Name) :=
  ShortFLT.Library.determined.map (fun n => (n, `ShortFLT.Library ++ n)) ++
  [(`fermatLastTheoremThree, `ShortFLT.Library.flt3),
    (`fermatLastTheoremFour, `ShortFLT.Library.flt4),
    (`ContinuousMap.abs_mem_subalgebra_closure, `ShortFLT.Library.absC),
    (`Complex.exists_root, `ShortFLT.Library.root),
    (`dense_differentiableAt_norm, `ShortFLT.Library.dnorm),
    (`DifferentiableAt.norm, `ShortFLT.Library.dnormf),
    (`Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing, `ShortFLT.Library.idem),
    (`Cardinal.exists_infinite_fiber, `ShortFLT.Library.fiber),
    (`Function.Exact.split_tfae', `ShortFLT.Library.split),
    (`Matrix.det_vandermonde, `ShortFLT.Library.vander),
    (`Submodule.FG.exists_rTensor_fg_inclusion_eq, `ShortFLT.Library.fgten),
    (`Real.hasDerivAt_sqrt, `ShortFLT.Library.hsqrt),
    (`NumberField.prod_abs_eq_one, `ShortFLT.Library.prodf),
    (`Complex.hasStrictDerivAt_exp, `ShortFLT.Library.sexp),
    (`Bool.instFinite, `ShortFLT.Library.boolF),
    (`integral_gaussian_sq_complex, `ShortFLT.Library.gsq),
    (`integrableOn_rpow_mul_exp_neg_rpow, `ShortFLT.Library.gint),
    (`InnerProductSpace.volume_ball_of_dim_even, `ShortFLT.Library.ballw),
    (`IsFractionRing.isAlgebraic_iff, `ShortFLT.Library.algfrac),
    (`instCountable_of_discrete_submodule, `ShortFLT.Library.ctbl),
    (`IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq,
      `ShortFLT.Library.primeCompl),
    (`Algebra.norm_eq_prod_embeddings, `ShortFLT.Library.normEmb),
    (`trace_eq_sum_embeddings, `ShortFLT.Library.traceEmb),
    (`IsAlgClosed.of_denseRange, `ShortFLT.Library.algDense),
    (`Real.tendsto_one_add_div_pow_exp, `ShortFLT.Library.powexp),
    (`HasFPowerSeriesAt.hasFDerivAt, `ShortFLT.Library.hasF),
    (`OrthonormalBasis.volume_parallelepiped, `ShortFLT.Library.volpar),
    (`circleIntegral.integral_sub_inv_of_mem_ball, `ShortFLT.Library.cinv2),
    (`DiffContOnCl.circleIntegral_sub_inv_smul, `ShortFLT.Library.cauchyF),
    (`DifferentiableOn.analyticAt, `ShortFLT.Library.analyticD),
    (`Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt,
      `ShortFLT.Library.punct),
    (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le, `ShortFLT.Library.derivle),
    (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn, `ShortFLT.Library.rectZ),
    (`tendsto_card_div_pow_atTop_volume', `ShortFLT.Library.latvol),
    (`IsSepClosed.hasEnoughRootsOfUnity, `ShortFLT.Library.rootsU),
    (`Complex.Convex.rectangle_subset, `ShortFLT.Library.rectS),
    (`interior_convexHull_nonempty_iff_affineSpan_eq_top, `ShortFLT.Library.intHull),
    (`riesz_extension, `ShortFLT.Library.riesz),
    (`Polynomial.factor_dvd_of_not_isUnit, `ShortFLT.Library.factorD),
    (`IsAlgClosed.of_exists_root, `ShortFLT.Library.algRoot),
    (`Real.map_matrix_volume_pi_eq_smul_volume_pi, `ShortFLT.Library.detVol),
    (`affineSpan_eq_top_of_nonempty_interior, `ShortFLT.Library.intSpan),
    (`IsIntegral.of_finite, `ShortFLT.Library.intFin),
    (`ArithmeticFunction.coe_zeta_mul_coe_moebius, `ShortFLT.Library.zetaMu),
    (`InnerProductSpaceable.add_left, `ShortFLT.Library.innerAdd),
    (`integral_comp_neg_Iic, `ShortFLT.Library.negIic),
    (`integrableOn_exp_neg_Ioi, `ShortFLT.Library.expNeg),
    (`integrable_rpow_mul_exp_neg_mul_sq, `ShortFLT.Library.rpowGauss),
    (`tendsto_integral_comp_smul_smul_of_integrable', `ShortFLT.Library.peak),
    (`Real.fourier_bilin_convolution_eq_integral, `ShortFLT.Library.fourConv),
    (`IsIntegralClosure.isNoetherian, `ShortFLT.Library.intNoeth),
    (`Matrix.vecMul_surjective_iff_isUnit, `ShortFLT.Library.vmUnit),
    (`commRing_strongRankCondition, `ShortFLT.Library.strongRank),
    (`instSeparatingDual, `ShortFLT.Library.sepDual),
    (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le, `ShortFLT.Library.ftc2),
    (`Complex.dist_le_div_mul_dist_of_mapsTo_ball, `ShortFLT.Library.schwarz),
    (`Equiv.Perm.sign_prodExtendRight, `ShortFLT.Library.signExt),
    (`Equiv.Perm.sign_eq_sign_of_equiv, `ShortFLT.Library.signConj),
    (`LinearMap.trace_comp_comm', `ShortFLT.Library.traceComm),
    (`differentiableAt_inv, `ShortFLT.Library.diffInv),
    (`instFiniteAlgHomOfFinite, `ShortFLT.Library.finAlgHom),
    (`Complex.IsConservativeOn.hasDerivAt_wedgeIntegral, `ShortFLT.Library.wedgeD),
    (`Cardinal.mul_eq_self, `ShortFLT.Library.cardSq),
    (`minpoly.exists_algEquiv_of_root', `ShortFLT.Library.conjRoot),
    (`normalClosure.normal, `ShortFLT.Library.normClos),
    (`spectralNorm_eq_iSup_of_finiteDimensional_normal, `ShortFLT.Library.specSup),
    (`NumberField.InfinitePlace.mk_eq_iff, `ShortFLT.Library.mkEq),
    (`exists_dual_vector, `ShortFLT.Library.dualVec),
    (`NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt, `ShortFLT.Library.idealLt),
    (`Submodule.nonempty_basis_of_pid, `ShortFLT.Library.basisPid),
    (`cardQuot_mul, `ShortFLT.Library.cardMul),
    (`tendsto_smoothingFun_of_map_one_le_one, `ShortFLT.Library.smTends),
    (`isNonarchimedean_smoothingFun, `ShortFLT.Library.smNA),
    (`Submodule.natAbs_det_equiv, `ShortFLT.Library.natAbsDet),
    (`Submodule.finiteQuotientOfFreeOfRankEq, `ShortFLT.Library.finQuot),
    (`Ideal.finrank_eq_finrank, `ShortFLT.Library.idealRank),
    (`AddSubgroup.relIndex_sup_right, `ShortFLT.Library.relSup),
    (`FractionalIdeal.semifield._proof_9, `ShortFLT.Library.fracInv),
    (`FractionalIdeal.semifield._proof_1, `ShortFLT.Library.fracDiv),
    (`MvPolynomial.funext, `ShortFLT.Library.mvFunext),
    (`hasDerivAt_integral_of_dominated_loc_of_lip, `ShortFLT.Library.paramD),
    (`intervalIntegral.integrableOn_deriv_of_nonneg, `ShortFLT.Library.derivInt),
    (`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico, `ShortFLT.Library.subLe),
    (`MvPolynomial.coe_vars_subset_iff, `ShortFLT.Library.varsSub),
    (`Convex.isPreconnected, `ShortFLT.Library.convPre),
    (`IntermediateField.finiteDimensional_sup, `ShortFLT.Library.fdSup),
    (`Equiv.Perm.IsCycleOn.pow_card_apply, `ShortFLT.Library.cycOn),
    (`Nat.card_zpowers, `ShortFLT.Library.cardZ),
    (`Field.primitive_element_inf_aux, `ShortFLT.Library.primAux),
    (`IntermediateField.exists_algHom_adjoin_of_splits, `ShortFLT.Library.extSplit),
    (`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero, `ShortFLT.Library.ndDet),
    (`List.sublists'_cons, `ShortFLT.Library.sublC),
    (`IsDenseInducing.extend_Z_bilin, `ShortFLT.Library.extZ),
    (`DifferentiableOn.deriv, `ShortFLT.Library.derivD),
    (`Complex.differentiableOn_compl_singleton_and_continuousAt_iff, `ShortFLT.Library.remov),
    (`UniformSpace.metrizable_uniformity, `ShortFLT.Library.mtz),
    (`traceForm_nondegenerate, `ShortFLT.Library.trND),
    (`MeasureTheory.Integrable.mul_bdd, `ShortFLT.Library.mulBdd),
    (`sub_one_mul_padicValNat_factorial, `ShortFLT.Library.legendre),
    (`IsDedekindDomain.exists_forall_sub_mem_ideal, `ShortFLT.Library.crtDed),
    (`integrable_inv_one_add_sq, `ShortFLT.Library.invOne),
    (`HasStrictDerivAt.of_local_left_inverse, `ShortFLT.Library.invSD),
    (`HasDerivAt.of_local_left_inverse, `ShortFLT.Library.invD),
    (`AlgebraicClosure.spanCoeffs_ne_top, `ShortFLT.Library.spanC),
    (`Int.natAbs_sum_le, `ShortFLT.Library.natAbsSum),
    (`mul_self_inj_of_nonneg, `ShortFLT.Library.mulSelfInj),
    (`Nat.testBit_two_pow_sub_one, `ShortFLT.Library.tbTwo),
    (`Submodule.map_mul, `ShortFLT.Library.mapMul),
    (`ConvexOn.slope_mono_adjacent, `ShortFLT.Library.slopeAdj),
    (`strictConvexOn_of_slope_strict_mono_adjacent, `ShortFLT.Library.convSlope),
    (`Algebra.TensorProduct.mul_assoc, `ShortFLT.Library.tmAssoc),
    (`ContinuousLinearEquiv.equivLike._proof_1, `ShortFLT.Library.cleInj),
    (`AlgHom.funLike._proof_1, `ShortFLT.Library.ahInj),
    (`DistribMulActionHom.instFunLike._proof_1, `ShortFLT.Library.dmInj),
    (`FrameHom.instFunLike._proof_1, `ShortFLT.Library.frInj),
    (`Matrix.kroneckerMapBilinear_mul_mul, `ShortFLT.Library.kronMul),
    (`discrim_le_zero, `ShortFLT.Library.discrimLe),
    (`Module.Basis.norm_mul_le_const_mul_norm, `ShortFLT.Library.basisNorm),
    (`List.ofFn_eq_pmap, `ShortFLT.Library.ofFnPmap),
    (`Nat.Ico_image_const_sub_eq_Ico, `ShortFLT.Library.icoSub),
    (`Set.pairwise_union, `ShortFLT.Library.pairUnion),
    (`LinearMap.map_mul_of_map_mul_tmul, `ShortFLT.Library.mulTmul),
    (`List.Perm.bagInter_right, `ShortFLT.Library.bagR),
    (`List.getElem?_eraseIdx, `ShortFLT.Library.erIdx),
    (`Set.Ioc_union_Ioc_union_Ioc_cycle, `ShortFLT.Library.iocCyc),
    (`Real.exp_bound_div_one_sub_of_interval', `ShortFLT.Library.expLt),
    (`hasStrictDerivAt_inv, `ShortFLT.Library.sdInv),
    (`HasDerivAtFilter.comp_hasFDerivAtFilter, `ShortFLT.Library.compFD),
    (`Submodule.fg_of_fg_map_of_fg_inf_ker, `ShortFLT.Library.fgKer),
    (`IsGalois.mem_range_algebraMap_iff_fixed, `ShortFLT.Library.fixMem),
    (`Continuous.integral_hasStrictDerivAt, `ShortFLT.Library.intD),
    (`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous',
      `ShortFLT.Library.parCont),
    (`NormedField.toValued._proof_8, `ShortFLT.Library.valNhds),
    (`Matrix.det_kronecker, `ShortFLT.Library.kronDet),
    (`ENNReal.rpow_add_le_mul_rpow_add_rpow, `ShortFLT.Library.powAM),
    (`Ideal.smul_top_eq_map, `ShortFLT.Library.smulTop),
    (`Algebra.discr_not_zero_of_basis, `ShortFLT.Library.discrNZ),
    (`ContinuousLinearMap.integral_comp_commSL, `ShortFLT.Library.compComm),
    (`LinearMap.continuous_of_isClosed_ker, `ShortFLT.Library.kerCont),
    (`Homeomorph.piUnique._proof_2, `ShortFLT.Library.piOne),
    (`isIntegrallyClosed_iff_isIntegrallyClosedIn, `ShortFLT.Library.intClosed),
    (`List.Perm.cons_inv, `ShortFLT.Library.consInv),
    (`TensorProduct.directSum._proof_9, `ShortFLT.Library.dsA),
    (`IntermediateField.nonempty_algHom_of_adjoin_splits, `ShortFLT.Library.homAdjoin),
    (`Array.foldlM_toList.aux, `ShortFLT.Library.arrAux),
    (`Module.free_of_finite_type_torsion_free', `ShortFLT.Library.freeTF),
    (`exists_orthonormalBasis, `ShortFLT.Library.onBasis),
    (`abs_sub_round, `ShortFLT.Library.absRound),
    (`MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part,
      `ShortFLT.Library.intPos),
    (`Submodule.HasOrthogonalProjection.ofCompleteSpace, `ShortFLT.Library.orthProj),
    (`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log, `ShortFLT.Library.psiTheta),
    (`exists_increasing_or_nonincreasing_subseq', `ShortFLT.Library.ramsey),
    (`MonotoneOn.integrableOn_isCompact, `ShortFLT.Library.monoInt),
    (`wittStructureRat_vars, `ShortFLT.Library.wittVars),
    (`ConvexOn.secant_mono, `ShortFLT.Library.secant),
    (`lift_rank_mul_lift_rank, `ShortFLT.Library.rankMul),
    (`mem_tangentConeAt_of_openSegment_subset, `ShortFLT.Library.coneSeg),
    (`MeasureTheory.Measure.integral_comp_mul_left, `ShortFLT.Library.intMul),
    ((.str (.str (.num `_private.Mathlib.Analysis.Normed.Operator.Basic 0) "ContinuousLinearMap")
        "uniformity_eq_seminorm"),
      `ShortFLT.Library.opUnif),
    (`FractionalIdeal.coe_ideal_mul_inv, `ShortFLT.Library.fracMul),
    (`disjoint_assoc, `ShortFLT.Library.disjAssoc),
    (`disjoint_right_comm, `ShortFLT.Library.disjRight),
    (`fn_min_add_fn_max, `ShortFLT.Library.fnMinAdd),
    (`fn_max_add_fn_min, `ShortFLT.Library.fnMaxAdd),
    (`fn_min_mul_fn_max, `ShortFLT.Library.fnMinMul),
    (`fn_max_mul_fn_min, `ShortFLT.Library.fnMaxMul),
    (`Real.sq_sqrt', `ShortFLT.Library.sqSqrt),
    (`Finset.image_insert, `ShortFLT.Library.imgIns),
    (`Set.Icc_union_Icc', `ShortFLT.Library.iccU),
    (`Option.mem_map₂_iff, `ShortFLT.Library.memMap2),
    (`Equiv.symm_trans_swap_trans, `ShortFLT.Library.swapT),
    (`max_sub_max_le_max, `ShortFLT.Library.maxSub),
    (`Int.even_add, `ShortFLT.Library.intEven),
    (`Int.even_pow, `ShortFLT.Library.intPow),
    (`Nat.sub_sub_right, `ShortFLT.Library.subSub),
    (`Finset.powerset_insert, `ShortFLT.Library.powIns),
    (`Finsupp.embDomain_of_notMem_range, `ShortFLT.Library.embOut),
    (`List.Nodup.pmap, `ShortFLT.Library.nodPmap),
    (`op_geom_sum₂, `ShortFLT.Library.opGeom),
    (`Multiset.mem_sum, `ShortFLT.Library.msMem),
    (`Finset.image_erase, `ShortFLT.Library.imgErase),
    (`Set.image2_swap, `ShortFLT.Library.im2Swap),
    (`Set.image2_congr, `ShortFLT.Library.im2Congr),
    (`Finset.exists_nat_subset_range, `ShortFLT.Library.natRange),
    (`Finset.range_subset_range, `ShortFLT.Library.rangeSub),
    (`Set.Ioc_inter_Ioc, `ShortFLT.Library.iocInter),
    (`Option.map₂_assoc, `ShortFLT.Library.map2Assoc),
    (`Set.image_insert_eq, `ShortFLT.Library.imgInsEq),
    (`Function.update_comm, `ShortFLT.Library.updComm),
    (`Function.Injective.map_swap, `ShortFLT.Library.mapSwap),
    (`List.sortedLT_iff_pairwise, `ShortFLT.Library.sLTpw),
    (`List.sortedLE_iff_pairwise, `ShortFLT.Library.sLEpw),
    (`List.length_eraseP_add_one, `ShortFLT.Library.lenErase),
    (`Set.image_preimage_eq_iff, `ShortFLT.Library.imgPre),
    (`Set.pi_inter_distrib, `ShortFLT.Library.piInter),
    (`Set.image_union_image_compl_eq_range, `ShortFLT.Library.imgCompl),
    (`Set.image_inter_preimage, `ShortFLT.Library.imgInterPre),
    (`Set.image_pair, `ShortFLT.Library.imgPair),
    (`Finset.pred_card_le_card_erase, `ShortFLT.Library.predCard),
    (`Finset.filter_ssubset, `ShortFLT.Library.filtSS),
    (`max_eq_iff, `ShortFLT.Library.maxIff),
    (`min_eq_iff, `ShortFLT.Library.minIff),
    (`Polynomial.revAtFun_invol, `ShortFLT.Library.revInv),
    (`Finset.erase_union_distrib, `ShortFLT.Library.eraseU),
    (`Set.pi_inter_compl, `ShortFLT.Library.piCompl),
    (`Finsupp.embDomain_apply, `ShortFLT.Library.embApp),
    (`sInf_le_iff_forall_lt, `ShortFLT.Library.piLE),
    (`Set.pi_congr, `ShortFLT.Library.k1),
    (`Finset.range_add_one, `ShortFLT.Library.k2),
    (`Set.preimage_swap_prod, `ShortFLT.Library.k3),
    (`Finset.insert_subset_iff, `ShortFLT.Library.k4),
    (`Finset.forall_mem_map, `ShortFLT.Library.k5),
    (`Set.ssubset_iff_insert, `ShortFLT.Library.k6),
    (`Set.forall_mem_image2, `ShortFLT.Library.k7),
    (`Equiv.swap_apply_self, `ShortFLT.Library.k8),
    (`Finset.image_singleton, `ShortFLT.Library.k9),
    (`Set.Ioo_inter_Ioo, `ShortFLT.Library.k10),
    (`Set.Ico_inter_Ico, `ShortFLT.Library.k11),
    (`LT.lt.exists_disjoint_Iio_Ioi, `ShortFLT.Library.k12),
    (`Finset.biUnion_singleton, `ShortFLT.Library.k13),
    (`Finset.coe_map, `ShortFLT.Library.k14),
    (`Finset.biUnion_subset, `ShortFLT.Library.k15),
    (`Finset.filter_union, `ShortFLT.Library.k16),
    (`inf_le_iff, `ShortFLT.Library.k17),
    (`le_sup_iff, `ShortFLT.Library.k18),
    (`Set.singleton_pi, `ShortFLT.Library.k19),
    (`Finset.eq_singleton_iff_unique_mem, `ShortFLT.Library.k20),
    (`Finset.erase_insert_of_ne, `ShortFLT.Library.k21),
    (`Set.image_singleton, `ShortFLT.Library.k22),
    (`Set.image_preimage_eq_of_subset, `ShortFLT.Library.k23),
    (`Set.forall_mem_insert, `ShortFLT.Library.k24),
    (`SetRel.comp_id, `ShortFLT.Library.k25),
    (`SetRel.id_comp, `ShortFLT.Library.k26),
    (`Equiv.comp_swap_eq_update, `ShortFLT.Library.au1),
    (`Finset.exists_mem_insert, `ShortFLT.Library.au2),
    (`Finset.biUnion_singleton_eq_self, `ShortFLT.Library.au3),
    (`Set.image_univ, `ShortFLT.Library.au4),
    (`Equiv.trans_assoc, `ShortFLT.Library.au5),
    (`Finset.filter_singleton, `ShortFLT.Library.au6),
    (`Equiv.permCongr_trans, `ShortFLT.Library.au7),
    (`Finset.forall_mem_cons, `ShortFLT.Library.au8),
    (`Finset.sdiff_union_of_subset, `ShortFLT.Library.au9),
    (`Prod.swap_eq_iff_eq_swap, `ShortFLT.Library.au10),
    (`Finset.singleton_subset_set_iff, `ShortFLT.Library.au11),
    (`Finset.filter_mem_eq_of_subset, `ShortFLT.Library.au12),
    (`Finset.card_insert_eq_ite, `ShortFLT.Library.au13),
    (`Finset.forall_mem_insert, `ShortFLT.Library.au14),
    (`Finset.coe_empty, `ShortFLT.Library.au15),
    (`Finset.disjUnion_eq_union, `ShortFLT.Library.au16),
    (`apply_ite_left, `ShortFLT.Library.au17),
    (`Finset.union_inter_cancel_left, `ShortFLT.Library.au18),
    (`Equiv.symm_trans_self, `ShortFLT.Library.au19),
    (`Finset.union_inter_cancel_right, `ShortFLT.Library.au20),
    (`Finset.erase_singleton, `ShortFLT.Library.au21),
    (`Equiv.trans_refl, `ShortFLT.Library.au22),
    (`Nat.Iio_eq_range, `ShortFLT.Library.au23),
    (`Finset.erase_cons, `ShortFLT.Library.au24),
    (`Set.image_empty, `ShortFLT.Library.au25),
    (`Finset.erase_insert, `ShortFLT.Library.au26),
    (`Finset.coe_insert, `ShortFLT.Library.au27),
    (`Finset.filter_mem_eq_inter, `ShortFLT.Library.au28),
    (`Finset.sdiff_eq_filter, `ShortFLT.Library.au29),
    (`Finset.notMem_range_self, `ShortFLT.Library.au30),
    (`Int.natCast_ne_zero, `ShortFLT.Library.au31),
    (`Nat.mod_add_mod_eq, `ShortFLT.Library.j2),
    (`Nat.sub_lt_sub_iff_right, `ShortFLT.Library.j3),
    (`Nat.div_mul_self_eq_mod_sub_self, `ShortFLT.Library.j4),
    (`Nat.succ_div_of_not_dvd, `ShortFLT.Library.j5),
    (`Nat.div_le_iff_le_mul, `ShortFLT.Library.j6),
    (`DFinsupp.zipWith_single_single, `ShortFLT.Library.j7),
    (`Nat.choose_mul, `ShortFLT.Library.j10)]

/-- An expression of `b` with its universe parameters named as in `a`. -/
def rename (a b : ConstantVal) (e : Expr) : Expr :=
  e.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)

/-- Whether `b` states the same as `a`, up to the names of universe parameters and the way the
universe levels are written. -/
def sameStatement (a b : ConstantVal) : Bool :=
  let norm (e : Expr) := e.replaceLevel fun l => some l.normalize
  a.levelParams.length == b.levelParams.length && norm a.type == norm (rename a b b.type)

/-- Every constant reachable from the root, with inductive blocks complete. -/
def reach (env : Environment) (rt : Name) : Store := Id.run do
  -- Read the declarations from the module data, which carries the proofs of theorems.
  let mut all : Store := {}
  for md in env.header.moduleData do
    for c in md.constants do all := all.insert c.name c
  for (n, c) in env.constants.map₂ do all := all.insert n c
  for (n, m) in shorter do
    if let (some (.thmInfo a), some (.thmInfo b)) := (all[n]?, all[m]?) then
      if sameStatement a.toConstantVal b.toConstantVal then
        let value := rename a.toConstantVal b.toConstantVal b.value
        all := all.insert n (.thmInfo { a with value })
  let mut store : Store := {}
  let mut todo := [rt]
  while let n :: rest := todo do
    todo := rest
    if store.contains n then continue
    let some c := all[n]? | continue
    store := store.insert n c
    for k in c.getUsedConstantsAsSet do
      unless store.contains k do todo := k :: todo
    match c with
    | .recInfo v => todo := v.all ++ todo
    | .inductInfo v => todo := v.all ++ v.ctors ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | _ => pure ()
  return store

/-- Definitions that keep their names: the statement and the operations on natural numbers
that the kernel evaluates by name. -/
def keepDef (n : Name) : Bool :=
  [`FermatLastTheorem, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.gcd,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft,
    `Nat.shiftRight, `Nat.pow, `Nat.log2, `Nat.pred, `Nat.decEq, `Nat.decLt,
    `Nat.decLe, `String.decEq, `Char.ofNat].contains n

/-- Whether an inductive type can be declared again under a fresh name. -/
def simple (v : InductiveVal) : Bool := v.all == [v.name] && v.numNested == 0 && !v.isUnsafe

/-- A postorder of the closure with one count per distinct caller. What the statement, the
operations evaluated by name, mutual definitions and nested types refer to stays unchanged. -/
def arrangeAll (p : Store) (rt : Name) : Order := Id.run do
  let mut seen : NameSet := {}
  let mut done : Array Name := #[]
  let mut uses : Std.HashMap Name Nat := {}
  let mut fixed : NameSet := {}
  let mut todo := [(rt, false)]
  while let (n, post) :: rest := todo do
    todo := rest
    if post then
      done := done.push n
      continue
    if seen.contains n then continue
    let some c := p[n]? | continue
    seen := seen.insert n
    todo := (n, true) :: todo
    for i in deps p c do
      if p.contains i then
        todo := (i, false) :: todo
        uses := uses.insert i (uses.getD i 0 + 1)
    match c with
    | .thmInfo .. | .opaqueInfo .. | .ctorInfo .. | .recInfo .. => pure ()
    | .defnInfo d => if d.all != [n] || keepDef n then fixed := fixed.insert n
    | .inductInfo v => unless simple v do
        for k in v.all ++ v.ctors do
          fixed := fixed.insert k
          todo := (k, false) :: todo
    | _ => fixed := fixed.insert n
  for n in done.reverse do
    if fixed.contains n then
      for k in deps p p[n]! do
        if p.contains k then fixed := fixed.insert k
  return ⟨done, fixed, uses⟩

section
open Meta

/-- The proof found for each proposition, and the terms already rewritten. -/
structure Known where
  proofs : Std.HashMap Expr Expr := {}
  done : Std.HashMap Expr Expr := {}
  last : Std.HashMap Expr (Nat × FVarId) := {}
  /-- The number of terms visited so far. -/
  count : Nat := 0

/-- What holds under the hypotheses of one theorem, and what holds without any. -/
structure Tables where
  here : IO.Ref Known
  all : IO.Ref Known

/-- The hypothesis of a term that was introduced last, with its position. -/
partial def innermost (s : Tables) (e : Expr) : MetaM (Option (Nat × FVarId)) := do
  if !e.hasFVar then return none
  if let .fvar x := e then
    let some d := (← getLCtx).find? x | return some (1000000, x)
    return some (d.index, x)
  if let some r := (← s.here.get).last[e]? then return some r
  let later (a b : Option (Nat × FVarId)) := match a, b with
    | some x, some y => if x.1 < y.1 then some y else some x
    | some x, none => some x
    | none, y => y
  let r ← match e with
    | .app f a => return ← save (later (← innermost s f) (← innermost s a))
    | .lam _ t b _ | .forallE _ t b _ => pure (later (← innermost s t) (← innermost s b))
    | .letE _ t v b _ =>
      pure (later (← innermost s t) (later (← innermost s v) (← innermost s b)))
    | .mdata _ b | .proj _ _ b => innermost s b
    | _ => pure none
  save r
where save (r : Option (Nat × FVarId)) : MetaM (Option (Nat × FVarId)) := do
  if let some x := r then s.here.modify fun st => { st with last := st.last.insert e x }
  return r

/-- Whether the hypotheses of a term are all available here. The scopes are nested, so it is
enough to look at the last one. -/
def inScope (s : Tables) (e : Expr) : MetaM Bool := do
  match ← innermost s e with
  | none => return true
  | some (_, x) => return (← getLCtx).contains x

/-- The table for a proof. One without hypotheses serves the whole library, unless it mentions
a universe that its proposition does not. -/
def Tables.at (s : Tables) (proof type : Expr) : IO.Ref Known :=
  if proof.hasFVar || type.hasFVar then s.here
  else if !proof.hasLevelParam then s.all
  else
    let known := (collectLevelParams {} type).params
    if (collectLevelParams {} proof).params.all known.contains then s.all else s.here

/-- Any two proofs of a proposition are equal by definition. Take the first one, or a hypothesis,
whenever the same proposition is proved again. Very large proofs are left alone after a while. -/
partial def unify (s : Tables) (e : Expr) : MetaM Expr := do
  if e.isAtomic || (← s.here.get).count > 150000 then return e
  s.here.modify fun st => { st with count := st.count + 1 }
  if let some r := (← s.here.get).done[e]? then
    if ← inScope s r then return r
  let r ← match e with
    | .lam n t b i =>
      let t ← unify s t
      withLocalDecl n i t fun x => do
        hypothesis x t
        mkLambdaFVars #[x] (← unify s (b.instantiate1 x))
    | .forallE n t b i =>
      let t ← unify s t
      withLocalDecl n i t fun x => do
        hypothesis x t
        mkForallFVars #[x] (← unify s (b.instantiate1 x))
    | .letE n t v b _ =>
      let t ← unify s t
      let v ← unify s v
      withLetDecl n t v fun x => do
        hypothesis x t
        mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x]
          (← unify s (b.instantiate1 x))
    | .mdata _ b => unify s b
    | .proj n i b => known (.proj n i (← unify s b))
    | .app .. =>
      let f ← unify s e.getAppFn
      known (mkAppN f (← e.getAppArgs.mapM (unify s)))
    | _ => return e
  discard <| innermost s r
  s.here.modify fun st => { st with done := st.done.insert e r }
  return r
where
  hypothesis (x t : Expr) : MetaM Unit := do
    if ← isProp t then
      s.here.modify fun st => { st with proofs := st.proofs.insert t.headBeta x }
  known (r : Expr) : MetaM Expr := do
    let t := (← inferType r).headBeta
    unless ← isProp t do return r
    if let some p := (← s.all.get).proofs[t]? then return p
    if let some p := (← s.here.get).proofs[t]? then
      if ← inScope s p then return p
    discard <| innermost s r
    (s.at r t).modify fun st => { st with proofs := st.proofs.insert t r }
    return r

/-- The same for proofs without variables, in the whole library. -/
partial def unifyClosed (all : IO.Ref Known) (e : Expr) : MetaM Expr := do
  go (← IO.mkRef {}) e
where
  go (seen : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) : MetaM Expr := do
    if e.isAtomic then return e
    let isOpen := e.hasLooseBVars || e.hasFVar
    if let some r := ← (if isOpen then return (← seen.get)[e]? else return (← all.get).done[e]?)
      then return r
    let go := go seen
    let save (r : Expr) : MetaM Expr := do
      if isOpen then seen.modify (·.insert e r)
      else all.modify fun st => { st with done := st.done.insert e r }
      return r
    let r ← match e with
      | .lam _ t b _ => return ← save (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => return ← save (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => return ← save (e.updateLetE! (← go t) (← go v) (← go b))
      | .mdata _ b => return ← go b
      | .proj _ _ b => pure (e.updateProj! (← go b))
      | .app .. => pure (mkAppN (← go e.getAppFn) (← e.getAppArgs.mapM go))
      | _ => return e
    if isOpen then return ← save r
    let t := (← inferType r).headBeta
    unless ← isProp t do return ← save r
    if let some p := (← all.get).proofs[t]? then return ← save p
    let known := (collectLevelParams {} t).params
    if (collectLevelParams {} r).params.all known.contains then
      all.modify fun st => { st with proofs := st.proofs.insert t r }
    save r

end

section
open Lean.Meta

/-- Whether two terms agree by computation, with a small budget for each call and for all calls
that share `spent`. -/
def agree (spent : IO.Ref Nat) (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.hasLooseBVars || b.hasLooseBVars || (← spent.get) > 20000000 then return false
  let start ← IO.getNumHeartbeats
  let r ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 500000 }) <|
      withTransparency .default <| withNewMCtxDepth <| isDefEq a b)
    fun _ => return false
  let stop ← IO.getNumHeartbeats
  spent.modify (· + (stop - start))
  return r

/-- Drop the steps of a proof that hold by computation. -/
def dropSteps (v : Expr) (known : Option (Array Nat)) (found : IO.Ref (Array Nat)) :
    MetaM Expr := do
  let spent ← IO.mkRef 0
  let count ← IO.mkRef 0
  -- Only the comparisons in `known` succeed, by their numbers. This saves the time for the others.
  let agree (a b : Expr) : MetaM Bool := do
    if a == b then return true
    let i ← count.modifyGet fun i => (i, i + 1)
    if let some l := known then unless l.contains i do return false
    let r ← agree spent a b
    if r then found.modify (·.push i)
    return r
  Meta.transform v (pre := fun t => do
    let args := t.getAppArgs
    let .const n _ := t.getAppFn | return .continue
    if n == ``Eq.refl then return .done t
    if n == ``id && args.size == 2 then return .visit args[1]!
    if n == ``Eq.trans && args.size == 6 then
      if ← agree args[1]! args[2]! then return .visit args[5]!
      if ← agree args[2]! args[3]! then return .visit args[4]!
    if (n == ``Eq.mp || n == ``Eq.mpr || n == ``Iff.mp || n == ``Iff.mpr) && args.size == 4 then
      if ← agree args[0]! args[1]! then return .visit args[3]!
    unless (← getEnv).find? n matches some (.thmInfo _) do return .continue
    let some (_, a, b) := (← inferType t).headBeta.eq? | return .continue
    if ← agree a b then return .done (← mkEqRefl a)
    return .continue)

end

/-- `unify` for one proof by itself. -/
def unifyAll (v : Expr) : CoreM Expr := do
  try (do unify ⟨← IO.mkRef {}, ← IO.mkRef {}⟩ (ShareCommon.shareCommon' v) : MetaM Expr).run'
  catch _ => return v

/-- The form `k` of a library proof, one of those among which `choices` selects. Which one is
the shortest depends on the subterms that it shares with the other proofs, so the choice is made
for the whole closure at once. The steps in `drop`
hold by computation and are left out. -/
def variant (fields : Fields) (v : Expr) (k : Nat) (drop : Array Nat) : CoreM Expr := do
  let packAll (v : Expr) := Core.transform v (pre := fun t =>
    return .continue (some (pack (packIntro (useFields t)))))
  let done ← IO.mkRef (#[some v] ++ Array.replicate 7 none : Array (Option Expr))
  -- Each form starts from an earlier one.
  let rec form (fuel k : Nat) : CoreM Expr := do
    if let some e := (← done.get)[k]! then return e
    let fuel + 1 := fuel | return v
    let a := form fuel
    let e ← match k with
      | 1 => do
        let v ← clean v
        if drop.isEmpty then pure v else
          let r ← try clean (← (dropSteps v (some drop) (← IO.mkRef #[])).run')
            catch _ => pure v
          smaller v r
      | 2 => project fields (← a 1)
      | 3 => reduce (← a 1) true
      | 4 => do
        let e ← a 3
        if e.approxDepth ≤ 700 then openBlocks e else pure e
      | 5 => packAll (← a 4)
      | 6 => project fields (← a 5)
      | _ => pruneLets (← reduce (← a 6) false)
    done.modify (·.set! k (some e))
    return e
  form 20 k

/-- The theorems whose proofs may change, in the order of `choices`. -/
def candidates (p : Store) (order : Order) : Array Name :=
  order.sorted.filter fun n => p[n]! matches .thmInfo ..

/-- The declarations that the statement of `src` depends on. They stay as they are. -/
def statementOf (p : Store) (src : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := (p[src]!.type.getUsedConstants)
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some c := p[n]? then todo := todo ++ c.getUsedConstantsAsSet.toArray
  return seen

/-- The entries `i:text` of a list, by `i`. -/
def entries (l : String) : Std.HashMap Nat String := Std.HashMap.ofList <|
  (l.splitOn " ").filterMap fun x => match x.splitOn ":" with
    | [i, text] => i.toNat?.map (·, text)
    | _ => none

/-- Put the proofs `tab` in the place of the lemmas that they prove. -/
partial def inlineAt (tab : Repl) (e : Expr) : Expr :=
  e.replace fun x => do
    let .const n us := x.getAppFn | none
    let (ps, v) ← tab[n]?
    return (v.instantiateLevelParams ps us).beta (x.getAppArgs.map (inlineAt tab))

/-- The closure after the lemmas marked `!` in `choices` and the definitions in `defs` have been
folded into their users, and the set of all those. A lemma that repeats the statement of a
folded one is folded too. -/
def fold (p : Store) (order : Order) (digits : Array Char) (defs : Std.HashMap Nat String) :
    Store × NameSet := Id.run do
  let mut p := p
  let mut tab : Repl := {}
  let mut gone : NameSet := {}
  let mut known : Std.HashMap Expr (List Name × Expr) := {}
  let mut index := 0
  for n in order.sorted, place in [0:order.sorted.size] do
    let c := p[n]!
    if c matches .thmInfo .. then index := index + 1
    if order.fixed.contains n then continue
    let ty := inlineAt tab c.type
    match c with
    | .thmInfo a =>
      let v := inlineAt tab a.value
      let us := (List.range a.levelParams.length).map (Name.num `u)
      let level (e : Expr) := e.instantiateLevelParams a.levelParams (us.map .param)
      if digits.getD (index - 1) '0' == '!' then
        tab := tab.insert n (us, level v)
        known := known.insert (level ty) (us, level v)
        gone := gone.insert n
      else if let some r := known[level ty]? then
        tab := tab.insert n r
        gone := gone.insert n
      else p := p.insert n (.thmInfo { a with type := ty, value := v })
    | .defnInfo d =>
      let v := inlineAt tab d.value
      if defs.contains place then
        tab := tab.insert n (d.levelParams, v)
        gone := gone.insert n
      else p := p.insert n (.defnInfo { d with type := ty, value := v })
    | .opaqueInfo d =>
      p := p.insert n (.opaqueInfo { d with type := ty, value := inlineAt tab d.value })
    | .inductInfo d =>
      p := p.insert n (.inductInfo { d with type := ty })
      for k in d.ctors do
        if let some (.ctorInfo c) := p[k]? then
          p := p.insert k (.ctorInfo { c with type := inlineAt tab c.type })
    | _ => pure ()
  return (p, gone)

/-- The different `let` terms of an expression, in the order of a first visit. -/
def letTerms (v : Expr) : Std.HashMap Expr Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut found : Std.HashMap Expr Nat := {}
  let mut todo := #[v]
  while h : todo.size > 0 do
    let t := todo[todo.size - 1]
    todo := todo.pop
    if t.isAtomic || seen.contains t then continue
    seen := seen.insert t
    match t with
    | .lam _ a b _ | .forallE _ a b _ => todo := todo.push b |>.push a
    | .letE _ a e b _ =>
      found := found.insert t found.size
      todo := todo.push b |>.push e |>.push a
    | .app f x => todo := todo.push x |>.push f
    | .proj _ _ x | .mdata _ x => todo := todo.push x
    | _ => pure ()
  return found

/-- Expand the `let` terms marked in `bits`. -/
partial def expandLets (v : Expr) (bits : String) : Expr :=
  let found := letTerms v
  let marks := bits.toList.toArray
  let rec go (t : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    if t.isAtomic then return t
    if let some r := (← get)[t]? then return r
    let r ← match t with
      | .lam n a b i => pure <| .lam n (← go a) (← go b) i
      | .forallE n a b i => pure <| .forallE n (← go a) (← go b) i
      | .letE n a e b k =>
        if marks.getD (found.getD t marks.size) '0' == '1' then
          pure <| (← go b).instantiate1 (← go e)
        else
          pure <| .letE n (← go a) (← go e) (← go b) k
      | .app f x => pure <| .app (← go f) (← go x)
      | .proj n i x => pure <| .proj n i (← go x)
      | .mdata _ x => go x
      | t => pure t
    modify (·.insert t r)
    return r
  (go v).run' {} |>.run

/-- Replace constants as `Proofs.sub` does, going through each shared term once. A value
other than a constant is applied to its arguments. -/
partial def swapAll (tab : Repl) (e : Expr) : Expr :=
  (go e).run' {}
where
  value (ps : List Name) (v : Expr) (us : List Level) : Expr :=
    if ps.isEmpty then v else v.instantiateLevelParams ps us
  go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    match e with
    | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
    | _ => pure ()
    if let some r := (← get)[e]? then return r
    let r ← match e with
      | .const n us => pure <| (tab[n]?.map fun (ps, v) => value ps v us).getD e
      | .app f a => do
        let head := e.getAppFn
        if head.isConst && (tab[head.constName!]?.any (·.2.isLambda)) then
          pure <| (← go head).beta (← e.getAppArgs.mapM go)
        else
          pure <| e.updateApp! (← go f) (← go a)
      | .lam _ t b _ => pure <| e.updateLambdaE! (← go t) (← go b)
      | .forallE _ t b _ => pure <| e.updateForallE! (← go t) (← go b)
      | .letE _ t v b nd => pure <| e.updateLet! (← go t) (← go v) (← go b) nd
      | .mdata _ b => pure <| e.updateMData! (← go b)
      | .proj _ _ b => pure <| e.updateProj! (← go b)
      | _ => pure <| e
    modify (·.insert e r)
    return r

/-- `swapAll`, also for the types that projections name. -/
def swap (e : Expr) (tab : Repl) : CoreM Expr := do
  let e := swapAll tab e
  let new (n : Name) : Option Name := match tab[n]? with
    | some (_, .const m _) => some m
    | _ => none
  let old := e.find? fun
    | .proj n .. => (new n).isSome
    | _ => false
  if old.isNone then return e
  Core.transform e (post := fun
    | .proj n i x => return .done (.proj ((new n).getD n) i x)
    | e => return .done e)

/-- The passes can bring back a constant that was folded into its users. Add its value to the
replacements. -/
partial def settle (p : Store) (gone : NameSet) (e : Expr) (tab : Repl) : CoreM Repl := do
  let mut tab := tab
  for n in e.getUsedConstants do
    unless gone.contains n && !tab.contains n do continue
    let some c := p[n]? | continue
    let some v := c.value? (allowOpaque := true) | continue
    tab ← settle p gone v tab
    tab := tab.insert n (c.levelParams, ← swap v tab)
  return tab

/-- Declare every declaration again that refers to a changed theorem, under a fresh name. -/
def buildAll (src dest : Name) (choices defs late lets dropped : String) : CoreM Unit := do
  for (n, m) in shorter do
    let a ← getConstInfo n
    let b ← getConstInfo m
    unless sameStatement a.toConstantVal b.toConstantVal do
      throwError "{m} does not have the statement of {n}"
  let old := reach (← getEnv) src
  let some (.thmInfo _) := old[src]? | throwError "expected a theorem"
  let order := arrangeAll old src
  let digits := choices.toList.toArray
  let count := (candidates old order).size
  unless digits.isEmpty || digits.size == count do
    throwError "{digits.size} choices for {count} theorems"
  let (p, gone) := fold old order digits (entries defs)
  let fields := fieldsOf p order (← getEnv)
  let swapped : NameSet := shorter.foldl (fun s x => s.insert x.1) {}
  let expand := entries lets
  let late := entries late
  let drops := entries dropped
  let statement := statementOf old src
  -- The first step looks at one declaration only. Do it for several at a time, ahead of the rest.
  let mut jobs : Array (Name × CoreM Expr) := #[]
  let mut index := 0
  for n in order.sorted do
    let c := p[n]!
    if c matches .thmInfo .. then index := index + 1
    if order.fixed.contains n || gone.contains n then continue
    match c with
    | .thmInfo a =>
      let k := (digits.getD (index - 1) '0').toNat - '0'.toNat
      let known := (((drops.getD (index - 1) "").splitOn ",").filterMap (·.toNat?)).toArray
      -- Form 0 is the proof as it is, for the few that the kernel does not accept otherwise.
      jobs := jobs.push (n, if k == 0 then pure a.value else do
        unifyAll (← variant fields a.value k known))
    | _ => pure ()
  let context ← read
  let state ← get
  let start (i : Nat) : CoreM (Array (Task (Except IO.Error Expr))) := do
    let some (_, job) := jobs[i]? | return #[]
    return #[← IO.asTask do
      let context := { context with initHeartbeats := ← IO.getNumHeartbeats }
      Prod.fst <$> job.toIO context state]
  let mut tasks := #[]
  for i in [0:2000] do tasks := tasks ++ (← start i)
  let mut next := 0
  let mut tab : Repl := {}
  index := 0
  let all ← IO.mkRef ({} : Known)
  let mut same := 0
  let mut lemmas := 0
  let mut defs := 0
  for n in order.sorted, place in [0:order.sorted.size] do
    let c := p[n]!
    if c matches .thmInfo .. then index := index + 1
    if order.fixed.contains n || gone.contains n then continue
    let name := if n == src then dest else dest ++ `base ++ n
    tab ← settle p gone c.type tab
    let ty ← swap c.type tab
    let mut first := c.value? (allowOpaque := true)
    if (jobs[next]?.map (·.1)) == some n then
      first := some (← IO.ofExcept tasks[next]!.get)
      tasks := (tasks.set! next (.pure (.ok default))) ++ (← start (next + 2000))
      next := next + 1
    let again (k : Name) (c : ConstantInfo) : Name × List Name × Expr :=
      (k, c.levelParams, mkConst (dest ++ `base ++ k) (c.levelParams.map Level.param))
    match c with
    | .defnInfo d =>
      let some (.defnInfo o) := old[n]? | unreachable!
      -- A definition keeps its body up to names.
      tab ← settle p gone (first.getD d.value) tab
      let v ← swap (first.getD d.value) tab
      let v := match expand[place]? with
        | some bits => expandLets v bits
        | none => v
      if late.contains place then
        tab := tab.insert n (c.levelParams, ShareCommon.shareCommon' v)
      else if v != o.value || ty != o.type then
        addDecl <| .defnDecl { d with name, all := [name], type := ty, value := v }
        tab := tab.insertMany [again n c]
        defs := defs + 1
    | .opaqueInfo d =>
      let some (.opaqueInfo o) := old[n]? | unreachable!
      tab ← settle p gone d.value tab
      let v ← swap d.value tab
      if v != o.value || ty != o.type then
        addDecl <| .opaqueDecl { d with name, all := [name], type := ty, value := v }
        tab := tab.insertMany [again n c]
        defs := defs + 1
    | .inductInfo d =>
      for k in d.ctors do tab ← settle p gone p[k]!.type tab
      let ctors ← d.ctors.mapM fun k => return (k, ← swap p[k]!.type tab)
      if ty != old[n]!.type || ctors.any (fun (k, t) => t != old[k]!.type) then
        let new := (n :: (n ++ `rec) :: d.ctors).filterMap fun k =>
          (p[k]?.or (some c)).map (again k)
        let rename : Repl := Std.HashMap.ofList new
        addDecl <| .inductDecl d.levelParams d.numParams
          [⟨name, ty, ctors.map fun (k, t) => ⟨dest ++ `base ++ k, sub t rename⟩⟩] false
        tab := tab.insertMany new
        defs := defs + 1
    | .thmInfo a =>
      let some (.thmInfo o) := old[n]? | unreachable!
      tab ← settle p gone (first.getD a.value) tab
      let v ← swap (first.getD a.value) tab
      -- The same names for the universes of every theorem.
      let us := (List.range a.levelParams.length).map (Name.num `u)
      let level (e : Expr) := e.instantiateLevelParams a.levelParams (us.map .param)
      let ty := level ty
      if n != src then
        if let some p := (← all.get).proofs[ty.headBeta]? then
          tab := tab.insert n (us, p)
          same := same + 1
          continue
      let v ← if digits.getD (index - 1) '1' == '0' then pure (level v) else
        try (unifyClosed all (ShareCommon.shareCommon' (level v))).run' catch _ => pure (level v)
      let v := match expand[place]? with
        | some bits => expandLets v bits
        | none => v
      if late.contains place then
        -- Like a folded lemma, but in its short form.
        let v := ShareCommon.shareCommon' v
        tab := tab.insert n (us, v)
        all.modify fun st => { st with proofs := st.proofs.insert ty.headBeta v }
        continue
      if v == level o.value && ty == level o.type && n != src && !swapped.contains n then
        all.modify fun st =>
          { st with proofs := st.proofs.insert ty.headBeta (mkConst n (us.map .param)) }
        continue
      let add (value : Expr) :=
        addDecl <| .thmDecl { a with name, levelParams := us, all := [name], type := ty, value }
      -- Some short forms nest too deeply for the kernel.
      let env ← getEnv
      try add v catch e =>
        setEnv env
        logInfo m!"{n} keeps its proof: {e.toMessageData}"
        tab ← settle p gone a.value tab
        try add (level (← swap a.value tab)) catch e =>
          setEnv env
          logInfo m!"{n} keeps its source: {e.toMessageData}"
          add (level (← swap o.value tab))
      let new := mkConst name (us.map Level.param)
      tab := tab.insert n (us, new)
      all.modify fun st => { st with proofs := st.proofs.insert ty.headBeta new }
      lemmas := lemmas + 1
    | _ => pure ()
  unless (← getEnv).contains dest do throwError "result not generated"
  logInfo m!"Closure {p.size}: checked {lemmas} of {count} theorems and {defs} definitions again, \
    {same} statements repeated, {gone.size} lemmas folded into their users."

open Lean.Elab.Command

elab "compact_base " dest:ident " from " src:ident : command => do
  let f ← resolveGlobalConstNoOverload src
  let n := (← getCurrNamespace) ++ dest.getId
  liftCoreM <| buildAll f n (String.join choices) (String.join folded)
    (String.join late) (String.join lets) (String.join dropped)

end ShortFLT.Base
