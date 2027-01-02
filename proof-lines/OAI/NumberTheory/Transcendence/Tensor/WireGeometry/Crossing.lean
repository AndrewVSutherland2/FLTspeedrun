-- Adapted from the FLTspeedrun source-token proof for Lean 4.38 and the Lines rules.
import OAI.M86
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
noncomputable section
open Topology
  -- Revised for ShortFLT9, adapted from OpenAI.
variable (K₁ x) [Field K₁] {S} (X₁ Y₁ : Type)
abbrev _root_.WireGeometry.W :=
  wire x K₁
abbrev _root_.WireGeometry.wl :=
  @Layout.wire S
abbrev _root_.WireGeometry.Quad :=
  (X₁ × X₁) × Y₁ × Y₁
variable {R₁ K₁ X₁ Y₁} [Fintype R₁]
def _root_.WireGeometry.rev : WireGeometry.Quad X₁ Y₁ → WireGeometry.Quad X₁ Y₁ := fun q =>
  (q.1, q.2.swap)
structure _root_.WireGeometry.Cut (K X Y R : Type) where
  (left right : X → Y → R → K)
def _root_.WireGeometry.Cut.eval (f : WireGeometry.Cut K₁ X₁ Y₁ R₁) (q : WireGeometry.Quad ..) :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r
variable [DecidableEq S] (Ω : Finset S → ℝ) (K₁)
def _root_.Nat.CutSizes y r r' (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R') (f
    : WireGeometry.Cut K₁ X Y R) (g : WireGeometry.Cut K₁ X Y R'),
    bits X = x * n ∧
      bits Y = y * n ∧
        bits R = r * n ∧
          bits R' = r' * n ∧
            Function.tensorTmul (WireGeometry.W K₁ X) (WireGeometry.W K₁ Y) =
              f.eval + g.eval ∘ WireGeometry.rev
def _root_.Real.wireGeometryCost x y z w p p' t u v :=
  t * (Ω { x, p } + Ω { y, p' }) + u * (Ω { z, p } + Ω { w, p' }) + v * Ω { p, p' }
variable {K₁ Ω}
set_option maxHeartbeats 600000 in
theorem _root_.Function.Price.price_laws (P : Ω.Price (ExtendedRiemannHypothesis.trivAV K₁)) :
    Function.WireLaws fun a b => Ω { a, b }
    where
  self := fun x => by simpa using P.width_singleton x
  comm := fun x y => congrArg Ω Finset.pair_comm.infer2
  triangle := fun a b c => by
    have := abs_sub_le_iff.mp <| P.move_leg_left (.atom c Bool) (WireGeometry.W K₁ Bool) a b
    simp [AbsoluteValue.FlexPrice.real, P.val_wire] at this
    apply Flat.log_two.le_of_mul_le_mul_right.infer1
    grind
  convex := fun a b z a' b' z' t ht this h' => by
    let (c d : S) i := if i = Bool.true then d else c
    have he c d :
      (WireGeometry.wl Bool.false Bool.true Bool).map (this c d) = WireGeometry.wl c d Bool
    simp [this]
    have hc :=
      P.real_between (WireGeometry.wl Bool.false Bool.true Bool) (WireGeometry.W K₁ Bool)
          (this a a') (this b b') (this z z') ht <|
        fun i _ => by cases i <;> assumption
    simp [he, AbsoluteValue.FlexPrice.real, P.val_wire] at hc
    apply Flat.log_two.le_of_mul_le_mul_right.infer1
    grind
  crossing := by
    intro x y z w t u δ ht hu hl hr p p' m m'
    have :
      ∃ x y r r',
        Filter.atTop.Tendsto x (𝓝 t) ∧
          Filter.atTop.Tendsto y (𝓝 u) ∧
            Filter.atTop.Tendsto r (𝓝 (Real.sqrt ((t ^ 2 + u ^ 2) + δ))) ∧
              Filter.atTop.Tendsto r' (𝓝 (Real.sqrt ((t ^ 2 + u ^ 2) - δ))) ∧
                ∀ᶠ n in Filter.atTop, Nat.CutSizes K₁ (x n) (y n) (r n) (r' n) n := by
      have cut {x} (hx : 0 ≤ x) :
        Filter.atTop.Tendsto (fun n => Nat.fermionCut x n / (n : ℝ) ^ 2)
          (𝓝 (x / SpectralBooks.Fermion.countCoefficient ^ 2)) :=
        (tendsto_nat_floor_mul_div_atTop (hx.div_nonneg sq_nonneg.infer1)).comp
          ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      let := -(δ / 2)
      let s n := (n.fermionCut ((Max.max (δ / 2)) 0) : ℤ) - Nat.fermionCut (Max.max this 0) n
      have hstate x (hx : 0 < x)
      have :=
        @SpectralBooks.Fermion.tendsto_states_log (fun n => Nat.fermionCut (x ^ 2) n) (x ^ 2)
            (by positivity) <|
          by simpa using cut (sq_nonneg x)
      simpa [hx.le.sqrt_sq] using this
      have hlabel := ht.tendsto_label_log_of_states (hstate t ht)
      have h := (cut (sq_nonneg u)).add (cut (sq_nonneg t))
      have := (cut ((le_max_right (δ / 2)) 0)).sub (cut (le_max_right this 0))
      rw [sub_div.infer3.symm, max_zero_sub_max_neg_zero_eq_self] at this
      let H := Nat.fermionCut (t ^ 2)
      have prod {D : ℕ → ℕ} {v} (hv : 0 < v)
        (hD : Filter.atTop.Tendsto (fun n => Real.logb 2 (D n) / n) (𝓝 v)) :
        Filter.atTop.Tendsto (fun n => Real.logb 2 ((H n + 1) ^ 3 * D n :) / n) (𝓝 v)
      have := cut <| sq_nonneg t
      have hc := SpectralBooks.Fermion.countCoefficient_pos
      have hQ : Filter.Tendsto (fun n => Real.logb 2 ((H n + 1 :) ^ 3) / n) ..
      have u := ((((by
                            convert
                              this.add <|
                                tendsto_const_nhds.div_atTop (a := 1)
                                  ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                                    tendsto_natCast_atTop_atTop) using
                              1
                            grind
                            simp :
                            Filter.Tendsto (fun n => (H n + 1) / (n : ℝ) ^ 2) Filter.atTop <|
                              𝓝 (t ^ 2 / SpectralBooks.Fermion.countCoefficient ^ 2)).logb
                        (b := 2) <| by positivity).div_atTop tendsto_natCast_atTop_atTop).add
              ((by
                    simpa [Function.comp_def] using
                      Real.tendsto_pow_logb_div_mul_add_atTop 1 0 1 one_ne_zero |>.comp
                        tendsto_natCast_atTop_atTop :
                    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 n / n) ..).const_mul
                2)).const_mul
          3
      simp at u
      apply u.congr'
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
      grind
      refine (by simpa using hQ.add hD :).congr' <| (hD.eventually_const_lt hv).mono fun n hn => ?_
      have : D n ≠ 0 := fun e => by simp_all
      simp [H]
      rw [Real.logb_mul (by positivity) (by positivity), add_div]
      let E := Nat.fermionCut (u ^ 2)
      let rate (f : ℤ → ℤ → ℤ) n :=
        Real.logb 2 ((H n + 1) ^ 3 * (Int.states' (f (E n + H n) (2 * s n))).card :) / n
      refine
        ⟨_, _, rate HAdd.hAdd, rate HSub.hSub, hlabel, hstate u hu, ?_, ?_,
          by
          unfold rate H E
          filter_upwards [Filter.eventually_gt_atTop 0] with n hn
          generalize Nat.fermionCut (t ^ 2) n = H, Nat.fermionCut (u ^ 2) n = E, s n = s
          clear * - H E s K₁ hn
          let ⟨B, hB⟩ := Nat.pairing_left_inverse H
          let d := Function.fermionSplit SpectralBooks.Fermion.State.blockMode H E s
          let F := d.rowMap B
          refine
            ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
              ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
              ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩, ?_,
              ?_, ?_, ?_, ?_⟩
          all_goals try rw [Tensor.bits_eq, div_mul_cancel₀ _ (by positivity)]
          simp
          all_goals try simp [pow_succ, mul_assoc]
          · funext ⟨.mk i j, a, b⟩
            have hh :=
              SpectralBooks.Fermion.coefficientIdentity_of_truncated
                (SpectralBooks.Fermion.truncatedIdentity_of_laurent
                  (by
                    have auxLemma' i b : List.wordWeight (Bool.fieldWord b i) = i.fermionWeight
                    simp [List.wordWeight, Bool.fieldWord]
                    change (Multiset.map _ (i.sort _ : Multiset ℕ)).sum = _
                    simp
                    rfl
                    have auxLemma I J :
                      J.card = I.card →
                        Function.fullContractions (fun f g => f.2.kernelNumerator g.2)
                            (Bool.false.fieldWord I) (Bool.true.fieldWord J) =
                          I.pairing J
                    have auxLemma (S : Finset ℕ) {n} (h : S.card = n) :
                      S.sort = List.ofFn (S.orderEmbOfFin h)
                    apply List.ext_getElem <;> simp [h, Finset.orderEmbOfFin_apply]
                    have det κ n (l r : Fin n → Bool × ℕ) :
                      Function.fullContractions κ (List.ofFn l) (List.ofFn r) =
                        (-1) ^ n.choose 2 *
                          (Matrix.of fun i j => κ (l i) <| r j).det := by
                      induction n
                      rfl
                      rename_i n ih
                      rw [List.ofFn_succ, Matrix.det_succ_row_zero, Finset.mul_sum]
                      conv_lhs =>
                        unfold Function.fullContractions
                        change
                          ∑ p :
                            List.Matching.infer2 ⊕ Σ j : List.ofFn r |>.length.Fin, List.Matching
                                ..,
                            _
                        rw [Fintype.sum_sum_type, Fintype.sum_sigma]
                        simp [List.Matching.residual, List.Matching.weight, -List.ofFn_succ,
                          -List.isEmpty_iff]
                      refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun j => ?_
                      let s : Fin (n + 1)
                      exact ⟨j.val, by grind⟩
                      rw [(List.ext_getElem (by grind) fun i hi _ => by
                        simp only [List.getElem_eraseIdx, List.getElem_ofFn, Fin.succAbove,
                          Fin.lt_def, Fin.coe_castSucc]
                        split <;> rfl :
                          (List.ofFn r).eraseIdx s.val = List.ofFn (r <| s.succAbove ·))]
                      simp only [← mul_ite_zero, Finset.mul_sum.infer3.symm]
                      unfold Function.fullContractions at ih
                      rw [ih, Nat.choose_succ_succ]
                      simp
                      erw [show
                          (Matrix.of _).submatrix Fin.succ s.succAbove = Matrix.of fun i s => κ ..
                          from rfl]
                      ring!
                    intro h
                    rw [Bool.fieldWord, Bool.fieldWord, auxLemma I rfl, auxLemma J h,
                      List.map_ofFn, List.map_ofFn, det]
                    rw [Finset.pairing, Finset.stateMinor, dite_eq_left h, Finset.pairingSign,
                      pow_add, mul_assoc, ←
                      (by
                        conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
                        rw [Finset.sum_map]
                        rfl : ∑ i, I.orderEmbOfFin rfl i = ∑ i ∈ I, i),
                      Finset.prod_pow_eq_pow_sum.infer3.symm, Matrix.det_mul_column.infer2.symm]
                    rfl
                    intro i j a b hi hij _ s
                    have clearTerm {l r} (p : List.Matching l r) {L}
                      (hL : 2 * L + 2 = l.wordWeight + r.wordWeight)
                      (hl : ∀ f ∈ l, f.1 = Bool.false) (hr : ∀ g ∈ r, g.1 = Bool.true) :
                      let := Finset.mixedNormal p.residual a b
                      ∀ᶠ N in Filter.atTop,
                        ((1 - LaurentPolynomial.T 1) ^ L *
                                  (p.weight N.contractionPolynomial * this)).coeff
                              s -
                            ((1 - LaurentPolynomial.T 1) ^ L *
                                  ((p.weight fun x y => -Nat.contractionPolynomial N y x) *
                                    this)).coeff
                              s =
                          (if p.residual.isEmpty then
                              (p.weight fun x y => x.2.kernelNumerator y.2)
                            else 0) *
                            if a = b then 1 else 0 := by
                      have auxLemma'' s : s.forwardKernel 1 - Int.reverseKernel 1 s = 1
                      have h t : Int.forwardKernel 1 t = if t < 0 then 0 else 1
                      cases t <;> simp [Int.forwardKernel, PowerSeries.invOneSubPow]
                      simp [Int.reverseKernel, h]
                      omega
                      have auxLemma' (f : ℕ → LaurentPolynomial ℤ)
                        (h : ∀ s, ∀ᶠ N in Filter.atTop, (f N).coeff s = 0) P s :
                        ∀ᶠ N in Filter.atTop, (f N * P).coeff s = 0
                      filter_upwards [(Filter.eventually_all_finset P.coeff.support).mpr
                          fun t _ => h (s + -t)]
                      grind [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum,
                        Finset.sum_eq_zero]
                      have auxLemma {rev k c p} (h : Bool.PoleApprox rev k c p) s :
                        ∀ᶠ N in Filter.atTop,
                          (p N).coeff s =
                            c * (if rev then Int.reverseKernel else Int.forwardKernel) k s
                      let ⟨P, hP, cp⟩ := h
                      have hcoeff t :
                        ∀ᶠ N in Filter.atTop, (P N).toLaurent.coeff t = c * t.forwardKernel k
                      cases t
                      rename_i n
                      exact (cp n).mono fun N h => by
                        exact
                        Trans.trans
                          (Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective ..) h
                      apply Filter.Eventually.of_forall
                      simp [Int.forwardKernel, Finsupp.mapDomain_of_not_mem_image_support]
                      cases rev
                      simpa [hP, Bool.poleEmbed] using hcoeff s
                      filter_upwards [hcoeff <| -s - k] with N hN
                      rw [hP]
                      simp only [Bool.poleEmbed, ite_true, Int.reverseKernel]
                      change
                        (AddMonoidAlgebra.single .. *
                                (AddMonoidAlgebra.single .. * LaurentPolynomial.invert _)).coeff
                            s =
                          _
                      grind [AddMonoidAlgebra.coeff_single_mul_apply,
                        LaurentPolynomial.invert_apply]
                      obtain ⟨k, hk, h⟩ :
                        ∃ k,
                          2 * k + p.residual.wordWeight = l.wordWeight + r.wordWeight ∧
                            ∀ rev,
                              Bool.PoleApprox rev k
                                (p.weight fun x y => x.2.kernelNumerator y.2) fun N =>
                                p.weight fun x y =>
                                  if rev then -N.contractionPolynomial y x
                                  else N.contractionPolynomial x y
                      clear hL
                      have auxLemma rev i j :
                        Bool.PoleApprox rev (i + j + 1) (i.kernelNumerator j) fun N =>
                          if rev then -N.contractionPolynomial (Bool.true, j) (Bool.false, i)
                          else N.contractionPolynomial (Bool.false, i) (Bool.true, j)
                      have auxLemma' i j :
                        (-j.kernelNumerator i = (-1) ^ (i + j + 1) * i.kernelNumerator j)
                      unfold Nat.kernelNumerator
                      rw [add_comm.infer2, Nat.choose_symm_add.symm, pow_succ, pow_add]
                      grind [show ((-1) ^ i * (-1) ^ i = 1) by simp [mul_pow.infer3.symm]]
                      have auxLemma r i j :
                        Nat.negativeChoose r i * r.choose j =
                          i.kernelNumerator j * Int.forwardKernel (i + j + 1) (r - j)
                      by_cases h : j ≤ r
                      obtain ⟨t, rfl⟩ := h.exists_eq_add_of_le
                      simp [Nat.negativeChoose,
                        Nat.kernelNumerator, mul_assoc, Int.forwardKernel,
                        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
                      exact_mod_cast by
                        simpa [add_comm, add_left_comm, mul_comm] using
                          (Nat.choose_mul (n := i + j + t) (k := i + j) (s := i)
                              (by omega)).symm
                      rw [Nat.choose_eq_zero_of_lt (by omega)]
                      simp [((by omega) : (r : ℤ) - j = .negSucc (j - r - 1)), Int.forwardKernel]
                      let := if rev then i else j
                      let u r := i.kernelNumerator j * Int.forwardKernel (i + j + 1) (r - this)
                      have hu r (h : r < this) : u r = 0
                      simp [u, (by omega : (r : ℤ) - this = .negSucc (this - r - 1)),
                        Int.forwardKernel]
                      refine
                        ⟨(∑ r ∈ Finset.range ·, Polynomial.monomial (r - this) (u r)), fun N =>
                          ?_, fun n => ?_⟩
                      dsimp
                      · cases rev <;> simp only [Bool.false_eq_true, ite_false] <;>
                              rw [Nat.contractionPolynomial,
                                Fin.sum_univ_eq_sum_range fun r =>
                                  r.annihilationCoeff _ * r.creationCoeff _] <;>
                            simp only [Finset.sum_neg_distrib.infer1.symm, Bool.poleEmbed,
                              ite_true, map_sum,
                              Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
                              LaurentPolynomial.invert_T, Finset.mul_sum] <;>
                          refine rfl.sum_congr fun r _ => ?_
                        all_goals
                          by_cases hr : r < this
                          · simp [this] at hr
                            simp [hu r hr, Nat.creationCoeff, Nat.choose_eq_zero_of_lt hr]
                          simp [this] at hr
                          simp only [Nat.annihilationCoeff, Nat.creationCoeff, Bool.fieldExponent,
                            ite_true, Bool.false_eq_true, ite_false, LaurentPolynomial.T_zero,
                            mul_one, this, reduceIte, Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]
                        grind
                        rw [mul_right_comm.infer3, map_mul.infer3.symm, neg_mul.infer2.symm,
                          map_neg.infer2.symm, auxLemma, neg_mul.infer2.symm, auxLemma',
                          mul_left_comm.infer2 LaurentPolynomial.T.infer1,
                              LaurentPolynomial.T_add.infer2.symm,
                          mul_assoc.infer3.symm, map_mul.infer3.symm, mul_assoc]
                        grind
                      filter_upwards [Filter.eventually_gt_atTop.infer1] with N hN
                      rw [Polynomial.finsetSum_coeff,
                        Finset.sum_eq_single_of_mem (this + n) <| Finset.mem_range.mpr hN]
                      simp [u]
                      intro r hr hne
                      by_cases h : r < this
                      simp_all
                      simp [show r - this ≠ n by omega]
                      have mult {rev k l c d p q} :
                        Bool.PoleApprox rev k c p →
                          Bool.PoleApprox rev l d q →
                            Bool.PoleApprox rev (k + l) (c * d) fun N => p N * q N
                      intro ⟨P, hP, cp⟩ ⟨Q, hQ, cq⟩
                      use fun N => P N * Q N
                      constructor
                      intro N
                      cases rev
                      simp [hP, hQ, Bool.poleEmbed]
                      simp only [hP, hQ, Bool.poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add,
                        neg_add, LaurentPolynomial.T_add]
                      ring
                      intro n
                      filter_upwards [(Filter.eventually_all_finset
                              (Finset.HasAntidiagonal.antidiagonal n)).mpr
                          fun t _ => cp t.1 |>.and <| cq t.2] with
                        N hN
                      rw [Polynomial.coeff_mul]
                      change _ = c * d * PowerSeries.coeff n _
                      grind [PowerSeries.invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul,
                        Finset.mul_sum, Finset.sum_congr, Int.forwardKernel]
                      induction l generalizing r
                      exact .intro 0 <| .intro rfl fun rev => by simpa
                          [List.Matching.weight] using rev.constant 1
                      rename_i x l ih
                      have := fun y hy => hl y <| List.mem_cons_of_mem _ hy
                      rcases p with p | ⟨j, p⟩
                      let ⟨k, hk, h⟩ := ih p this hr
                      refine ⟨k, ?_, h⟩
                      simp [List.Matching.residual, List.wordWeight] at *
                      omega
                      let ⟨k, hk, h⟩ :=
                        ih p this fun y hy => hr y <| List.mem_of_mem_eraseIdx hy
                      let localVal := r[j.val]
                      refine ⟨x.2 + localVal.2 + 1 + k, ?_, fun rev => ?_⟩
                      have :=
                        (List.getElem_cons_eraseIdx_perm j.isLt |>.map fun x =>
                            2 * x.2 + 1).sum_eq
                      simp [List.Matching.residual, List.wordWeight, localVal] at *
                      omega
                      have := auxLemma rev x.2 localVal.2
                      rw [show (Bool.false, x.2) = x by rw [← hl _ List.mem_cons_self],
                        show (Bool.true, localVal.2) = localVal by
                          rw [← hr.infer1 <| List.getElem_mem j.isLt]] at this
                      simpa [List.Matching.weight, mul_assoc] using
                        mult ((mult (rev.constant ((-1) ^ l.length * (-1) ^ j.val))) this) (h rev)
                      have clear {rev a p} k L :
                        Bool.PoleApprox rev (k + L) a p →
                          Bool.PoleApprox rev k a ((1 - LaurentPolynomial.T 1) ^ L * p ·)
                      intro ⟨P, hP, cp⟩
                      refine ⟨((1 - Polynomial.X) ^ L * P ·), fun N => ?_, fun n => ?_⟩
                      simp [hP, Bool.poleEmbed]
                      have :
                        ((LaurentPolynomial.T (-L) : LaurentPolynomial ℤ) =
                          LaurentPolynomial.T (-1) ^ L)
                      simp
                      simp only [LaurentPolynomial.T_add, this, pow_add,
                        ← (by
                            rw [sub_mul, mul_left_comm (LaurentPolynomial.T 1) _,
                              LaurentPolynomial.T_add.infer2.symm]
                            simp [sub_eq_add_neg, add_comm] :
                            (1 - (LaurentPolynomial.T 1) : LaurentPolynomial ℤ) *
                                (-1 * LaurentPolynomial.T (-1)) =
                              1 - LaurentPolynomial.T (-1)),
                        mul_pow]
                      ring
                      filter_upwards [Filter.eventually_all_finset _ |>.mpr fun (t : ℕ × ℕ) _ ↦
                          cp t.2] with
                        N hN
                      simp only [Polynomial.coeff_mul, Int.forwardKernel]
                      rw [←
                        PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ..,
                        PowerSeries.coeff_mul, Finset.mul_sum]
                      apply rfl.sum_congr
                      intro t this
                      rw [hN t this, Polynomial.coeff_coe.infer2.symm]
                      simp [Int.forwardKernel]
                      ring
                      have hf := h Bool.false
                      have := h Bool.true
                      simp at hf this
                      by_cases hp : p.residual = []
                      rw [hp, show List.wordWeight _ = 0 from rfl] at hk
                      rw [show k = 1 + L by omega] at hf this
                      filter_upwards [auxLemma (clear 1 L hf) s,
                        auxLemma (clear 1 L this) s] with N h₁ h₂
                      split_ifs <;> simp_all [Finset.mixedNormal, ← mul_sub]
                      have : 0 < p.residual.wordWeight
                      cases he : p.residual
                      tauto
                      simp [List.wordWeight]
                      let ⟨n, hn⟩ := Nat.exists_eq_add_of_le <| show k ≤ L by omega
                      have hc t :
                        (∀ᶠ N in Filter.atTop,
                          ((1 - LaurentPolynomial.T 1) ^ k *
                                  (p.weight (Nat.contractionPolynomial N) -
                                    p.weight fun x y => -N.contractionPolynomial y x)).coeff
                              t =
                            0)
                      filter_upwards [auxLemma (clear 0 k <| by simp; exact hf) t,
                        auxLemma (clear 0 k <| by simp; assumption) t] with N h₁ h₂
                      simp [mul_sub, h₁, h₂,
                        (funext fun _ => by simp [Int.reverseKernel, Int.forwardKernel_zero] :
                            Int.forwardKernel 0 = Int.reverseKernel 0)]
                      filter_upwards [auxLemma' _ hc
                          ((1 - LaurentPolynomial.T 1) ^ n * a.mixedNormal p.residual b) s] with
                      rw [Finsupp.sub_apply.infer3.symm, AddMonoidAlgebra.coeff_sub.infer2.symm]
                      grind
                    filter_upwards [Filter.eventually_all.mpr
                        fun p :
                          List.Matching (Bool.false.fieldWord i) (Bool.true.fieldWord j) =>
                        clearTerm p
                          (by
                            simp [auxLemma']
                            exact_mod_cast Finset.Nonempty.two_mul_order_add hi hij)
                          (by simp [Bool.fieldWord]) (by simp [Bool.fieldWord])] with
                      N hN
                    intro α β ha hb
                    have hac f g :
                      N.annihilationField f * N.creationField g +
                          N.creationField g * N.annihilationField f =
                        (Algebra.algebraMap _ _) (Nat.contractionPolynomial N f g) := by
                      simp [Nat.annihilationField, Nat.creationField, Nat.contractionPolynomial,
                        SpectralBooks.Fermion.weighted_anticommutator,
                        Fin.annihilation_mul_creation, Algebra.algebraMap_eq_smul_one]
                    have :=
                      congrArg (· α β) <|
                        SpectralBooks.Fermion.wickSum_reverse.infer2 _ hac
                          fun f g => by
                            simp [Nat.creationField,
                              SpectralBooks.Fermion.weighted_anticommutator,
                              SpectralBooks.Fermion.creation_mul_creation]
                          (Bool.false.fieldWord i) (Bool.true.fieldWord j)
                    simp [Bool.fieldWord] at this
                    unfold Nat.fieldMatrix Bool.fieldWord
                    rw [this.symm,
                      SpectralBooks.Fermion.normal_mul_normal.infer2 _ hac
                        fun f g => by
                          simp [Nat.annihilationField,
                            SpectralBooks.Fermion.weighted_anticommutator, Fin.annihilation,
                            ← Matrix.transpose_mul, ← Matrix.transpose_add,
                            SpectralBooks.Fermion.creation_mul_creation]
                        ..,
                      ← auxLemma i j hij.symm]
                    simp only [Function.wickSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                      SpectralBooks.Fermion.normal_matrix_apply,
                      Finset.sum_sub_distrib.infer2.symm, ha, hb, Function.fullContractions,
                      Finset.sum_mul, Finset.mul_sum, mul_sub, AddMonoidAlgebra.coeff_sum,
                      Finsupp.finsetSum_apply]
                    exact rfl.sum_congr (by solve_by_elim)))
            have hF : F.entry i j a b = if i = j ∧ a = b then 1 else 0
            trans ∑ l, B i l * d.entry l j a b
            simp only [F, SpectralBooks.Fermion.Factors.rowMap,
              SpectralBooks.Fermion.Factors.entry, Finset.sum_mul, mul_add, Finset.mul_sum,
              mul_assoc, Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.sum_comm]
            have hsplit i : d.entry i j a b = i.val.pairing j.val * if a = b then 1 else 0 := by
              unfold d SpectralBooks.Fermion.Factors.entry Function.fermionSplit
              conv_lhs =>
                simp only [Nat.Channel, mul_ite, MulZeroClass.mul_zero, Fintype.sum_prod_type,
                  Prod.ext_iff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.fermionLabel.fermionTag]
              by_cases he : i.val.card = j.val.card
              rw [hh _ _ _ i j he .., Finset.sum_add_distrib.symm]
              congr with a
              simp only [mul_sub, Finset.mul_sum]
              congr
              grind
              simpa using by grind
              simp [Finset.pairing, Finset.stateMinor, he, Ne.symm he]
            simp_rw [hsplit, mul_assoc.infer3.symm, Finset.sum_mul.infer3.symm]
            change (B * Matrix.of fun i j : H.fermionLabel ↦ i.val.pairing j.val) i j * _ = _
            rw [hB, Matrix.one_apply]
            grind
            by_cases he' : i = j <;>
              simpa [wire, WireGeometry.Cut.eval, WireGeometry.rev,
                SpectralBooks.Fermion.Factors.entry, he'] using
                congrArg (Int.cast : ℤ → K₁) hF.symm⟩
      all_goals
        apply
          prod (Real.sqrt_pos.mpr (by linarith)) <|
            SpectralBooks.Fermion.tendsto_states_log (by linarith) ..
      convert h.add <| this.const_mul 2 using 1
      funext
      unfold s
      push_cast
      ring
      ring
      convert h.sub <| this.const_mul 2 using 1
      funext
      unfold s
      push_cast
      ring
      ring
    let ⟨t', u', ⟨r, s, ⟨ht', hu', ⟨hr', hs, this⟩⟩⟩⟩ := this
    have cp z w p p' {v v'} (hv : Filter.Tendsto v' ..) :
      Filter.atTop.Tendsto _ <| 𝓝 <| t.wireGeometryCost Ω x y z w p p' u v :=
      (ht'.mul_const.infer1.add hu'.mul_const.infer1).add hv.mul_const.infer1
    rw [← add_zero (Max.max ..)]
    apply
      le_of_tendsto_of_tendsto ((ht'.mul_const _).add (hu'.mul_const _)) <|
        (cp z w p p' hr' |>.max (by solve_by_elim)).add <|
          tendsto_const_nhds.div_atTop (a := Ω { x, y, z, w }) tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_gt_atTop 0, ht'.eventually_const_lt ht,
      hu'.eventually_const_lt hu, hr'.eventually_const_lt <| Real.sqrt_pos.mpr (by linarith),
      hs.eventually_const_lt (by positivity), this] with n hn ha hb hc hd he
    let ⟨X, Y, ⟨R, R', ⟨_, _, ⟨_, _, ⟨f, g, ⟨hX, hY, ⟨hR, hR', hw⟩⟩⟩⟩⟩⟩⟩ := he
    have ne {A v} (hv : 0 < v) (he : bits A = v * n) : Nonempty A
    by_contra!
    rw [Tensor.bits_subsingleton] at he
    exact (hv.mul_pos (by positivity)).ne he
    have := ne ha hX
    have := ne hb hY
    have := ne hc hR
    have := ne hd hR'
    have cut {R} [Fintype R] [Nonempty R] (f : WireGeometry.Cut K₁ X Y R) z w p p' :
      P.val (WireGeometry.wl x y X |>.prod <| WireGeometry.wl z w Y) f.eval ≤
        ↑(Real.wireGeometryCost Ω x y z w p p' (bits X) (bits Y) (bits R) * Real.log 2) := by
      classical
      by_cases hf : f.eval = 0
      simp_all
      let := WireGeometry.wl p p' Y
      have col :
        P.val ((WireGeometry.wl ..).prod this) f.eval ≤
          P.val (WireGeometry.wl p p' R) (WireGeometry.W K₁ R)
      refine
        P.mono_kernel (f := fun t =>
          f.left t.2.1.1 t.2.2.1 t.1.1 * f.right t.2.1.2 t.2.2.2 t.1.2)
          (Layout.Pure.mul (Layout.At.pure (s := p) ?_) <| Layout.At.pure (s := p') ?_)
          (fun _ => ExtendedRiemannHypothesis.trivAV_le_one.infer1) ?_
      intro a b h
      dsimp
      rw [h.2.1.1 rfl, h.2.2.1 rfl, h.1.1 rfl]
      intro a b h
      dsimp
      rw [h.2.1.2 rfl, h.2.2.2 rfl, h.1.2 rfl]
      simp [Fintype.sum_prod_type, WireGeometry.Cut.eval, wire]
      have swap a b :
        P.real (this.prod (WireGeometry.wl a b X)) (f.eval ∘ Prod.swap) =
          P.real ((WireGeometry.wl a b X).prod this) f.eval
      unfold AbsoluteValue.FlexPrice.real
      congr 1
      refine P.val_equiv Equiv.prodComm.infer2 (fun _ _ _ h => h.symm) ?_
      simp
      have hX := P.move_wire this (f.eval ∘ Prod.swap) x y p p'
      have := P.move_wire (WireGeometry.wl x y X) f.eval z w p p'
      rw [P.val_eq_real _ hf, P.val_wire, WithBot.coe_le_coe,
        Flat.bits_log.infer1.symm] at col
      rw [swap, swap, Finset.pair_comm p' y, Flat.bits_log.infer1.symm] at hX
      rw [Finset.pair_comm p' w, Flat.bits_log.infer1.symm] at this
      rw [P.val_eq_real _ hf, WithBot.coe_le_coe, Real.wireGeometryCost]
      linarith
    let : Finset S := { x, y, z, w }
    have :=
      Trans.trans
        (P.val_add_le ⟨x, by simp [this]⟩
          (by
            simp [this, Set.subset_def, Layout.supp, WireGeometry.wl, Layout.wire, Layout.prod,
              Layout.atom]
            grind : (WireGeometry.wl .. |>.prod <| WireGeometry.wl z ..).supp ⊆ this)
          ..)
        (add_le_add_left
          (max_le_max (cut f z w p p')
            (Trans.trans
              (P.val_le_of_pull (f := WireGeometry.rev)
                    (fun _ => fun _ => fun _ => fun this => ⟨this.1, this.2.2, this.2.1⟩) <|
                  by simp :
                P.val ((WireGeometry.wl ..).prod (WireGeometry.wl ..))
                    (g.eval ∘ WireGeometry.rev) ≤
                  P.val ((WireGeometry.wl ..).prod (WireGeometry.wl ..)) g.eval)
              (cut g w z m m')))
          _)
    rw [hw.symm, P.val_tmul, P.val_wire, P.val_wire, WithBot.coe_max.infer2.symm,
      WithBot.coe_add.infer2.symm, WithBot.coe_add.infer2.symm, WithBot.coe_le_coe, ←
      (max_mul_of_nonneg _ _) Flat.log_two.le, ← Flat.bits_log, ← Flat.bits_log, ← mul_assoc, ←
      mul_assoc, ← add_mul, ← add_mul] at this
    have := Flat.log_two.le_of_mul_le_mul_right this
    rw [hX, hY] at this
    have hn : 0 < (n : ℝ) := by positivity
    apply hn.le_of_mul_le_mul_right _
    rw [add_mul (Max.max ..), hn.ne'.div_mul_cancel₀ _, (max_mul_of_nonneg _ _) hn.le]
    grind [Real.wireGeometryCost]
