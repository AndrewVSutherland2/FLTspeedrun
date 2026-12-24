import OAI.M86
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
noncomputable section
open Topology Finset

-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Wire geometry from prices with the trivial absolute value

The shifted crossing decomposes a pair of wires as two cuts. To price
a cut, first place both pairs of endpoints at the two cut locations,
where the price is bounded by the cost of the connecting wire. Move the
endpoints back using the general movement estimate for prices.

Joint convexity for wire distances is the two-site case of the same
placement theorem used for arbitrary tensors. Both arguments work over
any field, since the spectral crossing identity has integral coefficients.
-/

variable («K» «X») [Field «K»]
abbrev _root_.WireGeometry.W := wire «X» «K»

variable {«S»}
abbrev _root_.WireGeometry.wl := @Layout.wire «S»

section
variable («X» Y : Type)
abbrev _root_.WireGeometry.Quad := («X» × «X») × Y × Y

variable {«X» Y}
def _root_.WireGeometry.rev : WireGeometry.Quad «X» Y → WireGeometry.Quad «X» Y := ν q fee
    q.1 q.2.swap

structure _root_.WireGeometry.Cut («K» «X» Y «R» : Type) where
  (left right : «X» → Y → «R» → «K»)

variable {«K»} {«R» R'} [Fintype «R»]
def _root_.WireGeometry.Cut.eval (f : WireGeometry.Cut «K» «X» Y «R») (q : WireGeometry.Quad ..)  :=
  S r f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def _root_.WireGeometry.Cut.wireGeometryWorks [Fintype R'] (f : WireGeometry.Cut «K» «X» Y «R») (g :
    WireGeometry.Cut «K» «X» Y R') :=
  Function.tensorTmul G WireGeometry.W «K» «X» G WireGeometry.W «K» Y = f.eval + g.eval ∘
      WireGeometry.rev

/-! ## The shifted decomposition -/

end
/-- Predicate on dimension rates and scale, with all the types existential. -/
def _root_.Nat.CutSizes x y r r' (n : ℕ) :=
  ∃ («X» Y «R» R' : Type) (_ : Fintype «X») (_ : Fintype Y) (_ : Fintype «R») (_ : Fintype R')
    (f : WireGeometry.Cut «K» «X» Y «R») (g : WireGeometry.Cut «K» «X» Y R'),
    bits «X» = x * n ∧ bits Y = y * n ∧ bits «R» = r * n ∧ bits R' = r' * n ∧ f.wireGeometryWorks g

variable [DecidableEq «S»] (Ω : Finset «S» → ℝ)
def _root_.Real.wireGeometryCost x y z «w» «p» p' t «u» v :=
  t * (Ω {x,«p»} + Ω {y,p'}) + «u» * (Ω {z,«p»} + Ω {«w»,p'}) + v * Ω {«p»,p'}

variable {«K» Ω}
set_option maxHeartbeats 600000 in
/-- The width on pairs obeys the wire laws. -/
theorem _root_.Function.Price.price_laws («P» : Ω.Price F ExtendedRiemannHypothesis.trivAV «K») :
    Function.WireLaws μ a b Ω {a, b}
 where
  self := ν x by simpa using P.width_singleton x
  comm := μ x y Ω.congrOf Res Finset.pair_comm
  triangle := by
    intro a b c
    have := abs_sub_le_iff.mp <| P.move_leg_left G .atom c Bool G WireGeometry.W «K» Bool a b
    simp [AbsoluteValue.FlexPrice.real,P.val_wire, ← Flat.bits_log, Tensor.bits_bool] at this
    apply Flat.log_two.le_of_mul_le_mul_right _
    grind
  convex := by
    intro a b z a' b' z' t ht this h'
    let place (c d : «S») i := if i = Bool.true then d else c
    have he c d : (WireGeometry.wl Bool.false Bool.true Bool).map G place c d = WireGeometry.wl c d
        Bool
    simp [ place]
    have hc := P.real_between W WireGeometry.wl Bool.false Bool.true Bool G WireGeometry.W «K» Bool
      G place a a' G place b b' G place z z' ht <| by intro i _; cases i <;> assumption
    simp [he,AbsoluteValue.FlexPrice.real,P.val_wire] at hc
    apply Flat.log_two.le_of_mul_le_mul_right _
    grind
  crossing := by
    intro x y z «w» t «u» δ ht hu hl hr «p» p' m m'
    have : ∃ x y r r' ,
      Filter.atTop.Tendsto x F 𝓝 t ∧ Filter.atTop.Tendsto y F 𝓝 «u» ∧
      Filter.atTop.Tendsto r w 𝓝 Real.sqrt (t^2 + «u»^2 + δ) ∧
      Filter.atTop.Tendsto r' w 𝓝 Real.sqrt (t^2 + «u»^2 - δ) ∧
      tail n Filter.atTop Nat.CutSizes «K» F x n F y n F r n F r' n n := by
      have cut {x} (hx : Z x) :
          Filter.atTop.Tendsto (ν n Nat.fermionCut x n / T n ℝ ^2) <| 𝓝 <| x /
              SpectralBooks.Fermion.countCoefficient^2 :=
        V tendsto_nat_floor_mul_div_atTop w hx.div_nonneg sq_nonneg _ comp (V
            Filter.tendsto_pow_atTop
            (by norm_num : 2 ≠ 0) comp tendsto_natCast_atTop_atTop)
      let := -J C δ 2
      let s n := T F n.fermionCut G Max.max J C δ 2 0 ℤ - Nat.fermionCut G Max.max this 0 n
      have hstate x (hx : OVal x)
      have := @SpectralBooks.Fermion.tendsto_states_log (ν n Nat.fermionCut ..) (x^2) (by
          positivity)
        <| by simpa   using cut <| sq_nonneg x
      simpa  [hx.le.sqrt_sq] using this
      have hlabel := ht.tendsto_label_log_of_states G hstate t ht
      have h := V cut F sq_nonneg «u» add <| cut <| sq_nonneg t
      have := V cut G le_max_right J C δ 2 0 sub
         <| cut <| le_max_right this 0
      rw [← sub_div,max_zero_sub_max_neg_zero_eq_self] at this
      let H := Nat.fermionCut <| t^2
      have prod {D : ℕ → ℕ} {v} (hv : OVal v) (hD : Filter.atTop.Tendsto (ν n Real.logb 2 F D n /
          n) F 𝓝
          v) :
          Filter.atTop.Tendsto (ν n Real.logb 2 (u F H n^3 * D n : ) / n) F 𝓝 v

      have hH := cut <| sq_nonneg t
      have hc := SpectralBooks.Fermion.countCoefficient_pos
      have hQ : Filter.Tendsto (ν n Real.logb 2 ((H n + 1 : ) ^ 3) / n) ..
      have «u» := V V ((by
        convert hH.add <| tendsto_const_nhds.div_atTop (a := 1) <| Filter.tendsto_pow_atTop
            (by norm_num : 2 ≠
          0) |>.comp
          <| tendsto_natCast_atTop_atTop  using 1
        grind
        simp : Filter.Tendsto (ν n u F H n / T n ℝ ^2) Filter.atTop <| 𝓝 (t^2 /
            SpectralBooks.Fermion.countCoefficient^2)).logb (b:=2) <|
            by
          positivity).div_atTop tendsto_natCast_atTop_atTop add F (by
        simpa [Function.comp_def] using
          Real.tendsto_pow_logb_div_mul_add_atTop  1 0 1 one_ne_zero |>.comp
            tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 n / n)
                ..).const_mul 2 const_mul
              3
      simp at «u»
      apply u.congr'
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [Real.logb_div (by positivity) <| by positivity, Real.logb_pow, Real.logb_pow]
      grind
      apply (by simpa using hQ.add hD : ).congr'
      filter_upwards [hD.eventually_const_lt hv] with n hn
      have : F D n ≠ 0
      intro e
      simp [e] at hn
      simp [H]
      rw [Real.logb_mul (by positivity) (by positivity), add_div]
      let «E» := Nat.fermionCut <| «u»^2
      let rate (f : ℤ → ℤ → ℤ) n := Real.logb 2 (u F H n^3 * (Int.states' <| f B F «E» n F H n M 2
          F s n).card : ) / n
      refine ⟨_,_,F rate HAdd.hAdd,F rate HSub.hSub,hlabel,G hstate «u» hu,J,J,by
        unfold rate H «E»
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        generalize Nat.fermionCut (t^2) n = H, Nat.fermionCut («u»^2) n = «E», s n = s
        clear * - H «E» s «K» hn
        let mk «B» hB := Nat.pairing_left_inverse H
        let d := Function.fermionSplit SpectralBooks.Fermion.State.blockMode H «E» s
        let «F» := d.rowMap «B»
        refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
          ⟨names i a «k» F.plusLeft i a «k», names j b «k» F.plusRight j b «k»⟩,
          ⟨names i a «k» F.minusLeft i a «k», names j b «k» F.minusRight j b «k»⟩,
          J, J, J, J, J⟩
        all_goals try rw [Tensor.bits_eq, div_mul_cancel₀ _ <| by positivity]
        simp
        all_goals try simp [pow_succ, mul_assoc]
        · funext ⟨mk i j,a,b⟩
          have hh := w SpectralBooks.Fermion.coefficientIdentity_of_truncated
              SpectralBooks.Fermion.truncatedIdentity_of_laurent (by
                have auxLemma' i b : List.wordWeight G Bool.fieldWord b i = i.fermionWeight
                simp  [List.wordWeight, Bool.fieldWord]
                change X Multiset.map _ (i.sort _ : Multiset ℕ) sum = _
                simp
                rfl
                have auxLemma I «J»  : J.card = I.card → Function.fullContractions (μ f g
                    f.2.kernelNumerator g.2) F Bool.false.fieldWord I F Bool.true.fieldWord «J» =
                        I.pairing
                        «J»
                have auxLemma («S» : Finset ℕ) {n } (h : S.card = n) :
                  S.sort .. = List.ofFn F S.orderEmbOfFin h
                apply List.ext_getElem <;> simp [h, Finset.orderEmbOfFin_apply]
                have det κ n (l r : Fin n → Bool × ℕ) :
                  Function.fullContractions κ F List.ofFn l F List.ofFn r =
                    (-1 : ℤ) ^ n.choose 2 * (Matrix.of μ i j κ F l i <| r j).det := by
                  induction n
                  rfl
                  rename_i n ih
                  rw [List.ofFn_succ, Matrix.det_succ_row_zero, Finset.mul_sum]
                  conv_lhs =>
                    unfold Function.fullContractions
                    change ∑ «p» : List.Matching .. ⊕ Σ j : (List.ofFn r).length.Fin, List.Matching
                        .., _
                    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
                    simp [List.Matching.residual, List.Matching.weight, -List.ofFn_succ,
                        -List.isEmpty_iff]
                  apply w Fintype.sum_equiv finCongr List.length_ofFn
                  intro j
                  let s : Fin u n
                  use j.val
                  grind
                  rw [(by
                    apply List.ext_getElem
                    grind
                    intro i hi _
                    simp only [List.getElem_eraseIdx, List.getElem_ofFn, Fin.succAbove, Fin.lt_def,
                        Fin.coe_castSucc]
                    split <;> rfl :
                        V List.ofFn r eraseIdx s.val = List.ofFn (r <| s.succAbove ·))]
                  simp only [← mul_ite_zero, ← Finset.mul_sum]
                  unfold Function.fullContractions at ih
                  rw [ih, Nat.choose_succ_succ]
                  simp
                  erw [show V Matrix.of _ submatrix Fin.succ s.succAbove =
                    Matrix.of μ i s κ .. from rfl]
                  ring!
                intro h
                rw [Bool.fieldWord, Bool.fieldWord, auxLemma I rfl, auxLemma «J» h,
                  List.map_ofFn, List.map_ofFn, det]
                rw [Finset.pairing, Finset.stateMinor, dite_eq_left h, Finset.pairingSign, pow_add,
                    mul_assoc,
                  ← (by
                    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
                    rw [Finset.sum_map]; rfl : S i I.orderEmbOfFin rfl i = ∑ i ∈ I, i),
                  ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column]
                rfl
                intro i j a b hi hij _ s
                have clearTerm {l r } («p» : List.Matching l r)
                    {L } (hL : 2*L+2 = l.wordWeight + r.wordWeight)
                    (hl : J Local f l f.1 = Bool.false) (hr : J Local g r g.1 = Bool.true) :
                    let «P» := Finset.mixedNormal p.residual a b
                    tail N Filter.atTop (C 1  F LaurentPolynomial.T 1^L * M F p.weight
                        N.contractionPolynomial «P»).coeff
                        s -
                      (C 1  F LaurentPolynomial.T 1^L * M (p.weight μ x y
                          -Nat.contractionPolynomial N y x)
                          «P»).coeff s =
                      (if p.residual.isEmpty then p.weight μ x y x.2.kernelNumerator y.2 else 0) *
                        if a = b then 1 else 0 := by
                  have auxLemma'' s : s.forwardKernel 1 - Int.reverseKernel 1 s = 1
                  have h t : Int.forwardKernel 1 t = if t < 0 then 0 else 1
                  cases t <;> simp [Int.forwardKernel, PowerSeries.invOneSubPow]
                  rw [Int.reverseKernel, h, h]
                  omega
                  have auxLemma' (f : ℕ → LaurentPolynomial ℤ)
                    (h : Q s tail N Filter.atTop V f N coeff s = 0) «P» s :
                    tail N Filter.atTop (f N * «P»).coeff s = 0
                  filter_upwards [Filter.eventually_all_finset P.coeff.support |>.mpr
                    μ t _ h <| s + -t]
                  grind [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum, Finset.sum_eq_zero]
                  have auxLemma {rev «k» c «p» }
                    (h : Bool.PoleApprox rev «k» c «p») s :
                    tail N Filter.atTop V «p» N coeff s = c * (if rev then Int.reverseKernel else
                        Int.forwardKernel) «k» s
                  let receipt «P» hP cp := h
                  have hcoeff t : tail N Filter.atTop («P» N).toLaurent.coeff t = c *
                      t.forwardKernel «k»
                  cases t
                  rename_i n
                  filter_upwards [cp n] with N h
                  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective .. R h
                  apply Filter.Eventually.of_forall
                  intro
                  simp [Int.forwardKernel, LaurentPolynomial.coeff_toLaurent,
                      Finsupp.mapDomain_of_not_mem_image_support]
                  cases rev
                  simpa [hP, Bool.poleEmbed] using hcoeff s
                  filter_upwards [hcoeff <| -s-«k»] with N hN
                  rw [hP]
                  simp only [Bool.poleEmbed, ite_true, Int.reverseKernel]
                  change (AddMonoidAlgebra.single .. *
                    M Res AddMonoidAlgebra.single F LaurentPolynomial.invert _).coeff s = _
                  simp only [AddMonoidAlgebra.coeff_single_mul_apply,
                      LaurentPolynomial.invert_apply]
                  grind
                  obtain ⟨«k»,hk,h⟩ : E «k» 2 * «k» + p.residual.wordWeight = l.wordWeight +
                      r.wordWeight ∧
                      Q rev Bool.PoleApprox rev «k» (p.weight μ x y x.2.kernelNumerator y.2) ν N
                          p.weight μ x y if rev
                          then -N.contractionPolynomial y x
                          else N.contractionPolynomial x y
                  clear hL
                  have auxLemma rev i j :
                    Bool.PoleApprox rev u B i j F i.kernelNumerator j ν N if rev then
                        -N.contractionPolynomial (Bool.true,j)
                        (Bool.false,i)
                        else N.contractionPolynomial (Bool.false,i) (Bool.true,j)
                  have auxLemma' i j :
                    -j.kernelNumerator i = (-1) ^ u B i j * i.kernelNumerator j
                  unfold Nat.kernelNumerator
                  rw [add_comm .., ← Nat.choose_symm_add ..]
                  rw [pow_succ,pow_add]
                  grind [show (-1:ℤ)^i * (-1)^i = 1 by rw [← mul_pow];simp]
                  have auxLemma r i j :
                    Nat.negativeChoose r i * r.choose j =
                      i.kernelNumerator j * Int.forwardKernel u B i j C r j
                  by_cases h : j ≤ r
                  obtain ⟨t,rfl⟩ := h.exists_eq_add_of_le
                  rw [Nat.cast_add, add_sub_cancel_left,
                    Nat.negativeChoose,Nat.kernelNumerator,mul_assoc,mul_assoc]
                  simp [Int.forwardKernel,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
                  exact_mod_cast by
                   simpa [add_comm,add_left_comm, mul_comm] using (Nat.choose_mul (n := i+j+t) («k»
                    := i+j) (s := i) <| by omega).symm
                  rw [Nat.choose_eq_zero_of_lt <| by omega]
                  simp [(by omega : T r ℤ -j = .negSucc C C j r  1), Int.forwardKernel]
                  let := if rev then i else j
                  let «u» r := i.kernelNumerator j * Int.forwardKernel u B i j C r this
                  have hu r (h : r < this) : «u» r = 0
                  simp [«u», (by omega : T r ℤ -this = .negSucc C C this r  1), Int.forwardKernel]
                  refine ⟨(∑ r ∈ Finset.range ·, Polynomial.monomial C r this F «u» r), ν N J, ν n
                      J⟩
                  dsimp
                  · cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
                      rw [Nat.contractionPolynomial, Fin.sum_univ_eq_sum_range ν r
                          r.annihilationCoeff _ *
                          r.creationCoeff _] <;>
                      simp only [← Finset.sum_neg_distrib, Bool.poleEmbed, ite_true,
                          Bool.false_eq_true,
                          ite_false,
                          map_sum,
                      Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
                          LaurentPolynomial.invert_T, Finset.mul_sum] <;>
                      refine rfl.sum_congr μ r _ J
                    all_goals
                      by_cases hr : r < this
                      · simp [this] at hr
                        simp [hu r hr, Nat.creationCoeff, Nat.choose_eq_zero_of_lt hr]
                      simp [this] at hr
                      simp only [Nat.annihilationCoeff, Nat.creationCoeff, Bool.fieldExponent,
                          ite_true,
                        Bool.false_eq_true, ite_false, LaurentPolynomial.T_zero, mul_one, this,
                            reduceIte,
                            Nat.cast_sub hr,
                            Nat.cast_add, Nat.cast_one]
                    simp only [← mul_assoc, ← map_mul, auxLemma, «u», this, Bool.false_eq_true,
                        reduceIte]
                    rw [mul_right_comm .., ← map_mul, ← neg_mul,
                      ← map_neg, auxLemma,
                      ← neg_mul, auxLemma', P mul_left_comm <| LaurentPolynomial.T _, ←
                          LaurentPolynomial.T_add, ← mul_assoc, ←
                          map_mul,
                        mul_assoc]
                    grind
                  filter_upwards [Filter.eventually_gt_atTop _] with N hN
                  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem B this n <|
                      Finset.mem_range.mpr hN]
                  simp [«u»]
                  intro r hr hne
                  by_cases h : r < this
                  simp_all
                  simp [Polynomial.coeff_monomial, show r-this ≠ n by omega]
                  have mult {rev «k» l c d «p» q } : Bool.PoleApprox rev «k» c «p» → Bool.PoleApprox
                      rev l d q →
                    Bool.PoleApprox rev B «k» l M c d ν N «p» N*q N
                  intro ⟨«P», hP, cp⟩ receipt «Q» hQ cq
                  use ν N «P» N * «Q» N
                  constructor
                  intro N
                  cases rev
                  simp [hP,hQ,Bool.poleEmbed]
                  simp only
                      [hP, hQ, Bool.poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add,
                          LaurentPolynomial.T_add]
                  ring
                  intro n
                  filter_upwards [V Filter.eventually_all_finset F
                      Finset.HasAntidiagonal.antidiagonal n mpr
                      μ t _ cp t.1 |>.and <| cq t.2] with N hN
                  rw [Polynomial.coeff_mul]
                  change _ = c*d*PowerSeries.coeff n _
                  rw [PowerSeries.invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul,
                      Finset.mul_sum]
                  grind [Finset.sum_congr, Int.forwardKernel]
                  induction l generalizing r
                  use 0
                  constructor
                  rfl
                  intro rev
                  simpa [List.Matching.weight] using rev.constant 1
                  rename_i x l ih
                  have := μ y hy hl y <| List.mem_cons_of_mem _ hy
                  rcases «p» with «p» | ⟨j,«p»⟩
                  let receipt «k» hk h := ih «p» this hr
                  refine receipt «k» J h
                  simp [List.Matching.residual, List.wordWeight] at *
                  omega
                  let receipt «k» hk h := ih «p» this μ y hy hr y <| List.mem_of_mem_eraseIdx hy
                  let localVal := r[j.val]
                  refine receipt B u B x.2 localVal.2 «k» J ν rev J
                  have := (List.getElem_cons_eraseIdx_perm j.isLt |>.map ν x u M 2 x.2).sum_eq
                  simp [List.Matching.residual, List.wordWeight,localVal] at *
                  omega
                  have := auxLemma rev x.2 localVal.2
                  rw [show (Bool.false, x.2) = x by rw [← hl _ List.mem_cons_self],
                      show (Bool.true, localVal.2) = localVal by rw [← hr _ <| List.getElem_mem
                          j.isLt]] at this
                  simpa [List.Matching.weight, mul_assoc]
                    using mult G mult F rev.constant ((-1)^l.length * (-1)^j.val) this F h rev
                  have clear {rev a «p» }
                    «k» L : Bool.PoleApprox rev B «k» L a «p» → Bool.PoleApprox rev «k» a (C 1 F
                        LaurentPolynomial.T 1^L * «p» ·)
                  intro receipt «P» hP cp
                  refine ⟨(C 1 Polynomial.X^L * «P» ·), ν N J, ν n J⟩
                  simp [hP, Bool.poleEmbed]
                  have : (LaurentPolynomial.T <| -L : LaurentPolynomial ℤ) = LaurentPolynomial.T
                      (-1)^L
                  simp
                  simp only [Nat.cast_add, neg_add, LaurentPolynomial.T_add, this, pow_add,
                    ← (by
                    rw [sub_mul, mul_left_comm F LaurentPolynomial.T 1 _, ← LaurentPolynomial.T_add]
                    simp [sub_eq_add_neg, add_comm]: (1 - LaurentPolynomial.T 1: LaurentPolynomial
                        ℤ) * (-1 * LaurentPolynomial.T
                        (-1)) = 1 - LaurentPolynomial.T
                        (-1)),
                      mul_pow]
                  ring
                  filter_upwards [Filter.eventually_all_finset _ |>.mpr
                      fun (t : ℕ × ℕ) _ ↦ cp t.2] with N hN
                  rw [Polynomial.coeff_mul]
                  simp only [Int.forwardKernel, Int.ofNat_eq_natCast]
                  rw [← PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ..,
                      PowerSeries.coeff_mul, Finset.mul_sum]
                  apply rfl.sum_congr
                  intro t this
                  rw [hN t this, ← Polynomial.coeff_coe]
                  simp  [
                    Int.forwardKernel]
                  ring
                  have hf := h Bool.false
                  have := h Bool.true
                  simp at hf this
                  by_cases hp : p.residual = []
                  rw [hp, show List.wordWeight _ = 0 from rfl] at hk
                  rw [show «k» = 1+L by omega] at hf this
                  filter_upwards [auxLemma W clear 1 L hf s, auxLemma W clear 1 L this
                      s] with N h₁ h₂
                  split_ifs <;> simp_all [Finset.mixedNormal, ← mul_sub]
                  have : OVal p.residual.wordWeight
                  cases he : p.residual
                  tauto
                  simp [List.wordWeight]
                  let mk n hn := Nat.exists_eq_add_of_le <| show «k» ≤ L by omega
                  have hc t : tail N Filter.atTop (C 1  F LaurentPolynomial.T 1^«k» * (p.weight F
                      Nat.contractionPolynomial N -
                      p.weight μ x y -N.contractionPolynomial y x)).coeff t = 0
                  filter_upwards [auxLemma (clear 0 «k» <| by simp; exact hf) t,
                    auxLemma (clear 0 «k» <| by simp; assumption) t] with N h₁ h₂
                  simp  [mul_sub,  h₁, h₂, (by
                      have h s : Int.forwardKernel 0 s = if s = 0 then 1 else 0
                      cases s <;> simp [Int.forwardKernel, PowerSeries.invOneSubPow_zero]
                      funext ; simp [Int.reverseKernel, h] : Int.forwardKernel 0 =
                          Int.reverseKernel 0)]
                  filter_upwards [auxLemma' _ hc (C 1  F LaurentPolynomial.T 1^n * a.mixedNormal
                      p.residual b)
                      s] with
                  rw [← Finsupp.sub_apply, ← AddMonoidAlgebra.coeff_sub]
                  grind
                filter_upwards [Filter.eventually_all.mpr
                  fun «p» : List.Matching F Bool.false.fieldWord i F Bool.true.fieldWord j =>
                    clearTerm «p» (by
                  rw [auxLemma', auxLemma']
                  exact_mod_cast Finset.Nonempty.two_mul_order_add hi hij)
                      (by simp [Bool.fieldWord]) (by simp [Bool.fieldWord])
                      ]
                      with N hN
                intro α β ha hb
                have hac f g :
                    N.annihilationField f * N.creationField g + N.creationField g *
                        N.annihilationField
                        f =
                      P Algebra.algebraMap W Nat.contractionPolynomial N f g :=
                  by simp [Nat.annihilationField, Nat.creationField, Nat.contractionPolynomial,
                      SpectralBooks.Fermion.weighted_anticommutator, Fin.annihilation_mul_creation,
                          smul_ite,
                      Algebra.algebraMap_eq_smul_one]
                have := congrArg (· α β) <| P SpectralBooks.Fermion.wickSum_reverse _ hac
                    (μ f g by
                        simp [Nat.creationField, SpectralBooks.Fermion.weighted_anticommutator,
                        SpectralBooks.Fermion.creation_mul_creation])
                        F Bool.false.fieldWord i F Bool.true.fieldWord j
                simp [Bool.fieldWord] at this
                unfold Nat.fieldMatrix Bool.fieldWord
                rw [← this, P SpectralBooks.Fermion.normal_mul_normal _ hac (μ f g
                    by simp [Nat.annihilationField, SpectralBooks.Fermion.weighted_anticommutator,
                        Fin.annihilation, ← Matrix.transpose_mul, ← Matrix.transpose_add,
                            SpectralBooks.Fermion.creation_mul_creation]) .., ← auxLemma i j
                                hij.symm]
                simp only [Function.wickSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                    SpectralBooks.Fermion.normal_matrix_apply, ← Finset.sum_sub_distrib]
                simp only [ha, hb, Function.fullContractions, Finset.sum_mul, Finset.mul_sum,
                    sub_mul,
                    mul_sub,
                  AddMonoidAlgebra.coeff_sum,
                    Finsupp.finsetSum_apply]
                exact rfl.sum_congr (by tauto))
          have hF : F.entry i j a b = if i=j ∧ a=b then 1 else 0
          trans S l «B» i l * d.entry l j a b
          simp only [«F», SpectralBooks.Fermion.Factors.rowMap,
              SpectralBooks.Fermion.Factors.entry, Finset.sum_mul, mul_add, Finset.mul_sum,
              mul_assoc, Finset.sum_add_distrib]
          congr 1 <;> rw [Finset.sum_comm]
          have hsplit i : d.entry i j a b = i.val.pairing j.val * if a=b then 1 else 0 := by
            unfold d SpectralBooks.Fermion.Factors.entry Function.fermionSplit
            conv_lhs => simp only [Nat.Channel, mul_ite, MulZeroClass.mul_zero,
                Fintype.sum_prod_type,
                Prod.ext_iff,
                ite_and,
              Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
                  ite_true,
                  Nat.fermionLabel.fermionTag]
            by_cases he : i.val.card = j.val.card
            rw [hh _ _ _ i j he .., ← Finset.sum_add_distrib]
            congr with a
            simp only [mul_sub, Finset.mul_sum]
            congr
            grind
            simpa  using by grind
            simp [Finset.pairing, Finset.stateMinor,he,Ne.symm he]
          simp_rw [hsplit, ← mul_assoc]
          rw [← Finset.sum_mul]
          change («B» * Matrix.of fun i j : H.fermionLabel ↦ i.val.pairing j.val) i j * _ = _
          rw [hB, Matrix.one_apply]
          grind
          by_cases he' : i = j <;>
            simpa [WireGeometry.W, wire, WireGeometry.Cut.eval, WireGeometry.rev,
                SpectralBooks.Fermion.Factors.entry,  he'] using
              congrArg (Int.cast : ℤ → «K») hF.symm⟩
      all_goals apply prod (Real.sqrt_pos.mpr <| by linarith) <|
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
    let receipt t' u' receipt r s receipt ht' hu' receipt hr' hs this := this
    have cp z «w» «p» p' {v v'} (hv : Filter.Tendsto v' ..) :
        Filter.atTop.Tendsto _ <| 𝓝 <| t.wireGeometryCost Ω x y z «w» «p» p' «u» v :=
      V V ht'.mul_const _ add F hu'.mul_const _ add <| hv.mul_const _
    rw [← add_zero Res Max.max]
    apply le_of_tendsto_of_tendsto w V ht'.mul_const _ add hu'.mul_const _
      <| (cp z «w» «p» p' hr' |>.max <| by tauto).add
        <| tendsto_const_nhds.div_atTop (a := Ω {x,y,z,«w»}) tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_gt_atTop 0, ht'.eventually_const_lt ht,
        hu'.eventually_const_lt hu,
      hr'.eventually_const_lt <| Real.sqrt_pos.mpr <| by linarith  ,
      hs.eventually_const_lt <| by positivity, this]
      with n hn ha hb hc hd he
    let receipt «X» Y receipt «R» R' receipt _ _ receipt _ _ receipt f g receipt hX hY receipt hR
        hR' hw := he
    have ne {A v} (hv : OVal v) (he : bits A = v*n) : Nonempty A
    by_contra!
    rw [Tensor.bits_subsingleton] at he
    exact V hv.mul_pos (by positivity) ne he
    have := ne ha hX
    have := ne hb hY
    have := ne hc hR
    have := ne hd hR'
    have cut {«R»} [Fintype «R»] [Nonempty «R»]
        (f: WireGeometry.Cut «K» «X» Y «R») z «w» «p» p' :
        P.val (WireGeometry.wl x y «X» |>.prod <| WireGeometry.wl z «w» Y) f.eval ≤
          ↑(Real.wireGeometryCost Ω x y z «w» «p» p' F bits «X» F bits Y F bits «R» * Real.log
              2) := by
      classical
      by_cases hf : f.eval = 0
      simp [hf]
      let := WireGeometry.wl «p» p' Y
      have col : P.val F (WireGeometry.wl ..).prod this f.eval ≤ P.val W WireGeometry.wl «p» p' «R»
          G
          WireGeometry.W «K» «R»
      refine P.mono_kernel
        (f := ν t f.left t.2.1.1 t.2.2.1 t.1.1 * f.right t.2.1.2 t.2.2.2 t.1.2)
        (Layout.Pure.mul (Layout.At.pure (s := «p») J) <| Layout.At.pure (s := p') J)
        (k ExtendedRiemannHypothesis.trivAV_le_one _) J
      intro a b h
      dsimp
      rw [h.2.1.1 rfl, h.2.2.1 rfl, h.1.1 rfl]
      intro a b h
      dsimp
      rw [h.2.1.2 rfl, h.2.2.2 rfl, h.1.2 rfl]
      simp [Fintype.sum_prod_type, WireGeometry.Cut.eval,  wire]
      have swap a b :
          P.real F this.prod W WireGeometry.wl a b «X» (f.eval ∘ Prod.swap) =
            P.real F (WireGeometry.wl a b «X»).prod this f.eval
      unfold AbsoluteValue.FlexPrice.real
      congr 1
      apply P.val_equiv Res Equiv.prodComm
      intro _ _ _ h
      exact h.symm
      simp
      have hX := «P».move_wire this (f.eval ∘ Prod.swap) x y «p» p'
      have := «P».move_wire W WireGeometry.wl x y «X» f.eval z «w» «p» p'
      rw [P.val_eq_real _ hf, P.val_wire, WithBot.coe_le_coe, ← Flat.bits_log] at col
      rw [swap, swap, Finset.pair_comm p' y, ← Flat.bits_log] at hX
      rw [Finset.pair_comm p' «w», ← Flat.bits_log] at this
      rw [P.val_eq_real _ hf, WithBot.coe_le_coe, Real.wireGeometryCost]
      linarith
    let : Finset «S» := {x,y,z,«w»}
    have := P.val_add_le ⟨x, by simp [this]⟩ (by
      simp [this, Set.subset_def, Layout.supp, WireGeometry.wl, Layout.wire, Layout.prod,
          Layout.atom]
      grind : (WireGeometry.wl
            .. |>.prod <| WireGeometry.wl z
                ..).supp ⊆ this) .. R add_le_add_left G max_le_max (cut f z «w»
                    «p» p') ((P.val_le_of_pull (f := WireGeometry.rev)
          (k k k ν this receipt this.1 this.2.2 this.2.1) <| by simp : P.val F (WireGeometry.wl
              ..).prod Res WireGeometry.wl (g.eval ∘ WireGeometry.rev) ≤
        P.val F (WireGeometry.wl ..).prod Res WireGeometry.wl g.eval) R cut g «w» z m m') _
    rw [← hw, P.val_tmul, P.val_wire, P.val_wire, ← WithBot.coe_max, ← WithBot.coe_add,
      ← WithBot.coe_add, WithBot.coe_le_coe, ← P max_mul_of_nonneg Flat.log_two.le,
      ← Flat.bits_log, ← Flat.bits_log, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul] at this
    have := Flat.log_two.le_of_mul_le_mul_right this
    rw [hX,hY] at this
    have hn : OVal T n ℝ
    positivity
    apply hn.le_of_mul_le_mul_right _
    rw [add_mul Res Max.max, hn.ne'.div_mul_cancel₀ _, P max_mul_of_nonneg hn.le]
    grind [Real.wireGeometryCost]
