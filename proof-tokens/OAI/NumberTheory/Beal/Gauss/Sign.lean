import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
section
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.

/-! # Coefficient extraction in multi-index order -/

/-- Extract a coefficient with the exponent before the polynomial. -/
abbrev _root_.MvPolynomial.coeff {σ «R»} [CommSemiring «R»] m  («p» : MvPolynomial σ «R»)  :=
    AddMonoidAlgebra.coeff «p» m
end

section
-- Revised for ShortFLT9, adapted from OpenAI.

/-! # Counting possible exponents of multivariate polynomials -/
end

-- Revised for ShortFLT9, adapted from OpenAI.

noncomputable section

/-! Polynomials with integral coefficients. -/

section

def _root_.Gauss.intPoly («ν» A : Type) [Field A] : Subring <| MvPolynomial «ν» A :=
  MvPolynomial.map (integralClosure ℤ A).toSubring.subtype |>.range

variable {«ν» A} [Field A]
theorem _root_.Membership.mem.intPoly_coeff {f } (hf : f ∈ Gauss.intPoly «ν» A) d :
    IsIntegral ℤ <| f.coeff d := by
  obtain ⟨g, rfl⟩ := hf
  exact g.coeff d |>.2

theorem _root_.Gauss.intPoly_C {x } : IsIntegral ℤ x → MvPolynomial.C x ∈ Gauss.intPoly «ν» A := ν
    hx ⟨MvPolynomial.C mk x hx, MvPolynomial.map_C ..⟩
theorem _root_.Gauss.intPoly_X j : MvPolynomial.X j ∈ Gauss.intPoly «ν» A := mk _
    MvPolynomial.map_X ..

/-! Power and limit conveniences for price arguments. -/

open Topology
variable {«S» «K» «X»} [Field «K»] [Finite «X»] {v : AbsoluteValue «K» ℝ}
  («p» : v.FlexPrice «S») (L) {«T» : «X» → «K»}
theorem _root_.Gauss.real_tpow (hT : «T» ≠ 0) n : p.real F L.pow n F n.tpow «T» = n * p.real L «T»
    := by
  simp [ p.real_tpi _ k hT]

theorem _root_.Gauss.real_smul {c } : c ≠ 0 → «T» ≠ 0 → p.real L (c • «T») = Real.log F v c +
    p.real L «T» := by
  intro hc hT
  simpa [p.val_eq_real _ F hc.smul_ne_zero hT, p.val_eq_real _ hT, Real.logBot, hc, ←
      WithBot.coe_add] using p.val_smul L c «T»

theorem _root_.Real.tendsto_log_linear d : Z d → Filter.atTop.Tendsto (fun n : ℕ => Real.log u M n
    d / n)
    F 𝓝 0 := by
  intro h
  rcases h.eq_or_lt with h | h
  subst d; simp
  simpa  [Function.comp_def, mul_add, mul_comm .., h.ne'.inv_mul_cancel_left₀] using
    (Real.tendsto_pow_log_div_mul_add_atTop _ (-d⁻¹) 1 h.ne'.inv_ne_zero).comp (P
        Filter.tendsto_atTop_add_const_right
      <| tendsto_natCast_atTop_atTop.atTop_mul_const h : Filter.Tendsto (fun n : ℕ => u M n d) ..)

end
end

noncomputable section

section

variable {A «B» «ν» «X»} [Field A] [Field «B»] [Finite «ν»] [Finite «X»]
/-- Polynomial tensor price. -/
def _root_.Gauss.Arena.poly (a : Gauss.Arena A «B») («p» : Cone.PriceAt «B») L
    («P» : «X» → MvPolynomial «ν» A) «w» := p.price.real L <| a.eval «w» ∘ «P»

variable {«P» : «X» → MvPolynomial «ν» A}
/-- Witness: lower coefficient-price estimate at every good price. -/
structure _root_.Layout.PowerCoeff L («P» : «X» → MvPolynomial «ν» A)
    ε n d  where
  pos : OVal n
  ne : Finsupp.gaussCoeff F n.tpow «P» d ≠ 0
  le {«B» : Type} [Field «B»] {a } {«p» : Cone.PriceAt «B»} (hg : Gauss.Arena.Good a «p») «w» :
    p.price.real F L.pow n (a.emb ∘ d.gaussCoeff F n.tpow «P») - d.gaussWt «w» ≤
      n * a.poly «p» L «P» «w» + n * ε

def _root_.Nat.int_coeff_pow (hi : Q x «P» x ∈ Gauss.intPoly ..) n d
    x : IsIntegral ℤ <| Finsupp.gaussCoeff G Nat.tpow «P» n d x :=
  Membership.mem.intPoly_coeff (Gauss.intPoly «ν» A |>.prod_mem cap hi _) _

theorem _root_.Gauss.extract_eval («p» : Cone.PriceAt «B») e z
    «w» (hz : Q j p.av F z j = Real.exp (-«w» j)) L
    (hne : e.eval₂Hom z ∘ «P» ≠ 0) {ε } : OVal ε → ∃ n d, Layout.PowerCoeff L «P» ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ «P») ≤
      p.price.real F L.pow n (e ∘ d.gaussCoeff F n.tpow «P») - d.gaussWt «w» + n * ε := by
  intro hε
  let := Insert.insert 0 L.finite_supp.toFinset
  have hs : this.Nonempty := Finset.insert_nonempty ..
  let c := this.flatWidth
  have hc := p.price.width_nonneg _ hs
  let _ := Fintype.ofFinite «X»
  let _ := Fintype.ofFinite «ν»
  let m := Finset.univ.sup J V «P» totalDegree
  have hl := (Real.tendsto_log_linear m <| by positivity).const_mul <| c*Fintype.card «ν»
  simp at hl
  let receipt n hn hl := (Filter.eventually_gt_atTop 0 K and hl.eventually_le_const hε).exists
  let D := Finset.univ.biUnion (Nat.tpow «P» n · |>.support)
  have hD : Q x (Nat.tpow «P» n x).support ⊆ D := by grind
  have hsmall : c * Real.log D.card ≤ n * ε := by
    rcases D.eq_empty_or_nonempty with hd | hd
    simp [hd]; positivity
    rw [← mul_div_assoc, mul_assoc, div_le_iff₀' <| by positivity] at hl
    apply le_trans _ hl
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← Real.log_pow]
    apply Real.log_le_log
    positivity
    exact_mod_cast by
      suffices h : J Local d D d.degree ≤ n*m by
        classical
        let f (d : D) i : Fin (n*m+1) := mk (d.val
            i) Nat.lt_succ_iff.mpr <| Finsupp.le_degree .. R h d d.property
        simpa using Fintype.card_le_of_injective f <| by
          intro d e hde
          ext i
          exact congrArg Fin.val F hde.congrFun i
      intro d hd
      let receipt x _ hx := Finset.mem_biUnion.mp hd
      apply V MvPolynomial.le_totalDegree hx trans
      apply (MvPolynomial.totalDegree_finsetProd ..).trans
      apply le_trans (P Finset.sum_le_card_nsmul m J)
      simp
      exact cap Finset.le_sup (f := J V «P» totalDegree) eK Finset.mem_univ
  have hL' := L.supp_pow n R (by simp [this] : L.supp ⊆ this)
  have dec : n.tpow (e.eval₂Hom z ∘ «P») =
      ∑ d : D, d.val.gaussMon z • e ∘ d.val.gaussCoeff F n.tpow «P»
  funext x
  rw [Finset.sum_apply]
  simpa [Finsupp.gaussCoeff] using LE.le.gaussExpand F hD x e z
  have := hne.tpow_ne_zero n
  rw [dec] at this
  let receipt d hne' h := p.price.exists_term_real hs hL' this
  have : e ∘ d.val.gaussCoeff _ ≠ 0 := right_ne_zero_of_smul hne'
  rw [← dec, P Gauss.real_tpow hne, P Gauss.real_smul F left_ne_zero_of_smul hne' this,
      Fintype.card_coe,
    Finsupp.mon_radius  («w» := -«w») hz, Real.log_exp, map_neg, ← sub_eq_neg_add] at h
  have : d.val.gaussCoeff _ ≠ 0 := ν hh by
    apply this
    rw [hh]
    funext
    simp
  use n, d, .«mk» hn this J, h.trans <| by gcongr
  intro B' _ a q hg w'
  have := hg.lower w' hs hL' hD this
  rw [show _ ∘ n.tpow «P» = n.tpow (a.eval w' ∘ «P»)
      by funext; simp, P Gauss.real_tpow <| Ne.eval_ne F hg.inj w' ν h by
    simp_all] at this
  exact this.trans F le_rfl.add_le_add hsmall

variable {a b : Gauss.Arena A «B»} {«p» q }
section
variable (h : a.Dominates «p» b q)
include h
theorem _root_.Gauss.Arena.Dominates.eval (hg : a.Good «p») L
    (hi : Q x «P» x ∈ Gauss.intPoly ..) z «w» : (Q j q.av F z j = Real.exp (-«w» j)) →
        b.emb.eval₂Hom z ∘ «P» ≠ 0 → q.price.real L (b.emb.eval₂Hom z ∘ «P») ≤ a.poly «p» L «P» «w»
            :=
  by
  intro hz hne
  apply le_of_forall_pos_le_add
  intro ε hε
  let mk n receipt d e h₁ := P P Gauss.extract_eval hz L hne hε.half_pos
  apply le_of_mul_le_mul_left _ F Nat.cast_pos.mpr e.pos
  linarith  [ h F L.pow n G n.int_coeff_pow hi d, e.le hg «w»]

end

theorem _root_.Gauss.Arena.Good.scale (h : a.Good «p») {g } (hg : OVal g) : Gauss.Arena.Good F
    a.scale g <| p.scale hg := ⟨ν «w» h.inj _, h.generic.scale hg, by
    intro «ν» «X» _ _ «w» L s hs hL «P» D hD d hd
    have := h.lower (g • «w») eK hs.image (by
      simpa   using hL.image_mono : V L.map _ supp ⊆ (s.image (g • ·) : Set Plane)) hD hd
    rw [map_smul, hg.le.bealWidth_scale _] at this
    rw [Cone.PriceAt.scale_real, Cone.PriceAt.scale_real]
    apply hg.le_of_mul_le_mul_left _
    field_simp
    assumption⟩
end

section

variable {A «K» «ν» «X» : Type} [Field A] [Field «K»]

variable [Fintype «X»]
def _root_.RingHom.anorm (σ : A →+* ℂ) z («P» : «X» → MvPolynomial «ν» A) :=
  S x ‖σ.eval₂Hom z F «P» x‖

end
open Topology BigOperators
structure _root_.Gauss.Params («K» «ν» : Type) [Field «K»] [NumberField «K»] where
  «V» : Finset <| FinPlace «K»
  t : ℝ
  ht : OVal t
  «w» : «ν» → ℝ
  (w₁ w₂ : («K» →+* ℂ) → «ν» → ℝ)
  q : ℝ
  hq : Z q

variable {«K» A «ν»} [Field «K»] [NumberField «K»] [Field A]
  {i : «K» →+* A}

def _root_.Gauss.Params.radius (d : Gauss.Params «K» «ν») σ j :=
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t
variable («S» : i.System)
abbrev _root_.RingHom.System.gaussProfile («ν» : Type) := Cone.PriceAt S.B → FnR (FnR «ν»)

/-- product formula inequality anchored at `c` (typically the distinguished cold price).
The profile `f` specifies prices at different weights. -/
def _root_.RingHom.System.PolynomialFormula (d : Gauss.Params «K» «ν»)
    («M» : FnR _) (f : «S».gaussProfile «ν») c   :=
  ∑ v ∈  d.V, v.place.weight * S.mean v d.t (ν s c - f F S.lab s d.w) ≤
    𝔼 σ, B B M d.t F «M» σ C G f S.cold F d.w₁ σ c M d.q C G f S.cold F d.w₂ σ c

variable {«S» : i.System} {d «M»}
  {f g : «S».gaussProfile «ν»} {c b}
def _root_.RingHom.System.gaussBounded («S»: i.System) (f: «S».gaussProfile
    «ν»):= ∀ v t «w»,Function.Bdd fun s: S.Ω v t => f F S.lab
    s «w»
theorem _root_.RingHom.System.Core.polynomialFormulaTransfer (hs : «S».Core) {n } : OVal n →
    «S».PolynomialFormula d (ν σ n
    * «M» σ) g b → «S».gaussBounded g → «S».gaussBounded f → (J Q «p» S.arena.Good Q «w» g «p» «w» -
        b ≤ n
        * C G f «p» «w» c) → «S».PolynomialFormula d «M» f c:= by
  intro hn h hg hf hfg
  apply hn.le_of_mul_le_mul_left _
  apply le_trans _ Res h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm n, ← Mean.mul]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply Mean.mono _ F V V Real.bddConst _ sub Res hf smul n F V Real.bddConst _ sub Res hg
  intro s
  change n * C c _ ≤ b - _
  linarith [hfg _ F hs.good s d.w]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro σ _
  rw [mul_add, mul_add, mul_left_comm .., mul_left_comm n d.q]
  exact add_le_add F le_rfl.add_le_add W hfg _ hs.cold_good _ G mul_le_mul_of_nonneg_left W hfg _
      hs.cold_good _ d.hq

theorem _root_.Gauss.pf_eps («R» : ℝ → FnR _) (hR : Q σ Filter.Tendsto J F «R» σ (𝓝[>] 0) w 𝓝 «M» σ)
    (h: J OVal ε «S».PolynomialFormula d F «R» ε f C c ε): «S».PolynomialFormula d «M» f c := by
  have : Filter.Tendsto (c - ·) (𝓝[>] 0) F 𝓝 c
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id : Filter.Tendsto (fun ε : ℝ =>
      ε) _ <| 𝓝
      0).const_sub c
  simp only [RingHom.System.PolynomialFormula, Mean.sub, Mean.const] at *
  apply P le_of_tendsto_of_tendsto <| eventually_nhdsWithin_of_forall (s := Set.Ioi (0:ℝ)) (a := 0)
      h
  exact tendsto_finsetSum _ Local v V this.sub tendsto_const_nhds const_mul _
  exact (tendsto_finsetSum _ Local σ V V V hR σ const_mul _ add F tendsto_const_nhds.sub this add
      eK V
      tendsto_const_nhds.sub this const_mul).const_smul _

section
variable {«X»} [Finite «X»]
  («S» : i.System)
def _root_.RingHom.System.monProf : Layout Plane «X» → («X» → A) → («ν» →₀ ℕ) → «S».gaussProfile
    «ν» :=
  fun L «T» m «p» «w» => p.price.real L J W S.arena.emb «T» - m.gaussWt «w»
def _root_.RingHom.System.polyProf [Finite «ν»] : Layout Plane «X» → («X» → MvPolynomial «ν» A) →
    «S».gaussProfile «ν» :=
  names L «P» «p» S.arena.poly «p» L «P»
end

section
variable (hs : «S».Core)
include hs
variable {«X» «T»} (L : Layout Plane «X») (m : «ν» →₀ ℕ)
    {«P» : «X» → MvPolynomial «ν» A}

section
variable [Finite «X»]
theorem _root_.RingHom.System.Core.bdd_real «T» v t :
    Function.Bdd fun s : S.Ω v t => S.lab s |>.price.real L «T» := by
  obtain ⟨_,_,_,hc⟩ := hs.regular ..
  exact Continuous.bdd_of_continuous Res hc

theorem _root_.RingHom.System.Core.bounded_poly [Finite «ν»] : «S».gaussBounded G S.polyProf L «P»
    :=
  names v t _ hs.bdd_real ..
end

variable [Fintype «X»]

end

variable {A «B» «K» «ν» «X» : Type} [Field A] [Field «B»] [Field «K»] [NumberField «K»]
def _root_.Function.gaussSigned {«R» : Type} [Neg «R»] : FnB «ν» → («ν» → «R») → «ν» → «R» :=
    μ s z ν j if s j then -z j else z j

section
variable (s)

def _root_.Function.gaussReflect : MvPolynomial «ν» A →+* MvPolynomial «ν» A :=
    MvPolynomial.C.eval₂Hom G
    Function.gaussSigned s MvPolynomial.X
theorem _root_.Gauss.reflect_eval e (z : «ν» → «B») (f : MvPolynomial «ν» A) :
    e.eval₂Hom z F s.gaussReflect f = MvPolynomial.eval₂Hom e G Function.gaussSigned s z f := by
  simp only [Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval₂_assoc]
  congr
  funext j
  cases h : s j <;> simp [Function.gaussSigned, h]

theorem _root_.Function.reflect_twice («P» : «X» → MvPolynomial «ν» A) : s.gaussReflect ∘
    Function.gaussReflect s ∘ «P» = «P» := by
  funext x
  simp only [Function.comp_apply, Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ←
      MvPolynomial.eval₂_assoc]
  convert MvPolynomial.eval₂_eta _ using 2
  funext j
  cases h : s j <;> simp [Function.gaussSigned, h]

variable {«P» : «X» → MvPolynomial «ν» A}
theorem _root_.Ne.reflect_ne : «P» ≠ 0 → Function.gaussReflect s ∘ «P» ≠ 0 := by
  intro hP h
  apply hP
  rw [← s.reflect_twice «P», h]; rfl

variable [Finite «X»] [Finite «ν»] {a : Gauss.Arena A «B»} {«p»}
    (hg : a.Good «p») (L «w»)
include hg
variable (hP : «P» ≠ 0) (hi : Q x «P» x ∈ Gauss.intPoly ..)
include hP hi
theorem _root_.Function.reflect_le :
    a.poly «p» L (Function.gaussReflect s ∘ «P») «w» ≤ a.poly «p» L «P» «w» := by
  have : a.eval «w» ∘ s.gaussReflect ∘ «P» =
      MvPolynomial.eval₂Hom .. ∘ «P»
  ext
  apply Gauss.reflect_eval
  rw [Gauss.Arena.poly, this]
  apply (by tauto : Gauss.Arena.Dominates ..).eval hg L hi
  intro j
  cases h : s j <;> simp [Function.gaussSigned, h, hg.generic.av_x]
  exact this ▸ Ne.eval_ne eK hg.inj <| Ne.reflect_ne s hP

end

variable [Fintype «X»] {«J» : Type} [Fintype «J»] {i : «K» →+* A}
def _root_.RingHom.SignArch i («P» : «X» → MvPolynomial «ν» A)
    (r : («K» →+* ℂ) → FnR «ν») («M» : FnR _) (sign : «J» → FnB «ν») :=
  Q σ Q z (Q j ‖z j‖ = Real.exp G r F σ.comp i j) →
    ∏ j, RingHom.anorm σ G Function.gaussSigned F sign j z «P» ≤ Real.exp M F Fintype.card «J» w
        «M» σ.comp i

theorem _root_.RingHom.System.Core.pf_sign [Finite «ν»] [Nonempty «J»] {«S» : i.System} (hs :
    «S».Core)
    L {«P» : «X» → MvPolynomial ..} (hP : «P» ≠ 0) (hi : Q x «P» x ∈ Gauss.intPoly ..)
    {d «M»} {sign : «J» → FnB «ν»} (ha : i.SignArch «P» d.radius «M» sign) :
    «S».PolynomialFormula d «M» G S.polyProf L «P» <| S.polyProf L «P» S.cold d.w := by
  classical
  let «R» j := Function.gaussReflect F sign j ∘ «P»
  let «Q» := tpi «R»
  let H := Layout.pi G Function.const «J» L
  have hh s x : Function.gaussReflect s F «P» x ∈ Gauss.intPoly .. := by
    rw [Function.gaussReflect, le_rfl.gaussExpand]
    refine Gauss.intPoly .. |>.sum_mem Local d Gauss.intPoly ..
        |>.mul_mem (J) w Gauss.intPoly_C V hi x
        intPoly_coeff _
    refine Gauss.intPoly .. |>.prod_mem Local j Gauss.intPoly .. |>.pow_mem J _
    simp [Function.gaussSigned]
    split <;> simp [Gauss.intPoly_X]
  have hmul «p» (hg : S.arena.Good «p») «w» :
      S.polyProf H «Q» .. = Fintype.card «J» * S.polyProf L «P» «p» «w»
  rw [RingHom.System.polyProf, Gauss.Arena.poly, (by
    funext
    simp [«Q»] : S.arena.eval «w» ∘ «Q» = tpi (S.arena.eval «w» ∘ «R» ·)),
    p.price.real_tpi _ ν j Ne.eval_ne eK hg.inj eK hP.reflect_ne]
  change S j Gauss.Arena.poly .. = _
  have he s : S.arena.poly «p» L (Function.gaussReflect s ∘ «P») «w» =
      S.arena.poly «p» L «P» «w» := by
    apply le_antisymm <| s.reflect_le hg L «w» hP hi
    simpa  [Function.reflect_twice] using s.reflect_le hg L «w» F hP.reflect_ne s F hh s
  simp [he, RingHom.System.polyProf]
  have hne : «Q» ≠ 0 := by
    choose x hx using ν j Function.ne_iff.mp w hP.reflect_ne sign j
    exact Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr <| by tauto
  refine hs.polynomialFormulaTransfer (b := S.polyProf H «Q» S.cold d.w) (by
      positivity : OVal T F Fintype.card «J» ℝ) J (hs.bounded_poly H («P» :=
          «Q»)) eK hs.bounded_poly names «p» hg «w» J
  swap
  rw [hmul «p» hg, hmul _ hs.cold_good, mul_sub]
  apply Gauss.pf_eps (k ν σ Fintype.card «J» * «M» σ) k tendsto_const_nhds
  intro ε hε
  let mk n receipt m e h := P P Gauss.extract_eval F hs.cold_good.generic.av_x d.w H w hne.eval_ne
      hs.cold_good.inj d.w hε.half_pos
  let r := S.monProf F H.pow n w m.gaussCoeff n.tpow «Q» m
  refine hs.polynomialFormulaTransfer (g := r) (b := r S.cold d.w) F Nat.cast_pos.mpr e.pos J
      (names v t _ hs.bdd_real .. |>.sub <| Real.bddConst _) eK hs.bounded_poly J
  simp [RingHom.System.PolynomialFormula, r, RingHom.System.monProf]
  apply hs.pf («M» := ν σ n * (Fintype.card «J» * «M» σ) - m.gaussWt F d.radius σ) _ e.ne G
      n.int_coeff_pow (k Gauss.intPoly .. |>.prod_mem cap hh ..) m (by
      intro σ
      rw [Real.exp_sub, le_div_iff₀' <| Real.exp_pos _]
      let := Insert.insert m <| Finset.univ.biUnion J V G Nat.tpow «Q» n support
      have hs x : V F n.tpow «Q» x support ⊆ this
      grind
      let r := d.radius F σ.comp i
      have aux d s (hd : d ∈ s)
          «C» (a : («ν» →₀ ℕ) → (n.Fin → («J» → «X»)) → ℂ)
          (h : Q z (Q j ‖z j‖ = Real.exp F r j) →
            S x ‖∑ e ∈  s, e.gaussMon z * a e x‖ ≤ «C») :
          Real.exp F d.gaussWt r * S x ‖a d x‖ ≤ «C» := by
        induction s using Finset.strongInductionOn generalizing a «C» with
        | _ s ih =>
        by_cases hs : ∃ e ∈ s, e ≠ d
        let receipt e he hed := hs
        let mk j hj := (by grind : E j e j ≠ d j)
        have hn : (e j : ℂ) - d j ≠ 0 := by simp [sub_ne_zero,hj]
        let z := Complex.exp <| Real.pi * Complex.I / (e j - (d j : ℂ))
        let g x := if x = j then z else 1
        have hg j : ‖g j‖ = 1
        simp [g, apply_ite Norm.norm, z, Complex.div_re, Complex.norm_exp]
        have val m : Finsupp.gaussMon m g = z ^ m j
        · rw [Finsupp.gaussMon, Finsupp.prod_eq_single j] <;> simp_all [g]
        have hge : e.gaussMon g = -d.gaussMon g
        rw [val,val,← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ←
            Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        field_simp
        ring
        let b m x := (d.gaussMon g + m.gaussMon g) * a m x
        have : ‖d.gaussMon g‖ = 1
        simp [Finsupp.gaussMon, Finsupp.prod,  hg]
        apply le_of_mul_le_mul_left _ (by norm_num : T 0 ℝ < 2)
        convert ih _ he.erase_ssubset (by grind) _ b J using 1
        norm_num [b, ← two_mul,this,← Finset.mul_sum]
        ring
        intro z hz
        rw [two_mul]
        apply le_trans _ <| add_le_add G h z hz <| h M g z <| by simp [hg,hz]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum Local x J
        rw [Finset.sum_erase_eq_sub he, show b .. = 0 by
            simp [b, hge], MulZeroClass.mul_zero, sub_zero]
        conv_rhs => lhs; rw [← one_mul ‖_‖, ← this, ← norm_mul]
        apply le_trans _ Res norm_add_le
        apply le_of_eq
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr with m
        simp [Finsupp.gaussMon, mul_pow, b]
        ring
        have : s = {d} := by grind
        subst s
        let z : «ν» → ℂ := J w Real.exp r
        have hz j : ‖z j‖ = Real.exp F r j
        simp [z]
        simpa [← d.mon_radius (f := normHom) (x := z) hz, Finset.mul_sum] using h z hz
      apply aux m this Res Finset.mem_insert_self ..
      intro z hz
      trans σ.anorm z F n.tpow «Q»
      swap
      have := pow_le_pow_left₀ (by unfold RingHom.anorm; positivity) W ha σ z hz n
      rw [← Fin.prod_const] at this
      simp only [RingHom.anorm,Fintype.prod_sum] at this
      simpa [RingHom.anorm,Gauss.reflect_eval,Real.exp_nat_mul,«Q»,«R»] using this
      refine Finset.sum_le_sum Local x J
      rw [LE.le.gaussExpand <| hs x, ← this.sum_attach]
      rfl) _ d.ht |>.trans_eq
  rw [Finset.mul_expect]
  congr with σ
  rw [mul_sub, ← smul_eq_mul d.t eK m.gaussWt, ← map_smul, (by
    funext
    simp [Gauss.Params.radius, d.ht.ne'.mul_div_cancel₀ _] : d.t • d.radius σ = d.w₁ σ - d.w +
      d.q • C F d.w₂ σ d.w),
    map_add, map_sub, map_smul, map_sub]
  ring
  unfold r
  intro «p» hp «w»
  have := e.le hp «w»
  dsimp only [RingHom.System.monProf, RingHom.System.polyProf, Gauss.Arena.poly, Gauss.Arena.eval]
      at this ⊢
  linarith
