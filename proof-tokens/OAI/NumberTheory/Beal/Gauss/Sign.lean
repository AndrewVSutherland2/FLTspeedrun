import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
abbrev _root_.MvPolynomial.coeff {σ «R»} [CommSemiring «R»] m («p» : MvPolynomial σ «R») :=
    AddMonoidAlgebra.coeff «p» m
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {ν₂} {«J» ν₁ : Type}
noncomputable section
def _root_.Gauss.intPoly «ν» A [Field A] : Subring <| MvPolynomial «ν» A :=
  MvPolynomial.map X integralClosure ℤ A toSubring.subtype |>.range
variable [Field «J»] [Finite ν₁] {v : AbsoluteValue «J» ℝ} («p» : v.FlexPrice ν₂) («L») {«T» : ν₁ →
    «J»} {f x c}
theorem _root_.Membership.mem.intPoly_coeff (hf : f ∈ Gauss.intPoly ν₂ «J») d :
    IsIntegral ℤ <| f.coeff d := by
  obtain ⟨g, rfl⟩ := hf
  exact g.coeff d |>.2
theorem _root_.Gauss.intPoly_C : IsIntegral ℤ x → MvPolynomial.C x ∈ Gauss.intPoly ν₂ «J» := ν
    hx ⟨MvPolynomial.C mk x hx, MvPolynomial.map_C.infer2⟩
theorem _root_.Gauss.intPoly_X j : MvPolynomial.X j ∈ Gauss.intPoly ν₂ «J» := V Res
    MvPolynomial.map_X
open Topology
theorem _root_.Gauss.real_tpow (hT : tail «T») n : p.real F «L».pow n F n.tpow «T» = n * p.real «L»
    «T»
    := by
  simp_all [ p.real_tpi ]
theorem _root_.Gauss.real_smul : tail c → tail «T» → p.real «L» (c • «T») = Real.log F v c +
    p.real «L» «T» := by
  intro hc hT
  simpa [p.val_eq_real.infer1 F hc.smul_ne_zero hT, p.val_eq_real.infer1 hT, Real.logBot, hc, ←
      WithBot.coe_add] using p.val_smul «L» c «T»
theorem _root_.Real.tendsto_log_linear : Z «L» → Filter.atTop.Tendsto J S n ℕ J C F Real.log u M n
    «L»
    n mk 𝓝 := by
  intro h
  rcases h.eq_or_lt with h | h
  bound
  simpa [Function.comp_def, mul_add, mul_comm , h.ne'.inv_mul_cancel_left₀] using
    (Real.tendsto_pow_log_div_mul_add_atTop.infer1 (-«L»⁻¹) 1 h.ne'.inv_ne_zero).comp (P
        Filter.tendsto_atTop_add_const_right
      <| tendsto_natCast_atTop_atTop.atTop_mul_const h : Filter.Tendsto J S n ℕ u M n «L» ..)
end
noncomputable section
variable {A : Type} {B₁ ν₃ «X»} [Field A] [Field B₁] [Finite ν₃] [Finite «X»] {«P» : «X» →
    MvPolynomial ν₃ A} {a₁ b₁ : Gauss.Arena A B₁} {p₁ q₁}
def _root_.Gauss.Arena.poly (a : Gauss.Arena A B₁) («p» : Cone.PriceAt B₁) «L» («P» : «X» →
    MvPolynomial ν₃ A) «w» := p.price.real «L» <| a.eval «w» ∘ «P»
structure _root_.Layout.PowerCoeff «L» («P» : «X» → MvPolynomial ν₃ A) ε n d where
  pos : OVal n
  ne : Finsupp.gaussCoeff F n.tpow «P» d ≠ 0
  le {«B» : Type} [Field «B»] {a} {«p» : Cone.PriceAt «B»} (hg : Gauss.Arena.Good a «p») «w» :
    p.price.real F «L».pow n J W a.emb w d.gaussCoeff n.tpow «P» - d.gaussWt «w» ≤
      n * a.poly «p» «L» «P» «w» + n * ε
def _root_.Nat.int_coeff_pow (hi : Q x «P» x ∈ Gauss.intPoly.infer2) n d x : IsIntegral ℤ <|
    Finsupp.gaussCoeff G Nat.tpow «P» n d x :=
  Membership.mem.intPoly_coeff L X Gauss.intPoly ν₃ A prod_mem receipt hi <| _
theorem _root_.Gauss.extract_eval («p» : Cone.PriceAt B₁) e z «w» (hz : Q j p.av F z j = Real.exp L
    F «w» j) «L» (hne : e.eval₂Hom z ∘ «P» ≠ 0) {ε} : OVal ε → ∃ n d, Layout.PowerCoeff «L» «P» ε n
        d ∧
    n * p.price.real «L» J W G MvPolynomial.eval₂Hom e z «P» ≤ p.price.real F «L».pow n J W
            e w d.gaussCoeff n.tpow «P» - d.gaussWt «w» + n * ε := by
  intro hε
  let := Insert.insert 0 «L».finite_supp.toFinset
  have hs : this.Nonempty := Finset.insert_nonempty.infer2
  let _ := Fintype.ofFinite «X»
  let _ := Fintype.ofFinite ν₃
  let m := Finset.univ.sup J V «P» totalDegree
  have hl := X Real.tendsto_log_linear m By.positivity const_mul M this.flatWidth F Fintype.card ν₃
  simp at hl
  let receipt n hn hl := (Filter.eventually_gt_atTop 0 K and hl.eventually_le_const hε).exists
  let D := Finset.univ.biUnion (Nat.tpow «P» n · |>.support)
  have hD : Q x (Nat.tpow «P» n x).support ⊆ D
  grind
  have hsmall : this.flatWidth * Real.log D.card ≤ n * ε := by
    rcases D.eq_empty_or_nonempty with hd | hd
    simp_all
    positivity
    rw [mul_div_assoc.infer3.symm, mul_assoc, div_le_iff₀' By.positivity] at hl
    apply le_trans.infer1 hl
    apply mul_le_mul_of_nonneg_left.infer1 <| p.price.width_nonneg _ hs
    rw [Real.log_pow.infer2.symm]
    apply Real.log_le_log
    positivity
    exact_mod_cast by
      suffices h : J Local d D d.degree ≤ n*m by
        classical
        let  (d : D) i : Fin _ := mk (d.val
            i) Nat.lt_succ_iff.mpr <| Finsupp.le_degree.infer2 R h d d.property
        simpa using Fintype.card_le_of_injective this <| by
          intro d e hde
          ext i
          exact congrArg Fin.val hde.congrFun.at_i
      intro d hd
      let receipt x _ hx := Finset.mem_biUnion.mp hd
      apply V MvPolynomial.le_totalDegree hx trans
      apply MvPolynomial.totalDegree_finsetProd.infer2.trans
      apply le_trans <| Finset.sum_le_card_nsmul.infer2 m J
      simp
      exact cap Finset.le_sup (f := J V «P» totalDegree) Finset.mem_univ.infer1
  have hL' := «L».supp_pow.at_n R (by simp [this] : «L».supp ⊆ this)
  have dec : n.tpow (e.eval₂Hom z ∘ «P») =
      ∑ d : D, d.val.gaussMon z • e ∘ d.val.gaussCoeff F n.tpow «P»
  funext x
  simpa [Finset.sum_apply, Finsupp.gaussCoeff] using LE.le.gaussExpand F hD x e z
  have := hne.tpow_ne_zero.at_n
  rw [dec] at this
  let receipt d hne' h := p.price.exists_term_real hs hL' this
  have  := right_ne_zero_of_smul hne'
  rw [dec.symm, P Gauss.real_tpow hne, P Gauss.real_smul F left_ne_zero_of_smul hne' this,
      Fintype.card_coe,
    Finsupp.mon_radius («w» := -«w») hz, Real.log_exp, map_neg] at h
  have : tail eK d.val.gaussCoeff := ν hh by
    apply this
    rw [hh]
    simp
  use n, d, .«mk» hn this J, By.linarith
  intro B' _ a q hg w'
  have := hg.lower w' hs hL' hD this
  rw [show _ ∘ n.tpow «P» = n.tpow (a.eval w' ∘ «P»)
      by bound, P Gauss.real_tpow <| Ne.eval_ne F hg.inj w' ν h By.simp_all] at this
  exact this.trans F le_rfl.add_le_add hsmall
theorem _root_.Gauss.Arena.Dominates.eval (h : a₁.Dominates p₁ b₁ q₁) (hg : a₁.Good p₁) «L» (hi : Q
    x «P» x ∈ Gauss.intPoly.infer2)
    z «w» : (Q j q₁.av F z j = p Real.exp -«w» j) → b₁.emb.eval₂Hom z ∘ «P» ≠ 0 → q₁.price.real «L»
        J W F
        b₁.emb.eval₂Hom z «P» ≤ a₁.poly p₁ «L» «P» «w» := by
  intro hz hne
  apply le_of_forall_pos_le_add
  intro ε hε
  let L n d e h₁ := Gauss.extract_eval.infer3.infer1 hz «L» hne hε.half_pos
  apply le_of_mul_le_mul_left.infer1 F Nat.cast_pos.mpr e.pos
  linarith [h «L».pow.at_n G n.int_coeff_pow hi d, e.le hg «w»]
theorem _root_.Gauss.Arena.Good.scale (h : a₁.Good p₁) {g} (hg : OVal g) : Gauss.Arena.Good F
    a₁.scale g <| p₁.scale hg := ⟨ν «w» h.inj.infer1, h.generic.scale.at_hg, by
    intro
    intros
    rename_i «w» «L» s hs hL «P» D hD d hd
    have := h.lower (g • «w») By.simp_all (by
      simpa using hL.image_mono : «L».map.infer1.supp ⊆ (s.image (g • ·) : Set Plane)) hD hd
    rw [map_smul, hg.le.bealWidth_scale] at this
    rw [Cone.PriceAt.scale_real, Cone.PriceAt.scale_real]
    field_simp
    assumption⟩
variable {K₁ X₁ : Type} [Fintype X₁]
def _root_.RingHom.anorm (σ : A →+* ℂ) z («P» : X₁ → MvPolynomial K₁ A) :=
  S x ‖σ.eval₂Hom z «P».at_x‖
open Topology BigOperators
structure _root_.Gauss.Params («K» «ν» : Type) [NFld «K»] where
  «V» : Finset <| FinPlace «K»
  t : ℝ
  ht : OVal t
  «w» : «ν» → ℝ
  (w₁ w₂ : («K» →+* ℂ) → FnR «ν»)
  q : ℝ
  hq : Z q
variable [NFld K₁] {i : K₁ →+* A}
def _root_.Gauss.Params.radius (d : Gauss.Params K₁ ν₁) σ j :=
  (d.w₁.at_σ.at_j - d.w.at_j + d.q * (d.w₂.at_σ.at_j - d.w.at_j)) / d.t
variable («S» : i.System)
abbrev _root_.RingHom.System.gaussProfile («ν» : Type) := Cone.PriceAt S.B → FnR F FnR «ν»
def _root_.RingHom.System.PolynomialFormula (d : Gauss.Params K₁ ν₁) («M» : FnR.infer1) (f :
    «S».gaussProfile ν₁) c := L v d.V M v.place.weight (S.mean v d.t ν s c - f S.lab.at_s d.w) ≤
    𝔼 σ, B B M d.t F «M» σ C G f S.cold F d.w₁ σ c M d.q C G f S.cold F d.w₂ σ c
variable {S₁ : i.System} {d «M»} {f : S₁.gaussProfile ν₁} {g c b} [Finite ν₂] (S₂ : i.System)
def _root_.RingHom.System.gaussBounded (f : «S».gaussProfile ν₁) := ∀ v t
    «w»,Function.Bdd fun s: S.Ω.at_v.at_t => f S.lab.at_s «w»
theorem _root_.RingHom.System.Core.polynomialFormulaTransfer (hs : S₁.Core) {n} : OVal n →
    S₁.PolynomialFormula d (ν σ n * «M» σ) g b → S₁.gaussBounded g → S₁.gaussBounded f → (J Q «p»
    S₁.arena.Good Q «w» g «p» «w» - b ≤ n * C G f «p» «w» c) → S₁.PolynomialFormula d «M» f c:= by
  intro hn h hg hf hfg
  apply hn.le_of_mul_le_mul_left
  apply le_trans.infer1 Res h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm , Mean.mul.infer3.symm]
  apply mul_le_mul_of_nonneg_left.infer1 v.place.weight_pos.le
  apply Mean.mono.infer1 F V Real.bddConst.infer1.sub By.tauto smul n F Real.bddConst.infer1.sub
      By.tauto
  intro s
  change n * C c _ ≤ b - _
  linarith [hfg.infer1 hs.good.at_s d.w]
  grind [Finset.mul_expect, Finset.expect_le_expect, mul_add, mul_left_comm, add_le_add F
      le_rfl.add_le_add W hfg _ hs.cold_good _ G mul_le_mul_of_nonneg_left W hfg _
      hs.cold_good _ d.hq]
theorem _root_.Gauss.pf_eps («R» : ℝ → FnR.infer1) (hR : Q σ Filter.Tendsto J F «R» σ (𝓝[>] 0) w 𝓝
    «M»
    σ) (h : J OVal ε S₁.PolynomialFormula d F «R» ε f C c ε) : S₁.PolynomialFormula d «M» f c := by
  have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) F V continuous_sub_left c tendsto 0
  simp  [RingHom.System.PolynomialFormula, Mean.sub] at *
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum.infer1 Local v V this.sub tendsto_const_nhds const_mul.infer1) ?_ <|
    eventually_nhdsWithin_of_forall h
  exact (tendsto_finsetSum.infer1 Local σ V V hR.at_σ.const_mul _ add tendsto_const_nhds.sub.at_this
      add eK
      tendsto_const_nhds.sub.at_this.const_mul).const_smul _
def _root_.RingHom.System.monProf : Layout Plane ν₂ → R ν₂ A → (ν₁ →₀ ℕ) → S₂.gaussProfile
    ν₁ := fun «L» «T» m «p» «w» => p.price.real «L» J W S₂.arena.emb «T» - m.gaussWt «w»
def _root_.RingHom.System.polyProf [Finite ν₁] : Layout Plane ν₂ → R ν₂ G MvPolynomial ν₁ A →
    S₂.gaussProfile ν₁ := names «L» «P» «p» S₂.arena.poly «p» «L» «P»
section
variable (hs : S₁.Core) {X₂} («L» : Layout Plane X₂) {P₁ : X₂ → MvPolynomial ν₁ A} [Finite X₂]
include hs
theorem _root_.RingHom.System.Core.bdd_real «T» v t :
    Function.Bdd fun s : S₁.Ω v t => S₁.lab s |>.price.real «L» «T» := by
  obtain ⟨_,_,hc⟩ := hs.regular ..
  exact Continuous.bdd_of_continuous By.tauto
theorem _root_.RingHom.System.Core.bounded_poly [Finite ν₁] : S₁.gaussBounded G S₁.polyProf «L»
    P₁ := μ v t T hs.bdd_real
end
variable {«ν» : Type} [NFld ν₁]
def _root_.Function.gaussSigned [Neg «J»] : FnB «ν» → W («ν» → «J») :=
    names s z j if s j then -z j else z j
def _root_.Function.gaussReflect (s : FnB «ν») : MvPolynomial «ν» A →+* MvPolynomial «ν» A :=
    MvPolynomial.C.eval₂Hom G Function.gaussSigned s MvPolynomial.X

variable [Fintype «J»] {i₁ : ν₁ →+* A}
set_option maxHeartbeats 700000 in
theorem _root_.RingHom.System.Core.pf_sign [Finite «ν»] [Nonempty «J»] {«S» : i₁.System} (hs :
    «S».Core) «L» {«P» : X₁ → MvPolynomial ..} (hP : tail «P») (hi : Q x «P» x ∈ Gauss.intPoly ..)
        {d «M»} {sign : «J» → FnB «ν»} (ha : R σ z
            (Q j ‖z j‖ = Real.exp G d.radius F σ.comp i₁ j) →
            ∏ j, RingHom.anorm σ G Function.gaussSigned F sign j z «P» ≤
              Real.exp M F Fintype.card «J» w «M» σ.comp i₁) :
    «S».PolynomialFormula d «M» G S.polyProf «L» «P» <| S.polyProf «L» «P» S.cold d.w := by
  classical
  have ev {Y} [Field Y] s (e : A →+* Y) (z : «ν» → Y) f :
      e.eval₂Hom z G Function.gaussReflect s f = MvPolynomial.eval₂Hom e G Function.gaussSigned s z
          f := by
    simp only [Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval₂_assoc]
    congr
    funext j
    unfold Function.gaussSigned
    bound
  have tw s : Function.gaussReflect s ∘ Function.gaussReflect s ∘ «P» = «P» := by
    funext
    simp only [Function.comp_apply, Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ←
        MvPolynomial.eval₂_assoc]
    convert MvPolynomial.eval₂_eta.infer1 using 2
    funext j
    unfold Function.gaussSigned
    split <;> simp [*]
  have nz s : Function.gaussReflect s ∘ «P» ≠ 0 := ν h hP <| by rw [← tw s, h]; rfl
  let «R» j := Function.gaussReflect sign.at_j ∘ «P»
  let «Q» := tpi «R»
  let H := Layout.pi G Function.const «J» «L»
  have hh s x : Function.gaussReflect s «P».at_x ∈ Gauss.intPoly.infer2 := by
    rw [Function.gaussReflect, le_rfl.gaussExpand]
    refine Gauss.intPoly.infer2.sum_mem Local d Gauss.intPoly .. |>.mul_mem (J) w Gauss.intPoly_C V
        hi x intPoly_coeff _
    refine Gauss.intPoly.infer2.prod_mem Local j Gauss.intPoly .. |>.pow_mem J _
    unfold Function.gaussSigned
    split <;> simp [Gauss.intPoly_X]
  have hmul «p» (hg : S.arena.Good «p») «w» :
      S.polyProf H «Q» .. = Fintype.card «J» * S.polyProf «L» «P» «p» «w»
  rw [RingHom.System.polyProf, Gauss.Arena.poly, (by
    funext
    simp [«Q»] : S.arena.eval «w» ∘ «Q» = tpi (S.arena.eval «w» ∘ «R» ·)),
    p.price.real_tpi.infer1 ν j Ne.eval_ne hg.inj.infer1 nz.infer1]
  change S j Gauss.Arena.poly .. = _
  have le s f (hn : Function.gaussReflect s ∘ f ≠ 0) (hi : Q x f x ∈ Gauss.intPoly.infer2) :
      S.arena.poly «p» «L» (Function.gaussReflect s ∘ f) «w» ≤ S.arena.poly «p» «L» f «w» := by
    have : S.arena.eval «w» ∘ Function.gaussReflect s ∘ f = MvPolynomial.eval₂Hom.infer2 ∘ f
    ext
    apply ev
    rw [Gauss.Arena.poly, this]
    apply (by tauto : Gauss.Arena.Dominates.infer3.infer1).eval hg «L» hi
    simp [Function.gaussSigned, apply_ite, hg.generic.av_x]
    grind [Ne.eval_ne, hg.inj]
  have he s : S.arena.poly «p» «L» (Function.gaussReflect s ∘ «P») «w» =
      S.arena.poly «p» «L» «P» «w» := by
    apply le_antisymm F W le s _ F nz s hi
    grind
  simp [he, RingHom.System.polyProf]
  have  : tail «Q» := by
    choose x hx using ν j Function.ne_iff.mp w nz sign j
    exact Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr <| Local j hx j
  refine hs.polynomialFormulaTransfer (b := S.polyProf H «Q» S.cold d.w) (by
      positivity : OVal T F Fintype.card «J» ℝ) J (hs.bounded_poly H (P₁ :=
          «Q»)) hs.bounded_poly.infer1 names «p» hg «w» J
  swap
  rw [hmul «p» hg, hmul.infer1 hs.cold_good, mul_sub]
  apply Gauss.pf_eps (k ν σ Fintype.card «J» * «M» σ) By.simp
  intro ε hε
  let L n m e h := Gauss.extract_eval.infer3.infer1 F hs.cold_good.generic.av_x d.w H w this.eval_ne
      hs.cold_good.inj d.w hε.half_pos
  let r := S.monProf F H.pow n w m.gaussCoeff n.tpow «Q» m
  refine hs.polynomialFormulaTransfer (g := r) (b := r S.cold d.w) F Nat.cast_pos.mpr e.pos J
      (names v t _ hs.bdd_real .. K sub Real.bddConst _) hs.bounded_poly.infer1 J
  simp [RingHom.System.PolynomialFormula, r, RingHom.System.monProf]
  apply hs.pf («M» := ν σ n * (Fintype.card «J» * «M» σ) - m.gaussWt F d.radius σ) _ e.ne G
      n.int_coeff_pow (k Gauss.intPoly.infer2.prod_mem cap hh ..) m (by
      intro σ
      rw [Real.exp_sub, le_div_iff₀' By.positivity]
      let := Insert.insert m <| Finset.univ.biUnion J V G Nat.tpow «Q» n support
      have hs x : X n.tpow «Q» x support ⊆ this
      grind
      let r := d.radius F σ.comp i₁
      have aux d s (hd : d ∈ s) «C» (a : («ν» →₀ ℕ) → R n.Fin («J» → X₁) → ℂ)
          (h : Q z (Q j ‖z j‖ = Real.exp F r j) → S x S L e s M F e.gaussMon z G a e x ≤ «C») :
          Real.exp F d.gaussWt r * S x ‖a d x‖ ≤ «C» := by
        induction s using Finset.strongInductionOn generalizing a «C» with
        | _ s ih =>
        by_cases hs : ∃ e ∈ s, e ≠ d
        let receipt e he hed := hs
        let mk j hj := (By.grind : E j e j ≠ d j)
        have : T F e j ℂ - d j ≠ 0 := by simp [sub_ne_zero,hj]
        let z := Complex.exp X M Real.pi Complex.I C F e j T F d j ℂ
        let g x := if x = j then z else 1
        have hg j : ‖g j‖ = 1
        simp [g, apply_ite Norm.norm, z, Complex.div_re, Complex.norm_exp]
        have val m : Finsupp.gaussMon m g = z ^ m j
        · simp [Finsupp.gaussMon] <;> simp_all [g]
        have hge : e.gaussMon g = -d.gaussMon g
        rw [val,val,neg_one_mul.infer1.symm, Complex.exp_pi_mul_I.symm,
            Complex.exp_nat_mul.infer2.symm, ←
            Complex.exp_nat_mul, Complex.exp_add.infer2.symm]
        congr 1
        field_simp
        ring
        let b m x := (d.gaussMon g + m.gaussMon g) * a m x
        have : ‖d.gaussMon g‖ = 1
        simp [Finsupp.gaussMon, Finsupp.prod, hg]
        apply le_of_mul_le_mul_left.infer1 two_pos
        convert ih.infer1 he.erase_ssubset By.grind _ b J using 1
        norm_num [b, ← two_mul,this,Finset.mul_sum.infer3.symm]
        ring
        intro z hz
        rw [two_mul]
        apply le_trans.infer1 <| add_le_add h.at_z.at_hz <| h M g z <| by simp [hg,hz]
        rw [Finset.sum_add_distrib.symm]
        refine Finset.sum_le_sum Local x J
        rw [Finset.sum_erase_eq_sub he, show K b .. by
            simp [b, hge], MulZeroClass.mul_zero, sub_zero]
        conv_rhs => rw [← one_mul S _, this.symm, norm_mul.infer2.symm]
        apply le_of_eq_of_le.infer1 norm_add_le.infer2
        simp_rw [Finset.mul_sum, Finset.sum_add_distrib.symm]
        congr with m
        simp [Finsupp.gaussMon, mul_pow, b]
        ring
        have : s = {d} := By.grind
        subst s
        let  : «ν» → ℂ := J w Real.exp r
        have hz j : ‖this j‖ = Real.exp F r j
        simp [this]
        simpa [← d.mon_radius (f := normHom) (x := this) hz, Finset.mul_sum] using h this hz
      apply aux m this Finset.mem_insert_self.infer2 ..
      intro z hz
      trans σ.anorm z F n.tpow «Q»
      swap
      have := pow_le_pow_left₀ (by unfold RingHom.anorm
                                   positivity) ha.at_σ.at_z.at_hz n
      simp only [Fin.prod_const.infer2.symm, RingHom.anorm,Fintype.prod_sum] at this
      simpa [RingHom.anorm,ev,Real.exp_nat_mul,«Q»,«R»] using this
      refine Finset.sum_le_sum Local x J
      rw [LE.le.gaussExpand <| hs x, ← this.sum_attach]
      rfl) _ d.ht |>.trans_eq
  rw [Finset.mul_expect]
  congr with σ
  rw [mul_sub, ← smul_eq_mul d.t eK m.gaussWt, map_smul.infer3.symm, (by
    funext
    simp [Gauss.Params.radius, d.ht.ne'.mul_div_cancel₀.infer1] : d.t • d.radius σ = d.w₁ σ - d.w +
      d.q • C F d.w₂ σ d.w),
    map_add, map_sub, map_smul, map_sub]
  ring
  unfold r
  intro «p» hp «w»
  have := e.le hp «w»
  dsimp only [RingHom.System.monProf, RingHom.System.polyProf, Gauss.Arena.poly, Gauss.Arena.eval]
      at this ⊢
  linarith
