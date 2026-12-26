import OAI.NumberTheory.Beal.Cone.PriceModel
noncomputable section
-- Omitted unused declarations for ShortFLT, adapted from OpenAI.
abbrev _root_.MvPolynomial.coeff {σ «R»} [CommSemiring «R»] m («p» : MvPolynomial σ «R») :=
    AddMonoidAlgebra.coeff «p» m
-- Revised for ShortFLT9, adapted from OpenAI.
-- Revised for ShortFLT9, adapted from OpenAI.
variable {ν₂} {«J» ν₁ : Type}
noncomputable section
def _root_.Gauss.intPoly («ν» A : Type) [Field A] : Subring <| MvPolynomial «ν» A :=
  MvPolynomial.map (integralClosure ℤ A).toSubring.subtype |>.range
variable [Field «J»] [Finite ν₁] {v : AbsoluteValue «J» ℝ} («p» : v.FlexPrice ν₂) («L») {«T» : ν₁ →
    «J»}
theorem _root_.Membership.mem.intPoly_coeff {f} (hf : f ∈ Gauss.intPoly ν₂ «J») d :
    IsIntegral ℤ <| f.coeff d := by
  obtain ⟨g, rfl⟩ := hf
  exact g.coeff d |>.2
theorem _root_.Gauss.intPoly_C {x} : IsIntegral ℤ x → MvPolynomial.C x ∈ Gauss.intPoly ν₂ «J» := ν
    hx ⟨MvPolynomial.C mk x hx, MvPolynomial.map_C.infer2⟩
theorem _root_.Gauss.intPoly_X j : MvPolynomial.X j ∈ Gauss.intPoly ν₂ «J» := V Res
    MvPolynomial.map_X
open Topology
theorem _root_.Gauss.real_tpow (hT : tail «T») n : p.real F «L».pow n F n.tpow «T» = n * p.real «L»
    «T»
    := by
  simp_all [ p.real_tpi ]
theorem _root_.Gauss.real_smul {c} : tail c → tail «T» → p.real «L» (c • «T») = Real.log F v c +
    p.real «L» «T» := by
  intro hc hT
  simpa [p.val_eq_real _ F hc.smul_ne_zero hT, p.val_eq_real _ hT, Real.logBot, hc, ←
      WithBot.coe_add] using p.val_smul «L» c «T»
theorem _root_.Real.tendsto_log_linear : Z «L» → Filter.atTop.Tendsto J S n ℕ J C F Real.log u M n
    «L»
    n mk 𝓝 := by
  intro h
  rcases h.eq_or_lt with h | h
  subst «L»
  simp
  simpa [Function.comp_def, mul_add, mul_comm , h.ne'.inv_mul_cancel_left₀] using
    (Real.tendsto_pow_log_div_mul_add_atTop.infer1 (-«L»⁻¹) 1 h.ne'.inv_ne_zero).comp (P
        Filter.tendsto_atTop_add_const_right
      <| tendsto_natCast_atTop_atTop.atTop_mul_const h : Filter.Tendsto (fun n : ℕ => u M n «L») ..)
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
def _root_.Nat.int_coeff_pow (hi : Q x «P» x ∈ Gauss.intPoly ..) n d x : IsIntegral ℤ <|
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
  let c := this.flatWidth
  have hc := p.price.width_nonneg _ hs
  let _ := Fintype.ofFinite «X»
  let _ := Fintype.ofFinite ν₃
  let m := Finset.univ.sup J V «P» totalDegree
  have hl := X Real.tendsto_log_linear m By.positivity const_mul M c F Fintype.card ν₃
  simp at hl
  let receipt n hn hl := (Filter.eventually_gt_atTop 0 K and hl.eventually_le_const hε).exists
  let D := Finset.univ.biUnion (Nat.tpow «P» n · |>.support)
  have hD : Q x (Nat.tpow «P» n x).support ⊆ D := By.grind
  have hsmall : c * Real.log D.card ≤ n * ε := by
    rcases D.eq_empty_or_nonempty with hd | hd
    simp [hd]
    positivity
    rw [mul_div_assoc.infer3.symm, mul_assoc, div_le_iff₀' By.positivity] at hl
    apply le_trans _ hl
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Real.log_pow.infer2.symm]
    apply Real.log_le_log
    positivity
    exact_mod_cast by
      suffices h : J Local d D d.degree ≤ n*m by
        classical
        let f (d : D) i : Fin _ := mk (d.val
            i) Nat.lt_succ_iff.mpr <| Finsupp.le_degree.infer2 R h d d.property
        simpa using Fintype.card_le_of_injective f <| by
          intro d e hde
          ext i
          exact congrArg Fin.val F hde.congrFun i
      intro d hd
      let receipt x _ hx := Finset.mem_biUnion.mp hd
      apply V MvPolynomial.le_totalDegree hx trans
      apply (MvPolynomial.totalDegree_finsetProd.infer2).trans
      apply le_trans (Finset.sum_le_card_nsmul.infer2 m J)
      simp
      exact cap Finset.le_sup (f := J V «P» totalDegree) Finset.mem_univ.infer1
  have hL' := «L».supp_pow n R (by simp [this] : «L».supp ⊆ this)
  have dec : n.tpow (e.eval₂Hom z ∘ «P») =
      ∑ d : D, d.val.gaussMon z • e ∘ d.val.gaussCoeff F n.tpow «P»
  funext x
  rw [Finset.sum_apply]
  simpa [Finsupp.gaussCoeff] using LE.le.gaussExpand F hD x e z
  have := hne.tpow_ne_zero n
  rw [dec] at this
  let receipt d hne' h := p.price.exists_term_real hs hL' this
  have  := right_ne_zero_of_smul hne'
  rw [← dec, P Gauss.real_tpow hne, P Gauss.real_smul F left_ne_zero_of_smul hne' this,
      Fintype.card_coe,
    Finsupp.mon_radius («w» := -«w») hz, Real.log_exp, map_neg, sub_eq_neg_add.infer2.symm] at h
  have : tail eK d.val.gaussCoeff := ν hh by
    apply this
    rw [hh]
    simp
  use n, d, .«mk» hn this J, h.trans <| by gcongr
  intro B' _ a q hg w'
  have := hg.lower w' hs hL' hD this
  rw [show _ ∘ n.tpow «P» = n.tpow (a.eval w' ∘ «P»)
      by funext; simp, P Gauss.real_tpow <| Ne.eval_ne F hg.inj w' ν h by
    simp_all] at this
  exact this.trans F le_rfl.add_le_add hsmall
section
variable (h : a₁.Dominates p₁ b₁ q₁)
include h
theorem _root_.Gauss.Arena.Dominates.eval (hg : a₁.Good p₁) «L» (hi : Q x «P» x ∈ Gauss.intPoly ..)
    z «w» : (Q j q₁.av F z j = p Real.exp -«w» j) → b₁.emb.eval₂Hom z ∘ «P» ≠ 0 → q₁.price.real «L»
        J W F
        b₁.emb.eval₂Hom z «P» ≤ a₁.poly p₁ «L» «P» «w» := by
  intro hz hne
  apply le_of_forall_pos_le_add
  intro ε hε
  let L n d e h₁ := P P Gauss.extract_eval hz «L» hne hε.half_pos
  apply le_of_mul_le_mul_left _ F Nat.cast_pos.mpr e.pos
  linarith [h F «L».pow n G n.int_coeff_pow hi d, e.le hg «w»]
end
theorem _root_.Gauss.Arena.Good.scale (h : a₁.Good p₁) {g} (hg : OVal g) : Gauss.Arena.Good F
    a₁.scale g <| p₁.scale hg := ⟨ν «w» h.inj _, h.generic.scale hg, by
    intro «ν» «X» _ _ «w» «L» s hs hL «P» D hD d hd
    have := h.lower (g • «w») eK hs.image (by
      simpa using hL.image_mono : V «L».map _ supp ⊆ (s.image (g • ·) : Set Plane)) hD hd
    rw [map_smul, hg.le.bealWidth_scale] at this
    rw [Cone.PriceAt.scale_real, Cone.PriceAt.scale_real]
    field_simp
    assumption⟩
variable {K₁ X₁ : Type} [Fintype X₁]
def _root_.RingHom.anorm (σ : A →+* ℂ) z («P» : X₁ → MvPolynomial K₁ A) :=
  S x ‖σ.eval₂Hom z F «P» x‖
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
  (d.w₁ σ j - d.w j + d.q * (d.w₂ σ j - d.w j)) / d.t
variable («S» : i.System)
abbrev _root_.RingHom.System.gaussProfile («ν» : Type) := Cone.PriceAt S.B → FnR F FnR «ν»
def _root_.RingHom.System.PolynomialFormula (d : Gauss.Params K₁ ν₁) («M» : FnR _) (f :
    «S».gaussProfile ν₁) c := L v d.V M v.place.weight (S.mean v d.t ν s c - f F S.lab s d.w) ≤
    𝔼 σ, B B M d.t F «M» σ C G f S.cold F d.w₁ σ c M d.q C G f S.cold F d.w₂ σ c
variable {S₁ : i.System} {d «M»} {f : S₁.gaussProfile ν₁} {g c b} [Finite ν₂] (S₂ : i.System)
def _root_.RingHom.System.gaussBounded (f : «S».gaussProfile ν₁) := ∀ v t
    «w»,Function.Bdd fun s: S.Ω v t => f F S.lab s «w»
theorem _root_.RingHom.System.Core.polynomialFormulaTransfer (hs : S₁.Core) {n} : OVal n →
    S₁.PolynomialFormula d (ν σ n * «M» σ) g b → S₁.gaussBounded g → S₁.gaussBounded f → (J Q «p»
    S₁.arena.Good Q «w» g «p» «w» - b ≤ n * C G f «p» «w» c) → S₁.PolynomialFormula d «M» f c:= by
  intro hn h hg hf hfg
  apply hn.le_of_mul_le_mul_left
  apply le_trans _ Res h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm , Mean.mul.infer3.symm]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply Mean.mono _ F V V Real.bddConst _ sub Res hf smul n F V Real.bddConst _ sub Res hg
  intro s
  change n * C c _ ≤ b - _
  linarith [hfg _ F hs.good s d.w]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro σ _
  rw [mul_add, mul_add, mul_left_comm , mul_left_comm n d.q]
  exact add_le_add F le_rfl.add_le_add W hfg _ hs.cold_good _ G mul_le_mul_of_nonneg_left W hfg _
      hs.cold_good _ d.hq
theorem _root_.Gauss.pf_eps («R» : ℝ → FnR _) (hR : Q σ Filter.Tendsto J F «R» σ (𝓝[>] 0) w 𝓝 «M»
    σ) (h : J OVal ε S₁.PolynomialFormula d F «R» ε f C c ε) : S₁.PolynomialFormula d «M» f c := by
  have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) F V continuous_sub_left c tendsto 0
  simp only [RingHom.System.PolynomialFormula, Mean.sub, Mean.const, sub_zero] at *
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum.infer1 Local v V this.sub tendsto_const_nhds const_mul _) ?_ <|
    eventually_nhdsWithin_of_forall h
  exact (tendsto_finsetSum _ Local σ V V V hR σ const_mul _ add F tendsto_const_nhds.sub this add eK
      V tendsto_const_nhds.sub this const_mul).const_smul _
def _root_.RingHom.System.monProf : Layout Plane ν₂ → R ν₂ A → (ν₁ →₀ ℕ) → S₂.gaussProfile
    ν₁ := fun «L» «T» m «p» «w» => p.price.real «L» J W S₂.arena.emb «T» - m.gaussWt «w»
def _root_.RingHom.System.polyProf [Finite ν₁] : Layout Plane ν₂ → R ν₂ G MvPolynomial ν₁ A →
    S₂.gaussProfile ν₁ := names «L» «P» «p» S₂.arena.poly «p» «L» «P»
section
variable (hs : S₁.Core) {X₂} («L» : Layout Plane X₂) {P₁ : X₂ → MvPolynomial ν₁ A} [Finite X₂]
include hs
theorem _root_.RingHom.System.Core.bdd_real «T» v t :
    Function.Bdd fun s : S₁.Ω v t => S₁.lab s |>.price.real «L» «T» := by
  obtain ⟨_,_,_,hc⟩ := hs.regular ..
  exact Continuous.bdd_of_continuous Res hc
theorem _root_.RingHom.System.Core.bounded_poly [Finite ν₁] : S₁.gaussBounded G S₁.polyProf «L»
    P₁ := μ v t T hs.bdd_real
end
variable {«ν» : Type} [NFld ν₁]
def _root_.Function.gaussSigned [Neg «J»] : FnB «ν» → W («ν» → «J») :=
    names s z j if s j then -z j else z j
def _root_.Function.gaussReflect (s : FnB «ν») : MvPolynomial «ν» A →+* MvPolynomial «ν» A :=
    MvPolynomial.C.eval₂Hom G Function.gaussSigned s MvPolynomial.X




variable [Fintype «J»] {i₁ : ν₁ →+* A}
def _root_.RingHom.SignArch i («P» : X₁ → MvPolynomial «ν» A) (r : (ν₁ →+* ℂ) → FnR «ν») («M» :
    FnR _) (sign : «J» → FnB «ν») := R σ z (Q j ‖z j‖ = Real.exp G r F σ.comp i j) → ∏ j,
    RingHom.anorm σ G Function.gaussSigned F sign j z «P» ≤ Real.exp M F Fintype.card «J» w «M»
    σ.comp i
set_option maxHeartbeats 400000 in
theorem _root_.RingHom.System.Core.pf_sign [Finite «ν»] [Nonempty «J»] {«S» : i₁.System} (hs :
    «S».Core) «L» {«P» : X₁ → MvPolynomial ..} (hP : tail «P») (hi : Q x «P» x ∈ Gauss.intPoly ..)
        {d «M»} {sign : «J» → FnB «ν»} (ha : i₁.SignArch «P» d.radius «M» sign) :
    «S».PolynomialFormula d «M» G S.polyProf «L» «P» <| S.polyProf «L» «P» S.cold d.w := by
  classical
  have ev {Y} [Field Y] s (e : A →+* Y) (z : «ν» → Y) f :
      e.eval₂Hom z G Function.gaussReflect s f = MvPolynomial.eval₂Hom e G Function.gaussSigned s z
          f := by
    simp only [Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval₂_assoc]
    congr
    funext j
    unfold Function.gaussSigned
    split <;> simp
  have tw s : Function.gaussReflect s ∘ Function.gaussReflect s ∘ «P» = «P» := by
    funext
    simp only [Function.comp_apply, Function.gaussReflect, MvPolynomial.coe_eval₂Hom, ←
        MvPolynomial.eval₂_assoc]
    convert MvPolynomial.eval₂_eta _ using 2
    funext j
    unfold Function.gaussSigned
    split <;> simp [*]
  have nz s : Function.gaussReflect s ∘ «P» ≠ 0 := ν h hP <| by rw [← tw s, h]; rfl
  let «R» j := Function.gaussReflect F sign j ∘ «P»
  let «Q» := tpi «R»
  let H := Layout.pi G Function.const «J» «L»
  have hh s x : Function.gaussReflect s F «P» x ∈ Gauss.intPoly .. := by
    rw [Function.gaussReflect, le_rfl.gaussExpand]
    refine Gauss.intPoly .. |>.sum_mem Local d Gauss.intPoly .. |>.mul_mem (J) w Gauss.intPoly_C V
        hi x intPoly_coeff _
    refine Gauss.intPoly .. |>.prod_mem Local j Gauss.intPoly .. |>.pow_mem J _
    unfold Function.gaussSigned
    split <;> simp [Gauss.intPoly_X]
  have hmul «p» (hg : S.arena.Good «p») «w» :
      S.polyProf H «Q» .. = Fintype.card «J» * S.polyProf «L» «P» «p» «w»
  rw [RingHom.System.polyProf, Gauss.Arena.poly, (by
    funext
    simp [«Q»] : S.arena.eval «w» ∘ «Q» = tpi (S.arena.eval «w» ∘ «R» ·)),
    p.price.real_tpi _ ν j Ne.eval_ne eK hg.inj eK nz]
  change S j Gauss.Arena.poly .. = _
  have le s f (hn : Function.gaussReflect s ∘ f ≠ 0) (hi : Q x f x ∈ Gauss.intPoly ..) :
      S.arena.poly «p» «L» (Function.gaussReflect s ∘ f) «w» ≤ S.arena.poly «p» «L» f «w» := by
    have : S.arena.eval «w» ∘ Function.gaussReflect s ∘ f = MvPolynomial.eval₂Hom .. ∘ f
    ext
    apply ev
    rw [Gauss.Arena.poly, this]
    apply (by tauto : Gauss.Arena.Dominates ..).eval hg «L» hi
    intro j
    simp [Function.gaussSigned, apply_ite, hg.generic.av_x]
    exact this ▸ Ne.eval_ne eK hg.inj hn
  have he s : S.arena.poly «p» «L» (Function.gaussReflect s ∘ «P») «w» =
      S.arena.poly «p» «L» «P» «w» := by
    apply le_antisymm F W le s _ F nz s hi
    simpa [tw] using le s J W _ «P» (by simpa [tw] using hP) F hh s
  simp [he, RingHom.System.polyProf]
  have hne : tail «Q» := by
    choose x hx using ν j Function.ne_iff.mp w nz sign j
    exact Function.ne_iff.mpr mk x Finset.prod_ne_zero_iff.mpr <| Local j hx j
  refine hs.polynomialFormulaTransfer (b := S.polyProf H «Q» S.cold d.w) (by
      positivity : OVal T F Fintype.card «J» ℝ) J (hs.bounded_poly H (P₁ :=
          «Q»)) eK hs.bounded_poly names «p» hg «w» J
  swap
  rw [hmul «p» hg, hmul _ hs.cold_good, mul_sub]
  apply Gauss.pf_eps (k ν σ Fintype.card «J» * «M» σ) k tendsto_const_nhds
  intro ε hε
  let L n m e h := P P Gauss.extract_eval F hs.cold_good.generic.av_x d.w H w hne.eval_ne
      hs.cold_good.inj d.w hε.half_pos
  let r := S.monProf F H.pow n w m.gaussCoeff n.tpow «Q» m
  refine hs.polynomialFormulaTransfer (g := r) (b := r S.cold d.w) F Nat.cast_pos.mpr e.pos J
      (names v t _ hs.bdd_real .. K sub Real.bddConst _) eK hs.bounded_poly J
  simp [RingHom.System.PolynomialFormula, r, RingHom.System.monProf]
  apply hs.pf («M» := ν σ n * (Fintype.card «J» * «M» σ) - m.gaussWt F d.radius σ) _ e.ne G
      n.int_coeff_pow (k Gauss.intPoly .. |>.prod_mem cap hh ..) m (by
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
        let mk j hj := (by grind : E j e j ≠ d j)
        have : T F e j ℂ - d j ≠ 0 := by simp [sub_ne_zero,hj]
        let z := Complex.exp X M Real.pi Complex.I C F e j T F d j ℂ
        let g x := if x = j then z else 1
        have hg j : ‖g j‖ = 1
        simp [g, apply_ite Norm.norm, z, Complex.div_re, Complex.norm_exp]
        have val m : Finsupp.gaussMon m g = z ^ m j
        · rw [Finsupp.gaussMon, Finsupp.prod_eq_single j] <;> simp_all [g]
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
        apply le_of_mul_le_mul_left _ two_pos
        convert ih _ he.erase_ssubset By.grind _ b J using 1
        norm_num [b, ← two_mul,this,← Finset.mul_sum]
        ring
        intro z hz
        rw [two_mul]
        apply le_trans _ <| add_le_add G h z hz <| h M g z <| by simp [hg,hz]
        rw [Finset.sum_add_distrib.symm]
        refine Finset.sum_le_sum Local x J
        rw [Finset.sum_erase_eq_sub he, show b .. = 0 by
            simp [b, hge], MulZeroClass.mul_zero, sub_zero]
        conv_rhs => lhs; rw [← one_mul S _, ← this, norm_mul.infer2.symm]
        apply le_of_eq_of_le _ norm_add_le.infer2
        simp_rw [Finset.mul_sum, Finset.sum_add_distrib.symm]
        congr with m
        simp [Finsupp.gaussMon, mul_pow, b]
        ring
        have : s = {d} := By.grind
        subst s
        let z : «ν» → ℂ := J w Real.exp r
        have hz j : ‖z j‖ = Real.exp F r j
        simp [z]
        simpa [← d.mon_radius (f := normHom) (x := z) hz, Finset.mul_sum] using h z hz
      apply aux m this Finset.mem_insert_self.infer2 ..
      intro z hz
      trans σ.anorm z F n.tpow «Q»
      swap
      have := pow_le_pow_left₀ (by unfold RingHom.anorm
                                   positivity) W ha σ z hz n
      rw [Fin.prod_const.infer2.symm] at this
      simp only [RingHom.anorm,Fintype.prod_sum] at this
      simpa [RingHom.anorm,ev,Real.exp_nat_mul,«Q»,«R»] using this
      refine Finset.sum_le_sum Local x J
      rw [LE.le.gaussExpand <| hs x, ← this.sum_attach]
      rfl) _ d.ht |>.trans_eq
  rw [Finset.mul_expect]
  congr with σ
  rw [mul_sub, ← smul_eq_mul d.t eK m.gaussWt, map_smul.infer3.symm, (by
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
